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

/-!
# Increasing Additive Generators of 2-Uninorms on Bounded Lattices

This module formalizes the increasing-generator construction of 2-uninorms on bounded lattices
from Section 3 of Shudi Liang and Xue-ping Wang, "Constructing 2-uninorms on
bounded lattices by using additive generators" (`arXiv:2211.17105v1`), under standard Lean
axioms.

## Main declarations

- **Incomparability image and Lemma 3.1**: `incIncompImage` ($\mathcal{F}_a$), its membership
  characterizations (`mem_incIncompImage_iff`, `mem_incIncompImage_of_inj`), and
  `mem_incompSet_of_le_of_apply_le` (closure of $I_a$ upwards below $f(a)$).
- **Generator predicates**: `IsIncTwoUninormGen` (the sharp guarded generator hypotheses) and
  `IsLiteralIncTwoUninormGen` (the literal hypotheses from Theorem `\label{thm-1}`), together with
  projection APIs and `IsLiteralIncTwoUninormGen.to_isIncTwoUninormGen`.
- **Constructed 2-uninorm**: `incTwoUninorm`, with branch-evaluation and symmetry
  lemmas (`incTwoUninorm_comm`, `incTwoUninorm_of_nonpos`, `incTwoUninorm_of_nonneg_le`,
  `incTwoUninorm_of_branch_a`, `incTwoUninorm_of_branch_max`, `incTwoUninorm_of_branch_min`) and
  the main theorems `incTwoUninorm_isTwoUninorm` and `incTwoUninorm_isTwoUninorm_of_literal`.
- **Boundary counterexamples**: `exists_literalIncTwoUninormGen_not_isTwoUninorm_of_e₁_eq_a` and
  `exists_literalIncTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂` on the four-element diamond
  lattice (`Bool × Bool`).

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Incomparability image $\mathcal{F}_a$: `incIncompImage`.
- Lemma `\label{lem-1}`: `mem_incompSet_of_le_of_apply_le`.
- Theorem `\label{thm-1}` and Equation `\label{eq-1}`: `IsLiteralIncTwoUninormGen`,
  `IsIncTwoUninormGen`, `incTwoUninorm`, `incTwoUninorm_isTwoUninorm`,
  `incTwoUninorm_isTwoUninorm_of_literal`.

## Formalization Notes

- **Lower boundary `e₁ = a` (`arXiv:2211.17105v1`, Theorem `\label{thm-1}`)**: In condition (iv),
  the second clause states $f(x) < 0 < f(a) \le f(y) \implies x \nparallel y$. When $e_1 = a$, we
  have $f(a) = f(e_1) = 0$, making $0 < f(a)$ false and that clause vacuous; monotonicity of
  `\eqref{eq-1}` then fails (`exists_literalIncTwoUninormGen_not_isTwoUninorm_of_e₁_eq_a`).
  Omitting $0 < f(a)$ in `IsIncTwoUninormGen` (or assuming $e_1 < a$ in
  `incTwoUninorm_isTwoUninorm_of_literal`) repairs the theorem.
- **Upper boundary `a = e₂` (`arXiv:2211.17105v1`, Theorem `\label{thm-1}`)**: When $a = e_2$ and
  $a \neq \top$, any $x > a$ satisfies $f(a) < f(x)$ and $0 \le f(e_2) \le f(a)$, placing
  $(e_2, x)$ in the constant-$a$ branch of `\eqref{eq-1}` so $\mathbb{U}(e_2, x) = a \neq x$
  (`exists_literalIncTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂`). Assuming
  $a < e_2 \lor a = \top$ makes the neutral-element law above $a$ hold.
- **Incomparability guard in condition (ii)**: Restricting the $[0, f(a)]^2$ clause of (ii) to
  elements $x, y \notin I_a$ (`IsIncTwoUninormGen`) suffices for the proof of Theorem
  `\label{thm-1}` while strictly generalizing literal (ii).
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Incomparability image and upward closure -/

section IncompImage

/-- The image `incIncompImage f a = {f x | x ∈ incompSet a ∧ 0 < f x ∧ f x < f a}` of
elements incomparable with `a` whose values lie strictly between `0` and `f a`. -/
def incIncompImage {L : Type*} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {y | ∃ x ∈ incompSet a, f x = y ∧ 0 < y ∧ y < f a}

/-- Definitional equality for `incIncompImage`. -/
lemma incIncompImage_def {L : Type*} [LE L] (f : L → EReal) (a : L) :
    incIncompImage f a = {y | ∃ x ∈ incompSet a, f x = y ∧ 0 < y ∧ y < f a} := rfl

/-- Membership characterization for `incIncompImage`. -/
@[simp, grind =]
lemma mem_incIncompImage_iff {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal} :
    y ∈ incIncompImage f a ↔ ∃ x ∈ incompSet a, f x = y ∧ 0 < y ∧ y < f a := Iff.rfl

/-- Membership of `f x` in `incIncompImage f a` when `f` is injective. -/
lemma mem_incIncompImage_of_inj {L : Type*} [LE L] {f : L → EReal}
    (hf_inj : Function.Injective f) {a x : L} :
    f x ∈ incIncompImage f a ↔ x ∈ incompSet a ∧ 0 < f x ∧ f x < f a := by
  constructor
  · rintro ⟨z, hz, hfz, h0, hfa⟩
    obtain rfl : z = x := hf_inj hfz
    exact ⟨hz, h0, hfa⟩
  · rintro ⟨hx, h0, hfa⟩
    exact ⟨x, hx, rfl, h0, hfa⟩

/-- Every element of `incIncompImage f a` is strictly positive. -/
lemma pos_of_mem_incIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ incIncompImage f a) : 0 < y :=
  let ⟨_, _, _, h0, _⟩ := hy
  h0

/-- Every element of `incIncompImage f a` is strictly below `f a`. -/
lemma lt_of_mem_incIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ incIncompImage f a) : y < f a :=
  let ⟨_, _, _, _, hfa⟩ := hy
  hfa

/-- Every element of `incIncompImage f a` lies in `Set.range f`. -/
lemma mem_range_of_mem_incIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ incIncompImage f a) : y ∈ Set.range f :=
  let ⟨x, _, hfx, _, _⟩ := hy
  ⟨x, hfx⟩

/-- If `f` is injective and monotone, `x ≤ y`, `f y ≤ f a`, and `x ∈ incompSet a`, then
`y ∈ incompSet a`. -/
lemma mem_incompSet_of_le_of_apply_le {L : Type*} [PartialOrder L] {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) {a x y : L}
    (hxy : x ≤ y) (hfya : f y ≤ f a) (hx : x ∈ incompSet a) :
    y ∈ incompSet a := by
  by_contra hy
  rw [not_mem_incompSet_iff_areComparable, areComparable_iff] at hy
  have hya : y ≤ a := by
    rcases hy with h | h
    · exact h
    · exact (hf_inj (le_antisymm hfya (hf_mono h))).le
  exact (mem_incompSet_iff.mp hx).1 (hxy.trans hya)

end IncompImage

/-! ### Increasing additive generator predicates -/

section GeneratorPredicates

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Sharp sufficient conditions for an injective monotone function `f : L → EReal` with
`f e₁ = 0` to be an increasing additive generator of a 2-uninorm with parameters `e₁ ≤ a ≤ e₂`
and `a < e₂ ∨ a = ⊤`. -/
def IsIncTwoUninormGen (f : L → EReal) (e₁ a e₂ : L) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
  (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
  (∀ x y, ((f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a)) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
  ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
    (∀ x y, f x < 0 → f a ≤ f y → AreComparable x y)) ∧
  (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
    0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsIncTwoUninormGen`. -/
lemma isIncTwoUninormGen_def (f : L → EReal) (e₁ a e₂ : L) :
    IsIncTwoUninormGen f e₁ a e₂ =
      (e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, ((f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
      ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
        (∀ x y, f x < 0 → f a ≤ f y → AreComparable x y)) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsIncTwoUninormGen`. -/
@[simp, grind =]
lemma isIncTwoUninormGen_iff {f : L → EReal} {e₁ a e₂ : L} :
    IsIncTwoUninormGen f e₁ a e₂ ↔
      e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, ((f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
      ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
        (∀ x y, f x < 0 → f a ≤ f y → AreComparable x y)) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) := Iff.rfl

/-- Parameter ordering `e₁ ≤ a`. -/
lemma IsIncTwoUninormGen.e₁_le_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : e₁ ≤ a := h.1

/-- Parameter ordering `a ≤ e₂`. -/
lemma IsIncTwoUninormGen.a_le_e₂ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : a ≤ e₂ := h.2.1

/-- Boundary condition `a < e₂ ∨ a = ⊤`. -/
lemma IsIncTwoUninormGen.a_lt_e₂_or_top {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : a < e₂ ∨ a = ⊤ := h.2.2.1

/-- Injectivity of an increasing additive generator. -/
lemma IsIncTwoUninormGen.injective {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : Function.Injective f := h.2.2.2.1

/-- Monotonicity of an increasing additive generator. -/
lemma IsIncTwoUninormGen.monotone {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : Monotone f := h.2.2.2.2.1

/-- Strict monotonicity of an increasing additive generator. -/
lemma IsIncTwoUninormGen.strictMono {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : StrictMono f :=
  h.monotone.strictMono_of_injective h.injective

/-- Normalization `f e₁ = 0`. -/
lemma IsIncTwoUninormGen.map_e₁ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : f e₁ = 0 := h.2.2.2.2.2.1

/-- Range-or-below-`f ⊥` closure condition (i). -/
lemma IsIncTwoUninormGen.cond_i {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) :
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥) := h.2.2.2.2.2.2.1 x y hxy

/-- Guarded common-summand comparability condition (ii'). -/
lemma IsIncTwoUninormGen.cond_ii' {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a))
    (hs : ∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) :
    AreComparable x y := h.2.2.2.2.2.2.2.1 x y hxy hs

/-- Cross-zero comparability condition (iii) below `e₁`. -/
lemma IsIncTwoUninormGen.cond_iii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx : f x < 0) (hy0 : 0 < f y) (hya : f y ≤ f a) (hxe₁ : x < e₁) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1 x y hx hy0 hya hxe₁

/-- Upper comparability condition (iv) above `f a`. -/
lemma IsIncTwoUninormGen.cond_iv_top {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f a ≤ f x) (hxy : f x < f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.2.1.1 x y hx hxy

/-- Mixed comparability condition (iv) between negative values and values `≥ f a`. -/
lemma IsIncTwoUninormGen.cond_iv_mix {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x < 0) (hy : f a ≤ f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.2.1.2 x y hx hy

/-- Comparability condition (v) with `a` for interior positive sums. -/
lemma IsIncTwoUninormGen.cond_v {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx0 : 0 < f x) (hxa : f x < f a) (hy0 : 0 < f y) (hya : f y < f a)
    (hr : f x + f y ∈ Set.range f) (hpos : 0 < f x + f y) (hle : f x + f y ≤ f a) :
    AreComparable (incPseudoInv f (f x + f y)) a :=
  h.2.2.2.2.2.2.2.2.2.2 x y hx0 hxa hy0 hya hr hpos hle

/-- Zero belongs to `Set.range f`. -/
lemma IsIncTwoUninormGen.zero_mem_range {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : (0 : EReal) ∈ Set.range f := ⟨e₁, h.map_e₁⟩

/-- Nonnegativity `0 ≤ f a`. -/
lemma IsIncTwoUninormGen.nonneg_map_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : 0 ≤ f a := by
  rw [← h.map_e₁]; exact h.monotone h.e₁_le_a

/-- Ordering `f a ≤ f e₂`. -/
lemma IsIncTwoUninormGen.map_a_le_map_e₂ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : f a ≤ f e₂ := h.monotone h.a_le_e₂

/-- Nonpositivity `f ⊥ ≤ 0`. -/
lemma IsIncTwoUninormGen.map_bot_nonpos {f : L → EReal} {e₁ a e₂ : L}
    (h : IsIncTwoUninormGen f e₁ a e₂) : f ⊥ ≤ 0 := by
  rw [← h.map_e₁]; exact h.monotone bot_le

/-- Literal conditions from the source paper for an increasing additive generator. -/
def IsLiteralIncTwoUninormGen (f : L → EReal) (e₁ a e₂ : L) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
  (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
  (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
  ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
    (∀ x y, f x < 0 → 0 < f a → f a ≤ f y → AreComparable x y)) ∧
  (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
    0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsLiteralIncTwoUninormGen`. -/
lemma isLiteralIncTwoUninormGen_def (f : L → EReal) (e₁ a e₂ : L) :
    IsLiteralIncTwoUninormGen f e₁ a e₂ =
      (e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
      ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
        (∀ x y, f x < 0 → 0 < f a → f a ≤ f y → AreComparable x y)) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsLiteralIncTwoUninormGen`. -/
@[simp, grind =]
lemma isLiteralIncTwoUninormGen_iff {f : L → EReal} {e₁ a e₂ : L} :
    IsLiteralIncTwoUninormGen f e₁ a e₂ ↔
      e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y) ∧
      ((∀ x y, f a ≤ f x → f x < f y → AreComparable x y) ∧
        (∀ x y, f x < 0 → 0 < f a → f a ≤ f y → AreComparable x y)) ∧
      (∀ x y, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
        0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a) := Iff.rfl

/-- Parameter ordering `e₁ ≤ a` for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.e₁_le_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : e₁ ≤ a := h.1

/-- Parameter ordering `a ≤ e₂` for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.a_le_e₂ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : a ≤ e₂ := h.2.1

/-- Injectivity of a literal increasing additive generator. -/
lemma IsLiteralIncTwoUninormGen.injective {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : Function.Injective f := h.2.2.1

/-- Monotonicity of a literal increasing additive generator. -/
lemma IsLiteralIncTwoUninormGen.monotone {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : Monotone f := h.2.2.2.1

/-- Strict monotonicity of a literal increasing additive generator. -/
lemma IsLiteralIncTwoUninormGen.strictMono {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : StrictMono f :=
  h.monotone.strictMono_of_injective h.injective

/-- Normalization `f e₁ = 0` for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.map_e₁ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) : f e₁ = 0 := h.2.2.2.2.1

/-- Condition (i) for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.cond_i {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) :
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥) := h.2.2.2.2.2.1 x y hxy

/-- Literal condition (ii) without incomparability exclusion. -/
lemma IsLiteralIncTwoUninormGen.cond_ii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0))
    (hs : ∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) :
    AreComparable x y := h.2.2.2.2.2.2.1 x y hxy hs

/-- Condition (iii) for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.cond_iii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx : f x < 0) (hy0 : 0 < f y) (hya : f y ≤ f a) (hxe₁ : x < e₁) :
    AreComparable x y := h.2.2.2.2.2.2.2.1 x y hx hy0 hya hxe₁

/-- Upper condition (iv) for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.cond_iv_top {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f a ≤ f x) (hxy : f x < f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1.1 x y hx hxy

/-- Mixed condition (iv) with explicit `0 < f a` for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.cond_iv_mix {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx : f x < 0) (hfa : 0 < f a) (hy : f a ≤ f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1.2 x y hx hfa hy

/-- Condition (v) for a literal generator. -/
lemma IsLiteralIncTwoUninormGen.cond_v {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx0 : 0 < f x) (hxa : f x < f a) (hy0 : 0 < f y) (hya : f y < f a)
    (hr : f x + f y ∈ Set.range f) (hpos : 0 < f x + f y) (hle : f x + f y ≤ f a) :
    AreComparable (incPseudoInv f (f x + f y)) a :=
  h.2.2.2.2.2.2.2.2.2 x y hx0 hxa hy0 hya hr hpos hle

/-- Every literal generator satisfying `e₁ < a` and `a < e₂ ∨ a = ⊤` satisfies
`IsIncTwoUninormGen`. -/
lemma IsLiteralIncTwoUninormGen.to_isIncTwoUninormGen {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralIncTwoUninormGen f e₁ a e₂) (he₁ : e₁ < a) (he₂ : a < e₂ ∨ a = ⊤) :
    IsIncTwoUninormGen f e₁ a e₂ := by
  have hfa : 0 < f a := by rw [← h.map_e₁]; exact h.strictMono he₁
  refine ⟨h.e₁_le_a, h.a_le_e₂, he₂, h.injective, h.monotone, h.map_e₁,
    (fun _ _ hxy ↦ h.cond_i hxy), ?_, (fun _ _ hx hy0 hya hxe₁ ↦ h.cond_iii hx hy0 hya hxe₁),
    ⟨(fun _ _ hx hxy ↦ h.cond_iv_top hx hxy), (fun _ _ hx hy ↦ h.cond_iv_mix hx hfa hy)⟩,
    (fun _ _ hx0 hxa hy0 hya hr hpos hle ↦ h.cond_v hx0 hxa hy0 hya hr hpos hle)⟩
  intro x y hxy hs; refine h.cond_ii ?_ hs
  rcases hxy with hneg | ⟨hx0, hxa, hy0, hya, _, _⟩
  · exact Or.inr hneg
  · exact Or.inl ⟨hx0, hxa, hy0, hya⟩

end GeneratorPredicates

/-! ### The increasing-generator 2-uninorm construction and branch API -/

section IncTwoUninormDef

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Binary operation on a bounded lattice `L` constructed from an increasing additive generator
`f : L → EReal` with parameters `a` and `e₂`. -/
noncomputable def incTwoUninorm (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
  else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else if (f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then incPseudoInv f (max (f x) (f y))
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incTwoUninorm`. -/
lemma incTwoUninorm_def (f : L → EReal) (a e₂ : L) (x y : L) :
    incTwoUninorm f a e₂ x y = (by
      classical
      exact if f x ≤ 0 ∧ f y ≤ 0 then incPseudoInv f (f x + f y)
      else if 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then incPseudoInv f (min (f x + f y) (f a))
      else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else if (f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then incPseudoInv f (max (f x) (f y))
      else incPseudoInv f (min (f x) (f y))) := rfl

private lemma branch_a_cond_comm {L : Type*} [LE L] (f : L → EReal) (a x y : L) :
    ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) ↔
    ((f a < f y ∧ 0 ≤ f x ∧ f x ≤ f a) ∨ (0 ≤ f y ∧ f y ≤ f a ∧ f a < f x) ∨
      (0 ≤ f y ∧ f y ≤ f a ∧ f x ∈ incIncompImage f a) ∨
      (f y ∈ incIncompImage f a ∧ 0 ≤ f x ∧ f x ≤ f a)) := by
  constructor <;>
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inl ⟨h.2.2, h.1, h.2.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h.2.2, h.1, h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩))

private lemma branch_max_cond_comm {L : Type*} (f : L → EReal) (a e₂ x y : L) :
    ((f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)) ↔
    ((f e₂ < f y ∧ f e₂ < f x) ∨ (f e₂ < f y ∧ f a < f x ∧ f x ≤ f e₂) ∨
      (f a < f y ∧ f y ≤ f e₂ ∧ f e₂ < f x)) := by
  constructor <;>
  · rintro (h | h | h)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩)

/-- Unconditional commutativity of `incTwoUninorm`. -/
lemma incTwoUninorm_comm (f : L → EReal) (a e₂ x y : L) :
    incTwoUninorm f a e₂ x y = incTwoUninorm f a e₂ y x := by
  classical
  rw [incTwoUninorm_def f a e₂ x y, incTwoUninorm_def f a e₂ y x]
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩, add_comm]
  · have h1' : ¬ (f y ≤ 0 ∧ f x ≤ 0) := fun h ↦ h1 ⟨h.2, h.1⟩
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · rw [ite_eq_left h2,
        ite_eq_left ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.2, h2.2.2.2.2.1⟩, add_comm]
    · have h2' : ¬ (0 ≤ f y ∧ f y ≤ f a ∧ 0 ≤ f x ∧ f x ≤ f a ∧
          y ∉ incompSet a ∧ x ∉ incompSet a) :=
        fun h ↦ h2 ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
      rw [ite_eq_right h2, ite_eq_right h2']
      by_cases h3 : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)
      · rw [ite_eq_left h3, ite_eq_left ((branch_a_cond_comm f a x y).mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (mt (branch_a_cond_comm f a x y).mpr h3)]
        by_cases h4 : (f e₂ < f x ∧ f e₂ < f y) ∨
            (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
            (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)
        · rw [ite_eq_left h4, ite_eq_left ((branch_max_cond_comm f a e₂ x y).mp h4), max_comm]
        · rw [ite_eq_right h4, ite_eq_right (mt (branch_max_cond_comm f a e₂ x y).mpr h4), min_comm]

/-- Evaluation of `incTwoUninorm` in the nonpositive branch (`f x ≤ 0` and `f y ≤ 0`). -/
lemma incTwoUninorm_of_nonpos {f : L → EReal} {a e₂ x y : L}
    (hx : f x ≤ 0) (hy : f y ≤ 0) :
    incTwoUninorm f a e₂ x y = incPseudoInv f (f x + f y) := by
  classical
  rw [incTwoUninorm_def]
  exact ite_eq_left ⟨hx, hy⟩

/-- Evaluation of `incTwoUninorm` in the comparable nonnegative branch `[0, f a]²`. -/
lemma incTwoUninorm_of_nonneg_le {f : L → EReal} {a e₂ x y : L}
    (hfa : 0 ≤ f a) (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hy0 : 0 ≤ f y) (hya : f y ≤ f a)
    (hxI : x ∉ incompSet a) (hyI : y ∉ incompSet a) :
    incTwoUninorm f a e₂ x y = incPseudoInv f (min (f x + f y) (f a)) := by
  classical
  rw [incTwoUninorm_def]
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · have hfx0 : f x = 0 := le_antisymm h1.1 hx0
    have hfy0 : f y = 0 := le_antisymm h1.2 hy0
    rw [ite_eq_left h1, hfx0, hfy0, zero_add, min_eq_left hfa]
  · rw [ite_eq_right h1, ite_eq_left ⟨hx0, hxa, hy0, hya, hxI, hyI⟩]

/-- Evaluation of `incTwoUninorm` in the constant-`a` branch. -/
lemma incTwoUninorm_of_branch_a {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a)
    (hbranch : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) :
    incTwoUninorm f a e₂ x y = a := by
  classical
  rw [incTwoUninorm_def]
  have h1 : ¬ (f x ≤ 0 ∧ f y ≤ 0) := by
    rintro ⟨hx0, hy0⟩
    rcases hbranch with ⟨hax, _, _⟩ | ⟨_, _, hay⟩ | ⟨_, _, hyI⟩ | ⟨hxI, _, _⟩
    · exact hax.not_ge (hx0.trans hfa)
    · exact hay.not_ge (hy0.trans hfa)
    · exact (pos_of_mem_incIncompImage hyI).not_ge hy0
    · exact (pos_of_mem_incIncompImage hxI).not_ge hx0
  have h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := by
    rintro ⟨_, hxa, _, hya, hxI, hyI⟩
    rcases hbranch with ⟨hax, _, _⟩ | ⟨_, _, hay⟩ | ⟨_, _, hyF⟩ | ⟨hxF, _, _⟩
    · exact hax.not_ge hxa
    · exact hay.not_ge hya
    · exact hyI ((mem_incIncompImage_of_inj hf_inj).mp hyF).1
    · exact hxI ((mem_incIncompImage_of_inj hf_inj).mp hxF).1
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hbranch]

/-- Evaluation of `incTwoUninorm` when `f a < f x` and `0 ≤ f y ≤ f a`. -/
lemma incTwoUninorm_of_gt_a_of_nonneg {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a)
    (hx : f a < f x) (hy0 : 0 ≤ f y) (hya : f y ≤ f a) :
    incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_branch_a hf_inj hfa (Or.inl ⟨hx, hy0, hya⟩)

/-- Evaluation of `incTwoUninorm` when `0 ≤ f x ≤ f a` and `f a < f y`. -/
lemma incTwoUninorm_of_nonneg_of_gt_a {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a)
    (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hy : f a < f y) :
    incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_branch_a hf_inj hfa (Or.inr (Or.inl ⟨hx0, hxa, hy⟩))

/-- Evaluation of `incTwoUninorm` when `0 ≤ f x ≤ f a` and `y ∈ incompSet a` with
`0 < f y < f a`. -/
lemma incTwoUninorm_of_nonneg_of_mem_incompSet {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a)
    (hx0 : 0 ≤ f x) (hxa : f x ≤ f a)
    (hyI : y ∈ incompSet a) (hy0 : 0 < f y) (hya : f y < f a) :
    incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_branch_a hf_inj hfa
    (Or.inr (Or.inr (Or.inl ⟨hx0, hxa, (mem_incIncompImage_of_inj hf_inj).mpr ⟨hyI, hy0, hya⟩⟩)))

/-- Evaluation of `incTwoUninorm` when `x ∈ incompSet a` with `0 < f x < f a` and
`0 ≤ f y ≤ f a`. -/
lemma incTwoUninorm_of_mem_incompSet_of_nonneg {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a)
    (hxI : x ∈ incompSet a) (hx0 : 0 < f x) (hxa : f x < f a)
    (hy0 : 0 ≤ f y) (hya : f y ≤ f a) :
    incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_branch_a hf_inj hfa
    (Or.inr (Or.inr (Or.inr ⟨(mem_incIncompImage_of_inj hf_inj).mpr ⟨hxI, hx0, hxa⟩, hy0, hya⟩)))

/-- Evaluation of `incTwoUninorm` in the `max` branch above `f e₂`. -/
lemma incTwoUninorm_of_branch_max {f : L → EReal} {a e₂ x y : L}
    (hfa : 0 ≤ f a) (hae₂ : f a ≤ f e₂)
    (hbranch : (f e₂ < f x ∧ f e₂ < f y) ∨
      (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)) :
    incTwoUninorm f a e₂ x y = incPseudoInv f (max (f x) (f y)) := by
  classical
  rw [incTwoUninorm_def]
  have hxy : f a < f x ∧ f a < f y := by
    rcases hbranch with ⟨hx, hy⟩ | ⟨hx, hy, _⟩ | ⟨hx, _, hy⟩
    · exact ⟨hae₂.trans_lt hx, hae₂.trans_lt hy⟩
    · exact ⟨hae₂.trans_lt hx, hy⟩
    · exact ⟨hx, hae₂.trans_lt hy⟩
  have h1 : ¬ (f x ≤ 0 ∧ f y ≤ 0) := fun ⟨hx, _⟩ ↦ hxy.1.not_ge (hx.trans hfa)
  have h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨_, hxa, _⟩ ↦ hxy.1.not_ge hxa
  have h3 : ¬ ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
    rintro (⟨_, _, hya⟩ | ⟨_, hxa, _⟩ | ⟨_, hxa, _⟩ | ⟨hxF, _, _⟩)
    · exact hxy.2.not_ge hya
    · exact hxy.1.not_ge hxa
    · exact hxy.1.not_ge hxa
    · exact hxy.1.not_ge (lt_of_mem_incIncompImage hxF).le
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hbranch]

/-- Evaluation of `incTwoUninorm` in the fallback `min` branch. -/
lemma incTwoUninorm_of_branch_min {f : L → EReal} {a e₂ x y : L}
    (h1 : ¬ (f x ≤ 0 ∧ f y ≤ 0))
    (h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a))
    (h3 : ¬ ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)))
    (h4 : ¬ ((f e₂ < f x ∧ f e₂ < f y) ∨
      (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y))) :
    incTwoUninorm f a e₂ x y = incPseudoInv f (min (f x) (f y)) := by
  classical
  rw [incTwoUninorm_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Evaluation when `f x < 0` and `0 < f y`. -/
lemma incTwoUninorm_of_neg_pos {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a) (hae₂ : f a ≤ f e₂)
    (hx : f x < 0) (hy : 0 < f y) :
    incTwoUninorm f a e₂ x y = x := by
  have hfe₂ : 0 ≤ f e₂ := hfa.trans hae₂
  have h1 : ¬ (f x ≤ 0 ∧ f y ≤ 0) := fun ⟨_, hy0⟩ ↦ hy.not_ge hy0
  have h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨hx0, _⟩ ↦ hx.not_ge hx0
  have h3 : ¬ ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
    rintro (⟨hax, _⟩ | ⟨hx0, _⟩ | ⟨hx0, _⟩ | ⟨hxF, _⟩) <;>
      first | exact hx.not_ge (hfa.trans hax.le) | exact hx.not_ge hx0 |
        exact hx.not_ge (pos_of_mem_incIncompImage hxF).le
  have h4 : ¬ ((f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)) := by
    rintro (⟨he₂x, _⟩ | ⟨he₂x, _⟩ | ⟨hax, _⟩) <;>
      first | exact hx.not_ge (hfe₂.trans he₂x.le) | exact hx.not_ge (hfa.trans hax.le)
  rw [incTwoUninorm_of_branch_min h1 h2 h3 h4, min_eq_left (hx.trans hy).le,
    incPseudoInv_apply hf_inj]

/-- Evaluation when `0 < f x` and `f y < 0`. -/
lemma incTwoUninorm_of_pos_neg {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : 0 ≤ f a) (hae₂ : f a ≤ f e₂)
    (hx : 0 < f x) (hy : f y < 0) :
    incTwoUninorm f a e₂ x y = y := by
  rw [incTwoUninorm_comm]; exact incTwoUninorm_of_neg_pos hf_inj hfa hae₂ hy hx

/-- Evaluation when both `f x` and `f y` lie in `(f a, f e₂]`. -/
lemma incTwoUninorm_of_gt_a_le_e₂ {f : L → EReal} {a e₂ x y : L}
    (hfa : 0 ≤ f a) (hx1 : f a < f x) (hx2 : f x ≤ f e₂) (hy1 : f a < f y) (hy2 : f y ≤ f e₂) :
    incTwoUninorm f a e₂ x y = incPseudoInv f (min (f x) (f y)) := by
  have h1 : ¬ (f x ≤ 0 ∧ f y ≤ 0) := fun ⟨hx0, _⟩ ↦ hx1.not_ge (hx0.trans hfa)
  have h2 : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨_, hxa, _⟩ ↦ hx1.not_ge hxa
  have h3 : ¬ ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
    rintro (⟨_, _, hya⟩ | ⟨_, hxa, _⟩ | ⟨_, hxa, _⟩ | ⟨hxF, _, _⟩) <;>
      first | exact hy1.not_ge hya | exact hx1.not_ge hxa |
        exact hx1.not_ge (lt_of_mem_incIncompImage hxF).le
  have h4 : ¬ ((f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y)) := by
    rintro (⟨he₂x, _⟩ | ⟨he₂x, _⟩ | ⟨_, _, he₂y⟩) <;>
      first | exact he₂x.not_ge hx2 | exact he₂y.not_ge hy2
  exact incTwoUninorm_of_branch_min h1 h2 h3 h4

end IncTwoUninormDef

/-! ### Proof of Theorem 3.1 -/

section Theorem3_1

variable {L : Type*} [Lattice L] [BoundedOrder L]

private lemma ereal_min_add_min_assoc {a b c d : EReal} (hd : 0 ≤ d) :
    min (min (a + b) c + d) c = min (a + (b + d)) c := by
  rw [← add_assoc]
  rcases le_total (a + b) c with h | h
  · rw [min_eq_left h]
  · have hc : c ≤ c + d := le_add_of_nonneg_right hd
    have habd : c ≤ a + b + d := h.trans (le_add_of_nonneg_right hd)
    rw [min_eq_right h, min_eq_right hc, min_eq_right habd]

private lemma ereal_add_min_assoc {a b c d : EReal} (ha : 0 ≤ a) :
    min (a + min (b + d) c) c = min (a + (b + d)) c := by
  calc
    min (a + min (b + d) c) c = min (min (d + b) c + a) c := by
      rw [add_comm a, add_comm b d]
    _ = min (d + (b + a)) c := ereal_min_add_min_assoc ha
    _ = min (a + (b + d)) c := by
      rw [← add_assoc, add_comm d b, add_comm (b + d) a, add_comm b d]

private lemma threshold_op_of_lt {t a b : EReal} (h : t < a ∨ t < b) :
    (if t < max a b then max a b else min a b) = max a b :=
  ite_eq_left (lt_max_iff.mpr h)

private lemma threshold_op_of_not_lt {t a b : EReal} (ha : ¬ t < a) (hb : ¬ t < b) :
    (if t < max a b then max a b else min a b) = min a b :=
  ite_eq_right (fun h ↦ (lt_max_iff.mp h).elim ha hb)

private lemma ereal_threshold_op_assoc (t p q r : EReal) :
    (if t < max (if t < max p q then max p q else min p q) r then
        max (if t < max p q then max p q else min p q) r
      else min (if t < max p q then max p q else min p q) r) =
      (if t < max p (if t < max q r then max q r else min q r) then
        max p (if t < max q r then max q r else min q r)
      else min p (if t < max q r then max q r else min q r)) := by
  by_cases hp : t < p
  · rw [threshold_op_of_lt (a := p) (b := q) (Or.inl hp),
      threshold_op_of_lt (a := max p q) (b := r) (Or.inl (lt_max_of_lt_left hp))]
    by_cases hqr : t < q ∨ t < r
    · rw [threshold_op_of_lt (a := q) (b := r) hqr,
        threshold_op_of_lt (a := p) (b := max q r) (Or.inl hp), max_assoc]
    · rw [not_or] at hqr
      rw [threshold_op_of_not_lt (a := q) (b := r) hqr.1 hqr.2,
        threshold_op_of_lt (a := p) (b := min q r) (Or.inl hp),
        max_eq_left ((not_lt.mp hqr.1).trans hp.le), max_eq_left ((not_lt.mp hqr.2).trans hp.le),
        max_eq_left (((min_le_left q r).trans (not_lt.mp hqr.1)).trans hp.le)]
  · by_cases hq : t < q
    · rw [threshold_op_of_lt (a := p) (b := q) (Or.inr hq),
        threshold_op_of_lt (a := q) (b := r) (Or.inl hq),
        threshold_op_of_lt (a := max p q) (b := r) (Or.inl (lt_max_of_lt_right hq)),
        threshold_op_of_lt (a := p) (b := max q r) (Or.inr (lt_max_of_lt_left hq)), max_assoc]
    · by_cases hr : t < r
      · rw [threshold_op_of_not_lt (a := p) (b := q) hp hq,
          threshold_op_of_lt (a := q) (b := r) (Or.inr hr),
          threshold_op_of_lt (a := min p q) (b := r) (Or.inr hr),
          threshold_op_of_lt (a := p) (b := max q r) (Or.inr (lt_max_of_lt_right hr)),
          max_eq_right (((min_le_left p q).trans (not_lt.mp hp)).trans hr.le),
          max_eq_right ((not_lt.mp hq).trans hr.le), max_eq_right ((not_lt.mp hp).trans hr.le)]
      · rw [threshold_op_of_not_lt (a := p) (b := q) hp hq,
          threshold_op_of_not_lt (a := q) (b := r) hq hr,
          threshold_op_of_not_lt (a := min p q) (b := r)
            (fun h ↦ hp (lt_of_lt_of_le h (min_le_left p q))) hr,
          threshold_op_of_not_lt (a := p) (b := min q r)
            hp (fun h ↦ hq (lt_of_lt_of_le h (min_le_left q r))), min_assoc]

private lemma IsIncTwoUninormGen.lt_a_of_apply_neg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : f x < 0) : x < a := by
  have hcomp := hf.cond_iv_mix hx (le_rfl : f a ≤ f a)
  rw [areComparable_iff] at hcomp
  have hxa : x ≤ a := hcomp.elim id fun h ↦
    False.elim (hx.not_ge (hf.nonneg_map_a.trans (hf.monotone h)))
  exact lt_of_le_of_ne hxa fun hEq ↦ hx.not_ge (hEq ▸ hf.nonneg_map_a)

private lemma IsIncTwoUninormGen.a_le_of_map_a_le {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : f a ≤ f x) : a ≤ x := by
  rcases hx.eq_or_lt with hEq | hlt
  · exact (hf.injective hEq).le
  · have hcomp := hf.cond_iv_top le_rfl hlt
    rw [areComparable_iff] at hcomp
    exact hcomp.elim id fun h ↦ False.elim (hlt.not_ge (hf.monotone h))

private lemma IsIncTwoUninormGen.le_a_of_apply_le_of_not_mem {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hxa : f x ≤ f a) (hxI : x ∉ incompSet a) :
    x ≤ a := by
  rw [not_mem_incompSet_iff_areComparable] at hxI
  exact le_of_apply_le_of_areComparable hf.injective hf.monotone hxI hxa

private lemma IsIncTwoUninormGen.le_of_map_a_lt_apply_le {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f a < f x) (hxy : f x ≤ f y) :
    x ≤ y := by
  rcases hxy.eq_or_lt with hEq | hlt
  · exact (hf.injective hEq).le
  · exact le_of_apply_le_of_areComparable hf.injective hf.monotone (hf.cond_iv_top hx.le hlt) hxy

private lemma IsIncTwoUninormGen.nonpos_sum_mem {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x ≤ 0) (hy : f y ≤ 0) :
    f x + f y ∈ Set.range f ∪ Set.Iio (f ⊥) := by
  have hmem := hf.cond_i (Or.inr ⟨hx, hy⟩)
  rwa [min_eq_left ((add_nonpos hx hy).trans hf.nonneg_map_a)] at hmem

private lemma IsIncTwoUninormGen.nonneg_sum_mem_range {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx0 : 0 ≤ f x) (hxa : f x ≤ f a)
    (hy0 : 0 ≤ f y) (hya : f y ≤ f a) (hxy : f x + f y ≤ f a) :
    f x + f y ∈ Set.range f := by
  have hmem := hf.cond_i (Or.inl ⟨hx0, hxa, hy0, hya⟩); rw [min_eq_left hxy] at hmem
  exact hmem.elim id fun hlt ↦ (hlt.not_ge (hf.map_bot_nonpos.trans (add_nonneg hx0 hy0))).elim

private lemma IsIncTwoUninormGen.mem_incIncompImage_of_incomp {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L}
    (hxI : x ∈ incompSet a) (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) :
    f x ∈ incIncompImage f a := by
  have hxpos : 0 < f x := lt_of_le_of_ne hx0 fun hEq ↦
    (mem_incompSet_iff.mp hxI).1 ((hf.injective (hEq.symm.trans hf.map_e₁.symm)) ▸ hf.e₁_le_a)
  have hxlt : f x < f a := lt_of_le_of_ne hxa fun hEq ↦
    not_mem_incompSet_self a ((hf.injective hEq) ▸ hxI)
  exact (mem_incIncompImage_of_inj hf.injective).mpr ⟨hxI, hxpos, hxlt⟩

private lemma IsIncTwoUninormGen.eval_incomp_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hxI : x ∈ incompSet a) (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hy0 : 0 ≤ f y) (hya : f y ≤ f a) :
    incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_branch_a hf.injective hf.nonneg_map_a
    (Or.inr (Or.inr (Or.inr ⟨hf.mem_incIncompImage_of_incomp hxI hx0 hxa, hy0, hya⟩)))

private lemma IsIncTwoUninormGen.eval_nonneg_incomp {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hyI : y ∈ incompSet a) (hy0 : 0 ≤ f y) (hya : f y ≤ f a) :
    incTwoUninorm f a e₂ x y = a := by
  rw [incTwoUninorm_comm]; exact hf.eval_incomp_nonneg hyI hy0 hya hx0 hxa

private lemma IsIncTwoUninormGen.eval_neg_pos {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x < 0) (hy : 0 < f y) :
    incTwoUninorm f a e₂ x y = x :=
  incTwoUninorm_of_neg_pos hf.injective hf.nonneg_map_a hf.map_a_le_map_e₂ hx hy

private lemma IsIncTwoUninormGen.eval_pos_neg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : 0 < f x) (hy : f y < 0) :
    incTwoUninorm f a e₂ x y = y :=
  incTwoUninorm_of_pos_neg hf.injective hf.nonneg_map_a hf.map_a_le_map_e₂ hx hy

private lemma IsIncTwoUninormGen.eval_gt_a_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f a < f x) (hy0 : 0 ≤ f y)
    (hya : f y ≤ f a) : incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_gt_a_of_nonneg hf.injective hf.nonneg_map_a hx hy0 hya

private lemma IsIncTwoUninormGen.eval_nonneg_gt_a {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx0 : 0 ≤ f x) (hxa : f x ≤ f a)
    (hy : f a < f y) : incTwoUninorm f a e₂ x y = a :=
  incTwoUninorm_of_nonneg_of_gt_a hf.injective hf.nonneg_map_a hx0 hxa hy

private lemma IsIncTwoUninormGen.neutral_left_of_le {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : x ≤ a) :
    incTwoUninorm f a e₂ e₁ x = x := by
  have hxa : f x ≤ f a := hf.monotone hx
  by_cases hx0 : f x ≤ 0
  · rw [incTwoUninorm_of_nonpos hf.map_e₁.le hx0, hf.map_e₁, zero_add,
      incPseudoInv_apply hf.injective]
  · rw [not_le] at hx0
    rw [incTwoUninorm_of_nonneg_le hf.nonneg_map_a hf.map_e₁.ge (hf.monotone hf.e₁_le_a)
        hx0.le hxa (not_mem_incompSet_of_le hf.e₁_le_a) (not_mem_incompSet_of_le hx),
      hf.map_e₁, zero_add, min_eq_left hxa, incPseudoInv_apply hf.injective]

private lemma IsIncTwoUninormGen.neutral_left_of_ge {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : a ≤ x) :
    incTwoUninorm f a e₂ e₂ x = x := by
  rcases hf.a_lt_e₂_or_top with hlt | rfl
  · have hae₂ : f a < f e₂ := hf.strictMono hlt
    rcases hx.eq_or_lt with rfl | hax
    · exact hf.eval_gt_a_nonneg hae₂ hf.nonneg_map_a le_rfl
    · have hfax : f a < f x := hf.strictMono hax
      by_cases hxe₂ : f x ≤ f e₂
      · rw [incTwoUninorm_of_gt_a_le_e₂ hf.nonneg_map_a hae₂ le_rfl hfax hxe₂,
          min_eq_right hxe₂, incPseudoInv_apply hf.injective]
      · rw [not_le] at hxe₂
        rw [incTwoUninorm_of_branch_max hf.nonneg_map_a hae₂.le
            (Or.inr (Or.inr ⟨hae₂, le_rfl, hxe₂⟩)),
          max_eq_right hxe₂.le, incPseudoInv_apply hf.injective]
  · have hxt : x = ⊤ := top_le_iff.mp hx; have he₂t : e₂ = ⊤ := top_le_iff.mp hf.a_le_e₂
    subst hxt he₂t
    rw [incTwoUninorm_of_nonneg_le hf.nonneg_map_a hf.nonneg_map_a le_rfl
      hf.nonneg_map_a le_rfl (not_mem_incompSet_top ⊤) (not_mem_incompSet_top ⊤),
      min_eq_right (le_add_of_nonneg_right hf.nonneg_map_a), incPseudoInv_apply hf.injective]

private lemma IsIncTwoUninormGen.eval_e₁_eq {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) (x : L) :
    incTwoUninorm f a e₂ e₁ x = (by classical exact if x ≤ a then x else a) := by
  classical
  split_ifs with hx
  · exact hf.neutral_left_of_le hx
  · have hxpos : 0 < f x := by
      by_contra hle; rw [not_lt] at hle
      rcases hle.eq_or_lt with h0 | hneg
      · exact hx ((hf.injective (h0.trans hf.map_e₁.symm)) ▸ hf.e₁_le_a)
      · exact hx (hf.lt_a_of_apply_neg hneg).le
    by_cases hxa : f x ≤ f a
    · have hxI : x ∈ incompSet a := by
        by_contra hnot; exact hx (hf.le_a_of_apply_le_of_not_mem hxa hnot)
      exact hf.eval_nonneg_incomp hf.map_e₁.ge (hf.monotone hf.e₁_le_a) hxI hxpos.le hxa
    · rw [not_le] at hxa
      exact hf.eval_nonneg_gt_a hf.map_e₁.ge (hf.monotone hf.e₁_le_a) hxa

private lemma IsIncTwoUninormGen.apply_nonpos_eval {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x ≤ 0) (hy : f y ≤ 0) :
    f (incTwoUninorm f a e₂ x y) ≤ 0 ∧
      (f x + f y ∈ Set.range f → f (incTwoUninorm f a e₂ x y) = f x + f y) ∧
      (f x + f y < f ⊥ → incTwoUninorm f a e₂ x y = ⊥) := by
  rw [incTwoUninorm_of_nonpos hx hy]
  rcases hf.nonpos_sum_mem hx hy with hr | hlt
  · have hEq : f (incPseudoInv f (f x + f y)) = f x + f y := apply_incPseudoInv hr
    exact ⟨by rw [hEq]; exact add_nonpos hx hy, fun _ ↦ hEq,
      fun hbot ↦ False.elim (hbot.not_ge (hEq ▸ hf.monotone bot_le))⟩
  · have hbot : incPseudoInv f (f x + f y) = ⊥ := incPseudoInv_of_lt_bot hf.monotone hlt
    exact ⟨by rw [hbot]; exact hf.map_bot_nonpos,
      fun ⟨z, hz⟩ ↦ False.elim (hlt.not_ge (hz ▸ hf.monotone bot_le)), fun _ ↦ hbot⟩

private lemma IsIncTwoUninormGen.apply_neg_eval {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x < 0) (hy : f y ≤ 0) :
    f (incTwoUninorm f a e₂ x y) < 0 := by
  have h := hf.apply_nonpos_eval hx.le hy
  rcases hf.nonpos_sum_mem hx.le hy with hr | hlt
  · rw [h.2.1 hr]; exact lt_of_le_of_lt (add_le_add le_rfl hy) (by simpa using hx)
  · rw [h.2.2 hlt]; exact lt_of_le_of_lt (hf.monotone bot_le) hx

private lemma IsIncTwoUninormGen.eval_bot_nonpos {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : f x ≤ 0) :
    incTwoUninorm f a e₂ ⊥ x = ⊥ := by
  rw [incTwoUninorm_of_nonpos hf.map_bot_nonpos hx]
  have hle : f ⊥ + f x ≤ f ⊥ := (add_le_add le_rfl hx).trans_eq (add_zero _)
  rcases hle.eq_or_lt with hEq | hlt
  · rw [hEq, incPseudoInv_apply hf.injective]
  · exact incPseudoInv_of_lt_bot hf.monotone hlt

private lemma IsIncTwoUninormGen.eval_neg_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x < 0) (hy : 0 ≤ f y) :
    incTwoUninorm f a e₂ x y = x := by
  rcases hy.eq_or_lt with hy0 | hypos
  · rw [hf.injective (hy0.symm.trans hf.map_e₁.symm), incTwoUninorm_comm,
      hf.neutral_left_of_le (hf.lt_a_of_apply_neg hx).le]
  · exact hf.eval_neg_pos hx hypos

private lemma IsIncTwoUninormGen.nonneg_eval_props {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hy0 : 0 ≤ f y) (hya : f y ≤ f a)
    (hxI : x ∉ incompSet a) (hyI : y ∉ incompSet a) :
    incTwoUninorm f a e₂ x y ∉ incompSet a ∧ 0 ≤ f (incTwoUninorm f a e₂ x y) ∧
      f (incTwoUninorm f a e₂ x y) ≤ f a ∧
      f (incTwoUninorm f a e₂ x y) = min (f x + f y) (f a) := by
  rw [incTwoUninorm_of_nonneg_le hf.nonneg_map_a hx0 hxa hy0 hya hxI hyI]
  by_cases hsum : f a ≤ f x + f y
  · rw [min_eq_right hsum, incPseudoInv_apply hf.injective]
    exact ⟨not_mem_incompSet_self a, hf.nonneg_map_a, le_rfl, rfl⟩
  · rw [not_le] at hsum
    have hr := hf.nonneg_sum_mem_range hx0 hxa hy0 hya hsum.le; rw [min_eq_left hsum.le]
    have hfEq : f (incPseudoInv f (f x + f y)) = f x + f y := apply_incPseudoInv hr
    have hnotI : incPseudoInv f (f x + f y) ∉ incompSet a := by
      rcases hx0.eq_or_lt with hxEq | hxp
      · rw [← hxEq, zero_add, incPseudoInv_apply hf.injective]; exact hyI
      · rcases hy0.eq_or_lt with hyEq | hyp
        · rw [← hyEq, add_zero, incPseudoInv_apply hf.injective]; exact hxI
        · have hxa_lt : f x < f a := lt_of_le_of_ne hxa fun hEq ↦
            hsum.not_ge (hEq ▸ le_add_of_nonneg_right hy0)
          have hya_lt : f y < f a := lt_of_le_of_ne hya fun hEq ↦
            hsum.not_ge (hEq ▸ le_add_of_nonneg_left hx0)
          rw [not_mem_incompSet_iff_areComparable]
          exact hf.cond_v hxp hxa_lt hyp hya_lt hr (EReal.add_pos hxp hyp) hsum.le
    exact ⟨hnotI, by rw [hfEq]; exact add_nonneg hx0 hy0, by rw [hfEq]; exact hsum.le, hfEq⟩

private lemma IsIncTwoUninormGen.eval_gt_a_formula {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : f a < f x) (hy : f a < f y) :
    f (incTwoUninorm f a e₂ x y) =
      (if f e₂ < max (f x) (f y) then max (f x) (f y) else min (f x) (f y)) ∧
      (incTwoUninorm f a e₂ x y = x ∨ incTwoUninorm f a e₂ x y = y) ∧
      f a < f (incTwoUninorm f a e₂ x y) := by
  by_cases hmax : f e₂ < max (f x) (f y)
  · have hb : (f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
        (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) := by
      rcases lt_max_iff.mp hmax with hx2 | hy2
      · by_cases hy2' : f e₂ < f y
        · exact Or.inl ⟨hx2, hy2'⟩
        · exact Or.inr (Or.inl ⟨hx2, hy, not_lt.mp hy2'⟩)
      · by_cases hx2' : f e₂ < f x
        · exact Or.inl ⟨hx2', hy2⟩
        · exact Or.inr (Or.inr ⟨hx, not_lt.mp hx2', hy2⟩)
    have hU := incTwoUninorm_of_branch_max hf.nonneg_map_a hf.map_a_le_map_e₂ hb
    rw [ite_eq_left hmax]
    rcases le_total (f x) (f y) with hxy | hyx
    · have hUy : incTwoUninorm f a e₂ x y = y := by
        rw [hU, max_eq_right hxy, incPseudoInv_apply hf.injective]
      exact ⟨by rw [hUy, max_eq_right hxy], Or.inr hUy, by rw [hUy]; exact hy⟩
    · have hUx : incTwoUninorm f a e₂ x y = x := by
        rw [hU, max_eq_left hyx, incPseudoInv_apply hf.injective]
      exact ⟨by rw [hUx, max_eq_left hyx], Or.inl hUx, by rw [hUx]; exact hx⟩
  · rw [not_lt] at hmax; have hle := max_le_iff.mp hmax
    have hU := incTwoUninorm_of_gt_a_le_e₂ hf.nonneg_map_a hx hle.1 hy hle.2
    rw [ite_eq_right (not_lt.mpr hmax)]
    rcases le_total (f x) (f y) with hxy | hyx
    · have hUx : incTwoUninorm f a e₂ x y = x := by
        rw [hU, min_eq_left hxy, incPseudoInv_apply hf.injective]
      exact ⟨by rw [hUx, min_eq_left hxy], Or.inl hUx, by rw [hUx]; exact hx⟩
    · have hUy : incTwoUninorm f a e₂ x y = y := by
        rw [hU, min_eq_right hyx, incPseudoInv_apply hf.injective]
      exact ⟨by rw [hUy, min_eq_right hyx], Or.inr hUy, by rw [hUy]; exact hy⟩

private lemma IsIncTwoUninormGen.eval_nonneg_le_a_closed {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L}
    (hx0 : 0 ≤ f x) (hxa : f x ≤ f a) (hy0 : 0 ≤ f y) (hya : f y ≤ f a) :
    0 ≤ f (incTwoUninorm f a e₂ x y) ∧ f (incTwoUninorm f a e₂ x y) ≤ f a := by
  by_cases hxI : x ∈ incompSet a
  · rw [hf.eval_incomp_nonneg hxI hx0 hxa hy0 hya]; exact ⟨hf.nonneg_map_a, le_rfl⟩
  · by_cases hyI : y ∈ incompSet a
    · rw [hf.eval_nonneg_incomp hx0 hxa hyI hy0 hya]; exact ⟨hf.nonneg_map_a, le_rfl⟩
    · have h := hf.nonneg_eval_props hx0 hxa hy0 hya hxI hyI; exact ⟨h.2.1, h.2.2.1⟩

private lemma IsIncTwoUninormGen.eval_nonneg_closed {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (hx : 0 ≤ f x) (hy : 0 ≤ f y) :
    0 ≤ f (incTwoUninorm f a e₂ x y) := by
  rcases le_or_gt (f x) (f a) with hxa | hax <;> rcases le_or_gt (f y) (f a) with hya | hay
  · exact (hf.eval_nonneg_le_a_closed hx hxa hy hya).1
  · rw [hf.eval_nonneg_gt_a hx hxa hay]; exact hf.nonneg_map_a
  · rw [hf.eval_gt_a_nonneg hax hy hya]; exact hf.nonneg_map_a
  · exact hf.nonneg_map_a.trans (hf.eval_gt_a_formula hax hay).2.2.le

private lemma IsIncTwoUninormGen.eval_a_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x : L} (hx : 0 ≤ f x) :
    incTwoUninorm f a e₂ a x = a := by
  rcases le_or_gt (f x) (f a) with hxa | hax
  · by_cases hxI : x ∈ incompSet a
    · exact hf.eval_nonneg_incomp hf.nonneg_map_a le_rfl hxI hx hxa
    · rw [incTwoUninorm_of_nonneg_le hf.nonneg_map_a hf.nonneg_map_a le_rfl hx hxa
        (not_mem_incompSet_self a) hxI,
        min_eq_right (le_add_of_nonneg_right hx), incPseudoInv_apply hf.injective]
  · exact hf.eval_nonneg_gt_a hf.nonneg_map_a le_rfl hax

private lemma IsIncTwoUninormGen.mono_left_of_neg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L} (hxy : x ≤ y) (hz : f z < 0) :
    incTwoUninorm f a e₂ x z ≤ incTwoUninorm f a e₂ y z := by
  have hfxy : f x ≤ f y := hf.monotone hxy
  rcases le_or_gt (f y) 0 with hy0 | hy0
  · have hx0 : f x ≤ 0 := hfxy.trans hy0
    have hpx := hf.apply_nonpos_eval hx0 hz.le; have hpy := hf.apply_nonpos_eval hy0 hz.le
    rcases hf.nonpos_sum_mem hx0 hz.le with hrx | hltx
    · have hsum_le : f x + f z ≤ f y + f z := add_le_add hfxy le_rfl
      have hry : f y + f z ∈ Set.range f := by
        rcases hf.nonpos_sum_mem hy0 hz.le with hr | hlt
        · exact hr
        · rcases hrx with ⟨w, hw⟩
          exact False.elim (hlt.not_ge ((hf.monotone bot_le).trans (hw ▸ hsum_le)))
      have hfxz : f (incTwoUninorm f a e₂ x z) = f x + f z := hpx.2.1 hrx
      have hfyz : f (incTwoUninorm f a e₂ y z) = f y + f z := hpy.2.1 hry
      have hcomp : AreComparable (incTwoUninorm f a e₂ x z) (incTwoUninorm f a e₂ y z) := by
        refine hf.cond_ii' (Or.inl ⟨hpx.1, hpy.1⟩) ⟨z, ?_, ?_⟩
        · rw [hfxz]; exact IsSummand.add_right_of_nonpos ⟨x, rfl⟩ ⟨z, rfl⟩ hrx hx0 hz
        · rw [hfyz]; exact IsSummand.add_right_of_nonpos ⟨y, rfl⟩ ⟨z, rfl⟩ hry hy0 hz
      exact le_of_apply_le_of_areComparable hf.injective hf.monotone hcomp
        (by rw [hfxz, hfyz]; exact hsum_le)
    · rw [hpx.2.2 hltx]; exact bot_le
  · rw [hf.eval_pos_neg hy0 hz]
    rcases le_or_gt (f x) 0 with hx0 | hx0
    · have hpx := hf.apply_nonpos_eval hx0 hz.le
      rcases hf.nonpos_sum_mem hx0 hz.le with hrx | hltx
      · have hfxz : f (incTwoUninorm f a e₂ x z) = f x + f z := hpx.2.1 hrx
        have hcomp : AreComparable (incTwoUninorm f a e₂ x z) z := by
          refine hf.cond_ii' (Or.inl ⟨hpx.1, hz.le⟩) ⟨z, ?_, ?_⟩
          · rw [hfxz]; exact IsSummand.add_right_of_nonpos ⟨x, rfl⟩ ⟨z, rfl⟩ hrx hx0 hz
          · exact isSummand_self hf.zero_mem_range ⟨z, rfl⟩ hz.ne
        refine le_of_apply_le_of_areComparable hf.injective hf.monotone hcomp ?_
        rw [hfxz]; exact (add_le_add hx0 le_rfl).trans (zero_add _).le
      · rw [hpx.2.2 hltx]; exact bot_le
    · rw [hf.eval_pos_neg hx0 hz]

private lemma IsIncTwoUninormGen.mono_left_of_pos_le_a {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L}
    (hxy : x ≤ y) (hz0 : 0 < f z) (hza : f z ≤ f a) :
    incTwoUninorm f a e₂ x z ≤ incTwoUninorm f a e₂ y z := by
  have hfxy : f x ≤ f y := hf.monotone hxy
  rcases lt_or_ge (f y) 0 with hy0 | hy0
  · rw [hf.eval_neg_pos (hfxy.trans_lt hy0) hz0, hf.eval_neg_pos hy0 hz0]; exact hxy
  · by_cases hzI : z ∈ incompSet a
    · have hUy : incTwoUninorm f a e₂ y z = a := by
        rcases le_or_gt (f y) (f a) with hya | hay
        · exact hf.eval_nonneg_incomp hy0 hya hzI hz0.le hza
        · exact hf.eval_gt_a_nonneg hay hz0.le hza
      rw [hUy]; rcases lt_or_ge (f x) 0 with hx0 | hx0
      · rw [hf.eval_neg_pos hx0 hz0]; exact (hf.lt_a_of_apply_neg hx0).le
      · rcases le_or_gt (f x) (f a) with hxa | hax
        · rw [hf.eval_nonneg_incomp hx0 hxa hzI hz0.le hza]
        · rw [hf.eval_gt_a_nonneg hax hz0.le hza]
    · have hza_ord : z ≤ a := hf.le_a_of_apply_le_of_not_mem hza hzI
      rcases lt_or_ge (f x) 0 with hx0 | hx0
      · rw [hf.eval_neg_pos hx0 hz0]
        rcases hy0.eq_or_lt with hyEq | hypos
        · have hye : y = e₁ := hf.injective (hyEq.symm.trans hf.map_e₁.symm)
          have hxe₁ : x < e₁ := lt_of_le_of_ne (hye ▸ hxy) fun hEq ↦ hx0.ne (hEq ▸ hf.map_e₁)
          rw [hye, hf.neutral_left_of_le hza_ord]
          exact le_of_apply_le_of_areComparable hf.injective hf.monotone
            (hf.cond_iii hx0 hz0 hza hxe₁) (hx0.trans hz0).le
        · rcases le_or_gt (f y) (f a) with hya | hay
          · by_cases hyI : y ∈ incompSet a
            · rw [hf.eval_incomp_nonneg hyI hy0 hya hz0.le hza]; exact (hf.lt_a_of_apply_neg hx0).le
            · have hp := hf.nonneg_eval_props hy0 hya hz0.le hza hyI hzI
              by_cases hsum : f a ≤ f y + f z
              · rw [hf.injective (hp.2.2.2.trans (min_eq_right hsum))]
                exact (hf.lt_a_of_apply_neg hx0).le
              · rw [not_le] at hsum
                have hr := hf.nonneg_sum_mem_range hy0 hya hz0.le hza hsum.le
                have hfyz : f (incTwoUninorm f a e₂ y z) = f y + f z :=
                  hp.2.2.2.trans (min_eq_left hsum.le)
                have hcomp : AreComparable y (incTwoUninorm f a e₂ y z) := by
                  refine hf.cond_ii' (Or.inr ⟨hy0, hya, hp.2.1, hp.2.2.1, hyI, hp.1⟩) ⟨y, ?_, ?_⟩
                  · exact isSummand_self hf.zero_mem_range ⟨y, rfl⟩ hypos.ne'
                  · rw [hfyz]; exact IsSummand.add_left ⟨y, rfl⟩ ⟨z, rfl⟩ hr hypos hz0
                exact hxy.trans (le_of_apply_le_of_areComparable hf.injective hf.monotone hcomp
                  (by rw [hfyz]; exact le_add_of_nonneg_right hz0.le))
          · rw [hf.eval_gt_a_nonneg hay hz0.le hza]; exact (hf.lt_a_of_apply_neg hx0).le
      · rcases le_or_gt (f y) (f a) with hya | hay
        · have hxa : f x ≤ f a := hfxy.trans hya
          by_cases hxI : x ∈ incompSet a
          · have hyI : y ∈ incompSet a :=
              mem_incompSet_of_le_of_apply_le hf.injective hf.monotone hxy hya hxI
            rw [hf.eval_incomp_nonneg hxI hx0 hxa hz0.le hza,
              hf.eval_incomp_nonneg hyI hy0 hya hz0.le hza]
          · by_cases hyI : y ∈ incompSet a
            · have hpx := hf.nonneg_eval_props hx0 hxa hz0.le hza hxI hzI
              rw [hf.eval_incomp_nonneg hyI hy0 hya hz0.le hza]
              exact hf.le_a_of_apply_le_of_not_mem hpx.2.2.1 hpx.1
            · have hpx := hf.nonneg_eval_props hx0 hxa hz0.le hza hxI hzI
              have hpy := hf.nonneg_eval_props hy0 hya hz0.le hza hyI hzI
              by_cases hsumy : f a ≤ f y + f z
              · rw [hf.injective (hpy.2.2.2.trans (min_eq_right hsumy))]
                exact hf.le_a_of_apply_le_of_not_mem hpx.2.2.1 hpx.1
              · rw [not_le] at hsumy
                have hsumx : f x + f z < f a := lt_of_le_of_lt (add_le_add hfxy le_rfl) hsumy
                have hrx := hf.nonneg_sum_mem_range hx0 hxa hz0.le hza hsumx.le
                have hry := hf.nonneg_sum_mem_range hy0 hya hz0.le hza hsumy.le
                have hfxz : f (incTwoUninorm f a e₂ x z) = f x + f z :=
                  hpx.2.2.2.trans (min_eq_left hsumx.le)
                have hfyz : f (incTwoUninorm f a e₂ y z) = f y + f z :=
                  hpy.2.2.2.trans (min_eq_left hsumy.le)
                have hcomp : AreComparable (incTwoUninorm f a e₂ x z)
                    (incTwoUninorm f a e₂ y z) := by
                  refine hf.cond_ii' (Or.inr ⟨hpx.2.1, hpx.2.2.1, hpy.2.1, hpy.2.2.1,
                    hpx.1, hpy.1⟩) ⟨z, ?_, ?_⟩
                  · rw [hfxz]; exact IsSummand.add_right_of_nonneg ⟨x, rfl⟩ ⟨z, rfl⟩ hrx hx0 hz0
                  · rw [hfyz]; exact IsSummand.add_right_of_nonneg ⟨y, rfl⟩ ⟨z, rfl⟩ hry hy0 hz0
                exact le_of_apply_le_of_areComparable hf.injective hf.monotone hcomp
                  (by rw [hfxz, hfyz]; exact add_le_add hfxy le_rfl)
        · rw [hf.eval_gt_a_nonneg hay hz0.le hza]
          rcases le_or_gt (f x) (f a) with hxa | hax
          · by_cases hxI : x ∈ incompSet a
            · rw [hf.eval_incomp_nonneg hxI hx0 hxa hz0.le hza]
            · have hpx' := hf.nonneg_eval_props hx0 hxa hz0.le hza hxI hzI
              exact hf.le_a_of_apply_le_of_not_mem hpx'.2.2.1 hpx'.1
          · rw [hf.eval_gt_a_nonneg hax hz0.le hza]

private lemma IsIncTwoUninormGen.mono_left_of_gt_a {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L} (hxy : x ≤ y) (hz : f a < f z) :
    incTwoUninorm f a e₂ x z ≤ incTwoUninorm f a e₂ y z := by
  have hfxy : f x ≤ f y := hf.monotone hxy; have hzpos : 0 < f z := hf.nonneg_map_a.trans_lt hz
  rcases lt_or_ge (f y) 0 with hy0 | hy0
  · rw [hf.eval_neg_pos (hfxy.trans_lt hy0) hzpos, hf.eval_neg_pos hy0 hzpos]; exact hxy
  · rcases le_or_gt (f y) (f a) with hya | hay
    · rw [hf.eval_nonneg_gt_a hy0 hya hz]
      rcases lt_or_ge (f x) 0 with hx0 | hx0
      · rw [hf.eval_neg_pos hx0 hzpos]; exact (hf.lt_a_of_apply_neg hx0).le
      · rw [hf.eval_nonneg_gt_a hx0 (hfxy.trans hya) hz]
    · have hUy := hf.eval_gt_a_formula hay hz
      rcases lt_or_ge (f x) 0 with hx0 | hx0
      · rw [hf.eval_neg_pos hx0 hzpos]
        rcases hUy.2.1 with hU | hU
        · rw [hU]; exact hxy
        · rw [hU]; exact le_of_apply_le_of_areComparable hf.injective hf.monotone
            (hf.cond_iv_mix hx0 hz.le) (hx0.trans hzpos).le
      · rcases le_or_gt (f x) (f a) with hxa | hax
        · rw [hf.eval_nonneg_gt_a hx0 hxa hz]
          rcases hUy.2.1 with hU | hU
          · rw [hU]; exact hf.a_le_of_map_a_le hay.le
          · rw [hU]; exact hf.a_le_of_map_a_le hz.le
        · have hUx := hf.eval_gt_a_formula hax hz
          have hf_le : f (incTwoUninorm f a e₂ x z) ≤ f (incTwoUninorm f a e₂ y z) := by
            rw [hUx.1, hUy.1]
            by_cases hx2 : f e₂ < max (f x) (f z)
            · have hy2 : f e₂ < max (f y) (f z) := lt_of_lt_of_le hx2 (max_le_max hfxy le_rfl)
              rw [ite_eq_left hx2, ite_eq_left hy2]; exact max_le_max hfxy le_rfl
            · by_cases hy2 : f e₂ < max (f y) (f z)
              · rw [ite_eq_right hx2, ite_eq_left hy2]
                exact (min_le_max.trans (not_lt.mp hx2)).trans hy2.le
              · rw [ite_eq_right hx2, ite_eq_right hy2]; exact min_le_min hfxy le_rfl
          exact hf.le_of_map_a_lt_apply_le hUx.2.2 hf_le

private lemma IsIncTwoUninormGen.mono_left {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y : L} (z : L) (hxy : x ≤ y) :
    incTwoUninorm f a e₂ x z ≤ incTwoUninorm f a e₂ y z := by
  classical
  rcases lt_trichotomy (f z) 0 with hz | hz | hz
  · exact hf.mono_left_of_neg hxy hz
  · have hze : z = e₁ := hf.injective (hz.trans hf.map_e₁.symm)
    rw [hze, incTwoUninorm_comm _ _ _ x e₁, incTwoUninorm_comm _ _ _ y e₁,
      hf.eval_e₁_eq x, hf.eval_e₁_eq y]
    split_ifs with hx hy hy
    · exact hxy
    · exact hx
    · exact False.elim (hx (hxy.trans hy))
    · exact le_rfl
  · rcases le_or_gt (f z) (f a) with hza | haz
    · exact hf.mono_left_of_pos_le_a hxy hz hza
    · exact hf.mono_left_of_gt_a hxy haz

private lemma IsIncTwoUninormGen.assoc_neg_neg_neg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L} (hx : f x ≤ 0) (hy : f y ≤ 0) (hz : f z ≤ 0) :
    incTwoUninorm f a e₂ (incTwoUninorm f a e₂ x y) z =
      incTwoUninorm f a e₂ x (incTwoUninorm f a e₂ y z) := by
  have hpxy := hf.apply_nonpos_eval hx hy
  have hpyz := hf.apply_nonpos_eval hy hz
  rcases hf.nonpos_sum_mem hx hy with hrxy | hltxy
  · rcases hf.nonpos_sum_mem hy hz with hryz | hltyz
    · rw [incTwoUninorm_of_nonpos hpxy.1 hz, incTwoUninorm_of_nonpos hx hpyz.1,
        hpxy.2.1 hrxy, hpyz.2.1 hryz, add_assoc]
    · have hsum_lt : f (incTwoUninorm f a e₂ x y) + f z < f ⊥ := by
        rw [hpxy.2.1 hrxy, add_assoc]
        exact ((add_le_add hx le_rfl).trans_eq (zero_add _)).trans_lt hltyz
      rw [hpyz.2.2 hltyz, incTwoUninorm_comm _ _ _ x ⊥, hf.eval_bot_nonpos hx,
        incTwoUninorm_of_nonpos hpxy.1 hz, incPseudoInv_of_lt_bot hf.monotone hsum_lt]
  · rw [hpxy.2.2 hltxy, hf.eval_bot_nonpos hz]
    rcases hf.nonpos_sum_mem hy hz with hryz | hltyz
    · have hsum_lt : f x + f (incTwoUninorm f a e₂ y z) < f ⊥ := by
        rw [hpyz.2.1 hryz, ← add_assoc]
        exact ((add_le_add le_rfl hz).trans_eq (add_zero _)).trans_lt hltxy
      rw [incTwoUninorm_of_nonpos hx hpyz.1, incPseudoInv_of_lt_bot hf.monotone hsum_lt]
    · rw [hpyz.2.2 hltyz, incTwoUninorm_comm _ _ _ x ⊥, hf.eval_bot_nonpos hx]

private lemma IsIncTwoUninormGen.assoc_neg_neg_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L} (hx : f x < 0) (hy : f y < 0) (hz : 0 ≤ f z) :
    incTwoUninorm f a e₂ (incTwoUninorm f a e₂ x y) z =
      incTwoUninorm f a e₂ x (incTwoUninorm f a e₂ y z) := by
  rw [hf.eval_neg_nonneg hy hz, hf.eval_neg_nonneg (hf.apply_neg_eval hx hy.le) hz]

private lemma IsIncTwoUninormGen.assoc_neg_nonneg_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L} (hx : f x < 0) (hy : 0 ≤ f y) (hz : 0 ≤ f z) :
    incTwoUninorm f a e₂ (incTwoUninorm f a e₂ x y) z =
      incTwoUninorm f a e₂ x (incTwoUninorm f a e₂ y z) := by
  rw [hf.eval_neg_nonneg hx hy, hf.eval_neg_nonneg hx hz,
    hf.eval_neg_nonneg hx (hf.eval_nonneg_closed hy hz)]

private lemma IsIncTwoUninormGen.assoc_nonneg_nonneg_nonneg {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) {x y z : L}
    (hx : 0 ≤ f x) (hy : 0 ≤ f y) (hz : 0 ≤ f z) :
    incTwoUninorm f a e₂ (incTwoUninorm f a e₂ x y) z =
      incTwoUninorm f a e₂ x (incTwoUninorm f a e₂ y z) := by
  rcases le_or_gt (f x) (f a) with hxa | hax <;>
  rcases le_or_gt (f y) (f a) with hya | hay <;>
  rcases le_or_gt (f z) (f a) with hza | haz
  · by_cases hxI : x ∈ incompSet a
    · have hyz := hf.eval_nonneg_le_a_closed hy hya hz hza
      rw [hf.eval_incomp_nonneg hxI hx hxa hy hya, hf.eval_a_nonneg hz,
        hf.eval_incomp_nonneg hxI hx hxa hyz.1 hyz.2]
    · by_cases hzI : z ∈ incompSet a
      · have hxy := hf.eval_nonneg_le_a_closed hx hxa hy hya
        rw [hf.eval_nonneg_incomp hy hya hzI hz hza, incTwoUninorm_comm _ _ _ x a,
          hf.eval_a_nonneg hx, hf.eval_nonneg_incomp hxy.1 hxy.2 hzI hz hza]
      · by_cases hyI : y ∈ incompSet a
        · rw [hf.eval_nonneg_incomp hx hxa hyI hy hya, hf.eval_a_nonneg hz,
            hf.eval_incomp_nonneg hyI hy hya hz hza, incTwoUninorm_comm _ _ _ x a,
            hf.eval_a_nonneg hx]
        · have hxy := hf.nonneg_eval_props hx hxa hy hya hxI hyI
          have hyz := hf.nonneg_eval_props hy hya hz hza hyI hzI
          have hL := hf.nonneg_eval_props hxy.2.1 hxy.2.2.1 hz hza hxy.1 hzI
          have hR := hf.nonneg_eval_props hx hxa hyz.2.1 hyz.2.2.1 hxI hyz.1
          apply hf.injective
          rw [hL.2.2.2, hxy.2.2.2, hR.2.2.2, hyz.2.2.2,
            ereal_min_add_min_assoc hz, ereal_add_min_assoc hx]
  · have hxy := hf.eval_nonneg_le_a_closed hx hxa hy hya
    rw [hf.eval_nonneg_gt_a hxy.1 hxy.2 haz, hf.eval_nonneg_gt_a hy hya haz,
      incTwoUninorm_comm _ _ _ x a, hf.eval_a_nonneg hx]
  · rw [hf.eval_nonneg_gt_a hx hxa hay, hf.eval_a_nonneg hz,
      hf.eval_gt_a_nonneg hay hz hza, incTwoUninorm_comm _ _ _ x a, hf.eval_a_nonneg hx]
  · have hyz := hf.eval_gt_a_formula hay haz
    rw [hf.eval_nonneg_gt_a hx hxa hay, hf.eval_a_nonneg hz,
      hf.eval_nonneg_gt_a hx hxa hyz.2.2]
  · have hyz := hf.eval_nonneg_le_a_closed hy hya hz hza
    rw [hf.eval_gt_a_nonneg hax hy hya, hf.eval_a_nonneg hz,
      hf.eval_gt_a_nonneg hax hyz.1 hyz.2]
  · rw [hf.eval_gt_a_nonneg hax hy hya, hf.eval_a_nonneg hz,
      hf.eval_nonneg_gt_a hy hya haz, incTwoUninorm_comm _ _ _ x a, hf.eval_a_nonneg hx]
  · have hxy := hf.eval_gt_a_formula hax hay
    rw [hf.eval_gt_a_nonneg hxy.2.2 hz hza, hf.eval_gt_a_nonneg hay hz hza,
      incTwoUninorm_comm _ _ _ x a, hf.eval_a_nonneg hx]
  · have hxy := hf.eval_gt_a_formula hax hay
    have hyz := hf.eval_gt_a_formula hay haz
    have hL := hf.eval_gt_a_formula hxy.2.2 haz
    have hR := hf.eval_gt_a_formula hax hyz.2.2
    apply hf.injective; rw [hL.1, hR.1, hxy.1, hyz.1]
    exact ereal_threshold_op_assoc (f e₂) (f x) (f y) (f z)

private lemma IsIncTwoUninormGen.assoc {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) (x y z : L) :
    incTwoUninorm f a e₂ (incTwoUninorm f a e₂ x y) z =
      incTwoUninorm f a e₂ x (incTwoUninorm f a e₂ y z) := by
  rcases lt_or_ge (f x) 0 with hx | hx <;>
  rcases lt_or_ge (f y) 0 with hy | hy <;>
  rcases lt_or_ge (f z) 0 with hz | hz
  · exact hf.assoc_neg_neg_neg hx.le hy.le hz.le
  · exact hf.assoc_neg_neg_nonneg hx hy hz
  · rw [hf.eval_neg_nonneg hx hy, incTwoUninorm_comm _ _ _ y z, hf.eval_neg_nonneg hz hy]
  · exact hf.assoc_neg_nonneg_nonneg hx hy hz
  · rw [incTwoUninorm_comm _ _ _ (incTwoUninorm f a e₂ x y) z,
      incTwoUninorm_comm _ _ _ x y, incTwoUninorm_comm _ _ _ x (incTwoUninorm f a e₂ y z),
      incTwoUninorm_comm _ _ _ y z]
    exact (hf.assoc_neg_neg_nonneg hz hy hx).symm
  · rw [incTwoUninorm_comm _ _ _ x y, hf.eval_neg_nonneg hy hx, hf.eval_neg_nonneg hy hz,
      incTwoUninorm_comm _ _ _ x y, hf.eval_neg_nonneg hy hx]
  · rw [incTwoUninorm_comm _ _ _ (incTwoUninorm f a e₂ x y) z,
      incTwoUninorm_comm _ _ _ x y, incTwoUninorm_comm _ _ _ x (incTwoUninorm f a e₂ y z),
      incTwoUninorm_comm _ _ _ y z]
    exact (hf.assoc_neg_nonneg_nonneg hz hy hx).symm
  · exact hf.assoc_nonneg_nonneg_nonneg hx hy hz

/-- Every increasing additive generator `f` satisfying `IsIncTwoUninormGen f e₁ a e₂` induces a
2-uninorm `incTwoUninorm f a e₂` with parameters `e₁ ≤ a ≤ e₂`. -/
theorem incTwoUninorm_isTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) :
    IsTwoUninorm (incTwoUninorm f a e₂) e₁ a e₂ := by
  refine ⟨hf.e₁_le_a, hf.a_le_e₂, incTwoUninorm_comm f a e₂, hf.assoc, ?_,
    fun _ hx ↦ hf.neutral_left_of_le hx, fun _ hx ↦ hf.neutral_left_of_ge hx⟩
  intro x₁ x₂ y₁ y₂ hx hy
  calc
    incTwoUninorm f a e₂ x₁ y₁ ≤ incTwoUninorm f a e₂ x₂ y₁ := hf.mono_left y₁ hx
    _ = incTwoUninorm f a e₂ y₁ x₂ := incTwoUninorm_comm f a e₂ x₂ y₁
    _ ≤ incTwoUninorm f a e₂ y₂ x₂ := hf.mono_left x₂ hy
    _ = incTwoUninorm f a e₂ x₂ y₂ := incTwoUninorm_comm f a e₂ y₂ x₂

/-- Every literal increasing additive generator satisfying `e₁ < a` and `a < e₂ ∨ a = ⊤`
induces a 2-uninorm `incTwoUninorm f a e₂` with parameters `e₁ ≤ a ≤ e₂`. -/
theorem incTwoUninorm_isTwoUninorm_of_literal {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsLiteralIncTwoUninormGen f e₁ a e₂) (he₁ : e₁ < a) (he₂ : a < e₂ ∨ a = ⊤) :
    IsTwoUninorm (incTwoUninorm f a e₂) e₁ a e₂ :=
  incTwoUninorm_isTwoUninorm (hf.to_isIncTwoUninormGen he₁ he₂)

end Theorem3_1

/-! ### Boundary counterexamples on the four-element diamond lattice -/

section Counterexamples

private lemma ereal_coe_le_zero_iff {r : ℝ} : ((r : ℝ) : EReal) ≤ 0 ↔ r ≤ 0 :=
  (EReal.coe_zero ▸ EReal.coe_le_coe_iff)

private lemma ereal_zero_lt_coe_iff {r : ℝ} : 0 < ((r : ℝ) : EReal) ↔ 0 < r :=
  (EReal.coe_zero ▸ EReal.coe_lt_coe_iff)

private lemma ereal_zero_le_coe_iff {r : ℝ} : 0 ≤ ((r : ℝ) : EReal) ↔ 0 ≤ r :=
  (EReal.coe_zero ▸ EReal.coe_le_coe_iff)

private lemma ereal_coe_lt_zero_iff {r : ℝ} : ((r : ℝ) : EReal) < 0 ↔ r < 0 :=
  (EReal.coe_zero ▸ EReal.coe_lt_coe_iff)

private lemma diamond_inj_and_mono_of_chain {f : Bool × Bool → EReal}
    (h1 : f (false, false) < f (false, true)) (h2 : f (false, true) < f (true, false))
    (h3 : f (true, false) < f (true, true)) : Function.Injective f ∧ Monotone f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hEq <;> first
      | rfl | exact absurd hEq h1.ne | exact absurd hEq (h1.trans h2).ne
      | exact absurd hEq (h1.trans (h2.trans h3)).ne | exact absurd hEq h2.ne
      | exact absurd hEq (h2.trans h3).ne | exact absurd hEq h3.ne | exact absurd hEq h1.ne'
      | exact absurd hEq (h1.trans h2).ne' | exact absurd hEq (h1.trans (h2.trans h3)).ne'
      | exact absurd hEq h2.ne' | exact absurd hEq (h2.trans h3).ne' | exact absurd hEq h3.ne'
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hle <;> simp_all only [Prod.le_def, Bool.le_iff_imp] <;>
      first | exact le_rfl | exact h1.le | exact (h1.trans h2).le |
        exact (h1.trans (h2.trans h3)).le | exact (h2.trans h3).le | exact h3.le

/-- The literal Theorem 3.1 conditions fail when `e₁ = a` (even when `a < e₂ ∨ a = ⊤`), because
the second clause of condition (iv) becomes vacuous when `f a = 0`. -/
theorem exists_literalIncTwoUninormGen_not_isTwoUninorm_of_e₁_eq_a :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      e₁ = a ∧ (a < e₂ ∨ a = ⊤) ∧
      IsLiteralIncTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (incTwoUninorm f a e₂) e₁ a e₂ := by
  let f : Bool × Bool → EReal
    | (false, false) => ((-2 : ℝ) : EReal) | (false, true) => ((-1 : ℝ) : EReal)
    | (true, false) => ((0 : ℝ) : EReal) | (true, true) => ((1 : ℝ) : EReal)
  obtain ⟨hinj, hmono⟩ := diamond_inj_and_mono_of_chain (f := f)
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hxy_nonpos : ∀ {x y}, ((0 ≤ f x ∧ f x ≤ f (true, false) ∧ 0 ≤ f y ∧
      f y ≤ f (true, false)) ∨ (f x ≤ 0 ∧ f y ≤ 0)) → f x ≤ 0 ∧ f y ≤ 0 := by
    rintro x y (⟨_, hx, _, hy⟩ | hneg)
    · exact ⟨hx, hy⟩
    · exact hneg
  refine ⟨Bool × Bool, inferInstance, inferInstance, f, (true, false), (true, false),
    (true, true), rfl, Or.inl (lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩), ?_, ?_⟩
  · refine ⟨le_rfl, by decide, hinj, hmono, rfl, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x y h; have hxy := hxy_nonpos h
      have hfa0 : f (true, false) = 0 := rfl
      rw [hfa0, min_eq_left (add_nonpos hxy.1 hxy.2)]
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> dsimp only [f] at hxy ⊢
      all_goals
        first
        | exact False.elim (by simp only [ereal_coe_le_zero_iff] at hxy; linarith)
        | (right; rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        | (left; refine ⟨(false, false), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
        | (left; refine ⟨(false, true), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
        | (left; refine ⟨(true, false), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
    · rintro x y h ⟨z, hz₁, hz₂⟩; have hxy := hxy_nonpos h
      have hnx : x ≠ (true, false) := fun hEq ↦ not_isSummand_zero _ _ (hEq ▸ hz₁)
      have hny : y ≠ (true, false) := fun hEq ↦ not_isSummand_zero _ _ (hEq ▸ hz₂)
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩
      all_goals
        first
        | exact absurd (rfl : _ = (true, false)) hnx
        | exact absurd (rfl : _ = (true, false)) hny
        | (dsimp only [f] at hxy; simp only [ereal_coe_le_zero_iff] at hxy; exfalso; linarith)
        | exact AreComparable.refl _
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
    · rintro x ⟨_ | _, _ | _⟩ _ hy0 hya _ <;> dsimp only [f] at hy0 hya <;>
        simp only [ereal_zero_lt_coe_iff, EReal.coe_le_coe_iff] at hy0 hya <;> linarith
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hx hxy <;> dsimp only [f] at hx hxy <;>
        simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at hx hxy <;>
        first | exact Or.inl (by decide) | linarith
    · intro x y _ hfa _; exact False.elim (lt_irrefl (0 : EReal) hfa)
    · rintro ⟨_ | _, _ | _⟩ y hx0 hxa _ _ _ _ _ <;> dsimp only [f] at hx0 hxa <;>
        simp only [ereal_zero_lt_coe_iff, EReal.coe_lt_coe_iff] at hx0 hxa <;> linarith
  · intro hU
    have hmono := hU.mono_left (show (false, true) ≤ (true, true) by decide) (true, false)
    have hL : incTwoUninorm f (true, false) (true, true) (false, true) (true, false) =
        (false, true) := by
      rw [incTwoUninorm_of_nonpos (f := f) (x := (false, true)) (y := (true, false))
          (ereal_coe_le_zero_iff.mpr (by linarith)) le_rfl,
        show f (false, true) + f (true, false) = f (false, true) by dsimp [f]; rw [add_zero]]
      exact incPseudoInv_apply hinj (false, true)
    have hR : incTwoUninorm f (true, false) (true, true) (true, true) (true, false) =
        (true, false) := incTwoUninorm_of_gt_a_of_nonneg (e₂ := (true, true)) hinj
      (le_rfl : 0 ≤ f (true, false)) (EReal.coe_lt_coe_iff.mpr (by linarith)) le_rfl le_rfl
    rw [hL, hR] at hmono; exact absurd hmono (by decide)

/-- The literal Theorem 3.1 conditions fail when `a = e₂` and `a ≠ ⊤` (even when `e₁ < a`),
because pairs `(e₂, x)` with `x > a` fall in the constant-`a` branch of `incTwoUninorm`. -/
theorem exists_literalIncTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂ :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      e₁ < a ∧ a = e₂ ∧ a ≠ ⊤ ∧
      IsLiteralIncTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (incTwoUninorm f a e₂) e₁ a e₂ := by
  let f : Bool × Bool → EReal
    | (false, false) => ((0 : ℝ) : EReal) | (false, true) => ((2 : ℝ) : EReal)
    | (true, false) => ((3 : ℝ) : EReal) | (true, true) => ((4 : ℝ) : EReal)
  obtain ⟨hinj, hmono⟩ := diamond_inj_and_mono_of_chain (f := f)
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  refine ⟨Bool × Bool, inferInstance, inferInstance, f, (false, false), (true, false),
    (true, false), lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩, rfl, by decide, ?_, ?_⟩
  · refine ⟨by decide, le_rfl, hinj, hmono, rfl, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rintro x y h
      have hxy : f x ≤ ((3 : ℝ) : EReal) ∧ f y ≤ ((3 : ℝ) : EReal) := by
        rcases h with ⟨_, hx, _, hy⟩ | ⟨hx, hy⟩
        · exact ⟨hx, hy⟩
        · exact ⟨hx.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
            hy.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> dsimp only [f] at hxy ⊢
      all_goals
        first
        | exact False.elim (by simp only [EReal.coe_le_coe_iff] at hxy; linarith)
        | (left; refine ⟨(false, false), ?_⟩; dsimp only [f]; rw [← EReal.coe_add, min_eq_left
            (EReal.coe_le_coe_iff.mpr (by linarith))]; congr 1; linarith)
        | (left; refine ⟨(false, true), ?_⟩; dsimp only [f]; rw [← EReal.coe_add, min_eq_left
            (EReal.coe_le_coe_iff.mpr (by linarith))]; congr 1; linarith)
        | (left; refine ⟨(true, false), ?_⟩; dsimp only [f]; first
            | (rw [← EReal.coe_add, min_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))];
                congr 1; linarith)
            | rw [← EReal.coe_add, min_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))])
    · intro x y h ⟨z, hz₁, hz₂⟩
      have hsummand_eq : ∀ u : Bool × Bool, f u ≤ ((3 : ℝ) : EReal) →
          IsSummand (Set.range f) (f u) (f z) → f z = f u := by
        intro u hu hsu; rcases hsu with ⟨_, _, _, hz0, b, ⟨w, rfl⟩, hadd, _⟩
        have hw : w = (false, false) := by
          by_contra hwne
          have h2w : ((2 : ℝ) : EReal) ≤ f w := by
            rcases w with ⟨_ | _, _ | _⟩ <;>
              first | exact absurd (rfl : _ = (false, false)) hwne |
                exact EReal.coe_le_coe_iff.mpr (by linarith)
          have h2z : ((2 : ℝ) : EReal) ≤ f z := by
            rcases z with ⟨_ | _, _ | _⟩
            · exact absurd rfl hz0
            all_goals exact EReal.coe_le_coe_iff.mpr (by linarith)
          have h4 : ((4 : ℝ) : EReal) ≤ f z + f w :=
            (show ((4 : ℝ) : EReal) = ((2 : ℝ) : EReal) + ((2 : ℝ) : EReal) by
              rw [← EReal.coe_add]; congr 1; linarith) ▸ add_le_add h2z h2w
          exact (hu.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))).not_ge (hadd ▸ h4)
        rw [hw] at hadd; dsimp only [f] at hadd; rw [EReal.coe_zero, add_zero] at hadd
        exact hadd.symm
      have hxu : f x ≤ ((3 : ℝ) : EReal) := by rcases h with ⟨_, hx, _⟩ | ⟨hx, _⟩ <;>
        first | exact hx | exact hx.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      have hyu : f y ≤ ((3 : ℝ) : EReal) := by rcases h with ⟨_, _, _, hy⟩ | ⟨_, hy⟩ <;>
        first | exact hy | exact hy.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      exact (hinj ((hsummand_eq x hxu hz₁).symm.trans (hsummand_eq y hyu hz₂))) ▸
        AreComparable.refl x
    · rintro ⟨_ | _, _ | _⟩ _ hx _ _ _ <;> dsimp only [f] at hx <;>
        rw [ereal_coe_lt_zero_iff] at hx <;> linarith
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hx hxy <;> dsimp only [f] at hx hxy <;>
        simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at hx hxy <;>
        first | exact Or.inl (by decide) | linarith
    · rintro ⟨_ | _, _ | _⟩ _ hx _ _ <;> dsimp only [f] at hx <;>
        rw [ereal_coe_lt_zero_iff] at hx <;> linarith
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hx0 hxa hy0 hya _ _ hle <;>
        dsimp only [f] at hx0 hxa hy0 hya hle <;>
        simp only [ereal_zero_lt_coe_iff, EReal.coe_lt_coe_iff] at hx0 hxa hy0 hya <;> try linarith
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith
  · intro hU
    have hneut := hU.neutral_left_of_ge (show (true, false) ≤ (true, true) by decide)
    have hval : incTwoUninorm f (true, false) (true, false) (true, false) (true, true) =
        (true, false) := incTwoUninorm_of_nonneg_of_gt_a hinj
      (ereal_zero_le_coe_iff.mpr (by linarith)) (ereal_zero_le_coe_iff.mpr (by linarith))
      le_rfl (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [hval] at hneut; exact absurd hneut (by decide)

end Counterexamples

end Papers.arxiv_2211_17105
