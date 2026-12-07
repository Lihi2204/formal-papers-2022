module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v3),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Inv

/-!
# Magnitude Space, Wildcard Element, and Matching Relation (`arXiv:2212.14555v3`)

Formalization of Section 2 ("Preliminaries": `\subsection{Magnitude Space}`,
`\subsection{The Wildcard Element}`, and `\subsection{The Matching Relation}`) of Max Sklar,
*Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization,
Properties, and Applications* (`main.tex`, `arXiv:2212.14555v3`).

## Main declarations

- `Papers.arxiv_2212_14555.Magnitude`, `Papers.arxiv_2212_14555.Magnitude.zero_inv`,
  `Papers.arxiv_2212_14555.Magnitude.top_inv`: the extended nonnegative real magnitude space
  $\mathbb{M} = [0, +\infty]$ and inversion at $0$ and $\infty$.
- `Papers.arxiv_2212_14555.WildcardMagnitude`: the magnitude-wildcard space
  $\mathbb{M}^* = \mathbb{M} \cup \{\ast\}$, equipped with `Coe ℝ≥0∞ WildcardMagnitude`, `Zero`,
  `One`, `Top`, `Inhabited`, `Nontrivial`, `Inv`, `DivisionCommMonoid` (including `Mul`, `Div`,
  and integer powers `HPow WildcardMagnitude ℤ WildcardMagnitude`), `AddCommMonoid`, and
  `PartialOrder`.
- `Papers.arxiv_2212_14555.WildcardMagnitude.matchedBy` (scoped infix `:≅`): the matching
  relation $m_1 :\cong m_2 \iff (m_1 = m_2) \vee (m_2 = \ast)$, together with
  `eq_of_matchedBy_of_ne_wildcard`, `matchedBy_wildcard`, `eq_wildcard_of_wildcard_matchedBy`,
  reflexivity, transitivity, antisymmetry, non-symmetry (`not_symmetric_matchedBy`), and
  compatibility with multiplication, inversion, division, addition, finite sums/products, and
  integer powers (`one_matchedBy_mul_inv`, `zpow_add_matchedBy`).
- `Papers.arxiv_2212_14555.WildcardMagnitude.toENNReal`: projection $\mathbb{M}^* \to \mathbb{M}$
  sending $\ast \mapsto 0$.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v3`, Section 2, lines 168–248):
  - `\subsection{Magnitude Space}` (`main.tex:169–185`): `Magnitude`, `Magnitude.zero_inv`,
    `Magnitude.top_inv`.
  - `\subsection{The Wildcard Element}` (`main.tex:186–203`): `WildcardMagnitude`, arithmetic and
    order operations (`0 * ∞ = *`, `* * m = *`, `* + m = *`).
  - `\subsection{The Matching Relation}` (`main.tex:204–247`): `WildcardMagnitude.matchedBy`,
    `\label{wild_prop_1}` (`eq_of_matchedBy_of_ne_wildcard`), `\label{wild_prop_2}`
    (`matchedBy_wildcard`), `\label{wild_prop_3}` (`eq_wildcard_of_wildcard_matchedBy`), and the
    partial-order / non-symmetry theorem (`matchedBy_refl`, `matchedBy_trans`,
    `matchedBy_antisymm`, `not_symmetric_matchedBy`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal

/-- The magnitude space $\mathbb{M} = [0, +\infty]$, formalized as `ℝ≥0∞`. -/
abbrev Magnitude := ℝ≥0∞

namespace Magnitude

/-- Inversion maps zero magnitude to infinity: $0^{-1} = \infty$. -/
theorem zero_inv : (0 : Magnitude)⁻¹ = ⊤ := ENNReal.inv_zero

/-- Inversion maps infinite magnitude to zero: $\infty^{-1} = 0$. -/
theorem top_inv : (⊤ : Magnitude)⁻¹ = 0 := ENNReal.inv_top

end Magnitude

/-- The magnitude-wildcard space $\mathbb{M}^* = \mathbb{M} \cup \{\ast\}$, adjoining an
indeterminate wildcard element `.wildcard` to `ℝ≥0∞`. -/
inductive WildcardMagnitude : Type
  | val : ℝ≥0∞ → WildcardMagnitude
  | wildcard : WildcardMagnitude

namespace WildcardMagnitude

/-- Canonical embedding of `ℝ≥0∞` into `WildcardMagnitude`. -/
@[coe]
def coe : ℝ≥0∞ → WildcardMagnitude := WildcardMagnitude.val

/-- Canonical embedding instance of a magnitude $x \in \mathbb{M}$ into $\mathbb{M}^*$. -/
instance : Coe ℝ≥0∞ WildcardMagnitude := ⟨WildcardMagnitude.coe⟩

/-- Zero element `.val 0` in `WildcardMagnitude`. -/
instance : Zero WildcardMagnitude := ⟨.val 0⟩

/-- Multiplicative identity `.val 1` in `WildcardMagnitude`. -/
instance : One WildcardMagnitude := ⟨.val 1⟩

/-- Infinite magnitude `.val ⊤` in `WildcardMagnitude`. -/
instance : Top WildcardMagnitude := ⟨.val ⊤⟩

/-- Default inhabitant `.val 0` of `WildcardMagnitude`. -/
instance : Inhabited WildcardMagnitude := ⟨.val 0⟩

/-- `WildcardMagnitude` has at least two distinct elements (`0` and `.wildcard`). -/
instance : Nontrivial WildcardMagnitude :=
  ⟨⟨.val 0, .wildcard, fun h ↦ WildcardMagnitude.noConfusion h⟩⟩

/-- Embedding `0 : ℝ≥0∞` equals `(0 : WildcardMagnitude)`. -/
@[simp, grind =]
theorem val_zero : WildcardMagnitude.val 0 = 0 := rfl

/-- Embedding `1 : ℝ≥0∞` equals `(1 : WildcardMagnitude)`. -/
@[simp, grind =]
theorem val_one : WildcardMagnitude.val 1 = 1 := rfl

/-- Embedding `⊤ : ℝ≥0∞` equals `(⊤ : WildcardMagnitude)`. -/
@[simp, grind =]
theorem val_top : WildcardMagnitude.val ⊤ = ⊤ := rfl

/-- Coercion from `ℝ≥0∞` to `WildcardMagnitude` is `WildcardMagnitude.val`. -/
@[simp, grind =]
theorem coe_eq_val (x : ℝ≥0∞) : (x : WildcardMagnitude) = .val x := rfl

/-- `WildcardMagnitude.val` is injective. -/
theorem val_injective : Function.Injective WildcardMagnitude.val :=
  fun _ _ h ↦ WildcardMagnitude.val.inj h

/-- Two embedded magnitudes are equal iff their underlying `ℝ≥0∞` values are equal. -/
@[grind =]
theorem val_inj {x y : ℝ≥0∞} : WildcardMagnitude.val x = WildcardMagnitude.val y ↔ x = y :=
  val_injective.eq_iff

/-- `.val x = 0` if and only if `x = 0`. -/
@[simp]
theorem val_eq_zero {x : ℝ≥0∞} : WildcardMagnitude.val x = 0 ↔ x = 0 :=
  val_inj

/-- `.val x = 1` if and only if `x = 1`. -/
@[simp]
theorem val_eq_one {x : ℝ≥0∞} : WildcardMagnitude.val x = 1 ↔ x = 1 :=
  val_inj

/-- `.val x = ⊤` if and only if `x = ⊤`. -/
@[simp]
theorem val_eq_top {x : ℝ≥0∞} : WildcardMagnitude.val x = ⊤ ↔ x = ⊤ :=
  val_inj

/-- An embedded magnitude is never equal to `.wildcard`. -/
@[simp]
theorem val_ne_wildcard (x : ℝ≥0∞) : WildcardMagnitude.val x ≠ .wildcard :=
  fun h ↦ WildcardMagnitude.noConfusion h

/-- `.wildcard` is never equal to an embedded magnitude. -/
@[simp]
theorem wildcard_ne_val (x : ℝ≥0∞) : .wildcard ≠ WildcardMagnitude.val x :=
  fun h ↦ WildcardMagnitude.noConfusion h

/-- `DecidableEq` instance on `WildcardMagnitude`. -/
noncomputable instance : DecidableEq WildcardMagnitude
  | .val a, .val b => decidable_of_iff (a = b) val_inj.symm
  | .wildcard, .wildcard => isTrue rfl
  | .val _, .wildcard => isFalse (val_ne_wildcard _)
  | .wildcard, .val _ => isFalse (wildcard_ne_val _)

/-- `(0 : WildcardMagnitude)` is distinct from `.wildcard`. -/
@[simp]
theorem zero_ne_wildcard : (0 : WildcardMagnitude) ≠ .wildcard := val_ne_wildcard 0

/-- `.wildcard` is distinct from `(0 : WildcardMagnitude)`. -/
@[simp]
theorem wildcard_ne_zero : .wildcard ≠ (0 : WildcardMagnitude) := wildcard_ne_val 0

/-- `(1 : WildcardMagnitude)` is distinct from `.wildcard`. -/
@[simp]
theorem one_ne_wildcard : (1 : WildcardMagnitude) ≠ .wildcard := val_ne_wildcard 1

/-- `.wildcard` is distinct from `(1 : WildcardMagnitude)`. -/
@[simp]
theorem wildcard_ne_one : .wildcard ≠ (1 : WildcardMagnitude) := wildcard_ne_val 1

/-- `(⊤ : WildcardMagnitude)` is distinct from `.wildcard`. -/
@[simp]
theorem top_ne_wildcard : (⊤ : WildcardMagnitude) ≠ .wildcard := val_ne_wildcard ⊤

/-- `.wildcard` is distinct from `(⊤ : WildcardMagnitude)`. -/
@[simp]
theorem wildcard_ne_top : .wildcard ≠ (⊤ : WildcardMagnitude) := wildcard_ne_val ⊤

/-- `(0 : WildcardMagnitude)` is distinct from `(1 : WildcardMagnitude)`. -/
@[simp]
theorem zero_ne_one : (0 : WildcardMagnitude) ≠ 1 := by
  rw [← val_zero, ← val_one, ne_eq, val_inj]
  exact _root_.zero_ne_one

/-- `(1 : WildcardMagnitude)` is distinct from `(0 : WildcardMagnitude)`. -/
@[simp]
theorem one_ne_zero : (1 : WildcardMagnitude) ≠ 0 := zero_ne_one.symm

/-- `(0 : WildcardMagnitude)` is distinct from `(⊤ : WildcardMagnitude)`. -/
@[simp]
theorem zero_ne_top : (0 : WildcardMagnitude) ≠ ⊤ := by
  rw [← val_zero, ← val_top, ne_eq, val_inj]
  simp

/-- `(⊤ : WildcardMagnitude)` is distinct from `(0 : WildcardMagnitude)`. -/
@[simp]
theorem top_ne_zero : (⊤ : WildcardMagnitude) ≠ 0 := zero_ne_top.symm

/-- `(1 : WildcardMagnitude)` is distinct from `(⊤ : WildcardMagnitude)`. -/
@[simp]
theorem one_ne_top : (1 : WildcardMagnitude) ≠ ⊤ := by
  rw [← val_one, ← val_top, ne_eq, val_inj]
  simp

/-- `(⊤ : WildcardMagnitude)` is distinct from `(1 : WildcardMagnitude)`. -/
@[simp]
theorem top_ne_one : (⊤ : WildcardMagnitude) ≠ 1 := one_ne_top.symm

/-- Every element of `WildcardMagnitude` is either `.val x` for some `x : ℝ≥0∞` or `.wildcard`. -/
theorem eq_val_or_eq_wildcard (m : WildcardMagnitude) :
    (∃ x : ℝ≥0∞, m = .val x) ∨ m = .wildcard := by
  cases m with
  | val x => exact Or.inl ⟨x, rfl⟩
  | wildcard => exact Or.inr rfl

/-! ### Inversion -/

/-- Inversion on `WildcardMagnitude`: `(val x)⁻¹ = val x⁻¹` and `wildcard⁻¹ = wildcard`. -/
noncomputable def inv : WildcardMagnitude → WildcardMagnitude
  | .val x => .val x⁻¹
  | .wildcard => .wildcard

/-- `Inv` instance on `WildcardMagnitude`. -/
noncomputable instance : Inv WildcardMagnitude := ⟨WildcardMagnitude.inv⟩

/-- Inversion commutes with `WildcardMagnitude.val`. -/
@[simp]
theorem inv_val (x : ℝ≥0∞) : (WildcardMagnitude.val x)⁻¹ = .val x⁻¹ := rfl

/-- Inversion fixes `.wildcard`. -/
@[simp]
theorem inv_wildcard : WildcardMagnitude.wildcard⁻¹ = .wildcard := rfl

/-- Inversion maps `0` to `⊤`. -/
@[simp]
theorem inv_zero : (0 : WildcardMagnitude)⁻¹ = ⊤ := by
  rw [← val_zero, inv_val, ENNReal.inv_zero, val_top]

/-- Inversion maps `1` to `1`. -/
theorem inv_one : (1 : WildcardMagnitude)⁻¹ = 1 := by
  rw [← val_one, inv_val, _root_.inv_one, val_one]

/-- Inversion maps `⊤` to `0`. -/
@[simp]
theorem inv_top : (⊤ : WildcardMagnitude)⁻¹ = 0 := by
  rw [← val_top, inv_val, ENNReal.inv_top, val_zero]

/-- Inversion on `WildcardMagnitude` is involutive. -/
protected theorem inv_inv (m : WildcardMagnitude) : m⁻¹⁻¹ = m := by
  cases m with
  | val x => simp [_root_.inv_inv]
  | wildcard => rfl

/-- `m⁻¹ = .wildcard` if and only if `m = .wildcard`. -/
theorem inv_eq_wildcard_iff (m : WildcardMagnitude) : m⁻¹ = .wildcard ↔ m = .wildcard := by
  cases m <;> simp

/-- `m⁻¹ = 0` if and only if `m = ⊤`. -/
theorem inv_eq_zero_iff (m : WildcardMagnitude) : m⁻¹ = 0 ↔ m = ⊤ := by
  cases m with
  | val x => rw [inv_val, ← val_zero, ← val_top, val_inj, val_inj, ENNReal.inv_eq_zero]
  | wildcard => simp

/-- `m⁻¹ = ⊤` if and only if `m = 0`. -/
theorem inv_eq_top_iff (m : WildcardMagnitude) : m⁻¹ = ⊤ ↔ m = 0 := by
  cases m with
  | val x => rw [inv_val, ← val_top, ← val_zero, val_inj, val_inj, ENNReal.inv_eq_top]
  | wildcard => simp

/-! ### Multiplication, Division, and Integer Powers -/

/-- Multiplication on `WildcardMagnitude`: `.wildcard` absorbs every element, `0 * ⊤ = ⊤ * 0 = *`,
and otherwise `.val a * .val b = .val (a * b)`. -/
noncomputable def mul : WildcardMagnitude → WildcardMagnitude → WildcardMagnitude
  | .wildcard, _ => .wildcard
  | _, .wildcard => .wildcard
  | .val a, .val b =>
    if (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0) then .wildcard else .val (a * b)

/-- `Mul` instance on `WildcardMagnitude`. -/
noncomputable instance : Mul WildcardMagnitude := ⟨WildcardMagnitude.mul⟩

/-- `.wildcard` is a left absorbing element for multiplication. -/
@[simp]
theorem wildcard_mul (m : WildcardMagnitude) : .wildcard * m = .wildcard := rfl

/-- `.wildcard` is a right absorbing element for multiplication. -/
@[simp]
theorem mul_wildcard (m : WildcardMagnitude) : m * .wildcard = .wildcard := by
  cases m <;> rfl

/-- Explicit formula for multiplication of two embedded magnitudes. -/
theorem val_mul_val (a b : ℝ≥0∞) :
    WildcardMagnitude.val a * WildcardMagnitude.val b =
      if (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0) then .wildcard else .val (a * b) := rfl

/-- The indeterminate product `0 * ⊤` evaluates to `.wildcard`. -/
@[simp]
theorem zero_mul_top : (0 : WildcardMagnitude) * ⊤ = .wildcard := by
  rw [← val_zero, ← val_top, val_mul_val]
  simp

/-- The indeterminate product `⊤ * 0` evaluates to `.wildcard`. -/
@[simp]
theorem top_mul_zero : (⊤ : WildcardMagnitude) * 0 = .wildcard := by
  rw [← val_top, ← val_zero, val_mul_val]
  simp

/-- Multiplication of embedded magnitudes agrees with `ℝ≥0∞` multiplication outside `(0, ⊤)` and
`(⊤, 0)`. -/
theorem val_mul_val_of_ne {a b : ℝ≥0∞} (h : ¬((a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0))) :
    WildcardMagnitude.val a * WildcardMagnitude.val b = .val (a * b) := by
  rw [val_mul_val]
  split_ifs
  rfl

/-- `0 * 0 = 0` in `WildcardMagnitude`. -/
@[simp]
theorem zero_mul_zero : (0 : WildcardMagnitude) * 0 = 0 := by
  rw [← val_zero, val_mul_val_of_ne (by simp)]
  simp

/-- `⊤ * ⊤ = ⊤` in `WildcardMagnitude`. -/
@[simp]
theorem top_mul_top : (⊤ : WildcardMagnitude) * ⊤ = ⊤ := by
  rw [← val_top, val_mul_val_of_ne (by simp), ENNReal.top_mul_top, val_top]

/-- Multiplication of embedded magnitudes agrees with `ℝ≥0∞` multiplication when the first factor
is positive and finite. -/
theorem val_mul_val_of_pos_of_ne_top {a b : ℝ≥0∞} (ha0 : 0 < a) (hat : a ≠ ⊤) :
    WildcardMagnitude.val a * WildcardMagnitude.val b = .val (a * b) := by
  apply val_mul_val_of_ne
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact lt_irrefl 0 ha0
  · exact hat rfl

/-- Multiplication of embedded magnitudes agrees with `ℝ≥0∞` multiplication when both factors are
nonzero. -/
theorem val_mul_val_of_ne_zero {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    WildcardMagnitude.val a * WildcardMagnitude.val b = .val (a * b) := by
  apply val_mul_val_of_ne
  rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
  · exact ha rfl
  · exact hb rfl

/-- Multiplication of embedded magnitudes agrees with `ℝ≥0∞` multiplication when both factors are
finite. -/
theorem val_mul_val_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    WildcardMagnitude.val a * WildcardMagnitude.val b = .val (a * b) := by
  apply val_mul_val_of_ne
  rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
  · exact hb rfl
  · exact ha rfl

/-- `CommMonoid` instance on `WildcardMagnitude`. -/
noncomputable instance : CommMonoid WildcardMagnitude where
  mul := (· * ·)
  mul_assoc x y z := by
    cases x with
    | wildcard => simp
    | val a =>
      cases y with
      | wildcard => simp
      | val b =>
        cases z with
        | wildcard => simp
        | val c =>
          by_cases hab : (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0)
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [val_zero, val_top, zero_mul_top, wildcard_mul]
              rcases eq_or_ne c 0 with rfl | hc0
              · rw [val_zero, top_mul_zero, mul_wildcard]
              · rw [← val_top, val_mul_val_of_ne (by simp [hc0]), ENNReal.top_mul hc0,
                  val_top, zero_mul_top]
            · rw [val_top, val_zero, top_mul_zero, wildcard_mul]
              rcases eq_or_ne c ⊤ with rfl | hct
              · rw [val_top, zero_mul_top, mul_wildcard]
              · rw [← val_zero, val_mul_val_of_ne (by simp [hct]), zero_mul,
                  val_zero, top_mul_zero]
          · by_cases hbc : (b = 0 ∧ c = ⊤) ∨ (b = ⊤ ∧ c = 0)
            · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [val_zero, val_top, zero_mul_top, mul_wildcard]
                have hat : a ≠ ⊤ := fun hat ↦ hab (Or.inr ⟨hat, rfl⟩)
                rw [← val_zero, val_mul_val_of_ne (by simp [hat]), mul_zero,
                  val_zero, zero_mul_top]
              · rw [val_top, val_zero, top_mul_zero, mul_wildcard]
                have ha0 : a ≠ 0 := fun ha0 ↦ hab (Or.inl ⟨ha0, rfl⟩)
                rw [← val_top, val_mul_val_of_ne (by simp [ha0]), ENNReal.mul_top ha0,
                  val_top, top_mul_zero]
            · rw [val_mul_val_of_ne hab, val_mul_val_of_ne hbc]
              have h1 : ((a * b = 0 ∧ c = ⊤) ∨ (a * b = ⊤ ∧ c = 0)) ↔
                  ((a = 0 ∧ b * c = ⊤) ∨ (a = ⊤ ∧ b * c = 0)) := by
                simp only [mul_eq_zero, ENNReal.mul_eq_top]
                tauto
              by_cases hleft : (a * b = 0 ∧ c = ⊤) ∨ (a * b = ⊤ ∧ c = 0)
              · have hright : (a = 0 ∧ b * c = ⊤) ∨ (a = ⊤ ∧ b * c = 0) := h1.1 hleft
                simp only [val_mul_val, hleft, hright, ↓reduceIte]
              · have hright : ¬((a = 0 ∧ b * c = ⊤) ∨ (a = ⊤ ∧ b * c = 0)) :=
                  fun hr ↦ hleft (h1.2 hr)
                rw [val_mul_val_of_ne hleft, val_mul_val_of_ne hright, _root_.mul_assoc]
  one := 1
  one_mul x := by
    cases x with
    | wildcard => simp
    | val a =>
      rw [← val_one, val_mul_val_of_pos_of_ne_top one_pos ENNReal.one_ne_top, _root_.one_mul]
  mul_one x := by
    cases x with
    | wildcard => simp
    | val a =>
      rw [← val_one, val_mul_val_of_ne (by simp), _root_.mul_one]
  mul_comm x y := by
    cases x with
    | wildcard => simp
    | val a =>
      cases y with
      | wildcard => simp
      | val b =>
        simp only [val_mul_val, _root_.mul_comm a b, or_comm, and_comm]

/-- Division on `WildcardMagnitude`, defined by `x / y = x * y⁻¹`. -/
noncomputable instance : Div WildcardMagnitude := ⟨fun x y ↦ x * y⁻¹⟩

/-- `DivisionCommMonoid` instance on `WildcardMagnitude`, providing `DivInvMonoid`, integer
powers `HPow WildcardMagnitude ℤ WildcardMagnitude`, and involutive inversion laws. -/
noncomputable instance : DivisionCommMonoid WildcardMagnitude where
  div := (· / ·)
  div_eq_mul_inv _ _ := rfl
  inv_inv := WildcardMagnitude.inv_inv
  mul_inv_rev a b := by
    rw [mul_comm b⁻¹ a⁻¹]
    cases a with
    | wildcard => simp
    | val x =>
      cases b with
      | wildcard => simp
      | val y =>
        by_cases h : (x = 0 ∧ y = ⊤) ∨ (x = ⊤ ∧ y = 0)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · have hx : x ≠ 0 ∨ y ≠ ⊤ := by tauto
          have hy : x ≠ ⊤ ∨ y ≠ 0 := by tauto
          rw [val_mul_val_of_ne h, inv_val, inv_val, inv_val, ENNReal.mul_inv hx hy,
            val_mul_val_of_ne (by simp [ENNReal.inv_eq_zero, ENNReal.inv_eq_top]; tauto)]
  inv_eq_of_mul a b h := by
    cases a with
    | wildcard => simp at h
    | val x =>
      cases b with
      | wildcard => simp at h
      | val y =>
        rw [← val_one] at h
        have hne : ¬((x = 0 ∧ y = ⊤) ∨ (x = ⊤ ∧ y = 0)) := by
          intro hbad
          rw [val_mul_val] at h
          split_ifs at h
        rw [val_mul_val_of_ne hne, val_inj] at h
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at h
        have hxt : x ≠ ⊤ := by
          rintro rfl
          have hy0 : y ≠ 0 := fun hy ↦ hne (Or.inr ⟨rfl, hy⟩)
          simp [ENNReal.top_mul hy0] at h
        rw [inv_val, val_inj]
        have hy : y = x⁻¹ := by
          calc
            y = 1 * y := (_root_.one_mul y).symm
            _ = (x⁻¹ * x) * y := by rw [ENNReal.inv_mul_cancel hx0 hxt]
            _ = x⁻¹ * (x * y) := _root_.mul_assoc _ _ _
            _ = x⁻¹ * 1 := by rw [h]
            _ = x⁻¹ := _root_.mul_one _
        exact hy.symm

/-- Inversion distributes over multiplication in `WildcardMagnitude`: `(x * y)⁻¹ = x⁻¹ * y⁻¹`. -/
protected theorem mul_inv (x y : WildcardMagnitude) : (x * y)⁻¹ = x⁻¹ * y⁻¹ :=
  _root_.mul_inv x y

/-- `x * y = .wildcard` iff `x = .wildcard`, `y = .wildcard`, `(x = 0 ∧ y = ⊤)`, or
`(x = ⊤ ∧ y = 0)`. -/
theorem mul_eq_wildcard_iff (x y : WildcardMagnitude) :
    x * y = .wildcard ↔
      x = .wildcard ∨ y = .wildcard ∨ (x = 0 ∧ y = ⊤) ∨ (x = ⊤ ∧ y = 0) := by
  cases x with
  | wildcard => simp
  | val a =>
    cases y with
    | wildcard => simp
    | val b =>
      rw [val_mul_val, ← val_zero, ← val_top, val_inj, val_inj, val_inj, val_inj]
      split_ifs with h
      · simp [h]
      · simp [h]

/-- Division in `WildcardMagnitude` equals multiplication by the inverse. -/
@[simp]
protected theorem div_eq_mul_inv (x y : WildcardMagnitude) : x / y = x * y⁻¹ := rfl

/-- Explicit formula for division of two embedded magnitudes. -/
theorem div_val (a b : ℝ≥0∞) :
    WildcardMagnitude.val a / WildcardMagnitude.val b =
      if (a = 0 ∧ b = 0) ∨ (a = ⊤ ∧ b = ⊤) then .wildcard else .val (a / b) := by
  rw [WildcardMagnitude.div_eq_mul_inv, inv_val, val_mul_val, _root_.div_eq_mul_inv]
  simp only [ENNReal.inv_eq_top, ENNReal.inv_eq_zero]

/-- Natural number powers commute with `WildcardMagnitude.val`. -/
@[simp]
theorem pow_val (a : ℝ≥0∞) (n : ℕ) : (WildcardMagnitude.val a) ^ n = .val (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.pow_succ, ih, _root_.pow_succ]
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [val_mul_val_of_ne (by simp)]
    · rcases eq_or_ne a ⊤ with rfl | hat
      · rw [val_mul_val_of_ne (by simp)]
      · exact val_mul_val_of_pos_of_ne_top (a := a ^ n) (b := a) (ENNReal.pow_pos ha0.bot_lt n)
          (ENNReal.pow_ne_top hat)

/-- Zeroth integer power equals `1`. -/
protected theorem zpow_zero (x : WildcardMagnitude) : x ^ (0 : ℤ) = 1 :=
  _root_.zpow_zero x

/-- First integer power equals `x`. -/
protected theorem zpow_one (x : WildcardMagnitude) : x ^ (1 : ℤ) = x :=
  _root_.zpow_one x

/-- Negative integer power equals the inverse of the positive power. -/
protected theorem zpow_neg (x : WildcardMagnitude) (n : ℤ) : x ^ (-n) = (x ^ n)⁻¹ :=
  _root_.zpow_neg x n

/-- Integer power at a natural number cast agrees with natural number power. -/
protected theorem zpow_natCast (x : WildcardMagnitude) (n : ℕ) : x ^ (n : ℤ) = x ^ n :=
  _root_.zpow_natCast x n

/-- Integer power at `OfNat` agrees with natural number power. -/
protected theorem zpow_ofNat (x : WildcardMagnitude) (n : ℕ) :
    x ^ (ofNat(n) : ℤ) = x ^ OfNat.ofNat n :=
  _root_.zpow_ofNat x n

/-- Integer powers commute with `WildcardMagnitude.val` for positive finite magnitudes. -/
theorem zpow_val {a : ℝ≥0∞} (ha0 : 0 < a) (hat : a < ⊤) (k : ℤ) :
    (WildcardMagnitude.val a) ^ k = .val (a ^ k) := by
  lift a to ℝ≥0 using hat.ne
  have ha_ne : a ≠ 0 := (ENNReal.coe_pos.1 ha0).ne'
  rw [← ENNReal.coe_zpow ha_ne]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, WildcardMagnitude.zpow_natCast, pow_val, _root_.zpow_natCast,
      ENNReal.coe_pow]
  | negSucc n =>
    rw [_root_.zpow_negSucc, pow_val, inv_val, _root_.zpow_negSucc, ENNReal.coe_inv
      (pow_ne_zero (n + 1) ha_ne), ENNReal.coe_pow]

/-! ### Addition and Finite Sums -/

/-- Addition on `WildcardMagnitude`: `.wildcard` absorbs every element, and
`.val a + .val b = .val (a + b)`. -/
noncomputable def add : WildcardMagnitude → WildcardMagnitude → WildcardMagnitude
  | .wildcard, _ => .wildcard
  | _, .wildcard => .wildcard
  | .val a, .val b => .val (a + b)

/-- `Add` instance on `WildcardMagnitude`. -/
noncomputable instance : Add WildcardMagnitude := ⟨WildcardMagnitude.add⟩

/-- `.wildcard` is a left absorbing element for addition. -/
@[simp]
theorem wildcard_add (m : WildcardMagnitude) : .wildcard + m = .wildcard := rfl

/-- `.wildcard` is a right absorbing element for addition. -/
@[simp]
theorem add_wildcard (m : WildcardMagnitude) : m + .wildcard = .wildcard := by
  cases m <;> rfl

/-- Addition commutes with `WildcardMagnitude.val`. -/
@[simp]
theorem val_add_val (a b : ℝ≥0∞) :
    WildcardMagnitude.val a + WildcardMagnitude.val b = .val (a + b) := rfl

/-- `AddCommMonoid` instance on `WildcardMagnitude`. -/
noncomputable instance : AddCommMonoid WildcardMagnitude where
  add := (· + ·)
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [_root_.add_assoc]
  zero := 0
  zero_add x := by cases x <;> simp [← val_zero]
  add_zero x := by cases x <;> simp [← val_zero]
  nsmul := nsmulRec
  add_comm x y := by cases x <;> cases y <;> simp [_root_.add_comm]

/-- `x + y = .wildcard` if and only if `x = .wildcard` or `y = .wildcard`. -/
theorem add_eq_wildcard_iff (x y : WildcardMagnitude) :
    x + y = .wildcard ↔ x = .wildcard ∨ y = .wildcard := by
  cases x <;> cases y <;> simp

/-- Finite sums commute with the coercion `ℝ≥0∞ → WildcardMagnitude`. -/
theorem finset_sum_val {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, (f i : WildcardMagnitude)) = ((∑ i ∈ s, f i : ℝ≥0∞) : WildcardMagnitude) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, coe_eq_val, coe_eq_val, coe_eq_val, val_add_val]

/-- A finite sum in `WildcardMagnitude` equals `.wildcard` iff at least one summand equals
`.wildcard`. -/
theorem finset_sum_eq_wildcard_iff {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude) :
    (∑ i ∈ s, f i) = .wildcard ↔ ∃ i ∈ s, f i = .wildcard := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, add_eq_wildcard_iff, ih, Finset.exists_mem_cons]

/-- A finite sum in `WildcardMagnitude` containing a term equal to `1` is nonzero. -/
theorem finset_sum_ne_zero_of_mem_one {ι : Type*} {s : Finset ι} {f : ι → WildcardMagnitude}
    {a : ι} (ha : a ∈ s) (h1 : f a = 1) : (∑ i ∈ s, f i) ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s f ha, h1]
  cases hsum : ∑ i ∈ s.erase a, f i with
  | wildcard => simp
  | val y =>
    rw [← val_one, val_add_val, ← val_zero, ne_eq, val_inj]
    simp

/-! ### Partial Order -/

/-- Order on `WildcardMagnitude`: `.val x ≤ .val y ↔ x ≤ y`, `.wildcard ≤ .wildcard`, and
`.wildcard` is incomparable to every `.val x`. -/
def le : WildcardMagnitude → WildcardMagnitude → Prop
  | .val x, .val y => x ≤ y
  | .wildcard, .wildcard => True
  | _, _ => False

/-- Strict order on `WildcardMagnitude`: `.val x < .val y ↔ x < y`, and `.wildcard` is
incomparable to every element. -/
def lt : WildcardMagnitude → WildcardMagnitude → Prop
  | .val x, .val y => x < y
  | _, _ => False

/-- `LE` instance on `WildcardMagnitude`. -/
instance : LE WildcardMagnitude := ⟨WildcardMagnitude.le⟩

/-- `LT` instance on `WildcardMagnitude`. -/
instance : LT WildcardMagnitude := ⟨WildcardMagnitude.lt⟩

/-- `PartialOrder` instance on `WildcardMagnitude` extending the standard order on `ℝ≥0∞` while
keeping `.wildcard` incomparable to every embedded magnitude. -/
instance : PartialOrder WildcardMagnitude where
  le := WildcardMagnitude.le
  lt := WildcardMagnitude.lt
  le_refl m := by
    cases m with
    | val x => exact _root_.le_refl x
    | wildcard => trivial
  le_trans m₁ m₂ m₃ h12 h23 := by
    cases m₁ with
    | wildcard =>
      cases m₂ with
      | wildcard =>
        cases m₃ with
        | wildcard => trivial
        | val z => exact h23
      | val y => exact False.elim h12
    | val x =>
      cases m₂ with
      | wildcard => exact False.elim h12
      | val y =>
        cases m₃ with
        | wildcard => exact False.elim h23
        | val z => exact _root_.le_trans h12 h23
  lt_iff_le_not_ge m₁ m₂ := by
    cases m₁ with
    | wildcard =>
      cases m₂ with
      | wildcard =>
        change False ↔ True ∧ ¬ True
        simp
      | val y =>
        change False ↔ False ∧ ¬ False
        simp
    | val x =>
      cases m₂ with
      | wildcard =>
        change False ↔ False ∧ ¬ False
        simp
      | val y =>
        exact _root_.lt_iff_le_not_ge
  le_antisymm m₁ m₂ h12 h21 := by
    cases m₁ with
    | wildcard =>
      cases m₂ with
      | wildcard => rfl
      | val y => exact False.elim h12
    | val x =>
      cases m₂ with
      | wildcard => exact False.elim h12
      | val y => exact congrArg WildcardMagnitude.val (_root_.le_antisymm h12 h21)

/-- Characterization of `≤` on `WildcardMagnitude`. -/
theorem le_iff_exists_val (m₁ m₂ : WildcardMagnitude) :
    m₁ ≤ m₂ ↔
      (∃ x y : ℝ≥0∞, m₁ = .val x ∧ m₂ = .val y ∧ x ≤ y) ∨
        (m₁ = .wildcard ∧ m₂ = .wildcard) := by
  cases m₁ <;> cases m₂ <;> simp [LE.le, WildcardMagnitude.le]

/-- Characterization of `<` on `WildcardMagnitude`. -/
theorem lt_iff_exists_val (m₁ m₂ : WildcardMagnitude) :
    m₁ < m₂ ↔ ∃ x y : ℝ≥0∞, m₁ = .val x ∧ m₂ = .val y ∧ x < y := by
  cases m₁ <;> cases m₂ <;> simp [LT.lt, WildcardMagnitude.lt]

/-- `WildcardMagnitude.val` reflects and preserves `≤`. -/
@[simp]
theorem val_le_val {x y : ℝ≥0∞} : WildcardMagnitude.val x ≤ WildcardMagnitude.val y ↔ x ≤ y :=
  Iff.rfl

/-- `WildcardMagnitude.val` reflects and preserves `<`. -/
@[simp]
theorem val_lt_val {x y : ℝ≥0∞} : WildcardMagnitude.val x < WildcardMagnitude.val y ↔ x < y :=
  Iff.rfl

/-- `.wildcard` is not below any embedded magnitude. -/
@[simp]
theorem not_wildcard_le_val (x : ℝ≥0∞) : ¬ (WildcardMagnitude.wildcard ≤ .val x) :=
  fun h ↦ h

/-- No embedded magnitude is below `.wildcard`. -/
@[simp]
theorem not_val_le_wildcard (x : ℝ≥0∞) : ¬ (WildcardMagnitude.val x ≤ .wildcard) :=
  fun h ↦ h

/-- `.wildcard` is not strictly less than any element. -/
@[simp]
theorem not_wildcard_lt (m : WildcardMagnitude) : ¬ (WildcardMagnitude.wildcard < m) := by
  cases m <;> exact fun h ↦ h

/-- No element is strictly less than `.wildcard`. -/
@[simp]
theorem not_lt_wildcard (m : WildcardMagnitude) : ¬ (m < WildcardMagnitude.wildcard) := by
  cases m <;> exact fun h ↦ h

/-- `0 ≤ .val x` for every `x : ℝ≥0∞`. -/
@[simp]
theorem zero_le_val (x : ℝ≥0∞) : (0 : WildcardMagnitude) ≤ .val x :=
  (bot_le : (0 : ℝ≥0∞) ≤ x)

/-- `.val x ≤ ⊤` for every `x : ℝ≥0∞`. -/
@[simp]
theorem val_le_top (x : ℝ≥0∞) : WildcardMagnitude.val x ≤ ⊤ :=
  (_root_.le_top : x ≤ (⊤ : ℝ≥0∞))

/-- `0 < .val x` iff `0 < x`. -/
@[simp]
theorem zero_lt_val {x : ℝ≥0∞} : (0 : WildcardMagnitude) < .val x ↔ 0 < x := Iff.rfl

/-- `.val x < ⊤` iff `x < ⊤`. -/
@[simp]
theorem val_lt_top {x : ℝ≥0∞} : WildcardMagnitude.val x < ⊤ ↔ x < ⊤ := Iff.rfl

/-- `0 < m` iff `m = .val x` for some `x > 0`. -/
theorem pos_iff_exists_val (m : WildcardMagnitude) :
    0 < m ↔ ∃ x : ℝ≥0∞, m = .val x ∧ 0 < x := by
  cases m <;> simp

/-- `m < ⊤` iff `m = .val x` for some `x < ⊤`. -/
theorem lt_top_iff_exists_val (m : WildcardMagnitude) :
    m < ⊤ ↔ ∃ x : ℝ≥0∞, m = .val x ∧ x < ⊤ := by
  cases m <;> simp

/-- `0 < m ∧ m < ⊤` iff `m = .val x` for some `0 < x < ⊤`. -/
theorem pos_and_lt_top_iff (m : WildcardMagnitude) :
    0 < m ∧ m < ⊤ ↔ ∃ x : ℝ≥0∞, m = .val x ∧ 0 < x ∧ x < ⊤ := by
  cases m <;> simp

/-- `0 ≤ m₁ ∧ m₁ < m₂` iff `m₁ < m₂`. -/
theorem nonneg_and_lt_iff (m₁ m₂ : WildcardMagnitude) :
    0 ≤ m₁ ∧ m₁ < m₂ ↔ m₁ < m₂ := by
  cases m₁ with
  | wildcard => simp
  | val a =>
    cases m₂ with
    | wildcard => simp
    | val b => simp

/-- Strict anti-monotonicity of inversion on embedded magnitudes. -/
theorem inv_lt_inv_of_val {a b : ℝ≥0∞} (h : a < b) :
    (WildcardMagnitude.val b)⁻¹ < (WildcardMagnitude.val a)⁻¹ := by
  simpa using h

/-- Strict anti-monotonicity of inversion across `WildcardMagnitude`. -/
@[simp]
theorem inv_lt_inv {m₁ m₂ : WildcardMagnitude} : m₁⁻¹ < m₂⁻¹ ↔ m₂ < m₁ := by
  cases m₁ with
  | wildcard => cases m₂ <;> simp
  | val a => cases m₂ <;> simp

/-- `0 < m⁻¹` iff `m < ⊤`. -/
@[simp]
theorem inv_pos_iff {m : WildcardMagnitude} : 0 < m⁻¹ ↔ m < ⊤ := by
  cases m <;> simp [ENNReal.inv_pos, lt_top_iff_ne_top]

/-- `m⁻¹ < ⊤` iff `0 < m`. -/
@[simp]
theorem inv_lt_top_iff {m : WildcardMagnitude} : m⁻¹ < ⊤ ↔ 0 < m := by
  cases m <;> simp [ENNReal.inv_lt_top]

/-- Product of two positive elements in `WildcardMagnitude` is positive. -/
theorem mul_pos_of_pos {m₁ m₂ : WildcardMagnitude} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    0 < m₁ * m₂ := by
  rcases (pos_iff_exists_val m₁).1 h₁ with ⟨a, rfl, ha⟩
  rcases (pos_iff_exists_val m₂).1 h₂ with ⟨b, rfl, hb⟩
  rw [val_mul_val_of_ne_zero ha.ne' hb.ne', zero_lt_val]
  exact ENNReal.mul_pos ha.ne' hb.ne'

/-- Product of two finite elements in `WildcardMagnitude` is finite. -/
theorem mul_lt_top_of_lt_top {m₁ m₂ : WildcardMagnitude} (h₁ : m₁ < ⊤) (h₂ : m₂ < ⊤) :
    m₁ * m₂ < ⊤ := by
  rcases (lt_top_iff_exists_val m₁).1 h₁ with ⟨a, rfl, ha⟩
  rcases (lt_top_iff_exists_val m₂).1 h₂ with ⟨b, rfl, hb⟩
  rw [val_mul_val_of_ne_top ha.ne hb.ne, val_lt_top]
  exact ENNReal.mul_lt_top ha hb

/-- Neither endpoint of a strict inequality in `WildcardMagnitude` is `.wildcard`. -/
theorem ne_wildcard_of_lt {m₁ m₂ : WildcardMagnitude} (h : m₁ < m₂) :
    m₁ ≠ .wildcard ∧ m₂ ≠ .wildcard := by
  rcases (lt_iff_exists_val m₁ m₂).1 h with ⟨x, y, rfl, rfl, _⟩
  exact ⟨val_ne_wildcard x, val_ne_wildcard y⟩

/-- A strictly positive element of `WildcardMagnitude` is not `.wildcard`. -/
theorem ne_wildcard_of_pos {m : WildcardMagnitude} (h : 0 < m) : m ≠ .wildcard :=
  (ne_wildcard_of_lt h).2

/-- A finite element of `WildcardMagnitude` is not `.wildcard`. -/
theorem ne_wildcard_of_lt_top {m : WildcardMagnitude} (h : m < ⊤) : m ≠ .wildcard :=
  (ne_wildcard_of_lt h).1

/-- `0 ≤ m` if and only if `m ≠ .wildcard`. -/
theorem zero_le_iff_ne_wildcard {m : WildcardMagnitude} : 0 ≤ m ↔ m ≠ .wildcard := by
  cases m <;> simp [← val_zero]

/-- `m ≤ ⊤` if and only if `m ≠ .wildcard`. -/
theorem le_top_iff_ne_wildcard {m : WildcardMagnitude} : m ≤ ⊤ ↔ m ≠ .wildcard := by
  cases m <;> simp [← val_top]

/-- `m ≤ 0` if and only if `m = 0`. -/
@[simp]
theorem le_zero_iff {m : WildcardMagnitude} : m ≤ 0 ↔ m = 0 := by
  cases m <;> simp [← val_zero]

/-- `⊤ ≤ m` if and only if `m = ⊤`. -/
@[simp]
theorem top_le_iff {m : WildcardMagnitude} : ⊤ ≤ m ↔ m = ⊤ := by
  cases m <;> simp [← val_top]

/-- Anti-monotonicity of inversion across `WildcardMagnitude`. -/
@[simp]
theorem inv_le_inv {m₁ m₂ : WildcardMagnitude} : m₁⁻¹ ≤ m₂⁻¹ ↔ m₂ ≤ m₁ := by
  cases m₁ with
  | wildcard => cases m₂ <;> simp
  | val a => cases m₂ <;> simp

/-! ### The Matching Relation -/

/-- The matching relation $m_1 :\cong m_2$ on $\mathbb{M}^*$: $m_1$ is matched by $m_2$ when
either $m_1 = m_2$ or $m_2 = \ast$. -/
def matchedBy (m₁ m₂ : WildcardMagnitude) : Prop :=
  m₁ = m₂ ∨ m₂ = .wildcard

/-- Local infix notation `m₁ :≅ m₂` for `WildcardMagnitude.matchedBy m₁ m₂`. -/
local infixl:50 " :≅ " => matchedBy

/-- Definitional equality for `WildcardMagnitude.matchedBy`. -/
theorem matchedBy_def (m₁ m₂ : WildcardMagnitude) :
    (m₁ :≅ m₂) = (m₁ = m₂ ∨ m₂ = .wildcard) := rfl

/-- Characterization of `m₁ :≅ m₂`. -/
@[simp, grind =]
theorem matchedBy_iff (m₁ m₂ : WildcardMagnitude) :
    m₁ :≅ m₂ ↔ m₁ = m₂ ∨ m₂ = .wildcard := Iff.rfl

/-- If `m₁` is matched by a non-wildcard element `m₂`, then `m₁ = m₂`. -/
theorem eq_of_matchedBy_of_ne_wildcard {m₁ m₂ : WildcardMagnitude}
    (h : m₁ :≅ m₂) (hne : m₂ ≠ .wildcard) : m₁ = m₂ :=
  h.resolve_right hne

/-- Every element is matched by `.wildcard`. -/
theorem matchedBy_wildcard (m : WildcardMagnitude) : m :≅ .wildcard :=
  Or.inr rfl

/-- `.wildcard` is matched only by itself. -/
theorem eq_wildcard_of_wildcard_matchedBy {m : WildcardMagnitude} (h : .wildcard :≅ m) :
    m = .wildcard := by
  rcases h with rfl | rfl <;> rfl

/-- The matching relation is reflexive. -/
@[refl]
theorem matchedBy_refl (m : WildcardMagnitude) : m :≅ m :=
  Or.inl rfl

/-- The matching relation is transitive. -/
theorem matchedBy_trans {m₁ m₂ m₃ : WildcardMagnitude}
    (h12 : m₁ :≅ m₂) (h23 : m₂ :≅ m₃) : m₁ :≅ m₃ := by
  rcases eq_or_ne m₃ .wildcard with rfl | hne3
  · exact matchedBy_wildcard m₁
  · have h23_eq : m₂ = m₃ := eq_of_matchedBy_of_ne_wildcard h23 hne3
    have hne2 : m₂ ≠ .wildcard := h23_eq ▸ hne3
    have h12_eq : m₁ = m₂ := eq_of_matchedBy_of_ne_wildcard h12 hne2
    exact h12_eq.trans h23_eq ▸ matchedBy_refl m₃

/-- The matching relation is antisymmetric. -/
theorem matchedBy_antisymm {m₁ m₂ : WildcardMagnitude}
    (h12 : m₁ :≅ m₂) (h21 : m₂ :≅ m₁) : m₁ = m₂ := by
  rcases h12 with rfl | rfl
  · rfl
  · exact eq_wildcard_of_wildcard_matchedBy h21

/-- The matching relation is not symmetric. -/
theorem not_symmetric_matchedBy : ¬ Std.Symm WildcardMagnitude.matchedBy := by
  intro hsym
  have h : WildcardMagnitude.wildcard :≅ (0 : WildcardMagnitude) :=
    hsym.symm 0 .wildcard (matchedBy_wildcard 0)
  exact wildcard_ne_zero (eq_wildcard_of_wildcard_matchedBy h).symm

/-- Reflexivity typeclass instance for `WildcardMagnitude.matchedBy`. -/
instance isRefl_matchedBy : Std.Refl WildcardMagnitude.matchedBy :=
  ⟨matchedBy_refl⟩

/-- Transitivity typeclass instance for `WildcardMagnitude.matchedBy`. -/
instance isTrans_matchedBy : IsTrans WildcardMagnitude WildcardMagnitude.matchedBy :=
  ⟨fun _ _ _ ↦ matchedBy_trans⟩

/-- Antisymmetry typeclass instance for `WildcardMagnitude.matchedBy`. -/
instance isAntisymm_matchedBy : Std.Antisymm WildcardMagnitude.matchedBy :=
  ⟨fun _ _ ↦ matchedBy_antisymm⟩

/-- Partial-order relation instance for `WildcardMagnitude.matchedBy`. -/
instance isPartialOrder_matchedBy :
    IsPartialOrder WildcardMagnitude WildcardMagnitude.matchedBy := {}

/-- For every `m : WildcardMagnitude`, `1` is matched by `m * m⁻¹`. -/
theorem one_matchedBy_mul_inv (m : WildcardMagnitude) :
    (1 : WildcardMagnitude) :≅ m * m⁻¹ := by
  cases m with
  | wildcard => simp
  | val a =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rcases eq_or_ne a ⊤ with rfl | hat
      · simp
      · rw [inv_val, val_mul_val_of_pos_of_ne_top ha0.bot_lt hat,
          ENNReal.mul_inv_cancel ha0 hat, val_one]

/-- Multiplication preserves the matching relation in both arguments. -/
theorem matchedBy.mul {m₁ m₂ n₁ n₂ : WildcardMagnitude}
    (h₁ : m₁ :≅ n₁) (h₂ : m₂ :≅ n₂) : m₁ * m₂ :≅ n₁ * n₂ := by
  rcases h₁ with rfl | rfl
  · rcases h₂ with rfl | rfl
    · exact matchedBy_refl _
    · simp
  · simp

/-- Inversion preserves the matching relation. -/
theorem matchedBy.inv {m n : WildcardMagnitude} (h : m :≅ n) : m⁻¹ :≅ n⁻¹ := by
  rcases h with rfl | rfl
  · exact matchedBy_refl _
  · simp

/-- Division preserves the matching relation in both arguments. -/
theorem matchedBy.div {m₁ m₂ n₁ n₂ : WildcardMagnitude}
    (h₁ : m₁ :≅ n₁) (h₂ : m₂ :≅ n₂) : m₁ / m₂ :≅ n₁ / n₂ := by
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.div_eq_mul_inv]
  exact h₁.mul h₂.inv

/-- Addition preserves the matching relation in both arguments. -/
theorem matchedBy.add {m₁ m₂ n₁ n₂ : WildcardMagnitude}
    (h₁ : m₁ :≅ n₁) (h₂ : m₂ :≅ n₂) : m₁ + m₂ :≅ n₁ + n₂ := by
  rcases h₁ with rfl | rfl
  · rcases h₂ with rfl | rfl
    · exact matchedBy_refl _
    · simp
  · simp

/-- Finite sums preserve the matching relation pointwise. -/
theorem matchedBy_finset_sum {ι : Type*} {s : Finset ι} {f g : ι → WildcardMagnitude}
    (h : ∀ i ∈ s, f i :≅ g i) : (∑ i ∈ s, f i) :≅ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Finite products preserve the matching relation pointwise. -/
theorem matchedBy_finset_prod {ι : Type*} {s : Finset ι} {f g : ι → WildcardMagnitude}
    (h : ∀ i ∈ s, f i :≅ g i) : (∏ i ∈ s, f i) :≅ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

private theorem zero_pow_succ (n : ℕ) : (0 : WildcardMagnitude) ^ (n + 1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.pow_succ, ih, zero_mul_zero]

private theorem zero_zpow_pos_eq {k : ℤ} (hk : 0 < k) :
    (0 : WildcardMagnitude) ^ k = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  cases n with
  | zero => exact absurd rfl hk.ne'
  | succ n => rw [_root_.zpow_natCast, zero_pow_succ n]

private theorem zero_zpow_neg_eq {k : ℤ} (hk : k < 0) :
    (0 : WildcardMagnitude) ^ k = ⊤ := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk.le
  cases n with
  | zero => exact absurd rfl hk.ne
  | succ n => rw [_root_.zpow_neg, _root_.zpow_natCast, zero_pow_succ n, inv_zero]

private theorem zero_zpow_add_matchedBy (a b : ℤ) :
    (0 : WildcardMagnitude) ^ (a + b) :≅
      (0 : WildcardMagnitude) ^ a * (0 : WildcardMagnitude) ^ b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab : a + b < 0 := Int.add_neg ha hb
    rw [zero_zpow_neg_eq hab, zero_zpow_neg_eq ha, zero_zpow_neg_eq hb, top_mul_top]
  · simp
  · rw [zero_zpow_neg_eq ha, zero_zpow_pos_eq hb, top_mul_zero]
    exact matchedBy_wildcard _
  · simp
  · simp
  · simp
  · rw [zero_zpow_pos_eq ha, zero_zpow_neg_eq hb, zero_mul_top]
    exact matchedBy_wildcard _
  · simp
  · have hab : 0 < a + b := Int.add_pos ha hb
    rw [zero_zpow_pos_eq hab, zero_zpow_pos_eq ha, zero_zpow_pos_eq hb, zero_mul_zero]

private theorem wildcard_zpow_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    WildcardMagnitude.wildcard ^ k = .wildcard := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hk
    | succ n => rw [Int.ofNat_eq_natCast, _root_.zpow_natCast, _root_.pow_succ, mul_wildcard]
  | negSucc n =>
    rw [_root_.zpow_negSucc, _root_.pow_succ, mul_wildcard, inv_wildcard]

/-- For every `m : WildcardMagnitude` and `a b : ℤ`, `m ^ (a + b)` is matched by `m ^ a * m ^ b`. -/
theorem zpow_add_matchedBy (m : WildcardMagnitude) (a b : ℤ) :
    m ^ (a + b) :≅ m ^ a * m ^ b := by
  cases m with
  | wildcard =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rcases eq_or_ne b 0 with rfl | hb
      · simp
      · rw [wildcard_zpow_of_ne_zero ha, wildcard_zpow_of_ne_zero hb, wildcard_mul]
        exact matchedBy_wildcard _
  | val x =>
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using zero_zpow_add_matchedBy a b
    · rcases eq_or_ne x ⊤ with rfl | hxt
      · rw [val_top, ← inv_zero, inv_zpow', inv_zpow', inv_zpow', neg_add]
        exact zero_zpow_add_matchedBy (-a) (-b)
      · have hpos : 0 < x := hx0.bot_lt
        have hlt : x < ⊤ := hxt.lt_top
        rw [zpow_val hpos hlt, zpow_val hpos hlt, zpow_val hpos hlt,
          val_mul_val_of_pos_of_ne_top (ENNReal.zpow_pos hx0 hxt a)
            (ENNReal.zpow_ne_top hx0 hxt a),
          ENNReal.zpow_add hx0 hxt a b]

/-- Integer powers preserve the matching relation in the base. -/
theorem matchedBy.zpow {m n : WildcardMagnitude} (h : m :≅ n) (k : ℤ) : m ^ k :≅ n ^ k := by
  rcases h with rfl | rfl
  · exact matchedBy_refl _
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [wildcard_zpow_of_ne_zero hk]
      exact matchedBy_wildcard _

/-! ### Projection to `ℝ≥0∞` -/

/-- Projects `WildcardMagnitude` to `ℝ≥0∞`, mapping `.val x` to `x` and `.wildcard` to `0`. -/
def toENNReal : WildcardMagnitude → ℝ≥0∞
  | .val x => x
  | .wildcard => 0

/-- `toENNReal` is a left inverse to `WildcardMagnitude.val`. -/
@[simp]
theorem toENNReal_val (x : ℝ≥0∞) : (WildcardMagnitude.val x).toENNReal = x := rfl

/-- `toENNReal` sends `.wildcard` to `0`. -/
@[simp]
theorem toENNReal_wildcard : WildcardMagnitude.wildcard.toENNReal = 0 := rfl

/-- `toENNReal` sends `0` to `0`. -/
@[simp]
theorem toENNReal_zero : (0 : WildcardMagnitude).toENNReal = 0 := rfl

/-- `toENNReal` sends `1` to `1`. -/
@[simp]
theorem toENNReal_one : (1 : WildcardMagnitude).toENNReal = 1 := rfl

/-- `toENNReal` sends `⊤` to `⊤`. -/
@[simp]
theorem toENNReal_top : (⊤ : WildcardMagnitude).toENNReal = ⊤ := rfl

/-- Re-embedding `m.toENNReal` recovers `m` whenever `m ≠ .wildcard`. -/
theorem val_toENNReal_of_ne_wildcard {m : WildcardMagnitude} (h : m ≠ .wildcard) :
    WildcardMagnitude.val m.toENNReal = m := by
  cases m with
  | val x => rfl
  | wildcard => exact absurd rfl h

/-- `m ≠ .wildcard` if and only if `m = .val x` for some `x : ℝ≥0∞`. -/
theorem ne_wildcard_iff_exists_val (m : WildcardMagnitude) :
    m ≠ .wildcard ↔ ∃ x : ℝ≥0∞, m = .val x := by
  cases m <;> simp

/-- `m₁ * m₂ > 0` if and only if both `m₁ > 0` and `m₂ > 0`. -/
@[simp]
theorem mul_pos_iff {m₁ m₂ : WildcardMagnitude} : 0 < m₁ * m₂ ↔ 0 < m₁ ∧ 0 < m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_pos_of_pos h.1 h.2⟩
  cases m₁ with
  | wildcard => simp at h
  | val a =>
    cases m₂ with
    | wildcard => simp at h
    | val b =>
      by_cases hab : (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0)
      · rw [val_mul_val, ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn)] at h
        exact absurd h (not_lt_wildcard _)
      · rw [val_mul_val_of_ne hab, zero_lt_val] at h
        rcases eq_or_ne a 0 with rfl | ha0
        · simp at h
        · rcases eq_or_ne b 0 with rfl | hb0
          · simp at h
          · exact ⟨ha0.bot_lt, hb0.bot_lt⟩

/-- `m₁ * m₂ < ⊤` if and only if both `m₁ < ⊤` and `m₂ < ⊤`. -/
@[simp]
theorem mul_lt_top_iff {m₁ m₂ : WildcardMagnitude} : m₁ * m₂ < ⊤ ↔ m₁ < ⊤ ∧ m₂ < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_lt_top_of_lt_top h.1 h.2⟩
  cases m₁ with
  | wildcard => simp at h
  | val a =>
    cases m₂ with
    | wildcard => simp at h
    | val b =>
      by_cases hab : (a = 0 ∧ b = ⊤) ∨ (a = ⊤ ∧ b = 0)
      · rw [val_mul_val, ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn)] at h
        exact absurd h (not_wildcard_lt _)
      · rw [val_mul_val_of_ne hab, val_lt_top, ENNReal.mul_lt_top_iff] at h
        rcases h with ⟨ha, hb⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact ⟨ha, hb⟩
        · exact ⟨val_zero ▸ zero_lt_val.2 ENNReal.zero_lt_top,
            val_lt_top.2 (Ne.lt_top fun hb ↦ hab (Or.inl ⟨rfl, hb⟩))⟩
        · exact ⟨val_lt_top.2 (Ne.lt_top fun ha ↦ hab (Or.inr ⟨ha, rfl⟩)),
            val_zero ▸ zero_lt_val.2 ENNReal.zero_lt_top⟩

/-- `m⁻¹ * m = 1` when `0 < m < ⊤`. -/
theorem inv_mul_cancel_of_pos_of_lt_top {m : WildcardMagnitude} (h0 : 0 < m) (ht : m < ⊤) :
    m⁻¹ * m = 1 := by
  rcases (pos_and_lt_top_iff m).1 ⟨h0, ht⟩ with ⟨x, rfl, hx0, hxt⟩
  rw [inv_val, val_mul_val_of_pos_of_ne_top (ENNReal.inv_pos.2 hxt.ne)
    (ENNReal.inv_lt_top.2 hx0).ne, ENNReal.inv_mul_cancel hx0.ne' hxt.ne, val_one]

/-- `m * m⁻¹ = 1` when `0 < m < ⊤`. -/
theorem mul_inv_cancel_of_pos_of_lt_top {m : WildcardMagnitude} (h0 : 0 < m) (ht : m < ⊤) :
    m * m⁻¹ = 1 := by
  rw [_root_.mul_comm]
  exact inv_mul_cancel_of_pos_of_lt_top h0 ht

/-- `x / y = .wildcard` iff `x = .wildcard`, `y = .wildcard`, `(x = 0 ∧ y = 0)`, or
`(x = ⊤ ∧ y = ⊤)`. -/
theorem div_eq_wildcard_iff (x y : WildcardMagnitude) :
    x / y = .wildcard ↔
      x = .wildcard ∨ y = .wildcard ∨ (x = 0 ∧ y = 0) ∨ (x = ⊤ ∧ y = ⊤) := by
  rw [WildcardMagnitude.div_eq_mul_inv, mul_eq_wildcard_iff, inv_eq_wildcard_iff,
    inv_eq_top_iff, inv_eq_zero_iff]

/-- Quotient of a positive element by a finite element is positive. -/
theorem div_pos_of_pos_of_lt_top {x y : WildcardMagnitude} (hx : 0 < x) (hy : y < ⊤) :
    0 < x / y := by
  rw [WildcardMagnitude.div_eq_mul_inv]
  exact mul_pos_of_pos hx (inv_pos_iff.2 hy)

/-- Quotient of a finite element by a positive element is finite. -/
theorem div_lt_top_of_lt_top_of_pos {x y : WildcardMagnitude} (hx : x < ⊤) (hy : 0 < y) :
    x / y < ⊤ := by
  rw [WildcardMagnitude.div_eq_mul_inv]
  exact mul_lt_top_of_lt_top hx (inv_lt_top_iff.2 hy)

/-- Canceling a positive finite common factor `(a * c) / (b * c) = a / b`. -/
theorem mul_div_mul_cancel_of_pos_of_lt_top (a b : WildcardMagnitude) {c : WildcardMagnitude}
    (hc0 : 0 < c) (hct : c < ⊤) : (a * c) / (b * c) = a / b := by
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.div_eq_mul_inv,
    WildcardMagnitude.mul_inv, _root_.mul_assoc a c (b⁻¹ * c⁻¹),
    _root_.mul_left_comm c b⁻¹ c⁻¹, mul_inv_cancel_of_pos_of_lt_top hc0 hct, _root_.mul_one]

/-- Canceling a positive finite middle term `(a / b) * (b / c) = a / c`. -/
theorem div_mul_div_of_pos_of_lt_top (a c : WildcardMagnitude) {b : WildcardMagnitude}
    (hb0 : 0 < b) (hbt : b < ⊤) : (a / b) * (b / c) = a / c := by
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.div_eq_mul_inv,
    WildcardMagnitude.div_eq_mul_inv, _root_.mul_assoc a b⁻¹ (b * c⁻¹),
    ← _root_.mul_assoc b⁻¹ b c⁻¹, inv_mul_cancel_of_pos_of_lt_top hb0 hbt, _root_.one_mul]

/-- A finite sum in `WildcardMagnitude` is not `.wildcard` iff no summand is `.wildcard`. -/
theorem finset_sum_ne_wildcard_iff {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude) :
    (∑ i ∈ s, f i) ≠ .wildcard ↔ ∀ i ∈ s, f i ≠ .wildcard := by
  rw [ne_eq, finset_sum_eq_wildcard_iff]
  push Not
  rfl

/-- A finite sum in `WildcardMagnitude` equals `0` iff every summand equals `0`. -/
theorem finset_sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.forall_mem_cons, ← ih]
    cases f a with
    | wildcard => simp
    | val x =>
      cases ∑ i ∈ s, f i with
      | wildcard => simp
      | val y =>
        rw [val_add_val, ← val_zero, val_inj, val_inj, val_inj, add_eq_zero]

/-- A finite sum in `WildcardMagnitude` is `< ⊤` iff every summand is `< ⊤`. -/
theorem finset_sum_lt_top_iff {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude) :
    (∑ i ∈ s, f i) < ⊤ ↔ ∀ i ∈ s, f i < ⊤ := by
  induction s using Finset.cons_induction_on with
  | empty => simp [← val_zero, ← val_top]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.forall_mem_cons, ← ih]
    cases f a with
    | wildcard => simp
    | val x =>
      cases ∑ i ∈ s, f i with
      | wildcard => simp
      | val y => simp [ENNReal.add_lt_top]

/-- A finite sum in `WildcardMagnitude` is positive iff no summand is `.wildcard` and at least
one summand is positive. -/
theorem finset_sum_pos_iff {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude) :
    0 < ∑ i ∈ s, f i ↔ (∀ i ∈ s, f i ≠ .wildcard) ∧ ∃ i ∈ s, 0 < f i := by
  induction s using Finset.cons_induction_on with
  | empty => simp [← val_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.forall_mem_cons, Finset.exists_mem_cons]
    cases ha_v : f a with
    | wildcard => simp
    | val x =>
      cases hs_v : ∑ i ∈ s, f i with
      | wildcard =>
        have hnw : ¬ ∀ i ∈ s, f i ≠ .wildcard :=
          fun h ↦ (finset_sum_ne_wildcard_iff s f).2 h hs_v
        simp [hnw]
      | val y =>
        have hw : ∀ i ∈ s, f i ≠ .wildcard :=
          (finset_sum_ne_wildcard_iff s f).1 (hs_v ▸ val_ne_wildcard y)
        rw [val_add_val, zero_lt_val, add_pos_iff]
        have hs0 : 0 < y ↔ ∃ i ∈ s, 0 < f i := by
          have ih' := ih
          rw [hs_v, zero_lt_val] at ih'
          exact ⟨fun hy ↦ (ih'.1 hy).2, fun hex ↦ ih'.2 ⟨hw, hex⟩⟩
        rw [hs0]
        exact ⟨fun h ↦ ⟨⟨val_ne_wildcard x, hw⟩, h⟩, fun h ↦ h.2⟩

/-- Right-distributivity of multiplication by a positive finite magnitude over finite sums. -/
theorem finset_sum_mul_of_pos_of_lt_top {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude)
    {c : WildcardMagnitude} (hc0 : 0 < c) (hct : c < ⊤) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
  rcases (pos_and_lt_top_iff c).1 ⟨hc0, hct⟩ with ⟨r, rfl, hr0, hrt⟩
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← val_zero,
      val_mul_val_of_ne (by simp [hrt.ne]), zero_mul, val_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    cases f a with
    | wildcard => simp
    | val x =>
      cases ∑ i ∈ s, f i with
      | wildcard => simp
      | val y =>
        rw [val_add_val,
          val_mul_val_of_ne (by simp [hr0.ne', hrt.ne]),
          val_mul_val_of_ne (by simp [hr0.ne', hrt.ne]),
          val_mul_val_of_ne (by simp [hr0.ne', hrt.ne]),
          val_add_val, _root_.add_mul]

/-- Left-distributivity of multiplication by a positive finite magnitude over finite sums. -/
theorem mul_finset_sum_of_pos_of_lt_top {ι : Type*} (s : Finset ι) (f : ι → WildcardMagnitude)
    {c : WildcardMagnitude} (hc0 : 0 < c) (hct : c < ⊤) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
  simp_rw [_root_.mul_comm c]
  exact finset_sum_mul_of_pos_of_lt_top s f hc0 hct

end WildcardMagnitude

/-- Scoped infix notation `m₁ :≅ m₂` for `WildcardMagnitude.matchedBy m₁ m₂`. -/
scoped infixl:50 " :≅ " => WildcardMagnitude.matchedBy

end Papers.arxiv_2212_14555
