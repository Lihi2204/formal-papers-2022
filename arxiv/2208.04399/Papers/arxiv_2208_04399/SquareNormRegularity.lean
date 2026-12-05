module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Papers.arxiv_2208_04399.ExpanderMixing

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Square-Norm and Weak Hypergraph Regularity

Formalizes Sections 2.1–2.2 of `arXiv:2208.04399` under standard Lean axioms: uniform rectangle
averages `rectUniformAvg`, the 2D square-norm `boxNorm2D`, Proposition 2.1,
Lemma 2.2, finite $\sigma$-algebra atoms (`measurableAtom`,
`measurableAtomSet`), generator complexity `sigmaAlgebraComplexity`, discrete conditional
expectation `finiteCondExp`, and the weak regularity lemma Lemma 2.3.

## Main declarations

* `Papers.arxiv_2208_04399.rectUniformAvg`, `boxNorm2D`,
  `pow_four_univExpect_le_rectUniformAvg_self`, `pow_four_card_div_le_rectUniformAvg_indicator`,
  `abs_rectUniformAvg_le_mul_boxNorm2D`, `abs_rectUniformAvg_le_min_boxNorm2D`,
  `rectUniformAvg_le_min_boxNorm2D`, `abs_rectUniformAvg_sub_le_of_mem_Icc_zero_one`:
  uniform rectangle average, 2D square-norm, , and .
* `Papers.arxiv_2208_04399.measurableAtom`, `measurableAtomSet`, `measurableAtom_prod`,
  `sigmaAlgebraComplexity`, `card_measurableAtomSet_le_two_pow_sigmaAlgebraComplexity`,
  `finiteCondExp`, `finiteCondExp_indicator_prod`, `finiteCondExp_prod_eq_sum_measurableAtomSet`,
  `exists_measurableSpace_boxNorm2D_sub_finiteCondExp_le`:
  finite $\sigma$-algebra atoms, complexity, conditional expectation, and .

## Source correspondence

* `main.tex` (`arXiv:2208.04399`), lines 218–262 and lines 264–281.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset MeasureTheory

/-! ### 1. Uniform Rectangle Average `rectUniformAvg` and 2D Box Norm `boxNorm2D` -/

section SquareNorm

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Uniform rectangle expectation $M(f_1, f_2, f_3, f_4)$ on $V_1 \times V_2$. -/
noncomputable def rectUniformAvg (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) : ℝ :=
  ((Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2)⁻¹ *
    ∑ a : V₁, ∑ b : V₁, ∑ c : V₂, ∑ d : V₂, f₁ (a, c) * f₂ (a, d) * f₃ (b, c) * f₄ (b, d)

/-- Definitional expansion of `rectUniformAvg`. -/
theorem rectUniformAvg_def (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₁ f₂ f₃ f₄ = ((Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2)⁻¹ *
      ∑ a : V₁, ∑ b : V₁, ∑ c : V₂, ∑ d : V₂, f₁ (a, c) * f₂ (a, d) * f₃ (b, c) * f₄ (b, d) := by
  rfl

/-- `rectUniformAvg` vanishes when its first argument is `0`. -/
@[simp] theorem rectUniformAvg_zero_one (f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg 0 f₂ f₃ f₄ = 0 := by simp [rectUniformAvg_def]

/-- `rectUniformAvg` vanishes when its second argument is `0`. -/
@[simp] theorem rectUniformAvg_zero_two (f₁ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₁ 0 f₃ f₄ = 0 := by simp [rectUniformAvg_def]

/-- `rectUniformAvg` vanishes when its third argument is `0`. -/
@[simp] theorem rectUniformAvg_zero_three (f₁ f₂ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₁ f₂ 0 f₄ = 0 := by simp [rectUniformAvg_def]

/-- `rectUniformAvg` vanishes when its fourth argument is `0`. -/
@[simp] theorem rectUniformAvg_zero_four (f₁ f₂ f₃ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₁ f₂ f₃ 0 = 0 := by simp [rectUniformAvg_def]

/-- Symmetry of `rectUniformAvg` under swapping $a \leftrightarrow b$ in $V_1$. -/
theorem rectUniformAvg_swap_first (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₃ f₄ f₁ f₂ = rectUniformAvg f₁ f₂ f₃ f₄ := by
  rw [rectUniformAvg_def, rectUniformAvg_def, sum_comm]; congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `rectUniformAvg` under swapping $c \leftrightarrow d$ in $V_2$. -/
theorem rectUniformAvg_swap_second (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    rectUniformAvg f₂ f₁ f₄ f₃ = rectUniformAvg f₁ f₂ f₃ f₄ := by
  rw [rectUniformAvg_def, rectUniformAvg_def]; congr 1
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem sum_four_swap {α β : Type*} [Fintype α] [Fintype β] (φ : α → α → β → β → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : β, ∑ d : β, φ a b c d) =
      ∑ c : β, ∑ d : β, ∑ a : α, ∑ b : α, φ a b c d :=
  (by simp_rw [Fintype.sum_prod_type] : _ = ∑ p : α × α, ∑ q : β × β, φ p.1 p.2 q.1 q.2).trans
    (sum_comm.trans (by simp_rw [Fintype.sum_prod_type]))

private theorem rectUniformAvg_comp_swap {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f₁ f₂ f₃ f₄ : W₁ × W₂ → ℝ) :
    rectUniformAvg (f₁ ∘ Prod.swap) (f₃ ∘ Prod.swap) (f₂ ∘ Prod.swap) (f₄ ∘ Prod.swap) =
      rectUniformAvg f₁ f₂ f₃ f₄ := by
  rw [rectUniformAvg_def, rectUniformAvg_def, mul_comm ((Fintype.card W₂ : ℝ) ^ 2), sum_four_swap]
  congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp; ring

/-- Multilinear Boolean-cube expansion of `rectUniformAvg (g + h) (g + h) (g + h) (g + h)`. -/
theorem rectUniformAvg_add_self (g h : V₁ × V₂ → ℝ) :
    rectUniformAvg (g + h) (g + h) (g + h) (g + h) =
      ∑ ω : Fin 4 → Bool, rectUniformAvg (if ω 0 then g else h) (if ω 1 then g else h)
        (if ω 2 then g else h) (if ω 3 then g else h) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    ⟨fun ⟨b₀, b₁, b₂, b₃⟩ i ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃,
      fun ω ↦ (ω 0, ω 1, ω 2, ω 3), fun ⟨_, _, _, _⟩ ↦ rfl, fun ω ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, rectUniformAvg_def, Pi.add_apply, ← mul_add, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Rectangle average of four Cartesian-product `{0, 1}`-indicators. -/
theorem rectUniformAvg_indicator_prod [DecidableEq V₁] [DecidableEq V₂]
    (B₁ B₂ B₃ B₄ : Finset V₁) (C₁ C₂ C₃ C₄ : Finset V₂) :
    rectUniformAvg (((B₁ ×ˢ C₁ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1)
        (((B₂ ×ˢ C₂ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1)
        (((B₃ ×ˢ C₃ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1)
        (((B₄ ×ˢ C₄ : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator 1) =
      univExpect (((B₁ ∩ B₂ : Finset V₁) : Set V₁).indicator 1) *
        univExpect (((B₃ ∩ B₄ : Finset V₁) : Set V₁).indicator 1) *
        univExpect (((C₁ ∩ C₃ : Finset V₂) : Set V₂).indicator 1) *
        univExpect (((C₂ ∩ C₄ : Finset V₂) : Set V₂).indicator 1) := by
  have hp (B : Finset V₁) (C : Finset V₂) (a : V₁) (c : V₂) :
      ((B ×ˢ C : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) (a, c) =
        (B : Set V₁).indicator 1 a * (C : Set V₂).indicator 1 c := by
    by_cases ha : a ∈ B <;> by_cases hc : c ∈ C <;> simp [ha, hc]
  have hi₁ (X Y : Finset V₁) (a : V₁) : (X : Set V₁).indicator (1 : V₁ → ℝ) a *
      (Y : Set V₁).indicator 1 a = ((X ∩ Y : Finset V₁) : Set V₁).indicator 1 a := by
    by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;> simp [hx, hy]
  have hi₂ (X Y : Finset V₂) (c : V₂) : (X : Set V₂).indicator (1 : V₂ → ℝ) c *
      (Y : Set V₂).indicator 1 c = ((X ∩ Y : Finset V₂) : Set V₂).indicator 1 c := by
    by_cases hx : c ∈ X <;> by_cases hy : c ∈ Y <;> simp [hx, hy]
  rw [rectUniformAvg_def]; simp_rw [show ∀ (a b : V₁) (c d : V₂),
      ((B₁ ×ˢ C₁ : Finset _) : Set _).indicator (1 : V₁ × V₂ → ℝ) (a, c) *
        ((B₂ ×ˢ C₂ : Finset _) : Set _).indicator 1 (a, d) *
        ((B₃ ×ˢ C₃ : Finset _) : Set _).indicator 1 (b, c) *
        ((B₄ ×ˢ C₄ : Finset _) : Set _).indicator 1 (b, d) =
      ((B₁ ∩ B₂ : Finset V₁) : Set V₁).indicator 1 a * (((B₃ ∩ B₄ : Finset V₁) : Set V₁).indicator
        1 b * (((C₁ ∩ C₃ : Finset V₂) : Set V₂).indicator 1 c *
          ((C₂ ∩ C₄ : Finset V₂) : Set V₂).indicator 1 d)) by
      intro _ _ _ _; simp only [hp, ← hi₁, ← hi₂]; ring,
    ← mul_sum, ← sum_mul, univExpect_def, sq, mul_inv]; ring

private theorem rectUniformAvg_pair_first {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f g : W₁ × W₂ → ℝ) :
    rectUniformAvg f f g g = ((Fintype.card W₁ : ℝ) ^ 2 * (Fintype.card W₂ : ℝ) ^ 2)⁻¹ *
      ∑ a : W₁, ∑ b : W₁, (∑ c : W₂, f (a, c) * g (b, c)) ^ 2 := by
  rw [rectUniformAvg_def]; congr 1; refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [sq, sum_mul]; exact sum_congr rfl fun _ _ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private theorem rectUniformAvg_pair_second (f g : V₁ × V₂ → ℝ) :
    rectUniformAvg f g f g = ((Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2)⁻¹ *
      ∑ c : V₂, ∑ d : V₂, (∑ a : V₁, f (a, c) * g (a, d)) ^ 2 := by
  rw [← rectUniformAvg_comp_swap, rectUniformAvg_pair_first, mul_comm ((Fintype.card V₂ : ℝ) ^ 2)]
  rfl

/-- Nonnegativity of `rectUniformAvg f f f f`. -/
theorem rectUniformAvg_self_nonneg (f : V₁ × V₂ → ℝ) : 0 ≤ rectUniformAvg f f f f := by
  rw [rectUniformAvg_pair_first]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Two-dimensional square-norm $M(f, f, f, f)^{1/4}$ on $V_1 \times V_2$. -/
noncomputable def boxNorm2D (f : V₁ × V₂ → ℝ) : ℝ := (rectUniformAvg f f f f) ^ (1 / 4 : ℝ)

/-- Definitional expansion of `boxNorm2D`. -/
theorem boxNorm2D_def (f : V₁ × V₂ → ℝ) : boxNorm2D f = (rectUniformAvg f f f f) ^ (1 / 4 : ℝ) := by
  rfl

/-- Nonnegativity of `boxNorm2D`. -/
theorem boxNorm2D_nonneg (f : V₁ × V₂ → ℝ) : 0 ≤ boxNorm2D f :=
  Real.rpow_nonneg (rectUniformAvg_self_nonneg f) _

/-- Fourth-power identity `boxNorm2D f ^ 4 = rectUniformAvg f f f f`. -/
@[simp] theorem boxNorm2D_pow_four (f : V₁ × V₂ → ℝ) :
    boxNorm2D f ^ 4 = rectUniformAvg f f f f := by
  rw [boxNorm2D_def, ← Real.rpow_natCast, ← Real.rpow_mul (rectUniformAvg_self_nonneg f)]; norm_num

/-- `boxNorm2D` of the zero function is `0`. -/
@[simp] theorem boxNorm2D_zero : boxNorm2D (0 : V₁ × V₂ → ℝ) = 0 := by simp [boxNorm2D_def]

/-- Negation invariance of `boxNorm2D`. -/
@[simp] theorem boxNorm2D_neg (f : V₁ × V₂ → ℝ) : boxNorm2D (-f) = boxNorm2D f := by
  rw [boxNorm2D_def, boxNorm2D_def]; congr 1; simp only [rectUniformAvg_def, Pi.neg_apply]; congr 1
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem mul_four_le_first {a b c d : ℝ} (ha : 0 ≤ a)
    (hb₀ : 0 ≤ b) (hb : b ≤ 1) (hc₀ : 0 ≤ c) (hc : c ≤ 1) (hd : d ≤ 1) :
    a * b * c * d ≤ a :=
  (show a * b * c * d = a * (b * (c * d)) by ring).trans_le <|
    (mul_le_mul_of_nonneg_left (by nlinarith [show c * d ≤ 1 by nlinarith]) ha).trans_eq (mul_one a)

/-- Pointwise bound `|f p| ≤ 1` implies `boxNorm2D f ≤ 1`. -/
theorem boxNorm2D_le_one_of_forall_abs_le {f : V₁ × V₂ → ℝ} (hf : ∀ p, |f p| ≤ 1) :
    boxNorm2D f ≤ 1 := by
  rw [boxNorm2D_def]; refine Real.rpow_le_one (rectUniformAvg_self_nonneg f) ?_ (by positivity)
  by_cases hcard : (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2 = 0
  · simp [rectUniformAvg_def, hcard]
  · rw [rectUniformAvg_def, inv_mul_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hcard))]
    exact (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
      (le_abs_self _).trans (by
        simp only [abs_mul]; exact (mul_four_le_first (abs_nonneg _) (abs_nonneg _) (hf _)
          (abs_nonneg _) (hf _) (hf _)).trans (hf _))).trans_eq (by simp [sq]; ring)

/-- **Cauchy–Schwarz rectangle lower bound (functional form)**:
$(\mathbb{E} f)^4 \le M(f, f, f, f)$. -/
theorem pow_four_univExpect_le_rectUniformAvg_self [Nonempty V₁] [Nonempty V₂]
    (f : V₁ × V₂ → ℝ) : univExpect f ^ 4 ≤ rectUniformAvg f f f f := by
  have hn₁ : (0 : ℝ) < Fintype.card V₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂ : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
  let S₁ : ℝ := ∑ a : V₁, ∑ c : V₂, f (a, c)
  have hcs1 :
      S₁ ^ 2 ≤ (Fintype.card V₁ : ℝ) * ∑ p : V₂ × V₂, ∑ a : V₁, f (a, p.1) * f (a, p.2) := by
    have hsq (a : V₁) : (∑ c : V₂, f (a, c)) ^ 2 = ∑ p : V₂ × V₂, f (a, p.1) * f (a, p.2) := by
      rw [sq, ← univ_product_univ, sum_product, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]
    simpa [S₁, hsq, sum_comm (s := (univ : Finset V₁))] using
      sq_sum_le_card_mul_sum_sq (s := (univ : Finset V₁)) (f := fun a ↦ ∑ c : V₂, f (a, c))
  have hcs2 : (∑ p : V₂ × V₂, ∑ a : V₁, f (a, p.1) * f (a, p.2)) ^ 2 ≤
      (Fintype.card V₂ : ℝ) ^ 2 * ∑ c : V₂, ∑ d : V₂, (∑ a : V₁, f (a, c) * f (a, d)) ^ 2 := by
    simpa [Fintype.card_prod, sq, ← univ_product_univ, sum_product] using
      sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V₂ × V₂)))
        (f := fun p : V₂ × V₂ ↦ ∑ a : V₁, f (a, p.1) * f (a, p.2))
  have hpow4 : S₁ ^ 4 ≤ (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2 *
      ∑ c : V₂, ∑ d : V₂, (∑ a : V₁, f (a, c) * f (a, d)) ^ 2 :=
    (show S₁ ^ 4 = (S₁ ^ 2) ^ 2 by ring).trans_le <| (pow_le_pow_left₀ (sq_nonneg S₁) hcs1 2).trans
      (by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
  rw [univExpect_def, Fintype.card_prod, Nat.cast_mul, ← univ_product_univ, sum_product,
    rectUniformAvg_pair_second, mul_pow]
  exact (mul_le_mul_of_nonneg_left hpow4 (by positivity)).trans_eq
    (by field_simp [hn₁.ne', hn₂.ne'])

/-- **Cauchy–Schwarz rectangle lower bound (set-indicator form)**:
$(|S| / (|V_1| |V_2|))^4 \le M(S, S, S, S)$. -/
theorem pow_four_card_div_le_rectUniformAvg_indicator [Nonempty V₁] [Nonempty V₂]
    (S : Finset (V₁ × V₂)) :
    ((#S : ℝ) / ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))) ^ 4 ≤
      rectUniformAvg ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ))
        ((S : Set (V₁ × V₂)).indicator 1) ((S : Set (V₁ × V₂)).indicator 1)
        ((S : Set (V₁ × V₂)).indicator 1) := by
  simpa [univExpect_indicator, Fintype.card_prod, Nat.cast_mul] using
    pow_four_univExpect_le_rectUniformAvg_self ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ))

private theorem rectUniformAvg_sq_le_pair_first {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (f₁ f₂ f₃ f₄ : W₁ × W₂ → ℝ) :
    rectUniformAvg f₁ f₂ f₃ f₄ ^ 2 ≤ rectUniformAvg f₁ f₁ f₃ f₃ * rectUniformAvg f₂ f₂ f₄ f₄ := by
  let C : ℝ := ((Fintype.card W₁ : ℝ) ^ 2 * (Fintype.card W₂ : ℝ) ^ 2)⁻¹
  have hrew : rectUniformAvg f₁ f₂ f₃ f₄ = C * ∑ p : W₁ × W₁,
      (∑ c : W₂, f₁ (p.1, c) * f₃ (p.2, c)) * (∑ d : W₂, f₂ (p.1, d) * f₄ (p.2, d)) := by
    rw [rectUniformAvg_def, ← univ_product_univ, sum_product]; congr 1
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, mul_pow, rectUniformAvg_pair_first, rectUniformAvg_pair_first,
    ← univ_product_univ, sum_product]
  exact (mul_le_mul_of_nonneg_left (by
    simpa only [← univ_product_univ, sum_product] using sum_mul_sq_le_sq_mul_sq
      (univ : Finset (W₁ × W₁)) (fun p ↦ ∑ c : W₂, f₁ (p.1, c) * f₃ (p.2, c))
      (fun p ↦ ∑ d : W₂, f₂ (p.1, d) * f₄ (p.2, d))) (sq_nonneg C)).trans_eq (by dsimp [C]; ring)

/-- **Gowers–Cauchy–Schwarz inequality (multiplicative form)**:
$|M(f_1, f_2, f_3, f_4)| \le \prod_{i=1}^4 \lVert f_i \rVert_{\square(V_1 \times V_2)}$. -/
theorem abs_rectUniformAvg_le_mul_boxNorm2D (f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ) :
    |rectUniformAvg f₁ f₂ f₃ f₄| ≤
      boxNorm2D f₁ * boxNorm2D f₂ * boxNorm2D f₃ * boxNorm2D f₄ := by
  have hcs2 (g h : V₁ × V₂ → ℝ) :
      rectUniformAvg g g h h ^ 2 ≤ rectUniformAvg g g g g * rectUniformAvg h h h h := by
    have h := rectUniformAvg_sq_le_pair_first (g ∘ Prod.swap) (h ∘ Prod.swap)
      (g ∘ Prod.swap) (h ∘ Prod.swap)
    rwa [rectUniformAvg_comp_swap, rectUniformAvg_comp_swap, rectUniformAvg_comp_swap] at h
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (mul_nonneg (mul_nonneg (mul_nonneg (boxNorm2D_nonneg _) (boxNorm2D_nonneg _))
      (boxNorm2D_nonneg _)) (boxNorm2D_nonneg _)) ?_
  calc |rectUniformAvg f₁ f₂ f₃ f₄| ^ 4 = (rectUniformAvg f₁ f₂ f₃ f₄ ^ 2) ^ 2 :=
        (show _ = (|rectUniformAvg f₁ f₂ f₃ f₄| ^ 2) ^ 2 by ring).trans (by rw [sq_abs])
    _ ≤ (rectUniformAvg f₁ f₁ f₃ f₃ * rectUniformAvg f₂ f₂ f₄ f₄) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (rectUniformAvg_sq_le_pair_first f₁ f₂ f₃ f₄) 2
    _ = rectUniformAvg f₁ f₁ f₃ f₃ ^ 2 * rectUniformAvg f₂ f₂ f₄ f₄ ^ 2 := by ring
    _ ≤ (rectUniformAvg f₁ f₁ f₁ f₁ * rectUniformAvg f₃ f₃ f₃ f₃) *
          (rectUniformAvg f₂ f₂ f₂ f₂ * rectUniformAvg f₄ f₄ f₄ f₄) :=
        mul_le_mul (hcs2 f₁ f₃) (hcs2 f₂ f₄) (sq_nonneg _)
          (mul_nonneg (rectUniformAvg_self_nonneg _) (rectUniformAvg_self_nonneg _))
    _ = (boxNorm2D f₁ * boxNorm2D f₂ * boxNorm2D f₃ * boxNorm2D f₄) ^ 4 := by
        simp only [mul_pow, boxNorm2D_pow_four]; ring

private theorem abs_rectUniformAvg_le_first (f₁ : V₁ × V₂ → ℝ) {f₂ f₃ f₄ : V₁ × V₂ → ℝ}
    (hf₂ : ∀ p, |f₂ p| ≤ 1) (hf₃ : ∀ p, |f₃ p| ≤ 1) (hf₄ : ∀ p, |f₄ p| ≤ 1) :
    |rectUniformAvg f₁ f₂ f₃ f₄| ≤ boxNorm2D f₁ :=
  (abs_rectUniformAvg_le_mul_boxNorm2D _ _ _ _).trans (mul_four_le_first (boxNorm2D_nonneg _)
    (boxNorm2D_nonneg _) (boxNorm2D_le_one_of_forall_abs_le hf₂) (boxNorm2D_nonneg _)
    (boxNorm2D_le_one_of_forall_abs_le hf₃) (boxNorm2D_le_one_of_forall_abs_le hf₄))

/-- **Gowers–Cauchy–Schwarz inequality (absolute-value min form)**: for
$f_i : V_1 \times V_2 \to [-1, 1]$,
$|M(f_1, f_2, f_3, f_4)| \le \min_i \lVert f_i \rVert_{\square(V_1 \times V_2)}$. -/
theorem abs_rectUniformAvg_le_min_boxNorm2D {f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ} (hf₁ : ∀ p, |f₁ p| ≤ 1)
    (hf₂ : ∀ p, |f₂ p| ≤ 1) (hf₃ : ∀ p, |f₃ p| ≤ 1) (hf₄ : ∀ p, |f₄ p| ≤ 1) :
    |rectUniformAvg f₁ f₂ f₃ f₄| ≤
      min (min (boxNorm2D f₁) (boxNorm2D f₂)) (min (boxNorm2D f₃) (boxNorm2D f₄)) := by
  refine le_min (le_min (abs_rectUniformAvg_le_first f₁ hf₂ hf₃ hf₄) ?_) (le_min ?_ ?_)
  · rw [← rectUniformAvg_swap_second]; exact abs_rectUniformAvg_le_first f₂ hf₁ hf₄ hf₃
  · rw [← rectUniformAvg_swap_first]; exact abs_rectUniformAvg_le_first f₃ hf₄ hf₁ hf₂
  · rw [← rectUniformAvg_swap_first, ← rectUniformAvg_swap_second]
    exact abs_rectUniformAvg_le_first f₄ hf₃ hf₂ hf₁

/-- **Gowers–Cauchy–Schwarz inequality**: for $f_i : V_1 \times V_2 \to [-1, 1]$,
$M(f_1, f_2, f_3, f_4) \le \min_i \lVert f_i \rVert_{\square(V_1 \times V_2)}$. -/
theorem rectUniformAvg_le_min_boxNorm2D {f₁ f₂ f₃ f₄ : V₁ × V₂ → ℝ} (hf₁ : ∀ p, |f₁ p| ≤ 1)
    (hf₂ : ∀ p, |f₂ p| ≤ 1) (hf₃ : ∀ p, |f₃ p| ≤ 1) (hf₄ : ∀ p, |f₄ p| ≤ 1) :
    rectUniformAvg f₁ f₂ f₃ f₄ ≤
      min (min (boxNorm2D f₁) (boxNorm2D f₂)) (min (boxNorm2D f₃) (boxNorm2D f₄)) :=
  (le_abs_self _).trans (abs_rectUniformAvg_le_min_boxNorm2D hf₁ hf₂ hf₃ hf₄)

/-- Difference bound $|M(f, f, f, f) - M(g, g, g, g)| \le 15 \lVert f - g \rVert_{\square}$ for
$f, g : V_1 \times V_2 \to [-1, 1]$. -/
theorem abs_rectUniformAvg_sub_le_mul_boxNorm2D {f g : V₁ × V₂ → ℝ}
    (hf : ∀ p, |f p| ≤ 1) (hg : ∀ p, |g p| ≤ 1) :
    |rectUniformAvg f f f f - rectUniformAvg g g g g| ≤ 15 * boxNorm2D (f - g) := by
  have htele : rectUniformAvg f f f f - rectUniformAvg g g g g =
      rectUniformAvg (f - g) f f f + rectUniformAvg (f - g) g f f +
        rectUniformAvg (f - g) f g g + rectUniformAvg (f - g) g g g := by
    rw [← rectUniformAvg_swap_second (f - g) g f f, ← rectUniformAvg_swap_first (f - g) f g g,
      ← rectUniformAvg_swap_second (f - g) g g g, ← rectUniformAvg_swap_first g (f - g) g g]
    simp only [rectUniformAvg_def, Pi.sub_apply, ← mul_sub, ← mul_add, ← sum_sub_distrib,
      ← sum_add_distrib]; congr 1
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [htele, abs_le]; constructor <;>
    linarith [abs_le.mp (abs_rectUniformAvg_le_first (f - g) hf hf hf),
      abs_le.mp (abs_rectUniformAvg_le_first (f - g) hg hf hf),
      abs_le.mp (abs_rectUniformAvg_le_first (f - g) hf hg hg),
      abs_le.mp (abs_rectUniformAvg_le_first (f - g) hg hg hg), boxNorm2D_nonneg (f - g)]

/-- Difference bound $|M(f, f, f, f) - M(g, g, g, g)| \le 15 \lVert f - g \rVert_{\square}$ for
`[0, 1]`-valued functions $f, g : V_1 \times V_2 \to [0, 1]$. -/
theorem abs_rectUniformAvg_sub_le_of_mem_Icc_zero_one {f g : V₁ × V₂ → ℝ}
    (hf : ∀ p, f p ∈ Set.Icc 0 1) (hg : ∀ p, g p ∈ Set.Icc 0 1) :
    |rectUniformAvg f f f f - rectUniformAvg g g g g| ≤ 15 * boxNorm2D (f - g) :=
  abs_rectUniformAvg_sub_le_mul_boxNorm2D (fun p ↦ abs_le.mpr ⟨by linarith [(hf p).1], (hf p).2⟩)
    (fun p ↦ abs_le.mpr ⟨by linarith [(hg p).1], (hg p).2⟩)

end SquareNorm

/-! ### 2. Finite `MeasurableSpace` Atoms, Conditional Expectation & Regularity -/

section WeakRegularity

@[instance_reducible]
private def indistinguishableSpace {α : Type*} (x y : α) : MeasurableSpace α where
  MeasurableSet' s := x ∈ s ↔ y ∈ s
  measurableSet_empty := by simp
  measurableSet_compl _ hs := not_congr hs
  measurableSet_iUnion _ hf := by simp [exists_congr hf]

section Atoms
variable {V : Type*} [Fintype V]

/-- Atom of a $\sigma$-algebra `B` on a finite type `V` containing `x`. -/
noncomputable def measurableAtom (B : MeasurableSpace V) (x : V) : Finset V := by
  classical exact univ.filter fun y ↦ ∀ s : Set V, @MeasurableSet V B s → (x ∈ s ↔ y ∈ s)

/-- Membership in `measurableAtom B x` characterizes indistinguishability by `B`-measurable sets. -/
@[simp] theorem mem_measurableAtom_iff {B : MeasurableSpace V} {x y : V} :
    y ∈ measurableAtom B x ↔ ∀ s : Set V, @MeasurableSet V B s → (x ∈ s ↔ y ∈ s) := by
  classical simp [measurableAtom]

/-- Every point belongs to its own `measurableAtom`. -/
theorem mem_measurableAtom_self (B : MeasurableSpace V) (x : V) : x ∈ measurableAtom B x := by simp

/-- Every `measurableAtom` is nonempty. -/
theorem measurableAtom_nonempty (B : MeasurableSpace V) (x : V) :
    (measurableAtom B x).Nonempty := ⟨x, mem_measurableAtom_self B x⟩

/-- Every `measurableAtom` is a `B`-measurable set. -/
theorem measurableSet_measurableAtom (B : MeasurableSpace V) (x : V) :
    @MeasurableSet V B (measurableAtom B x : Set V) := by
  let _ : MeasurableSpace V := B
  have heq : (measurableAtom B x : Set V) = _root_.measurableAtom x := by
    ext y; simp only [mem_coe, mem_measurableAtom_iff, _root_.measurableAtom, Set.mem_iInter]
    refine ⟨fun h s hxs hs ↦ (h s hs).mp hxs, fun h s hs ↦ ⟨fun hxs ↦ h s hxs hs, fun hys ↦ ?_⟩⟩
    by_contra hxs; exact h sᶜ hxs hs.compl hys
  rw [heq]; exact MeasurableSet.measurableAtom_of_countable x

/-- Any `B`-measurable set containing `x` contains `measurableAtom B x`. -/
theorem measurableAtom_subset_of_measurableSet {B : MeasurableSpace V} {s : Set V} {x : V}
    (hs : @MeasurableSet V B s) (hx : x ∈ s) : (measurableAtom B x : Set V) ⊆ s :=
  fun _ hy ↦ (mem_measurableAtom_iff.mp hy s hs).mp hx

/-- `measurableAtom B x` and `measurableAtom B y` coincide iff `y ∈ measurableAtom B x`. -/
theorem measurableAtom_eq_iff {B : MeasurableSpace V} {x y : V} :
    measurableAtom B x = measurableAtom B y ↔ y ∈ measurableAtom B x := by
  refine ⟨fun h ↦ h ▸ mem_measurableAtom_self B y, fun hy ↦ ext fun z ↦ ?_⟩
  simp only [mem_measurableAtom_iff] at hy ⊢
  exact ⟨fun hz s hs ↦ (hy s hs).symm.trans (hz s hs), fun hz s hs ↦ (hy s hs).trans (hz s hs)⟩

private theorem measurableAtom_antitone {B B' : MeasurableSpace V} (h : B ≤ B') (x : V) :
    measurableAtom B' x ⊆ measurableAtom B x :=
  fun _ hy ↦ mem_measurableAtom_iff.mpr fun s hs ↦ mem_measurableAtom_iff.mp hy s (h s hs)

/-- Finite collection of all atoms of a $\sigma$-algebra `B` on a finite type `V`. -/
noncomputable def measurableAtomSet (B : MeasurableSpace V) : Finset (Finset V) := by
  classical exact univ.image (measurableAtom B)

/-- Membership in `measurableAtomSet B`. -/
@[simp] theorem mem_measurableAtomSet_iff {B : MeasurableSpace V} {U : Finset V} :
    U ∈ measurableAtomSet B ↔ ∃ x : V, measurableAtom B x = U := by
  classical simp [measurableAtomSet]

private theorem measurableAtom_mem_measurableAtomSet (B : MeasurableSpace V) (x : V) :
    measurableAtom B x ∈ measurableAtomSet B := mem_measurableAtomSet_iff.mpr ⟨x, rfl⟩

/-- Every atom in `measurableAtomSet B` is nonempty. -/
theorem nonempty_of_mem_measurableAtomSet {B : MeasurableSpace V} {U : Finset V}
    (hU : U ∈ measurableAtomSet B) : U.Nonempty := by
  obtain ⟨x, rfl⟩ := mem_measurableAtomSet_iff.mp hU; exact measurableAtom_nonempty B x

private theorem eq_measurableAtom_of_mem {B : MeasurableSpace V} {U : Finset V}
    (hU : U ∈ measurableAtomSet B) {x : V} (hx : x ∈ U) : U = measurableAtom B x := by
  obtain ⟨_, rfl⟩ := mem_measurableAtomSet_iff.mp hU; exact measurableAtom_eq_iff.mpr hx

/-- Atoms in `measurableAtomSet B` are pairwise disjoint. -/
theorem pairwiseDisjoint_measurableAtomSet (B : MeasurableSpace V) :
    (measurableAtomSet B : Set (Finset V)).PairwiseDisjoint id := fun _ hU₁ _ hU₂ hne ↦ by
  obtain ⟨_, rfl⟩ := mem_measurableAtomSet_iff.mp hU₁
  obtain ⟨_, rfl⟩ := mem_measurableAtomSet_iff.mp hU₂
  exact disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((measurableAtom_eq_iff.mpr h₁).trans (measurableAtom_eq_iff.mpr h₂).symm)

/-- A $\sigma$-algebra generated by `F : Finset (Set V)` has at most `2 ^ #F` atoms. -/
theorem card_measurableAtomSet_generateFrom_le (F : Finset (Set V)) :
    #(measurableAtomSet (MeasurableSpace.generateFrom (↑F : Set (Set V)))) ≤ 2 ^ #F := by
  classical
  let B := MeasurableSpace.generateFrom (↑F : Set (Set V))
  refine (card_le_card_of_injOn (fun U : Finset V ↦ F.filter fun s ↦ (U : Set V) ⊆ s)
    (fun _ _ ↦ mem_coe.mpr (mem_powerset.mpr (filter_subset _ F))) fun U₁ hU₁ U₂ hU₂ heq ↦ ?_
    ).trans_eq (card_powerset F)
  obtain ⟨x₁, rfl⟩ := mem_measurableAtomSet_iff.mp (mem_coe.mp hU₁)
  obtain ⟨x₂, rfl⟩ := mem_measurableAtomSet_iff.mp (mem_coe.mp hU₂)
  refine measurableAtom_eq_iff.mpr (mem_measurableAtom_iff.mpr <|
    MeasurableSpace.generateFrom_le (m := indistinguishableSpace x₁ x₂) fun s hs ↦ ?_)
  have hsub : ((measurableAtom B x₁ : Set V) ⊆ s) ↔ ((measurableAtom B x₂ : Set V) ⊆ s) := by
    simpa [mem_coe.mp hs] using Finset.ext_iff.mp heq s
  have hm : @MeasurableSet V B s := MeasurableSpace.measurableSet_generateFrom hs
  exact ⟨fun hx₁ ↦ hsub.mp (measurableAtom_subset_of_measurableSet hm hx₁)
    (mem_measurableAtom_self B x₂), fun hx₂ ↦ hsub.mpr
      (measurableAtom_subset_of_measurableSet hm hx₂) (mem_measurableAtom_self B x₁)⟩

end Atoms

/-- **Product atom theorem**: the atom of `B ∨ C` containing `p` equals
`measurableAtom B p.1 ×ˢ measurableAtom C p.2`. -/
theorem measurableAtom_prod {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B : MeasurableSpace V₁) (C : MeasurableSpace V₂) (p : V₁ × V₂) :
    measurableAtom (@Prod.instMeasurableSpace V₁ V₂ B C) p =
      measurableAtom B p.1 ×ˢ measurableAtom C p.2 := by
  ext q; simp only [mem_product, mem_measurableAtom_iff]
  exact @measurable_fun_prod (V₁ × V₂) V₁ V₂ (indistinguishableSpace p q) B C id

/-- Generator complexity $\mathtt{complexity}(\mathcal{B})$ of a $\sigma$-algebra `B`. -/
noncomputable def sigmaAlgebraComplexity {V : Type*} (B : MeasurableSpace V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Set V), #F ≤ k ∧ B = MeasurableSpace.generateFrom (↑F : Set (Set V))}

/-- If `B` is generated by `F : Finset (Set V)`, then `sigmaAlgebraComplexity B ≤ #F`. -/
theorem sigmaAlgebraComplexity_generateFrom_le {V : Type*} (F : Finset (Set V)) :
    sigmaAlgebraComplexity (MeasurableSpace.generateFrom (↑F : Set (Set V))) ≤ #F :=
  Nat.sInf_le ⟨F, le_rfl, rfl⟩

/-- Every $\sigma$-algebra `B` on a finite type `V` is generated by at most
`sigmaAlgebraComplexity B` sets. -/
theorem exists_generateFrom_le_sigmaAlgebraComplexity {V : Type*} [Finite V]
    (B : MeasurableSpace V) : ∃ F : Finset (Set V), #F ≤ sigmaAlgebraComplexity B ∧
      B = MeasurableSpace.generateFrom (↑F : Set (Set V)) := by
  classical cases nonempty_fintype V
  let F₀ : Finset (Set V) := univ.image fun x : V ↦ (measurableAtom B x : Set V)
  refine Nat.sInf_mem (s := {k : ℕ | ∃ F : Finset (Set V), #F ≤ k ∧
    B = MeasurableSpace.generateFrom (↑F : Set (Set V))}) ⟨#F₀, F₀, le_rfl, le_antisymm
      (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun t ht ↦ ?_)⟩
  · rw [show s = ⋃ x : s, (measurableAtom B x.1 : Set V) from Set.ext fun y ↦
      ⟨fun hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_measurableAtom_self B y⟩, fun hy ↦ by
        rcases Set.mem_iUnion.mp hy with ⟨x, hx⟩
        exact measurableAtom_subset_of_measurableSet hs x.2 hx⟩]
    exact @MeasurableSet.iUnion V s (MeasurableSpace.generateFrom ↑F₀) _ _ fun x ↦
      MeasurableSpace.measurableSet_generateFrom
        (mem_coe.mpr (mem_image.mpr ⟨x.1, mem_univ _, rfl⟩))
  · obtain ⟨x, -, rfl⟩ := mem_image.mp (mem_coe.mp ht); exact measurableSet_measurableAtom B x

/-- Atom-count bound $|\mathcal{B}| \le 2^{\mathtt{complexity}(\mathcal{B})}$. -/
theorem card_measurableAtomSet_le_two_pow_sigmaAlgebraComplexity {V : Type*} [Fintype V]
    (B : MeasurableSpace V) : #(measurableAtomSet B) ≤ 2 ^ sigmaAlgebraComplexity B := by
  obtain ⟨F, hF, hB⟩ := exists_generateFrom_le_sigmaAlgebraComplexity B
  exact (hB ▸ card_measurableAtomSet_generateFrom_le F).trans (Nat.pow_le_pow_right (by decide) hF)

/-- Discrete conditional expectation $|M(x)|^{-1} \sum_{y \in M(x)} f(y)$ with respect to the
atoms of a $\sigma$-algebra `M` on a finite type `W`. -/
noncomputable def finiteCondExp {W : Type*} [Fintype W] (M : MeasurableSpace W)
    (f : W → ℝ) (x : W) : ℝ := (#(measurableAtom M x) : ℝ)⁻¹ * ∑ y ∈ measurableAtom M x, f y

/-- Definitional expansion of `finiteCondExp`. -/
theorem finiteCondExp_def {W : Type*} [Fintype W] (M : MeasurableSpace W) (f : W → ℝ) (x : W) :
    finiteCondExp M f x = (#(measurableAtom M x) : ℝ)⁻¹ * ∑ y ∈ measurableAtom M x, f y := by rfl

private theorem finiteCondExp_congr_atom {W : Type*} [Fintype W] {M : MeasurableSpace W}
    (f : W → ℝ) {x y : W} (h : y ∈ measurableAtom M x) :
    finiteCondExp M f y = finiteCondExp M f x := by
  simp only [finiteCondExp_def, (measurableAtom_eq_iff.mpr h).symm]

/-- If `f` takes values in `[a, b]`, then `finiteCondExp M f` takes values in `[a, b]`. -/
theorem finiteCondExp_mem_Icc_of_mem_Icc {W : Type*} [Fintype W] (M : MeasurableSpace W)
    {f : W → ℝ} {a b : ℝ} (hf : ∀ y, f y ∈ Set.Icc a b) (x : W) :
    finiteCondExp M f x ∈ Set.Icc a b := by
  have hpos : (0 : ℝ) < #(measurableAtom M x) :=
    Nat.cast_pos.mpr (measurableAtom_nonempty M x).card_pos
  rw [finiteCondExp_def]
  exact ⟨(by simp [hpos.ne'] : a = (#(measurableAtom M x) : ℝ)⁻¹ * ∑ _ ∈ measurableAtom M x, a
    ).trans_le (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ (hf y).1) (inv_nonneg.mpr hpos.le)),
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ (hf y).2)
      (inv_nonneg.mpr hpos.le)).trans_eq (by simp [hpos.ne'])⟩

/-- Indicator conditional expectation formula on `B ∨ C`. -/
theorem finiteCondExp_indicator_prod {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (B : MeasurableSpace V₁) (C : MeasurableSpace V₂)
    (S : Finset (V₁ × V₂)) (p : V₁ × V₂) :
    finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C)
        ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ)) p =
      (#(S ∩ (measurableAtom B p.1 ×ˢ measurableAtom C p.2)) : ℝ) /
        ((#(measurableAtom B p.1) : ℝ) * (#(measurableAtom C p.2) : ℝ)) := by
  rw [finiteCondExp_def, measurableAtom_prod, card_product, Nat.cast_mul, inv_mul_eq_div]; congr 1
  simp [show ∀ q, (S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) q = if q ∈ S then 1 else 0 from
    fun _ ↦ by simp [Set.indicator_apply], inter_comm S]

/-- Atom-rectangle expansion of `finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C) f`. -/
theorem finiteCondExp_prod_eq_sum_measurableAtomSet {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (B : MeasurableSpace V₁) (C : MeasurableSpace V₂) (f : V₁ × V₂ → ℝ) (p : V₁ × V₂) :
    finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C) f p =
      ∑ U ∈ measurableAtomSet B, ∑ W ∈ measurableAtomSet C,
        (((#U : ℝ) * (#W : ℝ))⁻¹ * ∑ q ∈ U ×ˢ W, f q) *
          ((U ×ˢ W : Finset (V₁ × V₂)) : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) p := by
  rw [sum_eq_single (measurableAtom B p.1)]
  · rw [sum_eq_single (measurableAtom C p.2)]
    · rw [Set.indicator_of_mem (mem_coe.mpr (mem_product.mpr ⟨mem_measurableAtom_self B p.1,
        mem_measurableAtom_self C p.2⟩)), Pi.one_apply, mul_one,
        finiteCondExp_def, measurableAtom_prod, card_product, Nat.cast_mul]
    · exact fun W hW hne ↦ by rw [Set.indicator_of_notMem (mem_coe.not.mpr fun h ↦
        hne (eq_measurableAtom_of_mem hW (mem_product.mp h).2)), mul_zero]
    · exact fun h ↦ absurd (measurableAtom_mem_measurableAtomSet C p.2) h
  · exact fun U hU hne ↦ sum_eq_zero fun W _ ↦ by rw [Set.indicator_of_notMem (mem_coe.not.mpr
      fun h ↦ hne (eq_measurableAtom_of_mem hU (mem_product.mp h).1)), mul_zero]
  · exact fun h ↦ absurd (measurableAtom_mem_measurableAtomSet B p.1) h

private noncomputable def condEnergy {W : Type*} [Fintype W] (M : MeasurableSpace W) (f : W → ℝ) :
    ℝ := univExpect fun x ↦ finiteCondExp M f x ^ 2
@[instance_reducible]
private def genProdSpace {V₁ V₂ : Type*} (F₁ : Finset (Set V₁)) (F₂ : Finset (Set V₂)) :
    MeasurableSpace (V₁ × V₂) :=
  @Prod.instMeasurableSpace V₁ V₂ (MeasurableSpace.generateFrom (↑F₁ : Set (Set V₁)))
    (MeasurableSpace.generateFrom (↑F₂ : Set (Set V₂)))

private theorem univExpect_sub_finiteCondExp_mul_eq_zero {W : Type*} [Fintype W]
    (M : MeasurableSpace W) (f h : W → ℝ) (hh : ∀ x y : W, y ∈ measurableAtom M x → h y = h x) :
    univExpect (fun x ↦ (f x - finiteCondExp M f x) * h x) = 0 := by
  classical
  have huniv : (univ : Finset W) = (measurableAtomSet M).biUnion id := ext fun x ↦
    ⟨fun _ ↦ mem_biUnion.mpr ⟨measurableAtom M x, measurableAtom_mem_measurableAtomSet M x,
      mem_measurableAtom_self M x⟩, fun _ ↦ mem_univ x⟩
  rw [univExpect_def]; conv_lhs =>
    arg 2; rw [huniv, sum_biUnion (pairwiseDisjoint_measurableAtomSet M)]
  dsimp only [id_eq]; refine mul_eq_zero_of_right _ (sum_eq_zero fun A hA ↦ ?_)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_measurableAtomSet hA
  have hAeq : A = measurableAtom M x₀ := eq_measurableAtom_of_mem hA hx₀
  have hcard : (#A : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hAeq ▸ measurableAtom_nonempty M x₀).card_pos.ne'
  rw [sum_congr rfl fun x hx ↦ show (f x - finiteCondExp M f x) * h x =
      (f x - (#A : ℝ)⁻¹ * ∑ y ∈ A, f y) * h x₀ by
    rw [hh x₀ x (hAeq ▸ hx), finiteCondExp_congr_atom f (hAeq ▸ hx), finiteCondExp_def, ← hAeq],
    ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard,
    one_mul, sub_self, zero_mul]

private theorem condEnergy_bounds {W : Type*} [Fintype W] [Nonempty W] (M : MeasurableSpace W)
    {f : W → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) : 0 ≤ condEnergy M f ∧ condEnergy M f ≤ 1 := by
  rw [condEnergy, univExpect_def]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_one]
  exact (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ by
    have hm := finiteCondExp_mem_Icc_of_mem_Icc M hf x; nlinarith [hm.1, hm.2]).trans_eq (by simp)

private theorem sq_univExpect_le_condEnergy_sub {W : Type*} [Fintype W] [Nonempty W]
    {M M' : MeasurableSpace W} (hMM' : M ≤ M') (f w : W → ℝ)
    (hw_const : ∀ x y : W, y ∈ measurableAtom M' x → w y = w x) (hw_sq : ∀ x : W, w x ^ 2 = 1) :
    univExpect (fun x ↦ (f x - finiteCondExp M f x) * w x) ^ 2 ≤
      condEnergy M' f - condEnergy M f := by
  have hn : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  let d : W → ℝ := fun x ↦ finiteCondExp M' f x - finiteCondExp M f x
  have horth (h : W → ℝ) (hh : ∀ x y : W, y ∈ measurableAtom M' x → h y = h x) :
      univExpect (fun x ↦ d x * h x) = univExpect (fun x ↦ (f x - finiteCondExp M f x) * h x) := by
    rw [show (fun x ↦ d x * h x) = (fun x ↦ (f x - finiteCondExp M f x) * h x) -
        (fun x ↦ (f x - finiteCondExp M' f x) * h x) by ext x; dsimp [d]; ring,
      univExpect_sub, univExpect_sub_finiteCondExp_mul_eq_zero M' f h hh, sub_zero]
  have horth_M : univExpect (fun x ↦ d x * finiteCondExp M f x) = 0 :=
    (horth _ fun x _ hy ↦ finiteCondExp_congr_atom f (measurableAtom_antitone hMM' x hy)).trans
      (univExpect_sub_finiteCondExp_mul_eq_zero M f _ fun _ _ hy ↦ finiteCondExp_congr_atom f hy)
  have hpyth : condEnergy M' f - condEnergy M f = univExpect (fun x ↦ d x ^ 2) := by
    rw [condEnergy, condEnergy, ← univExpect_sub, show (fun x ↦ finiteCondExp M' f x ^ 2) -
        (fun x ↦ finiteCondExp M f x ^ 2) = (fun x ↦ d x ^ 2) +
        (2 : ℝ) • (fun x ↦ d x * finiteCondExp M f x) by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d]; ring,
      univExpect_add, univExpect_smul, horth_M, mul_zero, add_zero]
  rw [← horth w hw_const, hpyth, univExpect_def, univExpect_def, mul_pow]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset W) d w
  simp only [hw_sq, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hn.ne'])

private theorem sum_mul_le_sum_pm_one {α : Type*} [Fintype α] (u c : α → ℝ)
    (hu : ∀ a, |u a| ≤ 1) [DecidablePred fun a ↦ 0 ≤ c a] :
    ∑ a : α, u a * c a ≤ ∑ a : α, (if 0 ≤ c a then (1 : ℝ) else -1) * c a :=
  sum_le_sum fun a _ ↦ by
    have hle : u a * c a ≤ |c a| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hu a)
    by_cases hc : 0 ≤ c a <;>
      [simpa [hc, abs_of_nonneg hc] using hle; simpa [hc, abs_of_neg (lt_of_not_ge hc)] using hle]

private theorem exists_insert_condEnergy_add_pow_eight_lt
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    (F₁ : Finset (Set V₁)) (F₂ : Finset (Set V₂))
    {f : V₁ × V₂ → ℝ} (hf : ∀ p, f p ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε)
    (hlarge : ε < boxNorm2D (f - finiteCondExp (genProdSpace F₁ F₂) f)) :
    ∃ (F₁' : Finset (Set V₁)) (F₂' : Finset (Set V₂)), #F₁' ≤ #F₁ + 1 ∧ #F₂' ≤ #F₂ + 1 ∧
      condEnergy (genProdSpace F₁ F₂) f + ε ^ 8 < condEnergy (genProdSpace F₁' F₂') f := by
  classical
  let g : V₁ × V₂ → ℝ := f - finiteCondExp (genProdSpace F₁ F₂) f
  have hg_abs (p : V₁ × V₂) : |g p| ≤ 1 := by
    have hfp := hf p; have hcp := finiteCondExp_mem_Icc_of_mem_Icc (genProdSpace F₁ F₂) hf p
    exact abs_le.mpr ⟨by dsimp [g]; linarith [hfp.1, hcp.2], by dsimp [g]; linarith [hfp.2, hcp.1]⟩
  have hn : (0 : ℝ) < (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hpow4 : ε ^ 4 < rectUniformAvg g g g g := by
    simpa only [boxNorm2D_pow_four] using pow_lt_pow_left₀ hlarge hε.le (by decide : 4 ≠ 0)
  have hsum_lt : ∑ _q : V₁ × V₂, ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) * ε ^ 4 <
      ∑ q : V₁ × V₂, ∑ a : V₁, ∑ c : V₂, g (a, c) * g (a, q.2) * (g (q.1, c) * g q) := by
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← univ_product_univ,
      sum_product]
    have hswap : (∑ b : V₁, ∑ d : V₂, ∑ a : V₁, ∑ c : V₂,
          g (a, c) * g (a, d) * (g (b, c) * g (b, d))) =
        ∑ a : V₁, ∑ b : V₁, ∑ c : V₂, ∑ d : V₂, g (a, c) * g (a, d) * g (b, c) * g (b, d) := by
      conv_lhs => arg 2; ext b; rw [sum_comm]
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    have hn2 : (0 : ℝ) < (Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2 := by
      nlinarith [sq_pos_of_pos hn]
    rw [hswap]; rw [rectUniformAvg_def, lt_inv_mul_iff₀ hn2] at hpow4
    linarith [show (Fintype.card V₁ : ℝ) * Fintype.card V₂ * (Fintype.card V₁ * Fintype.card V₂ *
      ε ^ 4) = ((Fintype.card V₁ : ℝ) ^ 2 * (Fintype.card V₂ : ℝ) ^ 2) * ε ^ 4 by ring]
  obtain ⟨q, -, hq⟩ := exists_lt_of_sum_lt hsum_lt
  let v : V₂ → ℝ := fun c ↦ g (q.1, c) * g q
  have hv (c : V₂) : |v c| ≤ 1 := by
    dsimp [v]; rw [abs_mul]
    nlinarith [hg_abs (q.1, c), hg_abs q, abs_nonneg (g (q.1, c)), abs_nonneg (g q)]
  let A : Set V₁ := {a : V₁ | 0 ≤ ∑ c : V₂, g (a, c) * v c}
  let uStar : V₁ → ℝ := fun a ↦ if a ∈ A then 1 else -1
  let D : Set V₂ := {c : V₂ | 0 ≤ ∑ a : V₁, g (a, c) * uStar a}
  let vStar : V₂ → ℝ := fun c ↦ if c ∈ D then 1 else -1
  let w : V₁ × V₂ → ℝ := fun p ↦ uStar p.1 * vStar p.2
  have hfub (u : V₁ → ℝ) (y : V₂ → ℝ) :
      (∑ a : V₁, u a * ∑ c : V₂, g (a, c) * y c) = ∑ c : V₂, y c * ∑ a : V₁, g (a, c) * u a := by
    simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hround : (∑ a : V₁, ∑ c : V₂, g (a, c) * g (a, q.2) * v c) ≤
      ∑ a : V₁, ∑ c : V₂, g (a, c) * w (a, c) :=
    (sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring).trans_le <|
      ((sum_mul_le_sum_pm_one _ _ fun a ↦ hg_abs (a, q.2)).trans_eq (hfub uStar v)).trans <|
      (sum_mul_le_sum_pm_one v _ hv).trans_eq <| (hfub uStar vStar).symm.trans <|
        sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by dsimp [w]; ring
  have hgw_gt : ε ^ 4 < univExpect (fun p : V₁ × V₂ ↦ g p * w p) := by
    rw [univExpect_def, Fintype.card_prod, Nat.cast_mul, ← univ_product_univ, sum_product,
      lt_inv_mul_iff₀ hn]
    exact hq.trans_le hround
  let F₁' : Finset (Set V₁) := insert A F₁; let F₂' : Finset (Set V₂) := insert D F₂
  have hMM' : genProdSpace F₁ F₂ ≤ genProdSpace F₁' F₂' := MeasurableSpace.prod_mono
    (MeasurableSpace.generateFrom_mono (coe_subset.mpr (subset_insert _ _)))
    (MeasurableSpace.generateFrom_mono (coe_subset.mpr (subset_insert _ _)))
  have hw_const (p r : V₁ × V₂) (hr : r ∈ measurableAtom (genProdSpace F₁' F₂') p) :
      w r = w p := by
    rcases mem_product.mp (measurableAtom_prod _ _ p ▸ hr) with ⟨hr₁, hr₂⟩
    simp only [w, uStar, vStar, mem_measurableAtom_iff.mp hr₁ A
      (MeasurableSpace.measurableSet_generateFrom (mem_coe.mpr (mem_insert_self A F₁))),
      mem_measurableAtom_iff.mp hr₂ D
      (MeasurableSpace.measurableSet_generateFrom (mem_coe.mpr (mem_insert_self D F₂)))]
  have hw_sq (p : V₁ × V₂) : w p ^ 2 = 1 := by
    dsimp [w, uStar, vStar]; by_cases hp₁ : p.1 ∈ A <;> by_cases hp₂ : p.2 ∈ D <;> simp [hp₁, hp₂]
  have hinc := sq_univExpect_le_condEnergy_sub hMM' f w hw_const hw_sq
  have hpow8 : ε ^ 8 < univExpect (fun p : V₁ × V₂ ↦ g p * w p) ^ 2 :=
    (show ε ^ 8 = (ε ^ 4) ^ 2 by ring) ▸ pow_lt_pow_left₀ hgw_gt (by positivity) (by decide)
  exact ⟨F₁', F₂', card_insert_le _ _, card_insert_le _ _, by dsimp [g] at hpow8; linarith⟩

/-- **Weak square-norm regularity lemma**: for any $S \subseteq V_1 \times V_2$ on nonempty
finite types $V_1, V_2$ and any $\varepsilon > 0$, there exist $\sigma$-algebras $\mathcal{B}$ on
$V_1$ and $\mathcal{C}$ on $V_2$ generated by families $F_1, F_2$ of size at most
$\varepsilon^{-8}$ satisfying
$\lVert S - \mathbb{E}(S \mid \mathcal{B} \vee \mathcal{C}) \rVert_{\square} \le \varepsilon$. -/
theorem exists_measurableSpace_boxNorm2D_sub_finiteCondExp_le
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    (S : Finset (V₁ × V₂)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : MeasurableSpace V₁) (C : MeasurableSpace V₂)
      (F₁ : Finset (Set V₁)) (F₂ : Finset (Set V₂)),
      B = MeasurableSpace.generateFrom (↑F₁ : Set (Set V₁)) ∧
      C = MeasurableSpace.generateFrom (↑F₂ : Set (Set V₂)) ∧
      (#F₁ : ℝ) ≤ ε⁻¹ ^ 8 ∧ (#F₂ : ℝ) ≤ ε⁻¹ ^ 8 ∧
      sigmaAlgebraComplexity B ≤ ⌊ε⁻¹ ^ 8⌋₊ ∧ sigmaAlgebraComplexity C ≤ ⌊ε⁻¹ ^ 8⌋₊ ∧
      boxNorm2D ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ) -
        finiteCondExp (@Prod.instMeasurableSpace V₁ V₂ B C)
          ((S : Set (V₁ × V₂)).indicator (1 : V₁ × V₂ → ℝ))) ≤ ε := by
  let f : V₁ × V₂ → ℝ := (S : Set (V₁ × V₂)).indicator 1
  have hf (p : V₁ × V₂) : f p ∈ Set.Icc 0 1 := by by_cases hp : p ∈ S <;> simp [f, hp]
  suffices ∃ (F₁ : Finset (Set V₁)) (F₂ : Finset (Set V₂)), #F₁ ≤ ⌊ε⁻¹ ^ 8⌋₊ ∧ #F₂ ≤ ⌊ε⁻¹ ^ 8⌋₊ ∧
      boxNorm2D (f - finiteCondExp (genProdSpace F₁ F₂) f) ≤ ε from
    let ⟨F₁, F₂, hF₁, hF₂, hbox⟩ := this
    ⟨_, _, F₁, F₂, rfl, rfl, (Nat.cast_le.mpr hF₁).trans (Nat.floor_le (by positivity)),
      (Nat.cast_le.mpr hF₂).trans (Nat.floor_le (by positivity)),
      (sigmaAlgebraComplexity_generateFrom_le F₁).trans hF₁,
      (sigmaAlgebraComplexity_generateFrom_le F₂).trans hF₂, hbox⟩
  by_contra! hno
  have hind (k : ℕ) (hk : k ≤ ⌊ε⁻¹ ^ 8⌋₊ + 1) : ∃ (F₁ : Finset (Set V₁)) (F₂ : Finset (Set V₂)),
      #F₁ ≤ k ∧ #F₂ ≤ k ∧ (k : ℝ) * ε ^ 8 ≤ condEnergy (genProdSpace F₁ F₂) f := by
    induction k with
    | zero => exact ⟨∅, ∅, le_rfl, le_rfl, by simpa using (condEnergy_bounds _ hf).1⟩
    | succ k ih =>
      obtain ⟨F₁, F₂, hF₁, hF₂, henergy⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨F₁', F₂', hF₁', hF₂', hstep⟩ := exists_insert_condEnergy_add_pow_eight_lt F₁ F₂ hf
        hε (hno F₁ F₂ (hF₁.trans (Nat.le_of_succ_le_succ hk))
          (hF₂.trans (Nat.le_of_succ_le_succ hk)))
      exact ⟨F₁', F₂', hF₁'.trans (Nat.add_le_add_right hF₁ 1),
        hF₂'.trans (Nat.add_le_add_right hF₂ 1), by push_cast; linarith⟩
  obtain ⟨F₁, F₂, -, -, hbig⟩ := hind (⌊ε⁻¹ ^ 8⌋₊ + 1) le_rfl
  push_cast at hbig
  have hgt1 : 1 < ((⌊ε⁻¹ ^ 8⌋₊ : ℝ) + 1) * ε ^ 8 :=
    (show (1 : ℝ) = ε⁻¹ ^ 8 * ε ^ 8 by rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]).trans_lt
      (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (ε⁻¹ ^ 8)) (pow_pos hε 8))
  linarith [(condEnergy_bounds (genProdSpace F₁ F₂) hf).2]

end WeakRegularity

end Papers.arxiv_2208_04399
