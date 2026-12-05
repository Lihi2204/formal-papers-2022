module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "Five trigonometric addition laws on semigroups", arXiv:2210.06181 (v1),
   https://arxiv.org/abs/2210.06181. Original paper copyright (c) 2022 Youssef Aserrar and
   Elhoucien Elqorachi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2210_06181.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interval Square Example: `(-1, 1)` Carrier, Squares, and 1D Characters (`arXiv:2210.06181v1`)

Carrier `unitOpenSub = (-1, 1)`, `IntervalSquare = (-1, 1) × (-1, 1)`, coordinate swap
`intervalSwap`, square-set / non-generation-by-squares lemmas, and the complete classification of
continuous nonzero multiplicative characters on `(-1, 1)` from Section 9, Example 2 of
`arXiv:2210.06181v1`.

## Main declarations

- `unitOpenSub`, `IntervalSquare`, `intervalSwap`, `intervalSwap_involutive`,
  `continuous_intervalSwap`, `sqSet_univ_unitOpenSub`, `sqSet_univ_intervalSquare`,
  `not_generated_by_squares_unitOpenSub`, `not_generated_by_squares_intervalSquare`,
  `closure_squares_ne_top_unitOpenSub`, `closure_squares_ne_top_intervalSquare`.
- `unitOneChar`, `unitAbsPowChar`, `unitSgnAbsPowChar`,
  `continuous_mulHom_unitOpenSub_classification`, `continuous_mulHom_unitOpenSub_iff`.

## Source correspondence

Corresponds to Section 9, Example 2 of `Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

None in this carrier and 1D character module (null-ideal and `\eqref{App2}` parity sharpness
notes are proved in `IntervalSquareIdeal` and `IntervalSquareExample`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom
open scoped Topology

section SemigroupAndSquares

/-- The open unit interval `(-1, 1)` as a multiplicative subsemigroup of `ℝ`. -/
def unitOpenSub : Subsemigroup ℝ where
  carrier := Set.Ioo (-1 : ℝ) 1
  mul_mem' {a b} ha hb := abs_lt.mp <| by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg a) (abs_lt.mpr hb).le) (abs_lt.mpr ha)

@[simp, grind =] theorem mem_unitOpenSub_iff {x : ℝ} : x ∈ unitOpenSub ↔ -1 < x ∧ x < 1 := Iff.rfl

/-- Every element of `unitOpenSub` has absolute value strictly less than `1`. -/
theorem abs_lt_one_of_mem_unitOpenSub (x : ↥unitOpenSub) : |x.1| < 1 := abs_lt.mpr x.2

/-- The absorbing zero element `0 ∈ (-1, 1)`. -/
def unitZero : ↥unitOpenSub := ⟨0, (mem_unitOpenSub_iff).mpr ⟨by norm_num, by norm_num⟩⟩
@[simp] theorem coe_unitZero : (unitZero.1 : ℝ) = 0 := rfl
/-- The positive witness `1 / 2 ∈ (-1, 1)`. -/
noncomputable def unitHalf : ↥unitOpenSub :=
  ⟨1 / 2, (mem_unitOpenSub_iff).mpr ⟨by norm_num, by norm_num⟩⟩
@[simp] theorem coe_unitHalf : (unitHalf.1 : ℝ) = 1 / 2 := rfl
private noncomputable def unitNegHalf : ↥unitOpenSub :=
  ⟨-1 / 2, (mem_unitOpenSub_iff).mpr ⟨by norm_num, by norm_num⟩⟩

/-- The product semigroup `(-1, 1) × (-1, 1)` under coordinatewise multiplication. -/
abbrev IntervalSquare : Type := ↥unitOpenSub × ↥unitOpenSub

/-- The coordinate-swap involution `σ (x, y) = (y, x)` on `IntervalSquare`. -/
def intervalSwap : IntervalSquare ≃* IntervalSquare where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
theorem intervalSwap_def (p : IntervalSquare) : intervalSwap p = (p.2, p.1) := rfl
@[simp] theorem intervalSwap_apply (p : IntervalSquare) : intervalSwap p = (p.2, p.1) := rfl
theorem intervalSwap_involutive : Function.Involutive intervalSwap := fun _ ↦ rfl
theorem continuous_intervalSwap : Continuous intervalSwap := continuous_snd.prodMk continuous_fst

/-- Every element of `(-1, 1)` is a product of two elements of `(-1, 1)`. -/
theorem sqSet_univ_unitOpenSub : sqSet (Set.univ : Set ↥unitOpenSub) = Set.univ := by
  ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let r : ℝ := (|z.1| + 1) / 2
  have hr_pos : 0 < r := by have h0 := abs_nonneg z.1; dsimp only [r]; linarith
  have hz := abs_lt_one_of_mem_unitOpenSub z
  refine ⟨⟨r, (mem_unitOpenSub_iff).mpr ⟨by linarith, by dsimp only [r]; linarith⟩⟩, trivial,
    ⟨z.1 / r, (mem_unitOpenSub_iff).mpr (abs_lt.mp (by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]; dsimp only [r]; linarith))⟩, trivial,
    Subtype.ext (mul_div_cancel₀ z.1 hr_pos.ne')⟩

/-- Every element of `IntervalSquare` is a product of two elements of `IntervalSquare`. -/
theorem sqSet_univ_intervalSquare : sqSet (Set.univ : Set IntervalSquare) = Set.univ := by
  ext p; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x₁, -, y₁, -, hxy₁⟩ := (mem_sqSet_iff).mp (sqSet_univ_unitOpenSub.symm ▸ Set.mem_univ p.1)
  obtain ⟨x₂, -, y₂, -, hxy₂⟩ := (mem_sqSet_iff).mp (sqSet_univ_unitOpenSub.symm ▸ Set.mem_univ p.2)
  exact ⟨(x₁, x₂), trivial, (y₁, y₂), trivial, Prod.ext hxy₁ hxy₂⟩

private def unitNonnegSub : Subsemigroup ↥unitOpenSub :=
  ⟨{x : ↥unitOpenSub | (0 : ℝ) ≤ x.1}, fun ha hb ↦ mul_nonneg (α := ℝ) ha hb⟩

private def intervalFirstNonnegSub : Subsemigroup IntervalSquare :=
  ⟨{p : IntervalSquare | (0 : ℝ) ≤ p.1.1}, fun ha hb ↦ mul_nonneg (α := ℝ) ha hb⟩

/-- `(-1, 1)` is not generated by its squares `{x * x | x ∈ (-1, 1)}`. -/
theorem not_generated_by_squares_unitOpenSub :
    (⟨-1 / 2, ⟨by norm_num, by norm_num⟩⟩ : ↥unitOpenSub) ∉
      Subsemigroup.closure {z : ↥unitOpenSub | ∃ x, x * x = z} := fun hmem ↦ by
  have hle : Subsemigroup.closure {z : ↥unitOpenSub | ∃ x, x * x = z} ≤ unitNonnegSub :=
    Subsemigroup.closure_le.mpr fun z ⟨x, hx⟩ ↦ by
      change (0 : ℝ) ≤ z.1; rw [← hx]; exact mul_self_nonneg x.1
  have hnonneg : (0 : ℝ) ≤ -1 / 2 := hle hmem; norm_num at hnonneg

/-- `IntervalSquare` is not generated by its squares `{p * p | p ∈ IntervalSquare}`. -/
theorem not_generated_by_squares_intervalSquare :
    ((⟨-1 / 2, ⟨by norm_num, by norm_num⟩⟩, ⟨0, ⟨by norm_num, by norm_num⟩⟩) : IntervalSquare) ∉
      Subsemigroup.closure {z : IntervalSquare | ∃ x, x * x = z} := fun hmem ↦ by
  have hle : Subsemigroup.closure {z : IntervalSquare | ∃ x, x * x = z} ≤ intervalFirstNonnegSub :=
    Subsemigroup.closure_le.mpr fun z ⟨x, hx⟩ ↦ by
      change (0 : ℝ) ≤ z.1.1; rw [← hx]; exact mul_self_nonneg x.1.1
  have hnonneg : (0 : ℝ) ≤ -1 / 2 := hle hmem; norm_num at hnonneg
theorem closure_squares_ne_top_unitOpenSub :
    Subsemigroup.closure {z : ↥unitOpenSub | ∃ x, x * x = z} ≠ ⊤ := fun htop ↦
  not_generated_by_squares_unitOpenSub (htop ▸ trivial)
theorem closure_squares_ne_top_intervalSquare :
    Subsemigroup.closure {z : IntervalSquare | ∃ x, x * x = z} ≠ ⊤ := fun htop ↦
  not_generated_by_squares_intervalSquare (htop ▸ trivial)
end SemigroupAndSquares
section UnitOpenSubChars
private lemma real_sign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg,
      mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]
/-- The constant character `χ₀ ≡ 1` on `(-1, 1)`. -/
def unitOneChar : ↥unitOpenSub →ₙ* ℂ where
  toFun _ := 1; map_mul' _ _ := (mul_one 1).symm
@[simp] theorem unitOneChar_apply (x : ↥unitOpenSub) : unitOneChar x = 1 := rfl
theorem continuous_unitOneChar : Continuous (unitOneChar : ↥unitOpenSub → ℂ) := continuous_const
theorem unitOneChar_ne_zero : (unitOneChar : ↥unitOpenSub → ℂ) ≠ 0 :=
  fun h0 ↦ one_ne_zero (congrFun h0 unitZero)

/-- The even character `χ_α x = |x| ^ α` (`0` at `0` for `α ≠ 0`) on `(-1, 1)`. -/
noncomputable def unitAbsPowChar (α : ℂ) : ↥unitOpenSub →ₙ* ℂ where
  toFun x := ((|x.1| : ℝ) : ℂ) ^ α
  map_mul' x y := by
    change ((|(x.1 * y.1)| : ℝ) : ℂ) ^ α = ((|x.1| : ℝ) : ℂ) ^ α * ((|y.1| : ℝ) : ℂ) ^ α
    rw [abs_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg x.1) (abs_nonneg y.1) α

theorem unitAbsPowChar_apply (α : ℂ) (x : ↥unitOpenSub) :
    unitAbsPowChar α x = ((|x.1| : ℝ) : ℂ) ^ α := rfl
@[simp] theorem unitAbsPowChar_apply_zero {α : ℂ} (hα : α ≠ 0) (x : ↥unitOpenSub) (hx : x.1 = 0) :
    unitAbsPowChar α x = 0 := by
  rw [unitAbsPowChar_apply, hx, abs_zero, Complex.ofReal_zero, Complex.zero_cpow hα]
@[simp] theorem unitAbsPowChar_eq_zero_iff {α : ℂ} (hα : α ≠ 0) (x : ↥unitOpenSub) :
    unitAbsPowChar α x = 0 ↔ x.1 = 0 := by
  rw [unitAbsPowChar_apply, Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero, abs_eq_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hα⟩⟩
theorem continuous_unitAbsPowChar {α : ℂ} (hα : 0 < α.re) :
    Continuous (unitAbsPowChar α : ↥unitOpenSub → ℂ) :=
  (Complex.continuous_ofReal_cpow_const hα).comp (continuous_abs.comp continuous_subtype_val)
theorem unitAbsPowChar_ne_zero (α : ℂ) : (unitAbsPowChar α : ↥unitOpenSub → ℂ) ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 unitHalf
  rw [Pi.zero_apply, unitAbsPowChar_apply, Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero,
    abs_eq_zero] at h; norm_num [unitHalf] at h

/-- The odd character `χ_α' x = |x| ^ α * sign x` (`0` at `0`) on `(-1, 1)`. -/
noncomputable def unitSgnAbsPowChar (α : ℂ) : ↥unitOpenSub →ₙ* ℂ where
  toFun x := ((|x.1| : ℝ) : ℂ) ^ α * (Real.sign x.1 : ℂ)
  map_mul' x y := by
    change ((|(x.1 * y.1)| : ℝ) : ℂ) ^ α * (Real.sign (x.1 * y.1) : ℂ) = _
    rw [abs_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg x.1)
      (abs_nonneg y.1) α, real_sign_mul, Complex.ofReal_mul]; ring

theorem unitSgnAbsPowChar_apply (α : ℂ) (x : ↥unitOpenSub) :
    unitSgnAbsPowChar α x = ((|x.1| : ℝ) : ℂ) ^ α * (Real.sign x.1 : ℂ) := rfl
@[simp] theorem unitSgnAbsPowChar_apply_zero (α : ℂ) (x : ↥unitOpenSub) (hx : x.1 = 0) :
    unitSgnAbsPowChar α x = 0 := by
  rw [unitSgnAbsPowChar_apply, hx, Real.sign_zero, Complex.ofReal_zero, mul_zero]
@[simp] theorem unitSgnAbsPowChar_eq_zero_iff {α : ℂ} (hα : α ≠ 0) (x : ↥unitOpenSub) :
    unitSgnAbsPowChar α x = 0 ↔ x.1 = 0 := by
  rw [unitSgnAbsPowChar_apply, mul_eq_zero, Complex.cpow_eq_zero_iff, Complex.ofReal_eq_zero,
    Complex.ofReal_eq_zero, abs_eq_zero, Real.sign_eq_zero_iff]
  exact ⟨fun h ↦ h.elim And.left id, fun h ↦ Or.inl ⟨h, hα⟩⟩

/-- Product of a continuous function vanishing at `0` with `Real.sign` is continuous. -/
theorem continuous_mul_sign_of_continuous_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : g 0 = 0) : Continuous (fun x : ℝ ↦ g x * (Real.sign x : ℂ)) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_congr ((isOpen_Iio.eventually_mem hx).mono fun y hy ↦ by
      rw [Real.sign_of_neg hy, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one]; rfl)).mpr
      hg.continuousAt.neg
  · rw [ContinuousAt, Real.sign_zero, Complex.ofReal_zero, mul_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by
      simpa [hg0] using (hg.continuousAt (x := (0 : ℝ))).tendsto.norm)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num)
  · exact (continuousAt_congr ((isOpen_Ioi.eventually_mem hx).mono fun y hy ↦ by
      rw [Real.sign_of_pos hy, Complex.ofReal_one, mul_one])).mpr hg.continuousAt

theorem continuous_unitSgnAbsPowChar {α : ℂ} (hα : 0 < α.re) :
    Continuous (unitSgnAbsPowChar α : ↥unitOpenSub → ℂ) :=
  (continuous_mul_sign_of_continuous_zero
    ((Complex.continuous_ofReal_cpow_const hα).comp continuous_abs)
    (by simp [Complex.zero_cpow (ne_of_apply_ne Complex.re hα.ne')])).comp continuous_subtype_val
theorem unitSgnAbsPowChar_ne_zero (α : ℂ) :
    (unitSgnAbsPowChar α : ↥unitOpenSub → ℂ) ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 unitHalf
  rw [Pi.zero_apply, unitSgnAbsPowChar_apply, mul_eq_zero, Complex.cpow_eq_zero_iff,
    Complex.ofReal_eq_zero, Complex.ofReal_eq_zero, abs_eq_zero, Real.sign_eq_zero_iff] at h
  norm_num [unitHalf] at h
theorem unitOneChar_ne_unitAbsPowChar {α : ℂ} (hα : α ≠ 0) : unitOneChar ≠ unitAbsPowChar α :=
  fun h ↦ one_ne_zero <| by
    have h0 := DFunLike.congr_fun h unitZero
    rwa [unitOneChar_apply, unitAbsPowChar_apply_zero hα _ rfl] at h0
theorem unitOneChar_ne_unitSgnAbsPowChar (α : ℂ) : unitOneChar ≠ unitSgnAbsPowChar α := fun h ↦
  one_ne_zero <| by
    have h0 := DFunLike.congr_fun h unitZero
    rwa [unitOneChar_apply, unitSgnAbsPowChar_apply_zero α _ rfl] at h0
theorem unitAbsPowChar_ne_unitSgnAbsPowChar (α β : ℂ) :
    unitAbsPowChar α ≠ unitSgnAbsPowChar β := fun h ↦ by
  have hp := DFunLike.congr_fun h unitHalf; have hq := DFunLike.congr_fun h unitNegHalf
  simp only [unitAbsPowChar_apply, unitSgnAbsPowChar_apply, unitHalf, unitNegHalf] at hp hq
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Complex.ofReal_one, mul_one] at hp
  rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
    Real.sign_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at hq
  norm_num at hp hq
  have hpow0 := (mul_eq_zero.mp (by
    linear_combination hp + hq : (2 : ℂ) * (1 / 2 : ℂ) ^ α = 0)).resolve_left two_ne_zero
  rw [Complex.cpow_eq_zero_iff] at hpow0; norm_num at hpow0
/-- For `0 < t`, `Real.exp (-t)` belongs to `unitOpenSub`. -/
theorem exp_neg_mem_unitOpenSub {t : ℝ} (ht : 0 < t) : Real.exp (-t) ∈ unitOpenSub :=
  (mem_unitOpenSub_iff).mpr
    ⟨by linarith [Real.exp_pos (-t)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
private lemma cpow_eq_cpow_on_unitOpenSub_imp {α β : ℂ}
    (h : ∀ x ∈ unitOpenSub, 0 < x → ((x : ℝ) : ℂ) ^ α = ((x : ℝ) : ℂ) ^ β) : α = β := by
  have hexp_eq : ∀ t : ℝ, 0 < t → Complex.exp (-t * α) = Complex.exp (-t * β) := fun t ht ↦ by
    have hx := h (Real.exp (-t)) (exp_neg_mem_unitOpenSub ht) (Real.exp_pos (-t))
    have hpos : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-t))
    rw [Complex.cpow_def_of_ne_zero hpos, Complex.cpow_def_of_ne_zero hpos,
      ← Complex.ofReal_log (Real.exp_pos (-t)).le, Real.log_exp] at hx
    simpa [Complex.ofReal_neg] using hx
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq 1 zero_lt_one)
  have hk_neg : α - β = -(k : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Complex.ofReal_one, neg_mul, one_mul] at hk; linear_combination -hk
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, neg_zero, zero_mul] at hk_neg; exact sub_eq_zero.mp hk_neg
  · exfalso; have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    let t : ℝ := 1 / (2 * |(k : ℝ)|)
    have h1 := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (hexp_eq t (by positivity))
    have hsign_eq : (k : ℝ) / |(k : ℝ)| = Real.sign (k : ℝ) := by
      rcases lt_trichotomy k 0 with hklt | hk0' | hkgt
      · rw [abs_of_neg (Int.cast_lt_zero.mpr hklt), Real.sign_of_neg (Int.cast_lt_zero.mpr hklt),
          div_neg, div_self hk_ne]
      · exact absurd hk0' hk0
      · rw [abs_of_pos (Int.cast_pos.mpr hkgt), Real.sign_of_pos (Int.cast_pos.mpr hkgt),
          div_self hk_ne]
    have hdiv : ((t : ℝ) : ℂ) * (k : ℂ) * 2 = (Real.sign (k : ℝ) : ℂ) := by
      exact_mod_cast (by dsimp only [t]; rw [← hsign_eq]; field_simp [abs_ne_zero.mpr hk_ne])
    rw [show -(t : ℂ) * α - -(t : ℂ) * β = -(t : ℂ) * (α - β) by ring, hk_neg,
      show -((t : ℂ)) * (-(k : ℂ) * (2 * Real.pi * Complex.I)) =
        ((t : ℂ) * (k : ℂ) * 2) * (Real.pi * Complex.I) by ring, hdiv] at h1
    rcases Real.sign_apply_eq_of_ne_zero (k : ℝ) hk_ne with hneg | hpos
    · rw [hneg, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, Complex.exp_neg,
        one_mul, Complex.exp_pi_mul_I, inv_neg, inv_one] at h1; norm_num at h1
    · rw [hpos, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at h1; norm_num at h1

theorem unitAbsPowChar_eq_iff (α β : ℂ) : unitAbsPowChar α = unitAbsPowChar β ↔ α = β :=
  ⟨fun h ↦ cpow_eq_cpow_on_unitOpenSub_imp fun x hx hxpos ↦ by
    simpa [unitAbsPowChar_apply, abs_of_pos hxpos] using DFunLike.congr_fun h ⟨x, hx⟩,
    fun h ↦ by subst h; rfl⟩

theorem unitSgnAbsPowChar_eq_iff (α β : ℂ) : unitSgnAbsPowChar α = unitSgnAbsPowChar β ↔ α = β :=
  ⟨fun h ↦ cpow_eq_cpow_on_unitOpenSub_imp fun x hx hxpos ↦ by
    simpa [unitSgnAbsPowChar_apply, abs_of_pos hxpos, Real.sign_of_pos hxpos] using
      DFunLike.congr_fun h ⟨x, hx⟩, fun h ↦ by subst h; rfl⟩

private lemma exp_eq_of_continuous_add_mul {F : ℝ → ℂ} (hFc : Continuous F)
    (hF0 : F 0 = 1) (hFmul : ∀ s t : ℝ, F (s + t) = F s * F t) :
    ∃ β : ℂ, ∀ t : ℝ, F t = Complex.exp (β * t) := by
  have hFne : ∀ t : ℝ, F t ≠ 0 := fun t ht ↦ by
    have h1 := hFmul t (-t); rw [add_neg_cancel, hF0, ht, zero_mul] at h1; exact one_ne_zero h1
  have hFneg : ∀ t : ℝ, F (-t) = (F t)⁻¹ := fun t ↦
    eq_inv_of_mul_eq_one_left (by rw [← hFmul, neg_add_cancel, hF0])
  have hFzpow : ∀ (k : ℤ) (u : ℝ), F (k * u) = (F u) ^ k := fun k u ↦ by
    induction k with
    | zero => simp [hF0]
    | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hFmul, ih, mul_comm,
        zpow_add_one₀ (hFne u), mul_comm]
    | pred n ih => rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, hFmul, ih,
        hFneg, zpow_sub_one₀ (hFne u)]
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((Complex.continuous_re.comp hFc).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by simp [hF0])) : {t : ℝ | 0 < (F t).re} ∈ 𝓝 (0 : ℝ))
  let c : ℝ := δ / 3; have hcpos : 0 < c := by positivity
  let H : ℝ → ℂ := fun u ↦ F (c * u)
  have hH_re : ∀ u : ℝ, |u| ≤ 2 → 0 < (H u).re := fun u hu ↦ hδ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hcpos]
    linarith [mul_le_mul_of_nonneg_left hu hcpos.le, show c * 2 < δ by dsimp only [c]; linarith])
  have hlog_add : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      Complex.log (H (u + v)) = Complex.log (H u) + Complex.log (H v) := fun u v hu hv ↦ by
    have hH_arg : ∀ w : ℝ, |w| ≤ 1 →
        (H w).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun w hw ↦
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hH_re w (by linarith))),
       Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hH_re w (by linarith)))⟩
    dsimp only [H]; rw [mul_add, hFmul]
    exact Complex.log_mul (hFne _) (hFne _)
      ⟨by linarith [(hH_arg u hu).1, (hH_arg v hv).1],
       by linarith [(hH_arg u hu).2, (hH_arg v hv).2]⟩
  have hH_div : ∀ n : ℕ, 0 < n →
      H (1 / (n : ℝ)) = Complex.exp (((1 / (n : ℝ) : ℝ) : ℂ) * Complex.log (H 1)) := fun n hn ↦ by
    have hsum : ∀ k : ℕ, k ≤ n →
        Complex.log (H ((k : ℝ) / (n : ℝ))) = (k : ℂ) * Complex.log (H (1 / (n : ℝ))) := by
      intro k hk; induction k with
      | zero => simp [H, hF0]
      | succ m ih =>
        rw [Nat.cast_succ, add_div, hlog_add _ _
          (by rw [abs_of_nonneg (by positivity)]
              exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast Nat.le_of_succ_le hk))
          (by rw [abs_of_nonneg (by positivity)]
              exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn)),
          ih (Nat.le_of_succ_le hk)]; push_cast; ring
    have hn_eq := hsum n le_rfl; rw [div_self (Nat.cast_ne_zero.mpr hn.ne')] at hn_eq
    have hHne : H (1 / (n : ℝ)) ≠ 0 := hFne _
    rw [← Complex.exp_log hHne, show Complex.log (H (1 / (n : ℝ))) =
      ((1 / (n : ℝ) : ℝ) : ℂ) * Complex.log (H 1) by
        rw [hn_eq, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
        field_simp [Nat.cast_ne_zero.mpr hn.ne']]
  have heq : H = fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.log (H 1)) :=
    Rat.denseRange_cast.equalizer (hFc.comp (continuous_const.mul continuous_id)) (by fun_prop)
      (funext fun q ↦ by
        have hF_rat : H (q : ℝ) = (H (1 / (q.den : ℝ))) ^ q.num := by
          dsimp only [H]
          rw [show c * (q : ℝ) = (q.num : ℝ) * (c * (1 / (q.den : ℝ))) by rw [Rat.cast_def]; ring]
          exact hFzpow q.num (c * (1 / (q.den : ℝ)))
        change H (q : ℝ) = Complex.exp ((q : ℂ) * Complex.log (H 1))
        rw [hF_rat, hH_div q.den q.pos, ← Complex.exp_int_mul, Rat.cast_def]; congr 1
        push_cast; ring)
  refine ⟨Complex.log (H 1) / c, fun t ↦ ?_⟩
  have ht := congrFun heq (t / c)
  dsimp only [H] at ht; rw [mul_div_cancel₀ _ hcpos.ne'] at ht; rw [ht]
  congr 1; dsimp only [H]; rw [mul_one, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hcpos.ne']

private lemma pow_mem_unitOpenSub {y : ↥unitOpenSub} :
    ∀ m : ℕ, 0 < m → y.1 ^ m ∈ unitOpenSub := fun m hm ↦ (mem_unitOpenSub_iff).mpr (abs_lt.mp <| by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg y.1) (abs_lt_one_of_mem_unitOpenSub y) hm.ne')

private lemma map_pow_unitOpenSub (χ : ↥unitOpenSub →ₙ* ℂ) (y : ↥unitOpenSub) :
    ∀ m : ℕ, (hm : 0 < m) → χ ⟨y.1 ^ m, pow_mem_unitOpenSub m hm⟩ = (χ y) ^ m := fun m ↦ by
  induction m with
  | zero => intro h0; exact False.elim (Nat.not_lt_zero 0 h0)
  | succ k ih =>
    intro _; rcases k with _ | k'
    · simp [Subtype.coe_eta]
    · have hkpos : 0 < k' + 1 := Nat.succ_pos k'
      rw [show (⟨y.1 ^ (k' + 2), pow_mem_unitOpenSub (k' + 2) (Nat.succ_pos _)⟩ : ↥unitOpenSub) =
          ⟨y.1 ^ (k' + 1), pow_mem_unitOpenSub (k' + 1) hkpos⟩ * y from
        Subtype.ext (by change y.1 ^ (k' + 2) = y.1 ^ (k' + 1) * y.1; rw [pow_succ]),
        map_mul, ih hkpos]; ring

/-- A nonzero character on `(-1, 1)` is nonvanishing off `0`. -/
theorem mulHom_unitOpenSub_ne_zero_of_ne_zero {χ : ↥unitOpenSub →ₙ* ℂ}
    (hχ_ne : (χ : ↥unitOpenSub → ℂ) ≠ 0) : ∀ x : ↥unitOpenSub, x.1 ≠ 0 → χ x ≠ 0 := by
  intro x hx0 hx_zero
  have hsq_pos : 0 < x.1 * x.1 := mul_self_pos.mpr hx0
  have hsq_zero : χ (x * x) = 0 := by rw [map_mul, hx_zero, zero_mul]
  apply hχ_ne; ext y; rw [Pi.zero_apply]
  by_cases hy0 : y.1 = 0
  · rw [show y = unitZero from Subtype.ext hy0,
      show unitZero = (x * x) * unitZero from Subtype.ext (by simp [unitZero]),
      map_mul, hsq_zero, zero_mul]
  · have hy_abs_lt := abs_lt_one_of_mem_unitOpenSub y
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg y.1) hy_abs_lt).eventually
      (gt_mem_nhds hsq_pos)).exists
    have hpow_eq : (⟨y.1 ^ (n + 1), pow_mem_unitOpenSub (n + 1) (Nat.succ_pos n)⟩ :
        ↥unitOpenSub) = (x * x) * ⟨y.1 ^ (n + 1) / (x.1 * x.1), (mem_unitOpenSub_iff).mpr
          (abs_lt.mp <| by
            rw [abs_div, abs_pow, abs_of_pos hsq_pos, div_lt_one hsq_pos]
            exact lt_of_le_of_lt (pow_le_pow_of_le_one (abs_nonneg y.1) hy_abs_lt.le
              (Nat.le_succ n)) hn)⟩ :=
      Subtype.ext (by change y.1 ^ (n + 1) = (x.1 * x.1) * (y.1 ^ (n + 1) / (x.1 * x.1))
                      exact (mul_div_cancel₀ _ hsq_pos.ne').symm)
    exact eq_zero_of_pow_eq_zero (by
      rw [← map_pow_unitOpenSub χ y (n + 1) (Nat.succ_pos n), hpow_eq, map_mul, hsq_zero, zero_mul])

/-- Continuity on `(0, ∞)` pulled back from a continuous map `m : Ioi 0 → U`. -/
theorem continuous_on_Ioi_of_map {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
    (m : Set.Ioi (0 : ℝ) → U) (hm : Continuous m) (φ : U → X) (hφ : Continuous φ)
    (f : ℝ → X) (hf : ∀ t : ℝ, (ht : 0 < t) → f t = φ (m ⟨t, ht⟩)) :
    ∀ t : ℝ, 0 < t → ContinuousAt f t := fun t ht ↦
  (continuousOn_iff_continuous_domRestrict.mpr (by
    rw [show (Set.Ioi (0 : ℝ)).domRestrict f = fun u : Set.Ioi (0 : ℝ) ↦ φ (m u) from
      funext fun u ↦ hf u.1 u.2]; exact hφ.comp hm)).continuousAt (isOpen_Ioi.mem_nhds ht)
/-- Right-hand limit of `t + 1` at `0⁺` is `1`. -/
theorem tendsto_add1_nhdsGT_zero : Filter.Tendsto (fun t : ℝ ↦ t + 1) (𝓝[>] 0) (𝓝 1) :=
  ((continuousAt_id (x := (0 : ℝ))).tendsto.add tendsto_const_nhds).mono_left
    nhdsWithin_le_nhds |> fun h ↦ by simpa using h
/-- Negation maps `𝓝[<] 0` into `𝓝[>] 0`. -/
theorem tendsto_neg_nhdsLT_nhdsGT : Filter.Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(by simpa using (continuous_neg.continuousAt
    (x := (0 : ℝ))).tendsto : Filter.Tendsto (fun u : ℝ ↦ -u) (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
      nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ (hu : _ < 0) ↦ neg_pos.mpr hu⟩
/-- Piecewise continuity on `ℝ` glued from right and left limits at `0`. -/
theorem continuous_extend_Ioi {f : ℝ → ℂ} {inv : ℂ → ℂ} {z₀ : ℂ}
    (hf_cont : ∀ t : ℝ, 0 < t → ContinuousAt f t) (hf_tend : Filter.Tendsto f (𝓝[>] 0) (𝓝 z₀))
    (hinv_cont : ∀ t : ℝ, t < 0 → ContinuousAt (fun u ↦ inv (f (-u))) t)
    (hinv_tend : Filter.Tendsto (fun u ↦ inv (f (-u))) (𝓝[<] 0) (𝓝 z₀)) :
    Continuous (fun t : ℝ ↦ if 0 < t then f t else if t = 0 then z₀ else inv (f (-t))) := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuousAt_congr ((isOpen_Iio.eventually_mem ht).mono fun u (hu : u < 0) ↦ by
      simp [not_lt.mpr hu.le, hu.ne])).mpr (hinv_cont t ht)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · simp only [ContinuousWithinAt, lt_irrefl, ↓reduceIte]
      exact Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun u (hu : u < 0) ↦ by
        simp [not_lt.mpr hu.le, hu.ne]) hinv_tend
    · simp only [ContinuousWithinAt, lt_irrefl, ↓reduceIte]
      exact Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ by
        simp [hu]) hf_tend
  · exact (continuousAt_congr ((isOpen_Ioi.eventually_mem ht).mono fun u (hu : 0 < u) ↦ by
      simp [hu])).mpr (hf_cont t ht)

/-- Classification of continuous nonzero multiplicative characters on `(-1, 1)`. -/
theorem continuous_mulHom_unitOpenSub_classification {χ : ↥unitOpenSub →ₙ* ℂ}
    (hχ_cont : Continuous (χ : ↥unitOpenSub → ℂ)) (hχ_ne : (χ : ↥unitOpenSub → ℂ) ≠ 0) :
    χ = unitOneChar ∨ (∃ α : ℂ, 0 < α.re ∧ χ = unitAbsPowChar α) ∨
      (∃ α : ℂ, 0 < α.re ∧ χ = unitSgnAbsPowChar α) := by
  have hχ0_sq : χ unitZero * χ unitZero = χ unitZero := by
    rw [← map_mul, show unitZero * unitZero = unitZero from Subtype.ext (mul_zero 0)]
  rcases mul_eq_zero.mp (show χ unitZero * (χ unitZero - 1) = 0 by linear_combination hχ0_sq)
      with hz0 | hz1
  · have hχ_nz := mulHom_unitOpenSub_ne_zero_of_ne_zero hχ_ne
    let f : ℝ → ℂ := fun t ↦
      if ht : 0 < t then χ ⟨Real.exp (-t), exp_neg_mem_unitOpenSub ht⟩ else 0
    have hf_mul : ∀ s t : ℝ, 0 < s → 0 < t → f (s + t) = f s * f t := fun s t hs ht ↦ by
      simp only [f, dite_eq_left hs, dite_eq_left ht, dite_eq_left (add_pos hs ht), ← map_mul]
      congr 1; refine Subtype.ext ?_
      change Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t); rw [neg_add, Real.exp_add]
    have hf_cont : ∀ t : ℝ, 0 < t → ContinuousAt f t := continuous_on_Ioi_of_map
      (fun u : Set.Ioi (0 : ℝ) ↦ (⟨Real.exp (-u.1), exp_neg_mem_unitOpenSub u.2⟩ : ↥unitOpenSub))
      (Continuous.subtype_mk (Real.continuous_exp.comp continuous_subtype_val.neg) _)
      χ hχ_cont f (fun t ht ↦ dite_eq_left ht)
    have hF_ne_pos : ∀ t : ℝ, 0 < t → f t ≠ 0 := fun t ht ↦ by
      dsimp only [f]; rw [dite_eq_left ht]; exact hχ_nz _ (Real.exp_ne_zero (-t))
    have hf_tend_one : Filter.Tendsto f (𝓝[>] 0) (𝓝 1) := by
      have hf1_ne := hF_ne_pos 1 zero_lt_one
      have hf_add1 : Filter.Tendsto (fun t : ℝ ↦ f (t + 1) / f 1) (𝓝[>] 0) (𝓝 (f 1 / f 1)) :=
        ((hf_cont 1 zero_lt_one).tendsto.comp tendsto_add1_nhdsGT_zero).div_const (f 1)
      rw [div_self hf1_ne] at hf_add1
      exact hf_add1.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [hf_mul t 1 ht zero_lt_one, mul_div_cancel_right₀ _ hf1_ne])
    let F : ℝ → ℂ := fun t ↦ if 0 < t then f t else if t = 0 then 1 else (f (-t))⁻¹
    have hF0 : F 0 = 1 := by simp [F]
    have hF_pos : ∀ t : ℝ, 0 < t → F t = f t := fun t ht ↦ by simp [F, ht]
    have hF_neg : ∀ t : ℝ, t < 0 → F t = (f (-t))⁻¹ := fun t ht ↦ by
      simp [F, not_lt.mpr ht.le, ht.ne]
    have hF_mul : ∀ s t : ℝ, F (s + t) = F s * F t := fun s t ↦ by
      have hpn : ∀ a b : ℝ, 0 < a → b < 0 → F (a + b) = F a * F b := fun a b ha hb ↦ by
        rcases lt_trichotomy (a + b) 0 with h | h | h
        · have heq := hf_mul (-(a + b)) a (neg_pos.mpr h) ha
          rw [show -(a + b) + a = -b by ring] at heq
          rw [hF_neg _ h, hF_pos _ ha, hF_neg _ hb, heq, mul_inv,
            mul_comm (f (-(a + b)))⁻¹, ← mul_assoc, mul_inv_cancel₀ (hF_ne_pos a ha), one_mul]
        · rw [h, hF0, hF_pos _ ha, hF_neg _ hb, show -b = a by linarith,
            mul_inv_cancel₀ (hF_ne_pos a ha)]
        · have heq := hf_mul (a + b) (-b) h (neg_pos.mpr hb)
          rw [show a + b + -b = a by ring] at heq
          rw [hF_pos _ h, hF_pos _ ha, hF_neg _ hb, heq, mul_assoc,
            mul_inv_cancel₀ (hF_ne_pos (-b) (neg_pos.mpr hb)), mul_one]
      rcases lt_trichotomy s 0 with hs | rfl | hs <;>
          rcases lt_trichotomy t 0 with ht | rfl | ht <;> try simp [hF0]
      · rw [hF_neg _ (add_neg hs ht), hF_neg _ hs, hF_neg _ ht, neg_add,
          hf_mul (-s) (-t) (neg_pos.mpr hs) (neg_pos.mpr ht), mul_inv]
      · rw [add_comm, hpn t s ht hs, mul_comm]
      · exact hpn s t hs ht
      · rw [hF_pos _ (add_pos hs ht), hF_pos _ hs, hF_pos _ ht, hf_mul s t hs ht]
    have hF_cont : Continuous F := continuous_extend_Ioi hf_cont hf_tend_one
      (fun t ht ↦ ((hf_cont (-t) (neg_pos.mpr ht)).comp continuous_neg.continuousAt).inv₀
        (hF_ne_pos (-t) (neg_pos.mpr ht)))
      (by simpa using (hf_tend_one.comp tendsto_neg_nhdsLT_nhdsGT).inv₀ one_ne_zero)
    obtain ⟨β, hβ⟩ := exp_eq_of_continuous_add_mul hF_cont hF0 hF_mul
    let α : ℂ := -β
    have hpos_val : ∀ x : ↥unitOpenSub, 0 < x.1 → χ x = ((x.1 : ℝ) : ℂ) ^ α := fun x hxpos ↦ by
      have ht_pos : 0 < -Real.log x.1 := neg_pos.mpr (Real.log_neg hxpos x.2.2)
      have h1 : χ x = f (-Real.log x.1) := by
        conv_lhs => rw [show x = ⟨Real.exp (-(-Real.log x.1)), exp_neg_mem_unitOpenSub ht_pos⟩
          from Subtype.ext (by simp [Real.exp_log hxpos])]
        dsimp only [f]; rw [dite_eq_left ht_pos]
      rw [h1, ← hF_pos _ ht_pos, hβ (-Real.log x.1),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
        ← Complex.ofReal_log hxpos.le]; congr 1; simp only [α, Complex.ofReal_neg]; ring
    have hα_pos : 0 < α.re := by
      by_contra hle; push Not at hle
      let seq : ℕ → ↥unitOpenSub := fun n ↦
        ⟨1 / ((n : ℝ) + 2), (mem_unitOpenSub_iff).mpr
          ⟨by have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
              linarith,
           (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩
      have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 unitZero) := by
        rw [tendsto_subtype_rng]
        simpa [seq, unitZero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by
            dsimp only [Function.comp_apply]; push_cast; ring
      exact absurd (ge_of_tendsto (by simpa [hz0] using
          (hχ_cont.continuousAt.tendsto.comp hseq_tend).norm)
        (Filter.Eventually.of_forall fun n ↦ by
          have hpos : (0 : ℝ) < (seq n).1 := by dsimp only [seq]; positivity
          rw [hpos_val (seq n) hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
          simpa using Real.rpow_le_rpow_of_exponent_ge hpos ((div_le_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) n])) hle)) (by norm_num)
    let c : ℂ := χ unitNegHalf / χ unitHalf
    have hhalf_ne : χ unitHalf ≠ 0 := hχ_nz unitHalf (by norm_num [unitHalf])
    have hcsq : c ^ 2 = 1 := by
      have hmul : χ unitNegHalf * χ unitNegHalf = χ unitHalf * χ unitHalf := by
        rw [← map_mul, ← map_mul, show unitNegHalf * unitNegHalf = unitHalf * unitHalf from
          Subtype.ext (by change (-1 / 2 : ℝ) * (-1 / 2) = (1 / 2) * (1 / 2); norm_num)]
      dsimp only [c]; field_simp [hhalf_ne]; linear_combination hmul
    have hc_ratio : ∀ r : ↥unitOpenSub, 0 < r.1 → ∀ nr : ↥unitOpenSub, nr.1 = -r.1 →
        χ nr = c * χ r := fun r _ nr hnr ↦ by
      have hχ_mul : χ nr * χ unitHalf = χ r * χ unitNegHalf := by
        rw [← map_mul, ← map_mul, show nr * unitHalf = r * unitNegHalf from
          Subtype.ext (by change nr.1 * (1 / 2) = r.1 * (-1 / 2); rw [hnr]; ring)]
      dsimp only [c]; field_simp [hhalf_ne]; linear_combination hχ_mul
    rcases sq_eq_one_iff.mp hcsq with hc1 | hcm1
    · refine Or.inr (Or.inl ⟨α, hα_pos, MulHom.ext fun x ↦ ?_⟩)
      rcases lt_trichotomy x.1 0 with hx | hx0 | hx
      · let px : ↥unitOpenSub := ⟨-x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
        have hrel := hc_ratio px (neg_pos.mpr hx) x (by simp [px])
        rw [hc1, one_mul, hpos_val px (neg_pos.mpr hx)] at hrel
        rw [hrel, unitAbsPowChar_apply, abs_of_neg hx]
      · rw [show x = unitZero from Subtype.ext hx0, hz0,
          unitAbsPowChar_apply_zero (ne_of_apply_ne Complex.re hα_pos.ne') _ rfl]
      · rw [hpos_val x hx, unitAbsPowChar_apply, abs_of_pos hx]
    · refine Or.inr (Or.inr ⟨α, hα_pos, MulHom.ext fun x ↦ ?_⟩)
      rcases lt_trichotomy x.1 0 with hx | hx0 | hx
      · let px : ↥unitOpenSub := ⟨-x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
        have hrel := hc_ratio px (neg_pos.mpr hx) x (by simp [px])
        rw [hcm1, hpos_val px (neg_pos.mpr hx)] at hrel
        rw [hrel, unitSgnAbsPowChar_apply, abs_of_neg hx, Real.sign_of_neg hx]
        simp only [px, Complex.ofReal_neg, Complex.ofReal_one]; ring
      · rw [show x = unitZero from Subtype.ext hx0, hz0, unitSgnAbsPowChar_apply_zero α _ rfl]
      · rw [hpos_val x hx, unitSgnAbsPowChar_apply, abs_of_pos hx, Real.sign_of_pos hx,
          Complex.ofReal_one, mul_one]
  · refine Or.inl (MulHom.ext fun x ↦ ?_)
    let p : ℕ → ↥unitOpenSub :=
      fun n ↦ ⟨x.1 ^ (n + 1), pow_mem_unitOpenSub (n + 1) (Nat.succ_pos n)⟩
    have htend1 : Filter.Tendsto (fun n : ℕ ↦ χ (p n)) Filter.atTop (𝓝 1) := by
      rw [← sub_eq_zero.mp hz1]
      refine hχ_cont.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr ?_)
      have hpow_abs : Filter.Tendsto (fun n : ℕ ↦ |x.1| ^ (n + 1)) Filter.atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x.1)
          (abs_lt_one_of_mem_unitOpenSub x)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [p, unitZero] using show Filter.Tendsto (fun n : ℕ ↦ x.1 ^ (n + 1)) Filter.atTop
        (𝓝 0) by
          rw [tendsto_zero_iff_norm_tendsto_zero]; simpa [Real.norm_eq_abs, abs_pow] using hpow_abs
    have htend2' : Filter.Tendsto (fun n : ℕ ↦ χ (p (n + 1))) Filter.atTop (𝓝 (χ x)) := by
      rw [show (fun n : ℕ ↦ χ (p (n + 1))) = fun n : ℕ ↦ χ x * χ (p n) from funext fun n ↦ by
        rw [show p (n + 1) = x * p n from Subtype.ext
          (by change x.1 ^ (n + 2) = x.1 * x.1 ^ (n + 1); rw [pow_succ']), map_mul]]
      simpa using tendsto_const_nhds.mul htend1
    rw [unitOneChar_apply]
    exact (tendsto_nhds_unique (htend1.comp (Filter.tendsto_add_atTop_nat 1)) htend2').symm

/-- Equivalence characterizing continuous nonzero multiplicative characters on `(-1, 1)`. -/
theorem continuous_mulHom_unitOpenSub_iff (χ : ↥unitOpenSub →ₙ* ℂ) :
    (Continuous (χ : ↥unitOpenSub → ℂ) ∧ (χ : ↥unitOpenSub → ℂ) ≠ 0) ↔
      (χ = unitOneChar ∨ (∃ α : ℂ, 0 < α.re ∧ χ = unitAbsPowChar α) ∨
        (∃ α : ℂ, 0 < α.re ∧ χ = unitSgnAbsPowChar α)) := by
  refine ⟨fun ⟨hc, hne⟩ ↦ continuous_mulHom_unitOpenSub_classification hc hne, ?_⟩
  rintro (rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
  · exact ⟨continuous_unitOneChar, unitOneChar_ne_zero⟩
  · exact ⟨continuous_unitAbsPowChar hα, unitAbsPowChar_ne_zero α⟩
  · exact ⟨continuous_unitSgnAbsPowChar hα, unitSgnAbsPowChar_ne_zero α⟩

end UnitOpenSubChars

end Papers.arxiv_2210_06181

end
