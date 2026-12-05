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

public import Papers.arxiv_2210_06181.IntervalSquareChars

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Interval Square Example: 2D Characters, Null Ideals, and Additive Maps (`arXiv:2210.06181v1`)

Tensor-product classification of all continuous characters (including `0`, via
`continuous_mulHom_intervalSquare_eq_tensorProd_all`) and continuous nonzero characters on
`IntervalSquare`, null ideals (`∅`, `intervalNullLeft`, `intervalNullRight`,
`intervalNullLeft ∪ intervalNullRight`), emptiness of prime layers, continuous additive maps
`intervalLogAdd` on `S \ I`, parity characterizations, and ideal-layer continuity from Section 9,
Example 2 of `arXiv:2210.06181v1`.

## Main declarations

- `mulHom_intervalSquare_eq_tensorProd`, `continuous_mulHom_intervalSquare_eq_tensorProd`,
  `continuous_mulHom_intervalSquare_eq_tensorProd_all`,
  `continuous_mulHom_intervalSquare_classification`, `intervalNullLeft`, `intervalNullRight`,
  `nullIdeal_continuous_mulHom_intervalSquare`, `nullIdeal_unitOneChar_tensorProd`,
  `nullIdeal_unitAbsPowChar_one_left`, `nullIdeal_unitAbsPowChar_one_right`,
  `nullIdeal_unitAbsPowChar_tensorProd`, `nullIdeal_unitSgnAbsPowChar_tensorProd`,
  `primeLayer_eq_empty_of_continuous_mulHom_intervalSquare`,
  `continuous_even_mulHom_intervalSquare_iff`.
- `intervalLogAdd`, `intervalLogAdd_def`, `isAdditive_eq_zero_of_nullIdeal_empty`,
  `continuous_isAdditive_on_nonNull_iff`, `isEvenOnNonNull_intervalLogAdd_and_ne_zero_iff`,
  `isOddOnNonNull_intervalLogAdd_and_ne_zero_iff`, `continuous_idealLayerExt_absPow`,
  `continuous_idealLayerExt_sgnAbsPow`.

## Source correspondence

Corresponds to Section 9, Example 2 of `Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

Line 1008 omits the empty null ideal `∅ = I_{χ₀ ⊗ χ₀}`
(`nullIdeal_continuous_mulHom_intervalSquare`, `nullIdeal_unitOneChar_tensorProd`), while the
tensor-product factorization holds for all continuous characters including `0`
(`continuous_mulHom_intervalSquare_eq_tensorProd_all`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom
open scoped Topology

section IntervalSquareChars

private lemma mulHom_intervalSquare_tensorProd_aux {χ : IntervalSquare →ₙ* ℂ}
    {p₀ : IntervalSquare} (hp₀ : χ p₀ ≠ 0) :
    let χ₁ : ↥unitOpenSub →ₙ* ℂ := ⟨fun x ↦ χ (x * p₀.1, p₀.2) / χ p₀, fun x y ↦ by
      have hχ := congrArg χ (show (x * p₀.1, p₀.2) * (y * p₀.1, p₀.2) =
        (x * y * p₀.1, p₀.2) * p₀ from Prod.ext (Subtype.ext (by
          change (x.1 * p₀.1.1) * (y.1 * p₀.1.1) = (x.1 * y.1 * p₀.1.1) * p₀.1.1; ring)) rfl)
      rw [map_mul, map_mul] at hχ; change _ / _ = (_ / _) * (_ / _)
      rw [div_mul_div_comm, hχ, mul_div_mul_right _ _ hp₀]⟩
    let χ₂ : ↥unitOpenSub →ₙ* ℂ := ⟨fun y ↦ χ (p₀.1, y * p₀.2) / χ p₀, fun x y ↦ by
      have hχ := congrArg χ (show (p₀.1, x * p₀.2) * (p₀.1, y * p₀.2) =
        (p₀.1, x * y * p₀.2) * p₀ from Prod.ext rfl (Subtype.ext (by
          change (x.1 * p₀.2.1) * (y.1 * p₀.2.1) = (x.1 * y.1 * p₀.2.1) * p₀.2.1; ring)))
      rw [map_mul, map_mul] at hχ; change _ / _ = (_ / _) * (_ / _)
      rw [div_mul_div_comm, hχ, mul_div_mul_right _ _ hp₀]⟩
    (χ₁ : ↥unitOpenSub → ℂ) ≠ 0 ∧ (χ₂ : ↥unitOpenSub → ℂ) ≠ 0 ∧ χ = charTensorProd χ₁ χ₂ := by
  intro χ₁ χ₂
  have heq : χ = charTensorProd χ₁ χ₂ := MulHom.ext fun p ↦ by
    rw [charTensorProd_apply]; change χ p = (_ / _) * (_ / _)
    have hχ := congrArg χ (show (p.1 * p₀.1, p₀.2) * (p₀.1, p.2 * p₀.2) = p * (p₀ * p₀) from
      Prod.ext (Subtype.ext (by change (p.1.1 * p₀.1.1) * p₀.1.1 = p.1.1 * (p₀.1.1 * p₀.1.1); ring))
        (Subtype.ext (by change p₀.2.1 * (p.2.1 * p₀.2.1) = p.2.1 * (p₀.2.1 * p₀.2.1); ring)))
    rw [map_mul, map_mul, map_mul] at hχ
    rw [div_mul_div_comm, hχ, mul_div_cancel_right₀ _ (mul_ne_zero hp₀ hp₀)]
  exact ⟨fun h0 ↦ hp₀ (by simpa [charTensorProd_apply, h0] using congrArg (· p₀) heq),
    fun h0 ↦ hp₀ (by simpa [charTensorProd_apply, h0] using congrArg (· p₀) heq), heq⟩

/-- Unitless tensor decomposition of any nonzero multiplicative character on `IntervalSquare`. -/
theorem mulHom_intervalSquare_eq_tensorProd {χ : IntervalSquare →ₙ* ℂ}
    (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    ∃ (χ₁ χ₂ : ↥unitOpenSub →ₙ* ℂ), (χ₁ : ↥unitOpenSub → ℂ) ≠ 0 ∧
      (χ₂ : ↥unitOpenSub → ℂ) ≠ 0 ∧ χ = charTensorProd χ₁ χ₂ := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : IntervalSquare, χ p₀ ≠ 0 := by by_contra! h0; exact hχ_ne (funext h0)
  exact ⟨_, _, mulHom_intervalSquare_tensorProd_aux hp₀⟩

/-- Continuous unitless tensor decomposition on `IntervalSquare`. -/
theorem continuous_mulHom_intervalSquare_eq_tensorProd {χ : IntervalSquare →ₙ* ℂ}
    (hχ_cont : Continuous (χ : IntervalSquare → ℂ)) (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    ∃ (χ₁ χ₂ : ↥unitOpenSub →ₙ* ℂ), Continuous (χ₁ : ↥unitOpenSub → ℂ) ∧
      Continuous (χ₂ : ↥unitOpenSub → ℂ) ∧ (χ₁ : ↥unitOpenSub → ℂ) ≠ 0 ∧
      (χ₂ : ↥unitOpenSub → ℂ) ≠ 0 ∧ χ = charTensorProd χ₁ χ₂ := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : IntervalSquare, χ p₀ ≠ 0 := by by_contra! h0; exact hχ_ne (funext h0)
  obtain ⟨h₁, h₂, heq⟩ := mulHom_intervalSquare_tensorProd_aux hp₀
  exact ⟨_, _,
    (hχ_cont.comp ((continuous_id.mul continuous_const).prodMk continuous_const)).div_const _,
    (hχ_cont.comp (continuous_const.prodMk (continuous_id.mul continuous_const))).div_const _,
    h₁, h₂, heq⟩

/-- Every continuous multiplicative character `χ : IntervalSquare →ₙ* ℂ` (including `0`) factors
as a tensor product `charTensorProd χ₁ χ₂` of two continuous multiplicative characters on
`(-1, 1)`. -/
theorem continuous_mulHom_intervalSquare_eq_tensorProd_all {χ : IntervalSquare →ₙ* ℂ}
    (hχ_cont : Continuous (χ : IntervalSquare → ℂ)) :
    ∃ (χ₁ χ₂ : ↥unitOpenSub →ₙ* ℂ), Continuous (χ₁ : ↥unitOpenSub → ℂ) ∧
      Continuous (χ₂ : ↥unitOpenSub → ℂ) ∧ χ = charTensorProd χ₁ χ₂ := by
  by_cases hχ0 : (χ : IntervalSquare → ℂ) = 0
  · let zeroChar : ↥unitOpenSub →ₙ* ℂ := ⟨fun _ ↦ 0, fun _ _ ↦ (mul_zero 0).symm⟩
    refine ⟨zeroChar, zeroChar, continuous_const, continuous_const, MulHom.ext fun p ↦ ?_⟩
    rw [charTensorProd_apply]
    change χ p = (0 : ℂ) * 0
    rw [mul_zero]
    exact congrFun hχ0 p
  · obtain ⟨χ₁, χ₂, hc₁, hc₂, _, _, heq⟩ :=
      continuous_mulHom_intervalSquare_eq_tensorProd hχ_cont hχ0
    exact ⟨χ₁, χ₂, hc₁, hc₂, heq⟩

/-- Complete classification of continuous nonzero multiplicative characters on `IntervalSquare`. -/
theorem continuous_mulHom_intervalSquare_classification {χ : IntervalSquare →ₙ* ℂ}
    (hχ_cont : Continuous (χ : IntervalSquare → ℂ)) (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    ∃ (χ₁ χ₂ : ↥unitOpenSub →ₙ* ℂ),
      (χ₁ = unitOneChar ∨ (∃ α : ℂ, 0 < α.re ∧ χ₁ = unitAbsPowChar α) ∨
        (∃ α : ℂ, 0 < α.re ∧ χ₁ = unitSgnAbsPowChar α)) ∧
      (χ₂ = unitOneChar ∨ (∃ β : ℂ, 0 < β.re ∧ χ₂ = unitAbsPowChar β) ∨
        (∃ β : ℂ, 0 < β.re ∧ χ₂ = unitSgnAbsPowChar β)) ∧ χ = charTensorProd χ₁ χ₂ := by
  obtain ⟨χ₁, χ₂, hc₁, hc₂, hne₁, hne₂, rfl⟩ :=
    continuous_mulHom_intervalSquare_eq_tensorProd hχ_cont hχ_ne
  exact ⟨χ₁, χ₂, continuous_mulHom_unitOpenSub_classification hc₁ hne₁,
    continuous_mulHom_unitOpenSub_classification hc₂ hne₂, rfl⟩

/-- The left coordinate-axis ideal `I₁ = {0} × (-1, 1)` on `IntervalSquare`. -/
def intervalNullLeft : Set IntervalSquare := {p : IntervalSquare | p.1.1 = 0}
theorem intervalNullLeft_def : intervalNullLeft = {p : IntervalSquare | p.1.1 = 0} := rfl
@[simp, grind =] theorem mem_intervalNullLeft_iff {p : IntervalSquare} :
    p ∈ intervalNullLeft ↔ p.1.1 = 0 := Iff.rfl

/-- The right coordinate-axis ideal `I₂ = (-1, 1) × {0}` on `IntervalSquare`. -/
def intervalNullRight : Set IntervalSquare := {p : IntervalSquare | p.2.1 = 0}
theorem intervalNullRight_def : intervalNullRight = {p : IntervalSquare | p.2.1 = 0} := rfl
@[simp, grind =] theorem mem_intervalNullRight_iff {p : IntervalSquare} :
    p ∈ intervalNullRight ↔ p.2.1 = 0 := Iff.rfl

private lemma unitChar_eq_zero_iff_of_ne {ξ : ↥unitOpenSub →ₙ* ℂ}
    (hξ : ξ = unitOneChar ∨ (∃ α : ℂ, 0 < α.re ∧ ξ = unitAbsPowChar α) ∨
      (∃ α : ℂ, 0 < α.re ∧ ξ = unitSgnAbsPowChar α)) (hne : ξ ≠ unitOneChar)
    (x : ↥unitOpenSub) : ξ x = 0 ↔ x.1 = 0 := by
  rcases hξ with rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
  · exact absurd rfl hne
  · exact unitAbsPowChar_eq_zero_iff (ne_of_apply_ne Complex.re hα.ne') x
  · exact unitSgnAbsPowChar_eq_zero_iff (ne_of_apply_ne Complex.re hα.ne') x

/-- Null ideals of continuous nonzero characters on `IntervalSquare` are `∅`, `I₁`, `I₂`, or
`I₁ ∪ I₂`. -/
theorem nullIdeal_continuous_mulHom_intervalSquare {χ : IntervalSquare →ₙ* ℂ}
    (hχ_cont : Continuous (χ : IntervalSquare → ℂ)) (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    χ.nullIdeal = ∅ ∨ χ.nullIdeal = intervalNullLeft ∨
      χ.nullIdeal = intervalNullRight ∨ χ.nullIdeal = intervalNullLeft ∪ intervalNullRight := by
  obtain ⟨χ₁, χ₂, h₁, h₂, rfl⟩ := continuous_mulHom_intervalSquare_classification hχ_cont hχ_ne
  by_cases h1 : χ₁ = unitOneChar <;> by_cases h2 : χ₂ = unitOneChar
  · subst h1; subst h2
    refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ?_)
    rwa [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply,
      unitOneChar_apply, mul_one] at hp
  · subst h1; refine Or.inr (Or.inr (Or.inl (Set.ext fun p ↦ ?_)))
    rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply, one_mul,
      mem_intervalNullRight_iff]; exact unitChar_eq_zero_iff_of_ne h₂ h2 p.2
  · subst h2; refine Or.inr (Or.inl (Set.ext fun p ↦ ?_))
    rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply, mul_one,
      mem_intervalNullLeft_iff]; exact unitChar_eq_zero_iff_of_ne h₁ h1 p.1
  · refine Or.inr (Or.inr (Or.inr (Set.ext fun p ↦ ?_)))
    rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, mul_eq_zero, Set.mem_union,
      mem_intervalNullLeft_iff, mem_intervalNullRight_iff, unitChar_eq_zero_iff_of_ne h₁ h1 p.1,
      unitChar_eq_zero_iff_of_ne h₂ h2 p.2]
theorem nullIdeal_unitOneChar_tensorProd :
    (charTensorProd unitOneChar unitOneChar).nullIdeal = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ one_ne_zero (by
    rwa [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply,
      unitOneChar_apply, mul_one] at hp)
theorem nullIdeal_unitAbsPowChar_tensorProd {α : ℂ} (hα : α ≠ 0) :
    (charTensorProd (unitAbsPowChar α) (unitAbsPowChar α)).nullIdeal =
      intervalNullLeft ∪ intervalNullRight := by
  ext p; rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, mul_eq_zero,
    unitAbsPowChar_eq_zero_iff hα, unitAbsPowChar_eq_zero_iff hα, Set.mem_union,
    mem_intervalNullLeft_iff, mem_intervalNullRight_iff]
theorem nullIdeal_unitSgnAbsPowChar_tensorProd {α : ℂ} (hα : α ≠ 0) :
    (charTensorProd (unitSgnAbsPowChar α) (unitSgnAbsPowChar α)).nullIdeal =
      intervalNullLeft ∪ intervalNullRight := by
  ext p; rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, mul_eq_zero,
    unitSgnAbsPowChar_eq_zero_iff hα, unitSgnAbsPowChar_eq_zero_iff hα, Set.mem_union,
    mem_intervalNullLeft_iff, mem_intervalNullRight_iff]

/-- The character `χ_1 ⊗ χ_0` has null ideal equal to `intervalNullLeft`. -/
theorem nullIdeal_unitAbsPowChar_one_left :
    (charTensorProd (unitAbsPowChar 1) unitOneChar).nullIdeal = intervalNullLeft := by
  ext p; rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply, mul_one,
    unitAbsPowChar_eq_zero_iff one_ne_zero, mem_intervalNullLeft_iff]

/-- The character `χ_0 ⊗ χ_1` has null ideal equal to `intervalNullRight`. -/
theorem nullIdeal_unitAbsPowChar_one_right :
    (charTensorProd unitOneChar (unitAbsPowChar 1)).nullIdeal = intervalNullRight := by
  ext p; rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, unitOneChar_apply, one_mul,
    unitAbsPowChar_eq_zero_iff one_ne_zero, mem_intervalNullRight_iff]
private lemma sqSet_intervalNullLeft : sqSet intervalNullLeft = intervalNullLeft := by
  ext p; refine ⟨fun ⟨a, ha, b, _, hab⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [mem_intervalNullLeft_iff] at ha ⊢; rw [← hab, Prod.fst_mul]
    change a.1.1 * b.1.1 = 0; rw [ha, zero_mul]
  · obtain ⟨x, -, y, -, hxy⟩ := (mem_sqSet_iff).mp (by
      rw [sqSet_univ_unitOpenSub]; exact Set.mem_univ p.2)
    exact ⟨(unitZero, x), rfl, (unitZero, y), rfl,
      Prod.ext (Subtype.ext (by change (0 : ℝ) * 0 = p.1.1; rw [mem_intervalNullLeft_iff.mp hp,
        mul_zero])) hxy⟩
private lemma sqSet_intervalNullRight : sqSet intervalNullRight = intervalNullRight := by
  ext p; refine ⟨fun ⟨a, ha, b, _, hab⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [mem_intervalNullRight_iff] at ha ⊢; rw [← hab, Prod.snd_mul]
    change a.2.1 * b.2.1 = 0; rw [ha, zero_mul]
  · obtain ⟨x, -, y, -, hxy⟩ := (mem_sqSet_iff).mp (by
      rw [sqSet_univ_unitOpenSub]; exact Set.mem_univ p.1)
    exact ⟨(x, unitZero), rfl, (y, unitZero), rfl,
      Prod.ext hxy (Subtype.ext (by change (0 : ℝ) * 0 = p.2.1; rw [mem_intervalNullRight_iff.mp hp,
        mul_zero]))⟩
private lemma sqSet_intervalNullLeft_union_right :
    sqSet (intervalNullLeft ∪ intervalNullRight) = intervalNullLeft ∪ intervalNullRight := by
  ext p; refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [← hab, Set.mem_union, mem_intervalNullLeft_iff, mem_intervalNullRight_iff]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (by change a.1.1 * b.1.1 = 0; rw [mem_intervalNullLeft_iff.mp ha, zero_mul])
    · exact Or.inl (by change a.1.1 * b.1.1 = 0; rw [mem_intervalNullLeft_iff.mp ha, zero_mul])
    · exact Or.inr (by change a.2.1 * b.2.1 = 0; rw [mem_intervalNullRight_iff.mp ha, zero_mul])
    · exact Or.inr (by change a.2.1 * b.2.1 = 0; rw [mem_intervalNullRight_iff.mp ha, zero_mul])
  · rcases hp with hp | hp
    · obtain ⟨a, ha, b, hb, hab⟩ := (mem_sqSet_iff).mp (sqSet_intervalNullLeft.symm ▸ hp)
      exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := (mem_sqSet_iff).mp (sqSet_intervalNullRight.symm ▸ hp)
      exact ⟨a, Or.inr ha, b, Or.inr hb, hab⟩
theorem primeLayer_eq_empty_of_nullIdeal_cases {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = ∅ ∨ χ.nullIdeal = intervalNullLeft ∨
      χ.nullIdeal = intervalNullRight ∨ χ.nullIdeal = intervalNullLeft ∪ intervalNullRight) :
    χ.primeLayer = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  rw [MulHom.mem_primeLayer_iff, Set.mem_sdiff] at hp; rcases hp with ⟨⟨hp1, hp2⟩, -⟩
  rcases hnull with h | h | h | h
  · rw [h] at hp1; exact hp1
  · rw [h, sqSet_intervalNullLeft] at hp2; rw [h] at hp1; exact hp2 hp1
  · rw [h, sqSet_intervalNullRight] at hp2; rw [h] at hp1; exact hp2 hp1
  · rw [h, sqSet_intervalNullLeft_union_right] at hp2; rw [h] at hp1; exact hp2 hp1
theorem primeLayer_eq_empty_of_continuous_mulHom_intervalSquare {χ : IntervalSquare →ₙ* ℂ}
    (hχ_cont : Continuous (χ : IntervalSquare → ℂ)) (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    χ.primeLayer = ∅ :=
  primeLayer_eq_empty_of_nullIdeal_cases (nullIdeal_continuous_mulHom_intervalSquare hχ_cont hχ_ne)

/-- Classification of continuous nonzero `intervalSwap`-even multiplicative characters on
`IntervalSquare`. -/
theorem continuous_even_mulHom_intervalSquare_iff {χ : IntervalSquare →ₙ* ℂ}
    (hχ_ne : (χ : IntervalSquare → ℂ) ≠ 0) :
    (Continuous (χ : IntervalSquare → ℂ) ∧ IsEvenUnder intervalSwap (χ : IntervalSquare → ℂ)) ↔
      (χ = charTensorProd unitOneChar unitOneChar ∨
        (∃ α : ℂ, 0 < α.re ∧ χ = charTensorProd (unitAbsPowChar α) (unitAbsPowChar α)) ∨
        (∃ α : ℂ, 0 < α.re ∧ χ = charTensorProd (unitSgnAbsPowChar α) (unitSgnAbsPowChar α))) := by
  constructor
  · rintro ⟨hχ_cont, hχ_even⟩
    obtain ⟨χ₁, χ₂, hc₁, _, hne₁, hne₂, rfl⟩ :=
      continuous_mulHom_intervalSquare_eq_tensorProd hχ_cont hχ_ne
    have h₁₂ : χ₁ = χ₂ := by
      have h1h : χ₁ unitHalf ≠ 0 :=
        mulHom_unitOpenSub_ne_zero_of_ne_zero hne₁ unitHalf (by rw [coe_unitHalf]; norm_num)
      have h2h : χ₂ unitHalf ≠ 0 :=
        mulHom_unitOpenSub_ne_zero_of_ne_zero hne₂ unitHalf (by rw [coe_unitHalf]; norm_num)
      let c : ℂ := χ₁ unitHalf / χ₂ unitHalf
      have hratio : ∀ x : ↥unitOpenSub, χ₁ x = c * χ₂ x := fun x ↦ by
        have hev := (isEvenUnder_iff intervalSwap _).mp hχ_even (x, unitHalf)
        rw [intervalSwap_apply, charTensorProd_apply, charTensorProd_apply] at hev
        dsimp only [c]; rw [div_mul_eq_mul_div, eq_div_iff h2h]; exact hev.symm
      have hc1 : c = 1 := (mul_eq_zero.mp (by
        linear_combination (mul_eq_zero.mp (by
          have heq := hratio (unitHalf * unitHalf); rw [map_mul, map_mul, hratio unitHalf] at heq
          linear_combination heq : (c ^ 2 - c) * (χ₂ unitHalf * χ₂ unitHalf) = 0)).resolve_right
          (mul_ne_zero h2h h2h) : c * (c - 1) = 0)).elim
        (fun h0 ↦ absurd h0 (div_ne_zero h1h h2h)) sub_eq_zero.mp
      exact MulHom.ext fun x ↦ by rw [hratio x, hc1, one_mul]
    subst h₁₂
    rcases continuous_mulHom_unitOpenSub_classification hc₁ hne₁ with
        rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨α, hα, rfl⟩)
    · exact Or.inr (Or.inr ⟨α, hα, rfl⟩)
  · rintro (rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · exact ⟨continuous_charTensorProd continuous_unitOneChar continuous_unitOneChar,
        (isEvenUnder_iff intervalSwap _).mpr fun p ↦ by simp [charTensorProd_apply]⟩
    · exact ⟨continuous_charTensorProd (continuous_unitAbsPowChar hα)
          (continuous_unitAbsPowChar hα),
        (isEvenUnder_iff intervalSwap _).mpr fun p ↦ by simp [charTensorProd_apply, mul_comm]⟩
    · exact ⟨continuous_charTensorProd (continuous_unitSgnAbsPowChar hα)
          (continuous_unitSgnAbsPowChar hα),
        (isEvenUnder_iff intervalSwap _).mpr fun p ↦ by simp [charTensorProd_apply, mul_comm]⟩

end IntervalSquareChars

section IntervalAdditiveAndIdealLayer

/-- The logarithmic additive map `(x, y) ↦ a * log |x| + b * log |y|` on
`↥χ.nonNullSubsemigroup` for characters `χ` on `IntervalSquare`. -/
noncomputable def intervalLogAdd {χ : IntervalSquare →ₙ* ℂ} (a b : ℂ) :
    ↥χ.nonNullSubsemigroup → ℂ :=
  fun u ↦ a * (Real.log |u.1.1.1| : ℂ) + b * (Real.log |u.1.2.1| : ℂ)

/-- Unapplied formula for `intervalLogAdd`. -/
theorem intervalLogAdd_def {χ : IntervalSquare →ₙ* ℂ} (a b : ℂ) :
    intervalLogAdd (χ := χ) a b =
      fun u ↦ a * (Real.log |u.1.1.1| : ℂ) + b * (Real.log |u.1.2.1| : ℂ) := rfl

/-- Evaluation of `intervalLogAdd` at a point `u`. -/
@[simp, grind =] theorem intervalLogAdd_apply {χ : IntervalSquare →ₙ* ℂ} (a b : ℂ)
    (u : ↥χ.nonNullSubsemigroup) :
    intervalLogAdd a b u = a * (Real.log |u.1.1.1| : ℂ) + b * (Real.log |u.1.2.1| : ℂ) := rfl

private noncomputable def unitQuarter : ↥unitOpenSub :=
  ⟨1 / 4, (mem_unitOpenSub_iff).mpr ⟨by norm_num, by norm_num⟩⟩

/-- Non-null membership for `intervalNullLeft ∪ intervalNullRight` is nonzero coordinates. -/
theorem mem_nonNull_iff_coords_ne_zero {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight) (p : IntervalSquare) :
    p ∈ χ.nonNullSubsemigroup ↔ p.1.1 ≠ 0 ∧ p.2.1 ≠ 0 := by
  have h1 : p ∈ χ.nonNullSubsemigroup ↔ p ∉ χ.nullIdeal := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, MulHom.mem_nullIdeal_iff]
  rw [h1, hnull, Set.mem_union, mem_intervalNullLeft_iff, mem_intervalNullRight_iff, not_or]

/-- When `χ.nullIdeal = ∅`, every additive map on `↥χ.nonNullSubsemigroup` vanishes identically. -/
theorem isAdditive_eq_zero_of_nullIdeal_empty {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = ∅) {A : ↥χ.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) : A = 0 := by
  have hz0_mem : ((unitZero, unitZero) : IntervalSquare) ∈ χ.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff]; change ¬ χ (unitZero, unitZero) = 0
    rw [← MulHom.mem_nullIdeal_iff, hnull]; exact Set.notMem_empty _
  let z₀ : ↥χ.nonNullSubsemigroup := ⟨(unitZero, unitZero), hz0_mem⟩
  have hAz₀ : A z₀ = 0 := by
    have h := (isAdditive_iff A).mp hA z₀ z₀
    rw [show z₀ * z₀ = z₀ from Subtype.ext (Prod.ext (Subtype.ext (mul_zero 0))
      (Subtype.ext (mul_zero 0)))] at h; linear_combination -h
  ext u; rw [Pi.zero_apply]; have h := (isAdditive_iff A).mp hA z₀ u
  rw [show z₀ * u = z₀ from Subtype.ext (Prod.ext (Subtype.ext (zero_mul _))
    (Subtype.ext (zero_mul _))), hAz₀, zero_add] at h; exact h.symm

private lemma exists_mul_log_of_continuous_additive_unitOpenSub
    {B : {x : ↥unitOpenSub // x.1 ≠ 0} → ℂ} (hBc : Continuous B)
    (hBadd : ∀ x y : {x : ↥unitOpenSub // x.1 ≠ 0},
      B ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩ = B x + B y) :
    ∃ a : ℂ, ∀ x : {x : ↥unitOpenSub // x.1 ≠ 0}, B x = a * (Real.log |x.1.1| : ℂ) := by
  have hBneg : ∀ x nx : {x : ↥unitOpenSub // x.1 ≠ 0}, nx.1.1 = -x.1.1 → B nx = B x := by
    intro x nx hnx
    have h2 : B nx + B nx = B x + B x := by
      rw [← hBadd, ← hBadd, show (⟨nx.1 * nx.1, mul_ne_zero nx.2 nx.2⟩ :
        {x : ↥unitOpenSub // x.1 ≠ 0}) = ⟨x.1 * x.1, mul_ne_zero x.2 x.2⟩ from
        Subtype.ext (Subtype.ext (by
          change nx.1.1 * nx.1.1 = x.1.1 * x.1.1; rw [hnx, neg_mul_neg]))]
    linear_combination h2 / 2
  let g : ℝ → ℂ := fun t ↦ if ht : 0 < t then
    B ⟨⟨Real.exp (-t), exp_neg_mem_unitOpenSub ht⟩, Real.exp_ne_zero (-t)⟩ else 0
  have hg_add : ∀ s t : ℝ, 0 < s → 0 < t → g (s + t) = g s + g t := fun s t hs ht ↦ by
    simp only [g, dite_eq_left hs, dite_eq_left ht, dite_eq_left (add_pos hs ht), ← hBadd]
    congr 2; refine Subtype.ext ?_
    change Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t); rw [neg_add, Real.exp_add]
  have hg_cont : ∀ t : ℝ, 0 < t → ContinuousAt g t := continuous_on_Ioi_of_map
    (fun u : Set.Ioi (0 : ℝ) ↦ (⟨⟨Real.exp (-u.1), exp_neg_mem_unitOpenSub u.2⟩,
      Real.exp_ne_zero (-u.1)⟩ : {x : ↥unitOpenSub // x.1 ≠ 0}))
    (Continuous.subtype_mk (Continuous.subtype_mk
      (Real.continuous_exp.comp continuous_subtype_val.neg) _) _)
    B hBc g (fun t ht ↦ dite_eq_left ht)
  have hg_tend_zero : Filter.Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hsub : Filter.Tendsto (fun t : ℝ ↦ g (t + 1) - g 1) (𝓝[>] 0) (𝓝 (g 1 - g 1)) :=
      ((hg_cont 1 zero_lt_one).tendsto.comp tendsto_add1_nhdsGT_zero).sub_const (g 1)
    rw [sub_self] at hsub
    exact hsub.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [hg_add t 1 ht zero_lt_one, add_sub_cancel_right])
  let Gfun : ℝ → ℂ := fun t ↦ if 0 < t then g t else if t = 0 then 0 else -g (-t)
  have hG0 : Gfun 0 = 0 := by simp [Gfun]
  have hG_pos : ∀ t : ℝ, 0 < t → Gfun t = g t := fun t ht ↦ by simp [Gfun, ht]
  have hG_neg : ∀ t : ℝ, t < 0 → Gfun t = -g (-t) := fun t ht ↦ by
    simp [Gfun, not_lt.mpr ht.le, ht.ne]
  have hG_add : ∀ s t : ℝ, Gfun (s + t) = Gfun s + Gfun t := fun s t ↦ by
    have hpn : ∀ a b : ℝ, 0 < a → b < 0 → Gfun (a + b) = Gfun a + Gfun b := fun a b ha hb ↦ by
      rcases lt_trichotomy (a + b) 0 with h | h | h
      · have heq := hg_add (-(a + b)) a (neg_pos.mpr h) ha
        rw [show -(a + b) + a = -b by ring] at heq
        rw [hG_neg _ h, hG_pos _ ha, hG_neg _ hb, heq]; ring
      · rw [h, hG0, hG_pos _ ha, hG_neg _ hb, show -b = a by linarith]; ring
      · have heq := hg_add (a + b) (-b) h (neg_pos.mpr hb)
        rw [show a + b + -b = a by ring] at heq
        rw [hG_pos _ h, hG_pos _ ha, hG_neg _ hb, heq]; ring
    rcases lt_trichotomy s 0 with hs | rfl | hs <;>
        rcases lt_trichotomy t 0 with ht | rfl | ht <;> try simp [hG0]
    · rw [hG_neg _ (add_neg hs ht), hG_neg _ hs, hG_neg _ ht, neg_add,
        hg_add (-s) (-t) (neg_pos.mpr hs) (neg_pos.mpr ht)]; ring
    · rw [add_comm, hpn t s ht hs, add_comm]
    · exact hpn s t hs ht
    · rw [hG_pos _ (add_pos hs ht), hG_pos _ hs, hG_pos _ ht, hg_add s t hs ht]
  let G : ℝ →+ ℂ := AddMonoidHom.mk' Gfun hG_add
  have hG_lin : ∀ t : ℝ, G t = (t : ℂ) * G 1 := fun t ↦ by
    simpa [smul_eq_mul, Complex.real_smul] using map_real_smul G (continuous_extend_Ioi hg_cont
      hg_tend_zero (fun u hu ↦ ((hg_cont (-u) (neg_pos.mpr hu)).comp
        continuous_neg.continuousAt).neg)
      (by simpa using (hg_tend_zero.comp tendsto_neg_nhdsLT_nhdsGT).neg)) t 1
  refine ⟨-G 1, fun x ↦ ?_⟩
  have hx_abs_pos : 0 < |x.1.1| := abs_pos.mpr x.2
  have hx_abs_lt1 : |x.1.1| < 1 := abs_lt_one_of_mem_unitOpenSub x.1
  have ht_pos : 0 < -Real.log |x.1.1| := neg_pos.mpr (Real.log_neg hx_abs_pos hx_abs_lt1)
  let ax : {y : ↥unitOpenSub // y.1 ≠ 0} :=
    ⟨⟨|x.1.1|, (mem_unitOpenSub_iff).mpr ⟨by linarith, hx_abs_lt1⟩⟩, hx_abs_pos.ne'⟩
  have hB_abs : B x = B ax := by
    rcases lt_trichotomy x.1.1 0 with hx | hx0 | hx
    · exact (hBneg x ax (abs_of_neg hx)).symm
    · exact absurd hx0 x.2
    · exact congrArg B (Subtype.ext (Subtype.ext (abs_of_pos hx).symm))
  have hB_g : B ax = g (-Real.log |x.1.1|) := by
    conv_lhs => rw [show ax = ⟨⟨Real.exp (-(-Real.log |x.1.1|)), exp_neg_mem_unitOpenSub ht_pos⟩,
        Real.exp_ne_zero _⟩ from Subtype.ext (Subtype.ext (by
      change |x.1.1| = Real.exp (-(-Real.log |x.1.1|)); rw [neg_neg, Real.exp_log hx_abs_pos]))]
    dsimp only [g]; rw [dite_eq_left ht_pos]
  rw [hB_abs, hB_g, ← hG_pos _ ht_pos]
  change G (-Real.log |x.1.1|) = -G 1 * (Real.log |x.1.1| : ℂ)
  rw [hG_lin (-Real.log |x.1.1|), Complex.ofReal_neg]; ring

/-- Characterization of continuous additive maps on `↥χ.nonNullSubsemigroup` when
`χ.nullIdeal = I₁ ∪ I₂`. -/
theorem continuous_isAdditive_on_nonNull_iff {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight)
    {A : ↥χ.nonNullSubsemigroup → ℂ} :
    (Continuous A ∧ IsAdditive A) ↔ ∃ a b : ℂ, A = intervalLogAdd a b := by
  have hmem_iff := mem_nonNull_iff_coords_ne_zero hnull
  constructor
  · rintro ⟨hAc, hAadd⟩
    have hadd_eq := (isAdditive_iff A).mp hAadd
    have hh0 : unitHalf.1 ≠ 0 := by rw [coe_unitHalf]; norm_num
    let mkL : {x : ↥unitOpenSub // x.1 ≠ 0} → ↥χ.nonNullSubsemigroup := fun x ↦
      ⟨(x.1, unitHalf), (hmem_iff _).mpr ⟨x.2, hh0⟩⟩
    let mkR : {y : ↥unitOpenSub // y.1 ≠ 0} → ↥χ.nonNullSubsemigroup := fun y ↦
      ⟨(unitHalf, y.1), (hmem_iff _).mpr ⟨hh0, y.2⟩⟩
    let u₁₁ : ↥χ.nonNullSubsemigroup := ⟨(unitHalf, unitHalf), (hmem_iff _).mpr ⟨hh0, hh0⟩⟩
    let u₁₂ : ↥χ.nonNullSubsemigroup :=
      ⟨(unitHalf, unitHalf * unitHalf), (hmem_iff _).mpr ⟨hh0, mul_ne_zero hh0 hh0⟩⟩
    let u₂₁ : ↥χ.nonNullSubsemigroup :=
      ⟨(unitHalf * unitHalf, unitHalf), (hmem_iff _).mpr ⟨mul_ne_zero hh0 hh0, hh0⟩⟩
    let C₁ : ℂ := A u₁₂ - A u₁₁; let C₂ : ℂ := A u₂₁ - A u₁₁
    let B₁ : {x : ↥unitOpenSub // x.1 ≠ 0} → ℂ := fun x ↦ A (mkL x) - C₁
    let B₂ : {y : ↥unitOpenSub // y.1 ≠ 0} → ℂ := fun y ↦ A (mkR y) - C₂
    have hC_sum : C₁ + C₂ = A u₁₁ := by
      have hA := congrArg A (show u₁₂ * u₂₁ = u₁₁ * (u₁₁ * u₁₁) from
        Subtype.ext (Prod.ext rfl (mul_assoc _ _ _)))
      rw [hadd_eq, hadd_eq, hadd_eq] at hA; dsimp only [C₁, C₂]; linear_combination hA
    have hB₁_cont : Continuous B₁ :=
      (hAc.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _)).sub
        continuous_const
    have hB₂_cont : Continuous B₂ :=
      (hAc.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _)).sub
        continuous_const
    obtain ⟨a, ha⟩ := exists_mul_log_of_continuous_additive_unitOpenSub hB₁_cont fun x y ↦ by
      have hsh := congrArg A (show (⟨(x.1 * y.1, unitHalf * unitHalf), (hmem_iff _).mpr
          ⟨mul_ne_zero x.2 y.2, mul_ne_zero hh0 hh0⟩⟩ : ↥χ.nonNullSubsemigroup) * u₁₁ =
          mkL ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩ * u₁₂ from
        Subtype.ext (Prod.ext rfl (mul_assoc _ _ _)))
      rw [hadd_eq, hadd_eq] at hsh
      have hAm := hadd_eq (mkL x) (mkL y); dsimp only [B₁, C₁]; linear_combination -hsh + hAm
    obtain ⟨b, hb⟩ := exists_mul_log_of_continuous_additive_unitOpenSub hB₂_cont fun x y ↦ by
      have hsh := congrArg A (show (⟨(unitHalf * unitHalf, x.1 * y.1), (hmem_iff _).mpr
          ⟨mul_ne_zero hh0 hh0, mul_ne_zero x.2 y.2⟩⟩ : ↥χ.nonNullSubsemigroup) * u₁₁ =
          mkR ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩ * u₂₁ from
        Subtype.ext (Prod.ext (mul_assoc _ _ _) rfl))
      rw [hadd_eq, hadd_eq] at hsh
      have hAm := hadd_eq (mkR x) (mkR y); dsimp only [B₂, C₂]; linear_combination -hsh + hAm
    refine ⟨a, b, funext fun u ↦ ?_⟩
    let ux : {x : ↥unitOpenSub // x.1 ≠ 0} := ⟨u.1.1, ((hmem_iff u.1).mp u.2).1⟩
    let uy : {y : ↥unitOpenSub // y.1 ≠ 0} := ⟨u.1.2, ((hmem_iff u.1).mp u.2).2⟩
    have hA := congrArg A (show u * u₁₁ = mkL ux * mkR uy from
      Subtype.ext (Prod.ext rfl (mul_comm _ _)))
    rw [hadd_eq, hadd_eq] at hA
    rw [show A u = B₁ ux + B₂ uy from by dsimp only [B₁, B₂]; linear_combination hA + hC_sum,
      ha ux, hb uy, intervalLogAdd_apply]
  · rintro ⟨a, b, rfl⟩
    refine ⟨(continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).abs).log
          fun u ↦ abs_ne_zero.mpr ((hmem_iff u.1).mp u.2).1))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).abs).log
          fun u ↦ abs_ne_zero.mpr ((hmem_iff u.1).mp u.2).2))), ?_⟩
    rw [isAdditive_iff]; intro u v
    have hu := (hmem_iff u.1).mp u.2; have hv := (hmem_iff v.1).mp v.2
    simp only [intervalLogAdd_apply]
    change a * (Real.log |u.1.1.1 * v.1.1.1| : ℂ) + b * (Real.log |u.1.2.1 * v.1.2.1| : ℂ) = _
    rw [abs_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hu.1) (abs_ne_zero.mpr hv.1),
      Real.log_mul (abs_ne_zero.mpr hu.2) (abs_ne_zero.mpr hv.2),
      Complex.ofReal_add, Complex.ofReal_add]; ring
/-- `log (1 / 2)` is nonzero in `ℂ`. -/
theorem log_half_ne_zero : (Real.log |(1 / 2 : ℝ)| : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
private lemma log_half_sub_log_quarter_ne_zero :
    ((Real.log |(1 / 2 : ℝ)| - Real.log |(1 / 4 : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, sub_ne_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact (Real.log_lt_log (by norm_num) (by norm_num)).ne'

/-- `intervalLogAdd (χ := χ) a b` is even and nonzero on `↥χ.nonNullSubsemigroup` iff `b = a`
and `a ≠ 0`. -/
theorem isEvenOnNonNull_intervalLogAdd_and_ne_zero_iff {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight)
    (hχc : χ.comp intervalSwap.toMulHom = χ) (a b : ℂ) :
    (IsEvenOnNonNull χ intervalSwap hχc (intervalLogAdd a b) ∧
      intervalLogAdd (χ := χ) a b ≠ 0) ↔ (b = a ∧ a ≠ 0) := by
  have hmem_iff := mem_nonNull_iff_coords_ne_zero hnull
  have hh1 : unitHalf.1 ≠ 0 := by rw [coe_unitHalf]; norm_num
  have hh2 : unitQuarter.1 ≠ 0 := by norm_num [unitQuarter]
  constructor
  · rintro ⟨heven, hne⟩
    have hev := (isEvenOnNonNull_iff χ intervalSwap hχc _).mp heven
      ⟨(unitHalf, unitQuarter), (hmem_iff _).mpr ⟨hh1, hh2⟩⟩
    simp only [intervalLogAdd_apply] at hev
    have hfac : (b - a) * ((Real.log |(1 / 2 : ℝ)| - Real.log |(1 / 4 : ℝ)| : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sub]
      change a * (Real.log |(1 / 4 : ℝ)| : ℂ) + b * (Real.log |(1 / 2 : ℝ)| : ℂ) =
        a * (Real.log |(1 / 2 : ℝ)| : ℂ) + b * (Real.log |(1 / 4 : ℝ)| : ℂ) at hev
      linear_combination hev
    have hba := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      log_half_sub_log_quarter_ne_zero)
    exact ⟨hba, fun ha0 ↦ hne (funext fun u ↦ by
      rw [intervalLogAdd_apply, hba, ha0, zero_mul, zero_mul, add_zero, Pi.zero_apply])⟩
  · rintro ⟨hab, ha0⟩; rw [hab] at *
    refine ⟨(isEvenOnNonNull_iff χ intervalSwap hχc _).mpr fun u ↦ by
      simp only [intervalLogAdd_apply]
      rw [show (χ.nonNullEquiv intervalSwap hχc u).1 = (u.1.2, u.1.1) from rfl]; ring, fun h0 ↦ ?_⟩
    have h := congrFun h0 ⟨(unitHalf, unitHalf), (hmem_iff _).mpr ⟨hh1, hh1⟩⟩
    rw [Pi.zero_apply, intervalLogAdd_apply] at h
    exact ha0 (mul_left_cancel₀ two_ne_zero (by
      rw [mul_zero]; exact (mul_eq_zero.mp (by
        change a * (Real.log |(1 / 2 : ℝ)| : ℂ) + a * (Real.log |(1 / 2 : ℝ)| : ℂ) = 0 at h
        linear_combination h : (2 * a) * (Real.log |(1 / 2 : ℝ)| : ℂ) = 0)).resolve_right
        log_half_ne_zero))

/-- `intervalLogAdd (χ := χ) a b` is odd and nonzero on `↥χ.nonNullSubsemigroup` iff `b = -a`
and `a ≠ 0`. -/
theorem isOddOnNonNull_intervalLogAdd_and_ne_zero_iff {χ : IntervalSquare →ₙ* ℂ}
    (hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight)
    (hχc : χ.comp intervalSwap.toMulHom = χ) (a b : ℂ) :
    (IsOddOnNonNull χ intervalSwap hχc (intervalLogAdd a b) ∧
      intervalLogAdd (χ := χ) a b ≠ 0) ↔ (b = -a ∧ a ≠ 0) := by
  have hmem_iff := mem_nonNull_iff_coords_ne_zero hnull
  have hh1 : unitHalf.1 ≠ 0 := by rw [coe_unitHalf]; norm_num
  have hh2 : unitQuarter.1 ≠ 0 := by norm_num [unitQuarter]
  constructor
  · rintro ⟨hodd, hne⟩
    have hod := (isOddOnNonNull_iff χ intervalSwap hχc _).mp hodd
      ⟨(unitHalf, unitHalf), (hmem_iff _).mpr ⟨hh1, hh1⟩⟩
    simp only [intervalLogAdd_apply] at hod
    have hsum0 : a + b = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (by
      change a * (Real.log |(1 / 2 : ℝ)| : ℂ) + b * (Real.log |(1 / 2 : ℝ)| : ℂ) =
        -(a * (Real.log |(1 / 2 : ℝ)| : ℂ) + b * (Real.log |(1 / 2 : ℝ)| : ℂ)) at hod
      linear_combination hod : (2 * (a + b)) * (Real.log |(1 / 2 : ℝ)| : ℂ) = 0)).resolve_right
      log_half_ne_zero)).resolve_left two_ne_zero
    have hab : b = -a := by linear_combination hsum0
    exact ⟨hab, fun ha0 ↦ hne (funext fun u ↦ by
      rw [intervalLogAdd_apply, hab, ha0, neg_zero, zero_mul, zero_mul, add_zero, Pi.zero_apply])⟩
  · rintro ⟨hab, ha0⟩; rw [hab] at *
    refine ⟨(isOddOnNonNull_iff χ intervalSwap hχc _).mpr fun u ↦ by
      simp only [intervalLogAdd_apply]
      rw [show (χ.nonNullEquiv intervalSwap hχc u).1 = (u.1.2, u.1.1) from rfl]; ring, fun h0 ↦ ?_⟩
    have h := congrFun h0 ⟨(unitHalf, unitQuarter), (hmem_iff _).mpr ⟨hh1, hh2⟩⟩
    rw [Pi.zero_apply, intervalLogAdd_apply] at h
    exact ha0 ((mul_eq_zero.mp (by
      rw [Complex.ofReal_sub]
      change a * (Real.log |(1 / 2 : ℝ)| : ℂ) + -a * (Real.log |(1 / 4 : ℝ)| : ℂ) = 0 at h
      linear_combination h : a * ((Real.log |(1 / 2 : ℝ)| - Real.log |(1 / 4 : ℝ)| : ℝ) : ℂ) =
        0)).resolve_right log_half_sub_log_quarter_ne_zero)

private lemma continuous_abs_cpow_mul_log {α : ℂ} (hα : 0 < α.re) :
    Continuous (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ α * (Real.log |x| : ℂ)) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show ((|0| : ℝ) : ℂ) ^ α *
      (Real.log |0| : ℂ) = 0 by simp, tendsto_zero_iff_norm_tendsto_zero]
    refine (by simpa using ((tendsto_log_mul_rpow_nhdsGT_zero hα).comp
        tendsto_abs_nhdsNE_zero).norm :
        Filter.Tendsto (fun y : ℝ ↦ ‖Real.log |y| * |y| ^ α.re‖) (𝓝[≠] 0) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun y (hy : y ≠ 0) ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy) α.re),
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hy), Complex.norm_real,
          Real.norm_eq_abs, mul_comm])
  · exact ((Complex.continuous_ofReal_cpow_const hα).comp continuous_abs).continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (abs_ne_zero.mpr hx)).comp continuous_abs.continuousAt))

private lemma continuous_idealLayerExt_of_prod {ξ : ↥unitOpenSub →ₙ* ℂ}
    (hnull_ξ : ∀ x : ↥unitOpenSub, ξ x = 0 ↔ x.1 = 0)
    (hξ_cont : Continuous (ξ : ↥unitOpenSub → ℂ))
    (hξ_log_cont : Continuous (fun x : ↥unitOpenSub ↦ ξ x * (Real.log |x.1| : ℂ))) (a b : ℂ) :
    let χ := charTensorProd ξ ξ
    Continuous (χ.idealLayerExt (intervalLogAdd a b) 0) := by
  intro χ
  have hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight := by
    ext p; rw [MulHom.mem_nullIdeal_iff, charTensorProd_apply, mul_eq_zero, hnull_ξ, hnull_ξ,
      Set.mem_union, mem_intervalNullLeft_iff, mem_intervalNullRight_iff]
  have hprime := primeLayer_eq_empty_of_nullIdeal_cases (Or.inr (Or.inr (Or.inr hnull)))
  rw [show χ.idealLayerExt (intervalLogAdd a b) 0 = fun p : IntervalSquare ↦
      a * (ξ p.1 * (Real.log |p.1.1| : ℂ)) * ξ p.2 +
        b * ξ p.1 * (ξ p.2 * (Real.log |p.2.1| : ℂ)) from by
    ext p; by_cases hp : p ∈ χ.nonNullSubsemigroup
    · rw [χ.idealLayerExt_of_mem_nonNull _ _ hp, charTensorProd_apply, intervalLogAdd_apply]
      ring
    · have hp_null : p ∈ χ.nullIdeal := by
        rw [MulHom.mem_nullIdeal_iff]; by_contra hne
        exact hp (χ.mem_nonNullSubsemigroup_iff.mpr hne)
      rw [χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ ⟨hp_null, hprime ▸ id⟩]
      rw [hnull, Set.mem_union, mem_intervalNullLeft_iff, mem_intervalNullRight_iff] at hp_null
      rcases hp_null with hp1 | hp2
      · simp [(hnull_ξ p.1).mpr hp1, hp1]
      · simp [(hnull_ξ p.2).mpr hp2, hp2]]
  exact ((continuous_const.mul (hξ_log_cont.comp continuous_fst)).mul
    (hξ_cont.comp continuous_snd)).add ((continuous_const.mul (hξ_cont.comp continuous_fst)).mul
    (hξ_log_cont.comp continuous_snd))

/-- Continuity on `IntervalSquare` of `χ.idealLayerExt (intervalLogAdd a b) 0` for
`χ = χ_α ⊗ χ_α` (`0 < α.re`). -/
theorem continuous_idealLayerExt_absPow {α : ℂ} (hα : 0 < α.re) (a b : ℂ) :
    let χ := charTensorProd (unitAbsPowChar α) (unitAbsPowChar α)
    Continuous (χ.idealLayerExt (intervalLogAdd a b) 0) :=
  continuous_idealLayerExt_of_prod
    (unitAbsPowChar_eq_zero_iff (ne_of_apply_ne Complex.re hα.ne'))
    (continuous_unitAbsPowChar hα)
    ((continuous_abs_cpow_mul_log hα).comp continuous_subtype_val) a b

/-- Continuity on `IntervalSquare` of `χ.idealLayerExt (intervalLogAdd a b) 0` for
`χ = χ_α' ⊗ χ_α'` (`0 < α.re`). -/
theorem continuous_idealLayerExt_sgnAbsPow {α : ℂ} (hα : 0 < α.re) (a b : ℂ) :
    let χ := charTensorProd (unitSgnAbsPowChar α) (unitSgnAbsPowChar α)
    Continuous (χ.idealLayerExt (intervalLogAdd a b) 0) :=
  continuous_idealLayerExt_of_prod
    (unitSgnAbsPowChar_eq_zero_iff (ne_of_apply_ne Complex.re hα.ne'))
    (continuous_unitSgnAbsPowChar hα) (by
      rw [show (fun x : ↥unitOpenSub ↦ unitSgnAbsPowChar α x * (Real.log |x.1| : ℂ)) =
          fun x : ↥unitOpenSub ↦ (((|x.1| : ℝ) : ℂ) ^ α * (Real.log |x.1| : ℂ)) *
            (Real.sign x.1 : ℂ) from funext fun x ↦ by rw [unitSgnAbsPowChar_apply]; ring]
      exact (continuous_mul_sign_of_continuous_zero (continuous_abs_cpow_mul_log hα)
        (by simp)).comp continuous_subtype_val) a b

end IntervalAdditiveAndIdealLayer

end Papers.arxiv_2210_06181

end
