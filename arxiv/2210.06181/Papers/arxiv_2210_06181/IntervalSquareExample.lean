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

public import Papers.arxiv_2210_06181.IntervalSquareIdeal

import Papers.arxiv_2210_06181.CosineSineDifference
import Papers.arxiv_2210_06181.CosineSubtraction
import Papers.arxiv_2210_06181.ScaledCosineAddition
import Papers.arxiv_2210_06181.ScaledSineSubtraction
import Papers.arxiv_2210_06181.SineAddition

/-!
# Interval Square Example: Continuous Solutions and `\eqref{App2}` Notes (`arXiv:2210.06181v1`)

Concrete continuous nonzero solutions on `IntervalSquare = (-1, 1) × (-1, 1)` with coordinate swap
`intervalSwap` for all five trigonometric addition laws (`\eqref{E3}`, `\eqref{E1}`, `\eqref{E2}`,
`\eqref{App1}`, `\eqref{App2}`), together with the structural parity analysis and counterexample
for the `\eqref{App2}` statement discrepancy in Section 9, Example 2 of `arXiv:2210.06181v1`.

## Main declarations

- `intervalSquare_isCosineSubInv_solution`, `intervalSquare_isSineAddInv_solution`,
  `intervalSquare_isCosineSineDiffInv_solution`, `intervalSquare_isScaledCosineAddInv_solution`,
  `intervalSquare_isScaledSineSubInv_case5_solution`,
  `intervalSquare_isScaledSineSubInv_case6_solution`.
- `intervalSquare_scaledSineSubInv_even_additive_not_case6`,
  `intervalSquare_scaledSineSubInv_continuous_case5_or_case6_odd`.

## Source correspondence

Corresponds to Section 9, Example 2 of `Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

Section 9, Example 2 claims continuous solutions of all five equations arise from even `χ` and
even nonzero `A(x, y) = a (log |x| + log |y|)`. For `\eqref{App2}`, Case (6) requires **odd**
nonzero `A(x, y) = a (log |x| - log |y|)`, Case (5) requires non-even `χ₁ ⊗ χ₂`, and even `A ≠ 0`
in Case (6) fails both `IsOddOnNonNull` and `\eqref{App2}`
(`intervalSquare_scaledSineSubInv_even_additive_not_case6`,
`intervalSquare_scaledSineSubInv_continuous_case5_or_case6_odd`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom
open scoped Topology

section ConcreteSolutionsAndNotes

private lemma absPow_mem_nonNull {r : ℂ} (hr : 0 < r.re) (x y : ↥unitOpenSub)
    (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) :
    (x, y) ∈ (charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)).nonNullSubsemigroup := by
  rw [mem_nonNull_iff_coords_ne_zero
    (nullIdeal_unitAbsPowChar_tensorProd (ne_of_apply_ne Complex.re hr.ne'))]; exact ⟨hx, hy⟩

private lemma intervalAbsPow_even_setup {r : ℂ} (hr : 0 < r.re) (a : ℂ) (ha : a ≠ 0) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    ∃ hχc : χ.comp intervalSwap.toMulHom = χ,
      (χ : IntervalSquare → ℂ) ≠ 0 ∧ IsAdditive A ∧ IsEvenOnNonNull χ intervalSwap hχc A ∧
      χ.IsPrimeLayerMultiplier (0 : ↥χ.primeLayer → ℂ) ∧
      IsEvenOnPrimeLayer χ intervalSwap hχc (0 : ↥χ.primeLayer → ℂ) ∧
      χ.IsNonPrimeAnnihilated (0 : ↥χ.primeLayer → ℂ) ∧ (A ≠ 0 ∨ (0 : ↥χ.primeLayer → ℂ) ≠ 0) ∧
      Continuous (χ : IntervalSquare → ℂ) ∧ Continuous (χ.idealLayerExt A 0) := by
  intro χ A
  have hχc := (comp_toMulHom_eq_iff_isEvenUnder intervalSwap χ).mpr
    ((isEvenUnder_iff intervalSwap _).mpr fun p ↦ by simp [χ, charTensorProd_apply, mul_comm])
  have hnull := nullIdeal_unitAbsPowChar_tensorProd (ne_of_apply_ne Complex.re hr.ne')
  have hA_even := (isEvenOnNonNull_intervalLogAdd_and_ne_zero_iff hnull hχc a a).mpr ⟨rfl, ha⟩
  exact ⟨hχc, charTensorProd_ne_zero (unitAbsPowChar_ne_zero r) (unitAbsPowChar_ne_zero r),
    ((continuous_isAdditive_on_nonNull_iff hnull).mpr ⟨a, a, rfl⟩).2, hA_even.1,
    (χ.isPrimeLayerMultiplier_iff 0).mpr fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩,
    (isEvenOnPrimeLayer_iff χ intervalSwap hχc 0).mpr fun _ ↦ rfl,
    (χ.isNonPrimeAnnihilated_iff 0).mpr fun _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Or.inl hA_even.2,
    continuous_charTensorProd (continuous_unitAbsPowChar hr) (continuous_unitAbsPowChar hr),
    continuous_idealLayerExt_absPow hr a a⟩

private lemma affine_idealLayerExt_ne_zero {χ : IntervalSquare →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) {p : IntervalSquare}
    (hp : p ∈ χ.nonNullSubsemigroup) (c₀ c₁ : ℂ) (hc₀ : c₀ ≠ 0) :
    (fun q : IntervalSquare ↦ c₀ * χ q + c₁ * χ.idealLayerExt A 0 q) ≠ 0 := fun h0 ↦ by
  have hp2 : p * p ∈ χ.nonNullSubsemigroup := by
    rw [MulHom.mem_nonNullSubsemigroup_iff, map_mul]; exact mul_ne_zero hp hp
  have h1 := congrFun h0 p; have h2 := congrFun h0 (p * p)
  rw [χ.idealLayerExt_of_mem_nonNull A 0 hp, Pi.zero_apply] at h1
  rw [χ.idealLayerExt_of_mem_nonNull A 0 hp2, Pi.zero_apply] at h2
  rw [show A ⟨p * p, hp2⟩ = 2 * A ⟨p, hp⟩ by
    rw [show (⟨p * p, hp2⟩ : ↥χ.nonNullSubsemigroup) = ⟨p, hp⟩ * ⟨p, hp⟩ from rfl,
      (isAdditive_iff A).mp hA]; ring] at h2
  exact hc₀ (by
    linear_combination 2 * ((mul_eq_zero.mp (by
        linear_combination h1 : χ p * (c₀ + c₁ * A ⟨p, hp⟩) = 0)).resolve_left hp) -
      ((mul_eq_zero.mp (by
        linear_combination h2 : χ (p * p) * (c₀ + 2 * c₁ * A ⟨p, hp⟩) = 0)).resolve_left hp2))

private lemma half_half_mem_nonNull {r : ℂ} (hr : 0 < r.re) :
    (unitHalf, unitHalf) ∈
      (charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)).nonNullSubsemigroup :=
  absPow_mem_nonNull hr unitHalf unitHalf (by rw [coe_unitHalf]; norm_num)
    (by rw [coe_unitHalf]; norm_num)

/-- Concrete continuous nonzero solution of `\eqref{E3}` on `IntervalSquare` via Case (5) of
`\label{TE3}`. -/
theorem intervalSquare_isCosineSubInv_solution {r a : ℂ} (hr : 0 < r.re) (ha : a ≠ 0) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    let f : IntervalSquare → ℂ := fun p ↦ -Complex.I * χ.idealLayerExt A 0 p
    let g : IntervalSquare → ℂ := fun p ↦ χ p + Complex.I * f p
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsCosineSubInv intervalSwap f g := by
  intro χ A f g
  obtain ⟨hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne, hχ_cont, hext_cont⟩ :=
    intervalAbsPow_even_setup hr a ha
  exact ⟨continuous_const.mul hext_cont,
    hχ_cont.add (continuous_const.mul (continuous_const.mul hext_cont)),
    fun h0 ↦ (χ.idealLayerExt_ne_zero_iff A 0).mpr hne (funext fun p ↦
      (mul_eq_zero.mp (congrFun h0 p)).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)),
    (show g = fun p ↦ 1 * χ p + 1 * χ.idealLayerExt A 0 p from funext fun p ↦ by
      dsimp only [g, f]; rw [one_mul, one_mul, ← mul_assoc, mul_neg, ← sq, Complex.I_sq]; ring) ▸
      affine_idealLayerExt_ne_zero hA (half_half_mem_nonNull hr) 1 1 one_ne_zero,
    (isCosineSubInv_iff_cases intervalSwap_involutive).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨χ, A, 0, hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne,
        Or.inl (fun _ ↦ rfl), fun _ ↦ rfl⟩)))))⟩

/-- Concrete continuous nonzero solution of `\eqref{E1}` on `IntervalSquare` via Case (5) of
`\label{P1}`. -/
theorem intervalSquare_isSineAddInv_solution {r a : ℂ} (hr : 0 < r.re) (ha : a ≠ 0) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    let f : IntervalSquare → ℂ := χ.idealLayerExt A 0
    let g : IntervalSquare → ℂ := χ
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsSineAddInv intervalSwap f g := by
  intro χ A f g
  obtain ⟨hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne, hχ_cont, hext_cont⟩ :=
    intervalAbsPow_even_setup hr a ha
  exact ⟨hext_cont, hχ_cont, (χ.idealLayerExt_ne_zero_iff A 0).mpr hne, hχ_ne,
    (isSineAddInv_iff_cases intervalSwap_involutive).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ, A, 0, hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne, rfl, rfl⟩))))⟩

/-- Concrete continuous nonzero solution of `\eqref{E2}` on `IntervalSquare` via Case (7) of
`\label{Thm}`. -/
theorem intervalSquare_isCosineSineDiffInv_solution {r a : ℂ} (hr : 0 < r.re) (ha : a ≠ 0) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    let f : IntervalSquare → ℂ := fun p ↦ χ.idealLayerExt A 0 p + χ p
    let g : IntervalSquare → ℂ := χ
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsCosineSineDiffInv intervalSwap f g := by
  intro χ A f g
  obtain ⟨hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne, hχ_cont, hext_cont⟩ :=
    intervalAbsPow_even_setup hr a ha
  exact ⟨hext_cont.add hχ_cont, hχ_cont,
    (show f = fun p ↦ 1 * χ p + 1 * χ.idealLayerExt A 0 p from funext fun p ↦ by
      dsimp only [f]; ring) ▸
      affine_idealLayerExt_ne_zero hA (half_half_mem_nonNull hr) 1 1 one_ne_zero, hχ_ne,
    (isCosineSineDiffInv_iff_cases intervalSwap_involutive).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨χ, hχc, A, 0, hχ_ne, hA, hAe, hρ, hρe, hII, hne, fun _ ↦ rfl, fun _ ↦ rfl⟩)))))))⟩

/-- Concrete continuous nonzero solution of `\eqref{App1}` (`α ≠ 0`) on `IntervalSquare` via
Case (6) of `\label{Appli1}`. -/
theorem intervalSquare_isScaledCosineAddInv_solution {α r a : ℂ} (hα : α ≠ 0) (hr : 0 < r.re)
    (ha : a ≠ 0) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    let f : IntervalSquare → ℂ := fun p ↦ -α * χ p
    let g : IntervalSquare → ℂ := fun p ↦ χ.idealLayerExt A 0 p + χ p
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsScaledCosineAddInv intervalSwap α f g := by
  intro χ A f g
  obtain ⟨hχc, hχ_ne, hA, hAe, hρ, hρe, hII, hne, hχ_cont, hext_cont⟩ :=
    intervalAbsPow_even_setup hr a ha
  exact ⟨continuous_const.mul hχ_cont, hext_cont.add hχ_cont,
    fun h0 ↦ hχ_ne (funext fun p ↦ (mul_eq_zero.mp (congrFun h0 p)).resolve_left
      (neg_ne_zero.mpr hα)),
    (show g = fun p ↦ 1 * χ p + 1 * χ.idealLayerExt A 0 p from funext fun p ↦ by
      dsimp only [g]; ring) ▸
      affine_idealLayerExt_ne_zero hA (half_half_mem_nonNull hr) 1 1 one_ne_zero,
    (isScaledCosineAddInv_iff_cases intervalSwap_involutive hα).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨χ, hχc, A, 0, hχ_ne, hA, hAe, hρ, hρe, hII, hne, fun _ ↦ rfl, fun _ ↦ rfl⟩))))))⟩

/-- Concrete continuous nonzero solution of `\eqref{App2}` (`α ≠ 0`) on `IntervalSquare` via
Case (5) of `\label{Appli2}` using the **non-even** character `χ = χ_r ⊗ χ₀` (`0 < r.re`). -/
theorem intervalSquare_isScaledSineSubInv_case5_solution {α r c₁ : ℂ} (hα : α ≠ 0)
    (hr : 0 < r.re) (hc₁ : c₁ ≠ 0) (c₂ : ℂ) :
    let χ := charTensorProd (unitAbsPowChar r) unitOneChar
    let f : IntervalSquare → ℂ := fun p ↦
      α * ((χ p + χ (intervalSwap p)) / 2) +
        α * (c₁ + c₂) * ((χ p - χ (intervalSwap p)) / 2)
    let g : IntervalSquare → ℂ := fun p ↦
      (χ p + χ (intervalSwap p)) / 2 + c₂ * ((χ p - χ (intervalSwap p)) / 2)
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsScaledSineSubInv intervalSwap α f g := by
  intro χ f g
  have hχ_cont := continuous_charTensorProd (continuous_unitAbsPowChar hr) continuous_unitOneChar
  have hχ_comp_ne : χ.comp intervalSwap.toMulHom ≠ χ := fun heq ↦ by
    have h0 := (MulHom.ext_iff.mp heq) (unitZero, unitHalf)
    simp only [χ, MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom, intervalSwap_apply,
      charTensorProd_apply, unitOneChar_apply, mul_one,
      unitAbsPowChar_apply_zero (ne_of_apply_ne Complex.re hr.ne') unitZero rfl] at h0
    have h0' : unitAbsPowChar r unitHalf = 0 := by simpa using h0
    rw [unitAbsPowChar_eq_zero_iff (ne_of_apply_ne Complex.re hr.ne')] at h0'
    rw [coe_unitHalf] at h0'; norm_num at h0'
  have hswap_cont := hχ_cont.comp continuous_intervalSwap
  let p₀ : IntervalSquare := (unitHalf, unitHalf)
  have hχp₀ : χ p₀ ≠ 0 := by
    rw [charTensorProd_apply, unitAbsPowChar_apply, unitOneChar_apply, mul_one,
      Complex.cpow_ne_zero_iff]
    exact Or.inl (by
      rw [Complex.ofReal_ne_zero, abs_ne_zero]; dsimp only [p₀]; rw [coe_unitHalf]; norm_num)
  exact ⟨(continuous_const.mul ((hχ_cont.add hswap_cont).div_const 2)).add
      (continuous_const.mul ((hχ_cont.sub hswap_cont).div_const 2)),
    ((hχ_cont.add hswap_cont).div_const 2).add
      (continuous_const.mul ((hχ_cont.sub hswap_cont).div_const 2)),
    fun h0 ↦ by
      have h := congrFun h0 p₀; dsimp only [f] at h
      rw [show intervalSwap p₀ = p₀ from rfl, sub_self, zero_div, mul_zero, add_zero,
        add_self_div_two, Pi.zero_apply] at h; exact hχp₀ ((mul_eq_zero.mp h).resolve_left hα),
    fun h0 ↦ by
      have h := congrFun h0 p₀; dsimp only [g] at h
      rw [show intervalSwap p₀ = p₀ from rfl, sub_self, zero_div, mul_zero, add_zero,
        add_self_div_two, Pi.zero_apply] at h; exact hχp₀ h,
    (isScaledSineSubInv_iff_cases intervalSwap_involutive hα).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨χ, c₁, c₂, hχ_comp_ne, hc₁, fun _ ↦ rfl, fun _ ↦ rfl⟩)))))⟩

/-- Concrete continuous nonzero solution of `\eqref{App2}` (`α ≠ 0`) on `IntervalSquare` via
Case (6) of `\label{Appli2}` using `χ = χ_r ⊗ χ_r` (`0 < r.re`) and the **odd** nonzero
additive function `A(x, y) = a (log |x| - log |y|)` (`a ≠ 0`). -/
theorem intervalSquare_isScaledSineSubInv_case6_solution {α r a : ℂ} (hα : α ≠ 0)
    (hr : 0 < r.re) (ha : a ≠ 0) (c : ℂ) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a (-a)
    let f : IntervalSquare → ℂ := fun p ↦ α * χ p + α * (1 + c) * χ.idealLayerExt A 0 p
    let g : IntervalSquare → ℂ := fun p ↦ χ p + c * χ.idealLayerExt A 0 p
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧ IsScaledSineSubInv intervalSwap α f g := by
  intro χ A f g
  have hχc := (comp_toMulHom_eq_iff_isEvenUnder intervalSwap χ).mpr
    ((isEvenUnder_iff intervalSwap _).mpr fun p ↦ by simp [χ, charTensorProd_apply, mul_comm])
  have hnull := nullIdeal_unitAbsPowChar_tensorProd (ne_of_apply_ne Complex.re hr.ne')
  have hA := ((continuous_isAdditive_on_nonNull_iff hnull).mpr ⟨a, -a, rfl⟩).2
  have hA_odd := (isOddOnNonNull_intervalLogAdd_and_ne_zero_iff hnull hχc a (-a)).mpr ⟨rfl, ha⟩
  have hχ_cont :=
    continuous_charTensorProd (continuous_unitAbsPowChar hr) (continuous_unitAbsPowChar hr)
  have hext_cont := continuous_idealLayerExt_absPow hr a (-a)
  exact ⟨(continuous_const.mul hχ_cont).add (continuous_const.mul hext_cont),
    hχ_cont.add (continuous_const.mul hext_cont),
    affine_idealLayerExt_ne_zero hA (half_half_mem_nonNull hr) α (α * (1 + c)) hα,
    (show g = fun q ↦ 1 * χ q + c * χ.idealLayerExt A 0 q from
      funext fun q ↦ by dsimp only [g]; rw [one_mul]) ▸
      affine_idealLayerExt_ne_zero hA (half_half_mem_nonNull hr) 1 c one_ne_zero,
    (isScaledSineSubInv_iff_cases intervalSwap_involutive hα).mpr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨χ, A, 0, c, hχc,
        charTensorProd_ne_zero (unitAbsPowChar_ne_zero r) (unitAbsPowChar_ne_zero r), hA,
        hA_odd.1, (χ.isPrimeLayerMultiplier_iff 0).mpr fun _ _ _ ↦ ⟨by simp, by simp, by simp⟩,
        (isOddOnPrimeLayer_iff χ intervalSwap hχc 0).mpr fun _ ↦ neg_zero.symm,
        (χ.isNonPrimeAnnihilated_iff 0).mpr fun _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Or.inl hA_odd.2, fun _ ↦ rfl, fun _ ↦ rfl⟩)))))⟩

/-- **Section 9 sharpness note for `\eqref{App2}` (counterexample)**: plugging `χ = χ_r ⊗ χ_r`
(`0 < r.re`) and the nonzero **even** additive map `A(x, y) = a (log |x| + log |y|)` (`a ≠ 0`)
into Case (6) yields continuous nonzero `f, g` that neither satisfy `IsOddOnNonNull`, nor solve
`IsScaledSineSubInv intervalSwap α f g`. -/
theorem intervalSquare_scaledSineSubInv_even_additive_not_case6 {α r a : ℂ} (hα : α ≠ 0)
    (hr : 0 < r.re) (ha : a ≠ 0) (c : ℂ) :
    let χ := charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)
    let A : ↥χ.nonNullSubsemigroup → ℂ := intervalLogAdd a a
    let f : IntervalSquare → ℂ := fun p ↦ α * χ p + α * (1 + c) * χ.idealLayerExt A 0 p
    let g : IntervalSquare → ℂ := fun p ↦ χ p + c * χ.idealLayerExt A 0 p
    Continuous f ∧ Continuous g ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (∀ hχc : χ.comp intervalSwap.toMulHom = χ, ¬ IsOddOnNonNull χ intervalSwap hχc A) ∧
      ¬ IsScaledSineSubInv intervalSwap α f g := by
  intro χ A f g
  obtain ⟨hχc, _, hA, hAe, _, _, _, _, hχ_cont, hext_cont⟩ := intervalAbsPow_even_setup hr a ha
  let p₀ : IntervalSquare := (unitHalf, unitHalf); have hp₀_mem := half_half_mem_nonNull hr
  have hAp₀_ne : A ⟨p₀, hp₀_mem⟩ ≠ 0 := by
    simp only [A, intervalLogAdd_apply, p₀, coe_unitHalf]; intro h0
    exact ha (mul_left_cancel₀ two_ne_zero (by
      rw [mul_zero]; exact (mul_eq_zero.mp (by linear_combination h0 :
        (2 * a) * (Real.log |(1 / 2 : ℝ)| : ℂ) = 0)).resolve_right log_half_ne_zero))
  refine ⟨(continuous_const.mul hχ_cont).add (continuous_const.mul hext_cont),
    hχ_cont.add (continuous_const.mul hext_cont),
    affine_idealLayerExt_ne_zero hA hp₀_mem α (α * (1 + c)) hα,
    (show g = fun q ↦ 1 * χ q + c * χ.idealLayerExt A 0 q from
      funext fun q ↦ by dsimp only [g]; rw [one_mul]) ▸
      affine_idealLayerExt_ne_zero hA hp₀_mem 1 c one_ne_zero, fun hχc' hodd ↦ by
    have he := (isEvenOnNonNull_iff χ intervalSwap hχc A).mp hAe ⟨p₀, hp₀_mem⟩
    have ho := (isOddOnNonNull_iff χ intervalSwap hχc' A).mp hodd ⟨p₀, hp₀_mem⟩
    rw [show χ.nonNullEquiv intervalSwap hχc' ⟨p₀, hp₀_mem⟩ =
      χ.nonNullEquiv intervalSwap hχc ⟨p₀, hp₀_mem⟩ from Subtype.ext rfl, he] at ho
    exact hAp₀_ne ((mul_eq_zero.mp (by linear_combination ho :
      (2 : ℂ) * A ⟨p₀, hp₀_mem⟩ = 0)).resolve_left two_ne_zero), fun hsol ↦ by
    have hp₀_sq_mem : p₀ * p₀ ∈ χ.nonNullSubsemigroup := by
      rw [MulHom.mem_nonNullSubsemigroup_iff, map_mul]; exact mul_ne_zero hp₀_mem hp₀_mem
    have hpp := hsol p₀ p₀
    rw [show intervalSwap p₀ = p₀ from rfl] at hpp; dsimp only [f, g] at hpp
    rw [χ.idealLayerExt_of_mem_nonNull A 0 hp₀_sq_mem,
      χ.idealLayerExt_of_mem_nonNull A 0 hp₀_mem, map_mul, show A ⟨p₀ * p₀, hp₀_sq_mem⟩ =
        2 * A ⟨p₀, hp₀_mem⟩ by
      rw [show (⟨p₀ * p₀, hp₀_sq_mem⟩ : ↥χ.nonNullSubsemigroup) =
        ⟨p₀, hp₀_mem⟩ * ⟨p₀, hp₀_mem⟩ from rfl, (isAdditive_iff A).mp hA]; ring] at hpp
    exact hAp₀_ne ((mul_eq_zero.mp (by
      linear_combination hpp : (2 * α * (χ p₀ * χ p₀)) * A ⟨p₀, hp₀_mem⟩ = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hα) (mul_ne_zero hp₀_mem hp₀_mem)))⟩

private lemma case6_odd_of_null_union {χ : IntervalSquare →ₙ* ℂ}
    (hχc : χ.comp intervalSwap.toMulHom = χ)
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ}
    (hnull : χ.nullIdeal = intervalNullLeft ∪ intervalNullRight)
    (hA_cont : Continuous A) (hA : IsAdditive A) (hA_odd : IsOddOnNonNull χ intervalSwap hχc A)
    (hA_ne : A ≠ 0) (hρ : ρ = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ χ.idealLayerExt A ρ = χ.idealLayerExt (intervalLogAdd a (-a)) 0 := by
  obtain ⟨a, b, hA_eq⟩ := (continuous_isAdditive_on_nonNull_iff hnull).mp ⟨hA_cont, hA⟩; subst hA_eq
  obtain ⟨rfl, ha0⟩ := (isOddOnNonNull_intervalLogAdd_and_ne_zero_iff hnull hχc a b).mp
    ⟨hA_odd, hA_ne⟩
  exact ⟨a, ha0, by rw [hρ]⟩

/-- **Section 9 statement discrepancy for `\eqref{App2}`**: every continuous nonzero solution
`(f, g)` of `IsScaledSineSubInv intervalSwap α f g` (`α ≠ 0`, `f ≠ α • g`) on `IntervalSquare`
lies in Case (5) (with `χ₁ ≠ χ₂`) or Case (6) (with `χ = χ_r ⊗ χ_r` or `χ_r' ⊗ χ_r'`,
`0 < r.re`, `ρ = 0`, and **odd** `A = intervalLogAdd a (-a)`, `a ≠ 0`). -/
theorem intervalSquare_scaledSineSubInv_continuous_case5_or_case6_odd {α : ℂ} (hα : α ≠ 0)
    {f g : IntervalSquare → ℂ} (hsol : IsScaledSineSubInv intervalSwap α f g)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hfg : f ≠ α • g) :
    (∃ (χ₁ χ₂ : ↥unitOpenSub →ₙ* ℂ) (c₁ c₂ : ℂ),
      Continuous (χ₁ : ↥unitOpenSub → ℂ) ∧ Continuous (χ₂ : ↥unitOpenSub → ℂ) ∧
      (χ₁ : ↥unitOpenSub → ℂ) ≠ 0 ∧ (χ₂ : ↥unitOpenSub → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c₁ ≠ 0 ∧
      (∀ x, f x = α * ((charTensorProd χ₁ χ₂ x + charTensorProd χ₁ χ₂ (intervalSwap x)) / 2) +
        α * (c₁ + c₂) * ((charTensorProd χ₁ χ₂ x - charTensorProd χ₁ χ₂ (intervalSwap x)) / 2)) ∧
      (∀ x, g x = (charTensorProd χ₁ χ₂ x + charTensorProd χ₁ χ₂ (intervalSwap x)) / 2 +
        c₂ * ((charTensorProd χ₁ χ₂ x - charTensorProd χ₁ χ₂ (intervalSwap x)) / 2))) ∨
    (∃ (χ : IntervalSquare →ₙ* ℂ) (a c : ℂ),
      ((∃ r : ℂ, 0 < r.re ∧ χ = charTensorProd (unitAbsPowChar r) (unitAbsPowChar r)) ∨
        (∃ r : ℂ, 0 < r.re ∧ χ = charTensorProd (unitSgnAbsPowChar r) (unitSgnAbsPowChar r))) ∧
      a ≠ 0 ∧
      (∀ x, f x = α * χ x + α * (1 + c) * χ.idealLayerExt (intervalLogAdd a (-a)) 0 x) ∧
      (∀ x, g x = χ x + c * χ.idealLayerExt (intervalLogAdd a (-a)) 0 x)) := by
  rcases hsol.continuous_cases intervalSwap_involutive hα hf hg with
      h1 | ⟨-, hsqg, -⟩ | ⟨-, hsqf, -⟩ | ⟨-, hsqf, -⟩ |
      ⟨χ, c₁, c₂, hcomp, hc₁, hfeq, hgeq, hχc, -⟩ |
      ⟨χ, A, ρ, c, hχc, hχ0, hA, hA_odd, -, -, -, hneAρ, hfeq, hgeq, hχ_cont, -, hA_cont, -⟩
  · exact absurd (funext fun x ↦ by simpa [Pi.smul_apply, smul_eq_mul] using h1 x) hfg
  · exact absurd (funext fun z ↦ hsqg z (by rw [sqSet_univ_intervalSquare]; trivial)) hg0
  · exact absurd (funext fun z ↦ hsqf z (by rw [sqSet_univ_intervalSquare]; trivial)) hf0
  · exact absurd (funext fun z ↦ hsqf z (by rw [sqSet_univ_intervalSquare]; trivial)) hf0
  · obtain ⟨χ₁, χ₂, hχ₁c, hχ₂c, hne₁, hne₂, rfl⟩ :=
      continuous_mulHom_intervalSquare_eq_tensorProd hχc fun h0 ↦ hcomp (MulHom.ext fun x ↦ by
        simp [congrFun h0])
    exact Or.inl ⟨χ₁, χ₂, c₁, c₂, hχ₁c, hχ₂c, hne₁, hne₂, fun heq ↦ by
      subst heq; apply hcomp; ext p; simp [charTensorProd_apply, mul_comm], hc₁, hfeq, hgeq⟩
  · have hpe := primeLayer_eq_empty_of_continuous_mulHom_intervalSquare hχ_cont hχ0
    have hρ0 : ρ = 0 := funext fun p ↦ False.elim (hpe.subset p.2)
    have hA_ne : A ≠ 0 := hneAρ.elim id (fun h ↦ absurd hρ0 h)
    rcases (continuous_even_mulHom_intervalSquare_iff hχ0).mp
        ⟨hχ_cont, (comp_toMulHom_eq_iff_isEvenUnder intervalSwap χ).mp hχc⟩ with
        rfl | ⟨r, hr, hχ_eq⟩ | ⟨r, hr, hχ_eq⟩
    · exact absurd (isAdditive_eq_zero_of_nullIdeal_empty nullIdeal_unitOneChar_tensorProd hA) hA_ne
    · obtain ⟨a, ha0, hext⟩ := case6_odd_of_null_union hχc
        (hχ_eq ▸ nullIdeal_unitAbsPowChar_tensorProd (ne_of_apply_ne Complex.re hr.ne'))
        hA_cont hA hA_odd hA_ne hρ0
      exact Or.inr ⟨χ, a, c, Or.inl ⟨r, hr, hχ_eq⟩, ha0,
        fun x ↦ by rw [hfeq x, hext], fun x ↦ by rw [hgeq x, hext]⟩
    · obtain ⟨a, ha0, hext⟩ := case6_odd_of_null_union hχc
        (hχ_eq ▸ nullIdeal_unitSgnAbsPowChar_tensorProd (ne_of_apply_ne Complex.re hr.ne'))
        hA_cont hA hA_odd hA_ne hρ0
      exact Or.inr ⟨χ, a, c, Or.inr ⟨r, hr, hχ_eq⟩, ha0,
        fun x ↦ by rw [hfeq x, hext], fun x ↦ by rw [hgeq x, hext]⟩

end ConcreteSolutionsAndNotes

end Papers.arxiv_2210_06181

end
