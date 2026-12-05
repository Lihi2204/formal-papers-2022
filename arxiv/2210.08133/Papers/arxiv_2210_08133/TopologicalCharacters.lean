module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "A generalization of the cosine addition law on semigroups", arXiv:2210.08133 (v1),
   https://arxiv.org/abs/2210.08133. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2210_08133.Defs
public import TauCeti.Topology.Algebra.Group.Heisenberg

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Additive and Multiplicative Characters on `(ℝ, +)` and the Heisenberg Group

This module formalizes the involutive automorphisms, parity eliminations, and continuous additive
and non-zero multiplicative character classifications on `(ℝ, +)` and on the real Heisenberg group
`TauCeti.HeisenbergGroup ℝ` used in Section 4 of Youssef Aserrar and Elhoucien Elqorachi, *A
generalization of the cosine addition law on semigroups* (`arXiv:2210.08133v1`).

## Main declarations

- **Additive `(ℝ, +)` involution and characters**:
  - `Papers.arxiv_2210_08133.realNegInvolution`,
    `Papers.arxiv_2210_08133.realNegInvolution_def`,
    `Papers.arxiv_2210_08133.realNegInvolution_ofAdd`,
    `Papers.arxiv_2210_08133.realNegInvolution_toAdd`,
    `Papers.arxiv_2210_08133.realNegInvolution_symm`,
    `Papers.arxiv_2210_08133.realNegInvolution_involutive`,
    `Papers.arxiv_2210_08133.continuous_realNegInvolution`.
  - `Papers.arxiv_2210_08133.real_eq_one_of_mul_add_of_even`,
    `Papers.arxiv_2210_08133.real_eq_zero_of_add_of_even`.
  - `Papers.arxiv_2210_08133.real_continuous_additive_iff`,
    `Papers.arxiv_2210_08133.real_mul_const_even_iff`.
  - `Papers.arxiv_2210_08133.real_continuous_multiplicative_iff`,
    `Papers.arxiv_2210_08133.real_exp_mul_even_iff`.
  - `Papers.arxiv_2210_08133.multiplicativeReal_eq_one_of_isMultiplicative_of_isInvEven`,
    `Papers.arxiv_2210_08133.multiplicativeReal_eq_zero_of_isAdditive_of_isInvEven`,
    `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isAdditive_iff`,
    `Papers.arxiv_2210_08133.multiplicativeReal_mul_isInvEven_iff`,
    `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isMultiplicative_iff`,
    `Papers.arxiv_2210_08133.multiplicativeReal_exp_isInvEven_iff`.
- **Real Heisenberg group `TauCeti.HeisenbergGroup ℝ` involution, decomposition, and characters**:
  - `Papers.arxiv_2210_08133.heisenbergInvolution`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_def`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_apply`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_x`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_y`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_z`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_symm`,
    `Papers.arxiv_2210_08133.heisenbergInvolution_involutive`,
    `Papers.arxiv_2210_08133.continuous_heisenbergInvolution`,
    `Papers.arxiv_2210_08133.toMatrix_heisenbergInvolution`.
  - `Papers.arxiv_2210_08133.heisenberg_eq_mul_axes`,
    `Papers.arxiv_2210_08133.heisenberg_zAxis_eq_commutator`,
    `Papers.arxiv_2210_08133.heisenberg_isAdditive_zAxis`,
    `Papers.arxiv_2210_08133.heisenberg_isAdditive_decomp`,
    `Papers.arxiv_2210_08133.heisenberg_isMultiplicative_zAxis`,
    `Papers.arxiv_2210_08133.heisenberg_isMultiplicative_decomp`.
  - `Papers.arxiv_2210_08133.heisenberg_eq_one_of_isMultiplicative_of_isInvEven`,
    `Papers.arxiv_2210_08133.heisenberg_eq_zero_of_isAdditive_of_isInvEven`,
    `Papers.arxiv_2210_08133.heisenberg_isInvEven_iff_eq_zero_of_isAdditive`.
  - `Papers.arxiv_2210_08133.heisenberg_continuous_isAdditive_iff`,
    `Papers.arxiv_2210_08133.heisenberg_linear_even_iff`,
    `Papers.arxiv_2210_08133.heisenberg_continuous_isMultiplicative_iff`,
    `Papers.arxiv_2210_08133.heisenberg_exp_even_iff`,
    `Papers.arxiv_2210_08133.heisenberg_exp_isInvEven_iff`.

## Source correspondence

- **Section 4, Example 4.1** (lines 514–522):
  `Papers.arxiv_2210_08133.realNegInvolution`,
  `Papers.arxiv_2210_08133.realNegInvolution_involutive`,
  `Papers.arxiv_2210_08133.continuous_realNegInvolution`,
  `Papers.arxiv_2210_08133.real_eq_one_of_mul_add_of_even`,
  `Papers.arxiv_2210_08133.real_eq_zero_of_add_of_even`,
  `Papers.arxiv_2210_08133.real_continuous_additive_iff`,
  `Papers.arxiv_2210_08133.real_mul_const_even_iff`,
  `Papers.arxiv_2210_08133.real_continuous_multiplicative_iff`,
  `Papers.arxiv_2210_08133.real_exp_mul_even_iff`,
  `Papers.arxiv_2210_08133.multiplicativeReal_eq_one_of_isMultiplicative_of_isInvEven`,
  `Papers.arxiv_2210_08133.multiplicativeReal_eq_zero_of_isAdditive_of_isInvEven`,
  `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isAdditive_iff`,
  `Papers.arxiv_2210_08133.multiplicativeReal_mul_isInvEven_iff`,
  `Papers.arxiv_2210_08133.multiplicativeReal_continuous_isMultiplicative_iff`,
  `Papers.arxiv_2210_08133.multiplicativeReal_exp_isInvEven_iff`.
- **Section 4, Example 4.2** (lines 530–552):
  `Papers.arxiv_2210_08133.heisenbergInvolution`,
  `Papers.arxiv_2210_08133.heisenbergInvolution_involutive`,
  `Papers.arxiv_2210_08133.continuous_heisenbergInvolution`,
  `Papers.arxiv_2210_08133.toMatrix_heisenbergInvolution`,
  `Papers.arxiv_2210_08133.heisenberg_eq_mul_axes`,
  `Papers.arxiv_2210_08133.heisenberg_zAxis_eq_commutator`,
  `Papers.arxiv_2210_08133.heisenberg_isAdditive_zAxis`,
  `Papers.arxiv_2210_08133.heisenberg_isAdditive_decomp`,
  `Papers.arxiv_2210_08133.heisenberg_isMultiplicative_zAxis`,
  `Papers.arxiv_2210_08133.heisenberg_isMultiplicative_decomp`,
  `Papers.arxiv_2210_08133.heisenberg_eq_one_of_isMultiplicative_of_isInvEven`,
  `Papers.arxiv_2210_08133.heisenberg_eq_zero_of_isAdditive_of_isInvEven`,
  `Papers.arxiv_2210_08133.heisenberg_isInvEven_iff_eq_zero_of_isAdditive`,
  `Papers.arxiv_2210_08133.heisenberg_continuous_isAdditive_iff`,
  `Papers.arxiv_2210_08133.heisenberg_linear_even_iff`,
  `Papers.arxiv_2210_08133.heisenberg_continuous_isMultiplicative_iff`,
  `Papers.arxiv_2210_08133.heisenberg_exp_even_iff`,
  `Papers.arxiv_2210_08133.heisenberg_exp_isInvEven_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08133

open Semigroup
open scoped commutatorElement

section RealCharacters

/-- The negation involution `x ↦ -x` on `(ℝ, +)`, viewed as an involutive multiplicative
automorphism of `Multiplicative ℝ`. -/
def realNegInvolution : Multiplicative ℝ ≃* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (-x.toAdd)
  invFun x := Multiplicative.ofAdd (-x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    rw [← ofAdd_add, toAdd_mul, neg_add_rev, add_comm]

theorem realNegInvolution_def (x : Multiplicative ℝ) :
    realNegInvolution x = Multiplicative.ofAdd (-x.toAdd) := by rfl

@[simp, grind =] theorem realNegInvolution_ofAdd (x : ℝ) :
    realNegInvolution (Multiplicative.ofAdd x) = Multiplicative.ofAdd (-x) := by rfl

@[simp, grind =] theorem realNegInvolution_toAdd (x : Multiplicative ℝ) :
    (realNegInvolution x).toAdd = -x.toAdd := by rfl

@[simp, grind =] theorem realNegInvolution_symm :
    realNegInvolution.symm = realNegInvolution := by rfl

/-- The multiplicative automorphism `realNegInvolution` on `Multiplicative ℝ` is involutive. -/
theorem realNegInvolution_involutive : Function.Involutive realNegInvolution := fun x ↦ by
  simp [realNegInvolution_def]

/-- The multiplicative automorphism `realNegInvolution` on `Multiplicative ℝ` is continuous. -/
theorem continuous_realNegInvolution : Continuous realNegInvolution := by
  change Continuous (fun x : Multiplicative ℝ ↦ Multiplicative.ofAdd (-x.toAdd))
  exact continuous_ofAdd.comp ((continuous_neg (G := ℝ)).comp continuous_toAdd)

private lemma apply_zero_eq_one_of_mul_add {χ : ℝ → ℂ}
    (hmul : ∀ x y : ℝ, χ (x + y) = χ x * χ y) (hne : χ ≠ 0) : χ 0 = 1 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have h := hmul x₀ 0
  rw [add_zero] at h
  have hfac : χ x₀ * (χ 0 - 1) = 0 := by
    calc
      χ x₀ * (χ 0 - 1) = χ x₀ * χ 0 - χ x₀ := by ring
      _ = χ x₀ - χ x₀ := by rw [← h]
      _ = 0 := sub_self (χ x₀)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hx₀)

/-- Every non-zero function `χ : ℝ → ℂ` satisfying `χ (x + y) = χ x * χ y` for all `x, y : ℝ` and
`χ (-x) = χ x` for all `x : ℝ` is identically equal to `1`. -/
theorem real_eq_one_of_mul_add_of_even {χ : ℝ → ℂ}
    (hmul : ∀ x y : ℝ, χ (x + y) = χ x * χ y) (hne : χ ≠ 0)
    (heven : ∀ x : ℝ, χ (-x) = χ x) (x : ℝ) : χ x = 1 := by
  have h0 : χ 0 = 1 := apply_zero_eq_one_of_mul_add hmul hne
  calc
    χ x = χ (x / 2 + x / 2) := by rw [add_halves]
    _ = χ (x / 2) * χ (x / 2) := hmul (x / 2) (x / 2)
    _ = χ (x / 2) * χ (-(x / 2)) := by rw [heven (x / 2)]
    _ = χ (x / 2 + -(x / 2)) := (hmul (x / 2) (-(x / 2))).symm
    _ = χ 0 := by rw [add_neg_cancel]
    _ = 1 := h0

/-- Every function `a : ℝ → ℂ` satisfying `a (x + y) = a x + a y` for all `x, y : ℝ` and
`a (-x) = a x` for all `x : ℝ` vanishes identically. -/
theorem real_eq_zero_of_add_of_even {a : ℝ → ℂ}
    (hadd : ∀ x y : ℝ, a (x + y) = a x + a y)
    (heven : ∀ x : ℝ, a (-x) = a x) (x : ℝ) : a x = 0 := by
  have h0 : a 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    calc
      a 0 = (a 0 + a 0) - a 0 := by ring
      _ = a 0 - a 0 := by rw [← h]
      _ = 0 := sub_self (a 0)
  have h2 : (2 : ℂ) * a x = 0 := by
    calc
      (2 : ℂ) * a x = a x + a x := two_mul (a x)
      _ = a x + a (-x) := by rw [heven x]
      _ = a (x + -x) := (hadd x (-x)).symm
      _ = a 0 := by rw [add_neg_cancel]
      _ = 0 := h0
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A function `a : ℝ → ℂ` satisfies `a (x + y) = a x + a y` for all `x, y : ℝ` and is continuous
if and only if there exists `δ : ℂ` such that `a x = δ * x` for all `x : ℝ`. -/
theorem real_continuous_additive_iff {a : ℝ → ℂ} :
    ((∀ x y : ℝ, a (x + y) = a x + a y) ∧ Continuous a) ↔
      ∃ δ : ℂ, ∀ x : ℝ, a x = δ * x := by
  constructor
  · rintro ⟨hadd, hcont⟩
    have h0 : a 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      calc
        a 0 = (a 0 + a 0) - a 0 := by ring
        _ = a 0 - a 0 := by rw [← h]
        _ = 0 := sub_self (a 0)
    let φ : ℝ →+ ℂ :=
      { toFun := a
        map_zero' := h0
        map_add' := hadd }
    have hint : ∀ z : ℤ, a (z : ℝ) = a 1 * (z : ℂ) := fun z ↦ by
      have h : a (z • (1 : ℝ)) = z • a 1 := map_zsmul φ z (1 : ℝ)
      simp only [zsmul_eq_mul, mul_one] at h
      rw [h, mul_comm]
    have hrat : ∀ q : ℚ, a (q : ℝ) = a 1 * ((q : ℝ) : ℂ) := fun q ↦ by
      have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      have hmul_den : (q.den : ℂ) * a (q : ℝ) = a ((q.num : ℤ) : ℝ) := by
        have hnsmul : a (q.den • (q : ℝ)) = q.den • a (q : ℝ) := map_nsmul φ q.den (q : ℝ)
        simp only [nsmul_eq_mul] at hnsmul
        rw [← hnsmul]
        congr 1
        rw [mul_comm]
        exact_mod_cast Rat.mul_den_eq_num q
      rw [hint q.num] at hmul_den
      have hq_cast : ((q : ℝ) : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
        rw [Complex.ofReal_ratCast, Rat.cast_def]
      rw [hq_cast]
      calc
        a (q : ℝ) = (q.den : ℂ)⁻¹ * ((q.den : ℂ) * a (q : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
        _ = (q.den : ℂ)⁻¹ * (a 1 * (q.num : ℂ)) := by rw [hmul_den]
        _ = a 1 * ((q.num : ℂ) / (q.den : ℂ)) := by rw [div_eq_mul_inv]; ring
    have heq : a = fun x : ℝ ↦ a 1 * (x : ℂ) :=
      Rat.denseRange_cast.equalizer hcont (continuous_const.mul Complex.continuous_ofReal)
        (funext hrat)
    exact ⟨a 1, fun x ↦ congrFun heq x⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨fun x y ↦ ?_, ?_⟩
    · rw [hδ (x + y), hδ x, hδ y]
      push_cast
      ring
    · have heq : a = fun x : ℝ ↦ δ * (x : ℂ) := funext hδ
      rw [heq]
      exact continuous_const.mul Complex.continuous_ofReal

/-- A linear map `x ↦ δ * x` from `ℝ` to `ℂ` is even if and only if `δ = 0`. -/
theorem real_mul_const_even_iff (δ : ℂ) :
    (∀ x : ℝ, δ * ((-x : ℝ) : ℂ) = δ * x) ↔ δ = 0 := by
  constructor
  · intro h
    have h1 := h 1
    push_cast at h1
    have h2 : (2 : ℂ) * δ = 0 := by
      calc
        (2 : ℂ) * δ = δ * 1 - δ * (-1) := by ring
        _ = δ * 1 - δ * 1 := by rw [h1]
        _ = 0 := sub_self _
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · rintro rfl _
    simp

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (Complex.exp (c * s) * c) s := by
  have hc : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z)) (Complex.exp (c * s) * c) (s : ℂ) := by
    simpa only [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_exp (c * (s : ℂ))).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_mul c)
  exact hc.comp_ofReal

/-- A function `χ : ℝ → ℂ` satisfies `χ (x + y) = χ x * χ y` for all `x, y : ℝ`, is non-zero, and
is continuous if and only if there exists `lam : ℂ` such that
`χ x = Complex.exp (Complex.I * lam * x)` for all `x : ℝ`. -/
theorem real_continuous_multiplicative_iff {χ : ℝ → ℂ} :
    ((∀ x y : ℝ, χ (x + y) = χ x * χ y) ∧ χ ≠ 0 ∧ Continuous χ) ↔
      ∃ lam : ℂ, ∀ x : ℝ, χ x = Complex.exp (Complex.I * lam * x) := by
  constructor
  · rintro ⟨hmul, hne, hcont⟩
    have h0 : χ 0 = 1 := apply_zero_eq_one_of_mul_add hmul hne
    have hEC : Complex.IsExponentialCauchy χ := (Complex.isExponentialCauchy_iff χ).2 hmul
    obtain ⟨c, hc⟩ := hEC.exists_eq_exp_of_continuous hcont h0
    refine ⟨-Complex.I * c, fun x ↦ ?_⟩
    have hIc : Complex.I * (-Complex.I * c) * (x : ℂ) = c * (x : ℂ) := by
      calc
        Complex.I * (-Complex.I * c) * (x : ℂ) = -(Complex.I * Complex.I) * c * (x : ℂ) := by ring
        _ = c * (x : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hIc, hc x]
  · rintro ⟨lam, hlam⟩
    refine ⟨fun x y ↦ ?_, ?_, ?_⟩
    · rw [hlam (x + y), hlam x, hlam y, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · intro hzero
      have h0 := congrFun hzero 0
      rw [hlam 0] at h0
      simp at h0
    · have heq : χ = fun x : ℝ ↦ Complex.exp (Complex.I * lam * x) := funext hlam
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- An exponential character `x ↦ Complex.exp (Complex.I * lam * x)` on `ℝ` is even if and only if
`lam = 0`. -/
theorem real_exp_mul_even_iff (lam : ℂ) :
    (∀ x : ℝ, Complex.exp (Complex.I * lam * (-x : ℝ)) =
      Complex.exp (Complex.I * lam * x)) ↔ lam = 0 := by
  constructor
  · intro heven
    let χ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * lam * x)
    have hmul : ∀ x y : ℝ, χ (x + y) = χ x * χ y := fun x y ↦ by
      simp only [χ, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hne : χ ≠ 0 := by
      intro hzero
      have h0 := congrFun hzero 0
      simp [χ] at h0
    have h_one : ∀ x : ℝ, χ x = 1 :=
      real_eq_one_of_mul_add_of_even hmul hne heven
    have hd1 : HasDerivAt χ (Complex.I * lam) 0 := by
      simpa [χ] using hasDerivAt_cexp_const_mul (Complex.I * lam) 0
    have hd2 : HasDerivAt χ 0 0 := by
      have heq : χ = fun _ : ℝ ↦ (1 : ℂ) := funext h_one
      rw [heq]
      exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
    have hIlam : Complex.I * lam = 0 := hd1.unique hd2
    exact (mul_eq_zero.1 hIlam).resolve_left Complex.I_ne_zero
  · rintro rfl _
    simp

/-- Every non-zero multiplicative function on `Multiplicative ℝ` that is `realNegInvolution`-even
is identically equal to `1`. -/
theorem multiplicativeReal_eq_one_of_isMultiplicative_of_isInvEven
    {χ : Multiplicative ℝ → ℂ} (hχ : IsMultiplicative χ) (hne : χ ≠ 0)
    (heven : IsInvEven realNegInvolution χ) :
    χ = fun _ ↦ 1 := by
  let ψ : ℝ → ℂ := fun x ↦ χ (Multiplicative.ofAdd x)
  have hmul : ∀ x y : ℝ, ψ (x + y) = ψ x * ψ y := fun x y ↦ by
    dsimp only [ψ]
    rw [ofAdd_add, isMultiplicative_iff.1 hχ]
  have hψ_ne : ψ ≠ 0 := by
    intro hzero
    apply hne
    ext x
    have hx := congrFun hzero x.toAdd
    dsimp only [ψ] at hx
    rwa [ofAdd_toAdd] at hx
  have hψ_even : ∀ x : ℝ, ψ (-x) = ψ x := fun x ↦ by
    simpa [ψ] using isInvEven_iff.1 heven (Multiplicative.ofAdd x)
  ext x
  have hx := real_eq_one_of_mul_add_of_even hmul hψ_ne hψ_even x.toAdd
  dsimp only [ψ] at hx
  rwa [ofAdd_toAdd] at hx

/-- Every additive function on `Multiplicative ℝ` that is `realNegInvolution`-even vanishes
identically. -/
theorem multiplicativeReal_eq_zero_of_isAdditive_of_isInvEven
    {a : Multiplicative ℝ → ℂ} (ha : IsAdditive a) (heven : IsInvEven realNegInvolution a) :
    a = 0 := by
  let b : ℝ → ℂ := fun x ↦ a (Multiplicative.ofAdd x)
  have hadd : ∀ x y : ℝ, b (x + y) = b x + b y := fun x y ↦ by
    dsimp only [b]
    rw [ofAdd_add, (Semigroup.isAdditive_iff a).1 ha]
  have hb_even : ∀ x : ℝ, b (-x) = b x := fun x ↦ by
    simpa [b] using isInvEven_iff.1 heven (Multiplicative.ofAdd x)
  ext x
  have hx := real_eq_zero_of_add_of_even hadd hb_even x.toAdd
  dsimp only [b] at hx
  rw [ofAdd_toAdd] at hx
  exact hx

/-- A complex-valued function `a` on `Multiplicative ℝ` is additive and continuous if and only if
there exists `δ : ℂ` such that `a x = δ * x.toAdd` for all `x : Multiplicative ℝ`. -/
theorem multiplicativeReal_continuous_isAdditive_iff {a : Multiplicative ℝ → ℂ} :
    (IsAdditive a ∧ Continuous a) ↔
      ∃ δ : ℂ, ∀ x : Multiplicative ℝ, a x = δ * x.toAdd := by
  constructor
  · rintro ⟨ha, hcont⟩
    let b : ℝ → ℂ := fun x ↦ a (Multiplicative.ofAdd x)
    have hreal : (∀ x y : ℝ, b (x + y) = b x + b y) ∧ Continuous b :=
      ⟨fun x y ↦ by dsimp only [b]; rw [ofAdd_add, (Semigroup.isAdditive_iff a).1 ha],
        hcont.comp continuous_ofAdd⟩
    obtain ⟨δ, hδ⟩ := real_continuous_additive_iff.1 hreal
    refine ⟨δ, fun x ↦ ?_⟩
    have hx := hδ x.toAdd
    dsimp only [b] at hx
    rwa [ofAdd_toAdd] at hx
  · rintro ⟨δ, hδ⟩
    refine ⟨(Semigroup.isAdditive_iff a).2 fun x y ↦ ?_, ?_⟩
    · rw [hδ (x * y), hδ x, hδ y, toAdd_mul]
      push_cast
      ring
    · have heq : a = fun x : Multiplicative ℝ ↦ δ * (x.toAdd : ℂ) := funext hδ
      rw [heq]
      exact continuous_const.mul (Complex.continuous_ofReal.comp continuous_toAdd)

/-- A complex-valued function `χ` on `Multiplicative ℝ` is multiplicative, non-zero, and
continuous if and only if there exists `lam : ℂ` such that
`χ x = Complex.exp (Complex.I * lam * x.toAdd)` for all `x : Multiplicative ℝ`. -/
theorem multiplicativeReal_continuous_isMultiplicative_iff {χ : Multiplicative ℝ → ℂ} :
    (IsMultiplicative χ ∧ χ ≠ 0 ∧ Continuous χ) ↔
      ∃ lam : ℂ, ∀ x : Multiplicative ℝ, χ x = Complex.exp (Complex.I * lam * x.toAdd) := by
  constructor
  · rintro ⟨hχ, hne, hcont⟩
    let ψ : ℝ → ℂ := fun x ↦ χ (Multiplicative.ofAdd x)
    have hψ_ne : ψ ≠ 0 := by
      intro hzero
      apply hne
      ext x
      have hx := congrFun hzero x.toAdd
      dsimp only [ψ] at hx
      rwa [ofAdd_toAdd] at hx
    have hreal : (∀ x y : ℝ, ψ (x + y) = ψ x * ψ y) ∧ ψ ≠ 0 ∧ Continuous ψ :=
      ⟨fun x y ↦ by dsimp only [ψ]; rw [ofAdd_add, isMultiplicative_iff.1 hχ],
        hψ_ne, hcont.comp continuous_ofAdd⟩
    obtain ⟨lam, hlam⟩ := real_continuous_multiplicative_iff.1 hreal
    refine ⟨lam, fun x ↦ ?_⟩
    have hx := hlam x.toAdd
    dsimp only [ψ] at hx
    rwa [ofAdd_toAdd] at hx
  · rintro ⟨lam, hlam⟩
    refine ⟨isMultiplicative_iff.2 fun x y ↦ ?_, ?_, ?_⟩
    · rw [hlam (x * y), hlam x, hlam y, toAdd_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · intro hzero
      have h1 := congrFun hzero 1
      rw [hlam 1] at h1
      simp at h1
    · have heq : χ = fun x : Multiplicative ℝ ↦
          Complex.exp (Complex.I * lam * (x.toAdd : ℂ)) := funext hlam
      rw [heq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_toAdd))

/-- A linear map `x ↦ δ * x.toAdd` on `Multiplicative ℝ` is `realNegInvolution`-even if and only
if `δ = 0`. -/
theorem multiplicativeReal_mul_isInvEven_iff (δ : ℂ) :
    IsInvEven realNegInvolution (fun x : Multiplicative ℝ ↦ δ * x.toAdd) ↔ δ = 0 := by
  rw [isInvEven_iff, ← real_mul_const_even_iff]
  exact ⟨fun h t ↦ by simpa using h (Multiplicative.ofAdd t),
    fun h x ↦ by simpa using h x.toAdd⟩

/-- An exponential character `x ↦ Complex.exp (Complex.I * lam * x.toAdd)` on `Multiplicative ℝ`
is `realNegInvolution`-even if and only if `lam = 0`. -/
theorem multiplicativeReal_exp_isInvEven_iff (lam : ℂ) :
    IsInvEven realNegInvolution
      (fun x : Multiplicative ℝ ↦ Complex.exp (Complex.I * lam * x.toAdd)) ↔ lam = 0 := by
  rw [isInvEven_iff, ← real_exp_mul_even_iff]
  exact ⟨fun h t ↦ by simpa using h (Multiplicative.ofAdd t),
    fun h x ↦ by simpa using h x.toAdd⟩

end RealCharacters

section HeisenbergCharacters

/-- The involutive automorphism of the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` sending
`⟨x, y, z⟩` to `⟨-x, -y, z⟩`. -/
def heisenbergInvolution : TauCeti.HeisenbergGroup ℝ ≃* TauCeti.HeisenbergGroup ℝ where
  toFun X := ⟨-X.x, -X.y, X.z⟩
  invFun X := ⟨-X.x, -X.y, X.z⟩
  left_inv X := by ext <;> simp
  right_inv X := by ext <;> simp
  map_mul' X Y := by ext <;> simp <;> ring

theorem heisenbergInvolution_def (X : TauCeti.HeisenbergGroup ℝ) :
    heisenbergInvolution X = ⟨-X.x, -X.y, X.z⟩ := by rfl

/-- Evaluates `heisenbergInvolution` in coordinates `⟨-X.x, -X.y, X.z⟩`. -/
theorem heisenbergInvolution_apply (X : TauCeti.HeisenbergGroup ℝ) :
    heisenbergInvolution X = ⟨-X.x, -X.y, X.z⟩ := by rfl

@[simp, grind =] theorem heisenbergInvolution_x (X : TauCeti.HeisenbergGroup ℝ) :
    (heisenbergInvolution X).x = -X.x := by rfl

@[simp, grind =] theorem heisenbergInvolution_y (X : TauCeti.HeisenbergGroup ℝ) :
    (heisenbergInvolution X).y = -X.y := by rfl

@[simp, grind =] theorem heisenbergInvolution_z (X : TauCeti.HeisenbergGroup ℝ) :
    (heisenbergInvolution X).z = X.z := by rfl

@[simp, grind =] theorem heisenbergInvolution_symm :
    heisenbergInvolution.symm = heisenbergInvolution := by rfl

/-- The automorphism `heisenbergInvolution` on `TauCeti.HeisenbergGroup ℝ` is involutive. -/
theorem heisenbergInvolution_involutive : Function.Involutive heisenbergInvolution := fun X ↦ by
  ext <;> simp

/-- The automorphism `heisenbergInvolution` on `TauCeti.HeisenbergGroup ℝ` is continuous. -/
theorem continuous_heisenbergInvolution : Continuous heisenbergInvolution :=
  TauCeti.HeisenbergGroup.continuous_iff.2
    ⟨by simp only [heisenbergInvolution_x]; exact TauCeti.HeisenbergGroup.continuous_x.neg,
      by simp only [heisenbergInvolution_y]; exact TauCeti.HeisenbergGroup.continuous_y.neg,
      by simp only [heisenbergInvolution_z]; exact TauCeti.HeisenbergGroup.continuous_z⟩

/-- Under `TauCeti.HeisenbergGroup.toMatrix`, `heisenbergInvolution X` corresponds to the
unipotent upper-triangular `3 × 3` matrix with entries `-X.x`, `-X.y`, and `X.z` above the
diagonal. -/
theorem toMatrix_heisenbergInvolution (X : TauCeti.HeisenbergGroup ℝ) :
    TauCeti.HeisenbergGroup.toMatrix (heisenbergInvolution X) =
      Matrix.of ![![1, -X.x, X.z], ![0, 1, -X.y], ![0, 0, 1]] := by
  rw [TauCeti.HeisenbergGroup.toMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every element `X` of `TauCeti.HeisenbergGroup ℝ` factors as the product of its `x`-axis,
`y`-axis, and shifted `z`-axis components. -/
theorem heisenberg_eq_mul_axes (X : TauCeti.HeisenbergGroup ℝ) :
    X = (⟨X.x, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ) * ⟨0, X.y, 0⟩ * ⟨0, 0, X.z - X.x * X.y⟩ := by
  ext <;> simp

/-- Every element `⟨0, 0, c⟩` on the central `z`-axis of `TauCeti.HeisenbergGroup ℝ` is the group
commutator of `⟨c, 0, 0⟩` and `⟨0, 1, 0⟩`. -/
theorem heisenberg_zAxis_eq_commutator (c : ℝ) :
    (⟨0, 0, c⟩ : TauCeti.HeisenbergGroup ℝ) =
      ⁅(⟨c, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ), ⟨0, 1, 0⟩⁆ := by
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
  ext <;> simp

private lemma isAdditive_map_one {G : Type*} [Group G] {A : G → ℂ} (hA : IsAdditive A) :
    A 1 = 0 := by
  have h := (Semigroup.isAdditive_iff A).1 hA 1 1
  rw [one_mul] at h
  calc
    A 1 = (A 1 + A 1) - A 1 := by ring
    _ = A 1 - A 1 := by rw [← h]
    _ = 0 := sub_self (A 1)

private lemma isAdditive_map_inv {G : Type*} [Group G] {A : G → ℂ} (hA : IsAdditive A) (x : G) :
    A x⁻¹ = -A x := by
  have h := (Semigroup.isAdditive_iff A).1 hA x x⁻¹
  rw [mul_inv_cancel, isAdditive_map_one hA] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma isAdditive_map_commutator {G : Type*} [Group G] {A : G → ℂ} (hA : IsAdditive A)
    (x y : G) : A ⁅x, y⁆ = 0 := by
  rw [commutatorElement_def, (Semigroup.isAdditive_iff A).1 hA, (Semigroup.isAdditive_iff A).1 hA,
    (Semigroup.isAdditive_iff A).1 hA,
    isAdditive_map_inv hA x, isAdditive_map_inv hA y]
  ring

/-- Every additive function `A : TauCeti.HeisenbergGroup ℝ → ℂ` vanishes along the central
`z`-axis. -/
theorem heisenberg_isAdditive_zAxis {A : TauCeti.HeisenbergGroup ℝ → ℂ} (hA : IsAdditive A)
    (c : ℝ) : A ⟨0, 0, c⟩ = 0 := by
  rw [heisenberg_zAxis_eq_commutator c]
  exact isAdditive_map_commutator hA _ _

/-- Every additive function `A : TauCeti.HeisenbergGroup ℝ → ℂ` decomposes into the sum of its
values on the `x`-axis and `y`-axis projections. -/
theorem heisenberg_isAdditive_decomp {A : TauCeti.HeisenbergGroup ℝ → ℂ} (hA : IsAdditive A)
    (X : TauCeti.HeisenbergGroup ℝ) :
    A X = A ⟨X.x, 0, 0⟩ + A ⟨0, X.y, 0⟩ := by
  conv_lhs => rw [heisenberg_eq_mul_axes X]
  rw [(Semigroup.isAdditive_iff A).1 hA, (Semigroup.isAdditive_iff A).1 hA,
    heisenberg_isAdditive_zAxis hA,
    add_zero]

private lemma isMultiplicative_map_one {G : Type*} [Group G] {χ : G → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0) : χ 1 = 1 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have h := isMultiplicative_iff.1 hχ x₀ 1
  rw [mul_one] at h
  have hfac : χ x₀ * (χ 1 - 1) = 0 := by
    calc
      χ x₀ * (χ 1 - 1) = χ x₀ * χ 1 - χ x₀ := by ring
      _ = χ x₀ - χ x₀ := by rw [← h]
      _ = 0 := sub_self (χ x₀)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hx₀)

private lemma isMultiplicative_mul_inv {G : Type*} [Group G] {χ : G → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0) (x : G) : χ x * χ x⁻¹ = 1 := by
  rw [← isMultiplicative_iff.1 hχ x x⁻¹, mul_inv_cancel]
  exact isMultiplicative_map_one hχ hne

private lemma isMultiplicative_map_commutator {G : Type*} [Group G] {χ : G → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0) (x y : G) : χ ⁅x, y⁆ = 1 := by
  rw [commutatorElement_def, isMultiplicative_iff.1 hχ, isMultiplicative_iff.1 hχ,
    isMultiplicative_iff.1 hχ]
  calc
    χ x * χ y * χ x⁻¹ * χ y⁻¹ = (χ x * χ x⁻¹) * (χ y * χ y⁻¹) := by ring
    _ = 1 * 1 := by rw [isMultiplicative_mul_inv hχ hne x, isMultiplicative_mul_inv hχ hne y]
    _ = 1 := one_mul 1

/-- Every non-zero multiplicative function `χ : TauCeti.HeisenbergGroup ℝ → ℂ` equals `1` along
the central `z`-axis. -/
theorem heisenberg_isMultiplicative_zAxis {χ : TauCeti.HeisenbergGroup ℝ → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0) (c : ℝ) : χ ⟨0, 0, c⟩ = 1 := by
  rw [heisenberg_zAxis_eq_commutator c]
  exact isMultiplicative_map_commutator hχ hne _ _

/-- Every non-zero multiplicative function `χ : TauCeti.HeisenbergGroup ℝ → ℂ` factors as the
product of its values on the `x`-axis and `y`-axis projections. -/
theorem heisenberg_isMultiplicative_decomp {χ : TauCeti.HeisenbergGroup ℝ → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0) (X : TauCeti.HeisenbergGroup ℝ) :
    χ X = χ ⟨X.x, 0, 0⟩ * χ ⟨0, X.y, 0⟩ := by
  conv_lhs => rw [heisenberg_eq_mul_axes X]
  rw [isMultiplicative_iff.1 hχ, isMultiplicative_iff.1 hχ,
    heisenberg_isMultiplicative_zAxis hχ hne, mul_one]

private lemma heisenberg_xAxis_mul (s t : ℝ) :
    (⟨s, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ) * ⟨t, 0, 0⟩ = ⟨s + t, 0, 0⟩ := by
  ext <;> simp

private lemma heisenberg_yAxis_mul (s t : ℝ) :
    (⟨0, s, 0⟩ : TauCeti.HeisenbergGroup ℝ) * ⟨0, t, 0⟩ = ⟨0, s + t, 0⟩ := by
  ext <;> simp

private lemma continuous_heisenberg_xAxis :
    Continuous (fun t : ℝ ↦ (⟨t, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ)) :=
  TauCeti.HeisenbergGroup.continuous_iff.2 ⟨continuous_id, continuous_const, continuous_const⟩

private lemma continuous_heisenberg_yAxis :
    Continuous (fun t : ℝ ↦ (⟨0, t, 0⟩ : TauCeti.HeisenbergGroup ℝ)) :=
  TauCeti.HeisenbergGroup.continuous_iff.2 ⟨continuous_const, continuous_id, continuous_const⟩

/-- Every non-zero multiplicative function on `TauCeti.HeisenbergGroup ℝ` that is
`heisenbergInvolution`-even is identically equal to `1`. -/
theorem heisenberg_eq_one_of_isMultiplicative_of_isInvEven
    {χ : TauCeti.HeisenbergGroup ℝ → ℂ} (hχ : IsMultiplicative χ) (hne : χ ≠ 0)
    (heven : IsInvEven heisenbergInvolution χ) :
    χ = fun _ ↦ 1 := by
  have h1 : χ 1 = 1 := isMultiplicative_map_one hχ hne
  let χ₁ : ℝ → ℂ := fun t ↦ χ ⟨t, 0, 0⟩
  let χ₂ : ℝ → ℂ := fun t ↦ χ ⟨0, t, 0⟩
  have hχ₁_mul : ∀ s t : ℝ, χ₁ (s + t) = χ₁ s * χ₁ t := fun s t ↦ by
    simp only [χ₁, ← heisenberg_xAxis_mul, isMultiplicative_iff.1 hχ]
  have hχ₂_mul : ∀ s t : ℝ, χ₂ (s + t) = χ₂ s * χ₂ t := fun s t ↦ by
    simp only [χ₂, ← heisenberg_yAxis_mul, isMultiplicative_iff.1 hχ]
  have hχ₁_ne : χ₁ ≠ 0 := by
    intro hzero
    have h0 : χ 1 = 0 := congrFun hzero 0
    rw [h1] at h0
    exact one_ne_zero h0
  have hχ₂_ne : χ₂ ≠ 0 := by
    intro hzero
    have h0 : χ 1 = 0 := congrFun hzero 0
    rw [h1] at h0
    exact one_ne_zero h0
  have hχ₁_even : ∀ t : ℝ, χ₁ (-t) = χ₁ t := fun t ↦ by
    simpa [χ₁, heisenbergInvolution_apply] using
      isInvEven_iff.1 heven (⟨t, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ)
  have hχ₂_even : ∀ t : ℝ, χ₂ (-t) = χ₂ t := fun t ↦ by
    simpa [χ₂, heisenbergInvolution_apply] using
      isInvEven_iff.1 heven (⟨0, t, 0⟩ : TauCeti.HeisenbergGroup ℝ)
  ext X
  have hx1 : χ ⟨X.x, 0, 0⟩ = 1 :=
    real_eq_one_of_mul_add_of_even hχ₁_mul hχ₁_ne hχ₁_even X.x
  have hy1 : χ ⟨0, X.y, 0⟩ = 1 :=
    real_eq_one_of_mul_add_of_even hχ₂_mul hχ₂_ne hχ₂_even X.y
  rw [heisenberg_isMultiplicative_decomp hχ hne X, hx1, hy1, mul_one]

/-- Every additive function on `TauCeti.HeisenbergGroup ℝ` that is `heisenbergInvolution`-even
vanishes identically. -/
theorem heisenberg_eq_zero_of_isAdditive_of_isInvEven
    {A : TauCeti.HeisenbergGroup ℝ → ℂ} (hA : IsAdditive A)
    (heven : IsInvEven heisenbergInvolution A) :
    A = 0 := by
  let a₁ : ℝ → ℂ := fun t ↦ A ⟨t, 0, 0⟩
  let a₂ : ℝ → ℂ := fun t ↦ A ⟨0, t, 0⟩
  have ha₁_add : ∀ s t : ℝ, a₁ (s + t) = a₁ s + a₁ t := fun s t ↦ by
    simp only [a₁, ← heisenberg_xAxis_mul, (Semigroup.isAdditive_iff A).1 hA]
  have ha₂_add : ∀ s t : ℝ, a₂ (s + t) = a₂ s + a₂ t := fun s t ↦ by
    simp only [a₂, ← heisenberg_yAxis_mul, (Semigroup.isAdditive_iff A).1 hA]
  have ha₁_even : ∀ t : ℝ, a₁ (-t) = a₁ t := fun t ↦ by
    simpa [a₁, heisenbergInvolution_apply] using
      isInvEven_iff.1 heven (⟨t, 0, 0⟩ : TauCeti.HeisenbergGroup ℝ)
  have ha₂_even : ∀ t : ℝ, a₂ (-t) = a₂ t := fun t ↦ by
    simpa [a₂, heisenbergInvolution_apply] using
      isInvEven_iff.1 heven (⟨0, t, 0⟩ : TauCeti.HeisenbergGroup ℝ)
  ext X
  have hx0 : A ⟨X.x, 0, 0⟩ = 0 := real_eq_zero_of_add_of_even ha₁_add ha₁_even X.x
  have hy0 : A ⟨0, X.y, 0⟩ = 0 := real_eq_zero_of_add_of_even ha₂_add ha₂_even X.y
  simp only [Pi.zero_apply, heisenberg_isAdditive_decomp hA X, hx0, hy0, add_zero]

/-- An additive function `A : TauCeti.HeisenbergGroup ℝ → ℂ` is `heisenbergInvolution`-even if
and only if `A = 0`. -/
theorem heisenberg_isInvEven_iff_eq_zero_of_isAdditive
    {A : TauCeti.HeisenbergGroup ℝ → ℂ} (hA : IsAdditive A) :
    IsInvEven heisenbergInvolution A ↔ A = 0 := by
  refine ⟨heisenberg_eq_zero_of_isAdditive_of_isInvEven hA, ?_⟩
  rintro rfl
  exact isInvEven_zero heisenbergInvolution

/-- A function `A : TauCeti.HeisenbergGroup ℝ → ℂ` is additive and continuous if and only if there
exist constants `α₀, β₀ : ℂ` such that `A X = α₀ * X.x + β₀ * X.y` for all
`X : TauCeti.HeisenbergGroup ℝ`. -/
theorem heisenberg_continuous_isAdditive_iff {A : TauCeti.HeisenbergGroup ℝ → ℂ} :
    (IsAdditive A ∧ Continuous A) ↔
      ∃ α₀ β₀ : ℂ, ∀ X : TauCeti.HeisenbergGroup ℝ, A X = α₀ * X.x + β₀ * X.y := by
  constructor
  · rintro ⟨hA, hcont⟩
    let a₁ : ℝ → ℂ := fun t ↦ A ⟨t, 0, 0⟩
    let a₂ : ℝ → ℂ := fun t ↦ A ⟨0, t, 0⟩
    have hx : (∀ s t : ℝ, a₁ (s + t) = a₁ s + a₁ t) ∧ Continuous a₁ :=
      ⟨fun s t ↦ by simp only [a₁, ← heisenberg_xAxis_mul, (Semigroup.isAdditive_iff A).1 hA],
        hcont.comp continuous_heisenberg_xAxis⟩
    have hy : (∀ s t : ℝ, a₂ (s + t) = a₂ s + a₂ t) ∧ Continuous a₂ :=
      ⟨fun s t ↦ by simp only [a₂, ← heisenberg_yAxis_mul, (Semigroup.isAdditive_iff A).1 hA],
        hcont.comp continuous_heisenberg_yAxis⟩
    obtain ⟨α₀, hα₀⟩ := real_continuous_additive_iff.1 hx
    obtain ⟨β₀, hβ₀⟩ := real_continuous_additive_iff.1 hy
    refine ⟨α₀, β₀, fun X ↦ ?_⟩
    have hxX : A ⟨X.x, 0, 0⟩ = α₀ * X.x := hα₀ X.x
    have hyX : A ⟨0, X.y, 0⟩ = β₀ * X.y := hβ₀ X.y
    rw [heisenberg_isAdditive_decomp hA X, hxX, hyX]
  · rintro ⟨α₀, β₀, hform⟩
    refine ⟨(Semigroup.isAdditive_iff A).2 fun X Y ↦ ?_, ?_⟩
    · rw [hform (X * Y), hform X, hform Y, TauCeti.HeisenbergGroup.mul_x,
        TauCeti.HeisenbergGroup.mul_y]
      push_cast
      ring
    · have heq : A = fun X : TauCeti.HeisenbergGroup ℝ ↦ α₀ * (X.x : ℂ) + β₀ * (X.y : ℂ) :=
        funext hform
      rw [heq]
      exact (continuous_const.mul
        (Complex.continuous_ofReal.comp TauCeti.HeisenbergGroup.continuous_x)).add
        (continuous_const.mul
          (Complex.continuous_ofReal.comp TauCeti.HeisenbergGroup.continuous_y))

/-- A linear form `X ↦ α₀ * X.x + β₀ * X.y` on `TauCeti.HeisenbergGroup ℝ` is invariant under
`heisenbergInvolution` if and only if `α₀ = 0` and `β₀ = 0`. -/
theorem heisenberg_linear_even_iff (α₀ β₀ : ℂ) :
    (∀ X : TauCeti.HeisenbergGroup ℝ,
      α₀ * ((-X.x : ℝ) : ℂ) + β₀ * ((-X.y : ℝ) : ℂ) = α₀ * X.x + β₀ * X.y) ↔
      α₀ = 0 ∧ β₀ = 0 := by
  constructor
  · intro h
    have hα : ∀ t : ℝ, α₀ * ((-t : ℝ) : ℂ) = α₀ * t := fun t ↦ by
      simpa using h ⟨t, 0, 0⟩
    have hβ : ∀ t : ℝ, β₀ * ((-t : ℝ) : ℂ) = β₀ * t := fun t ↦ by
      simpa using h ⟨0, t, 0⟩
    exact ⟨(real_mul_const_even_iff α₀).1 hα, (real_mul_const_even_iff β₀).1 hβ⟩
  · rintro ⟨rfl, rfl⟩ _
    simp

/-- A function `χ : TauCeti.HeisenbergGroup ℝ → ℂ` is multiplicative, non-zero, and continuous if
and only if there exist constants `a, b : ℂ` such that `χ X = Complex.exp (a * X.x + b * X.y)` for
all `X : TauCeti.HeisenbergGroup ℝ`. -/
theorem heisenberg_continuous_isMultiplicative_iff {χ : TauCeti.HeisenbergGroup ℝ → ℂ} :
    (IsMultiplicative χ ∧ χ ≠ 0 ∧ Continuous χ) ↔
      ∃ a b : ℂ, ∀ X : TauCeti.HeisenbergGroup ℝ, χ X = Complex.exp (a * X.x + b * X.y) := by
  constructor
  · rintro ⟨hχ, hne, hcont⟩
    have h1 : χ 1 = 1 := isMultiplicative_map_one hχ hne
    let χ₁ : ℝ → ℂ := fun t ↦ χ ⟨t, 0, 0⟩
    let χ₂ : ℝ → ℂ := fun t ↦ χ ⟨0, t, 0⟩
    have hχ₁_ne : χ₁ ≠ 0 := by
      intro hzero
      have h0 : χ 1 = 0 := congrFun hzero 0
      rw [h1] at h0
      exact one_ne_zero h0
    have hχ₂_ne : χ₂ ≠ 0 := by
      intro hzero
      have h0 : χ 1 = 0 := congrFun hzero 0
      rw [h1] at h0
      exact one_ne_zero h0
    have hx : (∀ s t : ℝ, χ₁ (s + t) = χ₁ s * χ₁ t) ∧ χ₁ ≠ 0 ∧ Continuous χ₁ :=
      ⟨fun s t ↦ by simp only [χ₁, ← heisenberg_xAxis_mul, isMultiplicative_iff.1 hχ],
        hχ₁_ne, hcont.comp continuous_heisenberg_xAxis⟩
    have hy : (∀ s t : ℝ, χ₂ (s + t) = χ₂ s * χ₂ t) ∧ χ₂ ≠ 0 ∧ Continuous χ₂ :=
      ⟨fun s t ↦ by simp only [χ₂, ← heisenberg_yAxis_mul, isMultiplicative_iff.1 hχ],
        hχ₂_ne, hcont.comp continuous_heisenberg_yAxis⟩
    obtain ⟨lam₁, hlam₁⟩ := real_continuous_multiplicative_iff.1 hx
    obtain ⟨lam₂, hlam₂⟩ := real_continuous_multiplicative_iff.1 hy
    refine ⟨Complex.I * lam₁, Complex.I * lam₂, fun X ↦ ?_⟩
    have hxX : χ ⟨X.x, 0, 0⟩ = Complex.exp (Complex.I * lam₁ * X.x) := hlam₁ X.x
    have hyX : χ ⟨0, X.y, 0⟩ = Complex.exp (Complex.I * lam₂ * X.y) := hlam₂ X.y
    rw [heisenberg_isMultiplicative_decomp hχ hne X, hxX, hyX, ← Complex.exp_add]
  · rintro ⟨a, b, hform⟩
    refine ⟨isMultiplicative_iff.2 fun X Y ↦ ?_, ?_, ?_⟩
    · rw [hform (X * Y), hform X, hform Y, TauCeti.HeisenbergGroup.mul_x,
        TauCeti.HeisenbergGroup.mul_y, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · intro hzero
      have h1 := congrFun hzero 1
      rw [hform 1] at h1
      simp at h1
    · have heq : χ = fun X : TauCeti.HeisenbergGroup ℝ ↦
          Complex.exp (a * (X.x : ℂ) + b * (X.y : ℂ)) := funext hform
      rw [heq]
      exact Complex.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp TauCeti.HeisenbergGroup.continuous_x)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp TauCeti.HeisenbergGroup.continuous_y)))

/-- An exponential character `X ↦ Complex.exp (a * X.x + b * X.y)` on `TauCeti.HeisenbergGroup ℝ`
satisfies `Complex.exp (a * (-X.x) + b * (-X.y)) = Complex.exp (a * X.x + b * X.y)` for all `X` if
and only if `a = 0` and `b = 0`. -/
theorem heisenberg_exp_even_iff (a b : ℂ) :
    (∀ X : TauCeti.HeisenbergGroup ℝ,
      Complex.exp (a * (-X.x : ℝ) + b * (-X.y : ℝ)) = Complex.exp (a * X.x + b * X.y)) ↔
      a = 0 ∧ b = 0 := by
  constructor
  · intro heven
    have ha_rewrite : a = Complex.I * (-Complex.I * a) := by
      calc
        a = -(Complex.I * Complex.I) * a := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * (-Complex.I * a) := by ring
    have hb_rewrite : b = Complex.I * (-Complex.I * b) := by
      calc
        b = -(Complex.I * Complex.I) * b := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * (-Complex.I * b) := by ring
    have ha_even : ∀ t : ℝ,
        Complex.exp (Complex.I * (-Complex.I * a) * (-t : ℝ)) =
          Complex.exp (Complex.I * (-Complex.I * a) * t) := fun t ↦ by
      rw [← ha_rewrite]
      simpa using heven ⟨t, 0, 0⟩
    have hb_even : ∀ t : ℝ,
        Complex.exp (Complex.I * (-Complex.I * b) * (-t : ℝ)) =
          Complex.exp (Complex.I * (-Complex.I * b) * t) := fun t ↦ by
      rw [← hb_rewrite]
      simpa using heven ⟨0, t, 0⟩
    have hIa : -Complex.I * a = 0 := (real_exp_mul_even_iff (-Complex.I * a)).1 ha_even
    have hIb : -Complex.I * b = 0 := (real_exp_mul_even_iff (-Complex.I * b)).1 hb_even
    exact ⟨(mul_eq_zero.1 hIa).resolve_left (neg_ne_zero.2 Complex.I_ne_zero),
      (mul_eq_zero.1 hIb).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)⟩
  · rintro ⟨rfl, rfl⟩ _
    simp

/-- An exponential character `X ↦ Complex.exp (a * X.x + b * X.y)` on `TauCeti.HeisenbergGroup ℝ`
is `heisenbergInvolution`-even if and only if `a = 0` and `b = 0`. -/
theorem heisenberg_exp_isInvEven_iff (a b : ℂ) :
    IsInvEven heisenbergInvolution
      (fun X : TauCeti.HeisenbergGroup ℝ ↦ Complex.exp (a * X.x + b * X.y)) ↔
      a = 0 ∧ b = 0 := by
  rw [isInvEven_iff, ← heisenberg_exp_even_iff]
  exact forall_congr' fun X ↦ by simp

end HeisenbergCharacters

end Papers.arxiv_2210_08133
