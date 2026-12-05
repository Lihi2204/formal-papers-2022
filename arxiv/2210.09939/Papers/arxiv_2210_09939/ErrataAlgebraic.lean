module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_09939.Classification
public import Papers.arxiv_2210_09939.ComplexHeisenbergCarriers

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Algebraic Statement Discrepancies and Counterexamples (`arXiv:2210.09939v1`)

This module formalizes two algebraic statement discrepancies in Aserrar, Chahbi, and Elqorachi
(*A variant of Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`), constructs unconditional counterexamples on
canonical groups, and links them to the sharp repaired statements proved in
`Papers.arxiv_2210_09939.Basic` and `Papers.arxiv_2210_09939.ComplexHeisenbergCarriers`:

1. **Lemma 3.1(1) (`\label{Lemma}`, line 136)**: the paper states without assuming `f ≠ 0` that
   any solution `(f, g)` of `IsWilsonVariant σ μ f g` makes `g` abelian and central. When `f = 0`,
   every `g : S → ℂ` solves the functional equation alongside `f = 0`. On the non-abelian
   Heisenberg group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` with `σ = MulEquiv.refl _` and
   `μ = 1`, the `(0, 2)` corner entry `Papers.arxiv_2210_09939.heisenbergCorner` is nonzero yet
   neither central nor abelian (`Papers.arxiv_2210_09939.erratum1_lemma3_1_counterexample`).
   Requiring `f ≠ 0` gives the sharp repaired theorem
   `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant` (packaged in
   `Papers.arxiv_2210_09939.erratum1_lemma3_1_repaired`).
2. **Example 4.2 (`youssef2.tex`, lines 484–497)**: on `(ℂ, +)` (realized multiplicatively as
   `Multiplicative ℂ`) with `σ z = 2 * z` (`Papers.arxiv_2210_09939.complexDoubleAut`) and
   `μ = 1`, the paper lists continuous characters as `z ↦ exp (a * z)` and nonzero continuous
   solutions as `(α * exp (a * z), (exp (a * z) + exp (2 * a * z)) / 2)`. Both classifications
   omit the anti-holomorphic term `b * starRingEnd ℂ z` in the exponent. The conjugate exponential
   `Papers.arxiv_2210_09939.conjExpChar` (`z ↦ exp (starRingEnd ℂ z)`) refutes both
   holomorphic-only classifications
   (`Papers.arxiv_2210_09939.erratum2_character_counterexample`,
   `Papers.arxiv_2210_09939.erratum2_solution_counterexample`), paired with the repaired
   classifications `Papers.arxiv_2210_09939.erratum2_repaired_character` and
   `Papers.arxiv_2210_09939.erratum2_repaired_solution_family`.

## Main declarations

- `Papers.arxiv_2210_09939.heisenbergCorner`,
  `Papers.arxiv_2210_09939.heisenbergCorner_def`,
  `Papers.arxiv_2210_09939.heisenbergCorner_apply`,
  `Papers.arxiv_2210_09939.heisenbergCorner_heisenbergMat`
- `Papers.arxiv_2210_09939.erratum1_lemma3_1_counterexample`,
  `Papers.arxiv_2210_09939.erratum1_heisenbergCorner_eq_zero_left`,
  `Papers.arxiv_2210_09939.erratum1_lemma3_1_repaired`
- `Papers.arxiv_2210_09939.conjExpChar`, `Papers.arxiv_2210_09939.conjExpChar_def`,
  `Papers.arxiv_2210_09939.conjExpChar_apply`, `Papers.arxiv_2210_09939.conjExpChar_ofAdd`,
  `Papers.arxiv_2210_09939.conjExpMean`, `Papers.arxiv_2210_09939.conjExpMean_def`,
  `Papers.arxiv_2210_09939.conjExpMean_apply`, `Papers.arxiv_2210_09939.conjExpMean_ofAdd`
- `Papers.arxiv_2210_09939.erratum2_character_counterexample`,
  `Papers.arxiv_2210_09939.erratum2_solution_counterexample`,
  `Papers.arxiv_2210_09939.erratum2_repaired_character`,
  `Papers.arxiv_2210_09939.erratum2_repaired_solution_family`

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`):
  - Section 3, Lemma 3.1(1) (`\label{Lemma}`, line 136):
    `Papers.arxiv_2210_09939.erratum1_lemma3_1_counterexample`,
    `Papers.arxiv_2210_09939.erratum1_heisenbergCorner_eq_zero_left`,
    `Papers.arxiv_2210_09939.erratum1_lemma3_1_repaired`.
  - Section 4, Example 4.2 (lines 484–497):
    `Papers.arxiv_2210_09939.erratum2_character_counterexample`,
    `Papers.arxiv_2210_09939.erratum2_solution_counterexample`,
    `Papers.arxiv_2210_09939.erratum2_repaired_character`,
    `Papers.arxiv_2210_09939.erratum2_repaired_solution_family`.

## Formalization Notes

- **Discrepancy 1 (Lemma 3.1(1), `youssef2.tex` line 136)**: the conclusion that `g` is abelian
  and central omits `f ≠ 0`, refuted by
  `Papers.arxiv_2210_09939.erratum1_lemma3_1_counterexample` and repaired in
  `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant`.
- **Discrepancy 2 (Example 4.2, `youssef2.tex` lines 487–496)**: the continuous character and
  solution formulas omit the `b * starRingEnd ℂ z` exponent term, refuted by
  `Papers.arxiv_2210_09939.erratum2_character_counterexample` and
  `Papers.arxiv_2210_09939.erratum2_solution_counterexample`, and repaired in
  `Papers.arxiv_2210_09939.erratum2_repaired_character` and
  `Papers.arxiv_2210_09939.erratum2_repaired_solution_family`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section Erratum1

/-- The `(0, 2)` matrix entry of an element of the Heisenberg group
`TauCeti.upperUnitriangularGroup (Fin 3) ℝ`, viewed in `ℂ`. -/
def heisenbergCorner (M : TauCeti.upperUnitriangularGroup (Fin 3) ℝ) : ℂ :=
  (((M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 : ℂ)

/-- Definitional equality for `Papers.arxiv_2210_09939.heisenbergCorner`. -/
theorem heisenbergCorner_def :
    heisenbergCorner = fun M : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ↦
      (((M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 : ℂ) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.heisenbergCorner`. -/
@[simp, grind =]
theorem heisenbergCorner_apply (M : TauCeti.upperUnitriangularGroup (Fin 3) ℝ) :
    heisenbergCorner M =
      (((M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 : ℂ) :=
  rfl

/-- Evaluation of `Papers.arxiv_2210_09939.heisenbergCorner` on
`Papers.arxiv_2210_09939.heisenbergMat x y z`. -/
theorem heisenbergCorner_heisenbergMat (x y z : ℝ) :
    heisenbergCorner (heisenbergMat x y z) = (z : ℂ) := by
  simp

/-- Counterexample when `f = 0` is permitted in `Papers.arxiv_2210_09939.IsWilsonVariant`:
on the Heisenberg group `TauCeti.upperUnitriangularGroup (Fin 3) ℝ` with `σ = MulEquiv.refl _`
and `μ = 1` (satisfying `μ (x * σ x) = 1`), the pair
`(0, Papers.arxiv_2210_09939.heisenbergCorner)` satisfies
`Papers.arxiv_2210_09939.IsWilsonVariant`, with
`Papers.arxiv_2210_09939.heisenbergCorner ≠ 0`, yet
`Papers.arxiv_2210_09939.heisenbergCorner` is neither central nor abelian. -/
theorem erratum1_lemma3_1_counterexample :
    (∀ x : TauCeti.upperUnitriangularGroup (Fin 3) ℝ,
      (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
        (x * MulEquiv.refl (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) x) = 1) ∧
    IsWilsonVariant (MulEquiv.refl (TauCeti.upperUnitriangularGroup (Fin 3) ℝ))
      (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) 0 heisenbergCorner ∧
    heisenbergCorner ≠ 0 ∧
    ¬ IsCentral heisenbergCorner ∧
    ¬ IsAbelian heisenbergCorner := by
  have hmu : ∀ x : TauCeti.upperUnitriangularGroup (Fin 3) ℝ,
      (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ)
        (x * MulEquiv.refl (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) x) = 1 :=
    fun _ ↦ rfl
  have hwilson : IsWilsonVariant (MulEquiv.refl (TauCeti.upperUnitriangularGroup (Fin 3) ℝ))
      (1 : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ) 0 heisenbergCorner :=
    isWilsonVariant_zero_left _ _ _
  have hne : heisenbergCorner ≠ 0 := by
    intro h0
    have hval := congrFun h0 (heisenbergMat 0 0 1)
    simp only [heisenbergCorner_apply, heisenbergMat_apply_02, Complex.ofReal_one,
      Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hnc : ¬ IsCentral heisenbergCorner := by
    intro hcent
    have heq := (isCentral_iff heisenbergCorner).mp hcent
      (heisenbergMat 1 0 0) (heisenbergMat 0 1 0)
    simp only [heisenbergMat_mul, heisenbergCorner_apply, heisenbergMat_apply_02] at heq
    norm_num at heq
  have hna : ¬ IsAbelian heisenbergCorner := fun hab ↦ hnc hab.isCentral
  exact ⟨hmu, hwilson, hne, hnc, hna⟩

/-- Sharpness of the `f ≠ 0` hypothesis in
`Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant`: any function `f` pairing with
`Papers.arxiv_2210_09939.heisenbergCorner` to solve
`Papers.arxiv_2210_09939.IsWilsonVariant σ μ` on `TauCeti.upperUnitriangularGroup (Fin 3) ℝ`
must vanish identically. -/
theorem erratum1_heisenbergCorner_eq_zero_left
    {σ : TauCeti.upperUnitriangularGroup (Fin 3) ℝ ≃*
      TauCeti.upperUnitriangularGroup (Fin 3) ℝ}
    {μ : TauCeti.upperUnitriangularGroup (Fin 3) ℝ →ₙ* ℂ}
    {f : TauCeti.upperUnitriangularGroup (Fin 3) ℝ → ℂ}
    (hfg : IsWilsonVariant σ μ f heisenbergCorner) : f = 0 := by
  by_contra hf
  have hab : IsAbelian heisenbergCorner := isAbelian_right_of_isWilsonVariant hfg hf
  exact erratum1_lemma3_1_counterexample.2.2.2.2 hab

/-- Sharpness of `Papers.arxiv_2210_09939.isAbelian_right_of_isWilsonVariant` and unconditional
Wilson-shift properties: for any solution `(f, g)` of
`Papers.arxiv_2210_09939.IsWilsonVariant σ μ f g` on a semigroup `S`, `(wilsonShift f g a, g)`
satisfies the sine addition law and `wilsonShift f g a` is abelian for every `a : S`; under the
additional hypothesis `f ≠ 0`, `g` is abelian and in particular central. -/
theorem erratum1_lemma3_1_repaired {S : Type*} [Semigroup S] {σ : S ≃* S} {μ : S →ₙ* ℂ}
    {f g : S → ℂ} (hfg : IsWilsonVariant σ μ f g) (hf : f ≠ 0) :
    (∀ a : S, IsSineAddition (wilsonShift f g a) g ∧ IsAbelian (wilsonShift f g a)) ∧
    IsAbelian g ∧ IsCentral g := by
  have hg : IsAbelian g := isAbelian_right_of_isWilsonVariant hfg hf
  exact ⟨fun a ↦ ⟨isSineAddition_wilsonShift hfg a, isAbelian_wilsonShift hfg a⟩,
    hg, hg.isCentral⟩

end Erratum1

section Erratum2

/-- The conjugate exponential character `z ↦ Complex.exp (starRingEnd ℂ z)` on `(ℂ, +)`,
packaged on `Multiplicative ℂ`. -/
noncomputable def conjExpChar (z : Multiplicative ℂ) : ℂ :=
  Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z))

/-- Definitional equality for `Papers.arxiv_2210_09939.conjExpChar`. -/
theorem conjExpChar_def :
    conjExpChar = fun z : Multiplicative ℂ ↦
      Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.conjExpChar`. -/
@[simp, grind =]
theorem conjExpChar_apply (z : Multiplicative ℂ) :
    conjExpChar z = Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2210_09939.conjExpChar` at `Multiplicative.ofAdd z`. -/
theorem conjExpChar_ofAdd (z : ℂ) :
    conjExpChar (Multiplicative.ofAdd z) = Complex.exp (starRingEnd ℂ z) :=
  rfl

/-- The Wilson companion `(exp (starRingEnd ℂ z) + exp (2 * starRingEnd ℂ z)) / 2` paired with
`Papers.arxiv_2210_09939.conjExpChar` under `Papers.arxiv_2210_09939.complexDoubleAut`. -/
noncomputable def conjExpMean (z : Multiplicative ℂ) : ℂ :=
  (Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z)) +
    Complex.exp (2 * starRingEnd ℂ (Multiplicative.toAdd z))) / 2

/-- Definitional equality for `Papers.arxiv_2210_09939.conjExpMean`. -/
theorem conjExpMean_def :
    conjExpMean = fun z : Multiplicative ℂ ↦
      (Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z)) +
        Complex.exp (2 * starRingEnd ℂ (Multiplicative.toAdd z))) / 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2210_09939.conjExpMean`. -/
@[simp, grind =]
theorem conjExpMean_apply (z : Multiplicative ℂ) :
    conjExpMean z =
      (Complex.exp (starRingEnd ℂ (Multiplicative.toAdd z)) +
        Complex.exp (2 * starRingEnd ℂ (Multiplicative.toAdd z))) / 2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2210_09939.conjExpMean` at `Multiplicative.ofAdd z`. -/
theorem conjExpMean_ofAdd (z : ℂ) :
    conjExpMean (Multiplicative.ofAdd z) =
      (Complex.exp (starRingEnd ℂ z) + Complex.exp (2 * starRingEnd ℂ z)) / 2 :=
  rfl

private theorem not_exists_mul_cexp_eq_cexp_conj :
    ¬ ∃ α a : ℂ, α ≠ 0 ∧
      ∀ z : ℂ, Complex.exp (starRingEnd ℂ z) = α * Complex.exp (a * z) := by
  rintro ⟨α, a, _, h⟩
  have h0 := h 0
  simp only [map_zero, Complex.exp_zero, mul_zero, mul_one] at h0
  subst h0
  have heq_all : ∀ z : ℂ, Complex.exp (starRingEnd ℂ z) = Complex.exp (a * z) := by
    intro z
    simpa only [one_mul] using h z
  have ha1 : a = 1 := by
    by_contra hne
    have hnorm_pos : 0 < ‖a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let t : ℝ := Real.pi / ‖a - 1‖
    have ht := heq_all (t : ℂ)
    rw [Complex.conj_ofReal] at ht
    have hexp1 : Complex.exp ((a - 1) * (t : ℂ)) = 1 := by
      have hsub : (a - 1) * (t : ℂ) = a * (t : ℂ) - (t : ℂ) := by ring
      rw [hsub, Complex.exp_sub, ← ht, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hnorm := congrArg norm hk
    have hnorm_lhs : ‖(a - 1) * (t : ℂ)‖ = Real.pi := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg Real.pi_pos.le hnorm_pos.le)]
      field_simp [hnorm_pos.ne']
    have hnorm_rhs : ‖(k : ℂ) * (2 * ↑Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      simp
    rw [hnorm_lhs, hnorm_rhs] at hnorm
    have hk_eq : 1 = 2 * |(k : ℝ)| :=
      mul_left_cancel₀ Real.pi_ne_zero
        (by linarith [hnorm] : Real.pi * 1 = Real.pi * (2 * |(k : ℝ)|))
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk_abs : |(k : ℝ)| = -(k : ℝ) := abs_of_nonpos (Int.cast_nonpos.mpr hk0)
      rw [hk_abs] at hk_eq
      have hneg : 2 * (-k) = (1 : ℤ) := by exact_mod_cast hk_eq.symm
      omega
    · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by linarith)
      rw [hk_abs] at hk_eq
      linarith
  subst ha1
  have hI := heq_all Complex.I
  rw [Complex.conj_I, one_mul] at hI
  have hexp2I : Complex.exp (2 * Complex.I) = 1 := by
    have hmul : Complex.exp (2 * Complex.I) = Complex.exp Complex.I / Complex.exp (-Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      ring
    rw [hmul, hI, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp2I
  have hcancel : (1 : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply mul_left_cancel₀ h2I
    calc
      (2 : ℂ) * Complex.I * 1 = 2 * Complex.I := mul_one _
      _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      _ = (2 : ℂ) * Complex.I * ((k : ℂ) * (Real.pi : ℂ)) := by ring
  have hre := congrArg Complex.re hcancel
  simp only [Complex.one_re, Complex.mul_re, Complex.intCast_re, Complex.ofReal_re,
    Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_or_gt k 0 with hk0 | hk1
  · have hle : (k : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) Real.pi_pos.le
    linarith
  · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hgt : (3 : ℝ) < (k : ℝ) * Real.pi := by nlinarith
    linarith

/-- Real-analytic continuous solution family on `(ℂ, +)` (modeled via `Multiplicative ℂ`) with
`σ z = 2 * z` (`Papers.arxiv_2210_09939.complexDoubleAut`) and `μ = 1`: for any `α ≠ 0` and
`a, b : ℂ`, `f (ofAdd z) = α * exp (a * z + b * starRingEnd ℂ z)` and
`g (ofAdd z) = (exp (a * z + b * starRingEnd ℂ z) + exp (2 * (a * z + b * starRingEnd ℂ z))) / 2`
form a nonzero continuous solution of `Papers.arxiv_2210_09939.IsWilsonVariant`. -/
theorem erratum2_repaired_solution_family {f g : Multiplicative ℂ → ℂ} {α a b : ℂ} (hα : α ≠ 0)
    (hf : ∀ z : ℂ, f (Multiplicative.ofAdd z) =
      α * Complex.exp (a * z + b * starRingEnd ℂ z))
    (hg : ∀ z : ℂ, g (Multiplicative.ofAdd z) =
      (Complex.exp (a * z + b * starRingEnd ℂ z) +
        Complex.exp (2 * (a * z + b * starRingEnd ℂ z))) / 2) :
    Continuous f ∧
    Continuous g ∧
    f ≠ 0 ∧
    g ≠ 0 ∧
    IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g ∧
    ∀ z w : ℂ,
      f (Multiplicative.ofAdd (z + w)) + f (Multiplicative.ofAdd (z + 2 * w)) =
        2 * f (Multiplicative.ofAdd z) * g (Multiplicative.ofAdd w) := by
  have hcont_f : Continuous f := by
    rw [continuous_multiplicativeℂ_iff]
    have hfun : (fun z : ℂ ↦ f (Multiplicative.ofAdd z)) =
        fun z : ℂ ↦ α * Complex.exp (a * z + b * starRingEnd ℂ z) := funext hf
    rw [hfun]
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_id).add (continuous_const.mul Complex.continuous_conj)))
  have hcont_g : Continuous g := by
    rw [continuous_multiplicativeℂ_iff]
    have hfun : (fun z : ℂ ↦ g (Multiplicative.ofAdd z)) =
        fun z : ℂ ↦ (Complex.exp (a * z + b * starRingEnd ℂ z) +
          Complex.exp (2 * (a * z + b * starRingEnd ℂ z))) / 2 := funext hg
    rw [hfun]
    have hlin : Continuous (fun z : ℂ ↦ a * z + b * starRingEnd ℂ z) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul Complex.continuous_conj)
    exact ((Complex.continuous_exp.comp hlin).add
      (Complex.continuous_exp.comp (continuous_const.mul hlin))).div_const 2
  have hf_ne : f ≠ 0 := by
    intro h0
    have hz := congrFun h0 (Multiplicative.ofAdd 0)
    rw [hf 0] at hz
    simp only [mul_zero, map_zero, add_zero, Complex.exp_zero, mul_one, Pi.zero_apply] at hz
    exact hα hz
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrFun h0 (Multiplicative.ofAdd 0)
    rw [hg 0] at hz
    simp only [mul_zero, map_zero, add_zero, Complex.exp_zero, Pi.zero_apply] at hz
    norm_num at hz
  have hadd_eq : ∀ z w : ℂ,
      f (Multiplicative.ofAdd (z + w)) + f (Multiplicative.ofAdd (z + 2 * w)) =
        2 * f (Multiplicative.ofAdd z) * g (Multiplicative.ofAdd w) := by
    intro z w
    rw [hf (z + w), hf (z + 2 * w), hf z, hg w]
    have h1 : a * (z + w) + b * starRingEnd ℂ (z + w) =
        (a * z + b * starRingEnd ℂ z) + (a * w + b * starRingEnd ℂ w) := by
      rw [map_add]
      ring
    have h2 : a * (z + 2 * w) + b * starRingEnd ℂ (z + 2 * w) =
        (a * z + b * starRingEnd ℂ z) + 2 * (a * w + b * starRingEnd ℂ w) := by
      rw [map_add, map_mul, map_ofNat]
      ring
    have hexp1 : Complex.exp (a * (z + w) + b * starRingEnd ℂ (z + w)) =
        Complex.exp (a * z + b * starRingEnd ℂ z) * Complex.exp (a * w + b * starRingEnd ℂ w) := by
      rw [h1, Complex.exp_add]
    have hexp2 : Complex.exp (a * (z + 2 * w) + b * starRingEnd ℂ (z + 2 * w)) =
        Complex.exp (a * z + b * starRingEnd ℂ z) *
          Complex.exp (2 * (a * w + b * starRingEnd ℂ w)) := by
      rw [h2, Complex.exp_add]
    rw [hexp1, hexp2]
    ring
  have hwilson : IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) f g := by
    rw [isWilsonVariant_iff]
    intro x y
    have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
    have hy : y = Multiplicative.ofAdd (Multiplicative.toAdd y) := (ofAdd_toAdd y).symm
    have hμ : (1 : Multiplicative ℂ →ₙ* ℂ) y = 1 := rfl
    rw [hμ, one_mul]
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    rw [complexDoubleAut_apply, ← ofAdd_add, ← ofAdd_add, add_comm (2 * Multiplicative.toAdd y)]
    exact hadd_eq (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  exact ⟨hcont_f, hcont_g, hf_ne, hg_ne, hwilson, hadd_eq⟩

/-- Counterexample showing that continuous characters on `(ℂ, +)` are not restricted to
holomorphic exponentials: `Papers.arxiv_2210_09939.conjExpChar` (`z ↦ exp (starRingEnd ℂ z)`)
is continuous, multiplicative, and nonzero on `Multiplicative ℂ`, yet is not of the form
`z ↦ Complex.exp (a * z)` for any `a : ℂ`. -/
theorem erratum2_character_counterexample :
    Continuous conjExpChar ∧
    IsMultiplicative conjExpChar ∧
    conjExpChar ≠ 0 ∧
    ¬ ∃ a : ℂ, ∀ z : ℂ, conjExpChar (Multiplicative.ofAdd z) = Complex.exp (a * z) := by
  have hcont : Continuous conjExpChar := by
    rw [continuous_multiplicativeℂ_iff]
    exact Complex.continuous_exp.comp Complex.continuous_conj
  have hmul : IsMultiplicative conjExpChar := by
    rw [isMultiplicative_multiplicativeℂ_iff]
    intro z w
    simp only [conjExpChar_ofAdd, map_add, Complex.exp_add]
  have hne : conjExpChar ≠ 0 := by
    intro h0
    have h := congrFun h0 (Multiplicative.ofAdd 0)
    simp only [conjExpChar_ofAdd, map_zero, Complex.exp_zero, Pi.zero_apply] at h
    exact one_ne_zero h
  have hnot : ¬ ∃ a : ℂ, ∀ z : ℂ, conjExpChar (Multiplicative.ofAdd z) = Complex.exp (a * z) := by
    rintro ⟨a, ha⟩
    apply not_exists_mul_cexp_eq_cexp_conj
    refine ⟨1, a, one_ne_zero, fun z ↦ ?_⟩
    simpa only [conjExpChar_ofAdd, one_mul] using ha z
  exact ⟨hcont, hmul, hne, hnot⟩

/-- Counterexample showing that nonzero continuous solutions on `(ℂ, +)` under
`Papers.arxiv_2210_09939.complexDoubleAut` and `μ = 1` are not restricted to holomorphic
exponentials:
`(Papers.arxiv_2210_09939.conjExpChar, Papers.arxiv_2210_09939.conjExpMean)` is a continuous
nonzero solution of `Papers.arxiv_2210_09939.IsWilsonVariant complexDoubleAut 1` (equivalently
`f (z + w) + f (z + 2 * w) = 2 * f z * g w`), yet `Papers.arxiv_2210_09939.conjExpChar` is not
of the form `z ↦ α * Complex.exp (a * z)` for any `α ≠ 0` and `a : ℂ`. -/
theorem erratum2_solution_counterexample :
    Continuous conjExpChar ∧
    Continuous conjExpMean ∧
    conjExpChar ≠ 0 ∧
    conjExpMean ≠ 0 ∧
    IsWilsonVariant complexDoubleAut (1 : Multiplicative ℂ →ₙ* ℂ) conjExpChar conjExpMean ∧
    (∀ z w : ℂ,
      conjExpChar (Multiplicative.ofAdd (z + w)) +
        conjExpChar (Multiplicative.ofAdd (z + 2 * w)) =
        2 * conjExpChar (Multiplicative.ofAdd z) * conjExpMean (Multiplicative.ofAdd w)) ∧
    ¬ ∃ α a : ℂ, α ≠ 0 ∧
      ∀ z : ℂ, conjExpChar (Multiplicative.ofAdd z) = α * Complex.exp (a * z) := by
  have hfam := erratum2_repaired_solution_family (f := conjExpChar) (g := conjExpMean)
    (α := 1) (a := 0) (b := 1) one_ne_zero
    (fun z ↦ by simp)
    (fun z ↦ by simp)
  exact ⟨hfam.1, hfam.2.1, hfam.2.2.1, hfam.2.2.2.1, hfam.2.2.2.2.1, hfam.2.2.2.2.2,
    not_exists_mul_cexp_eq_cexp_conj⟩

/-- Repaired continuous-character classification on `(ℂ, +)` (via `Multiplicative ℂ`), linked
directly to `Papers.arxiv_2210_09939.multiplicativeℂ_isMultiplicative_iff_of_continuous`: a
nonzero continuous map `χ : Multiplicative ℂ → ℂ` is multiplicative if and only if
`χ (Multiplicative.ofAdd z) = Complex.exp (a * z + b * starRingEnd ℂ z)` for some `a, b : ℂ`. -/
theorem erratum2_repaired_character {χ : Multiplicative ℂ → ℂ}
    (hcont : Continuous χ) (hne : χ ≠ 0) :
    IsMultiplicative χ ↔
      ∃ a b : ℂ, ∀ z : ℂ,
        χ (Multiplicative.ofAdd z) = Complex.exp (a * z + b * starRingEnd ℂ z) :=
  multiplicativeℂ_isMultiplicative_iff_of_continuous hcont hne

end Erratum2

end Papers.arxiv_2210_09939
