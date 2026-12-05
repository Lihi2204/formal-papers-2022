module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Subcube Restrictions, and Bent Functions on Boolean Hypercubes

This module formalizes the analytic preliminaries, directional influences, spectral sampling,
subcube restrictions, and bent Boolean functions for $f : \mathbb{F}_2^n \to \{1, -1\}$ from
`arXiv:2209.03573v1` (*Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas
Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.IsBoolPM`, `Papers.arxiv_2209_03573.allOnesVec`,
  `Papers.arxiv_2209_03573.HasDiamLE`, `Papers.arxiv_2209_03573.mem_hammingBall_zero_iff`,
  `Papers.arxiv_2209_03573.hammingBall_mono`: Boolean $\{1, -1\}$-valuedness and Hamming
  geometry on `I → ZMod 2` using `TauCeti.hammingBall`.
- `Papers.arxiv_2209_03573.complexInner`, `Papers.arxiv_2209_03573.complexConv`,
  `Papers.arxiv_2209_03573.fourierChar`, `Papers.arxiv_2209_03573.fourierCoeff`,
  `Papers.arxiv_2209_03573.boolConv`: normalized inner products, Walsh–Fourier characters and
  coefficients, inversion, Plancherel/Parseval identities, and normalized convolution.
- `Papers.arxiv_2209_03573.dirInfluence`, `Papers.arxiv_2209_03573.spectralMass`,
  `Papers.arxiv_2209_03573.spectralSamplePMF`: directional influences, autocorrelation identity,
  and spectral sample probability mass function.
- `Papers.arxiv_2209_03573.subcubeCombine`, `Papers.arxiv_2209_03573.subcubeLinearEquiv`,
  `Papers.arxiv_2209_03573.subcube`, `Papers.arxiv_2209_03573.restrictSubcube`: coordinate
  splitting, subcubes, and subcube restrictions.
- `Papers.arxiv_2209_03573.IsBent`, `Papers.arxiv_2209_03573.isBent_iff_boolConv_self`,
  `Papers.arxiv_2209_03573.isBent_iff_isBentFunction`,
  `Papers.arxiv_2209_03573.innerProdBool`: bent functions, self-convolution characterization,
  bridge to `BooleanFunction.IsBentFunction`, and the inner-product bent family.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{sec defns}` (L124–151): `IsBoolPM`, `allOnesVec`, `HasDiamLE`,
  `mem_hammingBall_zero_iff`, `hammingBall_mono`, `complexInner`, `complexConv`, `fourierChar`,
  `fourierCoeff`, `sum_fourierCoeff_mul_fourierChar`, `sum_fourierCoeff_sq`, `boolConv`,
  `fourierCoeff_boolConv`.
- `\label{defn directional influence}` (L154–160) and
  `\label{lem influence is autocorrellation is average value of derivative}` (L676–691):
  `dirInfluence`, `IsBoolPM.boolConv_self_eq_one_sub_two_dirInfluence`.
- `\label{defn spectral sample}` (L168–173): `spectralMass`, `spectralSamplePMF`.
- `\label{defn restrictions}` and `\label{figure subcube examples}` (L176–227): `subcubeCombine`,
  `subcubeLinearEquiv`, `subcube`, `restrictSubcube`, `card_subcube_fig1_blue`,
  `card_subcube_fig1_red`.
- `\label{defn bent function}`, and
  `\label{ex inner product fn}` (L361–392): `IsBent`, `IsBent.boolConv_self`,
  `isBent_iff_boolConv_self`, `isBent_iff_isBentFunction`, `innerProdBool`,
  `fourierCoeff_innerProdBool`, `isBent_innerProdBool`.

## Formalization Notes

None in this module (note that `|fourierCoeff (innerProdBool m) 0| < 1 / 2` holds for `2 ≤ m`, i.e.
even dimension `2 * m ≥ 4`, whereas at `m = 1` its value is `1 / 2`).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators ENNReal

@[simp] theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Sign-character multiplicativity `(-1)^(a + b).val = (-1)^a.val * (-1)^b.val` on `ZMod 2`. -/
theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Pointwise self-addition `x + x = 0` in `I → ZMod 2`. -/
@[simp] theorem pi_zmod2_add_self {I : Type*} (x : I → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

/-- Subtraction agrees with addition in `I → ZMod 2`. -/
theorem pi_zmod2_sub_eq_add {I : Type*} (x y : I → ZMod 2) : x - y = x + y :=
  funext fun i ↦ zmod2_sub_eq_add (x i) (y i)

/-- In `I → ZMod 2`, `x + y = 0` holds iff `x = y`. -/
theorem pi_zmod2_add_eq_zero_iff {I : Type*} {x y : I → ZMod 2} : x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ pi_zmod2_add_self x⟩
  have hi : x i + y i = 0 := congrFun h i
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;> simp_all

/-! ### 1. Boolean ±1 Functions, Hamming Geometry, Characters, Fourier & Convolution -/

/-- Predicate asserting that a real-valued function on `I → ZMod 2` takes values in `{1, -1}`. -/
def IsBoolPM {I : Type*} (f : (I → ZMod 2) → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1
theorem isBoolPM_def {I : Type*} (f : (I → ZMod 2) → ℝ) :
    IsBoolPM f = ∀ x, f x = 1 ∨ f x = -1 := by rfl
@[simp, grind =] theorem isBoolPM_iff {I : Type*} {f : (I → ZMod 2) → ℝ} :
    IsBoolPM f ↔ ∀ x, f x = 1 ∨ f x = -1 := by exact Iff.rfl

/-- Pointwise square `(f x)^2 = 1` for a `{1, -1}`-valued function. -/
theorem IsBoolPM.sq_eq_one {I : Type*} {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (x : I → ZMod 2) : (f x) ^ 2 = 1 := by rcases hf x with h | h <;> simp [h]

/-- Pointwise self-product `f x * f x = 1` for a `{1, -1}`-valued function. -/
theorem IsBoolPM.mul_self {I : Type*} {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (x : I → ZMod 2) : f x * f x = 1 := by simpa [sq] using hf.sq_eq_one x

/-- Pointwise absolute value `|f x| = 1` for a `{1, -1}`-valued function. -/
theorem IsBoolPM.abs_eq_one {I : Type*} {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (x : I → ZMod 2) : |f x| = 1 := by rcases hf x with h | h <;> simp [h]

/-- The constant function `1` is `{1, -1}`-valued. -/
theorem isBoolPM_const_one {I : Type*} : IsBoolPM (fun _ : I → ZMod 2 ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- The constant function `-1` is `{1, -1}`-valued. -/
theorem isBoolPM_const_neg_one {I : Type*} : IsBoolPM (fun _ : I → ZMod 2 ↦ (-1 : ℝ)) :=
  fun _ ↦ Or.inr rfl

/-- Negation preserves `{1, -1}`-valuedness. -/
theorem IsBoolPM.neg {I : Type*} {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f) : IsBoolPM (-f) :=
  fun x ↦ by rcases hf x with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

/-- Precomposition preserves `{1, -1}`-valuedness. -/
theorem IsBoolPM.comp {I J : Type*} {f : (J → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (g : (I → ZMod 2) → (J → ZMod 2)) : IsBoolPM (f ∘ g) := fun x ↦ hf (g x)

/-- The all-ones vector in `I → ZMod 2`. -/
def allOnesVec (I : Type*) : I → ZMod 2 := fun _ ↦ 1
theorem allOnesVec_def (I : Type*) : allOnesVec I = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem allOnesVec_apply {I : Type*} (i : I) : allOnesVec I i = 1 := by rfl
@[simp] theorem hammingNorm_allOnesVec (I : Type*) [Fintype I] :
    hammingNorm (allOnesVec I) = Fintype.card I := by simp [hammingNorm]

/-- Predicate asserting that `S ⊆ I → ZMod 2` has Hamming diameter at most `k`. -/
def HasDiamLE {I : Type*} [Fintype I] (k : ℕ) (S : Set (I → ZMod 2)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → hammingDist x y ≤ k
theorem hasDiamLE_def {I : Type*} [Fintype I] (k : ℕ) (S : Set (I → ZMod 2)) :
    HasDiamLE k S = ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → hammingDist x y ≤ k := by rfl
@[simp, grind =] theorem hasDiamLE_iff {I : Type*} [Fintype I] {k : ℕ} {S : Set (I → ZMod 2)} :
    HasDiamLE k S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → hammingDist x y ≤ k := by exact Iff.rfl

/-- Monotonicity of `HasDiamLE` in the diameter bound. -/
theorem HasDiamLE.mono {I : Type*} [Fintype I] {k₁ k₂ : ℕ} {S : Set (I → ZMod 2)}
    (h : HasDiamLE k₁ S) (hk : k₁ ≤ k₂) : HasDiamLE k₂ S := fun _ hx _ hy ↦ (h hx hy).trans hk

/-- Anti-monotonicity of `HasDiamLE` under subset inclusion. -/
theorem HasDiamLE.subset {I : Type*} [Fintype I] {k : ℕ} {S T : Set (I → ZMod 2)}
    (h : HasDiamLE k T) (hST : S ⊆ T) : HasDiamLE k S := fun _ hx _ hy ↦ h (hST hx) (hST hy)

/-- Membership in `TauCeti.hammingBall 0 d` is equivalent to `hammingNorm y ≤ d`. -/
theorem mem_hammingBall_zero_iff {I : Type*} [Fintype I] {d : ℕ} {y : I → ZMod 2} :
    y ∈ TauCeti.hammingBall 0 d ↔ hammingNorm y ≤ d := by simp [hammingDist_zero_left]

/-- Monotonicity of `TauCeti.hammingBall` in the radius. -/
theorem hammingBall_mono {I : Type*} [Fintype I] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x : I → ZMod 2) : TauCeti.hammingBall x d₁ ⊆ TauCeti.hammingBall x d₂ :=
  fun _ hy ↦ TauCeti.mem_hammingBall.mpr ((TauCeti.mem_hammingBall.mp hy).trans hd)

/-- Normalized uniform inner product
$\langle f, g \rangle = \mathbb{E}_x [f(x)\overline{g(x)}]$. -/
noncomputable def complexInner {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → ZMod 2) → ℂ) : ℂ := 𝔼 x : I → ZMod 2, f x * starRingEnd ℂ (g x)
theorem complexInner_def {I : Type*} [Fintype I] [DecidableEq I] :
    @complexInner I _ _ = fun f g ↦ 𝔼 x : I → ZMod 2, f x * starRingEnd ℂ (g x) := by rfl
@[simp, grind =] theorem complexInner_apply {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → ZMod 2) → ℂ) : complexInner f g = 𝔼 x : I → ZMod 2, f x * starRingEnd ℂ (g x) :=
  by rfl

/-- Normalized complex convolution $(g * h)(x) = \mathbb{E}_y [g(x + y)\overline{h(y)}]$. -/
noncomputable def complexConv {I : Type*} [Fintype I] [DecidableEq I]
    (g h : (I → ZMod 2) → ℂ) (x : I → ZMod 2) : ℂ :=
  𝔼 y : I → ZMod 2, g (x + y) * starRingEnd ℂ (h y)
theorem complexConv_def {I : Type*} [Fintype I] [DecidableEq I] (g h : (I → ZMod 2) → ℂ) :
    complexConv g h = fun x ↦ 𝔼 y : I → ZMod 2, g (x + y) * starRingEnd ℂ (h y) := by rfl
@[simp, grind =] theorem complexConv_apply {I : Type*} [Fintype I] [DecidableEq I]
    (g h : (I → ZMod 2) → ℂ) (x : I → ZMod 2) :
    complexConv g h x = 𝔼 y : I → ZMod 2, g (x + y) * starRingEnd ℂ (h y) := by rfl

/-- Real Walsh–Fourier character $\chi_\gamma(x) = (-1)^{\gamma \cdot x}$ on `I → ZMod 2`. -/
def fourierChar {I : Type*} [Fintype I] (γ x : I → ZMod 2) : ℝ := (-1 : ℝ) ^ (γ ⬝ᵥ x).val
theorem fourierChar_def {I : Type*} [Fintype I] :
    @fourierChar I _ = fun γ x ↦ (-1 : ℝ) ^ (γ ⬝ᵥ x).val := by rfl
@[grind =] theorem fourierChar_apply {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    fourierChar γ x = (-1 : ℝ) ^ (γ ⬝ᵥ x).val := by rfl
@[simp] theorem fourierChar_zero_left {I : Type*} [Fintype I] (x : I → ZMod 2) :
    fourierChar 0 x = 1 := by simp [fourierChar]
@[simp] theorem fourierChar_zero_right {I : Type*} [Fintype I] (γ : I → ZMod 2) :
    fourierChar γ 0 = 1 := by simp [fourierChar]

/-- Symmetry `fourierChar γ x = fourierChar x γ`. -/
theorem fourierChar_comm {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    fourierChar γ x = fourierChar x γ := by simp [fourierChar, dotProduct_comm]

/-- Character multiplicativity in the frequency argument. -/
theorem fourierChar_add_left {I : Type*} [Fintype I] (γ₁ γ₂ x : I → ZMod 2) :
    fourierChar (γ₁ + γ₂) x = fourierChar γ₁ x * fourierChar γ₂ x := by
  simp only [fourierChar_apply, add_dotProduct, neg_one_pow_zmod2_add]

/-- Character multiplicativity in the spatial argument. -/
theorem fourierChar_add_right {I : Type*} [Fintype I] (γ x y : I → ZMod 2) :
    fourierChar γ (x + y) = fourierChar γ x * fourierChar γ y := by
  simp only [fourierChar_apply, dotProduct_add, neg_one_pow_zmod2_add]

/-- Subtraction multiplicativity in the frequency argument. -/
theorem fourierChar_sub_left {I : Type*} [Fintype I] (γ₁ γ₂ x : I → ZMod 2) :
    fourierChar (γ₁ - γ₂) x = fourierChar γ₁ x * fourierChar γ₂ x := by
  rw [pi_zmod2_sub_eq_add, fourierChar_add_left]

/-- Subtraction multiplicativity in the spatial argument. -/
theorem fourierChar_sub_right {I : Type*} [Fintype I] (γ x y : I → ZMod 2) :
    fourierChar γ (x - y) = fourierChar γ x * fourierChar γ y := by
  rw [pi_zmod2_sub_eq_add, fourierChar_add_right]

@[simp] theorem fourierChar_mul_self {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    fourierChar γ x * fourierChar γ x = 1 := by
  rw [← fourierChar_add_right, pi_zmod2_add_self, fourierChar_zero_right]
@[simp] theorem fourierChar_sq {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    (fourierChar γ x) ^ 2 = 1 := by rw [sq, fourierChar_mul_self]

/-- Every Walsh–Fourier character is `{1, -1}`-valued. -/
theorem isBoolPM_fourierChar {I : Type*} [Fintype I] (γ : I → ZMod 2) :
    IsBoolPM (fourierChar γ) := fun x ↦ by
  rw [fourierChar_apply]; rcases zmod2_eq_zero_or_one (γ ⬝ᵥ x) with h | h <;> simp [h]

@[simp] theorem abs_fourierChar {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    |fourierChar γ x| = 1 := (isBoolPM_fourierChar γ).abs_eq_one x

/-- Coordinatewise product decomposition of `fourierChar γ x`. -/
theorem fourierChar_eq_prod {I : Type*} [Fintype I] (γ x : I → ZMod 2) :
    fourierChar γ x = ∏ i : I, (-1 : ℝ) ^ (γ i * x i).val := by
  classical
  rw [fourierChar_apply, dotProduct]
  refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
  rw [Finset.sum_insert hi, neg_one_pow_zmod2_add, ih, Finset.prod_insert hi]

section FourierExpect
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniform expectation of `fourierChar γ` equals `1` if `γ = 0` and `0` otherwise. -/
theorem expect_fourierChar (γ : I → ZMod 2) :
    (𝔼 x : I → ZMod 2, fourierChar γ x) = if γ = 0 then 1 else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hγ; simp only [Pi.zero_apply] at hi₀
    have hi1 : γ i₀ = 1 := (zmod2_eq_zero_or_one (γ i₀)).resolve_left hi₀
    have hv : fourierChar γ (Pi.single i₀ 1) = -1 := by
      rw [fourierChar_apply, dotProduct_single, mul_one, hi1]; norm_num
    have hshift : (𝔼 x : I → ZMod 2, fourierChar γ x) = -(𝔼 x : I → ZMod 2, fourierChar γ x) := by
      nth_rw 1 [← Fintype.expect_equiv (Equiv.addRight (Pi.single i₀ 1)) _ _ fun _ ↦ rfl]
      rw [← Finset.expect_neg_distrib]; congr 1; ext x; dsimp
      rw [fourierChar_add_right, hv, mul_neg_one]
    linarith

/-- Orthonormality of Walsh–Fourier characters under uniform expectation. -/
theorem expect_fourierChar_mul (γ δ : I → ZMod 2) :
    (𝔼 x : I → ZMod 2, fourierChar γ x * fourierChar δ x) = if γ = δ then 1 else 0 := by
  simp_rw [← fourierChar_add_left]; rw [expect_fourierChar]; simp only [pi_zmod2_add_eq_zero_iff]

/-- Real Walsh–Fourier coefficient $\widehat{f}(\gamma) = \mathbb{E}_x [f(x)\chi_\gamma(x)]$. -/
noncomputable def fourierCoeff (f : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) : ℝ :=
  𝔼 x : I → ZMod 2, f x * fourierChar γ x
theorem fourierCoeff_def (f : (I → ZMod 2) → ℝ) :
    fourierCoeff f = fun γ ↦ 𝔼 x : I → ZMod 2, f x * fourierChar γ x := by rfl
@[simp, grind =] theorem fourierCoeff_apply (f : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff f γ = 𝔼 x : I → ZMod 2, f x * fourierChar γ x := by rfl

/-- Zero-frequency Walsh–Fourier coefficient equals the uniform expectation of `f`. -/
theorem fourierCoeff_zero_right (f : (I → ZMod 2) → ℝ) :
    fourierCoeff f 0 = 𝔼 x : I → ZMod 2, f x := by simp

/-- Walsh–Fourier coefficients of a character `fourierChar δ`. -/
theorem fourierCoeff_fourierChar (δ γ : I → ZMod 2) :
    fourierCoeff (fourierChar δ) γ = if δ = γ then 1 else 0 := by
  rw [fourierCoeff_apply, expect_fourierChar_mul]

/-- Additivity of `fourierCoeff`. -/
theorem fourierCoeff_add (f g : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff (f + g) γ = fourierCoeff f γ + fourierCoeff g γ := by
  simp_rw [fourierCoeff_apply, Pi.add_apply, add_mul, Finset.expect_add_distrib]

/-- Subtraction linearity of `fourierCoeff`. -/
theorem fourierCoeff_sub (f g : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff (f - g) γ = fourierCoeff f γ - fourierCoeff g γ := by
  simp_rw [fourierCoeff_apply, Pi.sub_apply, sub_mul, Finset.expect_sub_distrib]

/-- Scalar homogeneity of `fourierCoeff`. -/
theorem fourierCoeff_smul (c : ℝ) (f : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff (c • f) γ = c * fourierCoeff f γ := by
  simp_rw [fourierCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_expect]

/-- Negation linearity of `fourierCoeff`. -/
theorem fourierCoeff_neg (f : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff (-f) γ = -fourierCoeff f γ := by
  simp_rw [fourierCoeff_apply, Pi.neg_apply, neg_mul, Finset.expect_neg_distrib]

/-- Every Walsh–Fourier coefficient of a `{1, -1}`-valued function has magnitude at most `1`. -/
theorem IsBoolPM.abs_fourierCoeff_le_one {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (γ : I → ZMod 2) : |fourierCoeff f γ| ≤ 1 := by
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card]
  have hpos : (0 : ℝ) < Fintype.card (I → ZMod 2) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, hf.abs_eq_one])

private lemma sum_fourierChar_mul_right (x y : I → ZMod 2) :
    (∑ γ : I → ZMod 2, fourierChar γ x * fourierChar γ y) =
      if y = x then (Fintype.card (I → ZMod 2) : ℝ) else 0 := by
  have h1 : (∑ γ : I → ZMod 2, fourierChar γ x * fourierChar γ y) =
      (Fintype.card (I → ZMod 2) : ℝ) * 𝔼 γ : I → ZMod 2, fourierChar (y + x) γ := by
    rw [Fintype.card_mul_expect]; exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [fourierChar_comm γ x, fourierChar_comm γ y, mul_comm, fourierChar_add_left]
  rw [h1, expect_fourierChar]; simp only [pi_zmod2_add_eq_zero_iff]; split_ifs <;> ring

/-- Walsh–Fourier inversion formula on `I → ZMod 2`. -/
theorem sum_fourierCoeff_mul_fourierChar (f : (I → ZMod 2) → ℝ) (x : I → ZMod 2) :
    ∑ γ : I → ZMod 2, fourierCoeff f γ * fourierChar γ x = f x := by
  have hne : (Fintype.card (I → ZMod 2) : ℝ) ≠ 0 := by positivity
  simp_rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : I → ZMod 2,
      (∑ γ : I → ZMod 2, f y * fourierChar γ y * fourierChar γ x) =
        if x = y then f y * (Fintype.card (I → ZMod 2) : ℝ) else 0 := fun y ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_fourierChar_mul_right y x]; split_ifs <;> ring
  simp_rw [hinner, Finset.sum_ite_eq Finset.univ x,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ x)).elim]
  exact mul_div_cancel_right₀ (f x) hne

/-- Plancherel identity on `I → ZMod 2`. -/
theorem sum_fourierCoeff_mul (f g : (I → ZMod 2) → ℝ) :
    ∑ γ : I → ZMod 2, fourierCoeff f γ * fourierCoeff g γ = 𝔼 x : I → ZMod 2, f x * g x := by
  simp_rw [fourierCoeff_apply g, Finset.mul_expect, Fintype.expect_eq_sum_div_card,
    ← Finset.sum_div]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc ∑ γ : I → ZMod 2, fourierCoeff f γ * (g x * fourierChar γ x)
      = (∑ γ : I → ZMod 2, fourierCoeff f γ * fourierChar γ x) * g x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = f x * g x := by rw [sum_fourierCoeff_mul_fourierChar]

/-- Parseval identity on `I → ZMod 2`. -/
theorem sum_fourierCoeff_sq (f : (I → ZMod 2) → ℝ) :
    ∑ γ : I → ZMod 2, (fourierCoeff f γ) ^ 2 = 𝔼 x : I → ZMod 2, (f x) ^ 2 := by
  simpa [sq] using sum_fourierCoeff_mul f f

/-- Parseval identity for `{1, -1}`-valued functions: total squared Fourier weight equals `1`. -/
theorem IsBoolPM.sum_fourierCoeff_sq {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f) :
    ∑ γ : I → ZMod 2, (fourierCoeff f γ) ^ 2 = 1 := by
  rw [Papers.arxiv_2209_03573.sum_fourierCoeff_sq]; simp_rw [hf.sq_eq_one, Fintype.expect_one]

/-- Real normalized convolution $(f * g)(x) = \mathbb{E}_y [f(x + y) g(y)]$ on `I → ZMod 2`. -/
noncomputable def boolConv (f g : (I → ZMod 2) → ℝ) (x : I → ZMod 2) : ℝ :=
  𝔼 y : I → ZMod 2, f (x + y) * g y
theorem boolConv_def (f g : (I → ZMod 2) → ℝ) :
    boolConv f g = fun x ↦ 𝔼 y : I → ZMod 2, f (x + y) * g y := by rfl
@[simp, grind =] theorem boolConv_apply (f g : (I → ZMod 2) → ℝ) (x : I → ZMod 2) :
    boolConv f g x = 𝔼 y : I → ZMod 2, f (x + y) * g y := by rfl

/-- Commutativity of `boolConv`. -/
theorem boolConv_comm (f g : (I → ZMod 2) → ℝ) (x : I → ZMod 2) :
    boolConv f g x = boolConv g f x := by
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
  have hxy : x + (x + y) = y := by rw [← add_assoc, pi_zmod2_add_self, zero_add]
  simp [hxy, mul_comm]

/-- Self-convolution at `0` equals `1` for `{1, -1}`-valued functions. -/
theorem IsBoolPM.boolConv_self_zero {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f) :
    boolConv f f 0 = 1 := by simp_rw [boolConv_apply, zero_add, hf.mul_self, Fintype.expect_one]

/-- Convolution theorem on `I → ZMod 2`: Fourier coefficients of `boolConv f g` multiply. -/
theorem fourierCoeff_boolConv (f g : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    fourierCoeff (boolConv f g) γ = fourierCoeff f γ * fourierCoeff g γ := by
  rw [fourierCoeff_apply]; simp_rw [boolConv_apply, Finset.expect_mul]
  rw [← Finset.expect_product' (Finset.univ : Finset (I → ZMod 2)) Finset.univ,
    Finset.univ_product_univ, ← Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun _ ↦ rfl]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [← Finset.univ_product_univ,
    Finset.expect_product' (Finset.univ : Finset (I → ZMod 2)) Finset.univ
      (fun y x ↦ f (x + y) * g y * fourierChar γ x)]
  calc 𝔼 y : I → ZMod 2, 𝔼 x : I → ZMod 2, f (x + y) * g y * fourierChar γ x
      = 𝔼 y : I → ZMod 2, (𝔼 x : I → ZMod 2, f (x + y) * fourierChar γ (x + y)) *
          (g y * fourierChar γ y) := by
        congr 1; ext y; rw [Finset.expect_mul]; congr 1; ext x
        have hx : x + y + y = x := by rw [add_assoc, pi_zmod2_add_self, add_zero]
        nth_rw 2 [← hx]; rw [fourierChar_add_right]; ring
    _ = fourierCoeff f γ * fourierCoeff g γ := by
        have hshift : ∀ y : I → ZMod 2,
            (𝔼 x : I → ZMod 2, f (x + y) * fourierChar γ (x + y)) = fourierCoeff f γ := fun y ↦
          Fintype.expect_equiv (Equiv.addRight y)
            (fun x ↦ f (x + y) * fourierChar γ (x + y)) (fun x ↦ f x * fourierChar γ x)
            (fun _ ↦ rfl)
        simp_rw [hshift, ← Finset.mul_expect]; rfl

/-- Walsh–Fourier expansion of `boolConv f g`. -/
theorem boolConv_eq_sum_fourierCoeff (f g : (I → ZMod 2) → ℝ) (x : I → ZMod 2) :
    boolConv f g x = ∑ γ : I → ZMod 2, fourierCoeff f γ * fourierCoeff g γ * fourierChar γ x := by
  rw [← sum_fourierCoeff_mul_fourierChar (boolConv f g) x]; simp_rw [fourierCoeff_boolConv]

/-- Walsh–Fourier expansion of the self-convolution `boolConv f f`. -/
theorem boolConv_self_eq_sum_fourierCoeff_sq (f : (I → ZMod 2) → ℝ) (x : I → ZMod 2) :
    boolConv f f x = ∑ γ : I → ZMod 2, (fourierCoeff f γ) ^ 2 * fourierChar γ x := by
  simp_rw [sq, ← boolConv_eq_sum_fourierCoeff]

/-! ### 2. Directional Influences & Spectral Sampling -/

/-- Directional $\gamma$-influence
$\mathrm{Inf}_\gamma[f] = \mathbb{P}_x[f(x) \neq f(x+\gamma)]$. -/
noncomputable def dirInfluence (γ : I → ZMod 2) (f : (I → ZMod 2) → ℝ) : ℝ := by
  classical exact 𝔼 x : I → ZMod 2, if f x ≠ f (x + γ) then (1 : ℝ) else 0
theorem dirInfluence_def (γ : I → ZMod 2) (f : (I → ZMod 2) → ℝ) : dirInfluence γ f =
      (by classical exact 𝔼 x : I → ZMod 2, if f x ≠ f (x + γ) then (1 : ℝ) else 0) := by rfl

/-- Cardinality-ratio representation of `dirInfluence γ f`. -/
theorem dirInfluence_eq_card_div (γ : I → ZMod 2) (f : (I → ZMod 2) → ℝ) :
    dirInfluence γ f = ((@Finset.filter (I → ZMod 2) (fun x ↦ f x ≠ f (x + γ))
      (Classical.decPred _) Finset.univ).card : ℝ) / (2 : ℝ) ^ Fintype.card I := by
  classical rw [dirInfluence_def, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  congr 1
  · congr 1; congr 1; ext x; simp
  · simp [ZMod.card]

@[simp] theorem dirInfluence_zero (f : (I → ZMod 2) → ℝ) : dirInfluence 0 f = 0 := by
  classical simp [dirInfluence_def]

/-- Nonnegativity `0 ≤ dirInfluence γ f`. -/
theorem dirInfluence_nonneg (γ : I → ZMod 2) (f : (I → ZMod 2) → ℝ) : 0 ≤ dirInfluence γ f := by
  classical rw [dirInfluence_def]; exact Finset.expect_nonneg fun x _ ↦ by split_ifs <;> norm_num

/-- Upper bound `dirInfluence γ f ≤ 1`. -/
theorem dirInfluence_le_one (γ : I → ZMod 2) (f : (I → ZMod 2) → ℝ) : dirInfluence γ f ≤ 1 := by
  classical rw [dirInfluence_def, ← Fintype.expect_one (ι := I → ZMod 2) (M := ℝ)]
  exact Finset.expect_le_expect fun x _ ↦ by split_ifs <;> norm_num

/-- Directional influence of a Walsh–Fourier character `fourierChar δ`. -/
theorem dirInfluence_fourierChar (γ δ : I → ZMod 2) :
    dirInfluence γ (fourierChar δ) = if δ ⬝ᵥ γ = 0 then 0 else 1 := by
  classical rw [dirInfluence_def]
  have hiff : ∀ x : I → ZMod 2, (fourierChar δ x ≠ fourierChar δ (x + γ)) ↔ δ ⬝ᵥ γ ≠ 0 := by
    intro x; rw [fourierChar_add_right, fourierChar_apply δ γ]
    rcases isBoolPM_fourierChar δ x with hx1 | hx1 <;>
      rcases zmod2_eq_zero_or_one (δ ⬝ᵥ γ) with ha | ha <;> simp [hx1, ha] <;> norm_num
  simp_rw [hiff]; by_cases h0 : δ ⬝ᵥ γ = 0 <;> simp [h0]

/-- Autocorrelation identity `(f * f)(γ) = 1 - 2 * dirInfluence γ f` for `{1, -1}`-valued `f`. -/
theorem IsBoolPM.boolConv_self_eq_one_sub_two_dirInfluence {f : (I → ZMod 2) → ℝ}
    (hf : IsBoolPM f) (γ : I → ZMod 2) : boolConv f f γ = 1 - 2 * dirInfluence γ f := by
  classical rw [boolConv_apply, dirInfluence_def, Finset.mul_expect,
    ← Fintype.expect_one (ι := I → ZMod 2) (M := ℝ), ← Finset.expect_sub_distrib]
  congr 1; ext x; rw [add_comm γ x]
  rcases hf x with hx | hx <;> rcases hf (x + γ) with hy | hy <;> simp [hx, hy] <;> norm_num

/-- Inverse autocorrelation identity `dirInfluence γ f = (1 - (f * f)(γ)) / 2`. -/
theorem IsBoolPM.dirInfluence_eq_one_sub_boolConv_self_div_two {f : (I → ZMod 2) → ℝ}
    (hf : IsBoolPM f) (γ : I → ZMod 2) : dirInfluence γ f = (1 - boolConv f f γ) / 2 := by
  linarith [hf.boolConv_self_eq_one_sub_two_dirInfluence γ]

/-- Total spectral weight $\sum_{\gamma \in H} \widehat{f}(\gamma)^2$ of `f` on `H`. -/
noncomputable def spectralMass (f : (I → ZMod 2) → ℝ) (H : Finset (I → ZMod 2)) : ℝ :=
  ∑ γ ∈ H, (fourierCoeff f γ) ^ 2
theorem spectralMass_def (f : (I → ZMod 2) → ℝ) :
    spectralMass f = fun H ↦ ∑ γ ∈ H, (fourierCoeff f γ) ^ 2 := by rfl
@[grind =] theorem spectralMass_apply (f : (I → ZMod 2) → ℝ) (H : Finset (I → ZMod 2)) :
    spectralMass f H = ∑ γ ∈ H, (fourierCoeff f γ) ^ 2 := by rfl
@[simp] theorem spectralMass_empty (f : (I → ZMod 2) → ℝ) : spectralMass f ∅ = 0 := by
  simp [spectralMass]
@[simp] theorem spectralMass_singleton (f : (I → ZMod 2) → ℝ) (γ : I → ZMod 2) :
    spectralMass f {γ} = (fourierCoeff f γ) ^ 2 := by simp [spectralMass]

/-- Nonnegativity of `spectralMass`. -/
theorem spectralMass_nonneg (f : (I → ZMod 2) → ℝ) (H : Finset (I → ZMod 2)) :
    0 ≤ spectralMass f H := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Full-space spectral mass equals `1` for `{1, -1}`-valued functions. -/
theorem IsBoolPM.spectralMass_univ {f : (I → ZMod 2) → ℝ} (hf : IsBoolPM f) :
    spectralMass f Finset.univ = 1 := hf.sum_fourierCoeff_sq

/-- Finite additivity of `spectralMass` on disjoint subsets. -/
theorem spectralMass_disjoint_union (f : (I → ZMod 2) → ℝ) {H₁ H₂ : Finset (I → ZMod 2)}
    (h : Disjoint H₁ H₂) : spectralMass f (H₁ ∪ H₂) = spectralMass f H₁ + spectralMass f H₂ :=
  Finset.sum_union h

/-- Pointwise lower bound `(fourierCoeff f γ)^2 ≤ spectralMass f H` for `γ ∈ H`. -/
theorem single_le_spectralMass (f : (I → ZMod 2) → ℝ) {H : Finset (I → ZMod 2)}
    {γ : I → ZMod 2} (hγ : γ ∈ H) : (fourierCoeff f γ) ^ 2 ≤ spectralMass f H :=
  Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hγ

/-- Spectral sample probability mass function $\mathcal{S}_f(\delta) = \widehat{f}(\delta)^2$. -/
noncomputable def spectralSamplePMF (f : (I → ZMod 2) → ℝ) (hf : IsBoolPM f) :
    PMF (I → ZMod 2) :=
  PMF.ofFintype (fun δ ↦ ENNReal.ofReal ((fourierCoeff f δ) ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), hf.sum_fourierCoeff_sq,
      ENNReal.ofReal_one])
@[simp] theorem spectralSamplePMF_apply (f : (I → ZMod 2) → ℝ) (hf : IsBoolPM f)
    (δ : I → ZMod 2) :
    (spectralSamplePMF f hf δ : ℝ≥0∞) = ENNReal.ofReal ((fourierCoeff f δ) ^ 2) := by
  rw [spectralSamplePMF, PMF.ofFintype_apply]

/-- Probability of `H` under `spectralSamplePMF f hf` equals `ENNReal.ofReal (spectralMass f H)`. -/
theorem sum_spectralSamplePMF_eq_ofReal_spectralMass (f : (I → ZMod 2) → ℝ) (hf : IsBoolPM f)
    (H : Finset (I → ZMod 2)) :
    ∑ δ ∈ H, (spectralSamplePMF f hf δ : ℝ≥0∞) = ENNReal.ofReal (spectralMass f H) := by
  simp_rw [spectralSamplePMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), spectralMass_apply]

end FourierExpect

/-! ### 3. Subcubes & Restrictions -/

section Subcubes
variable {n : ℕ}

/-- Combines `x` on coordinates `S` and `y` on `Sᶜ` into `Fin n → ZMod 2` ($x \otimes_S y$). -/
def subcubeCombine (S : Finset (Fin n)) (x : ↥S → ZMod 2) (y : ↥Sᶜ → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩
theorem subcubeCombine_def (S : Finset (Fin n)) (x : ↥S → ZMod 2) (y : ↥Sᶜ → ZMod 2) :
    subcubeCombine S x y =
      fun i ↦ if hi : i ∈ S then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩ := by rfl
@[simp] theorem subcubeCombine_apply_mem (S : Finset (Fin n)) (x : ↥S → ZMod 2)
    (y : ↥Sᶜ → ZMod 2) {i : Fin n} (hi : i ∈ S) : subcubeCombine S x y i = x ⟨i, hi⟩ := by
  simp [subcubeCombine, hi]
@[simp] theorem subcubeCombine_apply_notMem (S : Finset (Fin n)) (x : ↥S → ZMod 2)
    (y : ↥Sᶜ → ZMod 2) {i : Fin n} (hi : i ∉ S) :
    subcubeCombine S x y i = y ⟨i, Finset.mem_compl.mpr hi⟩ := by simp [subcubeCombine, hi]

/-- Coordinatewise additivity of `subcubeCombine`. -/
theorem subcubeCombine_add (S : Finset (Fin n)) (x₁ x₂ : ↥S → ZMod 2) (y₁ y₂ : ↥Sᶜ → ZMod 2) :
    subcubeCombine S (x₁ + x₂) (y₁ + y₂) = subcubeCombine S x₁ y₁ + subcubeCombine S x₂ y₂ := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]
@[simp] theorem subcubeCombine_zero (S : Finset (Fin n)) : subcubeCombine S 0 0 = 0 := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Linear equivalence splitting `Fin n → ZMod 2` along `S` and `Sᶜ`. -/
def subcubeLinearEquiv (S : Finset (Fin n)) :
    ((↥S → ZMod 2) × (↥Sᶜ → ZMod 2)) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun p := subcubeCombine S p.1 p.2
  map_add' p q := subcubeCombine_add S p.1 q.1 p.2 q.2
  map_smul' _ _ := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  invFun v := (fun i ↦ v i.1, fun j ↦ v j.1)
  left_inv := fun ⟨_, _⟩ ↦ by ext ⟨i, hi⟩ <;> [simp [hi]; simp [Finset.mem_compl.mp hi]]
  right_inv v := by ext i; by_cases hi : i ∈ S <;> simp [hi]
@[simp] theorem subcubeLinearEquiv_apply (S : Finset (Fin n))
    (p : (↥S → ZMod 2) × (↥Sᶜ → ZMod 2)) :
    subcubeLinearEquiv S p = subcubeCombine S p.1 p.2 := by rfl
@[simp] theorem subcubeLinearEquiv_symm_apply (S : Finset (Fin n)) (v : Fin n → ZMod 2) :
    (subcubeLinearEquiv S).symm v = (fun i ↦ v i.1, fun j ↦ v j.1) := by rfl

@[simp] theorem hammingNorm_subcubeCombine_zero_right (S : Finset (Fin n)) (x : ↥S → ZMod 2) :
    hammingNorm (subcubeCombine S x 0) = hammingNorm x := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i hi ↦ ⟨i, by by_contra hni; simp [hni] at hi⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases his : i ∈ S <;> simp_all
  · rintro ⟨i, hi⟩ hxi; refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi ⊢; simpa [hi] using hxi

@[simp] theorem hammingNorm_subcubeCombine_zero_left (S : Finset (Fin n)) (y : ↥Sᶜ → ZMod 2) :
    hammingNorm (subcubeCombine S 0 y) = hammingNorm y := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_compl.mpr fun his ↦ by simp [his] at hi⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases his : i ∈ S <;> simp_all
  · rintro ⟨i, hi⟩ hyi; refine ⟨i, ?_, rfl⟩
    have hni : i ∉ S := Finset.mem_compl.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyi ⊢; simpa [hni] using hyi

/-- Factorization of `fourierChar` across `subcubeCombine`. -/
theorem fourierChar_subcubeCombine (S : Finset (Fin n)) (γ₁ x : ↥S → ZMod 2)
    (γ₂ y : ↥Sᶜ → ZMod 2) :
    fourierChar (subcubeCombine S γ₁ γ₂) (subcubeCombine S x y) =
      fourierChar γ₁ x * fourierChar γ₂ y := by
  rw [fourierChar_apply, fourierChar_apply, fourierChar_apply, dotProduct, dotProduct, dotProduct,
    ← Finset.sum_add_sum_compl S, neg_one_pow_zmod2_add]; congr 1
  · congr 1; congr 1; rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  · congr 1; congr 1; rw [← Finset.sum_coe_sort Sᶜ]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.mem_compl.mp i.2]

/-- Fubini sum decomposition along `subcubeCombine S`. -/
theorem sum_subcubeCombine {M : Type*} [AddCommMonoid M] (S : Finset (Fin n))
    (g : (Fin n → ZMod 2) → M) :
    ∑ v : Fin n → ZMod 2, g v =
      ∑ x : ↥S → ZMod 2, ∑ y : ↥Sᶜ → ZMod 2, g (subcubeCombine S x y) := by
  rw [← (subcubeLinearEquiv S).toEquiv.sum_comp g, Fintype.sum_prod_type]; rfl

/-- Fubini expectation decomposition along `subcubeCombine S`. -/
theorem expect_subcubeCombine {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (S : Finset (Fin n))
    (g : (Fin n → ZMod 2) → M) :
    𝔼 v : Fin n → ZMod 2, g v =
      𝔼 x : ↥S → ZMod 2, 𝔼 y : ↥Sᶜ → ZMod 2, g (subcubeCombine S x y) := by
  rw [← Fintype.expect_equiv (subcubeLinearEquiv S).toEquiv
    (fun p ↦ g (subcubeCombine S p.1 p.2)) g (fun _ ↦ rfl)]
  exact Finset.expect_product' (Finset.univ : Finset (↥S → ZMod 2))
    (Finset.univ : Finset (↥Sᶜ → ZMod 2)) (fun x y ↦ g (subcubeCombine S x y))

private lemma injective_subcubeCombine_left (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) :
    Function.Injective (fun x : ↥S → ZMod 2 ↦ subcubeCombine S x z) :=
  fun _ _ h ↦ funext fun ⟨i, hi⟩ ↦ by simpa [hi] using congrFun h i

/-- Subcube $C(S, z) = \{x \otimes_S z : x \in \mathbb{F}_2^S\}$ of dimension `S.card`. -/
def subcube (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.image (fun x : ↥S → ZMod 2 ↦ subcubeCombine S x z)
theorem subcube_def (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) :
    subcube S z = Finset.univ.image (fun x : ↥S → ZMod 2 ↦ subcubeCombine S x z) := by rfl
@[simp, grind =] theorem mem_subcube_iff {S : Finset (Fin n)} {z : ↥Sᶜ → ZMod 2}
    {v : Fin n → ZMod 2} :
    v ∈ subcube S z ↔ ∀ i (hi : i ∉ S), v i = z ⟨i, Finset.mem_compl.mpr hi⟩ := by
  rw [subcube_def, Finset.mem_image]
  refine ⟨by rintro ⟨x, _, rfl⟩ i hi; simp [hi], fun hv ↦ ⟨fun i ↦ v i.1, Finset.mem_univ _, ?_⟩⟩
  ext i; by_cases hi : i ∈ S <;> simp [hi, hv i]
@[simp] theorem card_subcube (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) :
    (subcube S z).card = 2 ^ S.card := by
  rw [subcube_def, Finset.card_image_of_injective _ (injective_subcubeCombine_left S z)]
  simp [ZMod.card]

/-- Summation over `subcube S z` reduces to summation over `↥S → ZMod 2`. -/
theorem sum_subcube {M : Type*} [AddCommMonoid M] (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2)
    (g : (Fin n → ZMod 2) → M) :
    ∑ v ∈ subcube S z, g v = ∑ x : ↥S → ZMod 2, g (subcubeCombine S x z) := by
  rw [subcube_def, Finset.sum_image fun _ _ _ _ h ↦ injective_subcubeCombine_left S z h]

/-- Membership in the complementary subcube `C(Sᶜ, γ)`. -/
theorem subcube_compl_mem_iff (S : Finset (Fin n)) (γ : ↥S → ZMod 2) (v : Fin n → ZMod 2) :
    v ∈ subcube Sᶜ (fun i : ↥Sᶜᶜ ↦ γ ⟨i.1, by simpa using i.2⟩) ↔
      ∀ i (hi : i ∈ S), v i = γ ⟨i, hi⟩ := by
  rw [mem_subcube_iff]
  exact ⟨fun h i hi ↦ h i (by simpa using hi), fun h i hi ↦ h i (by simpa using hi)⟩

/-- Spectral mass on the complementary subcube `C(Sᶜ, γ)`. -/
theorem spectralMass_subcube_compl (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (γ : ↥S → ZMod 2) :
    spectralMass f (subcube Sᶜ (fun i : ↥Sᶜᶜ ↦ γ ⟨i.1, by simpa using i.2⟩)) =
      ∑ δ : ↥Sᶜ → ZMod 2, (fourierCoeff f (subcubeCombine S γ δ)) ^ 2 := by
  rw [spectralMass_apply, sum_subcube]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 2; ext i; by_cases hi : i ∈ S
  · have hni : i ∉ Sᶜ := by simpa using hi
    simp [hi, hni]
  · simp [hi, Finset.mem_compl.mpr hi]

/-- Restriction $f|_{S, z} : \mathbb{F}_2^S \to \mathbb{R}$ of `f` to `subcube S z`. -/
def restrictSubcube (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) :
    (↥S → ZMod 2) → ℝ := fun x ↦ f (subcubeCombine S x z)
theorem restrictSubcube_def (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (z : ↥Sᶜ → ZMod 2) : restrictSubcube f S z = fun x ↦ f (subcubeCombine S x z) := by rfl
@[simp, grind =] theorem restrictSubcube_apply (f : (Fin n → ZMod 2) → ℝ) (S : Finset (Fin n))
    (z : ↥Sᶜ → ZMod 2) (x : ↥S → ZMod 2) : restrictSubcube f S z x = f (subcubeCombine S x z) :=
  by rfl

/-- Restricting a `{1, -1}`-valued function to a subcube preserves `{1, -1}`-valuedness. -/
theorem IsBoolPM.restrictSubcube {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2) : IsBoolPM (restrictSubcube f S z) :=
  fun x ↦ hf (subcubeCombine S x z)

end Subcubes

/-- Concrete verification of the $2$-dimensional subcube $C(\{0, 2\}, 1)$ in $\mathbb{F}_2^3$. -/
theorem card_subcube_fig1_blue :
    (subcube ({0, 2} : Finset (Fin 3)) (fun _ ↦ 1)).card = 4 ∧
      ∀ v : Fin 3 → ZMod 2, v ∈ subcube ({0, 2} : Finset (Fin 3)) (fun _ ↦ 1) ↔ v 1 = 1 := by
  refine ⟨by decide, fun v ↦ ?_⟩
  rw [mem_subcube_iff]
  exact ⟨fun h ↦ h 1 (by decide), fun hv i hi ↦ by fin_cases i <;> simp_all⟩

/-- Concrete verification of the $1$-dimensional subcube $C(\{1\}, 01)$ in $\mathbb{F}_2^3$. -/
theorem card_subcube_fig1_red :
    (subcube ({1} : Finset (Fin 3)) (fun j ↦ if j.1 = 0 then 0 else 1)).card = 2 ∧
      ∀ v : Fin 3 → ZMod 2,
        v ∈ subcube ({1} : Finset (Fin 3)) (fun j ↦ if j.1 = 0 then 0 else 1) ↔
          v 0 = 0 ∧ v 2 = 1 := by
  refine ⟨by decide, fun v ↦ ?_⟩
  rw [mem_subcube_iff]
  exact ⟨fun h ↦ ⟨h 0 (by decide), h 2 (by decide)⟩,
    fun ⟨h0, h2⟩ i hi ↦ by
      fin_cases i <;> [exact h0; exact (hi (by decide)).elim; exact h2]⟩

/-! ### 4. Bent Functions & the Inner Product Function -/

/-- A `{1, -1}`-valued Boolean function on `Fin n → ZMod 2` (`Even n`) is *bent* if
`|fourierCoeff f γ| = 2 ^ (-n / 2)` for all `γ`. -/
def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ Even n ∧ ∀ γ : Fin n → ZMod 2, |fourierCoeff f γ| = (2 : ℝ) ^ (-(n : ℝ) / 2)
theorem isBent_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : IsBent f = (IsBoolPM f ∧ Even n ∧
      ∀ γ : Fin n → ZMod 2, |fourierCoeff f γ| = (2 : ℝ) ^ (-(n : ℝ) / 2)) := by rfl
@[simp, grind =] theorem isBent_iff {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    IsBent f ↔ IsBoolPM f ∧ Even n ∧
      ∀ γ : Fin n → ZMod 2, |fourierCoeff f γ| = (2 : ℝ) ^ (-(n : ℝ) / 2) := by exact Iff.rfl

/-- Every bent function is `{1, -1}`-valued. -/
theorem IsBent.isBoolPM {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f) : IsBoolPM f := hf.1

/-- Every bent function is defined on an even number of coordinates. -/
theorem IsBent.even {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f) : Even n := hf.2.1

/-- Every squared Walsh–Fourier coefficient of a bent function equals `2 ^ (-n)`. -/
theorem IsBent.fourierCoeff_sq {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f)
    (γ : Fin n → ZMod 2) : (fourierCoeff f γ) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [← sq_abs, hf.2.2 γ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  have hexp : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- Self-convolution of a bent function equals the Kronecker delta at `0`. -/
theorem IsBent.boolConv_self {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f)
    (x : Fin n → ZMod 2) : boolConv f f x = if x = 0 then 1 else 0 := by
  rw [boolConv_self_eq_sum_fourierCoeff_sq]; simp_rw [hf.fourierCoeff_sq, ← Finset.mul_sum]
  have hc : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  have hsum : (∑ γ : Fin n → ZMod 2, fourierChar γ x) =
      (2 : ℝ) ^ n * 𝔼 γ : Fin n → ZMod 2, fourierChar x γ := by
    rw [← hc, Fintype.card_mul_expect]; exact Finset.sum_congr rfl fun γ _ ↦ fourierChar_comm γ x
  rw [hsum, expect_fourierChar, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Every nonzero directional influence of a bent function equals `1 / 2`. -/
theorem IsBent.dirInfluence_eq_half {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBent f)
    {γ : Fin n → ZMod 2} (hγ : γ ≠ 0) : dirInfluence γ f = 1 / 2 := by
  rw [hf.isBoolPM.dirInfluence_eq_one_sub_boolConv_self_div_two, hf.boolConv_self,
    ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]; norm_num

private lemma nat_sq_ne_two_pow_odd : ∀ k a : ℕ, a ^ 2 ≠ 2 ^ (2 * k + 1)
  | 0, a, h => by
    rcases lt_or_ge a 2 with ha | ha; · interval_cases a <;> omega
    · have := Nat.pow_le_pow_left ha 2; omega
  | k + 1, a, h => by
    obtain ⟨b, rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨2 ^ (2 * k + 2), by rw [h]; ring⟩
    exact nat_sq_ne_two_pow_odd k b (by
      have : 4 * b ^ 2 = 4 * 2 ^ (2 * k + 1) := by
        calc 4 * b ^ 2 = (2 * b) ^ 2 := by ring
          _ = 2 ^ (2 * (k + 1) + 1) := h
          _ = 4 * 2 ^ (2 * k + 1) := by ring
      omega)

/-- A `{1, -1}`-valued Boolean function is bent iff its self-convolution is the indicator of `0`.
-/
theorem isBent_iff_boolConv_self {n : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    IsBent f ↔ IsBoolPM f ∧ ∀ x : Fin n → ZMod 2, boolConv f f x = if x = 0 then 1 else 0 := by
  refine ⟨fun hf ↦ ⟨hf.isBoolPM, hf.boolConv_self⟩, ?_⟩; rintro ⟨hf, hconv⟩
  have hsq : ∀ γ : Fin n → ZMod 2, (fourierCoeff f γ) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := fun γ ↦ by
    rw [sq, ← fourierCoeff_boolConv f f γ, fourierCoeff_apply]
    simp_rw [hconv, ite_mul, one_mul, zero_mul, Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin n → ZMod 2)) (0 : Fin n → ZMod 2)]
    simp [ZMod.card, div_eq_inv_mul]
  have habs : ∀ γ : Fin n → ZMod 2, |fourierCoeff f γ| = (2 : ℝ) ^ (-(n : ℝ) / 2) := fun γ ↦ by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq γ,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    have hexp : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine ⟨hf, ?_, habs⟩; by_contra hodd; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  have hint : ∀ s : Finset (Fin n → ZMod 2), ∃ z : ℤ, ∑ x ∈ s, f x = (z : ℝ) := fun s ↦ by
    refine Finset.induction_on s ⟨0, by simp⟩ fun x s hx ⟨z, hz⟩ ↦ ?_
    rcases hf x with h1 | h1
    · exact ⟨z + 1, by rw [Finset.sum_insert hx, h1, hz]; push_cast; ring⟩
    · exact ⟨z - 1, by rw [Finset.sum_insert hx, h1, hz]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hint Finset.univ
  have hz2 : (z : ℝ) ^ 2 = (2 : ℝ) ^ n := by
    have h0 := hsq 0; rw [fourierCoeff_zero_right, Fintype.expect_eq_sum_div_card, hz] at h0
    have hc : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
    rw [hc, div_pow] at h0; have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    calc (z : ℝ) ^ 2 = (z : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n) ^ 2 := by field_simp
      _ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ 2 := by rw [h0]
      _ = (2 : ℝ) ^ n := by rw [sq, inv_mul_cancel_left₀ hne]
  have hnat : z.natAbs ^ 2 = 2 ^ n := by
    exact_mod_cast (Int.natAbs_sq z).trans (by exact_mod_cast hz2 : z ^ 2 = (2 : ℤ) ^ n)
  exact nat_sq_ne_two_pow_odd k z.natAbs (hk ▸ hnat)

/-- Bridge between `IsBent` and `BooleanFunction.IsBentFunction`. -/
theorem isBent_iff_isBentFunction {n : ℕ} (hn : Even n) (g : (Fin n → Bool) → Bool) :
    IsBent (fun u : Fin n → ZMod 2 ↦
      CommunicationComplexity.boolSign (g ((BooleanFunction.boolFunEquivZMod2 (Fin n)).symm u))) ↔
      BooleanFunction.IsBentFunction g := by
  let e := BooleanFunction.boolFunEquivZMod2 (Fin n)
  let f : (Fin n → ZMod 2) → ℝ := fun u ↦ CommunicationComplexity.boolSign (g (e.symm u))
  have hf : IsBoolPM f := fun _ ↦ CommunicationComplexity.boolSign_eq_one_or_neg_one _
  have hchar : ∀ (x ω : Fin n → Bool),
      CommunicationComplexity.walshChar (BooleanFunction.boolSupport x) ω =
        fourierChar (e ω) (e x) := fun x ω ↦ by
    rw [BooleanFunction.walshChar_boolSupport_eq_prod, fourierChar_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [e, BooleanFunction.boolFunEquivZMod2_apply, BooleanFunction.boolEquivZMod2_apply]
    rcases x i with _ | _ <;> rcases ω i with _ | _ <;> simp; norm_num
  have hwht : ∀ ω : Fin n → Bool, BooleanFunction.walshHadamardTransform g ω =
        (2 : ℝ) ^ ((n : ℝ) / 2) * fourierCoeff f (e ω) := fun ω ↦ by
    rw [BooleanFunction.walshHadamardTransform_def, fourierCoeff_apply,
      Fintype.expect_eq_sum_div_card]
    have hc : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
    have hsum : (∑ x : Fin n → Bool, CommunicationComplexity.boolSign (g x) *
          CommunicationComplexity.walshChar (BooleanFunction.boolSupport x) ω) =
        ∑ u : Fin n → ZMod 2, f u * fourierChar (e ω) u := by
      rw [← e.sum_comp (fun u ↦ f u * fourierChar (e ω) u)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [f, hchar x ω]
    have hpow : (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) / (2 : ℝ) ^ (n : ℝ) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hc, hsum, ← Real.rpow_natCast (2 : ℝ) n, hpow]; ring
  change IsBent f ↔ BooleanFunction.IsBentFunction g
  rw [isBent_iff, BooleanFunction.isBentFunction_iff]
  refine ⟨fun h ω ↦ ?_, fun h ↦ ⟨hf, hn, fun γ ↦ ?_⟩⟩
  · rw [hwht ω, abs_mul, abs_of_pos (by positivity), h.2.2 (e ω),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  · have hω := h (e.symm γ)
    rw [hwht (e.symm γ), e.apply_symm_apply, abs_mul, abs_of_pos (by positivity)] at hω
    calc |fourierCoeff f γ|
        = (2 : ℝ) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ ((n : ℝ) / 2) * |fourierCoeff f γ|) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
          rw [this, Real.rpow_zero, one_mul]
      _ = (2 : ℝ) ^ (-(n : ℝ) / 2) := by rw [hω, mul_one]

/-- Inner-product Boolean function $IP(z) = (-1)^{\sum_{i < m} z_i z_{m + i}}$. -/
def innerProdBool (m : ℕ) : (Fin (2 * m) → ZMod 2) → ℝ :=
  fun z ↦ (-1 : ℝ) ^ (∑ i : Fin m, z (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
      z (Fin.cast (two_mul m).symm (Fin.natAdd m i))).val
theorem innerProdBool_def (m : ℕ) : innerProdBool m = fun z ↦ (-1 : ℝ) ^ (∑ i : Fin m,
      z (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
        z (Fin.cast (two_mul m).symm (Fin.natAdd m i))).val := by rfl
@[simp, grind =] theorem innerProdBool_apply (m : ℕ) (z : Fin (2 * m) → ZMod 2) :
    innerProdBool m z = (-1 : ℝ) ^ (∑ i : Fin m,
      z (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
        z (Fin.cast (two_mul m).symm (Fin.natAdd m i))).val := by rfl

/-- `innerProdBool m` takes values in `{1, -1}`. -/
theorem isBoolPM_innerProdBool (m : ℕ) : IsBoolPM (innerProdBool m) := fun z ↦ by
  rw [innerProdBool_apply]
  rcases zmod2_eq_zero_or_one (∑ i : Fin m, z (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
    z (Fin.cast (two_mul m).symm (Fin.natAdd m i))) with h | h <;> rw [h] <;> simp

private def splitTwoMulEquiv (m : ℕ) : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃
    (Fin (2 * m) → ZMod 2) where
  toFun p k := if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by omega⟩
  invFun z := (fun i ↦ z (Fin.cast (two_mul m).symm (Fin.castAdd m i)),
    fun i ↦ z (Fin.cast (two_mul m).symm (Fin.natAdd m i)))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> [simp [i.isLt]; simp]
  right_inv z := by
    ext k; dsimp; by_cases hk : k.val < m
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; congr 1; ext; simp; omega

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin (2 * m) → M) :
    ∑ k : Fin (2 * m), g k = (∑ i : Fin m, g (Fin.cast (two_mul m).symm (Fin.castAdd m i))) +
        ∑ i : Fin m, g (Fin.cast (two_mul m).symm (Fin.natAdd m i)) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  rw [← e.sum_comp g, Fintype.sum_sum_type]; rfl

/-- Explicit Walsh–Fourier coefficients of `innerProdBool m`. -/
theorem fourierCoeff_innerProdBool (m : ℕ) (γ : Fin (2 * m) → ZMod 2) :
    fourierCoeff (innerProdBool m) γ = (-1 : ℝ) ^ (∑ i : Fin m,
        γ (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
          γ (Fin.cast (two_mul m).symm (Fin.natAdd m i))).val * ((2 : ℝ) ^ m)⁻¹ := by
  let γ₁ : Fin m → ZMod 2 := fun i ↦ γ (Fin.cast (two_mul m).symm (Fin.castAdd m i))
  let γ₂ : Fin m → ZMod 2 := fun i ↦ γ (Fin.cast (two_mul m).symm (Fin.natAdd m i))
  rw [fourierCoeff_apply, ← Fintype.expect_equiv (splitTwoMulEquiv m)
    (fun p ↦ innerProdBool m (splitTwoMulEquiv m p) *
      fourierChar γ (splitTwoMulEquiv m p)) _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
    Finset.expect_product' (Finset.univ : Finset (Fin m → ZMod 2))
      (Finset.univ : Finset (Fin m → ZMod 2))
      (fun x₁ x₂ ↦ innerProdBool m (splitTwoMulEquiv m (x₁, x₂)) *
        fourierChar γ (splitTwoMulEquiv m (x₁, x₂)))]
  have hterm : ∀ x₁ x₂ : Fin m → ZMod 2,
      innerProdBool m (splitTwoMulEquiv m (x₁, x₂)) *
        fourierChar γ (splitTwoMulEquiv m (x₁, x₂)) =
      fourierChar γ₁ x₁ * fourierChar (x₁ + γ₂) x₂ := fun x₁ x₂ ↦ by
    have hip : innerProdBool m (splitTwoMulEquiv m (x₁, x₂)) = fourierChar x₁ x₂ := by
      rw [innerProdBool_apply, fourierChar_apply, dotProduct]; congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp [splitTwoMulEquiv, i.isLt]
    have hch : fourierChar γ (splitTwoMulEquiv m (x₁, x₂)) =
        fourierChar γ₁ x₁ * fourierChar γ₂ x₂ := by
      rw [fourierChar_apply, dotProduct, sum_fin_two_mul, neg_one_pow_zmod2_add,
        fourierChar_apply, fourierChar_apply, dotProduct, dotProduct]; congr 1
      · congr 1; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [splitTwoMulEquiv, i.isLt, γ₁]
      · congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [splitTwoMulEquiv, γ₂]
    rw [hip, hch, fourierChar_add_left]; ring
  simp_rw [hterm, ← Finset.mul_expect, expect_fourierChar, pi_zmod2_add_eq_zero_iff,
    Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by simp [ZMod.card]
  rw [hc]; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    div_eq_mul_inv]; rfl

/-- The inner-product Boolean function `innerProdBool m` is bent for every `m : ℕ`. -/
theorem isBent_innerProdBool (m : ℕ) : IsBent (innerProdBool m) := by
  refine ⟨isBoolPM_innerProdBool m, ⟨m, two_mul m⟩, fun γ ↦ ?_⟩
  let s : ZMod 2 := ∑ i : Fin m, γ (Fin.cast (two_mul m).symm (Fin.castAdd m i)) *
    γ (Fin.cast (two_mul m).symm (Fin.natAdd m i))
  have hpm : |(-1 : ℝ) ^ s.val| = 1 := by rcases zmod2_eq_zero_or_one s with h | h <;> simp [h]
  rw [fourierCoeff_innerProdBool, abs_mul, hpm, one_mul, abs_of_pos (by positivity),
    ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg (by positivity)]; congr 1; push_cast; ring

/-- For `2 ≤ m`, `|fourierCoeff (innerProdBool m) 0| < 1 / 2`. -/
theorem abs_fourierCoeff_innerProdBool_zero_lt_half {m : ℕ} (hm : 2 ≤ m) :
    |fourierCoeff (innerProdBool m) 0| < 1 / 2 := by
  rw [(isBent_innerProdBool m).2.2 0]
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : -((2 * m : ℕ) : ℝ) / 2 ≤ -2 := by push_cast; linarith
  exact (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (z := -2) (by norm_num) hexp).trans_lt
    (by norm_num)

end Papers.arxiv_2209_03573
