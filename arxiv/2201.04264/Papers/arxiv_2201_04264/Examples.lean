module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import «Papers».arxiv_2201_04264.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convertible Nonconvex Functions: Concrete Examples (Examples 1–4)

Concrete examples of nonconvex, nonsmooth, and discontinuous objectives together with their lifted
convertible nonconvex forms, exactness and `C²`-regularity proofs, and a repaired quartic form for
Example 2.

## Main declarations

- **Example 1**: `ex1Fun`, `ex1Form1`, `ex1Form2`, `ex1Form1_ne_ex1Form2`, `ex1Form1_isExact`,
  `ex1Form1_isTwiceDifferentiable`, `ex1Form2_isExact`, `ex1Form2_isTwiceDifferentiable`,
  `not_convexOn_ex1Fun`, `not_differentiable_ex1Fun`.
- **Example 2**: `ex2PaperFun`, `ex2PaperForm`, `ex2PaperForm_not_represents_ex2PaperFun`,
  `ex2PaperForm_isExact_abs`, `ex2PaperForm_isTwiceDifferentiable`, `ex2RepairedForm`,
  `ex2RepairedForm_isExact`, `ex2RepairedForm_isTwiceDifferentiable`.
- **Example 3**: `ex3Fun`, `ex3Form`, `ex3Form_isExact`, `ex3Form_isTwiceDifferentiable`,
  `not_convexOn_ex3Fun_unit`.
- **Example 4**: `l0Norm`, `not_continuous_l0Norm`, `ex4Fun`, `ex4Form`, `ex4Form_represents`,
  `ex4Form_isTwiceDifferentiable`, `ex4Form_not_isExact`.

## Source correspondence

Anchored to Section 2 (`arXiv:2201.04264v1`, lines 213–351) of
`CNP2_arXiv.tex`:
- Remark (line 213): discontinuity of the `ℓ₀` pseudo-norm (`not_continuous_l0Norm`).
- Example 1 (lines 224–235): `ex1Fun`, `ex1Form1`, `ex1Form2`, non-uniqueness
  (`ex1Form1_ne_ex1Form2`), exactness, `C²`-regularity, nonconvexity (`not_convexOn_ex1Fun`), and
  nondifferentiability (`not_differentiable_ex1Fun`).
- Example 2 (lines 239–245): `ex2PaperFun`, `ex2PaperForm`, `ex2RepairedForm`, and exactness /
  discrepancy theorems.
- Example 3 (lines 248–255): `ex3Fun`, `ex3Form`, `ex3Form_isExact`,
  `ex3Form_isTwiceDifferentiable`, and `not_convexOn_ex3Fun_unit`.
- Example 4 (lines 337–347): `l0Norm`, `ex4Fun`, `ex4Form`, `ex4Form_represents`,
  `ex4Form_isTwiceDifferentiable`, and `ex4Form_not_isExact`.

## Formalization notes

1. Example 2 (`arXiv:2201.04264v1`, lines 239–245): the displayed constraints `y₁² - y₃ = 0`,
   `y₂² - y₄ = 0` yield an exact form for `(|⟪b₁, x⟫| - |⟪b₂, x⟫|)²` (`ex2PaperForm_isExact_abs`)
   and do not represent `(√|⟪b₁, x⟫| - √|⟪b₂, x⟫|)²`
   (`ex2PaperForm_not_represents_ex2PaperFun`); replacing the exponents with `y₁⁴ - y₃ = 0`,
   `y₂⁴ - y₄ = 0` yields an exact `C²` form for `ex2PaperFun` (`ex2RepairedForm_isExact`,
   `ex2RepairedForm_isTwiceDifferentiable`).
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

/-! ### Private convexity and coordinate-map helpers -/

private lemma convexOn_comp_linear {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {φ : W → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (L : V →ₗ[ℝ] W) :
    ConvexOn ℝ Set.univ (fun z ↦ φ (L z)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  change φ (L (a • z₁ + b • z₂)) ≤ a • φ (L z₁) + b • φ (L z₂)
  rw [L.map_add, L.map_smul, L.map_smul]
  exact hφ.2 (mem_univ (L z₁)) (mem_univ (L z₂)) ha hb hab

private lemma convexOn_linear_sub_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (c : ℝ) : ConvexOn ℝ Set.univ (fun z ↦ L z - c) :=
  ((L.convexOn convex_univ).add (convexOn_const (-c) convex_univ)).congr fun _ _ ↦
    (sub_eq_add_neg _ _).symm

private lemma convexOn_even_pow_comp_affine {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : Even k) (L : V →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ (L z - c) ^ k) :=
  (Even.convexOn_pow (𝕜 := ℝ) hk).comp_affineMap (L.toAffineMap - AffineMap.const ℝ V c)

private lemma convexOn_even_pow_comp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : Even k) (L : V →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ k) :=
  convexOn_comp_linear (Even.convexOn_pow (𝕜 := ℝ) hk) L

private lemma convexOn_sq_comp_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ 2) :=
  convexOn_even_pow_comp_linear even_two L

private lemma convexOn_finset_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) {φ : ι → V → ℝ} (h : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := V))
  | @insert a t ha ih =>
    exact ((h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).congr fun z _ ↦ by
        simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma convexOn_sub_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → ℝ} (hg : ConvexOn ℝ Set.univ g) (L : V →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ g z - L z) :=
  (hg.add ((-L).convexOn convex_univ)).congr fun _ _ ↦ (sub_eq_add_neg _ _).symm

private noncomputable def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i

private noncomputable def fstCoordCLM {d : ℕ} {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] (i : Fin d) : WithLp 2 (EuclideanSpace ℝ (Fin d) × F) →L[ℝ] ℝ :=
  coordCLM i ∘L fstLpCLM

private noncomputable def sndCoordCLM {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] {d : ℕ} (i : Fin d) : WithLp 2 (E × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  coordCLM i ∘L sndLpCLM

private noncomputable def innerFstCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] (v : E) : WithLp 2 (E × F) →L[ℝ] ℝ :=
  (innerSL ℝ v) ∘L fstLpCLM

private lemma isExact_of_unique_value {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {s r : ℕ} {form : ConvertibleForm E F s r} {f : E → ℝ}
    (hconv : form.IsConvex) (hwit : ∀ x, ∃ y, pairLp x y ∈ form.feasibleSet)
    (heq : ∀ z ∈ form.feasibleSet, form.g z = f (fstLp z)) : form.IsExact f := by
  rw [ConvertibleForm.isExact_iff, ConvertibleForm.represents_iff]
  refine ⟨⟨hconv, fun x ↦ ?_⟩, heq⟩
  obtain ⟨yBar, hyBar⟩ := hwit x
  have hfg : f x = form.g (pairLp x yBar) := by
    simpa [fstLp_pairLp] using (heq (pairLp x yBar) hyBar).symm
  refine ⟨yBar, hyBar, hfg, fun y hy ↦ ?_⟩
  have hgy : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using heq (pairLp x y) hy
  linarith

/-! ### Example 1: `f(x₁, x₂) = |x₁ x₂|^(1/3) + x₁² + x₂²` -/

section Example1

/-- Nonconvex, nonsmooth objective `f(x₁, x₂) = |x₁ x₂|^(1/3) + x₁² + x₂²` on `ℝ²`. -/
noncomputable def ex1Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0 * x 1| ^ ((1 : ℝ) / 3) + (x 0) ^ 2 + (x 1) ^ 2

theorem ex1Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Fun x = |x 0 * x 1| ^ ((1 : ℝ) / 3) + (x 0) ^ 2 + (x 1) ^ 2 := rfl

/-- First convertible form for `ex1Fun` using `0.5 (x₁ + x₂)² - y₁ - 0.5 y₂ = 0` and
`x₁² + x₂² - y₂ = 0`. -/
noncomputable def ex1Form1 :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) 1 4 where
  g z := (sndLp z) 3 + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2
  gIneq _ z := -(sndLp z) 3
  hEq j z := match j with
    | ⟨0, _⟩ => (1 / 2 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
        (1 / 2 : ℝ) * (sndLp z) 1
    | ⟨1, _⟩ => (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2 - (sndLp z) 1
    | ⟨2, _⟩ => (sndLp z) 0 ^ 2 - (sndLp z) 2
    | ⟨3, _⟩ => (sndLp z) 3 ^ 6 - (sndLp z) 2

/-- Second convertible form for `ex1Fun` using `0.25 (x₁ + x₂)² - y₁ - 0.25 y₂ = 0` and
`(x₁ - x₂)² - y₂ = 0`. -/
noncomputable def ex1Form2 :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) 1 4 where
  g z := (sndLp z) 3 + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2
  gIneq _ z := -(sndLp z) 3
  hEq j z := match j with
    | ⟨0, _⟩ => (1 / 4 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
        (1 / 4 : ℝ) * (sndLp z) 1
    | ⟨1, _⟩ => ((fstLp z) 0 - (fstLp z) 1) ^ 2 - (sndLp z) 1
    | ⟨2, _⟩ => (sndLp z) 0 ^ 2 - (sndLp z) 2
    | ⟨3, _⟩ => (sndLp z) 3 ^ 6 - (sndLp z) 2

private lemma ex1_rpow_sixth (t : ℝ) : (|t| ^ ((1 : ℝ) / 3)) ^ 6 = t ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  have h6 : (1 : ℝ) / 3 * (6 : ℕ) = 2 := by norm_num
  rw [h6, Real.rpow_two, sq_abs]

private lemma ex1_y4_eq {x₁ x₂ y₄ : ℝ} (hy4 : 0 ≤ y₄) (hpow : y₄ ^ 6 = (x₁ * x₂) ^ 2) :
    y₄ = |x₁ * x₂| ^ ((1 : ℝ) / 3) := by
  have hrhs_nn : 0 ≤ |x₁ * x₂| ^ ((1 : ℝ) / 3) := by positivity
  have h1 := congrArg (fun t : ℝ ↦ t ^ ((6 : ℕ)⁻¹ : ℝ))
    (hpow.trans (ex1_rpow_sixth (x₁ * x₂)).symm)
  simpa only [Real.pow_rpow_inv_natCast hy4 (by norm_num : (6 : ℕ) ≠ 0),
    Real.pow_rpow_inv_natCast hrhs_nn (by norm_num : (6 : ℕ) ≠ 0)] using h1

private lemma ex1Form1_isConvex : ex1Form1.IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  let X0 := (fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 0).toLinearMap
  let X1 := (fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 1).toLinearMap
  let Y0 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 0).toLinearMap
  let Y1 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 1).toLinearMap
  let Y2 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 2).toLinearMap
  let Y3 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 3).toLinearMap
  refine ⟨((Y3.convexOn convex_univ).add (convexOn_sq_comp_linear X0)).add
    (convexOn_sq_comp_linear X1), fun _ ↦ (-Y3).convexOn convex_univ, fun j ↦ ?_⟩
  fin_cases j
  · exact (convexOn_sub_linear
      ((convexOn_sq_comp_linear (X0 + X1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Y0 + (1 / 2 : ℝ) • Y1)).congr fun z _ ↦ by
        change (1 / 2 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 -
            ((sndLp z) 0 + (1 / 2 : ℝ) * (sndLp z) 1) =
          (1 / 2 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
            (1 / 2 : ℝ) * (sndLp z) 1
        ring
  · exact convexOn_sub_linear ((convexOn_sq_comp_linear X0).add (convexOn_sq_comp_linear X1)) Y1
  · exact convexOn_sub_linear (convexOn_sq_comp_linear Y0) Y2
  · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨3, rfl⟩ : Even 6) Y3) Y2

/-- `ex1Form1` is an exact convertible form for `ex1Fun`. -/
theorem ex1Form1_isExact : ex1Form1.IsExact ex1Fun := by
  refine isExact_of_unique_value ex1Form1_isConvex (fun x ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![x 0 * x 1, x 0 ^ 2 + x 1 ^ 2, (x 0 * x 1) ^ 2,
      |x 0 * x 1| ^ ((1 : ℝ) / 3)], ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ by
      fin_cases i; change -(|x 0 * x 1| ^ ((1 : ℝ) / 3)) ≤ 0
      linarith [Real.rpow_nonneg (abs_nonneg (x 0 * x 1)) ((1 : ℝ) / 3)], fun j ↦ ?_⟩
    fin_cases j
    · change (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 - x 0 * x 1 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) = 0
      ring
    · change x 0 ^ 2 + x 1 ^ 2 - (x 0 ^ 2 + x 1 ^ 2) = 0; ring
    · change (x 0 * x 1) ^ 2 - (x 0 * x 1) ^ 2 = 0; ring
    · change (|x 0 * x 1| ^ ((1 : ℝ) / 3)) ^ 6 - (x 0 * x 1) ^ 2 = 0
      rw [ex1_rpow_sixth]; ring
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hgi := hz.1 0; change -(sndLp z) 3 ≤ 0 at hgi
    have hh0 := hz.2 0; have hh1 := hz.2 1; have hh2 := hz.2 2; have hh3 := hz.2 3
    change (1 / 2 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
      (1 / 2 : ℝ) * (sndLp z) 1 = 0 at hh0
    change (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2 - (sndLp z) 1 = 0 at hh1
    change (sndLp z) 0 ^ 2 - (sndLp z) 2 = 0 at hh2
    change (sndLp z) 3 ^ 6 - (sndLp z) 2 = 0 at hh3
    have hy0 : (sndLp z) 0 = (fstLp z) 0 * (fstLp z) 1 := by linarith
    have hy3 : (sndLp z) 3 = |(fstLp z) 0 * (fstLp z) 1| ^ ((1 : ℝ) / 3) :=
      ex1_y4_eq (by linarith) (by rw [← hy0]; linarith)
    change (sndLp z) 3 + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2 =
      |(fstLp z) 0 * (fstLp z) 1| ^ ((1 : ℝ) / 3) + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2
    rw [hy3]

/-- `ex1Form1` is twice continuously differentiable (`C²`). -/
theorem ex1Form1_isTwiceDifferentiable : ex1Form1.IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  let X0 := fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 0
  let X1 := fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 1
  let Y0 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 0
  let Y1 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 1
  let Y2 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 2
  let Y3 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 3
  refine ⟨ex1Form1_isConvex, Nat.one_pos,
    (Y3.contDiff.add (X0.contDiff.pow 2)).add (X1.contDiff.pow 2),
    fun _ ↦ Y3.contDiff.neg, fun j ↦ ?_⟩
  fin_cases j
  · exact (((contDiff_const (c := (1 / 2 : ℝ))).mul
      ((X0.contDiff.add X1.contDiff).pow 2)).sub Y0.contDiff).sub
      ((contDiff_const (c := (1 / 2 : ℝ))).mul Y1.contDiff)
  · exact ((X0.contDiff.pow 2).add (X1.contDiff.pow 2)).sub Y1.contDiff
  · exact (Y0.contDiff.pow 2).sub Y2.contDiff
  · exact (Y3.contDiff.pow 6).sub Y2.contDiff

private lemma ex1Form2_isConvex : ex1Form2.IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  let X0 := (fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 0).toLinearMap
  let X1 := (fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 1).toLinearMap
  let Y0 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 0).toLinearMap
  let Y1 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 1).toLinearMap
  let Y2 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 2).toLinearMap
  let Y3 := (sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 3).toLinearMap
  refine ⟨((Y3.convexOn convex_univ).add (convexOn_sq_comp_linear X0)).add
    (convexOn_sq_comp_linear X1), fun _ ↦ (-Y3).convexOn convex_univ, fun j ↦ ?_⟩
  fin_cases j
  · exact (convexOn_sub_linear
      ((convexOn_sq_comp_linear (X0 + X1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (Y0 + (1 / 4 : ℝ) • Y1)).congr fun z _ ↦ by
        change (1 / 4 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 -
            ((sndLp z) 0 + (1 / 4 : ℝ) * (sndLp z) 1) =
          (1 / 4 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
            (1 / 4 : ℝ) * (sndLp z) 1
        ring
  · exact convexOn_sub_linear (convexOn_sq_comp_linear (X0 - X1)) Y1
  · exact convexOn_sub_linear (convexOn_sq_comp_linear Y0) Y2
  · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨3, rfl⟩ : Even 6) Y3) Y2

/-- `ex1Form2` is an exact convertible form for `ex1Fun`. -/
theorem ex1Form2_isExact : ex1Form2.IsExact ex1Fun := by
  refine isExact_of_unique_value ex1Form2_isConvex (fun x ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![x 0 * x 1, (x 0 - x 1) ^ 2, (x 0 * x 1) ^ 2,
      |x 0 * x 1| ^ ((1 : ℝ) / 3)], ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ by
      fin_cases i; change -(|x 0 * x 1| ^ ((1 : ℝ) / 3)) ≤ 0
      linarith [Real.rpow_nonneg (abs_nonneg (x 0 * x 1)) ((1 : ℝ) / 3)], fun j ↦ ?_⟩
    fin_cases j
    · change (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 - x 0 * x 1 - (1 / 4 : ℝ) * (x 0 - x 1) ^ 2 = 0
      ring
    · change (x 0 - x 1) ^ 2 - (x 0 - x 1) ^ 2 = 0; ring
    · change (x 0 * x 1) ^ 2 - (x 0 * x 1) ^ 2 = 0; ring
    · change (|x 0 * x 1| ^ ((1 : ℝ) / 3)) ^ 6 - (x 0 * x 1) ^ 2 = 0
      rw [ex1_rpow_sixth]; ring
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hgi := hz.1 0; change -(sndLp z) 3 ≤ 0 at hgi
    have hh0 := hz.2 0; have hh1 := hz.2 1; have hh2 := hz.2 2; have hh3 := hz.2 3
    change (1 / 4 : ℝ) * ((fstLp z) 0 + (fstLp z) 1) ^ 2 - (sndLp z) 0 -
      (1 / 4 : ℝ) * (sndLp z) 1 = 0 at hh0
    change ((fstLp z) 0 - (fstLp z) 1) ^ 2 - (sndLp z) 1 = 0 at hh1
    change (sndLp z) 0 ^ 2 - (sndLp z) 2 = 0 at hh2
    change (sndLp z) 3 ^ 6 - (sndLp z) 2 = 0 at hh3
    have hy0 : (sndLp z) 0 = (fstLp z) 0 * (fstLp z) 1 := by linarith
    have hy3 : (sndLp z) 3 = |(fstLp z) 0 * (fstLp z) 1| ^ ((1 : ℝ) / 3) :=
      ex1_y4_eq (by linarith) (by rw [← hy0]; linarith)
    change (sndLp z) 3 + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2 =
      |(fstLp z) 0 * (fstLp z) 1| ^ ((1 : ℝ) / 3) + (fstLp z) 0 ^ 2 + (fstLp z) 1 ^ 2
    rw [hy3]

/-- `ex1Form2` is twice continuously differentiable (`C²`). -/
theorem ex1Form2_isTwiceDifferentiable : ex1Form2.IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  let X0 := fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 0
  let X1 := fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 4)) 1
  let Y0 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 0
  let Y1 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 1
  let Y2 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 2
  let Y3 := sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 4) 3
  refine ⟨ex1Form2_isConvex, Nat.one_pos,
    (Y3.contDiff.add (X0.contDiff.pow 2)).add (X1.contDiff.pow 2),
    fun _ ↦ Y3.contDiff.neg, fun j ↦ ?_⟩
  fin_cases j
  · exact (((contDiff_const (c := (1 / 4 : ℝ))).mul
      ((X0.contDiff.add X1.contDiff).pow 2)).sub Y0.contDiff).sub
      ((contDiff_const (c := (1 / 4 : ℝ))).mul Y1.contDiff)
  · exact ((X0.contDiff.sub X1.contDiff).pow 2).sub Y1.contDiff
  · exact (Y0.contDiff.pow 2).sub Y2.contDiff
  · exact (Y3.contDiff.pow 6).sub Y2.contDiff

/-- `ex1Fun` is not convex on `ℝ²` (violating midpoint convexity between `(1, 0)` and `(0, 1)`). -/
theorem not_convexOn_ex1Fun : ¬ ConvexOn ℝ Set.univ ex1Fun := by
  intro hc
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hle := hc.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 : ex1Fun x₁ = 1 := by simp [ex1Fun_def, x₁]
  have h2 : ex1Fun x₂ = 1 := by simp [ex1Fun_def, x₂]
  have hmid : ex1Fun ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) =
      (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) + 1 / 2 := by
    have h0 : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) 0 = 1 / 2 := by simp [x₁, x₂]
    have h1' : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) 1 = 1 / 2 := by simp [x₁, x₂]
    rw [ex1Fun_def, h0, h1', show |(1 / 2 : ℝ) * (1 / 2)| = 1 / 4 by norm_num]; ring
  rw [h1, h2, hmid] at hle
  simp only [smul_eq_mul] at hle
  have hlt : (1 / 2 : ℝ) < (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show ((1 : ℝ) / 3) = (3 : ℝ)⁻¹ by norm_num,
      Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- `ex1Fun` is not globally differentiable on `ℝ²` (nondifferentiable at `(1, 0)` along
`(0, 1)`). -/
theorem not_differentiable_ex1Fun : ¬ Differentiable ℝ ex1Fun := by
  intro hd
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x₀ + t • v
  have hφ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ ex1Fun (line t)) (0 : ℝ) :=
    (hd (line 0)).comp (0 : ℝ) ((differentiableAt_const x₀).add (differentiableAt_id.smul_const v))
  have hφ_eq : ∀ t : ℝ, ex1Fun (line t) = |t| ^ ((1 : ℝ) / 3) + 1 + t ^ 2 := fun t ↦ by
    have h0 : (line t) 0 = 1 := by simp [line, x₀, v]
    have h1 : (line t) 1 = t := by simp [line, x₀, v]
    simp only [ex1Fun_def, h0, h1, one_mul, one_pow]
  have hψ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |t| ^ ((1 : ℝ) / 3)) (0 : ℝ) := by
    refine (hφ_diff.sub ((differentiableAt_const (1 : ℝ)).add
      (differentiableAt_id.pow 2))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    rw [hφ_eq t]
    ring
  let c : ℝ := deriv (fun t : ℝ ↦ |t| ^ ((1 : ℝ) / 3)) 0
  have hbdd : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t⁻¹ • (|t| ^ ((1 : ℝ) / 3) - 0) < c + 1 := by
    have h := hψ_diff.hasDerivAt.tendsto_slope_zero_right.eventually (Iio_mem_nhds (lt_add_one c))
    simpa only [zero_add, abs_zero, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbdd
  obtain ⟨δ, hδpos, hδ⟩ := hbdd
  let M : ℝ := max (|c| + 2) (1 / δ + 1)
  have hMgt : |c| + 2 ≤ M := le_max_left _ _
  have hMgt1 : 1 < M := lt_of_lt_of_le (by linarith [abs_nonneg c]) hMgt
  have hMpos : 0 < M := zero_lt_one.trans hMgt1
  let t : ℝ := M ^ (-(3 : ℝ) / 2)
  have htpos : 0 < t := Real.rpow_pos_of_pos hMpos _
  have hM_inv_lt : M⁻¹ < δ := by
    have h1 : 1 / δ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hMpos).2 (by linarith [(div_lt_iff₀ hδpos).1 h1])
  have ht_lt_inv : t < M⁻¹ := by
    rw [← Real.rpow_neg_one M]
    exact Real.rpow_lt_rpow_of_exponent_lt hMgt1 (by norm_num)
  have hlt := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; exact ht_lt_inv.trans hM_inv_lt) htpos
  have hval : t⁻¹ • (|t| ^ ((1 : ℝ) / 3) - 0) = M := by
    rw [smul_eq_mul, sub_zero, abs_of_pos htpos, ← Real.rpow_neg_one t,
      ← Real.rpow_add htpos, show (-1 : ℝ) + 1 / 3 = -(2 : ℝ) / 3 by norm_num]
    dsimp only [t]
    rw [← Real.rpow_mul hMpos.le]
    norm_num
  rw [hval] at hlt
  linarith [le_abs_self c]

end Example1

/-! ### Example 2: `f(x) = (√|⟪b₁, x⟫| - √|⟪b₂, x⟫|)²` and paper constraint discrepancy -/

section Example2

/-- Objective `f(x) = (√|⟪b₁, x⟫| - √|⟪b₂, x⟫|)²` from Example 2. -/
noncomputable def ex2PaperFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) (x : E) : ℝ :=
  (Real.sqrt |⟪b₁, x⟫| - Real.sqrt |⟪b₂, x⟫|) ^ 2

theorem ex2PaperFun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ x : E) :
    ex2PaperFun b₁ b₂ x = (Real.sqrt |⟪b₁, x⟫| - Real.sqrt |⟪b₂, x⟫|) ^ 2 := rfl

/-- Form displayed in Example 2 with quadratic constraints `y₁² - y₃ = 0` and `y₂² - y₄ = 0`. -/
noncomputable def ex2PaperForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : ConvertibleForm E (EuclideanSpace ℝ (Fin 4)) 2 4 where
  g z := ((sndLp z) 0 - (sndLp z) 1) ^ 2
  gIneq i z := match i with
    | ⟨0, _⟩ => -(sndLp z) 0
    | ⟨1, _⟩ => -(sndLp z) 1
  hEq j z := match j with
    | ⟨0, _⟩ => (sndLp z) 0 ^ 2 - (sndLp z) 2
    | ⟨1, _⟩ => (sndLp z) 1 ^ 2 - (sndLp z) 3
    | ⟨2, _⟩ => ⟪b₁, fstLp z⟫ ^ 2 - (sndLp z) 2
    | ⟨3, _⟩ => ⟪b₂, fstLp z⟫ ^ 2 - (sndLp z) 3

/-- Repaired form for `ex2PaperFun` with quartic constraints `y₁⁴ - y₃ = 0` and `y₂⁴ - y₄ = 0`. -/
noncomputable def ex2RepairedForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : ConvertibleForm E (EuclideanSpace ℝ (Fin 4)) 2 4 where
  g z := ((sndLp z) 0 - (sndLp z) 1) ^ 2
  gIneq i z := match i with
    | ⟨0, _⟩ => -(sndLp z) 0
    | ⟨1, _⟩ => -(sndLp z) 1
  hEq j z := match j with
    | ⟨0, _⟩ => (sndLp z) 0 ^ 4 - (sndLp z) 2
    | ⟨1, _⟩ => (sndLp z) 1 ^ 4 - (sndLp z) 3
    | ⟨2, _⟩ => ⟪b₁, fstLp z⟫ ^ 2 - (sndLp z) 2
    | ⟨3, _⟩ => ⟪b₂, fstLp z⟫ ^ 2 - (sndLp z) 3

private lemma ex2PaperForm_isConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : (ex2PaperForm b₁ b₂).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  let Y0 := (sndCoordCLM (E := E) (d := 4) 0).toLinearMap
  let Y1 := (sndCoordCLM (E := E) (d := 4) 1).toLinearMap
  let Y2 := (sndCoordCLM (E := E) (d := 4) 2).toLinearMap
  let Y3 := (sndCoordCLM (E := E) (d := 4) 3).toLinearMap
  let B1 := (innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₁).toLinearMap
  let B2 := (innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₂).toLinearMap
  refine ⟨convexOn_sq_comp_linear (Y0 - Y1), fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact (-Y0).convexOn convex_univ
    · exact (-Y1).convexOn convex_univ
  · fin_cases j
    · exact convexOn_sub_linear (convexOn_sq_comp_linear Y0) Y2
    · exact convexOn_sub_linear (convexOn_sq_comp_linear Y1) Y3
    · exact convexOn_sub_linear (convexOn_sq_comp_linear B1) Y2
    · exact convexOn_sub_linear (convexOn_sq_comp_linear B2) Y3

/-- `ex2PaperForm b₁ b₂` is an exact convertible form for `x ↦ (|⟪b₁, x⟫| - |⟪b₂, x⟫|)²`. -/
theorem ex2PaperForm_isExact_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : (ex2PaperForm b₁ b₂).IsExact (fun x ↦ (|⟪b₁, x⟫| - |⟪b₂, x⟫|) ^ 2) := by
  refine isExact_of_unique_value (ex2PaperForm_isConvex b₁ b₂) (fun x ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![|⟪b₁, x⟫|, |⟪b₂, x⟫|, ⟪b₁, x⟫ ^ 2, ⟪b₂, x⟫ ^ 2], ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change -|⟪b₁, x⟫| ≤ 0; linarith [abs_nonneg ⟪b₁, x⟫]
      · change -|⟪b₂, x⟫| ≤ 0; linarith [abs_nonneg ⟪b₂, x⟫]
    · fin_cases j
      · change |⟪b₁, x⟫| ^ 2 - ⟪b₁, x⟫ ^ 2 = 0; rw [sq_abs]; ring
      · change |⟪b₂, x⟫| ^ 2 - ⟪b₂, x⟫ ^ 2 = 0; rw [sq_abs]; ring
      · change ⟪b₁, x⟫ ^ 2 - ⟪b₁, x⟫ ^ 2 = 0; ring
      · change ⟪b₂, x⟫ ^ 2 - ⟪b₂, x⟫ ^ 2 = 0; ring
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hg0 := hz.1 0; have hg1 := hz.1 1
    change -(sndLp z) 0 ≤ 0 at hg0; change -(sndLp z) 1 ≤ 0 at hg1
    have h0 := hz.2 0; have h1 := hz.2 1; have h2 := hz.2 2; have h3 := hz.2 3
    change (sndLp z) 0 ^ 2 - (sndLp z) 2 = 0 at h0
    change (sndLp z) 1 ^ 2 - (sndLp z) 3 = 0 at h1
    change ⟪b₁, fstLp z⟫ ^ 2 - (sndLp z) 2 = 0 at h2
    change ⟪b₂, fstLp z⟫ ^ 2 - (sndLp z) 3 = 0 at h3
    have hy0 : (sndLp z) 0 = |⟪b₁, fstLp z⟫| := by
      have hsq : (sndLp z) 0 ^ 2 = |⟪b₁, fstLp z⟫| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg ⟪b₁, fstLp z⟫]
    have hy1 : (sndLp z) 1 = |⟪b₂, fstLp z⟫| := by
      have hsq : (sndLp z) 1 ^ 2 = |⟪b₂, fstLp z⟫| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg ⟪b₂, fstLp z⟫]
    change ((sndLp z) 0 - (sndLp z) 1) ^ 2 = (|⟪b₁, fstLp z⟫| - |⟪b₂, fstLp z⟫|) ^ 2
    rw [hy0, hy1]

/-- `ex2PaperForm b₁ b₂` is twice continuously differentiable (`C²`). -/
theorem ex2PaperForm_isTwiceDifferentiable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b₁ b₂ : E) : (ex2PaperForm b₁ b₂).IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  let Y0 := sndCoordCLM (E := E) (d := 4) 0; let Y1 := sndCoordCLM (E := E) (d := 4) 1
  let Y2 := sndCoordCLM (E := E) (d := 4) 2; let Y3 := sndCoordCLM (E := E) (d := 4) 3
  let B1 := innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₁
  let B2 := innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₂
  refine ⟨ex2PaperForm_isConvex b₁ b₂, by norm_num, (Y0.contDiff.sub Y1.contDiff).pow 2,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact Y0.contDiff.neg
    · exact Y1.contDiff.neg
  · fin_cases j
    · exact (Y0.contDiff.pow 2).sub Y2.contDiff
    · exact (Y1.contDiff.pow 2).sub Y3.contDiff
    · exact (B1.contDiff.pow 2).sub Y2.contDiff
    · exact (B2.contDiff.pow 2).sub Y3.contDiff

/-- Concrete counterexample showing `ex2PaperForm` does not represent `ex2PaperFun` on `ℝ²`
(`b₁ = (1, 0)`, `b₂ = (0, 1)`, `x = (4, 0)` evaluates to `16` under `ex2PaperForm` vs `4` under
`ex2PaperFun`). -/
theorem ex2PaperForm_not_represents_ex2PaperFun :
    let b₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ¬ (ex2PaperForm b₁ b₂).Represents (ex2PaperFun b₁ b₂) := by
  intro b₁ b₂ hrep
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  obtain ⟨yBar, hyBar, hfg, _⟩ := (ConvertibleForm.represents_iff _ _).1 hrep |>.2 x
  have hgy : (ex2PaperForm b₁ b₂).g (pairLp x yBar) = (|⟪b₁, x⟫| - |⟪b₂, x⟫|) ^ 2 := by
    simpa [fstLp_pairLp] using (ex2PaperForm_isExact_abs b₁ b₂).eq_of_mem_feasibleSet hyBar
  have h1 : ⟪b₁, x⟫ = 4 := by simp [b₁, x, EuclideanSpace.inner_single_left]
  have h2 : ⟪b₂, x⟫ = 0 := by simp [b₂, x, EuclideanSpace.inner_single_left]
  have hlhs : ex2PaperFun b₁ b₂ x = 4 := by rw [ex2PaperFun_def, h1, h2]; norm_num
  have hrhs : (ex2PaperForm b₁ b₂).g (pairLp x yBar) = 16 := by rw [hgy, h1, h2]; norm_num
  linarith

private lemma ex2RepairedForm_isConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : (ex2RepairedForm b₁ b₂).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  let Y0 := (sndCoordCLM (E := E) (d := 4) 0).toLinearMap
  let Y1 := (sndCoordCLM (E := E) (d := 4) 1).toLinearMap
  let Y2 := (sndCoordCLM (E := E) (d := 4) 2).toLinearMap
  let Y3 := (sndCoordCLM (E := E) (d := 4) 3).toLinearMap
  let B1 := (innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₁).toLinearMap
  let B2 := (innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₂).toLinearMap
  refine ⟨convexOn_sq_comp_linear (Y0 - Y1), fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact (-Y0).convexOn convex_univ
    · exact (-Y1).convexOn convex_univ
  · fin_cases j
    · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨2, rfl⟩ : Even 4) Y0) Y2
    · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨2, rfl⟩ : Even 4) Y1) Y3
    · exact convexOn_sub_linear (convexOn_sq_comp_linear B1) Y2
    · exact convexOn_sub_linear (convexOn_sq_comp_linear B2) Y3

/-- The repaired quartic form `ex2RepairedForm b₁ b₂` is an exact convertible form for
`ex2PaperFun b₁ b₂`. -/
theorem ex2RepairedForm_isExact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b₁ b₂ : E) : (ex2RepairedForm b₁ b₂).IsExact (ex2PaperFun b₁ b₂) := by
  refine isExact_of_unique_value (ex2RepairedForm_isConvex b₁ b₂) (fun x ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![Real.sqrt |⟪b₁, x⟫|, Real.sqrt |⟪b₂, x⟫|, ⟪b₁, x⟫ ^ 2, ⟪b₂, x⟫ ^ 2],
      ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change -Real.sqrt |⟪b₁, x⟫| ≤ 0; linarith [Real.sqrt_nonneg |⟪b₁, x⟫|]
      · change -Real.sqrt |⟪b₂, x⟫| ≤ 0; linarith [Real.sqrt_nonneg |⟪b₂, x⟫|]
    · fin_cases j
      · change Real.sqrt |⟪b₁, x⟫| ^ 4 - ⟪b₁, x⟫ ^ 2 = 0
        rw [show Real.sqrt |⟪b₁, x⟫| ^ 4 = (Real.sqrt |⟪b₁, x⟫| ^ 2) ^ 2 by ring,
          Real.sq_sqrt (abs_nonneg _), sq_abs]; ring
      · change Real.sqrt |⟪b₂, x⟫| ^ 4 - ⟪b₂, x⟫ ^ 2 = 0
        rw [show Real.sqrt |⟪b₂, x⟫| ^ 4 = (Real.sqrt |⟪b₂, x⟫| ^ 2) ^ 2 by ring,
          Real.sq_sqrt (abs_nonneg _), sq_abs]; ring
      · change ⟪b₁, x⟫ ^ 2 - ⟪b₁, x⟫ ^ 2 = 0; ring
      · change ⟪b₂, x⟫ ^ 2 - ⟪b₂, x⟫ ^ 2 = 0; ring
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hg0 := hz.1 0; have hg1 := hz.1 1
    change -(sndLp z) 0 ≤ 0 at hg0; change -(sndLp z) 1 ≤ 0 at hg1
    have h0 := hz.2 0; have h1 := hz.2 1; have h2 := hz.2 2; have h3 := hz.2 3
    change (sndLp z) 0 ^ 4 - (sndLp z) 2 = 0 at h0
    change (sndLp z) 1 ^ 4 - (sndLp z) 3 = 0 at h1
    change ⟪b₁, fstLp z⟫ ^ 2 - (sndLp z) 2 = 0 at h2
    change ⟪b₂, fstLp z⟫ ^ 2 - (sndLp z) 3 = 0 at h3
    have hy0_sq : (sndLp z) 0 ^ 2 = |⟪b₁, fstLp z⟫| := by
      have hsq : ((sndLp z) 0 ^ 2) ^ 2 = |⟪b₁, fstLp z⟫| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [sq_nonneg ((sndLp z) 0), abs_nonneg ⟪b₁, fstLp z⟫]
    have hy1_sq : (sndLp z) 1 ^ 2 = |⟪b₂, fstLp z⟫| := by
      have hsq : ((sndLp z) 1 ^ 2) ^ 2 = |⟪b₂, fstLp z⟫| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [sq_nonneg ((sndLp z) 1), abs_nonneg ⟪b₂, fstLp z⟫]
    have hy0 : (sndLp z) 0 = Real.sqrt |⟪b₁, fstLp z⟫| := by
      rw [← hy0_sq, Real.sqrt_sq (by linarith)]
    have hy1 : (sndLp z) 1 = Real.sqrt |⟪b₂, fstLp z⟫| := by
      rw [← hy1_sq, Real.sqrt_sq (by linarith)]
    change ((sndLp z) 0 - (sndLp z) 1) ^ 2 = ex2PaperFun b₁ b₂ (fstLp z)
    rw [ex2PaperFun_def, hy0, hy1]

/-- `ex2RepairedForm b₁ b₂` is twice continuously differentiable (`C²`). -/
theorem ex2RepairedForm_isTwiceDifferentiable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b₁ b₂ : E) : (ex2RepairedForm b₁ b₂).IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  let Y0 := sndCoordCLM (E := E) (d := 4) 0; let Y1 := sndCoordCLM (E := E) (d := 4) 1
  let Y2 := sndCoordCLM (E := E) (d := 4) 2; let Y3 := sndCoordCLM (E := E) (d := 4) 3
  let B1 := innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₁
  let B2 := innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin 4)) b₂
  refine ⟨ex2RepairedForm_isConvex b₁ b₂, by norm_num, (Y0.contDiff.sub Y1.contDiff).pow 2,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact Y0.contDiff.neg
    · exact Y1.contDiff.neg
  · fin_cases j
    · exact (Y0.contDiff.pow 4).sub Y2.contDiff
    · exact (Y1.contDiff.pow 4).sub Y3.contDiff
    · exact (B1.contDiff.pow 2).sub Y2.contDiff
    · exact (B2.contDiff.pow 2).sub Y3.contDiff

end Example2

/-! ### Example 3: Multi-classification objective `∑ i, (|⟪a i, x⟫| - b i)²` -/

section Example3

/-- Multi-classification objective `f(x) = ∑ i : Fin I, (|⟪a i, x⟫| - b i)²`. -/
noncomputable def ex3Fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : ℕ}
    (a : Fin I → E) (b : Fin I → ℝ) (x : E) : ℝ :=
  ∑ i : Fin I, (|⟪a i, x⟫| - b i) ^ 2

theorem ex3Fun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : ℕ}
    (a : Fin I → E) (b : Fin I → ℝ) (x : E) :
    ex3Fun a b x = ∑ i : Fin I, (|⟪a i, x⟫| - b i) ^ 2 := rfl

/-- Exact `C²` convertible form for `ex3Fun a b` on `E × EuclideanSpace ℝ (Fin (I + I))`. -/
noncomputable def ex3Form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : ℕ}
    (a : Fin I → E) (b : Fin I → ℝ) :
    ConvertibleForm E (EuclideanSpace ℝ (Fin (I + I))) I (I + I) where
  g z := ∑ i : Fin I, ((sndLp z) (Fin.castAdd I i) - b i) ^ 2
  gIneq i z := -(sndLp z) (Fin.castAdd I i)
  hEq j z := Fin.addCases
    (fun i ↦ (sndLp z) (Fin.castAdd I i) ^ 2 - (sndLp z) (Fin.natAdd I i))
    (fun i ↦ ⟪a i, fstLp z⟫ ^ 2 - (sndLp z) (Fin.natAdd I i)) j

private lemma ex3Form_isConvex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : ℕ}
    (a : Fin I → E) (b : Fin I → ℝ) : (ex3Form a b).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  refine ⟨convexOn_finset_sum Finset.univ fun i _ ↦
      convexOn_even_pow_comp_affine even_two
        (sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).toLinearMap (b i),
    fun i ↦ (-(sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).toLinearMap).convexOn
      convex_univ,
    fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j⟩
  · simp only [ex3Form, Fin.addCases_left]
    exact convexOn_sub_linear
      (convexOn_sq_comp_linear (sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).toLinearMap)
      (sndCoordCLM (E := E) (d := I + I) (Fin.natAdd I i)).toLinearMap
  · simp only [ex3Form, Fin.addCases_right]
    exact convexOn_sub_linear
      (convexOn_sq_comp_linear
        (innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin (I + I))) (a i)).toLinearMap)
      (sndCoordCLM (E := E) (d := I + I) (Fin.natAdd I i)).toLinearMap

/-- `ex3Form a b` is an exact convertible form for `ex3Fun a b`. -/
theorem ex3Form_isExact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : ℕ}
    (a : Fin I → E) (b : Fin I → ℝ) : (ex3Form a b).IsExact (ex3Fun a b) := by
  refine isExact_of_unique_value (ex3Form_isConvex a b) (fun x ↦ ?_) (fun z hz ↦ ?_)
  · let yFun : Fin (I + I) → ℝ :=
      Fin.addCases (fun k : Fin I ↦ |⟪a k, x⟫|) (fun k : Fin I ↦ ⟪a k, x⟫ ^ 2)
    let y : EuclideanSpace ℝ (Fin (I + I)) := WithLp.toLp 2 yFun
    have hyL : ∀ i : Fin I, y (Fin.castAdd I i) = |⟪a i, x⟫| :=
      fun i ↦ by simp [y, yFun]
    have hyR : ∀ i : Fin I, y (Fin.natAdd I i) = ⟪a i, x⟫ ^ 2 :=
      fun i ↦ by simp only [y, yFun, Fin.addCases_right]
    refine ⟨y, ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ by
        change -(y (Fin.castAdd I i)) ≤ 0
        rw [hyL i]
        linarith [abs_nonneg ⟪a i, x⟫],
      fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j⟩
    · simp only [ex3Form, Fin.addCases_left, sndLp_pairLp, hyL i, hyR i, sq_abs, sub_self]
    · simp only [ex3Form, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp, hyR i, sub_self]
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    change ∑ i : Fin I, ((sndLp z) (Fin.castAdd I i) - b i) ^ 2 = ex3Fun a b (fstLp z)
    rw [ex3Fun_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hz.1 i; change -(sndLp z) (Fin.castAdd I i) ≤ 0 at hi
    have hl := hz.2 (Fin.castAdd I i); have hr := hz.2 (Fin.natAdd I i)
    simp only [ex3Form, Fin.addCases_left, Fin.addCases_right] at hl hr
    have hsq : (sndLp z) (Fin.castAdd I i) ^ 2 = |⟪a i, fstLp z⟫| ^ 2 := by
      rw [sq_abs]; linarith
    have hy : (sndLp z) (Fin.castAdd I i) = |⟪a i, fstLp z⟫| := by
      nlinarith [abs_nonneg ⟪a i, fstLp z⟫]
    rw [hy]

/-- For `0 < I`, `ex3Form a b` is twice continuously differentiable (`C²`). -/
theorem ex3Form_isTwiceDifferentiable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : ℕ} (hI : 0 < I) (a : Fin I → E) (b : Fin I → ℝ) :
    (ex3Form a b).IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  refine ⟨ex3Form_isConvex a b, hI,
    ContDiff.sum (s := Finset.univ) fun i _ ↦
      ((sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).contDiff.sub
        (contDiff_const (c := b i))).pow 2,
    fun i ↦ (sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).contDiff.neg,
    fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j⟩
  · simp only [ex3Form, Fin.addCases_left]
    exact ((sndCoordCLM (E := E) (d := I + I) (Fin.castAdd I i)).contDiff.pow 2).sub
      (sndCoordCLM (E := E) (d := I + I) (Fin.natAdd I i)).contDiff
  · simp only [ex3Form, Fin.addCases_right]
    exact ((innerFstCLM (E := E) (F := EuclideanSpace ℝ (Fin (I + I))) (a i)).contDiff.pow 2).sub
      (sndCoordCLM (E := E) (d := I + I) (Fin.natAdd I i)).contDiff

/-- Concrete nonconvexity witness for `ex3Fun` (`I = 1` on `EuclideanSpace ℝ (Fin 1)` with
`a 0 = 1`, `b 0 = 1`). -/
theorem not_convexOn_ex3Fun_unit :
    ¬ ConvexOn ℝ Set.univ
      (ex3Fun (E := EuclideanSpace ℝ (Fin 1)) (fun _ : Fin 1 ↦ EuclideanSpace.single 0 1)
        (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  intro hc
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by ext i; fin_cases i; simp [x₁, x₂]
  have hle := hc.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hle
  simp only [ex3Fun_def, Fin.sum_univ_one, EuclideanSpace.inner_single_left, x₁, x₂,
    inner_zero_right, abs_zero, zero_sub, neg_sq, one_pow, smul_eq_mul] at hle
  norm_num at hle

end Example3

/-! ### Example 4: `ℓ₀`-regularized objective `λ ‖x‖₀ + b(x)` -/

section Example4

/-- Cardinality (`ℓ₀` pseudo-norm) of the support of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l0Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card

theorem l0Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l0Norm x = (Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)).card := rfl

/-- `ℓ₀`-regularized objective `f(x) = λ ‖x‖₀ + b(x)` from Example 4. -/
noncomputable def ex4Fun {n : ℕ} (lam : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (l0Norm x : ℝ) + b x

theorem ex4Fun_def {n : ℕ} (lam : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ex4Fun lam b x = lam * (l0Norm x : ℝ) + b x := rfl

/-- Convertible form for `ex4Fun lam b` with `s = n + n`, `r = n + n + n`, and `2n` auxiliary
variables `y ∈ EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def ex4Form {n : ℕ} (lam : ℝ) (b : EuclideanSpace ℝ (Fin n) → ℝ) :
    ConvertibleForm (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + n)))
      (n + n) (n + n + n) where
  g z := lam * (∑ i : Fin n, (sndLp z) (Fin.castAdd n i)) + b (fstLp z)
  gIneq i z := Fin.addCases
    (fun k ↦ -(sndLp z) (Fin.castAdd n k))
    (fun k ↦ (sndLp z) (Fin.castAdd n k) - 1) i
  hEq j z := Fin.addCases
    (fun j' ↦ Fin.addCases
      (fun k ↦ ((fstLp z) k + (sndLp z) (Fin.castAdd n k) - 1) ^ 2 -
        (sndLp z) (Fin.natAdd n k))
      (fun k ↦ (fstLp z) k ^ 2 + ((sndLp z) (Fin.castAdd n k) - 1) ^ 2 -
        (sndLp z) (Fin.natAdd n k)) j')
    (fun k ↦ (sndLp z) (Fin.castAdd n k) ^ 2 - (sndLp z) (Fin.castAdd n k)) j

private lemma ex4Form_isConvex {n : ℕ} (lam : ℝ) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ConvexOn ℝ Set.univ b) : (ex4Form lam b).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  refine ⟨?_, fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
      fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
  · let L : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + n))) →ₗ[ℝ] ℝ :=
      lam • (∑ i : Fin n, (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
        (Fin.castAdd n i)).toLinearMap)
    have hL : ConvexOn ℝ Set.univ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin (n + n))) ↦
        lam * (∑ i : Fin n, (sndLp z) (Fin.castAdd n i))) :=
      (L.convexOn convex_univ).congr fun z _ ↦ by
        simp [L, LinearMap.sum_apply, smul_eq_mul, sndCoordCLM, coordCLM]
    exact hL.add (convexOn_comp_linear hb fstLpCLM.toLinearMap)
  · simp only [ex4Form, Fin.addCases_left]
    exact (-(sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
      (Fin.castAdd n k)).toLinearMap).convexOn convex_univ
  · simp only [ex4Form, Fin.addCases_right]
    exact convexOn_linear_sub_const
      (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.castAdd n k)).toLinearMap 1
  · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
    · simp only [ex4Form, Fin.addCases_left]
      exact convexOn_sub_linear
        (convexOn_even_pow_comp_affine even_two
          ((fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n))) k).toLinearMap +
            (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
              (Fin.castAdd n k)).toLinearMap) 1)
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.natAdd n k)).toLinearMap
    · simp only [ex4Form, Fin.addCases_left, Fin.addCases_right]
      exact convexOn_sub_linear
        ((convexOn_sq_comp_linear
          (fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n))) k).toLinearMap).add
          (convexOn_even_pow_comp_affine even_two
            (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
              (Fin.castAdd n k)).toLinearMap 1))
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.natAdd n k)).toLinearMap
  · simp only [ex4Form, Fin.addCases_right]
    exact convexOn_sub_linear
      (convexOn_sq_comp_linear
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.castAdd n k)).toLinearMap)
      (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.castAdd n k)).toLinearMap

/-- When `b` is convex and `0 ≤ lam`, `ex4Form lam b` represents `ex4Fun lam b`. -/
theorem ex4Form_represents {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) {b : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : ConvexOn ℝ Set.univ b) : (ex4Form lam b).Represents (ex4Fun lam b) := by
  classical
  rw [ConvertibleForm.represents_iff]
  refine ⟨ex4Form_isConvex lam hb, fun x ↦ ?_⟩
  let ind : Fin n → ℝ := fun k ↦ if x k ≠ 0 then 1 else 0
  let yFun : Fin (n + n) → ℝ := Fin.addCases ind (fun k ↦ (x k) ^ 2 + (ind k - 1) ^ 2)
  let yBar : EuclideanSpace ℝ (Fin (n + n)) := WithLp.toLp 2 yFun
  have hyL : ∀ k : Fin n, yBar (Fin.castAdd n k) = ind k := fun k ↦ by simp [yBar, yFun]
  have hyR : ∀ k : Fin n, yBar (Fin.natAdd n k) = (x k) ^ 2 + (ind k - 1) ^ 2 :=
    fun k ↦ by simp only [yBar, yFun, Fin.addCases_right]
  have hind_mul : ∀ k : Fin n, x k * (ind k - 1) = 0 := fun k ↦ by
    by_cases hk : x k = 0 <;> simp [ind, hk]
  have hyBar : yBar ∈ (ex4Form lam b).fiberSet x := by
    rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
        fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
    · simp only [ex4Form, Fin.addCases_left, sndLp_pairLp, hyL k]
      by_cases hk : x k = 0 <;> simp [ind, hk]
    · simp only [ex4Form, Fin.addCases_right, sndLp_pairLp, hyL k]
      by_cases hk : x k = 0 <;> simp [ind, hk]
    · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
      · simp only [ex4Form, Fin.addCases_left, fstLp_pairLp, sndLp_pairLp, hyL k, hyR k]
        have hsq : (x k + ind k - 1) ^ 2 = (x k) ^ 2 + (ind k - 1) ^ 2 := by
          linear_combination 2 * hind_mul k
        linarith
      · simp only [ex4Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp,
          hyL k, hyR k]
        ring
    · simp only [ex4Form, Fin.addCases_right, sndLp_pairLp, hyL k]
      by_cases hk : x k = 0 <;> simp [ind, hk]
  have hsum_ind : ∑ k : Fin n, ind k = (l0Norm x : ℝ) := by
    rw [l0Norm_def]
    simp only [ind, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have hfg : ex4Fun lam b x = (ex4Form lam b).g (pairLp x yBar) := by
    rw [ex4Fun_def]
    change lam * (l0Norm x : ℝ) + b x = lam * (∑ k : Fin n, yBar (Fin.castAdd n k)) + b x
    simp_rw [hyL, hsum_ind]
  refine ⟨yBar, hyBar, hfg, fun y hy ↦ ?_⟩
  rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
  have hcoord : ∀ k : Fin n, ind k ≤ y (Fin.castAdd n k) := fun k ↦ by
    have hbin := hy.2 (Fin.natAdd (n + n) k)
    simp only [ex4Form, Fin.addCases_right, sndLp_pairLp] at hbin
    have h01 : y (Fin.castAdd n k) = 0 ∨ y (Fin.castAdd n k) = 1 := by
      rcases mul_eq_zero.1 (show y (Fin.castAdd n k) * (y (Fin.castAdd n k) - 1) = 0 by linarith)
        with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    by_cases hk : x k = 0
    · simp only [ind, hk, ne_eq, not_true_eq_false, ↓reduceIte]
      rcases h01 with h0 | h1 <;> linarith
    · simp only [ind, hk, ne_eq, not_false_eq_true, ↓reduceIte]
      have he1 := hy.2 (Fin.castAdd n (Fin.castAdd n k))
      have he2 := hy.2 (Fin.castAdd n (Fin.natAdd n k))
      simp only [ex4Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp]
        at he1 he2
      rcases mul_eq_zero.1 (show x k * (y (Fin.castAdd n k) - 1) = 0 by nlinarith) with hx0 | hy1
      · exact absurd hx0 hk
      · linarith
  change lam * (∑ k : Fin n, yBar (Fin.castAdd n k)) + b x ≤
    lam * (∑ k : Fin n, y (Fin.castAdd n k)) + b x
  simp_rw [hyL]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcoord k) hlam) _

/-- For `0 < n` and convex `C²` function `b`, `ex4Form lam b` is twice continuously
differentiable. -/
theorem ex4Form_isTwiceDifferentiable {n : ℕ} (hn : 0 < n) (lam : ℝ)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ConvexOn ℝ Set.univ b) (hb2 : ContDiff ℝ 2 b) :
    (ex4Form lam b).IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  refine ⟨ex4Form_isConvex lam hb, Nat.add_pos_left hn n,
    (contDiff_const.mul (ContDiff.sum (s := Finset.univ) fun k _ ↦
      (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
        (Fin.castAdd n k)).contDiff)).add (hb2.comp contDiff_fstLp),
    fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
    fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
  · simp only [ex4Form, Fin.addCases_left]
    exact (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
      (Fin.castAdd n k)).contDiff.neg
  · simp only [ex4Form, Fin.addCases_right]
    exact (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
      (Fin.castAdd n k)).contDiff.sub contDiff_const
  · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
    · simp only [ex4Form, Fin.addCases_left]
      exact ((((fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n))) k).contDiff.add
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
          (Fin.castAdd n k)).contDiff).sub contDiff_const).pow 2).sub
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.natAdd n k)).contDiff
    · simp only [ex4Form, Fin.addCases_left, Fin.addCases_right]
      exact ((((fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n))) k).contDiff.pow 2).add
        (((sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
          (Fin.castAdd n k)).contDiff.sub contDiff_const).pow 2))).sub
        (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.natAdd n k)).contDiff
  · simp only [ex4Form, Fin.addCases_right]
    exact ((sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n)
      (Fin.castAdd n k)).contDiff.pow 2).sub
      (sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.castAdd n k)).contDiff

/-- For `0 < n` and `lam ≠ 0`, `ex4Form lam b` is not exact for `ex4Fun lam b` (at `x = 0`,
`y = (1, …, 1, 0, …, 0)` is feasible with lifted objective `lam * n + b 0 ≠ b 0`). -/
theorem ex4Form_not_isExact {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) : ¬ (ex4Form lam b).IsExact (ex4Fun lam b) := by
  intro hex
  let yFun : Fin (n + n) → ℝ := Fin.addCases (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (0 : ℝ))
  let y : EuclideanSpace ℝ (Fin (n + n)) := WithLp.toLp 2 yFun
  have hyL : ∀ k : Fin n, y (Fin.castAdd n k) = 1 := fun k ↦ by simp [y, yFun]
  have hyR : ∀ k : Fin n, y (Fin.natAdd n k) = 0 :=
    fun k ↦ by simp only [y, yFun, Fin.addCases_right]
  have hz : pairLp (0 : EuclideanSpace ℝ (Fin n)) y ∈ (ex4Form lam b).feasibleSet := by
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
        fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
    · simp only [ex4Form, Fin.addCases_left, sndLp_pairLp, hyL k]; norm_num
    · simp only [ex4Form, Fin.addCases_right, sndLp_pairLp, hyL k]; norm_num
    · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
      · simp only [ex4Form, Fin.addCases_left, fstLp_pairLp, sndLp_pairLp, PiLp.zero_apply,
          hyL k, hyR k]
        norm_num
      · simp only [ex4Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp,
          PiLp.zero_apply, hyL k, hyR k]
        norm_num
    · simp only [ex4Form, Fin.addCases_right, sndLp_pairLp, hyL k]; norm_num
  have heq := hex.eq_of_mem_feasibleSet hz
  change lam * (∑ k : Fin n, y (Fin.castAdd n k)) + b 0 = ex4Fun lam b 0 at heq
  simp_rw [hyL] at heq
  rw [ex4Fun_def, l0Norm_def,
    show (Finset.univ.filter (fun i : Fin n ↦ (0 : EuclideanSpace ℝ (Fin n)) i ≠ 0)).card = 0 by
      simp] at heq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_zero, mul_zero, zero_add] at heq
  rcases mul_eq_zero.1 (show lam * (n : ℝ) = 0 by linarith) with h1 | h2
  · exact hlam h1
  · exact (Nat.cast_ne_zero.2 hn.ne') h2

/-- The `ℓ₀` pseudo-norm `x ↦ (l0Norm x : ℝ)` is discontinuous on `EuclideanSpace ℝ (Fin n)` for
every `0 < n` (jumping from `0` at `0` to `1` along `t • e₀` as `t → 0⁺`). -/
theorem not_continuous_l0Norm {n : ℕ} (hn : 0 < n) :
    ¬ Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Norm x : ℝ)) := by
  intro hc
  have h0 : (l0Norm (0 : EuclideanSpace ℝ (Fin n)) : ℝ) = 0 := by
    simp [l0Norm_def]
  have hmem : {r : ℝ | r < 1 / 2} ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
  have hnhds : (fun x : EuclideanSpace ℝ (Fin n) ↦ (l0Norm x : ℝ)) ⁻¹' {r : ℝ | r < 1 / 2} ∈
      nhds (0 : EuclideanSpace ℝ (Fin n)) :=
    hc.continuousAt (by simpa [h0] using hmem)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδpos, hball⟩ := hnhds
  let i0 : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) := (δ / 2) • EuclideanSpace.single i0 (1 : ℝ)
  have hx_norm : dist x 0 < δ := by
    have h1 : ‖(EuclideanSpace.single i0 (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), h1, mul_one]; linarith
  have hlt : (l0Norm x : ℝ) < 1 / 2 := hball hx_norm
  have hge : (1 : ℝ) ≤ (l0Norm x : ℝ) := by
    have hcard : 1 ≤ l0Norm x := by
      rw [l0Norm_def, Finset.one_le_card]
      refine ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have hx0 : x i0 = δ / 2 := by simp [x]
      rw [hx0]; linarith
    exact_mod_cast hcard
  linarith

/-- `ex1Form1` and `ex1Form2` are distinct convertible nonconvex forms for `ex1Fun`. -/
theorem ex1Form1_ne_ex1Form2 : ex1Form1 ≠ ex1Form2 := by
  intro h
  have h1 := congrFun (congrFun (congrArg ConvertibleForm.hEq h) 1)
    (pairLp (WithLp.toLp 2 ![(1 : ℝ), 1]) (0 : EuclideanSpace ℝ (Fin 4)))
  change ((1 : ℝ) ^ 2 + 1 ^ 2 - 0 : ℝ) = ((1 : ℝ) - 1) ^ 2 - 0 at h1
  norm_num at h1

end Example4

end Papers.arxiv_2201_04264
