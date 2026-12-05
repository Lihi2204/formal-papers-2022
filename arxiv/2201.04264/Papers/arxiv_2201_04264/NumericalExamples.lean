module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import «Papers».arxiv_2201_04264.Examples

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convertible Nonconvex Functions: Numerical Benchmark Examples (Examples 7–9)

Formalization of three numerical benchmark optimization problems and their lifted convertible
nonconvex forms: the two-dimensional six-hump camel polynomial on `[-3, 3]²` (with erratum witness
and repaired forms), the nonsmooth `ℓ∞–ℓ₁` discrepancy objective on `ℝⁿ`, and the `ℓ₀`-regularized
weighted linear least-squares objective on `ℝⁿ`. All results are proved under standard Lean axioms.

## Main declarations

- **Six-hump camel polynomial**: `ex7Fun`, `ex7Fun_def`, `ex7Box`, `ex7Box_def`, `mem_ex7Box_iff`,
  `ex7Fun_nonneg`, `ex7Fun_eq_zero_iff`, `ex7Fun_isMinOn_univ`, `ex7Fun_isMinOn_box`,
  `not_convexOn_ex7Fun`, `ex7PaperForm`, `ex7PaperForm_not_exact_on_box`, `ex7BoxForm`,
  `ex7BoxForm_isTwiceDifferentiable`, `ex7BoxForm_feasibleSet_iff`, `ex7BoxForm_g_eq_ex7Fun`,
  `ex7BoxForm_isMinOn_zero`, `ex7UnconstrainedForm`, `ex7UnconstrainedForm_isExact`.
- **Nonsmooth `ℓ∞–ℓ₁` discrepancy**: `ex8Fun`, `ex8Fun_def`, `ex8Fun_nonneg`,
  `ex8Fun_eq_zero_iff`, `ex8Fun_isMinOn_iff`, `not_convexOn_ex8Fun`, `ex8Form`,
  `ex8Form_represents`, `ex8Form_isTwiceDifferentiable`, `ex8Form_not_isExact`.
- **Sparse `ℓ₀`-regularized least squares**: `ex9Fun`, `ex9Fun_def`, `ex9Form`,
  `ex9Form_represents`, `ex9Form_contDiff`, `ex9Form_not_isExact`.

## Source correspondence

Anchored to Section 6 (`arXiv:2201.04264v1`, lines 1020–1076) of
`CNP2_arXiv.tex`:
- Example 7 (`(EX7)`, lines 1020–1033): `ex7Fun`, `ex7Box`, optimality of `(0, 0)`
  (`ex7Fun_isMinOn_univ`, `ex7Fun_isMinOn_box`), nonconvexity (`not_convexOn_ex7Fun`), printed
  form discrepancy (`ex7PaperForm`, `ex7PaperForm_not_exact_on_box`), repaired box-constrained `C²`
  form (`ex7BoxForm`), and unconstrained exact form (`ex7UnconstrainedForm`).
- Example 8 (`(EX8)`, lines 1036–1051): `ex8Fun`, global minimizers `x* = (±α, …, ±α)` with value
  `0` (`ex8Fun_nonneg`, `ex8Fun_eq_zero_iff`, `ex8Fun_isMinOn_iff`), nonconvexity
  (`not_convexOn_ex8Fun`), and `C²` representing (non-exact) form (`ex8Form`).
- Example 9 (`(EX9)`, lines 1065–1076): `ex9Fun`, `ex9Form`, representation for `0 ≤ λ`
  (`ex9Form_represents`), `C²` smoothness (`ex9Form_contDiff`), and non-exactness for `λ ≠ 0`
  (`ex9Form_not_isExact`).

## Formalization notes

1. Example 7 (`arXiv:2201.04264v1`, lines 1028–1029): the displayed convertible form for `(EX7)`
   contains two typographic discrepancies. Line 1028 prints `-x₄ - 3 ≤ 0` for the fourth box
   inequality instead of `x₂ - 3 ≤ 0` (the variable `x` lies in `ℝ²`), and line 1029 prints the
   second equality constraint as `x₂⁶ - y₂ = 0` instead of `x₁⁶ - y₂ = 0`. With `x₂⁶ - y₂ = 0`
   (even after fixing the box constraint to `x₂ - 3 ≤ 0`), `x = (1, 0) ∈ [-3, 3]²` and
   `y = (1, 0, 1)` give lifted objective `19 / 20 ≠ 67 / 60 = f(1, 0)`
   (`ex7PaperForm_not_exact_on_box`). Replacing `x₂⁶ - y₂ = 0` with `x₁⁶ - y₂ = 0` restores exact
   agreement on the box feasible set (`ex7BoxForm_g_eq_ex7Fun`) and global exactness without box
   inequalities (`ex7UnconstrainedForm_isExact`).
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

/-! ### Private convexity and coordinate-map helpers -/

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
  (Even.convexOn_pow (𝕜 := ℝ) hk).comp_linearMap L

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

/-! ### Six-hump camel polynomial on `[-3, 3]²` -/

section Ex7

/-- Six-hump camel polynomial objective
`f(x₀, x₁) = 2 x₀² - (21 / 20) x₀⁴ + (1 / 6) x₀⁶ - x₀ x₁ + x₁²` on `ℝ²`. -/
noncomputable def ex7Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * x 0 ^ 2 - (21 / 20 : ℝ) * x 0 ^ 4 + (1 / 6 : ℝ) * x 0 ^ 6 - x 0 * x 1 + x 1 ^ 2

/-- Unfolding formula for `ex7Fun`. -/
theorem ex7Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex7Fun x =
      2 * x 0 ^ 2 - (21 / 20 : ℝ) * x 0 ^ 4 + (1 / 6 : ℝ) * x 0 ^ 6 - x 0 * x 1 + x 1 ^ 2 := rfl

/-- Box constraint set `[-3, 3]² ⊂ ℝ²`. -/
def ex7Box : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 3 ∧ |x 1| ≤ 3}

/-- Unfolding formula for `ex7Box`. -/
theorem ex7Box_def : ex7Box = {x | |x 0| ≤ 3 ∧ |x 1| ≤ 3} := rfl

/-- Membership characterization for `ex7Box`. -/
@[simp, grind =] theorem mem_ex7Box_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex7Box ↔ |x 0| ≤ 3 ∧ |x 1| ≤ 3 := Iff.rfl

private lemma ex7Fun_sos (x : EuclideanSpace ℝ (Fin 2)) :
    ex7Fun x = (x 1 - x 0 / 2) ^ 2 +
      x 0 ^ 2 * ((1 / 6 : ℝ) * (x 0 ^ 2 - 63 / 20) ^ 2 + 77 / 800) := by
  rw [ex7Fun_def]; ring

/-- `ex7Fun` is globally nonnegative on `ℝ²`. -/
theorem ex7Fun_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ex7Fun x := by
  rw [ex7Fun_sos]; positivity

/-- `ex7Fun x = 0` holds if and only if `x = 0`. -/
theorem ex7Fun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) : ex7Fun x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [ex7Fun_def]⟩
  rw [ex7Fun_sos] at h
  have h1 : 0 ≤ (x 1 - x 0 / 2) ^ 2 := sq_nonneg _
  have hpos : (0 : ℝ) < (1 / 6 : ℝ) * (x 0 ^ 2 - 63 / 20) ^ 2 + 77 / 800 := by positivity
  have h2 : 0 ≤ x 0 ^ 2 * ((1 / 6 : ℝ) * (x 0 ^ 2 - 63 / 20) ^ 2 + 77 / 800) := by positivity
  have hx0 : x 0 = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith)).resolve_right hpos.ne')
  have hx1 : x 1 = 0 := by
    have hsub := sq_eq_zero_iff.1 (show (x 1 - x 0 / 2) ^ 2 = 0 by linarith)
    linarith
  ext i; fin_cases i <;> simpa using ‹_›

/-- The origin `0` is a global minimizer of `ex7Fun` on `ℝ²`. -/
theorem ex7Fun_isMinOn_univ : IsMinOn ex7Fun Set.univ 0 :=
  isMinOn_univ_iff.2 fun x ↦ (ex7Fun_eq_zero_iff 0).2 rfl ▸ ex7Fun_nonneg x

/-- The origin `0` minimizes `ex7Fun` on the box `ex7Box`. -/
theorem ex7Fun_isMinOn_box : IsMinOn ex7Fun ex7Box 0 :=
  ex7Fun_isMinOn_univ.of_subset (subset_univ _)

/-- `ex7Fun` is not convex on `ℝ²` (violating midpoint convexity between `(0, 0)` and `(2, 0)`). -/
theorem not_convexOn_ex7Fun : ¬ ConvexOn ℝ Set.univ ex7Fun := by
  intro hc
  let x₁ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  have hle := hc.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h1 : ex7Fun x₁ = 0 := by simp [ex7Fun_def, x₁]
  have h2 : ex7Fun x₂ = 28 / 15 := by
    rw [ex7Fun_def, show x₂ 0 = 2 from rfl, show x₂ 1 = 0 from rfl]; norm_num
  have hmid : ex7Fun ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 67 / 60 := by
    rw [ex7Fun_def,
      show ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) 0 = 1 by
        change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1; norm_num,
      show ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) 1 = 0 by
        change (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0; norm_num]
    norm_num
  rw [h1, h2, hmid] at hle; simp only [smul_eq_mul] at hle; norm_num at hle

/-- Repaired box-constrained convertible form for `ex7Fun` on `ex7Box` using `x₀⁶ - y₁ = 0`. -/
noncomputable def ex7BoxForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) 4 3 where
  g z := 2 * fstLp z 0 ^ 2 - (21 / 20 : ℝ) * sndLp z 0 + (1 / 6 : ℝ) * sndLp z 1 +
    (1 / 2 : ℝ) * (fstLp z 0 - fstLp z 1) ^ 2 - (1 / 2 : ℝ) * sndLp z 2 + fstLp z 1 ^ 2
  gIneq i z := match i with
    | ⟨0, _⟩ => -fstLp z 0 - 3
    | ⟨1, _⟩ => fstLp z 0 - 3
    | ⟨2, _⟩ => -fstLp z 1 - 3
    | ⟨3, _⟩ => fstLp z 1 - 3
  hEq j z := match j with
    | ⟨0, _⟩ => fstLp z 0 ^ 4 - sndLp z 0
    | ⟨1, _⟩ => fstLp z 0 ^ 6 - sndLp z 1
    | ⟨2, _⟩ => fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 2

/-- Convertible form using the printed equality constraint `x₁⁶ - y₁ = 0` together with the four
box inequalities `-x₀ - 3 ≤ 0`, `x₀ - 3 ≤ 0`, `-x₁ - 3 ≤ 0`, `x₁ - 3 ≤ 0`. -/
noncomputable def ex7PaperForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) 4 3 where
  g := ex7BoxForm.g
  gIneq := ex7BoxForm.gIneq
  hEq j z := match j with
    | ⟨0, _⟩ => fstLp z 0 ^ 4 - sndLp z 0
    | ⟨1, _⟩ => fstLp z 1 ^ 6 - sndLp z 1
    | ⟨2, _⟩ => fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 2

/-- Unconstrained repaired convertible form for `ex7Fun` on all of `ℝ²` (no box inequalities). -/
noncomputable def ex7UnconstrainedForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) 0 3 where
  g := ex7BoxForm.g
  gIneq i := Fin.elim0 i
  hEq := ex7BoxForm.hEq

/-- Counterexample showing `ex7PaperForm` fails to match `ex7Fun` on `ex7Box`: at `x = (1, 0)` and
`y = (1, 0, 1)`, the pair is feasible with lifted objective `19 / 20 ≠ 67 / 60 = ex7Fun x`. -/
theorem ex7PaperForm_not_exact_on_box :
    ∃ z ∈ ex7PaperForm.feasibleSet, fstLp z ∈ ex7Box ∧ ex7PaperForm.g z ≠ ex7Fun (fstLp z) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 1]
  refine ⟨pairLp x y, ?_, ?_, ?_⟩
  · rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        (dsimp only [ex7PaperForm, ex7BoxForm]; rw [fstLp_pairLp]; norm_num [x])
    · fin_cases j <;>
        (dsimp only [ex7PaperForm]; rw [fstLp_pairLp, sndLp_pairLp]; simp [x, y])
  · rw [fstLp_pairLp, mem_ex7Box_iff]; change |(1 : ℝ)| ≤ 3 ∧ |(0 : ℝ)| ≤ 3; norm_num
  · rw [fstLp_pairLp, ex7Fun_def]
    dsimp only [ex7PaperForm, ex7BoxForm]; rw [fstLp_pairLp, sndLp_pairLp]
    norm_num [x, y]

private noncomputable def ex7X (i : Fin 2) :=
  fstCoordCLM (d := 2) (F := EuclideanSpace ℝ (Fin 3)) i

private noncomputable def ex7Y (j : Fin 3) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin 2)) (d := 3) j

private lemma ex7_convexOn_g : ConvexOn ℝ Set.univ ex7BoxForm.g := by
  let L := (-(21 / 20 : ℝ)) • (ex7Y 0).toLinearMap + (1 / 6 : ℝ) • (ex7Y 1).toLinearMap +
    (-(1 / 2 : ℝ)) • (ex7Y 2).toLinearMap
  have hquad := (((convexOn_sq_comp_linear (ex7X 0).toLinearMap).smul
      (by norm_num : (0 : ℝ) ≤ 2)).add
    ((convexOn_sq_comp_linear ((ex7X 0).toLinearMap - (ex7X 1).toLinearMap)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2))).add
    (convexOn_sq_comp_linear (ex7X 1).toLinearMap)
  exact (hquad.add (L.convexOn convex_univ)).congr fun z _ ↦ by
    change (2 * fstLp z 0 ^ 2 + (1 / 2 : ℝ) * (fstLp z 0 - fstLp z 1) ^ 2 + fstLp z 1 ^ 2) +
      ((-(21 / 20 : ℝ)) * sndLp z 0 + (1 / 6 : ℝ) * sndLp z 1 + (-(1 / 2 : ℝ)) * sndLp z 2) =
      ex7BoxForm.g z
    dsimp only [ex7BoxForm]; ring

private lemma ex7_convexOn_hEq (j : Fin 3) : ConvexOn ℝ Set.univ (ex7BoxForm.hEq j) := by
  fin_cases j
  · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨2, rfl⟩ : Even 4)
      (ex7X 0).toLinearMap) (ex7Y 0).toLinearMap
  · exact convexOn_sub_linear (convexOn_even_pow_comp_linear (⟨3, rfl⟩ : Even 6)
      (ex7X 0).toLinearMap) (ex7Y 1).toLinearMap
  · exact convexOn_sub_linear ((convexOn_sq_comp_linear (ex7X 0).toLinearMap).add
      (convexOn_sq_comp_linear (ex7X 1).toLinearMap)) (ex7Y 2).toLinearMap

private lemma ex7BoxForm_isConvex : ex7BoxForm.IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  refine ⟨ex7_convexOn_g, fun i ↦ ?_, ex7_convexOn_hEq⟩
  fin_cases i
  · exact convexOn_linear_sub_const (-(ex7X 0).toLinearMap) 3
  · exact convexOn_linear_sub_const (ex7X 0).toLinearMap 3
  · exact convexOn_linear_sub_const (-(ex7X 1).toLinearMap) 3
  · exact convexOn_linear_sub_const (ex7X 1).toLinearMap 3

/-- `ex7BoxForm` is twice continuously differentiable (`C²`). -/
theorem ex7BoxForm_isTwiceDifferentiable : ex7BoxForm.IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  refine ⟨ex7BoxForm_isConvex, by norm_num, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact ((((((contDiff_const (c := (2 : ℝ))).mul ((ex7X 0).contDiff.pow 2)).sub
      ((contDiff_const (c := (21 / 20 : ℝ))).mul (ex7Y 0).contDiff)).add
      ((contDiff_const (c := (1 / 6 : ℝ))).mul (ex7Y 1).contDiff)).add
      ((contDiff_const (c := (1 / 2 : ℝ))).mul (((ex7X 0).contDiff.sub
        (ex7X 1).contDiff).pow 2))).sub
      ((contDiff_const (c := (1 / 2 : ℝ))).mul (ex7Y 2).contDiff)).add ((ex7X 1).contDiff.pow 2)
  · fin_cases i
    · exact (ex7X 0).contDiff.neg.sub contDiff_const
    · exact (ex7X 0).contDiff.sub contDiff_const
    · exact (ex7X 1).contDiff.neg.sub contDiff_const
    · exact (ex7X 1).contDiff.sub contDiff_const
  · fin_cases j
    · exact ((ex7X 0).contDiff.pow 4).sub (ex7Y 0).contDiff
    · exact ((ex7X 0).contDiff.pow 6).sub (ex7Y 1).contDiff
    · exact (((ex7X 0).contDiff.pow 2).add ((ex7X 1).contDiff.pow 2)).sub (ex7Y 2).contDiff

/-- Characterization of the feasible set of `ex7BoxForm` in terms of `ex7Box` and the lifted
monomial identities. -/
theorem ex7BoxForm_feasibleSet_iff
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3))} :
    z ∈ ex7BoxForm.feasibleSet ↔
      fstLp z ∈ ex7Box ∧ sndLp z 0 = fstLp z 0 ^ 4 ∧ sndLp z 1 = fstLp z 0 ^ 6 ∧
        sndLp z 2 = fstLp z 0 ^ 2 + fstLp z 1 ^ 2 := by
  rw [ConvertibleForm.mem_feasibleSet_iff, mem_ex7Box_iff]
  refine ⟨fun ⟨hg, hh⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, hy0, hy1, hy2⟩ ↦ ?_⟩
  · have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2; have hg3 := hg 3
    have hh0 := hh 0; have hh1 := hh 1; have hh2 := hh 2
    dsimp only [ex7BoxForm] at hg0 hg1 hg2 hg3 hh0 hh1 hh2
    exact ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩,
      by linarith, by linarith, by linarith⟩
  · rcases abs_le.1 hx0 with ⟨hx0l, hx0u⟩; rcases abs_le.1 hx1 with ⟨hx1l, hx1u⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> (dsimp only [ex7BoxForm]; linarith)
    · fin_cases j <;> (dsimp only [ex7BoxForm]; linarith)

/-- On `ex7BoxForm.feasibleSet`, the lifted objective agrees identically with `ex7Fun`. -/
theorem ex7BoxForm_g_eq_ex7Fun
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3))}
    (hz : z ∈ ex7BoxForm.feasibleSet) : ex7BoxForm.g z = ex7Fun (fstLp z) := by
  obtain ⟨_, hy0, hy1, hy2⟩ := ex7BoxForm_feasibleSet_iff.1 hz
  rw [ex7Fun_def]; dsimp only [ex7BoxForm]; rw [hy0, hy1, hy2]; ring

/-- The origin `0` is a global minimizer of `ex7BoxForm.g` on `ex7BoxForm.feasibleSet`. -/
theorem ex7BoxForm_isMinOn_zero : IsMinOn ex7BoxForm.g ex7BoxForm.feasibleSet 0 := by
  refine isMinOn_iff.2 fun z hz ↦ ?_
  rw [show ex7BoxForm.g 0 = 0 by dsimp only [ex7BoxForm]; simp, ex7BoxForm_g_eq_ex7Fun hz]
  exact ex7Fun_nonneg (fstLp z)

/-- The unconstrained repaired form `ex7UnconstrainedForm` is exact for `ex7Fun` on `ℝ²`. -/
theorem ex7UnconstrainedForm_isExact : ex7UnconstrainedForm.IsExact ex7Fun := by
  have hconv : ex7UnconstrainedForm.IsConvex :=
    (ConvertibleForm.isConvex_iff _).2 ⟨ex7_convexOn_g, fun i ↦ Fin.elim0 i, ex7_convexOn_hEq⟩
  refine isExact_of_unique_value hconv (fun x ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨WithLp.toLp 2 ![x 0 ^ 4, x 0 ^ 6, x 0 ^ 2 + x 1 ^ 2], ?_⟩
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j <;>
      (dsimp only [ex7UnconstrainedForm, ex7BoxForm]; rw [fstLp_pairLp, sndLp_pairLp]; simp)
  · rw [ConvertibleForm.mem_feasibleSet_iff] at hz
    have hh0 := hz.2 0; have hh1 := hz.2 1; have hh2 := hz.2 2
    dsimp only [ex7UnconstrainedForm, ex7BoxForm] at hh0 hh1 hh2
    rw [ex7Fun_def]; dsimp only [ex7UnconstrainedForm, ex7BoxForm]
    rw [show sndLp z 0 = fstLp z 0 ^ 4 by linarith, show sndLp z 1 = fstLp z 0 ^ 6 by linarith,
      show sndLp z 2 = fstLp z 0 ^ 2 + fstLp z 1 ^ 2 by linarith]; ring

end Ex7

/-! ### Nonsmooth `ℓ∞–ℓ₁` discrepancy objective on `ℝⁿ` -/

section Ex8

/-- Nonsmooth nonconvex objective `fₙ(x) = n maxᵢ |xᵢ| - ∑ᵢ |xᵢ|` on `ℝⁿ` (defined to be `0`
when `n = 0`). -/
noncomputable def ex8Fun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 0 < n then
    (n : ℝ) * (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|)) -
      ∑ i : Fin n, |x i|
  else 0

/-- Unfolding formula for `ex8Fun`. -/
theorem ex8Fun_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ex8Fun x =
      if h : 0 < n then
        (n : ℝ) * (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|)) -
          ∑ i : Fin n, |x i|
      else 0 := rfl

/-- `ex8Fun` is globally nonnegative on `ℝⁿ`. -/
theorem ex8Fun_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ex8Fun x := by
  rw [ex8Fun_def]
  split_ifs with h
  · set M := Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|)
    have hle : ∀ i : Fin n, |x i| ≤ M := fun i ↦
      Finset.le_sup' (f := fun k : Fin n ↦ |x k|) (Finset.mem_univ i)
    have hsum : ∑ i : Fin n, |x i| ≤ (n : ℝ) * M :=
      (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    linarith
  · exact le_rfl

/-- For `0 < n`, `ex8Fun x = 0` holds if and only if all coordinates of `x` have equal absolute
value (`x = (±α, …, ±α)`). -/
theorem ex8Fun_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ex8Fun x = 0 ↔ ∀ i j : Fin n, |x i| = |x j| := by
  set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|)
  have hrew : ex8Fun x = ∑ i : Fin n, (M - |x i|) := by
    rw [show ex8Fun x = (n : ℝ) * M - ∑ i : Fin n, |x i| by simp [ex8Fun_def, hn, M],
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M - |x i| := fun i _ ↦
    sub_nonneg.2 (Finset.le_sup' (f := fun k : Fin n ↦ |x k|) (Finset.mem_univ i))
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg hterm]
  refine ⟨fun h i j ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i); have hj := h j (Finset.mem_univ j); linarith
  · have hMle : M ≤ |x i| := Finset.sup'_le _ _ fun j _ ↦ le_of_eq (h j i)
    have hleM : |x i| ≤ M := Finset.le_sup' (f := fun k : Fin n ↦ |x k|) (Finset.mem_univ i)
    linarith

/-- For `0 < n`, the global minimizers of `ex8Fun` on `ℝⁿ` are precisely the constant-magnitude
vectors `x = (±α, …, ±α)`. -/
theorem ex8Fun_isMinOn_iff {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn ex8Fun Set.univ x ↔ ∀ i j : Fin n, |x i| = |x j| := by
  rw [isMinOn_univ_iff, ← ex8Fun_eq_zero_iff hn]
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [h]; exact ex8Fun_nonneg y⟩
  have h0 : ex8Fun (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
    (ex8Fun_eq_zero_iff hn 0).2 fun _ _ ↦ by simp
  exact le_antisymm (h0 ▸ h 0) (ex8Fun_nonneg x)

/-- For `2 ≤ n`, `ex8Fun` is not convex on `ℝⁿ` (the midpoint of `(1, 1, 1, …)` and
`(1, -1, 1, …)` has strictly positive objective value). -/
theorem not_convexOn_ex8Fun {n : ℕ} (hn : 2 ≤ n) :
    ¬ ConvexOn ℝ Set.univ (ex8Fun (n := n)) := by
  intro hc
  have hpos : 0 < n := by omega
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1] at hv
  let x₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let x₂ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i = i1 then (-1 : ℝ) else 1)
  have h1 : ex8Fun x₁ = 0 := (ex8Fun_eq_zero_iff hpos x₁).2 fun _ _ ↦ by simp [x₁]
  have h2 : ex8Fun x₂ = 0 := (ex8Fun_eq_zero_iff hpos x₂).2 fun i j ↦ by
    change |(if i = i1 then (-1 : ℝ) else 1)| = |(if j = i1 then (-1 : ℝ) else 1)|
    split_ifs <;> norm_num
  have hle := hc.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [h1, h2] at hle; simp only [smul_eq_mul, mul_zero, add_zero] at hle
  have heq := (ex8Fun_eq_zero_iff hpos _).1 (le_antisymm hle (ex8Fun_nonneg _)) i0 i1
  have hm0 : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) i0 = 1 := by
    change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (if i0 = i1 then (-1 : ℝ) else 1) = 1
    simp [hne]; norm_num
  have hm1 : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) i1 = 0 := by
    change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (if i1 = i1 then (-1 : ℝ) else 1) = 0; simp
  rw [hm0, hm1] at heq; norm_num at heq

/-- Convertible nonconvex form for `ex8Fun` on `ℝⁿ × ℝ²ⁿ⁺¹` with `2n` inequalities and `2n`
equalities. -/
noncomputable def ex8Form (n : ℕ) :
    ConvertibleForm (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + n + 1)))
      (n + n) (n + n) where
  g z := (n : ℝ) * sndLp z (Fin.last (n + n)) -
    ∑ i : Fin n, sndLp z (Fin.castAdd 1 (Fin.castAdd n i))
  gIneq i z := Fin.addCases
    (fun k ↦ -sndLp z (Fin.castAdd 1 (Fin.castAdd n k)))
    (fun k ↦ sndLp z (Fin.castAdd 1 (Fin.castAdd n k)) - sndLp z (Fin.last (n + n))) i
  hEq j z := Fin.addCases
    (fun k ↦ sndLp z (Fin.castAdd 1 (Fin.castAdd n k)) ^ 2 -
      sndLp z (Fin.castAdd 1 (Fin.natAdd n k)))
    (fun k ↦ fstLp z k ^ 2 - sndLp z (Fin.castAdd 1 (Fin.natAdd n k))) j

private noncomputable def ex8X {n : ℕ} (k : Fin n) :=
  fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n + 1))) k

private noncomputable def ex8Y1 {n : ℕ} (k : Fin n) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n + 1) (Fin.castAdd 1 (Fin.castAdd n k))

private noncomputable def ex8Y2 {n : ℕ} (k : Fin n) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n + 1) (Fin.castAdd 1 (Fin.natAdd n k))

private noncomputable def ex8Ylast (n : ℕ) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n + 1) (Fin.last (n + n))

private lemma ex8Form_isConvex (n : ℕ) : (ex8Form n).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  refine ⟨?_, fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
      fun j ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j⟩
  · exact (((n : ℝ) • (ex8Ylast n).toLinearMap -
      ∑ i : Fin n, (ex8Y1 i).toLinearMap).convexOn convex_univ).congr fun z _ ↦ by
        simp [ex8Ylast, ex8Y1, LinearMap.sum_apply, smul_eq_mul, sndCoordCLM, coordCLM, ex8Form]
  · simp only [ex8Form, Fin.addCases_left]; exact (-(ex8Y1 k).toLinearMap).convexOn convex_univ
  · simp only [ex8Form, Fin.addCases_right]
    exact ((ex8Y1 k).toLinearMap - (ex8Ylast n).toLinearMap).convexOn convex_univ
  · simp only [ex8Form, Fin.addCases_left]
    exact convexOn_sub_linear (convexOn_sq_comp_linear (ex8Y1 k).toLinearMap) (ex8Y2 k).toLinearMap
  · simp only [ex8Form, Fin.addCases_right]
    exact convexOn_sub_linear (convexOn_sq_comp_linear (ex8X k).toLinearMap) (ex8Y2 k).toLinearMap

/-- For `0 < n`, `ex8Form n` represents `ex8Fun` on `ℝⁿ`. -/
theorem ex8Form_represents {n : ℕ} (hn : 0 < n) : (ex8Form n).Represents (ex8Fun (n := n)) := by
  rw [ConvertibleForm.represents_iff]
  refine ⟨ex8Form_isConvex n, fun x ↦ ?_⟩
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i|)
  let yHead : Fin (n + n) → ℝ := Fin.addCases (fun k : Fin n ↦ |x k|) (fun k : Fin n ↦ x k ^ 2)
  let yFun : Fin (n + n + 1) → ℝ := Fin.addCases (m := n + n) (n := 1) yHead (fun _ ↦ M)
  let yBar : EuclideanSpace ℝ (Fin (n + n + 1)) := WithLp.toLp 2 yFun
  have hy1 : ∀ k : Fin n, yBar (Fin.castAdd 1 (Fin.castAdd n k)) = |x k| := fun k ↦ by
    simp [yBar, yFun, yHead]
  have hy2 : ∀ k : Fin n, yBar (Fin.castAdd 1 (Fin.natAdd n k)) = x k ^ 2 := fun k ↦ by
    simp only [yBar, yFun, yHead, Fin.addCases_left, Fin.addCases_right]
  have hylast : yBar (Fin.last (n + n)) = M := by
    rw [show Fin.last (n + n) = Fin.natAdd (n + n) (0 : Fin 1) by ext; simp]
    simp only [yBar, yFun, Fin.addCases_right]
  have hyBar : yBar ∈ (ex8Form n).fiberSet x := by
    rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
        fun j ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j⟩
    · simp only [ex8Form, Fin.addCases_left, sndLp_pairLp, hy1 k]; linarith [abs_nonneg (x k)]
    · simp only [ex8Form, Fin.addCases_right, sndLp_pairLp, hy1 k, hylast]
      linarith [Finset.le_sup' (f := fun i : Fin n ↦ |x i|) (Finset.mem_univ k)]
    · simp only [ex8Form, Fin.addCases_left, sndLp_pairLp, hy1 k, hy2 k, sq_abs, sub_self]
    · simp only [ex8Form, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp, hy2 k, sub_self]
  have hfg : ex8Fun x = (ex8Form n).g (pairLp x yBar) := by
    change ex8Fun x = (n : ℝ) * yBar (Fin.last (n + n)) -
      ∑ i : Fin n, yBar (Fin.castAdd 1 (Fin.castAdd n i))
    simp_rw [hylast, hy1]; simp [ex8Fun_def, hn, M]
  refine ⟨yBar, hyBar, hfg, fun y hy ↦ ?_⟩
  rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
  have hy_abs : ∀ k : Fin n, y (Fin.castAdd 1 (Fin.castAdd n k)) = |x k| := fun k ↦ by
    have hnn := hy.1 (Fin.castAdd n k)
    have hsq1 := hy.2 (Fin.castAdd n k); have hsq2 := hy.2 (Fin.natAdd n k)
    simp only [ex8Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp]
      at hnn hsq1 hsq2
    have hsq : y (Fin.castAdd 1 (Fin.castAdd n k)) ^ 2 = |x k| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (x k)]
  have hMle : M ≤ y (Fin.last (n + n)) := Finset.sup'_le _ _ fun k _ ↦ by
    have hle := hy.1 (Fin.natAdd n k)
    simp only [ex8Form, Fin.addCases_right, sndLp_pairLp, hy_abs k] at hle; linarith
  change (n : ℝ) * yBar (Fin.last (n + n)) - ∑ i : Fin n, yBar (Fin.castAdd 1 (Fin.castAdd n i)) ≤
    (n : ℝ) * y (Fin.last (n + n)) - ∑ i : Fin n, y (Fin.castAdd 1 (Fin.castAdd n i))
  simp_rw [hylast, hy1, hy_abs]
  linarith [mul_le_mul_of_nonneg_left hMle (Nat.cast_nonneg n)]

/-- For `0 < n`, `ex8Form n` is twice continuously differentiable (`C²`). -/
theorem ex8Form_isTwiceDifferentiable {n : ℕ} (hn : 0 < n) :
    (ex8Form n).IsTwiceDifferentiable := by
  rw [ConvertibleForm.isTwiceDifferentiable_iff]
  refine ⟨ex8Form_isConvex n, Nat.add_pos_left hn n,
    (contDiff_const.mul (ex8Ylast n).contDiff).sub (ContDiff.sum (s := Finset.univ) fun k _ ↦
      (ex8Y1 k).contDiff),
    fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
    fun j ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j⟩
  · simp only [ex8Form, Fin.addCases_left]; exact (ex8Y1 k).contDiff.neg
  · simp only [ex8Form, Fin.addCases_right]; exact (ex8Y1 k).contDiff.sub (ex8Ylast n).contDiff
  · simp only [ex8Form, Fin.addCases_left]; exact ((ex8Y1 k).contDiff.pow 2).sub (ex8Y2 k).contDiff
  · simp only [ex8Form, Fin.addCases_right]; exact ((ex8X k).contDiff.pow 2).sub (ex8Y2 k).contDiff

/-- For `0 < n`, `ex8Form n` is not exact for `ex8Fun` (at `x = 0`, taking `y = (0, …, 0, 1)`
yields a feasible point with lifted objective `n ≠ 0 = ex8Fun 0`). -/
theorem ex8Form_not_isExact {n : ℕ} (hn : 0 < n) : ¬ (ex8Form n).IsExact (ex8Fun (n := n)) := by
  intro hex
  let y : EuclideanSpace ℝ (Fin (n + n + 1)) :=
    WithLp.toLp 2 (fun i : Fin (n + n + 1) ↦ if i = Fin.last (n + n) then (1 : ℝ) else 0)
  have hy0 : ∀ j : Fin (n + n), y (Fin.castAdd 1 j) = 0 := fun j ↦
    ite_eq_right_iff.mpr fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hylast : y (Fin.last (n + n)) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hz : pairLp (0 : EuclideanSpace ℝ (Fin n)) y ∈ (ex8Form n).feasibleSet := by
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) i,
        fun j ↦ Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j⟩
    · simp only [ex8Form, Fin.addCases_left, sndLp_pairLp, hy0]; norm_num
    · simp only [ex8Form, Fin.addCases_right, sndLp_pairLp, hy0, hylast]; norm_num
    · simp only [ex8Form, Fin.addCases_left, sndLp_pairLp, hy0]; norm_num
    · simp only [ex8Form, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp, PiLp.zero_apply, hy0]
      norm_num
  have heq := hex.eq_of_mem_feasibleSet hz
  change (n : ℝ) * y (Fin.last (n + n)) - ∑ i : Fin n, y (Fin.castAdd 1 (Fin.castAdd n i)) =
    ex8Fun (0 : EuclideanSpace ℝ (Fin n)) at heq
  simp_rw [hylast, hy0] at heq
  rw [(ex8Fun_eq_zero_iff hn 0).2 fun _ _ ↦ by simp] at heq
  simp only [mul_one, Finset.sum_const_zero, sub_zero] at heq
  exact (Nat.cast_ne_zero.2 hn.ne') heq

end Ex8

/-! ### `ℓ₀`-regularized weighted linear least-squares objective on `ℝⁿ` -/

section Ex9

/-- Weighted linear least-squares objective with `ℓ₀` sparsity regularization
`fₙ(x) = (∑ᵢ (i + 1) xᵢ - 2 n)² + λ ‖x‖₀` on `ℝⁿ`. -/
noncomputable def ex9Fun {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 + lam * (l0Norm x : ℝ)

/-- Unfolding formula for `ex9Fun`. -/
theorem ex9Fun_def {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ex9Fun lam x =
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 + lam * (l0Norm x : ℝ) := rfl

/-- Equality-constrained convertible form for `ex9Fun` on `ℝⁿ × ℝ²ⁿ` with `3n` quadratic
equalities and no inequality constraints. -/
noncomputable def ex9Form {n : ℕ} (lam : ℝ) :
    ConvertibleForm (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + n)))
      0 (n + n + n) where
  g z := (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * fstLp z i - 2 * (n : ℝ)) ^ 2 +
    lam * ∑ i : Fin n, sndLp z (Fin.castAdd n i) ^ 2
  gIneq i := Fin.elim0 i
  hEq j z := Fin.addCases
    (fun j' ↦ Fin.addCases
      (fun k ↦ (fstLp z k + sndLp z (Fin.castAdd n k) - 1) ^ 2 -
        sndLp z (Fin.natAdd n k))
      (fun k ↦ fstLp z k ^ 2 + (sndLp z (Fin.castAdd n k) - 1) ^ 2 -
        sndLp z (Fin.natAdd n k)) j')
    (fun k ↦ sndLp z (Fin.castAdd n k) ^ 2 - sndLp z (Fin.castAdd n k)) j

private noncomputable def ex9X {n : ℕ} (k : Fin n) :=
  fstCoordCLM (d := n) (F := EuclideanSpace ℝ (Fin (n + n))) k

private noncomputable def ex9Y1 {n : ℕ} (k : Fin n) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.castAdd n k)

private noncomputable def ex9Y2 {n : ℕ} (k : Fin n) :=
  sndCoordCLM (E := EuclideanSpace ℝ (Fin n)) (d := n + n) (Fin.natAdd n k)

private lemma ex9Form_isConvex {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    (ex9Form (n := n) lam).IsConvex := by
  rw [ConvertibleForm.isConvex_iff]
  refine ⟨?_, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
  · exact ((convexOn_even_pow_comp_affine even_two
      (∑ i : Fin n, (((i : ℕ) + 1 : ℝ)) • (ex9X i).toLinearMap) (2 * (n : ℝ))).add
      ((convexOn_finset_sum Finset.univ fun i _ ↦
        convexOn_sq_comp_linear (ex9Y1 i).toLinearMap).smul hlam)).congr fun z _ ↦ by
        simp [ex9Form, ex9X, ex9Y1, LinearMap.sum_apply, smul_eq_mul, fstCoordCLM, sndCoordCLM,
          coordCLM]
  · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
    · simp only [ex9Form, Fin.addCases_left]
      exact convexOn_sub_linear
        (convexOn_even_pow_comp_affine even_two ((ex9X k).toLinearMap + (ex9Y1 k).toLinearMap) 1)
        (ex9Y2 k).toLinearMap
    · simp only [ex9Form, Fin.addCases_left, Fin.addCases_right]
      exact convexOn_sub_linear ((convexOn_sq_comp_linear (ex9X k).toLinearMap).add
        (convexOn_even_pow_comp_affine even_two (ex9Y1 k).toLinearMap 1)) (ex9Y2 k).toLinearMap
  · simp only [ex9Form, Fin.addCases_right]
    exact convexOn_sub_linear (convexOn_sq_comp_linear (ex9Y1 k).toLinearMap) (ex9Y1 k).toLinearMap

/-- When `0 ≤ lam`, `ex9Form lam` represents `ex9Fun lam` on `ℝⁿ`. -/
theorem ex9Form_represents {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    (ex9Form lam).Represents (ex9Fun (n := n) lam) := by
  classical
  rw [ConvertibleForm.represents_iff]
  refine ⟨ex9Form_isConvex hlam, fun x ↦ ?_⟩
  let ind : Fin n → ℝ := fun k ↦ if x k ≠ 0 then 1 else 0
  let yFun : Fin (n + n) → ℝ := Fin.addCases ind (fun k ↦ x k ^ 2 + (ind k - 1) ^ 2)
  let yBar : EuclideanSpace ℝ (Fin (n + n)) := WithLp.toLp 2 yFun
  have hyL : ∀ k : Fin n, yBar (Fin.castAdd n k) = ind k := fun k ↦ by simp [yBar, yFun]
  have hyR : ∀ k : Fin n, yBar (Fin.natAdd n k) = x k ^ 2 + (ind k - 1) ^ 2 :=
    fun k ↦ by simp only [yBar, yFun, Fin.addCases_right]
  have hind_mul : ∀ k : Fin n, x k * (ind k - 1) = 0 := fun k ↦ by
    by_cases hk : x k = 0 <;> simp [ind, hk]
  have hind_sq : ∀ k : Fin n, ind k ^ 2 = ind k := fun k ↦ by
    by_cases hk : x k = 0 <;> simp [ind, hk]
  have hyBar : yBar ∈ (ex9Form lam).fiberSet x := by
    rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.elim0 i,
        fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
    · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
      · simp only [ex9Form, Fin.addCases_left, fstLp_pairLp, sndLp_pairLp, hyL k, hyR k]
        have hsq : (x k + ind k - 1) ^ 2 = x k ^ 2 + (ind k - 1) ^ 2 := by
          linear_combination 2 * hind_mul k
        linarith
      · simp only [ex9Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp,
          hyL k, hyR k]; ring
    · simp only [ex9Form, Fin.addCases_right, sndLp_pairLp, hyL k, hind_sq k, sub_self]
  have hsum_ind : ∑ k : Fin n, ind k ^ 2 = (l0Norm x : ℝ) := by
    simp_rw [hind_sq]; rw [l0Norm_def]
    simp only [ind, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have hfg : ex9Fun lam x = (ex9Form lam).g (pairLp x yBar) := by
    rw [ex9Fun_def]
    change (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 + lam * (l0Norm x : ℝ) =
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 +
        lam * ∑ i : Fin n, yBar (Fin.castAdd n i) ^ 2
    simp_rw [hyL, hsum_ind]
  refine ⟨yBar, hyBar, hfg, fun y hy ↦ ?_⟩
  rw [ConvertibleForm.mem_fiberSet_iff, ConvertibleForm.mem_feasibleSet_iff] at hy
  have hcoord : ∀ k : Fin n, ind k ^ 2 ≤ y (Fin.castAdd n k) ^ 2 := fun k ↦ by
    by_cases hk : x k = 0
    · simp only [ind, hk, ne_eq, not_true_eq_false, ↓reduceIte, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact sq_nonneg _
    · simp only [ind, hk, ne_eq, not_false_eq_true, ↓reduceIte, one_pow]
      have he1 := hy.2 (Fin.castAdd n (Fin.castAdd n k))
      have he2 := hy.2 (Fin.castAdd n (Fin.natAdd n k))
      simp only [ex9Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp]
        at he1 he2
      rcases mul_eq_zero.1 (show x k * (y (Fin.castAdd n k) - 1) = 0 by nlinarith) with hx0 | hy1
      · exact absurd hx0 hk
      · rw [show y (Fin.castAdd n k) = 1 by linarith, one_pow]
  change (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 +
      lam * ∑ i : Fin n, yBar (Fin.castAdd n i) ^ 2 ≤
    (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * x i - 2 * (n : ℝ)) ^ 2 +
      lam * ∑ i : Fin n, y (Fin.castAdd n i) ^ 2
  simp_rw [hyL]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcoord k) hlam) _

/-- The lifted objective and all equality constraints of `ex9Form lam` are twice continuously
differentiable (`C²`). -/
theorem ex9Form_contDiff {n : ℕ} (lam : ℝ) :
    ContDiff ℝ 2 (ex9Form (n := n) lam).g ∧
      ∀ j, ContDiff ℝ 2 ((ex9Form (n := n) lam).hEq j) := by
  refine ⟨?_, fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
  · exact (((ContDiff.sum (s := Finset.univ) fun i _ ↦
      contDiff_const.mul (ex9X i).contDiff).sub contDiff_const).pow 2).add
      (contDiff_const.mul (ContDiff.sum (s := Finset.univ) fun i _ ↦ (ex9Y1 i).contDiff.pow 2))
  · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
    · simp only [ex9Form, Fin.addCases_left]
      exact ((((ex9X k).contDiff.add (ex9Y1 k).contDiff).sub contDiff_const).pow 2).sub
        (ex9Y2 k).contDiff
    · simp only [ex9Form, Fin.addCases_left, Fin.addCases_right]
      exact (((ex9X k).contDiff.pow 2).add (((ex9Y1 k).contDiff.sub contDiff_const).pow 2)).sub
        (ex9Y2 k).contDiff
  · simp only [ex9Form, Fin.addCases_right]
    exact ((ex9Y1 k).contDiff.pow 2).sub (ex9Y1 k).contDiff

/-- For `0 < n` and `lam ≠ 0`, `ex9Form lam` is not exact for `ex9Fun lam` (at `x = 0`,
`y = (1, …, 1, 0, …, 0)` is feasible with lifted objective `(2n)² + lam * n ≠ (2n)²`). -/
theorem ex9Form_not_isExact {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ (ex9Form (n := n) lam).IsExact (ex9Fun lam) := by
  intro hex
  let yFun : Fin (n + n) → ℝ := Fin.addCases (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (0 : ℝ))
  let y : EuclideanSpace ℝ (Fin (n + n)) := WithLp.toLp 2 yFun
  have hyL : ∀ k : Fin n, y (Fin.castAdd n k) = 1 := fun k ↦ by simp [y, yFun]
  have hyR : ∀ k : Fin n, y (Fin.natAdd n k) = 0 :=
    fun k ↦ by simp only [y, yFun, Fin.addCases_right]
  have hz : pairLp (0 : EuclideanSpace ℝ (Fin n)) y ∈ (ex9Form (n := n) lam).feasibleSet := by
    rw [ConvertibleForm.mem_feasibleSet_iff]
    refine ⟨fun i ↦ Fin.elim0 i,
        fun j ↦ Fin.addCases (m := n + n) (n := n) (fun j' ↦ ?_) (fun k ↦ ?_) j⟩
    · refine Fin.addCases (m := n) (n := n) (fun k ↦ ?_) (fun k ↦ ?_) j'
      · simp only [ex9Form, Fin.addCases_left, fstLp_pairLp, sndLp_pairLp, PiLp.zero_apply,
          hyL k, hyR k]; norm_num
      · simp only [ex9Form, Fin.addCases_left, Fin.addCases_right, fstLp_pairLp, sndLp_pairLp,
          PiLp.zero_apply, hyL k, hyR k]; norm_num
    · simp only [ex9Form, Fin.addCases_right, sndLp_pairLp, hyL k]; norm_num
  have heq := hex.eq_of_mem_feasibleSet hz
  change (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * (0 : EuclideanSpace ℝ (Fin n)) i - 2 * (n : ℝ)) ^ 2 +
      lam * ∑ i : Fin n, y (Fin.castAdd n i) ^ 2 = ex9Fun lam 0 at heq
  simp_rw [hyL] at heq
  rw [ex9Fun_def, l0Norm_def,
    show (Finset.univ.filter (fun i : Fin n ↦ (0 : EuclideanSpace ℝ (Fin n)) i ≠ 0)).card = 0 by
      simp] at heq
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_zero, add_zero] at heq
  rcases mul_eq_zero.1 (show lam * (n : ℝ) = 0 by linarith) with h1 | h2
  · exact hlam h1
  · exact (Nat.cast_ne_zero.2 hn.ne') h2

end Ex9

end Papers.arxiv_2201_04264
