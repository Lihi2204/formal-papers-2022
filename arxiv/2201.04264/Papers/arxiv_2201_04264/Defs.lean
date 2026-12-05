module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convertible Nonconvex Functions: Definitions, Optimality Equivalence, and Transfer

Foundational definitions and structural theorems for convertible nonconvex optimization on joint
Euclidean product spaces `WithLp 2 (E × F)`: convertible forms, convexity/continuity/smoothness/
exactness classes, `(UOP)`–`(CNP)` equivalence, convex feasible-set criteria, finite-dimensional
`EuclideanSpace` transfer via `stdOrthonormalBasis`, and `[Nontrivial]` witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Joint Euclidean pairs**: `pairLp`, `fstLp`, `sndLp`, `jointEquiv`, `fstLpCLM`, `sndLpCLM`,
  `inlLpCLM`, `inrLpCLM`, `pairLpLeftAffine`, `pairLpRightAffine`.
- **Forms & classes**: `ConvertibleForm`, `ConvertibleForm.IsConvex`,
  `ConvertibleForm.feasibleSet`, `ConvertibleForm.fiberSet`, `ConvertibleForm.exactSet`,
  `ConvertibleForm.Represents`, `ConvertibleForm.IsStrongContinuous`,
  `ConvertibleForm.IsDifferentiable`, `ConvertibleForm.IsTwiceDifferentiable`,
  `ConvertibleForm.IsStrongDifferentiable`, `ConvertibleForm.IsExact`,
  `IsConvertibleNonconvex`, `IsExactConvertibleNonconvex`, `IsStrongContinuousConvertible`,
  `IsDiffConvertibleNonconvex`, `IsStrongDiffConvertible`.
- **Equivalence, transfer & witnesses**: `ConvertibleForm.isMinOn_univ_iff_isMinOn_feasibleSet`,
  `ConvertibleForm.isMinOn_univ_iff_isMinOn_exactSet`,
  `ConvertibleForm.isMinOn_feasibleSet_mem_exactSet`,
  `ConvertibleForm.sInf_image_univ_eq_sInf_feasibleSet`,
  `ConvertibleForm.convex_feasibleSet_of_affine_hEq`,
  `ConvertibleForm.convex_feasibleSet_of_eq_zero`, `ConvertibleForm.toEuclideanSpace`,
  `IsConvertibleNonconvex.of_form_finiteDimensional`,
  `IsExactConvertibleNonconvex.of_form_finiteDimensional`,
  `IsDiffConvertibleNonconvex.of_form_finiteDimensional`,
  `IsStrongContinuousConvertible.of_form_finiteDimensional`,
  `IsStrongDiffConvertible.of_form_finiteDimensional`, `negNormSqFun`, `negNormSqForm`,
  `doubleWellFun`, `doubleWellForm`.

## Source correspondence

Anchored to `CNP2_arXiv.tex` (`arXiv:2201.04264v1`, lines 179–220,
353–375): Definition 1 (`\label{eq:d1}`–`\label{eq:d3}`, lines 183–220) corresponds to
`ConvertibleForm`, `IsConvex`, `feasibleSet`, `fiberSet`, `exactSet`, `Represents`,
`IsStrongContinuous`, `IsDifferentiable`, `IsTwiceDifferentiable`, `IsStrongDifferentiable`,
`IsExact`, `IsConvertibleNonconvex`, `IsExactConvertibleNonconvex`, `IsStrongContinuousConvertible`,
`IsDiffConvertibleNonconvex`, `IsStrongDiffConvertible`, `isExact_iff_feasibleSet_eq_exactSet`;
Section 3 (`(UOP)`, `(CNP)`, lines 358–373) corresponds to `isMinOn_univ_iff_isMinOn_feasibleSet`,
`isMinOn_univ_iff_isMinOn_exactSet`, `isMinOn_feasibleSet_mem_exactSet`,
`sInf_image_univ_eq_sInf_feasibleSet`, `convex_feasibleSet_of_affine_hEq`, and
`convex_feasibleSet_of_eq_zero`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

/-! ### Joint Euclidean pair helpers on `WithLp 2 (E × F)` -/

section PairBasic
variable {E F : Type*}
/-- Canonical pairing into the `L²` product space `WithLp 2 (E × F)`. -/
def pairLp (x : E) (y : F) : WithLp 2 (E × F) := WithLp.toLp 2 (x, y)
theorem pairLp_def (x : E) (y : F) : pairLp x y = WithLp.toLp 2 (x, y) := rfl
/-- First coordinate projection from `WithLp 2 (E × F)`. -/
def fstLp (z : WithLp 2 (E × F)) : E := (WithLp.ofLp z).1
theorem fstLp_def (z : WithLp 2 (E × F)) : fstLp z = (WithLp.ofLp z).1 := rfl
/-- Second coordinate projection from `WithLp 2 (E × F)`. -/
def sndLp (z : WithLp 2 (E × F)) : F := (WithLp.ofLp z).2
theorem sndLp_def (z : WithLp 2 (E × F)) : sndLp z = (WithLp.ofLp z).2 := rfl

@[simp, grind =] theorem fstLp_pairLp (x : E) (y : F) : fstLp (pairLp x y) = x := rfl
@[simp, grind =] theorem sndLp_pairLp (x : E) (y : F) : sndLp (pairLp x y) = y := rfl
@[simp, grind =] theorem pairLp_fstLp_sndLp (z : WithLp 2 (E × F)) :
    pairLp (fstLp z) (sndLp z) = z := rfl
@[simp, grind =] theorem pairLp_inj {x₁ x₂ : E} {y₁ y₂ : F} :
    pairLp x₁ y₁ = pairLp x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg fstLp h, congrArg sndLp h⟩, fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩
theorem surjective_pairLp : Function.Surjective (fun p : E × F ↦ pairLp p.1 p.2) :=
  fun z ↦ ⟨(fstLp z, sndLp z), pairLp_fstLp_sndLp z⟩
end PairBasic

section PairAlgebra
variable {𝕜 E F : Type*}
section AddCommGroup
variable [AddCommGroup E] [AddCommGroup F]
@[simp, grind =] theorem pairLp_zero : pairLp (0 : E) (0 : F) = 0 := rfl
@[simp, grind =] theorem fstLp_zero : fstLp (0 : WithLp 2 (E × F)) = 0 := rfl
@[simp, grind =] theorem sndLp_zero : sndLp (0 : WithLp 2 (E × F)) = 0 := rfl
@[simp, grind =] theorem pairLp_add (x₁ x₂ : E) (y₁ y₂ : F) :
    pairLp x₁ y₁ + pairLp x₂ y₂ = pairLp (x₁ + x₂) (y₁ + y₂) := rfl
@[simp, grind =] theorem fstLp_add (z₁ z₂ : WithLp 2 (E × F)) :
    fstLp (z₁ + z₂) = fstLp z₁ + fstLp z₂ := rfl
@[simp, grind =] theorem sndLp_add (z₁ z₂ : WithLp 2 (E × F)) :
    sndLp (z₁ + z₂) = sndLp z₁ + sndLp z₂ := rfl
@[simp, grind =] theorem pairLp_sub (x₁ x₂ : E) (y₁ y₂ : F) :
    pairLp x₁ y₁ - pairLp x₂ y₂ = pairLp (x₁ - x₂) (y₁ - y₂) := rfl
@[simp, grind =] theorem fstLp_sub (z₁ z₂ : WithLp 2 (E × F)) :
    fstLp (z₁ - z₂) = fstLp z₁ - fstLp z₂ := rfl
@[simp, grind =] theorem sndLp_sub (z₁ z₂ : WithLp 2 (E × F)) :
    sndLp (z₁ - z₂) = sndLp z₁ - sndLp z₂ := rfl
@[simp, grind =] theorem pairLp_neg (x : E) (y : F) : -pairLp x y = pairLp (-x) (-y) := rfl
@[simp, grind =] theorem fstLp_neg (z : WithLp 2 (E × F)) : fstLp (-z) = -fstLp z := rfl
@[simp, grind =] theorem sndLp_neg (z : WithLp 2 (E × F)) : sndLp (-z) = -sndLp z := rfl
end AddCommGroup
section SMul
variable [SMul 𝕜 E] [SMul 𝕜 F]
@[simp, grind =] theorem pairLp_smul (c : 𝕜) (x : E) (y : F) :
    c • pairLp x y = pairLp (c • x) (c • y) := rfl
@[simp, grind =] theorem fstLp_smul (c : 𝕜) (z : WithLp 2 (E × F)) :
    fstLp (c • z) = c • fstLp z := rfl
@[simp, grind =] theorem sndLp_smul (c : 𝕜) (z : WithLp 2 (E × F)) :
    sndLp (c • z) = c • sndLp z := rfl
end SMul
section Affine
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
/-- Linear embedding of `E` into `WithLp 2 (E × F)`. -/
def inlLpLM : E →ₗ[ℝ] WithLp 2 (E × F) where
  toFun x := pairLp x (0 : F); map_add' _ _ := by simp
  map_smul' _ _ := by simp
/-- Linear embedding of `F` into `WithLp 2 (E × F)`. -/
def inrLpLM : F →ₗ[ℝ] WithLp 2 (E × F) where
  toFun y := pairLp (0 : E) y; map_add' _ _ := by simp
  map_smul' _ _ := by simp
/-- Affine slice `x ↦ pairLp x y` at a fixed `y : F`. -/
def pairLpLeftAffine (y : F) : E →ᵃ[ℝ] WithLp 2 (E × F) where
  toFun x := pairLp x y; linear := inlLpLM
  map_vadd' _ _ := by simp [inlLpLM, vadd_eq_add, add_comm]
/-- Affine slice `y ↦ pairLp x y` at a fixed `x : E`. -/
def pairLpRightAffine (x : E) : F →ᵃ[ℝ] WithLp 2 (E × F) where
  toFun y := pairLp x y; linear := inrLpLM
  map_vadd' _ _ := by simp [inrLpLM, vadd_eq_add, add_comm]
@[simp, grind =] theorem inlLpLM_apply (x : E) : inlLpLM (F := F) x = pairLp x (0 : F) := rfl
@[simp, grind =] theorem inrLpLM_apply (y : F) : inrLpLM (E := E) y = pairLp (0 : E) y := rfl
@[simp, grind =] theorem pairLpLeftAffine_apply (y : F) (x : E) :
    pairLpLeftAffine y x = pairLp x y := rfl
@[simp, grind =] theorem pairLpRightAffine_apply (x : E) (y : F) :
    pairLpRightAffine x y = pairLp x y := rfl
end Affine
end PairAlgebra

section PairMetricInner
variable {E F : Type*}
@[simp, grind =] theorem norm_pairLp_sq [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E) (y : F) : ‖pairLp x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
/-- Inner product formula on `WithLp 2 (E × F)` in terms of `pairLp`. -/
theorem inner_pairLp [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x₁ x₂ : E) (y₁ y₂ : F) :
    ⟪pairLp x₁ y₁, pairLp x₂ y₂⟫ = ⟪x₁, x₂⟫ + ⟪y₁, y₂⟫ :=
  WithLp.prod_inner_apply (pairLp x₁ y₁) (pairLp x₂ y₂)
end PairMetricInner

section PairContinuousLinear
variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
/-- Continuous linear equivalence identifying `E × F` with `WithLp 2 (E × F)`. -/
noncomputable def jointEquiv : (E × F) ≃L[ℝ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm
/-- First coordinate projection `WithLp 2 (E × F) →L[ℝ] E`. -/
noncomputable def fstLpCLM : WithLp 2 (E × F) →L[ℝ] E := WithLp.fstL 2 ℝ E F
/-- Second coordinate projection `WithLp 2 (E × F) →L[ℝ] F`. -/
noncomputable def sndLpCLM : WithLp 2 (E × F) →L[ℝ] F := WithLp.sndL 2 ℝ E F
/-- Continuous linear inclusion `x ↦ pairLp x 0`. -/
noncomputable def inlLpCLM : E →L[ℝ] WithLp 2 (E × F) :=
  (jointEquiv (E := E) (F := F)).toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ E F
/-- Continuous linear inclusion `y ↦ pairLp 0 y`. -/
noncomputable def inrLpCLM : F →L[ℝ] WithLp 2 (E × F) :=
  (jointEquiv (E := E) (F := F)).toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ E F
@[simp, grind =] theorem jointEquiv_apply (p : E × F) : jointEquiv p = pairLp p.1 p.2 := rfl
@[simp, grind =] theorem jointEquiv_symm_apply (z : WithLp 2 (E × F)) :
    (jointEquiv (E := E) (F := F)).symm z = (fstLp z, sndLp z) := rfl
@[simp, grind =] theorem fstLpCLM_apply (z : WithLp 2 (E × F)) : fstLpCLM z = fstLp z := rfl
@[simp, grind =] theorem sndLpCLM_apply (z : WithLp 2 (E × F)) : sndLpCLM z = sndLp z := rfl
@[simp, grind =] theorem inlLpCLM_apply (x : E) : inlLpCLM (F := F) x = pairLp x (0 : F) := rfl
@[simp, grind =] theorem inrLpCLM_apply (y : F) : inrLpCLM (E := E) y = pairLp (0 : E) y := rfl
end PairContinuousLinear

section PairContinuity
variable {α E F : Type*} [TopologicalSpace α] [TopologicalSpace E] [TopologicalSpace F]
@[continuity, fun_prop] theorem continuous_pairLp :
    Continuous (fun p : E × F ↦ pairLp p.1 p.2) := WithLp.prod_continuous_toLp 2 E F
@[fun_prop] theorem Continuous.pairLp {u : α → E} {v : α → F}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun a ↦ pairLp (u a) (v a)) :=
  (continuous_pairLp (E := E) (F := F)).comp (hu.prodMk hv)
@[continuity, fun_prop] theorem continuous_fstLp : Continuous (fstLp (E := E) (F := F)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E F)
@[fun_prop] theorem Continuous.fstLp {w : α → WithLp 2 (E × F)} (hw : Continuous w) :
    Continuous (fun a ↦ fstLp (w a)) := (continuous_fstLp (E := E) (F := F)).comp hw
@[continuity, fun_prop] theorem continuous_sndLp : Continuous (sndLp (E := E) (F := F)) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E F)
@[fun_prop] theorem Continuous.sndLp {w : α → WithLp 2 (E × F)} (hw : Continuous w) :
    Continuous (fun a ↦ sndLp (w a)) := (continuous_sndLp (E := E) (F := F)).comp hw
end PairContinuity

section PairCalculus
variable {H E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivAt_pairLpLeft (x : E) (y : F) :
    HasFDerivAt (fun x' : E ↦ pairLp x' y) (inlLpCLM (E := E) (F := F)) x := by
  convert (inlLpCLM (E := E) (F := F)).hasFDerivAt.add_const (pairLp (0 : E) y) using 1
  ext x'; simp
theorem hasFDerivAt_pairLpRight (x : E) (y : F) :
    HasFDerivAt (fun y' : F ↦ pairLp x y') (inrLpCLM (E := E) (F := F)) y := by
  convert (inrLpCLM (E := E) (F := F)).hasFDerivAt.add_const (pairLp x (0 : F)) using 1
  ext y'; simp
@[fun_prop] theorem differentiable_pairLp : Differentiable ℝ (fun p : E × F ↦ pairLp p.1 p.2) :=
  (jointEquiv (E := E) (F := F)).differentiable
@[fun_prop] theorem Differentiable.pairLp {u : H → E} {v : H → F} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) : Differentiable ℝ (fun a ↦ pairLp (u a) (v a)) :=
  (differentiable_pairLp (E := E) (F := F)).comp (hu.prodMk hv)
@[fun_prop] theorem differentiable_fstLp : Differentiable ℝ (fstLp (E := E) (F := F)) :=
  (fstLpCLM (E := E) (F := F)).differentiable
@[fun_prop] theorem Differentiable.fstLp {w : H → WithLp 2 (E × F)} (hw : Differentiable ℝ w) :
    Differentiable ℝ (fun a ↦ fstLp (w a)) := (differentiable_fstLp (E := E) (F := F)).comp hw
@[fun_prop] theorem differentiable_sndLp : Differentiable ℝ (sndLp (E := E) (F := F)) :=
  (sndLpCLM (E := E) (F := F)).differentiable
@[fun_prop] theorem Differentiable.sndLp {w : H → WithLp 2 (E × F)} (hw : Differentiable ℝ w) :
    Differentiable ℝ (fun a ↦ sndLp (w a)) := (differentiable_sndLp (E := E) (F := F)).comp hw
@[fun_prop] theorem contDiff_pairLp {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : E × F ↦ pairLp p.1 p.2) := (jointEquiv (E := E) (F := F)).contDiff
@[fun_prop] theorem ContDiff.pairLp {n : WithTop ℕ∞} {u : H → E} {v : H → F}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) : ContDiff ℝ n (fun a ↦ pairLp (u a) (v a)) :=
  (contDiff_pairLp (E := E) (F := F)).comp (hu.prodMk hv)
@[fun_prop] theorem contDiff_fstLp {n : WithTop ℕ∞} : ContDiff ℝ n (fstLp (E := E) (F := F)) :=
  (fstLpCLM (E := E) (F := F)).contDiff
@[fun_prop] theorem ContDiff.fstLp {n : WithTop ℕ∞} {w : H → WithLp 2 (E × F)}
    (hw : ContDiff ℝ n w) : ContDiff ℝ n (fun a ↦ fstLp (w a)) :=
  (contDiff_fstLp (E := E) (F := F)).comp hw
@[fun_prop] theorem contDiff_sndLp {n : WithTop ℕ∞} : ContDiff ℝ n (sndLp (E := E) (F := F)) :=
  (sndLpCLM (E := E) (F := F)).contDiff
@[fun_prop] theorem ContDiff.sndLp {n : WithTop ℕ∞} {w : H → WithLp 2 (E × F)}
    (hw : ContDiff ℝ n w) : ContDiff ℝ n (fun a ↦ sndLp (w a)) :=
  (contDiff_sndLp (E := E) (F := F)).comp hw
end PairCalculus

/-! ### Convertible nonconvex forms and classification predicates -/

/-- A convertible representation `[g : g₁, ..., gₛ ; h₁, ..., hᵣ]` on `WithLp 2 (E × F)` with
lifted objective `g`, `s` inequality constraints `gIneq`, and `r` equality constraints `hEq`. -/
@[ext]
structure ConvertibleForm (E F : Type*) (s r : ℕ) where
  /-- Lifted objective function `g : WithLp 2 (E × F) → ℝ`. -/
  g : WithLp 2 (E × F) → ℝ
  /-- Inequality constraint functions `gIneq i z ≤ 0`. -/
  gIneq : Fin s → WithLp 2 (E × F) → ℝ
  /-- Equality constraint functions `hEq j z = 0`. -/
  hEq : Fin r → WithLp 2 (E × F) → ℝ

namespace ConvertibleForm

section Sets
variable {E F : Type*} {s r : ℕ} (form : ConvertibleForm E F s r)
/-- Joint feasible set `{z | (∀ i, form.gIneq i z ≤ 0) ∧ (∀ j, form.hEq j z = 0)}`. -/
def feasibleSet : Set (WithLp 2 (E × F)) :=
  {z | (∀ i, form.gIneq i z ≤ 0) ∧ (∀ j, form.hEq j z = 0)}
theorem feasibleSet_def :
    form.feasibleSet = {z | (∀ i, form.gIneq i z ≤ 0) ∧ (∀ j, form.hEq j z = 0)} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {z : WithLp 2 (E × F)} :
    z ∈ form.feasibleSet ↔ (∀ i, form.gIneq i z ≤ 0) ∧ (∀ j, form.hEq j z = 0) := Iff.rfl
/-- Auxiliary-variable fiber `{y | pairLp x y ∈ form.feasibleSet}` over `x : E`. -/
def fiberSet (x : E) : Set F := {y | pairLp x y ∈ form.feasibleSet}
theorem fiberSet_def (x : E) : form.fiberSet x = {y | pairLp x y ∈ form.feasibleSet} := rfl
@[simp, grind =] theorem mem_fiberSet_iff {x : E} {y : F} :
    y ∈ form.fiberSet x ↔ pairLp x y ∈ form.feasibleSet := Iff.rfl
/-- Exact-agreement feasible set `{z ∈ form.feasibleSet | form.g z = f (fstLp z)}`. -/
def exactSet (f : E → ℝ) : Set (WithLp 2 (E × F)) :=
  {z ∈ form.feasibleSet | form.g z = f (fstLp z)}
theorem exactSet_def (f : E → ℝ) :
    form.exactSet f = {z ∈ form.feasibleSet | form.g z = f (fstLp z)} := rfl
@[simp, grind =] theorem mem_exactSet_iff {f : E → ℝ} {z : WithLp 2 (E × F)} :
    z ∈ form.exactSet f ↔ z ∈ form.feasibleSet ∧ form.g z = f (fstLp z) := Iff.rfl
/-- The exact-agreement set `exactSet f` is contained in `feasibleSet`. -/
theorem exactSet_subset_feasibleSet (f : E → ℝ) : form.exactSet f ⊆ form.feasibleSet :=
  fun _ hz ↦ hz.1
end Sets

section AlgebraicPredicates
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {s r : ℕ} (form : ConvertibleForm E F s r)

/-- Global convexity of `g` and all constraint functions `gIneq i`, `hEq j`. -/
def IsConvex : Prop := ConvexOn ℝ Set.univ form.g ∧
  (∀ i, ConvexOn ℝ Set.univ (form.gIneq i)) ∧ (∀ j, ConvexOn ℝ Set.univ (form.hEq j))
theorem isConvex_def : form.IsConvex = (ConvexOn ℝ Set.univ form.g ∧
    (∀ i, ConvexOn ℝ Set.univ (form.gIneq i)) ∧ (∀ j, ConvexOn ℝ Set.univ (form.hEq j))) := rfl
theorem isConvex_iff : form.IsConvex ↔ ConvexOn ℝ Set.univ form.g ∧
    (∀ i, ConvexOn ℝ Set.univ (form.gIneq i)) ∧ (∀ j, ConvexOn ℝ Set.univ (form.hEq j)) := Iff.rfl

/-- Representation condition: `form` is convex and for every `x : E`, `f x` is attained as the
minimum of `y ↦ form.g (pairLp x y)` over `form.fiberSet x`. -/
def Represents (f : E → ℝ) : Prop := form.IsConvex ∧ ∀ x : E, ∃ yBar ∈ form.fiberSet x,
  f x = form.g (pairLp x yBar) ∧ ∀ y ∈ form.fiberSet x, form.g (pairLp x yBar) ≤ form.g (pairLp x y)
theorem represents_def (f : E → ℝ) : form.Represents f = (form.IsConvex ∧ ∀ x : E,
    ∃ yBar ∈ form.fiberSet x, f x = form.g (pairLp x yBar) ∧
      ∀ y ∈ form.fiberSet x, form.g (pairLp x yBar) ≤ form.g (pairLp x y)) := rfl
theorem represents_iff (f : E → ℝ) : form.Represents f ↔ form.IsConvex ∧ ∀ x : E,
    ∃ yBar ∈ form.fiberSet x, f x = form.g (pairLp x yBar) ∧
      ∀ y ∈ form.fiberSet x, form.g (pairLp x yBar) ≤ form.g (pairLp x y) := Iff.rfl

/-- Exactness condition: `form` represents `f` and `form.g z = f (fstLp z)` on `feasibleSet`. -/
def IsExact (f : E → ℝ) : Prop :=
  form.Represents f ∧ ∀ z ∈ form.feasibleSet, form.g z = f (fstLp z)
theorem isExact_def (f : E → ℝ) :
    form.IsExact f = (form.Represents f ∧ ∀ z ∈ form.feasibleSet, form.g z = f (fstLp z)) := rfl
theorem isExact_iff (f : E → ℝ) :
    form.IsExact f ↔ form.Represents f ∧ ∀ z ∈ form.feasibleSet, form.g z = f (fstLp z) := Iff.rfl

variable {form}
theorem IsConvex.convexOn_g_pairLpLeft (h : form.IsConvex) (y : F) :
    ConvexOn ℝ Set.univ (fun x : E ↦ form.g (pairLp x y)) := h.1.comp_affineMap (pairLpLeftAffine y)
theorem IsConvex.convexOn_g_pairLpRight (h : form.IsConvex) (x : E) :
    ConvexOn ℝ Set.univ (fun y : F ↦ form.g (pairLp x y)) :=
  h.1.comp_affineMap (pairLpRightAffine x)
theorem Represents.isConvex {f : E → ℝ} (h : form.Represents f) : form.IsConvex := h.1
theorem Represents.fiberSet_nonempty {f : E → ℝ} (h : form.Represents f) (x : E) :
    (form.fiberSet x).Nonempty := let ⟨yBar, hyBar, _⟩ := h.2 x; ⟨yBar, hyBar⟩

/-- Under `form.Represents f`, `f (fstLp z) ≤ form.g z` for every feasible `z`. -/
theorem Represents.f_le_g_of_mem_feasibleSet {f : E → ℝ} (h : form.Represents f)
    {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet) : f (fstLp z) ≤ form.g z := by
  obtain ⟨yBar, _, hfg, hmin⟩ := h.2 (fstLp z)
  have hsnd : sndLp z ∈ form.fiberSet (fstLp z) := by
    simpa [mem_fiberSet_iff, pairLp_fstLp_sndLp] using hz
  simpa [hfg, pairLp_fstLp_sndLp] using hmin (sndLp z) hsnd

/-- Under `form.Represents f`, every `x : E` lifts to some `y : F` with
`pairLp x y ∈ form.exactSet f`. -/
theorem Represents.exists_mem_exactSet {f : E → ℝ} (h : form.Represents f) (x : E) :
    ∃ y : F, pairLp x y ∈ form.exactSet f :=
  let ⟨yBar, hyBar, hfg, _⟩ := h.2 x; ⟨yBar, hyBar, hfg.symm⟩

/-- Under `form.Represents f`, `fstLp` maps `form.exactSet f` onto `Set.univ`. -/
theorem Represents.image_fstLp_exactSet {f : E → ℝ} (h : form.Represents f) :
    fstLp '' form.exactSet f = Set.univ := by
  ext x; simp only [mem_image, mem_univ, iff_true]
  obtain ⟨y, hy⟩ := h.exists_mem_exactSet x; exact ⟨pairLp x y, hy, fstLp_pairLp x y⟩

/-- Under `form.Represents f`, `fstLp` maps `form.feasibleSet` onto `Set.univ`. -/
theorem Represents.image_fstLp_feasibleSet {f : E → ℝ} (h : form.Represents f) :
    fstLp '' form.feasibleSet = Set.univ := by
  ext x; simp only [mem_image, mem_univ, iff_true]
  obtain ⟨y, hy⟩ := h.exists_mem_exactSet x
  exact ⟨pairLp x y, form.exactSet_subset_feasibleSet f hy, fstLp_pairLp x y⟩

/-- Under `form.Represents f`, `f x` is the greatest lower bound of `y ↦ form.g (pairLp x y)`
on `form.fiberSet x`. -/
theorem Represents.isGLB_fiberSet {f : E → ℝ} (h : form.Represents f) (x : E) :
    IsGLB ((fun y ↦ form.g (pairLp x y)) '' form.fiberSet x) (f x) := by
  obtain ⟨yBar, hyBar, hfg, hmin⟩ := h.2 x
  exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact hfg.symm ▸ hmin y hy,
    fun b hb ↦ hfg ▸ hb ⟨yBar, hyBar, rfl⟩⟩

theorem IsExact.represents {f : E → ℝ} (h : form.IsExact f) : form.Represents f := h.1
theorem IsExact.eq_of_mem_feasibleSet {f : E → ℝ} (h : form.IsExact f)
    {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet) : form.g z = f (fstLp z) := h.2 z hz

/-- Under `form.IsExact f`, membership in `exactSet f` coincides with `feasibleSet`. -/
theorem IsExact.mem_exactSet_iff {f : E → ℝ} (h : form.IsExact f) {z : WithLp 2 (E × F)} :
    z ∈ form.exactSet f ↔ z ∈ form.feasibleSet := ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, h.2 z hz⟩⟩

/-- Under `form.IsExact f`, `form.feasibleSet = form.exactSet f`. -/
theorem IsExact.feasibleSet_eq_exactSet {f : E → ℝ} (h : form.IsExact f) :
    form.feasibleSet = form.exactSet f := by ext z; exact h.mem_exactSet_iff.symm

/-- Characterization of exactness by equality `form.feasibleSet = form.exactSet f`. -/
theorem isExact_iff_feasibleSet_eq_exactSet (f : E → ℝ) :
    form.IsExact f ↔ form.Represents f ∧ form.feasibleSet = form.exactSet f := by
  refine ⟨fun h ↦ ⟨h.1, h.feasibleSet_eq_exactSet⟩, fun ⟨hrep, heq⟩ ↦ ⟨hrep, fun z hz ↦ ?_⟩⟩
  have hz' : z ∈ form.exactSet f := heq ▸ hz; exact hz'.2
end AlgebraicPredicates

section TopologicalPredicates
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {s r : ℕ} (form : ConvertibleForm E F s r)
/-- Strong continuous convertibility: `form` represents `f` and `f, g, gIneq, hEq` are
continuous. -/
def IsStrongContinuous (f : E → ℝ) : Prop := form.Represents f ∧ Continuous f ∧
  Continuous form.g ∧ (∀ i, Continuous (form.gIneq i)) ∧ (∀ j, Continuous (form.hEq j))
theorem isStrongContinuous_def (f : E → ℝ) : form.IsStrongContinuous f = (form.Represents f ∧
    Continuous f ∧ Continuous form.g ∧ (∀ i, Continuous (form.gIneq i)) ∧
    (∀ j, Continuous (form.hEq j))) := rfl
theorem isStrongContinuous_iff (f : E → ℝ) : form.IsStrongContinuous f ↔ form.Represents f ∧
    Continuous f ∧ Continuous form.g ∧ (∀ i, Continuous (form.gIneq i)) ∧
    (∀ j, Continuous (form.hEq j)) := Iff.rfl
variable {form}
theorem IsStrongContinuous.represents {f : E → ℝ} (h : form.IsStrongContinuous f) :
    form.Represents f := h.1
end TopologicalPredicates

section DifferentiablePredicates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s r : ℕ} (form : ConvertibleForm E F s r)
/-- Differentiability of a convertible form: `form` is convex, `0 < s`, and `g, gIneq, hEq`
are globally Fréchet differentiable. -/
def IsDifferentiable : Prop := form.IsConvex ∧ 0 < s ∧ Differentiable ℝ form.g ∧
  (∀ i, Differentiable ℝ (form.gIneq i)) ∧ (∀ j, Differentiable ℝ (form.hEq j))
theorem isDifferentiable_def : form.IsDifferentiable = (form.IsConvex ∧ 0 < s ∧
    Differentiable ℝ form.g ∧ (∀ i, Differentiable ℝ (form.gIneq i)) ∧
    (∀ j, Differentiable ℝ (form.hEq j))) := rfl
theorem isDifferentiable_iff : form.IsDifferentiable ↔ form.IsConvex ∧ 0 < s ∧
    Differentiable ℝ form.g ∧ (∀ i, Differentiable ℝ (form.gIneq i)) ∧
    (∀ j, Differentiable ℝ (form.hEq j)) := Iff.rfl
/-- Twice differentiability of a convertible form: `form` is convex, `0 < s`, and `g, gIneq, hEq`
are `C²` (`ContDiff ℝ 2`). -/
def IsTwiceDifferentiable : Prop := form.IsConvex ∧ 0 < s ∧ ContDiff ℝ 2 form.g ∧
  (∀ i, ContDiff ℝ 2 (form.gIneq i)) ∧ (∀ j, ContDiff ℝ 2 (form.hEq j))
theorem isTwiceDifferentiable_def : form.IsTwiceDifferentiable = (form.IsConvex ∧ 0 < s ∧
    ContDiff ℝ 2 form.g ∧ (∀ i, ContDiff ℝ 2 (form.gIneq i)) ∧
    (∀ j, ContDiff ℝ 2 (form.hEq j))) := rfl
theorem isTwiceDifferentiable_iff : form.IsTwiceDifferentiable ↔ form.IsConvex ∧ 0 < s ∧
    ContDiff ℝ 2 form.g ∧ (∀ i, ContDiff ℝ 2 (form.gIneq i)) ∧
    (∀ j, ContDiff ℝ 2 (form.hEq j)) := Iff.rfl
/-- Strong differentiable convertibility: `form` represents `f`, `form.IsDifferentiable`, and `f`
is differentiable on `E`. -/
def IsStrongDifferentiable (f : E → ℝ) : Prop :=
  form.Represents f ∧ form.IsDifferentiable ∧ Differentiable ℝ f
theorem isStrongDifferentiable_def (f : E → ℝ) : form.IsStrongDifferentiable f =
    (form.Represents f ∧ form.IsDifferentiable ∧ Differentiable ℝ f) := rfl
theorem isStrongDifferentiable_iff (f : E → ℝ) : form.IsStrongDifferentiable f ↔
    form.Represents f ∧ form.IsDifferentiable ∧ Differentiable ℝ f := Iff.rfl
variable {form}
/-- Twice differentiability (`C²`) of a convertible form implies global differentiability. -/
theorem IsTwiceDifferentiable.isDifferentiable (h : form.IsTwiceDifferentiable) :
    form.IsDifferentiable :=
  ⟨h.1, h.2.1, h.2.2.1.differentiable (by simp),
    fun i ↦ (h.2.2.2.1 i).differentiable (by simp),
    fun j ↦ (h.2.2.2.2 j).differentiable (by simp)⟩
theorem IsStrongDifferentiable.isStrongContinuous {f : E → ℝ}
    (h : form.IsStrongDifferentiable f) : form.IsStrongContinuous f :=
  ⟨h.1, h.2.2.continuous, h.2.1.2.2.1.continuous,
    fun i ↦ (h.2.1.2.2.2.1 i).continuous, fun j ↦ (h.2.1.2.2.2.2 j).continuous⟩
end DifferentiablePredicates

end ConvertibleForm

/-! ### Function-level convertibility predicates -/

section FunctionPredicates
section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- `f : E → ℝ` is convertible nonconvex if it has a representing `ConvertibleForm`. -/
def IsConvertibleNonconvex (f : E → ℝ) : Prop :=
  ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.Represents f
theorem isConvertibleNonconvex_def (f : E → ℝ) : IsConvertibleNonconvex f = ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.Represents f := rfl
theorem isConvertibleNonconvex_iff (f : E → ℝ) : IsConvertibleNonconvex f ↔ ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.Represents f := Iff.rfl
/-- `f : E → ℝ` is exact convertible nonconvex if it admits an exact `ConvertibleForm`. -/
def IsExactConvertibleNonconvex (f : E → ℝ) : Prop :=
  ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsExact f
theorem isExactConvertibleNonconvex_def (f : E → ℝ) : IsExactConvertibleNonconvex f = ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsExact f := rfl
theorem isExactConvertibleNonconvex_iff (f : E → ℝ) : IsExactConvertibleNonconvex f ↔ ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsExact f := Iff.rfl
theorem IsExactConvertibleNonconvex.isConvertibleNonconvex {f : E → ℝ}
    (h : IsExactConvertibleNonconvex f) : IsConvertibleNonconvex f :=
  let ⟨m, s, r, form, hform⟩ := h; ⟨m, s, r, form, hform.1⟩
end Algebraic

section Topological
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
/-- `f : E → ℝ` is strong continuous convertible nonconvex if it has a continuous representing
`ConvertibleForm` and `f` is continuous. -/
def IsStrongContinuousConvertible (f : E → ℝ) : Prop := ∃ (m s r : ℕ)
  (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsStrongContinuous f
theorem isStrongContinuousConvertible_def (f : E → ℝ) : IsStrongContinuousConvertible f =
    ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r),
      form.IsStrongContinuous f := rfl
theorem isStrongContinuousConvertible_iff (f : E → ℝ) : IsStrongContinuousConvertible f ↔
    ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r),
      form.IsStrongContinuous f := Iff.rfl
theorem IsStrongContinuousConvertible.isConvertibleNonconvex {f : E → ℝ}
    (h : IsStrongContinuousConvertible f) : IsConvertibleNonconvex f :=
  let ⟨m, s, r, form, hform⟩ := h; ⟨m, s, r, form, hform.1⟩
end Topological

section Differentiable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- `f : E → ℝ` is differentiable convertible nonconvex if it has a representing differentiable
`ConvertibleForm`. -/
def IsDiffConvertibleNonconvex (f : E → ℝ) : Prop := ∃ (m s r : ℕ)
  (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r),
  form.Represents f ∧ form.IsDifferentiable
theorem isDiffConvertibleNonconvex_def (f : E → ℝ) : IsDiffConvertibleNonconvex f =
    ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r),
      form.Represents f ∧ form.IsDifferentiable := rfl
theorem isDiffConvertibleNonconvex_iff (f : E → ℝ) : IsDiffConvertibleNonconvex f ↔
    ∃ (m s r : ℕ) (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r),
      form.Represents f ∧ form.IsDifferentiable := Iff.rfl
/-- `f : E → ℝ` is strong differentiable convertible nonconvex if it admits a strong
differentiable `ConvertibleForm`. -/
def IsStrongDiffConvertible (f : E → ℝ) : Prop := ∃ (m s r : ℕ)
  (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsStrongDifferentiable f
theorem isStrongDiffConvertible_def (f : E → ℝ) : IsStrongDiffConvertible f = ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsStrongDifferentiable f := rfl
theorem isStrongDiffConvertible_iff (f : E → ℝ) : IsStrongDiffConvertible f ↔ ∃ (m s r : ℕ)
    (form : ConvertibleForm E (EuclideanSpace ℝ (Fin m)) s r), form.IsStrongDifferentiable f :=
  Iff.rfl
theorem IsDiffConvertibleNonconvex.isConvertibleNonconvex {f : E → ℝ}
    (h : IsDiffConvertibleNonconvex f) : IsConvertibleNonconvex f :=
  let ⟨m, s, r, form, hrep, _⟩ := h; ⟨m, s, r, form, hrep⟩
theorem IsStrongDiffConvertible.isDiffConvertibleNonconvex {f : E → ℝ}
    (h : IsStrongDiffConvertible f) : IsDiffConvertibleNonconvex f :=
  let ⟨m, s, r, form, hform⟩ := h; ⟨m, s, r, form, hform.1, hform.2.1⟩
theorem IsStrongDiffConvertible.isStrongContinuousConvertible {f : E → ℝ}
    (h : IsStrongDiffConvertible f) : IsStrongContinuousConvertible f :=
  let ⟨m, s, r, form, hform⟩ := h; ⟨m, s, r, form, hform.isStrongContinuous⟩
end Differentiable
end FunctionPredicates

/-! ### Equivalence of `(UOP)` and `(CNP)` and convexity of the feasible set -/

namespace ConvertibleForm

section Equivalence
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {s r : ℕ} {form : ConvertibleForm E F s r}

/-- Global optimality equivalence between `(UOP)` and `(CNP)` at a point in `exactSet f`:
`xStar` minimizes `f` on `Set.univ` iff `pairLp xStar yStar` minimizes `form.g` on
`form.feasibleSet`. -/
theorem isMinOn_univ_iff_isMinOn_feasibleSet {f : E → ℝ} (hrep : form.Represents f)
    {xStar : E} {yStar : F} (hmem : pairLp xStar yStar ∈ form.exactSet f) :
    IsMinOn f Set.univ xStar ↔ IsMinOn form.g form.feasibleSet (pairLp xStar yStar) := by
  have heq : form.g (pairLp xStar yStar) = f xStar := by simpa [fstLp_pairLp] using hmem.2
  rw [isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun hx z hz ↦ heq ▸ (hx (fstLp z)).trans (hrep.f_le_g_of_mem_feasibleSet hz),
    fun hz x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
  have hgx : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using hy.2
  rw [← heq, ← hgx]; exact hz (pairLp x y) hy.1
/-- Global optimality equivalence between `(UOP)` and minimizing `form.g` on `form.exactSet f`. -/
theorem isMinOn_univ_iff_isMinOn_exactSet {f : E → ℝ} (hrep : form.Represents f)
    {xStar : E} {yStar : F} (hmem : pairLp xStar yStar ∈ form.exactSet f) :
    IsMinOn f Set.univ xStar ↔ IsMinOn form.g (form.exactSet f) (pairLp xStar yStar) := by
  have heq : form.g (pairLp xStar yStar) = f xStar := by simpa [fstLp_pairLp] using hmem.2
  refine ⟨fun hx ↦ ((isMinOn_univ_iff_isMinOn_feasibleSet hrep hmem).1 hx).of_subset
    (form.exactSet_subset_feasibleSet f), ?_⟩
  rw [isMinOn_iff, isMinOn_univ_iff]; intro hz x
  obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
  have hgx : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using hy.2
  rw [← heq, ← hgx]; exact hz (pairLp x y) hy
/-- Every global minimizer `zStar` of `form.g` on `form.feasibleSet` lies in `form.exactSet f`
and projects via `fstLp` to a global minimizer of `f` on `Set.univ`. -/
theorem isMinOn_feasibleSet_mem_exactSet {f : E → ℝ} (hrep : form.Represents f)
    {zStar : WithLp 2 (E × F)} (hz : zStar ∈ form.feasibleSet)
    (hmin : IsMinOn form.g form.feasibleSet zStar) :
    zStar ∈ form.exactSet f ∧ IsMinOn f Set.univ (fstLp zStar) := by
  obtain ⟨yBar, hyBar, hfg, hfiber⟩ := hrep.2 (fstLp zStar)
  have hsnd : sndLp zStar ∈ form.fiberSet (fstLp zStar) := by
    simpa [mem_fiberSet_iff, pairLp_fstLp_sndLp] using hz
  have hle₁ : form.g zStar ≤ form.g (pairLp (fstLp zStar) yBar) := hmin hyBar
  have hle₂ : form.g (pairLp (fstLp zStar) yBar) ≤ form.g zStar := by
    simpa [pairLp_fstLp_sndLp] using hfiber (sndLp zStar) hsnd
  have hmem : zStar ∈ form.exactSet f := ⟨hz, (le_antisymm hle₁ hle₂).trans hfg.symm⟩
  have hmem' : pairLp (fstLp zStar) (sndLp zStar) ∈ form.exactSet f := by
    simpa [pairLp_fstLp_sndLp] using hmem
  have hmin' : IsMinOn form.g form.feasibleSet (pairLp (fstLp zStar) (sndLp zStar)) := by
    simpa [pairLp_fstLp_sndLp] using hmin
  exact ⟨hmem, (isMinOn_univ_iff_isMinOn_feasibleSet hrep hmem').2 hmin'⟩
/-- Under `form.Represents f`, the image of `form.exactSet f` under `form.g` equals `f '' univ`. -/
theorem image_g_exactSet_eq_image_univ {f : E → ℝ} (hrep : form.Represents f) :
    form.g '' form.exactSet f = f '' Set.univ := by
  ext t; refine ⟨fun ⟨z, hz, ht⟩ ↦ ⟨fstLp z, mem_univ _, ht ▸ hz.2.symm⟩, fun ⟨x, _, ht⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
  exact ⟨pairLp x y, hy, by simpa [fstLp_pairLp, ht] using hy.2⟩
/-- Under `form.Represents f`, `f '' Set.univ` is bounded below iff
`form.g '' form.feasibleSet` is bounded below. -/
theorem bddBelow_image_univ_iff_bddBelow_feasibleSet {f : E → ℝ} (hrep : form.Represents f) :
    BddBelow (f '' Set.univ) ↔ BddBelow (form.g '' form.feasibleSet) := by
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hm ⟨fstLp z, mem_univ _, rfl⟩).trans (hrep.f_le_g_of_mem_feasibleSet hz)
  · rw [← image_g_exactSet_eq_image_univ hrep]
    exact lowerBounds_mono_set (image_mono (form.exactSet_subset_feasibleSet f)) hm
/-- Infimum equivalence between `(UOP)` and `(CNP)`:
`sInf (f '' Set.univ) = sInf (form.g '' form.feasibleSet)`. -/
theorem sInf_image_univ_eq_sInf_feasibleSet {f : E → ℝ} (hrep : form.Represents f) :
    sInf (f '' Set.univ) = sInf (form.g '' form.feasibleSet) := by
  have huniv : (f '' Set.univ).Nonempty := ⟨f 0, 0, mem_univ _, rfl⟩
  have hfeas : (form.g '' form.feasibleSet).Nonempty := by
    rw [← image_g_exactSet_eq_image_univ hrep] at huniv
    exact huniv.mono (image_mono (form.exactSet_subset_feasibleSet f))
  by_cases hbdd : BddBelow (f '' Set.univ)
  · have hbdd_feas := (bddBelow_image_univ_iff_bddBelow_feasibleSet hrep).1 hbdd
    refine le_antisymm (le_csInf hfeas ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (csInf_le hbdd ⟨fstLp z, mem_univ _, rfl⟩).trans (hrep.f_le_g_of_mem_feasibleSet hz)
    · rw [← image_g_exactSet_eq_image_univ hrep]
      exact csInf_le_csInf hbdd_feas (by rw [image_g_exactSet_eq_image_univ hrep]; exact huniv)
        (image_mono (form.exactSet_subset_feasibleSet f))
  · have hbdd_feas : ¬ BddBelow (form.g '' form.feasibleSet) := by
      rwa [← bddBelow_image_univ_iff_bddBelow_feasibleSet hrep]
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd_feas]
/-- When `form` is convex and all equality constraints `hEq j` are affine, `form.feasibleSet`
is a convex subset of `WithLp 2 (E × F)`. -/
theorem convex_feasibleSet_of_affine_hEq (hconv : form.IsConvex)
    (haff : ∀ j z₁ z₂ a b, a + b = 1 →
      form.hEq j (a • z₁ + b • z₂) = a * form.hEq j z₁ + b * form.hEq j z₂) :
    Convex ℝ form.feasibleSet := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hle := (hconv.2.1 i).2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    have h1 : a * form.gIneq i z₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hz₁.1 i)
    have h2 : b * form.gIneq i z₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hz₂.1 i)
    linarith [smul_eq_mul a (form.gIneq i z₁), smul_eq_mul b (form.gIneq i z₂)]
  · rw [haff j z₁ z₂ a b hab, hz₁.2 j, hz₂.2 j, mul_zero, mul_zero, add_zero]
/-- When `r = 0` and `form` is convex, `form.feasibleSet` is convex. -/
theorem convex_feasibleSet_of_eq_zero {form : ConvertibleForm E F s 0} (hconv : form.IsConvex) :
    Convex ℝ form.feasibleSet := convex_feasibleSet_of_affine_hEq hconv (fun j ↦ Fin.elim0 j)
end Equivalence

/-! ### Finite-dimensional `EuclideanSpace` transfer -/

section ToEuclideanSpace
variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s r : ℕ}

/-- Transfer a `ConvertibleForm E F s r` to `ConvertibleForm E (EuclideanSpace ℝ (Fin d)) s r`
(`d = Module.finrank ℝ F`) using `stdOrthonormalBasis ℝ F`. -/
noncomputable def toEuclideanSpace (form : ConvertibleForm E F s r) :
    ConvertibleForm E (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) s r where
  g z := form.g (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z)))
  gIneq i z := form.gIneq i (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z)))
  hEq j z := form.hEq j (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z)))

theorem toEuclideanSpace_g (form : ConvertibleForm E F s r)
    (z : WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) :
    form.toEuclideanSpace.g z =
      form.g (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z))) := rfl
theorem toEuclideanSpace_gIneq (form : ConvertibleForm E F s r) (i : Fin s)
    (z : WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) :
    form.toEuclideanSpace.gIneq i z =
      form.gIneq i (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z))) := rfl
theorem toEuclideanSpace_hEq (form : ConvertibleForm E F s r) (j : Fin r)
    (z : WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) :
    form.toEuclideanSpace.hEq j z =
      form.hEq j (pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z))) := rfl
/-- Feasibility for `form.toEuclideanSpace` via `stdOrthonormalBasis ℝ F`. -/
theorem mem_feasibleSet_toEuclideanSpace_iff (form : ConvertibleForm E F s r)
    {z : WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))} :
    z ∈ form.toEuclideanSpace.feasibleSet ↔
      pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z)) ∈ form.feasibleSet := by
  simp only [mem_feasibleSet_iff, toEuclideanSpace_gIneq, toEuclideanSpace_hEq]
/-- Fiber membership for `form.toEuclideanSpace` via `stdOrthonormalBasis ℝ F`. -/
theorem mem_fiberSet_toEuclideanSpace_iff (form : ConvertibleForm E F s r) {x : E}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))} :
    y ∈ form.toEuclideanSpace.fiberSet x ↔
      (stdOrthonormalBasis ℝ F).repr.symm y ∈ form.fiberSet x := by
  simp only [mem_fiberSet_iff, mem_feasibleSet_toEuclideanSpace_iff, fstLp_pairLp, sndLp_pairLp]
private noncomputable def toEuclideanSpaceLM [AddCommGroup E] [Module ℝ E] :
    WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ≃ₗ[ℝ] WithLp 2 (E × F) :=
  ((LinearEquiv.refl ℝ E).prodCongr (stdOrthonormalBasis ℝ F).repr.symm.toLinearEquiv).withLpCongr 2
private noncomputable def toEuclideanSpaceCLE [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ≃L[ℝ] WithLp 2 (E × F) where
  toLinearEquiv := toEuclideanSpaceLM (E := E) (F := F)
  continuous_toFun := Continuous.pairLp continuous_fstLp
    ((stdOrthonormalBasis ℝ F).repr.symm.continuous.comp continuous_sndLp)
  continuous_invFun := Continuous.pairLp continuous_fstLp
    ((stdOrthonormalBasis ℝ F).repr.continuous.comp continuous_sndLp)
private lemma comp_iff_of_symm {A B : Type*} (f : A → B) (g : B → A)
    (hfg : ∀ z, f (g z) = z) (P : (B → ℝ) → Prop) (P' : (A → ℝ) → Prop)
    (h1 : ∀ φ, P φ → P' (φ ∘ f)) (h2 : ∀ ψ, P' ψ → P (ψ ∘ g)) (φ : B → ℝ) :
    P' (φ ∘ f) ↔ P φ := by
  refine ⟨fun h ↦ ?_, h1 φ⟩
  have h3 := h2 (φ ∘ f) h
  rwa [show (φ ∘ f) ∘ g = φ from funext fun z ↦ congrArg φ (hfg z)] at h3
private lemma toEuclideanSpace_triple_iff (form : ConvertibleForm E F s r)
    {L : WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) → WithLp 2 (E × F)}
    (hL : ∀ z, L z = pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr.symm (sndLp z)))
    (P : (WithLp 2 (E × F) → ℝ) → Prop)
    (P' : (WithLp 2 (E × EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) → ℝ) → Prop)
    (hiff : ∀ φ, P' (φ ∘ L) ↔ P φ) :
    (P' form.toEuclideanSpace.g ∧ (∀ i, P' (form.toEuclideanSpace.gIneq i)) ∧
      (∀ j, P' (form.toEuclideanSpace.hEq j))) ↔
      (P form.g ∧ (∀ i, P (form.gIneq i)) ∧ (∀ j, P (form.hEq j))) := by
  have hg : form.toEuclideanSpace.g = form.g ∘ L :=
    funext fun z ↦ by rw [toEuclideanSpace_g, ← hL]; rfl
  have hgI : ∀ i, form.toEuclideanSpace.gIneq i = form.gIneq i ∘ L :=
    fun i ↦ funext fun z ↦ by rw [toEuclideanSpace_gIneq, ← hL]; rfl
  have hhE : ∀ j, form.toEuclideanSpace.hEq j = form.hEq j ∘ L :=
    fun j ↦ funext fun z ↦ by rw [toEuclideanSpace_hEq, ← hL]; rfl
  rw [hg]; simp_rw [hgI, hhE, hiff]
/-- `toEuclideanSpace` preserves `IsConvex` (as an equivalence). -/
theorem toEuclideanSpace_isConvex_iff [AddCommGroup E] [Module ℝ E]
    (form : ConvertibleForm E F s r) : form.toEuclideanSpace.IsConvex ↔ form.IsConvex := by
  let e := toEuclideanSpaceLM (E := E) (F := F)
  have hcomp : ∀ φ : WithLp 2 (E × F) → ℝ, ConvexOn ℝ Set.univ (φ ∘ e) ↔ ConvexOn ℝ Set.univ φ :=
    comp_iff_of_symm e e.symm e.apply_symm_apply _ _ (fun _ h ↦ h.comp_linearMap e.toLinearMap)
      (fun _ h ↦ by simpa using h.comp_linearMap e.symm.toLinearMap)
  exact (isConvex_iff _).trans
    ((toEuclideanSpace_triple_iff form (fun _ ↦ rfl) _ _ hcomp).trans (isConvex_iff _).symm)
/-- `toEuclideanSpace` preserves `Represents` (as an equivalence). -/
theorem toEuclideanSpace_represents_iff [AddCommGroup E] [Module ℝ E]
    (form : ConvertibleForm E F s r) (f : E → ℝ) :
    form.toEuclideanSpace.Represents f ↔ form.Represents f := by
  rw [represents_iff, represents_iff, toEuclideanSpace_isConvex_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨yBar, hyBar, hfg, hmin⟩
    refine ⟨(stdOrthonormalBasis ℝ F).repr.symm yBar,
      (mem_fiberSet_toEuclideanSpace_iff form).1 hyBar, ?_, fun y hy ↦ ?_⟩
    · rw [toEuclideanSpace_g, fstLp_pairLp, sndLp_pairLp] at hfg; exact hfg
    · have hy' : (stdOrthonormalBasis ℝ F).repr y ∈ form.toEuclideanSpace.fiberSet x := by
        rw [mem_fiberSet_toEuclideanSpace_iff, LinearIsometryEquiv.symm_apply_apply]; exact hy
      have hle := hmin ((stdOrthonormalBasis ℝ F).repr y) hy'
      rw [toEuclideanSpace_g, toEuclideanSpace_g, fstLp_pairLp, fstLp_pairLp,
        sndLp_pairLp, sndLp_pairLp, LinearIsometryEquiv.symm_apply_apply] at hle; exact hle
  · rintro ⟨yBar, hyBar, hfg, hmin⟩
    refine ⟨(stdOrthonormalBasis ℝ F).repr yBar, ?_, ?_, fun y hy ↦ ?_⟩
    · rw [mem_fiberSet_toEuclideanSpace_iff, LinearIsometryEquiv.symm_apply_apply]; exact hyBar
    · rw [toEuclideanSpace_g, fstLp_pairLp, sndLp_pairLp, LinearIsometryEquiv.symm_apply_apply]
      exact hfg
    · have hle := hmin ((stdOrthonormalBasis ℝ F).repr.symm y)
        ((mem_fiberSet_toEuclideanSpace_iff form).1 hy)
      rw [toEuclideanSpace_g, toEuclideanSpace_g, fstLp_pairLp, fstLp_pairLp,
        sndLp_pairLp, sndLp_pairLp, LinearIsometryEquiv.symm_apply_apply]; exact hle
/-- `toEuclideanSpace` preserves `IsExact` (as an equivalence). -/
theorem toEuclideanSpace_isExact_iff [AddCommGroup E] [Module ℝ E]
    (form : ConvertibleForm E F s r) (f : E → ℝ) :
    form.toEuclideanSpace.IsExact f ↔ form.IsExact f := by
  rw [isExact_iff, isExact_iff, toEuclideanSpace_represents_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hz' : pairLp (fstLp z) ((stdOrthonormalBasis ℝ F).repr (sndLp z)) ∈
        form.toEuclideanSpace.feasibleSet := by
      rw [mem_feasibleSet_toEuclideanSpace_iff, fstLp_pairLp, sndLp_pairLp,
        LinearIsometryEquiv.symm_apply_apply, pairLp_fstLp_sndLp]; exact hz
    have heq := h _ hz'
    rw [toEuclideanSpace_g, fstLp_pairLp, sndLp_pairLp,
      LinearIsometryEquiv.symm_apply_apply, pairLp_fstLp_sndLp] at heq; exact heq
  · rw [toEuclideanSpace_g]
    have heq := h _ ((mem_feasibleSet_toEuclideanSpace_iff form).1 hz); rwa [fstLp_pairLp] at heq
/-- `toEuclideanSpace` preserves `IsStrongContinuous` (as an equivalence). -/
theorem toEuclideanSpace_isStrongContinuous_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (form : ConvertibleForm E F s r) (f : E → ℝ) :
    form.toEuclideanSpace.IsStrongContinuous f ↔ form.IsStrongContinuous f := by
  let e := toEuclideanSpaceCLE (E := E) (F := F)
  have hcomp : ∀ φ : WithLp 2 (E × F) → ℝ, Continuous (φ ∘ e) ↔ Continuous φ :=
    comp_iff_of_symm e e.symm e.apply_symm_apply _ _
      (fun _ h ↦ h.comp e.continuous) (fun _ h ↦ h.comp e.symm.continuous)
  rw [isStrongContinuous_iff, isStrongContinuous_iff, toEuclideanSpace_represents_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    toEuclideanSpace_triple_iff form (fun _ ↦ rfl) _ _ hcomp
/-- `toEuclideanSpace` preserves `IsDifferentiable` (as an equivalence). -/
theorem toEuclideanSpace_isDifferentiable_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (form : ConvertibleForm E F s r) :
    form.toEuclideanSpace.IsDifferentiable ↔ form.IsDifferentiable := by
  let e := toEuclideanSpaceCLE (E := E) (F := F)
  have hcomp : ∀ φ : WithLp 2 (E × F) → ℝ, Differentiable ℝ (φ ∘ e) ↔ Differentiable ℝ φ :=
    comp_iff_of_symm e e.symm e.apply_symm_apply _ _
      (fun _ h ↦ h.comp e.differentiable) (fun _ h ↦ h.comp e.symm.differentiable)
  rw [isDifferentiable_iff, isDifferentiable_iff, toEuclideanSpace_isConvex_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    toEuclideanSpace_triple_iff form (fun _ ↦ rfl) _ _ hcomp
/-- `toEuclideanSpace` preserves `IsTwiceDifferentiable` (as an equivalence). -/
theorem toEuclideanSpace_isTwiceDifferentiable_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (form : ConvertibleForm E F s r) :
    form.toEuclideanSpace.IsTwiceDifferentiable ↔ form.IsTwiceDifferentiable := by
  let e := toEuclideanSpaceCLE (E := E) (F := F)
  have hcomp : ∀ φ : WithLp 2 (E × F) → ℝ, ContDiff ℝ 2 (φ ∘ e) ↔ ContDiff ℝ 2 φ :=
    comp_iff_of_symm e e.symm e.apply_symm_apply _ _
      (fun _ h ↦ h.comp e.contDiff) (fun _ h ↦ h.comp e.symm.contDiff)
  rw [isTwiceDifferentiable_iff, isTwiceDifferentiable_iff, toEuclideanSpace_isConvex_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    toEuclideanSpace_triple_iff form (fun _ ↦ rfl) _ _ hcomp
/-- `toEuclideanSpace` preserves `IsStrongDifferentiable` (as an equivalence). -/
theorem toEuclideanSpace_isStrongDifferentiable_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    (form : ConvertibleForm E F s r) (f : E → ℝ) :
    form.toEuclideanSpace.IsStrongDifferentiable f ↔ form.IsStrongDifferentiable f := by
  simp only [isStrongDifferentiable_iff, toEuclideanSpace_represents_iff,
    toEuclideanSpace_isDifferentiable_iff]
end ToEuclideanSpace

end ConvertibleForm

section FunctionFiniteDim
variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s r : ℕ}
/-- Representing `ConvertibleForm` over finite-dimensional `F` witnesses
`IsConvertibleNonconvex`. -/
theorem IsConvertibleNonconvex.of_form_finiteDimensional [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (form : ConvertibleForm E F s r) (h : form.Represents f) :
    IsConvertibleNonconvex f :=
  ⟨Module.finrank ℝ F, s, r, form.toEuclideanSpace, (form.toEuclideanSpace_represents_iff f).2 h⟩
/-- Exact `ConvertibleForm` over finite-dimensional `F` witnesses `IsExactConvertibleNonconvex`. -/
theorem IsExactConvertibleNonconvex.of_form_finiteDimensional [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (form : ConvertibleForm E F s r) (h : form.IsExact f) :
    IsExactConvertibleNonconvex f :=
  ⟨Module.finrank ℝ F, s, r, form.toEuclideanSpace, (form.toEuclideanSpace_isExact_iff f).2 h⟩
/-- Strong continuous `ConvertibleForm` over finite-dimensional `F` witnesses
`IsStrongContinuousConvertible`. -/
theorem IsStrongContinuousConvertible.of_form_finiteDimensional [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} (form : ConvertibleForm E F s r)
    (h : form.IsStrongContinuous f) : IsStrongContinuousConvertible f :=
  ⟨Module.finrank ℝ F, s, r, form.toEuclideanSpace,
    (form.toEuclideanSpace_isStrongContinuous_iff f).2 h⟩
/-- Differentiable representing `ConvertibleForm` over finite-dimensional `F` witnesses
`IsDiffConvertibleNonconvex`. -/
theorem IsDiffConvertibleNonconvex.of_form_finiteDimensional [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (form : ConvertibleForm E F s r)
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable) : IsDiffConvertibleNonconvex f :=
  ⟨Module.finrank ℝ F, s, r, form.toEuclideanSpace,
    (form.toEuclideanSpace_represents_iff f).2 hrep,
    form.toEuclideanSpace_isDifferentiable_iff.2 hdiff⟩
/-- Strong differentiable `ConvertibleForm` over finite-dimensional `F` witnesses
`IsStrongDiffConvertible`. -/
theorem IsStrongDiffConvertible.of_form_finiteDimensional [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (form : ConvertibleForm E F s r)
    (h : form.IsStrongDifferentiable f) : IsStrongDiffConvertible f :=
  ⟨Module.finrank ℝ F, s, r, form.toEuclideanSpace,
    (form.toEuclideanSpace_isStrongDifferentiable_iff f).2 h⟩
end FunctionFiniteDim

/-! ### Concrete non-degenerate witnesses -/

section ConcreteWitnesses
private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) htri
  have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    nlinarith [show a - a ^ 2 = a * b by nlinarith, show b - b ^ 2 = a * b by nlinarith]
  simpa only [smul_eq_mul] using hsq.trans (by linarith)
private noncomputable def sndCoordZeroCLM :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) ∘L sndLpCLM
private lemma convexOn_univ_neg_sndCoord :
    ConvexOn ℝ Set.univ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ↦ -(sndLp z) 0) :=
  (-sndCoordZeroCLM.toLinearMap).convexOn convex_univ
private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
private lemma not_convexOn_of_single_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlt : (1 / 2 : ℝ) * f (EuclideanSpace.single 0 1) +
      (1 / 2 : ℝ) * f (EuclideanSpace.single 0 (-1)) < f 0) : ¬ ConvexOn ℝ Set.univ f := by
  intro hc
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1 : ℝ)
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i; fin_cases i <;> simp [x₁, x₂, EuclideanSpace.single]
  have hle := hc.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hle; simp only [smul_eq_mul] at hle; linarith
/-- Concrete nonconvex objective `f(x) = -‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def negNormSqFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -‖x‖ ^ 2
theorem negNormSqFun_def (x : EuclideanSpace ℝ (Fin 2)) : negNormSqFun x = -‖x‖ ^ 2 := rfl
/-- Concrete `ConvertibleForm` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)` for
`f(x) = -‖x‖²`, with `g(x, y) = -y 0`, `gIneq 0 (x, y) = -y 0`, and `hEq 0 (x, y) = ‖x‖² - y 0`. -/
noncomputable def negNormSqForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) 1 1 where
  g z := -(sndLp z) 0
  gIneq _ z := -(sndLp z) 0
  hEq _ z := ‖fstLp z‖ ^ 2 - (sndLp z) 0
theorem mem_feasibleSet_negNormSqForm_iff
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))} :
    z ∈ negNormSqForm.feasibleSet ↔ (sndLp z) 0 = ‖fstLp z‖ ^ 2 := by
  simp only [ConvertibleForm.mem_feasibleSet_iff, negNormSqForm]
  exact ⟨fun ⟨_, hEq⟩ ↦ by linarith [hEq 0],
    fun h ↦ ⟨fun _ ↦ by linarith [sq_nonneg ‖fstLp z‖], fun _ ↦ by linarith⟩⟩
private lemma isExact_of_normSq_feasible
    {form : ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) 1 1}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hconv : form.IsConvex)
    (hfeas : form.feasibleSet = negNormSqForm.feasibleSet)
    (hg : ∀ z, (sndLp z) 0 = ‖fstLp z‖ ^ 2 → form.g z = f (fstLp z)) : form.IsExact f := by
  refine ⟨⟨hconv, fun x ↦ ?_⟩, fun z hz ↦ hg z (mem_feasibleSet_negNormSqForm_iff.1 (hfeas ▸ hz))⟩
  let yBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ‖x‖ ^ 2)
  have hyBar : yBar ∈ form.fiberSet x := by
    rw [ConvertibleForm.mem_fiberSet_iff, hfeas, mem_feasibleSet_negNormSqForm_iff,
      fstLp_pairLp, sndLp_pairLp]
  have hfx : f x = form.g (pairLp x yBar) := by
    have := hg (pairLp x yBar) (by simp [yBar]); simpa [fstLp_pairLp] using this.symm
  refine ⟨yBar, hyBar, hfx, fun y hy ↦ ?_⟩
  rw [ConvertibleForm.mem_fiberSet_iff, hfeas, mem_feasibleSet_negNormSqForm_iff,
    fstLp_pairLp, sndLp_pairLp] at hy
  have hgy := hg (pairLp x y) (by simpa [fstLp_pairLp, sndLp_pairLp] using hy)
  rw [fstLp_pairLp] at hgy; rw [hgy, hfx]
/-- `negNormSqForm` is convex in `g`, `gIneq`, and `hEq`. -/
theorem negNormSqForm_isConvex : negNormSqForm.IsConvex := by
  refine ⟨convexOn_univ_neg_sndCoord, fun _ ↦ convexOn_univ_neg_sndCoord, fun _ ↦ ?_⟩
  have h1 : ConvexOn ℝ Set.univ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ↦ ‖fstLp z‖ ^ 2) :=
    convexOn_univ_norm_sq.comp_linearMap fstLpCLM.toLinearMap
  exact (h1.add convexOn_univ_neg_sndCoord).congr fun z _ ↦ (sub_eq_add_neg _ _).symm
/-- `negNormSqForm` is an exact, twice-differentiable, strong differentiable convertible form for
the nonconvex function `negNormSqFun`, with fiber and unit-ball optimality. -/
theorem negNormSqForm_properties :
    negNormSqForm.IsExact negNormSqFun ∧ negNormSqForm.IsTwiceDifferentiable ∧
      negNormSqForm.IsStrongDifferentiable negNormSqFun ∧ ¬ ConvexOn ℝ Set.univ negNormSqFun ∧
      (∀ x, IsMinOn (fun y ↦ negNormSqForm.g (pairLp x y)) (negNormSqForm.fiberSet x)
        (WithLp.toLp 2 (fun _ ↦ ‖x‖ ^ 2))) ∧
      IsMinOn negNormSqFun (Metric.closedBall 0 1) (EuclideanSpace.single 0 1) ∧
      IsMinOn negNormSqForm.g {z ∈ negNormSqForm.feasibleSet | ‖fstLp z‖ ≤ 1}
        (pairLp (EuclideanSpace.single 0 1) (WithLp.toLp 2 (fun _ ↦ 1))) := by
  have hex : negNormSqForm.IsExact negNormSqFun :=
    isExact_of_normSq_feasible negNormSqForm_isConvex rfl fun z hz ↦ by
      simp [negNormSqForm, negNormSqFun_def, hz]
  have h2 : negNormSqForm.IsTwiceDifferentiable :=
    ⟨negNormSqForm_isConvex, Nat.one_pos, sndCoordZeroCLM.contDiff.neg,
      fun _ ↦ sndCoordZeroCLM.contDiff.neg,
      fun _ ↦ ((contDiff_norm_sq ℝ).comp contDiff_fstLp).sub sndCoordZeroCLM.contDiff⟩
  have hsd : negNormSqForm.IsStrongDifferentiable negNormSqFun :=
    ⟨hex.represents, h2.isDifferentiable, ((contDiff_norm_sq ℝ (n := 1)).differentiable_one).neg⟩
  have hnonconv : ¬ ConvexOn ℝ Set.univ negNormSqFun :=
    not_convexOn_of_single_zero (by simp [negNormSqFun_def])
  have hfib : ∀ x, IsMinOn (fun y ↦ negNormSqForm.g (pairLp x y)) (negNormSqForm.fiberSet x)
      (WithLp.toLp 2 (fun _ ↦ ‖x‖ ^ 2)) := fun x y hy ↦ by
    rw [ConvertibleForm.mem_fiberSet_iff, mem_feasibleSet_negNormSqForm_iff,
      fstLp_pairLp, sndLp_pairLp] at hy; simp [negNormSqForm, hy]
  have hball : IsMinOn negNormSqFun (Metric.closedBall 0 1) (EuclideanSpace.single 0 1) := by
    rw [isMinOn_iff]; intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
    simp only [negNormSqFun_def, norm_single_zero_one]; linarith
  have hfball : IsMinOn negNormSqForm.g {z ∈ negNormSqForm.feasibleSet | ‖fstLp z‖ ≤ 1}
      (pairLp (EuclideanSpace.single 0 1) (WithLp.toLp 2 (fun _ ↦ 1))) := by
    rw [isMinOn_iff]; intro z hz
    have hmem : fstLp z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    have hgx : negNormSqForm.g (pairLp (EuclideanSpace.single 0 1) (WithLp.toLp 2 (fun _ ↦ 1))) =
        negNormSqFun (EuclideanSpace.single 0 1) := by simp [negNormSqForm, negNormSqFun_def]
    rw [hgx, hex.eq_of_mem_feasibleSet hz.1]; exact hball hmem
  exact ⟨hex, h2, hsd, hnonconv, hfib, hball, hfball⟩
/-- Coercive nonconvex double-well function `f(x) = (‖x‖² - 1)²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleWellFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (‖x‖ ^ 2 - 1) ^ 2
theorem doubleWellFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    doubleWellFun x = (‖x‖ ^ 2 - 1) ^ 2 := rfl
/-- Concrete `ConvertibleForm` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)` for
`f(x) = (‖x‖² - 1)²`, with `g(x, y) = (y 0 - 1)²`, `gIneq 0 (x, y) = -y 0`, and
`hEq 0 (x, y) = ‖x‖² - y 0`. -/
noncomputable def doubleWellForm :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) 1 1 where
  g z := ((sndLp z) 0 - 1) ^ 2
  gIneq := negNormSqForm.gIneq
  hEq := negNormSqForm.hEq
/-- `doubleWellForm` is an exact, strong differentiable convertible form for `doubleWellFun`,
nonconvex on `EuclideanSpace ℝ (Fin 2)`, attaining global minimum at `EuclideanSpace.single 0 1`. -/
theorem doubleWellForm_properties :
    doubleWellForm.IsExact doubleWellFun ∧ doubleWellForm.IsStrongDifferentiable doubleWellFun ∧
      ¬ ConvexOn ℝ Set.univ doubleWellFun ∧
      IsMinOn doubleWellFun Set.univ (EuclideanSpace.single 0 1) ∧
      IsMinOn doubleWellForm.g doubleWellForm.feasibleSet
        (pairLp (EuclideanSpace.single 0 1) (WithLp.toLp 2 (fun _ ↦ 1))) := by
  have hconv : doubleWellForm.IsConvex := by
    refine ⟨?_, negNormSqForm_isConvex.2.1, negNormSqForm_isConvex.2.2⟩
    let A : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →ᵃ[ℝ] ℝ :=
      sndCoordZeroCLM.toLinearMap.toAffineMap - AffineMap.const ℝ _ 1
    exact ((convexOn_univ_norm_sq (E := ℝ)).comp_affineMap A).congr fun z _ ↦ sq_abs _
  have hex : doubleWellForm.IsExact doubleWellFun :=
    isExact_of_normSq_feasible hconv rfl fun z hz ↦ by simp [doubleWellForm, doubleWellFun_def, hz]
  have hdiff : doubleWellForm.IsStrongDifferentiable doubleWellFun :=
    ⟨hex.represents, ⟨hconv, Nat.one_pos,
      (sndCoordZeroCLM.differentiable.sub (differentiable_const 1)).pow 2,
      negNormSqForm_properties.2.1.isDifferentiable.2.2.2.1,
      negNormSqForm_properties.2.1.isDifferentiable.2.2.2.2⟩,
      (((contDiff_norm_sq ℝ (n := 1)).differentiable_one).sub (differentiable_const 1)).pow 2⟩
  have hnonconv : ¬ ConvexOn ℝ Set.univ doubleWellFun :=
    not_convexOn_of_single_zero (by simp [doubleWellFun_def])
  have hminU : IsMinOn doubleWellFun Set.univ (EuclideanSpace.single 0 1) := fun x _ ↦ by
    simp only [doubleWellFun_def, norm_single_zero_one, one_pow, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg _
  have hmem : pairLp (EuclideanSpace.single 0 1) (WithLp.toLp 2 (fun _ ↦ 1)) ∈
      doubleWellForm.exactSet doubleWellFun := by
    refine ⟨mem_feasibleSet_negNormSqForm_iff.2 ?_, ?_⟩ <;> simp [doubleWellForm, doubleWellFun_def]
  exact ⟨hex, hdiff, hnonconv, hminU,
    (ConvertibleForm.isMinOn_univ_iff_isMinOn_feasibleSet hex.represents hmem).1 hminU⟩
end ConcreteWitnesses

end Papers.arxiv_2201_04264
