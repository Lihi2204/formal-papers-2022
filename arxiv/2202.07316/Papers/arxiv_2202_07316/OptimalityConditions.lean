module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2202_07316.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Strong

/-!
# Optimality Conditions for Convertible Nonconvex Optimization

Formalization of Section 3 (*Optimization Conditions of (CNO)*) of
*Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization*
(`arXiv:2202.07316`):
- Cones $T(\bm{x}^*, \bm{y}^*)$, $T_1(\bm{x}^*, \bm{y}^*)$, descent sets $K_w, K_u, K_c$,
  null-space tangent sets $T_0(\bm{x}^*, \bm{y}^*)$, and the Lagrangian
  $L(\bm{x}, \bm{y}, \bm{\alpha})$;
- Global optimality sufficiency and KKT necessity/sufficiency for `(WCNP)` (Theorem 3.1),
  `(UCNP)` (Corollary 3.1), `(LCNP)` (Corollary 3.2), and stationary points (Corollary 3.3);
- Frank–Wolfe attainment and characterization of `(WCNP1)` (Theorem 3.2);
- Disjoint-descent global and local optimality criteria (Theorem 3.3, Corollaries 3.4–3.5,
  Theorems 3.4–3.5) and LICQ / convex-Lagrangian optimality (Theorem 3.6);
- Nonsmooth and discontinuous illustrative examples (Examples 3.1 and 3.2).

## Main declarations

* Cones & Lagrangian: `tangentDirCone`, `shiftedTangentCone`, `weakDescentSet`,
  `uniformDescentSet`, `linearDescentSet`, `nullTangentCone`, `cnLagrangian`, `IsGlobalOptCNO`,
  `IsGlobalOptCNP`.
* Theorem 3.1 & Corollaries 3.1–3.3: `theorem3_1_part1`, `theorem3_1_part2`, `theorem3_1_part3`,
  `corollary3_1_part1`, `corollary3_1_part2`, `corollary3_1_part3`, `corollary3_2_part1`,
  `corollary3_2_part2`, `corollary3_2_part3`, `corollary3_3`.
* Theorem 3.2 (`(WCNP1)`): `theorem3_2_attainment`, `theorem3_2_nonneg`, `theorem3_2_neg`.
* Disjoint-descent & LICQ conditions: `theorem3_3`, `corollary3_4`, `corollary3_5`,
  `theorem3_4_cnp`, `theorem3_4_cno`, `theorem3_5_cnp`, `theorem3_5_cno`, `theorem3_6_part1`,
  `theorem3_6_part2`, `theorem3_6_global_of_convex_lagrangian`, `theorem3_6_global_of_nonneg`.
* Examples 3.1 & 3.2: `example3_1_globalOpt`, `example3_1_wcnp_kkt_and_no_licq`,
  `example3_2_globalOpt`.

## Source correspondence
- `main.tex`, Section 3 (Theorems 3.1–3.6, Corollaries 3.1–3.5,
  Examples 3.1–3.2).

## Formalization Notes
- Theorems 3.4 & 3.5: disjointness of a neighborhood of `(x*, y*)` from `K_w` (resp. `K_c`) gives
  local optimality for `(CNP)`; `(CNO)` local optimality holds under a continuous selection of
  `ySlice` near `x*` passing through `y*` (`theorem3_4_cno`, `theorem3_5_cno`).
- Theorem 3.6: LICQ of active constraint gradients is required for `(i)` and `(ii)` at every
  local minimizer of `(CNP)`.
- Example 3.2 (`(EX9)`): the displayed auxiliary objective uses `y_1^2 + y_2^2` whereas the text
  and Example 2.7 use `y_1^2 + y_3^2`; we formalize `y_1^2 + y_3^2`.
-/

public section
namespace Papers.arxiv_2202_07316
open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology
local notation "EProd(" ι ", " κ ")" => EuclideanSpace ℝ (ι ⊕ κ)
local notation "CNProg(" ι ", " κ ", " ιCon ")" =>
  NonlinearProgram (EuclideanSpace ℝ (ι ⊕ κ)) ιCon Empty
local notation "HMat(" ι ", " κ ")" =>
  EuclideanSpace ℝ (ι ⊕ κ) → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ
/-! ### 1. Cones, Descent Sets, Lagrangian, and Optimality Predicates -/
section ConesAndLagrangian
variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

/-- Linearized feasible direction cone `T(x*, y*) = {d | ∀ i, ⟪∇ g_i(x*, y*), d⟫ ≤ 0}`. -/
@[expose] noncomputable def tangentDirCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Set EProd(ι, κ) := {d | ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ ≤ 0}
theorem tangentDirCone_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    tangentDirCone P zStar = {d | ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ ≤ 0} := rfl
@[simp] theorem mem_tangentDirCone_iff {P : CNProg(ι, κ, ιCon)} {zStar d : EProd(ι, κ)} :
    d ∈ tangentDirCone P zStar ↔ ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ ≤ 0 := Iff.rfl
theorem zero_mem_tangentDirCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    (0 : EProd(ι, κ)) ∈ tangentDirCone P zStar := by simp [tangentDirCone_def]
theorem smul_mem_tangentDirCone {P : CNProg(ι, κ, ιCon)} {zStar d : EProd(ι, κ)} {t : ℝ}
    (ht : 0 ≤ t) (hd : d ∈ tangentDirCone P zStar) : t • d ∈ tangentDirCone P zStar := by
  rw [mem_tangentDirCone_iff] at hd ⊢; intro i; rw [inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hd i)
theorem convex_tangentDirCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Convex ℝ (tangentDirCone P zStar) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb _; rw [mem_tangentDirCone_iff] at hd₁ hd₂ ⊢
  intro i; rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (hd₁ i), mul_nonpos_of_nonneg_of_nonpos hb (hd₂ i)]

/-- Shifted tangent cone `T₁(x*, y*) = {z | z - z* ∈ T(x*, y*)}`. -/
@[expose] noncomputable def shiftedTangentCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Set EProd(ι, κ) := {z | z - zStar ∈ tangentDirCone P zStar}
theorem shiftedTangentCone_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    shiftedTangentCone P zStar = {z | z - zStar ∈ tangentDirCone P zStar} := rfl
@[simp] theorem mem_shiftedTangentCone_iff {P : CNProg(ι, κ, ιCon)} {zStar z : EProd(ι, κ)} :
    z ∈ shiftedTangentCone P zStar ↔ z - zStar ∈ tangentDirCone P zStar := Iff.rfl
theorem self_mem_shiftedTangentCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    zStar ∈ shiftedTangentCone P zStar := by simp [shiftedTangentCone_def]
theorem convex_shiftedTangentCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Convex ℝ (shiftedTangentCone P zStar) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab; rw [mem_shiftedTangentCone_iff] at hz₁ hz₂ ⊢
  have hsub : a • z₁ + b • z₂ - zStar = a • (z₁ - zStar) + b • (z₂ - zStar) := by
    calc a • z₁ + b • z₂ - zStar = a • z₁ + b • z₂ - (a + b) • zStar := by rw [hab, one_smul]
      _ = a • (z₁ - zStar) + b • (z₂ - zStar) := by module
  rw [hsub]; exact convex_tangentDirCone P zStar hz₁ hz₂ ha hb hab

/-- Inclusion `X(g) ⊆ T₁(x*, y*)` for any feasible point `(x*, y*) ∈ X(g)` of a CN form. -/
theorem cnFeasibleSet_subset_shiftedTangentCone {P : CNProg(ι, κ, ιCon)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f) {zStar : EProd(ι, κ)}
    (hzStar : zStar ∈ cnFeasibleSet P univ univ)
    (hdiff : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) zStar) :
    cnFeasibleSet P univ univ ⊆ shiftedTangentCone P zStar := by
  rw [isCNFormOn_def] at hcn; obtain ⟨_, _, _, _, hconvEq, _⟩ := hcn
  rw [jointSet_univ_univ] at hconvEq; rw [mem_cnFeasibleSet_iff] at hzStar
  intro z hz; rw [mem_cnFeasibleSet_iff] at hz
  rw [mem_shiftedTangentCone_iff, mem_tangentDirCone_iff]; intro i
  have hle := (strongConvexOn_zero.mpr (hconvEq i)).add_add_le_of_hasFDerivWithinAt
    (mem_univ zStar) (mem_univ z) (hdiff i).hasFDerivAt.hasFDerivWithinAt
  rw [hzStar.2.2 i, hz.2.2 i, ← inner_gradient_left] at hle; linarith

/-- Weak quadratic descent set `K_w(x*, y*)`. -/
@[expose] noncomputable def weakDescentSet (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ))
    (zStar : EProd(ι, κ)) : Set EProd(ι, κ) :=
  {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ +
    (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (z - zStar).ofLp)) < 0}
theorem weakDescentSet_def (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ)) (zStar : EProd(ι, κ)) :
    weakDescentSet P B zStar = {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ +
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (z - zStar).ofLp)) < 0} := rfl
@[simp] theorem mem_weakDescentSet_iff {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)}
    {zStar z : EProd(ι, κ)} : z ∈ weakDescentSet P B zStar ↔ ⟪∇ P.obj zStar, z - zStar⟫_ℝ +
      (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (z - zStar).ofLp)) < 0 := Iff.rfl

/-- Uniform quadratic descent set `K_u(x*, y*)`. -/
@[expose] noncomputable def uniformDescentSet (P : CNProg(ι, κ, ιCon)) (ρ : ℝ)
    (zStar : EProd(ι, κ)) : Set EProd(ι, κ) :=
  {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ + (ρ / 2 : ℝ) * ‖z - zStar‖ ^ 2 < 0}
theorem uniformDescentSet_def (P : CNProg(ι, κ, ιCon)) (ρ : ℝ) (zStar : EProd(ι, κ)) :
    uniformDescentSet P ρ zStar =
      {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ + (ρ / 2 : ℝ) * ‖z - zStar‖ ^ 2 < 0} := rfl
@[simp] theorem mem_uniformDescentSet_iff {P : CNProg(ι, κ, ιCon)} {ρ : ℝ}
    {zStar z : EProd(ι, κ)} : z ∈ uniformDescentSet P ρ zStar ↔
      ⟪∇ P.obj zStar, z - zStar⟫_ℝ + (ρ / 2 : ℝ) * ‖z - zStar‖ ^ 2 < 0 := Iff.rfl

/-- Linear descent set `K_c(x*, y*)`. -/
@[expose] noncomputable def linearDescentSet (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Set EProd(ι, κ) := {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ < 0}
theorem linearDescentSet_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    linearDescentSet P zStar = {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ < 0} := rfl
@[simp] theorem mem_linearDescentSet_iff {P : CNProg(ι, κ, ιCon)} {zStar z : EProd(ι, κ)} :
    z ∈ linearDescentSet P zStar ↔ ⟪∇ P.obj zStar, z - zStar⟫_ℝ < 0 := Iff.rfl
theorem weakDescentSet_subset_linearDescentSet {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)}
    {zStar : EProd(ι, κ)} (hB : (B zStar).PosSemidef) :
    weakDescentSet P B zStar ⊆ linearDescentSet P zStar := by
  intro z hz; rw [mem_weakDescentSet_iff] at hz; rw [mem_linearDescentSet_iff]
  have hq : 0 ≤ (z - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (z - zStar).ofLp) := by
    simpa using hB.dotProduct_mulVec_nonneg (z - zStar).ofLp
  linarith
theorem uniformDescentSet_subset_linearDescentSet {P : CNProg(ι, κ, ιCon)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zStar : EProd(ι, κ)) : uniformDescentSet P ρ zStar ⊆ linearDescentSet P zStar := by
  intro z hz; rw [mem_uniformDescentSet_iff] at hz; rw [mem_linearDescentSet_iff]
  have hq : 0 ≤ (ρ / 2 : ℝ) * ‖z - zStar‖ ^ 2 := by positivity
  linarith

/-- Null-space tangent set `T₀(x*, y*) = {d | ∀ i, ⟪∇ g_i(x*, y*), d⟫ = 0}`. -/
@[expose] noncomputable def nullTangentCone (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    Set EProd(ι, κ) := {d | ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ = 0}
theorem nullTangentCone_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    nullTangentCone P zStar = {d | ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ = 0} := rfl
@[simp] theorem mem_nullTangentCone_iff {P : CNProg(ι, κ, ιCon)} {zStar d : EProd(ι, κ)} :
    d ∈ nullTangentCone P zStar ↔ ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d⟫_ℝ = 0 := Iff.rfl
omit [Fintype ι] [Fintype κ] in
/-- Lagrange function `L(x, y, α) = g(x, y) + ∑ i, α_i g_i(x, y)` of `(CNP)`. -/
@[expose] def cnLagrangian [Fintype ιCon] (P : CNProg(ι, κ, ιCon)) (z : EProd(ι, κ))
    (α : ιCon → ℝ) : ℝ := P.obj z + ∑ i : ιCon, α i * P.eqCon i z
omit [Fintype ι] [Fintype κ] in
theorem cnLagrangian_def [Fintype ιCon] (P : CNProg(ι, κ, ιCon)) :
    cnLagrangian P = fun z α ↦ P.obj z + ∑ i : ιCon, α i * P.eqCon i z := rfl
omit [Fintype ι] [Fintype κ] in
@[simp] theorem cnLagrangian_apply [Fintype ιCon] (P : CNProg(ι, κ, ιCon)) (z : EProd(ι, κ))
    (α : ιCon → ℝ) : cnLagrangian P z α = P.obj z + ∑ i : ιCon, α i * P.eqCon i z := rfl
omit [Fintype ι] [Fintype κ] in
theorem cnLagrangian_eq_lagrangian [Fintype ιCon] (P : CNProg(ι, κ, ιCon)) (z : EProd(ι, κ))
    (α : ιCon → ℝ) : cnLagrangian P z α = P.lagrangian z (fun i ↦ -α i) isEmptyElim := by
  simp [cnLagrangian_apply, NonlinearProgram.lagrangian_apply, sub_eq_add_neg]
end ConesAndLagrangian
section OptimalityPredicates
variable {ι κ ιCon : Type*}
/-- Global optimality predicate for the unconstrained problem `(CNO)`. -/
@[expose] def IsGlobalOptCNO (f : EuclideanSpace ℝ ι → ℝ) (xStar : EuclideanSpace ℝ ι) : Prop :=
  IsMinOn f univ xStar
theorem isGlobalOptCNO_def (f : EuclideanSpace ℝ ι → ℝ) (xStar : EuclideanSpace ℝ ι) :
    IsGlobalOptCNO f xStar = IsMinOn f univ xStar := rfl
@[simp] theorem isGlobalOptCNO_iff {f : EuclideanSpace ℝ ι → ℝ} {xStar : EuclideanSpace ℝ ι} :
    IsGlobalOptCNO f xStar ↔ ∀ x : EuclideanSpace ℝ ι, f xStar ≤ f x :=
  ⟨fun h x ↦ h (mem_univ x), fun h x _ ↦ h x⟩
/-- Global optimality predicate for the constrained problem `(CNP)`. -/
@[expose] def IsGlobalOptCNP (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) : Prop :=
  zStar ∈ cnFeasibleSet P univ univ ∧ IsMinOn P.obj (cnFeasibleSet P univ univ) zStar
theorem isGlobalOptCNP_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    IsGlobalOptCNP P zStar =
      (zStar ∈ cnFeasibleSet P univ univ ∧ IsMinOn P.obj (cnFeasibleSet P univ univ) zStar) := rfl
@[simp] theorem isGlobalOptCNP_iff {P : CNProg(ι, κ, ιCon)} {zStar : EProd(ι, κ)} :
    IsGlobalOptCNP P zStar ↔ zStar ∈ cnFeasibleSet P univ univ ∧
      ∀ z ∈ cnFeasibleSet P univ univ, P.obj zStar ≤ P.obj z := Iff.rfl
/-- Any CN point `(x*, y*) ∈ X(f)` that is globally optimal for `(CNP)` projects to a global
minimizer `x*` of `(CNO)`. -/
theorem isGlobalOptCNO_of_isGlobalOptCNP {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f) {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hopt : IsGlobalOptCNP P (pairEmb xStar yStar)) : IsGlobalOptCNO f xStar := by
  rw [isGlobalOptCNO_iff]; intro x; rw [isCNFormOn_def] at hcn; obtain ⟨_, _, _, _, _, hex⟩ := hcn
  obtain ⟨y, hy_feas, hfy, _⟩ := hex x (mem_univ x)
  rw [mem_cnPointSet_iff, fstProj_pairEmb] at hzStar; rw [isGlobalOptCNP_iff] at hopt
  calc f xStar = P.obj (pairEmb xStar yStar) := hzStar.2
    _ ≤ P.obj (pairEmb x y) := hopt.2 (pairEmb x y) hy_feas
    _ = f x := hfy.symm

section ObjDefs
variable [Fintype ι] [Fintype κ]

/-- Objective function of `(WCNP)(x*, y*)`. -/
@[expose] noncomputable def wcnpObj (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ))
    (zStar d : EProd(ι, κ)) : ℝ :=
  ⟪∇ P.obj zStar, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp))
theorem wcnpObj_def (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ)) (zStar : EProd(ι, κ)) :
    wcnpObj P B zStar =
      fun d ↦ ⟪∇ P.obj zStar, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp)) := rfl
@[simp] theorem wcnpObj_apply (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ)) (zStar d : EProd(ι, κ)) :
    wcnpObj P B zStar d =
      ⟪∇ P.obj zStar, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp)) := rfl

/-- Objective function of `(UCNP)(x*, y*)`. -/
@[expose] noncomputable def ucnpObj (P : CNProg(ι, κ, ιCon)) (ρ : ℝ) (zStar d : EProd(ι, κ)) : ℝ :=
  ⟪∇ P.obj zStar, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2
theorem ucnpObj_def (P : CNProg(ι, κ, ιCon)) (ρ : ℝ) (zStar : EProd(ι, κ)) :
    ucnpObj P ρ zStar = fun d ↦ ⟪∇ P.obj zStar, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 := rfl
@[simp] theorem ucnpObj_apply (P : CNProg(ι, κ, ιCon)) (ρ : ℝ) (zStar d : EProd(ι, κ)) :
    ucnpObj P ρ zStar d = ⟪∇ P.obj zStar, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 := rfl

/-- Objective function of `(LCNP)(x*, y*)`. -/
@[expose] noncomputable def lcnpObj (P : CNProg(ι, κ, ιCon)) (zStar d : EProd(ι, κ)) : ℝ :=
  ⟪∇ P.obj zStar, d⟫_ℝ
theorem lcnpObj_def (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    lcnpObj P zStar = fun d ↦ ⟪∇ P.obj zStar, d⟫_ℝ := rfl
@[simp] theorem lcnpObj_apply (P : CNProg(ι, κ, ιCon)) (zStar d : EProd(ι, κ)) :
    lcnpObj P zStar d = ⟪∇ P.obj zStar, d⟫_ℝ := rfl

/-- Objective function `G₁(x, y)` of `(WCNP1)(x*, y*)`. -/
@[expose] noncomputable def wcnp1Obj (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ))
    (zStar z : EProd(ι, κ)) : ℝ := wcnpObj P B zStar (z - zStar)
theorem wcnp1Obj_def (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ)) (zStar : EProd(ι, κ)) :
    wcnp1Obj P B zStar = fun z ↦ wcnpObj P B zStar (z - zStar) := rfl
@[simp] theorem wcnp1Obj_apply (P : CNProg(ι, κ, ιCon)) (B : HMat(ι, κ)) (zStar z : EProd(ι, κ)) :
    wcnp1Obj P B zStar z = wcnpObj P B zStar (z - zStar) := rfl

end ObjDefs
end OptimalityPredicates

/-! ### 2. Theorem 3.1 and Corollaries 3.1, 3.2, and 3.3 -/

section Theorem31AndCorollaries

variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

private lemma quadForm_isSymm_of_posSemidef {γ : Type*} {M : Matrix γ γ ℝ}
    (hM : M.PosSemidef) : M.IsSymm := by simpa using hM.isHermitian

private lemma quadForm_sub_ge {γ : Type*} [Fintype γ] {M : Matrix γ γ ℝ} (hM : M.PosSemidef)
    (u v : EuclideanSpace ℝ γ) :
    u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) - v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≥ 2 * (v.ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp)) := by
  have hsymm := quadForm_isSymm_of_posSemidef hM
  have hid : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) - v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) =
      2 * (v.ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp)) + (u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp) := by
    have hsplit : u.ofLp = v.ofLp + (u - v).ofLp := by ext k; simp
    rw [hsplit, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add]
    have htr : (u - v).ofLp ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    linarith
  have hnn : 0 ≤ (u - v).ofLp ⬝ᵥ (M *ᵥ (u - v).ofLp) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - v).ofLp
  linarith

private lemma inner_toLp_mulVec_eq {γ : Type*} [Fintype γ]
    (M : Matrix γ γ ℝ) (u v : EuclideanSpace ℝ γ) :
    ⟪WithLp.toLp 2 (M *ᵥ u.ofLp), v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp

private lemma hasFDerivAt_quadTerm {γ : Type*} [Fintype γ] {M : Matrix γ γ ℝ}
    (hM : M.PosSemidef) (d : EuclideanSpace ℝ γ) :
    HasFDerivAt (fun u : EuclideanSpace ℝ γ ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ γ) (WithLp.toLp 2 (M *ᵥ d.ofLp))) d := by
  let L : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ γ := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (M *ᵥ u.ofLp)
      map_add' := fun u₁ u₂ ↦ by ext k; simp [mulVec_add]
      map_smul' := fun r u ↦ by ext k; simp [mulVec_smul] }
  have hsymm := quadForm_isSymm_of_posSemidef hM
  have hbilin : ∀ u v : EuclideanSpace ℝ γ, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ := by
    intro u v; change ⟪WithLp.toLp 2 (M *ᵥ u.ofLp), v⟫_ℝ = ⟪u, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ
    rw [inner_toLp_mulVec_eq, real_inner_comm, inner_toLp_mulVec_eq, dotProduct_mulVec,
      ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hfq : ∀ u : EuclideanSpace ℝ γ,
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) = (1 / 2 : ℝ) * ⟪L u, u⟫_ℝ := fun u ↦
    congrArg ((1 / 2 : ℝ) * ·) (inner_toLp_mulVec_eq M u u).symm
  refine ((L.hasFDerivAt.inner ℝ (hasFDerivAt_id d)).const_mul (1 / 2 : ℝ) |>.congr_fderiv ?_
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (hfq u).symm)
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  have hv : ⟪L v, d⟫_ℝ = ⟪L d, v⟫_ℝ := (hbilin v d).trans (real_inner_comm (L d) v)
  rw [hv]; change (1 / 2 : ℝ) * (⟪L d, v⟫_ℝ + ⟪L d, v⟫_ℝ) = ⟪L d, v⟫_ℝ; ring

/-- **Theorem 3.1 (Part 1, sufficiency)**: if `d* ∈ T(x*, y*)` minimizes `(WCNP)(x*, y*)` with
nonnegative optimal value, then `(x*, y*)` is a global minimizer of `(CNP)` and `x*` is a global
minimizer of `(CNO)`. -/
theorem theorem3_1_part1 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ} {B : HMat(ι, κ)}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {dStar : EProd(ι, κ)}
    (hmin : IsMinOn (wcnpObj P B (pairEmb xStar yStar))
      (tangentDirCone P (pairEmb xStar yStar)) dStar)
    (hnonneg : 0 ≤ wcnpObj P B (pairEmb xStar yStar) dStar) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hzFeas : zStar ∈ cnFeasibleSet P univ univ := (mem_cnPointSet_iff.mp hzStar).1
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def] at hwcn
  obtain ⟨hcn, _, _, _, hbound⟩ := hwcn; rw [jointSet_univ_univ] at hbound
  rw [wcnpObj_apply] at hnonneg
  have hsub := cnFeasibleSet_subset_shiftedTangentCone hcn hzFeas hdiffEq
  have hcnp : IsGlobalOptCNP P zStar := by
    rw [isGlobalOptCNP_iff]; refine ⟨hzFeas, fun z hz ↦ ?_⟩
    have h1 := hbound zStar (mem_univ zStar) (z - zStar) (mem_univ _); rw [add_sub_cancel] at h1
    have h2 : wcnpObj P B zStar dStar ≤ wcnpObj P B zStar (z - zStar) :=
      hmin (mem_shiftedTangentCone_iff.mp (hsub hz))
    simp only [wcnpObj_apply] at h2; linarith
  exact ⟨hcnp, isGlobalOptCNO_of_isGlobalOptCNP hcn hzStar hcnp⟩

/-- **Theorem 3.1 (Part 2, Slater KKT necessity)**: if `d* ∈ T(x*, y*)` minimizes `(WCNP)(x*, y*)`
and there exists `d'` with `⟪∇ g_i(x*, y*), d'⟫ < 0` for all `i`, then there exist multipliers
`α_i* ≥ 0` satisfying `(3.21)` and `(3.22)`. -/
theorem theorem3_1_part2 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)}
    {zStar : EProd(ι, κ)} (hB : (B zStar).PosSemidef) {dStar : EProd(ι, κ)}
    (hdStar : dStar ∈ tangentDirCone P zStar)
    (hmin : IsMinOn (wcnpObj P B zStar) (tangentDirCone P zStar) dStar)
    (hSlater : ∃ d' : EProd(ι, κ), ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d'⟫_ℝ < 0) :
    ∃ αStar : ιCon → ℝ, (∀ i : ιCon, 0 ≤ αStar i) ∧
      WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) + ∇ P.obj zStar +
        ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0 ∧
      ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, dStar⟫_ℝ = 0 := by
  let Q : NonlinearProgram EProd(ι, κ) Empty ιCon :=
    { obj := wcnpObj P B zStar, eqCon := Empty.elim
      ineqCon := fun i d ↦ -⟪∇ (P.eqCon i) zStar, d⟫_ℝ }
  have hQfeas : Q.feasibleSet = tangentDirCone P zStar := by
    ext d; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
      mem_tangentDirCone_iff, Q, Left.nonneg_neg_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ e.elim, h⟩⟩
  have hQobj :
      HasGradientAt Q.obj (∇ P.obj zStar + WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp)) dStar := by
    have hlin : HasFDerivAt (fun d : EProd(ι, κ) ↦ ⟪∇ P.obj zStar, d⟫_ℝ)
        (InnerProductSpace.toDual ℝ EProd(ι, κ) (∇ P.obj zStar)) dStar := by
      simpa [InnerProductSpace.toDual_apply_apply] using
        (InnerProductSpace.toDual ℝ EProd(ι, κ) (∇ P.obj zStar)).hasFDerivAt
    have hsum := hlin.add (hasFDerivAt_quadTerm hB dStar)
    rw [← map_add] at hsum; exact hasGradientAt_iff_hasFDerivAt.mpr hsum
  have hQineq : ∀ i : ιCon, HasFDerivAt (Q.ineqCon i)
      (InnerProductSpace.toDual ℝ EProd(ι, κ) (-∇ (P.eqCon i) zStar)) dStar :=
    fun i ↦ ((InnerProductSpace.toDual ℝ EProd(ι, κ)
      (-∇ (P.eqCon i) zStar)).hasFDerivAt (x := dStar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun d ↦ by simp [Q])
  have hmfcq : Q.HasMFCQ dStar := by
    rw [NonlinearProgram.hasMFCQ_iff]; obtain ⟨d', hd'⟩ := hSlater
    refine ⟨linearIndependent_empty_type, ⟨d', fun e ↦ e.elim, fun i _ ↦ ?_⟩⟩
    rw [(hQineq i).fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_left, Left.neg_pos_iff]
    exact hd' i
  obtain ⟨_, αStar, hkkt⟩ := Q.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ
    ((NonlinearProgram.mem_feasibleSet_iff Q).mp (hQfeas ▸ hdStar))
    (by rw [hQfeas]; exact hmin.isLocalMinOn) hQobj.differentiableAt (fun e ↦ e.elim)
    (fun i ↦ (hQineq i).differentiableAt) hmfcq
  rw [NonlinearProgram.isKKTPoint_iff_gradient] at hkkt; obtain ⟨_, hα_nonneg, hcomp, hstat⟩ := hkkt
  refine ⟨αStar, hα_nonneg, ?_, fun i ↦ by simpa [Q] using hcomp i⟩
  have hgrad_ineq : ∀ i : ιCon, ∇ (Q.ineqCon i) dStar = -∇ (P.eqCon i) zStar := fun i ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hQineq i)).gradient
  rw [hQobj.gradient] at hstat
  simp only [hgrad_ineq, Fintype.sum_empty, sub_zero, smul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add] at hstat
  calc WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) + ∇ P.obj zStar +
        ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar
      = ∇ P.obj zStar + WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) +
        ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar := by abel
    _ = 0 := hstat

/-- **Theorem 3.1 (Part 3, KKT sufficiency)**: if `d* ∈ T(x*, y*)` and `α* ≥ 0` satisfy `(3.21)`
and `(3.22)`, then `d*` is a global optimal solution to `(WCNP)(x*, y*)`. -/
theorem theorem3_1_part3 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)}
    {zStar : EProd(ι, κ)} (hB : (B zStar).PosSemidef) {dStar : EProd(ι, κ)} {αStar : ιCon → ℝ}
    (hα_nonneg : ∀ i : ιCon, 0 ≤ αStar i)
    (hstat : WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) + ∇ P.obj zStar +
      ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0)
    (hcomp : ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, dStar⟫_ℝ = 0) :
    IsMinOn (wcnpObj P B zStar) (tangentDirCone P zStar) dStar := by
  intro d hd; rw [mem_tangentDirCone_iff] at hd; simp only [wcnpObj_apply]
  have hgrad_eq : ∇ P.obj zStar = -(WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) +
      ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar) := by
    apply eq_neg_of_add_eq_zero_left
    calc ∇ P.obj zStar + (WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) +
          ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar)
        = WithLp.toLp 2 (B zStar *ᵥ dStar.ofLp) + ∇ P.obj zStar +
          ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar := by abel
      _ = 0 := hstat
  have hsymm := quadForm_isSymm_of_posSemidef hB
  have htr : (d - dStar).ofLp ⬝ᵥ (B zStar *ᵥ dStar.ofLp) =
      dStar.ofLp ⬝ᵥ (B zStar *ᵥ (d - dStar).ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hlin : ⟪∇ P.obj zStar, d - dStar⟫_ℝ = -(dStar.ofLp ⬝ᵥ (B zStar *ᵥ (d - dStar).ofLp)) -
      ∑ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, d⟫_ℝ := by
    rw [hgrad_eq, inner_neg_left, inner_add_left, inner_toLp_mulVec_eq, sum_inner, htr]
    have hsum_eq : ∑ i : ιCon, ⟪αStar i • ∇ (P.eqCon i) zStar, d - dStar⟫_ℝ =
        ∑ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, d⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, mul_sub, hcomp i, sub_zero]
    rw [hsum_eq]; ring
  have hquad := quadForm_sub_ge hB d dStar
  have hsum_nonpos : ∑ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, d⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hα_nonneg i) (hd i)
  have hdiff : ⟪∇ P.obj zStar, d⟫_ℝ =
      ⟪∇ P.obj zStar, dStar⟫_ℝ + ⟪∇ P.obj zStar, d - dStar⟫_ℝ := by
    rw [inner_sub_right]; ring
  calc ⟪∇ P.obj zStar, dStar⟫_ℝ + (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (B zStar *ᵥ dStar.ofLp))
      ≤ ⟪∇ P.obj zStar, dStar⟫_ℝ + (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (B zStar *ᵥ dStar.ofLp)) +
          (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp) - dStar.ofLp ⬝ᵥ (B zStar *ᵥ dStar.ofLp) -
            2 * (dStar.ofLp ⬝ᵥ (B zStar *ᵥ (d - dStar).ofLp))) -
          ∑ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, d⟫_ℝ := by linarith [hquad, hsum_nonpos]
    _ = ⟪∇ P.obj zStar, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp)) := by
          rw [hdiff, hlin]; ring

private lemma posSemidef_diagonal_const {γ : Type*} [DecidableEq γ] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Matrix.diagonal (fun _ : γ ↦ ρ)).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.diagonal_apply, eq_comm], fun x ↦ ?_⟩
  rw [Finsupp.sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hrow : (x.sum fun j xj ↦ star (x i) * Matrix.diagonal (fun _ : γ ↦ ρ) i j * xj) =
      x i * ρ * x i := by
    rw [Finsupp.sum_eq_single i]; · simp [star_trivial]
    · intro j _ hj; exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (ite_eq_right_iff.mpr
        fun h ↦ absurd (Eq.symm h) hj)) _
    · simp
  rw [hrow]; nlinarith [sq_nonneg (x i)]
private lemma diag_quad_eq_norm_sq {γ : Type*} [Fintype γ] [DecidableEq γ] (ρ : ℝ)
    (d : EuclideanSpace ℝ γ) :
    d.ofLp ⬝ᵥ (Matrix.diagonal (fun _ : γ ↦ ρ) *ᵥ d.ofLp) = ρ * ‖d‖ ^ 2 := by
  rw [dotProduct, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  change d k * (ρ * d k) = ρ * d k ^ 2; ring
private lemma toLp_diag_mulVec {γ : Type*} [Fintype γ] [DecidableEq γ] (ρ : ℝ)
    (d : EuclideanSpace ℝ γ) :
    WithLp.toLp 2 (Matrix.diagonal (fun _ : γ ↦ ρ) *ᵥ d.ofLp) = ρ • d := by
  ext k; simp [Matrix.mulVec_diagonal]
private lemma wcnpObj_diag_eq_ucnpObj [DecidableEq (ι ⊕ κ)] (P : CNProg(ι, κ, ιCon)) (ρ : ℝ)
    (zStar : EProd(ι, κ)) :
    wcnpObj P (fun _ ↦ Matrix.diagonal (fun _ ↦ ρ)) zStar = ucnpObj P ρ zStar := by
  ext d; simp only [wcnpObj_apply, ucnpObj_apply, diag_quad_eq_norm_sq]; ring
private lemma isWeakUniformCNFormWithOn_of_uniform [DecidableEq (ι ⊕ κ)] {P : CNProg(ι, κ, ιCon)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    (hdiff : ∀ z : EProd(ι, κ), DifferentiableAt ℝ P.obj z) {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : EProd(ι, κ),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z) :
    IsWeakUniformCNFormWithOn P univ univ f (fun _ ↦ Matrix.diagonal (fun _ ↦ ρ)) := by
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def, jointSet_univ_univ]
  refine ⟨hcn, convex_univ, fun z _ ↦ hdiff z, fun _ _ ↦ posSemidef_diagonal_const hρ.le,
    fun z _ d _ ↦ ?_⟩
  rw [diag_quad_eq_norm_sq]; linarith [huc z d]

/-- **Corollary 3.1 (Part 1, `(UCNP)` sufficiency)**. -/
theorem corollary3_1_part1 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f)
    (hdiffObj : ∀ z : EProd(ι, κ), DifferentiableAt ℝ P.obj z) {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : EProd(ι, κ),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {dStar : EProd(ι, κ)}
    (hmin : IsMinOn (ucnpObj P ρ (pairEmb xStar yStar))
      (tangentDirCone P (pairEmb xStar yStar)) dStar)
    (hnonneg : 0 ≤ ucnpObj P ρ (pairEmb xStar yStar) dStar) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  classical
  rw [← wcnpObj_diag_eq_ucnpObj] at hmin hnonneg
  exact theorem3_1_part1 (isWeakUniformCNFormWithOn_of_uniform hcn hdiffObj hρ huc)
    hzStar hdiffEq hmin hnonneg

/-- **Corollary 3.1 (Part 2, `(UCNP)` Slater KKT necessity)**. -/
theorem corollary3_1_part2 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {zStar dStar : EProd(ι, κ)}
    {ρ : ℝ} (hρ : 0 < ρ) (hdStar : dStar ∈ tangentDirCone P zStar)
    (hmin : IsMinOn (ucnpObj P ρ zStar) (tangentDirCone P zStar) dStar)
    (hSlater : ∃ d' : EProd(ι, κ), ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d'⟫_ℝ < 0) :
    ∃ αStar : ιCon → ℝ, (∀ i : ιCon, 0 ≤ αStar i) ∧
      ρ • dStar + ∇ P.obj zStar + ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0 ∧
      ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, dStar⟫_ℝ = 0 := by
  classical
  rw [← wcnpObj_diag_eq_ucnpObj] at hmin
  obtain ⟨αStar, hnn, hstat, hcomp⟩ := theorem3_1_part2
    (B := fun _ ↦ Matrix.diagonal (fun _ ↦ ρ)) (posSemidef_diagonal_const hρ.le)
    hdStar hmin hSlater
  exact ⟨αStar, hnn, by simpa [toLp_diag_mulVec] using hstat, hcomp⟩

/-- **Corollary 3.1 (Part 3, `(UCNP)` KKT sufficiency)**. -/
theorem corollary3_1_part3 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {zStar dStar : EProd(ι, κ)}
    {ρ : ℝ} (hρ : 0 < ρ) {αStar : ιCon → ℝ} (hα_nonneg : ∀ i : ιCon, 0 ≤ αStar i)
    (hstat : ρ • dStar + ∇ P.obj zStar + ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0)
    (hcomp : ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, dStar⟫_ℝ = 0) :
    IsMinOn (ucnpObj P ρ zStar) (tangentDirCone P zStar) dStar := by
  classical
  have hmin := theorem3_1_part3 (B := fun _ ↦ Matrix.diagonal (fun _ ↦ ρ))
    (posSemidef_diagonal_const hρ.le) hα_nonneg (by simpa [toLp_diag_mulVec] using hstat) hcomp
  rwa [wcnpObj_diag_eq_ucnpObj] at hmin

/-- **Corollary 3.2 (Part 1, `(LCNP)` sufficiency)**. -/
theorem corollary3_2_part1 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {dStar : EProd(ι, κ)}
    (hmin : IsMinOn (lcnpObj P (pairEmb xStar yStar))
      (tangentDirCone P (pairEmb xStar yStar)) dStar)
    (hnonneg : 0 ≤ lcnpObj P (pairEmb xStar yStar) dStar) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hzFeas : zStar ∈ cnFeasibleSet P univ univ := (mem_cnPointSet_iff.mp hzStar).1
  have hsub := cnFeasibleSet_subset_shiftedTangentCone hcn hzFeas hdiffEq
  have hcn' := hcn; rw [isCNFormOn_def] at hcn'; obtain ⟨_, _, _, hconvObj, _, _⟩ := hcn'
  rw [jointSet_univ_univ] at hconvObj; rw [lcnpObj_apply] at hnonneg
  have hcnp : IsGlobalOptCNP P zStar := by
    rw [isGlobalOptCNP_iff]; refine ⟨hzFeas, fun z hz ↦ ?_⟩
    have h1 := (strongConvexOn_zero.mpr hconvObj).add_add_le_of_hasFDerivWithinAt
      (mem_univ zStar) (mem_univ z) hdiffObj.hasFDerivAt.hasFDerivWithinAt
    rw [← inner_gradient_left] at h1
    have h2 : lcnpObj P zStar dStar ≤ lcnpObj P zStar (z - zStar) :=
      hmin (mem_shiftedTangentCone_iff.mp (hsub hz))
    simp only [lcnpObj_apply] at h2; linarith
  exact ⟨hcnp, isGlobalOptCNO_of_isGlobalOptCNP hcn hzStar hcnp⟩

private lemma wcnpObj_zero_eq_lcnpObj (P : CNProg(ι, κ, ιCon)) (zStar : EProd(ι, κ)) :
    wcnpObj P (fun _ ↦ 0) zStar = lcnpObj P zStar := by ext d; simp [wcnpObj_apply, lcnpObj_apply]

/-- **Corollary 3.2 (Part 2, `(LCNP)` Slater KKT necessity)**. -/
theorem corollary3_2_part2 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {zStar dStar : EProd(ι, κ)}
    (hdStar : dStar ∈ tangentDirCone P zStar)
    (hmin : IsMinOn (lcnpObj P zStar) (tangentDirCone P zStar) dStar)
    (hSlater : ∃ d' : EProd(ι, κ), ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, d'⟫_ℝ < 0) :
    ∃ αStar : ιCon → ℝ, (∀ i : ιCon, 0 ≤ αStar i) ∧
      ∇ P.obj zStar + ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0 ∧
      ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) zStar, dStar⟫_ℝ = 0 := by
  rw [← wcnpObj_zero_eq_lcnpObj] at hmin
  obtain ⟨αStar, hnn, hstat, hcomp⟩ := theorem3_1_part2 Matrix.PosSemidef.zero hdStar hmin hSlater
  exact ⟨αStar, hnn, by simpa using hstat, hcomp⟩

/-- **Corollary 3.2 (Part 3, `(LCNP)` KKT sufficiency)**. -/
theorem corollary3_2_part3 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f) {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {dStar : EProd(ι, κ)} {αStar : ιCon → ℝ} (hα_nonneg : ∀ i : ιCon, 0 ≤ αStar i)
    (hstat : ∇ P.obj (pairEmb xStar yStar) +
      ∑ i : ιCon, αStar i • ∇ (P.eqCon i) (pairEmb xStar yStar) = 0)
    (hcomp : ∀ i : ιCon, αStar i * ⟪∇ (P.eqCon i) (pairEmb xStar yStar), dStar⟫_ℝ = 0) :
    IsMinOn (lcnpObj P (pairEmb xStar yStar)) (tangentDirCone P (pairEmb xStar yStar)) dStar ∧
      IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hminW := theorem3_1_part3 (B := fun _ ↦ 0) Matrix.PosSemidef.zero hα_nonneg
    (by simpa using hstat) hcomp
  rw [wcnpObj_zero_eq_lcnpObj] at hminW
  have hnonneg : 0 ≤ lcnpObj P zStar dStar := by
    rw [lcnpObj_apply]
    have h0 := congrArg (fun v ↦ ⟪v, dStar⟫_ℝ) hstat
    simp only [inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
      hcomp, Finset.sum_const_zero, add_zero] at h0
    exact h0.ge
  exact ⟨hminW, corollary3_2_part1 hcn hzStar hdiffObj hdiffEq hminW hnonneg⟩

/-- **Corollary 3.3**: if `(x*, y*) ∈ X(f)` is a stationary point of `g` (`∇ g(x*, y*) = 0`),
then `(x*, y*)` is a global optimal solution to `(CNP)` and `x*` is a global optimal solution
to `(CNO)`. -/
theorem corollary3_3 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    (hgrad : ∇ P.obj (pairEmb xStar yStar) = 0) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar :=
  corollary3_2_part1 hcn hzStar hdiffObj hdiffEq (dStar := 0)
    (fun d _ ↦ by simp [lcnpObj_apply, hgrad]) (by simp [lcnpObj_apply, hgrad])

end Theorem31AndCorollaries

/-! ### 3. Theorem 3.2 (Attainment and Characterization of `(WCNP1)`) -/

section Theorem32

variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

private lemma isMinOn_wcnpObj_of_isMinOn_wcnp1Obj {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)}
    {zStar zBar : EProd(ι, κ)}
    (hmin : IsMinOn (wcnp1Obj P B zStar) (shiftedTangentCone P zStar) zBar) :
    IsMinOn (wcnpObj P B zStar) (tangentDirCone P zStar) (zBar - zStar) := by
  intro d hd; change wcnpObj P B zStar (zBar - zStar) ≤ wcnpObj P B zStar d
  have hle := hmin (mem_shiftedTangentCone_iff.mpr (by rwa [add_sub_cancel_left]))
  change wcnp1Obj P B zStar zBar ≤ wcnp1Obj P B zStar (zStar + d) at hle
  simp only [wcnp1Obj_apply, add_sub_cancel_left] at hle; exact hle

/-- **Theorem 3.2 (Part 1, Frank–Wolfe attainment for `(WCNP1)`)**: if `G₁` is bounded below on
`T₁(x*, y*)`, then `(WCNP1)(x*, y*)` attains its global minimum at some `(x̄, ȳ) ∈ T₁(x*, y*)`. -/
theorem theorem3_2_attainment [Finite ιCon] {P : CNProg(ι, κ, ιCon)} (B : HMat(ι, κ))
    (zStar : EProd(ι, κ)) (hbdd : BddBelow (wcnp1Obj P B zStar '' shiftedTangentCone P zStar)) :
    ∃ zBar ∈ shiftedTangentCone P zStar,
      IsMinOn (wcnp1Obj P B zStar) (shiftedTangentCone P zStar) zBar := by
  let Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := (1 / 2 : ℝ) • B zStar
  let c : ι ⊕ κ → ℝ := (∇ P.obj zStar).ofLp
  let A : Matrix ιCon (ι ⊕ κ) ℝ := Matrix.of fun i k ↦ (∇ (P.eqCon i) zStar) k
  let b : ιCon → ℝ := 0
  have hpoly_iff : ∀ p : ι ⊕ κ → ℝ,
      p ∈ A.halfspacePolyhedron b ↔ zStar + WithLp.toLp 2 p ∈ shiftedTangentCone P zStar := by
    intro p; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, mem_shiftedTangentCone_iff,
      mem_tangentDirCone_iff, add_sub_cancel_left]
    refine forall_congr' fun i ↦ ?_
    have hmul : (A *ᵥ p) i = ⟪∇ (P.eqCon i) zStar, WithLp.toLp 2 p⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [A, Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]; rfl
  have hval_eq : ∀ p : ι ⊕ κ → ℝ,
      p ⬝ᵥ (Q *ᵥ p) + c ⬝ᵥ p = wcnp1Obj P B zStar (zStar + WithLp.toLp 2 p) := by
    intro p; rw [wcnp1Obj_apply, wcnpObj_apply, add_sub_cancel_left]
    have hlin : c ⬝ᵥ p = ⟪∇ P.obj zStar, WithLp.toLp 2 p⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [c, dotProduct, mul_comm]
    have hquad : p ⬝ᵥ (Q *ᵥ p) =
        (1 / 2 : ℝ) * ((WithLp.toLp 2 p).ofLp ⬝ᵥ (B zStar *ᵥ (WithLp.toLp 2 p).ofLp)) := by
      simp [Q, smul_mulVec, dotProduct_smul]
    linarith
  have hbdd_poly : BddBelow ((fun p ↦ p ⬝ᵥ (Q *ᵥ p) + c ⬝ᵥ p) '' A.halfspacePolyhedron b) := by
    obtain ⟨M, hM⟩ := hbdd; refine ⟨M, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; change M ≤ p ⬝ᵥ (Q *ᵥ p) + c ⬝ᵥ p; rw [hval_eq p]
    exact hM ⟨zStar + WithLp.toLp 2 p, (hpoly_iff p).mp hp, rfl⟩
  obtain ⟨pBar, hpBar, hmin_poly⟩ := Optimization.exists_isMinOn_quad_add_linear_of_bddBelow Q c A b
    ⟨0, (hpoly_iff 0).mpr (by simp)⟩ hbdd_poly
  refine ⟨zStar + WithLp.toLp 2 pBar, (hpoly_iff pBar).mp hpBar, fun z hz ↦ ?_⟩
  change wcnp1Obj P B zStar (zStar + WithLp.toLp 2 pBar) ≤ wcnp1Obj P B zStar z
  have hle : pBar ⬝ᵥ (Q *ᵥ pBar) + c ⬝ᵥ pBar ≤
      (z - zStar).ofLp ⬝ᵥ (Q *ᵥ (z - zStar).ofLp) + c ⬝ᵥ (z - zStar).ofLp :=
    hmin_poly ((hpoly_iff (z - zStar).ofLp).mpr (by simpa using hz))
  rw [hval_eq, hval_eq, WithLp.toLp_ofLp, add_sub_cancel] at hle; exact hle

/-- **Theorem 3.2 (Part 2, nonnegative minimum of `(WCNP1)`)**: if `G₁(x̄, ȳ) ≥ 0` at a minimizer
`(x̄, ȳ)` of `(WCNP1)(x*, y*)`, then `(x*, y*)` is a global optimal solution to `(CNP)` and `x*`
is a global optimal solution to `(CNO)`. -/
theorem theorem3_2_nonneg {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ} {B : HMat(ι, κ)}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {zBar : EProd(ι, κ)}
    (hmin : IsMinOn (wcnp1Obj P B (pairEmb xStar yStar))
      (shiftedTangentCone P (pairEmb xStar yStar)) zBar)
    (hnonneg : 0 ≤ wcnp1Obj P B (pairEmb xStar yStar) zBar) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar :=
  theorem3_1_part1 hwcn hzStar hdiffEq (isMinOn_wcnpObj_of_isMinOn_wcnp1Obj hmin) hnonneg

/-- **Theorem 3.2 (Part 3, negative minimum of `(WCNP1)` and Slater KKT characterization)**:
if `G₁(x̄, ȳ) < 0` at a minimizer `(x̄, ȳ) ∈ T₁(x*, y*)`, then
`G₁(x̄, ȳ) = -(1 / 2) d̄ᵀ B(x*, y*) d̄` for `d̄ = (x̄, ȳ) - (x*, y*)`, and under Slater's
condition there exist `α_i* ≥ 0` such that
`B(x*, y*) d̄ + ∇ g(x*, y*) + ∑ α_i* ∇ g_i(x*, y*) = 0`. -/
theorem theorem3_2_neg {P : CNProg(ι, κ, ιCon)} {B : HMat(ι, κ)} {zStar : EProd(ι, κ)}
    (hB : (B zStar).PosSemidef) {zBar : EProd(ι, κ)} (hzBar : zBar ∈ shiftedTangentCone P zStar)
    (hmin : IsMinOn (wcnp1Obj P B zStar) (shiftedTangentCone P zStar) zBar)
    (hneg : wcnp1Obj P B zStar zBar < 0) :
    wcnp1Obj P B zStar zBar =
        -(1 / 2 : ℝ) * ((zBar - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (zBar - zStar).ofLp)) ∧
      (∀ [Fintype ιCon],
        (∃ z' : EProd(ι, κ), ∀ i : ιCon, ⟪∇ (P.eqCon i) zStar, z' - zStar⟫_ℝ < 0) →
        ∃ αStar : ιCon → ℝ, (∀ i : ιCon, 0 ≤ αStar i) ∧
          WithLp.toLp 2 (B zStar *ᵥ (zBar - zStar).ofLp) + ∇ P.obj zStar +
            ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0) := by
  let dBar := zBar - zStar
  have hdBar : dBar ∈ tangentDirCone P zStar := mem_shiftedTangentCone_iff.mp hzBar
  have hmin_dir : IsMinOn (wcnpObj P B zStar) (tangentDirCone P zStar) dBar :=
    isMinOn_wcnpObj_of_isMinOn_wcnp1Obj hmin
  set a : ℝ := ⟪∇ P.obj zStar, dBar⟫_ℝ
  set q : ℝ := dBar.ofLp ⬝ᵥ (B zStar *ᵥ dBar.ofLp)
  have hq_nonneg : 0 ≤ q := by simpa [q] using hB.dotProduct_mulVec_nonneg dBar.ofLp
  have hval : a + (1 / 2 : ℝ) * q < 0 := by
    simpa [wcnp1Obj_apply, wcnpObj_apply, dBar, a, q] using hneg
  have hq_pos : 0 < q := by
    refine lt_of_le_of_ne hq_nonneg fun hq0 ↦ ?_
    have hle2 := hmin_dir (smul_mem_tangentDirCone (by norm_num : (0 : ℝ) ≤ 2) hdBar)
    change wcnpObj P B zStar dBar ≤ wcnpObj P B zStar (2 • dBar) at hle2
    simp only [wcnpObj_apply, inner_smul_right, WithLp.ofLp_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle2
    change a + (1 / 2 : ℝ) * q ≤ 2 * a + (1 / 2 : ℝ) * (2 * (2 * q)) at hle2; linarith
  let tStar : ℝ := -a / q
  have htStar_pos : 0 < tStar := div_pos (neg_pos.mpr (by linarith)) hq_pos
  have hlet := hmin_dir (smul_mem_tangentDirCone htStar_pos.le hdBar)
  change wcnpObj P B zStar dBar ≤ wcnpObj P B zStar (tStar • dBar) at hlet
  simp only [wcnpObj_apply, inner_smul_right, WithLp.ofLp_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at hlet
  change a + (1 / 2 : ℝ) * q ≤ tStar * a + (1 / 2 : ℝ) * (tStar * (tStar * q)) at hlet
  have haq_zero : a + q = 0 := by
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hid : tStar * a + (1 / 2 : ℝ) * (tStar * (tStar * q)) = -(a ^ 2 / (2 * q)) := by
      dsimp [tStar]; field_simp [hq_ne]; ring
    rw [hid] at hlet
    have hmul := (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 2 * q by positivity)).mpr hlet
    have hsimp : 2 * q * -(a ^ 2 / (2 * q)) = -a ^ 2 := by field_simp [hq_ne]
    rw [hsimp] at hmul; nlinarith [sq_nonneg (a + q)]
  refine ⟨?_, fun {_} ⟨z', hz'⟩ ↦ ?_⟩
  · rw [wcnp1Obj_apply, wcnpObj_apply]; change a + (1 / 2 : ℝ) * q = -(1 / 2 : ℝ) * q; linarith
  · obtain ⟨αStar, hnn, hstat, _⟩ := theorem3_1_part2 hB hdBar hmin_dir ⟨z' - zStar, hz'⟩
    exact ⟨αStar, hnn, hstat⟩

end Theorem32

/-! ### 4. Theorem 3.3, Corollaries 3.4 & 3.5, Theorems 3.4 & 3.5, and Theorem 3.6 -/

section DescentAndNecessaryConditions

variable {ι κ ιCon : Type*} [Fintype ι] [Fintype κ]

/-- **Theorem 3.3**: if `X(g) ∩ K_w(x*, y*) = ∅` at `(x*, y*) ∈ X(f)`, then `(x*, y*)` is a
global optimal solution to `(CNP)` and `x*` is a global optimal solution to `(CNO)`. -/
theorem theorem3_3 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ} {B : HMat(ι, κ)}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdisj : Disjoint (cnFeasibleSet P univ univ) (weakDescentSet P B (pairEmb xStar yStar))) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hzFeas : zStar ∈ cnFeasibleSet P univ univ := (mem_cnPointSet_iff.mp hzStar).1
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def] at hwcn
  obtain ⟨hcn, _, _, _, hbound⟩ := hwcn; rw [jointSet_univ_univ] at hbound
  have hcnp : IsGlobalOptCNP P zStar := by
    rw [isGlobalOptCNP_iff]; refine ⟨hzFeas, fun z hz ↦ ?_⟩; by_contra hlt; push Not at hlt
    have h1 := hbound zStar (mem_univ zStar) (z - zStar) (mem_univ _); rw [add_sub_cancel] at h1
    exact Set.disjoint_left.mp hdisj hz (mem_weakDescentSet_iff.mpr (by linarith))
  exact ⟨hcnp, isGlobalOptCNO_of_isGlobalOptCNP hcn hzStar hcnp⟩

/-- **Corollary 3.4**: if `X(g) ∩ K_u(x*, y*) = ∅` at `(x*, y*) ∈ X(f)`, then `(x*, y*)` is a
global optimal solution to `(CNP)` and `x*` is a global optimal solution to `(CNO)`. -/
theorem corollary3_4 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f)
    (hdiffObj : ∀ z : EProd(ι, κ), DifferentiableAt ℝ P.obj z) {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : EProd(ι, κ),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdisj : Disjoint (cnFeasibleSet P univ univ) (uniformDescentSet P ρ (pairEmb xStar yStar))) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  classical
  have hset_eq : weakDescentSet P (fun _ ↦ Matrix.diagonal (fun _ ↦ ρ)) (pairEmb xStar yStar) =
      uniformDescentSet P ρ (pairEmb xStar yStar) := by
    ext z; simp only [mem_weakDescentSet_iff, mem_uniformDescentSet_iff, diag_quad_eq_norm_sq]
    ring_nf
  rw [← hset_eq] at hdisj
  exact theorem3_3 (isWeakUniformCNFormWithOn_of_uniform hcn hdiffObj hρ huc) hzStar hdisj

/-- **Corollary 3.5**: if `X(g) ∩ K_c(x*, y*) = ∅` at `(x*, y*) ∈ X(f)`, then `(x*, y*)` is a
global optimal solution to `(CNP)` and `x*` is a global optimal solution to `(CNO)`. -/
theorem corollary3_5 {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdisj : Disjoint (cnFeasibleSet P univ univ) (linearDescentSet P (pairEmb xStar yStar))) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hzFeas : zStar ∈ cnFeasibleSet P univ univ := (mem_cnPointSet_iff.mp hzStar).1
  have hcn' := hcn; rw [isCNFormOn_def] at hcn'; obtain ⟨_, _, _, hconvObj, _, _⟩ := hcn'
  rw [jointSet_univ_univ] at hconvObj
  have hcnp : IsGlobalOptCNP P zStar := by
    rw [isGlobalOptCNP_iff]; refine ⟨hzFeas, fun z hz ↦ ?_⟩; by_contra hlt; push Not at hlt
    have h1 := (strongConvexOn_zero.mpr hconvObj).add_add_le_of_hasFDerivWithinAt
      (mem_univ zStar) (mem_univ z) hdiffObj.hasFDerivAt.hasFDerivWithinAt
    rw [← inner_gradient_left] at h1
    exact Set.disjoint_left.mp hdisj hz (mem_linearDescentSet_iff.mpr (by linarith))
  exact ⟨hcnp, isGlobalOptCNO_of_isGlobalOptCNP hcn hzStar hcnp⟩

omit [Fintype ι] [Fintype κ] in
private lemma isLocalMin_cno_of_isLocalMinOn_cnp {P : CNProg(ι, κ, ιCon)}
    {f : EuclideanSpace ℝ ι → ℝ} {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hcont : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ pairEmb p.1 p.2)
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hloc : IsLocalMinOn P.obj (cnFeasibleSet P univ univ) (pairEmb xStar yStar))
    {y : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hy_cont : ContinuousAt y xStar) (hy_eq : y xStar = yStar)
    (hy_sel : ∀ᶠ x in 𝓝 xStar, pairEmb x (y x) ∈ cnPointSet P univ univ f) :
    IsLocalMin f xStar := by
  have hemb_cont : ContinuousAt (fun x ↦ pairEmb x (y x)) xStar :=
    hcont.continuousAt.comp (continuousAt_id.prodMk hy_cont)
  have htend : Tendsto (fun x ↦ pairEmb x (y x)) (𝓝 xStar)
      (𝓝[cnFeasibleSet P univ univ] (pairEmb xStar yStar)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨(by rw [hy_eq] : pairEmb xStar (y xStar) = _) ▸
      hemb_cont.tendsto, ?_⟩
    filter_upwards [hy_sel] with x hx; exact (mem_cnPointSet_iff.mp hx).1
  have hfxStar : f xStar = P.obj (pairEmb xStar yStar) := by
    simpa [fstProj_pairEmb] using (mem_cnPointSet_iff.mp hzStar).2
  rw [IsLocalMin, IsMinFilter]; filter_upwards [htend.eventually hloc, hy_sel] with x hobj hx
  have hfx : f x = P.obj (pairEmb x (y x)) := by
    simpa [fstProj_pairEmb] using (mem_cnPointSet_iff.mp hx).2
  linarith

/-- **Theorem 3.4 (Part 1, `(CNP)` local optimality)**: if `X(g) ∩ O ∩ K_w(x*, y*) = ∅` for a
neighborhood `O ∈ 𝓝 (x*, y*)`, then `(x*, y*)` is a local optimal solution to `(CNP)`. -/
theorem theorem3_4_cnp {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ} {B : HMat(ι, κ)}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B) {zStar : EProd(ι, κ)} {O : Set EProd(ι, κ)}
    (hO : O ∈ 𝓝 zStar)
    (hdisj : Disjoint (cnFeasibleSet P univ univ ∩ O) (weakDescentSet P B zStar)) :
    IsLocalMinOn P.obj (cnFeasibleSet P univ univ) zStar := by
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def] at hwcn
  obtain ⟨_, _, _, _, hbound⟩ := hwcn; rw [jointSet_univ_univ] at hbound
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with z hzO hzFeas
  by_contra hlt; push Not at hlt
  have h1 := hbound zStar (mem_univ zStar) (z - zStar) (mem_univ _); rw [add_sub_cancel] at h1
  exact Set.disjoint_left.mp hdisj ⟨hzFeas, hzO⟩ (mem_weakDescentSet_iff.mpr (by linarith))

/-- **Theorem 3.4 (Part 2, `(CNO)` local optimality under continuous CN-point selection)**:
given `(CNP)` local optimality at `(x*, y*)` and a continuous selection `y(x)` near `x*` with
`y(x*) = y*` and `(x, y(x)) ∈ X(f)` near `x*`, `x*` is a local minimizer of `(CNO)`. -/
theorem theorem3_4_cno {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ} {B : HMat(ι, κ)}
    (hwcn : IsWeakUniformCNFormWithOn P univ univ f B)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    {O : Set EProd(ι, κ)} (hO : O ∈ 𝓝 (pairEmb xStar yStar))
    (hdisj : Disjoint (cnFeasibleSet P univ univ ∩ O) (weakDescentSet P B (pairEmb xStar yStar)))
    {y : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hy_cont : ContinuousAt y xStar) (hy_eq : y xStar = yStar)
    (hy_sel : ∀ᶠ x in 𝓝 xStar, pairEmb x (y x) ∈ cnPointSet P univ univ f) : IsLocalMin f xStar :=
  isLocalMin_cno_of_isLocalMinOn_cnp continuous_pairEmb hzStar (theorem3_4_cnp hwcn hO hdisj)
    hy_cont hy_eq hy_sel

/-- **Theorem 3.5 (Part 1, `(CNP)` local optimality under linear descent disjointness)**. -/
theorem theorem3_5_cnp {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f) {zStar : EProd(ι, κ)}
    (hdiffObj : DifferentiableAt ℝ P.obj zStar) {O : Set EProd(ι, κ)} (hO : O ∈ 𝓝 zStar)
    (hdisj : Disjoint (cnFeasibleSet P univ univ ∩ O) (linearDescentSet P zStar)) :
    IsLocalMinOn P.obj (cnFeasibleSet P univ univ) zStar := by
  rw [isCNFormOn_def] at hcn; obtain ⟨_, _, _, hconvObj, _, _⟩ := hcn
  rw [jointSet_univ_univ] at hconvObj; rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with z hzO hzFeas
  by_contra hlt; push Not at hlt
  have h1 := (strongConvexOn_zero.mpr hconvObj).add_add_le_of_hasFDerivWithinAt
    (mem_univ zStar) (mem_univ z) hdiffObj.hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at h1
  exact Set.disjoint_left.mp hdisj ⟨hzFeas, hzO⟩ (mem_linearDescentSet_iff.mpr (by linarith))

/-- **Theorem 3.5 (Part 2, `(CNO)` local optimality under continuous CN-point selection)**. -/
theorem theorem3_5_cno {P : CNProg(ι, κ, ιCon)} {f : EuclideanSpace ℝ ι → ℝ}
    (hcn : IsCNFormOn P univ univ f) {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    {O : Set EProd(ι, κ)} (hO : O ∈ 𝓝 (pairEmb xStar yStar))
    (hdisj : Disjoint (cnFeasibleSet P univ univ ∩ O) (linearDescentSet P (pairEmb xStar yStar)))
    {y : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hy_cont : ContinuousAt y xStar) (hy_eq : y xStar = yStar)
    (hy_sel : ∀ᶠ x in 𝓝 xStar, pairEmb x (y x) ∈ cnPointSet P univ univ f) : IsLocalMin f xStar :=
  isLocalMin_cno_of_isLocalMinOn_cnp continuous_pairEmb hzStar
    (theorem3_5_cnp hcn hdiffObj hO hdisj) hy_cont hy_eq hy_sel
omit [Fintype ι] [Fintype κ] in
private lemma cnFeasibleSet_univ_eq_feasibleSet (P : CNProg(ι, κ, ιCon)) :
    cnFeasibleSet P univ univ = P.feasibleSet := by
  rw [cnFeasibleSet_def, jointSet_univ_univ, univ_inter]
private lemma hasLICQ_of_linearIndependent_grad {P : CNProg(ι, κ, ιCon)} {zStar : EProd(ι, κ)}
    (hlicq : LinearIndependent ℝ (fun i : ιCon ↦ ∇ (P.eqCon i) zStar)) : P.HasLICQ zStar := by
  rw [NonlinearProgram.hasLICQ_iff_gradient]
  exact (linearIndependent_equiv
    (Equiv.sumEmpty ιCon {j : Empty // P.ineqCon j zStar = 0}).symm).mp hlicq
/-- **Theorem 3.6 (Part (i), null-tangent first-order necessity under LICQ)**: at a local
minimizer `(x*, y*)` of `(CNP)` satisfying LICQ, `⟪∇ g(x*, y*), d⟫ ≥ 0` for all
`d ∈ T₀(x*, y*)`. -/
theorem theorem3_6_part1 [Finite ιCon] {P : CNProg(ι, κ, ιCon)} {zStar : EProd(ι, κ)}
    (hzFeas : zStar ∈ cnFeasibleSet P univ univ)
    (hloc : IsLocalMinOn P.obj (cnFeasibleSet P univ univ) zStar)
    (hdiffObj : DifferentiableAt ℝ P.obj zStar)
    (hC1Eq : ∀ i : ιCon, ContDiffAt ℝ 1 (P.eqCon i) zStar)
    (hlicq : LinearIndependent ℝ (fun i : ιCon ↦ ∇ (P.eqCon i) zStar))
    {d : EProd(ι, κ)} (hd : d ∈ nullTangentCone P zStar) : 0 ≤ ⟪∇ P.obj zStar, d⟫_ℝ := by
  rw [cnFeasibleSet_univ_eq_feasibleSet] at hzFeas hloc
  have hd_lin : d ∈ P.linearizedFeasibleCone zStar := by
    rw [NonlinearProgram.mem_linearizedFeasibleCone_iff]; refine ⟨fun i ↦ ?_, fun j _ ↦ j.elim⟩
    rw [← inner_gradient_left]; exact mem_nullTangentCone_iff.mp hd i
  have hnonneg := P.fderiv_obj_nonneg_of_isLocalMinOn_hasLICQ
    ((NonlinearProgram.mem_feasibleSet_iff P).mp hzFeas) hloc hdiffObj
    (fun i ↦ (hC1Eq i).hasStrictFDerivAt_fderiv one_ne_zero) (fun j ↦ j.elim)
    (hasLICQ_of_linearIndependent_grad hlicq) hd_lin
  rwa [← inner_gradient_left] at hnonneg
/-- **Theorem 3.6 (Part (ii), Lagrange multiplier existence under LICQ)**: at a local minimizer
`(x*, y*)` of `(CNP)` satisfying LICQ, there exist `α_1*, …, α_r* ∈ ℝ` such that
`∇ g(x*, y*) + ∑ i, α_i* ∇ g_i(x*, y*) = 0`. -/
theorem theorem3_6_part2 [Fintype ιCon] {P : CNProg(ι, κ, ιCon)} {zStar : EProd(ι, κ)}
    (hzFeas : zStar ∈ cnFeasibleSet P univ univ)
    (hloc : IsLocalMinOn P.obj (cnFeasibleSet P univ univ) zStar)
    (hdiffObj : DifferentiableAt ℝ P.obj zStar)
    (hC1Eq : ∀ i : ιCon, ContDiffAt ℝ 1 (P.eqCon i) zStar)
    (hlicq : LinearIndependent ℝ (fun i : ιCon ↦ ∇ (P.eqCon i) zStar)) :
    ∃ αStar : ιCon → ℝ, ∇ P.obj zStar + ∑ i : ιCon, αStar i • ∇ (P.eqCon i) zStar = 0 := by
  rw [cnFeasibleSet_univ_eq_feasibleSet] at hzFeas hloc
  obtain ⟨μ, _, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((NonlinearProgram.mem_feasibleSet_iff P).mp hzFeas) hloc hdiffObj hC1Eq
    (fun j ↦ j.elim) (hasLICQ_of_linearIndependent_grad hlicq)
  rw [NonlinearProgram.isKKTPoint_iff_gradient] at hkkt; obtain ⟨_, _, _, hstat⟩ := hkkt
  refine ⟨fun i ↦ -μ i, ?_⟩
  simpa only [Fintype.sum_empty, sub_zero, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    using hstat
/-- **Theorem 3.6 (Global optimality via convex Lagrangian)**: if `(x*, y*) ∈ X(f)` satisfies
`∇ g(x*, y*) + ∑ i, α_i* ∇ g_i(x*, y*) = 0` and `z ↦ L(z, α*)` is convex on `univ`, then
`(x*, y*)` is a global optimal solution to `(CNP)` and `x*` is a global optimal solution to
`(CNO)`. -/
theorem theorem3_6_global_of_convex_lagrangian [Fintype ιCon] {P : CNProg(ι, κ, ιCon)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {αStar : ιCon → ℝ}
    (hstat : ∇ P.obj (pairEmb xStar yStar) +
      ∑ i : ιCon, αStar i • ∇ (P.eqCon i) (pairEmb xStar yStar) = 0)
    (hconvL : ConvexOn ℝ univ (fun z ↦ cnLagrangian P z αStar)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  let zStar := pairEmb xStar yStar
  have hzFeas : zStar ∈ cnFeasibleSet P univ univ := (mem_cnPointSet_iff.mp hzStar).1
  have hdiffL : DifferentiableAt ℝ (fun z ↦ cnLagrangian P z αStar) zStar := by
    rw [show (fun z ↦ cnLagrangian P z αStar) = fun z ↦ P.obj z + ∑ i : ιCon, αStar i * P.eqCon i z
      from funext fun z ↦ cnLagrangian_apply P z αStar]
    exact hdiffObj.add (DifferentiableAt.fun_sum fun i _ ↦ (hdiffEq i).const_mul _)
  have hgradL : ∇ (fun z ↦ cnLagrangian P z αStar) zStar = 0 := by
    rw [show (fun z ↦ cnLagrangian P z αStar) =
      fun z ↦ P.lagrangian z (fun i ↦ -αStar i) isEmptyElim
      from funext fun z ↦ cnLagrangian_eq_lagrangian P z αStar,
      P.gradient_lagrangian (fun i ↦ -αStar i) isEmptyElim hdiffObj hdiffEq (fun j ↦ j.elim)]
    simp only [Fintype.sum_empty, sub_zero, neg_smul, Finset.sum_neg_distrib]
    simpa [zStar] using hstat
  have hcnp : IsGlobalOptCNP P zStar := by
    rw [isGlobalOptCNP_iff]; refine ⟨hzFeas, fun z hz ↦ ?_⟩
    have h1 := (strongConvexOn_zero.mpr hconvL).add_add_le_of_hasFDerivWithinAt
      (mem_univ zStar) (mem_univ z) hdiffL.hasFDerivAt.hasFDerivWithinAt
    rw [← inner_gradient_left, hgradL, inner_zero_left] at h1
    have hLzStar : cnLagrangian P zStar αStar = P.obj zStar := by
      simp [cnLagrangian_apply, (mem_cnFeasibleSet_iff.mp hzFeas).2.2]
    have hLz : cnLagrangian P z αStar = P.obj z := by
      simp [cnLagrangian_apply, (mem_cnFeasibleSet_iff.mp hz).2.2]
    linarith
  exact ⟨hcnp, isGlobalOptCNO_of_isGlobalOptCNP hcn hzStar hcnp⟩
/-- **Theorem 3.6 (Global optimality via nonnegative multipliers)**: if `α_1*, …, α_r* ≥ 0`
satisfy `∇ g(x*, y*) + ∑ i, α_i* ∇ g_i(x*, y*) = 0`, then `L(·, α*)` is convex on `univ`, so
`(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for `(CNO)`. -/
theorem theorem3_6_global_of_nonneg [Fintype ιCon] {P : CNProg(ι, κ, ιCon)}
    {f : EuclideanSpace ℝ ι → ℝ} (hcn : IsCNFormOn P univ univ f)
    {xStar : EuclideanSpace ℝ ι} {yStar : EuclideanSpace ℝ κ}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ i : ιCon, DifferentiableAt ℝ (P.eqCon i) (pairEmb xStar yStar))
    {αStar : ιCon → ℝ} (hα_nonneg : ∀ i : ιCon, 0 ≤ αStar i)
    (hstat : ∇ P.obj (pairEmb xStar yStar) +
      ∑ i : ιCon, αStar i • ∇ (P.eqCon i) (pairEmb xStar yStar) = 0) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  classical
  have hconvL : ConvexOn ℝ univ (fun z ↦ cnLagrangian P z αStar) := by
    have hcn' := hcn; rw [isCNFormOn_def] at hcn'; obtain ⟨_, _, _, hconvObj, hconvEq, _⟩ := hcn'
    rw [jointSet_univ_univ] at hconvObj hconvEq
    have hsum : ConvexOn ℝ univ (fun z ↦ ∑ i : ιCon, αStar i * P.eqCon i z) := by
      suffices ∀ s : Finset ιCon, ConvexOn ℝ univ (fun z ↦ ∑ i ∈ s, αStar i * P.eqCon i z) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | @insert a s ha ih =>
        have ha_conv : ConvexOn ℝ univ (fun z ↦ αStar a * P.eqCon a z) := by
          simpa [smul_eq_mul] using (hconvEq a).smul (hα_nonneg a)
        rw [show (fun z ↦ ∑ i ∈ insert a s, αStar i * P.eqCon i z) =
          (fun z ↦ αStar a * P.eqCon a z) + (fun z ↦ ∑ i ∈ s, αStar i * P.eqCon i z)
          from funext fun _ ↦ by simp [Finset.sum_insert ha]]
        exact ha_conv.add ih
    rw [show (fun z ↦ cnLagrangian P z αStar) = fun z ↦ P.obj z + ∑ i : ιCon, αStar i * P.eqCon i z
      from funext fun z ↦ cnLagrangian_apply P z αStar]
    exact hconvObj.add hsum
  exact theorem3_6_global_of_convex_lagrangian hcn hzStar hdiffObj hdiffEq hstat hconvL
end DescentAndNecessaryConditions

/-! ### 5. Illustrative Examples (Examples 3.1 and 3.2) -/
section Examples
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E26" => EuclideanSpace ℝ (Fin 2 ⊕ Fin 6)
local notation "E24" => EuclideanSpace ℝ (Fin 2 ⊕ Fin 4)

private noncomputable def basisVec {γ : Type*} [DecidableEq γ]
    (k : γ) : EuclideanSpace ℝ γ := WithLp.toLp 2 (Pi.single k 1)
private noncomputable def coordLin {γ : Type*} (k : γ) : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : γ ↦ ℝ) k : EuclideanSpace ℝ γ →L[ℝ] ℝ).toLinearMap
private lemma inner_basisVec_left {γ : Type*} [Fintype γ] [DecidableEq γ]
    (k : γ) (d : EuclideanSpace ℝ γ) : ⟪basisVec k, d⟫_ℝ = d k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single k]
  · simp [basisVec]
  · intro j _ hj; simp [basisVec, Pi.single_eq_of_ne hj]
  · intro hk; exact (hk (Finset.mem_univ k)).elim
private lemma hasGradientAt_coord {γ : Type*} [Fintype γ] [DecidableEq γ]
    (k : γ) (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k) (basisVec k) z :=
  hasGradientAt_iff_hasFDerivAt.mpr ((PiLp.proj 2 (fun _ : γ ↦ ℝ) k).hasFDerivAt.congr_fderiv
    (by ext d; simp [InnerProductSpace.toDual_apply_apply, inner_basisVec_left]))
private lemma hasGradientAt_add {γ : Type*} [Fintype γ] {f₁ f₂ : EuclideanSpace ℝ γ → ℝ}
    {g₁ g₂ z : EuclideanSpace ℝ γ} (h₁ : HasGradientAt f₁ g₁ z) (h₂ : HasGradientAt f₂ g₂ z) :
    HasGradientAt (fun w ↦ f₁ w + f₂ w) (g₁ + g₂) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.add h₂.hasFDerivAt
private lemma hasGradientAt_pow {γ : Type*} [Fintype γ] {h : EuclideanSpace ℝ γ → ℝ}
    {g z : EuclideanSpace ℝ γ} (hh : HasGradientAt h g z) (n : ℕ) :
    HasGradientAt (fun w ↦ h w ^ n) (((n : ℝ) * h z ^ (n - 1)) • g) z := by
  rw [hasGradientAt_iff_hasFDerivAt] at hh ⊢; simpa [smul_smul, mul_comm] using hh.pow n
private lemma hasGradientAt_coord_pow_sub {γ : Type*} [Fintype γ] [DecidableEq γ]
    (k l : γ) (n : ℕ) (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k ^ n - w l)
      (((n : ℝ) * z k ^ (n - 1)) • basisVec k - basisVec l) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_pow (hasGradientAt_coord k z) n).hasFDerivAt.sub
    (hasGradientAt_coord l z).hasFDerivAt
private lemma hasGradientAt_inl01_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (z : EuclideanSpace ℝ (Fin 2 ⊕ κ)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ κ) ↦ (w (Sum.inl 0) + w (Sum.inl 1) - 1) ^ 2)
      ((2 * (z (Sum.inl 0) + z (Sum.inl 1) - 1)) •
        (basisVec (Sum.inl 0) + basisVec (Sum.inl 1))) z := by
  have hlin : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2 ⊕ κ) ↦
      w (Sum.inl 0) + w (Sum.inl 1) - 1) (basisVec (Sum.inl 0) + basisVec (Sum.inl 1)) z :=
    hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_add (hasGradientAt_coord (Sum.inl 0) z)
      (hasGradientAt_coord (Sum.inl 1) z)).hasFDerivAt.sub_const 1)
  simpa [Nat.cast_ofNat] using hasGradientAt_pow hlin 2
private lemma convexOn_coord_pow {γ : Type*} (k : γ) {n : ℕ} (hn : Even n) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ γ ↦ w k ^ n) :=
  hn.convexOn_pow.comp_linearMap (coordLin k)
private lemma convexOn_coord_sub {γ : Type*} (k l : γ) {n : ℕ} (hn : Even n) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ γ ↦ w k ^ n - w l) := by
  rw [show (fun w : EuclideanSpace ℝ γ ↦ w k ^ n - w l) =
    (fun w : EuclideanSpace ℝ γ ↦ w k ^ n) + ⇑(-coordLin l) from
    funext fun w ↦ by simp [coordLin, sub_eq_add_neg]]
  exact (convexOn_coord_pow k hn).add ((-coordLin l).convexOn convex_univ)
private lemma convexOn_affine_sq {γ : Type*} (L : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ γ ↦ (L w - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • x + b • y) - c = a * (L x - c) + b * (L y - c) := by
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    simp only [map_add, map_smul, smul_eq_mul]; linarith
  dsimp only; rw [hlin]
  exact (Even.convexOn_pow (by decide : Even 2)).2 (mem_univ _) (mem_univ _) ha hb hab
private lemma vecMulVec_mulVec_apply {γ : Type*} [Fintype γ] (u w : γ → ℝ) (k : γ) :
    (Matrix.vecMulVec u u *ᵥ w) k = u k * (u ⬝ᵥ w) := by
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, Finset.mul_sum]
private lemma dotProduct_vecMulVec_mulVec {γ : Type*} [Fintype γ] (u w : γ → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec u u *ᵥ w) = (u ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, vecMulVec_mulVec_apply, sq]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
private lemma posSemidef_rank1_add_diag {γ : Type*} [DecidableEq γ]
    (u : γ → ℝ) {diag : γ → ℝ} (hdiag : ∀ k, 0 ≤ diag k) :
    (Matrix.vecMulVec u u + Matrix.diagonal diag).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, star_trivial, mul_comm]; split_ifs with h1 h2 <;> simp_all
  · have hq1 : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (u i * u j) * vj) =
        (v.sum fun i vi ↦ vi * u i) ^ 2 := by
      simp only [star_trivial, sq, Finsupp.sum_mul, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ by ring
    have hq2 : (v.sum fun i vi ↦ v.sum fun j vj ↦
        star vi * Matrix.diagonal diag i j * vj) = v.sum fun i vi ↦ diag i * vi ^ 2 := by
      refine Finsupp.sum_congr fun i _ ↦ ?_; rw [Finsupp.sum_eq_single i]
      · simp [star_trivial, sq]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    have hsum_eq : (v.sum fun i vi ↦ v.sum fun j vj ↦
        star vi * (Matrix.vecMulVec u u + Matrix.diagonal diag) i j * vj) =
        (v.sum fun i vi ↦ vi * u i) ^ 2 + (v.sum fun i vi ↦ diag i * vi ^ 2) := by
      rw [← hq1, ← hq2, ← Finsupp.sum_add]; refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun j _ ↦ by simp [Matrix.add_apply, Matrix.vecMulVec_apply]; ring
    rw [hsum_eq]
    exact add_nonneg (sq_nonneg _) (Finsupp.sum_nonneg fun i _ ↦ mul_nonneg (hdiag i) (sq_nonneg _))

/-- Objective `f(x₁, x₂) = (x₁ + x₂ - 1)² + λ (|x₁|^{1/2} + |x₂|^{1/2})` of Example 3.1. -/
@[expose] noncomputable def ex31Obj (lam : ℝ) (x : E2) : ℝ :=
  (x 0 + x 1 - 1) ^ 2 + lam * (|x 0| ^ (1 / 2 : ℝ) + |x 1| ^ (1 / 2 : ℝ))
/-- Exact CN nonlinear program `(MEX8)` of Example 3.1. -/
@[expose] noncomputable def ex31Prog (lam : ℝ) : NonlinearProgram E26 (Fin 6) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + lam * (z (Sum.inr 0) + z (Sum.inr 3))
  eqCon :=
    ![fun z ↦ z (Sum.inr 0) ^ 4 - z (Sum.inr 2), fun z ↦ z (Sum.inl 0) ^ 2 - z (Sum.inr 2),
      fun z ↦ z (Sum.inr 1) ^ 2 - z (Sum.inr 0), fun z ↦ z (Sum.inr 3) ^ 4 - z (Sum.inr 5),
      fun z ↦ z (Sum.inl 1) ^ 2 - z (Sum.inr 5), fun z ↦ z (Sum.inr 4) ^ 2 - z (Sum.inr 3)]
  ineqCon := Empty.elim
/-- Positive semidefinite Hessian matrix `B(x, y)` for `(MEX8)` in Example 3.1. -/
@[expose] noncomputable def ex31Mat (_ : E26) : Matrix (Fin 2 ⊕ Fin 6) (Fin 2 ⊕ Fin 6) ℝ :=
  let u : Fin 2 ⊕ Fin 6 → ℝ := fun k ↦ if k = Sum.inl 0 ∨ k = Sum.inl 1 then Real.sqrt 2 else 0
  Matrix.vecMulVec u u
private lemma ex31Mat_quad (z d : E26) :
    d.ofLp ⬝ᵥ (ex31Mat z *ᵥ d.ofLp) = 2 * (d (Sum.inl 0) + d (Sum.inl 1)) ^ 2 := by
  let u : Fin 2 ⊕ Fin 6 → ℝ := fun k ↦ if k = Sum.inl 0 ∨ k = Sum.inl 1 then Real.sqrt 2 else 0
  have hdot : u ⬝ᵥ d.ofLp = Real.sqrt 2 * (d (Sum.inl 0) + d (Sum.inl 1)) := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_six]; simp [u]; ring
  change d.ofLp ⬝ᵥ (Matrix.vecMulVec u u *ᵥ d.ofLp) = _
  rw [dotProduct_vecMulVec_mulVec, hdot, mul_pow, Real.sq_sqrt (by norm_num)]
private lemma ex31Obj_hasGradientAt (lam : ℝ) (z : E26) :
    HasGradientAt (ex31Prog lam).obj
      ((2 * (z (Sum.inl 0) + z (Sum.inl 1) - 1)) •
        (basisVec (Sum.inl 0) + basisVec (Sum.inl 1)) +
        lam • (basisVec (Sum.inr 0) + basisVec (Sum.inr 3))) z := by
  have hy : HasGradientAt (fun w : E26 ↦ lam * (w (Sum.inr 0) + w (Sum.inr 3)))
      (lam • (basisVec (Sum.inr 0) + basisVec (Sum.inr 3))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_add (hasGradientAt_coord (Sum.inr 0) z)
      (hasGradientAt_coord (Sum.inr 3) z)).hasFDerivAt.const_mul lam
  simpa [ex31Prog, smul_add] using hasGradientAt_add (hasGradientAt_inl01_sq z) hy
private lemma ex31Eq_hasGradientAt (lam : ℝ) (i : Fin 6) (z : E26) :
    HasGradientAt ((ex31Prog lam).eqCon i)
      (match i with
      | 0 => (4 * z (Sum.inr 0) ^ 3) • basisVec (Sum.inr 0) - basisVec (Sum.inr 2)
      | 1 => (2 * z (Sum.inl 0)) • basisVec (Sum.inl 0) - basisVec (Sum.inr 2)
      | 2 => (2 * z (Sum.inr 1)) • basisVec (Sum.inr 1) - basisVec (Sum.inr 0)
      | 3 => (4 * z (Sum.inr 3) ^ 3) • basisVec (Sum.inr 3) - basisVec (Sum.inr 5)
      | 4 => (2 * z (Sum.inl 1)) • basisVec (Sum.inl 1) - basisVec (Sum.inr 5)
      | 5 => (2 * z (Sum.inr 4)) • basisVec (Sum.inr 4) - basisVec (Sum.inr 3)) z := by
  fin_cases i
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inr 0) (Sum.inr 2) 4 z
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inl 0) (Sum.inr 2) 2 z
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inr 1) (Sum.inr 0) 2 z
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inr 3) (Sum.inr 5) 4 z
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inl 1) (Sum.inr 5) 2 z
  · simpa [ex31Prog] using hasGradientAt_coord_pow_sub (Sum.inr 4) (Sum.inr 3) 2 z

/-- **Example 3.1 (`(MEX8)` is a weak uniform CN form)**: for any `λ : ℝ`, `(MEX8)` is a weak
uniform CN form of `(EX8)` with matrix `ex31Mat`. -/
theorem example3_1_isWeakUniformCNForm {lam : ℝ} :
    IsWeakUniformCNFormWithOn (ex31Prog lam) univ univ (ex31Obj lam) ex31Mat := by
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def, isCNFormOn_def,
    jointSet_univ_univ]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, ?_, ?_, ?_⟩, convex_univ,
    fun z _ ↦ (ex31Obj_hasGradientAt lam z).differentiableAt,
    fun _ _ ↦ by simpa [ex31Mat] using
      posSemidef_rank1_add_diag _ (fun _ : Fin 2 ⊕ Fin 6 ↦ le_rfl),
    fun z _ d _ ↦ ?_⟩
  · let p : Fin 2 ⊕ Fin 6 → E26 →ₗ[ℝ] ℝ := coordLin
    exact (convexOn_affine_sq (p (Sum.inl 0) + p (Sum.inl 1)) 1).add
      ((lam • (p (Sum.inr 0) + p (Sum.inr 3))).convexOn convex_univ)
  · intro i; fin_cases i <;> exact convexOn_coord_sub _ _ (by decide)
  · intro x _
    let y : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2
      ![|x 0| ^ (1 / 2 : ℝ), |x 0| ^ (1 / 4 : ℝ), x 0 ^ 2,
        |x 1| ^ (1 / 2 : ℝ), |x 1| ^ (1 / 4 : ℝ), x 1 ^ 2]
    have hp : ∀ t : ℝ, (|t| ^ (2⁻¹ : ℝ)) ^ 4 = t ^ 2 ∧ (|t| ^ (4⁻¹ : ℝ)) ^ 2 = |t| ^ (2⁻¹ : ℝ) := by
      intro t; refine ⟨?_, ?_⟩
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
          show (2⁻¹ : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
          show (4⁻¹ : ℝ) * (2 : ℕ) = 2⁻¹ by norm_num]
    have huniq : ∀ {t a b c : ℝ}, a ^ 4 = c → t ^ 2 = c → b ^ 2 = a → a = |t| ^ (1 / 2 : ℝ) := by
      intro t a b c h1 h2 h3
      have hpow : (a ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (|t| ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [h1, ← h2, sq_abs]
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul (h3 ▸ sq_nonneg b),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t),
        show (2 : ℕ) * (1 / 4 : ℝ) = 1 / 2 by norm_num] at hpow; exact hpow
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
      have h01 := (hp (x 0)).1; have h02 := (hp (x 0)).2
      have h11 := (hp (x 1)).1; have h12 := (hp (x 1)).2
      fin_cases i <;> simp [ex31Prog, y, h01, h02, h11, h12]
    · simp [ex31Obj, ex31Prog, y]
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have hf : ∀ i : Fin 6, (ex31Prog lam).eqCon i (pairEmb x y') = 0 := hy'.2.2
      have h0 := huniq (sub_eq_zero.mp (by simpa [ex31Prog] using hf 0))
        (sub_eq_zero.mp (by simpa [ex31Prog] using hf 1))
        (sub_eq_zero.mp (by simpa [ex31Prog] using hf 2))
      have h3 := huniq (sub_eq_zero.mp (by simpa [ex31Prog] using hf 3))
        (sub_eq_zero.mp (by simpa [ex31Prog] using hf 4))
        (sub_eq_zero.mp (by simpa [ex31Prog] using hf 5))
      simp [ex31Obj, ex31Prog, h0, h3]
  · rw [(ex31Obj_hasGradientAt lam z).gradient, ex31Mat_quad, inner_add_left, inner_smul_left,
      inner_smul_left, inner_add_left, inner_add_left, inner_basisVec_left, inner_basisVec_left,
      inner_basisVec_left, inner_basisVec_left]
    simp only [ex31Prog, PiLp.add_apply, RCLike.conj_to_real]; ring_nf; exact le_rfl

/-- **Example 3.1 (Global optimality for `λ ≥ (4/3)√(2/3)` via Theorem 3.3)**: `0` is globally
optimal for `(MEX8)` and `(EX8)` whenever `(4 / 3) * √(2 / 3) ≤ λ`. -/
theorem example3_1_globalOpt {lam : ℝ} (hlam : (4 / 3 : ℝ) * Real.sqrt (2 / 3) ≤ lam) :
    IsGlobalOptCNP (ex31Prog lam) 0 ∧ IsGlobalOptCNO (ex31Obj lam) 0 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hp0 : pairEmb (0 : E2) (0 : EuclideanSpace ℝ (Fin 6)) = 0 := by ext k; cases k <;> simp
  have h0_pt : pairEmb (0 : E2) (0 : EuclideanSpace ℝ (Fin 6)) ∈
      cnPointSet (ex31Prog lam) univ univ (ex31Obj lam) := by
    rw [mem_cnPointSet_iff, mem_cnFeasibleSet_iff]
    refine ⟨⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩, by simp [ex31Obj, ex31Prog]⟩
    fin_cases i <;> simp [ex31Prog]
  have hdisj : Disjoint (cnFeasibleSet (ex31Prog lam) univ univ)
      (weakDescentSet (ex31Prog lam) ex31Mat
        (pairEmb (0 : E2) (0 : EuclideanSpace ℝ (Fin 6)))) := by
    rw [hp0, Set.disjoint_left]; intro z hz hw; rw [mem_cnFeasibleSet_iff] at hz
    rw [mem_weakDescentSet_iff, sub_zero, (ex31Obj_hasGradientAt lam 0).gradient, ex31Mat_quad,
      inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_basisVec_left, inner_basisVec_left, inner_basisVec_left, inner_basisVec_left] at hw
    simp only [PiLp.zero_apply, add_zero, zero_sub, RCLike.conj_to_real] at hw
    have hy0 : 0 ≤ z (Sum.inr 0) := by
      have h : z (Sum.inr 1) ^ 2 = z (Sum.inr 0) :=
        sub_eq_zero.mp (by simpa [ex31Prog] using hz.2.2 2)
      rw [← h]; exact sq_nonneg _
    have hy3 : 0 ≤ z (Sum.inr 3) := by
      have h : z (Sum.inr 4) ^ 2 = z (Sum.inr 3) :=
        sub_eq_zero.mp (by simpa [ex31Prog] using hz.2.2 5)
      rw [← h]; exact sq_nonneg _
    have habs : ∀ {a b c : ℝ}, b ^ 4 - c = 0 → a ^ 2 - c = 0 → |a| = b ^ 2 := by
      intro a b c h1 h2
      have hsq : (b ^ 2) ^ 2 = |a| ^ 2 := by
        rw [← pow_mul, sq_abs, sub_eq_zero.mp h1, sub_eq_zero.mp h2]
      nlinarith [sq_nonneg b, abs_nonneg a]
    have hx0 := habs (by simpa [ex31Prog] using hz.2.2 0) (by simpa [ex31Prog] using hz.2.2 1)
    have hx1 := habs (by simpa [ex31Prog] using hz.2.2 3) (by simpa [ex31Prog] using hz.2.2 4)
    set s : ℝ := z (Sum.inl 0) + z (Sum.inl 1)
    by_cases hs : s ≤ 0
    · have : 0 ≤ lam * (z (Sum.inr 0) + z (Sum.inr 3)) := mul_nonneg hlam_pos.le (by linarith)
      nlinarith [sq_nonneg s]
    · push Not at hs
      have hs_le : s ≤ (z (Sum.inr 0) + z (Sum.inr 3)) ^ 2 := by
        have h1 := le_abs_self (z (Sum.inl 0)); have h2 := le_abs_self (z (Sum.inl 1))
        nlinarith [mul_nonneg hy0 hy3]
      have hsqrt_le : Real.sqrt s ≤ z (Sum.inr 0) + z (Sum.inr 3) := by
        rw [← Real.sqrt_sq (show 0 ≤ z (Sum.inr 0) + z (Sum.inr 3) by linarith)]
        exact Real.sqrt_le_sqrt hs_le
      set t : ℝ := Real.sqrt s; set r : ℝ := Real.sqrt (2 / 3 : ℝ)
      have ht_sq : t ^ 2 = s := Real.sq_sqrt hs.le
      have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hfac : 0 ≤ t * (t - r) ^ 2 * (t + 2 * r) := by positivity
      have hid : t * (t - r) ^ 2 * (t + 2 * r) = s ^ 2 - 2 * s + ((4 / 3 : ℝ) * r) * t := by
        calc t * (t - r) ^ 2 * (t + 2 * r)
            = (t ^ 2) ^ 2 - 3 * (r ^ 2) * (t ^ 2) + 2 * (r ^ 2) * r * t := by ring
          _ = s ^ 2 - 2 * s + ((4 / 3 : ℝ) * r) * t := by rw [ht_sq, hr_sq]; ring
      have hlam_mul : ((4 / 3 : ℝ) * r) * t ≤ lam * (z (Sum.inr 0) + z (Sum.inr 3)) :=
        mul_le_mul hlam hsqrt_le (Real.sqrt_nonneg s) hlam_pos.le
      linarith
  simpa [hp0] using theorem3_3 example3_1_isWeakUniformCNForm h0_pt hdisj

/-- **Example 3.1 (`(WCNP)` KKT holds while LICQ and `(LCNP)` fail at `0`)**. -/
theorem example3_1_wcnp_kkt_and_no_licq {lam : ℝ} (hlam : 0 < lam) :
    (∃ (dStar : E26) (αStar : Fin 6 → ℝ),
      dStar ∈ tangentDirCone (ex31Prog lam) 0 ∧ (∀ i, 0 ≤ αStar i) ∧
      WithLp.toLp 2 (ex31Mat 0 *ᵥ dStar.ofLp) + ∇ (ex31Prog lam).obj 0 +
        ∑ i : Fin 6, αStar i • ∇ ((ex31Prog lam).eqCon i) 0 = 0 ∧
      ∀ i : Fin 6, αStar i * ⟪∇ ((ex31Prog lam).eqCon i) 0, dStar⟫_ℝ = 0) ∧
    (∀ d ∈ tangentDirCone (ex31Prog lam) 0,
      ¬ IsMinOn (lcnpObj (ex31Prog lam) 0) (tangentDirCone (ex31Prog lam) 0) d) ∧
    ¬ LinearIndependent ℝ (fun i : Fin 6 ↦ ∇ ((ex31Prog lam).eqCon i) 0) ∧
    ¬ ∃ α : Fin 6 → ℝ,
      ∇ (ex31Prog lam).obj 0 + ∑ i : Fin 6, α i • ∇ ((ex31Prog lam).eqCon i) 0 = 0 := by
  have hg_grad : ∀ i : Fin 6, ∇ ((ex31Prog lam).eqCon i) 0 =
      match i with
      | 0 => -basisVec (Sum.inr 2) | 1 => -basisVec (Sum.inr 2) | 2 => -basisVec (Sum.inr 0)
      | 3 => -basisVec (Sum.inr 5) | 4 => -basisVec (Sum.inr 5) | 5 => -basisVec (Sum.inr 3) := by
    intro i; rw [(ex31Eq_hasGradientAt lam i 0).gradient]; fin_cases i <;> simp
  have hmem_e0 : basisVec (Sum.inl 0) ∈ tangentDirCone (ex31Prog lam) 0 := by
    rw [mem_tangentDirCone_iff]; intro i; rw [hg_grad i]
    fin_cases i <;> simp only [inner_neg_left, inner_basisVec_left] <;> simp [basisVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨basisVec (Sum.inl 0), ![0, 0, lam, 0, 0, lam], hmem_e0,
      fun i ↦ by fin_cases i <;> simp [hlam.le], ?_, ?_⟩
    · rw [(ex31Obj_hasGradientAt lam 0).gradient, Fin.sum_univ_six]
      simp only [hg_grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, zero_add, add_zero, PiLp.zero_apply, zero_sub]
      have hmv : ∀ k, (ex31Mat 0 *ᵥ (basisVec (Sum.inl 0)).ofLp) k =
          if k = Sum.inl 0 ∨ k = Sum.inl 1 then 2 else 0 := fun k ↦ by
        let u : Fin 2 ⊕ Fin 6 → ℝ :=
          fun j ↦ if j = Sum.inl 0 ∨ j = Sum.inl 1 then Real.sqrt 2 else 0
        have hdot : u ⬝ᵥ (basisVec (Sum.inl 0)).ofLp = Real.sqrt 2 := by
          rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_six]
          simp [u, basisVec]
        change (Matrix.vecMulVec u u *ᵥ (basisVec (Sum.inl 0)).ofLp) k = _
        rw [vecMulVec_mulVec_apply, hdot]; dsimp [u]; split_ifs <;> simp
      ext k; cases k with
      | inl j => fin_cases j <;> dsimp <;> rw [hmv] <;> simp [basisVec]
      | inr j => fin_cases j <;> dsimp <;> rw [hmv] <;> simp [basisVec]
    · intro i; rw [hg_grad i]
      fin_cases i <;> simp only [inner_neg_left, inner_basisVec_left] <;> simp [basisVec]
  · intro d _ hmin
    let t : ℝ := max 1 (|lcnpObj (ex31Prog lam) 0 d| + 1)
    have hle : lcnpObj (ex31Prog lam) 0 d ≤
        lcnpObj (ex31Prog lam) 0 (t • basisVec (Sum.inl 0)) :=
      hmin (smul_mem_tangentDirCone (by positivity) hmem_e0)
    have hval : lcnpObj (ex31Prog lam) 0 (t • basisVec (Sum.inl 0)) = -2 * t := by
      rw [lcnpObj_apply, inner_smul_right, (ex31Obj_hasGradientAt lam 0).gradient,
        inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left]
      have h1 := inner_basisVec_left (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 6) (basisVec (Sum.inl 0))
      have h2 := inner_basisVec_left (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 6) (basisVec (Sum.inl 0))
      have h3 := inner_basisVec_left (Sum.inr (0 : Fin 6) : Fin 2 ⊕ Fin 6) (basisVec (Sum.inl 0))
      have h4 := inner_basisVec_left (Sum.inr (3 : Fin 6) : Fin 2 ⊕ Fin 6) (basisVec (Sum.inl 0))
      rw [h1, h2, h3, h4]
      simp [basisVec]; ring
    have h1 : 1 ≤ t := le_max_left _ _
    have h2 : |lcnpObj (ex31Prog lam) 0 d| + 1 ≤ t := le_max_right _ _
    linarith [neg_abs_le (lcnpObj (ex31Prog lam) 0 d)]
  · intro hli; exact absurd (hli.injective ((hg_grad 0).trans (hg_grad 1).symm)) (by decide)
  · rintro ⟨α, hstat⟩
    have h0 := congr_arg (fun v : E26 ↦ v (Sum.inl 0)) hstat
    rw [(ex31Obj_hasGradientAt lam 0).gradient, Fin.sum_univ_six] at h0
    simp [hg_grad, basisVec] at h0

/-- Objective `f(x₁, x₂) = (x₁ + x₂ - 1)² + λ ‖(x₁, x₂)‖₀` of Example 3.2 (`(EX9)`). -/
@[expose] noncomputable def ex32Obj (lam : ℝ) (x : E2) : ℝ :=
  (x 0 + x 1 - 1) ^ 2 + lam * ((if x 0 = 0 then 0 else 1) + (if x 1 = 0 then 0 else 1))
/-- Exact CN nonlinear program of Example 3.2 (`(EX9)`). -/
@[expose] noncomputable def ex32Prog (lam : ℝ) : NonlinearProgram E24 (Fin 6) Empty where
  obj z := (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + lam * (z (Sum.inr 0) ^ 2 + z (Sum.inr 2) ^ 2)
  eqCon :=
    ![fun z ↦ (z (Sum.inl 0) + z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1),
      fun z ↦ z (Sum.inl 0) ^ 2 + (z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1),
      fun z ↦ z (Sum.inr 0) ^ 2 - z (Sum.inr 0),
      fun z ↦ (z (Sum.inl 1) + z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3),
      fun z ↦ z (Sum.inl 1) ^ 2 + (z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3),
      fun z ↦ z (Sum.inr 2) ^ 2 - z (Sum.inr 2)]
  ineqCon := Empty.elim
/-- Positive semidefinite Hessian matrix `B(x, y)` for `(EX9)` in Example 3.2. -/
@[expose] noncomputable def ex32Mat (lam : ℝ) (_ : E24) :
    Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  let u : Fin 2 ⊕ Fin 4 → ℝ := fun k ↦ if k = Sum.inl 0 ∨ k = Sum.inl 1 then Real.sqrt 2 else 0
  Matrix.vecMulVec u u +
    Matrix.diagonal fun k ↦ if k = Sum.inr 0 ∨ k = Sum.inr 2 then 2 * lam else 0
private lemma ex32Mat_quad (lam : ℝ) (z d : E24) :
    d.ofLp ⬝ᵥ (ex32Mat lam z *ᵥ d.ofLp) = 2 * (d (Sum.inl 0) + d (Sum.inl 1)) ^ 2 +
      2 * lam * (d (Sum.inr 0) ^ 2 + d (Sum.inr 2) ^ 2) := by
  let u : Fin 2 ⊕ Fin 4 → ℝ := fun k ↦ if k = Sum.inl 0 ∨ k = Sum.inl 1 then Real.sqrt 2 else 0
  have hdot : u ⬝ᵥ d.ofLp = Real.sqrt 2 * (d (Sum.inl 0) + d (Sum.inl 1)) := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_four]; simp [u]; ring
  rw [ex32Mat, add_mulVec, dotProduct_add, dotProduct_vecMulVec_mulVec, hdot, mul_pow,
    Real.sq_sqrt (by norm_num), dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_four]
  simp [Matrix.mulVec_diagonal]; ring
private lemma ex32Obj_hasGradientAt (lam : ℝ) (z : E24) :
    HasGradientAt (ex32Prog lam).obj
      ((2 * (z (Sum.inl 0) + z (Sum.inl 1) - 1)) •
        (basisVec (Sum.inl 0) + basisVec (Sum.inl 1)) +
        (2 * lam * z (Sum.inr 0)) • basisVec (Sum.inr 0) +
        (2 * lam * z (Sum.inr 2)) • basisVec (Sum.inr 2)) z := by
  have hy : HasGradientAt (fun w : E24 ↦ lam * (w (Sum.inr 0) ^ 2 + w (Sum.inr 2) ^ 2))
      ((2 * lam * z (Sum.inr 0)) • basisVec (Sum.inr 0) +
        (2 * lam * z (Sum.inr 2)) • basisVec (Sum.inr 2)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum := (hasGradientAt_add (hasGradientAt_pow (hasGradientAt_coord (Sum.inr 0) z) 2)
      (hasGradientAt_pow (hasGradientAt_coord (Sum.inr 2) z) 2)).hasFDerivAt.const_mul lam
    simpa [Nat.cast_ofNat, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hsum
  simpa [ex32Prog, add_assoc] using hasGradientAt_add (hasGradientAt_inl01_sq z) hy
private lemma ex32_slice_bound {a b c : ℝ}
    (h1 : (a + b - 1) ^ 2 - c = 0) (h2 : a ^ 2 + (b - 1) ^ 2 - c = 0) (h3 : b ^ 2 - b = 0) :
    (if a = 0 then (0 : ℝ) else 1) ≤ b ^ 2 := by
  have hbin : b = 0 ∨ b = 1 :=
    (mul_eq_zero.mp (show b * (b - 1) = 0 by linarith)).imp_right sub_eq_zero.mp
  split_ifs with ha
  · exact sq_nonneg b
  · rcases hbin with hb0 | hb1
    · exfalso; apply ha; subst hb0; linarith
    · simp [hb1]

/-- **Example 3.2 (`(EX9)` is a weak uniform CN form)**: for `λ > 0`, `ex32Prog lam` is a weak
uniform CN form of `(EX9)` with matrix `ex32Mat lam`. -/
theorem example3_2_isWeakUniformCNForm {lam : ℝ} (hlam : 0 < lam) :
    IsWeakUniformCNFormWithOn (ex32Prog lam) univ univ (ex32Obj lam) (ex32Mat lam) := by
  rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def, isCNFormOn_def,
    jointSet_univ_univ]
  refine ⟨⟨convex_univ, convex_univ, inferInstance, ?_, ?_, ?_⟩, convex_univ,
    fun z _ ↦ (ex32Obj_hasGradientAt lam z).differentiableAt,
    fun _ _ ↦ posSemidef_rank1_add_diag _ (fun k ↦ by split_ifs <;> linarith),
    fun z _ d _ ↦ ?_⟩
  · let p : Fin 2 ⊕ Fin 4 → E24 →ₗ[ℝ] ℝ := coordLin
    exact (convexOn_affine_sq (p (Sum.inl 0) + p (Sum.inl 1)) 1).add
      (((convexOn_coord_pow (Sum.inr 0) (by decide)).add
        (convexOn_coord_pow (Sum.inr 2) (by decide))).smul hlam.le)
  · let p : Fin 2 ⊕ Fin 4 → E24 →ₗ[ℝ] ℝ := coordLin
    intro i; fin_cases i
    · exact (convexOn_affine_sq (p (Sum.inl 0) + p (Sum.inr 0)) 1).add
        ((-p (Sum.inr 1)).convexOn convex_univ)
    · exact ((convexOn_coord_pow (Sum.inl 0) (by decide)).add
        (convexOn_affine_sq (p (Sum.inr 0)) 1)).add ((-p (Sum.inr 1)).convexOn convex_univ)
    · exact convexOn_coord_sub (Sum.inr 0) (Sum.inr 0) (by decide)
    · exact (convexOn_affine_sq (p (Sum.inl 1) + p (Sum.inr 2)) 1).add
        ((-p (Sum.inr 3)).convexOn convex_univ)
    · exact ((convexOn_coord_pow (Sum.inl 1) (by decide)).add
        (convexOn_affine_sq (p (Sum.inr 2)) 1)).add ((-p (Sum.inr 3)).convexOn convex_univ)
    · exact convexOn_coord_sub (Sum.inr 2) (Sum.inr 2) (by decide)
  · intro x _
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
      ![if x 0 = 0 then 0 else 1, if x 0 = 0 then 1 else x 0 ^ 2,
        if x 1 = 0 then 0 else 1, if x 1 = 0 then 1 else x 1 ^ 2]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;> dsimp [ex32Prog, y] <;>
        simp only [Fin.isValue, pairEmb_apply_inl, pairEmb_apply_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        split_ifs with h <;> simp [h]
    · dsimp [ex32Obj, ex32Prog, y]; simp
    · intro y' hy'; rw [mem_cnFeasibleSet_iff] at hy'
      have hf : ∀ i : Fin 6, (ex32Prog lam).eqCon i (pairEmb x y') = 0 := hy'.2.2
      have h0 := ex32_slice_bound (by simpa [ex32Prog] using hf 0)
        (by simpa [ex32Prog] using hf 1) (by simpa [ex32Prog] using hf 2)
      have h2 := ex32_slice_bound (by simpa [ex32Prog] using hf 3)
        (by simpa [ex32Prog] using hf 4) (by simpa [ex32Prog] using hf 5)
      dsimp [ex32Obj, ex32Prog]; simp only [pairEmb_apply_inl, pairEmb_apply_inr]; nlinarith
  · rw [(ex32Obj_hasGradientAt lam z).gradient, ex32Mat_quad lam, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left, inner_basisVec_left,
      inner_basisVec_left, inner_basisVec_left, inner_basisVec_left]
    simp only [ex32Prog, PiLp.add_apply, RCLike.conj_to_real]; ring_nf; exact le_rfl
/-- **Example 3.2 (Global optimality for `λ ≥ 1` via Theorem 3.3 while `X(g) ∩ K_c ≠ ∅`)**:
at `(x*, y*) = (0, 0, 0, 1, 0, 1)`, `X(g) ∩ K_c(x*, y*) ≠ ∅` whereas `X(g) ∩ K_w(x*, y*) = ∅`
for `λ ≥ 1`, so `x* = (0, 0)` is globally optimal for `(EX9)`. -/
theorem example3_2_globalOpt {lam : ℝ} (hlam : 1 ≤ lam) :
    let zStar : E24 := pairEmb 0 (WithLp.toLp 2 ![0, 1, 0, 1])
    IsGlobalOptCNP (ex32Prog lam) zStar ∧ IsGlobalOptCNO (ex32Obj lam) 0 ∧
      ¬ Disjoint (cnFeasibleSet (ex32Prog lam) univ univ)
        (linearDescentSet (ex32Prog lam) zStar) := by
  intro zStar; have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hzStar_pt : zStar ∈ cnPointSet (ex32Prog lam) univ univ (ex32Obj lam) := by
    rw [mem_cnPointSet_iff, mem_cnFeasibleSet_iff]
    refine ⟨⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩, by simp [zStar, ex32Obj, ex32Prog]⟩
    fin_cases i <;> simp [zStar, ex32Prog]
  have hgrad_zStar : ∇ (ex32Prog lam).obj zStar =
      (-2 : ℝ) • (basisVec (Sum.inl 0) + basisVec (Sum.inl 1)) := by
    rw [(ex32Obj_hasGradientAt lam zStar).gradient]; simp [zStar]
  have hdisj : Disjoint (cnFeasibleSet (ex32Prog lam) univ univ)
      (weakDescentSet (ex32Prog lam) (ex32Mat lam) zStar) := by
    rw [Set.disjoint_left]; intro z hz hw; rw [mem_cnFeasibleSet_iff] at hz
    rw [mem_weakDescentSet_iff, hgrad_zStar, ex32Mat_quad lam, inner_smul_left, inner_add_left,
      inner_basisVec_left, inner_basisVec_left] at hw
    simp only [PiLp.sub_apply, zStar, pairEmb_apply_inl, pairEmb_apply_inr, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_two, sub_zero, RCLike.conj_to_real] at hw
    have h01 : vecHead (vecTail (![1, 0, 1] : Fin 3 → ℝ)) = 0 := rfl
    rw [h01] at hw
    by_cases hx : z (Sum.inl 0) = 0 ∧ z (Sum.inl 1) = 0
    · rcases hx with ⟨hx0, hx1⟩; rw [hx0, hx1] at hw
      nlinarith [sq_nonneg (z (Sum.inr 0)), sq_nonneg (z (Sum.inr 2))]
    · have h0 := ex32_slice_bound (by simpa [ex32Prog] using hz.2.2 0)
        (by simpa [ex32Prog] using hz.2.2 1) (by simpa [ex32Prog] using hz.2.2 2)
      have h2 := ex32_slice_bound (by simpa [ex32Prog] using hz.2.2 3)
        (by simpa [ex32Prog] using hz.2.2 4) (by simpa [ex32Prog] using hz.2.2 5)
      have hy_ge : 1 ≤ z (Sum.inr 0) ^ 2 + z (Sum.inr 2) ^ 2 := by
        by_cases hx0 : z (Sum.inl 0) = 0
        · have hx1 : z (Sum.inl 1) ≠ 0 := fun h ↦ hx ⟨hx0, h⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1] at h2
          nlinarith [sq_nonneg (z (Sum.inr 0))]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0] at h0
          nlinarith [sq_nonneg (z (Sum.inr 2))]
      nlinarith [sq_nonneg (z (Sum.inl 0) + z (Sum.inl 1) - 1)]
  obtain ⟨hcnp, hcno⟩ := theorem3_3 (example3_2_isWeakUniformCNForm hlam_pos) hzStar_pt hdisj
  refine ⟨hcnp, hcno, fun hdisj_c ↦ ?_⟩
  let z' : E24 := pairEmb (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 1, 0, 1])
  have hz'_feas : z' ∈ cnFeasibleSet (ex32Prog lam) univ univ := by
    rw [mem_cnFeasibleSet_iff]; refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [z', ex32Prog]
  have hz'_kc : z' ∈ linearDescentSet (ex32Prog lam) zStar := by
    rw [mem_linearDescentSet_iff, hgrad_zStar, inner_smul_left, inner_add_left,
      inner_basisVec_left, inner_basisVec_left]; simp [z', zStar]
  exact Set.disjoint_left.mp hdisj_c hz'_feas hz'_kc
end Examples
end Papers.arxiv_2202_07316
