module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multidimensional Euclidean and Radial Vector Calculus

Multidimensional Euclidean differential operators (`euclideanGrad`, `euclideanDiv`,
`euclideanLaplacian`, `convectiveDeriv`, `crossProd3`, `euclideanCurl3`), origin-global $C^1$
calculus of radially symmetric vector fields $\mathbf{V}(\mathbf{x}) = F(\|\mathbf{x}\|)\mathbf{x}$,
electrostatic radial potential, and principal $2 \times 2$ velocity-Jacobian minor identities for
Olga S. Rozanova, *On the behavior of multidimensional radially symmetric solutions of the repulsive
Euler-Poisson equations* (`arXiv:2201.11099v2`).

## Main declarations

- Differential operators: `euclideanGrad`, `euclideanDiv`, `euclideanLaplacian`,
  `convectiveDeriv`, `crossProd3`, `euclideanCurl3`.
- Radial fields and calculus: `radialField`, `radialDivProfile`, `radialDensityProfile`,
  `hasFDerivAt_radialField_zero`, `hasFDerivAt_radialField_of_ne_zero`,
  `contDiff_radialField_of_contDiffOn`, `euclideanDiv_radialField`,
  `convectiveDeriv_radialField`, `euclideanCurl3_radialField`,
  `eq_zero_of_euclideanDiv_radialField_eq_zero`,
  `radialField_eq_zero_of_euclideanDiv_eq_zero`, `radialPotential`,
  `euclideanGrad_radialPotential`, `euclideanLaplacian_radialPotential`,
  `euclideanLaplacian_radialPotential_eq_density_sub_one`, `velMinorPair`, `velMinorSum`,
  `velMinorSum_radialField`, `two_mul_velMinorSum_radialField`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 1 radial Ansätze
(`\eqref{sol_form}`, `\eqref{n}`, lines 167–199) and Section 3 Jacobian minor identities
(`\eqref{DJ}`, `\eqref{2J}`, lines 466–485).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2201_11099

public noncomputable section

open Filter Interval Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix
/-! ### Multidimensional Euclidean Differential Operators -/
section DifferentialOperators
private lemma eq_sum_ofLp_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1 := by ext j; simp [Pi.single_apply]
/-- Euclidean gradient $\nabla \Phi(\mathbf{x}) \in \mathbb{R}^d$ on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanGrad {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ fderiv ℝ Φ x (EuclideanSpace.single i 1))
theorem euclideanGrad_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad Φ x = WithLp.toLp 2 (fun i ↦ fderiv ℝ Φ x (EuclideanSpace.single i 1)) := by rfl
@[simp, grind =] theorem euclideanGrad_ofLp {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (euclideanGrad Φ x).ofLp i = fderiv ℝ Φ x (EuclideanSpace.single i 1) := by rfl
@[simp] theorem euclideanGrad_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (fun _ ↦ c) x = 0 := by ext i; simp
@[simp, grind =] theorem euclideanGrad_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by ext i; simp
@[simp, grind =] theorem euclideanGrad_neg {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (-Φ) x = -euclideanGrad Φ x := by ext i; simp [fderiv_neg]
@[simp] theorem euclideanGrad_fun_neg {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (fun y ↦ -Φ y) x = -euclideanGrad Φ x := euclideanGrad_neg Φ x
@[simp, grind =] theorem euclideanGrad_const_smul {d : ℕ} (c : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (c • Φ) x = c • euclideanGrad Φ x := by ext i; simp [fderiv_const_smul_field]
/-- Linearity of `euclideanGrad` under addition. -/
theorem euclideanGrad_add {d : ℕ} {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ Φ₁ x)
    (h₂ : DifferentiableAt ℝ Φ₂ x) :
    euclideanGrad (Φ₁ + Φ₂) x = euclideanGrad Φ₁ x + euclideanGrad Φ₂ x := by
  ext i; simp [fderiv_add h₁ h₂]
/-- Linearity of `euclideanGrad` under subtraction. -/
theorem euclideanGrad_sub {d : ℕ} {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ Φ₁ x)
    (h₂ : DifferentiableAt ℝ Φ₂ x) :
    euclideanGrad (Φ₁ - Φ₂) x = euclideanGrad Φ₁ x - euclideanGrad Φ₂ x := by
  ext i; simp [fderiv_sub h₁ h₂]
/-- Inner product with $\nabla \Phi(\mathbf{x})$ equals $D\Phi(\mathbf{x})[\mathbf{v}]$. -/
theorem inner_euclideanGrad {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : inner ℝ (euclideanGrad Φ x) v = fderiv ℝ Φ x v := by
  conv_rhs => rw [eq_sum_ofLp_single v]
  simp [PiLp.inner_apply, map_sum]
/-- Euclidean divergence $\mathrm{div}\,\mathbf{W}(\mathbf{x}) = \sum_{i=1}^d \partial_{x_i} W_i$
on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanDiv {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ W x (EuclideanSpace.single i 1)).ofLp i
theorem euclideanDiv_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv W x = ∑ i : Fin d, (fderiv ℝ W x (EuclideanSpace.single i 1)).ofLp i := by rfl
@[simp] theorem euclideanDiv_const {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun _ ↦ c) x = 0 := by simp [euclideanDiv_def]
@[simp, grind =] theorem euclideanDiv_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [euclideanDiv_def]
@[simp, grind =] theorem euclideanDiv_neg {d : ℕ}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (-W) x = -euclideanDiv W x := by
  simp [euclideanDiv_def, fderiv_neg, Finset.sum_neg_distrib]
@[simp] theorem euclideanDiv_fun_neg {d : ℕ}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun y ↦ -W y) x = -euclideanDiv W x := euclideanDiv_neg W x
@[simp, grind =] theorem euclideanDiv_const_smul {d : ℕ} (c : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (c • W) x = c * euclideanDiv W x := by
  simp [euclideanDiv_def, fderiv_const_smul_field, Finset.mul_sum]
@[simp, grind =] theorem euclideanDiv_id {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv id x = (d : ℝ) := by simp [euclideanDiv_def]
/-- Linearity of `euclideanDiv` under addition. -/
theorem euclideanDiv_add {d : ℕ} {W₁ W₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ W₁ x)
    (h₂ : DifferentiableAt ℝ W₂ x) :
    euclideanDiv (W₁ + W₂) x = euclideanDiv W₁ x + euclideanDiv W₂ x := by
  simp [euclideanDiv_def, fderiv_add h₁ h₂, Finset.sum_add_distrib]
/-- Linearity of `euclideanDiv` under subtraction. -/
theorem euclideanDiv_sub {d : ℕ} {W₁ W₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : DifferentiableAt ℝ W₁ x)
    (h₂ : DifferentiableAt ℝ W₂ x) :
    euclideanDiv (W₁ - W₂) x = euclideanDiv W₁ x - euclideanDiv W₂ x := by
  simp [euclideanDiv_def, fderiv_sub h₁ h₂, Finset.sum_sub_distrib]
/-- Product rule $\mathrm{div}(\varphi \mathbf{W}) = \langle \nabla\varphi, \mathbf{W} \rangle +
\varphi\,\mathrm{div}\,\mathbf{W}$. -/
theorem euclideanDiv_smul {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hW : DifferentiableAt ℝ W x) :
    euclideanDiv (fun y ↦ φ y • W y) x =
      inner ℝ (euclideanGrad φ x) (W x) + φ x * euclideanDiv W x := by
  have hf : fderiv ℝ (fun y ↦ φ y • W y) x =
      φ x • fderiv ℝ W x + (fderiv ℝ φ x).smulRight (W x) :=
    (hφ.hasFDerivAt.smul hW.hasFDerivAt).fderiv
  rw [euclideanDiv_def, hf, euclideanDiv_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, PiLp.inner_apply,
    euclideanGrad_ofLp, RCLike.inner_apply, conj_trivial]
  have hcomm : (∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i 1) * (W x).ofLp i) =
      ∑ i : Fin d, (W x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith
/-- Euclidean Laplacian $\Delta \Phi(\mathbf{x}) = \mathrm{div}(\nabla \Phi)(\mathbf{x})$. -/
def euclideanLaplacian {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := euclideanDiv (euclideanGrad Φ) x
theorem euclideanLaplacian_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian Φ x = euclideanDiv (euclideanGrad Φ) x := by rfl
@[simp] theorem euclideanLaplacian_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun _ ↦ c) x = 0 := by
  rw [euclideanLaplacian_def,
    show euclideanGrad (fun _ ↦ c) = 0 from funext (euclideanGrad_const c), euclideanDiv_zero]
@[simp, grind =] theorem euclideanLaplacian_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := euclideanLaplacian_const 0 x
@[simp, grind =] theorem euclideanLaplacian_neg {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (-Φ) x = -euclideanLaplacian Φ x := by
  rw [euclideanLaplacian_def, show euclideanGrad (-Φ) = -euclideanGrad Φ from
    funext (euclideanGrad_neg Φ), euclideanDiv_neg, euclideanLaplacian_def]
@[simp, grind =] theorem euclideanLaplacian_const_smul {d : ℕ} (c : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (c • Φ) x = c * euclideanLaplacian Φ x := by
  rw [euclideanLaplacian_def, show euclideanGrad (c • Φ) = c • euclideanGrad Φ from
    funext (euclideanGrad_const_smul c Φ), euclideanDiv_const_smul, euclideanLaplacian_def]
/-- Self-advection $(\mathbf{V} \cdot \nabla)\mathbf{V}(\mathbf{x}) =
D\mathbf{V}(\mathbf{x})[\mathbf{V}(\mathbf{x})]$. -/
def convectiveDeriv {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := fderiv ℝ V x (V x)
theorem convectiveDeriv_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : convectiveDeriv V x = fderiv ℝ V x (V x) := by rfl
@[simp] theorem convectiveDeriv_const {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv (fun _ ↦ c) x = 0 := by simp [convectiveDeriv_def]
@[simp, grind =] theorem convectiveDeriv_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [convectiveDeriv_def]
@[simp, grind =] theorem convectiveDeriv_neg {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv (-V) x = convectiveDeriv V x := by simp [convectiveDeriv_def, fderiv_neg]
@[simp, grind =] theorem convectiveDeriv_const_smul {d : ℕ} (c : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv (c • V) x = (c ^ 2) • convectiveDeriv V x := by
  simp [convectiveDeriv_def, fderiv_const_smul_field, sq, mul_smul]
@[simp, grind =] theorem convectiveDeriv_id {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv id x = x := by simp [convectiveDeriv_def]
/-- Coordinate expansion $((\mathbf{V}\cdot\nabla)\mathbf{V})_i =
\sum_{j=1}^d V_j \partial_{x_j} V_i$. -/
theorem convectiveDeriv_ofLp {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (convectiveDeriv V x).ofLp i =
      ∑ j : Fin d, (V x).ofLp j * (fderiv ℝ V x (EuclideanSpace.single j 1)).ofLp i := by
  rw [convectiveDeriv_def]; conv_lhs => rw [eq_sum_ofLp_single (V x)]; simp [map_sum]
/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def crossProd3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
theorem crossProd3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := by rfl
@[simp, grind =] theorem crossProd3_ofLp_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossProd3 u v).ofLp 0 = u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1 := by rfl
@[simp, grind =] theorem crossProd3_ofLp_one (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossProd3 u v).ofLp 1 = u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2 := by rfl
@[simp, grind =] theorem crossProd3_ofLp_two (u v : EuclideanSpace ℝ (Fin 3)) :
    (crossProd3 u v).ofLp 2 = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rfl
@[simp, grind =] theorem crossProd3_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 0 v = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem crossProd3_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 u 0 = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem crossProd3_self (v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 v v = 0 := by ext i; fin_cases i <;> simp [mul_comm]
theorem crossProd3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 u v = -crossProd3 v u := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem crossProd3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 (u₁ + u₂) v = crossProd3 u₁ v + crossProd3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem crossProd3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 u (v₁ + v₂) = crossProd3 u v₁ + crossProd3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem crossProd3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 (c • u) v = c • crossProd3 u v := by ext i; fin_cases i <;> simp <;> ring
@[simp, grind =] theorem crossProd3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 u (c • v) = c • crossProd3 u v := by ext i; fin_cases i <;> simp <;> ring
/-- Three-dimensional curl ($\mathrm{rot}\,\mathbf{W}$) on `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanCurl3 (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 2 -
      (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 1,
    (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 0 -
      (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 2,
    (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 1 -
      (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 0]
theorem euclideanCurl3_def (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 W x = WithLp.toLp 2 ![
      (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 2 -
        (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 1,
      (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 0 -
        (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 2,
      (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 1 -
        (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 0] := by rfl
@[simp, grind =] theorem euclideanCurl3_ofLp_zero
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCurl3 W x).ofLp 0 =
      (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 2 -
        (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 1 := by rfl
@[simp, grind =] theorem euclideanCurl3_ofLp_one
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCurl3 W x).ofLp 1 =
      (fderiv ℝ W x (EuclideanSpace.single 2 1)).ofLp 0 -
        (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 2 := by rfl
@[simp, grind =] theorem euclideanCurl3_ofLp_two
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (euclideanCurl3 W x).ofLp 2 =
      (fderiv ℝ W x (EuclideanSpace.single 0 1)).ofLp 1 -
        (fderiv ℝ W x (EuclideanSpace.single 1 1)).ofLp 0 := by rfl
@[simp] theorem euclideanCurl3_const (c x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 (fun _ ↦ c) x = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclideanCurl3_zero (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem euclideanCurl3_neg
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 (-W) x = -euclideanCurl3 W x := by
  ext i; fin_cases i <;> simp [fderiv_neg] <;> ring
@[simp, grind =] theorem euclideanCurl3_const_smul (c : ℝ)
    (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 (c • W) x = c • euclideanCurl3 W x := by
  ext i; fin_cases i <;> simp [fderiv_const_smul_field] <;> ring
/-- Linearity of `euclideanCurl3` under addition. -/
theorem euclideanCurl3_add {W₁ W₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h₁ : DifferentiableAt ℝ W₁ x)
    (h₂ : DifferentiableAt ℝ W₂ x) :
    euclideanCurl3 (W₁ + W₂) x = euclideanCurl3 W₁ x + euclideanCurl3 W₂ x := by
  ext i; fin_cases i <;> simp [fderiv_add h₁ h₂] <;> ring
/-- Linearity of `euclideanCurl3` under subtraction. -/
theorem euclideanCurl3_sub {W₁ W₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h₁ : DifferentiableAt ℝ W₁ x)
    (h₂ : DifferentiableAt ℝ W₂ x) :
    euclideanCurl3 (W₁ - W₂) x = euclideanCurl3 W₁ x - euclideanCurl3 W₂ x := by
  ext i; fin_cases i <;> simp [fderiv_sub h₁ h₂] <;> ring
end DifferentialOperators

/-! ### Radially Symmetric Vector Fields and Origin-Global $C^1$ Calculus -/
section RadialFieldCalculus
/-- Radially symmetric vector field $\mathbf{V}(\mathbf{x}) = F(\|\mathbf{x}\|)\mathbf{x}$. -/
def radialField {d : ℕ} (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := F ‖x‖ • x
theorem radialField_def {d : ℕ} (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialField F x = F ‖x‖ • x := by rfl
@[simp, grind =] theorem radialField_zero_pt {d : ℕ} (F : ℝ → ℝ) :
    radialField F (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [radialField_def]
@[simp] theorem radialField_zero_profile {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialField (fun _ ↦ (0 : ℝ)) x = 0 := by simp [radialField_def]
@[simp, grind =] theorem radialField_ofLp {d : ℕ} (F : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : (radialField F x).ofLp i = F ‖x‖ * x.ofLp i := by rfl
@[simp] theorem crossProd3_radialField (F Q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    crossProd3 (radialField F x) (radialField Q x) = 0 := by simp [radialField_def]
/-- Radial divergence profile $\lambda(r) = d G(r) + r G'(r)$ on $[0, \infty)$. -/
def radialDivProfile (d : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ :=
  (d : ℝ) * G r + r * derivWithin G (Ici 0) r
theorem radialDivProfile_def (d : ℕ) (G : ℝ → ℝ) (r : ℝ) :
    radialDivProfile d G r = (d : ℝ) * G r + r * derivWithin G (Ici 0) r := by rfl
@[simp, grind =] theorem radialDivProfile_at_zero (d : ℕ) (G : ℝ → ℝ) :
    radialDivProfile d G 0 = (d : ℝ) * G 0 := by simp [radialDivProfile_def]
/-- Radial electron density profile $n(r) = 1 - (d G(r) + r G'(r))$ on $[0, \infty)$. -/
def radialDensityProfile (d : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ := 1 - radialDivProfile d G r
theorem radialDensityProfile_def (d : ℕ) (G : ℝ → ℝ) (r : ℝ) :
    radialDensityProfile d G r = 1 - radialDivProfile d G r := by rfl
@[simp, grind =] theorem radialDensityProfile_at_zero (d : ℕ) (G : ℝ → ℝ) :
    radialDensityProfile d G 0 = 1 - (d : ℝ) * G 0 := by simp [radialDensityProfile_def]
private lemma sum_ofLp_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
private lemma hasFDerivAt_norm_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show ((fun t : ℝ ↦ √t) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) =
      fun y ↦ ‖y‖ from funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg x),
    smul_eq_mul, two_smul]; field_simp [hnx]; ring
/-- At the origin, any profile $F$ continuous from the right at $0$ induces a
Fréchet-differentiable radial field `radialField F` with derivative $F(0) I$. -/
theorem hasFDerivAt_radialField_zero {d : ℕ} {F : ℝ → ℝ}
    (hF : ContinuousWithinAt F (Ici 0) 0) :
    HasFDerivAt (radialField (d := d) F)
      (F 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm_tendsto :
      Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_norm_zero (Eventually.of_forall norm_nonneg)
  have hlim : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖F ‖h‖ - F 0‖) (𝓝 0) (𝓝 0) := by
    simpa using ((hF.tendsto.comp hnorm_tendsto).sub_const (F 0)).norm
  filter_upwards [(tendsto_order.1 hlim).2 c hc] with h hh
  have hsub : F ‖h‖ • h - F ‖(0 : EuclideanSpace ℝ (Fin d))‖ • (0 : EuclideanSpace ℝ (Fin d)) -
      (F 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) h = (F ‖h‖ - F 0) • h := by
    simp [sub_smul]
  rw [zero_add, radialField_def, radialField_def, hsub, norm_smul]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
/-- Away from the origin ($\mathbf{x} \ne 0$), if $F$ has right-half-line derivative $F'$ at
$\|\mathbf{x}\|$, then `radialField F` has Fréchet derivative
$\mathbf{v} \mapsto F(\|\mathbf{x}\|)\mathbf{v} + \frac{F'}{\|\mathbf{x}\|}
\langle \mathbf{x}, \mathbf{v} \rangle \mathbf{x}$. -/
theorem hasFDerivAt_radialField_of_ne_zero {d : ℕ} {F : ℝ → ℝ} {F' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hF : HasDerivWithinAt F F' (Ici 0) ‖x‖) :
    HasFDerivAt (radialField F)
      (F ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (F' / ‖x‖) • (innerSL ℝ x).smulRight x) x := by
  have hF' : HasDerivAt F F' ‖x‖ := hF.hasDerivAt (Ici_mem_nhds (norm_pos_iff.mpr hx))
  have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ F ‖y‖)
      (F' • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hF'.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)
  refine (hsc.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v i; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, id_eq, div_eq_mul_inv]; ring
private def radialRankOneCLM {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • (innerSL ℝ x).smulRight x
private lemma opNorm_radialRankOneCLM_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖radialRankOneCLM x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
  by_cases hx : x = 0
  · simp [radialRankOneCLM, hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    calc ‖radialRankOneCLM x v‖
        = ‖x‖⁻¹ * (|inner ℝ x v| * ‖x‖) := by simp [radialRankOneCLM, norm_smul]
      _ = |inner ℝ x v| := by field_simp [hnx]
      _ ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
private lemma continuous_smulRight_innerSL {d : ℕ} :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (innerSL ℝ x).smulRight x) := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨min 1 (ε / (2 * ‖x‖ + 2)), lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : ‖y - x‖ < ε / (2 * ‖x‖ + 2) := lt_of_lt_of_le hy (min_le_right _ _)
  have hynorm : ‖y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le y x]
  have hop : ‖(innerSL ℝ y).smulRight y - (innerSL ℝ x).smulRight x‖ ≤
      (‖y‖ + ‖x‖) * ‖y - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hsplit : ((innerSL ℝ y).smulRight y - (innerSL ℝ x).smulRight x) v =
        (inner ℝ (y - x) v) • y + (inner ℝ x v) • (y - x) := by
      simp [inner_sub_left, sub_smul, smul_sub]
    rw [hsplit]
    calc ‖(inner ℝ (y - x) v) • y + (inner ℝ x v) • (y - x)‖
        ≤ ‖(inner ℝ (y - x) v) • y‖ + ‖(inner ℝ x v) • (y - x)‖ := norm_add_le _ _
      _ = |inner ℝ (y - x) v| * ‖y‖ + |inner ℝ x v| * ‖y - x‖ := by simp [norm_smul]
      _ ≤ (‖y - x‖ * ‖v‖) * ‖y‖ + (‖x‖ * ‖v‖) * ‖y - x‖ := by
          gcongr; exacts [abs_real_inner_le_norm (y - x) v, abs_real_inner_le_norm x v]
      _ = (‖y‖ + ‖x‖) * ‖y - x‖ * ‖v‖ := by ring
  have hlt : (2 * ‖x‖ + 2) * ‖y - x‖ < ε := by
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖x‖ + 2), mul_comm] at hyε
  exact hop.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt hlt
private lemma continuous_radialRankOneCLM {d : ℕ} :
    Continuous (radialRankOneCLM (d := d)) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩; rw [dist_zero_right] at hy
    simpa [radialRankOneCLM, dist_eq_norm] using (opNorm_radialRankOneCLM_le y).trans_lt hy
  · exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul
      continuous_smulRight_innerSL.continuousAt
private lemma fderiv_radialField_eq {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialField F) x =
      F ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        derivWithin F (Ici 0) ‖x‖ • radialRankOneCLM x := by
  by_cases hx : x = 0
  · subst hx
    have h0 := (hasFDerivAt_radialField_zero (d := d)
      (hF.continuousOn.continuousWithinAt self_mem_Ici)).fderiv
    simp [h0, radialRankOneCLM]
  · have hdiff := (hF.differentiableOn one_ne_zero) ‖x‖ (norm_nonneg x)
    rw [(hasFDerivAt_radialField_of_ne_zero hx hdiff.hasDerivWithinAt).fderiv]
    ext v i; simp [radialRankOneCLM, div_eq_mul_inv, mul_assoc]
private lemma radialField_partial_ofLp {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (fderiv ℝ (radialField F) x (EuclideanSpace.single j 1)).ofLp i =
      F ‖x‖ * (if i = j then 1 else 0) +
        derivWithin F (Ici 0) ‖x‖ * ‖x‖⁻¹ * x.ofLp i * x.ofLp j := by
  rw [fderiv_radialField_eq hF x]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, radialRankOneCLM,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, RCLike.conj_to_real, one_mul]
  by_cases hij : i = j
  · subst hij; simp [mul_assoc]
  · simp [hij, mul_assoc, mul_comm, mul_left_comm]
/-- If $F \in C^1([0, \infty))$, then `radialField F` is globally $C^1$ on $\mathbb{R}^d$
(including across the origin). -/
theorem contDiff_radialField_of_contDiffOn {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) : ContDiff ℝ 1 (radialField (d := d) F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      exact (hasFDerivAt_radialField_zero
        (hF.continuousOn.continuousWithinAt self_mem_Ici)).differentiableAt
    · exact (hasFDerivAt_radialField_of_ne_zero hx
        ((hF.differentiableOn one_ne_zero) ‖x‖ (norm_nonneg x)).hasDerivWithinAt).differentiableAt
  · have hF_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ F ‖x‖) :=
      hF.continuousOn.comp_continuous continuous_norm norm_nonneg
    have hF'_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ derivWithin F (Ici 0) ‖x‖) :=
      (hF.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
        continuous_norm norm_nonneg
    rw [show fderiv ℝ (radialField (d := d) F) =
        fun x ↦ F ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          derivWithin F (Ici 0) ‖x‖ • radialRankOneCLM x from
      funext (fderiv_radialField_eq hF)]
    exact (hF_cont.smul continuous_const).add (hF'_cont.smul continuous_radialRankOneCLM)
/-- For $G \in C^1([0, \infty))$, $\mathrm{div}(G(\|\mathbf{x}\|)\mathbf{x}) =
d G(\|\mathbf{x}\|) + \|\mathbf{x}\| G'(\|\mathbf{x}\|)$ for every $\mathbf{x} \in \mathbb{R}^d$
(including $\mathbf{x} = 0$). -/
theorem euclideanDiv_radialField {d : ℕ} {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (radialField G) x = radialDivProfile d G ‖x‖ := by
  rw [euclideanDiv_def, radialDivProfile_def]
  have hsum : (∑ i : Fin d,
      (fderiv ℝ (radialField G) x (EuclideanSpace.single i 1)).ofLp i) =
      ∑ i : Fin d, (G ‖x‖ + derivWithin G (Ici 0) ‖x‖ * ‖x‖⁻¹ * (x.ofLp i) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [radialField_partial_ofLp hG x i i]; simp [sq, mul_assoc]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_ofLp_sq]
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; field_simp [hnx]
/-- For $F \in C^1([0, \infty))$, the self-advection of $\mathbf{V}(\mathbf{x}) =
F(\|\mathbf{x}\|)\mathbf{x}$ equals $(F(\|\mathbf{x}\|)^2 + \|\mathbf{x}\| F(\|\mathbf{x}\|)
F'(\|\mathbf{x}\|))\mathbf{x}$ for all $\mathbf{x} \in \mathbb{R}^d$ (including
$\mathbf{x} = 0$). -/
theorem convectiveDeriv_radialField {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    convectiveDeriv (radialField F) x =
      (F ‖x‖ ^ 2 + ‖x‖ * F ‖x‖ * derivWithin F (Ici 0) ‖x‖) • x := by
  rw [convectiveDeriv_def, fderiv_radialField_eq hF x]
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; ext i
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, radialRankOneCLM,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, radialField_def,
      real_inner_smul_right, real_inner_self_eq_norm_sq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hnx]
/-- Every $C^1([0, \infty))$ radial vector field in $\mathbb{R}^3$ is curl-free everywhere. -/
theorem euclideanCurl3_radialField {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ici 0)) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurl3 (radialField G) x = 0 := by
  ext i; fin_cases i <;> simp [radialField_partial_ofLp hG] <;> ring
private def radialRayPt {d : ℕ} (hd : 1 ≤ d) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  r • EuclideanSpace.single ⟨0, by omega⟩ 1
private lemma norm_radialRayPt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    ‖radialRayPt hd r‖ = r := by simp [radialRayPt, norm_smul, abs_of_nonneg hr]
/-- In dimension $d \ge 1$, a $C^1([0, \infty))$ radial field with vanishing divergence everywhere
has zero profile on $[0, \infty)$. -/
theorem eq_zero_of_euclideanDiv_radialField_eq_zero_of_le {d : ℕ} (hd : 1 ≤ d) {Q : ℝ → ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Ici 0))
    (hdiv : ∀ x : EuclideanSpace ℝ (Fin d), euclideanDiv (radialField Q) x = 0)
    {r : ℝ} (hr : 0 ≤ r) : Q r = 0 := by
  have hprof : ∀ s ≥ 0, radialDivProfile d Q s = 0 := fun s hs ↦ by
    have h := hdiv (radialRayPt hd s)
    rwa [euclideanDiv_radialField hQ, norm_radialRayPt hd hs] at h
  by_cases hr0 : r = 0
  · subst hr0; have h0 := hprof 0 le_rfl; rw [radialDivProfile_at_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hderiv0 : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ u ^ d * Q u) 0 (Ici 0) s := fun s hs ↦ by
      have hpow : HasDerivWithinAt (fun u : ℝ ↦ u ^ d) ((d : ℝ) * s ^ (d - 1)) (Ici 0) s :=
        (hasDerivAt_pow d s).hasDerivWithinAt
      have hmul := hpow.mul ((hQ.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
      have hpow_eq : s ^ d = s ^ (d - 1) * s := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      have hval : (d : ℝ) * s ^ (d - 1) * Q s + s ^ d * derivWithin Q (Ici 0) s = 0 := by
        rw [hpow_eq]; calc
          (d : ℝ) * s ^ (d - 1) * Q s + s ^ (d - 1) * s * derivWithin Q (Ici 0) s
            = s ^ (d - 1) * radialDivProfile d Q s := by rw [radialDivProfile_def]; ring
          _ = 0 := by rw [hprof s hs, mul_zero]
      rwa [hval] at hmul
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ici (0 : ℝ))
      (fun s hs ↦ (hderiv0 s hs).differentiableWithinAt)
      (fun s hs ↦ by
        simpa using (hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
      self_mem_Ici hr
    have hrpow : r ^ d * Q r = 0 := hconst.symm.trans (by rw [zero_pow (by omega), zero_mul])
    exact (mul_eq_zero.mp hrpow).resolve_left (pow_ne_zero d hrpos.ne')
/-- Three-dimensional magnetic vanishing: $\mathrm{div}(Q(\|\mathbf{x}\|)\mathbf{x}) = 0$ on
$\mathbb{R}^3$ for $Q \in C^1([0, \infty))$ forces $Q(r) = 0$ for all $r \ge 0$. -/
theorem eq_zero_of_euclideanDiv_radialField_eq_zero {Q : ℝ → ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Ici 0))
    (hdiv : ∀ x : EuclideanSpace ℝ (Fin 3), euclideanDiv (radialField Q) x = 0)
    {r : ℝ} (hr : 0 ≤ r) : Q r = 0 :=
  eq_zero_of_euclideanDiv_radialField_eq_zero_of_le (by decide) hQ hdiv hr
/-- A divergence-free $C^1([0, \infty))$ radial magnetic field on $\mathbb{R}^3$ vanishes
identically. -/
theorem radialField_eq_zero_of_euclideanDiv_eq_zero {Q : ℝ → ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Ici 0))
    (hdiv : ∀ x : EuclideanSpace ℝ (Fin 3), euclideanDiv (radialField Q) x = 0) :
    radialField (d := 3) Q = 0 := by
  ext x i
  simp [radialField_def, eq_zero_of_euclideanDiv_radialField_eq_zero hQ hdiv (norm_nonneg x)]
/-! ### Radial Electrostatic Potential -/
/-- Radial electrostatic potential $\Phi(\mathbf{x}) = -\int_0^{\|\mathbf{x}\|} s G(s)\,ds$. -/
def radialPotential {d : ℕ} (G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∫ s in (0 : ℝ)..‖x‖, s * G s
theorem radialPotential_def {d : ℕ} (G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialPotential G x = -∫ s in (0 : ℝ)..‖x‖, s * G s := by rfl
@[simp, grind =] theorem radialPotential_zero_pt {d : ℕ} (G : ℝ → ℝ) :
    radialPotential G (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [radialPotential_def]
private lemma radialPotential_eq_ext {d : ℕ} (G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialPotential G x = -∫ s in (0 : ℝ)..‖x‖, s * G (max s 0) := by
  rw [radialPotential_def, neg_inj]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (norm_nonneg x)] at hs; rw [max_eq_left hs.1]
/-- For $G$ continuous on $[0, \infty)$, `radialPotential G` is Fréchet-differentiable everywhere
with derivative $-\langle G(\|\mathbf{x}\|)\mathbf{x}, \cdot \rangle$. -/
theorem hasFDerivAt_radialPotential {d : ℕ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialPotential G) (innerSL ℝ (-radialField G x)) x := by
  let g : ℝ → ℝ := fun s ↦ s * G (max s 0)
  have hg_cont : Continuous g :=
    continuous_id.mul (hG.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0)
  let φ : ℝ → ℝ := fun u ↦ -∫ s in (0 : ℝ)..u, g s
  rw [show radialPotential (d := d) G = fun y ↦ φ ‖y‖ from funext (radialPotential_eq_ext G)]
  by_cases hx : x = 0
  · subst hx
    have hφ0 : HasDerivAt φ 0 0 := by
      simpa [φ, g] using (hg_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.fun_neg
    rw [radialField_zero_pt, neg_zero, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have ho : (fun u : ℝ ↦ φ u - φ 0) =o[𝓝 0] (fun u : ℝ ↦ u) := by
      simpa [hasDerivAt_iff_isLittleO_nhds_zero] using hφ0
    have hcomp : (fun h : EuclideanSpace ℝ (Fin d) ↦ φ ‖h‖ - φ 0) =o[𝓝 0]
        (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖) := ho.comp_tendsto tendsto_norm_zero
    simpa using hcomp.trans_isBigO (Asymptotics.isBigO_norm_left.mpr (Asymptotics.isBigO_refl _ _))
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hφx : HasDerivAt φ (-(‖x‖ * G ‖x‖)) ‖x‖ := by
      simpa [φ, g, max_eq_left (norm_nonneg x)] using
        (hg_cont.integral_hasStrictDerivAt 0 ‖x‖).hasDerivAt.fun_neg
    refine (hφx.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, radialField_def, inner_neg_left,
      real_inner_smul_left, smul_eq_mul]; field_simp [hnx]
/-- For $G$ continuous on $[0, \infty)$,
$\nabla(\text{`radialPotential G`}) = -\text{`radialField G`}$ everywhere on $\mathbb{R}^d$. -/
theorem euclideanGrad_radialPotential {d : ℕ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanGrad (radialPotential G) x = -radialField G x := by
  ext i; rw [euclideanGrad_ofLp, (hasFDerivAt_radialPotential hG x).fderiv]
  simp [EuclideanSpace.inner_single_right]
/-- For $G \in C^1([0, \infty))$, `radialPotential G` belongs to $C^2(\mathbb{R}^d)$. -/
theorem contDiff_two_radialPotential {d : ℕ} {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (Ici 0)) :
    ContDiff ℝ 2 (radialPotential (d := d) G) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_radialPotential hG.continuousOn x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (radialPotential (d := d) G) =
      fun x ↦ (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _) (-radialField G x) from
    funext fun x ↦ (hasFDerivAt_radialPotential hG.continuousOn x).fderiv]
  exact (innerSL ℝ).contDiff.comp (contDiff_radialField_of_contDiffOn hG).neg
/-- For $G \in C^1([0, \infty))$, $\Delta(\text{`radialPotential G`})(\mathbf{x}) =
-\text{`radialDivProfile d G`} \|\mathbf{x}\|$. -/
theorem euclideanLaplacian_radialPotential {d : ℕ} {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (radialPotential G) x = -radialDivProfile d G ‖x‖ := by
  rw [euclideanLaplacian_def,
    show euclideanGrad (radialPotential (d := d) G) = -radialField G from
      funext (euclideanGrad_radialPotential hG.continuousOn),
    euclideanDiv_neg, euclideanDiv_radialField hG]
/-- Poisson equation $\Delta \Phi(\mathbf{x}) = n(\|\mathbf{x}\|) - 1$ for `radialPotential G`. -/
theorem euclideanLaplacian_radialPotential_eq_density_sub_one {d : ℕ} {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (radialPotential G) x = radialDensityProfile d G ‖x‖ - 1 := by
  rw [euclideanLaplacian_radialPotential hG, radialDensityProfile_def]; ring
/-! ### Principal $2 \times 2$ Velocity-Jacobian Minors (`\eqref{DJ}` and `\eqref{2J}`) -/
/-- Principal $2 \times 2$ minor $J_{ij}(\mathbf{x}) = \partial_{x_i} V_i \partial_{x_j} V_j -
\partial_{x_j} V_i \partial_{x_i} V_j$. -/
def velMinorPair {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp i *
      (fderiv ℝ V x (EuclideanSpace.single j 1)).ofLp j -
    (fderiv ℝ V x (EuclideanSpace.single j 1)).ofLp i *
      (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp j
theorem velMinorPair_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    velMinorPair V i j x =
      (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp i *
          (fderiv ℝ V x (EuclideanSpace.single j 1)).ofLp j -
        (fderiv ℝ V x (EuclideanSpace.single j 1)).ofLp i *
          (fderiv ℝ V x (EuclideanSpace.single i 1)).ofLp j := by rfl
@[simp, grind =] theorem velMinorPair_self {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : velMinorPair V i i x = 0 := by simp [velMinorPair_def]
theorem velMinorPair_symm {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    velMinorPair V i j x = velMinorPair V j i x := by simp only [velMinorPair_def]; ring
/-- Sum $J(\mathbf{x}) = \sum_{1 \le i < j \le d} J_{ij}(\mathbf{x})$ of all $\binom{d}{2}$
principal $2 \times 2$ velocity minors. -/
def velMinorSum {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), velMinorPair V i j x
theorem velMinorSum_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    velMinorSum V x = ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), velMinorPair V i j x := by rfl
/-- The upper-triangular index set $\{(i, j) : i < j\}$ in `velMinorSum` has size $\binom{d}{2}$. -/
theorem card_velMinorSum_pairs (d : ℕ) :
    (∑ i : Fin d, (Finset.univ.filter (i < ·)).card) = d.choose 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.univ.filter (Fin.last n < ·)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ ↦ not_lt.mpr (Fin.le_last j)
    have hcast : ∀ i : Fin n, (Finset.univ.filter (i.castSucc < ·)).card =
        (Finset.univ.filter (i < ·)).card + 1 := fun i ↦ by
      have hbij : Finset.univ.filter (i.castSucc < ·) =
          (Finset.univ.filter (i < ·)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪
            {Fin.last n} := by
        ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
      rw [hbij, Finset.card_union_of_disjoint]
      · simp
      · simp [Fin.castSucc_ne_last]
    simp_rw [hlast, add_zero, hcast, Finset.sum_add_distrib, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]
private lemma two_mul_velMinorSum_eq_sum_all {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    2 * velMinorSum V x = ∑ i : Fin d, ∑ j : Fin d, velMinorPair V i j x := by
  have hsplit : ∀ i : Fin d, (∑ j : Fin d, velMinorPair V i j x) =
      (∑ j ∈ Finset.univ.filter (i < ·), velMinorPair V i j x) +
        (∑ j ∈ Finset.univ.filter (· < i), velMinorPair V i j x) := fun i ↦ by
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hj
    rw [le_antisymm hj.2 hj.1, velMinorPair_self]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), velMinorPair V i j x) =
      velMinorSum V x := by
    rw [velMinorSum_def]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [velMinorPair_symm]
  rw [hswap, ← velMinorSum_def]; ring
/-- Radial identity `\eqref{DJ}` for all $\mathbf{x} \in \mathbb{R}^d$ (including $0$). -/
theorem velMinorSum_radialField {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    velMinorSum (radialField F) x =
      ((d : ℝ) - 1) * F ‖x‖ * derivWithin F (Ici 0) ‖x‖ * ‖x‖ +
        ((d : ℝ) - 1) * (d : ℝ) / 2 * F ‖x‖ ^ 2 := by
  have h2 := two_mul_velMinorSum_eq_sum_all (radialField F) x
  let a : ℝ := F ‖x‖
  let b : ℝ := derivWithin F (Ici 0) ‖x‖ * ‖x‖⁻¹
  have hpair : ∀ i j : Fin d, velMinorPair (radialField F) i j x =
      if i = j then 0 else a ^ 2 + a * b * ((x.ofLp i) ^ 2 + (x.ofLp j) ^ 2) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      rw [velMinorPair_def, radialField_partial_ofLp hF x i i,
        radialField_partial_ofLp hF x j j, radialField_partial_ofLp hF x j i,
        radialField_partial_ofLp hF x i j]
      simp only [↓reduceIte, hij, hji]; dsimp only [a, b]; ring
  have hall : (∑ i : Fin d, ∑ j : Fin d, velMinorPair (radialField F) i j x) =
      ((d : ℝ) - 1) * (d : ℝ) * a ^ 2 + 2 * ((d : ℝ) - 1) * a * b * ‖x‖ ^ 2 := by
    simp_rw [hpair]
    have hrow : ∀ i : Fin d,
        (∑ j : Fin d,
          if i = j then (0 : ℝ) else a ^ 2 + a * b * ((x.ofLp i) ^ 2 + (x.ofLp j) ^ 2)) =
          ((d : ℝ) - 1) * a ^ 2 + ((d : ℝ) - 2) * a * b * (x.ofLp i) ^ 2 +
            a * b * ‖x‖ ^ 2 := fun i ↦ by
      have hite : ∀ j : Fin d,
          (if i = j then (0 : ℝ) else a ^ 2 + a * b * ((x.ofLp i) ^ 2 + (x.ofLp j) ^ 2)) =
            (a ^ 2 + a * b * (x.ofLp i) ^ 2 + a * b * (x.ofLp j) ^ 2) -
              if i = j then a ^ 2 + 2 * a * b * (x.ofLp i) ^ 2 else 0 := fun j ↦ by
        by_cases hij : i = j <;> simp [hij] <;> ring
      simp_rw [hite]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_ofLp_sq,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hrow]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_ofLp_sq]; ring
  rw [hall] at h2
  have hb : b * ‖x‖ ^ 2 = derivWithin F (Ici 0) ‖x‖ * ‖x‖ := by
    by_cases hx : x = 0
    · simp [b, hx]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; dsimp only [b]; field_simp [hnx]
  have h2' : 2 * velMinorSum (radialField F) x =
      ((d : ℝ) - 1) * (d : ℝ) * F ‖x‖ ^ 2 +
        2 * ((d : ℝ) - 1) * F ‖x‖ * (derivWithin F (Ici 0) ‖x‖ * ‖x‖) := by
    calc 2 * velMinorSum (radialField F) x
        = ((d : ℝ) - 1) * (d : ℝ) * a ^ 2 + 2 * ((d : ℝ) - 1) * a * (b * ‖x‖ ^ 2) := by linarith
      _ = ((d : ℝ) - 1) * (d : ℝ) * F ‖x‖ ^ 2 +
            2 * ((d : ℝ) - 1) * F ‖x‖ * (derivWithin F (Ici 0) ‖x‖ * ‖x‖) := by rw [hb]
  linarith
/-- Radial identity `\eqref{2J}` for all $\mathbf{x} \in \mathbb{R}^d$ (including $0$). -/
theorem two_mul_velMinorSum_radialField {d : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) (x : EuclideanSpace ℝ (Fin d)) :
    2 * velMinorSum (radialField F) x =
      2 * ((d : ℝ) - 1) * radialDivProfile d F ‖x‖ * F ‖x‖ -
        ((d : ℝ) - 1) * (d : ℝ) * F ‖x‖ ^ 2 := by
  rw [velMinorSum_radialField hF x, radialDivProfile_def]; ring
end RadialFieldCalculus

end

end Papers.arxiv_2201_11099
