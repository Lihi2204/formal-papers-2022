module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.ChangeOfVariable

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Reconstruction Formula and Analytical Viscosity Solutions for Benchmark Equations

Formalizes the quotient reconstruction formula, interior and domain-wide reconstruction error
bounds, analytical classical and nonsmooth viscosity solutions for all six benchmark
Hamilton–Jacobi equations, and counterexample theorems refuting the unedited printed right-hand
sides in Section 5 of `arXiv:2206.09824v1`.

## Main declarations

* `carlemanReconstructedSolution`, `reconstruction_interior_error_le`,
  `reconstruction_domain_error_le`: quotient reconstruction $u = v_{\min} / \chi_\delta$ and
  pointwise error bounds with factor $c^{-1}$ on $G$ versus $\delta^{-1}$ globally.
* `test1_classical_solution`, `test1_viscosity_solution`: periodic 1D smooth solution
  $u_1(x) = e^{\sin(\pi x)}$.
* `test2_classical_solution`, `test2_viscosity_solution`: quasi-periodic 1D smooth solution
  $u_2(x) = \sin(\pi x^4 / 2)$.
* `test3_not_contDiff`, `test3_viscosity_solution`,
  `not_test3_viscosity_solution_unrepaired`,
  `not_test3_viscosity_subsolution_sqrt5_at_zero`: nonsmooth 1D corner viscosity solution
  $u_3(x) = -|2x| + \sin(x) \in C^0(\mathbb{R}) \setminus C^1(\mathbb{R})$ and counterexamples to
  the unedited right-hand side.
* `test4_classical_solution`, `test4_viscosity_solution`,
  `not_test4_viscosity_solution_unrepaired`: 2D smooth solution
  $u_4(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$ and counterexample to the sign-flipped
  printed right-hand side.
* `test5_classical_solution`, `test5_viscosity_solution`: 2D unbounded smooth solution
  $u_5(x, y) = -x + \cos(x^2 + y)$ for a non-convex Hamiltonian.
* `test6_not_contDiff`, `test6_viscosity_solution`,
  `not_test6_viscosity_solution_unrepaired`: nonsmooth 2D crease viscosity solution
  $u_6(x, y) = -|2x| + \cos(x^2 + \pi y) \in C^0(\mathbb{R}^2) \setminus C^1(\mathbb{R}^2)$ for a
  non-convex Hamiltonian and counterexample to the unedited right-hand side.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`), Section 5
(`\label{sec5}`, lines 1398–1672):
* Algorithm 5.1 (`\label{alg}`, Step `\label{s5}`, line 1418) and Remark 2.2 (lines 391–394):
  `carlemanReconstructedSolution`, `reconstruction_interior_error_le`,
  `reconstruction_domain_error_le`.
* Test 1 (`\eqref{test1}`, lines 1469–1498): `test1_classical_solution`,
  `test1_viscosity_solution`.
* Test 2 (`\eqref{test2}`, lines 1499–1525): `test2_classical_solution`,
  `test2_viscosity_solution`.
* Test 3 (`\eqref{5.3333}`, lines 1527–1564): `test3_not_contDiff`, `test3_viscosity_solution`.
* Test 4 (`\eqref{test3}`, lines 1567–1599): `test4_classical_solution`,
  `test4_viscosity_solution`.
* Test 5 (`\eqref{test4}`, lines 1601–1628): `test5_classical_solution`,
  `test5_viscosity_solution`.
* Test 6 (`\eqref{test5}`, lines 1630–1667): `test6_not_contDiff`, `test6_viscosity_solution`.

## Formalization Notes

* **Test 3 (`main.tex` lines 1536–1551 of `arXiv:2206.09824v1`)**: (i) Away from $x = 0$, the
  derivative of $u^*(x) = -|2x| + \sin(x)$ is $\mp 2 + \cos(x)$ rather than $\mp 2 + \sin(x)$;
  `not_test3_viscosity_solution_unrepaired` proves that $u^*$ is not a viscosity solution for the
  unedited right-hand side `test3UnrepairedRhs`. (ii) At the corner $x = 0$, the superdifferential
  of $u^*$ is $[-1, 3]$ rather than $[-2, 2]$, so setting $g(0) = \sqrt{5}$ fails the viscosity
  subsolution condition (`not_test3_viscosity_subsolution_sqrt5_at_zero`); the sharp upper
  semicontinuous value $g^*(0) = \sqrt{10}$ is used in `test3Rhs`.
* **Test 4 (`main.tex` lines 1571–1583 of `arXiv:2206.09824v1`)**: The displayed right-hand side
  in `\eqref{test3}` writes $x^2 - (y - 0.2)^2$ in place of $x^2 + (y - 0.2)^2$ for
  $u^*(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$; `not_test4_viscosity_solution_unrepaired`
  refutes the unedited formula `test4UnrepairedRhs`, and `test4Rhs` repairs the sign.
* **Test 6 (`main.tex` lines 1638–1652 of `arXiv:2206.09824v1`)**: For $x \ne 0$,
  $|\partial_x(-|2x| + \cos(x^2 + \pi y))| = 2|1 \pm x \sin(x^2 + \pi y)|$ rather than
  $2|1 \pm 2x \sin(x^2 + \pi y)|$; `not_test6_viscosity_solution_unrepaired` refutes the unedited
  formula `test6UnrepairedRhs`, and `test6Rhs` uses the exact partial derivative.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology Viscosity
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Reconstruction Formula and Error Bounds -/

section AlgorithmReconstruction

variable {d : ℕ}

/-- Quotient reconstruction $u(\mathbf{x}) = v_{\min}(\mathbf{x}) / \chi(\mathbf{x})$ recovering a
solution of the original Hamilton–Jacobi equation from the scaled variable. -/
@[expose]
def carlemanReconstructedSolution
    (χ v_min : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v_min x / χ x

theorem carlemanReconstructedSolution_def
    (χ v_min : EuclideanSpace ℝ (Fin d) → ℝ) :
    carlemanReconstructedSolution χ v_min = fun x ↦ v_min x / χ x := rfl

@[simp, grind =]
theorem carlemanReconstructedSolution_apply
    (χ v_min : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    carlemanReconstructedSolution χ v_min x = v_min x / χ x := rfl

/-- Interior reconstruction error bound on $G$: since $\chi(\mathbf{x}) > c > 0$ on $G$, dividing
by $\chi$ bounds the pointwise reconstruction error by
$c^{-1} |v_{\min}(\mathbf{x}) - \chi(\mathbf{x}) u_{\mathrm{true}}(\mathbf{x})|$. -/
theorem reconstruction_interior_error_le
    {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ v_min u_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsDomainCutoff G R δ c χ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    |carlemanReconstructedSolution χ v_min x - u_true x| ≤
      c⁻¹ * |v_min x - scaledVar χ u_true x| := by
  have hc_pos : 0 < c := lt_trans hχ.2.1 hχ.2.2.1
  have hcx : c < χ x := hχ.2.2.2.2.2.1 x hx
  have hχ_pos : 0 < χ x := lt_trans hc_pos hcx
  have hdiff : carlemanReconstructedSolution χ v_min x - u_true x =
      (χ x)⁻¹ * (v_min x - scaledVar χ u_true x) := by
    simp only [carlemanReconstructedSolution_apply, scaledVar_apply]
    field_simp [hχ_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hχ_pos)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hcx.le) (abs_nonneg _)

/-- Global reconstruction error bound on $\mathbb{R}^d$: since $\chi(\mathbf{x}) \ge \delta > 0$
everywhere, the pointwise reconstruction error is bounded by
$\delta^{-1} |v_{\min}(\mathbf{x}) - \chi(\mathbf{x}) u_{\mathrm{true}}(\mathbf{x})|$. -/
theorem reconstruction_domain_error_le
    {G : Set (EuclideanSpace ℝ (Fin d))} {R δ c : ℝ}
    {χ v_min u_true : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsDomainCutoff G R δ c χ) (x : EuclideanSpace ℝ (Fin d)) :
    |carlemanReconstructedSolution χ v_min x - u_true x| ≤
      δ⁻¹ * |v_min x - scaledVar χ u_true x| := by
  have hδ_pos : 0 < δ := hχ.2.1
  have hδx : δ ≤ χ x := hχ.ge_delta x
  have hχ_pos : 0 < χ x := hχ.pos x
  have hdiff : carlemanReconstructedSolution χ v_min x - u_true x =
      (χ x)⁻¹ * (v_min x - scaledVar χ u_true x) := by
    simp only [carlemanReconstructedSolution_apply, scaledVar_apply]
    field_simp [hχ_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hχ_pos)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos hδx) (abs_nonneg _)

end AlgorithmReconstruction

/-! ### Coordinate Gradient and Corner Subdifferential Helpers -/

section CoordinateCalculus

private lemma norm_sq_gradient_fin1 (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient f x‖ ^ 2 = (gradient f x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_gradient_fin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient f x‖ ^ 2 = (gradient f x 0) ^ 2 + (gradient f x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma hasDerivAt_line_coord {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • EuclideanSpace.single i 1)) (gradient φ x i) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at h0
    exact h0.const_add x
  have hx_eq : x + (0 : ℝ) • EuclideanSpace.single i 1 = x := by simp
  have hφ' : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • EuclideanSpace.single i 1) :=
    hx_eq.symm ▸ hφ.hasFDerivAt
  refine (hφ'.comp_hasDerivAt 0 hline).congr_deriv ?_
  have hdual : fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) =
      ⟪EuclideanSpace.single i (1 : ℝ), gradient φ x⟫_ℝ := by
    rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hdual, EuclideanSpace.inner_single_left]
  simp

private lemma gradient_fin1_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : DifferentiableAt ℝ f x) (heq : ∀ y, f y = g (y 0))
    (hg : HasDerivAt g g' (x 0)) :
    gradient f x 0 = g' := by
  refine (hasDerivAt_line_coord hf 0).unique ?_
  have hfn : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ g (x 0 + t) := by
    ext t; simp [heq]
  rw [hfn]
  exact HasDerivAt.comp_const_add (x 0) 0 (by rwa [add_zero])

private lemma gradient_fin2_of_hasDerivAt {g : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (heq : ∀ y, f y = g (y 0) (y 1))
    (hg0 : HasDerivAt (fun s ↦ g s (x 1)) g₀ (x 0))
    (hg1 : HasDerivAt (fun s ↦ g (x 0) s) g₁ (x 1)) :
    gradient f x 0 = g₀ ∧ gradient f x 1 = g₁ := by
  refine ⟨(hasDerivAt_line_coord hf 0).unique ?_, (hasDerivAt_line_coord hf 1).unique ?_⟩
  · have hfn : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ g (x 0 + t) (x 1) := by
      ext t; simp [heq]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 0) 0 (by rwa [add_zero])
  · have hfn : (fun t : ℝ ↦ f (x + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ g (x 0) (x 1 + t) := by
      ext t; simp [heq]
    rw [hfn]
    exact HasDerivAt.comp_const_add (x 1) 0 (by rwa [add_zero])

private lemma corner_max_bounds {g h : ℝ → ℝ} {d d₀ c₁ c₂ : ℝ}
    (hg : HasDerivAt g d 0) (hh : HasDerivAt h d₀ 0) (hh0 : h 0 = 0)
    (hpos : ∀ t : ℝ, 0 < t → c₁ * t + h t ≤ g t - g 0)
    (hneg : ∀ t : ℝ, t < 0 → c₂ * t + h t ≤ g t - g 0) :
    c₁ + d₀ ≤ d ∧ d ≤ c₂ + d₀ := by
  have hdiff : HasDerivAt (fun t : ℝ ↦ g t - h t) (d - d₀) 0 := hg.sub hh
  refine ⟨?_, ?_⟩
  · have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ((g (0 + t) - h (0 + t)) - (g 0 - h 0)))
        (𝓝[>] 0) (𝓝 (d - d₀)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
    have hge : c₁ ≤ d - d₀ := by
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, hh0, sub_zero]
      have hsub : c₁ * t ≤ (g t - h t) - g 0 := by linarith [hpos t ht]
      have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
      rwa [mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one] at hmul
    linarith
  · have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ((g (0 + t) - h (0 + t)) - (g 0 - h 0)))
        (𝓝[<] 0) (𝓝 (d - d₀)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
        (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
    have hle : d - d₀ ≤ c₂ := by
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [zero_add, hh0, sub_zero]
      have hsub : c₂ * t ≤ (g t - h t) - g 0 := by linarith [hneg t ht]
      have hmul := mul_le_mul_of_nonpos_left hsub (inv_nonpos.mpr ht.le)
      rwa [mul_left_comm, inv_mul_cancel₀ ht.ne, mul_one] at hmul
    linarith

private lemma corner_min_false {g h : ℝ → ℝ} {d d₀ c₁ c₂ : ℝ}
    (hg : HasDerivAt g d 0) (hh : HasDerivAt h d₀ 0) (hh0 : h 0 = 0) (hc : c₁ < c₂)
    (hpos : ∀ t : ℝ, 0 < t → g t - g 0 ≤ c₁ * t + h t)
    (hneg : ∀ t : ℝ, t < 0 → g t - g 0 ≤ c₂ * t + h t) :
    False := by
  have hdiff : HasDerivAt (fun t : ℝ ↦ g t - h t) (d - d₀) 0 := hg.sub hh
  have hle : d - d₀ ≤ c₁ := by
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ((g (0 + t) - h (0 + t)) - (g 0 - h 0)))
        (𝓝[>] 0) (𝓝 (d - d₀)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, hh0, sub_zero]
    have hsub : (g t - h t) - g 0 ≤ c₁ * t := by linarith [hpos t ht]
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
    rwa [mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one] at hmul
  have hge : c₂ ≤ d - d₀ := by
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ((g (0 + t) - h (0 + t)) - (g 0 - h 0)))
        (𝓝[<] 0) (𝓝 (d - d₀)) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
        (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, hh0, sub_zero]
    have hsub : (g t - h t) - g 0 ≤ c₂ * t := by linarith [hneg t ht]
    have hmul := mul_le_mul_of_nonpos_left hsub (inv_nonpos.mpr ht.le)
    rwa [mul_left_comm, inv_mul_cancel₀ ht.ne, mul_one] at hmul
  linarith

end CoordinateCalculus

/-! ### Periodic One-Dimensional Smooth Viscosity Solution -/

section Test1

/-- Forcing term $g_1(x) = 6 e^{\sin(\pi x)} + \sqrt{\pi^2 \cos^2(\pi x) e^{2\sin(\pi x)} + 1}$
for the periodic one-dimensional eikonal-type benchmark equation. -/
def test1Rhs (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  6 * Real.exp (Real.sin (Real.pi * x 0)) +
    Real.sqrt (Real.pi ^ 2 * (Real.cos (Real.pi * x 0)) ^ 2 *
      Real.exp (2 * Real.sin (Real.pi * x 0)) + 1)

/-- Hamiltonian $H_1(x, p) = \sqrt{\|p\|^2 + 1} - g_1(x)$ for the periodic one-dimensional
benchmark equation. -/
def test1Hamiltonian (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test1Rhs z.1

/-- Periodic smooth solution $u_1(x) = e^{\sin(\pi x)}$ on $\mathbb{R}$. -/
def test1Solution (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (Real.sin (Real.pi * x 0))

private lemma contDiff_test1Solution : ContDiff ℝ 1 test1Solution := by
  have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  have hsin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (Real.pi * x 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hcoord)
  exact (Real.contDiff_exp.comp hsin).of_le (by simp)

private lemma gradient_test1Solution_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient test1Solution x 0 =
      Real.pi * Real.cos (Real.pi * x 0) * Real.exp (Real.sin (Real.pi * x 0)) := by
  refine gradient_fin1_of_hasDerivAt
    (g := fun s : ℝ ↦ Real.exp (Real.sin (Real.pi * s)))
    (contDiff_test1Solution.differentiable one_ne_zero x) (fun _ ↦ rfl) ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.sin (Real.pi * s)))
      (Real.exp (Real.sin (Real.pi * x 0)) * (Real.cos (Real.pi * x 0) * (Real.pi * 1)))
      (x 0) :=
    (((hasDerivAt_id' (x 0)).const_mul Real.pi).sin).exp
  exact hd.congr_deriv (by ring)

/-- The periodic function $u_1(x) = e^{\sin(\pi x)}$ satisfies
$6 u_1(x) + \sqrt{\|\nabla u_1(x)\|^2 + 1} - g_1(x) = 0$ pointwise on $\mathbb{R}$. -/
theorem test1_classical_solution (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryHJOperator 6 test1Hamiltonian
      (x, test1Solution x, gradient test1Solution x) = 0 := by
  simp only [stationaryHJOperator_apply, test1Hamiltonian, test1Rhs, test1Solution]
  rw [norm_sq_gradient_fin1, gradient_test1Solution_zero]
  have hsq : (Real.pi * Real.cos (Real.pi * x 0) * Real.exp (Real.sin (Real.pi * x 0))) ^ 2 =
      Real.pi ^ 2 * (Real.cos (Real.pi * x 0)) ^ 2 * Real.exp (2 * Real.sin (Real.pi * x 0)) := by
    rw [show (2 : ℝ) * Real.sin (Real.pi * x 0) =
        ((2 : ℕ) : ℝ) * Real.sin (Real.pi * x 0) by norm_num, Real.exp_nat_mul]
    ring
  rw [hsq]
  ring

/-- The periodic function $u_1(x) = e^{\sin(\pi x)}$ is a viscosity solution of
`stationaryHJOperator 6 test1Hamiltonian`. -/
theorem test1_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 6 test1Hamiltonian) test1Solution := by
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_classical contDiff_test1Solution]
  exact test1_classical_solution

end Test1

/-! ### Quasi-Periodic One-Dimensional Smooth Viscosity Solution -/

section Test2

/-- Forcing term
$g_2(x) = 5 \sin(\pi x^4 / 2) + \sqrt{4 \pi^2 x^6 \cos^2(\pi x^4 / 2) + 1}$ for the
quasi-periodic one-dimensional benchmark equation. -/
def test2Rhs (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  5 * Real.sin (Real.pi * x 0 ^ 4 / 2) +
    Real.sqrt (4 * Real.pi ^ 2 * x 0 ^ 6 * (Real.cos (Real.pi * x 0 ^ 4 / 2)) ^ 2 + 1)

/-- Hamiltonian $H_2(x, p) = \sqrt{\|p\|^2 + 1} - g_2(x)$ for the quasi-periodic one-dimensional
benchmark equation. -/
def test2Hamiltonian (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test2Rhs z.1

/-- Quasi-periodic smooth solution $u_2(x) = \sin(\pi x^4 / 2)$ on $\mathbb{R}$. -/
def test2Solution (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (Real.pi * x 0 ^ 4 / 2)

private lemma contDiff_test2Solution : ContDiff ℝ 1 test2Solution := by
  have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  have harg : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.pi * x 0 ^ 4 / 2) :=
    (contDiff_const.mul (hcoord.pow 4)).div_const 2
  exact (Real.contDiff_sin.comp harg).of_le (by simp)

private lemma gradient_test2Solution_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient test2Solution x 0 =
      2 * Real.pi * x 0 ^ 3 * Real.cos (Real.pi * x 0 ^ 4 / 2) := by
  refine gradient_fin1_of_hasDerivAt
    (g := fun s : ℝ ↦ Real.sin (Real.pi * s ^ 4 / 2))
    (contDiff_test2Solution.differentiable one_ne_zero x) (fun _ ↦ rfl) ?_
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s ^ 4 / 2))
      (Real.cos (Real.pi * x 0 ^ 4 / 2) * (Real.pi * (4 * x 0 ^ (4 - 1)) / 2)) (x 0) :=
    (((hasDerivAt_pow 4 (x 0)).const_mul Real.pi).div_const 2).sin
  exact hd.congr_deriv (by ring)

/-- The quasi-periodic function $u_2(x) = \sin(\pi x^4 / 2)$ satisfies
$5 u_2(x) + \sqrt{\|\nabla u_2(x)\|^2 + 1} - g_2(x) = 0$ pointwise on $\mathbb{R}$. -/
theorem test2_classical_solution (x : EuclideanSpace ℝ (Fin 1)) :
    stationaryHJOperator 5 test2Hamiltonian
      (x, test2Solution x, gradient test2Solution x) = 0 := by
  simp only [stationaryHJOperator_apply, test2Hamiltonian, test2Rhs, test2Solution]
  rw [norm_sq_gradient_fin1, gradient_test2Solution_zero]
  have hsq : (2 * Real.pi * x 0 ^ 3 * Real.cos (Real.pi * x 0 ^ 4 / 2)) ^ 2 =
      4 * Real.pi ^ 2 * x 0 ^ 6 * (Real.cos (Real.pi * x 0 ^ 4 / 2)) ^ 2 := by
    ring
  rw [hsq]
  ring

/-- The quasi-periodic function $u_2(x) = \sin(\pi x^4 / 2)$ is a viscosity solution of
`stationaryHJOperator 5 test2Hamiltonian`. -/
theorem test2_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 5 test2Hamiltonian) test2Solution := by
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_classical contDiff_test2Solution]
  exact test2_classical_solution

end Test2

/-! ### Nonsmooth One-Dimensional Corner Viscosity Solution -/

section Test3

/-- Nonsmooth corner function $u_3(x) = -|2x| + \sin(x)$ on $\mathbb{R}$. -/
def test3Solution (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -|2 * x 0| + Real.sin (x 0)

/-- Forcing term $g_3(x)$ for the one-dimensional nonsmooth corner equation, equal to
$10 u_3(x) + \sqrt{(\mp 2 + \cos x)^2 + 1}$ for $\pm x > 0$ and to the upper semicontinuous
envelope value $\sqrt{10}$ at $x = 0$. -/
def test3Rhs (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 = 0 then
    Real.sqrt 10
  else if 0 < x 0 then
    10 * test3Solution x + Real.sqrt ((-2 + Real.cos (x 0)) ^ 2 + 1)
  else
    10 * test3Solution x + Real.sqrt ((2 + Real.cos (x 0)) ^ 2 + 1)

/-- Hamiltonian $H_3(x, p) = \sqrt{\|p\|^2 + 1} - g_3(x)$ for the one-dimensional nonsmooth
corner equation. -/
def test3Hamiltonian (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test3Rhs z.1

/-- Unedited forcing term for the one-dimensional corner equation with $\sin(x)$ in place of
$\cos(x)$ inside the square-root radicands. -/
def test3UnrepairedRhs (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then
    10 * test3Solution x + Real.sqrt ((-2 + Real.sin (x 0)) ^ 2 + 1)
  else
    10 * test3Solution x + Real.sqrt ((2 + Real.sin (x 0)) ^ 2 + 1)

/-- Unedited Hamiltonian $H(x, p) = \sqrt{\|p\|^2 + 1} - g_{\mathrm{raw}}(x)$ for the
one-dimensional corner equation. -/
def test3UnrepairedHamiltonian (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test3UnrepairedRhs z.1

/-- The corner function $u_3(x) = -|2x| + \sin(x)$ is not of class $C^1(\mathbb{R})$. -/
theorem test3_not_contDiff : ¬ ContDiff ℝ 1 test3Solution := by
  intro hcd
  have hd := hasDerivAt_line_coord (hcd.differentiable one_ne_zero 0) 0
  set d : ℝ := gradient test3Solution 0 0
  have hfun : (fun t : ℝ ↦ test3Solution ((0 : EuclideanSpace ℝ (Fin 1)) +
      t • EuclideanSpace.single 0 1)) = fun t : ℝ ↦ -|2 * t| + Real.sin t := by
    ext t
    simp [test3Solution]
  rw [hfun] at hd
  have hsub : HasDerivAt (fun t : ℝ ↦ -|2 * t|) (d - 1) 0 := by
    have hsin : HasDerivAt Real.sin 1 0 := by
      simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
    have heq : (fun t : ℝ ↦ -|2 * t|) = fun t ↦ (-|2 * t| + Real.sin t) - Real.sin t := by
      ext t; ring
    rw [heq]
    exact hd.sub hsin
  have hpos_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[>] 0) (𝓝 (-2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, mul_zero, abs_zero, neg_zero, sub_zero, abs_of_pos (by linarith)]
    field_simp [ht.ne']
  have hd_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[>] 0) (𝓝 (d - 1)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  have hneg_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[<] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, mul_zero, abs_zero, neg_zero, sub_zero, abs_of_neg (by linarith)]
    field_simp [ht.ne]
  have hd_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[<] 0) (𝓝 (d - 1)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
  have h1 : d - 1 = -2 := tendsto_nhds_unique hd_pos hpos_lim
  have h2 : d - 1 = 2 := tendsto_nhds_unique hd_neg hneg_lim
  linarith

private lemma test3_away_from_zero {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ 0 ≠ 0) :
    ContDiffAt ℝ 1 test3Solution x₀ ∧
      stationaryHJOperator 10 test3Hamiltonian
        (x₀, test3Solution x₀, gradient test3Solution x₀) = 0 := by
  have hcoord_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · have hev : test3Solution =ᶠ[𝓝 x₀]
        fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * y 0 + Real.sin (y 0) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous continuous_const
      filter_upwards [hopen.mem_nhds hx_neg] with y (hy : y 0 < 0)
      dsimp [test3Solution]
      rw [abs_of_neg (by linarith)]
      ring
    have hsmooth_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * y 0 + Real.sin (y 0)) :=
      ((contDiff_const.mul hcoord_cd).add (Real.contDiff_sin.comp hcoord_cd)).of_le (by simp)
    have hgrad0 : gradient test3Solution x₀ 0 = 2 + Real.cos (x₀ 0) := by
      rw [hev.gradient_eq]
      refine gradient_fin1_of_hasDerivAt (g := fun s : ℝ ↦ 2 * s + Real.sin s)
        (hsmooth_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_
      exact (((hasDerivAt_id' (x₀ 0)).const_mul 2).add
        (Real.hasDerivAt_sin (x₀ 0))).congr_deriv (by ring)
    refine ⟨hsmooth_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    simp only [stationaryHJOperator_apply, test3Hamiltonian, test3Rhs]
    split_ifs with h0 hpos
    · exact absurd h0 hx₀
    · exact absurd hpos (not_lt_of_gt hx_neg)
    · rw [norm_sq_gradient_fin1, hgrad0]
      ring
  · have hev : test3Solution =ᶠ[𝓝 x₀]
        fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0 + Real.sin (y 0) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
      filter_upwards [hopen.mem_nhds hx_pos] with y (hy : 0 < y 0)
      dsimp [test3Solution]
      rw [abs_of_pos (by linarith)]
      ring
    have hsmooth_cd : ContDiff ℝ 1
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ -2 * y 0 + Real.sin (y 0)) :=
      ((contDiff_const.mul hcoord_cd).add (Real.contDiff_sin.comp hcoord_cd)).of_le (by simp)
    have hgrad0 : gradient test3Solution x₀ 0 = -2 + Real.cos (x₀ 0) := by
      rw [hev.gradient_eq]
      refine gradient_fin1_of_hasDerivAt (g := fun s : ℝ ↦ -2 * s + Real.sin s)
        (hsmooth_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_
      exact (((hasDerivAt_id' (x₀ 0)).const_mul (-2)).add
        (Real.hasDerivAt_sin (x₀ 0))).congr_deriv (by ring)
    refine ⟨hsmooth_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    simp only [stationaryHJOperator_apply, test3Hamiltonian, test3Rhs]
    split_ifs with h0
    · exact absurd h0 hx₀
    · rw [norm_sq_gradient_fin1, hgrad0]
      ring

/-- The corner function $u_3(x) = -|2x| + \sin(x)$ is a viscosity solution of
$10 u + \sqrt{\|u'\|^2 + 1} - g_3(x) = 0$ on $\mathbb{R}$. -/
theorem test3_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 10 test3Hamiltonian) test3Solution := by
  have hcont : Continuous test3Solution := by
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
    exact ((continuous_const.mul hcoord).abs.neg).add (Real.continuous_sin.comp hcoord)
  rw [isPaperViscositySolution_iff_strictGlobal, isStrictGlobalFirstOrderSolution_iff,
    isStrictGlobalFirstOrderSubsolution_iff, isStrictGlobalFirstOrderSupersolution_iff]
  refine ⟨⟨hcont, fun φ x₀ hφ hmax ↦ ?_⟩, ⟨hcont, fun φ x₀ hφ hmin ↦ ?_⟩⟩
  · by_cases hx₀ : x₀ 0 = 0
    · have hx₀_zero : x₀ = 0 := by ext i; rw [Fin.eq_zero i]; exact hx₀
      subst hx₀_zero
      have hd := hasDerivAt_line_coord (hφ.differentiable one_ne_zero 0) 0
      set g : ℝ → ℝ :=
        fun t ↦ φ ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1)
      have hlow : ∀ t : ℝ, t ≠ 0 → -|2 * t| + Real.sin t ≤ g t - g 0 := fun t ht ↦ by
        have hx_ne : (0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1 ≠ 0 := by
          intro h
          have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
          simp only [Fin.isValue, zero_add, PiLp.smul_apply, PiLp.single_eq_same,
            smul_eq_mul, mul_one, PiLp.zero_apply] at h0
          exact ht h0
        have h := hmax ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1) hx_ne
        have hu0 : test3Solution 0 = 0 := by simp [test3Solution]
        have hut : test3Solution ((0 : EuclideanSpace ℝ (Fin 1)) +
            t • EuclideanSpace.single 0 1) = -|2 * t| + Real.sin t := by
          simp [test3Solution]
        have hg0 : g 0 = φ 0 := by simp [g]
        rw [hg0]
        dsimp [g]
        linarith
      have hsin_d : HasDerivAt Real.sin 1 0 := by
        simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
      have hbounds := corner_max_bounds (c₁ := -2) (c₂ := 2) hd hsin_d Real.sin_zero
        (fun t ht ↦ by
          have := hlow t ht.ne'
          rw [abs_of_pos (by linarith)] at this
          linarith)
        (fun t ht ↦ by
          have := hlow t ht.ne
          rw [abs_of_neg (by linarith)] at this
          linarith)
      have hgrad_le : |gradient φ 0 0| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq_le : ‖gradient φ 0‖ ^ 2 + 1 ≤ 10 := by
        rw [norm_sq_gradient_fin1]
        nlinarith [abs_nonneg (gradient φ 0 0), sq_abs (gradient φ 0 0)]
      simp only [stationaryHJOperator_apply, test3Hamiltonian, test3Rhs,
        PiLp.zero_apply, ↓reduceIte, test3Solution, mul_zero, abs_zero, neg_zero,
        Real.sin_zero, add_zero]
      linarith [Real.sqrt_le_sqrt hsq_le]
    · obtain ⟨hu_cd, heq⟩ := test3_away_from_zero hx₀
      have hloc : IsLocalMax (fun x ↦ test3Solution x - φ x) x₀ := .of_forall fun x ↦
        (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmax x hne).le
      have hfeq : fderiv ℝ φ x₀ = fderiv ℝ test3Solution x₀ :=
        (sub_eq_zero.mp ((fderiv_sub (hu_cd.differentiableAt one_ne_zero)
          (hφ.differentiable one_ne_zero x₀)).symm.trans
          (IsLocalMax.fderiv_eq_zero hloc))).symm
      have hgeq : gradient φ x₀ = gradient test3Solution x₀ := by simp only [gradient, hfeq]
      rw [hgeq, heq]
  · by_cases hx₀ : x₀ 0 = 0
    · exfalso
      have hx₀_zero : x₀ = 0 := by ext i; rw [Fin.eq_zero i]; exact hx₀
      subst hx₀_zero
      have hd := hasDerivAt_line_coord (hφ.differentiable one_ne_zero 0) 0
      set g : ℝ → ℝ :=
        fun t ↦ φ ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1)
      have hup : ∀ t : ℝ, t ≠ 0 → g t - g 0 ≤ -|2 * t| + Real.sin t := fun t ht ↦ by
        have hx_ne : (0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1 ≠ 0 := by
          intro h
          have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
          simp only [Fin.isValue, zero_add, PiLp.smul_apply, PiLp.single_eq_same,
            smul_eq_mul, mul_one, PiLp.zero_apply] at h0
          exact ht h0
        have h := hmin ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 1) hx_ne
        have hu0 : test3Solution 0 = 0 := by simp [test3Solution]
        have hut : test3Solution ((0 : EuclideanSpace ℝ (Fin 1)) +
            t • EuclideanSpace.single 0 1) = -|2 * t| + Real.sin t := by
          simp [test3Solution]
        have hg0 : g 0 = φ 0 := by simp [g]
        rw [hg0]
        dsimp [g]
        linarith
      have hsin_d : HasDerivAt Real.sin 1 0 := by
        simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
      exact corner_min_false hd hsin_d Real.sin_zero (by norm_num : (-2 : ℝ) < 2)
        (fun t ht ↦ by
          have := hup t ht.ne'
          rw [abs_of_pos (by linarith)] at this
          linarith)
        (fun t ht ↦ by
          have := hup t ht.ne
          rw [abs_of_neg (by linarith)] at this
          linarith)
    · obtain ⟨hu_cd, heq⟩ := test3_away_from_zero hx₀
      have hloc : IsLocalMin (fun x ↦ test3Solution x - φ x) x₀ := .of_forall fun x ↦
        (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmin x hne).le
      have hfeq : fderiv ℝ φ x₀ = fderiv ℝ test3Solution x₀ :=
        (sub_eq_zero.mp ((fderiv_sub (hu_cd.differentiableAt one_ne_zero)
          (hφ.differentiable one_ne_zero x₀)).symm.trans
          (IsLocalMin.fderiv_eq_zero hloc))).symm
      have hgeq : gradient φ x₀ = gradient test3Solution x₀ := by simp only [gradient, hfeq]
      rw [hgeq, heq]

/-- Counterexample refuting the unedited 1D corner forcing term `test3UnrepairedRhs`:
$u_3(x) = -|2x| + \sin(x)$ is not a viscosity solution of
`stationaryHJOperator 10 test3UnrepairedHamiltonian`. -/
theorem not_test3_viscosity_solution_unrepaired :
    ¬ IsPaperViscositySolution
      (stationaryHJOperator 10 test3UnrepairedHamiltonian) test3Solution := by
  intro hsol
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_isFirstOrderViscositySolutionOn_univ] at hsol
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
  have hΩ : IsOpen Ω :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous continuous_const
  let u_neg : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 * y 0 + Real.sin (y 0)
  have hu_eq : Set.EqOn test3Solution u_neg Ω := fun y (hy : y 0 < 0) ↦ by
    dsimp [test3Solution, u_neg]
    rw [abs_of_neg (by linarith)]
    ring
  have hu_cd : ContDiff ℝ 1 u_neg := by
    have hcoord : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
    exact ((contDiff_const.mul hcoord).add (Real.contDiff_sin.comp hcoord)).of_le (by simp)
  have h_on := (hsol.mono hΩ (Set.subset_univ _)).congr (fun _ _ _ _ ↦ rfl) hu_eq
  have hclass := (isFirstOrderViscositySolutionOn_iff_classical hΩ hu_cd.contDiffOn).mp h_on
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-Real.pi)
  have hx₀_coord : x₀ 0 = -Real.pi := by simp [x₀]
  have hx₀_mem : x₀ ∈ Ω := by
    change x₀ 0 < 0
    rw [hx₀_coord]
    exact neg_lt_zero.mpr Real.pi_pos
  have hgrad0 : gradient u_neg x₀ 0 = 1 := by
    have hg : gradient u_neg x₀ 0 = 2 + Real.cos (x₀ 0) := by
      refine gradient_fin1_of_hasDerivAt (g := fun s : ℝ ↦ 2 * s + Real.sin s)
        (hu_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_
      exact (((hasDerivAt_id' (x₀ 0)).const_mul 2).add
        (Real.hasDerivAt_sin (x₀ 0))).congr_deriv (by ring)
    rw [hg, hx₀_coord, Real.cos_neg, Real.cos_pi]
    norm_num
  have hval := hclass x₀ hx₀_mem
  have hsol_eq : test3Solution x₀ = u_neg x₀ := hu_eq hx₀_mem
  simp only [stationaryHJOperator_apply, test3UnrepairedHamiltonian, test3UnrepairedRhs] at hval
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx₀_mem)] at hval
  rw [norm_sq_gradient_fin1, hgrad0, hsol_eq, hx₀_coord, Real.sin_neg, Real.sin_pi,
    neg_zero] at hval
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 1) = Real.sqrt ((2 + 0) ^ 2 + 1) := by linarith
  have hlt : Real.sqrt ((1 : ℝ) ^ 2 + 1) < Real.sqrt ((2 + 0) ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- At the corner $x = 0$, any forcing function $g$ satisfying $g(0) \le \sqrt{5}$ fails the
viscosity subsolution inequality for $u_3(x) = -|2x| + \sin(x)$, witnessed by the smooth test
function $\varphi(x) = \frac{3}{2} x + x^2 + \sin(x)$ with
$\varphi'(0) = \frac{5}{2} \in [-1, 3]$. -/
theorem not_test3_viscosity_subsolution_sqrt5_at_zero
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg0 : g 0 ≤ Real.sqrt 5) :
    ¬ IsPaperViscositySubsolution
      (stationaryHJOperator 10
        (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt (‖z.2‖ ^ 2 + 1) - g z.1))
      test3Solution := by
  intro hsub
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ (3 / 2 : ℝ) * x 0 + x 0 ^ 2 + Real.sin (x 0)
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff
    exact (((contDiff_const.mul hcoord).add (hcoord.pow 2)).add
      (Real.contDiff_sin.comp hcoord)).of_le (by simp)
  have hmax : ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 →
      test3Solution x - φ x < test3Solution 0 - φ 0 := by
    intro x hx
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; rw [Fin.eq_zero i]; exact h0)
    have h0 : test3Solution 0 - φ 0 = 0 := by simp [test3Solution, φ]
    rw [h0]
    dsimp [test3Solution, φ]
    rcases lt_or_gt_of_ne hx0_ne with hneg | hpos
    · rw [abs_of_neg (by linarith)]
      nlinarith [sq_pos_of_ne_zero hx0_ne]
    · rw [abs_of_pos (by linarith)]
      nlinarith [sq_pos_of_ne_zero hx0_ne]
  have hineq := hsub.2 φ 0 hφ_cd hmax
  have hgrad0 : gradient φ 0 0 = 5 / 2 := by
    refine gradient_fin1_of_hasDerivAt
      (g := fun s : ℝ ↦ (3 / 2 : ℝ) * s + s ^ 2 + Real.sin s)
      (hφ_cd.differentiable one_ne_zero 0) (fun _ ↦ rfl) ?_
    exact (((((hasDerivAt_id' (0 : ℝ)).const_mul (3 / 2 : ℝ)).add
      (hasDerivAt_pow 2 (0 : ℝ))).add (Real.hasDerivAt_sin 0)).congr_deriv
        (by rw [Real.cos_zero]; norm_num))
  simp only [stationaryHJOperator_apply, test3Solution, PiLp.zero_apply,
    mul_zero, abs_zero, neg_zero, Real.sin_zero, add_zero, zero_add] at hineq
  rw [norm_sq_gradient_fin1, hgrad0] at hineq
  have hgt : Real.sqrt 5 < Real.sqrt ((5 / 2 : ℝ) ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end Test3

/-! ### Two-Dimensional Radially Shifted Smooth Viscosity Solution -/

section Test4

/-- Forcing term $g_4(x, y)$ for the two-dimensional radially shifted smooth benchmark equation. -/
def test4Rhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  7 * Real.sin ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2)) +
    Real.sqrt (Real.pi ^ 2 * (x 0 ^ 2 + (x 1 - 0.2) ^ 2) *
      (Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2))) ^ 2 + 1)

/-- Hamiltonian $H_4(\mathbf{x}, \mathbf{p}) = \sqrt{\|\mathbf{p}\|^2 + 1} - g_4(\mathbf{x})$
for the two-dimensional radially shifted smooth benchmark equation. -/
def test4Hamiltonian (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test4Rhs z.1

/-- Smooth solution $u_4(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$ on $\mathbb{R}^2$. -/
def test4Solution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2))

/-- Unedited forcing term for the two-dimensional radially shifted equation containing the sign
$x^2 - (y - 0.2)^2$ in place of $x^2 + (y - 0.2)^2$. -/
def test4UnrepairedRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  7 * Real.sin ((Real.pi / 2) * (x 0 ^ 2 - (x 1 - 0.2) ^ 2)) +
    (1 / 2) * Real.sqrt
      (4 * Real.pi ^ 2 * x 0 ^ 2 *
          (Real.cos ((Real.pi / 2) * (x 0 ^ 2 - (x 1 - 0.2) ^ 2))) ^ 2 +
        Real.pi ^ 2 * (-2 * x 1 + 0.4) ^ 2 *
          (Real.cos ((Real.pi / 2) * (x 0 ^ 2 - (x 1 - 0.2) ^ 2))) ^ 2 + 4)

/-- Unedited Hamiltonian $H(\mathbf{x}, \mathbf{p}) = \sqrt{\|\mathbf{p}\|^2 + 1} -
g_{\mathrm{raw}}(\mathbf{x})$ for the two-dimensional radially shifted equation. -/
def test4UnrepairedHamiltonian (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖z.2‖ ^ 2 + 1) - test4UnrepairedRhs z.1

private lemma contDiff_test4Solution : ContDiff ℝ 1 test4Solution := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have harg : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2)) :=
    contDiff_const.mul ((hx0.pow 2).add ((hx1.sub contDiff_const).pow 2))
  exact (Real.contDiff_sin.comp harg).of_le (by simp)

private lemma gradient_test4Solution (x : EuclideanSpace ℝ (Fin 2)) :
    gradient test4Solution x 0 =
      Real.pi * x 0 * Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2)) ∧
    gradient test4Solution x 1 =
      Real.pi * (x 1 - 0.2) * Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2)) := by
  refine gradient_fin2_of_hasDerivAt
    (g := fun s t : ℝ ↦ Real.sin ((Real.pi / 2) * (s ^ 2 + (t - 0.2) ^ 2)))
    (contDiff_test4Solution.differentiable one_ne_zero x) (fun _ ↦ rfl) ?_ ?_
  · exact ((((hasDerivAt_pow 2 (x 0)).add_const ((x 1 - 0.2) ^ 2)).const_mul
      (Real.pi / 2)).sin).congr_deriv (by ring)
  · exact ((((((hasDerivAt_id' (x 1)).sub_const 0.2).pow 2).const_add (x 0 ^ 2)).const_mul
      (Real.pi / 2)).sin).congr_deriv (by simp only [Pi.pow_apply]; ring)

/-- The function $u_4(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$ satisfies
$7 u_4(\mathbf{x}) + \sqrt{\|\nabla u_4(\mathbf{x})\|^2 + 1} - g_4(\mathbf{x}) = 0$ pointwise on
$\mathbb{R}^2$. -/
theorem test4_classical_solution (x : EuclideanSpace ℝ (Fin 2)) :
    stationaryHJOperator 7 test4Hamiltonian
      (x, test4Solution x, gradient test4Solution x) = 0 := by
  obtain ⟨hg0, hg1⟩ := gradient_test4Solution x
  simp only [stationaryHJOperator_apply, test4Hamiltonian, test4Rhs, test4Solution]
  rw [norm_sq_gradient_fin2, hg0, hg1]
  have hsq :
      (Real.pi * x 0 * Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2))) ^ 2 +
      (Real.pi * (x 1 - 0.2) * Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2))) ^ 2 =
      Real.pi ^ 2 * (x 0 ^ 2 + (x 1 - 0.2) ^ 2) *
        (Real.cos ((Real.pi / 2) * (x 0 ^ 2 + (x 1 - 0.2) ^ 2))) ^ 2 := by
    ring
  rw [hsq]
  ring

/-- The function $u_4(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$ is a viscosity solution of
`stationaryHJOperator 7 test4Hamiltonian`. -/
theorem test4_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 7 test4Hamiltonian) test4Solution := by
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_classical contDiff_test4Solution]
  exact test4_classical_solution

/-- Counterexample refuting the sign-flipped 2D forcing term `test4UnrepairedRhs`:
$u_4(x, y) = \sin(\frac{\pi}{2}(x^2 + (y - 0.2)^2))$ is not a viscosity solution of
`stationaryHJOperator 7 test4UnrepairedHamiltonian`. -/
theorem not_test4_viscosity_solution_unrepaired :
    ¬ IsPaperViscositySolution
      (stationaryHJOperator 7 test4UnrepairedHamiltonian) test4Solution := by
  intro hsol
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_classical contDiff_test4Solution] at hsol
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1.2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  have hx₀0 : x₀ 0 = 0 := by simp [x₀]
  have hx₀1 : x₀ 1 = 1.2 := by simp [x₀]
  have hval := hsol x₀
  obtain ⟨hg0, hg1⟩ := gradient_test4Solution x₀
  have hsum : (Real.pi / 2) * (x₀ 0 ^ 2 + (x₀ 1 - 0.2) ^ 2) = Real.pi / 2 := by
    rw [hx₀0, hx₀1]; ring
  have hdiff : (Real.pi / 2) * (x₀ 0 ^ 2 - (x₀ 1 - 0.2) ^ 2) = -(Real.pi / 2) := by
    rw [hx₀0, hx₀1]; ring
  simp only [stationaryHJOperator_apply, test4UnrepairedHamiltonian, test4UnrepairedRhs,
    test4Solution] at hval
  rw [norm_sq_gradient_fin2, hg0, hg1, hsum, hdiff, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two] at hval
  have hsqrt1 : Real.sqrt ((Real.pi * x₀ 0 * 0) ^ 2 + (Real.pi * (x₀ 1 - 0.2) * 0) ^ 2 + 1) =
      1 := by norm_num
  have hsqrt4 : Real.sqrt
      (4 * Real.pi ^ 2 * x₀ 0 ^ 2 * 0 ^ 2 + Real.pi ^ 2 * (-2 * x₀ 1 + 0.4) ^ 2 * 0 ^ 2 + 4) =
      2 := by
    rw [show 4 * Real.pi ^ 2 * x₀ 0 ^ 2 * 0 ^ 2 +
        Real.pi ^ 2 * (-2 * x₀ 1 + 0.4) ^ 2 * 0 ^ 2 + 4 = (2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt1, hsqrt4] at hval
  norm_num at hval

end Test4

/-! ### Two-Dimensional Non-Convex Unbounded Smooth Viscosity Solution -/

section Test5

/-- Forcing term $g_5(x, y) = -10x + 10\cos(x^2 + y) + |1 + 2x\sin(x^2 + y)| - |\sin(x^2 + y)|$
for the two-dimensional non-convex unbounded smooth benchmark equation. -/
def test5Rhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -10 * x 0 + 10 * Real.cos (x 0 ^ 2 + x 1) +
    |1 + 2 * x 0 * Real.sin (x 0 ^ 2 + x 1)| - |Real.sin (x 0 ^ 2 + x 1)|

/-- Non-convex Hamiltonian $H_5(\mathbf{x}, \mathbf{p}) = |p_0| - |p_1| - g_5(\mathbf{x})$
for the two-dimensional unbounded smooth benchmark equation. -/
def test5Hamiltonian (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |z.2 0| - |z.2 1| - test5Rhs z.1

/-- Unbounded quasi-periodic smooth solution $u_5(x, y) = -x + \cos(x^2 + y)$ on $\mathbb{R}^2$. -/
def test5Solution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0) + Real.cos (x 0 ^ 2 + x 1)

private lemma contDiff_test5Solution : ContDiff ℝ 1 test5Solution := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (hx0.neg.add (Real.contDiff_cos.comp ((hx0.pow 2).add hx1))).of_le (by simp)

private lemma gradient_test5Solution (x : EuclideanSpace ℝ (Fin 2)) :
    gradient test5Solution x 0 = -1 - 2 * x 0 * Real.sin (x 0 ^ 2 + x 1) ∧
    gradient test5Solution x 1 = -Real.sin (x 0 ^ 2 + x 1) := by
  refine gradient_fin2_of_hasDerivAt
    (g := fun s t : ℝ ↦ -s + Real.cos (s ^ 2 + t))
    (contDiff_test5Solution.differentiable one_ne_zero x) (fun _ ↦ rfl) ?_ ?_
  · exact ((hasDerivAt_id' (x 0)).neg.add
      (((hasDerivAt_pow 2 (x 0)).add_const (x 1)).cos)).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' (x 1)).const_add (x 0 ^ 2)).cos).const_add
      (-(x 0))).congr_deriv (by ring)

/-- The function $u_5(x, y) = -x + \cos(x^2 + y)$ satisfies
$10 u_5(\mathbf{x}) + |\partial_0 u_5(\mathbf{x})| - |\partial_1 u_5(\mathbf{x})| -
g_5(\mathbf{x}) = 0$ pointwise on $\mathbb{R}^2$. -/
theorem test5_classical_solution (x : EuclideanSpace ℝ (Fin 2)) :
    stationaryHJOperator 10 test5Hamiltonian
      (x, test5Solution x, gradient test5Solution x) = 0 := by
  obtain ⟨hg0, hg1⟩ := gradient_test5Solution x
  simp only [stationaryHJOperator_apply, test5Hamiltonian, test5Rhs, test5Solution]
  rw [hg0, hg1, abs_neg]
  have habs0 : |-1 - 2 * x 0 * Real.sin (x 0 ^ 2 + x 1)| =
      |1 + 2 * x 0 * Real.sin (x 0 ^ 2 + x 1)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [habs0]
  ring

/-- The function $u_5(x, y) = -x + \cos(x^2 + y)$ is a viscosity solution of
`stationaryHJOperator 10 test5Hamiltonian`. -/
theorem test5_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 10 test5Hamiltonian) test5Solution := by
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_classical contDiff_test5Solution]
  exact test5_classical_solution

end Test5

/-! ### Two-Dimensional Non-Convex Nonsmooth Crease Viscosity Solution -/

section Test6

/-- Nonsmooth crease function $u_6(x, y) = -|2x| + \cos(x^2 + \pi y)$ on $\mathbb{R}^2$. -/
def test6Solution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -|2 * x 0| + Real.cos (x 0 ^ 2 + Real.pi * x 1)

/-- Forcing term $g_6(x, y)$ for the two-dimensional non-convex nonsmooth crease equation. -/
def test6Rhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ x 0 then
    10 * test6Solution x + 2 * |1 + x 0 * Real.sin (x 0 ^ 2 + Real.pi * x 1)| -
      Real.pi * |Real.sin (x 0 ^ 2 + Real.pi * x 1)|
  else
    10 * test6Solution x + 2 * |1 - x 0 * Real.sin (x 0 ^ 2 + Real.pi * x 1)| -
      Real.pi * |Real.sin (x 0 ^ 2 + Real.pi * x 1)|

/-- Non-convex Hamiltonian $H_6(\mathbf{x}, \mathbf{p}) = |p_0| - |p_1| - g_6(\mathbf{x})$
for the two-dimensional nonsmooth crease equation. -/
def test6Hamiltonian (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |z.2 0| - |z.2 1| - test6Rhs z.1

/-- Unedited forcing term for the two-dimensional crease equation containing the factor $2x$ in
place of $x$ inside $|1 \pm 2x \sin(x^2 + \pi y)|$. -/
def test6UnrepairedRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ x 0 then
    10 * test6Solution x + 2 * |1 + 2 * x 0 * Real.sin (x 0 ^ 2 + Real.pi * x 1)| -
      Real.pi * |Real.sin (x 0 ^ 2 + Real.pi * x 1)|
  else
    10 * test6Solution x + 2 * |1 - 2 * x 0 * Real.sin (x 0 ^ 2 + Real.pi * x 1)| -
      Real.pi * |Real.sin (x 0 ^ 2 + Real.pi * x 1)|

/-- Unedited non-convex Hamiltonian $H(\mathbf{x}, \mathbf{p}) = |p_0| - |p_1| -
g_{\mathrm{raw}}(\mathbf{x})$ for the two-dimensional crease equation. -/
def test6UnrepairedHamiltonian (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |z.2 0| - |z.2 1| - test6UnrepairedRhs z.1

/-- The crease function $u_6(x, y) = -|2x| + \cos(x^2 + \pi y)$ is not of class
$C^1(\mathbb{R}^2)$. -/
theorem test6_not_contDiff : ¬ ContDiff ℝ 1 test6Solution := by
  intro hcd
  have hd := hasDerivAt_line_coord (hcd.differentiable one_ne_zero 0) 0
  set d : ℝ := gradient test6Solution 0 0
  have hfun : (fun t : ℝ ↦ test6Solution ((0 : EuclideanSpace ℝ (Fin 2)) +
      t • EuclideanSpace.single 0 1)) = fun t : ℝ ↦ -|2 * t| + Real.cos (t ^ 2) := by
    ext t
    simp [test6Solution]
  rw [hfun] at hd
  have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t ^ 2)) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).cos).congr_deriv (by norm_num)
  have hsub : HasDerivAt (fun t : ℝ ↦ -|2 * t|) d 0 := by
    have heq : (fun t : ℝ ↦ -|2 * t|) = fun t ↦ (-|2 * t| + Real.cos (t ^ 2)) - Real.cos (t ^ 2) :=
      by ext t; ring
    rw [heq]
    exact (hd.sub hcos_d).congr_deriv (sub_zero d)
  have hpos_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[>] 0) (𝓝 (-2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, mul_zero, abs_zero, neg_zero, sub_zero, abs_of_pos (by linarith)]
    field_simp [ht.ne']
  have hd_pos : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[>] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
  have hneg_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[<] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [zero_add, mul_zero, abs_zero, neg_zero, sub_zero, abs_of_neg (by linarith)]
    field_simp [ht.ne]
  have hd_neg : Tendsto (fun t : ℝ ↦ t⁻¹ * (-|2 * (0 + t)| - -|2 * (0 : ℝ)|))
      (𝓝[<] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun t (ht : t < 0) ↦ ht.ne)
  have h1 : d = -2 := tendsto_nhds_unique hd_pos hpos_lim
  have h2 : d = 2 := tendsto_nhds_unique hd_neg hneg_lim
  linarith

private lemma test6_away_from_zero {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ 0 ≠ 0) :
    ContDiffAt ℝ 1 test6Solution x₀ ∧
      stationaryHJOperator 10 test6Hamiltonian
        (x₀, test6Solution x₀, gradient test6Solution x₀) = 0 := by
  have hx0_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hx1_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hcos_cd : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0 ^ 2 + Real.pi * y 1)) :=
    Real.contDiff_cos.comp ((hx0_cd.pow 2).add (contDiff_const.mul hx1_cd))
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · have hev : test6Solution =ᶠ[𝓝 x₀]
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous continuous_const
      filter_upwards [hopen.mem_nhds hx_neg] with y (hy : y 0 < 0)
      dsimp [test6Solution]
      rw [abs_of_neg (by linarith)]
      ring
    have hsmooth_cd : ContDiff ℝ 1
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) :=
      ((contDiff_const.mul hx0_cd).add hcos_cd).of_le (by simp)
    have hgrad_sm :
        gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) x₀ 0 =
          2 * (1 - x₀ 0 * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1)) ∧
        gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) x₀ 1 =
          -Real.pi * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1) := by
      refine gradient_fin2_of_hasDerivAt
        (g := fun s t : ℝ ↦ 2 * s + Real.cos (s ^ 2 + Real.pi * t))
        (hsmooth_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_ ?_
      · exact (((hasDerivAt_id' (x₀ 0)).const_mul 2).add
          (((hasDerivAt_pow 2 (x₀ 0)).add_const (Real.pi * x₀ 1)).cos)).congr_deriv
            (by ring)
      · exact (((((hasDerivAt_id' (x₀ 1)).const_mul Real.pi).const_add
          (x₀ 0 ^ 2)).cos).const_add (2 * x₀ 0)).congr_deriv (by ring)
    have hg0 : gradient test6Solution x₀ 0 =
        2 * (1 - x₀ 0 * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1)) := by
      rw [hev.gradient_eq, hgrad_sm.1]
    have hg1 : gradient test6Solution x₀ 1 =
        -Real.pi * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1) := by
      rw [hev.gradient_eq, hgrad_sm.2]
    refine ⟨hsmooth_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    simp only [stationaryHJOperator_apply, test6Hamiltonian, test6Rhs]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx_neg),
      hg0, hg1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    ring
  · have hev : test6Solution =ᶠ[𝓝 x₀]
        fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      filter_upwards [hopen.mem_nhds hx_pos] with y (hy : 0 < y 0)
      dsimp [test6Solution]
      rw [abs_of_pos (by linarith)]
      ring
    have hsmooth_cd : ContDiff ℝ 1
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) :=
      ((contDiff_const.mul hx0_cd).add hcos_cd).of_le (by simp)
    have hgrad_sm :
        gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) x₀ 0 =
          -2 * (1 + x₀ 0 * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1)) ∧
        gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)) x₀ 1 =
          -Real.pi * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1) := by
      refine gradient_fin2_of_hasDerivAt
        (g := fun s t : ℝ ↦ -2 * s + Real.cos (s ^ 2 + Real.pi * t))
        (hsmooth_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_ ?_
      · exact (((hasDerivAt_id' (x₀ 0)).const_mul (-2)).add
          (((hasDerivAt_pow 2 (x₀ 0)).add_const (Real.pi * x₀ 1)).cos)).congr_deriv
            (by ring)
      · exact (((((hasDerivAt_id' (x₀ 1)).const_mul Real.pi).const_add
          (x₀ 0 ^ 2)).cos).const_add (-2 * x₀ 0)).congr_deriv (by ring)
    have hg0 : gradient test6Solution x₀ 0 =
        -2 * (1 + x₀ 0 * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1)) := by
      rw [hev.gradient_eq, hgrad_sm.1]
    have hg1 : gradient test6Solution x₀ 1 =
        -Real.pi * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1) := by
      rw [hev.gradient_eq, hgrad_sm.2]
    refine ⟨hsmooth_cd.contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    simp only [stationaryHJOperator_apply, test6Hamiltonian, test6Rhs]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos.le h,
      hg0, hg1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    ring

/-- The crease function $u_6(x, y) = -|2x| + \cos(x^2 + \pi y)$ is a viscosity solution of
$10 u(\mathbf{x}) + |\partial_0 u(\mathbf{x})| - |\partial_1 u(\mathbf{x})| - g_6(\mathbf{x}) = 0$
on $\mathbb{R}^2$. -/
theorem test6_viscosity_solution :
    IsPaperViscositySolution (stationaryHJOperator 10 test6Hamiltonian) test6Solution := by
  have hcont : Continuous test6Solution := by
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    exact ((continuous_const.mul hx0).abs.neg).add
      (Real.continuous_cos.comp ((hx0.pow 2).add (continuous_const.mul hx1)))
  rw [isPaperViscositySolution_iff_strictGlobal, isStrictGlobalFirstOrderSolution_iff,
    isStrictGlobalFirstOrderSubsolution_iff, isStrictGlobalFirstOrderSupersolution_iff]
  refine ⟨⟨hcont, fun φ x₀ hφ hmax ↦ ?_⟩, ⟨hcont, fun φ x₀ hφ hmin ↦ ?_⟩⟩
  · by_cases hx₀ : x₀ 0 = 0
    · have hφ_diff : DifferentiableAt ℝ φ x₀ := hφ.differentiable one_ne_zero x₀
      have hd0 := hasDerivAt_line_coord hφ_diff 0
      set g₀ : ℝ → ℝ := fun t ↦ φ (x₀ + t • EuclideanSpace.single 0 1)
      have hlow0 : ∀ t : ℝ, t ≠ 0 →
          -|2 * t| + (Real.cos (t ^ 2 + Real.pi * x₀ 1) - Real.cos (Real.pi * x₀ 1)) ≤
            g₀ t - g₀ 0 := fun t ht ↦ by
        have hx_ne : x₀ + t • EuclideanSpace.single 0 1 ≠ x₀ := by
          intro h
          have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
          simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
            smul_eq_mul, mul_one, add_eq_left] at h0
          exact ht h0
        have h := hmax (x₀ + t • EuclideanSpace.single 0 1) hx_ne
        have hu0 : test6Solution x₀ = Real.cos (Real.pi * x₀ 1) := by
          simp [test6Solution, hx₀]
        have hut : test6Solution (x₀ + t • EuclideanSpace.single 0 1) =
            -|2 * t| + Real.cos (t ^ 2 + Real.pi * x₀ 1) := by
          simp [test6Solution, hx₀]
        have hg0 : g₀ 0 = φ x₀ := by simp [g₀]
        rw [hg0]
        dsimp [g₀]
        linarith
      let h₀ : ℝ → ℝ := fun t ↦ Real.cos (t ^ 2 + Real.pi * x₀ 1) - Real.cos (Real.pi * x₀ 1)
      have hh₀_d : HasDerivAt h₀ 0 0 := by
        have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t ^ 2 + Real.pi * x₀ 1)) 0 0 :=
          (((hasDerivAt_pow 2 (0 : ℝ)).add_const (Real.pi * x₀ 1)).cos).congr_deriv (by ring)
        exact hcos_d.sub_const (Real.cos (Real.pi * x₀ 1))
      have hh₀_zero : h₀ 0 = 0 := by simp [h₀]
      have hbounds0 := corner_max_bounds (c₁ := -2) (c₂ := 2) hd0 hh₀_d hh₀_zero
        (fun t ht ↦ by
          have := hlow0 t ht.ne'
          rw [abs_of_pos (by linarith)] at this
          dsimp [h₀]
          linarith)
        (fun t ht ↦ by
          have := hlow0 t ht.ne
          rw [abs_of_neg (by linarith)] at this
          dsimp [h₀]
          linarith)
      have habs_g0 : |gradient φ x₀ 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hd1 := hasDerivAt_line_coord hφ_diff 1
      have hcos1_d : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * (x₀ 1 + s)))
          (-Real.pi * Real.sin (Real.pi * x₀ 1)) 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).const_add (x₀ 1)).const_mul Real.pi).cos).congr_deriv
          (by rw [add_zero]; ring)
      have hmax1 : IsLocalMax
          (fun s : ℝ ↦ Real.cos (Real.pi * (x₀ 1 + s)) -
            φ (x₀ + s • EuclideanSpace.single 1 1)) 0 := .of_forall fun s ↦ by
        rcases eq_or_ne s 0 with rfl | hs
        · exact le_rfl
        · have hx_ne : x₀ + s • EuclideanSpace.single 1 1 ≠ x₀ := by
            intro h
            have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
              smul_eq_mul, mul_one, add_eq_left] at h1
            exact hs h1
          have h := hmax (x₀ + s • EuclideanSpace.single 1 1) hx_ne
          have hu0 : test6Solution x₀ = Real.cos (Real.pi * (x₀ 1 + 0)) := by
            simp [test6Solution, hx₀]
          have hus : test6Solution (x₀ + s • EuclideanSpace.single 1 1) =
              Real.cos (Real.pi * (x₀ 1 + s)) := by
            simp [test6Solution, hx₀]
          have hφ0 : φ (x₀ + (0 : ℝ) • EuclideanSpace.single 1 1) = φ x₀ := by simp
          dsimp only
          rw [hφ0]
          linarith
      have hderiv1_eq : -Real.pi * Real.sin (Real.pi * x₀ 1) - gradient φ x₀ 1 = 0 :=
        IsLocalMax.hasDerivAt_eq_zero hmax1 (hcos1_d.sub hd1)
      have habs_g1 : |gradient φ x₀ 1| = Real.pi * |Real.sin (Real.pi * x₀ 1)| := by
        rw [show gradient φ x₀ 1 = -Real.pi * Real.sin (Real.pi * x₀ 1) by linarith,
          abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      simp only [stationaryHJOperator_apply, test6Hamiltonian, test6Rhs]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_eq hx₀.symm) h]
      simp only [test6Solution, hx₀, mul_zero, abs_zero, neg_zero, zero_add,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
        abs_one, mul_one]
      rw [habs_g1]
      linarith
    · obtain ⟨hu_cd, heq⟩ := test6_away_from_zero hx₀
      have hloc : IsLocalMax (fun x ↦ test6Solution x - φ x) x₀ := .of_forall fun x ↦
        (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmax x hne).le
      have hfeq : fderiv ℝ φ x₀ = fderiv ℝ test6Solution x₀ :=
        (sub_eq_zero.mp ((fderiv_sub (hu_cd.differentiableAt one_ne_zero)
          (hφ.differentiable one_ne_zero x₀)).symm.trans
          (IsLocalMax.fderiv_eq_zero hloc))).symm
      have hgeq : gradient φ x₀ = gradient test6Solution x₀ := by simp only [gradient, hfeq]
      rw [hgeq, heq]
  · by_cases hx₀ : x₀ 0 = 0
    · exfalso
      have hφ_diff : DifferentiableAt ℝ φ x₀ := hφ.differentiable one_ne_zero x₀
      have hd0 := hasDerivAt_line_coord hφ_diff 0
      set g₀ : ℝ → ℝ := fun t ↦ φ (x₀ + t • EuclideanSpace.single 0 1)
      have hup0 : ∀ t : ℝ, t ≠ 0 →
          g₀ t - g₀ 0 ≤
            -|2 * t| + (Real.cos (t ^ 2 + Real.pi * x₀ 1) - Real.cos (Real.pi * x₀ 1)) :=
        fun t ht ↦ by
          have hx_ne : x₀ + t • EuclideanSpace.single 0 1 ≠ x₀ := by
            intro h
            have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
            simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
              smul_eq_mul, mul_one, add_eq_left] at h0
            exact ht h0
          have h := hmin (x₀ + t • EuclideanSpace.single 0 1) hx_ne
          have hu0 : test6Solution x₀ = Real.cos (Real.pi * x₀ 1) := by
            simp [test6Solution, hx₀]
          have hut : test6Solution (x₀ + t • EuclideanSpace.single 0 1) =
              -|2 * t| + Real.cos (t ^ 2 + Real.pi * x₀ 1) := by
            simp [test6Solution, hx₀]
          have hg0 : g₀ 0 = φ x₀ := by simp [g₀]
          rw [hg0]
          dsimp [g₀]
          linarith
      let h₀ : ℝ → ℝ := fun t ↦ Real.cos (t ^ 2 + Real.pi * x₀ 1) - Real.cos (Real.pi * x₀ 1)
      have hh₀_d : HasDerivAt h₀ 0 0 := by
        have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (t ^ 2 + Real.pi * x₀ 1)) 0 0 :=
          (((hasDerivAt_pow 2 (0 : ℝ)).add_const (Real.pi * x₀ 1)).cos).congr_deriv (by ring)
        exact hcos_d.sub_const (Real.cos (Real.pi * x₀ 1))
      have hh₀_zero : h₀ 0 = 0 := by simp [h₀]
      exact corner_min_false hd0 hh₀_d hh₀_zero (by norm_num : (-2 : ℝ) < 2)
        (fun t ht ↦ by
          have := hup0 t ht.ne'
          rw [abs_of_pos (by linarith)] at this
          dsimp [h₀]
          linarith)
        (fun t ht ↦ by
          have := hup0 t ht.ne
          rw [abs_of_neg (by linarith)] at this
          dsimp [h₀]
          linarith)
    · obtain ⟨hu_cd, heq⟩ := test6_away_from_zero hx₀
      have hloc : IsLocalMin (fun x ↦ test6Solution x - φ x) x₀ := .of_forall fun x ↦
        (eq_or_ne x x₀).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hmin x hne).le
      have hfeq : fderiv ℝ φ x₀ = fderiv ℝ test6Solution x₀ :=
        (sub_eq_zero.mp ((fderiv_sub (hu_cd.differentiableAt one_ne_zero)
          (hφ.differentiable one_ne_zero x₀)).symm.trans
          (IsLocalMin.fderiv_eq_zero hloc))).symm
      have hgeq : gradient φ x₀ = gradient test6Solution x₀ := by simp only [gradient, hfeq]
      rw [hgeq, heq]

/-- Counterexample refuting the unedited 2D crease forcing term `test6UnrepairedRhs`:
$u_6(x, y) = -|2x| + \cos(x^2 + \pi y)$ is not a viscosity solution of
`stationaryHJOperator 10 test6UnrepairedHamiltonian`. -/
theorem not_test6_viscosity_solution_unrepaired :
    ¬ IsPaperViscositySolution
      (stationaryHJOperator 10 test6UnrepairedHamiltonian) test6Solution := by
  intro hsol
  rw [isPaperViscositySolution_iff_strictGlobal,
    isStrictGlobalFirstOrderSolution_iff_isFirstOrderViscositySolutionOn_univ] at hsol
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  have hΩ : IsOpen Ω :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  let u_pos : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ -2 * y 0 + Real.cos (y 0 ^ 2 + Real.pi * y 1)
  have hu_eq : Set.EqOn test6Solution u_pos Ω := fun y (hy : 0 < y 0) ↦ by
    dsimp [test6Solution, u_pos]
    rw [abs_of_pos (by linarith)]
    ring
  have hu_cd : ContDiff ℝ 1 u_pos := by
    have hx0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have hx1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact ((contDiff_const.mul hx0).add
      (Real.contDiff_cos.comp ((hx0.pow 2).add (contDiff_const.mul hx1)))).of_le (by simp)
  have h_on := (hsol.mono hΩ (Set.subset_univ _)).congr (fun _ _ _ _ ↦ rfl) hu_eq
  have hclass := (isFirstOrderViscositySolutionOn_iff_classical hΩ hu_cd.contDiffOn).mp h_on
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) +
      ((Real.pi / 2 - 1) / Real.pi) • EuclideanSpace.single 1 (1 : ℝ)
  have hx₀0 : x₀ 0 = 1 := by simp [x₀]
  have hx₀1 : x₀ 1 = (Real.pi / 2 - 1) / Real.pi := by simp [x₀]
  have hx₀_mem : x₀ ∈ Ω := by
    change 0 < x₀ 0
    rw [hx₀0]; norm_num
  have hphase : x₀ 0 ^ 2 + Real.pi * x₀ 1 = Real.pi / 2 := by
    rw [hx₀0, hx₀1]
    field_simp [Real.pi_pos.ne']
    ring
  have hgrad :
      gradient u_pos x₀ 0 = -2 * (1 + x₀ 0 * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1)) ∧
      gradient u_pos x₀ 1 = -Real.pi * Real.sin (x₀ 0 ^ 2 + Real.pi * x₀ 1) := by
    refine gradient_fin2_of_hasDerivAt
      (g := fun s t : ℝ ↦ -2 * s + Real.cos (s ^ 2 + Real.pi * t))
      (hu_cd.differentiable one_ne_zero x₀) (fun _ ↦ rfl) ?_ ?_
    · exact (((hasDerivAt_id' (x₀ 0)).const_mul (-2)).add
        (((hasDerivAt_pow 2 (x₀ 0)).add_const (Real.pi * x₀ 1)).cos)).congr_deriv (by ring)
    · exact (((((hasDerivAt_id' (x₀ 1)).const_mul Real.pi).const_add
        (x₀ 0 ^ 2)).cos).const_add (-2 * x₀ 0)).congr_deriv (by ring)
  obtain ⟨hg0, hg1⟩ := hgrad
  have hval := hclass x₀ hx₀_mem
  have hsol_eq : test6Solution x₀ = u_pos x₀ := hu_eq hx₀_mem
  simp only [stationaryHJOperator_apply, test6UnrepairedHamiltonian, test6UnrepairedRhs] at hval
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx₀_mem.le h,
    hg0, hg1, hsol_eq, hphase, hx₀0, Real.sin_pi_div_two] at hval
  rw [show (-2 : ℝ) * (1 + 1 * 1) = -4 by norm_num,
    show -Real.pi * 1 = -Real.pi by ring,
    show (1 : ℝ) + 2 * 1 * 1 = 3 by norm_num,
    abs_neg, abs_neg, abs_of_pos Real.pi_pos] at hval
  norm_num at hval
  linarith

end Test6

end Papers.arxiv_2206_09824
