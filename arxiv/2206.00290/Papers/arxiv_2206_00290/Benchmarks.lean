module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas, "Discrete Gradient Flow
Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural
Networks", arXiv:2206.00290 (v1), https://arxiv.org/abs/2206.00290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Space-Time Least-Squares Residual and Exact Benchmark PDE Solutions

This module formalizes the coupled space-time least-squares functional (DGM / PINN) and the exact
Dirichlet and Neumann / JKO parabolic benchmark solutions from Sections 3, 4, and 5 of *Discrete
Gradient Flow Approximations of High Dimensional Evolution Partial Differential Equations via Deep
Neural Networks* (`arXiv:2206.00290v1`).

## Main declarations

- **Coupled space-time least-squares functional** (`\label{LS}`):
  - `Papers.«arxiv-2206.00290».spatialLaplacian`, `Papers.«arxiv-2206.00290».heatPdeResidual`,
    `Papers.«arxiv-2206.00290».boundaryResidual`, and
    `Papers.«arxiv-2206.00290».heatSpaceTimeLeastSquares`: coupled interior PDE,
    Robin/Dirichlet/Neumann boundary, and initial-condition `L²` residual functional of a candidate
    `w(t, x)`, nonnegativity, a.e. vanishing equivalence, and exact vanishing on both
    `dirichletBenchmarkSol` and `neumannBenchmarkSol`.
- **Exact benchmark PDE solutions** (Sections 4 and 5):
  - `Papers.«arxiv-2206.00290».dirichletBenchmarkSol`: `u(t, x) = sin t · sin (∑ᵢ xᵢ)` and its
    exact time derivative, gradient, Laplacian, and forcing
    `F(t, x) = (cos t + d sin t) sin (∑ᵢ xᵢ)`.
  - `Papers.«arxiv-2206.00290».neumannBenchmarkSol`:
    `u(t, x) = (1 / 2) (exp (-d π² t) ∏ᵢ cos (π xᵢ) + 2)`, proving it satisfies the homogeneous
    heat equation `∂ₜu - Δu = 0`, homogeneous Neumann boundary conditions `∂ᵢu = 0` on
    `∂([0, 1]ᵈ)`, strict positivity `u(t, x) > 0` for `t ≥ 0`, exact vanishing of
    `heatSpaceTimeLeastSquares`, and unit integral `∫_{[0, 1]ᵈ} u(t, x) dx = 1` for `d ≥ 1`.

## Source correspondence

From `Operations-Research-template.tex` (`arXiv:2206.00290v1`):

- `\label{LS}`: `spatialLaplacian`, `heatPdeResidual`, `boundaryResidual`,
  `heatSpaceTimeLeastSquares`, `heatSpaceTimeLeastSquares_nonneg`,
  `heatSpaceTimeLeastSquares_eq_zero_iff`,
  `heatSpaceTimeLeastSquares_dirichletBenchmarkSol_eq_zero`,
  `heatSpaceTimeLeastSquares_neumannBenchmarkSol_eq_zero`.
- Section 4 exact solution (`Operations-Research-template.tex`, line 727):
  `dirichletBenchmarkSol`, `dirichletBenchmarkForcing`, `hasDerivAt_dirichletBenchmarkSol_time`,
  `hasDerivAt_dirichletBenchmarkSol_coord`, `dirichletBenchmarkSol_heat_eq`,
  `dirichletBenchmarkSol_initial`.
- Section 5 exact solution (`Operations-Research-template.tex`, line 876):
  `neumannBenchmarkSol`, `hasDerivAt_neumannBenchmarkSol_time`,
  `hasDerivAt_neumannBenchmarkSol_coord`, `neumannBenchmarkSol_heat_eq`,
  `neumannBenchmarkSol_neumann_zero`, `neumannBenchmarkSol_neumann_one`,
  `neumannBenchmarkSol_pos`, `neumannBenchmarkSol_initial`,
  `neumannBenchmarkSol_integral_unitCube`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00290

open MeasureTheory Set

/-! ### Space-Time Least-Squares Residual Functional (DGM / PINN) -/

section LeastSquares

/-- Spatial Laplacian `Δ_x w(t, x) = ∑_j ∂²w/∂x_j²` of a space-time scalar function
`w : ℝ → (Fin d → ℝ) → ℝ`. -/
def spatialLaplacian {d : ℕ} (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, deriv (fun s ↦ deriv (fun r ↦ w t (Function.update x j r)) s) (x j)

lemma spatialLaplacian_def {d : ℕ} (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialLaplacian w t x =
      ∑ j : Fin d, deriv (fun s ↦ deriv (fun r ↦ w t (Function.update x j r)) s) (x j) := by rfl

/-- Pointwise heat-equation residual `r_pde(w)(t, x) = ∂_t w(t, x) - Δ_x w(t, x) - F(t, x)`. -/
def heatPdeResidual {d : ℕ} (F : ℝ → (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s ↦ w s x) t - spatialLaplacian w t x - F t x

lemma heatPdeResidual_def {d : ℕ} (F : ℝ → (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) :
    heatPdeResidual F w t x = deriv (fun s ↦ w s x) t - spatialLaplacian w t x - F t x := by rfl

/-- Pointwise Robin/Dirichlet/Neumann boundary residual
`r_bc(w)(t, x) = α w(t, x) + β (n(x) · ∇_x w(t, x)) - g(t, x)`. -/
def boundaryResidual {d : ℕ} (α β : ℝ) (nVec : (Fin d → ℝ) → Fin d → ℝ)
    (g : ℝ → (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  α * w t x +
    β * (∑ j : Fin d, nVec x j * deriv (fun s ↦ w t (Function.update x j s)) (x j)) - g t x

lemma boundaryResidual_def {d : ℕ} (α β : ℝ) (nVec : (Fin d → ℝ) → Fin d → ℝ)
    (g : ℝ → (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    boundaryResidual α β nVec g w t x =
      α * w t x +
        β * (∑ j : Fin d, nVec x j * deriv (fun s ↦ w t (Function.update x j s)) (x j)) -
        g t x := by rfl

/-- The coupled space-time least-squares functional for the parabolic IBVP
`∂_t u - Δ u = F` on `(0, T] × Ω`, `α u + β (n · ∇ u) = g` on `(0, T] × ∂Ω`, and `u(0, ·) = u_0`
on `Ω`, integrated against interior space-time measure `μ_int`, boundary space-time measure
`μ_bc`, and spatial initial measure `μ_ic`:
`J_LS(w) = ∫ (∂_t w - Δ w - F)² dμ_int + ∫ (α w + β (n · ∇ w) - g)² dμ_bc
  + ∫ (w(0, ·) - u_0)² dμ_ic`. -/
def heatSpaceTimeLeastSquares {d : ℕ}
    (μInt μBc : Measure (ℝ × (Fin d → ℝ))) (μIc : Measure (Fin d → ℝ))
    (F : ℝ → (Fin d → ℝ) → ℝ)
    (α β : ℝ) (nVec : (Fin d → ℝ) → Fin d → ℝ) (g : ℝ → (Fin d → ℝ) → ℝ)
    (u0 : (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt) +
    (∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc) +
    (∫ x, (w 0 x - u0 x) ^ 2 ∂μIc)

lemma heatSpaceTimeLeastSquares_def {d : ℕ}
    (μInt μBc : Measure (ℝ × (Fin d → ℝ))) (μIc : Measure (Fin d → ℝ))
    (F : ℝ → (Fin d → ℝ) → ℝ)
    (α β : ℝ) (nVec : (Fin d → ℝ) → Fin d → ℝ) (g : ℝ → (Fin d → ℝ) → ℝ)
    (u0 : (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ) :
    heatSpaceTimeLeastSquares μInt μBc μIc F α β nVec g u0 w =
      (∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt) +
        (∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc) +
        (∫ x, (w 0 x - u0 x) ^ 2 ∂μIc) := by rfl

/-- The coupled space-time least-squares functional is nonnegative for every candidate `w`. -/
theorem heatSpaceTimeLeastSquares_nonneg {d : ℕ}
    (μInt μBc : Measure (ℝ × (Fin d → ℝ))) (μIc : Measure (Fin d → ℝ))
    (F : ℝ → (Fin d → ℝ) → ℝ)
    (α β : ℝ) (nVec : (Fin d → ℝ) → Fin d → ℝ) (g : ℝ → (Fin d → ℝ) → ℝ)
    (u0 : (Fin d → ℝ) → ℝ) (w : ℝ → (Fin d → ℝ) → ℝ) :
    0 ≤ heatSpaceTimeLeastSquares μInt μBc μIc F α β nVec g u0 w := by
  rw [heatSpaceTimeLeastSquares_def]
  have h1 : 0 ≤ ∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x, (w 0 x - u0 x) ^ 2 ∂μIc :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Under square-integrability of the three residuals, the space-time least-squares functional
vanishes if and only if `w` simultaneously satisfies the heat equation `μ_int`-a.e., the boundary
condition `μ_bc`-a.e., and the initial condition `μ_ic`-a.e. -/
theorem heatSpaceTimeLeastSquares_eq_zero_iff {d : ℕ}
    {μInt μBc : Measure (ℝ × (Fin d → ℝ))} {μIc : Measure (Fin d → ℝ)}
    {F : ℝ → (Fin d → ℝ) → ℝ}
    {α β : ℝ} {nVec : (Fin d → ℝ) → Fin d → ℝ} {g : ℝ → (Fin d → ℝ) → ℝ}
    {u0 : (Fin d → ℝ) → ℝ} {w : ℝ → (Fin d → ℝ) → ℝ}
    (hInt : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ heatPdeResidual F w p.1 p.2 ^ 2) μInt)
    (hBc : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ boundaryResidual α β nVec g w p.1 p.2 ^ 2) μBc)
    (hIc : Integrable (fun x : Fin d → ℝ ↦ (w 0 x - u0 x) ^ 2) μIc) :
    heatSpaceTimeLeastSquares μInt μBc μIc F α β nVec g u0 w = 0 ↔
      (∀ᵐ p ∂μInt, heatPdeResidual F w p.1 p.2 = 0) ∧
      (∀ᵐ p ∂μBc, boundaryResidual α β nVec g w p.1 p.2 = 0) ∧
      (∀ᵐ x ∂μIc, w 0 x = u0 x) := by
  rw [heatSpaceTimeLeastSquares_def]
  have h1 : 0 ≤ ∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x, (w 0 x - u0 x) ^ 2 ∂μIc := integral_nonneg fun _ ↦ sq_nonneg _
  constructor
  · intro h0
    have hi1 : ∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt = 0 := by linarith
    have hi2 : ∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc = 0 := by linarith
    have hi3 : ∫ x, (w 0 x - u0 x) ^ 2 ∂μIc = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hInt).mp hi1
      exact hae.mono fun p hp ↦ sq_eq_zero_iff.mp hp
    · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hBc).mp hi2
      exact hae.mono fun p hp ↦ sq_eq_zero_iff.mp hp
    · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIc).mp hi3
      exact hae.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro ⟨ha1, ha2, ha3⟩
    have hi1 : ∫ p, heatPdeResidual F w p.1 p.2 ^ 2 ∂μInt = 0 := by
      have hae : (fun p : ℝ × (Fin d → ℝ) ↦ heatPdeResidual F w p.1 p.2 ^ 2) =ᵐ[μInt]
          fun _ ↦ (0 : ℝ) := ha1.mono fun p hp ↦ by simp [hp]
      rw [integral_congr_ae hae, integral_zero]
    have hi2 : ∫ p, boundaryResidual α β nVec g w p.1 p.2 ^ 2 ∂μBc = 0 := by
      have hae : (fun p : ℝ × (Fin d → ℝ) ↦ boundaryResidual α β nVec g w p.1 p.2 ^ 2) =ᵐ[μBc]
          fun _ ↦ (0 : ℝ) := ha2.mono fun p hp ↦ by simp [hp]
      rw [integral_congr_ae hae, integral_zero]
    have hi3 : ∫ x, (w 0 x - u0 x) ^ 2 ∂μIc = 0 := by
      have hae : (fun x : Fin d → ℝ ↦ (w 0 x - u0 x) ^ 2) =ᵐ[μIc] fun _ ↦ (0 : ℝ) :=
        ha3.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae, integral_zero]
    linarith

end LeastSquares

/-! ### Exact Benchmark PDE Solutions -/

section BenchmarkSolutions

/-- Parabolic Dirichlet benchmark solution `u(t, x) = sin(t) · sin(∑ᵢ xᵢ)`. -/
def dirichletBenchmarkSol {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sin t * Real.sin (∑ i : Fin d, x i)

lemma dirichletBenchmarkSol_def {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    dirichletBenchmarkSol t x = Real.sin t * Real.sin (∑ i : Fin d, x i) := by rfl

/-- The forcing term `F(t, x) = (cos(t) + d · sin(t)) · sin(∑ᵢ xᵢ)` corresponding to
`∂ₜu - Δu = F` for `dirichletBenchmarkSol`. -/
def dirichletBenchmarkForcing {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (Real.cos t + (d : ℝ) * Real.sin t) * Real.sin (∑ i : Fin d, x i)

lemma dirichletBenchmarkForcing_def {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    dirichletBenchmarkForcing t x =
      (Real.cos t + (d : ℝ) * Real.sin t) * Real.sin (∑ i : Fin d, x i) := by rfl

/-- Initial condition of `dirichletBenchmarkSol`: `u(0, x) = 0`. -/
@[simp]
theorem dirichletBenchmarkSol_initial {d : ℕ} (x : Fin d → ℝ) :
    dirichletBenchmarkSol 0 x = 0 := by
  simp [dirichletBenchmarkSol_def]

/-- Exact time derivative of `dirichletBenchmarkSol`:
`∂ₜ u(t, x) = cos(t) · sin(∑ᵢ xᵢ)`. -/
theorem hasDerivAt_dirichletBenchmarkSol_time {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s ↦ dirichletBenchmarkSol s x)
      (Real.cos t * Real.sin (∑ i : Fin d, x i)) t := by
  simpa [dirichletBenchmarkSol_def] using
    (Real.hasDerivAt_sin t).mul_const (Real.sin (∑ i : Fin d, x i))

/-- Exact first partial derivative of `dirichletBenchmarkSol` along coordinate `j`:
`∂ⱼ u(t, x) = sin(t) · cos(∑ᵢ xᵢ)`. -/
theorem hasDerivAt_dirichletBenchmarkSol_coord {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s ↦ dirichletBenchmarkSol t (Function.update x j s))
      (Real.sin t * Real.cos (∑ i : Fin d, x i)) (x j) := by
  have hsum : ∀ s : ℝ, (∑ i : Fin d, Function.update x j s i) =
      s + ∑ i ∈ Finset.univ.erase j, x i := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) s x
  have hsum0 : x j + ∑ i ∈ Finset.univ.erase j, x i = ∑ i : Fin d, x i := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hfn : (fun s ↦ dirichletBenchmarkSol t (Function.update x j s)) =
      fun s ↦ Real.sin t * Real.sin (s + ∑ i ∈ Finset.univ.erase j, x i) := by
    ext s; rw [dirichletBenchmarkSol_def, hsum]
  rw [hfn]
  have hd : HasDerivAt (fun s ↦ Real.sin (s + ∑ i ∈ Finset.univ.erase j, x i))
      (Real.cos (x j + ∑ i ∈ Finset.univ.erase j, x i) * 1) (x j) :=
    (Real.hasDerivAt_sin _).comp (x j) ((hasDerivAt_id (x j)).add_const _)
  simpa [hsum0] using hd.const_mul (Real.sin t)

/-- Exact second partial derivative of `dirichletBenchmarkSol` along coordinate `j`:
`∂ⱼ² u(t, x) = -sin(t) · sin(∑ᵢ xᵢ) = -u(t, x)`. -/
theorem hasDerivAt_dirichletBenchmarkSol_coord_second {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ dirichletBenchmarkSol t (Function.update x j r)) s)
      (-Real.sin t * Real.sin (∑ i : Fin d, x i)) (x j) := by
  have hderiv : ∀ s : ℝ, deriv (fun r ↦ dirichletBenchmarkSol t (Function.update x j r)) s =
      Real.sin t * Real.cos (s + ∑ i ∈ Finset.univ.erase j, x i) := by
    intro s
    have h1 := hasDerivAt_dirichletBenchmarkSol_coord t (Function.update x j s) j
    have hupd : Function.update (Function.update x j s) j = Function.update x j := by
      ext r i; simp [Function.update_idem]
    rw [Function.update_self, hupd] at h1
    have hsum : (∑ i : Fin d, Function.update x j s i) =
        s + ∑ i ∈ Finset.univ.erase j, x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) s x
    rw [hsum] at h1
    exact h1.deriv
  have hsum0 : x j + ∑ i ∈ Finset.univ.erase j, x i = ∑ i : Fin d, x i := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hfn : (fun s ↦ deriv (fun r ↦ dirichletBenchmarkSol t (Function.update x j r)) s) =
      fun s ↦ Real.sin t * Real.cos (s + ∑ i ∈ Finset.univ.erase j, x i) := funext hderiv
  rw [hfn]
  have hd : HasDerivAt (fun s ↦ Real.cos (s + ∑ i ∈ Finset.univ.erase j, x i))
      (-Real.sin (x j + ∑ i ∈ Finset.univ.erase j, x i) * 1) (x j) :=
    (Real.hasDerivAt_cos _).comp (x j) ((hasDerivAt_id (x j)).add_const _)
  have hmul := hd.const_mul (Real.sin t)
  simpa [hsum0, mul_neg, neg_mul] using hmul

/-- Exact PDE verification for `dirichletBenchmarkSol`:
`∂ₜu(t, x) - ∑ⱼ ∂ⱼ²u(t, x) = (cos t + d · sin t) · sin(∑ᵢ xᵢ)`. -/
theorem dirichletBenchmarkSol_heat_eq {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s ↦ dirichletBenchmarkSol s x) t -
      ∑ j : Fin d, deriv (fun s ↦ deriv (fun r ↦
        dirichletBenchmarkSol t (Function.update x j r)) s) (x j) =
      dirichletBenchmarkForcing t x := by
  rw [(hasDerivAt_dirichletBenchmarkSol_time t x).deriv]
  have hlap : ∀ j : Fin d,
      deriv (fun s ↦ deriv (fun r ↦ dirichletBenchmarkSol t (Function.update x j r)) s) (x j) =
        -Real.sin t * Real.sin (∑ i : Fin d, x i) := fun j ↦
    (hasDerivAt_dirichletBenchmarkSol_coord_second t x j).deriv
  simp_rw [hlap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [dirichletBenchmarkForcing_def]
  ring

/-- The coupled space-time least-squares functional vanishes identically at the exact Dirichlet
benchmark solution `dirichletBenchmarkSol` (with `α = 1`, `β = 0`, Dirichlet trace
`g = dirichletBenchmarkSol`, and initial data `u_0 = 0`). -/
theorem heatSpaceTimeLeastSquares_dirichletBenchmarkSol_eq_zero {d : ℕ}
    (μInt μBc : Measure (ℝ × (Fin d → ℝ))) (μIc : Measure (Fin d → ℝ))
    (nVec : (Fin d → ℝ) → Fin d → ℝ) :
    heatSpaceTimeLeastSquares μInt μBc μIc
      dirichletBenchmarkForcing 1 0 nVec dirichletBenchmarkSol (fun _ ↦ 0)
      dirichletBenchmarkSol = 0 := by
  rw [heatSpaceTimeLeastSquares_def]
  have hpde : ∀ p : ℝ × (Fin d → ℝ),
      heatPdeResidual dirichletBenchmarkForcing dirichletBenchmarkSol p.1 p.2 ^ 2 = 0 := by
    intro p
    rw [heatPdeResidual_def, spatialLaplacian_def, dirichletBenchmarkSol_heat_eq]
    simp
  have hbc : ∀ p : ℝ × (Fin d → ℝ),
      boundaryResidual 1 0 nVec dirichletBenchmarkSol dirichletBenchmarkSol p.1 p.2 ^ 2 = 0 := by
    intro p
    simp [boundaryResidual_def]
  simp [hpde, hbc]

/-- Parabolic Neumann / JKO benchmark solution
`u(t, x) = (1 / 2) · (exp (-d π² t) · ∏ᵢ cos (π xᵢ) + 2)`. -/
def neumannBenchmarkSol {d : ℕ} (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) * (∏ i : Fin d, Real.cos (Real.pi * x i)) +
    2)

lemma neumannBenchmarkSol_def {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    neumannBenchmarkSol t x =
      (1 / 2 : ℝ) * (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)) + 2) := by rfl

/-- Initial condition of `neumannBenchmarkSol`:
`u(0, x) = (1 / 2) · (∏ᵢ cos (π xᵢ) + 2)`. -/
@[simp]
theorem neumannBenchmarkSol_initial {d : ℕ} (x : Fin d → ℝ) :
    neumannBenchmarkSol 0 x =
      (1 / 2 : ℝ) * ((∏ i : Fin d, Real.cos (Real.pi * x i)) + 2) := by
  simp [neumannBenchmarkSol_def]

/-- Strict positivity of `neumannBenchmarkSol`: `u(t, x) > 0` for all `t ≥ 0` and all `x ∈ ℝᵈ`
(in fact `u(t, x) ≥ 1 / 2`). -/
theorem neumannBenchmarkSol_pos {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℝ) :
    0 < neumannBenchmarkSol t x := by
  rw [neumannBenchmarkSol_def]
  have hexp_le : Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ (d : ℝ) * Real.pi ^ 2 * t := by positivity
    linarith
  have hprod_abs : |∏ i : Fin d, Real.cos (Real.pi * x i)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin d))) (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha]
    have h1 : |Real.cos (Real.pi * x a)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : 0 ≤ ∏ i ∈ s, |Real.cos (Real.pi * x i)| :=
      Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [abs_nonneg (Real.cos (Real.pi * x a))]
  have hprod_ge : -1 ≤ ∏ i : Fin d, Real.cos (Real.pi * x i) := (abs_le.mp hprod_abs).1
  have hexp_pos : 0 < Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) := Real.exp_pos _
  nlinarith

/-- Exact time derivative of `neumannBenchmarkSol`:
`∂ₜu(t, x) = -(1 / 2) d π² exp (-d π² t) ∏ᵢ cos (π xᵢ)`. -/
theorem hasDerivAt_neumannBenchmarkSol_time {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s ↦ neumannBenchmarkSol s x)
      (-(1 / 2 : ℝ) * (d : ℝ) * Real.pi ^ 2 * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (∏ i : Fin d, Real.cos (Real.pi * x i))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(d : ℝ) * Real.pi ^ 2 * s) (-(d : ℝ) * Real.pi ^ 2) t := by
    have h := (hasDerivAt_id t).const_mul (-(d : ℝ) * Real.pi ^ 2)
    simpa only [id_eq, mul_one] using h
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(d : ℝ) * Real.pi ^ 2 * s))
      (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) * (-(d : ℝ) * Real.pi ^ 2)) t :=
    hlin.exp
  have hmul := ((hexp.mul_const (∏ i : Fin d, Real.cos (Real.pi * x i))).add_const 2).const_mul
    (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) *
      (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) * (-(d : ℝ) * Real.pi ^ 2) *
        (∏ i : Fin d, Real.cos (Real.pi * x i))) =
      -(1 / 2 : ℝ) * (d : ℝ) * Real.pi ^ 2 * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)) := by ring
  rw [heq] at hmul
  exact hmul

/-- Exact first partial derivative of `neumannBenchmarkSol` along coordinate `j`:
`∂ⱼu(t, x) = -(1 / 2) π exp (-d π² t) sin (π xⱼ) ∏_{i ≠ j} cos (π xᵢ)`. -/
theorem hasDerivAt_neumannBenchmarkSol_coord {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s ↦ neumannBenchmarkSol t (Function.update x j s))
      (-(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * x j) *
        (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i))) (x j) := by
  have hprod : ∀ s : ℝ, (∏ i : Fin d, Real.cos (Real.pi * Function.update x j s i)) =
      Real.cos (Real.pi * s) * ∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i) := by
    intro s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hfn : (fun s ↦ neumannBenchmarkSol t (Function.update x j s)) =
      fun s ↦ (1 / 2 : ℝ) * (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (Real.cos (Real.pi * s) * ∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) + 2) := by
    ext s; rw [neumannBenchmarkSol_def, hprod]
  rw [hfn]
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * x j) * Real.pi) (x j) :=
    (Real.hasDerivAt_cos _).comp (x j) (by simpa using (hasDerivAt_id (x j)).const_mul Real.pi)
  have hd := (((hcos.mul_const (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i))).const_mul
    (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t))).add_const 2).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) * (Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
      (-Real.sin (Real.pi * x j) * Real.pi *
        ∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i))) =
      -(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * x j) *
        (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) := by ring
  rw [heq] at hd
  exact hd

/-- Exact second partial derivative of `neumannBenchmarkSol` along coordinate `j`:
`∂ⱼ²u(t, x) = -(1 / 2) π² exp (-d π² t) ∏ᵢ cos (π xᵢ)`. -/
theorem hasDerivAt_neumannBenchmarkSol_coord_second {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ neumannBenchmarkSol t (Function.update x j r)) s)
      (-(1 / 2 : ℝ) * Real.pi ^ 2 * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (∏ i : Fin d, Real.cos (Real.pi * x i))) (x j) := by
  have hderiv : ∀ s : ℝ, deriv (fun r ↦ neumannBenchmarkSol t (Function.update x j r)) s =
      -(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * s) *
        (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) := by
    intro s
    have h1 := hasDerivAt_neumannBenchmarkSol_coord t (Function.update x j s) j
    have hupd : Function.update (Function.update x j s) j = Function.update x j := by
      ext r i; simp [Function.update_idem]
    rw [Function.update_self, hupd] at h1
    have hprod : (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * Function.update x j s i)) =
        ∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod] at h1
    exact h1.deriv
  have hfn : (fun s ↦ deriv (fun r ↦ neumannBenchmarkSol t (Function.update x j r)) s) =
      fun s ↦ -(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * s) *
        (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) := funext hderiv
  rw [hfn]
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.cos (Real.pi * x j) * Real.pi) (x j) :=
    (Real.hasDerivAt_sin _).comp (x j) (by simpa using (hasDerivAt_id (x j)).const_mul Real.pi)
  have hd := (hsin.const_mul
    (-(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t))).mul_const
    (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i))
  have hprod0 : Real.cos (Real.pi * x j) *
      (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) =
      ∏ i : Fin d, Real.cos (Real.pi * x i) :=
    Finset.mul_prod_erase Finset.univ (fun i ↦ Real.cos (Real.pi * x i)) (Finset.mem_univ j)
  have heq : -(1 / 2 : ℝ) * Real.pi * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
      (Real.cos (Real.pi * x j) * Real.pi) *
      (∏ i ∈ Finset.univ.erase j, Real.cos (Real.pi * x i)) =
      -(1 / 2 : ℝ) * Real.pi ^ 2 * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)) := by
    rw [← hprod0]
    ring
  rw [heq] at hd
  exact hd

/-- Exact homogeneous heat equation verification for `neumannBenchmarkSol`:
`∂ₜu(t, x) - Δu(t, x) = 0`. -/
theorem neumannBenchmarkSol_heat_eq {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s ↦ neumannBenchmarkSol s x) t -
      ∑ j : Fin d, deriv (fun s ↦ deriv (fun r ↦
        neumannBenchmarkSol t (Function.update x j r)) s) (x j) = 0 := by
  rw [(hasDerivAt_neumannBenchmarkSol_time t x).deriv]
  have hlap : ∀ j : Fin d,
      deriv (fun s ↦ deriv (fun r ↦ neumannBenchmarkSol t (Function.update x j r)) s) (x j) =
        -(1 / 2 : ℝ) * Real.pi ^ 2 * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t) *
          (∏ i : Fin d, Real.cos (Real.pi * x i)) := fun j ↦
    (hasDerivAt_neumannBenchmarkSol_coord_second t x j).deriv
  simp_rw [hlap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Homogeneous Neumann boundary condition on faces `xⱼ = 0`: `∂ⱼu(t, x) = 0`. -/
theorem neumannBenchmarkSol_neumann_zero {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d)
    (hx : x j = 0) :
    deriv (fun s ↦ neumannBenchmarkSol t (Function.update x j s)) (x j) = 0 := by
  rw [(hasDerivAt_neumannBenchmarkSol_coord t x j).deriv, hx]
  simp

/-- Homogeneous Neumann boundary condition on faces `xⱼ = 1`: `∂ⱼu(t, x) = 0`. -/
theorem neumannBenchmarkSol_neumann_one {d : ℕ} (t : ℝ) (x : Fin d → ℝ) (j : Fin d)
    (hx : x j = 1) :
    deriv (fun s ↦ neumannBenchmarkSol t (Function.update x j s)) (x j) = 0 := by
  rw [(hasDerivAt_neumannBenchmarkSol_coord t x j).deriv, hx]
  simp

/-- The coupled space-time least-squares functional vanishes at the exact homogeneous Neumann
benchmark solution `neumannBenchmarkSol` (with `F = 0`, `α = 0`, `β = 1`, `g = 0`, and initial
data `u_0 = neumannBenchmarkSol 0`) whenever `μ_bc`-a.e. boundary point lies on a face `xⱼ ∈ {0, 1}`
of `[0, 1]ᵈ` with normal vector aligned to coordinate `j`. -/
theorem heatSpaceTimeLeastSquares_neumannBenchmarkSol_eq_zero {d : ℕ}
    (μInt μBc : Measure (ℝ × (Fin d → ℝ))) (μIc : Measure (Fin d → ℝ))
    (nVec : (Fin d → ℝ) → Fin d → ℝ)
    (hnVec : ∀ᵐ p ∂μBc, ∃ j : Fin d,
      (p.2 j = 0 ∨ p.2 j = 1) ∧ ∀ k : Fin d, k ≠ j → nVec p.2 k = 0) :
    heatSpaceTimeLeastSquares μInt μBc μIc
      (fun _ _ ↦ 0) 0 1 nVec (fun _ _ ↦ 0) (fun x ↦ neumannBenchmarkSol 0 x)
      neumannBenchmarkSol = 0 := by
  rw [heatSpaceTimeLeastSquares_def]
  have hpde : ∀ p : ℝ × (Fin d → ℝ),
      heatPdeResidual (fun _ _ ↦ 0) neumannBenchmarkSol p.1 p.2 ^ 2 = 0 := by
    intro p
    rw [heatPdeResidual_def, spatialLaplacian_def, neumannBenchmarkSol_heat_eq]
    simp
  have hbc : (fun p : ℝ × (Fin d → ℝ) ↦
      boundaryResidual 0 1 nVec (fun _ _ ↦ 0) neumannBenchmarkSol p.1 p.2 ^ 2) =ᵐ[μBc]
      fun _ ↦ (0 : ℝ) := by
    refine hnVec.mono fun p hp ↦ ?_
    obtain ⟨j, hj, hzero⟩ := hp
    have hsum : ∑ k : Fin d, nVec p.2 k *
        deriv (fun s ↦ neumannBenchmarkSol p.1 (Function.update p.2 k s)) (p.2 k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j
      · subst hk
        rcases hj with hj0 | hj1
        · rw [neumannBenchmarkSol_neumann_zero p.1 p.2 k hj0, mul_zero]
        · rw [neumannBenchmarkSol_neumann_one p.1 p.2 k hj1, mul_zero]
      · rw [hzero k hk, zero_mul]
    simp [boundaryResidual_def, hsum]
  rw [integral_congr_ae hbc, integral_zero]
  simp [hpde]

/-- Unit probability mass of `neumannBenchmarkSol` on the unit cube `[0, 1]ᵈ` for every `d ≥ 1`
and every time `t : ℝ`: `∫ x in [0, 1]ᵈ, u(t, x) dx = 1`. Together with `neumannBenchmarkSol_pos`,
this certifies that `u(t, ·)` is a genuine probability density on `[0, 1]ᵈ` for all `t ≥ 0`. -/
theorem neumannBenchmarkSol_integral_unitCube {d : ℕ} (hd : 0 < d) (t : ℝ) :
    ∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1), neumannBenchmarkSol t x = 1 := by
  have hcos_int : ∫ r in Set.Icc (0 : ℝ) 1, Real.cos (Real.pi * r) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * r)) r := by
      intro r _
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
          (Real.cos (Real.pi * r) * Real.pi) r :=
        (Real.hasDerivAt_sin _).comp r (by simpa using (hasDerivAt_id r).const_mul Real.pi)
      have h2 := h1.div_const Real.pi
      simpa [mul_div_cancel_right₀ _ Real.pi_ne_zero] using h2
    have hcont : Continuous fun r : ℝ ↦ Real.cos (Real.pi * r) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp
  have hprod_int : ∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
      (∏ i : Fin d, Real.cos (Real.pi * x i)) = 0 := by
    have hrest : (volume : Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
      change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = _
      exact Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
        (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
    rw [hrest,
      integral_fintype_prod_eq_prod (f := fun (_ : Fin d) (r : ℝ) ↦ Real.cos (Real.pi * r))]
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    obtain ⟨i0⟩ := ‹Nonempty (Fin d)›
    exact Finset.prod_eq_zero (Finset.mem_univ i0) hcos_int
  have hcube_vol : (volume : Measure (Fin d → ℝ)).real
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have hsplit : (fun x : Fin d → ℝ ↦ neumannBenchmarkSol t x) =
      fun x ↦ ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t)) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)) + (1 : ℝ) := by
    ext x; rw [neumannBenchmarkSol_def]; ring
  have hcont_prod : Continuous fun x : Fin d → ℝ ↦
      ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t)) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)) := by fun_prop
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint1 : IntegrableOn (fun x : Fin d → ℝ ↦
      ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * Real.pi ^ 2 * t)) *
        (∏ i : Fin d, Real.cos (Real.pi * x i)))
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    hcont_prod.continuousOn.integrableOn_compact hcomp
  have hint2 : IntegrableOn (fun _ : Fin d → ℝ ↦ (1 : ℝ))
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_compact hcomp
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, hprod_int, mul_zero, zero_add,
    setIntegral_const, smul_eq_mul, mul_one, hcube_vol]

end BenchmarkSolutions

end Papers.arxiv_2206_00290
