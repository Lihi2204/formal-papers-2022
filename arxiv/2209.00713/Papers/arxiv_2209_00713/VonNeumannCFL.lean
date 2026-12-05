module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Von Neumann Stability and Sharp 6/7 CFL Analysis on Unbounded Staggered Grids

This module formalizes the von Neumann stability and Courant-Friedrichs-Lewy (CFL) analysis in
Lean under standard Lean axioms for the prototype one-dimensional first-order acoustic/elastic wave
system with unit density and unit wave speed discretized by the fourth-order staggered-grid finite
difference stencil $\Delta x^{-1}[\frac{1}{24}, -\frac{9}{8}, \frac{9}{8}, -\frac{1}{24}]$ in space
and the staggered leapfrog scheme in time on an unbounded spatial domain.

## Main declarations

* `Papers.arxiv_2209_00713.interiorStencilM`, `Papers.arxiv_2209_00713.interiorStencilN`:
  fourth-order staggered spatial finite-difference operators mapping $M$-grid fields to $N$-grid
  fields and $N$-grid fields to $M$-grid fields on $\mathbb{Z}$, together with real-valued
  counterparts `interiorStencilMReal` and `interiorStencilNReal` and cubic polynomial exactness.
* `Papers.arxiv_2209_00713.IsStaggeredLeapfrogUnbounded`,
  `Papers.arxiv_2209_00713.staggeredLeapfrog_secondOrder_sigma`: coupled staggered leapfrog time
  integration on $\mathbb{Z} \times \mathbb{Z}$ and elimination of the half-step velocity field to
  obtain the symmetric seven-point second-order stencil for $\sigma$.
* `Papers.arxiv_2209_00713.dispersionPoly`, `Papers.arxiv_2209_00713.dispersionBeta`,
  `Papers.arxiv_2209_00713.planeWaveMode`,
  `Papers.arxiv_2209_00713.planeWaveMode_dispersion_relation`: plane-wave Fourier mode
  $e^{\alpha t} e^{\mathrm{i} k x}$, cubic cosine dispersion polynomial
  $\beta(\theta) = \frac{1}{72}\cos^3\theta - \frac{3}{8}\cos^2\theta + \frac{65}{24}\cos\theta
  - \frac{169}{72} = \frac{(\cos\theta - 1)(\cos\theta - 13)^2}{72}$, first-derivative sine
  factorization, strict monotonicity on $[-1, 1]$, and exact range $[-\frac{49}{9}, 0]$.
* `Papers.arxiv_2209_00713.IsGrowthFactor`, `Papers.arxiv_2209_00713.growthHalfTrace`,
  `Papers.arxiv_2209_00713.growthDiscriminant`, `Papers.arxiv_2209_00713.growthRootRealMinus`,
  `Papers.arxiv_2209_00713.growthRootRealPlus`,
  `Papers.arxiv_2209_00713.growthRootComplexMinus`,
  `Papers.arxiv_2209_00713.growthRootComplexPlus`: growth-factor quadratic
  $G^2 - (2 + \beta C^2) G + 1 = 0$, explicit roots in the unstable and stable discriminant
  regimes, and single-mode stability equivalence `isGrowthFactor_all_norm_le_one_iff`.
* `Papers.arxiv_2209_00713.interior_cfl_discriminant_iff`,
  `Papers.arxiv_2209_00713.interior_cfl_iff`: sharp Courant number bound $C \le \frac{6}{7}$ for
  $C > 0$, accompanied by explicit Nyquist ($k \Delta x = \pi$) exponential instability witnesses
  for $C > \frac{6}{7}$ and unit-modulus oscillating leapfrog solutions at $C = \frac{6}{7}$.

## Source correspondence

* Section 2.2, equation `Interior_CFL_limit`: `interior_cfl_discriminant_iff`, `interior_cfl_iff`.
* Appendix A (`section_Courant_number_6_over_7`), equations `update_nm1_to_n` and
  `update_n_to_np1`: `interiorStencilM`, `interiorStencilN`, `IsStaggeredLeapfrogUnbounded`,
  `IsStaggeredLeapfrogUnbounded.sigma_update_nm1_to_n`,
  `IsStaggeredLeapfrogUnbounded.sigma_update_n_to_np1`.
* Appendix A, equation `update_relation_P`: `interiorStencilM_comp_interiorStencilN`,
  `staggeredLeapfrog_secondOrder_sigma`, `staggeredLeapfrogReal_secondOrder_sigma`.
* Appendix A, equation `error_relation` and range $\beta \in [-\frac{49}{9}, 0]$:
  `dispersionPoly`, `dispersionBeta`, `planeWaveMode`, `planeWaveMode_dispersion_relation`,
  `strictMonoOn_dispersionPoly`, `dispersionBeta_mem_Icc`, `range_dispersionBeta`.
* Appendix A, equations `quadratic_equation_G` and `roots_quadratic_equation_G`, and the sharp
  Courant bound $C \le \frac{6}{7}$: `IsGrowthFactor`, `exp_dispersion_iff_isGrowthFactor`,
  `isGrowthFactor_iff_eq_realRoots`, `growthRootRealMinus_lt_neg_one_or_one_lt_growthRootRealPlus`,
  `isGrowthFactor_iff_eq_complexRoots`, `IsGrowthFactor.norm_eq_one_of_discriminant_nonpos`,
  `isGrowthFactor_all_norm_le_one_iff`, `interior_cfl_discriminant_iff`, `interior_cfl_iff`,
  `nyquist_growthRootRealMinus_lt_neg_one`, `exists_supercritical_staggeredLeapfrogReal_blowup`,
  `critical_cfl_six_div_seven_stable`.

## Formalization Notes

None in Appendix A.
-/

@[expose] public section

namespace Papers.arxiv_2209_00713

/-! ### Unbounded Staggered-Grid 4th-Order Spatial Stencils & Staggered Leapfrog Integration -/

/-- Fourth-order staggered finite-difference operator mapping a half-integer $M$-grid field
`V : ℤ → ℂ` (where `V m` represents the grid value at $(m + \frac{1}{2}) \Delta x$) to an integer
$N$-grid derivative approximation at $i \Delta x$, using the half-integer nodes
$i - \frac{3}{2}, i - \frac{1}{2}, i + \frac{1}{2}, i + \frac{3}{2}$ corresponding to indices
`i - 2`, `i - 1`, `i`, `i + 1`. -/
noncomputable def interiorStencilM (dx : ℝ) (V : ℤ → ℂ) (i : ℤ) : ℂ :=
  ((dx⁻¹ : ℝ) : ℂ) * ((1 / 24 : ℂ) * V (i - 2) - (9 / 8 : ℂ) * V (i - 1) +
    (9 / 8 : ℂ) * V i - (1 / 24 : ℂ) * V (i + 1))

/-- Definitional unfolding of `interiorStencilM`. -/
theorem interiorStencilM_def (dx : ℝ) (V : ℤ → ℂ) (i : ℤ) :
    interiorStencilM dx V i =
      ((dx⁻¹ : ℝ) : ℂ) * ((1 / 24 : ℂ) * V (i - 2) - (9 / 8 : ℂ) * V (i - 1) +
        (9 / 8 : ℂ) * V i - (1 / 24 : ℂ) * V (i + 1)) :=
  rfl

/-- Applying `interiorStencilM` to the identically zero grid field yields zero. -/
@[simp]
theorem interiorStencilM_zero (dx : ℝ) (i : ℤ) : interiorStencilM dx 0 i = 0 := by
  simp [interiorStencilM]

/-- Applying `interiorStencilM` to a spatially constant grid field yields zero. -/
@[simp]
theorem interiorStencilM_const (dx : ℝ) (c : ℂ) (i : ℤ) :
    interiorStencilM dx (fun _ ↦ c) i = 0 := by
  unfold interiorStencilM; ring

/-- `interiorStencilM` preserves pointwise addition of grid fields. -/
theorem interiorStencilM_add (dx : ℝ) (U V : ℤ → ℂ) (i : ℤ) :
    interiorStencilM dx (fun m ↦ U m + V m) i =
      interiorStencilM dx U i + interiorStencilM dx V i := by
  unfold interiorStencilM; ring

/-- `interiorStencilM` preserves pointwise subtraction of grid fields. -/
theorem interiorStencilM_sub (dx : ℝ) (U V : ℤ → ℂ) (i : ℤ) :
    interiorStencilM dx (fun m ↦ U m - V m) i =
      interiorStencilM dx U i - interiorStencilM dx V i := by
  unfold interiorStencilM; ring

/-- `interiorStencilM` commutes with complex scalar multiplication. -/
theorem interiorStencilM_mul_const (dx : ℝ) (c : ℂ) (V : ℤ → ℂ) (i : ℤ) :
    interiorStencilM dx (fun m ↦ c * V m) i = c * interiorStencilM dx V i := by
  unfold interiorStencilM; ring

/-- Fourth-order polynomial exactness of `interiorStencilM`: for any cubic polynomial
$p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3$ sampled at the staggered $M$-grid nodes
$x_{m + 1/2} = (m + \frac{1}{2}) \Delta x$ with $\Delta x \ne 0$, `interiorStencilM` reproduces the
exact derivative $p'(i \Delta x) = a_1 + 2 a_2 (i \Delta x) + 3 a_3 (i \Delta x)^2$. -/
theorem interiorStencilM_cubic_exact {dx : ℝ} (hdx : dx ≠ 0) (a₀ a₁ a₂ a₃ : ℂ) (i : ℤ) :
    interiorStencilM dx
        (fun m : ℤ ↦
          let x : ℂ := (((m : ℝ) + 1 / 2) * dx : ℝ)
          a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) i =
      let xi : ℂ := ((i : ℝ) * dx : ℝ)
      a₁ + 2 * a₂ * xi + 3 * a₃ * xi ^ 2 := by
  have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  unfold interiorStencilM
  dsimp only
  push_cast
  field_simp [hdxC]
  ring

/-- Fourth-order staggered finite-difference operator mapping an integer $N$-grid field
`σ : ℤ → ℂ` (where `σ j` represents the grid value at $j \Delta x$) to a half-integer $M$-grid
derivative approximation at $(m + \frac{1}{2}) \Delta x$, using the integer nodes
$m - 1, m, m + 1, m + 2$. -/
noncomputable def interiorStencilN (dx : ℝ) (σ : ℤ → ℂ) (m : ℤ) : ℂ :=
  ((dx⁻¹ : ℝ) : ℂ) * ((1 / 24 : ℂ) * σ (m - 1) - (9 / 8 : ℂ) * σ m +
    (9 / 8 : ℂ) * σ (m + 1) - (1 / 24 : ℂ) * σ (m + 2))

/-- Definitional unfolding of `interiorStencilN`. -/
theorem interiorStencilN_def (dx : ℝ) (σ : ℤ → ℂ) (m : ℤ) :
    interiorStencilN dx σ m =
      ((dx⁻¹ : ℝ) : ℂ) * ((1 / 24 : ℂ) * σ (m - 1) - (9 / 8 : ℂ) * σ m +
        (9 / 8 : ℂ) * σ (m + 1) - (1 / 24 : ℂ) * σ (m + 2)) :=
  rfl

/-- Applying `interiorStencilN` to the identically zero grid field yields zero. -/
@[simp]
theorem interiorStencilN_zero (dx : ℝ) (m : ℤ) : interiorStencilN dx 0 m = 0 := by
  simp [interiorStencilN]

/-- Applying `interiorStencilN` to a spatially constant grid field yields zero. -/
@[simp]
theorem interiorStencilN_const (dx : ℝ) (c : ℂ) (m : ℤ) :
    interiorStencilN dx (fun _ ↦ c) m = 0 := by
  unfold interiorStencilN; ring

/-- `interiorStencilN` preserves pointwise addition of grid fields. -/
theorem interiorStencilN_add (dx : ℝ) (Φ Ψ : ℤ → ℂ) (m : ℤ) :
    interiorStencilN dx (fun j ↦ Φ j + Ψ j) m =
      interiorStencilN dx Φ m + interiorStencilN dx Ψ m := by
  unfold interiorStencilN; ring

/-- `interiorStencilN` preserves pointwise subtraction of grid fields. -/
theorem interiorStencilN_sub (dx : ℝ) (Φ Ψ : ℤ → ℂ) (m : ℤ) :
    interiorStencilN dx (fun j ↦ Φ j - Ψ j) m =
      interiorStencilN dx Φ m - interiorStencilN dx Ψ m := by
  unfold interiorStencilN; ring

/-- `interiorStencilN` commutes with complex scalar multiplication. -/
theorem interiorStencilN_mul_const (dx : ℝ) (c : ℂ) (σ : ℤ → ℂ) (m : ℤ) :
    interiorStencilN dx (fun j ↦ c * σ j) m = c * interiorStencilN dx σ m := by
  unfold interiorStencilN; ring

/-- Fourth-order polynomial exactness of `interiorStencilN`: for any cubic polynomial
$p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3$ sampled at the integer $N$-grid nodes $x_j = j \Delta x$
with $\Delta x \ne 0$, `interiorStencilN` reproduces the exact derivative
$p'((m + \frac{1}{2}) \Delta x)$ at the half-integer cell center. -/
theorem interiorStencilN_cubic_exact {dx : ℝ} (hdx : dx ≠ 0) (a₀ a₁ a₂ a₃ : ℂ) (m : ℤ) :
    interiorStencilN dx
        (fun j : ℤ ↦
          let x : ℂ := ((j : ℝ) * dx : ℝ)
          a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) m =
      let xm : ℂ := (((m : ℝ) + 1 / 2) * dx : ℝ)
      a₁ + 2 * a₂ * xm + 3 * a₃ * xm ^ 2 := by
  have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  unfold interiorStencilN
  dsimp only
  push_cast
  field_simp [hdxC]
  ring

/-- Exact seven-point second-order spatial stencil obtained by composing `interiorStencilM` with
`interiorStencilN` on an unbounded staggered grid. -/
theorem interiorStencilM_comp_interiorStencilN (dx : ℝ) (σ : ℤ → ℂ) (i : ℤ) :
    interiorStencilM dx (interiorStencilN dx σ) i =
      (((dx⁻¹) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * σ (i - 3) - (3 / 32 : ℂ) * σ (i - 2) +
          (87 / 64 : ℂ) * σ (i - 1) - (365 / 144 : ℂ) * σ i +
          (87 / 64 : ℂ) * σ (i + 1) - (3 / 32 : ℂ) * σ (i + 2) +
          (1 / 576 : ℂ) * σ (i + 3)) := by
  unfold interiorStencilM interiorStencilN
  rw [show i - 2 - 1 = i - 3 by omega, show i - 2 + 1 = i - 1 by omega,
    show i - 2 + 2 = i by omega, show i - 1 - 1 = i - 2 by omega,
    show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
    show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 1 + 2 = i + 3 by omega]
  push_cast
  ring

/-- Dual seven-point second-order spatial stencil obtained by composing `interiorStencilN` with
`interiorStencilM` on the half-integer $M$-grid. -/
theorem interiorStencilN_comp_interiorStencilM (dx : ℝ) (V : ℤ → ℂ) (m : ℤ) :
    interiorStencilN dx (interiorStencilM dx V) m =
      (((dx⁻¹) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * V (m - 3) - (3 / 32 : ℂ) * V (m - 2) +
          (87 / 64 : ℂ) * V (m - 1) - (365 / 144 : ℂ) * V m +
          (87 / 64 : ℂ) * V (m + 1) - (3 / 32 : ℂ) * V (m + 2) +
          (1 / 576 : ℂ) * V (m + 3)) := by
  unfold interiorStencilN interiorStencilM
  rw [show m - 1 - 2 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega,
    show m - 1 + 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
    show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega,
    show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 + 1 = m + 3 by omega]
  push_cast
  ring

/-- Coupled staggered leapfrog time integration with fourth-order staggered spatial stencils for
the homogeneous unit-parameter one-dimensional wave system on an unbounded spatial grid. Here
`σ n i` denotes $\Sigma_i^{(n)}$ at integer time $n \Delta t$ and integer node $i \Delta x$, while
`V n m` denotes $V_{m + 1/2}^{(n + 1/2)}$ at half-integer time $(n + \frac{1}{2}) \Delta t$ and
half-integer node $(m + \frac{1}{2}) \Delta x$. -/
def IsStaggeredLeapfrogUnbounded (dt dx : ℝ) (V σ : ℤ → ℤ → ℂ) : Prop :=
  (∀ n i : ℤ, σ (n + 1) i - σ n i = (dt : ℂ) * interiorStencilM dx (V n) i) ∧
    (∀ n m : ℤ, V n m - V (n - 1) m = (dt : ℂ) * interiorStencilN dx (σ n) m)

/-- Definitional unfolding of `IsStaggeredLeapfrogUnbounded`. -/
theorem isStaggeredLeapfrogUnbounded_def (dt dx : ℝ) (V σ : ℤ → ℤ → ℂ) :
    IsStaggeredLeapfrogUnbounded dt dx V σ ↔
      (∀ n i : ℤ, σ (n + 1) i - σ n i = (dt : ℂ) * interiorStencilM dx (V n) i) ∧
        (∀ n m : ℤ, V n m - V (n - 1) m = (dt : ℂ) * interiorStencilN dx (σ n) m) :=
  Iff.rfl

/-- Stress update from time step `n` to `n + 1` in expanded four-point staggered form. -/
theorem IsStaggeredLeapfrogUnbounded.sigma_update_n_to_np1 {dt dx : ℝ} {V σ : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V σ) (n i : ℤ) :
    σ (n + 1) i - σ n i =
      ((1 / 24 : ℂ) * V n (i - 2) - (9 / 8 : ℂ) * V n (i - 1) +
        (9 / 8 : ℂ) * V n i - (1 / 24 : ℂ) * V n (i + 1)) * ((dt / dx : ℝ) : ℂ) := by
  rw [h.1 n i, interiorStencilM_def, div_eq_mul_inv]
  push_cast
  ring

/-- Stress update from time step `n - 1` to `n` in expanded four-point staggered form. -/
theorem IsStaggeredLeapfrogUnbounded.sigma_update_nm1_to_n {dt dx : ℝ} {V σ : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V σ) (n i : ℤ) :
    σ n i - σ (n - 1) i =
      ((1 / 24 : ℂ) * V (n - 1) (i - 2) - (9 / 8 : ℂ) * V (n - 1) (i - 1) +
        (9 / 8 : ℂ) * V (n - 1) i - (1 / 24 : ℂ) * V (n - 1) (i + 1)) *
        ((dt / dx : ℝ) : ℂ) := by
  have hstep := h.sigma_update_n_to_np1 (n - 1) i
  have hn : n - 1 + 1 = n := by omega
  rwa [hn] at hstep

/-- Half-step velocity update from `(n - 1/2)` to `(n + 1/2)` in expanded four-point form. -/
theorem IsStaggeredLeapfrogUnbounded.velocity_update {dt dx : ℝ} {V σ : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V σ) (n m : ℤ) :
    V n m - V (n - 1) m =
      ((1 / 24 : ℂ) * σ n (m - 1) - (9 / 8 : ℂ) * σ n m +
        (9 / 8 : ℂ) * σ n (m + 1) - (1 / 24 : ℂ) * σ n (m + 2)) * ((dt / dx : ℝ) : ℂ) := by
  rw [h.2 n m, interiorStencilN_def, div_eq_mul_inv]
  push_cast
  ring

/-- Eliminating the staggered velocity field between consecutive leapfrog updates yields the
symmetric seven-point second-order update relation for $\sigma$ at time level $n$. -/
theorem staggeredLeapfrog_secondOrder_sigma {dt dx : ℝ} {V σ : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V σ) (n i : ℤ) :
    σ (n + 1) i - 2 * σ n i + σ (n - 1) i =
      (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * σ n (i - 3) - (3 / 32 : ℂ) * σ n (i - 2) +
          (87 / 64 : ℂ) * σ n (i - 1) - (365 / 144 : ℂ) * σ n i +
          (87 / 64 : ℂ) * σ n (i + 1) - (3 / 32 : ℂ) * σ n (i + 2) +
          (1 / 576 : ℂ) * σ n (i + 3)) := by
  have hnp1 := h.1 n i
  have hn : σ n i - σ (n - 1) i = (dt : ℂ) * interiorStencilM dx (V (n - 1)) i := by
    simpa [sub_add_cancel] using h.1 (n - 1) i
  have hdiff :
      σ (n + 1) i - 2 * σ n i + σ (n - 1) i =
        (dt : ℂ) * interiorStencilM dx (fun m ↦ V n m - V (n - 1) m) i := by
    rw [interiorStencilM_sub]
    linear_combination hnp1 - hn
  have hV : (fun m ↦ V n m - V (n - 1) m) = fun m ↦ (dt : ℂ) * interiorStencilN dx (σ n) m :=
    funext (h.2 n)
  rw [hdiff, hV, interiorStencilM_mul_const, interiorStencilM_comp_interiorStencilN,
    div_eq_mul_inv]
  push_cast
  ring

/-- Symmetric seven-point second-order leapfrog update relation for the staggered velocity field
`V` obtained by eliminating `σ`. -/
theorem staggeredLeapfrog_secondOrder_velocity {dt dx : ℝ} {V σ : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V σ) (n m : ℤ) :
    V (n + 1) m - 2 * V n m + V (n - 1) m =
      (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * V n (m - 3) - (3 / 32 : ℂ) * V n (m - 2) +
          (87 / 64 : ℂ) * V n (m - 1) - (365 / 144 : ℂ) * V n m +
          (87 / 64 : ℂ) * V n (m + 1) - (3 / 32 : ℂ) * V n (m + 2) +
          (1 / 576 : ℂ) * V n (m + 3)) := by
  have hnp1 : V (n + 1) m - V n m = (dt : ℂ) * interiorStencilN dx (σ (n + 1)) m := by
    simpa using h.2 (n + 1) m
  have hn := h.2 n m
  have hdiff :
      V (n + 1) m - 2 * V n m + V (n - 1) m =
        (dt : ℂ) * interiorStencilN dx (fun i ↦ σ (n + 1) i - σ n i) m := by
    rw [interiorStencilN_sub]
    linear_combination hnp1 - hn
  have hS : (fun i ↦ σ (n + 1) i - σ n i) = fun i ↦ (dt : ℂ) * interiorStencilM dx (V n) i :=
    funext (h.1 n)
  rw [hdiff, hS, interiorStencilN_mul_const, interiorStencilN_comp_interiorStencilM,
    div_eq_mul_inv]
  push_cast
  ring

/-- Real-valued fourth-order staggered spatial finite-difference operator from the $M$-grid to the
$N$-grid on an unbounded domain. -/
noncomputable def interiorStencilMReal (dx : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  dx⁻¹ * ((1 / 24 : ℝ) * V (i - 2) - (9 / 8 : ℝ) * V (i - 1) +
    (9 / 8 : ℝ) * V i - (1 / 24 : ℝ) * V (i + 1))

/-- Definitional unfolding of `interiorStencilMReal`. -/
theorem interiorStencilMReal_def (dx : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    interiorStencilMReal dx V i =
      dx⁻¹ * ((1 / 24 : ℝ) * V (i - 2) - (9 / 8 : ℝ) * V (i - 1) +
        (9 / 8 : ℝ) * V i - (1 / 24 : ℝ) * V (i + 1)) :=
  rfl

/-- Real-valued fourth-order staggered spatial finite-difference operator from the $N$-grid to the
$M$-grid on an unbounded domain. -/
noncomputable def interiorStencilNReal (dx : ℝ) (σ : ℤ → ℝ) (m : ℤ) : ℝ :=
  dx⁻¹ * ((1 / 24 : ℝ) * σ (m - 1) - (9 / 8 : ℝ) * σ m +
    (9 / 8 : ℝ) * σ (m + 1) - (1 / 24 : ℝ) * σ (m + 2))

/-- Definitional unfolding of `interiorStencilNReal`. -/
theorem interiorStencilNReal_def (dx : ℝ) (σ : ℤ → ℝ) (m : ℤ) :
    interiorStencilNReal dx σ m =
      dx⁻¹ * ((1 / 24 : ℝ) * σ (m - 1) - (9 / 8 : ℝ) * σ m +
        (9 / 8 : ℝ) * σ (m + 1) - (1 / 24 : ℝ) * σ (m + 2)) :=
  rfl

/-- Embedding a real $M$-grid field into `ℂ` commutes with `interiorStencilMReal`. -/
@[simp]
theorem ofReal_interiorStencilMReal (dx : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ((interiorStencilMReal dx V i : ℝ) : ℂ) = interiorStencilM dx (fun m ↦ (V m : ℂ)) i := by
  unfold interiorStencilMReal interiorStencilM; push_cast; ring

/-- Embedding a real $N$-grid field into `ℂ` commutes with `interiorStencilNReal`. -/
@[simp]
theorem ofReal_interiorStencilNReal (dx : ℝ) (σ : ℤ → ℝ) (m : ℤ) :
    ((interiorStencilNReal dx σ m : ℝ) : ℂ) = interiorStencilN dx (fun j ↦ (σ j : ℂ)) m := by
  unfold interiorStencilNReal interiorStencilN; push_cast; ring

/-- Real-valued staggered leapfrog time integration on an unbounded staggered spatial grid. -/
def IsStaggeredLeapfrogUnboundedReal (dt dx : ℝ) (V σ : ℤ → ℤ → ℝ) : Prop :=
  (∀ n i : ℤ, σ (n + 1) i - σ n i = dt * interiorStencilMReal dx (V n) i) ∧
    (∀ n m : ℤ, V n m - V (n - 1) m = dt * interiorStencilNReal dx (σ n) m)

/-- Definitional unfolding of `IsStaggeredLeapfrogUnboundedReal`. -/
theorem isStaggeredLeapfrogUnboundedReal_def (dt dx : ℝ) (V σ : ℤ → ℤ → ℝ) :
    IsStaggeredLeapfrogUnboundedReal dt dx V σ ↔
      (∀ n i : ℤ, σ (n + 1) i - σ n i = dt * interiorStencilMReal dx (V n) i) ∧
        (∀ n m : ℤ, V n m - V (n - 1) m = dt * interiorStencilNReal dx (σ n) m) :=
  Iff.rfl

/-- Real-valued grid fields satisfy `IsStaggeredLeapfrogUnboundedReal` if and only if their complex
embeddings satisfy `IsStaggeredLeapfrogUnbounded`. -/
@[simp]
theorem isStaggeredLeapfrogUnbounded_ofReal_iff (dt dx : ℝ) (V σ : ℤ → ℤ → ℝ) :
    IsStaggeredLeapfrogUnbounded dt dx (fun n m ↦ (V n m : ℂ)) (fun n i ↦ (σ n i : ℂ)) ↔
      IsStaggeredLeapfrogUnboundedReal dt dx V σ := by
  unfold IsStaggeredLeapfrogUnbounded IsStaggeredLeapfrogUnboundedReal
  constructor
  · rintro ⟨hS, hV⟩
    refine ⟨fun n i ↦ ?_, fun n m ↦ ?_⟩
    · exact Complex.ofReal_injective (by simpa [← ofReal_interiorStencilMReal] using hS n i)
    · exact Complex.ofReal_injective (by simpa [← ofReal_interiorStencilNReal] using hV n m)
  · rintro ⟨hS, hV⟩
    refine ⟨fun n i ↦ ?_, fun n m ↦ ?_⟩
    · simpa [← ofReal_interiorStencilMReal] using congrArg Complex.ofReal (hS n i)
    · simpa [← ofReal_interiorStencilNReal] using congrArg Complex.ofReal (hV n m)

/-- Real-valued specialization of the seven-point second-order staggered leapfrog elimination for
`σ` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem staggeredLeapfrogReal_secondOrder_sigma {dt dx : ℝ} {V σ : ℤ → ℤ → ℝ}
    (h : IsStaggeredLeapfrogUnboundedReal dt dx V σ) (n i : ℤ) :
    σ (n + 1) i - 2 * σ n i + σ (n - 1) i =
      (dt / dx) ^ 2 *
        ((1 / 576 : ℝ) * σ n (i - 3) - (3 / 32 : ℝ) * σ n (i - 2) +
          (87 / 64 : ℝ) * σ n (i - 1) - (365 / 144 : ℝ) * σ n i +
          (87 / 64 : ℝ) * σ n (i + 1) - (3 / 32 : ℝ) * σ n (i + 2) +
          (1 / 576 : ℝ) * σ n (i + 3)) := by
  have hC := (isStaggeredLeapfrogUnbounded_ofReal_iff dt dx V σ).mpr h
  have hstep := staggeredLeapfrog_secondOrder_sigma hC n i
  exact Complex.ofReal_injective (by push_cast; simpa using hstep)

/-! ### Plane-Wave Fourier Mode & Fourth-Order Dispersion Symbol -/

/-- Cubic dispersion polynomial
$P(x) = \frac{1}{72} x^3 - \frac{3}{8} x^2 + \frac{65}{24} x - \frac{169}{72}$ expressing the
spatial symbol of the seven-point staggered second-derivative stencil in terms of
$x = \cos(k \Delta x)$. -/
noncomputable def dispersionPoly (x : ℝ) : ℝ :=
  (1 / 72 : ℝ) * x ^ 3 - (3 / 8 : ℝ) * x ^ 2 + (65 / 24 : ℝ) * x - 169 / 72

/-- Definitional unfolding of `dispersionPoly`. -/
theorem dispersionPoly_def (x : ℝ) :
    dispersionPoly x =
      (1 / 72 : ℝ) * x ^ 3 - (3 / 8 : ℝ) * x ^ 2 + (65 / 24 : ℝ) * x - 169 / 72 :=
  rfl

/-- Exact algebraic factorization
$\frac{1}{72} x^3 - \frac{3}{8} x^2 + \frac{65}{24} x - \frac{169}{72}
= \frac{(x - 1)(x - 13)^2}{72}$. -/
theorem dispersionPoly_factored (x : ℝ) :
    dispersionPoly x = (x - 1) * (x - 13) ^ 2 / 72 := by
  unfold dispersionPoly; ring

/-- Value of `dispersionPoly` at the left endpoint $x = -1$. -/
@[simp]
theorem dispersionPoly_neg_one : dispersionPoly (-1) = -(49 / 9) := by
  unfold dispersionPoly; norm_num

/-- Value of `dispersionPoly` at the right endpoint $x = 1$. -/
@[simp]
theorem dispersionPoly_one : dispersionPoly 1 = 0 := by
  unfold dispersionPoly; norm_num

/-- Strict monotonicity of `dispersionPoly` on $[-1, 1]$. -/
theorem strictMonoOn_dispersionPoly : StrictMonoOn dispersionPoly (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  have hdiff :
      dispersionPoly y - dispersionPoly x =
        (y - x) * (y ^ 2 + x * y + x ^ 2 - 27 * (y + x) + 195) / 72 := by
    unfold dispersionPoly; ring
  have hquad : 0 < y ^ 2 + x * y + x ^ 2 - 27 * (y + x) + 195 := by
    nlinarith [hx.2, hy.2, sq_nonneg (y + x / 2), sq_nonneg x]
  have hsub : 0 < dispersionPoly y - dispersionPoly x := by
    rw [hdiff]
    have hyx : 0 < y - x := sub_pos.mpr hxy
    positivity
  linarith

/-- Spatial dispersion symbol $\beta(\theta) = P(\cos \theta)$ of the seven-point staggered
second-derivative stencil at dimensionless wavenumber $\theta = k \Delta x$. -/
noncomputable def dispersionBeta (θ : ℝ) : ℝ :=
  dispersionPoly (Real.cos θ)

/-- Definitional unfolding of `dispersionBeta`. -/
theorem dispersionBeta_def (θ : ℝ) : dispersionBeta θ = dispersionPoly (Real.cos θ) :=
  rfl

/-- Dimensionless first-derivative Fourier sine symbol
$\sigma_1(\theta) = \frac{9}{4} \sin(\frac{\theta}{2}) - \frac{1}{12} \sin(\frac{3\theta}{2})$ of
the fourth-order staggered first-derivative stencil. -/
noncomputable def staggeredFirstOrderSymbol (θ : ℝ) : ℝ :=
  (9 / 4 : ℝ) * Real.sin (θ / 2) - (1 / 12 : ℝ) * Real.sin (3 * θ / 2)

/-- Definitional unfolding of `staggeredFirstOrderSymbol`. -/
theorem staggeredFirstOrderSymbol_def (θ : ℝ) :
    staggeredFirstOrderSymbol θ =
      (9 / 4 : ℝ) * Real.sin (θ / 2) - (1 / 12 : ℝ) * Real.sin (3 * θ / 2) :=
  rfl

/-- Plane-wave Fourier mode $p(t, x) = e^{\alpha t} e^{\mathrm{i} k x}$ with temporal growth
exponent $\alpha \in \mathbb{C}$ and spatial wavenumber $k \in \mathbb{R}$. -/
noncomputable def planeWaveMode (α : ℂ) (k : ℝ) (t x : ℝ) : ℂ :=
  Complex.exp (α * t) * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))

/-- Definitional unfolding of `planeWaveMode`. -/
theorem planeWaveMode_def (α : ℂ) (k : ℝ) (t x : ℝ) :
    planeWaveMode α k t x =
      Complex.exp (α * t) * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) :=
  rfl

/-- Every plane-wave Fourier mode is everywhere nonzero. -/
theorem planeWaveMode_ne_zero (α : ℂ) (k t x : ℝ) : planeWaveMode α k t x ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Normalization of `planeWaveMode` at $(t, x) = (0, 0)$. -/
@[simp]
theorem planeWaveMode_zero_time_zero_space (α : ℂ) (k : ℝ) : planeWaveMode α k 0 0 = 1 := by
  simp [planeWaveMode]

/-- Multiplicative shift of `planeWaveMode` under a temporal increment. -/
theorem planeWaveMode_time_add (α : ℂ) (k t dt x : ℝ) :
    planeWaveMode α k (t + dt) x = Complex.exp (α * dt) * planeWaveMode α k t x := by
  unfold planeWaveMode
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- Multiplicative shift of `planeWaveMode` under a spatial increment. -/
theorem planeWaveMode_space_add (α : ℂ) (k t x dx : ℝ) :
    planeWaveMode α k t (x + dx) =
      Complex.exp (Complex.I * ((k * dx : ℝ) : ℂ)) * planeWaveMode α k t x := by
  unfold planeWaveMode
  have hk : ((k * (x + dx) : ℝ) : ℂ) = ((k * x : ℝ) : ℂ) + ((k * dx : ℝ) : ℂ) := by
    push_cast; ring
  rw [hk, mul_add, Complex.exp_add]
  ring

private theorem exp_I_ofReal (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem exp_neg_I_ofReal (φ : ℝ) :
    Complex.exp (-(Complex.I * (φ : ℂ))) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  have hn : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem exp_I_add_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))) =
      2 * (Real.cos φ : ℂ) := by
  rw [exp_I_ofReal, exp_neg_I_ofReal]; ring

private theorem exp_I_sub_exp_neg_I (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))) =
      2 * Complex.I * (Real.sin φ : ℂ) := by
  rw [exp_I_ofReal, exp_neg_I_ofReal]; ring

/-- Action of `interiorStencilN` on an $N$-grid plane-wave profile: evaluating at cell center
$(m + \frac{1}{2}) \Delta x$ multiplies the plane wave by
$\mathrm{i} \Delta x^{-1} \sigma_1(k \Delta x)$. -/
theorem interiorStencilN_planeWaveMode (α : ℂ) (k t dx : ℝ) (m : ℤ) :
    interiorStencilN dx (fun j : ℤ ↦ planeWaveMode α k t (j * dx)) m =
      Complex.I * ((dx⁻¹ * staggeredFirstOrderSymbol (k * dx) : ℝ) : ℂ) *
        planeWaveMode α k t (((m : ℝ) + 1 / 2) * dx) := by
  set p := planeWaveMode α k t (((m : ℝ) + 1 / 2) * dx)
  have shift (δ : ℝ) :
      planeWaveMode α k t ((((m : ℝ) + 1 / 2) + δ) * dx) =
        Complex.exp (Complex.I * ((δ * (k * dx) : ℝ) : ℂ)) * p := by
    have hx : (((m : ℝ) + 1 / 2 + δ) * dx) = (((m : ℝ) + 1 / 2) * dx) + δ * dx := by ring
    have hk : ((k * (δ * dx) : ℝ) : ℂ) = ((δ * (k * dx) : ℝ) : ℂ) := by push_cast; ring
    rw [hx, planeWaveMode_space_add, hk]
  have hm1 : ((m - 1 : ℤ) : ℝ) * dx = (((m : ℝ) + 1 / 2) + (-3 / 2)) * dx := by push_cast; ring
  have hm0 : (m : ℝ) * dx = (((m : ℝ) + 1 / 2) + (-1 / 2)) * dx := by ring
  have hp1 : ((m + 1 : ℤ) : ℝ) * dx = (((m : ℝ) + 1 / 2) + (1 / 2)) * dx := by push_cast; ring
  have hp2 : ((m + 2 : ℤ) : ℝ) * dx = (((m : ℝ) + 1 / 2) + (3 / 2)) * dx := by push_cast; ring
  unfold interiorStencilN staggeredFirstOrderSymbol
  dsimp only
  rw [hm1, hm0, hp1, hp2, shift (-3 / 2), shift (-1 / 2), shift (1 / 2), shift (3 / 2)]
  have e1 : Complex.I * (((-1 / 2) * (k * dx) : ℝ) : ℂ) =
      -(Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) := by push_cast; ring
  have e2 : Complex.I * (((1 / 2) * (k * dx) : ℝ) : ℂ) =
      Complex.I * (((k * dx) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : Complex.I * (((-3 / 2) * (k * dx) : ℝ) : ℂ) =
      -(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) := by push_cast; ring
  have e4 : Complex.I * (((3 / 2) * (k * dx) : ℝ) : ℂ) =
      Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  calc
    ((dx⁻¹ : ℝ) : ℂ) *
        ((1 / 24 : ℂ) * (Complex.exp (-(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ))) * p) -
          (9 / 8 : ℂ) * (Complex.exp (-(Complex.I * (((k * dx) / 2 : ℝ) : ℂ))) * p) +
          (9 / 8 : ℂ) * (Complex.exp (Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) * p) -
          (1 / 24 : ℂ) * (Complex.exp (Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) * p))
        = ((dx⁻¹ : ℝ) : ℂ) * p *
            ((9 / 8 : ℂ) *
              (Complex.exp (Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) -
                Complex.exp (-(Complex.I * (((k * dx) / 2 : ℝ) : ℂ)))) -
            (1 / 24 : ℂ) *
              (Complex.exp (Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) -
                Complex.exp (-(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ))))) := by ring
    _ = Complex.I *
          ((dx⁻¹ * ((9 / 4 : ℝ) * Real.sin (k * dx / 2) -
            (1 / 12 : ℝ) * Real.sin (3 * (k * dx) / 2)) : ℝ) : ℂ) * p := by
          rw [exp_I_sub_exp_neg_I, exp_I_sub_exp_neg_I]
          push_cast
          ring

/-- Action of `interiorStencilM` on a staggered $M$-grid plane-wave profile: evaluating at integer
node $i \Delta x$ multiplies the plane wave by $\mathrm{i} \Delta x^{-1} \sigma_1(k \Delta x)$. -/
theorem interiorStencilM_planeWaveMode (α : ℂ) (k t dx : ℝ) (i : ℤ) :
    interiorStencilM dx (fun m : ℤ ↦ planeWaveMode α k t (((m : ℝ) + 1 / 2) * dx)) i =
      Complex.I * ((dx⁻¹ * staggeredFirstOrderSymbol (k * dx) : ℝ) : ℂ) *
        planeWaveMode α k t (i * dx) := by
  set p := planeWaveMode α k t (i * dx)
  have shift (δ : ℝ) :
      planeWaveMode α k t (((i : ℝ) + δ) * dx) =
        Complex.exp (Complex.I * ((δ * (k * dx) : ℝ) : ℂ)) * p := by
    have hx : (((i : ℝ) + δ) * dx) = (i : ℝ) * dx + δ * dx := by ring
    have hk : ((k * (δ * dx) : ℝ) : ℂ) = ((δ * (k * dx) : ℝ) : ℂ) := by push_cast; ring
    rw [hx, planeWaveMode_space_add, hk]
  have hm2 : (((i - 2 : ℤ) : ℝ) + 1 / 2) * dx = ((i : ℝ) + (-3 / 2)) * dx := by push_cast; ring
  have hm1 : (((i - 1 : ℤ) : ℝ) + 1 / 2) * dx = ((i : ℝ) + (-1 / 2)) * dx := by push_cast; ring
  have hp0 : ((i : ℝ) + 1 / 2) * dx = ((i : ℝ) + (1 / 2)) * dx := rfl
  have hp1 : (((i + 1 : ℤ) : ℝ) + 1 / 2) * dx = ((i : ℝ) + (3 / 2)) * dx := by push_cast; ring
  unfold interiorStencilM staggeredFirstOrderSymbol
  dsimp only
  rw [hm2, hm1, hp0, hp1, shift (-3 / 2), shift (-1 / 2), shift (1 / 2), shift (3 / 2)]
  have e1 : Complex.I * (((-1 / 2) * (k * dx) : ℝ) : ℂ) =
      -(Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) := by push_cast; ring
  have e2 : Complex.I * (((1 / 2) * (k * dx) : ℝ) : ℂ) =
      Complex.I * (((k * dx) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : Complex.I * (((-3 / 2) * (k * dx) : ℝ) : ℂ) =
      -(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) := by push_cast; ring
  have e4 : Complex.I * (((3 / 2) * (k * dx) : ℝ) : ℂ) =
      Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  calc
    ((dx⁻¹ : ℝ) : ℂ) *
        ((1 / 24 : ℂ) * (Complex.exp (-(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ))) * p) -
          (9 / 8 : ℂ) * (Complex.exp (-(Complex.I * (((k * dx) / 2 : ℝ) : ℂ))) * p) +
          (9 / 8 : ℂ) * (Complex.exp (Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) * p) -
          (1 / 24 : ℂ) * (Complex.exp (Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) * p))
        = ((dx⁻¹ : ℝ) : ℂ) * p *
            ((9 / 8 : ℂ) *
              (Complex.exp (Complex.I * (((k * dx) / 2 : ℝ) : ℂ)) -
                Complex.exp (-(Complex.I * (((k * dx) / 2 : ℝ) : ℂ)))) -
            (1 / 24 : ℂ) *
              (Complex.exp (Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ)) -
                Complex.exp (-(Complex.I * ((3 * (k * dx) / 2 : ℝ) : ℂ))))) := by ring
    _ = Complex.I *
          ((dx⁻¹ * ((9 / 4 : ℝ) * Real.sin (k * dx / 2) -
            (1 / 12 : ℝ) * Real.sin (3 * (k * dx) / 2)) : ℝ) : ℂ) * p := by
          rw [exp_I_sub_exp_neg_I, exp_I_sub_exp_neg_I]
          push_cast
          ring

/-- Compact half-angle factorization
$\sigma_1(\theta) = \frac{1}{6} \sin(\frac{\theta}{2}) (13 - \cos \theta)$. -/
theorem staggeredFirstOrderSymbol_eq (θ : ℝ) :
    staggeredFirstOrderSymbol θ = Real.sin (θ / 2) * (13 - Real.cos θ) / 6 := by
  have h3 : 3 * θ / 2 = 3 * (θ / 2) := by ring
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  unfold staggeredFirstOrderSymbol
  rw [h3, Real.sin_three_mul, hc]
  ring

/-- Exact factorization of the seven-point dispersion symbol $\beta(\theta)$ as the negative square
of the fourth-order staggered first-derivative sine symbol:
$\beta(\theta) = -\left(\frac{9}{4}\sin(\frac{\theta}{2})
- \frac{1}{12}\sin(\frac{3\theta}{2})\right)^2$. -/
theorem dispersionBeta_eq_neg_sin_sq (θ : ℝ) :
    dispersionBeta θ =
      -((9 / 4 : ℝ) * Real.sin (θ / 2) - (1 / 12 : ℝ) * Real.sin (3 * θ / 2)) ^ 2 := by
  change dispersionBeta θ = -(staggeredFirstOrderSymbol θ) ^ 2
  rw [dispersionBeta_def, dispersionPoly_factored, staggeredFirstOrderSymbol_eq]
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin2 : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by linarith
  calc
    (Real.cos θ - 1) * (Real.cos θ - 13) ^ 2 / 72
        = -((Real.sin (θ / 2) ^ 2) * (13 - Real.cos θ) ^ 2 / 36) := by rw [hsin2]; ring
    _ = -(Real.sin (θ / 2) * (13 - Real.cos θ) / 6) ^ 2 := by ring

/-- Reformulation of `dispersionBeta_eq_neg_sin_sq` in terms of `staggeredFirstOrderSymbol`. -/
theorem dispersionBeta_eq_neg_sq_firstOrderSymbol (θ : ℝ) :
    dispersionBeta θ = -(staggeredFirstOrderSymbol θ) ^ 2 :=
  dispersionBeta_eq_neg_sin_sq θ

/-- Evaluating the seven-point spatial right-hand side on a plane-wave mode at time $n \Delta t$
multiplies the mode by $\beta(k \Delta x) (\Delta t / \Delta x)^2$. -/
theorem planeWaveMode_sevenPoint_rhs (α : ℂ) (k dt dx : ℝ) (n i : ℤ) :
    (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i - 3 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i - 2 : ℤ) : ℝ) * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i - 1 : ℤ) : ℝ) * dx) -
          (365 / 144 : ℂ) * planeWaveMode α k (n * dt) (i * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i + 1 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i + 2 : ℤ) : ℝ) * dx) +
          (1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i + 3 : ℤ) : ℝ) * dx)) =
      ((dispersionBeta (k * dx) * (dt / dx) ^ 2 : ℝ) : ℂ) *
        planeWaveMode α k (n * dt) (i * dx) := by
  set p := planeWaveMode α k (n * dt) (i * dx)
  have shift (m : ℤ) :
      planeWaveMode α k (n * dt) ((m : ℝ) * dx) =
        Complex.exp (Complex.I * ((((m - i : ℤ) : ℝ) * (k * dx) : ℝ) : ℂ)) * p := by
    have hm : (m : ℝ) * dx = (i : ℝ) * dx + ((m - i : ℤ) : ℝ) * dx := by push_cast; ring
    have hk : ((k * (((m - i : ℤ) : ℝ) * dx) : ℝ) : ℂ) =
        ((((m - i : ℤ) : ℝ) * (k * dx) : ℝ) : ℂ) := by push_cast; ring
    rw [hm, planeWaveMode_space_add, hk]
  rw [shift (i - 3), shift (i - 2), shift (i - 1), shift (i + 1), shift (i + 2), shift (i + 3)]
  have d3m : ((i - 3 - i : ℤ) : ℝ) * (k * dx) = -(3 * (k * dx)) := by push_cast; ring
  have d2m : ((i - 2 - i : ℤ) : ℝ) * (k * dx) = -(2 * (k * dx)) := by push_cast; ring
  have d1m : ((i - 1 - i : ℤ) : ℝ) * (k * dx) = -(k * dx) := by push_cast; ring
  have d1p : ((i + 1 - i : ℤ) : ℝ) * (k * dx) = k * dx := by push_cast; ring
  have d2p : ((i + 2 - i : ℤ) : ℝ) * (k * dx) = 2 * (k * dx) := by push_cast; ring
  have d3p : ((i + 3 - i : ℤ) : ℝ) * (k * dx) = 3 * (k * dx) := by push_cast; ring
  rw [d3m, d2m, d1m, d1p, d2p, d3p]
  have n1 : Complex.I * ((-(k * dx) : ℝ) : ℂ) = -(Complex.I * ((k * dx : ℝ) : ℂ)) := by
    push_cast; ring
  have n2 : Complex.I * ((-(2 * (k * dx)) : ℝ) : ℂ) =
      -(Complex.I * ((2 * (k * dx) : ℝ) : ℂ)) := by push_cast; ring
  have n3 : Complex.I * ((-(3 * (k * dx)) : ℝ) : ℂ) =
      -(Complex.I * ((3 * (k * dx) : ℝ) : ℂ)) := by push_cast; ring
  rw [n1, n2, n3, dispersionBeta_def, dispersionPoly_def]
  calc
    (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * (Complex.exp (-(Complex.I * ((3 * (k * dx) : ℝ) : ℂ))) * p) -
          (3 / 32 : ℂ) * (Complex.exp (-(Complex.I * ((2 * (k * dx) : ℝ) : ℂ))) * p) +
          (87 / 64 : ℂ) * (Complex.exp (-(Complex.I * ((k * dx : ℝ) : ℂ))) * p) -
          (365 / 144 : ℂ) * p +
          (87 / 64 : ℂ) * (Complex.exp (Complex.I * ((k * dx : ℝ) : ℂ)) * p) -
          (3 / 32 : ℂ) * (Complex.exp (Complex.I * ((2 * (k * dx) : ℝ) : ℂ)) * p) +
          (1 / 576 : ℂ) * (Complex.exp (Complex.I * ((3 * (k * dx) : ℝ) : ℂ)) * p))
        = (((dt / dx) ^ 2 : ℝ) : ℂ) * p *
            ((1 / 576 : ℂ) *
              (Complex.exp (Complex.I * ((3 * (k * dx) : ℝ) : ℂ)) +
                Complex.exp (-(Complex.I * ((3 * (k * dx) : ℝ) : ℂ)))) -
            (3 / 32 : ℂ) *
              (Complex.exp (Complex.I * ((2 * (k * dx) : ℝ) : ℂ)) +
                Complex.exp (-(Complex.I * ((2 * (k * dx) : ℝ) : ℂ)))) +
            (87 / 64 : ℂ) *
              (Complex.exp (Complex.I * ((k * dx : ℝ) : ℂ)) +
                Complex.exp (-(Complex.I * ((k * dx : ℝ) : ℂ)))) -
            (365 / 144 : ℂ)) := by ring
    _ = (((1 / 72 * Real.cos (k * dx) ^ 3 - 3 / 8 * Real.cos (k * dx) ^ 2 +
            65 / 24 * Real.cos (k * dx) - 169 / 72) * (dt / dx) ^ 2 : ℝ) : ℂ) * p := by
          rw [exp_I_add_exp_neg_I, exp_I_add_exp_neg_I, exp_I_add_exp_neg_I,
            Real.cos_two_mul, Real.cos_three_mul]
          push_cast
          ring

/-- Evaluating the second-order temporal difference on a plane-wave mode at time $n \Delta t$
multiplies the mode by $e^{\alpha \Delta t} - 2 + e^{-\alpha \Delta t}$. -/
theorem planeWaveMode_temporal_lhs (α : ℂ) (k dt dx : ℝ) (n i : ℤ) :
    planeWaveMode α k (((n + 1 : ℤ) : ℝ) * dt) (i * dx) -
        2 * planeWaveMode α k (n * dt) (i * dx) +
        planeWaveMode α k (((n - 1 : ℤ) : ℝ) * dt) (i * dx) =
      (Complex.exp (α * dt) - 2 + Complex.exp (-α * dt)) *
        planeWaveMode α k (n * dt) (i * dx) := by
  have hp : (((n + 1 : ℤ) : ℝ) * dt) = (n : ℝ) * dt + dt := by push_cast; ring
  have hm : (((n - 1 : ℤ) : ℝ) * dt) = (n : ℝ) * dt + (-dt) := by push_cast; ring
  rw [hp, hm, planeWaveMode_time_add, planeWaveMode_time_add]
  have hneg : α * ((-dt : ℝ) : ℂ) = -α * (dt : ℂ) := by push_cast; ring
  rw [hneg]
  ring

/-- Von Neumann plane-wave dispersion relation: substituting the plane wave
$p(t, x) = e^{\alpha t} e^{\mathrm{i} k x}$ at $(n \Delta t, i \Delta x)$ into the seven-point
second-order staggered leapfrog update equation is equivalent to
$e^{\alpha \Delta t} - 2 + e^{-\alpha \Delta t} = \beta(k \Delta x) (\Delta t / \Delta x)^2$. -/
theorem planeWaveMode_dispersion_relation (α : ℂ) (k dt dx : ℝ) (n i : ℤ) :
    (planeWaveMode α k (((n + 1 : ℤ) : ℝ) * dt) (i * dx) -
        2 * planeWaveMode α k (n * dt) (i * dx) +
        planeWaveMode α k (((n - 1 : ℤ) : ℝ) * dt) (i * dx) =
      (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i - 3 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i - 2 : ℤ) : ℝ) * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i - 1 : ℤ) : ℝ) * dx) -
          (365 / 144 : ℂ) * planeWaveMode α k (n * dt) (i * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i + 1 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i + 2 : ℤ) : ℝ) * dx) +
          (1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i + 3 : ℤ) : ℝ) * dx))) ↔
      Complex.exp (α * dt) - 2 + Complex.exp (-α * dt) =
        ((dispersionBeta (k * dx) * (dt / dx) ^ 2 : ℝ) : ℂ) := by
  rw [planeWaveMode_temporal_lhs, planeWaveMode_sevenPoint_rhs]
  exact mul_left_inj' (planeWaveMode_ne_zero α k (n * dt) (i * dx))

/-- Any coupled staggered leapfrog solution whose stress component is the plane wave
$p(n \Delta t, j \Delta x)$ necessarily satisfies the dispersion relation
$e^{\alpha \Delta t} - 2 + e^{-\alpha \Delta t} = \beta(k \Delta x) (\Delta t / \Delta x)^2$. -/
theorem isStaggeredLeapfrogUnbounded_planeWaveMode_imp_dispersion {α : ℂ} {k dt dx : ℝ}
    {V : ℤ → ℤ → ℂ}
    (h : IsStaggeredLeapfrogUnbounded dt dx V (fun n j ↦ planeWaveMode α k (n * dt) (j * dx))) :
    Complex.exp (α * dt) - 2 + Complex.exp (-α * dt) =
      ((dispersionBeta (k * dx) * (dt / dx) ^ 2 : ℝ) : ℂ) :=
  (planeWaveMode_dispersion_relation α k dt dx 0 0).mp (staggeredLeapfrog_secondOrder_sigma h 0 0)

/-- Value of `dispersionBeta` at zero wavenumber $\theta = 0$. -/
@[simp]
theorem dispersionBeta_zero : dispersionBeta 0 = 0 := by
  simp [dispersionBeta]

/-- Value of `dispersionBeta` at the Nyquist wavenumber $\theta = \pi$. -/
@[simp]
theorem dispersionBeta_pi : dispersionBeta Real.pi = -(49 / 9) := by
  simp [dispersionBeta]

/-- `dispersionBeta` is an even function of the dimensionless wavenumber $\theta$. -/
@[simp]
theorem dispersionBeta_neg (θ : ℝ) : dispersionBeta (-θ) = dispersionBeta θ := by
  simp [dispersionBeta, Real.cos_neg]

/-- `dispersionBeta` is $2\pi$-periodic. -/
theorem dispersionBeta_periodic : Function.Periodic dispersionBeta (2 * Real.pi) := by
  intro θ
  simp [dispersionBeta, Real.cos_add_two_pi]

/-- Sharp bounds on the dispersion symbol: $\beta(\theta) \in [-\frac{49}{9}, 0]$ for every
$\theta \in \mathbb{R}$. -/
theorem dispersionBeta_mem_Icc (θ : ℝ) : dispersionBeta θ ∈ Set.Icc (-(49 / 9 : ℝ)) 0 := by
  have hcos : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hmono := strictMonoOn_dispersionPoly.monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← dispersionPoly_neg_one]
    exact hmono (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) hcos hcos.1
  · rw [← dispersionPoly_one]
    exact hmono hcos (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) hcos.2

/-- Exact range of the dispersion symbol: $\mathrm{range}(\beta) = [-\frac{49}{9}, 0]$. -/
theorem range_dispersionBeta : Set.range dispersionBeta = Set.Icc (-(49 / 9 : ℝ)) 0 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    exact dispersionBeta_mem_Icc θ
  · intro y hy
    have hcont : Continuous dispersionBeta := by
      unfold dispersionBeta dispersionPoly
      fun_prop
    have hivt : Set.Icc (dispersionBeta Real.pi) (dispersionBeta 0) ⊆
        dispersionBeta '' Set.Icc 0 Real.pi :=
      intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn
    rw [dispersionBeta_pi, dispersionBeta_zero] at hivt
    rcases hivt hy with ⟨θ, _, rfl⟩
    exact ⟨θ, rfl⟩

/-- Value of the first-derivative sine symbol at the Nyquist wavenumber $\theta = \pi$. -/
@[simp]
theorem staggeredFirstOrderSymbol_pi : staggeredFirstOrderSymbol Real.pi = 7 / 3 := by
  rw [staggeredFirstOrderSymbol_eq, Real.sin_pi_div_two, Real.cos_pi]
  norm_num

/-- Sharp uniform bound $|\sigma_1(\theta)| \le \frac{7}{3}$ on the dimensionless first-derivative
symbol across all wavenumbers $\theta \in \mathbb{R}$. -/
theorem abs_staggeredFirstOrderSymbol_le (θ : ℝ) : |staggeredFirstOrderSymbol θ| ≤ 7 / 3 := by
  have hmem := (dispersionBeta_mem_Icc θ).1
  rw [dispersionBeta_eq_neg_sq_firstOrderSymbol] at hmem
  have hsq : staggeredFirstOrderSymbol θ ^ 2 ≤ (7 / 3 : ℝ) ^ 2 := by linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-! ### Growth-Factor Quadratic, Explicit Roots & Sharp 6/7 CFL Theorem -/

/-- Characteristic quadratic equation $G^2 - (2 + \beta C^2) G + 1 = 0$ satisfied by the temporal
growth factor $G = e^{\alpha \Delta t}$ of a plane-wave Fourier mode with dispersion value $\beta$
at Courant number $C = \Delta t / \Delta x$. -/
def IsGrowthFactor (β C : ℝ) (G : ℂ) : Prop :=
  G ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + 1 = 0

/-- Definitional unfolding of `IsGrowthFactor`. -/
theorem isGrowthFactor_def (β C : ℝ) (G : ℂ) :
    IsGrowthFactor β C G ↔ G ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + 1 = 0 :=
  Iff.rfl

/-- Zero is never a root of the growth-factor quadratic. -/
@[simp]
theorem not_isGrowthFactor_zero (β C : ℝ) : ¬ IsGrowthFactor β C 0 := by
  simp [IsGrowthFactor]

/-- Every growth factor satisfying `IsGrowthFactor β C G` is nonzero. -/
theorem IsGrowthFactor.ne_zero {β C : ℝ} {G : ℂ} (hG : IsGrowthFactor β C G) : G ≠ 0 := by
  rintro rfl
  exact not_isGrowthFactor_zero β C hG

/-- Reciprocal symmetry of the symplectic leapfrog growth-factor quadratic: if `G` is a growth
factor, then `G⁻¹` is also a growth factor. -/
theorem IsGrowthFactor.inv {β C : ℝ} {G : ℂ} (hG : IsGrowthFactor β C G) :
    IsGrowthFactor β C G⁻¹ := by
  have hne := hG.ne_zero
  rw [isGrowthFactor_def] at hG ⊢
  have hinv : G ^ 2 * (G⁻¹ ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G⁻¹ + 1) =
      1 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + G ^ 2 := by field_simp [hne]
  have hzero : G ^ 2 * (G⁻¹ ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G⁻¹ + 1) = 0 := by
    rw [hinv]; linear_combination hG
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hne)

/-- Half-trace $1 + \frac{\beta C^2}{2}$ of the leapfrog amplification quadratic. -/
noncomputable def growthHalfTrace (β C : ℝ) : ℝ :=
  1 + β * C ^ 2 / 2

/-- Definitional unfolding of `growthHalfTrace`. -/
theorem growthHalfTrace_def (β C : ℝ) : growthHalfTrace β C = 1 + β * C ^ 2 / 2 :=
  rfl

/-- `growthHalfTrace` at $\beta = 0$ equals $1$. -/
@[simp]
theorem growthHalfTrace_zero_left (C : ℝ) : growthHalfTrace 0 C = 1 := by
  simp [growthHalfTrace]

/-- `growthHalfTrace` at $C = 0$ equals $1$. -/
@[simp]
theorem growthHalfTrace_zero_right (β : ℝ) : growthHalfTrace β 0 = 1 := by
  simp [growthHalfTrace]

/-- Reduced discriminant $\left(1 + \frac{\beta C^2}{2}\right)^2 - 1$ of the growth-factor
quadratic. -/
noncomputable def growthDiscriminant (β C : ℝ) : ℝ :=
  (growthHalfTrace β C) ^ 2 - 1

/-- Definitional unfolding of `growthDiscriminant`. -/
theorem growthDiscriminant_def (β C : ℝ) :
    growthDiscriminant β C = (growthHalfTrace β C) ^ 2 - 1 :=
  rfl

/-- `growthDiscriminant` at $\beta = 0$ equals $0$. -/
@[simp]
theorem growthDiscriminant_zero_left (C : ℝ) : growthDiscriminant 0 C = 0 := by
  simp [growthDiscriminant]

/-- `growthDiscriminant` at $C = 0$ equals $0$. -/
@[simp]
theorem growthDiscriminant_zero_right (β : ℝ) : growthDiscriminant β 0 = 0 := by
  simp [growthDiscriminant]

/-- Minus real root $G_1 = 1 + \frac{\beta C^2}{2} - \sqrt{(1 + \frac{\beta C^2}{2})^2 - 1}$ in
the nonnegative-discriminant regime. -/
noncomputable def growthRootRealMinus (β C : ℝ) : ℝ :=
  growthHalfTrace β C - Real.sqrt (growthDiscriminant β C)

/-- Definitional unfolding of `growthRootRealMinus`. -/
theorem growthRootRealMinus_def (β C : ℝ) :
    growthRootRealMinus β C = growthHalfTrace β C - Real.sqrt (growthDiscriminant β C) :=
  rfl

/-- Plus real root $G_2 = 1 + \frac{\beta C^2}{2} + \sqrt{(1 + \frac{\beta C^2}{2})^2 - 1}$ in
the nonnegative-discriminant regime. -/
noncomputable def growthRootRealPlus (β C : ℝ) : ℝ :=
  growthHalfTrace β C + Real.sqrt (growthDiscriminant β C)

/-- Definitional unfolding of `growthRootRealPlus`. -/
theorem growthRootRealPlus_def (β C : ℝ) :
    growthRootRealPlus β C = growthHalfTrace β C + Real.sqrt (growthDiscriminant β C) :=
  rfl

/-- Minus complex-conjugate root
$G_1 = 1 + \frac{\beta C^2}{2} - \mathrm{i}\sqrt{1 - (1 + \frac{\beta C^2}{2})^2}$ in the
nonpositive-discriminant (stable) regime. -/
noncomputable def growthRootComplexMinus (β C : ℝ) : ℂ :=
  (growthHalfTrace β C : ℂ) - Complex.I * (Real.sqrt (-growthDiscriminant β C) : ℂ)

/-- Definitional unfolding of `growthRootComplexMinus`. -/
theorem growthRootComplexMinus_def (β C : ℝ) :
    growthRootComplexMinus β C =
      (growthHalfTrace β C : ℂ) - Complex.I * (Real.sqrt (-growthDiscriminant β C) : ℂ) :=
  rfl

/-- Plus complex-conjugate root
$G_2 = 1 + \frac{\beta C^2}{2} + \mathrm{i}\sqrt{1 - (1 + \frac{\beta C^2}{2})^2}$ in the
nonpositive-discriminant (stable) regime. -/
noncomputable def growthRootComplexPlus (β C : ℝ) : ℂ :=
  (growthHalfTrace β C : ℂ) + Complex.I * (Real.sqrt (-growthDiscriminant β C) : ℂ)

/-- Definitional unfolding of `growthRootComplexPlus`. -/
theorem growthRootComplexPlus_def (β C : ℝ) :
    growthRootComplexPlus β C =
      (growthHalfTrace β C : ℂ) + Complex.I * (Real.sqrt (-growthDiscriminant β C) : ℂ) :=
  rfl

/-- Algebraic equivalence between $G - 2 + G^{-1} = \beta C^2$ and `IsGrowthFactor β C G` for any
nonzero $G \in \mathbb{C}$. -/
theorem inv_relation_iff_isGrowthFactor {β C : ℝ} {G : ℂ} (hG : G ≠ 0) :
    G - 2 + G⁻¹ = ((β * C ^ 2 : ℝ) : ℂ) ↔ IsGrowthFactor β C G := by
  rw [isGrowthFactor_def, ← sub_eq_zero]
  have hmul :
      G * (G - 2 + G⁻¹ - ((β * C ^ 2 : ℝ) : ℂ)) =
        G ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + 1 := by
    have hinv : G * G⁻¹ = 1 := mul_inv_cancel₀ hG
    push_cast; linear_combination hinv
  rw [← mul_eq_zero_iff_left hG, hmul]

/-- Equivalence between the exponential dispersion equation
$e^{\alpha \Delta t} - 2 + e^{-\alpha \Delta t} = \beta C^2$ and the quadratic growth-factor
equation `IsGrowthFactor β C (Complex.exp (α * dt))`. -/
theorem exp_dispersion_iff_isGrowthFactor (α : ℂ) (dt β C : ℝ) :
    Complex.exp (α * dt) - 2 + Complex.exp (-α * dt) = ((β * C ^ 2 : ℝ) : ℂ) ↔
      IsGrowthFactor β C (Complex.exp (α * dt)) := by
  rw [neg_mul α (dt : ℂ), Complex.exp_neg]
  exact inv_relation_iff_isGrowthFactor (Complex.exp_ne_zero _)

/-- Complete equivalence between the seven-point staggered plane-wave dispersion relation and
`IsGrowthFactor (dispersionBeta (k * dx)) (dt / dx) (Complex.exp (α * dt))`. -/
theorem planeWaveMode_dispersion_iff_isGrowthFactor (α : ℂ) (k dt dx : ℝ) (n i : ℤ) :
    (planeWaveMode α k (((n + 1 : ℤ) : ℝ) * dt) (i * dx) -
        2 * planeWaveMode α k (n * dt) (i * dx) +
        planeWaveMode α k (((n - 1 : ℤ) : ℝ) * dt) (i * dx) =
      (((dt / dx) ^ 2 : ℝ) : ℂ) *
        ((1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i - 3 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i - 2 : ℤ) : ℝ) * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i - 1 : ℤ) : ℝ) * dx) -
          (365 / 144 : ℂ) * planeWaveMode α k (n * dt) (i * dx) +
          (87 / 64 : ℂ) * planeWaveMode α k (n * dt) (((i + 1 : ℤ) : ℝ) * dx) -
          (3 / 32 : ℂ) * planeWaveMode α k (n * dt) (((i + 2 : ℤ) : ℝ) * dx) +
          (1 / 576 : ℂ) * planeWaveMode α k (n * dt) (((i + 3 : ℤ) : ℝ) * dx))) ↔
      IsGrowthFactor (dispersionBeta (k * dx)) (dt / dx) (Complex.exp (α * dt)) :=
  (planeWaveMode_dispersion_relation α k dt dx n i).trans
    (exp_dispersion_iff_isGrowthFactor α dt (dispersionBeta (k * dx)) (dt / dx))

/-! #### Unstable Discriminant Regime (`0 < growthDiscriminant β C`) -/

/-- When `0 ≤ growthDiscriminant β C`, the growth-factor quadratic factors over `ℝ` with roots
`growthRootRealMinus β C` and `growthRootRealPlus β C`. -/
theorem isGrowthFactor_iff_eq_realRoots {β C : ℝ} (hΔ : 0 ≤ growthDiscriminant β C) (G : ℂ) :
    IsGrowthFactor β C G ↔
      G = (growthRootRealMinus β C : ℂ) ∨ G = (growthRootRealPlus β C : ℂ) := by
  have hsq : Real.sqrt (growthDiscriminant β C) ^ 2 = growthDiscriminant β C := Real.sq_sqrt hΔ
  have hsqC : ((Real.sqrt (growthDiscriminant β C) : ℂ)) ^ 2 =
      ((growthHalfTrace β C : ℂ)) ^ 2 - 1 := by
    exact_mod_cast hsq.trans (growthDiscriminant_def β C)
  have hfac :
      G ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + 1 =
        (G - (growthRootRealMinus β C : ℂ)) * (G - (growthRootRealPlus β C : ℂ)) := by
    rw [growthRootRealMinus_def, growthRootRealPlus_def]
    have htr : ((2 + β * C ^ 2 : ℝ) : ℂ) = 2 * (growthHalfTrace β C : ℂ) := by
      rw [growthHalfTrace_def]; push_cast; ring
    rw [htr]; push_cast; linear_combination hsqC
  rw [isGrowthFactor_def, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `growthRootRealMinus β C` satisfies `IsGrowthFactor β C` whenever
`0 ≤ growthDiscriminant β C`. -/
theorem isGrowthFactor_growthRootRealMinus {β C : ℝ} (hΔ : 0 ≤ growthDiscriminant β C) :
    IsGrowthFactor β C (growthRootRealMinus β C) :=
  (isGrowthFactor_iff_eq_realRoots hΔ _).mpr (Or.inl rfl)

/-- `growthRootRealPlus β C` satisfies `IsGrowthFactor β C` whenever
`0 ≤ growthDiscriminant β C`. -/
theorem isGrowthFactor_growthRootRealPlus {β C : ℝ} (hΔ : 0 ≤ growthDiscriminant β C) :
    IsGrowthFactor β C (growthRootRealPlus β C) :=
  (isGrowthFactor_iff_eq_realRoots hΔ _).mpr (Or.inr rfl)

/-- In the unstable regime `0 < growthDiscriminant β C`, either `growthRootRealMinus β C < -1` or
`1 < growthRootRealPlus β C`. -/
theorem growthRootRealMinus_lt_neg_one_or_one_lt_growthRootRealPlus {β C : ℝ}
    (hΔ : 0 < growthDiscriminant β C) :
    growthRootRealMinus β C < -1 ∨ 1 < growthRootRealPlus β C := by
  have hpos : 0 < Real.sqrt (growthDiscriminant β C) := Real.sqrt_pos.mpr hΔ
  have htr : growthHalfTrace β C < -1 ∨ 1 < growthHalfTrace β C := by
    by_contra! hmem
    have hsq : (growthHalfTrace β C) ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
    rw [growthDiscriminant_def] at hΔ
    linarith
  rcases htr with hlt | hgt
  · left; rw [growthRootRealMinus_def]; linarith
  · right; rw [growthRootRealPlus_def]; linarith

/-- In the unstable regime `0 < growthDiscriminant β C`, there exists a growth factor with modulus
strictly greater than $1$. -/
theorem exists_isGrowthFactor_one_lt_norm {β C : ℝ} (hΔ : 0 < growthDiscriminant β C) :
    ∃ G : ℂ, IsGrowthFactor β C G ∧ 1 < ‖G‖ := by
  rcases growthRootRealMinus_lt_neg_one_or_one_lt_growthRootRealPlus hΔ with hlt | hgt
  · refine ⟨(growthRootRealMinus β C : ℂ), isGrowthFactor_growthRootRealMinus hΔ.le, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  · refine ⟨(growthRootRealPlus β C : ℂ), isGrowthFactor_growthRootRealPlus hΔ.le, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hgt

/-- In the unstable regime `0 < growthDiscriminant β C`, there exists a growth factor `G` whose
iterated time-step powers `‖G ^ n‖` diverge to $+\infty$ as $n \to \infty$. -/
theorem exists_isGrowthFactor_tendsto_norm_pow_atTop {β C : ℝ}
    (hΔ : 0 < growthDiscriminant β C) :
    ∃ G : ℂ, IsGrowthFactor β C G ∧ 1 < ‖G‖ ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖G ^ n‖) Filter.atTop Filter.atTop := by
  rcases exists_isGrowthFactor_one_lt_norm hΔ with ⟨G, hG, hnorm⟩
  exact ⟨G, hG, hnorm, by simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hnorm⟩

/-! #### Stable Discriminant Regime (`growthDiscriminant β C ≤ 0`) -/

private theorem norm_ofReal_add_I_mul_ofReal (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- When `growthDiscriminant β C ≤ 0`, the growth-factor quadratic factors over `ℂ` with
complex-conjugate roots `growthRootComplexMinus β C` and `growthRootComplexPlus β C`. -/
theorem isGrowthFactor_iff_eq_complexRoots {β C : ℝ} (hΔ : growthDiscriminant β C ≤ 0) (G : ℂ) :
    IsGrowthFactor β C G ↔
      G = growthRootComplexMinus β C ∨ G = growthRootComplexPlus β C := by
  have hneg : 0 ≤ -growthDiscriminant β C := neg_nonneg.mpr hΔ
  have hsq : Real.sqrt (-growthDiscriminant β C) ^ 2 = -growthDiscriminant β C :=
    Real.sq_sqrt hneg
  have hsqC : ((Real.sqrt (-growthDiscriminant β C) : ℂ)) ^ 2 =
      1 - ((growthHalfTrace β C : ℂ)) ^ 2 := by
    have hreal : -growthDiscriminant β C = 1 - (growthHalfTrace β C) ^ 2 := by
      rw [growthDiscriminant_def]; ring
    exact_mod_cast hsq.trans hreal
  have hfac :
      G ^ 2 - ((2 + β * C ^ 2 : ℝ) : ℂ) * G + 1 =
        (G - growthRootComplexMinus β C) * (G - growthRootComplexPlus β C) := by
    rw [growthRootComplexMinus_def, growthRootComplexPlus_def]
    have htr : ((2 + β * C ^ 2 : ℝ) : ℂ) = 2 * (growthHalfTrace β C : ℂ) := by
      rw [growthHalfTrace_def]; push_cast; ring
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [htr]
    linear_combination ((Real.sqrt (-growthDiscriminant β C) : ℂ) ^ 2) * hI - hsqC
  rw [isGrowthFactor_def, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `growthRootComplexMinus β C` satisfies `IsGrowthFactor β C` whenever
`growthDiscriminant β C ≤ 0`. -/
theorem isGrowthFactor_growthRootComplexMinus {β C : ℝ} (hΔ : growthDiscriminant β C ≤ 0) :
    IsGrowthFactor β C (growthRootComplexMinus β C) :=
  (isGrowthFactor_iff_eq_complexRoots hΔ _).mpr (Or.inl rfl)

/-- `growthRootComplexPlus β C` satisfies `IsGrowthFactor β C` whenever
`growthDiscriminant β C ≤ 0`. -/
theorem isGrowthFactor_growthRootComplexPlus {β C : ℝ} (hΔ : growthDiscriminant β C ≤ 0) :
    IsGrowthFactor β C (growthRootComplexPlus β C) :=
  (isGrowthFactor_iff_eq_complexRoots hΔ _).mpr (Or.inr rfl)

/-- In the stable regime `growthDiscriminant β C ≤ 0`, `growthRootComplexPlus β C` lies on the
complex unit circle. -/
theorem norm_growthRootComplexPlus {β C : ℝ} (hΔ : growthDiscriminant β C ≤ 0) :
    ‖growthRootComplexPlus β C‖ = 1 := by
  rw [growthRootComplexPlus_def, norm_ofReal_add_I_mul_ofReal,
    Real.sq_sqrt (neg_nonneg.mpr hΔ), growthDiscriminant_def]
  have h1 : (growthHalfTrace β C) ^ 2 + -((growthHalfTrace β C) ^ 2 - 1) = 1 := by ring
  rw [h1, Real.sqrt_one]

/-- In the stable regime `growthDiscriminant β C ≤ 0`, `growthRootComplexMinus β C` lies on the
complex unit circle. -/
theorem norm_growthRootComplexMinus {β C : ℝ} (hΔ : growthDiscriminant β C ≤ 0) :
    ‖growthRootComplexMinus β C‖ = 1 := by
  have hrew : growthRootComplexMinus β C =
      (growthHalfTrace β C : ℂ) + Complex.I * ((-Real.sqrt (-growthDiscriminant β C) : ℝ) : ℂ) := by
    rw [growthRootComplexMinus_def]; push_cast; ring
  rw [hrew, norm_ofReal_add_I_mul_ofReal, neg_sq,
    Real.sq_sqrt (neg_nonneg.mpr hΔ), growthDiscriminant_def]
  have h1 : (growthHalfTrace β C) ^ 2 + -((growthHalfTrace β C) ^ 2 - 1) = 1 := by ring
  rw [h1, Real.sqrt_one]

/-- In the stable regime `growthDiscriminant β C ≤ 0`, every solution of `IsGrowthFactor β C G` has
unit modulus `‖G‖ = 1`. -/
theorem IsGrowthFactor.norm_eq_one_of_discriminant_nonpos {β C : ℝ}
    (hΔ : growthDiscriminant β C ≤ 0) {G : ℂ} (hG : IsGrowthFactor β C G) :
    ‖G‖ = 1 := by
  rcases (isGrowthFactor_iff_eq_complexRoots hΔ G).mp hG with rfl | rfl
  · exact norm_growthRootComplexMinus hΔ
  · exact norm_growthRootComplexPlus hΔ

/-! #### Single-Mode Stability Equivalences & Sharp 6/7 Interior CFL Bound -/

/-- The reduced discriminant is nonpositive if and only if the half-trace lies in $[-1, 1]$. -/
theorem growthDiscriminant_nonpos_iff_mem_Icc (β C : ℝ) :
    growthDiscriminant β C ≤ 0 ↔ growthHalfTrace β C ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [growthDiscriminant_def, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ by nlinarith⟩

/-- Single-mode von Neumann stability equivalence: every root of `IsGrowthFactor β C` has modulus at
most $1$ if and only if `growthDiscriminant β C ≤ 0`. -/
theorem isGrowthFactor_all_norm_le_one_iff (β C : ℝ) :
    (∀ G : ℂ, IsGrowthFactor β C G → ‖G‖ ≤ 1) ↔ growthDiscriminant β C ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun hΔ G hG ↦ (hG.norm_eq_one_of_discriminant_nonpos hΔ).le⟩
  by_contra! hpos
  rcases exists_isGrowthFactor_one_lt_norm hpos with ⟨G, hG, hgt⟩
  linarith [h G hG]

/-- Single-mode stability in terms of the half-trace interval $[-1, 1]$. -/
theorem isGrowthFactor_all_norm_le_one_iff_halfTrace_mem_Icc (β C : ℝ) :
    (∀ G : ℂ, IsGrowthFactor β C G → ‖G‖ ≤ 1) ↔ growthHalfTrace β C ∈ Set.Icc (-1 : ℝ) 1 :=
  (isGrowthFactor_all_norm_le_one_iff β C).trans (growthDiscriminant_nonpos_iff_mem_Icc β C)

/-- Because the product of the two roots of `IsGrowthFactor β C` is $1$, boundedness `‖G‖ ≤ 1` of
all growth factors is equivalent to exact unit modulus `‖G‖ = 1` of all growth factors. -/
theorem isGrowthFactor_all_norm_eq_one_iff (β C : ℝ) :
    (∀ G : ℂ, IsGrowthFactor β C G → ‖G‖ = 1) ↔ growthDiscriminant β C ≤ 0 :=
  ⟨fun h ↦ (isGrowthFactor_all_norm_le_one_iff β C).mp fun G hG ↦ (h G hG).le,
    fun hΔ _ hG ↦ hG.norm_eq_one_of_discriminant_nonpos hΔ⟩

/-- Semi-discrete pure-imaginary eigenvalue characterization of the staggered leapfrog stability
interval $[-2\mathrm{i}, 2\mathrm{i}]$: for $\beta = -\omega^2$ and time step $\Delta t$,
`growthDiscriminant (-(ω ^ 2)) dt ≤ 0` holds if and only if $|\omega \Delta t| \le 2$. -/
theorem growthDiscriminant_neg_sq_nonpos_iff (ω dt : ℝ) :
    growthDiscriminant (-(ω ^ 2)) dt ≤ 0 ↔ |ω * dt| ≤ 2 := by
  rw [growthDiscriminant_nonpos_iff_mem_Icc, growthHalfTrace_def, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, _⟩
    have hsq : (ω * dt) ^ 2 ≤ 2 ^ 2 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have hsq : (ω * dt) ^ 2 ≤ 4 := by nlinarith
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (ω * dt)]⟩

/-- Sharp unbounded interior CFL discriminant bound: for any Courant number $C > 0$,
`growthDiscriminant β C ≤ 0` holds for all $\beta \in [-\frac{49}{9}, 0]$ if and only if
$C \le \frac{6}{7}$. -/
theorem interior_cfl_discriminant_iff {C : ℝ} (hC : 0 < C) :
    (∀ β ∈ Set.Icc (-(49 / 9 : ℝ)) 0, growthDiscriminant β C ≤ 0) ↔ C ≤ 6 / 7 := by
  constructor
  · intro h
    have hnyq :=
      (growthDiscriminant_nonpos_iff_mem_Icc (-(49 / 9)) C).mp
        (h (-(49 / 9)) ⟨le_rfl, by norm_num⟩)
    rw [growthHalfTrace_def, Set.mem_Icc] at hnyq
    have hsq : C ^ 2 ≤ (6 / 7 : ℝ) ^ 2 := by linarith [hnyq.1]
    nlinarith
  · intro hle β ⟨hβlow, hβhigh⟩
    rw [growthDiscriminant_nonpos_iff_mem_Icc, growthHalfTrace_def, Set.mem_Icc]
    have hCsq : C ^ 2 ≤ (6 / 7 : ℝ) ^ 2 := by nlinarith
    have hlow : -(4 : ℝ) ≤ β * C ^ 2 := by
      calc
        -(4 : ℝ) = -(49 / 9 : ℝ) * (6 / 7 : ℝ) ^ 2 := by norm_num
        _ ≤ -(49 / 9 : ℝ) * C ^ 2 := by linarith
        _ ≤ β * C ^ 2 := mul_le_mul_of_nonneg_right hβlow (sq_nonneg C)
    have hhigh : β * C ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβhigh (sq_nonneg C)
    exact ⟨by linarith, by linarith⟩

/-- Sharp von Neumann CFL theorem for the fourth-order staggered interior stencil and staggered
leapfrog time integration on an unbounded domain: for $C > 0$, every Fourier wavenumber mode
$\theta \in \mathbb{R}$ has growth factors bounded by $1$ in modulus if and only if
$C \le \frac{6}{7}$. -/
theorem interior_cfl_iff {C : ℝ} (hC : 0 < C) :
    (∀ θ : ℝ, ∀ G : ℂ, IsGrowthFactor (dispersionBeta θ) C G → ‖G‖ ≤ 1) ↔ C ≤ 6 / 7 := by
  calc
    (∀ θ : ℝ, ∀ G : ℂ, IsGrowthFactor (dispersionBeta θ) C G → ‖G‖ ≤ 1)
        ↔ ∀ θ : ℝ, growthDiscriminant (dispersionBeta θ) C ≤ 0 := by
          simp_rw [isGrowthFactor_all_norm_le_one_iff]
    _ ↔ ∀ β ∈ Set.range dispersionBeta, growthDiscriminant β C ≤ 0 :=
          ⟨by rintro h _ ⟨θ, rfl⟩; exact h θ, fun h θ ↦ h _ ⟨θ, rfl⟩⟩
    _ ↔ ∀ β ∈ Set.Icc (-(49 / 9 : ℝ)) 0, growthDiscriminant β C ≤ 0 := by
          rw [range_dispersionBeta]
    _ ↔ C ≤ 6 / 7 := interior_cfl_discriminant_iff hC

/-- Under $C > 0$, every Fourier wavenumber mode has strictly neutral unit-modulus growth factors
(`‖G‖ = 1`) if and only if $C \le \frac{6}{7}$. -/
theorem interior_cfl_norm_eq_one_iff {C : ℝ} (hC : 0 < C) :
    (∀ θ : ℝ, ∀ G : ℂ, IsGrowthFactor (dispersionBeta θ) C G → ‖G‖ = 1) ↔ C ≤ 6 / 7 := by
  calc
    (∀ θ : ℝ, ∀ G : ℂ, IsGrowthFactor (dispersionBeta θ) C G → ‖G‖ = 1)
        ↔ ∀ θ : ℝ, growthDiscriminant (dispersionBeta θ) C ≤ 0 := by
          simp_rw [isGrowthFactor_all_norm_eq_one_iff]
    _ ↔ ∀ β ∈ Set.range dispersionBeta, growthDiscriminant β C ≤ 0 :=
          ⟨by rintro h _ ⟨θ, rfl⟩; exact h θ, fun h θ ↦ h _ ⟨θ, rfl⟩⟩
    _ ↔ ∀ β ∈ Set.Icc (-(49 / 9 : ℝ)) 0, growthDiscriminant β C ≤ 0 := by
          rw [range_dispersionBeta]
    _ ↔ C ≤ 6 / 7 := interior_cfl_discriminant_iff hC

/-! #### Explicit Nyquist Instability Witness (`6 / 7 < C`) & Critical CFL Witness (`C = 6 / 7`) -/

/-- Whenever the Courant number exceeds $\frac{6}{7}$, the Nyquist mode $\theta = \pi$ has strictly
positive discriminant. -/
theorem nyquist_growthDiscriminant_pos {C : ℝ} (hC : 6 / 7 < C) :
    0 < growthDiscriminant (dispersionBeta Real.pi) C := by
  rw [dispersionBeta_pi, growthDiscriminant_def, growthHalfTrace_def]
  have hCsq : (6 / 7 : ℝ) ^ 2 < C ^ 2 := by nlinarith
  have htr : 1 + -(49 / 9 : ℝ) * C ^ 2 / 2 < -1 := by linarith
  nlinarith

/-- Explicit sharpness witness at the Nyquist mode $\theta = \pi$: whenever $C > \frac{6}{7}$, the
real growth root `growthRootRealMinus (dispersionBeta Real.pi) C` is strictly less than $-1$. -/
theorem nyquist_growthRootRealMinus_lt_neg_one {C : ℝ} (hC : 6 / 7 < C) :
    growthRootRealMinus (dispersionBeta Real.pi) C < -1 := by
  have hΔ := nyquist_growthDiscriminant_pos hC
  have hpos : 0 < Real.sqrt (growthDiscriminant (dispersionBeta Real.pi) C) :=
    Real.sqrt_pos.mpr hΔ
  have htr : growthHalfTrace (dispersionBeta Real.pi) C < -1 := by
    rw [dispersionBeta_pi, growthHalfTrace_def]
    have hCsq : (6 / 7 : ℝ) ^ 2 < C ^ 2 := by nlinarith
    linarith
  rw [growthRootRealMinus_def]
  linarith

/-- Whenever $C > \frac{6}{7}$, the Nyquist growth root
$G_1 = \text{growthRootRealMinus}(\beta(\pi), C)$ is a genuine root of `IsGrowthFactor` with
modulus strictly exceeding $1$ whose time-step powers diverge exponentially to $+\infty$. -/
theorem nyquist_mode_exponential_instability {C : ℝ} (hC : 6 / 7 < C) :
    let G : ℂ := (growthRootRealMinus (dispersionBeta Real.pi) C : ℂ)
    IsGrowthFactor (dispersionBeta Real.pi) C G ∧
      1 < ‖G‖ ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖G ^ n‖) Filter.atTop Filter.atTop := by
  intro G
  have hΔ := nyquist_growthDiscriminant_pos hC
  have hlt := nyquist_growthRootRealMinus_lt_neg_one hC
  have hG : IsGrowthFactor (dispersionBeta Real.pi) C G :=
    isGrowthFactor_growthRootRealMinus hΔ.le
  have hnorm : 1 < ‖G‖ := by
    change 1 < ‖(growthRootRealMinus (dispersionBeta Real.pi) C : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact ⟨hG, hnorm, by simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hnorm⟩

private theorem alternating_interiorStencilNReal {dx : ℝ} (c : ℝ) (m : ℤ) :
    interiorStencilNReal dx (fun j : ℤ ↦ c * (-1 : ℝ) ^ j) m =
      -(7 / 3 : ℝ) * dx⁻¹ * c * (-1 : ℝ) ^ m := by
  have h1 : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  have h2 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  have h3 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
  unfold interiorStencilNReal
  dsimp only
  rw [h1, h2, h3]
  ring

private theorem alternating_interiorStencilMReal {dx : ℝ} (c : ℝ) (i : ℤ) :
    interiorStencilMReal dx (fun m : ℤ ↦ c * (-1 : ℝ) ^ m) i =
      (7 / 3 : ℝ) * dx⁻¹ * c * (-1 : ℝ) ^ i := by
  have h1 : (-1 : ℝ) ^ (i - 2) = (-1 : ℝ) ^ i := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num
  have h2 : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ i) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  have h3 : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  unfold interiorStencilMReal
  dsimp only
  rw [h1, h2, h3]
  ring

/-- Supercritical real-valued leapfrog blowup theorem: for any positive spatial spacing
$\Delta x > 0$ and supercritical time step $\Delta t > \frac{6}{7} \Delta x$, there exists an
explicit real-valued staggered leapfrog grid solution `(V, σ)` on $\mathbb{Z} \times \mathbb{Z}$
whose origin amplitude `|σ n 0|` grows exponentially to $+\infty$ as $n \to \infty$. -/
theorem exists_supercritical_staggeredLeapfrogReal_blowup {dt dx : ℝ} (hdx : 0 < dx)
    (hdt : (6 / 7 : ℝ) * dx < dt) :
    ∃ V σ : ℤ → ℤ → ℝ,
      IsStaggeredLeapfrogUnboundedReal dt dx V σ ∧
        σ 0 0 = 1 ∧
        Filter.Tendsto (fun n : ℕ ↦ |σ (n : ℤ) 0|) Filter.atTop Filter.atTop := by
  have hC : 6 / 7 < dt / dx := (lt_div_iff₀ hdx).mpr hdt
  set C := dt / dx
  set G := growthRootRealMinus (dispersionBeta Real.pi) C
  have hlt : G < -1 := nyquist_growthRootRealMinus_lt_neg_one hC
  have hGne : G ≠ 0 := by linarith
  have hGm1 : G - 1 ≠ 0 := by linarith
  have hquadR : G ^ 2 - (2 - (49 / 9 : ℝ) * C ^ 2) * G + 1 = 0 := by
    have hGC := isGrowthFactor_growthRootRealMinus (nyquist_growthDiscriminant_pos hC).le
    change (G : ℂ) ^ 2 - ((2 + dispersionBeta Real.pi * C ^ 2 : ℝ) : ℂ) * (G : ℂ) + 1 = 0 at hGC
    rw [dispersionBeta_pi] at hGC
    push_cast at hGC
    have hR : ((G ^ 2 - (2 - (49 / 9 : ℝ) * C ^ 2) * G + 1 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination hGC
    exact Complex.ofReal_eq_zero.mp hR
  refine ⟨fun n m ↦ -(7 / 3 : ℝ) * C * (G - 1)⁻¹ * G ^ (n + 1) * (-1 : ℝ) ^ m,
    fun n i ↦ G ^ n * (-1 : ℝ) ^ i, ⟨?_, ?_⟩, by simp, ?_⟩
  · intro n i
    dsimp only
    have hS :
        interiorStencilMReal dx
            (fun m ↦ -(7 / 3 : ℝ) * C * (G - 1)⁻¹ * G ^ (n + 1) * (-1 : ℝ) ^ m) i =
          (7 / 3 : ℝ) * dx⁻¹ * (-(7 / 3 : ℝ) * C * (G - 1)⁻¹ * G ^ (n + 1)) * (-1 : ℝ) ^ i :=
      alternating_interiorStencilMReal _ i
    rw [hS, zpow_add_one₀ hGne n]
    have hc : dt * dx⁻¹ = C := (div_eq_mul_inv dt dx).symm
    have hrel : -(49 / 9 : ℝ) * C ^ 2 * G = (G - 1) ^ 2 := by linear_combination -hquadR
    have hrat :
        dt * ((7 / 3 : ℝ) * dx⁻¹ * (-(7 / 3 : ℝ) * C * (G - 1)⁻¹ * (G ^ n * G)) * (-1 : ℝ) ^ i) =
          (G - 1) * G ^ n * (-1 : ℝ) ^ i := by
      calc
        dt * ((7 / 3 : ℝ) * dx⁻¹ * (-(7 / 3 : ℝ) * C * (G - 1)⁻¹ * (G ^ n * G)) * (-1 : ℝ) ^ i)
            = (-(49 / 9 : ℝ) * (dt * dx⁻¹) * C * G) * (G - 1)⁻¹ * G ^ n * (-1 : ℝ) ^ i := by ring
        _ = (-(49 / 9 : ℝ) * C ^ 2 * G) * (G - 1)⁻¹ * G ^ n * (-1 : ℝ) ^ i := by rw [hc]; ring
        _ = (G - 1) ^ 2 * (G - 1)⁻¹ * G ^ n * (-1 : ℝ) ^ i := by rw [hrel]
        _ = (G - 1) * ((G - 1) * (G - 1)⁻¹) * G ^ n * (-1 : ℝ) ^ i := by ring
        _ = (G - 1) * G ^ n * (-1 : ℝ) ^ i := by rw [mul_inv_cancel₀ hGm1]; ring
    rw [hrat]
    ring
  · intro n m
    dsimp only
    have hN :
        interiorStencilNReal dx (fun j ↦ G ^ n * (-1 : ℝ) ^ j) m =
          -(7 / 3 : ℝ) * dx⁻¹ * G ^ n * (-1 : ℝ) ^ m := by
      simpa [mul_assoc] using alternating_interiorStencilNReal (dx := dx) (G ^ n) m
    rw [hN]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, zpow_add_one₀ hGne n]
    have hc : dt * dx⁻¹ = C := (div_eq_mul_inv dt dx).symm
    calc
      -(7 / 3 : ℝ) * C * (G - 1)⁻¹ * (G ^ n * G) * (-1 : ℝ) ^ m -
          -(7 / 3 : ℝ) * C * (G - 1)⁻¹ * G ^ n * (-1 : ℝ) ^ m
          = -(7 / 3 : ℝ) * C * ((G - 1) * (G - 1)⁻¹) * G ^ n * (-1 : ℝ) ^ m := by ring
      _ = -(7 / 3 : ℝ) * C * G ^ n * (-1 : ℝ) ^ m := by rw [mul_inv_cancel₀ hGm1]; ring
      _ = dt * (-(7 / 3 : ℝ) * dx⁻¹ * G ^ n * (-1 : ℝ) ^ m) := by rw [← hc]; ring
  · have habs : (fun n : ℕ ↦ |G ^ (n : ℤ) * (-1 : ℝ) ^ (0 : ℤ)|) = fun n : ℕ ↦ (-G) ^ n := by
      ext n
      rw [zpow_zero, mul_one, zpow_natCast, abs_pow, abs_of_neg (by linarith)]
    rw [habs]
    exact tendsto_pow_atTop_atTop_of_one_lt (by linarith)

/-- Non-vacuity and neutral stability at the sharp critical Courant number $C = \frac{6}{7}$:
$\frac{6}{7} > 0$, and for every wavenumber $\theta \in \mathbb{R}$ and every growth factor $G$
satisfying `IsGrowthFactor (dispersionBeta θ) (6 / 7) G`, one has `‖G‖ = 1`. -/
theorem critical_cfl_six_div_seven_stable :
    0 < (6 / 7 : ℝ) ∧
      ∀ θ : ℝ, ∀ G : ℂ, IsGrowthFactor (dispersionBeta θ) (6 / 7) G → ‖G‖ = 1 :=
  ⟨by norm_num, (interior_cfl_norm_eq_one_iff (by norm_num : (0 : ℝ) < 6 / 7)).mpr le_rfl⟩

/-- At the critical Courant number $C = \frac{6}{7}$ and Nyquist wavenumber $\theta = \pi$, the
unique double growth factor is $G = -1$. -/
theorem critical_cfl_nyquist_iff (G : ℂ) :
    IsGrowthFactor (dispersionBeta Real.pi) (6 / 7) G ↔ G = -1 := by
  rw [isGrowthFactor_def, dispersionBeta_pi]
  have hfac :
      G ^ 2 - ((2 + -(49 / 9) * (6 / 7 : ℝ) ^ 2 : ℝ) : ℂ) * G + 1 = (G + 1) ^ 2 := by
    push_cast; ring
  rw [hfac, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]

/-- Concrete real-valued bounded oscillating staggered leapfrog witness at the critical Courant
number $C = \frac{6}{7}$: for every $\Delta x > 0$ and $\Delta t = \frac{6}{7} \Delta x$, the
Nyquist standing wave $\Sigma_i^{(n)} = (-1)^{n + i}$, $V_m^{(n)} = -(-1)^{n + m}$ satisfies
`IsStaggeredLeapfrogUnboundedReal dt dx` on $\mathbb{Z} \times \mathbb{Z}$ with unit amplitude
$|\Sigma_i^{(n)}| = 1$ for all $n, i$. -/
theorem exists_critical_staggeredLeapfrogReal_oscillating {dx : ℝ} (hdx : 0 < dx) :
    ∃ V σ : ℤ → ℤ → ℝ,
      IsStaggeredLeapfrogUnboundedReal ((6 / 7 : ℝ) * dx) dx V σ ∧
        ∀ n i : ℤ, |σ n i| = 1 := by
  refine ⟨fun n m ↦ -((-1 : ℝ) ^ n) * (-1 : ℝ) ^ m,
    fun n i ↦ (-1 : ℝ) ^ n * (-1 : ℝ) ^ i, ⟨?_, ?_⟩, ?_⟩
  · intro n i
    dsimp only
    have hM := alternating_interiorStencilMReal (dx := dx) (-((-1 : ℝ) ^ n)) i
    have hnp1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
    rw [hM, hnp1]
    have hdxne : dx ≠ 0 := hdx.ne'
    field_simp [hdxne]
    ring
  · intro n m
    dsimp only
    have hN := alternating_interiorStencilNReal (dx := dx) ((-1 : ℝ) ^ n) m
    have hnm1 : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
    rw [hN, hnm1]
    have hdxne : dx ≠ 0 := hdx.ne'
    field_simp [hdxne]
    ring
  · intro n i
    rw [abs_mul, abs_zpow, abs_zpow, abs_neg, abs_one, one_zpow, one_zpow, mul_one]

end Papers.arxiv_2209_00713
