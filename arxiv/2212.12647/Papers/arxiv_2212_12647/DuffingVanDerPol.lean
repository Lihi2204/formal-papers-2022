module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai Ming Chau, Shingyu Leung, "Within-Cluster
   Variability Exponent for Identifying Coherent Structures in Dynamical Systems", arXiv:2212.12647
   (v1), https://arxiv.org/abs/2212.12647. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12647.AdaptiveRefinement
public import Papers.arxiv_2212_12647.FlowAndFTLE
public import Papers.arxiv_2212_12647.OnTheFly
public import Papers.arxiv_2212_12647.WCVE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Forced-Damped Duffing–van der Pol Equation (`arXiv:2212.12647`, Section 4.2)

Formalization of the forced-damped Duffing–van der Pol benchmark dynamical system from Section 4.2
of Chau and Leung, *Within-Cluster Variability Exponent for Identifying Coherent Structures in
Dynamical Systems* (`arXiv:2212.12647v1`, `chaleu22_NonFormat.tex`):

1. **Vector field, smoothness, Jacobian, and phase-space divergence**:
   parameter structure `DuffingVdPParams`, standard benchmark parameters `duffingVdPStdParams`,
   vector field `duffingVdPField`, $C^\infty$ smoothness (`contDiff_duffingVdPField`), exact
   $2 \times 2$ spatial Fréchet Jacobian (`hasFDerivAt_duffingVdPField`,
   `deformationMatrix_duffingVdPField_eq`), and exact divergence formula
   $\nabla \cdot \mathbf{u} = \mu(1 - x^2)$ (`divergence_duffingVdPField_eq`), distinguishing
   expansion ($|x| < 1$), vanishing ($|x| = 1$), and contraction ($|x| > 1$) when $\mu > 0$.
2. **Computational domain, explicit Lipschitz bounds, and box-clamped global ODE flow**:
   rectangular box `duffingVdPRectBox`, benchmark domain `duffingVdPBox` $= [-2, 2] \times [-1.5,
   1.5]$, explicit polynomial spatial Lipschitz constants and `LipschitzOnWith` bounds
   (`lipschitzOnWith_duffingVdPField_rectBox`, `lipschitzOnWith_duffingVdPField_box`),
   $1$-Lipschitz box projection `duffingVdPBoxClamp`, globally continuous and globally Lipschitz
   clamped field `duffingVdPBoxField`, global flow `duffingVdPFlow`, and exact unclamped ODE
   correspondence and uniqueness for orbits staying inside `duffingVdPBox`
   (`hasDerivAt_duffingVdPFlow_of_mem_box`, `eq_duffingVdPFlow_of_mem_box`).
3. **Equilibria, forced non-equilibrium, benchmark discretization, and WCVE pipeline**:
   complete classification of unforced equilibria $(0, 0), (1, 0), (-1, 0)$
   (`duffingVdPField_eq_zero_iff_unforced`), nonexistence of equilibria and constant orbits under
   nonzero harmonic forcing (`not_exists_equilibrium_forced`), benchmark grid and time
   discretization ($401 \times 301 = 120701$ points, $T = 10$, $\Delta t = 0.1$, $n = 100$),
   trajectory matrix `duffingVdPTraj`, Grönwall FTLE upper bound `duffingVdP_ftle_le`, and
   end-to-end WCVE, Lloyd, adaptive refinement, and on-the-fly prefix consistency on unforced
   equilibrium orbits (`duffingVdP_unforced_wcve_nondegenerate_and_bounds`) together with standard
   forced-system non-degeneracy (`duffingVdPStd_nondegeneracy`).

## Main declarations

- `DuffingVdPParams`, `duffingVdPStdParams`, `duffingVdPField`, `duffingVdPStdField_apply`,
  `contDiff_duffingVdPField`, `hasFDerivAt_duffingVdPField`,
  `deformationMatrix_duffingVdPField_eq`, `divergence_duffingVdPField_eq`,
  `divergence_duffingVdPField_pos_of_abs_lt_one`,
  `divergence_duffingVdPField_eq_zero_of_abs_eq_one`,
  `divergence_duffingVdPField_neg_of_one_lt_abs`.
- `duffingVdPRectBox`, `duffingVdPBox`, `duffingVdPRectLipConst`, `duffingVdPBoxLipConst`,
  `lipschitzOnWith_duffingVdPField_rectBox`, `lipschitzOnWith_duffingVdPField_box`,
  `duffingVdPBoxClamp`, `duffingVdPBoxField`, `continuous_duffingVdPBoxField`,
  `lipschitzWith_duffingVdPBoxField`, `duffingVdPFlow`, `hasDerivAt_duffingVdPFlow_of_mem_box`,
  `eq_duffingVdPFlow_of_mem_box`.
- `duffingVdPField_eq_zero_iff_unforced`, `duffingVdPFlow_zero_eq`, `duffingVdPFlow_one_zero_eq`,
  `duffingVdPFlow_neg_one_zero_eq`, `not_exists_equilibrium_forced`, `duffingVdPGridPoint`,
  `duffingVdPGridPoint_mem_box`, `duffingVdP_benchmark_specs`, `duffingVdPTraj`,
  `duffingVdPTraj_step_eq`, `duffingVdP_ftle_le`,
  `duffingVdP_unforced_wcve_nondegenerate_and_bounds`, `duffingVdPStd_nondegeneracy`.

## Source correspondence

- `chaleu22_NonFormat.tex` (Section 4.2,
  , lines 554–654):
  - Vector field equation (lines 641–644): `DuffingVdPParams`, `duffingVdPStdParams`,
    `duffingVdPField`, `duffingVdPStdField_apply`, `contDiff_duffingVdPField`,
    `hasFDerivAt_duffingVdPField`, `divergence_duffingVdPField_eq`.
  - Computational box $[-2, 2] \times [-1.5, 1.5]$, mesh size $\Delta x = \Delta y = 1/100$,
    time step $\Delta t = 0.1$, and horizon $T = 10$ (lines 570, 645): `duffingVdPBox`,
    `lipschitzOnWith_duffingVdPField_box`, `duffingVdPBoxClamp`, `duffingVdPBoxField`,
    `duffingVdPFlow`, `hasDerivAt_duffingVdPFlow_of_mem_box`, `eq_duffingVdPFlow_of_mem_box`,
    `duffingVdPGridPoint`, `duffingVdP_benchmark_specs`.
  - FTLE, $k$-means WCVE, adaptive refinement ($N = 3$), and *on-the-fly* evaluation
    (, , ,
    , , lines 557–653):
    `duffingVdPTraj`, `duffingVdPTraj_step_eq`, `duffingVdP_ftle_le`,
    `duffingVdP_unforced_wcve_nondegenerate_and_bounds`, `duffingVdPStd_nondegeneracy`.

## Formalization Notes

- **Polynomial superlinear growth vs. global Lipschitz ODE flows**: the cubic nonlinearity
  $-x^3 - \mu y x^2$ in line 643 is smooth and locally Lipschitz on every bounded box
  $[-R_x, R_x] \times [-R_y, R_y]$, but not globally Lipschitz on $\mathbb{R}^2$. To obtain a
  well-defined global Picard flow via `flowMapGlobal`, we extend the field outside
  $[-2, 2] \times [-1.5, 1.5]$ via the $1$-Lipschitz box projection `duffingVdPBoxClamp` and
  establish exact correspondence and uniqueness with the unclamped ODE on any orbit remaining inside
  `duffingVdPBox`.
- **Minor spelling in subsection heading**: line 554 writes "Duffing van del Pol" instead of
  "Duffing van der Pol".
- **Adaptive refinement divisibility for $n = 100$**: Figure
  uses $N = 3$ dyadic refinement levels with $n = 100$ ($\Delta t = 0.1$, $T = 10$), where
  $2^3 = 8 \nmid 100$; under the endpoint-preserving subsampling count
  `subsampleLen 100 3 = 100 / 8 + 1 = 13`, the general coarse-to-fine WCSS machinery applies without
  requiring $2^N \mid n$.
-/

@[expose] public section

namespace Papers.arxiv_2212_12647

open Filter Function Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Parameters, Vector Field, Smoothness, Jacobian, and Divergence -/

section VectorField

/-- Parameters `(alpha, beta, mu, amp, omega)` for the forced-damped Duffing–van der Pol system
`\dot{x} = y`, `\dot{y} = α x - β x^3 + μ y (1 - x^2) + amp sin(ω t)`. -/
@[ext]
structure DuffingVdPParams where
  /-- Linear stiffness coefficient `α`. -/
  alpha : ℝ
  /-- Cubic Duffing nonlinearity coefficient `β`. -/
  beta : ℝ
  /-- Van der Pol damping/anti-damping coefficient `μ`. -/
  mu : ℝ
  /-- Harmonic forcing amplitude `amp`. -/
  amp : ℝ
  /-- Harmonic forcing angular frequency `ω`. -/
  omega : ℝ

/-- Standard benchmark parameters `(α, β, μ, amp, ω) = (1, 1, 0.5, 0.1, 1)` for the
forced-damped Duffing–van der Pol vector field. -/
def duffingVdPStdParams : DuffingVdPParams := ⟨1, 1, 0.5, 0.1, 1⟩

lemma duffingVdPStdParams_def :
    duffingVdPStdParams = ⟨1, 1, 0.5, 0.1, 1⟩ := rfl

@[simp, grind =]
lemma duffingVdPStdParams_alpha : duffingVdPStdParams.alpha = 1 := rfl

@[simp, grind =]
lemma duffingVdPStdParams_beta : duffingVdPStdParams.beta = 1 := rfl

@[simp, grind =]
lemma duffingVdPStdParams_mu : duffingVdPStdParams.mu = 0.5 := rfl

@[simp, grind =]
lemma duffingVdPStdParams_amp : duffingVdPStdParams.amp = 0.1 := rfl

@[simp, grind =]
lemma duffingVdPStdParams_omega : duffingVdPStdParams.omega = 1 := rfl

/-- Forced-damped Duffing–van der Pol vector field
`u(t, (x, y)) = (y, α x - β x^3 + μ y (1 - x^2) + amp sin(ω t))` on `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def duffingVdPField (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1,
    params.alpha * p 0 - params.beta * (p 0) ^ 3 +
      params.mu * p 1 * (1 - (p 0) ^ 2) + params.amp * Real.sin (params.omega * t)]

/-- Unfolded definition of `duffingVdPField`. -/
lemma duffingVdPField_def (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p = WithLp.toLp 2 ![p 1,
      params.alpha * p 0 - params.beta * (p 0) ^ 3 +
        params.mu * p 1 * (1 - (p 0) ^ 2) + params.amp * Real.sin (params.omega * t)] := rfl

/-- First component `u₀(t, p) = p 1` of `duffingVdPField`. -/
@[simp, grind =]
lemma duffingVdPField_apply_zero (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p 0 = p 1 := rfl

/-- Second component of `duffingVdPField`. -/
@[simp, grind =]
lemma duffingVdPField_apply_one (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p 1 =
      params.alpha * p 0 - params.beta * (p 0) ^ 3 +
        params.mu * p 1 * (1 - (p 0) ^ 2) + params.amp * Real.sin (params.omega * t) := rfl

/-- Exact evaluation of `duffingVdPField` at the standard benchmark parameters
`duffingVdPStdParams`. -/
theorem duffingVdPStdField_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField duffingVdPStdParams t p =
      WithLp.toLp 2 ![p 1,
        p 0 - (p 0) ^ 3 + 0.5 * p 1 * (1 - (p 0) ^ 2) + 0.1 * Real.sin t] := by
  ext i
  fin_cases i <;> simp

private lemma coordZero_eq_inner (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 = ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma coordOne_eq_inner (p : EuclideanSpace ℝ (Fin 2)) :
    p 1 = ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma duffingVdPField_eq_basis_sum (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p =
      p 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (params.alpha * p 0 - params.beta * (p 0) ^ 3 +
          params.mu * p 1 * (1 - (p 0) ^ 2) + params.amp * Real.sin (params.omega * t)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Joint $C^\infty$ smoothness of `(t, p) ↦ duffingVdPField params t p` on `ℝ × ℝ²`. -/
theorem contDiff_duffingVdPField (params : DuffingVdPParams) :
    ContDiff ℝ ∞ (Function.uncurry (duffingVdPField params)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₁
  have hL₀ (q : EuclideanSpace ℝ (Fin 2)) : L₀ q = q 0 := (coordZero_eq_inner q).symm
  have hL₁ (q : EuclideanSpace ℝ (Fin 2)) : L₁ q = q 1 := (coordOne_eq_inner q).symm
  have hfun : Function.uncurry (duffingVdPField params) = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      L₁ q.2 • e₀ +
        (params.alpha * L₀ q.2 - params.beta * (L₀ q.2) ^ 3 +
          params.mu * L₁ q.2 * (1 - (L₀ q.2) ^ 2) + params.amp * Real.sin (params.omega * q.1)) •
          e₁ := by
    funext ⟨t, p⟩
    simpa only [Function.uncurry_apply_pair, hL₀, hL₁] using
      duffingVdPField_eq_basis_sum params t p
  rw [hfun]
  have hx : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ L₀ q.2) :=
    L₀.contDiff.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ L₁ q.2) :=
    L₁.contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      params.amp * Real.sin (params.omega * q.1)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have hcomp₁ : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      params.alpha * L₀ q.2 - params.beta * (L₀ q.2) ^ 3 +
        params.mu * L₁ q.2 * (1 - (L₀ q.2) ^ 2) + params.amp * Real.sin (params.omega * q.1)) :=
    (((contDiff_const.mul hx).sub (contDiff_const.mul (hx.pow 3))).add
      ((contDiff_const.mul hy).mul (contDiff_const.sub (hx.pow 2)))).add hsin
  exact (hy.smul contDiff_const).add (hcomp₁.smul contDiff_const)

/-- Exact spatial Fréchet derivative of `duffingVdPField` at `p`, represented by the
$2 \times 2$ Jacobian matrix
`[[0, 1], [α - 3 β x^2 - 2 μ x y, μ (1 - x^2)]]`. -/
theorem hasFDerivAt_duffingVdPField (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (duffingVdPField params t)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![0, 1],
          ![params.alpha - 3 * params.beta * (p 0) ^ 2 - 2 * params.mu * p 0 * p 1,
            params.mu * (1 - (p 0) ^ 2)]])) p := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₁
  have hL₀ (q : EuclideanSpace ℝ (Fin 2)) : L₀ q = q 0 := (coordZero_eq_inner q).symm
  have hL₁ (q : EuclideanSpace ℝ (Fin 2)) : L₁ q = q 1 := (coordOne_eq_inner q).symm
  have hfun : duffingVdPField params t = fun q : EuclideanSpace ℝ (Fin 2) ↦
      L₁ q • e₀ +
        (params.alpha * L₀ q - params.beta * (L₀ q) ^ 3 +
          params.mu * L₁ q * (1 - (L₀ q) ^ 2) + params.amp * Real.sin (params.omega * t)) •
          e₁ := by
    funext q
    simpa only [hL₀, hL₁] using duffingVdPField_eq_basis_sum params t q
  rw [hfun]
  have hdL₀ : HasFDerivAt L₀ L₀ p := L₀.hasFDerivAt
  have hdL₁ : HasFDerivAt L₁ L₁ p := L₁.hasFDerivAt
  have h1 : HasFDerivAt (fun q ↦ params.alpha * L₀ q) (params.alpha • L₀) p :=
    hdL₀.const_mul params.alpha
  have hpow3 : HasFDerivAt (fun q ↦ (L₀ q) ^ 3) ((3 * (L₀ p) ^ 2) • L₀) p := by
    simpa [Nat.cast_ofNat] using hdL₀.pow 3
  have h2 : HasFDerivAt (fun q ↦ params.beta * (L₀ q) ^ 3)
      ((3 * params.beta * (L₀ p) ^ 2) • L₀) p := by
    simpa [smul_smul, mul_assoc, mul_left_comm] using hpow3.const_mul params.beta
  have hpow2 : HasFDerivAt (fun q ↦ (L₀ q) ^ 2) ((2 * L₀ p) • L₀) p := by
    simpa using hdL₀.pow 2
  have h1mx2 : HasFDerivAt (fun q ↦ 1 - (L₀ q) ^ 2) (0 - (2 * L₀ p) • L₀) p :=
    (hasFDerivAt_const (1 : ℝ) p).sub hpow2
  have h3a : HasFDerivAt (fun q ↦ params.mu * L₁ q) (params.mu • L₁) p :=
    hdL₁.const_mul params.mu
  have h3 : HasFDerivAt (fun q ↦ params.mu * L₁ q * (1 - (L₀ q) ^ 2))
      ((params.mu * L₁ p) • (0 - (2 * L₀ p) • L₀) + (1 - (L₀ p) ^ 2) • (params.mu • L₁)) p :=
    h3a.mul h1mx2
  have h4 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      params.amp * Real.sin (params.omega * t)) 0 p :=
    hasFDerivAt_const (𝕜 := ℝ) (params.amp * Real.sin (params.omega * t)) p
  have htot := (hdL₁.smul_const e₀).add ((((h1.sub h2).add h3).add h4).smul_const e₁)
  convert htot using 1
  ext v i
  rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i
  · simp [Fin.sum_univ_two, e₀, e₁, L₀, L₁, hL₁]
  · simp [Fin.sum_univ_two, e₀, e₁, L₀, L₁, hL₀, hL₁]
    ring

/-- Global spatial Fréchet differentiability of `duffingVdPField params t`. -/
theorem differentiable_duffingVdPField (params : DuffingVdPParams) (t : ℝ) :
    Differentiable ℝ (duffingVdPField params t) := fun p ↦
  (hasFDerivAt_duffingVdPField params t p).differentiableAt

/-- Exact spatial deformation matrix `Matrix.deformationMatrix (duffingVdPField params t) p`. -/
theorem deformationMatrix_duffingVdPField_eq (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (duffingVdPField params t) p =
      Matrix.of
        ![![0, 1],
          ![params.alpha - 3 * params.beta * (p 0) ^ 2 - 2 * params.mu * p 0 * p 1,
            params.mu * (1 - (p 0) ^ 2)]] :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_duffingVdPField params t p)

/-- Exact Eulerian divergence formula
`\nabla \cdot \mathbf{u}(t, (x, y)) = \mu (1 - x^2)` for `duffingVdPField`. -/
theorem divergence_duffingVdPField_eq (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (Matrix.deformationMatrix (duffingVdPField params t) p) =
      params.mu * (1 - (p 0) ^ 2) := by
  rw [deformationMatrix_duffingVdPField_eq, Matrix.trace, Fin.sum_univ_two]
  simp

/-- For `0 < params.mu`, the Duffing–van der Pol vector field is phase-space expanding
(`0 < divergence`) whenever `|p 0| < 1`. -/
theorem divergence_duffingVdPField_pos_of_abs_lt_one {params : DuffingVdPParams}
    (hmu : 0 < params.mu) (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hx : |p 0| < 1) :
    0 < Matrix.trace (Matrix.deformationMatrix (duffingVdPField params t) p) := by
  rw [divergence_duffingVdPField_eq]
  have hsq : (p 0) ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  exact mul_pos hmu (sub_pos.mpr hsq)

/-- The Duffing–van der Pol divergence vanishes along the vertical lines `|p 0| = 1`. -/
theorem divergence_duffingVdPField_eq_zero_of_abs_eq_one (params : DuffingVdPParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : |p 0| = 1) :
    Matrix.trace (Matrix.deformationMatrix (duffingVdPField params t) p) = 0 := by
  rw [divergence_duffingVdPField_eq]
  have hsq : (p 0) ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  rw [hsq, sub_self, mul_zero]

/-- For `0 < params.mu`, the Duffing–van der Pol vector field is phase-space contracting
(`divergence < 0`) whenever `1 < |p 0|`. -/
theorem divergence_duffingVdPField_neg_of_one_lt_abs {params : DuffingVdPParams}
    (hmu : 0 < params.mu) (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hx : 1 < |p 0|) :
    Matrix.trace (Matrix.deformationMatrix (duffingVdPField params t) p) < 0 := by
  rw [divergence_duffingVdPField_eq]
  have hsq : 1 < (p 0) ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 < |p 0| ^ 2 := by nlinarith [abs_nonneg (p 0)]
    simpa [sq_abs] using h1
  exact mul_neg_of_pos_of_neg hmu (sub_neg.mpr hsq)

end VectorField

/-! ### 2. Computational Box, Explicit Lipschitz Bound, and Clamped Global Flow -/

section BoxAndFlow

/-- Symmetric coordinate rectangle `[-R_x, R_x] × [-R_y, R_y]` in `EuclideanSpace ℝ (Fin 2)`. -/
def duffingVdPRectBox (Rx Ry : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry}

lemma duffingVdPRectBox_def (Rx Ry : ℝ) :
    duffingVdPRectBox Rx Ry = {p | p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry} := rfl

@[simp, grind =]
lemma mem_duffingVdPRectBox_iff {Rx Ry : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ duffingVdPRectBox Rx Ry ↔ p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry := Iff.rfl

/-- Benchmark computational box `[-2, 2] × [-1.5, 1.5]` in `EuclideanSpace ℝ (Fin 2)`. -/
def duffingVdPBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (-2 : ℝ) 2 ∧ p 1 ∈ Icc (-1.5 : ℝ) 1.5}

lemma duffingVdPBox_def :
    duffingVdPBox = {p | p 0 ∈ Icc (-2 : ℝ) 2 ∧ p 1 ∈ Icc (-1.5 : ℝ) 1.5} := rfl

@[simp, grind =]
lemma mem_duffingVdPBox_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ duffingVdPBox ↔ p 0 ∈ Icc (-2 : ℝ) 2 ∧ p 1 ∈ Icc (-1.5 : ℝ) 1.5 := Iff.rfl

/-- Equivalence between `duffingVdPBox` and `duffingVdPRectBox 2 1.5`. -/
theorem duffingVdPBox_eq_duffingVdPRectBox :
    duffingVdPBox = duffingVdPRectBox 2 1.5 := rfl

/-- Explicit polynomial spatial Lipschitz constant on `duffingVdPRectBox Rx Ry`:
`1 + |α| + 3 |β| R_x^2 + 2 |μ| |R_x| |R_y| + |μ| (1 + R_x^2)`. -/
noncomputable def duffingVdPRectLipConst (params : DuffingVdPParams) (Rx Ry : ℝ) : ℝ :=
  1 + |params.alpha| + 3 * |params.beta| * Rx ^ 2 +
    2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)

lemma duffingVdPRectLipConst_def (params : DuffingVdPParams) (Rx Ry : ℝ) :
    duffingVdPRectLipConst params Rx Ry =
      1 + |params.alpha| + 3 * |params.beta| * Rx ^ 2 +
        2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2) := rfl

/-- Nonnegativity of `duffingVdPRectLipConst`. -/
theorem duffingVdPRectLipConst_nonneg (params : DuffingVdPParams) (Rx Ry : ℝ) :
    0 ≤ duffingVdPRectLipConst params Rx Ry := by
  rw [duffingVdPRectLipConst_def]
  positivity

/-- Explicit spatial Lipschitz constant `1 + |α| + 12 |β| + 11 |μ|` on the benchmark domain
`duffingVdPBox`. -/
noncomputable def duffingVdPBoxLipConst (params : DuffingVdPParams) : ℝ :=
  1 + |params.alpha| + 12 * |params.beta| + 11 * |params.mu|

lemma duffingVdPBoxLipConst_def (params : DuffingVdPParams) :
    duffingVdPBoxLipConst params =
      1 + |params.alpha| + 12 * |params.beta| + 11 * |params.mu| := rfl

/-- Exact equality `duffingVdPBoxLipConst params = duffingVdPRectLipConst params 2 1.5`. -/
theorem duffingVdPBoxLipConst_eq_rect (params : DuffingVdPParams) :
    duffingVdPBoxLipConst params = duffingVdPRectLipConst params 2 1.5 := by
  rw [duffingVdPBoxLipConst_def, duffingVdPRectLipConst_def]
  norm_num
  ring

/-- Nonnegativity of `duffingVdPBoxLipConst`. -/
theorem duffingVdPBoxLipConst_nonneg (params : DuffingVdPParams) :
    0 ≤ duffingVdPBoxLipConst params := by
  rw [duffingVdPBoxLipConst_def]
  positivity

/-- Numerical value `19.5` of `duffingVdPBoxLipConst duffingVdPStdParams`. -/
theorem duffingVdPBoxLipConst_std_eq :
    duffingVdPBoxLipConst duffingVdPStdParams = 19.5 := by
  rw [duffingVdPBoxLipConst_def]
  simp only [duffingVdPStdParams_alpha, duffingVdPStdParams_beta, duffingVdPStdParams_mu]
  norm_num

private lemma norm_fin2_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (v 0), ← sq_abs (v 1)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (abs_nonneg _) (abs_nonneg _)) hsq

private lemma norm_duffingVdPField_sub_le_rect (params : DuffingVdPParams) {Rx Ry : ℝ} (t : ℝ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPRectBox Rx Ry)
    (hq : q ∈ duffingVdPRectBox Rx Ry) :
    ‖duffingVdPField params t p - duffingVdPField params t q‖ ≤
      duffingVdPRectLipConst params Rx Ry * ‖p - q‖ := by
  rw [mem_duffingVdPRectBox_iff] at hp hq
  have hx₁ : |p 0| ≤ |Rx| := (abs_le.mpr hp.1).trans (le_abs_self Rx)
  have hx₂ : |q 0| ≤ |Rx| := (abs_le.mpr hq.1).trans (le_abs_self Rx)
  have hy₂ : |q 1| ≤ |Ry| := (abs_le.mpr hq.2).trans (le_abs_self Ry)
  have hRx_nn : 0 ≤ |Rx| := abs_nonneg Rx
  have hRy_nn : 0 ≤ |Ry| := abs_nonneg Ry
  have hdx : |p 0 - q 0| ≤ ‖p - q‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 0
  have hdy : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
  have hd0 : |(duffingVdPField params t p - duffingVdPField params t q) 0| ≤ ‖p - q‖ := by
    simpa only [PiLp.sub_apply, duffingVdPField_apply_zero] using hdy
  have hid : (duffingVdPField params t p - duffingVdPField params t q) 1 =
      (params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
        params.mu * q 1 * (p 0 + q 0)) * (p 0 - q 0) +
        params.mu * (1 - (p 0) ^ 2) * (p 1 - q 1) := by
    simp only [PiLp.sub_apply, duffingVdPField_apply_one]
    ring
  have hcA : |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
      params.mu * q 1 * (p 0 + q 0)| ≤
      |params.alpha| + 3 * |params.beta| * Rx ^ 2 + 2 * |params.mu| * |Rx| * |Ry| := by
    have hpoly : |(p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2| ≤ 3 * Rx ^ 2 := by
      have h1 : |p 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0)]
      have h2 : |p 0| * |q 0| ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0), abs_nonneg (q 0)]
      have h3 : |q 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (q 0)]
      calc |(p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2|
          ≤ |(p 0) ^ 2 + p 0 * q 0| + |(q 0) ^ 2| := abs_add_le _ _
        _ ≤ (|(p 0) ^ 2| + |p 0 * q 0|) + |(q 0) ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |p 0| ^ 2 + |p 0| * |q 0| + |q 0| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
        _ ≤ |Rx| ^ 2 + |Rx| ^ 2 + |Rx| ^ 2 := by linarith
        _ = 3 * Rx ^ 2 := by rw [sq_abs]; ring
    have hsumx : |p 0 + q 0| ≤ 2 * |Rx| :=
      (abs_add_le _ _).trans (by linarith)
    calc |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
            params.mu * q 1 * (p 0 + q 0)|
        ≤ |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2)| +
            |params.mu * q 1 * (p 0 + q 0)| := abs_sub _ _
      _ ≤ (|params.alpha| + |params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2)|) +
            |params.mu| * |q 1| * |p 0 + q 0| := by
          gcongr
          · exact abs_sub _ _
          · rw [abs_mul, abs_mul]
      _ ≤ (|params.alpha| + |params.beta| * (3 * Rx ^ 2)) +
            |params.mu| * |Ry| * (2 * |Rx|) := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
      _ = |params.alpha| + 3 * |params.beta| * Rx ^ 2 + 2 * |params.mu| * |Rx| * |Ry| := by ring
  have hcB : |params.mu * (1 - (p 0) ^ 2)| ≤ |params.mu| * (1 + Rx ^ 2) := by
    have h1mx : |1 - (p 0) ^ 2| ≤ 1 + Rx ^ 2 := by
      have hsq : |p 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0)]
      calc |1 - (p 0) ^ 2|
          ≤ |(1 : ℝ)| + |(p 0) ^ 2| := abs_sub _ _
        _ = 1 + |p 0| ^ 2 := by rw [abs_one, abs_pow]
        _ ≤ 1 + |Rx| ^ 2 := by linarith
        _ = 1 + Rx ^ 2 := by rw [sq_abs]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1mx (abs_nonneg _)
  have hd1 : |(duffingVdPField params t p - duffingVdPField params t q) 1| ≤
      (|params.alpha| + 3 * |params.beta| * Rx ^ 2 +
        2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ := by
    rw [hid]
    calc |(params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
              params.mu * q 1 * (p 0 + q 0)) * (p 0 - q 0) +
            params.mu * (1 - (p 0) ^ 2) * (p 1 - q 1)|
        ≤ |(params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
              params.mu * q 1 * (p 0 + q 0)) * (p 0 - q 0)| +
            |params.mu * (1 - (p 0) ^ 2) * (p 1 - q 1)| := abs_add_le _ _
      _ = |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
              params.mu * q 1 * (p 0 + q 0)| * |p 0 - q 0| +
            |params.mu * (1 - (p 0) ^ 2)| * |p 1 - q 1| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|params.alpha| + 3 * |params.beta| * Rx ^ 2 + 2 * |params.mu| * |Rx| * |Ry|) *
              ‖p - q‖ +
            (|params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ := by
          gcongr
      _ = (|params.alpha| + 3 * |params.beta| * Rx ^ 2 +
            2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ := by ring
  calc ‖duffingVdPField params t p - duffingVdPField params t q‖
      ≤ |(duffingVdPField params t p - duffingVdPField params t q) 0| +
          |(duffingVdPField params t p - duffingVdPField params t q) 1| :=
        norm_fin2_le_abs_add_abs _
    _ ≤ ‖p - q‖ + (|params.alpha| + 3 * |params.beta| * Rx ^ 2 +
          2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ :=
        add_le_add hd0 hd1
    _ = duffingVdPRectLipConst params Rx Ry * ‖p - q‖ := by
        rw [duffingVdPRectLipConst_def]; ring

/-- Explicit `LipschitzOnWith` bound for `duffingVdPField` on any rectangular box
`[-R_x, R_x] × [-R_y, R_y]`. -/
theorem lipschitzOnWith_duffingVdPField_rectBox (params : DuffingVdPParams) (Rx Ry t : ℝ) :
    LipschitzOnWith (duffingVdPRectLipConst params Rx Ry).toNNReal
      (duffingVdPField params t) (duffingVdPRectBox Rx Ry) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  rw [Real.coe_toNNReal _ (duffingVdPRectLipConst_nonneg params Rx Ry), dist_eq_norm, dist_eq_norm]
  exact norm_duffingVdPField_sub_le_rect params t hp hq

/-- Explicit `LipschitzOnWith` bound for `duffingVdPField` on the benchmark domain
`duffingVdPBox` $= [-2, 2] \times [-1.5, 1.5]$. -/
theorem lipschitzOnWith_duffingVdPField_box (params : DuffingVdPParams) (t : ℝ) :
    LipschitzOnWith (duffingVdPBoxLipConst params).toNNReal
      (duffingVdPField params t) duffingVdPBox := by
  rw [duffingVdPBox_eq_duffingVdPRectBox, duffingVdPBoxLipConst_eq_rect]
  exact lipschitzOnWith_duffingVdPField_rectBox params 2 1.5 t

/-- Componentwise $1$-Lipschitz box projection onto `duffingVdPBox`
(`[-2, 2] × [-1.5, 1.5]`). -/
def duffingVdPBoxClamp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-2 : ℝ) (min 2 (p 0)), max (-1.5 : ℝ) (min 1.5 (p 1))]

lemma duffingVdPBoxClamp_def (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p =
      WithLp.toLp 2 ![max (-2 : ℝ) (min 2 (p 0)), max (-1.5 : ℝ) (min 1.5 (p 1))] := rfl

@[simp, grind =]
lemma duffingVdPBoxClamp_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p 0 = max (-2 : ℝ) (min 2 (p 0)) := rfl

@[simp, grind =]
lemma duffingVdPBoxClamp_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p 1 = max (-1.5 : ℝ) (min 1.5 (p 1)) := rfl

/-- `duffingVdPBoxClamp p` always belongs to `duffingVdPBox`. -/
theorem duffingVdPBoxClamp_mem (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxClamp p ∈ duffingVdPBox := by
  rw [mem_duffingVdPBox_iff, duffingVdPBoxClamp_apply_zero, duffingVdPBoxClamp_apply_one]
  exact ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- `duffingVdPBoxClamp` acts as the identity on `duffingVdPBox`. -/
theorem duffingVdPBoxClamp_eq_self {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPBox) :
    duffingVdPBoxClamp p = p := by
  rw [mem_duffingVdPBox_iff] at hp
  ext i
  fin_cases i
  · simp [min_eq_right hp.1.2, max_eq_right hp.1.1]
  · simp [min_eq_right hp.2.2, max_eq_right hp.2.1]

private lemma abs_clamp_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
    · rw [min_eq_right hxb, min_eq_right hyb]
    · rw [min_eq_right hxb, min_eq_left hby, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_left hbx, min_eq_right hyb, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rcases le_total a (min b x) with hax | hxa <;>
      rcases le_total a (min b y) with hay | hya
    · rw [max_eq_right hax, max_eq_right hay]
    · rw [max_eq_right hax, max_eq_left hya, abs_le]
      constructor <;> linarith [le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
    · rw [max_eq_left hxa, max_eq_right hay, abs_le]
      constructor <;> linarith [le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
    · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]
      exact abs_nonneg _
  exact hmax.trans hmin

/-- `duffingVdPBoxClamp` is globally $1$-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_duffingVdPBoxClamp : LipschitzWith 1 duffingVdPBoxClamp := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖duffingVdPBoxClamp p - duffingVdPBoxClamp q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, duffingVdPBoxClamp_apply_zero,
      duffingVdPBoxClamp_apply_one]
    have h0 : |max (-2 : ℝ) (min 2 (p 0)) - max (-2 : ℝ) (min 2 (q 0))| ^ 2 ≤
        |p 0 - q 0| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le (-2) 2 (p 0) (q 0)) 2
    have h1 : |max (-1.5 : ℝ) (min 1.5 (p 1)) - max (-1.5 : ℝ) (min 1.5 (q 1))| ^ 2 ≤
        |p 1 - q 1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le (-1.5) 1.5 (p 1) (q 1)) 2
    exact add_le_add h0 h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Global continuity of `duffingVdPBoxClamp`. -/
theorem continuous_duffingVdPBoxClamp : Continuous duffingVdPBoxClamp :=
  lipschitzWith_duffingVdPBoxClamp.continuous

/-- Globally Lipschitz extension of `duffingVdPField` obtained by clamping spatial inputs to
`duffingVdPBox`. -/
noncomputable def duffingVdPBoxField (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  duffingVdPField params t (duffingVdPBoxClamp p)

lemma duffingVdPBoxField_def (params : DuffingVdPParams) (t : ℝ) :
    duffingVdPBoxField params t = fun p ↦ duffingVdPField params t (duffingVdPBoxClamp p) := rfl

@[simp, grind =]
lemma duffingVdPBoxField_apply (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPBoxField params t p = duffingVdPField params t (duffingVdPBoxClamp p) := rfl

/-- On `duffingVdPBox`, `duffingVdPBoxField` agrees identically with the unclamped field
`duffingVdPField`. -/
theorem duffingVdPBoxField_eq_of_mem (params : DuffingVdPParams) (t : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPBox) :
    duffingVdPBoxField params t p = duffingVdPField params t p := by
  rw [duffingVdPBoxField_apply, duffingVdPBoxClamp_eq_self hp]

/-- Joint continuity of `(t, p) ↦ duffingVdPBoxField params t p` on `ℝ × ℝ²`. -/
theorem continuous_duffingVdPBoxField (params : DuffingVdPParams) :
    Continuous (Function.uncurry (duffingVdPBoxField params)) :=
  (contDiff_duffingVdPField params).continuous.comp
    (continuous_fst.prodMk (continuous_duffingVdPBoxClamp.comp continuous_snd))

/-- Global spatial `LipschitzWith` bound for `duffingVdPBoxField` with constant
`duffingVdPBoxLipConst params`. -/
theorem lipschitzWith_duffingVdPBoxField (params : DuffingVdPParams) (t : ℝ) :
    LipschitzWith (duffingVdPBoxLipConst params).toNNReal (duffingVdPBoxField params t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have h1 := lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_duffingVdPField_box params t)
    _ (duffingVdPBoxClamp_mem p) _ (duffingVdPBoxClamp_mem q)
  have h2 := lipschitzWith_duffingVdPBoxClamp.dist_le_mul p q
  rw [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))

/-- Norm inequality form of the global spatial Lipschitz bound for `duffingVdPBoxField`. -/
theorem norm_duffingVdPBoxField_sub_le (params : DuffingVdPParams) (t : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖duffingVdPBoxField params t p - duffingVdPBoxField params t q‖ ≤
      duffingVdPBoxLipConst params * ‖p - q‖ := by
  have h := (lipschitzWith_duffingVdPBoxField params t).dist_le_mul p q
  rwa [Real.coe_toNNReal _ (duffingVdPBoxLipConst_nonneg params), dist_eq_norm, dist_eq_norm] at h

/-- Global-in-time ODE flow `Φ_s^t(p₀)` generated by the box-clamped Duffing–van der Pol vector
field `duffingVdPBoxField`. -/
noncomputable def duffingVdPFlow (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  flowMapGlobal (duffingVdPBoxField params) s p₀ t

lemma duffingVdPFlow_def (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s p₀ = flowMapGlobal (duffingVdPBoxField params) s p₀ := rfl

@[simp, grind =]
lemma duffingVdPFlow_apply (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    duffingVdPFlow params s p₀ t = flowMapGlobal (duffingVdPBoxField params) s p₀ t := rfl

/-- Initial condition `duffingVdPFlow params s p₀ s = p₀`. -/
theorem duffingVdPFlow_init (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s p₀ s = p₀ := by
  rw [duffingVdPFlow_apply, flowMapGlobal_init]

/-- Agreement of `duffingVdPFlow` with `flowMap (duffingVdPBoxField params) a b` when
`s, t ∈ [a, b]`. -/
theorem duffingVdPFlow_eq_flowMap (params : DuffingVdPParams) {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s p₀ t = flowMap (duffingVdPBoxField params) a b s p₀ t := by
  rw [duffingVdPFlow_apply]
  exact flowMapGlobal_eq_flowMap hs ht (continuous_duffingVdPBoxField params).continuousOn
    (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) p₀

/-- Global ODE derivative satisfied by `duffingVdPFlow` with respect to the boxed field
`duffingVdPBoxField`. -/
theorem hasDerivAt_duffingVdPFlow_boxed (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPBoxField params t (duffingVdPFlow params s p₀ t)) t := by
  exact hasDerivAt_flowMapGlobal (continuous_duffingVdPBoxField params)
    (fun τ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) s p₀ t

/-- Global continuity of `t ↦ duffingVdPFlow params s p₀ t`. -/
theorem continuous_duffingVdPFlow (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (duffingVdPFlow params s p₀) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_duffingVdPFlow_boxed params s p₀ t).continuousAt

/-- Flow cocycle composition law for `duffingVdPFlow`. -/
theorem duffingVdPFlow_comp (params : DuffingVdPParams) (t₀ s t : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s (duffingVdPFlow params t₀ p₀ s) t =
      duffingVdPFlow params t₀ p₀ t := by
  simpa only [duffingVdPFlow_apply] using
    flowMapGlobal_comp (continuous_duffingVdPBoxField params)
      (fun τ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) t₀ s t p₀

/-- Inverse flow law for `duffingVdPFlow`. -/
theorem duffingVdPFlow_inv (params : DuffingVdPParams) (t₀ s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s (duffingVdPFlow params t₀ p₀ s) t₀ = p₀ := by
  rw [duffingVdPFlow_comp, duffingVdPFlow_init]

/-- **Exact unclamped ODE correspondence on box-contained orbits**: if `duffingVdPFlow params s p₀`
remains inside `duffingVdPBox` on `uIcc s t`, then it solves the exact unclamped Duffing–van
der Pol ODE at `t`. -/
theorem hasDerivAt_duffingVdPFlow_of_mem_box {params : DuffingVdPParams} {s t : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ τ ∈ uIcc s t, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t := by
  rw [← duffingVdPBoxField_eq_of_mem params t (hbox t right_mem_uIcc)]
  exact hasDerivAt_duffingVdPFlow_boxed params s p₀ t

/-- **Unclamped ODE correspondence on `[a, b]`**: if `duffingVdPFlow params s p₀` stays in
`duffingVdPBox` on `[a, b]`, it solves the exact unclamped ODE at every `t ∈ [a, b]`. -/
theorem hasDerivAt_duffingVdPFlow_of_mem_Icc {params : DuffingVdPParams} {a b s : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hbox : ∀ τ ∈ Icc a b, duffingVdPFlow params s p₀ τ ∈ duffingVdPBox)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t := by
  rw [← duffingVdPBoxField_eq_of_mem params t (hbox t ht)]
  exact hasDerivAt_duffingVdPFlow_boxed params s p₀ t

/-- **Uniqueness of box-contained unclamped solutions on `[a, b]`**: any continuous solution `γ`
to the unclamped Duffing–van der Pol ODE on `[a, b]` with `γ s = p₀` (`s ∈ [a, b]`) that remains
inside `duffingVdPBox` agrees identically with `duffingVdPFlow params s p₀` on `[a, b]`.
-/
theorem eq_duffingVdPFlow_of_mem_box {params : DuffingVdPParams} {a b s : ℝ}
    (hs : s ∈ Icc a b) {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_init : γ s = p₀)
    (hγ_box : ∀ τ ∈ Icc a b, γ τ ∈ duffingVdPBox)
    (hγ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ) :
    EqOn γ (duffingVdPFlow params s p₀) (Icc a b) := by
  intro t ht
  have heq := eq_flowMap_of_hasDerivAt hs (continuous_duffingVdPBoxField params).continuousOn
    (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) hγ_cont hγ_init
    (fun τ hτ ↦ by
      rw [duffingVdPBoxField_eq_of_mem params τ (hγ_box τ (Ioo_subset_Icc_self hτ))]
      exact hγ_deriv τ hτ) ht
  exact heq.trans (duffingVdPFlow_eq_flowMap params hs ht p₀).symm

/-- **Global uniqueness of box-contained unclamped solutions**: any solution `γ` defined on `ℝ`
with `γ s = p₀` remaining inside `duffingVdPBox` for all `t : ℝ` coincides globally with
`duffingVdPFlow params s p₀`. -/
theorem eq_duffingVdPFlow_global_of_mem_box {params : DuffingVdPParams} {s : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_init : γ s = p₀)
    (hγ_box : ∀ τ : ℝ, γ τ ∈ duffingVdPBox)
    (hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ) (t : ℝ) :
    γ t = duffingVdPFlow params s p₀ t := by
  rw [duffingVdPFlow_apply]
  exact eq_flowMapGlobal_of_hasDerivAt (continuous_duffingVdPBoxField params)
    (fun τ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) hγ_init
    (fun τ ↦ by
      rw [duffingVdPBoxField_eq_of_mem params τ (hγ_box τ)]
      exact hγ_deriv τ) t

end BoxAndFlow

/-! ### 3. Equilibria, Forced Non-Equilibrium, Benchmark Grid, and WCVE Pipeline -/

section DynamicsAndWCVE

/-- **Unforced equilibria classification**: when `params.alpha = 1`, `params.beta = 1`, and
`params.amp = 0`, `duffingVdPField params t p = 0` holds if and only if `p 1 = 0` and
`p 0 ∈ {0, 1, -1}`. -/
theorem duffingVdPField_eq_zero_iff_unforced {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p = 0 ↔ p 1 = 0 ∧ (p 0 = 0 ∨ p 0 = 1 ∨ p 0 = -1) := by
  constructor
  · intro hp
    have h0 : duffingVdPField params t p 0 = 0 := by rw [hp]; rfl
    have h1 : duffingVdPField params t p 1 = 0 := by rw [hp]; rfl
    rw [duffingVdPField_apply_zero] at h0
    rw [duffingVdPField_apply_one, halpha, hbeta, hamp, h0] at h1
    have hfac : p 0 * (1 - p 0) * (1 + p 0) = 0 := by linarith
    refine ⟨h0, ?_⟩
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with hx | h1x
      · exact Or.inl hx
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro ⟨hy, hx⟩
    ext i
    fin_cases i
    · change duffingVdPField params t p 0 = 0
      simp [hy]
    · change duffingVdPField params t p 1 = 0
      rw [duffingVdPField_apply_one, halpha, hbeta, hamp, hy]
      rcases hx with hx | hx | hx <;> rw [hx] <;> norm_num

private lemma eqPoints_mem_box :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ duffingVdPBox ∧
      WithLp.toLp 2 ![(1 : ℝ), 0] ∈ duffingVdPBox ∧
      WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ duffingVdPBox := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_duffingVdPBox_iff] <;> constructor <;> norm_num

/-- Every equilibrium point `p₀ ∈ duffingVdPBox` satisfying `∀ τ, duffingVdPField params τ p₀ = 0`
is a fixed point of `duffingVdPFlow`. -/
theorem duffingVdPFlow_eq_self_of_equilibrium {params : DuffingVdPParams}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hbox : p₀ ∈ duffingVdPBox)
    (hzero : ∀ τ : ℝ, duffingVdPField params τ p₀ = 0) (s t : ℝ) :
    duffingVdPFlow params s p₀ t = p₀ := by
  refine (eq_duffingVdPFlow_global_of_mem_box (γ := fun _ ↦ p₀) rfl (fun _ ↦ hbox)
    (fun τ ↦ ?_) t).symm
  rw [hzero τ]
  exact hasDerivAt_const τ p₀

/-- In the unforced regime (`α = β = 1, amp = 0`), the origin `(0, 0)` is fixed for all time by
`duffingVdPFlow`. -/
theorem duffingVdPFlow_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0) (s t : ℝ) :
    duffingVdPFlow params s 0 t = 0 :=
  duffingVdPFlow_eq_self_of_equilibrium eqPoints_mem_box.1
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ 0).mpr
      ⟨rfl, Or.inl rfl⟩) s t

/-- In the unforced regime (`α = β = 1, amp = 0`), the equilibrium `(1, 0)` is fixed for all time
by `duffingVdPFlow`. -/
theorem duffingVdPFlow_one_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0) (s t : ℝ) :
    duffingVdPFlow params s (WithLp.toLp 2 ![1, 0]) t = WithLp.toLp 2 ![1, 0] :=
  duffingVdPFlow_eq_self_of_equilibrium eqPoints_mem_box.2.1
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ _).mpr
      ⟨rfl, Or.inr (Or.inl rfl)⟩) s t

/-- In the unforced regime (`α = β = 1, amp = 0`), the equilibrium `(-1, 0)` is fixed for all
time by `duffingVdPFlow`. -/
theorem duffingVdPFlow_neg_one_zero_eq {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0) (s t : ℝ) :
    duffingVdPFlow params s (WithLp.toLp 2 ![-1, 0]) t = WithLp.toLp 2 ![-1, 0] :=
  duffingVdPFlow_eq_self_of_equilibrium eqPoints_mem_box.2.2
    (fun τ ↦ (duffingVdPField_eq_zero_iff_unforced halpha hbeta hamp τ _).mpr
      ⟨rfl, Or.inr (Or.inr rfl)⟩) s t

/-- **Forced non-equilibrium theorem**: whenever `params.amp ≠ 0` and `params.omega ≠ 0`, there is
no point `p` with `∀ t, duffingVdPField params t p = 0`, no constant flow orbit of
`duffingVdPFlow`, and no constant global solution to the unclamped Duffing–van der Pol ODE. -/
theorem not_exists_equilibrium_forced {params : DuffingVdPParams}
    (hamp : params.amp ≠ 0) (homega : params.omega ≠ 0) :
    (¬ ∃ p : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, duffingVdPField params t p = 0) ∧
    (¬ ∃ (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)),
      ∀ t : ℝ, duffingVdPFlow params s p₀ t = p₀) ∧
    (¬ ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t : ℝ, HasDerivAt γ (duffingVdPField params t (γ t)) t) ∧ ∀ t : ℝ, γ t = p₀) := by
  have hamp_of_const : ∀ q : EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, duffingVdPField params t q = 0) → False := by
    intro q hq
    have hq0 : duffingVdPField params 0 q 1 = 0 := by rw [hq 0]; rfl
    have hqpi : duffingVdPField params (Real.pi / (2 * params.omega)) q 1 = 0 := by
      rw [hq (Real.pi / (2 * params.omega))]
      rfl
    rw [duffingVdPField_apply_one, mul_zero, Real.sin_zero, mul_zero, add_zero] at hq0
    rw [duffingVdPField_apply_one,
      show params.omega * (Real.pi / (2 * params.omega)) = Real.pi / 2 by
        field_simp [homega],
      Real.sin_pi_div_two, mul_one, hq0, zero_add] at hqpi
    exact hamp hqpi
  have hno_field : ¬ ∃ p : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, duffingVdPField params t p = 0 :=
    fun ⟨p, hp⟩ ↦ hamp_of_const p hp
  refine ⟨hno_field, ?_, ?_⟩
  · rintro ⟨s, p₀, hconst⟩
    apply hno_field
    refine ⟨duffingVdPBoxClamp p₀, fun t ↦ ?_⟩
    have hderiv := (hasDerivAt_duffingVdPFlow_boxed params s p₀ t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (hconst τ).symm)
    rw [hconst t, duffingVdPBoxField_apply] at hderiv
    exact hderiv.unique (hasDerivAt_const t p₀)
  · rintro ⟨p₀, γ, hderiv, hconst⟩
    apply hno_field
    refine ⟨p₀, fun t ↦ ?_⟩
    have hd := (hderiv t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (hconst τ).symm)
    rw [hconst t] at hd
    exact hd.unique (hasDerivAt_const t p₀)

/-- Benchmark spatial sampling grid point `(-2 + i / 100, -1.5 + j / 100)` on
`[-2, 2] × [-1.5, 1.5]` with mesh size `Δx = Δy = 1 / 100`. -/
noncomputable def duffingVdPGridPoint (i : Fin 401) (j : Fin 301) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 + (i : ℝ) / 100, -1.5 + (j : ℝ) / 100]

lemma duffingVdPGridPoint_def (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j = WithLp.toLp 2 ![-2 + (i : ℝ) / 100, -1.5 + (j : ℝ) / 100] := rfl

@[simp, grind =]
lemma duffingVdPGridPoint_apply_zero (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j 0 = -2 + (i : ℝ) / 100 := rfl

@[simp, grind =]
lemma duffingVdPGridPoint_apply_one (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j 1 = -1.5 + (j : ℝ) / 100 := rfl

/-- Every benchmark grid point `duffingVdPGridPoint i j` lies inside `duffingVdPBox`. -/
theorem duffingVdPGridPoint_mem_box (i : Fin 401) (j : Fin 301) :
    duffingVdPGridPoint i j ∈ duffingVdPBox := by
  rw [mem_duffingVdPBox_iff, duffingVdPGridPoint_apply_zero, duffingVdPGridPoint_apply_one]
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hi400 : (i : ℝ) ≤ 400 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj300 : (j : ℝ) ≤ 300 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Quantitative verification of the Section 4.2 benchmark discretization specifications:
`401 * 301 = 120701` spatial grid points with corner endpoints `(-2, -1.5)` and `(2, 1.5)`,
time step `Δt = 10 / 100 = 0.1`, initial/terminal grid times `0` and `10`, and
`timeGrid 0 10 100 i ∈ [0, 10]`. -/
theorem duffingVdP_benchmark_specs :
    401 * 301 = 120701 ∧
      duffingVdPGridPoint 0 0 = WithLp.toLp 2 ![-2, -1.5] ∧
      duffingVdPGridPoint (Fin.last 400) (Fin.last 300) = WithLp.toLp 2 ![2, 1.5] ∧
      timeStep 10 100 = 0.1 ∧
      timeGrid 0 10 100 0 = 0 ∧
      timeGrid 0 10 100 (Fin.last 100) = 10 ∧
      ∀ i : Fin 101, timeGrid 0 10 100 i ∈ Icc (0 : ℝ) 10 := by
  refine ⟨by norm_num, ?_, ?_, ?_, timeGrid_zero 0 10 100, ?_, ?_⟩
  · ext r; fin_cases r <;> simp
  · ext r; fin_cases r <;> simp <;> norm_num
  · rw [timeStep_apply]; norm_num
  · simpa only [zero_add] using timeGrid_last 0 10 (by decide : (100 : ℕ) ≠ 0)
  · intro i
    simpa only [zero_add] using timeGrid_mem_Icc (t₀ := 0) (T := 10) (by norm_num)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ 100 i

/-- Discrete trajectory matrix `Matrix (Fin 2) (Fin (n + 1)) ℝ` generated by
`duffingVdPBoxField` via `trajectoryMatrixGlobal`. -/
noncomputable def duffingVdPTraj (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  trajectoryMatrixGlobal (duffingVdPBoxField params) t₀ T n x₀

lemma duffingVdPTraj_def (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPTraj params t₀ T n x₀ =
      trajectoryMatrixGlobal (duffingVdPBoxField params) t₀ T n x₀ := rfl

@[simp, grind =]
lemma duffingVdPTraj_apply (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) (i : Fin (n + 1)) :
    duffingVdPTraj params t₀ T n x₀ r i =
      duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) r := by
  rw [duffingVdPTraj_def, trajectoryMatrixGlobal_apply, ← flowMapGlobal_apply,
    duffingVdPFlow_apply]

/-- Column `i` of `duffingVdPTraj` equals `duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i)`.
-/
theorem duffingVdPTraj_col_eq (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) :
    trajectoryCol (duffingVdPTraj params t₀ T n x₀) i =
      duffingVdPFlow params t₀ x₀ (timeGrid t₀ T n i) := by
  rw [duffingVdPTraj_def, trajectoryMatrixGlobal_col_eq, ← flowMapGlobal_apply,
    duffingVdPFlow_apply]

/-- Initial column `0` of `duffingVdPTraj` equals `x₀`. -/
theorem duffingVdPTraj_col_zero (params : DuffingVdPParams) (t₀ T : ℝ) (n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    trajectoryCol (duffingVdPTraj params t₀ T n x₀) 0 = x₀ := by
  rw [duffingVdPTraj_def, trajectoryMatrixGlobal_col_zero]

/-- **Stepwise flow composition on `duffingVdPTraj`**: advancing column `i.castSucc` along
`duffingVdPFlow` from `timeGrid t₀ T n i.castSucc` to `timeGrid t₀ T n i.succ` reproduces
column `i.succ`. -/
theorem duffingVdPTraj_step_eq (params : DuffingVdPParams) (t₀ T : ℝ) {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    duffingVdPFlow params (timeGrid t₀ T n i.castSucc)
        (trajectoryCol (duffingVdPTraj params t₀ T n x₀) i.castSucc)
        (timeGrid t₀ T n i.succ) =
      trajectoryCol (duffingVdPTraj params t₀ T n x₀) i.succ := by
  rw [duffingVdPTraj_col_eq, duffingVdPTraj_col_eq]
  exact duffingVdPFlow_comp params t₀ (timeGrid t₀ T n i.castSucc) (timeGrid t₀ T n i.succ) x₀

/-- **Grönwall FTLE upper bound for the box-clamped Duffing–van der Pol flow**: on any `[a, b]`
containing `t₀` and `t`, `ftleFlow (duffingVdPBoxField params) a b t₀ t x` is bounded above by
`duffingVdPBoxLipConst params`. -/
theorem duffingVdP_ftle_le (params : DuffingVdPParams) {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (x : EuclideanSpace ℝ (Fin 2)) :
    ftleFlow (duffingVdPBoxField params) a b t₀ t x ≤ duffingVdPBoxLipConst params := by
  have h := ftleFlow_le_of_lipschitz ht₀ ht (continuous_duffingVdPBoxField params).continuousOn
    (fun τ _ y z ↦ norm_duffingVdPBoxField_sub_le params τ y z) x
  rwa [max_eq_left (duffingVdPBoxLipConst_nonneg params)] at h

/-- **End-to-end unforced Duffing–van der Pol WCVE, Lloyd, adaptive refinement, and on-the-fly
consistency theorem**: on the pair of unforced equilibrium trajectories starting at `(0, 0)` and
`(1, 0)` inside `duffingVdPBox`:
1. Placing both trajectories in one cluster yields strictly positive `clusterMAD` and `clusterSD`,
   strict hierarchy `wcveMAD < wcveSD`, and exact clusterwise constancy of `pointWCVEMAD` and
   `pointWCVESD`.
2. For every cluster count `k` (`[NeZero k]`) and assignment `assign : Fin 2 → Fin k`,
   one-step Lloyd energy descent (`lloydEnergy_step_le`), dyadic adaptive upsampling WCSS
   monotonicity (`adaptiveWCSS_le_pred` for `1 ≤ r`), *on-the-fly* prefix centroid restriction
   consistency (`prefixInitMeans_restrict_eq` for `z₁ ≤ z₂ ≤ n`), and *on-the-fly* within-stage
   energy descent (`onTheFlySchedule_stage_energy_le`) hold simultaneously on the trajectory family.
-/
theorem duffingVdP_unforced_wcve_nondegenerate_and_bounds {params : DuffingVdPParams}
    (halpha : params.alpha = 1) (hbeta : params.beta = 1) (hamp : params.amp = 0)
    (t₀ T : ℝ) (n : ℕ) :
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
    let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
      fun j ↦ duffingVdPTraj params t₀ T n (x₀ j)
    let assign₁ : Fin 2 → Fin 1 := fun _ ↦ 0
    let C : Finset (Fin 2) := clusterSet assign₁ (assign₁ 0)
    0 < clusterMAD C X ∧
      0 < clusterSD C X ∧
      wcveMAD n C X < wcveSD n C X ∧
      pointWCVEMAD n X assign₁ 0 = pointWCVEMAD n X assign₁ 1 ∧
      pointWCVESD n X assign₁ 0 = pointWCVESD n X assign₁ 1 ∧
      (∀ {k : ℕ} [NeZero k] (assign : Fin 2 → Fin k),
        lloydEnergy X (lloydStep X assign) ≤ lloydEnergy X assign) ∧
      (∀ {k r : ℕ}, 1 ≤ r → ∀ (assign : Fin 2 → Fin k),
        adaptiveWCSS r assign X ≤ adaptiveWCSS (r - 1) assign X) ∧
      (∀ {k z₁ z₂ : ℕ} (h₁ : z₁ ≤ n) (h₂ : z₂ ≤ n) (h₁₂ : z₁ ≤ z₂)
        (assign : Fin 2 → Fin k) (l : Fin k), (clusterSet assign l).Nonempty →
        prefixMatrix h₁₂ (prefixInitMeans h₂ assign X l) =
          lloydUpdateMeans (prefixFamily h₁ X) assign l) ∧
      (∀ {k : ℕ} [NeZero k] (α s iters : ℕ) (hs : (s + 1) * α ≤ n)
        (assign₀ : Fin 2 → Fin k),
        lloydEnergy (prefixFamily hs X) (onTheFlySchedule α (s + 1) iters hs X assign₀) ≤
          lloydEnergy (prefixFamily hs X)
            (onTheFlySchedule α s iters
              ((Nat.mul_le_mul_right α (Nat.le_succ s)).trans hs) X assign₀)) := by
  dsimp only
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
  let X : Fin 2 → Matrix (Fin 2) (Fin (n + 1)) ℝ :=
    fun j ↦ duffingVdPTraj params t₀ T n (x₀ j)
  let assign₁ : Fin 2 → Fin 1 := fun _ ↦ 0
  let C : Finset (Fin 2) := clusterSet assign₁ (assign₁ 0)
  have hX0 : X 0 0 0 = 0 := by
    change duffingVdPTraj params t₀ T n 0 0 0 = 0
    rw [duffingVdPTraj_apply, duffingVdPFlow_zero_eq halpha hbeta hamp]
    rfl
  have hX1 : X 1 0 0 = 1 := by
    change duffingVdPTraj params t₀ T n (WithLp.toLp 2 ![1, 0]) 0 0 = 1
    rw [duffingVdPTraj_apply, duffingVdPFlow_one_zero_eq halpha hbeta hamp]
    rfl
  have hne : X 0 ≠ X 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hX0, hX1] at h00
    norm_num at h00
  have hmem0 : 0 ∈ C := (mem_clusterSet_iff assign₁ (assign₁ 0) 0).mpr rfl
  have hmem1 : 1 ∈ C := (mem_clusterSet_iff assign₁ (assign₁ 0) 1).mpr rfl
  have hhex : ∃ j₁ ∈ C, ∃ j₂ ∈ C, X j₁ ≠ X j₂ := ⟨0, hmem0, 1, hmem1, hne⟩
  have hmad : 0 < clusterMAD C X := (clusterMAD_pos_iff C X).mpr hhex
  have hsd : 0 < clusterSD C X := (clusterSD_pos_iff C X).mpr hhex
  refine ⟨hmad, hsd, wcveMAD_lt_wcveSD n hmad,
    pointWCVEMAD_eq_of_assign_eq n X assign₁ rfl,
    pointWCVESD_eq_of_assign_eq n X assign₁ rfl,
    fun assign ↦ lloydEnergy_step_le X assign,
    fun hr assign ↦ adaptiveWCSS_le_pred hr assign X,
    fun h₁ h₂ h₁₂ assign _ hC ↦ prefixInitMeans_restrict_eq h₁ h₂ h₁₂ assign X hC,
    fun α s iters hs assign₀ ↦ onTheFlySchedule_stage_energy_le α s iters hs X assign₀⟩

/-- **Standard forced-damped Duffing–van der Pol non-degeneracy verification**: for
`duffingVdPStdParams` (`α = 1, β = 1, μ = 0.5, amp = 0.1, ω = 1`):
1. Phase-space divergence is strictly positive (`= 0.5 > 0`) at `(0, 0)`, zero along `x = 1`
   such as `(1, 0)`, and strictly negative (`= -1.5 < 0`) outside `|x| ≤ 1` such as `(2, 0)`,
   contrasting with divergence-free Hamiltonian systems;
2. No equilibrium point and no constant flow orbit exist;
3. The FTLE over `[0, 10]` is bounded above by `19.5`. -/
theorem duffingVdPStd_nondegeneracy (t : ℝ) :
    0 < Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t) 0) ∧
      Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t)
        (WithLp.toLp 2 ![1, 0])) = 0 ∧
      Matrix.trace (Matrix.deformationMatrix (duffingVdPField duffingVdPStdParams t)
        (WithLp.toLp 2 ![2, 0])) < 0 ∧
      (¬ ∃ p : EuclideanSpace ℝ (Fin 2),
        ∀ τ : ℝ, duffingVdPField duffingVdPStdParams τ p = 0) ∧
      (¬ ∃ (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)),
        ∀ τ : ℝ, duffingVdPFlow duffingVdPStdParams s p₀ τ = p₀) ∧
      ∀ p ∈ duffingVdPBox,
        ftleFlow (duffingVdPBoxField duffingVdPStdParams) 0 10 0 10 p ≤ 19.5 := by
  have hnoneq := not_exists_equilibrium_forced
    (by rw [duffingVdPStdParams_amp]; norm_num : duffingVdPStdParams.amp ≠ 0)
    (by rw [duffingVdPStdParams_omega]; norm_num : duffingVdPStdParams.omega ≠ 0)
  refine ⟨?_, ?_, ?_, hnoneq.1, hnoneq.2.1, fun p _ ↦ ?_⟩
  · exact divergence_duffingVdPField_pos_of_abs_lt_one (by norm_num) t (by simp)
  · exact divergence_duffingVdPField_eq_zero_of_abs_eq_one duffingVdPStdParams t (by simp)
  · exact divergence_duffingVdPField_neg_of_one_lt_abs (by norm_num) t (by simp)
  · simpa only [duffingVdPBoxLipConst_std_eq] using
      duffingVdP_ftle_le duffingVdPStdParams ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ p

end DynamicsAndWCVE

end Papers.arxiv_2212_12647
