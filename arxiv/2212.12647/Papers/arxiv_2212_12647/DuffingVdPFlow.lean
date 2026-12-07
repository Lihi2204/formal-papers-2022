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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.Matrix.ContinuumStrain

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2212_12647.FlowAndFTLE
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Unclamped Forward Flow for the Forced-Damped Duffing–van der Pol System (`arXiv:2212.12647`, §4.2)

Formalization of the forced-damped Duffing–van der Pol vector field, its smoothness and Jacobian /
divergence structure, explicit rectangular Lipschitz constants, coercive quartic Lyapunov energy
trapping, and the canonical unclamped forward flow `duffingVdPFlow` from Section 4.2 of Chau and
Leung, *Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical
Systems* (`arXiv:2212.12647v1`, `chaleu22_NonFormat.tex`).

## Main declarations

- `DuffingVdPParams`, `duffingVdPStdParams`, `duffingVdPField`, `duffingVdPStdField_apply`,
  `contDiff_duffingVdPField`, `hasFDerivAt_duffingVdPField`, `differentiable_duffingVdPField`,
  `deformationMatrix_duffingVdPField_eq`, `divergence_duffingVdPField_eq`,
  `divergence_duffingVdPField_pos_of_abs_lt_one`,
  `divergence_duffingVdPField_eq_zero_of_abs_eq_one`,
  `divergence_duffingVdPField_neg_of_one_lt_abs`.
- `duffingVdPRectBox`, `duffingVdPBox`, `duffingVdPRectLipConst`, `duffingVdPBoxLipConst`,
  `lipschitzOnWith_duffingVdPField_rectBox`, `lipschitzOnWith_duffingVdPField_box`,
  `duffingVdPEnergy`, `duffingVdPBoxEnergyBound`, `duffingVdPTrapEnergy`, `duffingVdPTrapRadius`,
  `duffingVdPBoxTrapRadius`, `duffingVdP_solution_unique_Icc`, `duffingVdPFlow`,
  `duffingVdPFlow_init`, `duffingVdPFlow_mem_trap`, `hasDerivWithinAt_duffingVdPFlow`,
  `eq_duffingVdPFlow_of_hasDerivAt`, `duffingVdPFlow_comp`, `contDiffAt_duffingVdPFlow`,
  `differentiable_duffingVdPFlow`, `norm_fderiv_duffingVdPFlow_le`,
  `isUnit_deformationMatrix_duffingVdPFlow`.

## Formalization Notes

- **Forward completeness of the unbounded Duffing–van der Pol ODE**: because `[-2, 2] × [-1.5, 1.5]`
  is the initial sampling domain rather than a forward-invariant set (Section 4, line 339 notes the
  field is unbounded), `duffingVdPFlow` is constructed directly as the unique forward solution of
  the unclamped vector field `duffingVdPField` (for `0 < beta` and `0 ≤ mu`) via the quartic
  Lyapunov energy `V(x, y) = (1 / 2) * y^2 + (beta / 4) * (x^2 - alpha / beta)^2`, which traps all
  forward orbits on `[s, T]` inside `closedBall 0 (duffingVdPTrapRadius params E₀ s T)`.
-/

public section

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
@[expose] def duffingVdPStdParams : DuffingVdPParams := ⟨1, 1, 0.5, 0.1, 1⟩

lemma duffingVdPStdParams_def : duffingVdPStdParams = ⟨1, 1, 0.5, 0.1, 1⟩ := rfl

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
@[expose] noncomputable def duffingVdPField (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1,
    params.alpha * p 0 - params.beta * (p 0) ^ 3 +
      params.mu * p 1 * (1 - (p 0) ^ 2) + params.amp * Real.sin (params.omega * t)]

/-- Unfolded definition of `duffingVdPField`. -/
lemma duffingVdPField_def (params : DuffingVdPParams) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPField params t p =
      WithLp.toLp 2 ![p 1,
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

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i p = p i := rfl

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
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := coordCLM 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := coordCLM 1
  have hfun : Function.uncurry (duffingVdPField params) = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      L₁ q.2 • e₀ +
        (params.alpha * L₀ q.2 - params.beta * (L₀ q.2) ^ 3 +
          params.mu * L₁ q.2 * (1 - (L₀ q.2) ^ 2) + params.amp * Real.sin (params.omega * q.1)) •
          e₁ := by
    funext ⟨t, p⟩
    simpa only [Function.uncurry_apply_pair, L₀, L₁, coordCLM_apply] using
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
  rw [deformationMatrix_duffingVdPField_eq params, Matrix.trace, Fin.sum_univ_two]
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

/-! ### 2. Computational Box, Explicit Lipschitz Bounds, Lyapunov Trapping, and Unclamped Flow -/

section BoxAndFlow

/-- Symmetric coordinate rectangle `[-R_x, R_x] × [-R_y, R_y]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def duffingVdPRectBox (Rx Ry : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry}

lemma duffingVdPRectBox_def (Rx Ry : ℝ) :
    duffingVdPRectBox Rx Ry = {p | p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry} := rfl

@[simp, grind =]
lemma mem_duffingVdPRectBox_iff {Rx Ry : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ duffingVdPRectBox Rx Ry ↔ p 0 ∈ Icc (-Rx) Rx ∧ p 1 ∈ Icc (-Ry) Ry := Iff.rfl

/-- Benchmark initial computational box `[-2, 2] × [-1.5, 1.5]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def duffingVdPBox : Set (EuclideanSpace ℝ (Fin 2)) :=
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
@[expose] noncomputable def duffingVdPRectLipConst (params : DuffingVdPParams) (Rx Ry : ℝ) : ℝ :=
  1 + |params.alpha| + 3 * |params.beta| * Rx ^ 2 +
    2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)

lemma duffingVdPRectLipConst_def (params : DuffingVdPParams) (Rx Ry : ℝ) :
    duffingVdPRectLipConst params Rx Ry =
      1 + |params.alpha| + 3 * |params.beta| * Rx ^ 2 +
        2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2) := rfl

/-- Nonnegativity of `duffingVdPRectLipConst`. -/
theorem duffingVdPRectLipConst_nonneg (params : DuffingVdPParams) (Rx Ry : ℝ) :
    0 ≤ duffingVdPRectLipConst params Rx Ry := by
  rw [duffingVdPRectLipConst_def params]
  positivity

/-- Explicit spatial Lipschitz constant `1 + |α| + 12 |β| + 11 |μ|` on the benchmark domain
`duffingVdPBox`. -/
@[expose] noncomputable def duffingVdPBoxLipConst (params : DuffingVdPParams) : ℝ :=
  1 + |params.alpha| + 12 * |params.beta| + 11 * |params.mu|

lemma duffingVdPBoxLipConst_def (params : DuffingVdPParams) :
    duffingVdPBoxLipConst params =
      1 + |params.alpha| + 12 * |params.beta| + 11 * |params.mu| := rfl

/-- Exact equality `duffingVdPBoxLipConst params = duffingVdPRectLipConst params 2 1.5`. -/
theorem duffingVdPBoxLipConst_eq_rect (params : DuffingVdPParams) :
    duffingVdPBoxLipConst params = duffingVdPRectLipConst params 2 1.5 := by
  rw [duffingVdPBoxLipConst_def params, duffingVdPRectLipConst_def params]
  norm_num
  ring

/-- Nonnegativity of `duffingVdPBoxLipConst`. -/
theorem duffingVdPBoxLipConst_nonneg (params : DuffingVdPParams) :
    0 ≤ duffingVdPBoxLipConst params := by
  rw [duffingVdPBoxLipConst_def params]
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
  have hpoly : |(p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2| ≤ 3 * Rx ^ 2 := by
    have h1 : |p 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0)]
    have h2 : |p 0| * |q 0| ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0), abs_nonneg (q 0)]
    have h3 : |q 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (q 0)]
    have h4 : |(p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2| ≤ |p 0| ^ 2 + |p 0| * |q 0| + |q 0| ^ 2 := by
      calc |(p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2|
          ≤ |(p 0) ^ 2 + p 0 * q 0| + |(q 0) ^ 2| := abs_add_le _ _
        _ ≤ (|(p 0) ^ 2| + |p 0 * q 0|) + |(q 0) ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |p 0| ^ 2 + |p 0| * |q 0| + |q 0| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
    linarith [sq_abs Rx]
  have hsumx : |p 0 + q 0| ≤ 2 * |Rx| := (abs_add_le _ _).trans (by linarith)
  have hcA : |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
      params.mu * q 1 * (p 0 + q 0)| ≤
      |params.alpha| + 3 * |params.beta| * Rx ^ 2 + 2 * |params.mu| * |Rx| * |Ry| := by
    have h1 : |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2)| ≤
        |params.alpha| + |params.beta| * (3 * Rx ^ 2) := by
      have hmul : |params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2)| ≤
          |params.beta| * (3 * Rx ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
      linarith [abs_sub params.alpha (params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2))]
    have h2 : |params.mu * q 1 * (p 0 + q 0)| ≤ |params.mu| * |Ry| * (2 * |Rx|) := by
      rw [abs_mul, abs_mul]; gcongr
    linarith [abs_sub (params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2))
      (params.mu * q 1 * (p 0 + q 0))]
  have hcB : |params.mu * (1 - (p 0) ^ 2)| ≤ |params.mu| * (1 + Rx ^ 2) := by
    have h1mx : |1 - (p 0) ^ 2| ≤ 1 + Rx ^ 2 := by
      have hsq : |p 0| ^ 2 ≤ |Rx| ^ 2 := by nlinarith [abs_nonneg (p 0)]
      calc |1 - (p 0) ^ 2| ≤ |(1 : ℝ)| + |(p 0) ^ 2| := abs_sub _ _
        _ = 1 + |p 0| ^ 2 := by rw [abs_one, abs_pow]
        _ ≤ 1 + Rx ^ 2 := by linarith [sq_abs Rx]
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1mx (abs_nonneg _)
  have hd1 : |(duffingVdPField params t p - duffingVdPField params t q) 1| ≤
      (|params.alpha| + 3 * |params.beta| * Rx ^ 2 +
        2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ := by
    rw [hid]
    have htri := abs_add_le
      ((params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
        params.mu * q 1 * (p 0 + q 0)) * (p 0 - q 0))
      (params.mu * (1 - (p 0) ^ 2) * (p 1 - q 1))
    rw [abs_mul, abs_mul] at htri
    have hmul : |params.alpha - params.beta * ((p 0) ^ 2 + p 0 * q 0 + (q 0) ^ 2) -
          params.mu * q 1 * (p 0 + q 0)| * |p 0 - q 0| +
          |params.mu * (1 - (p 0) ^ 2)| * |p 1 - q 1| ≤
        (|params.alpha| + 3 * |params.beta| * Rx ^ 2 + 2 * |params.mu| * |Rx| * |Ry|) * ‖p - q‖ +
          (|params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ := by gcongr
    linarith
  calc ‖duffingVdPField params t p - duffingVdPField params t q‖
      ≤ |(duffingVdPField params t p - duffingVdPField params t q) 0| +
          |(duffingVdPField params t p - duffingVdPField params t q) 1| :=
        norm_fin2_le_abs_add_abs _
    _ ≤ ‖p - q‖ + (|params.alpha| + 3 * |params.beta| * Rx ^ 2 +
          2 * |params.mu| * |Rx| * |Ry| + |params.mu| * (1 + Rx ^ 2)) * ‖p - q‖ :=
        add_le_add hd0 hd1
    _ = duffingVdPRectLipConst params Rx Ry * ‖p - q‖ := by rw [duffingVdPRectLipConst_def]; ring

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

private lemma abs_le_one_add_of_sq_le {x M : ℝ} (hx : x ^ 2 ≤ M) :
    |x| ≤ 1 + M := by
  rcases le_or_gt |x| 1 with h1 | h1
  · linarith [(sq_nonneg x).trans hx]
  · have hsq : |x| ≤ x ^ 2 := by
      have h1' : |x| ≤ |x| * |x| := by nlinarith
      simpa [sq_abs, sq] using h1'
    linarith

/-- Coercive quartic Lyapunov energy
`V(x, y) = (1 / 2) * y^2 + (β / 4) * (x^2 - α / β)^2` for the Duffing–van der Pol system. -/
@[expose] noncomputable def duffingVdPEnergy (params : DuffingVdPParams)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (p 1) ^ 2 +
    (params.beta / 4 : ℝ) * ((p 0) ^ 2 - params.alpha / params.beta) ^ 2

private lemma duffingVdPEnergy_def (params : DuffingVdPParams) (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPEnergy params p =
      (1 / 2 : ℝ) * (p 1) ^ 2 +
        (params.beta / 4 : ℝ) * ((p 0) ^ 2 - params.alpha / params.beta) ^ 2 := rfl

/-- Nonnegativity of `duffingVdPEnergy` when `0 < params.beta`. -/
theorem duffingVdPEnergy_nonneg {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ duffingVdPEnergy params p := by
  rw [duffingVdPEnergy_def]
  have hb : 0 ≤ params.beta := hbeta.le
  positivity

/-- Continuity of `duffingVdPEnergy params` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_duffingVdPEnergy (params : DuffingVdPParams) :
    Continuous (duffingVdPEnergy params) := by
  have hfun : duffingVdPEnergy params = fun p ↦
      (1 / 2 : ℝ) * (coordCLM 1 p) ^ 2 +
        (params.beta / 4 : ℝ) * ((coordCLM 0 p) ^ 2 - params.alpha / params.beta) ^ 2 := by
    funext p
    simp only [duffingVdPEnergy_def, coordCLM_apply]
  rw [hfun]
  fun_prop

/-- Explicit upper bound on `duffingVdPEnergy params p` for `p ∈ duffingVdPBox`. -/
@[expose] noncomputable def duffingVdPBoxEnergyBound (params : DuffingVdPParams) : ℝ :=
  (1 / 2 : ℝ) * 2.25 + (params.beta / 4 : ℝ) * (4 + |params.alpha| / params.beta) ^ 2

/-- Nonnegativity of `duffingVdPBoxEnergyBound params` when `0 < params.beta`. -/
lemma duffingVdPBoxEnergyBound_nonneg {params : DuffingVdPParams} (hbeta : 0 < params.beta) :
    0 ≤ duffingVdPBoxEnergyBound params := by
  have hb : 0 ≤ params.beta := hbeta.le
  unfold duffingVdPBoxEnergyBound
  positivity

/-- Every point `p ∈ duffingVdPBox` (`[-2, 2] × [-1.5, 1.5]`) has energy at most
`duffingVdPBoxEnergyBound params`. -/
theorem duffingVdPEnergy_le_of_mem_box {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ duffingVdPBox) :
    duffingVdPEnergy params p ≤ duffingVdPBoxEnergyBound params := by
  rw [mem_duffingVdPBox_iff] at hp
  have hxsq : (p 0) ^ 2 ≤ 4 := by nlinarith [hp.1.1, hp.1.2]
  have hysq : (p 1) ^ 2 ≤ 2.25 := by nlinarith [hp.2.1, hp.2.2]
  have hdiff : |(p 0) ^ 2 - params.alpha / params.beta| ≤ 4 + |params.alpha| / params.beta := by
    calc |(p 0) ^ 2 - params.alpha / params.beta|
        ≤ |(p 0) ^ 2| + |params.alpha / params.beta| := abs_sub _ _
      _ = (p 0) ^ 2 + |params.alpha| / params.beta := by
          rw [abs_pow, sq_abs, abs_div, abs_of_pos hbeta]
      _ ≤ 4 + |params.alpha| / params.beta := by linarith
  have hdiff_sq : ((p 0) ^ 2 - params.alpha / params.beta) ^ 2 ≤
      (4 + |params.alpha| / params.beta) ^ 2 := by
    nlinarith [abs_le.mp hdiff]
  rw [duffingVdPEnergy_def, duffingVdPBoxEnergyBound]
  have hb4 : 0 ≤ params.beta / 4 := by positivity
  linarith [mul_le_mul_of_nonneg_left hdiff_sq hb4]

/-- Explicit Grönwall energy ceiling on `[s, T]` for initial energy `≤ E₀`. -/
@[expose] noncomputable def duffingVdPTrapEnergy (params : DuffingVdPParams) (E₀ s T : ℝ) : ℝ :=
  Real.exp ((2 * params.mu + 1) * max (T - s) 0) *
    (max E₀ 0 + params.amp ^ 2 / (2 * (2 * params.mu + 1)) + 1)

/-- Explicit spatial trapping radius confining all energy-bounded forward trajectories on `[s, T]`.
-/
@[expose] noncomputable def duffingVdPTrapRadius (params : DuffingVdPParams) (E₀ s T : ℝ) : ℝ :=
  3 + |params.alpha| / params.beta + 4 * duffingVdPTrapEnergy params E₀ s T / params.beta +
    2 * duffingVdPTrapEnergy params E₀ s T

/-- Benchmark trapping radius for trajectories starting in `duffingVdPBox` on `[s, T]`. -/
@[expose] noncomputable def duffingVdPBoxTrapRadius (params : DuffingVdPParams) (s T : ℝ) : ℝ :=
  duffingVdPTrapRadius params (duffingVdPBoxEnergyBound params + 1) s T

/-- Positivity of `duffingVdPTrapEnergy params E₀ s T` when `0 ≤ params.mu`. -/
theorem duffingVdPTrapEnergy_pos {params : DuffingVdPParams} (hmu : 0 ≤ params.mu)
    (E₀ s T : ℝ) :
    0 < duffingVdPTrapEnergy params E₀ s T := by
  unfold duffingVdPTrapEnergy
  have hk : 0 < 2 * params.mu + 1 := by linarith
  have h1 : 0 < max E₀ 0 + params.amp ^ 2 / (2 * (2 * params.mu + 1)) + 1 := by positivity
  exact mul_pos (Real.exp_pos _) h1

/-- Positivity of `duffingVdPTrapRadius params E₀ s T` when `0 < params.beta` and `0 ≤ params.mu`.
-/
theorem duffingVdPTrapRadius_pos {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (E₀ s T : ℝ) :
    0 < duffingVdPTrapRadius params E₀ s T := by
  unfold duffingVdPTrapRadius
  have hE := (duffingVdPTrapEnergy_pos hmu E₀ s T).le
  have hb := hbeta.le
  positivity

private lemma duffingVdPTrapEnergy_le_of_le {params : DuffingVdPParams} (hmu : 0 ≤ params.mu)
    {E₁ E₂ s t₁ t₂ : ℝ} (hE : E₁ ≤ E₂) (ht : t₁ ≤ t₂) :
    duffingVdPTrapEnergy params E₁ s t₁ ≤ duffingVdPTrapEnergy params E₂ s t₂ := by
  unfold duffingVdPTrapEnergy
  have hk : 0 ≤ 2 * params.mu + 1 := by linarith
  have h1 : 0 ≤ max E₁ 0 + params.amp ^ 2 / (2 * (2 * params.mu + 1)) + 1 := by positivity
  gcongr

private lemma duffingVdPTrapRadius_le_of_le {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {E₁ E₂ s t₁ t₂ : ℝ} (hE : E₁ ≤ E₂) (ht : t₁ ≤ t₂) :
    duffingVdPTrapRadius params E₁ s t₁ ≤ duffingVdPTrapRadius params E₂ s t₂ := by
  unfold duffingVdPTrapRadius
  have hEt := duffingVdPTrapEnergy_le_of_le (s := s) hmu hE ht
  have hb := hbeta.le
  gcongr

private lemma norm_and_rectBox_of_energy_le {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) {M : ℝ} (hM : 0 ≤ M) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : duffingVdPEnergy params p ≤ M) :
    let R := 3 + |params.alpha| / params.beta + 4 * M / params.beta + 2 * M
    ‖p‖ ≤ R ∧ p ∈ duffingVdPRectBox R R := by
  dsimp only
  rw [duffingVdPEnergy_def] at hp
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * (p 1) ^ 2 := by positivity
  have hterm2 : 0 ≤ (params.beta / 4 : ℝ) * ((p 0) ^ 2 - params.alpha / params.beta) ^ 2 := by
    have hb : 0 ≤ params.beta := hbeta.le
    positivity
  have hy_abs : |p 1| ≤ 1 + 2 * M := abs_le_one_add_of_sq_le (by linarith)
  have hdiff_sq : ((p 0) ^ 2 - params.alpha / params.beta) ^ 2 ≤ 4 * M / params.beta :=
    (le_div_iff₀ hbeta).mpr (by linarith)
  have hx_sq : (p 0) ^ 2 ≤ |params.alpha| / params.beta + 1 + 4 * M / params.beta := by
    have h2 : (p 0) ^ 2 - params.alpha / params.beta ≤ 1 + 4 * M / params.beta :=
      (abs_le.mp (abs_le_one_add_of_sq_le hdiff_sq)).2
    have h3 : params.alpha / params.beta ≤ |params.alpha| / params.beta :=
      div_le_div_of_nonneg_right (le_abs_self _) hbeta.le
    linarith
  have hx_abs : |p 0| ≤ 2 + |params.alpha| / params.beta + 4 * M / params.beta := by
    linarith [abs_le_one_add_of_sq_le hx_sq]
  have hnorm : ‖p‖ ≤ 3 + |params.alpha| / params.beta + 4 * M / params.beta + 2 * M :=
    (norm_fin2_le_abs_add_abs p).trans (by linarith)
  have h1 : 0 ≤ |params.alpha| / params.beta := by positivity
  have h2 : 0 ≤ 4 * M / params.beta := by positivity
  exact ⟨hnorm, ⟨abs_le.mp (by linarith), abs_le.mp (by linarith)⟩⟩

private lemma duffingVdPEnergy_hasDerivWithinAt {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (duffingVdPField params t (γ t)) S t) :
    HasDerivWithinAt (fun τ ↦ duffingVdPEnergy params (γ τ))
      (params.mu * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2) +
        params.amp * Real.sin (params.omega * t) * (γ t 1)) S t := by
  have hγ₀ : HasDerivWithinAt (fun τ ↦ γ τ 0) (γ t 1) S t := by
    have h0 := (coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt t hγ
    simpa only [Function.comp_def, coordCLM_apply, duffingVdPField_apply_zero] using h0
  have hγ₁ : HasDerivWithinAt (fun τ ↦ γ τ 1) (duffingVdPField params t (γ t) 1) S t :=
    (coordCLM 1).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have ht₁ : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * (γ τ 1) ^ 2)
      ((1 / 2 : ℝ) * (2 * (γ t 1) ^ 1 * duffingVdPField params t (γ t) 1)) S t :=
    (hγ₁.pow 2).const_mul (1 / 2 : ℝ)
  have hsq : HasDerivWithinAt (fun τ ↦ (γ τ 0) ^ 2 - params.alpha / params.beta)
      (2 * (γ t 0) ^ 1 * γ t 1) S t :=
    (hγ₀.pow 2).sub_const _
  have ht₂ : HasDerivWithinAt
      (fun τ ↦ (params.beta / 4 : ℝ) * ((γ τ 0) ^ 2 - params.alpha / params.beta) ^ 2)
      ((params.beta / 4 : ℝ) *
        (2 * ((γ t 0) ^ 2 - params.alpha / params.beta) ^ 1 * (2 * (γ t 0) ^ 1 * γ t 1))) S t :=
    (hsq.pow 2).const_mul (params.beta / 4 : ℝ)
  convert ht₁.add ht₂ using 1
  · funext τ; rfl
  · rw [duffingVdPField_apply_one]
    field_simp [hbeta.ne']
    ring

private lemma duffingVdPEnergy_bound_of_hasDerivWithinAt {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {s T E₀ : ℝ} (hsT : s ≤ T)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_cont : ContinuousOn γ (Icc s T))
    (hγ_deriv : ∀ t ∈ Ioo s T, HasDerivWithinAt γ (duffingVdPField params t (γ t)) (Ioo s T) t)
    (hγ_init : duffingVdPEnergy params (γ s) ≤ E₀) :
    ∀ t ∈ Icc s T, duffingVdPEnergy params (γ t) < duffingVdPTrapEnergy params E₀ s T := by
  let k : ℝ := 2 * params.mu + 1
  let c : ℝ := params.amp ^ 2 / (2 * k)
  have hk_pos : 0 < k := by dsimp [k]; linarith
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-k * (t - s)) * (duffingVdPEnergy params (γ t) + c)
  have hφ_cont : ContinuousOn φ (Icc s T) := by
    refine ContinuousOn.mul ?_
      (((continuous_duffingVdPEnergy params).comp_continuousOn hγ_cont).add continuousOn_const)
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hφ_deriv : ∀ t ∈ interior (Icc s T),
      HasDerivWithinAt φ
        (Real.exp (-k * (t - s)) *
          ((params.mu * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2) +
              params.amp * Real.sin (params.omega * t) * (γ t 1)) -
            k * (duffingVdPEnergy params (γ t) + c)))
        (interior (Icc s T)) t := by
    intro t ht
    rw [interior_Icc] at ht ⊢
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-k * (τ - s)))
        (Real.exp (-k * (t - s)) * (-k)) (Ioo s T) t := by
      have hlin : HasDerivAt (fun τ ↦ -k * (τ - s)) (-k) t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (-k)
      exact hlin.exp.hasDerivWithinAt
    have hE : HasDerivWithinAt (fun τ ↦ duffingVdPEnergy params (γ τ) + c)
        (params.mu * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2) +
          params.amp * Real.sin (params.omega * t) * (γ t 1)) (Ioo s T) t :=
      (duffingVdPEnergy_hasDerivWithinAt hbeta (hγ_deriv t ht)).add_const c
    convert hexp.mul hE using 1
    ring
  have hφ_nonpos : ∀ t ∈ interior (Icc s T),
      Real.exp (-k * (t - s)) *
        ((params.mu * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2) +
            params.amp * Real.sin (params.omega * t) * (γ t 1)) -
          k * (duffingVdPEnergy params (γ t) + c)) ≤ 0 := by
    intro t _
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hsin : |Real.sin (params.omega * t)| ≤ 1 := Real.abs_sin_le_one _
    have hamp : params.amp * Real.sin (params.omega * t) * (γ t 1) ≤
        (1 / 2 : ℝ) * (γ t 1) ^ 2 + (1 / 2 : ℝ) * params.amp ^ 2 := by
      have h1 : params.amp * Real.sin (params.omega * t) * (γ t 1) ≤
          |params.amp * Real.sin (params.omega * t) * (γ t 1)| := le_abs_self _
      have h2 : |params.amp * Real.sin (params.omega * t) * (γ t 1)| ≤
          |params.amp| * |γ t 1| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) hsin) (abs_nonneg _)
      have h3 : |params.amp| * |γ t 1| ≤
          (1 / 2 : ℝ) * (γ t 1) ^ 2 + (1 / 2 : ℝ) * params.amp ^ 2 := by
        nlinarith [sq_nonneg (|params.amp| - |γ t 1|), sq_abs (params.amp), sq_abs (γ t 1)]
      linarith
    have hmu_term : params.mu * (γ t 1) ^ 2 * (1 - (γ t 0) ^ 2) ≤ params.mu * (γ t 1) ^ 2 := by
      have hsq : 1 - (γ t 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (γ t 0)]
      have hnn : 0 ≤ params.mu * (γ t 1) ^ 2 := mul_nonneg hmu (sq_nonneg _)
      nlinarith
    have hE_ge : (1 / 2 : ℝ) * (γ t 1) ^ 2 ≤ duffingVdPEnergy params (γ t) := by
      rw [duffingVdPEnergy_def]
      have hb : 0 ≤ params.beta := hbeta.le
      have hq : 0 ≤ (params.beta / 4 : ℝ) * ((γ t 0) ^ 2 - params.alpha / params.beta) ^ 2 := by
        positivity
      linarith
    have hkc : k * c = (1 / 2 : ℝ) * params.amp ^ 2 := by
      dsimp [c]
      field_simp [hk_pos.ne']
    have h1 : params.mu * (γ t 1) ^ 2 + (1 / 2 : ℝ) * (γ t 1) ^ 2 =
        k * ((1 / 2 : ℝ) * (γ t 1) ^ 2) := by
      dsimp [k]; ring
    nlinarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T) hφ_cont hφ_deriv hφ_nonpos
  intro t ht
  have hs_mem : s ∈ Icc s T := ⟨le_rfl, hsT⟩
  have hle : φ t ≤ φ s := hanti hs_mem ht ht.1
  have hφs : φ s = duffingVdPEnergy params (γ s) + c := by simp [φ]
  have hφt : φ t = Real.exp (-k * (t - s)) * (duffingVdPEnergy params (γ t) + c) := rfl
  rw [hφs, hφt] at hle
  have hmul : duffingVdPEnergy params (γ t) + c ≤
      Real.exp (k * (t - s)) * (duffingVdPEnergy params (γ s) + c) := by
    have hexp_pos : 0 < Real.exp (k * (t - s)) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_left hle hexp_pos.le
    have hid : Real.exp (k * (t - s)) * Real.exp (-k * (t - s)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc duffingVdPEnergy params (γ t) + c
        = (Real.exp (k * (t - s)) * Real.exp (-k * (t - s))) *
            (duffingVdPEnergy params (γ t) + c) := by rw [hid, one_mul]
      _ = Real.exp (k * (t - s)) *
            (Real.exp (-k * (t - s)) * (duffingVdPEnergy params (γ t) + c)) := by ring
      _ ≤ Real.exp (k * (t - s)) * (duffingVdPEnergy params (γ s) + c) := h
  have hexp_le : Real.exp (k * (t - s)) ≤ Real.exp (k * max (T - s) 0) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hk_pos.le
    exact (sub_le_sub_right ht.2 s).trans (le_max_left _ _)
  have hinit_lt : duffingVdPEnergy params (γ s) + c < max E₀ 0 + c + 1 := by
    linarith [le_max_left E₀ 0]
  have hRHS : Real.exp (k * (t - s)) * (duffingVdPEnergy params (γ s) + c) <
      duffingVdPTrapEnergy params E₀ s T := by
    unfold duffingVdPTrapEnergy
    have hE_nn : 0 ≤ duffingVdPEnergy params (γ s) + c := by
      have := duffingVdPEnergy_nonneg hbeta (γ s)
      have hc : 0 ≤ c := by dsimp [c]; positivity
      linarith
    calc Real.exp (k * (t - s)) * (duffingVdPEnergy params (γ s) + c)
        ≤ Real.exp (k * max (T - s) 0) * (duffingVdPEnergy params (γ s) + c) :=
          mul_le_mul_of_nonneg_right hexp_le hE_nn
      _ < Real.exp (k * max (T - s) 0) * (max E₀ 0 + c + 1) :=
          mul_lt_mul_of_pos_left hinit_lt (Real.exp_pos _)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  linarith

/-- **Forward uniqueness of unclamped Duffing–van der Pol ODE solutions**: any two continuous
curves `γ₁, γ₂` on `[s, T]` with `γ₁ s = γ₂ s` solving the unclamped ODE
`γ' = duffingVdPField params t (γ t)` on `[s, T)` agree identically on `[s, T]`. -/
theorem duffingVdP_solution_unique_Icc (params : DuffingVdPParams) {s T : ℝ}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} (h1_cont : ContinuousOn γ₁ (Icc s T))
    (h1_deriv : ∀ t ∈ Ico s T, HasDerivWithinAt γ₁ (duffingVdPField params t (γ₁ t)) (Ici t) t)
    (h2_cont : ContinuousOn γ₂ (Icc s T))
    (h2_deriv : ∀ t ∈ Ico s T, HasDerivWithinAt γ₂ (duffingVdPField params t (γ₂ t)) (Ici t) t)
    (hinit : γ₁ s = γ₂ s) :
    EqOn γ₁ γ₂ (Icc s T) := by
  by_cases hsT : T ≤ s
  · intro t ht
    have hts : t = s := le_antisymm (ht.2.trans hsT) ht.1
    rw [hts, hinit]
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn h1_cont).isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn h2_cont).isBounded.subset_closedBall 0
  set R : ℝ := max (max R₁ R₂) 0
  have hmem_of : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (R₀ : ℝ),
      (γ '' Icc s T ⊆ closedBall 0 R₀) → R₀ ≤ R →
      ∀ t ∈ Ico s T, γ t ∈ duffingVdPRectBox R R := fun γ _ hball hle t ht ↦ by
    have hnorm : ‖γ t‖ ≤ R :=
      (mem_closedBall_zero_iff.mp (hball ⟨t, Ico_subset_Icc_self ht, rfl⟩)).trans hle
    exact ⟨abs_le.mp (by simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (γ t) 0).trans hnorm),
      abs_le.mp (by simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (γ t) 1).trans hnorm)⟩
  exact ODE_solution_unique_of_mem_Icc_right
    (fun t _ ↦ lipschitzOnWith_duffingVdPField_rectBox params R R t)
    h1_cont h1_deriv (hmem_of γ₁ R₁ hR₁ ((le_max_left R₁ R₂).trans (le_max_left _ 0)))
    h2_cont h2_deriv (hmem_of γ₂ R₂ hR₂ ((le_max_right R₁ R₂).trans (le_max_left _ 0))) hinit

private noncomputable def duffingVdPCutoffField (params : DuffingVdPParams) (R₁ R₂ : ℝ)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (⟨R₁, R₂, hR₁, hR₁₂⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) p •
    duffingVdPField params t p

private lemma duffingVdPCutoffField_eq_of_norm_le {params : DuffingVdPParams} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ R₁) :
    duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂ t p = duffingVdPField params t p := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R₁, R₂, hR₁, hR₁₂⟩
  have hmem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) χ.rIn := by
    simpa [χ, mem_closedBall_zero_iff] using hp
  change χ p • duffingVdPField params t p = duffingVdPField params t p
  rw [χ.one_of_mem_closedBall hmem, one_smul]

private lemma contDiff_duffingVdPCutoffField (params : DuffingVdPParams) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ContDiff ℝ ∞ (Function.uncurry (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂)) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R₁, R₂, hR₁, hR₁₂⟩
  have hχ : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ χ q.2) :=
    χ.contDiff.comp contDiff_snd
  exact hχ.smul (contDiff_duffingVdPField params)

private lemma exists_lipschitz_of_contDiff_support_closedBall
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : ∀ p, R < ‖p‖ → g p = 0) :
    ∃ K ≥ 0, ∀ p q, ‖g p - g q‖ ≤ K * ‖p - q‖ := by
  have hcont_fd : Continuous (fun p ↦ ‖fderiv ℝ g p‖) :=
    (hg.continuous_fderiv (by simp)).norm
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    isCompact_closedBall _ _
  obtain ⟨K₀, hK₀⟩ := hcomp.bddAbove_image hcont_fd.continuousOn
  set K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right K₀ 0
  refine ⟨K, hK_nn, fun p q ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hg.differentiable (by simp) z) (fun z _ ↦ ?_) trivial trivial
  by_cases hz : ‖z‖ ≤ R
  · have hmem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [mem_closedBall_zero_iff] using hz
    exact (hK₀ ⟨z, hmem, rfl⟩).trans (le_max_left _ 0)
  · push Not at hz
    have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | R < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : g =ᶠ[𝓝 z] fun _ ↦ 0 := Filter.Eventually.mono (hopen.mem_nhds hz) hsupp
    have hfd0 : fderiv ℝ g z = 0 := by
      rw [hev.fderiv_eq]
      simp
    rw [hfd0, norm_zero]
    exact hK_nn

private lemma exists_lipschitz_duffingVdPCutoffField (params : DuffingVdPParams) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ K ≥ 0, ∀ t p q,
      ‖duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂ t p -
        duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂ t q‖ ≤ K * ‖p - q‖ := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R₁, R₂, hR₁, hR₁₂⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ χ p • (duffingVdPField params 0 p - (params.amp * Real.sin 0) • e₁)
  let g₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ χ p • e₁
  have hg₀_cd : ContDiff ℝ 1 g₀ := by
    have hF0 : ContDiff ℝ 1 (duffingVdPField params 0) :=
      ((contDiff_duffingVdPField params).comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp)
    exact (χ.contDiff (n := 1)).smul (hF0.sub contDiff_const)
  have hg₁_cd : ContDiff ℝ 1 g₁ := (χ.contDiff (n := 1)).smul contDiff_const
  have hχ0 : ∀ p, R₂ < ‖p‖ → χ p = 0 := by
    intro p hp
    by_contra hne
    have hmem : p ∈ Function.support χ := hne
    rw [χ.support_eq, mem_ball_zero_iff] at hmem
    linarith
  have hg₀_supp : ∀ p, R₂ < ‖p‖ → g₀ p = 0 := fun p hp ↦ by simp [g₀, hχ0 p hp]
  have hg₁_supp : ∀ p, R₂ < ‖p‖ → g₁ p = 0 := fun p hp ↦ by simp [g₁, hχ0 p hp]
  obtain ⟨K₀, hK₀, hlip₀⟩ := exists_lipschitz_of_contDiff_support_closedBall hg₀_cd hg₀_supp
  obtain ⟨K₁, hK₁, hlip₁⟩ := exists_lipschitz_of_contDiff_support_closedBall hg₁_cd hg₁_supp
  refine ⟨K₀ + |params.amp| * K₁, by positivity, fun t p q ↦ ?_⟩
  have hdecomp : ∀ x, duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂ t x =
      g₀ x + (params.amp * Real.sin (params.omega * t)) • g₁ x := by
    intro x
    have hx : duffingVdPField params t x =
        (duffingVdPField params 0 x - (params.amp * Real.sin 0) • e₁) +
          (params.amp * Real.sin (params.omega * t)) • e₁ := by
      ext i
      fin_cases i <;> simp [e₁]
    change χ x • duffingVdPField params t x =
      χ x • (duffingVdPField params 0 x - (params.amp * Real.sin 0) • e₁) +
        (params.amp * Real.sin (params.omega * t)) • (χ x • e₁)
    rw [hx, smul_add, smul_comm]
  have hsin_le : |params.amp * Real.sin (params.omega * t)| ≤ |params.amp| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [hdecomp p, hdecomp q]
  calc ‖(g₀ p + (params.amp * Real.sin (params.omega * t)) • g₁ p) -
          (g₀ q + (params.amp * Real.sin (params.omega * t)) • g₁ q)‖
      = ‖(g₀ p - g₀ q) + (params.amp * Real.sin (params.omega * t)) • (g₁ p - g₁ q)‖ := by
          congr 1; simp only [smul_sub]; abel
    _ ≤ ‖g₀ p - g₀ q‖ + ‖(params.amp * Real.sin (params.omega * t)) • (g₁ p - g₁ q)‖ :=
        norm_add_le _ _
    _ = ‖g₀ p - g₀ q‖ + |params.amp * Real.sin (params.omega * t)| * ‖g₁ p - g₁ q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ K₀ * ‖p - q‖ + |params.amp| * (K₁ * ‖p - q‖) := by
        have h1 : ‖g₀ p - g₀ q‖ ≤ K₀ * ‖p - q‖ := hlip₀ p q
        have h3 : ‖g₁ p - g₁ q‖ ≤ K₁ * ‖p - q‖ := hlip₁ p q
        gcongr
    _ = (K₀ + |params.amp| * K₁) * ‖p - q‖ := by ring

private lemma cutoffFlow_mem_trap {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {E₀ s T R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hR_bound : duffingVdPTrapRadius params E₀ s T ≤ R₁) (hsT : s ≤ T)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : duffingVdPEnergy params p₀ ≤ E₀) :
    let γ := flowMapGlobal (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂) s p₀
    ∀ t ∈ Icc s T,
      duffingVdPEnergy params (γ t) < duffingVdPTrapEnergy params E₀ s T ∧
        ‖γ t‖ ≤ R₁ := by
  intro γ
  have hu_cont : Continuous (Function.uncurry (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂)) :=
    (contDiff_duffingVdPCutoffField params hR₁ hR₁₂).continuous
  obtain ⟨K, _, hK_lip⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ hR₁₂
  have hγ_deriv : ∀ τ : ℝ,
      HasDerivAt γ (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂ τ (γ τ)) τ :=
    fun τ ↦ hasDerivAt_flowMapGlobal hu_cont hK_lip s p₀ τ
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hγ_deriv τ).continuousAt
  set M : ℝ := duffingVdPTrapEnergy params E₀ s T
  have hM_pos : 0 < M := duffingVdPTrapEnergy_pos hmu E₀ s T
  have hE_s : duffingVdPEnergy params (γ s) < M := by
    rw [show γ s = p₀ from flowMapGlobal_init _ s p₀]
    unfold M duffingVdPTrapEnergy
    have hk1 : 0 < 2 * (2 * params.mu + 1) := by linarith
    have hexp : 1 ≤ Real.exp ((2 * params.mu + 1) * max (T - s) 0) :=
      Real.one_le_exp (mul_nonneg (by linarith) ((sub_nonneg.mpr hsT).trans (le_max_left _ _)))
    have hamp_nn : 0 ≤ params.amp ^ 2 / (2 * (2 * params.mu + 1)) := by positivity
    exact (hp₀.trans_lt (by linarith [le_max_left E₀ 0])).trans_le
      (le_mul_of_one_le_left (by linarith [le_max_right E₀ 0]) hexp)
  have hE_all : ∀ t ∈ Icc s T, duffingVdPEnergy params (γ t) < M := by
    by_contra hbad
    push Not at hbad
    let S : Set ℝ := {t ∈ Icc s T | M ≤ duffingVdPEnergy params (γ t)}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hMt⟩ := hbad
      exact ⟨t, ht, hMt⟩
    have hS_bdd : BddBelow S := ⟨s, fun _ h ↦ h.1.1⟩
    set tstar : ℝ := sInf S
    have hS_closed : IsClosed S :=
      (isClosed_Icc (a := s) (b := T)).inter
        (isClosed_le continuous_const ((continuous_duffingVdPEnergy params).comp hγ_cont))
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_Icc : tstar ∈ Icc s T := htstar_mem.1
    have hs_lt_tstar : s < tstar := by
      rcases eq_or_lt_of_le htstar_Icc.1 with h | h
      · exfalso
        have hM := htstar_mem.2
        rw [← h] at hM
        linarith
      · exact h
    have hlt_before : ∀ τ ∈ Ico s tstar, duffingVdPEnergy params (γ τ) < M := by
      intro τ hτ
      by_contra hge
      push Not at hge
      have hτ_S : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans htstar_Icc.2⟩, hge⟩
      exact absurd (csInf_le hS_bdd hτ_S) (not_le.mpr hτ.2)
    have hle_on : ∀ τ ∈ Icc s tstar, duffingVdPEnergy params (γ τ) ≤ M := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with hτeq | hlt
      · rw [hτeq]
        have hev : ∀ᶠ u in 𝓝[<] tstar, duffingVdPEnergy params (γ u) ≤ M := by
          filter_upwards [Ico_mem_nhdsLT hs_lt_tstar] with u hu
          exact (hlt_before u hu).le
        have hcont_at :
            ContinuousWithinAt (fun u ↦ duffingVdPEnergy params (γ u)) (Iio tstar) tstar :=
          ((continuous_duffingVdPEnergy params).comp hγ_cont).continuousWithinAt
        exact le_of_tendsto hcont_at.tendsto hev
      · exact (hlt_before τ ⟨hτ.1, hlt⟩).le
    have hderiv_unclamped : ∀ τ ∈ Ioo s tstar,
        HasDerivWithinAt γ (duffingVdPField params τ (γ τ)) (Ioo s tstar) τ := by
      intro τ hτ
      have hle_E := hle_on τ (Ioo_subset_Icc_self hτ)
      have hnorm : ‖γ τ‖ ≤ R₁ :=
        (norm_and_rectBox_of_energy_le hbeta hM_pos.le hle_E).1.trans hR_bound
      have hfd := (hγ_deriv τ).hasDerivWithinAt (s := Ioo s tstar)
      rwa [duffingVdPCutoffField_eq_of_norm_le hR₁ hR₁₂ τ hnorm] at hfd
    have hinit_E : duffingVdPEnergy params (γ s) ≤ E₀ := by
      simpa only [γ, flowMapGlobal_init] using hp₀
    have hlt_tstar := duffingVdPEnergy_bound_of_hasDerivWithinAt hbeta hmu hs_lt_tstar.le
      hγ_cont.continuousOn hderiv_unclamped hinit_E tstar (right_mem_Icc.mpr hs_lt_tstar.le)
    have hM_trap_le : duffingVdPTrapEnergy params E₀ s tstar ≤ M :=
      duffingVdPTrapEnergy_le_of_le hmu le_rfl htstar_Icc.2
    linarith [htstar_mem.2]
  intro t ht
  have hEt := hE_all t ht
  exact ⟨hEt, (norm_and_rectBox_of_energy_le hbeta hM_pos.le hEt.le).1.trans hR_bound⟩

/-- **Canonical unclamped forward flow** `Φ_s^t(p₀)` of the Duffing–van der Pol ODE
`\dot{x} = y`, `\dot{y} = α x - β x^3 + μ y (1 - x^2) + amp sin(ω t)` (constructed on `[s, t]`
via smooth energy-sublevel truncation outside the trapping ball `duffingVdPTrapRadius`).
For `0 < params.beta`, `0 ≤ params.mu`, and `s ≤ t`, `duffingVdPFlow params s p₀` solves the
exact unclamped Duffing–van der Pol ODE without artificial clamping on `[-2, 2] × [-1.5, 1.5]`. -/
noncomputable def duffingVdPFlow (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let E₀ := duffingVdPEnergy params p₀
  let R₁ := max (duffingVdPTrapRadius params E₀ s (max s t)) 1
  flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) (by positivity) (lt_add_one R₁)) s p₀ t

/-- Initial condition `duffingVdPFlow params s p₀ s = p₀`. -/
theorem duffingVdPFlow_init (params : DuffingVdPParams) (s : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s p₀ s = p₀ := by
  unfold duffingVdPFlow
  exact flowMapGlobal_init (duffingVdPCutoffField params _ _ _ _) s p₀

private lemma duffingVdPFlow_eq_cutoffFlow_of_mem {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {E₀ s T R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hR_bound : duffingVdPTrapRadius params E₀ s T ≤ R₁)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : duffingVdPEnergy params p₀ ≤ E₀)
    {t : ℝ} (ht : t ∈ Icc s T) :
    duffingVdPFlow params s p₀ t =
      flowMapGlobal (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂) s p₀ t := by
  let E_pt := duffingVdPEnergy params p₀
  let R_pt := max (duffingVdPTrapRadius params E_pt s (max s t)) 1
  have hR_pt_pos : 0 < R_pt := by positivity
  let γ_pt := flowMapGlobal
    (duffingVdPCutoffField params R_pt (R_pt + 1) hR_pt_pos (lt_add_one R_pt)) s p₀
  let γ_fix := flowMapGlobal (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂) s p₀
  have hcont_pt : Continuous γ_pt := by
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR_pt_pos (lt_add_one R_pt)
    exact continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_flowMapGlobal
        (contDiff_duffingVdPCutoffField params hR_pt_pos (lt_add_one R_pt)).continuous
        hK s p₀ τ).continuousAt
  have hcont_fix : Continuous γ_fix := by
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ hR₁₂
    exact continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_flowMapGlobal (contDiff_duffingVdPCutoffField params hR₁ hR₁₂).continuous
        hK s p₀ τ).continuousAt
  have htrap_pt := cutoffFlow_mem_trap hbeta hmu hR_pt_pos (lt_add_one R_pt) (le_max_left _ 1)
    (le_max_left s t) (le_rfl : duffingVdPEnergy params p₀ ≤ E_pt)
  have htrap_fix := cutoffFlow_mem_trap hbeta hmu hR₁ hR₁₂ hR_bound (ht.1.trans ht.2) hp₀
  have hderiv_pt : ∀ τ ∈ Ico s (max s t),
      HasDerivWithinAt γ_pt (duffingVdPField params τ (γ_pt τ)) (Ici τ) τ := by
    intro τ hτ
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR_pt_pos (lt_add_one R_pt)
    have hd := hasDerivAt_flowMapGlobal
      (contDiff_duffingVdPCutoffField params hR_pt_pos (lt_add_one R_pt)).continuous hK s p₀ τ
    have hnorm := (htrap_pt τ (Ico_subset_Icc_self hτ)).2
    rw [duffingVdPCutoffField_eq_of_norm_le hR_pt_pos (lt_add_one R_pt) τ hnorm] at hd
    exact hd.hasDerivWithinAt
  have hderiv_fix : ∀ τ ∈ Ico s (max s t),
      HasDerivWithinAt γ_fix (duffingVdPField params τ (γ_fix τ)) (Ici τ) τ := by
    intro τ hτ
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ hR₁₂
    have hd := hasDerivAt_flowMapGlobal
      (contDiff_duffingVdPCutoffField params hR₁ hR₁₂).continuous hK s p₀ τ
    have hτ_Icc : τ ∈ Icc s T := ⟨hτ.1, hτ.2.le.trans (max_le (ht.1.trans ht.2) ht.2)⟩
    have hnorm := (htrap_fix τ hτ_Icc).2
    rw [duffingVdPCutoffField_eq_of_norm_le hR₁ hR₁₂ τ hnorm] at hd
    exact hd.hasDerivWithinAt
  have heq := duffingVdP_solution_unique_Icc params hcont_pt.continuousOn hderiv_pt
    hcont_fix.continuousOn hderiv_fix (by simp [γ_pt, γ_fix])
  exact heq ⟨ht.1, le_max_right s t⟩

/-- **Explicit energy-sublevel trapping of `duffingVdPFlow`**: for `0 < params.beta`,
`0 ≤ params.mu`, `s ≤ t`, and `duffingVdPEnergy params p₀ ≤ E₀`, the unclamped trajectory
`duffingVdPFlow params s p₀ t` satisfies `‖duffingVdPFlow params s p₀ t‖ ≤ R` and
`duffingVdPFlow params s p₀ t ∈ duffingVdPRectBox R R` for `R = duffingVdPTrapRadius params E₀ s t`.
-/
theorem duffingVdPFlow_mem_trap {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {E₀ s t : ℝ} (hst : s ≤ t) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : duffingVdPEnergy params p₀ ≤ E₀) :
    let R := duffingVdPTrapRadius params E₀ s t
    ‖duffingVdPFlow params s p₀ t‖ ≤ R ∧ duffingVdPFlow params s p₀ t ∈ duffingVdPRectBox R R := by
  dsimp only
  set R := duffingVdPTrapRadius params E₀ s t
  have hR_pos : 0 < R := duffingVdPTrapRadius_pos hbeta hmu E₀ s t
  rw [duffingVdPFlow_eq_cutoffFlow_of_mem hbeta hmu hR_pos (lt_add_one R) le_rfl hp₀
    ⟨hst, le_rfl⟩]
  have hE := (cutoffFlow_mem_trap hbeta hmu hR_pos (lt_add_one R) le_rfl hst hp₀ t
    ⟨hst, le_rfl⟩).1
  exact norm_and_rectBox_of_energy_le hbeta (duffingVdPTrapEnergy_pos hmu E₀ s t).le hE.le

/-- **Forward ODE derivative on `[s, ∞)`**: for `0 < params.beta`, `0 ≤ params.mu`, and every
`t ≥ s`, `duffingVdPFlow params s p₀` solves the unclamped Duffing–van der Pol ODE with
`HasDerivWithinAt` on `Ici s`. -/
theorem hasDerivWithinAt_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Ici s) :
    HasDerivWithinAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) (Ici s) t := by
  set T : ℝ := t + 1
  have hsT : s ≤ T := by dsimp [T]; linarith [mem_Ici.mp ht]
  set E₀ : ℝ := duffingVdPEnergy params p₀
  set R₁ : ℝ := duffingVdPTrapRadius params E₀ s T
  have hR₁ : 0 < R₁ := duffingVdPTrapRadius_pos hbeta hmu E₀ s T
  let γ := flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁)) s p₀
  obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hγ_deriv := hasDerivAt_flowMapGlobal
    (contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)).continuous hK s p₀ t
  have htrap := cutoffFlow_mem_trap hbeta hmu hR₁ (lt_add_one R₁) le_rfl hsT (le_rfl : _ ≤ E₀)
  have ht_Icc : t ∈ Icc s T := ⟨mem_Ici.mp ht, by dsimp [T]; linarith⟩
  have heq_t : duffingVdPFlow params s p₀ t = γ t :=
    duffingVdPFlow_eq_cutoffFlow_of_mem hbeta hmu hR₁ (lt_add_one R₁) le_rfl (le_rfl : _ ≤ E₀)
      ht_Icc
  have hγ_unclamped : HasDerivAt γ (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t := by
    rw [heq_t, ← duffingVdPCutoffField_eq_of_norm_le hR₁ (lt_add_one R₁) t (htrap t ht_Icc).2]
    exact hγ_deriv
  have hnhds : Icc s T ∈ 𝓝[Ici s] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, show t < T by dsimp [T]; linarith, fun τ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩
  have hev : duffingVdPFlow params s p₀ =ᶠ[𝓝[Ici s] t] γ := by
    filter_upwards [hnhds] with τ hτ
    exact duffingVdPFlow_eq_cutoffFlow_of_mem hbeta hmu hR₁ (lt_add_one R₁) le_rfl
      (le_rfl : _ ≤ E₀) hτ
  exact hγ_unclamped.hasDerivWithinAt.congr_of_eventuallyEq hev heq_t

/-- **Interior forward ODE derivative on `(s, ∞)`**: for `0 < params.beta`, `0 ≤ params.mu`, and
every `t > s`, `duffingVdPFlow params s p₀` satisfies `HasDerivAt` for the unclamped field
`duffingVdPField`. -/
theorem hasDerivAt_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : s < t) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t := by
  have hwithin := hasDerivWithinAt_duffingVdPFlow hbeta hmu s p₀ ht.le
  have hnhds : Ici s ∈ 𝓝 t := mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self
  exact hwithin.hasDerivAt hnhds

/-- Continuity of `t ↦ duffingVdPFlow params s p₀ t` on `[s, ∞)` when `0 < params.beta` and
`0 ≤ params.mu`. -/
theorem continuousOn_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (duffingVdPFlow params s p₀) (Ici s) :=
  fun _ ht ↦ (hasDerivWithinAt_duffingVdPFlow hbeta hmu s p₀ ht).continuousWithinAt

private lemma three_le_duffingVdPTrapRadius {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (E₀ s T : ℝ) :
    3 ≤ duffingVdPTrapRadius params E₀ s T := by
  have hE := duffingVdPTrapEnergy_pos hmu E₀ s T
  have h1 : 0 ≤ |params.alpha| / params.beta := by positivity
  have h2 : 0 ≤ 4 * duffingVdPTrapEnergy params E₀ s T / params.beta := by positivity
  dsimp [duffingVdPTrapRadius]; linarith

private lemma duffingVdPFlow_eq_of_le {params : DuffingVdPParams} {s t R₁ R₂ : ℝ} (hts : t ≤ s)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hR_eq : R₁ = max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s s) 1)
    (hR2_eq : R₂ = R₁ + 1) :
    duffingVdPFlow params s p₀ t =
      flowMapGlobal (duffingVdPCutoffField params R₁ R₂ hR₁ hR₁₂) s p₀ t := by
  subst hR2_eq
  have h : ∀ m, m = s →
      ∀ (hm : 0 < max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s m) 1)
        (hm2 : max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s m) 1 <
          max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s m) 1 + 1),
      flowMapGlobal (duffingVdPCutoffField params
        (max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s m) 1)
        (max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s m) 1 + 1) hm hm2) s p₀ t =
      flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ hR₁₂) s p₀ t := by
    rintro m rfl hm hm2; subst hR_eq; rfl
  exact h (max s t) (max_eq_left hts) _ _

/-- Global continuity of `t ↦ duffingVdPFlow params s p₀ t` on `ℝ` when `0 < params.beta` and
`0 ≤ params.mu`. -/
theorem continuous_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (duffingVdPFlow params s p₀) := by
  let R₁ := max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s s) 1
  have hR₁ : 0 < R₁ := by positivity
  let γb := flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁)) s p₀
  obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hcont_b : Continuous γb := continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_flowMapGlobal
      (contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)).continuous hK s p₀ τ).continuousAt
  have heq : EqOn (duffingVdPFlow params s p₀) γb (Iic s) := fun _ ht ↦
    duffingVdPFlow_eq_of_le (mem_Iic.mp ht) p₀ hR₁ (lt_add_one R₁) rfl rfl
  have huniv : ContinuousOn (duffingVdPFlow params s p₀) (Iic s ∪ Ici s) :=
    (hcont_b.continuousOn.congr heq).union_of_isClosed
      (continuousOn_duffingVdPFlow hbeta hmu s p₀) isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at huniv

/-- **ODE derivative at norm-bounded points**: for `0 < params.beta`, `0 ≤ params.mu`, and any
`t : ℝ` where `‖duffingVdPFlow params s p₀ t‖ ≤ 3`, `duffingVdPFlow params s p₀` satisfies
`HasDerivAt` for the unclamped field `duffingVdPField` at `t`. -/
theorem hasDerivAt_duffingVdPFlow_of_norm_le {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) (s : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (hbound : ‖duffingVdPFlow params s p₀ t‖ ≤ 3) :
    HasDerivAt (duffingVdPFlow params s p₀)
      (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t := by
  rcases lt_or_ge s t with hgt | hle
  · exact hasDerivAt_duffingVdPFlow hbeta hmu s p₀ hgt
  · let R₁ := max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s s) 1
    have hR₁ : 0 < R₁ := by positivity
    let γb := flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁)) s p₀
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
    have hd := hasDerivAt_flowMapGlobal
      (contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)).continuous hK s p₀ t
    have heq_t : duffingVdPFlow params s p₀ t = γb t :=
      duffingVdPFlow_eq_of_le hle p₀ hR₁ (lt_add_one R₁) rfl rfl
    have hnorm : ‖γb t‖ ≤ R₁ := heq_t ▸ hbound.trans
      ((three_le_duffingVdPTrapRadius hbeta hmu _ s s).trans (le_max_left _ 1))
    rw [duffingVdPCutoffField_eq_of_norm_le hR₁ (lt_add_one R₁) t hnorm, ← heq_t] at hd
    change HasDerivAt γb (duffingVdPField params t (duffingVdPFlow params s p₀ t)) t at hd
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hlt) fun τ hτ ↦
        duffingVdPFlow_eq_of_le (mem_Iio.mp hτ).le p₀ hR₁ (lt_add_one R₁) rfl rfl)
    · have hunion := (hd.hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun τ hτ ↦
            duffingVdPFlow_eq_of_le (mem_Iic.mp hτ) p₀ hR₁ (lt_add_one R₁) rfl rfl)
          heq_t).union (hasDerivWithinAt_duffingVdPFlow hbeta hmu t p₀ le_rfl)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- **Uniqueness of norm-bounded unclamped solutions on `[a, b]`**: for `0 < params.beta` and
`0 ≤ params.mu`, any continuous curve `γ` on `[a, b]` with `γ s = p₀` (`s ∈ [a, b]`),
`∀ τ ∈ Icc a b, ‖γ τ‖ ≤ 3`, and `∀ τ ∈ Ioo a b, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ`
agrees identically with `duffingVdPFlow params s p₀` on `[a, b]`. -/
theorem eq_duffingVdPFlow_of_norm_le_Icc {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {a b s : ℝ} (hs : s ∈ Icc a b) {p₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_init : γ s = p₀) (hγ_norm : ∀ τ ∈ Icc a b, ‖γ τ‖ ≤ 3)
    (hγ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt γ (duffingVdPField params τ (γ τ)) τ) :
    EqOn γ (duffingVdPFlow params s p₀) (Icc a b) := by
  intro t ht
  have huniq : ∀ {R₁ : ℝ} (hR₁ : 0 < R₁), 3 ≤ R₁ →
      γ t = flowMapGlobal (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁))
        s p₀ t := by
    intro R₁ hR₁ h3R
    obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
    have hcont := (contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)).continuous
    have heq := eq_flowMap_of_hasDerivAt hs hcont.continuousOn (fun τ _ x y ↦ hK τ x y)
      hγ_cont hγ_init (fun τ hτ ↦ by
        rw [duffingVdPCutoffField_eq_of_norm_le hR₁ (lt_add_one R₁) τ
          ((hγ_norm τ (Ioo_subset_Icc_self hτ)).trans h3R)]
        exact hγ_deriv τ hτ) ht
    exact heq.trans
      (flowMapGlobal_eq_flowMap hs ht hcont.continuousOn (fun τ _ x y ↦ hK τ x y) p₀).symm
  rcases le_total t s with hts | hst
  · let R₁ := max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s s) 1
    have hR₁ : 0 < R₁ := by positivity
    have h3R : 3 ≤ R₁ := (three_le_duffingVdPTrapRadius hbeta hmu _ s s).trans (le_max_left _ 1)
    exact (huniq hR₁ h3R).trans (duffingVdPFlow_eq_of_le hts p₀ hR₁ (lt_add_one R₁) rfl rfl).symm
  · let R₁ := max (duffingVdPTrapRadius params (duffingVdPEnergy params p₀) s b) 1
    have hR₁ : 0 < R₁ := by positivity
    have h3R : 3 ≤ R₁ := (three_le_duffingVdPTrapRadius hbeta hmu _ s b).trans (le_max_left _ 1)
    exact (huniq hR₁ h3R).trans
      (duffingVdPFlow_eq_cutoffFlow_of_mem hbeta hmu hR₁ (lt_add_one R₁)
        (le_max_left _ 1) le_rfl ⟨hst, ht.2⟩).symm

/-- **Uniqueness of unclamped forward solutions**: any continuous curve `γ` on `[s, T]` with
`γ s = p₀` solving the unclamped Duffing–van der Pol ODE `γ' = duffingVdPField params t (γ t)` on
`[s, T)` coincides identically with `duffingVdPFlow params s p₀` on `[s, T]`. -/
theorem eq_duffingVdPFlow_of_hasDerivWithinAt {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {s T : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_cont : ContinuousOn γ (Icc s T))
    (hγ_init : γ s = p₀)
    (hγ_deriv : ∀ t ∈ Ico s T, HasDerivWithinAt γ (duffingVdPField params t (γ t)) (Ici t) t) :
    EqOn γ (duffingVdPFlow params s p₀) (Icc s T) := by
  refine duffingVdP_solution_unique_Icc params hγ_cont hγ_deriv
    ((continuousOn_duffingVdPFlow hbeta hmu s p₀).mono Icc_subset_Ici_self)
    (fun t ht ↦ ?_) (by rw [hγ_init, duffingVdPFlow_init])
  exact (hasDerivWithinAt_duffingVdPFlow hbeta hmu s p₀ ht.1).mono (Ici_subset_Ici.mpr ht.1)

/-- **Uniqueness for interior-differentiable unclamped forward solutions**: any continuous curve
`γ` on `[s, T]` with `γ s = p₀` satisfying `HasDerivAt γ (duffingVdPField params t (γ t)) t` on
`[s, T)` agrees with `duffingVdPFlow`. -/
theorem eq_duffingVdPFlow_of_hasDerivAt {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {s T : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_cont : ContinuousOn γ (Icc s T))
    (hγ_init : γ s = p₀)
    (hγ_deriv : ∀ t ∈ Ico s T, HasDerivAt γ (duffingVdPField params t (γ t)) t) :
    EqOn γ (duffingVdPFlow params s p₀) (Icc s T) :=
  eq_duffingVdPFlow_of_hasDerivWithinAt hbeta hmu hγ_cont hγ_init
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt)

/-- **Forward flow cocycle composition law** for `duffingVdPFlow`: when `0 < params.beta`,
`0 ≤ params.mu`, `t₀ ≤ s`, and `s ≤ t`,
`duffingVdPFlow params s (duffingVdPFlow params t₀ p₀ s) t = duffingVdPFlow params t₀ p₀ t`. -/
theorem duffingVdPFlow_comp {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ s t : ℝ} (ht₀s : t₀ ≤ s) (hst : s ≤ t)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    duffingVdPFlow params s (duffingVdPFlow params t₀ p₀ s) t =
      duffingVdPFlow params t₀ p₀ t := by
  have hcont : ContinuousOn (duffingVdPFlow params t₀ p₀) (Icc s t) :=
    (continuousOn_duffingVdPFlow hbeta hmu t₀ p₀).mono fun _ hτ ↦ ht₀s.trans hτ.1
  have hderiv : ∀ τ ∈ Ico s t,
      HasDerivWithinAt (duffingVdPFlow params t₀ p₀)
        (duffingVdPField params τ (duffingVdPFlow params t₀ p₀ τ)) (Ici τ) τ := fun τ hτ ↦
    (hasDerivWithinAt_duffingVdPFlow hbeta hmu t₀ p₀ (ht₀s.trans hτ.1)).mono
      (Ici_subset_Ici.mpr (ht₀s.trans hτ.1))
  exact (eq_duffingVdPFlow_of_hasDerivWithinAt hbeta hmu hcont rfl hderiv ⟨hst, le_rfl⟩).symm

private lemma duffingVdPFlow_eventuallyEq_cutoffFlowMap {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let E₀ := duffingVdPEnergy params x + 1
    let R₁ := duffingVdPTrapRadius params E₀ t₀ t
    ∃ hR₁ : 0 < R₁,
      (fun y ↦ duffingVdPFlow params t₀ y t) =ᶠ[𝓝 x]
        (fun y ↦ flowMap (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁))
          t₀ t t₀ y t) := by
  dsimp only
  set E₀ : ℝ := duffingVdPEnergy params x + 1
  set R₁ : ℝ := duffingVdPTrapRadius params E₀ t₀ t
  have hR₁ : 0 < R₁ := duffingVdPTrapRadius_pos hbeta hmu E₀ t₀ t
  refine ⟨hR₁, ?_⟩
  have hopen : IsOpen {y | duffingVdPEnergy params y < E₀} :=
    isOpen_lt (continuous_duffingVdPEnergy params) continuous_const
  have hx_mem : x ∈ {y | duffingVdPEnergy params y < E₀} := by
    change duffingVdPEnergy params x < duffingVdPEnergy params x + 1
    linarith
  obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hu_cont : Continuous (Function.uncurry
      (duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁))) :=
    (contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)).continuous
  filter_upwards [hopen.mem_nhds hx_mem] with y hy
  rw [duffingVdPFlow_eq_cutoffFlow_of_mem hbeta hmu hR₁ (lt_add_one R₁) le_rfl hy.le ⟨ht, le_rfl⟩]
  exact flowMapGlobal_eq_flowMap ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hu_cont.continuousOn
    (fun τ _ a b ↦ hK τ a b) y

/-- **Smooth spatial dependence of `duffingVdPFlow`**: for `0 < params.beta`, `0 ≤ params.mu`,
and `t₀ ≤ t`, the map `y ↦ duffingVdPFlow params t₀ y t` is `C^∞` near every `x`. -/
theorem contDiffAt_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (fun y ↦ duffingVdPFlow params t₀ y t) x := by
  obtain ⟨hR₁, hev⟩ := duffingVdPFlow_eventuallyEq_cutoffFlowMap hbeta hmu ht x
  set E₀ := duffingVdPEnergy params x + 1
  set R₁ := duffingVdPTrapRadius params E₀ t₀ t
  let u := duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁)
  obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hsmooth : ∀ τ ∈ Icc t₀ t, ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (u τ) := fun τ _ ↦ by
    have hcomp : ContDiff ℝ ∞ (u τ) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
        hu_cd.comp (contDiff_const.prodMk contDiff_id)
    simpa only [top_add] using hcomp
  have hiter : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ k (u p.1) p.2)
        (Icc t₀ t ×ˢ univ) := fun k _ ↦
    (hu_cd.continuous_iteratedFDeriv_prod_right k (by simp)).continuousOn
  have hflow_cd : ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (fun y ↦ flowMap u t₀ t t₀ y t) :=
    contDiff_flowMap (n := (⊤ : ℕ∞)) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ hsmooth hiter
      (fun τ _ a b ↦ hK τ a b)
  have hflow_cd' : ContDiff ℝ ∞ (fun y ↦ flowMap u t₀ t t₀ y t) := by
    simpa only [top_add] using hflow_cd
  exact hflow_cd'.contDiffAt.congr_of_eventuallyEq hev

/-- **Global spatial differentiability of `duffingVdPFlow`** for `0 < params.beta`,
`0 ≤ params.mu`, and `t₀ ≤ t`. -/
theorem differentiable_duffingVdPFlow {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    Differentiable ℝ (fun y ↦ duffingVdPFlow params t₀ y t) := fun x ↦
  (contDiffAt_duffingVdPFlow hbeta hmu ht x).differentiableAt (by simp)

/-- Automatic invertibility of the spatial deformation matrix
`Matrix.deformationMatrix (fun y ↦ duffingVdPFlow params t₀ y t) x` for `0 < params.beta`,
`0 ≤ params.mu`, and `t₀ ≤ t`. -/
theorem isUnit_deformationMatrix_duffingVdPFlow {params : DuffingVdPParams}
    (hbeta : 0 < params.beta) (hmu : 0 ≤ params.mu) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (Matrix.deformationMatrix (fun y ↦ duffingVdPFlow params t₀ y t) x) := by
  obtain ⟨hR₁, hev⟩ := duffingVdPFlow_eventuallyEq_cutoffFlowMap hbeta hmu ht x
  set E₀ := duffingVdPEnergy params x + 1
  set R₁ := duffingVdPTrapRadius params E₀ t₀ t
  let u := duffingVdPCutoffField params R₁ (R₁ + 1) hR₁ (lt_add_one R₁)
  obtain ⟨K, _, hK⟩ := exists_lipschitz_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_duffingVdPCutoffField params hR₁ (lt_add_one R₁)
  have hu_diff : ∀ τ ∈ Icc t₀ t, Differentiable ℝ (u τ) := fun τ _ ↦
    (hu_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hu_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (u p.1) p.2)
      (Icc t₀ t ×ˢ univ) := by
    have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        iteratedFDeriv ℝ 1 (u p.1) p.2) :=
      hu_cd.continuous_iteratedFDeriv_prod_right 1 (by simp)
    have hcomp : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (u p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))) ∘ fun p ↦ iteratedFDeriv ℝ 1 (u p.1) p.2 := by
      ext p v
      simp [continuousMultilinearCurryFin1_apply]
    rw [hcomp]
    exact ((continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).continuous.comp hc).continuousOn
  have hunit := isUnit_flowDeformationMatrix ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    hu_cd.continuous.continuousOn (fun τ _ a b ↦ hK τ a b) hu_diff hu_fderiv x
  have hmat : Matrix.deformationMatrix (fun y ↦ duffingVdPFlow params t₀ y t) x =
      flowDeformationMatrix u t₀ t t₀ t x := by
    rw [flowDeformationMatrix_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
      hev.fderiv_eq]
  rwa [hmat]

private lemma norm_fderiv_le_of_eventually_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {x : E} {C : ℝ} (hC : 0 ≤ C)
    (hf : DifferentiableAt ℝ f x) (hlip : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ C * ‖y - x‖) :
    ‖fderiv ℝ f x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hfd : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hf.hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hlin
  have hlim : Tendsto (fun s : ℝ ↦ ‖(s⁻¹ : ℝ) • (f (x + s • v) - f x)‖) (𝓝[>] 0)
      (𝓝 ‖fderiv ℝ f x v‖) := by
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • v) - f x)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ f x v)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hfd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
      exact ht.congr fun s ↦ by simp [slope_def_module]
    exact hslope.norm
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(s⁻¹ : ℝ) • (f (x + s • v) - f x)‖ ≤ C * ‖v‖ := by
    have hcont0 : ContinuousAt (fun s : ℝ ↦ x + s • v) 0 := by fun_prop
    have hev_y : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖f (x + s • v) - f x‖ ≤ C * ‖(x + s • v) - x‖ := by
      have ht : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝[>] 0) (𝓝 x) :=
        (hcont0.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
      exact ht.eventually hlip
    filter_upwards [hev_y, self_mem_nhdsWithin] with s hs_lip hs_pos
    have hs0 : 0 < s := hs_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
    have hsub : (x + s • v) - x = s • v := by simp
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at hs_lip
    calc s⁻¹ * ‖f (x + s • v) - f x‖
        ≤ s⁻¹ * (C * (s * ‖v‖)) := mul_le_mul_of_nonneg_left hs_lip (inv_pos.mpr hs0).le
      _ = C * ‖v‖ := by field_simp [hs0.ne']
  exact le_of_tendsto hlim hbound

/-- **Exponential Grönwall derivative bound for the unclamped Duffing–van der Pol flow**:
when `0 < params.beta`, `0 ≤ params.mu`, `t₀ ≤ t`, and `duffingVdPEnergy params x < E₀`,
the spatial Fréchet derivative at `x` satisfies
`‖fderiv ℝ (fun y ↦ duffingVdPFlow params t₀ y t) x‖ ≤ Real.exp (K * (t - t₀))`,
where `K = duffingVdPRectLipConst params R R` on the trapping box
`R = duffingVdPTrapRadius params E₀ t₀ t`. -/
theorem norm_fderiv_duffingVdPFlow_le {params : DuffingVdPParams} (hbeta : 0 < params.beta)
    (hmu : 0 ≤ params.mu) {t₀ t E₀ : ℝ} (ht : t₀ ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : duffingVdPEnergy params x < E₀) :
    let R := duffingVdPTrapRadius params E₀ t₀ t
    ‖fderiv ℝ (fun y ↦ duffingVdPFlow params t₀ y t) x‖ ≤
      Real.exp (duffingVdPRectLipConst params R R * (t - t₀)) := by
  dsimp only
  set R := duffingVdPTrapRadius params E₀ t₀ t
  set K := duffingVdPRectLipConst params R R
  have hK_nn : 0 ≤ K := duffingVdPRectLipConst_nonneg params R R
  refine norm_fderiv_le_of_eventually_lipschitz (Real.exp_pos _).le
    (differentiable_duffingVdPFlow hbeta hmu ht x) ?_
  have hopen : IsOpen {y | duffingVdPEnergy params y < E₀} :=
    isOpen_lt (continuous_duffingVdPEnergy params) continuous_const
  have hmem_box : ∀ z, duffingVdPEnergy params z ≤ E₀ →
      ∀ τ ∈ Ico t₀ t, duffingVdPFlow params t₀ z τ ∈ duffingVdPRectBox R R := by
    intro z hz τ hτ
    have htrap := duffingVdPFlow_mem_trap hbeta hmu hτ.1 hz
    have hR_le : duffingVdPTrapRadius params E₀ t₀ τ ≤ R :=
      duffingVdPTrapRadius_le_of_le hbeta hmu le_rfl hτ.2.le
    exact ⟨abs_le.mp (((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le _ 0).trans htrap.1)).trans hR_le),
      abs_le.mp (((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le _ 1).trans htrap.1)).trans hR_le)⟩
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := duffingVdPField params) (s := fun _ ↦ duffingVdPRectBox R R)
    (K := K.toNNReal) (f := duffingVdPFlow params t₀ y) (g := duffingVdPFlow params t₀ x)
    (δ := dist y x)
    (fun τ _ ↦ lipschitzOnWith_duffingVdPField_rectBox params R R τ)
    ((continuousOn_duffingVdPFlow hbeta hmu t₀ y).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivWithinAt_duffingVdPFlow hbeta hmu t₀ y hτ.1).mono
      (Ici_subset_Ici.mpr hτ.1))
    (hmem_box y hy.le)
    ((continuousOn_duffingVdPFlow hbeta hmu t₀ x).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivWithinAt_duffingVdPFlow hbeta hmu t₀ x hτ.1).mono
      (Ici_subset_Ici.mpr hτ.1))
    (hmem_box x hx.le)
    (by rw [duffingVdPFlow_init, duffingVdPFlow_init])
    t ⟨ht, le_rfl⟩
  rw [Real.coe_toNNReal K hK_nn, dist_eq_norm, dist_eq_norm] at hdist
  simpa only [mul_comm (Real.exp _)] using hdist

end BoxAndFlow

end Papers.arxiv_2212_12647
