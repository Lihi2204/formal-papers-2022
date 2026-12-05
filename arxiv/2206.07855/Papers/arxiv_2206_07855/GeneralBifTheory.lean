/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E Hampton, James D Meiss,
   "Visualizing Attractors of the Three-Dimensional Generalized H\'{e}non Map", arXiv:2206.07855
   (v1), https://arxiv.org/abs/2206.07855, DOI: https://doi.org/10.1063/5.0103436. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07855.Defs
public import PaperLib.Dynamics.DiscreteStability.CubicSchurStability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# General Bifurcation Theory for Three-Dimensional Maps

This module formalizes Section 2 (`sec:GeneralBifTheory`) of Hampton and Meiss
(`arXiv:2206.07855v1`), establishing characteristic-polynomial and second-trace identities,
Cayley–Hamilton and inverse Cayley–Hamilton equations, Vieta multiplier identities, periodic-orbit
Jacobians and cyclic spectral invariance, codimension-one (`SN`, `PD`, `NS`) and codimension-two
(`R1`, `R2`, `R3`, `R4`, `SNf`) bifurcation loci, the double-multiplier curve with cusp and
`SN`/`PD` tangencies, and the five-region stability triangle classification for `0 ≤ d < 1`.

## Main declarations

* `Papers.arxiv_2206_07855.charpoly_eq_cubicBif`,
  `Papers.arxiv_2206_07855.secondTrace_eq_half_trace_sq_sub`,
  `Papers.arxiv_2206_07855.secondTrace_eq_det_mul_trace_inv`,
  `Papers.arxiv_2206_07855.inv_cayley_hamilton`.
* `Papers.arxiv_2206_07855.exists_vieta_multipliers`.
* `Papers.arxiv_2206_07855.q3d_iterate_jacobian`,
  `Papers.arxiv_2206_07855.q3d_periodic_charpoly_shift`.
* `Papers.arxiv_2206_07855.sn_spectrum_iff`, `Papers.arxiv_2206_07855.pd_spectrum_iff`,
  `Papers.arxiv_2206_07855.ns_factor_and_angles`,
  `Papers.arxiv_2206_07855.ns_converse_angles`,
  `Papers.arxiv_2206_07855.ns_of_unit_nonreal_multiplier`,
  `Papers.arxiv_2206_07855.codim2_r1_r2_r3_r4_snf`.
* `Papers.arxiv_2206_07855.doubleMultiplier_loci`,
  `Papers.arxiv_2206_07855.matrix_doubleMultiplier_of_factor`.
* `Papers.arxiv_2206_07855.triangle_attracting_and_four_saddle_regions`,
  `Papers.arxiv_2206_07855.exists_sc_mc_region_witnesses`.

## Source correspondence

* Section 2 (`3DBif.tex:333-488`):
  - `\Eq{CharPoly}` (`3DBif.tex:336-339`), `\Eq{tsDfns}` (`3DBif.tex:353-361`):
    `charpoly_eq_cubicBif`, `secondTrace_eq_half_trace_sq_sub`,
    `secondTrace_eq_det_mul_trace_inv`, `inv_cayley_hamilton`.
  - `\Eq{st-EV}` (`3DBif.tex:363-367`): `exists_vieta_multipliers`.
  - Period-`n` orbit Jacobian and cyclic invariance (`3DBif.tex:369-380`):
    `q3d_iterate_jacobian`, `q3d_periodic_charpoly_shift`.
  - `\Tbl{Bifurcations}` and `\Eq{NSEvals}` (`3DBif.tex:391-443`): `sn_spectrum_iff`,
    `pd_spectrum_iff`, `ns_factor_and_angles`, `ns_converse_angles`,
    `ns_of_unit_nonreal_multiplier`, `codim2_r1_r2_r3_r4_snf`.
  - `\Eq{DoubleEval}` (`3DBif.tex:461-474`): `doubleMultiplier_loci`,
    `matrix_doubleMultiplier_of_factor`.
  - `\Fig{TSPlanes}` (`3DBif.tex:477-486`): `triangle_attracting_and_four_saddle_regions`,
    `exists_sc_mc_region_witnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07855

open Matrix Polynomial
open scoped Matrix

/-! ### Section 2.1: Characteristic Polynomial, Second Trace, Cayley–Hamilton, and Vieta -/

/-- Characteristic polynomial `p_A(λ) = λ ^ 3 - t λ ^ 2 + s λ - d` (`\Eq{CharPoly}`) and the
`3 × 3` Cayley–Hamilton identity `A ^ 3 - t • A ^ 2 + s • A - d • 1 = 0`. -/
theorem charpoly_eq_cubicBif (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly = Polynomial.cubicBifPoly A.trace (A.principalMinorSum 2) A.det ∧
      A ^ 3 - A.trace • A ^ 2 + A.principalMinorSum 2 • A -
        A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
  ⟨A.charpoly_fin_three_eq_cubicBifPoly, A.cayley_hamilton_fin_three⟩

/-- Second-trace identity `s = (t ^ 2 - tr(A ^ 2)) / 2` (`\Eq{tsDfns}`) for any `3 × 3` real
matrix `A`. -/
theorem secondTrace_eq_half_trace_sq_sub (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.principalMinorSum 2 = (A.trace ^ 2 - (A ^ 2).trace) / 2 :=
  A.principalMinorSum_two_eq_half_trace_sq_sub

/-- For an invertible `3 × 3` real matrix `A` (`A.det ≠ 0`), the second trace equals
`A.det * A⁻¹.trace`. -/
theorem secondTrace_eq_det_mul_trace_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det ≠ 0) :
    A.principalMinorSum 2 = A.det * A⁻¹.trace :=
  A.principalMinorSum_two_eq_det_mul_trace_inv hdet.isUnit

/-- Inverse `3 × 3` Cayley–Hamilton identity
`d • A⁻¹ ^ 3 - s • A⁻¹ ^ 2 + t • A⁻¹ - 1 = 0` whenever `A.det ≠ 0`. -/
theorem inv_cayley_hamilton {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : A.det ≠ 0) :
    A.det • A⁻¹ ^ 3 - A.principalMinorSum 2 • A⁻¹ ^ 2 + A.trace • A⁻¹ -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
  A.cayley_hamilton_inv_fin_three hdet.isUnit

/-- Existence of complex multipliers `μ₁, μ₂, μ₃ : ℂ` of `A` satisfying the Vieta symmetric
identities `t = μ₁ + μ₂ + μ₃`, `s = μ₁ μ₂ + μ₁ μ₃ + μ₂ μ₃`, and `d = μ₁ μ₂ μ₃`
(`\Eq{st-EV}`). -/
theorem exists_vieta_multipliers (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ μ₁ μ₂ μ₃ : ℂ,
      A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C μ₁) * (X - C μ₂) * (X - C μ₃) ∧
      (∀ z : ℂ,
        z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔ z = μ₁ ∨ z = μ₂ ∨ z = μ₃) ∧
      (A.trace : ℂ) = μ₁ + μ₂ + μ₃ ∧
      (A.principalMinorSum 2 : ℂ) = μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃ ∧
      (A.det : ℂ) = μ₁ * μ₂ * μ₃ := by
  obtain ⟨μ₁, μ₂, μ₃, hfac⟩ := A.exists_charpoly_roots_fin_three
  obtain ⟨ht, hs, hd⟩ := A.vieta_fin_three hfac
  refine ⟨μ₁, μ₂, μ₃, hfac, fun z ↦ ?_, ht, hs, hd⟩
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    ← Polynomial.eval_map_algebraMap, hfac]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, or_assoc]

/-! ### Section 2.2: Period-`n` Orbit Jacobian and Cyclic Shift Invariance -/

private lemma cubicBifPoly_eq_iff {t₁ s₁ d₁ t₂ s₂ d₂ : ℝ} :
    cubicBifPoly t₁ s₁ d₁ = cubicBifPoly t₂ s₂ d₂ ↔ t₁ = t₂ ∧ s₁ = s₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    rw [cubicBifPoly_def, cubicBifPoly_def] at h
    have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    exact ⟨hc2, hc1, hc0⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma det_orbitJacobianProd_q3d (δ α τ σ a b c : ℝ) (ξ₀ : Fin 3 → ℝ) (n : ℕ) :
    (Dynamics.orbitJacobianProd (q3dMap δ α τ σ a b c) ξ₀ n).det = δ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.orbitJacobianProd_succ, Matrix.det_mul, jacobianMatrix_q3dMap,
      det_q3dJacobian, ih, pow_succ']

/-- Coordinate Jacobian, Fréchet derivative, trace, second trace, and determinant along the
`n`-th iterate of `q3dMap δ α τ σ a b c` at `ξ₀`. -/
theorem q3d_iterate_jacobian (δ α τ σ a b c : ℝ) (ξ₀ : Fin 3 → ℝ) (n : ℕ) :
    let f := q3dMap δ α τ σ a b c
    let Df := Dynamics.jacobianMatrix (f^[n]) ξ₀
    Df = Dynamics.orbitJacobianProd f ξ₀ n ∧
      HasFDerivAt (f^[n]) (Matrix.toLin' Df).toContinuousLinearMap ξ₀ ∧
      Df.trace = (Dynamics.orbitJacobianProd f ξ₀ n).trace ∧
      Df.principalMinorSum 2 = (Df.trace ^ 2 - (Df ^ 2).trace) / 2 ∧
      Df.det = δ ^ n := by
  intro f Df
  have hdiff : ∀ k < n, DifferentiableAt ℝ f (f^[k] ξ₀) := fun k _ ↦
    differentiableAt_q3dMap δ α τ σ a b c (f^[k] ξ₀)
  have hjac : Df = Dynamics.orbitJacobianProd f ξ₀ n :=
    Dynamics.jacobianMatrix_iterate n hdiff
  refine ⟨hjac, ?_, congrArg Matrix.trace hjac, secondTrace_eq_half_trace_sq_sub Df, ?_⟩
  · rw [hjac]
    exact Dynamics.hasFDerivAt_iterate n hdiff
  · rw [hjac]
    exact det_orbitJacobianProd_q3d δ α τ σ a b c ξ₀ n

/-- Cyclic shift invariance along a period-`n` orbit (`0 < n`, `f^[n] ξ₀ = ξ₀`) of `q3dMap`:
the period-`n` Jacobian products at `ξ₀` and `f ξ₀` share characteristic polynomial, complexified
spectrum, trace, second trace, and determinant. -/
theorem q3d_periodic_charpoly_shift {δ α τ σ a b c : ℝ} {ξ₀ : Fin 3 → ℝ} {n : ℕ}
    (hn : 0 < n) (hper : (q3dMap δ α τ σ a b c)^[n] ξ₀ = ξ₀) :
    let f := q3dMap δ α τ σ a b c
    let A₀ := Dynamics.orbitJacobianProd f ξ₀ n
    let A₁ := Dynamics.orbitJacobianProd f (f ξ₀) n
    A₁.charpoly = A₀.charpoly ∧
      Dynamics.jacobianMatrix (f^[n]) (f ξ₀) = A₁ ∧
      Dynamics.jacobianMatrix (f^[n]) ξ₀ = A₀ ∧
      Dynamics.complexifiedSpectrum (Matrix.toLin' A₁) =
        Dynamics.complexifiedSpectrum (Matrix.toLin' A₀) ∧
      A₁.trace = A₀.trace ∧
      A₁.principalMinorSum 2 = A₀.principalMinorSum 2 ∧
      A₁.det = A₀.det := by
  intro f A₀ A₁
  have hchar : A₁.charpoly = A₀.charpoly :=
    Dynamics.charpoly_orbitJacobianProd_shift hn hper
  have hj1 : Dynamics.jacobianMatrix (f^[n]) (f ξ₀) = A₁ :=
    (q3d_iterate_jacobian δ α τ σ a b c (f ξ₀) n).1
  have hj0 : Dynamics.jacobianMatrix (f^[n]) ξ₀ = A₀ :=
    (q3d_iterate_jacobian δ α τ σ a b c ξ₀ n).1
  have hspec : Dynamics.complexifiedSpectrum (Matrix.toLin' A₁) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' A₀) := by
    ext z
    simp only [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
  have hcb : cubicBifPoly A₁.trace (A₁.principalMinorSum 2) A₁.det =
      cubicBifPoly A₀.trace (A₀.principalMinorSum 2) A₀.det := by
    rw [← A₁.charpoly_fin_three_eq_cubicBifPoly, ← A₀.charpoly_fin_three_eq_cubicBifPoly, hchar]
  obtain ⟨htr, hs, hd⟩ := cubicBifPoly_eq_iff.mp hcb
  exact ⟨hchar, hj1, hj0, hspec, htr, hs, hd⟩

/-! ### Section 2.3: Codimension-One and Codimension-Two Bifurcation Loci -/

private lemma norm_exp_ofReal_mul_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp_ofReal_mul_I]

private lemma spectrum_eq_of_charpoly_map_eq_three (A : Matrix (Fin 3) (Fin 3) ℝ)
    {z₁ z₂ z₃ : ℂ}
    (hfac : A.charpoly.map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) * (X - C z₃)) :
    Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {z₁, z₂, z₃} := by
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    ← Polynomial.eval_map_algebraMap, hfac]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

/-- **Saddle–node (`SN`) bifurcation locus** (`\Tbl{Bifurcations}`): `1` is a multiplier of `A`
iff `s = t + d - 1`. -/
theorem sn_spectrum_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔
      A.principalMinorSum 2 = A.trace + A.det - 1 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    A.charpoly_fin_three_eq_cubicBifPoly,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id, Complex.ofReal_eq_zero,
    ← Polynomial.IsRoot.def, cubicBifPoly_isRoot_one_iff]

/-- **Period-doubling (`PD`) bifurcation locus** (`\Tbl{Bifurcations}`): `-1` is a multiplier of
`A` iff `s = -t - d - 1`. -/
theorem pd_spectrum_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (-1 : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔
      A.principalMinorSum 2 = -A.trace - A.det - 1 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    A.charpoly_fin_three_eq_cubicBifPoly,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) from by norm_num, ← Complex.coe_algebraMap,
    Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id, Complex.ofReal_eq_zero,
    ← Polynomial.IsRoot.def, cubicBifPoly_isRoot_neg_one_iff]

/-- **Neimark–Sacker (`NS`) factorization, quadratic multiplier formula `\Eq{NSEvals}`, and
`exp (± 2π i ω)` parameterization**:
1. `p_A(d) = d * (d ^ 2 - t * d + s - 1)`.
2. Along `s = d * (t - d) + 1`, `A.charpoly = (X - C d) * (X ^ 2 - C (t - d) * X + 1)` and the
   spectrum is `{d}` together with the solutions of `(2 * z - (t - d)) ^ 2 = (t - d) ^ 2 - 4`.
3. When `(t, s) = (d + 2 cos(2π ω), 2 d cos(2π ω) + 1)`, `A` lies on the `NS` line and has
   multipliers `d` and `exp (± 2π i ω)` solving `\Eq{NSEvals}`. -/
theorem ns_factor_and_angles (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let t := A.trace
    let s := A.principalMinorSum 2
    let d := A.det
    (A.charpoly.eval d = d * (d ^ 2 - t * d + s - 1)) ∧
    (s = d * (t - d) + 1 →
      A.charpoly = (X - C d) * (X ^ 2 - C (t - d) * X + 1) ∧
      ∀ z : ℂ, z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔
        z = (d : ℂ) ∨
          (2 * z - ((t - d : ℝ) : ℂ)) ^ 2 = ((t - d : ℝ) : ℂ) ^ 2 - 4) ∧
    (∀ ω : ℝ, t = d + 2 * Real.cos (2 * Real.pi * ω) →
      s = 2 * d * Real.cos (2 * Real.pi * ω) + 1 →
      s = d * (t - d) + 1 ∧
      A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (d : ℂ)) * (X - C (Complex.exp (2 * Real.pi * ω * Complex.I))) *
          (X - C (Complex.exp (-2 * Real.pi * ω * Complex.I))) ∧
      Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
        {(d : ℂ), Complex.exp (2 * Real.pi * ω * Complex.I),
          Complex.exp (-2 * Real.pi * ω * Complex.I)} ∧
      ‖Complex.exp (2 * Real.pi * ω * Complex.I)‖ = 1 ∧
      ‖Complex.exp (-2 * Real.pi * ω * Complex.I)‖ = 1 ∧
      (2 * Complex.exp (2 * Real.pi * ω * Complex.I) - ((t - d : ℝ) : ℂ)) ^ 2 =
        ((t - d : ℝ) : ℂ) ^ 2 - 4) := by
  intro t s d
  refine ⟨?_, ?_, ?_⟩
  · rw [A.charpoly_fin_three_eq_cubicBifPoly, eval_cubicBifPoly_det]
  · intro hns
    have hfac : A.charpoly = (X - C d) * (X ^ 2 - C (t - d) * X + 1) := by
      rw [A.charpoly_fin_three_eq_cubicBifPoly]
      exact cubicBifPoly_neimarkSacker_factor hns
    refine ⟨hfac, fun z ↦ ?_⟩
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hfac, map_mul,
      mul_eq_zero, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero]
    rw [map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C, Complex.coe_algebraMap,
      neimarkSacker_quadratic_iff_sq t d z]
  · intro ω ht hs
    have hangle := cubicBifPoly_neimarkSacker_of_angle d ω
    dsimp only at hangle
    have hns : s = d * (t - d) + 1 := by rw [ht, hs]; exact hangle.1
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (d : ℂ)) * (X - C (Complex.exp (2 * Real.pi * ω * Complex.I))) *
          (X - C (Complex.exp (-2 * Real.pi * ω * Complex.I))) := by
      rw [A.charpoly_fin_three_eq_cubicBifPoly]
      change (cubicBifPoly t s d).map (algebraMap ℝ ℂ) = _
      rw [ht, hs]
      exact hangle.2
    have hspec : Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
        {(d : ℂ), Complex.exp (2 * Real.pi * ω * Complex.I),
          Complex.exp (-2 * Real.pi * ω * Complex.I)} :=
      spectrum_eq_of_charpoly_map_eq_three A hmap
    have hn1 : ‖Complex.exp (2 * Real.pi * ω * Complex.I)‖ = 1 := by
      simpa [mul_assoc] using norm_exp_ofReal_mul_I (2 * Real.pi * ω)
    have hn2 : ‖Complex.exp (-2 * Real.pi * ω * Complex.I)‖ = 1 := by
      rw [show (-2 * Real.pi * ω * Complex.I : ℂ) = ((-(2 * Real.pi * ω) : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact norm_exp_ofReal_mul_I (-(2 * Real.pi * ω))
    have hquad : (2 * Complex.exp (2 * Real.pi * ω * Complex.I) - ((t - d : ℝ) : ℂ)) ^ 2 =
        ((t - d : ℝ) : ℂ) ^ 2 - 4 := by
      have hexp : Complex.exp (2 * Real.pi * ω * Complex.I) =
          (Real.cos (2 * Real.pi * ω) : ℂ) + (Real.sin (2 * Real.pi * ω) : ℂ) * Complex.I := by
        simpa [mul_assoc] using Complex.exp_mul_I (2 * Real.pi * ω : ℂ)
      have hscC : (Real.sin (2 * Real.pi * ω) : ℂ) ^ 2 + (Real.cos (2 * Real.pi * ω) : ℂ) ^ 2 =
          1 := by exact_mod_cast Real.sin_sq_add_cos_sq (2 * Real.pi * ω)
      dsimp only [t, d] at ht ⊢
      rw [ht, hexp]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (2 * ((Real.cos (2 * Real.pi * ω) : ℂ) +
              (Real.sin (2 * Real.pi * ω) : ℂ) * Complex.I) -
            ((A.det : ℂ) + 2 * (Real.cos (2 * Real.pi * ω) : ℂ) - A.det)) ^ 2
          = -4 * (Real.sin (2 * Real.pi * ω) : ℂ) ^ 2 := by
            have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination (4 * (Real.sin (2 * Real.pi * ω) : ℂ) ^ 2) * hsq
        _ = ((A.det : ℂ) + 2 * (Real.cos (2 * Real.pi * ω) : ℂ) - A.det) ^ 2 - 4 := by
            linear_combination -4 * hscC
    exact ⟨hns, hmap, hspec, hn1, hn2, hquad⟩

/-- **Converse Neimark–Sacker parameterization**: along the `NS` line `s = d * (t - d) + 1`
with `|t - d| ≤ 2`, there exists `ω ∈ Set.Icc 0 (1 / 2)` (in `Set.Ioo 0 (1 / 2)` when
`|t - d| < 2`) yielding `(t, s) = (d + 2 cos(2π ω), 2 d cos(2π ω) + 1)` and spectrum
`{d, exp (2π i ω), exp (-2π i ω)}`. -/
theorem ns_converse_angles {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hns : A.principalMinorSum 2 = A.det * (A.trace - A.det) + 1)
    (hb : |A.trace - A.det| ≤ 2) :
    ∃ ω ∈ Set.Icc (0 : ℝ) (1 / 2),
      A.trace = A.det + 2 * Real.cos (2 * Real.pi * ω) ∧
      A.principalMinorSum 2 = 2 * A.det * Real.cos (2 * Real.pi * ω) + 1 ∧
      Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
        {(A.det : ℂ), Complex.exp (2 * Real.pi * ω * Complex.I),
          Complex.exp (-2 * Real.pi * ω * Complex.I)} ∧
      ‖Complex.exp (2 * Real.pi * ω * Complex.I)‖ = 1 ∧
      ‖Complex.exp (-2 * Real.pi * ω * Complex.I)‖ = 1 ∧
      (A.det - 2 < A.trace ∧ A.trace < A.det + 2 → ω ∈ Set.Ioo (0 : ℝ) (1 / 2)) := by
  obtain ⟨ω, hω, ht, hs, hoo⟩ := cubicBifPoly_neimarkSacker_exists_angle hns hb
  obtain ⟨_, _, hspec, hn1, hn2, _⟩ := (ns_factor_and_angles A).2.2 ω ht hs
  exact ⟨ω, hω, ht, hs, hspec, hn1, hn2, hoo⟩

private lemma pair_from_three {a b μ₁ μ₂ μ₃ : ℂ} (hne : b ≠ a)
    (ha : a = μ₁ ∨ a = μ₂ ∨ a = μ₃) (hb : b = μ₁ ∨ b = μ₂ ∨ b = μ₃) :
    ∃ l₃ : ℂ, μ₁ + μ₂ + μ₃ = a + b + l₃ ∧
      μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃ = a * b + a * l₃ + b * l₃ ∧
      μ₁ * μ₂ * μ₃ = a * b * l₃ ∧
      ∀ w : ℂ, (w = μ₁ ∨ w = μ₂ ∨ w = μ₃) ↔ (w = l₃ ∨ w = a ∨ w = b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨μ₃, rfl, rfl, rfl, fun w ↦ by tauto⟩
  · exact ⟨μ₂, by ring, by ring, by ring, fun w ↦ by tauto⟩
  · exact ⟨μ₃, by ring, by ring, by ring, fun w ↦ by tauto⟩
  · exact absurd rfl hne
  · exact ⟨μ₁, by ring, by ring, by ring, fun w ↦ by tauto⟩
  · exact ⟨μ₂, by ring, by ring, by ring, fun w ↦ by tauto⟩
  · exact ⟨μ₁, by ring, by ring, by ring, fun w ↦ by tauto⟩
  · exact absurd rfl hne

/-- **Unit-modulus non-real pair implies Neimark–Sacker locus**: whenever `A` has a non-real
multiplier `z` with `‖z‖ = 1` (`z.im ≠ 0`), its conjugate `star z` and `d = A.det` exhaust the
spectrum, `s = d * (t - d) + 1`, and `|t - d| < 2`. -/
theorem ns_of_unit_nonreal_multiplier {A : Matrix (Fin 3) (Fin 3) ℝ} {z : ℂ}
    (hz : z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A)) (hnorm : ‖z‖ = 1)
    (him : z.im ≠ 0) :
    A.principalMinorSum 2 = A.det * (A.trace - A.det) + 1 ∧
      |A.trace - A.det| < 2 ∧
      (A.det : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ∧
      star z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ∧
      Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {(A.det : ℂ), z, star z} := by
  obtain ⟨μ₁, μ₂, μ₃, _, hspec_μ, ht, hs, hd⟩ := exists_vieta_multipliers A
  have hstar_ne : star z ≠ z := by
    intro h
    have him' := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him'
    exact him (by linarith)
  have hstar_mem : star z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) :=
    (Dynamics.complexifiedSpectrum_conj_mem_iff A z).mp hz
  obtain ⟨l₃, h1, h2, h3, hsp⟩ :=
    pair_from_three hstar_ne ((hspec_μ z).mp hz) ((hspec_μ (star z)).mp hstar_mem)
  have ht' : (A.trace : ℂ) = z + star z + l₃ := ht.trans h1
  have hs' : (A.principalMinorSum 2 : ℂ) = z * star z + z * l₃ + star z * l₃ := hs.trans h2
  have hd' : (A.det : ℂ) = z * star z * l₃ := hd.trans h3
  have hsp' : ∀ w : ℂ,
      w ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A) ↔ w = l₃ ∨ w = z ∨ w = star z :=
    fun w ↦ (hspec_μ w).trans (hsp w)
  have hzz : z * star z = 1 := by
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.star_def, Complex.mul_conj, hnsq, Complex.ofReal_one]
  have hl₃ : l₃ = (A.det : ℂ) := by rw [hd', hzz, one_mul]
  have hsum : z + star z = 2 * (z.re : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
        Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im]; ring
    · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
        Complex.re_ofNat, Complex.ofReal_im, Complex.im_ofNat, Complex.ofReal_re]; ring
  have htd : A.trace - A.det = 2 * z.re := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [ht', hl₃, ← hsum]; ring
  have hns : A.principalMinorSum 2 = A.det * (A.trace - A.det) + 1 := by
    apply Complex.ofReal_injective
    rw [htd]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hs', hl₃, hzz, ← hsum]; ring
  have hre_lt : |z.re| < 1 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at hnsq
    have habs_sq : |z.re| ^ 2 < 1 ^ 2 := by
      rw [sq_abs, one_pow]; linarith [sq_pos_of_ne_zero him]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one habs_sq
  have hspec_eq : Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {(A.det : ℂ), z, star z} := by
    ext w; rw [hsp', hl₃]; simp
  exact ⟨hns, by rw [htd, abs_mul, abs_of_pos zero_lt_two]; linarith,
    hspec_eq ▸ Set.mem_insert _ _, hstar_mem, hspec_eq⟩

/-- **Codimension-2 bifurcation loci (`R1`, `R2`, `R3`, `R4`, `SNf`) and line intersections**:
exact `(t, s)` characterizations, polynomial factorizations, complexified spectra for `A`, and the
line intersections `SN ∩ NS` (`= {R1}` for `d ≠ 1`), `PD ∩ NS` (`= {R2}` for `d ≠ -1`), and
`SN ∩ PD = {SNf}`. -/
theorem codim2_r1_r2_r3_r4_snf (A : Matrix (Fin 3) (Fin 3) ℝ) :
    let t := A.trace
    let s := A.principalMinorSum 2
    let d := A.det
    ((t = d + 2 ∧ s = 2 * d + 1 ↔
        A.charpoly = (X - 1) ^ 2 * (X - C d)) ∧
      (t = d + 2 ∧ s = 2 * d + 1 →
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {(1 : ℂ), (d : ℂ)})) ∧
    ((t = d - 2 ∧ s = 1 - 2 * d ↔
        A.charpoly = (X + 1) ^ 2 * (X - C d)) ∧
      (t = d - 2 ∧ s = 1 - 2 * d →
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {(-1 : ℂ), (d : ℂ)})) ∧
    ((t = d - 1 ∧ s = 1 - d ↔
        A.charpoly = (X ^ 2 + X + 1) * (X - C d)) ∧
      (t = d - 1 ∧ s = 1 - d →
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
          {(d : ℂ), Complex.exp (2 * Real.pi * (1 / 3 : ℝ) * Complex.I),
            Complex.exp (-2 * Real.pi * (1 / 3 : ℝ) * Complex.I)})) ∧
    ((t = d ∧ s = 1 ↔ A.charpoly = (X ^ 2 + 1) * (X - C d)) ∧
      (t = d ∧ s = 1 →
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
          {(d : ℂ), Complex.I, -Complex.I})) ∧
    ((t = -d ∧ s = -1 ↔
        A.charpoly = (X - 1) * (X + 1) * (X - C (-d))) ∧
      (t = -d ∧ s = -1 →
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
          {(1 : ℂ), (-1 : ℂ), (-d : ℂ)})) ∧
    (d ≠ 1 → ((s = t + d - 1 ∧ s = d * (t - d) + 1) ↔ (t = d + 2 ∧ s = 2 * d + 1))) ∧
    (d ≠ -1 → ((s = -t - d - 1 ∧ s = d * (t - d) + 1) ↔ (t = d - 2 ∧ s = 1 - 2 * d))) ∧
    ((s = t + d - 1 ∧ s = -t - d - 1) ↔ (t = -d ∧ s = -1)) := by
  intro t s d
  have hc : A.charpoly = cubicBifPoly t s d := A.charpoly_fin_three_eq_cubicBifPoly
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hc]; exact (cubicBifPoly_r1_iff t s d).symm
  · rintro ⟨ht, hs⟩
    have hfac : A.charpoly = (X - 1) ^ 2 * (X - C d) := by
      rw [hc, cubicBifPoly_r1_iff]; exact ⟨ht, hs⟩
    ext z
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hfac]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero]
  · rw [hc]; exact (cubicBifPoly_r2_iff t s d).symm
  · rintro ⟨ht, hs⟩
    have hfac : A.charpoly = (X + 1) ^ 2 * (X - C d) := by
      rw [hc, cubicBifPoly_r2_iff]; exact ⟨ht, hs⟩
    ext z
    rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hfac]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, add_eq_zero_iff_eq_neg, sub_eq_zero]
  · have hpoly : (X ^ 2 + X + 1) * (X - C d : ℝ[X]) =
        cubicBifPoly (d - 1) (1 - d) d := by
      rw [cubicBifPoly_def]; simp only [map_sub, map_one]; ring
    rw [hc, hpoly, cubicBifPoly_eq_iff]
    exact ⟨fun ⟨ht, hs⟩ ↦ ⟨ht, hs, rfl⟩, fun ⟨ht, hs, _⟩ ↦ ⟨ht, hs⟩⟩
  · rintro ⟨ht, hs⟩
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (d : ℂ)) * (X - C (Complex.exp (2 * Real.pi * (1 / 3 : ℝ) * Complex.I))) *
          (X - C (Complex.exp (-2 * Real.pi * (1 / 3 : ℝ) * Complex.I))) := by
      rw [hc, ht, hs]; exact cubicBifPoly_r3 d
    exact spectrum_eq_of_charpoly_map_eq_three A hmap
  · have hpoly : (X ^ 2 + 1) * (X - C d : ℝ[X]) = cubicBifPoly d 1 d := by
      rw [cubicBifPoly_def, map_one]; ring
    rw [hc, hpoly, cubicBifPoly_eq_iff]
    exact ⟨fun ⟨ht, hs⟩ ↦ ⟨ht, hs, rfl⟩, fun ⟨ht, hs, _⟩ ↦ ⟨ht, hs⟩⟩
  · rintro ⟨ht, hs⟩
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (d : ℂ)) * (X - C Complex.I) * (X - C (-Complex.I)) := by
      rw [hc, ht, hs]; exact cubicBifPoly_r4 d
    exact spectrum_eq_of_charpoly_map_eq_three A hmap
  · rw [hc]; exact (cubicBifPoly_snf_iff t s d).symm
  · rintro ⟨ht, hs⟩
    have hfac : A.charpoly = (X - 1) * (X + 1) * (X - C (-d)) := by
      rw [hc, cubicBifPoly_snf_iff]; exact ⟨ht, hs⟩
    have hmap : A.charpoly.map (algebraMap ℝ ℂ) =
        (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) * (X - C (-d : ℂ)) := by
      rw [hfac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.map_C,
        Complex.coe_algebraMap]
      simp only [Complex.ofReal_neg, map_neg, C_1]
      ring
    exact spectrum_eq_of_charpoly_map_eq_three A hmap
  · intro hd1
    refine ⟨fun ⟨hsn, hns⟩ ↦ ?_, fun ⟨ht, hs⟩ ↦ ⟨by linarith, ?_⟩⟩
    · have hmul : (d - 1) * (t - (d + 2)) = 0 := by
        dsimp only [t, s, d] at hsn hns; linear_combination hsn - hns
      have ht : t = d + 2 := by
        linarith [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hd1)]
      exact ⟨ht, by linarith⟩
    · dsimp only [t, s, d] at ht hs ⊢; rw [ht, hs]; ring
  · intro hdm1
    refine ⟨fun ⟨hpd, hns⟩ ↦ ?_, fun ⟨ht, hs⟩ ↦ ⟨by linarith, ?_⟩⟩
    · have hmul : (d + 1) * (t - (d - 2)) = 0 := by
        dsimp only [t, s, d] at hpd hns; linear_combination hpd - hns
      have ht : t = d - 2 := by
        linarith [(mul_eq_zero.mp hmul).resolve_left (fun h ↦ hdm1 (by linarith))]
      exact ⟨ht, by linarith⟩
    · dsimp only [t, s, d] at ht hs ⊢; rw [ht, hs]; ring
  · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Section 2.4: Double-Multiplier Curve -/

/-- **Double-multiplier curve (`\Eq{DoubleEval}`)**: for `r ≠ 0`, `(t(r), s(r)) =
(d / r ^ 2 + 2 r, 2 d / r + r ^ 2)` gives `(X - r) ^ 2 * (X - d / r ^ 2)`, derivatives
`t'(r) = 2 - 2 d / r ^ 3` and `s'(r) = 2 r - 2 d / r ^ 2` vanishing simultaneously iff
`r ^ 3 = d` (at `(3 r, 3 r ^ 2)`), and quadratic tangency to `SN` at `r = 1` (`R1`) and to `PD`
at `r = -1` (`R2`). -/
theorem doubleMultiplier_loci (d : ℝ) :
    let t : ℝ → ℝ := fun r ↦ d / r ^ 2 + 2 * r
    let s : ℝ → ℝ := fun r ↦ 2 * d / r + r ^ 2
    (∀ r : ℝ, r ≠ 0 →
      cubicBifPoly (t r) (s r) d = (X - C r) ^ 2 * (X - C (d / r ^ 2))) ∧
    (∀ r : ℝ, r ≠ 0 →
      HasDerivAt t (2 - 2 * d / r ^ 3) r ∧ HasDerivAt s (2 * r - 2 * d / r ^ 2) r) ∧
    (∀ r : ℝ, r ≠ 0 →
      ((2 - 2 * d / r ^ 3 = 0 ∧ 2 * r - 2 * d / r ^ 2 = 0) ↔ r ^ 3 = d) ∧
      (r ^ 3 = d → t r = 3 * r ∧ s r = 3 * r ^ 2)) ∧
    (t 1 = d + 2 ∧ s 1 = 2 * d + 1 ∧ s 1 = t 1 + d - 1 ∧
      2 - 2 * d / (1 : ℝ) ^ 3 = 2 * 1 - 2 * d / (1 : ℝ) ^ 2 ∧
      ∀ r : ℝ, r ≠ 0 → s r - (t r + d - 1) = (r - 1) ^ 2 * (1 - d / r ^ 2)) ∧
    (t (-1) = d - 2 ∧ s (-1) = 1 - 2 * d ∧ s (-1) = -t (-1) - d - 1 ∧
      2 * (-1) - 2 * d / (-1 : ℝ) ^ 2 = -(2 - 2 * d / (-1 : ℝ) ^ 3) ∧
      ∀ r : ℝ, r ≠ 0 → s r - (-t r - d - 1) = (r + 1) ^ 2 * (1 + d / r ^ 2)) := by
  intro t s
  have hdrv := cubicBifPoly_doubleRoot_deriv d
  dsimp only at hdrv
  refine ⟨fun r hr ↦ cubicBifPoly_doubleRoot_factor hr, hdrv.1, hdrv.2.1,
    ⟨hdrv.2.2.1.1, hdrv.2.2.1.2.1, by dsimp [t, s]; ring, hdrv.2.2.1.2.2, fun r hr ↦ ?_⟩,
    ⟨hdrv.2.2.2.1, hdrv.2.2.2.2.1, by dsimp [t, s]; ring, hdrv.2.2.2.2.2, fun r hr ↦ ?_⟩⟩
  · dsimp [t, s]; field_simp [hr]; ring
  · dsimp [t, s]; field_simp [hr]; ring

/-- Matrix characterization along the double-multiplier curve: if `A.charpoly =
(X - C r) ^ 2 * (X - C l₃)` with `r ≠ 0`, then `l₃ = A.det / r ^ 2`,
`A.trace = A.det / r ^ 2 + 2 * r`, and `A.principalMinorSum 2 = 2 * A.det / r + r ^ 2`. -/
theorem matrix_doubleMultiplier_of_factor {A : Matrix (Fin 3) (Fin 3) ℝ} {r l₃ : ℝ}
    (hr : r ≠ 0) (hfac : A.charpoly = (X - C r) ^ 2 * (X - C l₃)) :
    l₃ = A.det / r ^ 2 ∧
      A.trace = A.det / r ^ 2 + 2 * r ∧
      A.principalMinorSum 2 = 2 * A.det / r + r ^ 2 := by
  have hfac' : A.charpoly.map (algebraMap ℝ ℝ) = (X - C r) * (X - C r) * (X - C l₃) := by
    simpa [Polynomial.map_id, sq] using hfac
  obtain ⟨ht, hs, hd⟩ := A.vieta_fin_three hfac'
  simp only [Algebra.algebraMap_self_apply] at ht hs hd
  have hl : l₃ = A.det / r ^ 2 := by rw [hd]; field_simp [hr]
  refine ⟨hl, ?_, ?_⟩
  · rw [ht, hl]; field_simp [hr]; ring
  · rw [hs, hl]; field_simp [hr]; ring

/-! ### Section 2.5: Stability Triangle and Five-Region Classification -/

/-- **Stability triangle and five-region stability classification (`\Fig{TSPlanes}`)**:
for `0 ≤ A.det < 1`, `Matrix.toLin' A` is discrete-time attracting iff
`(A.trace, A.principalMinorSum 2)` lies inside the open `SN`–`PD`–`NS` triangle (with root
counts `(3S, 0U)`), and is a discrete-time saddle in each of the four outer open regions:
`(1S, 2U)` above `NS`, `(1S, 2U)` in the bottom quadrant, `(2S, 1U)` in the right quadrant,
and `(2S, 1U)` in the left quadrant. -/
theorem triangle_attracting_and_four_saddle_regions (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hd0 : 0 ≤ A.det) (hd1 : A.det < 1) :
    let t := A.trace
    let s := A.principalMinorSum 2
    let d := A.det
    let roots := (A.charpoly.map (algebraMap ℝ ℂ)).roots
    (Dynamics.IsDiscreteAttracting (Matrix.toLin' A) ↔
      t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1) ∧
    (t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1 →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 3 ∧
      roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 0) ∧
    (t + d - 1 < s ∧ -t - d - 1 < s ∧ d * (t - d) + 1 < s →
      Dynamics.IsDiscreteSaddle (Matrix.toLin' A) ∧
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 1 ∧
      roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 2 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (s < t + d - 1 ∧ s < -t - d - 1 →
      Dynamics.IsDiscreteSaddle (Matrix.toLin' A) ∧
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 1 ∧
      roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 2 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (s < t + d - 1 ∧ -t - d - 1 < s →
      Dynamics.IsDiscreteSaddle (Matrix.toLin' A) ∧
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 2 ∧
      roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 1 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (t + d - 1 < s ∧ s < -t - d - 1 →
      Dynamics.IsDiscreteSaddle (Matrix.toLin' A) ∧
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 2 ∧
      roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 1 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) := by
  intro t s d roots
  have hcls := cubicBifPoly_region_counts_of_nonneg_lt_one (t := t) (s := s) hd0 hd1
  have hroots : roots = ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).roots := by
    dsimp [roots, t, s, d]; rw [A.charpoly_fin_three_eq_cubicBifPoly]
  have hd_abs : |d| < 1 := abs_lt.mpr ⟨by linarith, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Dynamics.isDiscreteAttracting_fin_three_iff_triangle]
    exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, hd_abs⟩⟩
  · intro h; rw [hroots]; exact hcls.1 h
  · exact fun h ↦ ⟨Dynamics.isDiscreteSaddle_fin_three_of_regions A hd0 hd1 (Or.inl h),
      hroots ▸ hcls.2.1 h⟩
  · exact fun h ↦ ⟨Dynamics.isDiscreteSaddle_fin_three_of_regions A hd0 hd1
      (Or.inr (Or.inl h)), hroots ▸ hcls.2.2.1 h⟩
  · exact fun h ↦ ⟨Dynamics.isDiscreteSaddle_fin_three_of_regions A hd0 hd1
      (Or.inr (Or.inr (Or.inl h))), hroots ▸ hcls.2.2.2.1 h⟩
  · exact fun h ↦ ⟨Dynamics.isDiscreteSaddle_fin_three_of_regions A hd0 hd1
      (Or.inr (Or.inr (Or.inr h))), hroots ▸ hcls.2.2.2.2 h⟩

private lemma region_witnesses_of_nonneg_lt_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    let mat : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t s ↦ q3dJacobian d t s 0 0 0 0
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (mat 0 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (mat 0 2)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (mat 0 (-3))) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (mat 3 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (mat (-3) 0)) := by
  intro mat
  have htr : ∀ t s : ℝ, (mat t s).trace = t := fun t s ↦ by
    dsimp [mat]; rw [trace_q3dJacobian]; ring
  have hs : ∀ t s : ℝ, (mat t s).principalMinorSum 2 = s := fun t s ↦ by
    dsimp [mat]; rw [principalMinorSum_two_q3dJacobian]; ring
  have hd : ∀ t s : ℝ, (mat t s).det = d := fun t s ↦ by
    dsimp [mat]; exact det_q3dJacobian d t s 0 0 0 0
  have htri (t s : ℝ) := triangle_attracting_and_four_saddle_regions (mat t s)
    (by rw [hd]; exact hd0) (by rw [hd]; exact hd1)
  refine ⟨(htri 0 0).1.mpr (by rw [htr, hs, hd]; constructor <;> [linarith; constructor <;>
      [linarith; nlinarith]]),
    ((htri 0 2).2.2.1 (by rw [htr, hs, hd]; constructor <;> [linarith; constructor <;>
      [linarith; nlinarith]])).1,
    ((htri 0 (-3)).2.2.2.1 (by rw [htr, hs, hd]; constructor <;> linarith)).1,
    ((htri 3 0).2.2.2.2.1 (by rw [htr, hs, hd]; constructor <;> linarith)).1,
    ((htri (-3) 0).2.2.2.2.2 (by rw [htr, hs, hd]; constructor <;> linarith)).1⟩

/-- Concrete five-region stability witnesses for `q3dJacobian` in both study regimes
`(SC)` (`δ = 0.05`) and `(MC)` (`δ = 0.7`), together with distinctness of the triangle
vertices `R1`, `R2`, and `SNf`. -/
theorem exists_sc_mc_region_witnesses :
    (let matSC : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t s ↦
      q3dJacobian (0.05 : ℝ) t s 0 0 0 0
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (matSC 0 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matSC 0 2)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matSC 0 (-3))) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matSC 3 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matSC (-3) 0))) ∧
    (let matMC : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t s ↦
      q3dJacobian (0.7 : ℝ) t s 0 0 0 0
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (matMC 0 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matMC 0 2)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matMC 0 (-3))) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matMC 3 0)) ∧
    Dynamics.IsDiscreteSaddle (Matrix.toLin' (matMC (-3) 0))) ∧
    (∀ d : ℝ, 0 ≤ d → d < 1 →
      (d + 2, 2 * d + 1) ≠ (d - 2, 1 - 2 * d) ∧
      (d + 2, 2 * d + 1) ≠ (-d, -1) ∧
      (d - 2, 1 - 2 * d) ≠ (-d, -1)) := by
  refine ⟨region_witnesses_of_nonneg_lt_one (by norm_num) (by norm_num),
    region_witnesses_of_nonneg_lt_one (by norm_num) (by norm_num), fun d hd0 hd1 ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h1 := congrArg Prod.fst h <;> linarith

end Papers.arxiv_2206_07855

end
