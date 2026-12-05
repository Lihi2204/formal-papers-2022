module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00351.RadiationIntegral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Period-Doubling Bifurcation Analysis and Parametric Constants

This module formalizes the intra-well period-doubling bifurcation analysis and parametric
Mathieu–Hill coefficients from Khasawneh and Daqaq (`arXiv:2202.00351`), verified under standard
Lean axioms.

## Main declarations

- `intraWellRestoring_add`, `hasDerivAt_intraWellRestoring`, `pdCoeffG0`, `pdCoeffG1`,
  `pdCoeffG2`, `pdCoeffG3`, `pdCoeffG4`, `pdCoeffG0_eq_split`,
  `intraWellVariationalCoeff_eq_fourier`: variational linearization and four-harmonic stiffness
  expansion along `intraWellResponse`.
- `pdP0`, `pdP0_eq_add_conj`, `hasDerivAt_pdP0`, `hasDerivAt_pdP0_second`, `pdP0_second_deriv_add`,
  `pdSecularResidual`, `radXi_sqrt`, `radXiBar_sqrt`, `integral_radKernel_mul_deriv_pdP0`,
  `pdP0_mul_cos_two_sqrt`, `pd_order1_rhs_eq`: leading-order harmonic perturbation and order-one
  secular-term extraction.
- `pd_secular_eq_zero_iff_polar`, `polar_steadyState_eq_locus`, `pdStabilityMatrix`,
  `hasDerivAt_rotatingFrame`, `pd_secular_eq_zero_iff_stabilityMatrix`, `trace_pdStabilityMatrix`,
  `det_pdStabilityMatrix`, `IsPeriodDoublingLocus`,
  `det_pdStabilityMatrix_eq_zero_iff_isPeriodDoublingLocus`: polar and rotating-frame Cartesian
  slow-flow reductions and bifurcation locus.
- `charpoly_pdStabilityMatrix`, `charpoly_isRoot_iff_exists_eigenvector`,
  `pdStabilityMatrix_det_pos_iff_real_eigenvalues_neg`,
  `pdStabilityMatrix_complex_eigenvalue_re_neg`,
  `pdStabilityMatrix_det_neg_iff_exists_pos_eigenvalue`,
  `pdStabilityMatrix_det_eq_zero_iff_zero_eigenvalue`, `exists_isPeriodDoublingLocus_iff`,
  `isPeriodDoublingLocus_iff_omega_eq`, `pd_instability_tongue`,
  `pd_instability_tongue_pos_eigenvalue`, `exists_periodDoubling_witness`: eigenvalue
  classification, excitation threshold, instability tongue, and joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2202_00351

/-! ### Exact variational linearization and parametric stiffness constants -/

/-- Exact Taylor expansion of the intra-well restoring force increment around `z` by `p`. -/
theorem intraWellRestoring_add (ω₀ η γ z p : ℝ) :
    ω₀ ^ 2 * (z + p) + η * (z + p) ^ 2 + γ * (z + p) ^ 3 -
        (ω₀ ^ 2 * z + η * z ^ 2 + γ * z ^ 3) =
      (ω₀ ^ 2 + 2 * η * z + 3 * γ * z ^ 2) * p + (η + 3 * γ * z) * p ^ 2 + γ * p ^ 3 := by
  ring

/-- Derivative of the intra-well restoring force `x ↦ ω₀ ^ 2 * x + η * x ^ 2 + γ * x ^ 3`. -/
theorem hasDerivAt_intraWellRestoring (ω₀ η γ z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ω₀ ^ 2 * x + η * x ^ 2 + γ * x ^ 3)
      (ω₀ ^ 2 + 2 * η * z + 3 * γ * z ^ 2) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ω₀ ^ 2 * x) (ω₀ ^ 2) z := by
    simpa using (hasDerivAt_id z).const_mul (ω₀ ^ 2)
  have h2 := ((hasDerivAt_pow 2 z).const_mul η).congr_deriv (by ring : η * (2 * z ^ 1) = 2 * η * z)
  have h3 := ((hasDerivAt_pow 3 z).const_mul γ).congr_deriv
    (by ring : γ * (3 * z ^ 2) = 3 * γ * z ^ 2)
  exact ((h1.add h2).add h3).congr_deriv (by ring)

/-- Mean parametric stiffness `G₀` in the linearized intra-well variational equation. -/
noncomputable def pdCoeffG0 (ω₀ η γ a₀ : ℝ) : ℝ :=
  ω₀ ^ 2 - (η ^ 2 / ω₀ ^ 2) * a₀ ^ 2 + (3 * γ / 2) * a₀ ^ 2 +
    (19 * γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4

/-- Definitional unfolding of `pdCoeffG0`. -/
theorem pdCoeffG0_def (ω₀ η γ a₀ : ℝ) : pdCoeffG0 ω₀ η γ a₀ = ω₀ ^ 2 - (η ^ 2 / ω₀ ^ 2) * a₀ ^ 2 +
    (3 * γ / 2) * a₀ ^ 2 + (19 * γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Evaluation of `pdCoeffG0`. -/
@[simp, grind =] theorem pdCoeffG0_apply (ω₀ η γ a₀ : ℝ) : pdCoeffG0 ω₀ η γ a₀ =
    ω₀ ^ 2 - (η ^ 2 / ω₀ ^ 2) * a₀ ^ 2 + (3 * γ / 2) * a₀ ^ 2 +
      (19 * γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Split form of `pdCoeffG0` displaying the `3 / 4 + 1 / 24 = 19 / 24` quartic decomposition. -/
theorem pdCoeffG0_eq_split (ω₀ η γ a₀ : ℝ) :
    pdCoeffG0 ω₀ η γ a₀ = ω₀ ^ 2 - (η ^ 2 / ω₀ ^ 2) * a₀ ^ 2 + (3 * γ / 2) * a₀ ^ 2 +
      (3 * γ * η ^ 2 / (4 * ω₀ ^ 4)) * a₀ ^ 4 + (γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4 := by
  rw [pdCoeffG0_def]; ring

/-- First-harmonic parametric stiffness coefficient `G₁`. -/
noncomputable def pdCoeffG1 (ω₀ η γ a₀ : ℝ) : ℝ :=
  2 * η * a₀ - (5 * γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3

/-- Definitional unfolding of `pdCoeffG1`. -/
theorem pdCoeffG1_def (ω₀ η γ a₀ : ℝ) :
    pdCoeffG1 ω₀ η γ a₀ = 2 * η * a₀ - (5 * γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3 := by rfl

/-- Evaluation of `pdCoeffG1`. -/
@[simp, grind =] theorem pdCoeffG1_apply (ω₀ η γ a₀ : ℝ) :
    pdCoeffG1 ω₀ η γ a₀ = 2 * η * a₀ - (5 * γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3 := by rfl

/-- Second-harmonic parametric stiffness coefficient `G₂`. -/
noncomputable def pdCoeffG2 (ω₀ η γ a₀ : ℝ) : ℝ :=
  (η ^ 2 / (3 * ω₀ ^ 2)) * a₀ ^ 2 + (3 * γ / 2) * a₀ ^ 2 - (γ * η ^ 2 / (2 * ω₀ ^ 4)) * a₀ ^ 4

/-- Definitional unfolding of `pdCoeffG2`. -/
theorem pdCoeffG2_def (ω₀ η γ a₀ : ℝ) : pdCoeffG2 ω₀ η γ a₀ = (η ^ 2 / (3 * ω₀ ^ 2)) * a₀ ^ 2 +
    (3 * γ / 2) * a₀ ^ 2 - (γ * η ^ 2 / (2 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Evaluation of `pdCoeffG2`. -/
@[simp, grind =] theorem pdCoeffG2_apply (ω₀ η γ a₀ : ℝ) : pdCoeffG2 ω₀ η γ a₀ =
    (η ^ 2 / (3 * ω₀ ^ 2)) * a₀ ^ 2 + (3 * γ / 2) * a₀ ^ 2 -
      (γ * η ^ 2 / (2 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Third-harmonic parametric stiffness coefficient `G₃`. -/
noncomputable def pdCoeffG3 (ω₀ η γ a₀ : ℝ) : ℝ := (γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3

/-- Definitional unfolding of `pdCoeffG3`. -/
theorem pdCoeffG3_def (ω₀ η γ a₀ : ℝ) :
    pdCoeffG3 ω₀ η γ a₀ = (γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3 := by rfl

/-- Evaluation of `pdCoeffG3`. -/
@[simp, grind =] theorem pdCoeffG3_apply (ω₀ η γ a₀ : ℝ) :
    pdCoeffG3 ω₀ η γ a₀ = (γ * η / (2 * ω₀ ^ 2)) * a₀ ^ 3 := by rfl

/-- Fourth-harmonic parametric stiffness coefficient `G₄`. -/
noncomputable def pdCoeffG4 (ω₀ η γ a₀ : ℝ) : ℝ := (γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4

/-- Definitional unfolding of `pdCoeffG4`. -/
theorem pdCoeffG4_def (ω₀ η γ a₀ : ℝ) :
    pdCoeffG4 ω₀ η γ a₀ = (γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Evaluation of `pdCoeffG4`. -/
@[simp, grind =] theorem pdCoeffG4_apply (ω₀ η γ a₀ : ℝ) :
    pdCoeffG4 ω₀ η γ a₀ = (γ * η ^ 2 / (24 * ω₀ ^ 4)) * a₀ ^ 4 := by rfl

/-- Exact four-harmonic cosine expansion of `ω₀ ^ 2 + 2 * η * z + 3 * γ * z ^ 2` along
`intraWellResponse`. -/
theorem intraWellVariationalCoeff_eq_fourier {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (a₀ Ω ψ₀ η γ t : ℝ) :
    let θ := Ω * t - ψ₀; let z := intraWellResponse a₀ Ω ψ₀ η ω₀ t
    ω₀ ^ 2 + 2 * η * z + 3 * γ * z ^ 2 =
      pdCoeffG0 ω₀ η γ a₀ + pdCoeffG1 ω₀ η γ a₀ * Real.cos θ +
        pdCoeffG2 ω₀ η γ a₀ * Real.cos (2 * θ) + pdCoeffG3 ω₀ η γ a₀ * Real.cos (3 * θ) +
        pdCoeffG4 ω₀ η γ a₀ * Real.cos (4 * θ) := by
  intro θ z; dsimp only [z]
  rw [intraWellResponse_apply, pdCoeffG0_def, pdCoeffG1_def, pdCoeffG2_def, pdCoeffG3_def,
    pdCoeffG4_def, show 2 * Ω * t - 2 * ψ₀ = 2 * θ by dsimp [θ]; ring,
    show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ,
    Real.cos_three_mul θ]
  field_simp; ring

/-! ### Order-`ε⁰` harmonic perturbation and order-`ε¹` secular extraction -/

/-- Leading-order harmonic perturbation `p₀(T₀) = 2 Re(Q exp (i √G₀ T₀))`. -/
noncomputable def pdP0 (Q : ℂ) (G₀ T₀ : ℝ) : ℝ :=
  2 * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `pdP0`. -/
theorem pdP0_def (Q : ℂ) (G₀ T₀ : ℝ) :
    pdP0 Q G₀ T₀ = 2 * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `pdP0`. -/
@[simp, grind =] theorem pdP0_apply (Q : ℂ) (G₀ T₀ : ℝ) :
    pdP0 Q G₀ T₀ = 2 * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re := by rfl

private lemma conj_exp_I_ofReal (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Complex-conjugate decomposition `p₀ = Q exp (i √G₀ T₀) + Q̄ exp (-i √G₀ T₀)`. -/
theorem pdP0_eq_add_conj (Q : ℂ) (G₀ T₀ : ℝ) :
    (pdP0 Q G₀ T₀ : ℂ) = Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) +
      starRingEnd ℂ Q * Complex.exp (-Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) := by
  rw [pdP0_def]
  have hconj : starRingEnd ℂ (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) =
      starRingEnd ℂ Q * Complex.exp (-Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) := by
    rw [map_mul, mul_assoc, ← Complex.ofReal_mul, conj_exp_I_ofReal]; push_cast; ring
  simpa [hconj] using
    (Complex.add_conj (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)))).symm

/-- First fast-time derivative of `pdP0 Q G₀` at `T₀`. -/
theorem hasDerivAt_pdP0 (Q : ℂ) (G₀ T₀ : ℝ) :
    HasDerivAt (pdP0 Q G₀) (2 * (Complex.I * (Real.sqrt G₀ : ℂ) * Q *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re) T₀ := by
  rw [show pdP0 Q G₀ = fun s : ℝ ↦
      2 * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (s : ℂ))).re
    from funext (pdP0_def Q G₀)]
  exact hasDerivAt_harmonicComplexRe Q (Real.sqrt G₀) T₀

/-- Evaluation of `deriv (pdP0 Q G₀)` at `T₀`. -/
theorem deriv_pdP0 (Q : ℂ) (G₀ T₀ : ℝ) :
    deriv (pdP0 Q G₀) T₀ = 2 * (Complex.I * (Real.sqrt G₀ : ℂ) * Q *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re :=
  (hasDerivAt_pdP0 Q G₀ T₀).deriv

/-- Second fast-time derivative of `pdP0 Q G₀` at `T₀` for `0 ≤ G₀`. -/
theorem hasDerivAt_pdP0_second {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (Q : ℂ) (T₀ : ℝ) :
    HasDerivAt (deriv (pdP0 Q G₀)) (-G₀ * pdP0 Q G₀ T₀) T₀ := by
  rw [show deriv (pdP0 Q G₀) = fun s : ℝ ↦ 2 * ((Complex.I * (Real.sqrt G₀ : ℂ) * Q) *
    Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (s : ℂ))).re from funext (deriv_pdP0 Q G₀)]
  refine (hasDerivAt_harmonicComplexRe (Complex.I * (Real.sqrt G₀ : ℂ) * Q)
    (Real.sqrt G₀) T₀).congr_deriv ?_
  have hsq : (Real.sqrt G₀ : ℂ) * (Real.sqrt G₀ : ℂ) = (G₀ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hG₀
  have hcoeff : Complex.I * (Real.sqrt G₀ : ℂ) * (Complex.I * (Real.sqrt G₀ : ℂ) * Q) *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) =
      ((-G₀ : ℝ) : ℂ) * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) := by
    calc _ = (Complex.I * Complex.I) * ((Real.sqrt G₀ : ℂ) * (Real.sqrt G₀ : ℂ)) *
              (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) := by ring
      _ = _ := by rw [Complex.I_mul_I, hsq]; push_cast; ring
  rw [hcoeff, Complex.re_ofReal_mul, pdP0_def]; ring

/-- `pdP0 Q G₀` solves `D₀² p₀ + G₀ p₀ = 0` for `0 ≤ G₀`. -/
theorem pdP0_second_deriv_add {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (Q : ℂ) (T₀ : ℝ) :
    deriv (deriv (pdP0 Q G₀)) T₀ + G₀ * pdP0 Q G₀ T₀ = 0 := by
  rw [(hasDerivAt_pdP0_second hG₀ Q T₀).deriv]; ring

/-- Complex secular residual at frequency `√G₀` from the order-one perturbation equation. -/
noncomputable def pdSecularResidual (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ : ℝ) (Q dQ : ℂ) : ℂ :=
  -2 * Complex.I * (Real.sqrt G₀ : ℂ) * dQ -
    (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((ξ₂ : ℂ) + Complex.I * (ξ₂Bar : ℂ)) * Q -
    Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * Q -
    ((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q * Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ))

/-- Definitional unfolding of `pdSecularResidual`. -/
theorem pdSecularResidual_def (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ : ℝ) (Q dQ : ℂ) :
    pdSecularResidual δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ Q dQ =
      -2 * Complex.I * (Real.sqrt G₀ : ℂ) * dQ -
        (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((ξ₂ : ℂ) + Complex.I * (ξ₂Bar : ℂ)) * Q -
        Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * Q -
        ((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q *
          Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) := by rfl

/-- Evaluation of `pdSecularResidual`. -/
@[simp, grind =] theorem pdSecularResidual_apply (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ : ℝ) (Q dQ : ℂ) :
    pdSecularResidual δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ Q dQ =
      -2 * Complex.I * (Real.sqrt G₀ : ℂ) * dQ -
        (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((ξ₂ : ℂ) + Complex.I * (ξ₂Bar : ℂ)) * Q -
        Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * Q -
        ((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q *
          Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) := by rfl

/-- Exact algebraic form of `radXi` evaluated at `ω = √G₀` for `0 ≤ G₀`. -/
theorem radXi_sqrt {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (μ lam₁ lam₂ lam₃ : ℝ) :
    radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀) =
      lam₁ * Real.sqrt G₀ / (μ ^ 2 + G₀) +
        (lam₂ * G₀ * Real.sqrt G₀ + 2 * lam₃ * μ ^ 2 * Real.sqrt G₀) / (4 * μ ^ 4 + G₀ ^ 2) := by
  have hsq : Real.sqrt G₀ ^ 2 = G₀ := Real.sq_sqrt hG₀
  rw [radXi_apply, hsq, show Real.sqrt G₀ ^ 3 = G₀ * Real.sqrt G₀ by rw [pow_succ, hsq],
    show Real.sqrt G₀ ^ 4 = G₀ ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]]; ring

/-- Exact algebraic form of `radXiBar` evaluated at `ω = √G₀` for `0 ≤ G₀`. -/
theorem radXiBar_sqrt {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (μ lam₁ lam₂ lam₃ : ℝ) :
    radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀) =
      lam₁ * μ / (μ ^ 2 + G₀) +
        (lam₂ * (2 * μ ^ 3 + μ * G₀) + lam₃ * (2 * μ ^ 3 - μ * G₀)) / (4 * μ ^ 4 + G₀ ^ 2) := by
  have hsq : Real.sqrt G₀ ^ 2 = G₀ := Real.sq_sqrt hG₀
  rw [radXiBar_apply, hsq, show Real.sqrt G₀ ^ 4 = G₀ ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]]

/-- Exact evaluation of the radiation convolution integral for `pdP0 Q G₀` at frequency `√G₀`. -/
theorem integral_radKernel_mul_deriv_pdP0 {μ : ℝ} (hμ : 0 < μ)
    (lam₁ lam₂ lam₃ G₀ T₀ : ℝ) (Q : ℂ) :
    (∫ τ in (0 : ℝ)..T₀, radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) * deriv (pdP0 Q G₀) τ) =
      2 * ((Real.sqrt G₀ : ℂ) * ((radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀) : ℂ) +
        Complex.I * (radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀) : ℂ)) *
        Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re +
      2 * (Q * radTransient μ lam₁ lam₂ lam₃ (Real.sqrt G₀) T₀).re := by
  rw [show pdP0 Q G₀ = fun s : ℝ ↦
      2 * (Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (s : ℂ))).re
    from funext (pdP0_def Q G₀)]
  exact integral_radKernel_mul_deriv_harmonic hμ lam₁ lam₂ lam₃ (Real.sqrt G₀) T₀ Q

private lemma re_mul_exp_I_ofReal (z : ℂ) (x : ℝ) :
    (z * Complex.exp (Complex.I * (x : ℂ))).re = z.re * Real.cos x - z.im * Real.sin x := by
  rw [show Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I
    by rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]

/-- Exact harmonic coupling identity decomposing `G₁ * pdP0 * cos (2 √G₀ T₀ + σ T₁ - ψ)` into
resonant `exp (i √G₀ T₀)` and non-secular `exp (3 i √G₀ T₀)` terms. -/
theorem pdP0_mul_cos_two_sqrt (G₀ G₁ σ ψ T₀ T₁ : ℝ) (Q : ℂ) :
    G₁ * pdP0 Q G₀ T₀ * Real.cos (2 * Real.sqrt G₀ * T₀ + (σ * T₁ - ψ)) =
      2 * (((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q *
          Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re +
        2 * (((G₁ / 2 : ℝ) : ℂ) * Q *
          Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) *
          Complex.exp (3 * Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re := by
  let r := Real.sqrt G₀ * T₀; let α := σ * T₁ - ψ
  have hr1 : Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ) = Complex.I * (r : ℂ) := by
    dsimp [r]; push_cast; ring
  have hr3 : 3 * Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ) = Complex.I * ((3 * r : ℝ) : ℂ) := by
    dsimp [r]; push_cast; ring
  have ha1 : ((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q *
      Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) * Complex.exp (Complex.I * (r : ℂ)) =
      (((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ Q) * Complex.exp (Complex.I * ((α + r : ℝ) : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; dsimp [α]; push_cast; ring
  have ha3 : ((G₁ / 2 : ℝ) : ℂ) * Q *
      Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((3 * r : ℝ) : ℂ)) =
      (((G₁ / 2 : ℝ) : ℂ) * Q) * Complex.exp (Complex.I * ((α + 3 * r : ℝ) : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; dsimp [α]; push_cast; ring
  rw [pdP0_def, hr1, hr3, ha1, ha3, re_mul_exp_I_ofReal, re_mul_exp_I_ofReal, re_mul_exp_I_ofReal,
    show 2 * Real.sqrt G₀ * T₀ + (σ * T₁ - ψ) = 2 * r + α by dsimp [r, α]; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, zero_mul, sub_zero, add_zero]
  have hcos : Real.cos (α + r) + Real.cos (α + 3 * r) = 2 * Real.cos (2 * r + α) * Real.cos r := by
    rw [show α + r = (2 * r + α) - r by ring, show α + 3 * r = (2 * r + α) + r by ring,
      Real.cos_sub (2 * r + α) r, Real.cos_add (2 * r + α) r]; ring
  have hsin : Real.sin (α + r) - Real.sin (α + 3 * r) = -2 * Real.cos (2 * r + α) * Real.sin r := by
    rw [show α + r = (2 * r + α) - r by ring, show α + 3 * r = (2 * r + α) + r by ring,
      Real.sin_sub (2 * r + α) r, Real.sin_add (2 * r + α) r]; ring
  linear_combination (G₁ * Q.re) * hcos.symm + (G₁ * Q.im) * hsin.symm

/-- Exact decomposition of the order-one right-hand side into `pdSecularResidual`, the decaying
radiation transient, and the non-secular third harmonic. -/
theorem pd_order1_rhs_eq {μ : ℝ} (hμ : 0 < μ)
    (lam₁ lam₂ lam₃ δ₁ δ₂ G₀ G₁ σ ψ T₀ T₁ : ℝ) (Q dQ : ℂ) :
    -2 * (2 * (Complex.I * (Real.sqrt G₀ : ℂ) * dQ *
        Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re) -
      δ₁ * (∫ τ in (0 : ℝ)..T₀,
        radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) * deriv (pdP0 Q G₀) τ) -
      δ₂ * deriv (pdP0 Q G₀) T₀ -
      G₁ * pdP0 Q G₀ T₀ * Real.cos (2 * Real.sqrt G₀ * T₀ + (σ * T₁ - ψ)) =
    2 * (pdSecularResidual δ₁ δ₂ G₀ G₁ σ (radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀))
        (radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀)) ψ T₁ Q dQ *
        Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re -
      2 * δ₁ * (Q * radTransient μ lam₁ lam₂ lam₃ (Real.sqrt G₀) T₀).re -
      2 * (((G₁ / 2 : ℝ) : ℂ) * Q * Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) *
        Complex.exp (3 * Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))).re := by
  rw [integral_radKernel_mul_deriv_pdP0 hμ, deriv_pdP0, pdP0_mul_cos_two_sqrt,
    pdSecularResidual_def]
  have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  have hc1 : -2 * Complex.I * (Real.sqrt G₀ : ℂ) * dQ *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) = ((-2 : ℝ) : ℂ) * (Complex.I *
      (Real.sqrt G₀ : ℂ) * dQ * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) := by
    rw [← h2]; ring
  have hc2 : (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀) : ℂ) +
        Complex.I * (radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀) : ℂ)) * Q *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) = (δ₁ : ℂ) * ((Real.sqrt G₀ : ℂ) *
      ((radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀) : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃
      (Real.sqrt G₀) : ℂ)) * Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) := by ring
  have hc3 : Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * Q *
      Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ)) = (δ₂ : ℂ) * (Complex.I *
      (Real.sqrt G₀ : ℂ) * Q * Complex.exp (Complex.I * (Real.sqrt G₀ : ℂ) * (T₀ : ℂ))) := by ring
  simp only [sub_mul, hc1, hc2, hc3, Complex.sub_re, Complex.re_ofReal_mul]; ring

/-! ### Polar slow-flow modulation equations -/

private lemma pdSecularResidual_mul_exp (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁ b β : ℝ) (A dA : ℂ) :
    pdSecularResidual δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁
        (A * Complex.exp (Complex.I * (β : ℂ)))
        ((dA + Complex.I * (b : ℂ) * A) * Complex.exp (Complex.I * (β : ℂ))) *
      Complex.exp (-Complex.I * (β : ℂ)) =
      ((-2 : ℝ) : ℂ) * Complex.I * (Real.sqrt G₀ : ℂ) * (dA + Complex.I * (b : ℂ) * A) -
        (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((ξ₂ : ℂ) + Complex.I * (ξ₂Bar : ℂ)) * A -
        Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * A -
        ((G₁ / 2 : ℝ) : ℂ) * starRingEnd ℂ A *
          Complex.exp (Complex.I * ((σ * T₁ - ψ - 2 * β : ℝ) : ℂ)) := by
  have hec : Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hecj : starRingEnd ℂ (A * Complex.exp (Complex.I * (β : ℂ))) *
      Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) =
      starRingEnd ℂ A * Complex.exp (Complex.I * ((σ * T₁ - ψ - 2 * β : ℝ) : ℂ)) := by
    rw [map_mul, conj_exp_I_ofReal, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [pdSecularResidual_def]
  calc _ = ((-2 : ℝ) : ℂ) * Complex.I * (Real.sqrt G₀ : ℂ) * (dA + Complex.I * (b : ℂ) * A) *
            (Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) -
          (δ₁ : ℂ) * (Real.sqrt G₀ : ℂ) * ((ξ₂ : ℂ) + Complex.I * (ξ₂Bar : ℂ)) * A *
            (Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) -
          Complex.I * (Real.sqrt G₀ : ℂ) * (δ₂ : ℂ) * A *
            (Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) -
          ((G₁ / 2 : ℝ) : ℂ) * (starRingEnd ℂ (A * Complex.exp (Complex.I * (β : ℂ))) *
            Complex.exp (Complex.I * ((σ * T₁ - ψ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (β : ℂ))) := by push_cast; ring
    _ = _ := by rw [hec, hecj, mul_one, mul_one, mul_one]; ring

/-- Exact equivalence between vanishing of `pdSecularResidual` and the polar slow-flow equations
under `Q = (q / 2) exp (i ν)`, `dQ = (dq / 2 + i q dν / 2) exp (i ν)`, `φ = σ T₁ - ψ - 2 ν`. -/
theorem pd_secular_eq_zero_iff_polar {G₀ : ℝ} (hG₀ : 0 < G₀)
    (δ₁ δ₂ G₁ σ ξ₂ ξ₂Bar ψ T₁ q dq ν dν φ dφ : ℝ)
    (hφ : φ = σ * T₁ - ψ - 2 * ν) (hdφ : dφ = σ - 2 * dν) :
    pdSecularResidual δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁
        (((q / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ)))
        (((dq / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) +
          Complex.I * ((q * dν / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) = 0 ↔
      2 * Real.sqrt G₀ * dq =
          -(δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) * q - (G₁ / 2) * q * Real.sin φ ∧
        Real.sqrt G₀ * q * dφ =
          (Real.sqrt G₀ * σ - δ₁ * Real.sqrt G₀ * ξ₂) * q - (G₁ / 2) * q * Real.cos φ := by
  have hr_ne : Real.sqrt G₀ ≠ 0 := (Real.sqrt_pos.mpr hG₀).ne'
  have hne : Complex.exp (-Complex.I * (ν : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hdq_eq : ((dq / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) +
      Complex.I * ((q * dν / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) =
      (((dq / 2 : ℝ) : ℂ) + Complex.I * (dν : ℂ) * ((q / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (ν : ℂ)) := by push_cast; ring
  have hexpφ : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hdq_eq, ← mul_eq_zero_iff_right hne, pdSecularResidual_mul_exp, ← hφ, Complex.ext_iff,
    hexpφ, Complex.conj_ofReal]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.zero_re,
    Complex.zero_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_sub, zero_add]
  rw [show dν = (σ - dφ) / 2 by linarith]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := congr_arg (· / Real.sqrt G₀) h1; have h2' := congr_arg (· / Real.sqrt G₀) h2
    field_simp at h1' h2'; constructor <;> [linarith; linarith]
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Eliminating `φ` from nontrivial (`q ≠ 0`) steady-state polar equations yields the exact
period-doubling bifurcation locus equation. -/
theorem polar_steadyState_eq_locus {G₀ q : ℝ} (hG₀ : 0 ≤ G₀) (hq : q ≠ 0)
    (δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar φ : ℝ)
    (h1 : 0 = -(δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) * q - (G₁ / 2) * q * Real.sin φ)
    (h2 : 0 = (Real.sqrt G₀ * (Ω - 2 * Real.sqrt G₀) - δ₁ * Real.sqrt G₀ * ξ₂) * q -
      (G₁ / 2) * q * Real.cos φ) :
    (Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
      (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 = G₁ ^ 2 / 4 := by
  have hs := mul_right_cancel₀ hq (by linarith : -(G₁ / 2 * Real.sin φ) * q =
    (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) * q)
  have hc := mul_right_cancel₀ hq (by linarith : (G₁ / 2) * Real.cos φ * q =
    (Real.sqrt G₀ * (Ω - 2 * Real.sqrt G₀) - δ₁ * Real.sqrt G₀ * ξ₂) * q)
  have hsub : Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂ =
      Real.sqrt G₀ * (Ω - 2 * Real.sqrt G₀) - δ₁ * Real.sqrt G₀ * ξ₂ := by
    nlinarith [Real.mul_self_sqrt hG₀]
  calc _ = ((G₁ / 2) * Real.cos φ) ^ 2 + (-(G₁ / 2 * Real.sin φ)) ^ 2 := by rw [hsub, hc, hs]
    _ = (G₁ ^ 2 / 4) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = G₁ ^ 2 / 4 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-! ### Rotating-frame Cartesian stability matrix and period-doubling locus -/

/-- Autonomous `2 × 2` Cartesian stability matrix governing `(u, v)` under the rotating-frame
substitution `Q(T₁) = (u(T₁) + i v(T₁)) exp (i (σ T₁ - ψ) / 2)`. -/
noncomputable def pdStabilityMatrix (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(δ₁ * ξ₂Bar + δ₂) / 2, (σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀);
     -(σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀), -(δ₁ * ξ₂Bar + δ₂) / 2]

/-- Definitional unfolding of `pdStabilityMatrix`. -/
theorem pdStabilityMatrix_def (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar =
      !![-(δ₁ * ξ₂Bar + δ₂) / 2, (σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀);
         -(σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀), -(δ₁ * ξ₂Bar + δ₂) / 2] := by rfl

/-- Entrywise evaluation of `pdStabilityMatrix`. -/
@[simp, grind =] theorem pdStabilityMatrix_apply (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar =
      !![-(δ₁ * ξ₂Bar + δ₂) / 2, (σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀);
         -(σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀), -(δ₁ * ξ₂Bar + δ₂) / 2] := by rfl

/-- Derivative formula for `T₁ ↦ (u(T₁) + i v(T₁)) exp (i (σ T₁ - ψ) / 2)`. -/
theorem hasDerivAt_rotatingFrame {u v : ℝ → ℝ} {du dv σ ψ T₁ : ℝ}
    (hu : HasDerivAt u du T₁) (hv : HasDerivAt v dv T₁) :
    HasDerivAt (fun t ↦ ((u t : ℂ) + Complex.I * (v t : ℂ)) *
        Complex.exp (Complex.I * (((σ * t - ψ) / 2 : ℝ) : ℂ)))
      ((((du : ℂ) + Complex.I * (dv : ℂ)) + Complex.I * ((σ / 2 : ℝ) : ℂ) *
        ((u T₁ : ℂ) + Complex.I * (v T₁ : ℂ))) *
        Complex.exp (Complex.I * (((σ * T₁ - ψ) / 2 : ℝ) : ℂ))) T₁ := by
  have huC : HasDerivAt (fun t ↦ (u t : ℂ)) (du : ℂ) T₁ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T₁ hu
  have hvC : HasDerivAt (fun t ↦ Complex.I * (v t : ℂ)) (Complex.I * (dv : ℂ)) T₁ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T₁ hv).const_mul Complex.I
  have hreal : HasDerivAt (fun t ↦ (σ * t - ψ) / 2) (σ / 2) T₁ := by
    simpa using (((hasDerivAt_id T₁).const_mul σ).sub_const ψ).div_const 2
  have harg : HasDerivAt (fun t ↦ Complex.I * (((σ * t - ψ) / 2 : ℝ) : ℂ))
      (Complex.I * ((σ / 2 : ℝ) : ℂ)) T₁ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T₁ hreal).const_mul Complex.I
  have hexp := ((Complex.hasDerivAt_exp _).scomp T₁ harg).congr_deriv (by rw [smul_eq_mul])
  exact ((huC.add hvC).mul hexp).congr_deriv (by dsimp; ring)

/-- Equivalence between vanishing of `pdSecularResidual` and the autonomous linear ODE
`![du, dv] = pdStabilityMatrix *ᵥ ![u, v]` in rotating Cartesian coordinates. -/
theorem pd_secular_eq_zero_iff_stabilityMatrix {G₀ : ℝ} (hG₀ : 0 < G₀)
    (δ₁ δ₂ G₁ σ ξ₂ ξ₂Bar ψ T₁ u v du dv : ℝ) :
    pdSecularResidual δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar ψ T₁
        (((u : ℂ) + Complex.I * (v : ℂ)) *
          Complex.exp (Complex.I * (((σ * T₁ - ψ) / 2 : ℝ) : ℂ)))
        ((((du : ℂ) + Complex.I * (dv : ℂ)) + Complex.I * ((σ / 2 : ℝ) : ℂ) *
          ((u : ℂ) + Complex.I * (v : ℂ))) *
          Complex.exp (Complex.I * (((σ * T₁ - ψ) / 2 : ℝ) : ℂ))) = 0 ↔
      ![du, dv] = (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).mulVec ![u, v] := by
  have hr_ne : Real.sqrt G₀ ≠ 0 := (Real.sqrt_pos.mpr hG₀).ne'
  have hne : Complex.exp (-Complex.I * (((σ * T₁ - ψ) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [← mul_eq_zero_iff_right hne, pdSecularResidual_mul_exp,
    show σ * T₁ - ψ - 2 * ((σ * T₁ - ψ) / 2) = 0 by ring, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.zero_re,
    Complex.zero_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero,
    mul_one, neg_zero, zero_sub, zero_add]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdStabilityMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Fin.isValue]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by field_simp; linarith, by field_simp; linarith⟩
  · rintro ⟨hdu, hdv⟩
    have hm1 := congr_arg (2 * Real.sqrt G₀ * ·) hdv
    have hm2 := congr_arg (2 * Real.sqrt G₀ * ·) hdu
    field_simp at hm1 hm2; exact ⟨by linarith, by linarith⟩

/-- Trace of the rotating-frame stability matrix `pdStabilityMatrix`. -/
theorem trace_pdStabilityMatrix (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).trace = -(δ₁ * ξ₂Bar + δ₂) := by
  rw [pdStabilityMatrix_def, Matrix.trace_fin_two_of]; ring

/-- Scaled determinant identity `4 G₀ det(pdStabilityMatrix)` for `0 < G₀`. -/
theorem det_pdStabilityMatrix {G₀ : ℝ} (hG₀ : 0 < G₀) (δ₁ δ₂ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    4 * G₀ * (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det =
      (Real.sqrt G₀ * σ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
        (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 - G₁ ^ 2 / 4 := by
  have hr_ne : Real.sqrt G₀ ≠ 0 := (Real.sqrt_pos.mpr hG₀).ne'
  have hfac : (Real.sqrt G₀ * σ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
      (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 - G₁ ^ 2 / 4 =
      Real.sqrt G₀ ^ 2 * ((σ - δ₁ * ξ₂) ^ 2 + (δ₁ * ξ₂Bar + δ₂) ^ 2) - G₁ ^ 2 / 4 := by ring
  rw [pdStabilityMatrix_def, Matrix.det_fin_two_of, hfac, Real.sq_sqrt hG₀.le]
  have hlhs : 4 * G₀ * ((-(δ₁ * ξ₂Bar + δ₂) / 2) * (-(δ₁ * ξ₂Bar + δ₂) / 2) -
      ((σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀)) *
        (-(σ - δ₁ * ξ₂) / 2 + G₁ / (4 * Real.sqrt G₀))) =
      G₀ * ((σ - δ₁ * ξ₂) ^ 2 + (δ₁ * ξ₂Bar + δ₂) ^ 2) -
        G₀ * (G₁ ^ 2 / (4 * Real.sqrt G₀ ^ 2)) := by ring
  rw [hlhs, Real.sq_sqrt hG₀.le]; field_simp

/-- Period-doubling bifurcation locus relating excitation frequency `Ω`, stiffness `G₀`,
parametric excitation `G₁`, and damping parameters. -/
def IsPeriodDoublingLocus (δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar : ℝ) : Prop :=
  (Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
    (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 = G₁ ^ 2 / 4

/-- Definitional unfolding of `IsPeriodDoublingLocus`. -/
theorem isPeriodDoublingLocus_def (δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar : ℝ) :
    IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar =
      ((Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
        (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 = G₁ ^ 2 / 4) := by rfl

/-- Characterization of `IsPeriodDoublingLocus`. -/
@[simp, grind =] theorem isPeriodDoublingLocus_iff (δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar : ℝ) :
    IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar ↔
      (Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
        (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 = G₁ ^ 2 / 4 :=
  Iff.rfl

/-- Vanishing of `det (pdStabilityMatrix ...)` at `σ = Ω - 2 √G₀` is equivalent to
`IsPeriodDoublingLocus` for `0 < G₀`. -/
theorem det_pdStabilityMatrix_eq_zero_iff_isPeriodDoublingLocus {G₀ : ℝ} (hG₀ : 0 < G₀)
    (δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar : ℝ) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).det = 0 ↔
      IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar := by
  rw [isPeriodDoublingLocus_iff]
  have hdet := det_pdStabilityMatrix hG₀ δ₁ δ₂ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar
  rw [show Real.sqrt G₀ * (Ω - 2 * Real.sqrt G₀) - δ₁ * Real.sqrt G₀ * ξ₂ =
      Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂ by nlinarith [Real.mul_self_sqrt hG₀.le]]
    at hdet
  exact ⟨fun h ↦ by rw [h, mul_zero] at hdet; linarith,
    fun h ↦ mul_left_cancel₀ (by positivity : 4 * G₀ ≠ 0) (by rw [mul_zero, hdet, h]; ring)⟩

/-! ### Characteristic polynomial, eigenvalues, and instability tongue -/

/-- Exact quadratic characteristic polynomial of `pdStabilityMatrix`. -/
theorem charpoly_pdStabilityMatrix (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (δ₁ * ξ₂Bar + δ₂) * Polynomial.X +
        Polynomial.C (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det := by
  rw [Matrix.charpoly_fin_two, trace_pdStabilityMatrix, map_neg]; ring

/-- A real scalar `lam` is a root of the characteristic polynomial of a `2 × 2` real matrix `M`
if and only if `M` admits a nonzero real eigenvector with eigenvalue `lam`. -/
theorem charpoly_isRoot_iff_exists_eigenvector (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    M.charpoly.IsRoot lam ↔ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v := by
  have hdet : (M - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 - M.trace * lam + M.det := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]; ring
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

private lemma quad_root_of_det_nonpos {b D : ℝ} (hb : 0 < b) (hD : D ≤ 0) :
    let r := -b / 2 + Real.sqrt ((-b / 2) ^ 2 - D)
    0 ≤ r ∧ (D < 0 → 0 < r) ∧ r ^ 2 + b * r + D = 0 := by
  intro r
  have hsq : Real.sqrt ((-b / 2) ^ 2 - D) ^ 2 = (-b / 2) ^ 2 - D := Real.sq_sqrt (by nlinarith)
  have hle : b / 2 ≤ Real.sqrt ((-b / 2) ^ 2 - D) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ b / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨by dsimp [r]; linarith, fun hlt ↦ ?_, by dsimp [r]; nlinarith [hsq]⟩
  have hlt' : b / 2 < Real.sqrt ((-b / 2) ^ 2 - D) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ b / 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  dsimp [r]; linarith

private lemma pdStabilityMatrix_charpoly_isRoot (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar lam : ℝ) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly.IsRoot lam ↔
      lam ^ 2 + (δ₁ * ξ₂Bar + δ₂) * lam +
        (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det = 0 := by
  rw [Polynomial.IsRoot.def, charpoly_pdStabilityMatrix]; simp

/-- Under `0 < δ₁ * ξ₂Bar + δ₂`, positive determinant holds iff all real eigenvalues are `< 0`. -/
theorem pdStabilityMatrix_det_pos_iff_real_eigenvalues_neg
    {δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ} (hdamp : 0 < δ₁ * ξ₂Bar + δ₂) :
    0 < (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det ↔
      ∀ lam : ℝ, (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly.IsRoot lam → lam < 0 := by
  constructor
  · intro hdet lam hlam; rw [pdStabilityMatrix_charpoly_isRoot] at hlam
    by_contra hle; push Not at hle; nlinarith
  · intro hall; by_contra hle; push Not at hle
    obtain ⟨hnonneg, _, heq⟩ := quad_root_of_det_nonpos hdamp hle
    exact absurd (hall _ ((pdStabilityMatrix_charpoly_isRoot _ _ _ _ _ _ _ _).mpr heq))
      (not_lt_of_ge hnonneg)

/-- Under `0 < δ₁ * ξ₂Bar + δ₂` and positive determinant, every complex eigenvalue has `< 0` real
part (and non-real eigenvalues have real part `-(δ₁ * ξ₂Bar + δ₂) / 2`). -/
theorem pdStabilityMatrix_complex_eigenvalue_re_neg
    {δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ} (hdamp : 0 < δ₁ * ξ₂Bar + δ₂)
    (hdet : 0 < (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det) {z : ℂ}
    (hz : ((pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    z.re < 0 ∧ (z.im ≠ 0 → z.re = -(δ₁ * ξ₂Bar + δ₂) / 2) := by
  rw [Polynomial.IsRoot.def, charpoly_pdStabilityMatrix, Polynomial.eval_map] at hz
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Complex.coe_algebraMap] at hz
  have hre := congr_arg Complex.re hz; have him := congr_arg Complex.im hz
  simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  have him' : z.im * (2 * z.re + (δ₁ * ξ₂Bar + δ₂)) = 0 := by linarith
  by_cases hzim : z.im = 0
  · have hre_neg : z.re < 0 := by
      by_contra hle; push Not at hle; rw [hzim] at hre; nlinarith
    exact ⟨hre_neg, fun h ↦ absurd hzim h⟩
  · have hsum : 2 * z.re + (δ₁ * ξ₂Bar + δ₂) = 0 := (mul_eq_zero.mp him').resolve_left hzim
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- Under `0 < δ₁ * ξ₂Bar + δ₂`, negative determinant holds iff a real eigenvalue `lam > 0`
exists. -/
theorem pdStabilityMatrix_det_neg_iff_exists_pos_eigenvalue
    {δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ} (hdamp : 0 < δ₁ * ξ₂Bar + δ₂) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det < 0 ↔
      ∃ lam : ℝ, 0 < lam ∧ (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly.IsRoot lam := by
  constructor
  · intro hdet; obtain ⟨_, hpos, heq⟩ := quad_root_of_det_nonpos hdamp hdet.le
    exact ⟨_, hpos hdet, (pdStabilityMatrix_charpoly_isRoot _ _ _ _ _ _ _ _).mpr heq⟩
  · rintro ⟨lam, hlam_pos, hlam_root⟩
    rw [pdStabilityMatrix_charpoly_isRoot] at hlam_root; nlinarith

/-- Zero determinant of `pdStabilityMatrix` holds if and only if `0` is an eigenvalue. -/
theorem pdStabilityMatrix_det_eq_zero_iff_zero_eigenvalue (δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar : ℝ) :
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).det = 0 ↔
      (pdStabilityMatrix δ₁ δ₂ G₀ G₁ σ ξ₂ ξ₂Bar).charpoly.IsRoot 0 := by
  rw [Polynomial.IsRoot.def, charpoly_pdStabilityMatrix]; simp

private lemma locus_sq_form {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (δ₁ δ₂ Ω ξ₂ ξ₂Bar : ℝ) :
    (Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂) ^ 2 +
        (δ₁ * Real.sqrt G₀ * ξ₂Bar + δ₂ * Real.sqrt G₀) ^ 2 =
      G₀ * ((Ω - (2 * Real.sqrt G₀ + δ₁ * ξ₂)) ^ 2 + (δ₁ * ξ₂Bar + δ₂) ^ 2) := by
  have hsq : Real.sqrt G₀ ^ 2 = G₀ := Real.sq_sqrt hG₀
  rw [show Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂ =
      Real.sqrt G₀ * (Ω - (2 * Real.sqrt G₀ + δ₁ * ξ₂)) by nlinarith [Real.mul_self_sqrt hG₀],
    mul_pow, hsq]
  calc _ = G₀ * (Ω - (2 * Real.sqrt G₀ + δ₁ * ξ₂)) ^ 2 +
            Real.sqrt G₀ ^ 2 * (δ₁ * ξ₂Bar + δ₂) ^ 2 := by ring
    _ = _ := by rw [hsq]; ring

private lemma abs_damp_sq {G₀ : ℝ} (hG₀ : 0 ≤ G₀) (δ₁ δ₂ ξ₂Bar : ℝ) :
    (2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂|) ^ 2 = 4 * G₀ * (δ₁ * ξ₂Bar + δ₂) ^ 2 := by
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hG₀]; ring

private lemma thr_nonneg_radicand {G₀ : ℝ} (hG₀ : 0 < G₀) {δ₁ δ₂ G₁ ξ₂Bar : ℝ}
    (hthr : 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| ≤ |G₁|) :
    0 ≤ G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2 := by
  have hle := pow_le_pow_left₀ (by positivity) hthr 2
  rw [abs_damp_sq hG₀.le, sq_abs G₁] at hle; rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith

/-- Explicit closed-form tongue boundary frequencies for `IsPeriodDoublingLocus`. -/
theorem isPeriodDoublingLocus_iff_omega_eq {G₀ : ℝ} (hG₀ : 0 < G₀) (δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar : ℝ) :
    IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar ↔
      2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| ≤ |G₁| ∧
        (Ω = 2 * Real.sqrt G₀ + δ₁ * ξ₂ +
            Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) ∨
          Ω = 2 * Real.sqrt G₀ + δ₁ * ξ₂ -
            Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2)) := by
  constructor
  · intro hΩ; rw [isPeriodDoublingLocus_iff, locus_sq_form hG₀.le] at hΩ
    have hthr_sq : (2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂|) ^ 2 ≤ |G₁| ^ 2 := by
      rw [abs_damp_sq hG₀.le, sq_abs G₁]
      nlinarith [sq_nonneg (Ω - (2 * Real.sqrt G₀ + δ₁ * ξ₂))]
    have hthr : 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| ≤ |G₁| := by
      nlinarith [sq_nonneg (2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| - |G₁|), abs_nonneg G₁,
        show (0 : ℝ) ≤ 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| by positivity]
    have hsq_eq : (Ω - (2 * Real.sqrt G₀ + δ₁ * ξ₂)) ^ 2 =
        Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (thr_nonneg_radicand hG₀ hthr)]
      exact mul_left_cancel₀ hG₀.ne' (by field_simp; linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact ⟨hthr, Or.inl (by linarith)⟩
    · exact ⟨hthr, Or.inr (by linarith)⟩
  · rintro ⟨hthr, hΩ | hΩ⟩
    · rw [hΩ, isPeriodDoublingLocus_iff, locus_sq_form hG₀.le,
        show 2 * Real.sqrt G₀ + δ₁ * ξ₂ + Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) -
          (2 * Real.sqrt G₀ + δ₁ * ξ₂) =
          Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) by ring,
        Real.sq_sqrt (thr_nonneg_radicand hG₀ hthr)]
      field_simp; ring
    · rw [hΩ, isPeriodDoublingLocus_iff, locus_sq_form hG₀.le,
        show 2 * Real.sqrt G₀ + δ₁ * ξ₂ - Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) -
          (2 * Real.sqrt G₀ + δ₁ * ξ₂) =
          -Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) by ring,
        neg_sq, Real.sq_sqrt (thr_nonneg_radicand hG₀ hthr)]
      field_simp; ring

/-- Real frequencies `Ω` lie on `IsPeriodDoublingLocus` iff `2 √G₀ |δ₁ ξ₂Bar + δ₂| ≤ |G₁|`. -/
theorem exists_isPeriodDoublingLocus_iff {G₀ : ℝ} (hG₀ : 0 < G₀) (δ₁ δ₂ G₁ ξ₂ ξ₂Bar : ℝ) :
    (∃ Ω : ℝ, IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar) ↔
      2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| ≤ |G₁| := by
  simp_rw [isPeriodDoublingLocus_iff_omega_eq hG₀]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨_, h, Or.inl rfl⟩⟩

/-- Above threshold `2 √G₀ |δ₁ ξ₂Bar + δ₂| < |G₁|`, `det < 0` precisely on the open instability
tongue between the two closed-form boundary frequencies. -/
theorem pd_instability_tongue {G₀ : ℝ} (hG₀ : 0 < G₀) (δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar : ℝ)
    (hthr : 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| < |G₁|) :
    let Ωc := 2 * Real.sqrt G₀ + δ₁ * ξ₂
    let w := Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2)
    (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).det < 0 ↔
      Ωc - w < Ω ∧ Ω < Ωc + w := by
  intro Ωc w
  have hlt := pow_lt_pow_left₀ hthr (by positivity) (n := 2) (by norm_num)
  rw [abs_damp_sq hG₀.le, sq_abs G₁] at hlt
  have hrad : 0 < G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hrad
  have h4det : 4 * G₀ * (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).det =
      G₀ * ((Ω - Ωc) ^ 2 - w ^ 2) := by
    rw [det_pdStabilityMatrix hG₀, show Real.sqrt G₀ * (Ω - 2 * Real.sqrt G₀) -
        δ₁ * Real.sqrt G₀ * ξ₂ = Real.sqrt G₀ * Ω - 2 * G₀ - δ₁ * Real.sqrt G₀ * ξ₂ by
        nlinarith [Real.mul_self_sqrt hG₀.le], locus_sq_form hG₀.le, Real.sq_sqrt hrad.le]
    field_simp; ring
  have hdet_iff : (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).det < 0 ↔
      (Ω - Ωc) ^ 2 < w ^ 2 := by
    rw [← mul_lt_mul_iff_right₀ (show (0 : ℝ) < 4 * G₀ by positivity), mul_zero, h4det]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hdet_iff, sq_lt_sq, abs_of_pos hw_pos, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every frequency strictly inside the instability tongue under positive effective damping admits
a strictly positive real Floquet growth exponent. -/
theorem pd_instability_tongue_pos_eigenvalue {G₀ : ℝ} (hG₀ : 0 < G₀)
    {δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar : ℝ} (hdamp : 0 < δ₁ * ξ₂Bar + δ₂)
    (hthr : 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| < |G₁|)
    (hΩ_lo : 2 * Real.sqrt G₀ + δ₁ * ξ₂ -
      Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2) < Ω)
    (hΩ_hi : Ω < 2 * Real.sqrt G₀ + δ₁ * ξ₂ +
      Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2)) :
    ∃ lam : ℝ, 0 < lam ∧
      (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).charpoly.IsRoot lam :=
  (pdStabilityMatrix_det_neg_iff_exists_pos_eigenvalue hdamp).mp
    ((pd_instability_tongue hG₀ δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar hthr).mpr ⟨hΩ_lo, hΩ_hi⟩)

/-! ### Intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness coupling `pdCoeffG0`, `pdCoeffG1`, `radXi`,
`radXiBar`, `IsPeriodDoublingLocus`, and the period-doubling instability tongue. -/
theorem exists_periodDoubling_witness :
    ∃ ω₀ η γ a₀ δ₁ δ₂ μ lam₁ lam₂ lam₃ Ω Ω' : ℝ,
      0 < ω₀ ∧ 0 < η ∧ 0 < γ ∧ 0 < a₀ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧ 0 < μ ∧
      let G₀ := pdCoeffG0 ω₀ η γ a₀; let G₁ := pdCoeffG1 ω₀ η γ a₀
      let ξ₂ := radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀)
      let ξ₂Bar := radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀)
      0 < G₀ ∧ 0 < δ₁ * ξ₂Bar + δ₂ ∧
      0 < Ω ∧ IsPeriodDoublingLocus δ₁ δ₂ G₀ G₁ Ω ξ₂ ξ₂Bar ∧ 0 < Ω' ∧
      (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω' - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).det < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        (pdStabilityMatrix δ₁ δ₂ G₀ G₁ (Ω' - 2 * Real.sqrt G₀) ξ₂ ξ₂Bar).charpoly.IsRoot lam := by
  let ω₀ : ℝ := 1; let η : ℝ := 3; let γ : ℝ := 1; let a₀ : ℝ := 1 / 5
  let δ₁ : ℝ := 1 / 2; let δ₂ : ℝ := 1 / 10; let μ : ℝ := 4 / 5
  let lam₁ : ℝ := -44 / 100; let lam₂ : ℝ := 62 / 100; let lam₃ : ℝ := 24 / 100
  let G₀ := pdCoeffG0 ω₀ η γ a₀; let G₁ := pdCoeffG1 ω₀ η γ a₀
  let ξ₂ := radXi μ lam₁ lam₂ lam₃ (Real.sqrt G₀)
  let ξ₂Bar := radXiBar μ lam₁ lam₂ lam₃ (Real.sqrt G₀)
  have hG₀_val : G₀ = 3557 / 5000 := by dsimp only [G₀, ω₀, η, γ, a₀]; rw [pdCoeffG0_def]; norm_num
  have hG₁_val : G₁ = 57 / 50 := by dsimp only [G₁, ω₀, η, γ, a₀]; rw [pdCoeffG1_def]; norm_num
  have hG₀_pos : 0 < G₀ := by rw [hG₀_val]; norm_num
  have hdamp : 0 < δ₁ * ξ₂Bar + δ₂ := by
    dsimp only [ξ₂Bar]; rw [radXiBar_sqrt hG₀_pos.le, hG₀_val]
    norm_num [δ₁, δ₂, μ, lam₁, lam₂, lam₃]
  have hthr_sq : 4 * G₀ * (δ₁ * ξ₂Bar + δ₂) ^ 2 < G₁ ^ 2 := by
    dsimp only [ξ₂Bar]; rw [radXiBar_sqrt hG₀_pos.le, hG₀_val, hG₁_val]
    norm_num [δ₁, δ₂, μ, lam₁, lam₂, lam₃]
  have hthr : 2 * Real.sqrt G₀ * |δ₁ * ξ₂Bar + δ₂| < |G₁| := by
    rw [← abs_damp_sq hG₀_pos.le] at hthr_sq
    nlinarith [abs_nonneg G₁, sq_abs G₁,
      mul_nonneg (show (0 : ℝ) ≤ 2 * Real.sqrt G₀ by positivity) (abs_nonneg (δ₁ * ξ₂Bar + δ₂))]
  have hxi_pos : 0 < ξ₂ := by
    dsimp only [ξ₂]
    rw [radXi_sqrt hG₀_pos.le,
      show lam₁ * Real.sqrt G₀ / (μ ^ 2 + G₀) +
          (lam₂ * G₀ * Real.sqrt G₀ + 2 * lam₃ * μ ^ 2 * Real.sqrt G₀) / (4 * μ ^ 4 + G₀ ^ 2) =
          Real.sqrt G₀ *
            (lam₁ / (μ ^ 2 + G₀) + (lam₂ * G₀ + 2 * lam₃ * μ ^ 2) / (4 * μ ^ 4 + G₀ ^ 2)) by ring]
    refine mul_pos (Real.sqrt_pos.mpr hG₀_pos) ?_
    rw [hG₀_val]
    norm_num [μ, lam₁, lam₂, lam₃]
  let w := Real.sqrt (G₁ ^ 2 / (4 * G₀) - (δ₁ * ξ₂Bar + δ₂) ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith)
  let Ω := 2 * Real.sqrt G₀ + δ₁ * ξ₂ + w; let Ω' := 2 * Real.sqrt G₀ + δ₁ * ξ₂
  have hΩ'_pos : 0 < Ω' := by
    have := Real.sqrt_pos.mpr hG₀_pos
    have : (0 : ℝ) < δ₁ := by norm_num [δ₁]
    dsimp only [Ω']; nlinarith
  have hLocus :=
    (isPeriodDoublingLocus_iff_omega_eq hG₀_pos δ₁ δ₂ G₁ Ω ξ₂ ξ₂Bar).mpr ⟨hthr.le, Or.inl rfl⟩
  have hdet_neg := (pd_instability_tongue hG₀_pos δ₁ δ₂ G₁ Ω' ξ₂ ξ₂Bar hthr).mpr
    ⟨by dsimp only [Ω']; linarith, by dsimp only [Ω']; linarith⟩
  obtain ⟨lam, hlam_pos, hlam_root⟩ :=
    (pdStabilityMatrix_det_neg_iff_exists_pos_eigenvalue hdamp).mp hdet_neg
  refine ⟨ω₀, η, γ, a₀, δ₁, δ₂, μ, lam₁, lam₂, lam₃, Ω, Ω', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hG₀_pos, hdamp, by dsimp only [Ω]; linarith, hLocus, hΩ'_pos, hdet_neg, lam, hlam_pos,
    hlam_root⟩
  all_goals norm_num [ω₀, η, γ, a₀, δ₁, δ₂, μ]

end Papers.arxiv_2202_00351
