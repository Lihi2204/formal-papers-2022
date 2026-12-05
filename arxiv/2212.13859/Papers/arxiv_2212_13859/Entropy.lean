module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2212_13859.Model
public import Papers.arxiv_2212_13859.Moments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Limit Reduced Density Matrix and Entanglement Entropy

Formalization of the continuous-limit coin reduced density matrix `ρ_ℤ(t)` and von Neumann
entanglement entropy `S(t)` (base-2 logarithm, Annex Subsections 5.3–5.4, `main.tex:847-980`,
Eq. 852–853, 925, 971) for both the homogeneous `Y-Y` and alternate `X-I` twisted quantum walks of
Nicolas Jolly and Giuseppe Di Molfetta, *Twisted quantum walks, generalised Dirac equation and
Fermion doubling* (`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.reducedDensityMatrix`, `reducedDensityMatrixYY`,
  `reducedDensityMatrixXI`: coin reduced density matrix `ρ_ℤ(t) = Tr_ℤ(|Ψ(t)⟩⟨Ψ(t)|)` (Eq. 853).
- `Papers.arxiv_2212_13859.coherenceYY`, `coherenceXI`: off-diagonal coherence integrals in the
  `σ_y`-eigenbasis.
- `Papers.arxiv_2212_13859.lambdaYYPos`, `lambdaYYNeg`, `lambdaXIPos`, `lambdaXINeg`: exact
  eigenvalues of `ρ_ℤ(t)` in the `Y-Y` and `X-I` continuous limits (repaired Eq. 925 and Eq. 971).

## Main results

- `norm_sq_coherenceYY`, `norm_sq_coherenceXI`: exact closed-form Gaussian coherence integrals.
- `isDensityMatrix_reducedDensityMatrixYY`, `isDensityMatrix_reducedDensityMatrixXI`: certification
  via `Cslib.Quantum.IsDensityMatrix`.
- `vonNeumannEntropy_reducedDensityMatrixYY_eq`, `vonNeumannEntropy_reducedDensityMatrixXI_eq`:
  exact evaluation of `Cslib.Quantum.vonNeumannEntropy` (base-2 log, Eq. 852) in terms of
  `lambdaYYPos` and `lambdaXIPos`.
- `monotoneOn_vonNeumannEntropy_YY`, `monotoneOn_vonNeumannEntropy_XI`,
  `vonNeumannEntropy_YY_zero`, `vonNeumannEntropy_XI_zero`,
  `vonNeumannEntropy_YY_eigenstateYPos`, `vonNeumannEntropy_YY_eigenstateYNeg`,
  `vonNeumannEntropy_XI_eigenstateYPos`, `vonNeumannEntropy_XI_eigenstateYNeg`,
  `tendsto_vonNeumannEntropy_YY`, `tendsto_vonNeumannEntropy_XI`,
  `tendsto_vonNeumannEntropy_YY_blochNorth`, `tendsto_vonNeumannEntropy_YY_blochSouth`,
  `tendsto_vonNeumannEntropy_XI_blochNorth`: monotonicity in `t ≥ 0`, vanishing at `t = 0` and on
  `σ_y` eigenstates, asymptotic limits, and maximal entanglement `S_∞ = 1` on the Bloch poles.
- `entropyYY_literal_eq925_false`, `entropyXI_literal_eq971_false`: public counterexamples
  documenting the basis/coefficient typos in literal Eq. 925 and Eq. 971.
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Filter Matrix MeasureTheory Topology
open scoped ComplexOrder

/-! ### Reduced density matrix `ρ_ℤ(t)` and coherence integrals (Annex 5.3–5.4) -/

/-- Coin reduced density matrix `ρ_ℤ = Tr_ℤ(|Ψ⟩⟨Ψ|)` in momentum space (Annex, Eq. 853):
`(ρ_ℤ)_{ij} = ∫_ℝ Ψ(k)_i conj(Ψ(k)_j) dk`. -/
noncomputable def reducedDensityMatrix (Ψ : ℝ → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∫ k : ℝ, Ψ k i * star (Ψ k j)

/-- Continuous-limit reduced density matrix for the massless homogeneous `Y-Y` walk. -/
noncomputable def reducedDensityMatrixYY (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  reducedDensityMatrix (evolvedStateYY μ σ α₁ θ t ψ₀)

/-- Continuous-limit reduced density matrix for the massless alternate `X-I` walk. -/
noncomputable def reducedDensityMatrixXI (μ σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  reducedDensityMatrix (evolvedStateXI μ σ α₁ θ₁ t ψ₀)

/-- Off-diagonal coherence integral `γ_YY(t) = ∫ |ĝ(k)|² exp(-2 i t ω_YY(k)) dk` in the
`σ_y`-eigenbasis. -/
noncomputable def coherenceYY (σ α₁ θ t : ℝ) : ℂ :=
  ∫ k : ℝ, ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (-2 * I * ((t * (k * (-2 * α₁ + k * Real.sin θ)) : ℝ) : ℂ))

/-- Off-diagonal coherence integral `γ_XI(t) = ∫ |ĝ(k)|² exp(-2 i t ω_XI(k)) dk` in the
`σ_y`-eigenbasis. -/
noncomputable def coherenceXI (σ α₁ θ₁ t : ℝ) : ℂ :=
  ∫ k : ℝ, ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
    Complex.exp (-2 * I * ((t * (-(k * (2 * α₁ + θ₁ / 2))) : ℝ) : ℂ))

private theorem norm_cpow_half_sq {z : ℂ} (hz : z ≠ 0) :
    ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rw [sq, ← norm_mul, ← Complex.cpow_add _ _ hz]
  norm_num

/-- Exact squared modulus of `coherenceYY`:
`|γ_YY(t)|² = exp(-4 α₁² t² / (σ² (1 + t² sin²θ / σ⁴))) / √(1 + t² sin²θ / σ⁴)`. -/
theorem norm_sq_coherenceYY {σ : ℝ} (hσ : 0 < σ) (α₁ θ t : ℝ) :
    ‖coherenceYY σ α₁ θ t‖ ^ 2 =
      Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
        Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set b : ℂ := -(((2 * σ ^ 2 : ℝ) : ℂ) + I * ((2 * t * Real.sin θ : ℝ) : ℂ))
  set c : ℂ := I * ((4 * t * α₁ : ℝ) : ℂ)
  have hb : b.re < 0 := by
    simp only [b, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have : 0 < 2 * σ ^ 2 := by positivity
    linarith
  have hrew : (fun k : ℝ ↦ ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * I * ((t * (k * (-2 * α₁ + k * Real.sin θ)) : ℝ) : ℂ))) =
      fun k : ℝ ↦ ((Real.sqrt (2 * σ ^ 2 / Real.pi) : ℝ) : ℂ) *
        Complex.exp (b * (k : ℂ) ^ 2 + c * (k : ℂ) + 0) := by
    ext k
    rw [norm_sq_gaussianMomentum hσ, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 2
    simp only [b, c, add_zero]
    push_cast; ring
  rw [coherenceYY, hrew, MeasureTheory.integral_const_mul, integral_cexp_quadratic hb c 0]
  have hnegb_ne : -b ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.neg_re, Complex.zero_re] at this
    linarith
  have hdiv_ne : (Real.pi : ℂ) / -b ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpi)) hnegb_ne
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_cpow_half_sq hdiv_ne, Complex.norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity)), Real.sq_sqrt (by positivity),
    abs_of_pos hpi, Complex.norm_exp, ← Real.exp_nat_mul]
  have hnorm_negb : ‖-b‖ = 2 * σ ^ 2 * Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4) := by
    have hnb : -b = ((2 * σ ^ 2 : ℝ) : ℂ) + I * ((2 * t * Real.sin θ : ℝ) : ℂ) := by
      simp [b]
    rw [hnb, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
    symm
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hσ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hre_exp : (0 - c ^ 2 / (4 * b)).re =
      -2 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) := by
    have hc2 : c ^ 2 = -((16 * t ^ 2 * α₁ ^ 2 : ℝ) : ℂ) := by
      simp only [c]; push_cast
      calc (I * (4 * (t : ℂ) * (α₁ : ℂ))) ^ 2
          = I ^ 2 * (16 * (t : ℂ) ^ 2 * (α₁ : ℂ) ^ 2) := by ring
        _ = -(16 * (t : ℂ) ^ 2 * (α₁ : ℂ) ^ 2) := by rw [I_sq]; ring
    have h4b : 4 * b = -(((8 * σ ^ 2 : ℝ) : ℂ) + I * ((8 * t * Real.sin θ : ℝ) : ℂ)) := by
      simp only [b]; push_cast; ring
    rw [zero_sub, hc2, h4b, div_neg, neg_neg, neg_div, Complex.neg_re, Complex.div_re]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
    have hden_pos : 0 < σ ^ 4 + t ^ 2 * Real.sin θ ^ 2 := by positivity
    field_simp [ne_of_gt hσ, ne_of_gt hden_pos]
    ring
  rw [hnorm_negb, hre_exp]
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4) :=
    Real.sqrt_pos.mpr (by positivity)
  have hmul_exp : (2 : ℕ) * (-2 * α₁ ^ 2 * t ^ 2 /
      (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) =
      -4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) := by
    push_cast; ring
  rw [hmul_exp]
  field_simp [ne_of_gt hpi, ne_of_gt hσ, ne_of_gt hsq_pos]

/-- Exact squared modulus of `coherenceXI`:
`|γ_XI(t)|² = exp(-t² (2 α₁ + θ₁ / 2)² / σ²)`. -/
theorem norm_sq_coherenceXI {σ : ℝ} (hσ : 0 < σ) (α₁ θ₁ t : ℝ) :
    ‖coherenceXI σ α₁ θ₁ t‖ ^ 2 =
      Real.exp (-t ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) := by
  have hco : coherenceXI σ α₁ θ₁ t = coherenceYY σ (α₁ + θ₁ / 4) 0 t := by
    rw [coherenceXI, coherenceYY]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    have harg : t * -(k * (2 * α₁ + θ₁ / 2)) =
        t * (k * (-2 * (α₁ + θ₁ / 4) + k * Real.sin 0)) := by
      rw [Real.sin_zero]; ring
    rw [harg]
  rw [hco, norm_sq_coherenceYY hσ, Real.sin_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    add_zero, mul_one, Real.sqrt_one, div_one]
  congr 1
  ring

private theorem conj_unitaryY_reducedDensityMatrix_of_eigenbasis {σ : ℝ} (hσ : 0 < σ)
    (ψ₀ : Fin 2 → ℂ) (ω : ℝ → ℝ) (t : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ k, Ψ k = unitaryY.mulVec
      ![gaussianMomentum 0 σ k * Complex.exp (-I * ((t * ω k : ℝ) : ℂ)) * spinorCoordPos ψ₀,
        gaussianMomentum 0 σ k * Complex.exp (I * ((t * ω k : ℝ) : ℂ)) * spinorCoordNeg ψ₀])
    (hω_meas : Measurable ω) :
    let γ : ℂ := ∫ k : ℝ, ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * I * ((t * ω k : ℝ) : ℂ))
    reducedDensityMatrix Ψ =
      unitaryY *
        Matrix.of
          ![![((‖spinorCoordPos ψ₀‖ ^ 2 : ℝ) : ℂ),
              spinorCoordPos ψ₀ * star (spinorCoordNeg ψ₀) * γ],
            ![star (spinorCoordPos ψ₀ * star (spinorCoordNeg ψ₀) * γ),
              ((‖spinorCoordNeg ψ₀‖ ^ 2 : ℝ) : ℂ)]] *
        unitaryYᴴ := by
  intro γ
  set cp := spinorCoordPos ψ₀
  set cm := spinorCoordNeg ψ₀
  set f0 : ℝ → ℂ := fun k ↦
    gaussianMomentum 0 σ k * Complex.exp (-I * ((t * ω k : ℝ) : ℂ)) * cp
  set f1 : ℝ → ℂ := fun k ↦
    gaussianMomentum 0 σ k * Complex.exp (I * ((t * ω k : ℝ) : ℂ)) * cm
  have hb : 0 < 2 * σ ^ 2 := by positivity
  have hnorm_g : ∀ k : ℝ, ‖gaussianMomentum 0 σ k‖ ^ 2 =
      Real.sqrt (2 * σ ^ 2 / Real.pi) * Real.exp (-(2 * σ ^ 2) * k ^ 2) := fun k ↦ by
    rw [norm_sq_gaussianMomentum hσ]; ring_nf
  have hnorm_phase : ∀ r : ℝ, ‖Complex.exp (I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_nphase : ∀ r : ℝ, ‖Complex.exp (-I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [show -I * (r : ℂ) = ((-r : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_g : Integrable (fun k : ℝ ↦ ‖gaussianMomentum 0 σ k‖ ^ 2) := by
    simp_rw [hnorm_g]; exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hmeas_g : Measurable (gaussianMomentum 0 σ) := measurable_gaussianMomentum 0 σ
  have hmeas_f0 : Measurable f0 := by
    refine (hmeas_g.mul ?_).mul measurable_const
    exact Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul hω_meas)))
  have hmeas_f1 : Measurable f1 := by
    refine (hmeas_g.mul ?_).mul measurable_const
    exact Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul hω_meas)))
  have hmeas_star : Measurable (star : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hint_00 : Integrable (fun k : ℝ ↦ f0 k * star (f0 k)) := by
    refine Integrable.mono' (hint_g.const_mul (‖cp‖ ^ 2))
      (hmeas_f0.mul (hmeas_star.comp hmeas_f0)).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ ?_)
    simp only [f0, norm_mul, RCLike.star_def, Complex.norm_conj, hnorm_nphase, mul_one]
    have : ‖gaussianMomentum 0 σ k‖ * ‖cp‖ * (‖gaussianMomentum 0 σ k‖ * ‖cp‖) =
        ‖cp‖ ^ 2 * ‖gaussianMomentum 0 σ k‖ ^ 2 := by ring
    linarith
  have hint_11 : Integrable (fun k : ℝ ↦ f1 k * star (f1 k)) := by
    refine Integrable.mono' (hint_g.const_mul (‖cm‖ ^ 2))
      (hmeas_f1.mul (hmeas_star.comp hmeas_f1)).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ ?_)
    simp only [f1, norm_mul, RCLike.star_def, Complex.norm_conj, hnorm_phase, mul_one]
    have : ‖gaussianMomentum 0 σ k‖ * ‖cm‖ * (‖gaussianMomentum 0 σ k‖ * ‖cm‖) =
        ‖cm‖ ^ 2 * ‖gaussianMomentum 0 σ k‖ ^ 2 := by ring
    linarith
  have hint_01 : Integrable (fun k : ℝ ↦ f0 k * star (f1 k)) := by
    refine Integrable.mono' (hint_g.const_mul (‖cp‖ * ‖cm‖))
      (hmeas_f0.mul (hmeas_star.comp hmeas_f1)).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ ?_)
    simp only [f0, f1, norm_mul, RCLike.star_def, Complex.norm_conj, hnorm_nphase, hnorm_phase,
      mul_one]
    have : ‖gaussianMomentum 0 σ k‖ * ‖cp‖ * (‖gaussianMomentum 0 σ k‖ * ‖cm‖) =
        ‖cp‖ * ‖cm‖ * ‖gaussianMomentum 0 σ k‖ ^ 2 := by ring
    linarith
  have hint_10 : Integrable (fun k : ℝ ↦ f1 k * star (f0 k)) := by
    refine Integrable.mono' (hint_g.const_mul (‖cm‖ * ‖cp‖))
      (hmeas_f1.mul (hmeas_star.comp hmeas_f0)).aestronglyMeasurable
      (Eventually.of_forall fun k ↦ ?_)
    simp only [f0, f1, norm_mul, RCLike.star_def, Complex.norm_conj, hnorm_nphase, hnorm_phase,
      mul_one]
    have : ‖gaussianMomentum 0 σ k‖ * ‖cm‖ * (‖gaussianMomentum 0 σ k‖ * ‖cp‖) =
        ‖cm‖ * ‖cp‖ * ‖gaussianMomentum 0 σ k‖ ^ 2 := by ring
    linarith
  have hmul_star : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hg_int_c : ∫ k : ℝ, ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h := Complex.ofRealCLM.integral_comp_comm hint_g
    simpa only [Complex.ofRealCLM_apply, integral_norm_sq_gaussianMomentum hσ,
      Complex.ofReal_one] using h
  have h00_val : ∫ k : ℝ, f0 k * star (f0 k) = ((‖cp‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : (fun k : ℝ ↦ f0 k * star (f0 k)) =
        fun k : ℝ ↦ ((‖cp‖ ^ 2 : ℝ) : ℂ) * ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) := by
      ext k
      rw [hmul_star, norm_mul, norm_mul, hnorm_nphase, mul_one, mul_pow, Complex.ofReal_mul]
      ring
    rw [hrew, MeasureTheory.integral_const_mul, hg_int_c, mul_one]
  have h11_val : ∫ k : ℝ, f1 k * star (f1 k) = ((‖cm‖ ^ 2 : ℝ) : ℂ) := by
    have hrew : (fun k : ℝ ↦ f1 k * star (f1 k)) =
        fun k : ℝ ↦ ((‖cm‖ ^ 2 : ℝ) : ℂ) * ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) := by
      ext k
      rw [hmul_star, norm_mul, norm_mul, hnorm_phase, mul_one, mul_pow, Complex.ofReal_mul]
      ring
    rw [hrew, MeasureTheory.integral_const_mul, hg_int_c, mul_one]
  have h01_val : ∫ k : ℝ, f0 k * star (f1 k) = cp * star cm * γ := by
    have hrew : (fun k : ℝ ↦ f0 k * star (f1 k)) =
        fun k : ℝ ↦ (cp * star cm) * (((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * I * ((t * ω k : ℝ) : ℂ))) := by
      ext k
      simp only [f0, f1, RCLike.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal]
      have hg : gaussianMomentum 0 σ k * star (gaussianMomentum 0 σ k) =
          ((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) := hmul_star _
      rw [RCLike.star_def] at hg
      calc gaussianMomentum 0 σ k * Complex.exp (-I * ((t * ω k : ℝ) : ℂ)) * cp *
              (starRingEnd ℂ (gaussianMomentum 0 σ k) *
                Complex.exp (-I * ((t * ω k : ℝ) : ℂ)) * starRingEnd ℂ cm)
          = (cp * starRingEnd ℂ cm) *
              ((gaussianMomentum 0 σ k * starRingEnd ℂ (gaussianMomentum 0 σ k)) *
                (Complex.exp (-I * ((t * ω k : ℝ) : ℂ)) *
                  Complex.exp (-I * ((t * ω k : ℝ) : ℂ)))) := by ring
        _ = (cp * starRingEnd ℂ cm) *
              (((‖gaussianMomentum 0 σ k‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-2 * I * ((t * ω k : ℝ) : ℂ))) := by
            rw [hg, ← Complex.exp_add]; congr 3; ring
    rw [hrew, MeasureTheory.integral_const_mul]
  have h10_val : ∫ k : ℝ, f1 k * star (f0 k) = star (cp * star cm * γ) := by
    have hrew : (fun k : ℝ ↦ f1 k * star (f0 k)) =
        fun k : ℝ ↦ starRingEnd ℂ (f0 k * star (f1 k)) := by
      ext k; simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    rw [hrew, ← h01_val, RCLike.star_def, integral_conj]
  ext i j
  simp only [reducedDensityMatrix, Matrix.of_apply]
  have hpt : (fun k : ℝ ↦ Ψ k i * star (Ψ k j)) =
      fun k : ℝ ↦
        (unitaryY i 0 * star (unitaryY j 0)) * (f0 k * star (f0 k)) +
        (unitaryY i 0 * star (unitaryY j 1)) * (f0 k * star (f1 k)) +
        (unitaryY i 1 * star (unitaryY j 0)) * (f1 k * star (f0 k)) +
        (unitaryY i 1 * star (unitaryY j 1)) * (f1 k * star (f1 k)) := by
    ext k
    rw [hΨ k]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_add, star_mul', f0, f1]
    ring
  have hi0 : Integrable (fun k : ℝ ↦
      (unitaryY i 0 * star (unitaryY j 0)) * (f0 k * star (f0 k))) := hint_00.const_mul _
  have hi1 : Integrable (fun k : ℝ ↦
      (unitaryY i 0 * star (unitaryY j 1)) * (f0 k * star (f1 k))) := hint_01.const_mul _
  have hi2 : Integrable (fun k : ℝ ↦
      (unitaryY i 1 * star (unitaryY j 0)) * (f1 k * star (f0 k))) := hint_10.const_mul _
  have hi3 : Integrable (fun k : ℝ ↦
      (unitaryY i 1 * star (unitaryY j 1)) * (f1 k * star (f1 k))) := hint_11.const_mul _
  have hi01 : Integrable (fun k : ℝ ↦
      (unitaryY i 0 * star (unitaryY j 0)) * (f0 k * star (f0 k)) +
      (unitaryY i 0 * star (unitaryY j 1)) * (f0 k * star (f1 k))) := hi0.add hi1
  have hi012 : Integrable (fun k : ℝ ↦
      (unitaryY i 0 * star (unitaryY j 0)) * (f0 k * star (f0 k)) +
      (unitaryY i 0 * star (unitaryY j 1)) * (f0 k * star (f1 k)) +
      (unitaryY i 1 * star (unitaryY j 0)) * (f1 k * star (f0 k))) := hi01.add hi2
  rw [hpt, MeasureTheory.integral_add hi012 hi3, MeasureTheory.integral_add hi01 hi2,
    MeasureTheory.integral_add hi0 hi1, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, h00_val, h01_val, h10_val, h11_val]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  ring

/-! ### Exact 2×2 density-matrix diagonalization and `Cslib.Quantum.vonNeumannEntropy` -/

private theorem isDensityMatrix_and_vonNeumannEntropy_twoByTwo {p : ℝ} {w : ℂ}
    (hw : ‖w‖ ^ 2 ≤ p * (1 - p)) :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(p : ℂ), w], ![star w, ((1 - p : ℝ) : ℂ)]]
    let r : ℝ := Real.sqrt ((2 * p - 1) ^ 2 + 4 * ‖w‖ ^ 2)
    Cslib.Quantum.IsDensityMatrix M ∧
      Cslib.Quantum.vonNeumannEntropy M = Real.binEntropy ((1 + r) / 2) / Real.log 2 := by
  intro M r
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (2 * p - 1) ^ 2 + 4 * ‖w‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr_le_one : r ≤ 1 := by
    have hsq : r ^ 2 ≤ 1 ^ 2 := by nlinarith
    nlinarith
  set lp : ℝ := (1 + r) / 2
  set lm : ℝ := (1 - r) / 2
  have hlp_nn : 0 ≤ lp := by dsimp only [lp]; linarith
  have hlm_nn : 0 ≤ lm := by dsimp only [lm]; linarith
  have hdiag_dm : Cslib.Quantum.IsDensityMatrix (Matrix.diagonal ![(lp : ℂ), (lm : ℂ)]) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i
      · rw [Complex.le_def]; simpa using hlp_nn
      · rw [Complex.le_def]; simpa using hlm_nn
    · simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Complex.ofReal_add]
      have : lp + lm = 1 := by simp [lp, lm]; ring
      rw [this, Complex.ofReal_one]
  have hdiag_ent : Cslib.Quantum.vonNeumannEntropy (Matrix.diagonal ![(lp : ℂ), (lm : ℂ)]) =
      Real.binEntropy lp / Real.log 2 := by
    have heq : (Matrix.diagonal ![(lp : ℂ), (lm : ℂ)]) =
        Matrix.diagonal (fun i : Fin 2 ↦ ((![lp, lm] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq, Cslib.Quantum.vonNeumannEntropy_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1m : 1 - lp = lm := by simp [lp, lm]; ring
    rw [h1m]
  suffices hU : ∃ V : Matrix (Fin 2) (Fin 2) ℂ,
      V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      M = V * Matrix.diagonal ![(lp : ℂ), (lm : ℂ)] * Vᴴ by
    obtain ⟨V, hV, hM⟩ := hU
    refine ⟨?_, ?_⟩
    · rw [hM]
      exact hdiag_dm.conj_unitary hV
    · rw [hM]
      have hV' : Vᴴ * V = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hV
      rw [Cslib.Quantum.vonNeumannEntropy_conj_isometry hV' hdiag_dm.posSemidef.isHermitian,
        hdiag_ent]
  by_cases hw0 : w = 0
  · have hr_abs : r = |2 * p - 1| := by
      simp only [r, hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    by_cases hge : 0 ≤ 2 * p - 1
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      have hr_eq : r = 2 * p - 1 := by rw [hr_abs, abs_of_nonneg hge]
      have hlp_eq : lp = p := by dsimp only [lp]; linarith
      have hlm_eq : lm = 1 - p := by dsimp only [lm]; linarith
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, hw0, hlp_eq, hlm_eq]
    · refine ⟨sigmaX, ?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_sigmaX.eq,
          sigmaX_mul_self]
      · have hr_eq : r = -(2 * p - 1) := by rw [hr_abs, abs_of_neg (lt_of_not_ge hge)]
        have hlp_eq : lp = 1 - p := by dsimp only [lp]; linarith
        have hlm_eq : lm = p := by dsimp only [lm]; linarith
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, hw0, hlp_eq, hlm_eq, sigmaX_entries, Matrix.mul_apply, Matrix.vecMul,
            dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two]
  · have hwn_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_gt_abs : |2 * p - 1| < r := by
      have h1 : |2 * p - 1| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq]; linarith
      nlinarith [abs_nonneg (2 * p - 1)]
    have hdiff_pos : 0 < lp - p := by
      have h1 : 2 * p - 1 < r := lt_of_le_of_lt (le_abs_self _) hr_gt_abs
      simp only [lp]; linarith
    set d : ℝ := lp - p
    have hd_sq : d ^ 2 + ‖w‖ ^ 2 = r * d := by
      simp only [d, lp]; nlinarith [hr_sq]
    have hN2_pos : 0 < r * d := mul_pos hr_pos hdiff_pos
    set N : ℝ := Real.sqrt (r * d)
    have hN_sq : N ^ 2 = r * d := Real.sq_sqrt (le_of_lt hN2_pos)
    have hinv_sq : (((N⁻¹ : ℝ) : ℂ)) * (((N⁻¹ : ℝ) : ℂ)) = ((r * d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow, hN_sq, Complex.ofReal_inv]
    have hw_star : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hstar_w : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hw_star]
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      (((N⁻¹ : ℝ) : ℂ)) • Matrix.of ![![w, -((d : ℝ) : ℂ)], ![((d : ℝ) : ℂ), star w]]
    have hrd_ne : ((r * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN2_pos)
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      dsimp only [V]
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.sum_univ_two, RCLike.star_def, map_neg, RingHomCompTriple.comp_apply,
          RingHom.id_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
          zero_ne_one, one_ne_zero, not_false_eq_true, Complex.conj_ofReal]
      · have h1 : w * starRingEnd ℂ w + -(d : ℂ) * -(d : ℂ) = ((r * d : ℝ) : ℂ) := by
          rw [← RCLike.star_def, hw_star]; push_cast
          exact_mod_cast (by nlinarith [hd_sq] : ‖w‖ ^ 2 + (-d) * (-d) = r * d)
        rw [h1, inv_mul_cancel₀ hrd_ne]
      · ring
      · ring
      · have h1 : (d : ℂ) * (d : ℂ) + starRingEnd ℂ w * w = ((r * d : ℝ) : ℂ) := by
          rw [← RCLike.star_def, hstar_w]; push_cast
          exact_mod_cast (by nlinarith [hd_sq] : d * d + ‖w‖ ^ 2 = r * d)
        rw [h1, inv_mul_cancel₀ hrd_ne]
    refine ⟨V, hV_unit, ?_⟩
    dsimp only [V]
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two, RCLike.star_def, map_neg,
        RingHomCompTriple.comp_apply, RingHom.id_apply, smul_eq_mul, zero_ne_one, one_ne_zero,
        ite_true, ite_false, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
    · have hnum : (w * (lp : ℂ)) * starRingEnd ℂ w + (-(d : ℂ) * (lm : ℂ)) * -(d : ℂ) =
          ((r * d : ℝ) : ℂ) * (p : ℂ) := by
        calc (w * (lp : ℂ)) * starRingEnd ℂ w + (-(d : ℂ) * (lm : ℂ)) * -(d : ℂ)
            = (lp : ℂ) * (w * star w) + (lm : ℂ) * (d : ℂ) ^ 2 := by rw [RCLike.star_def]; ring
          _ = ((lp * ‖w‖ ^ 2 + lm * d ^ 2 : ℝ) : ℂ) := by rw [hw_star]; push_cast; ring
          _ = ((r * d * p : ℝ) : ℂ) := by
              congr 1; simp only [lp, lm, d]; nlinarith [hr_sq]
          _ = ((r * d : ℝ) : ℂ) * (p : ℂ) := by push_cast; ring
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hrd_ne, one_mul]
    · have hnum : (w * (lp : ℂ)) * (d : ℂ) + (-(d : ℂ) * (lm : ℂ)) * w =
          ((r * d : ℝ) : ℂ) * w := by
        have hdiff_l : (lp : ℂ) - (lm : ℂ) = (r : ℂ) := by
          simp only [lp, lm]; push_cast; ring
        push_cast
        linear_combination (d : ℂ) * w * hdiff_l
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hrd_ne, one_mul]
    · have hnum : ((d : ℂ) * (lp : ℂ)) * starRingEnd ℂ w +
          (starRingEnd ℂ w * (lm : ℂ)) * -(d : ℂ) = ((r * d : ℝ) : ℂ) * starRingEnd ℂ w := by
        have hdiff_l : (lp : ℂ) - (lm : ℂ) = (r : ℂ) := by
          simp only [lp, lm]; push_cast; ring
        push_cast
        linear_combination (d : ℂ) * starRingEnd ℂ w * hdiff_l
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hrd_ne, one_mul]
    · have hnum : ((d : ℂ) * (lp : ℂ)) * (d : ℂ) +
          (starRingEnd ℂ w * (lm : ℂ)) * w = ((r * d : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) := by
        calc ((d : ℂ) * (lp : ℂ)) * (d : ℂ) + (starRingEnd ℂ w * (lm : ℂ)) * w
            = (lp : ℂ) * (d : ℂ) ^ 2 + (lm : ℂ) * (star w * w) := by rw [RCLike.star_def]; ring
          _ = ((lp * d ^ 2 + lm * ‖w‖ ^ 2 : ℝ) : ℂ) := by rw [hstar_w]; push_cast; ring
          _ = ((r * d * (1 - p) : ℝ) : ℂ) := by
              congr 1; simp only [lp, lm, d]; nlinarith [hr_sq]
          _ = ((r * d : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ) := by push_cast; ring
      rw [hnum, ← mul_assoc, inv_mul_cancel₀ hrd_ne, one_mul]

/-- Exact larger eigenvalue `λ_+^{YY}(t)` of the continuous-limit `Y-Y` reduced density matrix
(repaired Annex Eq. 925, valid for all `σ > 0` and all unit spinors `ψ₀`). -/
noncomputable def lambdaYYPos (σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  (1 + Real.sqrt (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
    (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
      (Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
        Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)))) / 2

/-- Exact smaller eigenvalue `λ_-^{YY}(t) = 1 - λ_+^{YY}(t)` of the continuous-limit `Y-Y` reduced
density matrix (repaired Annex Eq. 925). -/
noncomputable def lambdaYYNeg (σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  1 - lambdaYYPos σ α₁ θ t ψ₀

/-- Exact larger eigenvalue `λ_+^{XI}(t)` of the continuous-limit `X-I` reduced density matrix
(repaired Annex Eq. 971, valid for all `σ > 0` and all unit spinors `ψ₀`). -/
noncomputable def lambdaXIPos (σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  (1 + Real.sqrt (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
    (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
      Real.exp (-t ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2))) / 2

/-- Exact smaller eigenvalue `λ_-^{XI}(t) = 1 - λ_+^{XI}(t)` of the continuous-limit `X-I` reduced
density matrix (repaired Annex Eq. 971). -/
noncomputable def lambdaXINeg (σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) : ℝ :=
  1 - lambdaXIPos σ α₁ θ₁ t ψ₀

/-- Algebraic identity showing the parenthetical factor in Annex Eq. 971 equals
`1 - 4 Im(ψ_+⁰ conj(ψ_-⁰))²` for every unit spinor `ψ₀`. -/
theorem xi_eq971_parenthetical_eq {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    1 + 4 * ‖ψ₀ 0‖ ^ 4 - 4 * ‖ψ₀ 0‖ ^ 2 + 4 * (ψ₀ 0 * star (ψ₀ 1)).re ^ 2 =
      1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
  have hnorm_prod : (ψ₀ 0 * star (ψ₀ 1)).re ^ 2 + (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 =
      ‖ψ₀ 0‖ ^ 2 * ‖ψ₀ 1‖ ^ 2 := by
    have h1 : Complex.normSq (ψ₀ 0 * star (ψ₀ 1)) = ‖ψ₀ 0 * star (ψ₀ 1)‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    rw [Complex.normSq_apply, norm_mul, RCLike.star_def, Complex.norm_conj, mul_pow] at h1
    rw [RCLike.star_def]
    linarith
  have hsum : ‖ψ₀ 0‖ ^ 2 + ‖ψ₀ 1‖ ^ 2 = 1 := hψ.norm_sq_add
  nlinarith

private theorem coherenceYY_norm_sq_le_one {σ : ℝ} (hσ : 0 < σ) (α₁ θ t : ℝ) :
    ‖coherenceYY σ α₁ θ t‖ ^ 2 ≤ 1 := by
  rw [norm_sq_coherenceYY hσ]
  have hden : 1 ≤ 1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4 := by
    have : 0 ≤ t ^ 2 * Real.sin θ ^ 2 / σ ^ 4 := by positivity
    linarith
  have hsqrt : 1 ≤ Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4) := by
    simpa using Real.sqrt_le_sqrt hden
  have hexp :
      Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg α₁, sq_nonneg t]) (by positivity)
  exact (div_le_one (by positivity)).mpr (le_trans hexp hsqrt)

private theorem coherenceXI_norm_sq_le_one {σ : ℝ} (hσ : 0 < σ) (α₁ θ₁ t : ℝ) :
    ‖coherenceXI σ α₁ θ₁ t‖ ^ 2 ≤ 1 := by
  rw [norm_sq_coherenceXI hσ, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_nonneg t, sq_nonneg (2 * α₁ + θ₁ / 2)]) (by positivity)

private theorem reducedDensityMatrix_shift_mu (μ : ℝ) (Ψ Ψ0 : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ k, Ψ k = Complex.exp (-I * (k : ℂ) * (μ : ℂ)) • Ψ0 k) :
    reducedDensityMatrix Ψ = reducedDensityMatrix Ψ0 := by
  ext i j
  simp only [reducedDensityMatrix, Matrix.of_apply]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [hΨ k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
  have hphase : Complex.exp (-I * (k : ℂ) * (μ : ℂ)) *
      star (Complex.exp (-I * (k : ℂ) * (μ : ℂ))) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have : -I * (k : ℂ) * (μ : ℂ) + -(-I) * (k : ℂ) * (μ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc Complex.exp (-I * (k : ℂ) * (μ : ℂ)) * Ψ0 k i *
          (star (Complex.exp (-I * (k : ℂ) * (μ : ℂ))) * star (Ψ0 k j))
      = (Complex.exp (-I * (k : ℂ) * (μ : ℂ)) * star (Complex.exp (-I * (k : ℂ) * (μ : ℂ)))) *
          (Ψ0 k i * star (Ψ0 k j)) := by ring
    _ = Ψ0 k i * star (Ψ0 k j) := by rw [hphase, one_mul]

private theorem reducedDensityMatrixYY_indep_mu (μ σ α₁ θ t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    reducedDensityMatrixYY μ σ α₁ θ t ψ₀ = reducedDensityMatrixYY 0 σ α₁ θ t ψ₀ :=
  reducedDensityMatrix_shift_mu μ _ _ (evolvedStateYY_shift_mu μ σ α₁ θ t ψ₀)

private theorem reducedDensityMatrixXI_indep_mu (μ σ α₁ θ₁ t : ℝ) (ψ₀ : Fin 2 → ℂ) :
    reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀ = reducedDensityMatrixXI 0 σ α₁ θ₁ t ψ₀ :=
  reducedDensityMatrix_shift_mu μ _ _ (evolvedStateXI_shift_mu μ σ α₁ θ₁ t ψ₀)

/-- `reducedDensityMatrixYY` is a valid quantum density matrix (`Cslib.Quantum.IsDensityMatrix`)
and its von Neumann entropy (base-2 log, Eq. 852) equals `Real.binEntropy (lambdaYYPos ...) / log 2`
(repaired Annex Eq. 925). -/
theorem isDensityMatrix_and_vonNeumannEntropy_YY {μ σ α₁ θ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.IsDensityMatrix (reducedDensityMatrixYY μ σ α₁ θ t ψ₀) ∧
      Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t ψ₀) =
        Real.binEntropy (lambdaYYPos σ α₁ θ t ψ₀) / Real.log 2 := by
  rw [reducedDensityMatrixYY_indep_mu]
  have hconj := conj_unitaryY_reducedDensityMatrix_of_eigenbasis hσ ψ₀
    (fun k ↦ k * (-2 * α₁ + k * Real.sin θ)) t (evolvedStateYY 0 σ α₁ θ t ψ₀)
    (evolvedStateYY_eq 0 σ α₁ θ t ψ₀) (by fun_prop)
  dsimp only at hconj
  set p : ℝ := ‖spinorCoordPos ψ₀‖ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by
    have hadd : p + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
      rw [spinorCoord_norm_sq_add, hψ.norm_sq_add]
    linarith [sq_nonneg ‖spinorCoordNeg ψ₀‖]
  have h1mp : 1 - p = ‖spinorCoordNeg ψ₀‖ ^ 2 := by
    have hadd : p + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
      rw [spinorCoord_norm_sq_add, hψ.norm_sq_add]
    linarith
  set w : ℂ := spinorCoordPos ψ₀ * star (spinorCoordNeg ψ₀) * coherenceYY σ α₁ θ t
  have hw_norm : ‖w‖ ^ 2 = p * (1 - p) * ‖coherenceYY σ α₁ θ t‖ ^ 2 := by
    simp only [w, p, h1mp, norm_mul, mul_pow, RCLike.star_def, Complex.norm_conj]
  have hw_le : ‖w‖ ^ 2 ≤ p * (1 - p) := by
    rw [hw_norm]
    exact mul_le_of_le_one_right (mul_nonneg hp0 (by linarith))
      (coherenceYY_norm_sq_le_one hσ α₁ θ t)
  obtain ⟨hM_dm, hM_ent⟩ := isDensityMatrix_and_vonNeumannEntropy_twoByTwo hw_le
  have hrho_eq : reducedDensityMatrixYY 0 σ α₁ θ t ψ₀ =
      unitaryY * Matrix.of ![![(p : ℂ), w], ![star w, ((1 - p : ℝ) : ℂ)]] * unitaryYᴴ := by
    rw [reducedDensityMatrixYY, hconj, h1mp]; rfl
  have hr_eq : (1 + Real.sqrt ((2 * p - 1) ^ 2 + 4 * ‖w‖ ^ 2)) / 2 =
      lambdaYYPos σ α₁ θ t ψ₀ := by
    rw [lambdaYYPos, hw_norm, norm_sq_coherenceYY hσ]
    have h2p : (2 * p - 1) ^ 2 = 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
      have hsub := spinorCoord_norm_sq_sub ψ₀
      have h1 : 2 * p - 1 = -(‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2) := by
        simp only [p]; linarith
      rw [h1, hsub]; ring
    have h4p : 4 * (p * (1 - p)) = 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
      rw [h1mp]; simp only [p]
      have h4 := four_mul_spinorCoord_norm_sq_mul hψ
      linarith
    congr 2
    rw [h2p, ← mul_assoc, h4p]
  refine ⟨?_, ?_⟩
  · rw [hrho_eq]
    exact hM_dm.conj_unitary unitaryY_mem_unitaryGroup
  · rw [hrho_eq]
    have hU' : unitaryYᴴ * unitaryY = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp unitaryY_mem_unitaryGroup
    rw [Cslib.Quantum.vonNeumannEntropy_conj_isometry hU' hM_dm.posSemidef.isHermitian,
      hM_ent, hr_eq]

/-- `reducedDensityMatrixYY` satisfies `Cslib.Quantum.IsDensityMatrix`. -/
theorem isDensityMatrix_reducedDensityMatrixYY {μ σ α₁ θ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.IsDensityMatrix (reducedDensityMatrixYY μ σ α₁ θ t ψ₀) :=
  (isDensityMatrix_and_vonNeumannEntropy_YY hσ hψ).1

/-- Exact von Neumann entanglement entropy of `reducedDensityMatrixYY` (repaired Annex Eq. 925). -/
theorem vonNeumannEntropy_reducedDensityMatrixYY_eq {μ σ α₁ θ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t ψ₀) =
      Real.binEntropy (lambdaYYPos σ α₁ θ t ψ₀) / Real.log 2 :=
  (isDensityMatrix_and_vonNeumannEntropy_YY hσ hψ).2

/-- `reducedDensityMatrixXI` is a valid quantum density matrix (`Cslib.Quantum.IsDensityMatrix`)
and its von Neumann entropy (base-2 log, Eq. 852) equals `Real.binEntropy (lambdaXIPos ...) / log 2`
(repaired Annex Eq. 971). -/
theorem isDensityMatrix_and_vonNeumannEntropy_XI {μ σ α₁ θ₁ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.IsDensityMatrix (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀) ∧
      Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀) =
        Real.binEntropy (lambdaXIPos σ α₁ θ₁ t ψ₀) / Real.log 2 := by
  rw [reducedDensityMatrixXI_indep_mu]
  have hconj := conj_unitaryY_reducedDensityMatrix_of_eigenbasis hσ ψ₀
    (fun k ↦ -(k * (2 * α₁ + θ₁ / 2))) t (evolvedStateXI 0 σ α₁ θ₁ t ψ₀)
    (evolvedStateXI_eq 0 σ α₁ θ₁ t ψ₀) (by fun_prop)
  dsimp only at hconj
  set p : ℝ := ‖spinorCoordPos ψ₀‖ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by
    have hadd : p + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
      rw [spinorCoord_norm_sq_add, hψ.norm_sq_add]
    linarith [sq_nonneg ‖spinorCoordNeg ψ₀‖]
  have h1mp : 1 - p = ‖spinorCoordNeg ψ₀‖ ^ 2 := by
    have hadd : p + ‖spinorCoordNeg ψ₀‖ ^ 2 = 1 := by
      rw [spinorCoord_norm_sq_add, hψ.norm_sq_add]
    linarith
  set w : ℂ := spinorCoordPos ψ₀ * star (spinorCoordNeg ψ₀) * coherenceXI σ α₁ θ₁ t
  have hw_norm : ‖w‖ ^ 2 = p * (1 - p) * ‖coherenceXI σ α₁ θ₁ t‖ ^ 2 := by
    simp only [w, p, h1mp, norm_mul, mul_pow, RCLike.star_def, Complex.norm_conj]
  have hw_le : ‖w‖ ^ 2 ≤ p * (1 - p) := by
    rw [hw_norm]
    exact mul_le_of_le_one_right (mul_nonneg hp0 (by linarith))
      (coherenceXI_norm_sq_le_one hσ α₁ θ₁ t)
  obtain ⟨hM_dm, hM_ent⟩ := isDensityMatrix_and_vonNeumannEntropy_twoByTwo hw_le
  have hrho_eq : reducedDensityMatrixXI 0 σ α₁ θ₁ t ψ₀ =
      unitaryY * Matrix.of ![![(p : ℂ), w], ![star w, ((1 - p : ℝ) : ℂ)]] * unitaryYᴴ := by
    rw [reducedDensityMatrixXI, hconj, h1mp]; rfl
  have hr_eq : (1 + Real.sqrt ((2 * p - 1) ^ 2 + 4 * ‖w‖ ^ 2)) / 2 =
      lambdaXIPos σ α₁ θ₁ t ψ₀ := by
    rw [lambdaXIPos, hw_norm, norm_sq_coherenceXI hσ]
    have h2p : (2 * p - 1) ^ 2 = 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
      have hsub := spinorCoord_norm_sq_sub ψ₀
      have h1 : 2 * p - 1 = -(‖spinorCoordNeg ψ₀‖ ^ 2 - ‖spinorCoordPos ψ₀‖ ^ 2) := by
        simp only [p]; linarith
      rw [h1, hsub]; ring
    have h4p : 4 * (p * (1 - p)) = 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
      rw [h1mp]; simp only [p]
      have h4 := four_mul_spinorCoord_norm_sq_mul hψ
      linarith
    congr 2
    rw [h2p, ← mul_assoc, h4p]
  refine ⟨?_, ?_⟩
  · rw [hrho_eq]
    exact hM_dm.conj_unitary unitaryY_mem_unitaryGroup
  · rw [hrho_eq]
    have hU' : unitaryYᴴ * unitaryY = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp unitaryY_mem_unitaryGroup
    rw [Cslib.Quantum.vonNeumannEntropy_conj_isometry hU' hM_dm.posSemidef.isHermitian,
      hM_ent, hr_eq]

/-- `reducedDensityMatrixXI` satisfies `Cslib.Quantum.IsDensityMatrix`. -/
theorem isDensityMatrix_reducedDensityMatrixXI {μ σ α₁ θ₁ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.IsDensityMatrix (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀) :=
  (isDensityMatrix_and_vonNeumannEntropy_XI hσ hψ).1

/-- Exact von Neumann entanglement entropy of `reducedDensityMatrixXI` (repaired Annex Eq. 971). -/
theorem vonNeumannEntropy_reducedDensityMatrixXI_eq {μ σ α₁ θ₁ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀) =
      Real.binEntropy (lambdaXIPos σ α₁ θ₁ t ψ₀) / Real.log 2 :=
  (isDensityMatrix_and_vonNeumannEntropy_XI hσ hψ).2

/-! ### Monotonicity, eigenstate vanishing, Bloch-pole maxima, and asymptotic limits -/

private theorem lambdaYYPos_mem_Icc {σ α₁ θ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    lambdaYYPos σ α₁ θ t ψ₀ ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
  have hle1 : ‖coherenceYY σ α₁ θ t‖ ^ 2 ≤ 1 := coherenceYY_norm_sq_le_one hσ α₁ θ t
  rw [norm_sq_coherenceYY hσ] at hle1
  have him := abs_im_spinor_le_half hψ
  have h1m : 0 ≤ 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
    nlinarith [sq_abs (ψ₀ 0 * star (ψ₀ 1)).im, abs_nonneg (ψ₀ 0 * star (ψ₀ 1)).im]
  have hrad_le : 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
      (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
        (Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
          Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) ≤ 1 := by
    nlinarith
  have hsq_le := Real.sqrt_le_sqrt hrad_le
  rw [Real.sqrt_one] at hsq_le
  refine ⟨?_, ?_⟩
  · simp only [lambdaYYPos]
    linarith [Real.sqrt_nonneg (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
      (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
        (Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
          Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)))]
  · simp only [lambdaYYPos]; linarith

private theorem lambdaXIPos_mem_Icc {σ α₁ θ₁ t : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    lambdaXIPos σ α₁ θ₁ t ψ₀ ∈ Set.Icc (2⁻¹ : ℝ) 1 := by
  have hle1 : ‖coherenceXI σ α₁ θ₁ t‖ ^ 2 ≤ 1 := coherenceXI_norm_sq_le_one hσ α₁ θ₁ t
  rw [norm_sq_coherenceXI hσ] at hle1
  have him := abs_im_spinor_le_half hψ
  have h1m : 0 ≤ 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
    nlinarith [sq_abs (ψ₀ 0 * star (ψ₀ 1)).im, abs_nonneg (ψ₀ 0 * star (ψ₀ 1)).im]
  have hrad_le : 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
      (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
        Real.exp (-t ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) ≤ 1 := by
    nlinarith
  have hsq_le := Real.sqrt_le_sqrt hrad_le
  rw [Real.sqrt_one] at hsq_le
  refine ⟨?_, ?_⟩
  · simp only [lambdaXIPos]
    linarith [Real.sqrt_nonneg (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
      (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
        Real.exp (-t ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2))]
  · simp only [lambdaXIPos]; linarith

/-- Monotonicity of continuous-limit entanglement entropy in `t ≥ 0` for the `Y-Y` walk
(Annex, line 927). -/
theorem monotoneOn_vonNeumannEntropy_YY {μ σ α₁ θ : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    MonotoneOn (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t ψ₀))
      (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [vonNeumannEntropy_reducedDensityMatrixYY_eq hσ hψ,
    vonNeumannEntropy_reducedDensityMatrixYY_eq hσ hψ]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
  apply Real.binEntropy_strictAntiOn.antitoneOn (lambdaYYPos_mem_Icc hσ hψ)
    (lambdaYYPos_mem_Icc hσ hψ)
  simp only [lambdaYYPos]
  have hu : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [Set.mem_Ici.mp ht₁, Set.mem_Ici.mp ht₂]
  set B : ℝ := Real.sin θ ^ 2 / σ ^ 4
  have hB : 0 ≤ B := by positivity
  have h1B1 : 0 < 1 + t₁ ^ 2 * B := by positivity
  have h1B2 : 0 < 1 + t₂ ^ 2 * B := by positivity
  have hfrac : t₁ ^ 2 / (1 + t₁ ^ 2 * B) ≤ t₂ ^ 2 / (1 + t₂ ^ 2 * B) := by
    rw [div_le_div_iff₀ h1B1 h1B2]
    nlinarith
  have hexp_arg :
      -4 * α₁ ^ 2 * t₂ ^ 2 / (σ ^ 2 * (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) ≤
      -4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) := by
    have hrew1 : -4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) =
        -(4 * α₁ ^ 2 / σ ^ 2) * (t₁ ^ 2 / (1 + t₁ ^ 2 * B)) := by
      have hden1 : 1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4 ≠ 0 := by positivity
      simp only [B]
      field_simp [ne_of_gt hσ, ne_of_gt h1B1, hden1]
    have hrew2 : -4 * α₁ ^ 2 * t₂ ^ 2 / (σ ^ 2 * (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) =
        -(4 * α₁ ^ 2 / σ ^ 2) * (t₂ ^ 2 / (1 + t₂ ^ 2 * B)) := by
      have hden2 : 1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4 ≠ 0 := by positivity
      simp only [B]
      field_simp [ne_of_gt hσ, ne_of_gt h1B2, hden2]
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonpos_left hfrac (neg_nonpos.mpr (by positivity))
  have hexp_le :
      Real.exp (-4 * α₁ ^ 2 * t₂ ^ 2 / (σ ^ 2 * (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) ≤
      Real.exp (-4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) :=
    Real.exp_le_exp.mpr hexp_arg
  have hsq_le :
      Real.sqrt (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4) ≤
      Real.sqrt (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4) := by
    apply Real.sqrt_le_sqrt
    have : t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4 ≤ t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (by positivity)
    linarith
  have hdiv_le :
      Real.exp (-4 * α₁ ^ 2 * t₂ ^ 2 / (σ ^ 2 * (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
        Real.sqrt (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4) ≤
      Real.exp (-4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
        Real.sqrt (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4) := by
    calc _ ≤ Real.exp (-4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
              Real.sqrt (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4) :=
            div_le_div_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _))
            (Real.sqrt_pos.mpr (by positivity)) hsq_le
  have h1m : 0 ≤ 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
    have him := abs_im_spinor_le_half hψ
    nlinarith [sq_abs (ψ₀ 0 * star (ψ₀ 1)).im, abs_nonneg (ψ₀ 0 * star (ψ₀ 1)).im]
  have hrad_le :
      4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
          (Real.exp (-4 * α₁ ^ 2 * t₂ ^ 2 / (σ ^ 2 * (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
            Real.sqrt (1 + t₂ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) ≤
      4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
          (Real.exp (-4 * α₁ ^ 2 * t₁ ^ 2 / (σ ^ 2 * (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
            Real.sqrt (1 + t₁ ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) := by
    nlinarith
  linarith [Real.sqrt_le_sqrt hrad_le]

/-- Monotonicity of continuous-limit entanglement entropy in `t ≥ 0` for the `X-I` walk
(Annex, line 978). -/
theorem monotoneOn_vonNeumannEntropy_XI {μ σ α₁ θ₁ : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    MonotoneOn (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀))
      (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [vonNeumannEntropy_reducedDensityMatrixXI_eq hσ hψ,
    vonNeumannEntropy_reducedDensityMatrixXI_eq hσ hψ]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
  apply Real.binEntropy_strictAntiOn.antitoneOn (lambdaXIPos_mem_Icc hσ hψ)
    (lambdaXIPos_mem_Icc hσ hψ)
  simp only [lambdaXIPos]
  have hu : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [Set.mem_Ici.mp ht₁, Set.mem_Ici.mp ht₂]
  have hexp_le : Real.exp (-t₂ ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) ≤
      Real.exp (-t₁ ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (2 * α₁ + θ₁ / 2)]) (by positivity)
  have h1m : 0 ≤ 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 := by
    have him := abs_im_spinor_le_half hψ
    nlinarith [sq_abs (ψ₀ 0 * star (ψ₀ 1)).im, abs_nonneg (ψ₀ 0 * star (ψ₀ 1)).im]
  have hrad_le :
      4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
          Real.exp (-t₂ ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) ≤
      4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) *
          Real.exp (-t₁ ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2) := by
    nlinarith
  linarith [Real.sqrt_le_sqrt hrad_le]

/-- At `t = 0`, the continuous-limit `Y-Y` entanglement entropy is `0`. -/
theorem vonNeumannEntropy_YY_zero {μ σ α₁ θ : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ 0 ψ₀) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixYY_eq hσ hψ]
  have hlam : lambdaYYPos σ α₁ θ 0 ψ₀ = 1 := by
    simp only [lambdaYYPos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, zero_div, add_zero, Real.exp_zero, Real.sqrt_one, div_one, mul_one]
    have : 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 + (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) = 1 := by ring
    rw [this, Real.sqrt_one]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- At `t = 0`, the continuous-limit `X-I` entanglement entropy is `0`. -/
theorem vonNeumannEntropy_XI_zero {μ σ α₁ θ₁ : ℝ} (hσ : 0 < σ)
    {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ 0 ψ₀) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixXI_eq hσ hψ]
  have hlam : lambdaXIPos σ α₁ θ₁ 0 ψ₀ = 1 := by
    simp only [lambdaXIPos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_mul, zero_div, Real.exp_zero, mul_one]
    have : 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 + (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) = 1 := by ring
    rw [this, Real.sqrt_one]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- On `σ_y`-eigenstate `eigenstateYPos`, the continuous-limit `Y-Y` entanglement entropy vanishes
for all `t` (Annex, line 874). -/
theorem vonNeumannEntropy_YY_eigenstateYPos {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t eigenstateYPos) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixYY_eq hσ isUnitSpinor_eigenstateYPos]
  have hlam : lambdaYYPos σ α₁ θ t eigenstateYPos = 1 := by
    simp only [lambdaYYPos, im_spinor_eigenstateYPos]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- On `σ_y`-eigenstate `eigenstateYNeg`, the continuous-limit `Y-Y` entanglement entropy vanishes
for all `t`. -/
theorem vonNeumannEntropy_YY_eigenstateYNeg {μ σ α₁ θ t : ℝ} (hσ : 0 < σ) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t eigenstateYNeg) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixYY_eq hσ isUnitSpinor_eigenstateYNeg]
  have hlam : lambdaYYPos σ α₁ θ t eigenstateYNeg = 1 := by
    simp only [lambdaYYPos, im_spinor_eigenstateYNeg]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- On `σ_y`-eigenstate `eigenstateYPos`, the continuous-limit `X-I` entanglement entropy vanishes
for all `t` (Annex, line 978). -/
theorem vonNeumannEntropy_XI_eigenstateYPos {μ σ α₁ θ₁ t : ℝ} (hσ : 0 < σ) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t eigenstateYPos) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixXI_eq hσ isUnitSpinor_eigenstateYPos]
  have hlam : lambdaXIPos σ α₁ θ₁ t eigenstateYPos = 1 := by
    simp only [lambdaXIPos, im_spinor_eigenstateYPos]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- On `σ_y`-eigenstate `eigenstateYNeg`, the continuous-limit `X-I` entanglement entropy vanishes
for all `t` (Annex, line 978). -/
theorem vonNeumannEntropy_XI_eigenstateYNeg {μ σ α₁ θ₁ t : ℝ} (hσ : 0 < σ) :
    Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t eigenstateYNeg) = 0 := by
  rw [vonNeumannEntropy_reducedDensityMatrixXI_eq hσ isUnitSpinor_eigenstateYNeg]
  have hlam : lambdaXIPos σ α₁ θ₁ t eigenstateYNeg = 1 := by
    simp only [lambdaXIPos, im_spinor_eigenstateYNeg]; norm_num
  rw [hlam, Real.binEntropy_one, zero_div]

/-- Asymptotic limit of the continuous-limit `Y-Y` entanglement entropy as `t → ∞` whenever
`α₁ ≠ 0 ∨ sin θ ≠ 0` (Annex, line 927): depends solely on the initial spinor via
`h₂(1/2 + |Im(ψ_+⁰ conj(ψ_-⁰))|)`. -/
theorem tendsto_vonNeumannEntropy_YY {μ σ α₁ θ : ℝ} (hσ : 0 < σ)
    (hact : α₁ ≠ 0 ∨ Real.sin θ ≠ 0) {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Tendsto (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t ψ₀))
      atTop (𝓝 (Real.binEntropy (1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im|) / Real.log 2)) := by
  have hrew : (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t ψ₀)) =
      fun t ↦ Real.binEntropy (lambdaYYPos σ α₁ θ t ψ₀) / Real.log 2 := by
    ext t; exact vonNeumannEntropy_reducedDensityMatrixYY_eq hσ hψ
  rw [hrew]
  have hdecay : Tendsto (fun t : ℝ ↦
      Real.exp (-4 * α₁ ^ 2 * t ^ 2 / (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) /
        Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4)) atTop (𝓝 0) := by
    by_cases hs : Real.sin θ = 0
    · have hα : α₁ ≠ 0 := hact.resolve_right (not_not.mpr hs)
      have hpos : 0 < 4 * α₁ ^ 2 / σ ^ 2 := by positivity
      have h1 := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine h1.congr fun t ↦ ?_
      simp only [Function.comp_apply, hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div, add_zero, mul_one, Real.sqrt_one, div_one]
      congr 1; ring
    · have hB : 0 < Real.sin θ ^ 2 / σ ^ 4 := by positivity
      have hden_top : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))
          atTop atTop := by
        have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 * (Real.sin θ ^ 2 / σ ^ 4)) atTop atTop :=
          Tendsto.atTop_mul_const hB (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        have h2 : Tendsto (fun t : ℝ ↦ 1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4) atTop atTop := by
          simpa [mul_div_assoc] using tendsto_atTop_add_const_left atTop (1 : ℝ) h1
        exact Real.tendsto_sqrt_atTop.comp h2
      have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))⁻¹)
          atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hden_top
      refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) hinv
      rw [div_eq_mul_inv]
      have hexp : Real.exp (-4 * α₁ ^ 2 * t ^ 2 /
          (σ ^ 2 * (1 + t ^ 2 * Real.sin θ ^ 2 / σ ^ 4))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg α₁, sq_nonneg t])
          (by positivity)
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp
  have hlam_lim : Tendsto (fun t : ℝ ↦ lambdaYYPos σ α₁ θ t ψ₀) atTop
      (𝓝 (1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im|)) := by
    have h1 := ((tendsto_const_nhds (x := 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2)).add
      ((tendsto_const_nhds (x := 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2)).mul hdecay)).sqrt
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).div_const 2
    have hval : (1 + Real.sqrt (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) * 0)) / 2 =
        1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im| := by
      rw [mul_zero, add_zero, show 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 =
        (2 * |(ψ₀ 0 * star (ψ₀ 1)).im|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
      ring
    rwa [hval] at h2
  exact (Real.binEntropy_continuous.continuousAt.tendsto.comp hlam_lim).div_const (Real.log 2)

/-- Asymptotic limit of the continuous-limit `X-I` entanglement entropy as `t → ∞` whenever
`2 α₁ + θ₁ / 2 ≠ 0` (Annex, line 978). -/
theorem tendsto_vonNeumannEntropy_XI {μ σ α₁ θ₁ : ℝ} (hσ : 0 < σ)
    (hβ : 2 * α₁ + θ₁ / 2 ≠ 0) {ψ₀ : Fin 2 → ℂ} (hψ : IsUnitSpinor ψ₀) :
    Tendsto (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀))
      atTop (𝓝 (Real.binEntropy (1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im|) / Real.log 2)) := by
  have hrew : (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t ψ₀)) =
      fun t ↦ Real.binEntropy (lambdaXIPos σ α₁ θ₁ t ψ₀) / Real.log 2 := by
    ext t; exact vonNeumannEntropy_reducedDensityMatrixXI_eq hσ hψ
  rw [hrew]
  have hpos : 0 < (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2 := by positivity
  have hdecay : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 * (2 * α₁ + θ₁ / 2) ^ 2 / σ ^ 2))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine h1.congr fun t ↦ ?_
    simp only [Function.comp_apply]; congr 1; ring
  have hlam_lim : Tendsto (fun t : ℝ ↦ lambdaXIPos σ α₁ θ₁ t ψ₀) atTop
      (𝓝 (1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im|)) := by
    have h1 := ((tendsto_const_nhds (x := 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2)).add
      ((tendsto_const_nhds (x := 1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2)).mul hdecay)).sqrt
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).div_const 2
    have hval : (1 + Real.sqrt (4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        (1 - 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2) * 0)) / 2 =
        1 / 2 + |(ψ₀ 0 * star (ψ₀ 1)).im| := by
      rw [mul_zero, add_zero, show 4 * (ψ₀ 0 * star (ψ₀ 1)).im ^ 2 =
        (2 * |(ψ₀ 0 * star (ψ₀ 1)).im|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
      ring
    rwa [hval] at h2
  exact (Real.binEntropy_continuous.continuousAt.tendsto.comp hlam_lim).div_const (Real.log 2)

/-- On the Bloch north pole `(1, 0)ᵀ`, the continuous-limit `Y-Y` entanglement entropy converges
to the maximal value `1` whenever `α₁ ≠ 0 ∨ sin θ ≠ 0` (Annex, line 874, 882). -/
theorem tendsto_vonNeumannEntropy_YY_blochNorth {μ σ α₁ θ : ℝ} (hσ : 0 < σ)
    (hact : α₁ ≠ 0 ∨ Real.sin θ ≠ 0) :
    Tendsto (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t blochNorth))
      atTop (𝓝 1) := by
  have h := tendsto_vonNeumannEntropy_YY (μ := μ) hσ hact isUnitSpinor_blochNorth
  have hval :
      Real.binEntropy (1 / 2 + |(blochNorth 0 * star (blochNorth 1)).im|) / Real.log 2 = 1 := by
    rw [im_spinor_blochNorth, abs_zero, add_zero, one_div, Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  rwa [hval] at h

/-- On the Bloch south pole `(0, 1)ᵀ`, the continuous-limit `Y-Y` entanglement entropy converges
to the maximal value `1` whenever `α₁ ≠ 0 ∨ sin θ ≠ 0` (Annex, line 874, 882). -/
theorem tendsto_vonNeumannEntropy_YY_blochSouth {μ σ α₁ θ : ℝ} (hσ : 0 < σ)
    (hact : α₁ ≠ 0 ∨ Real.sin θ ≠ 0) :
    Tendsto (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY μ σ α₁ θ t blochSouth))
      atTop (𝓝 1) := by
  have h := tendsto_vonNeumannEntropy_YY (μ := μ) hσ hact isUnitSpinor_blochSouth
  have hval :
      Real.binEntropy (1 / 2 + |(blochSouth 0 * star (blochSouth 1)).im|) / Real.log 2 = 1 := by
    rw [im_spinor_blochSouth, abs_zero, add_zero, one_div, Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  rwa [hval] at h

/-- On the Bloch north pole `(1, 0)ᵀ`, the continuous-limit `X-I` entanglement entropy converges
to the maximal value `1` whenever `2 α₁ + θ₁ / 2 ≠ 0` (Annex, line 931). -/
theorem tendsto_vonNeumannEntropy_XI_blochNorth {μ σ α₁ θ₁ : ℝ} (hσ : 0 < σ)
    (hβ : 2 * α₁ + θ₁ / 2 ≠ 0) :
    Tendsto
      (fun t ↦ Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixXI μ σ α₁ θ₁ t blochNorth))
      atTop (𝓝 1) := by
  have h := tendsto_vonNeumannEntropy_XI (μ := μ) hσ hβ isUnitSpinor_blochNorth
  have hval :
      Real.binEntropy (1 / 2 + |(blochNorth 0 * star (blochNorth 1)).im|) / Real.log 2 = 1 := by
    rw [im_spinor_blochNorth, abs_zero, add_zero, one_div, Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  rwa [hval] at h

/-! ### Counterexamples to literal Annex Eq. 925 and Eq. 971 -/

/-- Counterexample to the literal eigenvalue formula of Annex Eq. 925 (`main.tex:925`):
writing computational-basis `|ψ_+⁰|² |ψ_-⁰|²` instead of `σ_y`-eigenbasis
`(1 - 4 Im(ψ_+⁰ conj(ψ_-⁰))²) / 4` predicts `λ_+ = 1` (zero entropy) on `blochNorth = (1, 0)ᵀ`
even at `σ = 1, α₁ = 1, θ = 0, t = 1`, whereas the exact reduced density matrix has
`λ_+ = (1 + e⁻²) / 2 < 1` and strictly positive von Neumann entropy. -/
theorem entropyYY_literal_eq925_false :
    let ψ₀ := blochNorth
    let literalLambda : ℝ :=
      (1 + Real.sqrt (1 + 4 * ‖ψ₀ 0‖ ^ 2 * ‖ψ₀ 1‖ ^ 2 *
        (Real.exp (-4 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2 * Real.sin 0 ^ 2)) /
          Real.sqrt (1 + (1 : ℝ) ^ 2 * Real.sin 0 ^ 2) - 1))) / 2
    literalLambda ≠ lambdaYYPos 1 1 0 1 ψ₀ ∧
      Cslib.Quantum.vonNeumannEntropy (reducedDensityMatrixYY 0 1 1 0 1 ψ₀) > 0 := by
  intro ψ₀ literalLambda
  have hlit : literalLambda = 1 := by
    simp [literalLambda, ψ₀, blochNorth_zero, blochNorth_one]
  have hexact : lambdaYYPos 1 1 0 1 ψ₀ = (1 + Real.exp (-2)) / 2 := by
    simp only [lambdaYYPos, ψ₀, im_spinor_blochNorth, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, one_mul, zero_add, Real.sin_zero,
      one_pow, div_one, add_zero, Real.sqrt_one, mul_one]
    have h4 : (-4 : ℝ) = (-2) * 2 := by norm_num
    rw [h4, Real.exp_mul, show (Real.exp (-2)) ^ (2 : ℝ) = (Real.exp (-2)) ^ (2 : ℕ) by
      rw [Real.rpow_two], Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hexp_lt : Real.exp (-2) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · rw [hlit, hexact]; linarith
  · rw [vonNeumannEntropy_reducedDensityMatrixYY_eq (by norm_num) isUnitSpinor_blochNorth, hexact]
    exact div_pos (Real.binEntropy_pos (by linarith) (by linarith)) (Real.log_pos (by norm_num))

/-- Counterexample to the literal eigenvalue formula of Annex Eq. 971 (`main.tex:971`):
dropping the factor `4` on `Im(ψ_+⁰ conj(ψ_-⁰))²` yields `λ_+ = 3/4 ≠ 1` on `eigenstateYPos`
even at `t = 0` (`σ = 1, α₁ = 1, θ₁ = 0`), contradicting the exact `λ_+ = 1` (and zero entropy
stated at line 978). -/
theorem entropyXI_literal_eq971_false :
    let ψ₀ := eigenstateYPos
    let literalLambda : ℝ :=
      (1 + Real.sqrt ((ψ₀ 0 * star (ψ₀ 1)).im ^ 2 +
        Real.exp (-(0 : ℝ) ^ 2 * (2 * 1 + 0 / 2) ^ 2 / (1 : ℝ) ^ 2) *
          (1 + 4 * ‖ψ₀ 0‖ ^ 4 - 4 * ‖ψ₀ 0‖ ^ 2 + 4 * (ψ₀ 0 * star (ψ₀ 1)).re ^ 2))) / 2
    literalLambda ≠ lambdaXIPos 1 1 0 0 ψ₀ := by
  intro ψ₀ literalLambda
  have hpar := xi_eq971_parenthetical_eq isUnitSpinor_eigenstateYPos
  have him := im_spinor_eigenstateYPos
  have hpar0 : 1 + 4 * ‖ψ₀ 0‖ ^ 4 - 4 * ‖ψ₀ 0‖ ^ 2 + 4 * (ψ₀ 0 * star (ψ₀ 1)).re ^ 2 = 0 := by
    change 1 + 4 * ‖eigenstateYPos 0‖ ^ 4 - 4 * ‖eigenstateYPos 0‖ ^ 2 +
      4 * (eigenstateYPos 0 * star (eigenstateYPos 1)).re ^ 2 = 0
    rw [hpar, him]; norm_num
  have hlit : literalLambda = 3 / 4 := by
    simp only [literalLambda, hpar0, mul_zero, add_zero]
    change (1 + Real.sqrt ((eigenstateYPos 0 * star (eigenstateYPos 1)).im ^ 2)) / 2 = 3 / 4
    rw [him]
    have hsq : Real.sqrt ((-(1 / 2 : ℝ)) ^ 2) = 1 / 2 := by
      rw [neg_sq, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hexact : lambdaXIPos 1 1 0 0 ψ₀ = 1 := by
    simp only [lambdaXIPos, ψ₀, him]; norm_num
  rw [hlit, hexact]
  norm_num

end Papers.arxiv_2212_13859
