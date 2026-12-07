/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikashkali Midya, "Topological directed
   amplification", arXiv:2206.11879 (v2), https://arxiv.org/abs/2206.11879, DOI:
   https://doi.org/10.1103/PhysRevA.106.053513. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Papers.arxiv_2206_11879.Defs

import PaperLib.Analysis.Matrix.NumericalRange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Dimer Evolution, Transient Growth Rates, and Henrici Departure (`arXiv:2206.11879v2`, Sec. III)

Formalizes the linear Schrödinger dynamics, dimer analytical solution, asymptotic and initial
maximum-power behavior, and Henrici departure from normality from Section III of Bikashkali Midya,
*Topological directed amplification* (`arXiv:2206.11879v2`, Physical Review A 106, 053513, 2022),
under standard Lean axioms:

- Well-posedness and uniqueness of the linear Hatano--Nelson evolution equation (Eq. 3):
  `hasDerivAt_propagator_apply`, `I_smul_deriv_propagator_apply`,
  `eq_propagator_apply_of_hasDerivAt`.
- Exact dimer (`N = 2`) eigenvalues, normalized eigenvectors `dimerEigenvector`, inter-eigenvector
  angle `arccos (tanh g) → 0`, initial state `dimerInitState`, explicit trajectory
  `dimerTrajectory`, closed-form power `power_dimerInitState`, small-time derivative
  `Real.sinh g - γ` (and `O(t^2)` remainder), initial amplification criterion, and large-time decay.
- General `N × N` maximum power envelope `maxPower_eq_sSup_sphere` (Eq. 4), spectral ordinate
  `spectralOrdinate (hatanoNelson N g γ) = -γ` and asymptotic Lyapunov exponent, numerical ordinate
  `numericalOrdinate (hatanoNelson N g γ) = 2 * Real.sinh |g| * Real.cos (Real.pi / (N + 1)) - γ`
  (Eq. 6), right-hand derivative at `0` (Eq. 5) together with the left-hand limit and two-sided
  non-differentiability witness for `2 ≤ N, g ≠ 0`, amplification iff `0 < numericalOrdinate`,
  normal non-amplification (`g = 0, 0 ≤ γ`), critical-parameter existence, and Henrici's squared
  departure from normality `4 * (N - 1) * (Real.sinh g) ^ 2`.

## Source correspondence

- `manuscript.tex` (`arXiv:2206.11879v2`), Section III:
  - Eq., lines 112–117: `hasDerivAt_propagator_apply`,
    `eq_propagator_apply_of_hasDerivAt`, `power_zero_eq_norm`.
  - Dimer analysis, lines 119–150: `dimerEigenvector`, `inner_dimerEigenvectors`,
    `tendsto_arccos_tanh_atTop`, `dimerInitState`, `dimerTrajectory`, `power_dimerInitState`,
    `hasDerivAt_power_dimerInitState_zero`, `exists_one_lt_power_dimerInitState_of_lt`,
    `tendsto_power_dimerInitState_atTop_of_pos`.
  - Eq.– & Henrici departure, lines 151–172:
    `maxPower_eq_sSup_sphere`, `spectralOrdinate_hatanoNelson`,
    `tendsto_inv_mul_log_maxPower_atTop`, `numericalOrdinate_hatanoNelson`,
    `tendsto_maxPower_sub_one_div_nhdsGT`, `tendsto_maxPower_sub_one_div_nhdsLT`,
    `not_differentiableAt_maxPower_zero`, `exists_one_lt_maxPower_iff_numericalOrdinate_pos`,
    `maxPower_le_one_of_zero`, `exists_params_numericalOrdinate_pos`,
    `trace_conjTranspose_mul_self_sub_hatanoNelson`, `normalityDepartureSq_hatanoNelson`,
    `sqrt_normalityDepartureSq_hatanoNelson`.

## Formalization Notes

- Eq. (5) writes a two-sided derivative limit `\lim_{t \to 0} d P_{max}/dt = ω(H_g)`. For
  `2 ≤ N` and `g ≠ 0`, the right-hand slope at `t = 0` is `ω(H_g)` while the left-hand slope is
  `-2 sinh |g| cos(π / (N + 1)) - γ ≠ ω(H_g)` (`not_differentiableAt_maxPower_zero`); we formalize
  both the right-hand limit (`tendsto_maxPower_sub_one_div_nhdsGT`) and the left-hand limit.
-/

public section

noncomputable section

open Filter Matrix NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2206_11879

/-! ### 1. Linear ODE Well-Posedness and General Solution (Eq. 3) -/

section LinearODE

private def restrictScalarsCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.restrictScalars ℝ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun T ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm x

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
  simpa [RCLike.ofRealCLM_apply] using (RCLike.ofRealCLM (K := ℂ)).hasDerivAt

private lemma hasDerivAt_toEuclideanCLM_exp_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((t : ℂ) • A))) t := by
  let T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))) =
      fun s : ℝ ↦ exp ((s : ℂ) • T) := by
    funext s
    rw [Matrix.toEuclideanCLM_exp_rclike, map_smul]
  rw [heq]
  have hdf := ((hasDerivAt_exp_smul_const' T (t : ℂ)).hasFDerivAt).restrictScalars ℝ
  have hc := hdf.comp_hasDerivAt t (hasDerivAt_ofReal_complex t)
  refine hc.congr_deriv ?_
  change ContinuousLinearMap.toSpanSingleton ℂ (T * exp ((t : ℂ) • T)) 1 = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, ← map_smul,
    ← Matrix.toEuclideanCLM_exp_rclike]

private lemma hasDerivAt_toEuclideanCLM_exp_neg_smul {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (((-s : ℝ) : ℂ) • A)))
      (-(Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (((-t : ℝ) : ℂ) • A)) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) A)) t := by
  let T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (((-s : ℝ) : ℂ) • A))) =
      fun s : ℝ ↦ exp (((-s : ℝ) : ℂ) • T) := by
    funext s
    rw [Matrix.toEuclideanCLM_exp_rclike, map_smul]
  rw [heq]
  have hdf := ((hasDerivAt_exp_smul_const T ((-t : ℝ) : ℂ)).hasFDerivAt).restrictScalars ℝ
  have hneg : HasDerivAt (fun s : ℝ ↦ ((-s : ℝ) : ℂ)) (-1 : ℂ) t := by
    have h1 := (hasDerivAt_ofReal_complex t).const_mul (-1 : ℂ)
    refine (h1.congr_deriv (mul_one (-1 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Complex.ofReal_neg, neg_one_mul]
  have hc := hdf.comp_hasDerivAt t hneg
  refine hc.congr_deriv ?_
  change ContinuousLinearMap.toSpanSingleton ℂ (exp (((-t : ℝ) : ℂ) • T) * T) (-1) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul, ← map_smul,
    ← Matrix.toEuclideanCLM_exp_rclike]

/-- The Schrödinger propagator equals the identity at `t = 0`. -/
@[simp]
theorem propagator_zero (N : ℕ) (g γ : ℝ) : propagator N g γ 0 = 1 := by
  rw [propagator_def, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero]

/-- Applying the propagator at `t = 0` returns the initial state `ψ₀`. -/
theorem propagator_zero_apply (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) :
    (propagator N g γ 0).toEuclideanLin ψ₀ = ψ₀ := by
  rw [propagator_zero, toEuclideanLin, toLpLin_one, LinearMap.id_apply]

/-- Semigroup composition law for the Hatano--Nelson propagator: `G(s + t) = G(s) * G(t)`. -/
theorem propagator_add (N : ℕ) (g γ s t : ℝ) :
    propagator N g γ (s + t) = propagator N g γ s * propagator N g γ t := by
  rw [propagator_eq_exp_smul_neg_I, propagator_eq_exp_smul_neg_I, propagator_eq_exp_smul_neg_I,
    Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

/-- Left inverse identity `G(-t) * G(t) = 1`. -/
@[simp]
theorem propagator_neg_mul (N : ℕ) (g γ t : ℝ) :
    propagator N g γ (-t) * propagator N g γ t = 1 := by
  rw [← propagator_add, neg_add_cancel, propagator_zero]

/-- Right inverse identity `G(t) * G(-t) = 1`. -/
@[simp]
theorem propagator_mul_neg (N : ℕ) (g γ t : ℝ) :
    propagator N g γ t * propagator N g γ (-t) = 1 := by
  rw [← propagator_add, add_neg_cancel, propagator_zero]

/-- Well-posedness of Eq. (3): `t ↦ G(t) ψ₀` satisfies `dψ/dt = -i H_g ψ(t)` everywhere. -/
theorem hasDerivAt_propagator_apply (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (propagator N g γ s).toEuclideanLin ψ₀)
      (-Complex.I • ((hatanoNelson N g γ).toEuclideanLin
        ((propagator N g γ t).toEuclideanLin ψ₀))) t := by
  have heq : (fun s : ℝ ↦ (propagator N g γ s).toEuclideanLin ψ₀) =
      fun s : ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (exp ((s : ℂ) • (-Complex.I • hatanoNelson N g γ)))) ψ₀ := by
    funext s
    rw [propagator_eq_exp_smul_neg_I, Matrix.toEuclideanCLM_apply]
  rw [heq]
  let Φ : (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℝ]
      EuclideanSpace ℂ (Fin N) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin N)) ψ₀).restrictScalars ℝ
  have hd := Φ.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_toEuclideanCLM_exp_smul (-Complex.I • hatanoNelson N g γ) t)
  refine hd.congr_deriv ?_
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • hatanoNelson N g γ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ)))) ψ₀ = _
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← propagator_eq_exp_smul_neg_I,
    Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, map_smul, LinearMap.smul_apply]

/-- Eq. (3) in explicit `i dΨ/dt = H_g Ψ(t)` form for `Ψ(t) = G(t) ψ₀`. -/
theorem I_smul_deriv_propagator_apply (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N))
    (t : ℝ) :
    Complex.I • deriv (fun s : ℝ ↦ (propagator N g γ s).toEuclideanLin ψ₀) t =
      (hatanoNelson N g γ).toEuclideanLin ((propagator N g γ t).toEuclideanLin ψ₀) := by
  rw [(hasDerivAt_propagator_apply N g γ ψ₀ t).deriv, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

/-- Uniqueness of Eq. (3) solutions: any global solution `ψ` with `i ψ'(t) = H_g ψ(t)` equals
`G(t) (ψ 0)`. -/
theorem eq_propagator_apply_of_hasDerivAt {N : ℕ} {g γ : ℝ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin N)}
    (hψ : ∀ t : ℝ, HasDerivAt ψ (-Complex.I • ((hatanoNelson N g γ).toEuclideanLin (ψ t))) t)
    (t : ℝ) :
    ψ t = (propagator N g γ t).toEuclideanLin (ψ 0) := by
  let L : ℝ → (EuclideanSpace ℂ (Fin N) →L[ℝ] EuclideanSpace ℂ (Fin N)) := fun s ↦
    (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (exp (((-s : ℝ) : ℂ) • (-Complex.I • hatanoNelson N g γ)))).restrictScalars ℝ
  let φ : ℝ → EuclideanSpace ℂ (Fin N) := fun s ↦ L s (ψ s)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hc : HasDerivAt L
        ((-(Matrix.toEuclideanCLM (𝕜 := ℂ)
            (exp (((-s : ℝ) : ℂ) • (-Complex.I • hatanoNelson N g γ))) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • hatanoNelson N g γ))).restrictScalars ℝ)
        s :=
      (restrictScalarsCLM (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_toEuclideanCLM_exp_neg_smul (-Complex.I • hatanoNelson N g γ) s)
    refine (hc.clm_apply (hψ s)).congr_deriv ?_
    change -((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (exp (((-s : ℝ) : ℂ) • (-Complex.I • hatanoNelson N g γ))) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (-Complex.I • hatanoNelson N g γ)) (ψ s)) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (exp (((-s : ℝ) : ℂ) • (-Complex.I • hatanoNelson N g γ))))
        (-Complex.I • ((hatanoNelson N g γ).toEuclideanLin (ψ s))) = 0
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply, map_smul, LinearMap.smul_apply, Matrix.toEuclideanCLM_apply,
      neg_add_cancel]
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
  have hφ_eq (s : ℝ) : φ s = (propagator N g γ (-s)).toEuclideanLin (ψ s) := by
    simp [φ, L, propagator_eq_exp_smul_neg_I, Matrix.toEuclideanCLM_apply]
  rw [hφ_eq t, hφ_eq 0, neg_zero, propagator_zero_apply] at hconst
  have hrec := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (propagator N g γ t)) hconst
  rw [← Matrix.toEuclideanCLM_apply (propagator N g γ (-t)), ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, propagator_mul_neg, map_one,
    one_apply_eq_self] at hrec
  rw [Matrix.toEuclideanCLM_apply] at hrec
  exact hrec

/-- Initial optical power equals the Euclidean norm of the initial condition. -/
@[simp]
theorem power_zero_eq_norm (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) :
    power N g γ ψ₀ 0 = ‖ψ₀‖ := by
  rw [power_def, propagator_zero_apply]

/-- Initial optical power of any unit-norm state is `1`. -/
theorem power_zero_of_norm_eq_one {N : ℕ} {g γ : ℝ} {ψ₀ : EuclideanSpace ℂ (Fin N)}
    (hψ₀ : ‖ψ₀‖ = 1) : power N g γ ψ₀ 0 = 1 := by
  rw [power_zero_eq_norm, hψ₀]

end LinearODE

/-! ### 2. Hatano--Nelson Dimer (`N = 2`): Spectrum, Eigenvectors, Trajectory, and Power -/

section Dimer

/-- Normalized dimer right eigenvector `Φ_{g, s} = (e^{2g} + 1)^{-1/2} [e^g, s]^T` (`s = ±1`). -/
def dimerEigenvector (g s : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2
    ![((Real.exp g / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ),
      ((s / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ)]

theorem dimerEigenvector_def (g s : ℝ) :
    dimerEigenvector g s =
      WithLp.toLp 2
        ![((Real.exp g / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ),
          ((s / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ)] := by
  rfl

@[simp, grind =]
theorem dimerEigenvector_apply_zero (g s : ℝ) :
    dimerEigenvector g s 0 = ((Real.exp g / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem dimerEigenvector_apply_one (g s : ℝ) :
    dimerEigenvector g s 1 = ((s / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) := by
  rfl

/-- Every `dimerEigenvector g s` with `s ^ 2 = 1` has unit Euclidean norm. -/
theorem norm_dimerEigenvector_of_sq_eq_one {g s : ℝ} (hs : s ^ 2 = 1) :
    ‖dimerEigenvector g s‖ = 1 := by
  have hpos : 0 < Real.exp (2 * g) + 1 := by positivity
  have hsq : ‖dimerEigenvector g s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, dimerEigenvector_apply_zero,
      dimerEigenvector_apply_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, div_pow, div_pow, Real.sq_sqrt hpos.le,
      show Real.exp g ^ 2 = Real.exp (2 * g) by rw [sq, ← Real.exp_add, two_mul], hs]
    field_simp [hpos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- `‖Φ_{g, +}‖ = 1`. -/
@[simp]
theorem norm_dimerEigenvector_one (g : ℝ) : ‖dimerEigenvector g 1‖ = 1 :=
  norm_dimerEigenvector_of_sq_eq_one (by norm_num)

/-- `‖Φ_{g, -}‖ = 1`. -/
@[simp]
theorem norm_dimerEigenvector_neg_one (g : ℝ) : ‖dimerEigenvector g (-1)‖ = 1 :=
  norm_dimerEigenvector_of_sq_eq_one (by norm_num)

private lemma hatanoNelson_two_mulVec_dimerEigenvector (g γ s : ℝ) (hs : s ^ 2 = 1) :
    hatanoNelson 2 g γ *ᵥ (dimerEigenvector g s).ofLp =
      ((s : ℂ) - Complex.I * (γ : ℂ)) • (dimerEigenvector g s).ofLp := by
  have hsc : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h00 : hatanoNelson 2 g γ 0 0 = -Complex.I * (γ : ℂ) := hatanoNelson_apply_self 2 g γ 0
  have h01 : hatanoNelson 2 g γ 0 1 = (Real.exp g : ℂ) := hatanoNelson_apply_upper g γ rfl
  have h10 : hatanoNelson 2 g γ 1 0 = (Real.exp (-g) : ℂ) := hatanoNelson_apply_lower g γ rfl
  have h11 : hatanoNelson 2 g γ 1 1 = -Complex.I * (γ : ℂ) := hatanoNelson_apply_self 2 g γ 1
  ext i
  rcases i with ⟨_ | _ | _, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      h00, h01, dimerEigenvector_apply_zero, dimerEigenvector_apply_one]
    push_cast; ring
  · have hi1 : (⟨0 + 1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      h10, h11, dimerEigenvector_apply_zero, dimerEigenvector_apply_one]
    have hexp : (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [Complex.ofReal_div, Complex.ofReal_div]
    calc (Real.exp (-g) : ℂ) * ((Real.exp g : ℂ) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ)) +
          -Complex.I * (γ : ℂ) * ((s : ℂ) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ))
      _ = ((Real.exp (-g) : ℂ) * (Real.exp g : ℂ)) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ) -
            Complex.I * (γ : ℂ) * ((s : ℂ) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ)) := by ring
      _ = (s : ℂ) ^ 2 / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ) -
            Complex.I * (γ : ℂ) * ((s : ℂ) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ)) := by
          rw [hexp, hsc]
      _ = ((s : ℂ) - Complex.I * (γ : ℂ)) *
            ((s : ℂ) / (Real.sqrt (Real.exp (2 * g) + 1) : ℂ)) := by ring
  · omega

/-- Exact eigenvector equation `H_g Φ_{g, +} = (1 - i γ) Φ_{g, +}` for `N = 2`. -/
theorem hatanoNelson_two_mulVec_dimerEigenvector_one (g γ : ℝ) :
    hatanoNelson 2 g γ *ᵥ (dimerEigenvector g 1).ofLp =
      (1 - Complex.I * (γ : ℂ)) • (dimerEigenvector g 1).ofLp := by
  simpa using hatanoNelson_two_mulVec_dimerEigenvector g γ 1 (by norm_num)

/-- Exact eigenvector equation `H_g Φ_{g, -} = (-1 - i γ) Φ_{g, -}` for `N = 2`. -/
theorem hatanoNelson_two_mulVec_dimerEigenvector_neg_one (g γ : ℝ) :
    hatanoNelson 2 g γ *ᵥ (dimerEigenvector g (-1)).ofLp =
      (-1 - Complex.I * (γ : ℂ)) • (dimerEigenvector g (-1)).ofLp := by
  simpa using hatanoNelson_two_mulVec_dimerEigenvector g γ (-1) (by norm_num)

/-- Euclidean-linear form of `H_g Φ_{g, +} = (1 - i γ) Φ_{g, +}`. -/
theorem hatanoNelson_two_toEuclideanLin_dimerEigenvector_one (g γ : ℝ) :
    (hatanoNelson 2 g γ).toEuclideanLin (dimerEigenvector g 1) =
      (1 - Complex.I * (γ : ℂ)) • dimerEigenvector g 1 :=
  WithLp.ofLp_injective 2 (by simpa using hatanoNelson_two_mulVec_dimerEigenvector_one g γ)

/-- Euclidean-linear form of `H_g Φ_{g, -} = (-1 - i γ) Φ_{g, -}`. -/
theorem hatanoNelson_two_toEuclideanLin_dimerEigenvector_neg_one (g γ : ℝ) :
    (hatanoNelson 2 g γ).toEuclideanLin (dimerEigenvector g (-1)) =
      (-1 - Complex.I * (γ : ℂ)) • dimerEigenvector g (-1) :=
  WithLp.ofLp_injective 2 (by simpa using hatanoNelson_two_mulVec_dimerEigenvector_neg_one g γ)

/-- Exact dimer spectrum `σ(H_g) = {1 - i γ, -1 - i γ}`. -/
theorem spectrum_hatanoNelson_two (g γ : ℝ) :
    spectrum ℂ (hatanoNelson 2 g γ) = {1 - Complex.I * (γ : ℂ), -1 - Complex.I * (γ : ℂ)} := by
  have hs : (1 : ℂ) ^ 2 = (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) := by
    rw [one_pow, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  have hcp := Matrix.charpoly_tridiagToeplitz_complex 2
    (Real.exp (-g) : ℂ) (-Complex.I * (γ : ℂ)) (Real.exp g : ℂ) 1 hs
  rw [← hatanoNelson_def] at hcp
  have hcos0 : ((Real.cos ((((0 : Fin 2).1 + 1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) + 1)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) := by
    have harg : (((0 : Fin 2).1 + 1 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by
      simp only [Fin.val_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [harg, Real.cos_pi_div_three]; push_cast; rfl
  have hcos1 : ((Real.cos ((((1 : Fin 2).1 + 1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) + 1)) : ℝ) : ℂ) =
      (-1 / 2 : ℂ) := by
    have harg : (((1 : Fin 2).1 + 1 : ℕ) : ℝ) * Real.pi / (((2 : ℕ) : ℝ) + 1) =
        Real.pi - Real.pi / 3 := by
      simp only [Fin.val_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  ext z
  rw [Matrix.mem_spectrum_iff_charpoly_eval_eq_zero, hcp, Polynomial.eval_prod, Fin.prod_univ_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero]
  rw [hcos0, hcos1]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-- Exact inner product `⟪Φ_{g, +}, Φ_{g, -}⟫ = tanh g` showing non-orthogonality for `g ≠ 0`. -/
theorem inner_dimerEigenvectors (g : ℝ) :
    ⟪dimerEigenvector g 1, dimerEigenvector g (-1)⟫_ℂ = (Real.tanh g : ℂ) := by
  have hpos : 0 < Real.exp (2 * g) + 1 := by positivity
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [dimerEigenvector_apply_zero, dimerEigenvector_apply_one, RCLike.inner_apply,
    Complex.conj_ofReal]
  have hreal : (Real.exp g / Real.sqrt (Real.exp (2 * g) + 1)) *
      (Real.exp g / Real.sqrt (Real.exp (2 * g) + 1)) +
      (-1 / Real.sqrt (Real.exp (2 * g) + 1)) * (1 / Real.sqrt (Real.exp (2 * g) + 1)) =
      Real.tanh g := by
    have hsq_exp : Real.exp g ^ 2 = Real.exp (2 * g) := by rw [sq, ← Real.exp_add, two_mul]
    have hmul : (Real.exp g / Real.sqrt (Real.exp (2 * g) + 1)) *
        (Real.exp g / Real.sqrt (Real.exp (2 * g) + 1)) +
        (-1 / Real.sqrt (Real.exp (2 * g) + 1)) * (1 / Real.sqrt (Real.exp (2 * g) + 1)) =
        (Real.exp (2 * g) - 1) / (Real.exp (2 * g) + 1) := by
      field_simp [Real.sqrt_ne_zero'.mpr hpos]
      rw [Real.sq_sqrt hpos.le, hsq_exp]
      ring
    rw [hmul, Real.tanh_eq]
    have h2 : Real.exp g * Real.exp (-g) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsum : Real.exp g + Real.exp (-g) ≠ 0 := by positivity
    rw [div_eq_div_iff hpos.ne' hsum, ← hsq_exp]
    linear_combination 2 * Real.exp g * h2
  exact_mod_cast hreal

/-- Dimer eigenvectors `Φ_{g, ±}` are orthogonal if and only if `g = 0`. -/
theorem dimerEigenvectors_orthogonal_iff (g : ℝ) :
    ⟪dimerEigenvector g 1, dimerEigenvector g (-1)⟫_ℂ = 0 ↔ g = 0 := by
  rw [inner_dimerEigenvectors, Complex.ofReal_eq_zero, Real.tanh_eq]
  have hpos : 0 < Real.exp g + Real.exp (-g) := by positivity
  rw [div_eq_zero_iff, or_iff_left hpos.ne', sub_eq_zero]
  exact ⟨fun h ↦ by linarith [Real.exp_injective h], fun h ↦ by simp [h]⟩

/-- The cosine of `arccos (tanh g)` is `tanh g`. -/
theorem real_cos_arccos_tanh (g : ℝ) :
    Real.cos (Real.arccos (Real.tanh g)) = Real.tanh g := by
  have h := abs_le.mp (Real.abs_tanh_lt_one g).le
  exact Real.cos_arccos h.1 h.2

/-- As nonreciprocity `g → ∞`, the angle `arccos (tanh g)` between dimer eigenvectors vanishes. -/
theorem tendsto_arccos_tanh_atTop :
    Tendsto (fun g : ℝ ↦ Real.arccos (Real.tanh g)) atTop (𝓝 0) := by
  have htanh : Tendsto Real.tanh atTop (𝓝 1) := by
    have heq : Real.tanh = fun g : ℝ ↦ (1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g)) := by
      funext g
      rw [Real.tanh_eq]
      have h2 : Real.exp (-g) = Real.exp g * Real.exp (-2 * g) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2, ← mul_one_sub, ← mul_one_add, mul_div_mul_left _ _ (Real.exp_pos g).ne']
    rw [heq]
    have hexp : Tendsto (fun g : ℝ ↦ Real.exp (-2 * g)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
    have hdiv : Tendsto (fun g : ℝ ↦ (1 - Real.exp (-2 * g)) / (1 + Real.exp (-2 * g)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
    simpa using hdiv
  simpa only [Function.comp_def, Real.arccos_one] using
    (Real.continuous_arccos.tendsto 1).comp htanh

/-- Specific dimer initial condition `[-i / √2, 1 / √2]^T`. -/
def dimerInitState : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-Complex.I / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)]

theorem dimerInitState_def :
    dimerInitState = WithLp.toLp 2 ![-Complex.I / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)] := by
  rfl

@[simp, grind =]
theorem dimerInitState_apply_zero :
    dimerInitState 0 = -Complex.I / (Real.sqrt 2 : ℂ) := by
  rfl

@[simp, grind =]
theorem dimerInitState_apply_one :
    dimerInitState 1 = 1 / (Real.sqrt 2 : ℂ) := by
  rfl

/-- `dimerInitState` has unit Euclidean norm. -/
@[simp]
theorem norm_dimerInitState : ‖dimerInitState‖ = 1 := by
  have hsq : ‖dimerInitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, dimerInitState_apply_zero,
      dimerInitState_apply_one, norm_div, norm_div, norm_neg, Complex.norm_I, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
      div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

/-- Explicit non-orthogonal eigenmode superposition solving Eq. (3) for `dimerInitState`
(manuscript lines 141–143):
`2^{-3/2} (e^{-2g} + 1)^{1/2} ((e^g - i) e^{-i E_+ t} Φ_{g, +} - (e^g + i) e^{-i E_- t} Φ_{g, -})`.
-/
def dimerTrajectory (g γ t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) •
    ((((Real.exp g : ℂ) - Complex.I) *
        Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ))) •
      dimerEigenvector g 1 -
    (((Real.exp g : ℂ) + Complex.I) *
        Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ))) •
      dimerEigenvector g (-1))

theorem dimerTrajectory_def (g γ t : ℝ) :
    dimerTrajectory g γ t =
      (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) •
        ((((Real.exp g : ℂ) - Complex.I) *
            Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ))) •
          dimerEigenvector g 1 -
        (((Real.exp g : ℂ) + Complex.I) *
            Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ))) •
          dimerEigenvector g (-1)) := by
  rfl

private lemma dimerCoeff_div_sqrt (g : ℝ) :
    (2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) / Real.sqrt (Real.exp (2 * g) + 1) =
      Real.exp (-g) / (2 * Real.sqrt 2) := by
  have h2pow : (2 : ℝ) ^ (-3 / 2 : ℝ) = (2 * Real.sqrt 2)⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hrad : Real.exp (-2 * g) + 1 = Real.exp (-g) ^ 2 * (Real.exp (2 * g) + 1) := by
    have h1 : Real.exp (-g) * (Real.exp (-g) * Real.exp (2 * g)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -g + (-g + 2 * g) = 0 by ring, Real.exp_zero]
    have h2 : Real.exp (-g) * Real.exp (-g) = Real.exp (-2 * g) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [sq, mul_add, mul_assoc, h1, h2, mul_one, add_comm]
  have hsqrt : Real.sqrt (Real.exp (-2 * g) + 1) =
      Real.exp (-g) * Real.sqrt (Real.exp (2 * g) + 1) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hden : Real.sqrt (Real.exp (2 * g) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [h2pow, hsqrt]
  field_simp [hden]

private lemma complex_exp_eigenmode (s γ t : ℝ) :
    Complex.exp (-Complex.I * ((s : ℂ) - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      (Real.exp (-γ * t) : ℂ) * ((Real.cos (s * t) : ℂ) - Complex.I * (Real.sin (s * t) : ℂ)) := by
  have hexp : -Complex.I * ((s : ℂ) - Complex.I * (γ : ℂ)) * (t : ℂ) =
      ((-γ * t : ℝ) : ℂ) + ((-(s * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    calc -Complex.I * ((s : ℂ) - Complex.I * (γ : ℂ)) * (t : ℂ)
      _ = (Complex.I * Complex.I) * ((γ : ℂ) * (t : ℂ)) -
            ((s : ℂ) * (t : ℂ)) * Complex.I := by ring
      _ = -(γ : ℂ) * (t : ℂ) + -((s : ℂ) * (t : ℂ)) * Complex.I := by
          rw [Complex.I_mul_I]; ring
  rw [hexp, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Site-0 coordinate of the exact dimer trajectory. -/
theorem dimerTrajectory_apply_zero (g γ t : ℝ) :
    dimerTrajectory g γ t 0 =
      (Real.exp (-γ * t) : ℂ) *
        (-Complex.I * ((Real.cos t + Real.exp g * Real.sin t : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
  rw [dimerTrajectory_def]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dimerEigenvector_apply_zero]
  have hcoeff : (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) /
      ((Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) =
      ((Real.exp (-g) / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    exact_mod_cast dimerCoeff_div_sqrt g
  have hp : Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      (Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) := by
    simpa using complex_exp_eigenmode 1 γ t
  have hm : Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      (Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) := by
    simpa [sub_eq_add_neg, neg_neg] using complex_exp_eigenmode (-1) γ t
  rw [hp, hm]
  have hid1 :
      (((Real.exp g : ℂ) - Complex.I) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) -
        ((Real.exp g : ℂ) + Complex.I) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ))) =
      -2 * Complex.I * ((Real.cos t : ℂ) + (Real.exp g : ℂ) * (Real.sin t : ℂ)) := by
    ring
  have he : (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  calc (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) *
        (((Real.exp g : ℂ) - Complex.I) *
          ((Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ))) *
          ((Real.exp g / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) -
        ((Real.exp g : ℂ) + Complex.I) *
          ((Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ))) *
          ((Real.exp g / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ))
    _ = ((((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) /
          ((Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ)) *
          ((Real.exp g : ℂ) * (Real.exp (-γ * t) : ℂ) *
            (((Real.exp g : ℂ) - Complex.I) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) -
             ((Real.exp g : ℂ) + Complex.I) *
               ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)))) := by
        push_cast; ring
    _ = ((Real.exp (-g) / (2 * Real.sqrt 2) : ℝ) : ℂ) *
          ((Real.exp g : ℂ) * (Real.exp (-γ * t) : ℂ) *
            (-2 * Complex.I * ((Real.cos t : ℂ) + (Real.exp g : ℂ) * (Real.sin t : ℂ)))) := by
        rw [hcoeff, hid1]
    _ = ((Real.exp (-g) : ℂ) * (Real.exp g : ℂ)) * (Real.exp (-γ * t) : ℂ) *
          (-Complex.I * (((Real.cos t + Real.exp g * Real.sin t : ℝ) : ℂ)) /
            (Real.sqrt 2 : ℂ)) := by
        push_cast; ring
    _ = (Real.exp (-γ * t) : ℂ) *
          (-Complex.I * ((Real.cos t + Real.exp g * Real.sin t : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
        rw [he, one_mul]

/-- Site-1 coordinate of the exact dimer trajectory. -/
theorem dimerTrajectory_apply_one (g γ t : ℝ) :
    dimerTrajectory g γ t 1 =
      (Real.exp (-γ * t) : ℂ) *
        (((Real.cos t - Real.exp (-g) * Real.sin t : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
  rw [dimerTrajectory_def]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dimerEigenvector_apply_one]
  have hcoeff : (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) /
      ((Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) =
      ((Real.exp (-g) / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    exact_mod_cast dimerCoeff_div_sqrt g
  have hp : Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      (Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) := by
    simpa using complex_exp_eigenmode 1 γ t
  have hm : Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ)) =
      (Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)) := by
    simpa [sub_eq_add_neg, neg_neg] using complex_exp_eigenmode (-1) γ t
  rw [hp, hm]
  have hid2 :
      (((Real.exp g : ℂ) - Complex.I) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) +
        ((Real.exp g : ℂ) + Complex.I) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ))) =
      2 * ((Real.exp g : ℂ) * (Real.cos t : ℂ) - (Real.sin t : ℂ)) := by
    linear_combination 2 * (Real.sin t : ℂ) * Complex.I_mul_I
  have he : (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  calc (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) *
        (((Real.exp g : ℂ) - Complex.I) *
          ((Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ))) *
          ((1 / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ) -
        ((Real.exp g : ℂ) + Complex.I) *
          ((Real.exp (-γ * t) : ℂ) * ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ))) *
          ((-1 / Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ))
    _ = ((((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ) /
          ((Real.sqrt (Real.exp (2 * g) + 1) : ℝ) : ℂ)) *
          ((Real.exp (-γ * t) : ℂ) *
            (((Real.exp g : ℂ) - Complex.I) * ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) +
             ((Real.exp g : ℂ) + Complex.I) *
               ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)))) := by
        push_cast; ring
    _ = ((Real.exp (-g) / (2 * Real.sqrt 2) : ℝ) : ℂ) *
          ((Real.exp (-γ * t) : ℂ) *
            (2 * ((Real.exp g : ℂ) * (Real.cos t : ℂ) - (Real.sin t : ℂ)))) := by
        rw [hcoeff, hid2]
    _ = (Real.exp (-γ * t) : ℂ) *
          ((((Real.exp (-g) : ℂ) * (Real.exp g : ℂ)) * (Real.cos t : ℂ) -
            (Real.exp (-g) : ℂ) * (Real.sin t : ℂ)) / (Real.sqrt 2 : ℂ)) := by
        push_cast; ring
    _ = (Real.exp (-γ * t) : ℂ) *
          (((Real.cos t - Real.exp (-g) * Real.sin t : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
        rw [he, one_mul]; push_cast; rfl

/-- At `t = 0`, `dimerTrajectory` equals `dimerInitState`. -/
theorem dimerTrajectory_zero (g γ : ℝ) : dimerTrajectory g γ 0 = dimerInitState := by
  ext i
  fin_cases i
  · simp [dimerTrajectory_apply_zero]
  · simp [dimerTrajectory_apply_one]

/-- `dimerTrajectory g γ` solves the linear dimer Schrödinger equation `i ψ'(t) = H_g ψ(t)`. -/
theorem hasDerivAt_dimerTrajectory (g γ t : ℝ) :
    HasDerivAt (dimerTrajectory g γ)
      (-Complex.I • ((hatanoNelson 2 g γ).toEuclideanLin (dimerTrajectory g γ t))) t := by
  have hc1 : HasDerivAt
      (fun s : ℝ ↦ ((Real.exp g : ℂ) - Complex.I) *
        Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (s : ℂ)))
      (((Real.exp g : ℂ) - Complex.I) *
        ((-Complex.I * (1 - Complex.I * (γ : ℂ))) *
          Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (1 - Complex.I * (γ : ℂ)) * (s : ℂ))
        (-Complex.I * (1 - Complex.I * (γ : ℂ))) t := by
      simpa using (hasDerivAt_ofReal_complex t).const_mul (-Complex.I * (1 - Complex.I * (γ : ℂ)))
    exact (hlin.cexp.const_mul ((Real.exp g : ℂ) - Complex.I)).congr_deriv (by ring)
  have hc2 : HasDerivAt
      (fun s : ℝ ↦ ((Real.exp g : ℂ) + Complex.I) *
        Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (s : ℂ)))
      (((Real.exp g : ℂ) + Complex.I) *
        ((-Complex.I * (-1 - Complex.I * (γ : ℂ))) *
          Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (-1 - Complex.I * (γ : ℂ)) * (s : ℂ))
        (-Complex.I * (-1 - Complex.I * (γ : ℂ))) t := by
      simpa using (hasDerivAt_ofReal_complex t).const_mul (-Complex.I * (-1 - Complex.I * (γ : ℂ)))
    exact (hlin.cexp.const_mul ((Real.exp g : ℂ) + Complex.I)).congr_deriv (by ring)
  have hd := ((hc1.smul_const (dimerEigenvector g 1)).sub
      (hc2.smul_const (dimerEigenvector g (-1)))).const_smul
    (((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ) : ℂ)
  refine hd.congr_deriv ?_
  let c : ℂ := ((2 : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt (Real.exp (-2 * g) + 1) : ℝ)
  let a : ℂ := ((Real.exp g : ℂ) - Complex.I) *
    Complex.exp (-Complex.I * (1 - Complex.I * (γ : ℂ)) * (t : ℂ))
  let b : ℂ := ((Real.exp g : ℂ) + Complex.I) *
    Complex.exp (-Complex.I * (-1 - Complex.I * (γ : ℂ)) * (t : ℂ))
  have hrhs : -Complex.I • ((hatanoNelson 2 g γ).toEuclideanLin (dimerTrajectory g γ t)) =
      c • ((-Complex.I * (a * (1 - Complex.I * (γ : ℂ)))) • dimerEigenvector g 1 -
        (-Complex.I * (b * (-1 - Complex.I * (γ : ℂ)))) • dimerEigenvector g (-1)) := by
    rw [dimerTrajectory_def]
    change -Complex.I • ((hatanoNelson 2 g γ).toEuclideanLin
        (c • (a • dimerEigenvector g 1 - b • dimerEigenvector g (-1)))) = _
    rw [map_smul, map_sub, map_smul, map_smul,
      hatanoNelson_two_toEuclideanLin_dimerEigenvector_one,
      hatanoNelson_two_toEuclideanLin_dimerEigenvector_neg_one,
      smul_comm (-Complex.I) c, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> congr 1 <;> ring
  rw [hrhs]
  congr 2
  · congr 1; dsimp only [a]; ring
  · congr 1; dsimp only [b]; ring

/-- Exact propagator action on `dimerInitState` via uniqueness of Eq. (3). -/
theorem propagator_two_apply_dimerInitState (g γ t : ℝ) :
    (propagator 2 g γ t).toEuclideanLin dimerInitState = dimerTrajectory g γ t := by
  have h := eq_propagator_apply_of_hasDerivAt (fun s ↦ hasDerivAt_dimerTrajectory g γ s) t
  rw [dimerTrajectory_zero] at h
  exact h.symm

/-- Exact optical power of the dimer trajectory (manuscript line 145):
`P(t) = e^{-γ t} (cos^2 t + cosh(2g) sin^2 t + sinh g sin(2t))^{1/2}`. -/
theorem power_dimerInitState (g γ t : ℝ) :
    power 2 g γ dimerInitState t =
      Real.exp (-γ * t) *
        Real.sqrt (Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 +
          Real.sinh g * Real.sin (2 * t)) := by
  rw [power_def, propagator_two_apply_dimerInitState, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, dimerTrajectory_apply_zero,
    dimerTrajectory_apply_one]
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
    mul_pow, div_pow, sq_abs, Real.sq_sqrt zero_le_two]
  have hid :
      Real.exp (-γ * t) ^ 2 * ((Real.cos t + Real.exp g * Real.sin t) ^ 2 / 2) +
        Real.exp (-γ * t) ^ 2 * ((Real.cos t - Real.exp (-g) * Real.sin t) ^ 2 / 2) =
      Real.exp (-γ * t) ^ 2 *
        (Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 + Real.sinh g * Real.sin (2 * t)) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.sin_two_mul]
    have h1 : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    have h2 : Real.exp (-(2 * g)) = Real.exp (-g) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]
    ring
  rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Exact small-time derivative `P'(0) = sinh g - γ` for `dimerInitState` (manuscript line 146). -/
theorem hasDerivAt_power_dimerInitState_zero (g γ : ℝ) :
    HasDerivAt (power 2 g γ dimerInitState) (Real.sinh g - γ) 0 := by
  have heq : power 2 g γ dimerInitState = fun t : ℝ ↦
      Real.exp (-γ * t) *
        Real.sqrt (Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 +
          Real.sinh g * Real.sin (2 * t)) := by
    funext t; exact power_dimerInitState g γ t
  rw [heq]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).fun_pow 2
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * g) * Real.sin t ^ 2) 0 0 := by
    simpa using ((Real.hasDerivAt_sin 0).fun_pow 2).const_mul (Real.cosh (2 * g))
  have hsin2t : HasDerivAt (fun t : ℝ ↦ Real.sinh g * Real.sin (2 * t)) (2 * Real.sinh g) 0 := by
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    simpa [mul_comm] using ((Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0 h2t).const_mul (Real.sinh g)
  have hq : HasDerivAt (fun t : ℝ ↦
      Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 + Real.sinh g * Real.sin (2 * t))
      (2 * Real.sinh g) 0 := (hcos.fun_add hsin2).fun_add hsin2t |>.congr_deriv (by ring)
  have hq0 : Real.cos 0 ^ 2 + Real.cosh (2 * g) * Real.sin 0 ^ 2 +
      Real.sinh g * Real.sin (2 * 0) ≠ 0 := by norm_num
  have hsqrt : HasDerivAt (fun t : ℝ ↦
      Real.sqrt (Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 +
        Real.sinh g * Real.sin (2 * t))) (Real.sinh g) 0 := by
    simpa [hq0, Real.sqrt_one] using hq.sqrt hq0
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-γ * t)) (-γ) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ -γ * t) (-γ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-γ)
    simpa using hl.exp
  exact (hexp.fun_mul hsqrt).congr_deriv (by norm_num; ring)

/-- Small-time second-order Taylor remainder `P(t) - (1 + (sinh g - γ) t) = O(t^2)` as `t → 0`. -/
theorem isBigO_power_dimerInitState_taylor (g γ : ℝ) :
    (fun t : ℝ ↦ power 2 g γ dimerInitState t - (1 + (Real.sinh g - γ) * t)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 2 := by
  let q : ℝ → ℝ := fun t ↦
    Real.cos t ^ 2 + Real.cosh (2 * g) * Real.sin t ^ 2 + Real.sinh g * Real.sin (2 * t)
  have hq_pos : 0 < q 0 := by simp [q]
  have hq_cd : ContDiff ℝ 3 q := by
    refine ((Real.contDiff_cos.pow 2).add
      (contDiff_const.mul (Real.contDiff_sin.pow 2))).add ?_
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hsqrt_cd : ContDiffAt ℝ 3 (fun t ↦ Real.sqrt (q t)) 0 :=
    (contDiffAt_id.sqrt hq_pos.ne').comp 0 hq_cd.contDiffAt
  have hexp_cd : ContDiffAt ℝ 3 (fun t : ℝ ↦ Real.exp (-γ * t)) 0 :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hf_cd : ContDiffAt ℝ 3 (power 2 g γ dimerInitState) 0 := by
    have heq : power 2 g γ dimerInitState = fun t : ℝ ↦ Real.exp (-γ * t) * Real.sqrt (q t) := by
      funext t; exact power_dimerInitState g γ t
    rw [heq]
    exact hexp_cd.mul hsqrt_cd
  have h2 := hf_cd.isBigO_sub_taylor_two
  have h3_le_2 : (fun t : ℝ ↦ ‖t - 0‖ ^ 3) =O[𝓝 0] fun t : ℝ ↦ t ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    simp only [sub_zero, norm_pow, Real.norm_eq_abs, abs_abs, one_mul]
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ 1 * |t| ^ 2 := mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
      _ = |t| ^ 2 := one_mul _
  let c2 : ℝ := (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 1 1
  have hquad : (fun t : ℝ ↦ (2⁻¹ : ℝ) •
      fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 (t - 0) (t - 0)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 2 := by
    have heq : (fun t : ℝ ↦ (2⁻¹ : ℝ) •
        fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 (t - 0) (t - 0)) =
        fun t : ℝ ↦ c2 * t ^ 2 := by
      funext t
      have ht : t - (0 : ℝ) = t • (1 : ℝ) := by simp
      have hL : fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 (t • (1 : ℝ)) =
          t • fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 1 := map_smul _ t 1
      have hR : (fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 1) (t • (1 : ℝ)) =
          t • fderiv ℝ (fderiv ℝ (power 2 g γ dimerInitState)) 0 1 1 := map_smul _ t 1
      rw [ht, hL, FunLike.coe_smul, Pi.smul_apply, hR]
      simp only [smul_eq_mul]
      dsimp only [c2]; ring
    rw [heq]
    exact Asymptotics.isBigO_const_mul_self c2 _ _
  have hsum := (h2.trans h3_le_2).add hquad
  have hf0 : power 2 g γ dimerInitState 0 = 1 := power_zero_of_norm_eq_one norm_dimerInitState
  have hfd : fderiv ℝ (power 2 g γ dimerInitState) 0 =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Real.sinh g - γ) := by
    ext
    change deriv (power 2 g γ dimerInitState) 0 = _
    rw [(hasDerivAt_power_dimerInitState_zero g γ).deriv]
    simp
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  simp only [hf0, hfd, sub_zero, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- Initial dimer amplification when `γ < sinh g`: there exists `t > 0` with `1 < P(t)`. -/
theorem exists_one_lt_power_dimerInitState_of_lt {g γ : ℝ} (hγ : γ < Real.sinh g) :
    ∃ t : ℝ, 0 < t ∧ 1 < power 2 g γ dimerInitState t := by
  have hslope : Tendsto (fun t : ℝ ↦ (power 2 g γ dimerInitState t - 1) / t)
      (𝓝[>] 0) (𝓝 (Real.sinh g - γ)) := by
    have h0 : power 2 g γ dimerInitState 0 = 1 := power_zero_of_norm_eq_one norm_dimerInitState
    have hs :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_power_dimerInitState_zero g γ)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ hy ↦ ne_of_gt hy)
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field, h0]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (power 2 g γ dimerInitState t - 1) / t :=
    hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hγ))
  obtain ⟨t, hpos, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hgt : 0 < power 2 g γ dimerInitState t - 1 := by
    have hm := mul_pos ht0 hpos
    rwa [mul_div_cancel₀ _ ht0.ne'] at hm
  exact ⟨t, ht0, by linarith⟩

/-- Asymptotic dimer decay: for `0 < γ`, `power 2 g γ dimerInitState t → 0` as `t → ∞`. -/
theorem tendsto_power_dimerInitState_atTop_of_pos {g γ : ℝ} (hγ : 0 < γ) :
    Tendsto (power 2 g γ dimerInitState) atTop (𝓝 0) := by
  let C : ℝ := Real.sqrt (1 + Real.cosh (2 * g) + |Real.sinh g|)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * C) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hγ) tendsto_id)
    simpa using h0.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun t ↦ by rw [power_def]; exact norm_nonneg _)
    (Eventually.of_forall fun t ↦ ?_)
  rw [power_dimerInitState]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
  have hc : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
  have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have h2 : Real.sinh g * Real.sin (2 * t) ≤ |Real.sinh g| :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hch : 0 ≤ Real.cosh (2 * g) := (Real.cosh_pos _).le
  nlinarith

end Dimer

/-! ### 3. Maximum Power Envelope, Asymptotic & Initial Phases, and Henrici Departure -/

section DynamicsAndHenrici

private lemma l2_opNorm_exp_rclike_eq_maxPower (N : ℕ) (g γ t : ℝ) :
    ‖exp ((RCLike.ofReal t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖ = maxPower N g γ t := by
  change ‖exp ((t : ℂ) • (-Complex.I • hatanoNelson N g γ))‖ = _
  rw [← propagator_eq_exp_smul_neg_I, maxPower_eq_l2_opNorm]

/-- Bound on individual state power in terms of `maxPower` and initial norm. -/
theorem power_le_maxPower_mul_norm (N : ℕ) (g γ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    power N g γ ψ₀ t ≤ maxPower N g γ t * ‖ψ₀‖ := by
  rw [power_def, maxPower_def, ← Matrix.toEuclideanCLM_apply]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (propagator N g γ t)).le_opNorm ψ₀

/-- Every unit-norm initial state satisfies `power N g γ ψ₀ t ≤ maxPower N g γ t`. -/
theorem power_le_maxPower {N : ℕ} (g γ : ℝ) {ψ₀ : EuclideanSpace ℂ (Fin N)} (hψ₀ : ‖ψ₀‖ = 1)
    (t : ℝ) :
    power N g γ ψ₀ t ≤ maxPower N g γ t := by
  simpa [hψ₀] using power_le_maxPower_mul_norm N g γ ψ₀ t

/-- Eq. (4): for `1 ≤ N`, `maxPower N g γ t = sup_{‖ψ₀‖ = 1} power N g γ ψ₀ t`. -/
theorem maxPower_eq_sSup_sphere (N : ℕ) (hN : 1 ≤ N) (g γ t : ℝ) :
    maxPower N g γ t =
      sSup ((fun ψ₀ : EuclideanSpace ℂ (Fin N) ↦ power N g γ ψ₀ t) '' Metric.sphere 0 1) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨v, hv1, -, hvnorm⟩ :=
    (propagator N g γ t).exists_unit_eigenvector_conjTranspose_mul_self
  have hmem : maxPower N g γ t ∈
      (fun ψ₀ : EuclideanSpace ℂ (Fin N) ↦ power N g γ ψ₀ t) '' Metric.sphere 0 1 := by
    refine ⟨v, by simpa [Metric.mem_sphere, dist_zero_right] using hv1, ?_⟩
    dsimp only
    rw [power_def, hvnorm, maxPower_eq_l2_opNorm]
  refine le_antisymm ?_ (csSup_le ⟨_, hmem⟩ ?_)
  · exact le_csSup ⟨maxPower N g γ t, by
      rintro _ ⟨ψ₀, hψ₀, rfl⟩
      exact power_le_maxPower g γ (by simpa [Metric.mem_sphere, dist_zero_right] using hψ₀) t⟩
      hmem
  · rintro _ ⟨ψ₀, hψ₀, rfl⟩
    exact power_le_maxPower g γ (by simpa [Metric.mem_sphere, dist_zero_right] using hψ₀) t

/-- Exact spectral ordinate `α(H_g) = -γ` for `1 ≤ N`, independent of `g`. -/
theorem spectralOrdinate_hatanoNelson {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    spectralOrdinate (hatanoNelson N g γ) = -γ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hmat : -Complex.I • hatanoNelson N g γ =
      Matrix.tridiagToeplitz N (-Complex.I * (Real.exp (-g) : ℂ)) (-(γ : ℂ))
        (-Complex.I * (Real.exp g : ℂ)) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hatanoNelson_def]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases h1 : i.1 + 1 = j.1
      · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ h1,
          Matrix.tridiagToeplitz_apply_upper _ _ _ h1]
      · rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)),
          Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega)), mul_zero]
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [Matrix.tridiagToeplitz_apply_self, Matrix.tridiagToeplitz_apply_self]
      calc -Complex.I * (-Complex.I * (γ : ℂ)) = (Complex.I * Complex.I) * (γ : ℂ) := by ring
        _ = -(γ : ℂ) := by rw [Complex.I_mul_I]; ring
    · by_cases h1 : j.1 + 1 = i.1
      · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ h1,
          Matrix.tridiagToeplitz_apply_lower _ _ _ h1]
      · rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega)),
          Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega)), mul_zero]
  have hs : (-Complex.I) ^ 2 =
      (-Complex.I * (Real.exp (-g) : ℂ)) * (-Complex.I * (Real.exp g : ℂ)) := by
    have hexp : (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    calc (-Complex.I) ^ 2 = (-Complex.I) ^ 2 * 1 := by ring
      _ = (-Complex.I) ^ 2 * ((Real.exp (-g) : ℂ) * (Real.exp g : ℂ)) := by rw [hexp]
      _ = (-Complex.I * (Real.exp (-g) : ℂ)) * (-Complex.I * (Real.exp g : ℂ)) := by ring
  have hcp := Matrix.charpoly_tridiagToeplitz_complex N
    (-Complex.I * (Real.exp (-g) : ℂ)) (-(γ : ℂ)) (-Complex.I * (Real.exp g : ℂ)) (-Complex.I) hs
  rw [← hmat] at hcp
  have hre (c : ℝ) : (-(γ : ℂ) + 2 * (-Complex.I) * (c : ℂ)).re = -γ := by
    simp [Complex.add_re, Complex.mul_re]
  have him : Complex.re '' {z : ℂ | (-Complex.I • hatanoNelson N g γ).charpoly.eval z = 0} =
      {-γ} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, hcp, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero]
    constructor
    · rintro ⟨z, ⟨j, rfl⟩, rfl⟩
      exact hre _
    · rintro rfl
      let j₀ : Fin N := ⟨0, hN⟩
      refine ⟨-(γ : ℂ) + 2 * (-Complex.I) *
          ((Real.cos (((j₀.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)) : ℝ) : ℂ),
        ⟨j₀, rfl⟩, hre _⟩
  rw [spectralOrdinate_def, Matrix.spectralAbscissa_complex_eq_sSup_charpoly, him, csSup_singleton]

/-- Lower asymptotic envelope bound `exp (-γ t) ≤ maxPower N g γ t` for `t ≥ 0`. -/
theorem exp_neg_mul_le_maxPower {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-γ * t) ≤ maxPower N g γ t := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have h := Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp (-Complex.I • hatanoNelson N g γ) ht
  rw [l2_opNorm_exp_rclike_eq_maxPower, ← spectralOrdinate_def,
    spectralOrdinate_hatanoNelson hN, mul_comm] at h
  exact h

/-- Asymptotic Lyapunov exponent: `t⁻¹ * log (maxPower N g γ t) → -γ` as `t → ∞`. -/
theorem tendsto_inv_mul_log_maxPower_atTop {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (maxPower N g γ t)) atTop (𝓝 (-γ)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have h := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop (-Complex.I • hatanoNelson N g γ)
  simp only [l2_opNorm_exp_rclike_eq_maxPower, ← spectralOrdinate_def,
    spectralOrdinate_hatanoNelson hN] at h
  exact h

/-- Asymptotic decay of maximum power when `0 < γ`. -/
theorem tendsto_maxPower_atTop_zero_of_pos {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (maxPower N g γ) atTop (𝓝 0) := by
  have hlim := tendsto_inv_mul_log_maxPower_atTop hN g γ
  have hev : ∀ᶠ t : ℝ in atTop, t⁻¹ * Real.log (maxPower N g γ t) < -γ / 2 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  have hbound : ∀ᶠ t : ℝ in atTop, maxPower N g γ t ≤ Real.exp (-(γ / 2) * t) := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht0
    have hpos : 0 < maxPower N g γ t :=
      lt_of_lt_of_le (Real.exp_pos _) (exp_neg_mul_le_maxPower hN g γ ht0.le)
    have hlog : Real.log (maxPower N g γ t) ≤ -(γ / 2) * t := by
      have hm := mul_lt_mul_of_pos_left ht ht0
      rw [mul_inv_cancel_left₀ ht0.ne'] at hm
      linarith
    exact (Real.log_le_iff_le_exp hpos).mp hlog
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(γ / 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr (half_pos hγ)) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
    (Eventually.of_forall fun t ↦ by rw [maxPower_def]; exact norm_nonneg _) hbound

/-- Asymptotic decay of every state's power when `0 < γ`. -/
theorem tendsto_power_atTop_zero_of_pos {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) :
    Tendsto (power N g γ ψ₀) atTop (𝓝 0) := by
  have hup : Tendsto (fun t : ℝ ↦ maxPower N g γ t * ‖ψ₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_maxPower_atTop_zero_of_pos hN g hγ).mul_const ‖ψ₀‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun t ↦ by rw [power_def]; exact norm_nonneg _)
    (Eventually.of_forall fun t ↦ power_le_maxPower_mul_norm N g γ ψ₀ t)

private lemma reactivity_eq_of_hermitianPart_tridiagToeplitz_imag {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (a d : ℝ)
    (hH : A.hermitianPart =
      Matrix.tridiagToeplitz N ((a : ℂ) * Complex.I) (d : ℂ) (-(a : ℂ) * Complex.I)) :
    A.reactivity = d + 2 * |a| * Real.cos (Real.pi / ((N : ℝ) + 1)) := by
  have hs : ((|a| : ℝ) : ℂ) ^ 2 = ((a : ℂ) * Complex.I) * (-(a : ℂ) * Complex.I) := by
    have ha : ((|a| : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 := by exact_mod_cast sq_abs a
    rw [ha]
    calc (a : ℂ) ^ 2 = -((a : ℂ) ^ 2 * (Complex.I * Complex.I)) := by
          rw [Complex.I_mul_I]; ring
      _ = ((a : ℂ) * Complex.I) * (-(a : ℂ) * Complex.I) := by ring
  have hcp := Matrix.charpoly_tridiagToeplitz_complex N
    ((a : ℂ) * Complex.I) (d : ℂ) (-(a : ℂ) * Complex.I) ((|a| : ℝ) : ℂ) hs
  rw [← hH] at hcp
  have hrange : Set.range (Matrix.isHermitian_hermitianPart A).eigenvalues =
      Set.range (Matrix.tridiagSymmEig N a d) := by
    ext x
    have hinj : x ∈ Set.range (Matrix.isHermitian_hermitianPart A).eigenvalues ↔
        (x : ℂ) ∈ RCLike.ofReal ''
          Set.range (Matrix.isHermitian_hermitianPart A).eigenvalues :=
      ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Complex.ofReal_injective hyx ▸ hy⟩
    rw [hinj, ← (Matrix.isHermitian_hermitianPart A).spectrum_eq_image_range,
      Matrix.mem_spectrum_iff_charpoly_eval_eq_zero, hcp, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, Complex.ofReal_injective ?_⟩
      rw [Matrix.tridiagSymmEig_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      exact hj.symm
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      rw [Matrix.tridiagSymmEig_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
  rw [Matrix.reactivity_complex_eq_sSup_eigenvalues_hermitianPart, hrange]
  have hmax : IsGreatest (Set.range (Matrix.tridiagSymmEig N a d))
      (Matrix.tridiagSymmEig N a d ⟨0, hN⟩) := by
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact Matrix.antitone_tridiagSymmEig N a d (Fin.le_def.mpr (Nat.zero_le _))
  rw [hmax.csSup_eq, Matrix.tridiagSymmEig_def]
  simp

private lemma hermitianPart_neg_I_smul_hatanoNelson (N : ℕ) (g γ : ℝ) :
    (-Complex.I • hatanoNelson N g γ).hermitianPart =
      Matrix.tridiagToeplitz N ((Real.sinh g : ℂ) * Complex.I) ((-γ : ℝ) : ℂ)
        (-(Real.sinh g : ℂ) * Complex.I) := by
  ext i j
  rw [Matrix.hermitianPart_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    hatanoNelson_def]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases h1 : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ h1,
        Matrix.tridiagToeplitz_apply_lower _ _ _ h1,
        Matrix.tridiagToeplitz_apply_upper _ _ _ h1]
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      rw [Real.sinh_eq]; push_cast; ring
    · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inl (by omega)
      have hd' : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := Or.inr (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd',
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd]
      simp
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [Matrix.tridiagToeplitz_apply_self, Matrix.tridiagToeplitz_apply_self]
    apply Complex.ext
    · simp; ring
    · simp
  · by_cases h1 : j.1 + 1 = i.1
    · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ h1,
        Matrix.tridiagToeplitz_apply_upper _ _ _ h1,
        Matrix.tridiagToeplitz_apply_lower _ _ _ h1]
      simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, Complex.conj_ofReal]
      rw [Real.sinh_eq]; push_cast; ring
    · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inr (by omega)
      have hd' : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := Or.inl (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd',
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd]
      simp

private lemma hermitianPart_I_smul_hatanoNelson (N : ℕ) (g γ : ℝ) :
    (Complex.I • hatanoNelson N g γ).hermitianPart =
      Matrix.tridiagToeplitz N (((-Real.sinh g : ℝ) : ℂ) * Complex.I) (γ : ℂ)
        (-((-Real.sinh g : ℝ) : ℂ) * Complex.I) := by
  have hneg : Complex.I • hatanoNelson N g γ = -(-Complex.I • hatanoNelson N g γ) := by
    rw [neg_smul, neg_neg]
  rw [hneg]
  ext i j
  have h1 := congrFun (congrFun (hermitianPart_neg_I_smul_hatanoNelson N g γ) i) j
  rw [Matrix.hermitianPart_apply, Matrix.neg_apply, Matrix.neg_apply, star_neg, ← neg_add,
    mul_neg, ← Matrix.hermitianPart_apply, h1]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · by_cases hup : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ hup,
        Matrix.tridiagToeplitz_apply_upper _ _ _ hup]
      push_cast; ring
    · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inl (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd, neg_zero]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp [Matrix.tridiagToeplitz_apply_self]
  · by_cases hlo : j.1 + 1 = i.1
    · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ hlo,
        Matrix.tridiagToeplitz_apply_lower _ _ _ hlo]
      push_cast; ring
    · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inr (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hd, neg_zero]

/-- Exact numerical ordinate (Eq. 6): `ω(H_g) = 2 sinh |g| cos(π / (N + 1)) - γ` for `1 ≤ N`. -/
theorem numericalOrdinate_hatanoNelson {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    numericalOrdinate (hatanoNelson N g γ) =
      2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) - γ := by
  rw [numericalOrdinate_def,
    reactivity_eq_of_hermitianPart_tridiagToeplitz_imag hN (Real.sinh g) (-γ)
      (hermitianPart_neg_I_smul_hatanoNelson N g γ),
    Real.abs_sinh]
  ring

/-- Upper numerical-ordinate envelope bound `maxPower N g γ t ≤ exp (t * ω(H_g))` for `0 ≤ t`. -/
theorem maxPower_le_exp_numericalOrdinate (N : ℕ) (g γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maxPower N g γ t ≤ Real.exp (t * numericalOrdinate (hatanoNelson N g γ)) := by
  have h := Matrix.l2_opNorm_exp_le_exp_smul_reactivity (-Complex.I • hatanoNelson N g γ) ht
  rw [l2_opNorm_exp_rclike_eq_maxPower, ← numericalOrdinate_def] at h
  exact h

/-- Eq. (5) right-hand derivative at `t = 0`:
`(maxPower N g γ t - 1) / t → ω(H_g)` as `t → 0⁺`. -/
theorem tendsto_maxPower_sub_one_div_nhdsGT {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    Tendsto (fun t : ℝ ↦ (maxPower N g γ t - 1) / t) (𝓝[>] 0)
      (𝓝 (numericalOrdinate (hatanoNelson N g γ))) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have h := Matrix.tendsto_l2_opNorm_exp_sub_one_div_nhdsGT (-Complex.I • hatanoNelson N g γ)
  simp only [l2_opNorm_exp_rclike_eq_maxPower, ← numericalOrdinate_def] at h
  exact h

/-- Initial logarithmic growth rate at `t = 0⁺` equals `ω(H_g)`. -/
theorem tendsto_inv_mul_log_maxPower_nhdsGT {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (maxPower N g γ t)) (𝓝[>] 0)
      (𝓝 (numericalOrdinate (hatanoNelson N g γ))) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have h := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_nhdsGT (-Complex.I • hatanoNelson N g γ)
  simp only [l2_opNorm_exp_rclike_eq_maxPower, ← numericalOrdinate_def] at h
  exact h

/-- Left-hand difference-quotient limit of `maxPower N g γ` at `t = 0⁻`:
`(maxPower N g γ t - 1) / t → -2 sinh |g| cos(π / (N + 1)) - γ`. -/
theorem tendsto_maxPower_sub_one_div_nhdsLT {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    Tendsto (fun t : ℝ ↦ (maxPower N g γ t - 1) / t) (𝓝[<] 0)
      (𝓝 (-2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) - γ)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hreact : (Complex.I • hatanoNelson N g γ).reactivity =
      2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) + γ := by
    rw [reactivity_eq_of_hermitianPart_tridiagToeplitz_imag hN (-Real.sinh g) γ
        (hermitianPart_I_smul_hatanoNelson N g γ), abs_neg, Real.abs_sinh]
    ring
  have hpos :=
    (Matrix.tendsto_l2_opNorm_exp_sub_one_div_nhdsGT (Complex.I • hatanoNelson N g γ)).neg
  have hneg_tend : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); exact neg_pos.mpr ht⟩
  have hcomp := hpos.comp hneg_tend
  rw [hreact, show -(2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) + γ) =
      -2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) - γ by ring] at hcomp
  refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
  have hprop : exp ((RCLike.ofReal (-t) : ℂ) • (Complex.I • hatanoNelson N g γ)) =
      propagator N g γ t := by
    change exp (((-t : ℝ) : ℂ) • (Complex.I • hatanoNelson N g γ)) = _
    rw [propagator_def, Complex.ofReal_neg, smul_smul]
    congr 2; ring
  dsimp only [Function.comp_def]
  rw [hprop, ← maxPower_eq_l2_opNorm]
  ring

/-- Non-differentiability witness for Eq. (5): when `2 ≤ N` and `g ≠ 0`, `maxPower N g γ` has
distinct right and left slopes at `t = 0`, so it is not two-sided differentiable at `0`. -/
theorem not_differentiableAt_maxPower_zero {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : g ≠ 0) (γ : ℝ) :
    ¬ DifferentiableAt ℝ (maxPower N g γ) 0 := by
  intro hdiff
  have h1 : 1 ≤ N := by omega
  have hslope : Tendsto (fun t : ℝ ↦ (maxPower N g γ t - 1) / t) (𝓝[≠] 0)
      (𝓝 (deriv (maxPower N g γ) 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    refine hs.congr fun t ↦ ?_
    simp [slope_def_field, maxPower_zero h1]
  have hgt := hslope.mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
  have hlt := hslope.mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_lt ht)
  have hR : deriv (maxPower N g γ) 0 = numericalOrdinate (hatanoNelson N g γ) :=
    tendsto_nhds_unique hgt (tendsto_maxPower_sub_one_div_nhdsGT h1 g γ)
  have hL : deriv (maxPower N g γ) 0 =
      -2 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) - γ :=
    tendsto_nhds_unique hlt (tendsto_maxPower_sub_one_div_nhdsLT h1 g γ)
  rw [numericalOrdinate_hatanoNelson h1] at hR
  have hzero : 4 * Real.sinh |g| * Real.cos (Real.pi / ((N : ℝ) + 1)) = 0 := by linarith
  have hsinh : 0 < Real.sinh |g| := Real.sinh_pos_iff.mpr (abs_pos.mpr hg)
  have hcos : 0 < Real.cos (Real.pi / ((N : ℝ) + 1)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hpi := Real.pi_pos
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      linarith [div_pos hpi hden]
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [Real.pi_pos]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hsinh) hcos]

/-- Exact transient amplification criterion: `∃ t > 0, 1 < maxPower N g γ t ↔ 0 < ω(H_g)`. -/
theorem exists_one_lt_maxPower_iff_numericalOrdinate_pos {N : ℕ} (g γ : ℝ) :
    (∃ t : ℝ, 0 < t ∧ 1 < maxPower N g γ t) ↔ 0 < numericalOrdinate (hatanoNelson N g γ) := by
  have h :=
    (Matrix.isReactive_iff_exists_one_lt_l2_opNorm_exp (-Complex.I • hatanoNelson N g γ)).symm
  simp only [l2_opNorm_exp_rclike_eq_maxPower, Matrix.isReactive_iff, ← numericalOrdinate_def] at h
  exact h

/-- For the normal lattice `g = 0`, `maxPower N 0 γ t = exp (-γ t)` for all `t ≥ 0`. -/
theorem maxPower_zero_eq_exp {N : ℕ} (hN : 1 ≤ N) {γ t : ℝ} (ht : 0 ≤ t) :
    maxPower N 0 γ t = Real.exp (-γ * t) := by
  refine le_antisymm ?_ (exp_neg_mul_le_maxPower hN 0 γ ht)
  have h := maxPower_le_exp_numericalOrdinate N 0 γ ht
  rw [numericalOrdinate_hatanoNelson hN, abs_zero, Real.sinh_zero, mul_zero, zero_mul, zero_sub,
    mul_comm] at h
  exact h

/-- Absence of transient amplification for normal dissipative lattices (`g = 0`, `0 ≤ γ`). -/
theorem maxPower_le_one_of_zero {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) :
    maxPower N 0 γ t ≤ 1 := by
  rw [maxPower_zero_eq_exp hN ht, Real.exp_le_one_iff]
  nlinarith

/-- For any dissipation `γ > 0`, there exist lattice size `N ≥ 2` and nonreciprocity `g > 0`
exhibiting positive numerical ordinate `ω(H_g) > 0`. -/
theorem exists_params_numericalOrdinate_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ (N : ℕ) (g : ℝ), 2 ≤ N ∧ 0 < g ∧ 0 < numericalOrdinate (hatanoNelson N g γ) := by
  let g : ℝ := Real.log (2 * γ + 3)
  have hg1 : 1 < 2 * γ + 3 := by linarith
  have hg : 0 < g := Real.log_pos hg1
  refine ⟨2, g, le_rfl, hg, ?_⟩
  rw [numericalOrdinate_hatanoNelson (by norm_num : 1 ≤ 2), abs_of_pos hg]
  have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
  rw [harg, Real.cos_pi_div_three]
  have hexp : Real.exp g = 2 * γ + 3 := Real.exp_log (by linarith)
  have hexp_neg : Real.exp (-g) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)
  have hsinh : γ + 1 < Real.sinh g := by
    rw [Real.sinh_eq, hexp]
    linarith
  linarith

/-- The reciprocal Hatano--Nelson matrix `H_0` is normal (`IsStarNormal`). -/
theorem isStarNormal_hatanoNelson_zero (N : ℕ) (γ : ℝ) :
    IsStarNormal (hatanoNelson N 0 γ) := by
  rw [← Matrix.selfCommutator_eq_zero_iff_isStarNormal, Matrix.selfCommutator_def, sub_eq_zero]
  have hH0 : hatanoNelson N 0 γ =
      Matrix.tridiagToeplitz N (1 : ℂ) (-Complex.I * (γ : ℂ)) 1 := by
    rw [hatanoNelson_def, neg_zero, Real.exp_zero, Complex.ofReal_one]
  have hconj : (hatanoNelson N 0 γ)ᴴ =
      hatanoNelson N 0 γ + (2 * Complex.I * (γ : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hatanoNelson_conjTranspose, neg_zero, Real.exp_zero, Complex.ofReal_one, hH0,
      Matrix.tridiagToeplitz_add_smul_one]
    congr 1; ring
  rw [hconj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

private lemma sum_offdiag_const (N : ℕ) (hN : 1 ≤ N) (a b : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      (if i.1 + 1 = j.1 then a else if j.1 + 1 = i.1 then b else 0)) =
      ((N : ℝ) - 1) * (a + b) := by
  have hsplit : (∑ i : Fin N, ∑ j : Fin N,
      (if i.1 + 1 = j.1 then a else if j.1 + 1 = i.1 then b else 0)) =
      (∑ i : Fin N, ∑ j : Fin N, if i.1 + 1 = j.1 then a else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j.1 + 1 = i.1 then b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hup : i.1 + 1 = j.1
    · have hlo : j.1 + 1 ≠ i.1 := by omega
      simp [hup, hlo]
    · by_cases hlo : j.1 + 1 = i.1 <;> simp [hup, hlo]
  have hupper (c : ℝ) : (∑ i : Fin N, ∑ j : Fin N, if i.1 + 1 = j.1 then c else 0) =
      ((N : ℝ) - 1) * c := by
    have hrow (i : Fin N) :
        (∑ j : Fin N, if i.1 + 1 = j.1 then c else 0) = if i.1 + 1 < N then c else 0 := by
      by_cases hi : i.1 + 1 < N
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        trans (if i.1 + 1 = (⟨i.1 + 1, hi⟩ : Fin N).1 then c else 0)
        · refine Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin N) (fun j _ hj ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hj
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ j.isLt) hi
    simp only [hrow]
    have hfilt : (∑ i : Fin N, if i.1 + 1 < N then c else 0) =
        ∑ _ ∈ Finset.univ.erase (⟨N - 1, by omega⟩ : Fin N), c := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      have := i.isLt
      omega
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  rw [hsplit, hupper a, Finset.sum_comm, hupper b]
  ring

private lemma sum_hatanoNelson_norm_sq_diff {N : ℕ} (hN : 1 ≤ N) (g γ : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
        (‖hatanoNelson N g γ i j‖ ^ 2 - ‖hatanoNelson N 0 γ i j‖ ^ 2)) =
      4 * ((N : ℝ) - 1) * (Real.sinh g) ^ 2 := by
  have hentry (i j : Fin N) :
      ‖hatanoNelson N g γ i j‖ ^ 2 - ‖hatanoNelson N 0 γ i j‖ ^ 2 =
        if i.1 + 1 = j.1 then Real.exp (2 * g) - 1
        else if j.1 + 1 = i.1 then Real.exp (-2 * g) - 1 else 0 := by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases h1 : i.1 + 1 = j.1
      · rw [hatanoNelson_apply_upper g γ h1, hatanoNelson_apply_upper 0 γ h1,
          ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Real.exp_zero, Complex.ofReal_one, norm_one,
          one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq,
          ← Real.exp_add, two_mul]
      · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inl (by omega)
        have hlo : j.1 + 1 ≠ i.1 := by omega
        rw [hatanoNelson_apply_of_dist_gt g γ hd, hatanoNelson_apply_of_dist_gt 0 γ hd]
        simp [h1, hlo]
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [hatanoNelson_apply_self, hatanoNelson_apply_self, sub_self]
      simp
    · by_cases h1 : j.1 + 1 = i.1
      · have hne : i.1 + 1 ≠ j.1 := by omega
        rw [hatanoNelson_apply_lower g γ h1, hatanoNelson_apply_lower 0 γ h1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          neg_zero, Real.exp_zero, Complex.ofReal_one, norm_one, one_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
        congr 2; ring
      · have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inr (by omega)
        have hup : i.1 + 1 ≠ j.1 := by omega
        rw [hatanoNelson_apply_of_dist_gt g γ hd, hatanoNelson_apply_of_dist_gt 0 γ hd]
        simp [h1, hup]
  simp_rw [hentry]
  rw [sum_offdiag_const N hN]
  have hcosh : (Real.exp (2 * g) - 1) + (Real.exp (-2 * g) - 1) = 4 * (Real.sinh g) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
    have h2 : Real.exp (-2 * g) = Real.exp (-g) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp : Real.exp g * Real.exp (-g) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]
    linear_combination 2 * hexp
  rw [hcosh]
  ring

/-- Henrici Frobenius trace identity (manuscript line 171):
`tr(H_gᴴ H_g - H_0ᴴ H_0) = 4 (N - 1) sinh^2 g`. -/
theorem trace_conjTranspose_mul_self_sub_hatanoNelson (N : ℕ) (hN : 1 ≤ N) (g γ : ℝ) :
    ((hatanoNelson N g γ)ᴴ * hatanoNelson N g γ -
        (hatanoNelson N 0 γ)ᴴ * hatanoNelson N 0 γ).trace =
      ((4 * ((N : ℝ) - 1) * (Real.sinh g) ^ 2 : ℝ) : ℂ) := by
  have htr (A : Matrix (Fin N) (Fin N) ℂ) :
      (Aᴴ * A).trace = ((∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [Matrix.trace_sub, htr, htr, ← Complex.ofReal_sub]
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  exact sum_hatanoNelson_norm_sq_diff hN g γ

/-- Exact Henrici squared departure from normality (manuscript line 171):
`Δ_F^2(H_g) = 4 (N - 1) sinh^2 g` for `1 ≤ N`. -/
theorem normalityDepartureSq_hatanoNelson (N : ℕ) (hN : 1 ≤ N) (g γ : ℝ) :
    (hatanoNelson N g γ).normalityDepartureSq = 4 * ((N : ℝ) - 1) * (Real.sinh g) ^ 2 := by
  have hchar : (hatanoNelson N g γ).charpoly = (hatanoNelson N 0 γ).charpoly := by
    have h1 : (1 : ℂ) ^ 2 = (Real.exp (-g) : ℂ) * (Real.exp g : ℂ) := by
      rw [one_pow, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    have h0 : (1 : ℂ) ^ 2 = (Real.exp (-0) : ℂ) * (Real.exp 0 : ℂ) := by simp
    rw [hatanoNelson_def, hatanoNelson_def,
      Matrix.charpoly_tridiagToeplitz_complex N _ _ _ 1 h1,
      Matrix.charpoly_tridiagToeplitz_complex N _ _ _ 1 h0]
  have hnorm0 : (hatanoNelson N 0 γ).normalityDepartureSq = 0 :=
    (Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal _).mpr
      (isStarNormal_hatanoNelson_zero N γ)
  rw [Matrix.normalityDepartureSq_def, hchar]
  rw [Matrix.normalityDepartureSq_def] at hnorm0
  have hsum : ((hatanoNelson N 0 γ).charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum =
      ∑ i : Fin N, ∑ j : Fin N, ‖hatanoNelson N 0 γ i j‖ ^ 2 := by
    linarith
  rw [hsum]
  simp_rw [← Finset.sum_sub_distrib]
  exact sum_hatanoNelson_norm_sq_diff hN g γ

/-- Exact Henrici departure from normality `d(H_g) = 2 √(N - 1) |sinh g|` for `1 ≤ N`. -/
theorem sqrt_normalityDepartureSq_hatanoNelson (N : ℕ) (hN : 1 ≤ N) (g γ : ℝ) :
    Real.sqrt (hatanoNelson N g γ).normalityDepartureSq =
      2 * Real.sqrt ((N : ℝ) - 1) * |Real.sinh g| := by
  rw [normalityDepartureSq_hatanoNelson N hN g γ]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  have hN0 : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [mul_assoc, h4, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two,
    Real.sqrt_mul hN0, Real.sqrt_sq_eq_abs, mul_assoc]

/-- Nonnegative-`g` specialization of Henrici's departure `2 √(N - 1) sinh g`
(manuscript line 171). -/
theorem sqrt_normalityDepartureSq_hatanoNelson_of_nonneg (N : ℕ) (hN : 1 ≤ N) {g : ℝ}
    (hg : 0 ≤ g) (γ : ℝ) :
    Real.sqrt (hatanoNelson N g γ).normalityDepartureSq =
      2 * Real.sqrt ((N : ℝ) - 1) * Real.sinh g := by
  rw [sqrt_normalityDepartureSq_hatanoNelson N hN g γ,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hg)]

end DynamicsAndHenrici

end Papers.arxiv_2206_11879
