module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_02156.ConfigSpaceCalculus
public import Papers.arxiv_2208_02156.EntropicDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Madelung–Schrödinger Equivalence and Hilbert-Space Bridge (`arXiv:2208.02156`, Section 2)

This module formalizes the second half of Section 2 of Ariel Caticha, *Entropic Dynamics and
Quantum "Measurement"* (`arXiv:2208.02156v1`), connecting the epistemic Hamilton equations to the
bilinear Hermitian kernel Hamiltonian, nonlocal and local Schrödinger equations, and the $L^2$
Hilbert-space Dirac representation:

1. **Madelung wave function and kinetic energy decomposition**: `madelungWavefn`
   ($\psi = \rho^{1/2} e^{i\phi/\hbar}$), `normSq_madelungWavefn`, `norm_sq_madelungWavefn`, and
   `madelung_kinetic_energy_split` (splitting $\frac{\hbar^2}{2m_n}\|\nabla_n\psi\|^2$ into the
   Hamilton–Jacobi kinetic term and Fisher-information quantum potential term).
2. **Bilinear Hermitian kernel energy and nonlocal Schrödinger equation (`Eqs. (4)–(5)`)**:
   `bilinearKernelEnergy`,
   `IsHermitianKernel`, `im_bilinearKernelEnergy_eq_zero_of_isHermitianKernel`,
   `IsNonlocalSchrodingerSolution`, `hasDerivAt_norm_sq_of_nonlocalSchrodinger`, and
   `total_prob_deriv_eq_zero_of_nonlocalSchrodinger`.
3. **Local $N$-particle Schrödinger equation and Madelung–Hamilton–Schrödinger equivalence
   (`Eqs. (3), (6)`)**: `IsLocalSchrodingerSolution`,
   `madelung_localSchrodinger_iff`, `continuity_of_localSchrodinger`, and
   `epistemicHamiltonSolution_of_localSchrodinger`.
4. **Hilbert-space Dirac bridge (`Eq. (7)`)**: `madelungL2`, `madelungL2_coeFn_ae`,
   `norm_sq_madelungL2`, `isNormalizedState_madelungL2`, `diracInner_eq_integral`,
   `integralKernelOperator`, and `diracInner_integralKernelOperator`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 238–274):
- Equation (4) (lines 242–243): `bilinearKernelEnergy`,
  `IsHermitianKernel`, `im_bilinearKernelEnergy_eq_zero_of_isHermitianKernel`.
- Equation (5) (lines 248–249): `IsNonlocalSchrodingerSolution`,
  `hasDerivAt_norm_sq_of_nonlocalSchrodinger`, `total_prob_deriv_eq_zero_of_nonlocalSchrodinger`.
- Equation (6) (lines 255–256): `IsLocalSchrodingerSolution`,
  `madelung_localSchrodinger_iff`, `continuity_of_localSchrodinger`,
  `epistemicHamiltonSolution_of_localSchrodinger`.
- Equation (7) (lines 270–272): `madelungL2`, `madelungL2_coeFn_ae`, `norm_sq_madelungL2`,
  `isNormalizedState_madelungL2`, `diracInner_eq_integral`, `integralKernelOperator`,
  `diracInner_integralKernelOperator`.

## Formalization notes

None in Section 2.
-/

open MeasureTheory Complex Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2208_02156

section MadelungAndSchrodinger

public section

/-- The Madelung polar decomposition of the quantum wave function
$\psi(x) = \rho(x)^{1/2} \exp(i \phi(x) / \hbar)$ (`main.tex:190, 224–225`). -/
@[expose]
noncomputable def madelungWavefn {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (x : ConfigSpace N) : ℂ :=
  (Real.sqrt (ρ x) : ℂ) * Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ))

/-- Definitional expansion of `madelungWavefn`. -/
lemma madelungWavefn_def {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ) (x : ConfigSpace N) :
    madelungWavefn hbar ρ φ x =
      (Real.sqrt (ρ x) : ℂ) * Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ)) :=
  rfl

/-- Squared modulus of `madelungWavefn` equals $\rho(x)$ whenever $\rho(x) \ge 0$. -/
@[simp]
lemma normSq_madelungWavefn {N : ℕ} (hbar : ℝ) {ρ φ : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hρ : 0 ≤ ρ x) :
    Complex.normSq (madelungWavefn hbar ρ φ x) = ρ x := by
  rw [madelungWavefn_def, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    mul_comm (Complex.I : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
    Real.mul_self_sqrt hρ]

/-- Squared Euclidean norm of `madelungWavefn` equals $\rho(x)$ whenever $\rho(x) \ge 0$. -/
@[simp]
lemma norm_sq_madelungWavefn {N : ℕ} (hbar : ℝ) {ρ φ : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hρ : 0 ≤ ρ x) :
    ‖madelungWavefn hbar ρ φ x‖ ^ 2 = ρ x := by
  rw [← Complex.normSq_eq_norm_sq, normSq_madelungWavefn hbar hρ]

private lemma hasFDerivAt_exp_phase {N : ℕ} (hbar : ℝ) {φ : ConfigSpace N → ℝ}
    {x : ConfigSpace N} (hφd : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun y ↦ Complex.exp (Complex.I * ((φ y / hbar : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ)) •
        ((Complex.I * ((hbar⁻¹ : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ φ x)))) x := by
  have h1 : HasFDerivAt (fun y ↦ φ y / hbar) (hbar⁻¹ • fderiv ℝ φ x) x := by
    simpa [div_eq_inv_mul] using hφd.hasFDerivAt.const_mul hbar⁻¹
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul Complex.I
  have h3 : Complex.I • (Complex.ofRealCLM.comp (hbar⁻¹ • fderiv ℝ φ x)) =
      (Complex.I * ((hbar⁻¹ : ℝ) : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ φ x)) := by
    ext v
    simp [mul_assoc]
  rw [h3] at h2
  exact (Complex.hasDerivAt_exp (Complex.I * ((φ x / hbar : ℝ) : ℂ))).complexToReal_fderiv.comp x h2

/-- Pointwise kinetic energy density of $\psi = \sqrt{\rho} e^{i\phi/\hbar}$ splits into
the classical Hamilton–Jacobi kinetic energy plus the Fisher-information quantum term:
$$\frac{\hbar^2}{2 m_n} \|\nabla_n \psi\|^2 =
  \frac{\rho}{2 m_n} \|\nabla_n \phi\|^2 + \frac{\hbar^2}{8 m_n \rho} \|\nabla_n \rho\|^2.$$ -/
theorem madelung_kinetic_energy_split {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar) (m : Fin N → ℝ)
    {ρ φ : ConfigSpace N → ℝ} {x : ConfigSpace N} (hρ : 0 < ρ x)
    (hρd : DifferentiableAt ℝ ρ x) (hφd : DifferentiableAt ℝ φ x) (n : Fin N) :
    (hbar ^ 2 / (2 * m n)) * (∑ a : Fin 3, ‖partialDeriv (madelungWavefn hbar ρ φ) n a x‖ ^ 2) =
      (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
        (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) := by
  let u : ConfigSpace N → ℂ := fun y ↦ (Real.sqrt (ρ y) : ℂ)
  have hu_fd : HasFDerivAt u
      (((2 * Real.sqrt (ρ x))⁻¹ : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ ρ x))) x := by
    have h1 := (Real.hasDerivAt_sqrt hρ.ne').comp_hasFDerivAt x hρd.hasFDerivAt
    refine (Complex.ofRealCLM.hasFDerivAt.comp x h1).congr_fderiv ?_
    ext v
    simp [one_div]
  have hψ_fd := hu_fd.mul (hasFDerivAt_exp_phase hbar hφd)
  have hfn : madelungWavefn hbar ρ φ =
      u * fun y ↦ Complex.exp (Complex.I * ((φ y / hbar : ℝ) : ℂ)) := rfl
  have hderiv_a : ∀ a : Fin 3,
      ‖partialDeriv (madelungWavefn hbar ρ φ) n a x‖ ^ 2 =
        ρ x * (partialDeriv φ n a x / hbar) ^ 2 + (partialDeriv ρ n a x) ^ 2 / (4 * ρ x) := by
    intro a
    rw [partialDeriv_def, hfn, hψ_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, u]
    rw [← partialDeriv_def, ← partialDeriv_def]
    have hfact :
        (Real.sqrt (ρ x) : ℂ) * (Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ)) *
          ((Complex.I * ((hbar⁻¹ : ℝ) : ℂ)) * ((partialDeriv φ n a x : ℝ) : ℂ))) +
        Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ)) *
          (((2 * Real.sqrt (ρ x))⁻¹ : ℂ) * ((partialDeriv ρ n a x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ)) *
          ((((partialDeriv ρ n a x / (2 * Real.sqrt (ρ x)) : ℝ) : ℂ)) +
            (((Real.sqrt (ρ x) * (partialDeriv φ n a x / hbar) : ℝ) : ℂ)) * Complex.I) := by
      push_cast; ring
    rw [hfact, norm_mul, mul_comm (Complex.I : ℂ) ((φ x / hbar : ℝ) : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_add_mul_I,
      Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, Real.sq_sqrt hρ.le, add_comm]
    ring
  simp_rw [hderiv_a]
  rw [norm_sq_particleGrad, norm_sq_particleGrad]
  simp only [mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_add]
  field_simp [hhbar.ne', hρ.ne']

/-- The bilinear Hermitian kernel Hamiltonian functional (`Eq. (4)`,
`main.tex:242–243`):
$$\tilde{H}[\psi, \psi^*] = \int d^{3N}x\, d^{3N}x'\, \psi^*(x)\,\hat{H}(x, x')\,\psi(x').$$ -/
@[expose]
noncomputable def bilinearKernelEnergy {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (ψ : ConfigSpace N → ℂ) : ℂ :=
  ∫ x, star (ψ x) * ∫ x', K x x' * ψ x'

/-- Definitional expansion of `bilinearKernelEnergy`. -/
lemma bilinearKernelEnergy_def {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (ψ : ConfigSpace N → ℂ) :
    bilinearKernelEnergy K ψ = ∫ x, star (ψ x) * ∫ x', K x x' * ψ x' :=
  rfl

/-- Hermiticity predicate for a configuration-space integral kernel
$\hat{H}(x', x) = \hat{H}(x, x')^*$ (`main.tex:242–243`). -/
@[expose]
def IsHermitianKernel {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ) : Prop :=
  ∀ x x', K x' x = star (K x x')

/-- Unfolding characterization of `IsHermitianKernel`. -/
@[simp, grind =]
lemma isHermitianKernel_iff {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ) :
    IsHermitianKernel K ↔ ∀ x x', K x' x = star (K x x') :=
  Iff.rfl

/-- When the kernel $\hat{H}(x, x')$ is Hermitian and the double integral is integrable on
$\mathcal{X} \times \mathcal{X}$, the bilinear Hamiltonian functional $\tilde{H}[\psi, \psi^*]$
is real-valued (`Eq. (4)`). -/
theorem im_bilinearKernelEnergy_eq_zero_of_isHermitianKernel {N : ℕ}
    {K : ConfigSpace N → ConfigSpace N → ℂ} (hK : IsHermitianKernel K)
    {ψ : ConfigSpace N → ℂ}
    (hint : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦
      star (ψ p.1) * (K p.1 p.2 * ψ p.2))) :
    (bilinearKernelEnergy K ψ).im = 0 := by
  have h1 : bilinearKernelEnergy K ψ =
      ∫ p : ConfigSpace N × ConfigSpace N, star (ψ p.1) * (K p.1 p.2 * ψ p.2) := by
    rw [bilinearKernelEnergy_def, Measure.volume_eq_prod, integral_prod _ hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      (integral_const_mul (star (ψ x)) (fun x' ↦ K x x' * ψ x')).symm)
  have hconj : star (bilinearKernelEnergy K ψ) = bilinearKernelEnergy K ψ := by
    change starRingEnd ℂ (bilinearKernelEnergy K ψ) = bilinearKernelEnergy K ψ
    have hint_conj : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦
        starRingEnd ℂ (star (ψ p.1) * (K p.1 p.2 * ψ p.2))) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint
    rw [h1, ← integral_conj, Measure.volume_eq_prod, integral_prod_symm _ hint_conj]
    have heq : (fun y ↦ ∫ x, starRingEnd ℂ (star (ψ x) * (K x y * ψ y))) =
        fun y ↦ ∫ x, star (ψ y) * (K y x * ψ x) := by
      ext y
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [← Complex.star_def, star_mul, star_star, hK x y]
      ring
    rw [heq, ← integral_prod _ hint, ← Measure.volume_eq_prod, ← h1]
  have him : -(bilinearKernelEnergy K ψ).im = (bilinearKernelEnergy K ψ).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- **Nonlocal linear Schrödinger equation** (`Eq. (5)`, `main.tex:248–249`):
$$i\hbar \frac{d\psi(x)}{dt} = \int d^{3N}x'\, \hat{H}(x, x')\, \psi(x').$$ -/
@[expose]
def IsNonlocalSchrodingerSolution {N : ℕ} (hbar : ℝ)
    (K : ConfigSpace N → ConfigSpace N → ℂ)
    (ψ : ℝ → ConfigSpace N → ℂ) (t : ℝ) (x : ConfigSpace N) : Prop :=
  Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t = ∫ x', K x x' * ψ t x'

/-- Unfolding characterization of `IsNonlocalSchrodingerSolution`. -/
@[simp, grind =]
lemma isNonlocalSchrodingerSolution_iff {N : ℕ} (hbar : ℝ)
    (K : ConfigSpace N → ConfigSpace N → ℂ)
    (ψ : ℝ → ConfigSpace N → ℂ) (t : ℝ) (x : ConfigSpace N) :
    IsNonlocalSchrodingerSolution hbar K ψ t x ↔
      Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t = ∫ x', K x x' * ψ t x' :=
  Iff.rfl

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (star (f t) * f').re) t := by
  have hnorm : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s * star (f s)).re := by
    ext s; rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hstar : HasDerivAt (fun s ↦ star (f s)) (star f') t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  rw [hnorm]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.mul hstar)).congr_deriv ?_
  simp only [Complex.reCLM_apply]
  set w := star (f t) * f'
  have hsw : f' * star (f t) = w := mul_comm _ _
  have hws : f t * star f' = star w := by simp [w, mul_comm]
  rw [hsw, hws, Complex.add_re, Complex.star_def, Complex.conj_re]; ring

/-- Pointwise density time derivative along a nonlocal Schrödinger solution (`Eq. (5)`):
$\partial_t |\psi_t(x)|^2 =
\frac{2}{\hbar} \mathrm{Im}\bigl(\psi_t^*(x) \int \hat{H}(x,x')\psi_t(x')\,dx'\bigr)$. -/
theorem hasDerivAt_norm_sq_of_nonlocalSchrodinger {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    {K : ConfigSpace N → ConfigSpace N → ℂ} {ψ : ℝ → ConfigSpace N → ℂ} {t : ℝ}
    {x : ConfigSpace N}
    (hψt : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hsch : IsNonlocalSchrodingerSolution hbar K ψ t x) :
    HasDerivAt (fun s ↦ ‖ψ s x‖ ^ 2)
      ((2 / hbar) * (star (ψ t x) * ∫ x', K x x' * ψ t x').im) t := by
  refine (hasDerivAt_norm_sq_complex hψt.hasDerivAt).congr_deriv ?_
  have hd : deriv (fun s ↦ ψ s x) t =
      -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * ∫ x', K x x' * ψ t x' := by
    rw [isNonlocalSchrodingerSolution_iff] at hsch
    have h1 := congrArg (fun z : ℂ ↦ -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * z) hsch
    calc deriv (fun s ↦ ψ s x) t
        = (-Complex.I * Complex.I) * (((hbar⁻¹ : ℝ) : ℂ) * (hbar : ℂ)) *
            deriv (fun s ↦ ψ s x) t := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hhbar.ne', Complex.ofReal_one, one_mul]
      _ = (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ)) *
            (Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t) := by ring
      _ = -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * ∫ x', K x x' * ψ t x' := h1
  set z : ℂ := star (ψ t x) * ∫ x', K x x' * ψ t x'
  have hmul : star (ψ t x) * deriv (fun s ↦ ψ s x) t =
      -Complex.I * (((hbar⁻¹ : ℝ) : ℂ) * z) := by rw [hd]; simp only [z]; ring
  rw [hmul, neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.im_ofReal_mul]; ring

/-- Total probability conservation for the nonlocal Schrödinger equation (`Eq. (5)`): when the
time derivative commutes with integration and the kernel is Hermitian, the total probability
derivative vanishes. -/
theorem total_prob_deriv_eq_zero_of_nonlocalSchrodinger {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    {K : ConfigSpace N → ConfigSpace N → ℂ} (hK : IsHermitianKernel K)
    {ψ : ℝ → ConfigSpace N → ℂ} {t : ℝ}
    (hψt : ∀ x, DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hsch : ∀ x, IsNonlocalSchrodingerSolution hbar K ψ t x)
    (hint : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦
      star (ψ t p.1) * (K p.1 p.2 * ψ t p.2)))
    (hint_x : Integrable (fun x ↦ star (ψ t x) * ∫ x', K x x' * ψ t x')) :
    ∫ x, deriv (fun s ↦ ‖ψ s x‖ ^ 2) t = 0 := by
  have hderiv : ∀ x, deriv (fun s ↦ ‖ψ s x‖ ^ 2) t =
      (2 / hbar) * (star (ψ t x) * ∫ x', K x x' * ψ t x').im :=
    fun x ↦ (hasDerivAt_norm_sq_of_nonlocalSchrodinger hhbar (hψt x) (hsch x)).deriv
  simp_rw [hderiv, integral_const_mul]
  have him : (∫ x, (star (ψ t x) * ∫ x', K x x' * ψ t x').im) =
      (bilinearKernelEnergy K (ψ t)).im := by
    rw [bilinearKernelEnergy_def]
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm hint_x
  rw [him, im_bilinearKernelEnergy_eq_zero_of_isHermitianKernel hK hint, mul_zero]

/-- **Local $N$-particle Schrödinger equation** (`Eq. (6)`, `main.tex:255–256`):
$$i\hbar \partial_t \psi = \sum_{n=1}^N \frac{-\hbar^2}{2 m_n} \nabla_n^2 \psi + V(x)\psi.$$ -/
@[expose]
def IsLocalSchrodingerSolution {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (V : ConfigSpace N → ℝ)
    (ψ : ℝ → ConfigSpace N → ℂ) (t : ℝ) (x : ConfigSpace N) : Prop :=
  Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t =
    (∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x) +
      (V x : ℂ) * ψ t x

/-- Unfolding characterization of `IsLocalSchrodingerSolution`. -/
@[simp, grind =]
lemma isLocalSchrodingerSolution_iff {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (V : ConfigSpace N → ℝ) (ψ : ℝ → ConfigSpace N → ℂ) (t : ℝ) (x : ConfigSpace N) :
    IsLocalSchrodingerSolution hbar m V ψ t x ↔
      Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t =
        (∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x) +
          (V x : ℂ) * ψ t x :=
  Iff.rfl

private lemma hasDerivAt_madelungWavefn_t {N : ℕ} (hbar : ℝ)
    {ρ φ : ℝ → ConfigSpace N → ℝ} {t : ℝ} {x : ConfigSpace N} (hρ : 0 < ρ t x)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hφt : DifferentiableAt ℝ (fun s ↦ φ s x) t) :
    HasDerivAt (fun s ↦ madelungWavefn hbar (ρ s) (φ s) x)
      (((deriv (fun s ↦ ρ s x) t / (2 * ρ t x) : ℝ) : ℂ) * madelungWavefn hbar (ρ t) (φ t) x +
        Complex.I * ((deriv (fun s ↦ φ s x) t / hbar : ℝ) : ℂ) *
          madelungWavefn hbar (ρ t) (φ t) x) t := by
  have hu : HasDerivAt (fun s ↦ (Real.sqrt (ρ s x) : ℂ))
      (((2 * Real.sqrt (ρ t x))⁻¹ * deriv (fun s ↦ ρ s x) t : ℝ) : ℂ) t := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_sqrt hρ.ne').comp t hρt.hasDerivAt)).congr_deriv ?_
    simp [one_div]
  have h1 : HasDerivAt (fun s ↦ φ s x / hbar) (hbar⁻¹ * deriv (fun s ↦ φ s x) t) t := by
    simpa [div_eq_inv_mul] using hφt.hasDerivAt.const_mul hbar⁻¹
  have h2 : HasDerivAt (fun s ↦ ((φ s x / hbar : ℝ) : ℂ))
      ((hbar⁻¹ * deriv (fun s ↦ φ s x) t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hθ : HasDerivAt (fun s ↦ Complex.I * ((φ s x / hbar : ℝ) : ℂ))
      (Complex.I * ((hbar⁻¹ * deriv (fun s ↦ φ s x) t : ℝ) : ℂ)) t :=
    h2.const_mul Complex.I
  have he := (Complex.hasDerivAt_exp (Complex.I * ((φ t x / hbar : ℝ) : ℂ))).comp t hθ
  refine (hu.mul he).congr_deriv ?_
  simp only [madelungWavefn_def, Function.comp_apply]
  have hsne : (Real.sqrt (ρ t x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hρ)
  have hρne : (ρ t x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  push_cast
  field_simp [hsne, hρne]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hρ.le]
  ring

private lemma partialDeriv_sqrt_eq {N : ℕ} {ρ : ConfigSpace N → ℝ} {y : ConfigSpace N}
    (hy : 0 < ρ y) (hρ : DifferentiableAt ℝ ρ y) (n : Fin N) (a : Fin 3) :
    partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y =
      (2 * Real.sqrt (ρ y))⁻¹ * partialDeriv ρ n a y := by
  have h1 := (Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y hρ.hasFDerivAt
  have hfn : (fun z ↦ Real.sqrt (ρ z)) = (fun x ↦ Real.sqrt x) ∘ ρ := rfl
  rw [partialDeriv_def, hfn, h1.fderiv, smul_apply, smul_eq_mul, one_div, ← partialDeriv_def]

private lemma partialDeriv_two_madelungWavefn {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    {ρ φ : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hρ_cont : ContinuousAt ρ x) (hρ : 0 < ρ x)
    (hρ1 : ∀ y, DifferentiableAt ℝ ρ y) (hφ1 : ∀ y, DifferentiableAt ℝ φ y)
    (n : Fin N) (a : Fin 3)
    (hρ2 : DifferentiableAt ℝ (fun y ↦ partialDeriv ρ n a y) x)
    (hφ2 : DifferentiableAt ℝ (fun y ↦ partialDeriv φ n a y) x) :
    partialDeriv (fun y ↦ partialDeriv (madelungWavefn hbar ρ φ) n a y) n a x =
      (((partialDeriv (fun y ↦ partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y) n a x /
          Real.sqrt (ρ x) - (partialDeriv φ n a x / hbar) ^ 2 : ℝ) : ℂ) +
      Complex.I * (((partialDeriv (fun y ↦ partialDeriv (φ ·) n a y) n a x / hbar +
        partialDeriv ρ n a x * partialDeriv φ n a x / (ρ x * hbar)) : ℝ) : ℂ)) *
      madelungWavefn hbar ρ φ x := by
  have hsqrt_pos : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr hρ
  have hsqrt_ne : Real.sqrt (ρ x) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_nhds : ∀ᶠ y in 𝓝 x, 0 < ρ y := hρ_cont.eventually (Ioi_mem_nhds hρ)
  have hpd1_eq : ∀ᶠ y in 𝓝 x, partialDeriv (madelungWavefn hbar ρ φ) n a y =
      (((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y : ℝ) : ℂ) +
        (Real.sqrt (ρ y) : ℂ) * Complex.I * ((partialDeriv φ n a y / hbar : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((φ y / hbar : ℝ) : ℂ)) := by
    filter_upwards [hsqrt_nhds] with y hy
    have hsd : DifferentiableAt ℝ (fun z ↦ Real.sqrt (ρ z)) y :=
      ((Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y (hρ1 y).hasFDerivAt).differentiableAt
    have hsu' : HasFDerivAt (fun z ↦ (Real.sqrt (ρ z) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ Real.sqrt (ρ z)) y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y hsd.hasFDerivAt
    have hmul := hsu'.mul (hasFDerivAt_exp_phase hbar (hφ1 y))
    have hfn : madelungWavefn hbar ρ φ = (fun z ↦ (Real.sqrt (ρ z) : ℂ)) *
        fun z ↦ Complex.exp (Complex.I * ((φ z / hbar : ℝ) : ℂ)) := rfl
    rw [partialDeriv_def, hfn, hmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, ← partialDeriv_def]
    rw [mul_left_comm (Real.sqrt (ρ y) : ℂ), ← mul_add, mul_comm (Complex.exp _)]
    refine congrArg (· * Complex.exp (Complex.I * ((φ y / hbar : ℝ) : ℂ))) ?_
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hsqrt_diff1 : DifferentiableAt ℝ (fun z ↦ Real.sqrt (ρ z)) x :=
    ((Real.hasDerivAt_sqrt hρ.ne').comp_hasFDerivAt x (hρ1 x).hasFDerivAt).differentiableAt
  have hsqrt_diff2 : DifferentiableAt ℝ
      (fun y ↦ partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y) x := by
    have heq_nhds : ∀ᶠ y in 𝓝 x, partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y =
        (2 * Real.sqrt (ρ y))⁻¹ * partialDeriv ρ n a y := by
      filter_upwards [hsqrt_nhds] with y hy; exact partialDeriv_sqrt_eq hy (hρ1 y) n a
    rw [EventuallyEq.differentiableAt_iff heq_nhds]
    exact ((hsqrt_diff1.const_mul 2).inv (by positivity)).mul hρ2
  let A : ConfigSpace N → ℂ := fun y ↦
    ((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y : ℝ) : ℂ) +
      (Real.sqrt (ρ y) : ℂ) * Complex.I * ((partialDeriv φ n a y / hbar : ℝ) : ℂ)
  let B : ConfigSpace N → ℂ := fun y ↦ Complex.exp (Complex.I * ((φ y / hbar : ℝ) : ℂ))
  have hA1 : DifferentiableAt ℝ
      (fun y ↦ ((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hsqrt_diff2
  have hA2 : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (ρ y) : ℂ) * Complex.I) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hsqrt_diff1).mul_const Complex.I
  have hφ_div : DifferentiableAt ℝ (fun y ↦ partialDeriv φ n a y / hbar) x := by
    simpa only [div_eq_inv_mul] using hφ2.const_mul hbar⁻¹
  have hA3 : DifferentiableAt ℝ (fun y ↦ ((partialDeriv φ n a y / hbar : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hφ_div
  have hA23 : DifferentiableAt ℝ
      (fun y ↦ ((Real.sqrt (ρ y) : ℂ) * Complex.I) * ((partialDeriv φ n a y / hbar : ℝ) : ℂ)) x :=
    hA2.mul hA3
  have hA : DifferentiableAt ℝ A x := hA1.add hA23
  have hB_fd := hasFDerivAt_exp_phase hbar (hφ1 x)
  rw [partialDeriv_def, Filter.EventuallyEq.fderiv_eq hpd1_eq, ← partialDeriv_def]
  change partialDeriv (fun y ↦ A y * B y) n a x = _
  rw [partialDeriv_mul hA hB_fd.differentiableAt n a]
  have hpA : partialDeriv A n a x =
      ((partialDeriv (fun y ↦ partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y) n a x : ℝ) : ℂ) +
      (((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a x : ℝ) : ℂ) * Complex.I *
        ((partialDeriv φ n a x / hbar : ℝ) : ℂ) +
       (Real.sqrt (ρ x) : ℂ) * Complex.I *
        ((partialDeriv (fun y ↦ partialDeriv φ n a y) n a x / hbar : ℝ) : ℂ)) := by
    change partialDeriv (fun y ↦
      ((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a y : ℝ) : ℂ) +
        ((Real.sqrt (ρ y) : ℂ) * Complex.I) * ((partialDeriv φ n a y / hbar : ℝ) : ℂ)) n a x = _
    rw [partialDeriv_add hA1 hA23 n a, partialDeriv_ofReal hsqrt_diff2 n a]
    congr 1; rw [partialDeriv_mul hA2 hA3 n a]
    have h1 : partialDeriv (fun y ↦ (Real.sqrt (ρ y) : ℂ) * Complex.I) n a x =
        ((partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a x : ℝ) : ℂ) * Complex.I := by
      have h1_fd : HasFDerivAt (fun y ↦ (Real.sqrt (ρ y) : ℂ) * Complex.I)
          (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ Real.sqrt (ρ z)) x))) x :=
        (Complex.ofRealCLM.hasFDerivAt.comp x hsqrt_diff1.hasFDerivAt).mul_const Complex.I
      rw [partialDeriv_def, h1_fd.fderiv]; simp [← partialDeriv_def, mul_comm]
    have h2 : partialDeriv (fun y ↦ ((partialDeriv φ n a y / hbar : ℝ) : ℂ)) n a x =
        ((partialDeriv (fun y ↦ partialDeriv φ n a y) n a x / hbar : ℝ) : ℂ) := by
      rw [partialDeriv_ofReal hφ_div n a]; congr 1
      have hdiv_fn : (fun y ↦ partialDeriv φ n a y / hbar) =
          fun y ↦ hbar⁻¹ • partialDeriv φ n a y := by ext y; rw [div_eq_inv_mul, smul_eq_mul]
      rw [hdiv_fn, partialDeriv_const_smul hbar⁻¹ hφ2 n a, smul_eq_mul, div_eq_inv_mul]
    rw [h1, h2]
  have hpB : partialDeriv B n a x = B x * Complex.I * ((partialDeriv φ n a x / hbar : ℝ) : ℂ) := by
    rw [partialDeriv_def, hB_fd.fderiv]; simp [B, ← partialDeriv_def, mul_assoc, div_eq_inv_mul]
  have hkey : partialDeriv ρ n a x =
      2 * Real.sqrt (ρ x) * partialDeriv (fun z ↦ Real.sqrt (ρ z)) n a x := by
    rw [partialDeriv_sqrt_eq hρ (hρ1 x) n a]; field_simp [hsqrt_ne]
  rw [hpA, hpB]; simp only [A, B, madelungWavefn_def]; rw [← mul_assoc _ (Real.sqrt (ρ x) : ℂ)]
  have hrearr : ∀ p r s e : ℂ, p * e + r * (e * Complex.I * s) = (p + r * Complex.I * s) * e :=
    fun p r s e ↦ by ring
  rw [hrearr]
  refine congrArg (· * Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ))) ?_
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one]
  · field_simp [hhbar.ne']; ring
  · rw [hkey]; field_simp [hsqrt_ne, hhbar.ne', hρ.ne']; ring_nf; rw [Real.sq_sqrt hρ.le]

/-- **Madelung–Hamilton–Schrödinger Equivalence** (`Eqs. (1), (3), (6)`, `main.tex:203–257`):
At any point $(t, x)$ with $\hbar > 0$, $m_n > 0$, and $\rho_t(x) > 0$, the Madelung wave function
$\psi_t(x) = \sqrt{\rho_t(x)} \exp(i\phi_t(x)/\hbar)$ satisfies the local $N$-particle Schrödinger
equation (`IsLocalSchrodingerSolution`) **if and only if** $(\rho, \phi)$ satisfies BOTH:
1. the continuity equation $\partial_t \rho_t(x) = -\partial_A (\rho_t v^A)$ (`Eq. (1)`), and
2. the quantum Hamilton–Jacobi equation
   $\partial_t \phi_t(x) = -\left(\sum_{n=1}^N \frac{1}{2m_n} \|\nabla_n\phi_t(x)\|^2 + V(x) +
   Q[\rho_t](x)\right)$ (`Eq. (3)`). -/
theorem madelung_localSchrodinger_iff {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    {m : Fin N → ℝ} (hm : ∀ n, 0 < m n) (V : ConfigSpace N → ℝ)
    (ρ φ : ℝ → ConfigSpace N → ℝ) {t : ℝ} {x : ConfigSpace N}
    (hρ_pos : 0 < ρ t x) (hρ_cont : ContinuousAt (ρ t) x)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hφt : DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hρ1 : ∀ y, DifferentiableAt ℝ (ρ t) y)
    (hφ1 : ∀ y, DifferentiableAt ℝ (φ t) y)
    (hρ2 : ∀ n a, DifferentiableAt ℝ (fun y ↦ partialDeriv (ρ t) n a y) x)
    (hφ2 : ∀ n a, DifferentiableAt ℝ (fun y ↦ partialDeriv (φ t) n a y) x)
    (hJ : DifferentiableAt ℝ (probCurrent m (ρ t) (φ t)) x) :
    IsLocalSchrodingerSolution hbar m V (fun s y ↦ madelungWavefn hbar (ρ s) (φ s) y) t x ↔
      IsContinuitySolution m ρ φ t x ∧
        deriv (fun s ↦ φ s x) t =
          - (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad (φ t) n x‖ ^ 2 +
            V x + quantumPotential hbar m (ρ t) x) := by
  let ψ : ℝ → ConfigSpace N → ℂ := fun s y ↦ madelungWavefn hbar (ρ s) (φ s) y
  have hψ_ne : ψ t x ≠ 0 := by
    intro h0
    have hnorm := norm_sq_madelungWavefn hbar hρ_pos.le (φ := φ t)
    change ‖ψ t x‖ ^ 2 = ρ t x at hnorm
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    linarith
  have ht_deriv : deriv (fun s ↦ ψ s x) t =
      (((deriv (fun s ↦ ρ s x) t / (2 * ρ t x) : ℝ) : ℂ) +
        Complex.I * ((deriv (fun s ↦ φ s x) t / hbar : ℝ) : ℂ)) * ψ t x := by
    rw [(hasDerivAt_madelungWavefn_t hbar hρ_pos hρt hφt).deriv]; ring
  have hlap : ∀ n : Fin N, particleLaplacian (ψ t) n x =
      (((particleLaplacian (fun y ↦ Real.sqrt (ρ t y)) n x / Real.sqrt (ρ t x) -
          ‖particleGrad (φ t) n x‖ ^ 2 / hbar ^ 2 : ℝ) : ℂ) +
        Complex.I * (((particleLaplacian (φ t) n x / hbar +
          ⟪particleGrad (ρ t) n x, particleGrad (φ t) n x⟫_ℝ / (ρ t x * hbar)) : ℝ) : ℂ)) *
        ψ t x := by
    intro n
    rw [particleLaplacian_def]
    have hterm : ∀ a : Fin 3,
        partialDeriv (fun y ↦ partialDeriv (ψ t) n a y) n a x =
          (((partialDeriv (fun y ↦ partialDeriv (fun z ↦ Real.sqrt (ρ t z)) n a y) n a x /
              Real.sqrt (ρ t x) - (partialDeriv (φ t) n a x / hbar) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((partialDeriv (fun y ↦ partialDeriv (φ t) n a y) n a x / hbar +
            partialDeriv (ρ t) n a x * partialDeriv (φ t) n a x / (ρ t x * hbar)) : ℝ) : ℂ)) *
            ψ t x := fun a ↦
      partialDeriv_two_madelungWavefn hhbar hρ_cont hρ_pos hρ1 hφ1 n a (hρ2 n a) (hφ2 n a)
    simp_rw [hterm, ← Finset.sum_mul]
    refine congrArg (· * ψ t x) ?_
    rw [particleLaplacian_def, norm_sq_particleGrad, particleLaplacian_def, inner_particleGrad]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, Complex.im_sum, Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const_zero, div_pow, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, one_mul]
  rw [isLocalSchrodingerSolution_iff]
  change Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t =
    (∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x) +
      (V x : ℂ) * ψ t x ↔ _
  rw [ht_deriv]
  simp_rw [hlap]
  have hfactor :
      (∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) *
        ((((particleLaplacian (fun y ↦ Real.sqrt (ρ t y)) n x / Real.sqrt (ρ t x) -
            ‖particleGrad (φ t) n x‖ ^ 2 / hbar ^ 2 : ℝ) : ℂ) +
          Complex.I * (((particleLaplacian (φ t) n x / hbar +
            ⟪particleGrad (ρ t) n x, particleGrad (φ t) n x⟫_ℝ / (ρ t x * hbar)) : ℝ) : ℂ)) *
          ψ t x)) + (V x : ℂ) * ψ t x =
      (((∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad (φ t) n x‖ ^ 2 +
          V x + quantumPotential hbar m (ρ t) x : ℝ) : ℂ) +
        Complex.I * (((-(hbar / 2) * ∑ n : Fin N, (m n)⁻¹ *
          (⟪particleGrad (ρ t) n x, particleGrad (φ t) n x⟫_ℝ / ρ t x +
            particleLaplacian (φ t) n x)) : ℝ) : ℂ)) * ψ t x := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← add_mul]
    refine congrArg (· * ψ t x) ?_
    rw [quantumPotential_def]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, Complex.im_sum, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]
    · rw [add_assoc (∑ n : Fin N, _), add_comm (V x), ← add_assoc,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine congrArg (· + V x) (Finset.sum_congr rfl fun n _ ↦ ?_)
      field_simp [hhbar.ne', (hm n).ne']; ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hhbar.ne', (hm n).ne', hρ_pos.ne']; ring
  rw [hfactor]
  have hlhs : Complex.I * (hbar : ℂ) *
      ((((deriv (fun s ↦ ρ s x) t / (2 * ρ t x) : ℝ) : ℂ) +
        Complex.I * ((deriv (fun s ↦ φ s x) t / hbar : ℝ) : ℂ)) * ψ t x) =
      (((- deriv (fun s ↦ φ s x) t : ℝ) : ℂ) +
        Complex.I * (((hbar * deriv (fun s ↦ ρ s x) t / (2 * ρ t x) : ℝ) : ℂ))) * ψ t x := by
    rw [← mul_assoc]
    refine congrArg (· * ψ t x) ?_
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, one_mul]
    · field_simp [hhbar.ne']
    · ring
  rw [hlhs, mul_left_inj' hψ_ne, isContinuitySolution_iff_expand m ρ φ (hρ1 x) hφ2 hJ]
  set A₁ : ℝ := - deriv (fun s ↦ φ s x) t
  set B₁ : ℝ := hbar * deriv (fun s ↦ ρ s x) t / (2 * ρ t x)
  set A₂ : ℝ := ∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad (φ t) n x‖ ^ 2 +
    V x + quantumPotential hbar m (ρ t) x
  set B₂ : ℝ := -(hbar / 2) * ∑ n : Fin N, (m n)⁻¹ *
    (⟪particleGrad (ρ t) n x, particleGrad (φ t) n x⟫_ℝ / ρ t x + particleLaplacian (φ t) n x)
  have hcomplex_eq : ((A₁ : ℂ) + Complex.I * (B₁ : ℂ) = (A₂ : ℂ) + Complex.I * (B₂ : ℂ)) ↔
      (A₁ = A₂ ∧ B₁ = B₂) := by
    rw [Complex.ext_iff]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul]
  rw [hcomplex_eq, and_comm]
  refine and_congr ?_ (by simp only [A₁, A₂]; constructor <;> intro h <;> linarith)
  have hne : hbar ≠ 0 := hhbar.ne'
  have hρne : ρ t x ≠ 0 := hρ_pos.ne'
  constructor
  · intro h
    have h1 : deriv (fun s ↦ ρ s x) t = (2 * ρ t x / hbar) * B₁ := by
      simp only [B₁]; field_simp [hne, hρne]
    rw [h1, h]; simp only [B₂, Finset.mul_sum]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hne, hρne]
  · intro h
    simp only [B₁, B₂]
    rw [h, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hne, hρne]

/-- Bridge from local Schrödinger solutions to the global epistemic Hamilton equations (`Eqs. (3),
(6)`): any smooth positive Madelung solution $(\rho, \phi)$ of the local $N$-particle Schrödinger
equation satisfies
`IsEpistemicHamiltonSolution (fun r p ↦ epistemicHamiltonian hbar m V r p) ρ φ t`. -/
theorem epistemicHamiltonSolution_of_localSchrodinger {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    {m : Fin N → ℝ} (hm : ∀ n, 0 < m n) {V : ConfigSpace N → ℝ} (hV : Continuous V)
    (ρ φ : ℝ → ConfigSpace N → ℝ) {t : ℝ}
    (hρ_pos : ∀ x, 0 < ρ t x) (hρ_cd : ContDiff ℝ 2 (ρ t)) (hφ_cd : ContDiff ℝ 2 (φ t))
    (hρt : ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hφt : ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hint_H : Integrable (fun x ↦ ∑ n : Fin N, (2 * m n)⁻¹ * (ρ t x * ‖particleGrad (φ t) n x‖ ^ 2 +
      (hbar ^ 2 / 4) * (ρ t x)⁻¹ * ‖particleGrad (ρ t) n x‖ ^ 2) + V x * ρ t x))
    (hsch : ∀ x, IsLocalSchrodingerSolution hbar m V
      (fun s y ↦ madelungWavefn hbar (ρ s) (φ s) y) t x) :
    IsEpistemicHamiltonSolution (fun r p ↦ epistemicHamiltonian hbar m V r p) ρ φ t := by
  have hρ1 : ContDiff ℝ 1 (ρ t) := hρ_cd.of_le one_le_two
  have hφ1 : ContDiff ℝ 1 (φ t) := hφ_cd.of_le one_le_two
  have hρ_fd : ContDiff ℝ 1 (fderiv ℝ (ρ t)) := ((contDiff_succ_iff_fderiv (n := 1)).mp hρ_cd).2.2
  have hφ_fd : ContDiff ℝ 1 (fderiv ℝ (φ t)) := ((contDiff_succ_iff_fderiv (n := 1)).mp hφ_cd).2.2
  have hρ2 : ∀ n a x, DifferentiableAt ℝ (fun y ↦ partialDeriv (ρ t) n a y) x :=
    fun n a x ↦ by
      simp only [partialDeriv_def]
      exact (hρ_fd.clm_apply contDiff_const).differentiable one_ne_zero x
  have hφ2 : ∀ n a x, DifferentiableAt ℝ (fun y ↦ partialDeriv (φ t) n a y) x :=
    fun n a x ↦ by
      simp only [partialDeriv_def]
      exact (hφ_fd.clm_apply contDiff_const).differentiable one_ne_zero x
  have hJ_diff : ∀ x, DifferentiableAt ℝ (probCurrent m (ρ t) (φ t)) x := by
    have hJ_sum : probCurrent m (ρ t) (φ t) = fun x ↦ ∑ k : Fin N, ∑ b : Fin 3,
        (ρ t x * ((m k)⁻¹ * partialDeriv (φ t) k b x)) • coordVec N k b := by
      ext x; rw [eq_sum_coordVec (probCurrent m (ρ t) (φ t) x)]; simp only [probCurrent_apply]
    rw [hJ_sum]; intro x
    exact DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      ((hρ1.differentiable one_ne_zero x).mul
        ((hφ2 k b x).const_mul (m k)⁻¹)).smul_const (coordVec N k b)
  have heq : ∀ x, IsContinuitySolution m ρ φ t x ∧ deriv (fun s ↦ φ s x) t =
      - (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad (φ t) n x‖ ^ 2 +
        V x + quantumPotential hbar m (ρ t) x) :=
    fun x ↦ (madelung_localSchrodinger_iff hhbar hm V ρ φ (hρ_pos x)
      hρ_cd.continuous.continuousAt (hρt x) (hφt x)
      (fun y ↦ hρ1.differentiable one_ne_zero y) (fun y ↦ hφ1.differentiable one_ne_zero y)
      (fun n a ↦ hρ2 n a x) (fun n a ↦ hφ2 n a x) (hJ_diff x)).mp (hsch x)
  refine ⟨?_, ?_⟩
  · have hfun : (fun x ↦ deriv (fun s ↦ ρ s x) t) =
        fun x ↦ - configDiv (probCurrent m (ρ t) (φ t)) x := by ext x; exact (heq x).1
    rw [hfun]
    exact hasFunctionalDeriv_epistemicHamiltonian_phi hbar m V (ρ t) (φ t) hρ1 hφ_cd hint_H
  · have hfun : (fun x ↦ - deriv (fun s ↦ φ s x) t) =
        fun x ↦ (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad (φ t) n x‖ ^ 2) +
          V x + quantumPotential hbar m (ρ t) x := by ext x; rw [(heq x).2, neg_neg]
    rw [hfun]
    exact hasFunctionalDeriv_epistemicHamiltonian_rho hbar (fun n ↦ (hm n).ne') V (ρ t) (φ t)
      hV hρ_pos hρ_cd hφ1 hint_H

/-- Unconditional quantum probability conservation for any $C^2$ solution of the local
Schrödinger equation (`Eq. (6)`): $\partial_t |\psi_t(x)|^2 = -\partial_A J_t^A(x)$ where
$J_t^{(n,a)}(x) = \frac{\hbar}{m_n}
\mathrm{Im}\bigl(\overline{\psi_t(x)}\partial_{(n,a)}\psi_t(x)\bigr)$. -/
theorem continuity_of_localSchrodinger {N : ℕ} {hbar : ℝ} (hhbar : 0 < hbar)
    (m : Fin N → ℝ) (V : ConfigSpace N → ℝ) (ψ : ℝ → ConfigSpace N → ℂ)
    {t : ℝ} {x : ConfigSpace N}
    (hψt : DifferentiableAt ℝ (fun s ↦ ψ s x) t)
    (hψ1 : ∀ y, DifferentiableAt ℝ (ψ t) y)
    (hψ2 : ∀ n a, DifferentiableAt ℝ (fun y ↦ partialDeriv (ψ t) n a y) x)
    (hsch : IsLocalSchrodingerSolution hbar m V ψ t x) :
    deriv (fun s ↦ ‖ψ s x‖ ^ 2) t =
      - ∑ n : Fin N, ∑ a : Fin 3,
        partialDeriv
          (fun y ↦ (hbar / m n) * (star (ψ t y) * partialDeriv (ψ t) n a y).im) n a x := by
  have hdt : deriv (fun s ↦ ‖ψ s x‖ ^ 2) t = 2 * (star (ψ t x) * deriv (fun s ↦ ψ s x) t).re :=
    (hasDerivAt_norm_sq_complex hψt.hasDerivAt).deriv
  have hsch_solve : deriv (fun s ↦ ψ s x) t =
      -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) *
        ((∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x) +
          (V x : ℂ) * ψ t x) := by
    rw [isLocalSchrodingerSolution_iff] at hsch
    have hne : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
    calc deriv (fun s ↦ ψ s x) t
        = (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ)) *
            (Complex.I * (hbar : ℂ) * deriv (fun s ↦ ψ s x) t) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (-Complex.I) ((hbar⁻¹ : ℝ) : ℂ),
            mul_assoc ((hbar⁻¹ : ℝ) : ℂ) (-Complex.I) Complex.I]; simp [hne]
      _ = _ := congrArg (fun z : ℂ ↦ -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * z) hsch
  rw [hdt, hsch_solve]
  have hV_im : (star (ψ t x) * (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * ((V x : ℂ) * ψ t x))).re = 0 := by
    have h1 : star (ψ t x) * (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * ((V x : ℂ) * ψ t x)) =
        -(Complex.I * ((hbar⁻¹ * V x * Complex.normSq (ψ t x) : ℝ) : ℂ)) :=
      calc star (ψ t x) * (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * ((V x : ℂ) * ψ t x))
          = -Complex.I * ((hbar⁻¹ : ℝ) : ℂ) * (V x : ℂ) * (ψ t x * starRingEnd ℂ (ψ t x)) := by
            rw [Complex.star_def]; ring
        _ = -(Complex.I * ((hbar⁻¹ * V x * Complex.normSq (ψ t x) : ℝ) : ℂ)) := by
            rw [Complex.mul_conj]; push_cast; ring
    simp only [h1, Complex.neg_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have hprod_lhs : 2 * (star (ψ t x) * (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ) *
      ((∑ n : Fin N, ((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x) +
        (V x : ℂ) * ψ t x))).re =
      - ∑ n : Fin N, (hbar / m n) * (star (ψ t x) * particleLaplacian (ψ t) n x).im := by
    rw [mul_add, mul_add, Complex.add_re, hV_im, add_zero, Finset.mul_sum, Finset.mul_sum,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    set z := star (ψ t x) * particleLaplacian (ψ t) n x
    have hterm : star (ψ t x) * (-Complex.I * ((hbar⁻¹ : ℝ) : ℂ) *
        (((-(hbar ^ 2) / (2 * m n) : ℝ) : ℂ) * particleLaplacian (ψ t) n x)) =
        Complex.I * (((hbar / (2 * m n) : ℝ) : ℂ) * z) := by
      simp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hhbar.ne']
    rw [hterm, Complex.I_mul_re, Complex.im_ofReal_mul]; ring
  rw [hprod_lhs]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [particleLaplacian_def, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hstar_y : DifferentiableAt ℝ (fun y ↦ star (ψ t y)) x :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x (hψ1 x)
  have him_pd : partialDeriv (fun y ↦ (hbar / m n) * (star (ψ t y) * partialDeriv (ψ t) n a y).im)
      n a x =
      (hbar / m n) * (partialDeriv (fun y ↦ star (ψ t y) * partialDeriv (ψ t) n a y) n a x).im := by
    have hmul_diff : DifferentiableAt ℝ (fun y ↦ star (ψ t y) * partialDeriv (ψ t) n a y) x :=
      hstar_y.mul (hψ2 n a)
    have him_diff : DifferentiableAt ℝ
        (fun y ↦ (star (ψ t y) * partialDeriv (ψ t) n a y).im) x :=
      Complex.imCLM.differentiableAt.comp x hmul_diff
    change partialDeriv
      (fun y ↦ (hbar / m n) • (star (ψ t y) * partialDeriv (ψ t) n a y).im) n a x = _
    rw [partialDeriv_const_smul (hbar / m n) him_diff n a, smul_eq_mul]
    congr 1
    have him_fd : fderiv ℝ (fun y ↦ (star (ψ t y) * partialDeriv (ψ t) n a y).im) x =
        Complex.imCLM.comp (fderiv ℝ (fun y ↦ star (ψ t y) * partialDeriv (ψ t) n a y) x) :=
      (Complex.imCLM.hasFDerivAt.comp x hmul_diff.hasFDerivAt).fderiv
    rw [partialDeriv_def, him_fd, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
      ← partialDeriv_def]
  rw [him_pd, partialDeriv_mul hstar_y (hψ2 n a) n a, Complex.add_im]
  have hp_star : partialDeriv (fun y ↦ star (ψ t y)) n a x * partialDeriv (ψ t) n a x =
      (((Complex.normSq (partialDeriv (ψ t) n a x) : ℝ) : ℂ)) := by
    have hcd : fderiv ℝ (fun y ↦ star (ψ t y)) x =
        Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (ψ t) x) :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (hψ1 x).hasFDerivAt).fderiv
    rw [partialDeriv_def, hcd, ContinuousLinearMap.comp_apply]
    simp [← partialDeriv_def, mul_comm, Complex.mul_conj]
  rw [hp_star, Complex.ofReal_im, zero_add]

end

end MadelungAndSchrodinger

section HilbertSpaceBridge

public section

private lemma madelungWavefn_memLp {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hφ_meas : Measurable φ) :
    MemLp (madelungWavefn hbar ρ φ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · have h1 : AEStronglyMeasurable (fun x ↦ (Real.sqrt (ρ x) : ℂ)) volume :=
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp_aemeasurable
        hρ_int.aemeasurable).aestronglyMeasurable
    have hc : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const : Continuous (fun _ : ℝ ↦ Complex.I)).mul Complex.continuous_ofReal)
    have h2 : AEStronglyMeasurable
        (fun x ↦ Complex.exp (Complex.I * ((φ x / hbar : ℝ) : ℂ))) volume :=
      (hc.measurable.comp_aemeasurable (hφ_meas.div_const hbar).aemeasurable).aestronglyMeasurable
    exact h1.mul h2
  · simpa [norm_sq_madelungWavefn hbar (hρ_nonneg _)] using hρ_int

/-- Lifts a square-integrable Madelung pair $(\rho, \phi)$ into the genuine
$L^2(\mathcal{X}, \mathbb{C})$ Hilbert space `ConfigL2Space N` (`Eq. (7)`, `main.tex:270`). -/
noncomputable def madelungL2 {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ)
    (hφ_meas : Measurable φ) : ConfigL2Space N :=
  MemLp.toLp (madelungWavefn hbar ρ φ)
    (madelungWavefn_memLp hbar ρ φ hρ_nonneg hρ_int hφ_meas)

/-- Pointwise a.e. identification $\langle x \mid \psi \rangle = \psi(x)$ for `madelungL2`
(`Eq. (7)`, `main.tex:270–271`). -/
lemma madelungL2_coeFn_ae {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hφ_meas : Measurable φ) :
    (madelungL2 hbar ρ φ hρ_nonneg hρ_int hφ_meas : ConfigSpace N → ℂ) =ᵐ[volume]
      madelungWavefn hbar ρ φ :=
  MemLp.coeFn_toLp _

private lemma norm_sq_L2_eq_integral {N : ℕ} (ψ : ConfigL2Space N) :
    ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  have h1 : (‖ψ‖ ^ 2 : ℂ) = ⟪ψ, ψ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [L2.inner_def] at h1
  have hae : (fun x ↦ ⟪ψ x, ψ x⟫_ℂ) = fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [inner_self_eq_norm_sq_to_K]; simp
  have hint_c : ∫ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hae, hint_c, ← Complex.ofReal_pow] at h1
  exact Complex.ofReal_injective h1

/-- Squared $L^2$ norm of `madelungL2` equals $\int_{\mathcal{X}} \rho(x)\,dx$. -/
theorem norm_sq_madelungL2 {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hφ_meas : Measurable φ) :
    ‖madelungL2 hbar ρ φ hρ_nonneg hρ_int hφ_meas‖ ^ 2 = ∫ x, ρ x := by
  rw [norm_sq_L2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [madelungL2_coeFn_ae hbar ρ φ hρ_nonneg hρ_int hφ_meas] with x hx
  rw [hx, norm_sq_madelungWavefn hbar (hρ_nonneg x)]

/-- Normalization theorem (`Eq. (7)`): if $\int_{\mathcal{X}} \rho(x)\,dx = 1$, then the Madelung
wave function `madelungL2` is a normalized quantum state `QuantumInformation.IsNormalizedState` in
$L^2(\mathcal{X}, \mathbb{C})$. -/
theorem isNormalizedState_madelungL2 {N : ℕ} (hbar : ℝ) (ρ φ : ConfigSpace N → ℝ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hφ_meas : Measurable φ)
    (hprob : ∫ x, ρ x = 1) :
    QuantumInformation.IsNormalizedState (madelungL2 hbar ρ φ hρ_nonneg hρ_int hφ_meas) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_madelungL2 hbar ρ φ hρ_nonneg hρ_int hφ_meas, hprob]

/-- Dirac inner product bridge (`Eq. (7)`, `main.tex:270–271`): for any
$\psi, \varphi \in L^2(\mathcal{X}, \mathbb{C})$,
$\langle \psi \mid \varphi \rangle = \int d^{3N}x\, \psi^*(x)\varphi(x)$. -/
theorem diracInner_eq_integral {N : ℕ} (ψ φ : ConfigL2Space N) :
    ⟪ψ, φ⟫_ℂ = ∫ x, star (ψ x) * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

private lemma norm_integral_mul_sq_le {N : ℕ} {f g : ConfigSpace N → ℂ}
    (hf : Integrable (fun y ↦ ‖f y‖ ^ 2)) (hg : Integrable (fun y ↦ ‖g y‖ ^ 2))
    (hfg : Integrable (fun y ↦ f y * g y)) :
    ‖∫ y, f y * g y‖ ^ 2 ≤ (∫ y, ‖f y‖ ^ 2) * (∫ y, ‖g y‖ ^ 2) := by
  have hnorm_le : ‖∫ y, f y * g y‖ ≤ ∫ y, ‖f y‖ * ‖g y‖ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun y ↦ f y * g y)
  set A : ℝ := ∫ y, ‖f y‖ ^ 2
  set B : ℝ := ∫ y, ‖f y‖ * ‖g y‖
  set C : ℝ := ∫ y, ‖g y‖ ^ 2
  have hfg_norm : Integrable (fun y ↦ ‖f y‖ * ‖g y‖) := by simpa only [norm_mul] using hfg.norm
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hpt : (fun y ↦ (‖f y‖ - t * ‖g y‖) ^ 2) =
        fun y ↦ ‖f y‖ ^ 2 - 2 * t * (‖f y‖ * ‖g y‖) + t ^ 2 * ‖g y‖ ^ 2 := by ext y; ring
    have hge : 0 ≤ ∫ y, (‖f y‖ - t * ‖g y‖) ^ 2 := integral_nonneg fun y ↦ sq_nonneg _
    rw [hpt] at hge
    erw [integral_add (hf.sub (hfg_norm.const_mul (2 * t))) (hg.const_mul (t ^ 2)),
      integral_sub hf (hfg_norm.const_mul (2 * t))] at hge
    rw [integral_const_mul, integral_const_mul] at hge; exact hge
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at hq
        have hcalc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
          field_simp [mul_ne_zero two_ne_zero hBne]
        linarith
      rw [hB0, hC0, mul_zero, sq, mul_zero]
    · have hC_pos : 0 < C :=
        lt_of_le_of_ne (integral_nonneg fun y ↦ sq_nonneg _) (Ne.symm hC0)
      have hq := hquad (B / C)
      have hdiv : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hC0]; ring
      rw [hdiv] at hq; rw [← div_le_iff₀ hC_pos]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hB2

private lemma integralKernelOperator_ae_integrable {N : ℕ}
    (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ : ConfigL2Space N) :
    ∀ᵐ x ∂volume, Integrable (fun x' ↦ K x x' * ψ x') := by
  have hψ_int : Integrable (fun x' ↦ ‖ψ x'‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  have hK_x_meas : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun x' ↦ K x x') volume := by
    filter_upwards [Measure.ae_ae_of_ae_prod hK_meas.ae_eq_mk] with x hx
    exact ⟨fun x' ↦ hK_meas.mk (Function.uncurry K) (x, x'),
      hK_meas.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hx⟩
  filter_upwards [hK_hs.prod_right_ae, hK_x_meas] with x hx_int hx_meas
  refine Integrable.mono' ((hx_int.add hψ_int).const_mul (1 / 2))
    (hx_meas.mul (Lp.aestronglyMeasurable ψ)) (Filter.Eventually.of_forall fun x' ↦ ?_)
  rw [norm_mul]; simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖K x x'‖ - ‖ψ x'‖)]

private lemma integralKernelOperator_memLp {N : ℕ}
    (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ : ConfigL2Space N) :
    MemLp (fun x ↦ ∫ x', K x x' * ψ x') 2 volume := by
  have hT_meas : AEStronglyMeasurable (fun x ↦ ∫ x', K x x' * ψ x') volume :=
    (hK_meas.mul ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hψ_int : Integrable (fun x' ↦ ‖ψ x'‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  refine (memLp_two_iff_integrable_sq_norm hT_meas).mpr (Integrable.mono'
    (hK_hs.integral_prod_left.mul_const (∫ x', ‖ψ x'‖ ^ 2)) (hT_meas.norm.pow 2) ?_)
  filter_upwards [hK_hs.prod_right_ae,
    integralKernelOperator_ae_integrable K hK_meas hK_hs ψ] with x hx_int hx_prod
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_integral_mul_sq_le hx_int hψ_int hx_prod

private lemma integralKernelOperator_norm_le {N : ℕ}
    (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ : ConfigL2Space N) :
    ‖MemLp.toLp (fun x ↦ ∫ x', K x x' * ψ x')
        (integralKernelOperator_memLp K hK_meas hK_hs ψ)‖ ≤
      Real.sqrt (∫ p : ConfigSpace N × ConfigSpace N, ‖K p.1 p.2‖ ^ 2) * ‖ψ‖ := by
  have hψ_int : Integrable (fun x' ↦ ‖ψ x'‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  have hmem := integralKernelOperator_memLp K hK_meas hK_hs ψ
  have hnorm_sq_T : ‖hmem.toLp (fun x ↦ ∫ x', K x x' * ψ x')‖ ^ 2 =
      ∫ x, ‖∫ x', K x x' * ψ x'‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral]
    exact integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hmem] with x hx; rw [hx])
  have hprod : (∫ x, ∫ x', ‖K x x'‖ ^ 2) = ∫ p : ConfigSpace N × ConfigSpace N, ‖K p.1 p.2‖ ^ 2 :=
    (integral_prod _ hK_hs).symm
  have hle_sq : ‖hmem.toLp (fun x ↦ ∫ x', K x x' * ψ x')‖ ^ 2 ≤
      (∫ p : ConfigSpace N × ConfigSpace N, ‖K p.1 p.2‖ ^ 2) * ‖ψ‖ ^ 2 := by
    rw [hnorm_sq_T, norm_sq_L2_eq_integral ψ, ← hprod, ← integral_mul_const]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
      (hK_hs.integral_prod_left.mul_const _) ?_
    filter_upwards [hK_hs.prod_right_ae,
      integralKernelOperator_ae_integrable K hK_meas hK_hs ψ] with x hx_int hx_prod
    exact norm_integral_mul_sq_le hx_int hψ_int hx_prod
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hle_sq

private lemma integralKernelOperator_map_add {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ₁ ψ₂ : ConfigL2Space N) :
    (integralKernelOperator_memLp K hK_meas hK_hs (ψ₁ + ψ₂)).toLp
        (fun x ↦ ∫ x', K x x' * (ψ₁ + ψ₂) x') =
      (integralKernelOperator_memLp K hK_meas hK_hs ψ₁).toLp (fun x ↦ ∫ x', K x x' * ψ₁ x') +
      (integralKernelOperator_memLp K hK_meas hK_hs ψ₂).toLp (fun x ↦ ∫ x', K x x' * ψ₂ x') := by
  let m := integralKernelOperator_memLp K hK_meas hK_hs
  ext
  filter_upwards [MemLp.coeFn_toLp (m (ψ₁ + ψ₂)), Lp.coeFn_add ((m ψ₁).toLp _) ((m ψ₂).toLp _),
    MemLp.coeFn_toLp (m ψ₁), MemLp.coeFn_toLp (m ψ₂),
    integralKernelOperator_ae_integrable K hK_meas hK_hs ψ₁,
    integralKernelOperator_ae_integrable K hK_meas hK_hs ψ₂] with x hx12 hadd hx1 hx2 hK1 hK2
  rw [hx12, hadd, Pi.add_apply, hx1, hx2, ← integral_add hK1 hK2]
  exact integral_congr_ae (by
    filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x' hx'; rw [hx', Pi.add_apply, mul_add])

private lemma integralKernelOperator_map_smul {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (c : ℂ) (ψ : ConfigL2Space N) :
    (integralKernelOperator_memLp K hK_meas hK_hs (c • ψ)).toLp
        (fun x ↦ ∫ x', K x x' * (c • ψ) x') =
      c • (integralKernelOperator_memLp K hK_meas hK_hs ψ).toLp (fun x ↦ ∫ x', K x x' * ψ x') := by
  let m := integralKernelOperator_memLp K hK_meas hK_hs
  ext
  filter_upwards [MemLp.coeFn_toLp (m (c • ψ)), Lp.coeFn_smul c ((m ψ).toLp _),
    MemLp.coeFn_toLp (m ψ)] with x hxc hsmul hx
  rw [hxc, hsmul, Pi.smul_apply, smul_eq_mul, hx, ← integral_const_mul]
  exact integral_congr_ae (by
    filter_upwards [Lp.coeFn_smul c ψ] with x' hx'
    rw [hx', Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- Hilbert–Schmidt integral kernel operator $\hat{H}$ on $L^2(\mathcal{X}, \mathbb{C})$ defined by
$(\hat{H}\psi)(x) = \int d^{3N}x'\, \hat{H}(x, x') \psi(x')$ (`Eq. (7)`, `main.tex:271–272`),
for any square-integrable kernel $\hat{H} \in L^2(\mathcal{X} \times \mathcal{X}, \mathbb{C})$. -/
noncomputable def integralKernelOperator {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2)) :
    ConfigL2Space N →L[ℂ] ConfigL2Space N :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        (integralKernelOperator_memLp K hK_meas hK_hs ψ).toLp (fun x ↦ ∫ x', K x x' * ψ x')
      map_add' := integralKernelOperator_map_add K hK_meas hK_hs
      map_smul' := integralKernelOperator_map_smul K hK_meas hK_hs }
    (Real.sqrt (∫ p : ConfigSpace N × ConfigSpace N, ‖K p.1 p.2‖ ^ 2))
    (integralKernelOperator_norm_le K hK_meas hK_hs)

/-- Pointwise a.e. evaluation of `integralKernelOperator`. -/
@[simp]
lemma integralKernelOperator_apply_ae {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ : ConfigL2Space N) :
    (integralKernelOperator K hK_meas hK_hs ψ : ConfigSpace N → ℂ) =ᵐ[volume]
      fun x ↦ ∫ x', K x x' * ψ x' := by
  rw [integralKernelOperator, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp (integralKernelOperator_memLp K hK_meas hK_hs ψ)

/-- Dirac matrix-element identity $\langle \psi \mid \hat{H} \mid \varphi \rangle =
\int d^{3N}x\, \psi^*(x) \int d^{3N}x'\, \hat{H}(x, x') \varphi(x')$ (`Eq. (7)`,
`main.tex:271–272`). -/
theorem diracInner_integralKernelOperator {N : ℕ} (K : ConfigSpace N → ConfigSpace N → ℂ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_hs : Integrable (fun p : ConfigSpace N × ConfigSpace N ↦ ‖K p.1 p.2‖ ^ 2))
    (ψ φ : ConfigL2Space N) :
    ⟪ψ, integralKernelOperator K hK_meas hK_hs φ⟫_ℂ =
      ∫ x, star (ψ x) * ∫ x', K x x' * φ x' := by
  rw [diracInner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [integralKernelOperator_apply_ae K hK_meas hK_hs φ] with x hx
  rw [hx]

end

end HilbertSpaceBridge

end Papers.arxiv_2208_02156
