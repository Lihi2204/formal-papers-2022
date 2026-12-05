module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_09386.OpticalMetrology
public import Papers.arxiv_2208_09386.SpreadingChannel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Squeezed-Vacuum Optical Metrology, Bessel `I_0` Average, and Quantum Advantage

This module completes Section 2 and the optical instantiation of Appendix B of
Górecki–Riccardi–Maccone, *Quantum metrology of noisy spreading channels*
(`arXiv:2208.09386`, `main.tex`), on top of `OpticalMetrology`,
`SpreadingChannel`, and TauCeti's modified Bessel function
(`TauCeti.Analysis.SpecialFunctions.BesselI`):

* Bogoliubov transformations for `S(r)` (`annihilationCLM_squeeze`, `creationCLM_squeeze`),
  squeezed-vacuum mean photon number `N = sinh²(r)` (`bosonicMeanPhoton_squeezedVacuum`), exact
  fixed-`φ` QFI `8 (cos(2φ) cosh(r) sinh(r) + sinh²(r) + 1/2)` (`dispPureQFI_squeezedVacuum`;
  `main.tex:370`), and saturation `F̄_Q(|r, 0⟩) = 8(N + 1/2)` (`dispAvgQFI_squeezedVacuum`;
  `main.tex:372–373`).
* Anti-squeezing + vacuum photodetection equivalence (`squeezedVacuum_antiSqueeze_eq`;
  `main.tex:491`), exact squeezed overlap `exp(-α²(cos²φ e^{2r} + sin²φ e^{-2r}))`
  (`squeezedVacuum_displacement_overlap_sq`; `main.tex:388`), and the exact Bessel `I_0` phase
  average `e^{-α² cosh(2r)} I_0(α² sinh(2r)) = e^{-α²(2N+1)} I_0(2 α² √(N(N+1)))`
  (`squeezedVacuum_avgOverlap_eq_besselI`, `squeezedVacuum_avgOverlap_eq_besselI_photonNumber`;
  `main.tex:390–391`).
* Strict monotonicity on `[0, ∞)` (`strictAntiOn_squeezedAvgOverlap`), unique global maximum
  likelihood recovery (`squeezedAvgOverlap_unique_mle`; `main.tex:404–413`), and small-`α`
  asymptotic self-projection optimality (`squeezed_selfProjection_isBigO`; `main.tex:398–399`).
* Quantum advantage ratio `2 N + 1` over coherent states and classical mixtures
  (`quantum_advantage_qfi_ratio`, `quantum_advantage_fock_qfi_ratio`,
  `dispAvgQFI_classical_mixture_eq_four`; `main.tex:456–465`) and optical phase-symmetrization
  (`optical_symmetrization_eq`; `main.tex:725`).
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory SchwartzMap ContinuousLinearMap Complex Filter Asymptotics
open scoped SchwartzMap Real Topology

/-! ### Bogoliubov transformations for the squeezing operator `S(r)` -/

/-- Bogoliubov action of `positionCLM` on `squeezeSchwartz r`. -/
private lemma positionCLM_squeeze (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    positionCLM (squeezeSchwartz r f) =
      ((Real.exp (-r) : ℝ) : ℂ) • squeezeSchwartz r (positionCLM f) := by
  ext x
  simp only [positionCLM_apply, squeezeSchwartz_apply, smul_apply, smul_eq_mul]
  have hexp : (Real.exp (-r) : ℂ) * (Real.exp r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  calc
    (x : ℂ) * ((Real.exp (r / 2) : ℂ) * f (Real.exp r * x))
      = ((Real.exp (-r) : ℂ) * (Real.exp r : ℂ)) * (x : ℂ) *
          ((Real.exp (r / 2) : ℂ) * f (Real.exp r * x)) := by rw [hexp, one_mul]
    _ = _ := by push_cast; ring

/-- Bogoliubov action of `derivComplexCLM` on `squeezeSchwartz r`. -/
private lemma derivComplexCLM_squeeze (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    derivComplexCLM (squeezeSchwartz r f) =
      ((Real.exp r : ℝ) : ℂ) • squeezeSchwartz r (derivComplexCLM f) := by
  ext x
  simp only [derivComplexCLM_apply, squeezeSchwartz_apply, smul_apply, smul_eq_mul]
  have hfun : (⇑(squeezeSchwartz r f) : ℝ → ℂ) =
      fun y : ℝ ↦ (Real.exp (r / 2) : ℂ) * f (Real.exp r * y) :=
    funext fun y ↦ squeezeSchwartz_apply r f y
  rw [hfun]
  have hcomp : HasDerivAt (fun y : ℝ ↦ f (Real.exp r * y))
      ((Real.exp r : ℂ) * deriv f (Real.exp r * x)) x := by
    have h1 := (f.differentiableAt (x := Real.exp r * x)).hasDerivAt.scomp x
      ((hasDerivAt_id' x).const_mul (Real.exp r))
    simpa only [Function.comp_def, Complex.real_smul, mul_one] using h1
  rw [(hcomp.const_mul (Real.exp (r / 2) : ℂ)).deriv]
  ring

/-- **Bogoliubov transformation of `a`**:
`a (S(r) f) = S(r) (cosh r • a f - sinh r • a† f)`. -/
theorem annihilationCLM_squeeze (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    annihilationCLM (squeezeSchwartz r f) =
      squeezeSchwartz r ((Real.cosh r : ℂ) • annihilationCLM f -
        (Real.sinh r : ℂ) • creationCLM f) := by
  have he_neg : (Real.exp (-r) : ℂ) = (Real.cosh r : ℂ) - (Real.sinh r : ℂ) := by
    exact_mod_cast (show Real.exp (-r) = Real.cosh r - Real.sinh r by
      rw [Real.cosh_eq, Real.sinh_eq]; ring)
  have he_pos : (Real.exp r : ℂ) = (Real.cosh r : ℂ) + (Real.sinh r : ℂ) := by
    exact_mod_cast (show Real.exp r = Real.cosh r + Real.sinh r by
      rw [Real.cosh_eq, Real.sinh_eq]; ring)
  ext x
  rw [annihilationCLM_eq, creationCLM_eq]
  simp only [smul_apply, add_apply, sub_apply, map_sub, map_smul, map_add,
    positionCLM_squeeze, derivComplexCLM_squeeze, smul_eq_mul]
  rw [he_neg, he_pos]
  ring

/-- **Bogoliubov transformation of `a†`**:
`a† (S(r) f) = S(r) (cosh r • a† f - sinh r • a f)`. -/
theorem creationCLM_squeeze (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    creationCLM (squeezeSchwartz r f) =
      squeezeSchwartz r ((Real.cosh r : ℂ) • creationCLM f -
        (Real.sinh r : ℂ) • annihilationCLM f) := by
  have he_neg : (Real.exp (-r) : ℂ) = (Real.cosh r : ℂ) - (Real.sinh r : ℂ) := by
    exact_mod_cast (show Real.exp (-r) = Real.cosh r - Real.sinh r by
      rw [Real.cosh_eq, Real.sinh_eq]; ring)
  have he_pos : (Real.exp r : ℂ) = (Real.cosh r : ℂ) + (Real.sinh r : ℂ) := by
    exact_mod_cast (show Real.exp r = Real.cosh r + Real.sinh r by
      rw [Real.cosh_eq, Real.sinh_eq]; ring)
  ext x
  rw [annihilationCLM_eq, creationCLM_eq]
  simp only [smul_apply, add_apply, sub_apply, map_sub, map_smul, map_add,
    positionCLM_squeeze, derivComplexCLM_squeeze, smul_eq_mul]
  rw [he_neg, he_pos]
  ring

/-! ### Squeezed vacuum photon number and QFI saturation (`main.tex:367–373`) -/

/-- Action of `a` on squeezed vacuum: `a |r, 0⟩ = -sinh r • S(r) |1⟩`. -/
theorem annihilationCLM_squeezedVacuum (r : ℝ) :
    annihilationCLM (squeezedVacuumSchwartz r) =
      (-(Real.sinh r : ℂ)) • squeezeSchwartz r (fockSchwartz 1) := by
  rw [squeezedVacuumSchwartz_eq, annihilationCLM_squeeze, annihilationCLM_fockSchwartz,
    creationCLM_fockSchwartz]
  simp

/-- Mean photon number of squeezed vacuum: `⟨r, 0 | a† a | r, 0⟩ = sinh²(r)` (`main.tex:372`). -/
theorem bosonicMeanPhoton_squeezedVacuum (r : ℝ) :
    bosonicMeanPhoton (squeezedVacuumSchwartz r) = Real.sinh r ^ 2 := by
  rw [bosonicMeanPhoton_eq_expect, bosonicExpect_eq_re, schwartzInner_numberCLM,
    annihilationCLM_squeezedVacuum, schwartzInner_smul_left, schwartzInner_smul_right,
    schwartzInner_squeeze, schwartzInner_fockSchwartz]
  simp only [↓reduceIte, mul_one, star_neg, Complex.star_def, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_neg, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- **Squeezed-vacuum fixed-`φ` QFI** (`main.tex:370`):
`F_Q(D(α, φ) |r, 0⟩) = 8 (cos(2φ) cosh(r) sinh(r) + sinh²(r) + 1/2)`. -/
theorem dispPureQFI_squeezedVacuum (r φ : ℝ) :
    dispPureQFI (squeezedVacuumSchwartz r) φ =
      8 * (Real.cos (2 * φ) * Real.cosh r * Real.sinh r + Real.sinh r ^ 2 + 1 / 2) := by
  have ha :
      schwartzInner (squeezedVacuumSchwartz r)
        (annihilationCLM (squeezedVacuumSchwartz r)) = 0 := by
    rw [annihilationCLM_squeezedVacuum, schwartzInner_smul_right, squeezedVacuumSchwartz_eq,
      schwartzInner_squeeze, schwartzInner_fockSchwartz]
    simp
  have ha_dag :
      schwartzInner (squeezedVacuumSchwartz r) (creationCLM (squeezedVacuumSchwartz r)) = 0 := by
    rw [← schwartzInner_annihilation_left, annihilationCLM_squeezedVacuum, schwartzInner_smul_left,
      squeezedVacuumSchwartz_eq, schwartzInner_squeeze, schwartzInner_fockSchwartz]
    simp
  have ha2 : schwartzInner (squeezedVacuumSchwartz r)
      (annihilationCLM (annihilationCLM (squeezedVacuumSchwartz r))) =
      -((Real.sinh r * Real.cosh r : ℝ) : ℂ) := by
    rw [annihilationCLM_squeezedVacuum, map_smul, annihilationCLM_squeeze,
      annihilationCLM_fockSchwartz, creationCLM_fockSchwartz]
    rw [map_sub, map_smul, map_smul, map_smul, map_smul,
      schwartzInner_smul_right, schwartzInner_sub_right,
      schwartzInner_smul_right, schwartzInner_smul_right,
      schwartzInner_smul_right, schwartzInner_smul_right,
      squeezedVacuumSchwartz_eq, schwartzInner_squeeze, schwartzInner_squeeze,
      schwartzInner_fockSchwartz, schwartzInner_fockSchwartz]
    simp
  have ha_dag2 : schwartzInner (squeezedVacuumSchwartz r)
      (creationCLM (creationCLM (squeezedVacuumSchwartz r))) =
      -((Real.sinh r * Real.cosh r : ℝ) : ℂ) := by
    have h := congrArg star ha2
    rw [← schwartzInner_creation_left, ← schwartzInner_creation_left] at h
    rw [schwartzInner_conj_symm, star_neg, Complex.star_def, Complex.conj_ofReal] at h
    exact h
  have hG : bosonicExpect (dispGenerator φ) (squeezedVacuumSchwartz r) = 0 := by
    rw [bosonicExpect_eq_re, dispGenerator_eq, schwartzInner_smul_right, schwartzInner_sub_right,
      schwartzInner_smul_right, schwartzInner_smul_right, ha, ha_dag]
    simp
  have hsplit : dispPureQFI (squeezedVacuumSchwartz r) φ =
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) (squeezedVacuumSchwartz r) -
        4 * (bosonicExpect (dispGenerator φ) (squeezedVacuumSchwartz r)) ^ 2 := by
    rw [dispPureQFI_eq_four_mul_var]
    ring
  rw [hsplit, four_mul_bosonicExpect_dispGenerator_sq, ha2, ha_dag2,
    bosonicMeanPhoton_squeezedVacuum, schwartzInner_squeezedVacuum_self, hG]
  have he1 : (Complex.exp (2 * Complex.I * φ) * (-((Real.sinh r * Real.cosh r : ℝ) : ℂ))).re =
      -(Real.cos (2 * φ) * Real.cosh r * Real.sinh r) := by
    rw [show (2 : ℂ) * Complex.I * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have he2 : (Complex.exp (-(2 * Complex.I * φ)) * (-((Real.sinh r * Real.cosh r : ℝ) : ℂ))).re =
      -(Real.cos (2 * φ) * Real.cosh r * Real.sinh r) := by
    rw [show -(2 * Complex.I * (φ : ℂ)) = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he1, he2, Complex.one_re]
  ring

/-- **Squeezed vacuum saturates the photon-number bound** (`main.tex:372–373`):
`F̄_Q(|r, 0⟩) = 8 (sinh²(r) + 1/2)`. -/
theorem dispAvgQFI_squeezedVacuum (r : ℝ) :
    dispAvgQFI (squeezedVacuumSchwartz r) = 8 * (Real.sinh r ^ 2 + 1 / 2) := by
  rw [dispAvgQFI_eq_integral]
  simp_rw [dispPureQFI_squeezedVacuum]
  have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u)
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [h, mul_zero, integral_cos, Real.sin_zero, sub_zero]
    have : Real.sin (2 * (2 * Real.pi)) = 0 := by
      simpa [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring] using Real.sin_nat_mul_pi 4
    simp [this]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const]
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) * Real.cosh r * Real.sinh r = 0 := by
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_mul_const, hcos, zero_mul]
  rw [h1, zero_add]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-! ### Anti-squeezing equivalence, Bessel `I_0` average & unique MLE (`main.tex:387–413, 491`) -/

/-- **Conjugation of displacement by squeezing**:
`S(-r) (D(z) (S(r) f)) = D(e^r Re(z) + i e^{-r} Im(z)) f`. -/
theorem squeeze_displacement_squeeze (r : ℝ) (z : ℂ) (f : 𝓢(ℝ, ℂ)) :
    squeezeSchwartz (-r) (displacementSchwartz z (squeezeSchwartz r f)) =
      displacementSchwartz
        ((Real.exp r * z.re : ℝ) + (Real.exp (-r) * z.im : ℝ) * Complex.I) f := by
  ext x
  simp only [squeezeSchwartz_apply, displacementSchwartz_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im,
    mul_zero, sub_zero, zero_add, mul_one, add_zero]
  have hexp_half : (Real.exp (-r / 2) : ℂ) * (Real.exp (r / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -r / 2 + r / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  have hexp_r : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have harg : Real.exp r * (Real.exp (-r) * x - Real.sqrt 2 * z.re) =
      x - Real.sqrt 2 * (Real.exp r * z.re) := by
    rw [mul_sub, ← mul_assoc, hexp_r, one_mul]; ring
  have hphase1 : Real.exp r * z.re * (Real.exp (-r) * z.im) = z.re * z.im := by
    calc Real.exp r * z.re * (Real.exp (-r) * z.im)
        = (Real.exp r * Real.exp (-r)) * (z.re * z.im) := by ring
      _ = z.re * z.im := by rw [hexp_r, one_mul]
  have hphase2 : Complex.I * ((Real.sqrt 2 * z.im : ℝ) : ℂ) * ((Real.exp (-r) * x : ℝ) : ℂ) =
      Complex.I * ((Real.sqrt 2 * (Real.exp (-r) * z.im) : ℝ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  rw [harg, hphase1, hphase2]
  calc
    (Real.exp (-r / 2) : ℂ) *
        (Complex.exp (-Complex.I * ↑(z.re * z.im)) *
          Complex.exp (Complex.I * ↑(Real.sqrt 2 * (Real.exp (-r) * z.im)) * ↑x) *
          ((Real.exp (r / 2) : ℂ) * f (x - Real.sqrt 2 * (Real.exp r * z.re))))
      = ((Real.exp (-r / 2) : ℂ) * (Real.exp (r / 2) : ℂ)) *
          (Complex.exp (-Complex.I * ↑(z.re * z.im)) *
            Complex.exp (Complex.I * ↑(Real.sqrt 2 * (Real.exp (-r) * z.im)) * ↑x) *
            f (x - Real.sqrt 2 * (Real.exp r * z.re))) := by ring
    _ = _ := by rw [hexp_half, one_mul]

/-- **Anti-squeezing + vacuum photodetection equivalence** (`main.tex:491–499`):
projecting `D(α, φ) |r, 0⟩` onto `|r, 0⟩` has the exact same survival probability as applying
anti-squeezing `S(-r)` and projecting onto the vacuum `|0⟩`. -/
theorem squeezedVacuum_antiSqueeze_eq (r α φ : ℝ) :
    ‖schwartzInner (squeezedVacuumSchwartz r) (displacementOp α φ (squeezedVacuumSchwartz r))‖ ^ 2 =
      ‖schwartzInner (fockSchwartz 0)
        (squeezeSchwartz (-r) (displacementOp α φ (squeezedVacuumSchwartz r)))‖ ^ 2 := by
  have h : schwartzInner (squeezedVacuumSchwartz r)
      (displacementOp α φ (squeezedVacuumSchwartz r)) =
    schwartzInner (fockSchwartz 0)
      (squeezeSchwartz (-r) (displacementOp α φ (squeezedVacuumSchwartz r))) := by
    nth_rw 1 [squeezedVacuumSchwartz_eq]
    exact schwartzInner_squeeze_left r _ _
  rw [h]

/-- **Squeezed-vacuum overlap for fixed `φ`** (`main.tex:388`):
`|⟨r, 0 | D(α, φ) | r, 0⟩|² = exp(-α² (cos² φ e^{2r} + sin² φ e^{-2r}))`. -/
theorem squeezedVacuum_displacement_overlap_sq (r α φ : ℝ) :
    ‖schwartzInner (squeezedVacuumSchwartz r) (displacementOp α φ (squeezedVacuumSchwartz r))‖ ^ 2 =
      Real.exp (-α ^ 2 *
        (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) := by
  rw [squeezedVacuum_antiSqueeze_eq, squeezedVacuumSchwartz_eq, displacementOp_eq,
    squeeze_displacement_squeeze]
  set z : ℂ := (α : ℂ) * Complex.exp (Complex.I * φ)
  have hre : z.re = α * Real.cos φ := by
    dsimp only [z]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : z.im = α * Real.sin φ := by
    dsimp only [z]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  set w : ℂ := ((Real.exp r * z.re : ℝ) : ℂ) + ((Real.exp (-r) * z.im : ℝ) : ℂ) * Complex.I
  have hw_norm : ‖w‖ ^ 2 =
      α ^ 2 * (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
      zero_add, mul_one, add_zero, hre, him]
    have h1 : Real.exp r * Real.exp r = Real.exp (2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp r * (α * Real.cos φ) * (Real.exp r * (α * Real.cos φ)) +
          Real.exp (-r) * (α * Real.sin φ) * (Real.exp (-r) * (α * Real.sin φ))
        = α ^ 2 * (Real.cos φ ^ 2 * (Real.exp r * Real.exp r) +
            Real.sin φ ^ 2 * (Real.exp (-r) * Real.exp (-r))) := by ring
      _ = _ := by rw [h1, h2]
  rw [← coherentSchwartz_eq w, schwartzInner_vacuum_coherent, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re, hw_norm, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Phase-averaged squeezed-vacuum survival probability (`main.tex:387–391`). -/
noncomputable def squeezedAvgOverlap (r α : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    ‖schwartzInner (squeezedVacuumSchwartz r) (displacementOp α φ (squeezedVacuumSchwartz r))‖ ^ 2

/-- Evenness of `Real.besselI 0`: `I_0(-x) = I_0(x)`. -/
theorem besselI_zero_neg (x : ℝ) : Real.besselI 0 (-x) = Real.besselI 0 x := by
  have h1 := Real.hasSum_besselI_natCast 0 (-x)
  have h2 := Real.hasSum_besselI_natCast 0 x
  simp only [Nat.cast_zero, add_zero] at h1 h2
  refine h1.unique ?_
  convert h2 using 1
  funext j
  rw [neg_div, pow_mul, neg_sq, ← pow_mul]

/-- **Bessel `I_0` formula for phase-averaged squeezed-vacuum overlap** (`main.tex:390`):
`(2π)⁻¹ ∫_0^{2π} |⟨r, 0 | D(α, φ) | r, 0⟩|² dφ = exp(-α² cosh(2r)) I_0(α² sinh(2r))`. -/
theorem squeezedVacuum_avgOverlap_eq_besselI (r α : ℝ) :
    squeezedAvgOverlap r α =
      Real.exp (-α ^ 2 * Real.cosh (2 * r)) * Real.besselI 0 (α ^ 2 * Real.sinh (2 * r)) := by
  unfold squeezedAvgOverlap
  simp_rw [squeezedVacuum_displacement_overlap_sq]
  have hexp (φ : ℝ) :
      Real.exp (-α ^ 2 *
          (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) =
        Real.exp (-α ^ 2 * Real.cosh (2 * r)) *
          Real.exp ((-(α ^ 2 * Real.sinh (2 * r))) * Real.cos (2 * φ)) := by
    rw [← Real.exp_add]
    congr 1
    have hc : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hch : Real.cosh (2 * r) = (Real.exp (2 * r) + Real.exp (-2 * r)) / 2 := by
      rw [Real.cosh_eq, neg_mul]
    have hsh : Real.sinh (2 * r) = (Real.exp (2 * r) - Real.exp (-2 * r)) / 2 := by
      rw [Real.sinh_eq, neg_mul]
    rw [hc, hch, hsh]
    linear_combination (-(α ^ 2 * Real.exp (-2 * r))) * hcs
  simp_rw [hexp]
  rw [intervalIntegral.integral_const_mul]
  set κ : ℝ := -(α ^ 2 * Real.sinh (2 * r))
  have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos (2 * φ)) =
      2 * Real.pi * Real.besselI 0 κ := by
    have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp (κ * Real.cos u))
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [hsub, mul_zero]
    have hper : Function.Periodic (fun u : ℝ ↦ Real.exp (κ * Real.cos u)) (2 * Real.pi) :=
      fun u ↦ by simp [Real.cos_add_two_pi]
    have hsplit : ∫ u in (0 : ℝ)..(2 * (2 * Real.pi)), Real.exp (κ * Real.cos u) =
        (∫ u in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos u)) +
        (∫ u in (2 * Real.pi)..(2 * (2 * Real.pi)), Real.exp (κ * Real.cos u)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)).symm
    have hshift : ∫ u in (2 * Real.pi)..(2 * (2 * Real.pi)), Real.exp (κ * Real.cos u) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos u) := by
      have h := hper.intervalIntegral_add_eq (2 * Real.pi) 0
      simpa [two_mul] using h
    have hpi_shift : ∫ u in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos u) =
        ∫ u in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos u) := by
      have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
    have hbessel := Real.integral_exp_mul_cos_mul_cos κ 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
    rw [hsplit, hshift, hpi_shift, hbessel, smul_eq_mul]
    ring
  rw [hint]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hneg : Real.besselI 0 κ = Real.besselI 0 (α ^ 2 * Real.sinh (2 * r)) :=
    besselI_zero_neg (α ^ 2 * Real.sinh (2 * r))
  rw [hneg]
  field_simp [hpi]

/-- **Photon-number form of the Bessel `I_0` overlap** (`main.tex:391`):
with `N = sinh²(r)`,
`squeezedAvgOverlap r α = exp(-α² (2 N + 1)) I_0(α² * 2 √(N (N + 1)))`. -/
theorem squeezedVacuum_avgOverlap_eq_besselI_photonNumber (r α : ℝ) :
    let N := Real.sinh r ^ 2
    squeezedAvgOverlap r α =
      Real.exp (-α ^ 2 * (2 * N + 1)) *
        Real.besselI 0 (α ^ 2 * 2 * Real.sqrt (N * (N + 1))) := by
  intro N
  rw [squeezedVacuum_avgOverlap_eq_besselI]
  have hch : Real.cosh (2 * r) = 2 * N + 1 := by
    dsimp only [N]
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hsh_abs : |Real.sinh (2 * r)| = 2 * Real.sqrt (N * (N + 1)) := by
    dsimp only [N]
    have hsh : Real.sinh (2 * r) = 2 * Real.sinh r * Real.cosh r := Real.sinh_two_mul r
    have hch_pos : 0 < Real.cosh r := Real.cosh_pos r
    have hch_sq : Real.cosh r ^ 2 = Real.sinh r ^ 2 + 1 := Real.cosh_sq r
    rw [hsh, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hch_pos,
      ← hch_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hch_pos.le]
    ring
  have hb : Real.besselI 0 (α ^ 2 * Real.sinh (2 * r)) =
      Real.besselI 0 (α ^ 2 * 2 * Real.sqrt (N * (N + 1))) := by
    rcases le_or_gt 0 (Real.sinh (2 * r)) with hge | hlt
    · rw [abs_of_nonneg hge] at hsh_abs
      rw [hsh_abs, mul_assoc]
    · rw [abs_of_neg hlt] at hsh_abs
      have hval : α ^ 2 * Real.sinh (2 * r) = -(α ^ 2 * 2 * Real.sqrt (N * (N + 1))) := by
        linear_combination -(α ^ 2) * hsh_abs
      rw [hval, besselI_zero_neg]
  rw [hch, hb]

/-- **Strict monotonicity of the squeezed-vacuum survival probability on `[0, ∞)`**
(`main.tex:404–413`): `0 ≤ α₁ < α₂ → squeezedAvgOverlap r α₂ < squeezedAvgOverlap r α₁`,
so `α ≥ 0` is uniquely recoverable from the measurement statistics. -/
theorem strictAntiOn_squeezedAvgOverlap (r : ℝ) :
    StrictAntiOn (squeezedAvgOverlap r) (Set.Ici 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  unfold squeezedAvgOverlap
  simp_rw [squeezedVacuum_displacement_overlap_sq]
  refine mul_lt_mul_of_pos_left ?_ (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)
  have hsq_lt : α₁ ^ 2 < α₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hα₁, Set.mem_Ici.mp hα₂]
  have hpt (φ : ℝ) :
      Real.exp (-α₂ ^ 2 *
          (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) <
      Real.exp (-α₁ ^ 2 *
          (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) := by
    have hc_pos : 0 < Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r) := by
      have hm : 0 < min (Real.exp (2 * r)) (Real.exp (-2 * r)) :=
        lt_min (Real.exp_pos _) (Real.exp_pos _)
      have hle : min (Real.exp (2 * r)) (Real.exp (-2 * r)) ≤
          Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r) := by
        have h1 : Real.cos φ ^ 2 * min (Real.exp (2 * r)) (Real.exp (-2 * r)) ≤
            Real.cos φ ^ 2 * Real.exp (2 * r) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
        have h2 : Real.sin φ ^ 2 * min (Real.exp (2 * r)) (Real.exp (-2 * r)) ≤
            Real.sin φ ^ 2 * Real.exp (-2 * r) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
        have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        nlinarith
      linarith
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity)
    ((by fun_prop : Continuous _).continuousOn)
    ((by fun_prop : Continuous _).continuousOn)
    (fun φ _ ↦ (hpt φ).le)
    ⟨0, ⟨le_rfl, by positivity⟩, hpt 0⟩

/-- `squeezedAvgOverlap r 0 = 1`. -/
@[simp]
theorem squeezedAvgOverlap_zero (r : ℝ) : squeezedAvgOverlap r 0 = 1 := by
  unfold squeezedAvgOverlap
  simp_rw [squeezedVacuum_displacement_overlap_sq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul,
    Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)

/-- `squeezedAvgOverlap r α` lies in `(0, 1]` for all `α : ℝ`. -/
theorem squeezedAvgOverlap_mem_Ioc (r α : ℝ) :
    0 < squeezedAvgOverlap r α ∧ squeezedAvgOverlap r α ≤ 1 := by
  have hle : squeezedAvgOverlap r α ≤ 1 := by
    have habs : squeezedAvgOverlap r α = squeezedAvgOverlap r |α| := by
      unfold squeezedAvgOverlap
      simp_rw [squeezedVacuum_displacement_overlap_sq, sq_abs]
    rw [habs, ← squeezedAvgOverlap_zero r]
    exact (strictAntiOn_squeezedAvgOverlap r).antitoneOn Set.self_mem_Ici (abs_nonneg α)
      (abs_nonneg α)
  have hpos : 0 < squeezedAvgOverlap r α := by
    unfold squeezedAvgOverlap
    simp_rw [squeezedVacuum_displacement_overlap_sq]
    refine mul_pos (by positivity) ?_
    calc
      (0 : ℝ) = ∫ _φ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by simp
      _ < ∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-α ^ 2 *
              (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
            Real.two_pi_pos continuousOn_const ((by fun_prop : Continuous _).continuousOn)
            (fun φ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, Real.exp_pos _⟩
  exact ⟨hpos, hle⟩

/-- Continuity of `α ↦ squeezedAvgOverlap r α`. -/
theorem continuous_squeezedAvgOverlap (r : ℝ) : Continuous (squeezedAvgOverlap r) := by
  have heq : squeezedAvgOverlap r = fun α ↦
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-α ^ 2 *
          (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) := by
    funext α; unfold squeezedAvgOverlap; simp_rw [squeezedVacuum_displacement_overlap_sq]
  rw [heq]
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * Real.pi)
  fun_prop

/-- **Unique global maximum likelihood estimator for squeezed vacuum** (`main.tex:409–413`):
for any observed counts `m₀ > 0, m₁ > 0`, there is a unique `α_ML > 0` satisfying
`p(0 | α_ML) = m₀ / (m₀ + m₁)`, and it strictly maximizes the binomial likelihood
`p(0 | α)^{m₀} (1 - p(0 | α))^{m₁}` over all `α ≥ 0`. -/
theorem squeezedAvgOverlap_unique_mle (r : ℝ) {m₀ m₁ : ℕ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) :
    ∃! α_ML : ℝ, 0 < α_ML ∧
      squeezedAvgOverlap r α_ML = (m₀ : ℝ) / ((m₀ : ℝ) + (m₁ : ℝ)) ∧
      ∀ α : ℝ, 0 ≤ α → α ≠ α_ML →
        binomialLikelihood m₀ m₁ (squeezedAvgOverlap r α) <
          binomialLikelihood m₀ m₁ (squeezedAvgOverlap r α_ML) := by
  set p_hat : ℝ := (m₀ : ℝ) / ((m₀ : ℝ) + (m₁ : ℝ))
  have hp_pos : 0 < p_hat := by positivity
  have hp_lt_one : p_hat < 1 := by
    dsimp only [p_hat]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    linarith
  -- Upper decay bound `squeezedAvgOverlap r α ≤ exp(-m_min * α²)`
  -- where `m_min = min(e^{2r}, e^{-2r}) > 0`.
  set m_min : ℝ := min (Real.exp (2 * r)) (Real.exp (-2 * r))
  have hm_pos : 0 < m_min := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hdecay (α : ℝ) : squeezedAvgOverlap r α ≤ Real.exp (-α ^ 2 * m_min) := by
    unfold squeezedAvgOverlap
    simp_rw [squeezedVacuum_displacement_overlap_sq]
    have hpt (φ : ℝ) :
        Real.exp (-α ^ 2 *
            (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) ≤
          Real.exp (-α ^ 2 * m_min) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.cos φ ^ 2 * m_min ≤ Real.cos φ ^ 2 * Real.exp (2 * r) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
      have h2 : Real.sin φ ^ 2 * m_min ≤ Real.sin φ ^ 2 * Real.exp (-2 * r) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hm_le :
          m_min ≤ Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r) := by
        nlinarith
      nlinarith [sq_nonneg α, hm_le]
    have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-α ^ 2 *
          (Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r))) ≤
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-α ^ 2 * m_min) :=
      intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
        fun φ _ ↦ hpt φ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc
      (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.exp (-α ^ 2 * m_min)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Real.exp (-α ^ 2 * m_min) := inv_mul_cancel_left₀ (by positivity) _
  -- Choose `R > 0` large enough that `squeezedAvgOverlap r R ≤ p_hat`.
  set R : ℝ := Real.sqrt (Real.log p_hat⁻¹ / m_min) + 1
  have hR_pos : 0 < R := by positivity
  have hR_le : squeezedAvgOverlap r R ≤ p_hat := by
    have hlog_pos : 0 < Real.log p_hat⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hp_pos, hp_lt_one⟩)
    have hR2 : Real.log p_hat⁻¹ / m_min ≤ R ^ 2 := by
      have hsq : Real.log p_hat⁻¹ / m_min = (Real.sqrt (Real.log p_hat⁻¹ / m_min)) ^ 2 :=
        (Real.sq_sqrt (div_nonneg hlog_pos.le hm_pos.le)).symm
      rw [hsq]
      nlinarith [Real.sqrt_nonneg (Real.log p_hat⁻¹ / m_min)]
    have hexp_le : Real.exp (-R ^ 2 * m_min) ≤ p_hat := by
      have harg : -R ^ 2 * m_min ≤ -Real.log p_hat⁻¹ := by
        have := mul_le_mul_of_nonneg_right hR2 hm_pos.le
        rw [div_mul_cancel₀ _ hm_pos.ne'] at this
        linarith
      calc
        Real.exp (-R ^ 2 * m_min) ≤ Real.exp (-Real.log p_hat⁻¹) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log p_hat⁻¹))⁻¹ := Real.exp_neg _
        _ = (p_hat⁻¹)⁻¹ := by rw [Real.exp_log (inv_pos.mpr hp_pos)]
        _ = p_hat := inv_inv p_hat
    exact (hdecay R).trans hexp_le
  -- Apply IVT on `[0, R]`.
  have hmem : p_hat ∈ Set.Icc (squeezedAvgOverlap r R) (squeezedAvgOverlap r 0) := by
    rw [squeezedAvgOverlap_zero]; exact ⟨hR_le, hp_lt_one.le⟩
  obtain ⟨α_ML, hα_mem, hα_eq⟩ := intermediate_value_Icc' hR_pos.le
    (continuous_squeezedAvgOverlap r).continuousOn hmem
  have hα_pos : 0 < α_ML := by
    rcases eq_or_lt_of_le hα_mem.1 with rfl | hlt
    · rw [squeezedAvgOverlap_zero] at hα_eq; linarith
    · exact hlt
  refine ⟨α_ML, ⟨hα_pos, hα_eq, fun α hα_nonneg hne ↦ ?_⟩, fun α' ⟨hα'_pos, hα'_eq, _⟩ ↦ ?_⟩
  · have hp_ne : squeezedAvgOverlap r α ≠ p_hat := by
      rw [← hα_eq]
      exact (strictAntiOn_squeezedAvgOverlap r).injOn.ne hα_nonneg hα_pos.le hne
    have hmem_α := squeezedAvgOverlap_mem_Ioc r α
    have hcast : (m₀ : ℝ) / ((m₀ + m₁ : ℕ) : ℝ) = p_hat := by
      dsimp only [p_hat]; push_cast; rfl
    rw [hα_eq, ← hcast]
    exact binomialLikelihood_lt_of_ne (Nat.add_pos_left hm₀ m₁) hmem_α.1.le hmem_α.2
      (by rwa [hcast])
  · exact (strictAntiOn_squeezedAvgOverlap r).injOn hα'_pos.le hα_pos.le (hα'_eq.trans hα_eq.symm)

/-- **Squeezed-vacuum small-`α` self-projection optimality** (`main.tex:398–399`):
`binaryFisherInfo (squeezedAvgOverlap r) α = 8 (sinh²(r) + 1/2) + O(α)` as `α → 0⁺`. -/
theorem squeezed_selfProjection_isBigO (r : ℝ) :
    (fun α ↦ binaryFisherInfo (squeezedAvgOverlap r) α - 8 * (Real.sinh r ^ 2 + 1 / 2))
      =O[𝓝[>] (0 : ℝ)] id := by
  have hF_pos : (0 : ℝ) < 8 * (Real.sinh r ^ 2 + 1 / 2) := by positivity
  let c : ℝ → ℝ := fun φ ↦ Real.cos φ ^ 2 * Real.exp (2 * r) + Real.sin φ ^ 2 * Real.exp (-2 * r)
  let M : ℝ := Real.exp (2 * r) + Real.exp (-2 * r)
  have hc_nonneg (φ : ℝ) : 0 ≤ c φ := by positivity
  have hc_le (φ : ℝ) : c φ ≤ M := by
    dsimp only [c, M]
    have h1 : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
    have h2 : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
    nlinarith [Real.exp_pos (2 * r), Real.exp_pos (-2 * r)]
  have hc_avg : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), c φ =
      2 * Real.sinh r ^ 2 + 1 := by
    have hpt (φ : ℝ) : c φ = Real.cosh (2 * r) + Real.cos (2 * φ) * Real.sinh (2 * r) := by
      dsimp only [c]
      have hc : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hch : Real.cosh (2 * r) = (Real.exp (2 * r) + Real.exp (-2 * r)) / 2 := by
        rw [Real.cosh_eq, neg_mul]
      have hsh : Real.sinh (2 * r) = (Real.exp (2 * r) - Real.exp (-2 * r)) / 2 := by
        rw [Real.sinh_eq, neg_mul]
      rw [hc, hch, hsh]
      linear_combination Real.exp (-2 * r) * hcs
    simp_rw [hpt]
    have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) = 0 := by
      have h := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u)
        (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2 * Real.pi)
      rw [h, mul_zero, integral_cos, Real.sin_zero, sub_zero]
      have : Real.sin (2 * (2 * Real.pi)) = 0 := by
        simpa [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring] using Real.sin_nat_mul_pi 4
      simp [this]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, hcos, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0),
      Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hp_eq (α : ℝ) : squeezedAvgOverlap r α =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-α ^ 2 * c φ) := by
    unfold squeezedAvgOverlap
    simp_rw [squeezedVacuum_displacement_overlap_sq]
    rfl
  have hexp_1 (u : ℝ) (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hexp_2 (u : ℝ) (hu : 0 ≤ u) : |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
    have hlo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hhi : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
      have hint : ∫ t in (0 : ℝ)..u, (1 - t) ≤ ∫ t in (0 : ℝ)..u, Real.exp (-t) :=
        intervalIntegral.integral_mono_on hu ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ ↦ by
            linarith [Real.add_one_le_exp (-t)]
      have hl : ∫ t in (0 : ℝ)..u, (1 - t) = u - u ^ 2 / 2 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
          (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t)
          (fun t _ ↦ by
            have hd := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
            convert hd using 1; ring)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [h]; ring
      have hr : ∫ t in (0 : ℝ)..u, Real.exp (-t) = 1 - Real.exp (-u) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
          (f := fun t : ℝ ↦ -Real.exp (-t)) (f' := fun t : ℝ ↦ Real.exp (-t))
          (fun t _ ↦ by
            have hd := ((hasDerivAt_id' t).fun_neg.exp).fun_neg
            simpa using hd)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        rw [h]; simp; ring
      rw [hl, hr] at hint
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hderiv (α : ℝ) (hα : |α| < 1) :
      HasDerivAt (squeezedAvgOverlap r)
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (-2 * α * c φ) * Real.exp (-α ^ 2 * c φ)) α := by
    have hfun : squeezedAvgOverlap r = fun t ↦
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-t ^ 2 * c φ) := funext hp_eq
    rw [hfun]
    have hint_deriv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      (F := fun t φ ↦ Real.exp (-t ^ 2 * c φ))
      (F' := fun t φ ↦ (-2 * t * c φ) * Real.exp (-t ^ 2 * c φ))
      (x₀ := α) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ ↦ 2 * M)
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hα))
      (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ _ t ht ↦ by
        have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
          abs_of_nonneg (hc_nonneg φ), abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-t ^ 2 * c φ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, hc_nonneg φ])
        have h1 : 2 * |t| * c φ ≤ 2 * 1 * M := by nlinarith [hc_le φ, hc_nonneg φ]
        have hnn : 0 ≤ 2 * |t| * c φ := mul_nonneg (mul_nonneg two_pos.le (abs_nonneg t))
          (hc_nonneg φ)
        calc
          2 * |t| * c φ * Real.exp (-t ^ 2 * c φ) ≤ 2 * |t| * c φ * 1 :=
            mul_le_mul_of_nonneg_left he hnn
          _ ≤ 2 * M := by linarith)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun φ _ t _ ↦ by
        have hpoly : HasDerivAt (fun s : ℝ ↦ -s ^ 2 * c φ) (-2 * t * c φ) t := by
          have := ((hasDerivAt_pow 2 t).neg).mul_const (c φ)
          convert this using 1; ring
        simpa [mul_comm] using hpoly.exp)
    exact hint_deriv.2.const_mul (2 * Real.pi)⁻¹
  have hdiff : ∀ᶠ α in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (squeezedAvgOverlap r) α := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with α hα
    exact (hderiv α (by rw [abs_of_pos hα.1]; exact hα.2)).differentiableAt
  have hF_eq : 8 * (Real.sinh r ^ 2 + 1 / 2) / 4 = 2 * Real.sinh r ^ 2 + 1 := by ring
  have hp₀_bigO :
      (fun α ↦ squeezedAvgOverlap r α - (1 - 8 * (Real.sinh r ^ 2 + 1 / 2) / 4 * α ^ 2))
        =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 3 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M ^ 2 / 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with α hα
    rw [hp_eq α, hF_eq, ← hc_avg]
    have hmain : 1 - (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), c φ) * α ^ 2 =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 - α ^ 2 * c φ) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi]
    rw [hmain, ← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
      Real.norm_eq_abs, abs_of_pos (pow_pos hα.1 3)]
    have hbound : |∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.exp (-α ^ 2 * c φ) - (1 - α ^ 2 * c φ))| ≤
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), (M ^ 2 / 2) * α ^ 4 := by
      calc
        |∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.exp (-α ^ 2 * c φ) - (1 - α ^ 2 * c φ))|
          ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.exp (-α ^ 2 * c φ) - (1 - α ^ 2 * c φ)| :=
            intervalIntegral.abs_integral_le_integral_abs (by positivity)
        _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (M ^ 2 / 2) * α ^ 4 :=
            intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              intervalIntegrable_const fun φ _ ↦ by
                have h := hexp_2 (α ^ 2 * c φ) (mul_nonneg (sq_nonneg α) (hc_nonneg φ))
                rw [show -(α ^ 2 * c φ) = -α ^ 2 * c φ by ring] at h
                have hsq : (α ^ 2 * c φ) ^ 2 ≤ (α ^ 2 * M) ^ 2 :=
                  pow_le_pow_left₀ (mul_nonneg (sq_nonneg α) (hc_nonneg φ))
                    (mul_le_mul_of_nonneg_left (hc_le φ) (sq_nonneg α)) 2
                linarith [show (α ^ 2 * M) ^ 2 / 2 = (M ^ 2 / 2) * α ^ 4 by ring]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
    have hpow4 : α ^ 4 ≤ α ^ 3 := by
      have : α ^ 3 * α ≤ α ^ 3 * 1 := mul_le_mul_of_nonneg_left hα.2.le (pow_nonneg hα.1.le 3)
      linarith [show α ^ 4 = α ^ 3 * α by ring]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    calc
      (2 * Real.pi)⁻¹ *
          |∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.exp (-α ^ 2 * c φ) - (1 - α ^ 2 * c φ))|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (M ^ 2 / 2 * α ^ 4)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = M ^ 2 / 2 * α ^ 4 := inv_mul_cancel_left₀ hpi _
      _ ≤ M ^ 2 / 2 * α ^ 3 := mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hdp₀_bigO :
      (fun α ↦ deriv (squeezedAvgOverlap r) α - (-(8 * (Real.sinh r ^ 2 + 1 / 2) / 2) * α))
        =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 2 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * M ^ 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with α hα
    rw [(hderiv α (by rw [abs_of_pos hα.1]; exact hα.2)).deriv]
    have hmain : -(8 * (Real.sinh r ^ 2 + 1 / 2) / 2) * α =
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), (-2 * α * c φ) := by
      rw [intervalIntegral.integral_const_mul]
      have h1 : (2 * Real.pi)⁻¹ * (-2 * α * ∫ φ in (0 : ℝ)..(2 * Real.pi), c φ) =
          -2 * α * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), c φ) := by ring
      rw [h1, hc_avg]; ring
    rw [hmain, ← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
      Real.norm_eq_abs, abs_of_pos (pow_pos hα.1 2)]
    have hbound : |∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((-2 * α * c φ) * Real.exp (-α ^ 2 * c φ) - (-2 * α * c φ))| ≤
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), (2 * M ^ 2) * α ^ 3 := by
      calc
        |∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((-2 * α * c φ) * Real.exp (-α ^ 2 * c φ) - (-2 * α * c φ))|
          ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
              |(-2 * α * c φ) * Real.exp (-α ^ 2 * c φ) - (-2 * α * c φ)| :=
            intervalIntegral.abs_integral_le_integral_abs (by positivity)
        _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (2 * M ^ 2) * α ^ 3 :=
            intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              intervalIntegrable_const fun φ _ ↦ by
                have hfac : (-2 * α * c φ) * Real.exp (-α ^ 2 * c φ) - (-2 * α * c φ) =
                    (-2 * α * c φ) * (Real.exp (-α ^ 2 * c φ) - 1) := by ring
                rw [hfac, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
                  abs_of_pos hα.1, abs_of_nonneg (hc_nonneg φ)]
                have he := hexp_1 (α ^ 2 * c φ) (mul_nonneg (sq_nonneg α) (hc_nonneg φ))
                rw [show -(α ^ 2 * c φ) = -α ^ 2 * c φ by ring] at he
                have hcsq : c φ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hc_nonneg φ) (hc_le φ) 2
                calc
                  2 * α * c φ * |Real.exp (-α ^ 2 * c φ) - 1|
                    ≤ 2 * α * c φ * (α ^ 2 * c φ) :=
                      mul_le_mul_of_nonneg_left he
                        (mul_nonneg (mul_nonneg two_pos.le hα.1.le) (hc_nonneg φ))
                  _ = 2 * c φ ^ 2 * α ^ 3 := by ring
                  _ ≤ (2 * M ^ 2) * α ^ 3 := by nlinarith [pow_nonneg hα.1.le 3]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
    have hpow3 : α ^ 3 ≤ α ^ 2 := by
      have : α ^ 2 * α ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left hα.2.le (pow_nonneg hα.1.le 2)
      linarith [show α ^ 3 = α ^ 2 * α by ring]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    calc
      (2 * Real.pi)⁻¹ *
          |∫ φ in (0 : ℝ)..(2 * Real.pi),
            ((-2 * α * c φ) * Real.exp (-α ^ 2 * c φ) - (-2 * α * c φ))|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * M ^ 2 * α ^ 3)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * M ^ 2 * α ^ 3 := inv_mul_cancel_left₀ hpi _
      _ ≤ 2 * M ^ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hpow3 (by positivity)
  exact binaryFisherInfo_sub_isBigO hF_pos hdiff hp₀_bigO hdp₀_bigO

/-! ### Quantum advantage ratios and optical Appendix B symmetrization (`main.tex:456–465, 725`) -/

/-- **Classical mixture bound** (`main.tex:456–460`): any classical state represented as a
probability mixture `μ` of coherent states (including thermal states) has average coherent-state
QFI identically equal to `4 = dispAvgQFI (fockSchwartz 0)`, independent of energy. -/
theorem dispAvgQFI_classical_mixture_eq_four {μ : Measure ℂ} [IsProbabilityMeasure μ] :
    ∫ β : ℂ, dispAvgQFI (coherentSchwartz β) ∂μ = dispAvgQFI (fockSchwartz 0) := by
  simp_rw [dispAvgQFI_coherent]
  rw [integral_const, probReal_univ, one_smul, dispAvgQFI_fock]
  norm_num

/-- **Quantum advantage ratio** (`main.tex:456–465`): for any squeezing parameter `r` with mean
photon number `N = sinh²(r)` and any coherent state `|β⟩` (even with the same energy `‖β‖² = N`),
the squeezed-vacuum QFI beats the coherent-state QFI by the exact factor `2 N + 1` (and hence the
Cramér–Rao precision by `√(2 N + 1)`). -/
theorem quantum_advantage_qfi_ratio (r : ℝ) (β : ℂ) :
    dispAvgQFI (squeezedVacuumSchwartz r) / dispAvgQFI (coherentSchwartz β) =
      2 * bosonicMeanPhoton (squeezedVacuumSchwartz r) + 1 := by
  rw [dispAvgQFI_squeezedVacuum, dispAvgQFI_coherent, bosonicMeanPhoton_squeezedVacuum]
  ring

/-- Same `2 N + 1` quantum advantage ratio for a Fock state `|N⟩` over any coherent state `|β⟩`
(`main.tex:456–465`). -/
theorem quantum_advantage_fock_qfi_ratio (N : ℕ) (β : ℂ) :
    dispAvgQFI (fockSchwartz N) / dispAvgQFI (coherentSchwartz β) =
      2 * bosonicMeanPhoton (fockSchwartz N) + 1 := by
  rw [dispAvgQFI_fock, dispAvgQFI_coherent, bosonicMeanPhoton_fock]
  ring

/-- **Optical Appendix B symmetrization** (`main.tex:725`): for any Schwartz probe state `ψ` and
any unknown phase distribution `μ`, adding a uniform random phase rotation `θ ∈ [0, 2π]` restores
the exact uniformly averaged survival probability `(2π)⁻¹ ∫_0^{2π} |⟨ψ | D(α, θ) | ψ⟩|² dθ`. -/
theorem optical_symmetrization_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ψ : 𝓢(ℝ, ℂ)) (α : ℝ) :
    ∫ φ : ℝ,
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖schwartzInner ψ (displacementOp α (θ + φ) ψ)‖ ^ 2) ∂μ =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖schwartzInner ψ (displacementOp α θ ψ)‖ ^ 2 :=
  symmetrization_integral_eq (μ := μ)
    (g := fun θ ↦ ‖schwartzInner ψ (displacementOp α θ ψ)‖ ^ 2)
    (fun θ ↦ by dsimp only; rw [displacementOp_add_two_pi])

end Papers.arxiv_2208_09386
