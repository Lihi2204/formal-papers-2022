module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Omel'chenko, "Periodic orbits in the
   Ott-Antonsen manifold", arXiv:2206.01481 (v1), https://arxiv.org/abs/2206.01481, DOI:
   https://doi.org/10.1088/1361-6544/aca94c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Kuramoto, Driven Oscillator, and Theta-Neuron Models in the Ott–Antonsen Manifold

This module formalizes the foundational phase-oscillator, theta-neuron, and complex Riccati
models of Oleh Omel'chenko (*Periodic orbits in the Ott-Antonsen manifold*, `arXiv:2206.01481v1`).

## Main declarations

* `kuramotoPhaseRHS`, `globalOrderParam`, `norm_globalOrderParam_le_one`,
  `kuramotoPhaseRHS_eq_im`: Kuramoto phase dynamics, global order parameter, unit-disc bound, and
  order-parameter reformulation.
* `drivenOscillatorRHS`, `oscillatorOARHS`, `thetaNeuronRHS`, `thetaNeuronOARHS`: externally
  driven phase oscillators, theta neurons, and their Ott–Antonsen mean-field ODE vector fields.
* `riccatiRHS`, `IsComplexRiccatiSolOn`, `IsComplexRiccatiSol`, `oscillatorRiccatiCoeffs`,
  `thetaNeuronRiccatiCoeffs`: general complex Riccati equation and its specializations.
* `hasDerivAt_normSq_of_isComplexRiccatiSolOn`, `IsRiccatiDiscInwardOn`,
  `IsStrictRiccatiDiscInwardOn`, `norm_le_one_on_Icc_of_isComplexRiccatiSolOn`,
  `norm_le_one_of_isComplexRiccatiSolOn`, `deriv_nonneg_of_le_on_Icc`,
  `norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn`: modulus-squared identity, invariance of
  the closed unit disc, and strict open-disc trapping.
* `oscillator_riccati_boundary_re`, `thetaNeuron_riccati_boundary_re` and their disc-inwardness
  corollaries.

## Source correspondence

* Section 1, Eqs. (1)–(2): `kuramotoPhaseRHS`, `globalOrderParam`, `norm_globalOrderParam_le_one`.
* Section 2, Eqs. (3)–(6): `kuramotoPhaseRHS_eq_im`, `drivenOscillatorRHS`, `oscillatorOARHS`,
  `thetaNeuronRHS`, `thetaNeuronOARHS`.
* Section 3, Eqs. (7)–(10): `riccatiRHS`, `IsComplexRiccatiSolOn`, `oscillatorRiccatiCoeffs`,
  `thetaNeuronRiccatiCoeffs`, `hasDerivAt_normSq_of_isComplexRiccatiSolOn`.
* Section 3, Proposition 3.1: `IsRiccatiDiscInwardOn`,
  `norm_le_one_on_Icc_of_isComplexRiccatiSolOn`, `norm_le_one_of_isComplexRiccatiSolOn`.
* Section 3, Remark 3.2 and strict disc trapping: `IsStrictRiccatiDiscInwardOn`,
  `norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn`, `oscillator_riccati_boundary_re`,
  `thetaNeuron_riccati_boundary_re`, `isRiccatiDiscInward_oscillator`,
  `isStrictRiccatiDiscInward_oscillator`, `isRiccatiDiscInward_thetaNeuron`,
  `isStrictRiccatiDiscInward_thetaNeuron_compl_neg_one`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

/-! ### Kuramoto Model and Global Order Parameter -/

/-- Right-hand side of the Kuramoto model for the `j`-th phase oscillator with natural frequency
`ω j` and coupling strength `K`. -/
def kuramotoPhaseRHS (N : ℕ) (ω : Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ω j - (K / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ j - θ k)

/-- Global Kuramoto order parameter of a finite ensemble of `N` phase oscillators. -/
def globalOrderParam (N : ℕ) (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))

/-- The global Kuramoto order parameter lies in the closed unit disc for every ensemble size `N`,
including `N = 0` under Lean's `0⁻¹ = 0`. -/
theorem norm_globalOrderParam_le_one (N : ℕ) (θ : Fin N → ℝ) :
    ‖globalOrderParam N θ‖ ≤ 1 := by
  rw [globalOrderParam, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖Complex.exp (Complex.I * (θ k : ℂ))‖ := by
          gcongr
          exact norm_sum_le _ _
    _ = (N : ℝ)⁻¹ * (N : ℝ) := by
          congr 1
          have hunit : ∀ k : Fin N, ‖Complex.exp (Complex.I * (θ k : ℂ))‖ = 1 := by
            intro k
            rw [mul_comm, ← Circle.coe_exp (θ k), Circle.norm_coe]
          simp [hunit]
    _ ≤ 1 := by
          rcases eq_or_ne N 0 with rfl | hN
          · simp
          · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN)]

/-- Rewrites the Kuramoto phase vector field in terms of the global order parameter. -/
theorem kuramotoPhaseRHS_eq_im (N : ℕ) (ω : Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoPhaseRHS N ω K θ j =
      ω j + ((K : ℂ) * globalOrderParam N θ * Complex.exp (-Complex.I * (θ j : ℂ))).im := by
  have hprod :
      (K : ℂ) * globalOrderParam N θ * Complex.exp (-Complex.I * (θ j : ℂ)) =
        (((K / (N : ℝ) : ℝ) : ℂ)) *
          ∑ k : Fin N, Complex.exp (((θ k - θ j : ℝ) : ℂ) * Complex.I) := by
    rw [globalOrderParam, ← mul_assoc (K : ℂ), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv,
      mul_assoc ((K : ℂ) * (N : ℂ)⁻¹), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have him :
      ((K : ℂ) * globalOrderParam N θ * Complex.exp (-Complex.I * (θ j : ℂ))).im =
        -(K / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ j - θ k) := by
    rw [hprod, Complex.im_ofReal_mul, Complex.im_sum]
    have hterm : ∀ k : Fin N,
        (Complex.exp (((θ k - θ j : ℝ) : ℂ) * Complex.I)).im = -Real.sin (θ j - θ k) := by
      intro k
      rw [Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_im, Complex.ofReal_re]
      simp [← Real.sin_neg]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [kuramotoPhaseRHS, him, sub_eq_add_neg, neg_mul]

/-! ### Driven Phase Oscillators and Theta Neurons -/

/-- Right-hand side for a phase oscillator with natural frequency `ω` driven by a complex-valued
forcing `W t`. -/
def drivenOscillatorRHS (ω : ℝ) (W : ℝ → ℂ) (t θ : ℝ) : ℝ :=
  ω + (W t * Complex.exp (-Complex.I * (θ : ℂ))).im

/-- Right-hand side of the Ott–Antonsen mean-field equation for phase oscillators with
Lorentzian-distributed natural frequencies of center `ω₀` and half-width `γ`, driven by `W`. -/
def oscillatorOARHS (γ ω₀ : ℝ) (W : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  ((-γ : ℂ) + Complex.I * (ω₀ : ℂ)) * z + (1 / 2 : ℂ) * W t -
    (1 / 2 : ℂ) * starRingEnd ℂ (W t) * z ^ 2

/-- Right-hand side for a theta neuron with excitability `η` driven by a real input current
`J t`. -/
def thetaNeuronRHS (η : ℝ) (J : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  1 - Real.cos θ + (1 + Real.cos θ) * (η + J t)

/-- Right-hand side of the Ott–Antonsen mean-field equation for theta neurons with
Lorentzian-distributed excitabilities of center `η₀` and half-width `γ`, driven by `J`. -/
def thetaNeuronOARHS (γ η₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  (((-γ : ℂ) + Complex.I * (η₀ : ℂ) + Complex.I * (J t : ℂ)) * (1 + z) ^ 2 -
    Complex.I * (1 - z) ^ 2) / 2

/-! ### General Complex Riccati Equation and Specializations -/

/-- Right-hand side of the complex Riccati differential equation
`dz/dt = c₀(t) + c₁(t) z + c₂(t) z^2`. -/
def riccatiRHS (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  c₀ t + c₁ t * z + c₂ t * z ^ 2

/-- Predicate asserting that `z : ℝ → ℂ` satisfies the complex Riccati equation on a time
set `S`. -/
def IsComplexRiccatiSolOn (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) (z : ℝ → ℂ) : Prop :=
  ∀ t ∈ S, HasDerivAt z (riccatiRHS c₀ c₁ c₂ t (z t)) t

/-- Predicate asserting that `z : ℝ → ℂ` satisfies the complex Riccati equation on all of `ℝ`. -/
def IsComplexRiccatiSol (c₀ c₁ c₂ : ℝ → ℂ) (z : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt z (riccatiRHS c₀ c₁ c₂ t (z t)) t

/-- Unfolding lemma for `IsComplexRiccatiSolOn`. -/
theorem isComplexRiccatiSolOn_def (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) (z : ℝ → ℂ) :
    IsComplexRiccatiSolOn c₀ c₁ c₂ S z ↔ ∀ t ∈ S, HasDerivAt z (riccatiRHS c₀ c₁ c₂ t (z t)) t :=
  Iff.rfl

/-- Unfolding lemma for `IsComplexRiccatiSol`. -/
theorem isComplexRiccatiSol_def (c₀ c₁ c₂ : ℝ → ℂ) (z : ℝ → ℂ) :
    IsComplexRiccatiSol c₀ c₁ c₂ z ↔ ∀ t : ℝ, HasDerivAt z (riccatiRHS c₀ c₁ c₂ t (z t)) t :=
  Iff.rfl

/-- Global complex Riccati solutions coincide with solutions on `Set.univ`. -/
theorem isComplexRiccatiSol_iff_on_univ (c₀ c₁ c₂ : ℝ → ℂ) (z : ℝ → ℂ) :
    IsComplexRiccatiSol c₀ c₁ c₂ z ↔ IsComplexRiccatiSolOn c₀ c₁ c₂ univ z := by
  simp [IsComplexRiccatiSol, IsComplexRiccatiSolOn]

/-- Complex Riccati coefficients `(c₀, c₁, c₂)` for the driven phase-oscillator Ott–Antonsen
equation. -/
def oscillatorRiccatiCoeffs (γ ω₀ : ℝ) (W : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun t => (1 / 2 : ℂ) * W t, fun _ => (-γ : ℂ) + Complex.I * (ω₀ : ℂ),
    fun t => -(1 / 2 : ℂ) * starRingEnd ℂ (W t))

/-- The Riccati vector field with `oscillatorRiccatiCoeffs` equals `oscillatorOARHS`. -/
@[simp]
theorem riccatiRHS_oscillator (γ ω₀ : ℝ) (W : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    riccatiRHS (oscillatorRiccatiCoeffs γ ω₀ W).1 (oscillatorRiccatiCoeffs γ ω₀ W).2.1
      (oscillatorRiccatiCoeffs γ ω₀ W).2.2 t z = oscillatorOARHS γ ω₀ W t z := by
  simp only [riccatiRHS, oscillatorRiccatiCoeffs, oscillatorOARHS]
  ring

/-- Equivalence between Riccati solutions with `oscillatorRiccatiCoeffs` and solutions of the
oscillator Ott–Antonsen ODE on `S`. -/
theorem isComplexRiccatiSolOn_oscillator_iff (γ ω₀ : ℝ) (W : ℝ → ℂ) (S : Set ℝ) (z : ℝ → ℂ) :
    IsComplexRiccatiSolOn (oscillatorRiccatiCoeffs γ ω₀ W).1
      (oscillatorRiccatiCoeffs γ ω₀ W).2.1 (oscillatorRiccatiCoeffs γ ω₀ W).2.2 S z ↔
      ∀ t ∈ S, HasDerivAt z (oscillatorOARHS γ ω₀ W t (z t)) t := by
  simp [IsComplexRiccatiSolOn, riccatiRHS_oscillator]

/-- Complex Riccati coefficients `(c₀, c₁, c₂)` for the theta-neuron Ott–Antonsen equation. -/
def thetaNeuronRiccatiCoeffs (γ η₀ : ℝ) (J : ℝ → ℝ) : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun t => (1 / 2 : ℂ) * ((-γ : ℂ) + Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ)),
    fun t => (-γ : ℂ) + Complex.I * ((η₀ + J t + 1 : ℝ) : ℂ),
    fun t => (1 / 2 : ℂ) * ((-γ : ℂ) + Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ)))

/-- The Riccati vector field with `thetaNeuronRiccatiCoeffs` equals `thetaNeuronOARHS`. -/
@[simp]
theorem riccatiRHS_thetaNeuron (γ η₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    riccatiRHS (thetaNeuronRiccatiCoeffs γ η₀ J).1 (thetaNeuronRiccatiCoeffs γ η₀ J).2.1
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 t z = thetaNeuronOARHS γ η₀ J t z := by
  simp only [riccatiRHS, thetaNeuronRiccatiCoeffs, thetaNeuronOARHS]
  push_cast
  ring

/-- Equivalence between Riccati solutions with `thetaNeuronRiccatiCoeffs` and solutions of the
theta-neuron Ott–Antonsen ODE on `S`. -/
theorem isComplexRiccatiSolOn_thetaNeuron_iff (γ η₀ : ℝ) (J : ℝ → ℝ) (S : Set ℝ) (z : ℝ → ℂ) :
    IsComplexRiccatiSolOn (thetaNeuronRiccatiCoeffs γ η₀ J).1
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.1 (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 S z ↔
      ∀ t ∈ S, HasDerivAt z (thetaNeuronOARHS γ η₀ J t (z t)) t := by
  simp [IsComplexRiccatiSolOn, riccatiRHS_thetaNeuron]

/-! ### Modulus-Squared Derivative and Closed Unit Disc Invariance -/

private lemma hasDerivAt_normSq_of_hasDerivAt {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => ‖z s‖ ^ 2) (2 * (starRingEnd ℂ (z t) * z').re) t := by
  have hfn : (fun s => ‖z s‖ ^ 2) = fun s => (z s * starRingEnd ℂ (z s)).re := by
    ext s
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hmul : HasDerivAt (fun s => z s * starRingEnd ℂ (z s))
      (z' * starRingEnd ℂ (z t) + z t * starRingEnd ℂ z') t :=
    hz.mul hz.star
  have hre : HasDerivAt (fun s => (z s * starRingEnd ℂ (z s)).re)
      (z' * starRingEnd ℂ (z t) + z t * starRingEnd ℂ z').re t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
  have hval : (z' * starRingEnd ℂ (z t) + z t * starRingEnd ℂ z').re =
      2 * (starRingEnd ℂ (z t) * z').re := by
    have hconj : (z t * starRingEnd ℂ z').re = (starRingEnd ℂ (z t) * z').re := by
      calc
        (z t * starRingEnd ℂ z').re = (starRingEnd ℂ (z t * starRingEnd ℂ z')).re :=
          (Complex.conj_re _).symm
        _ = (starRingEnd ℂ (z t) * z').re := by
          rw [map_mul, Complex.conj_conj]
    rw [Complex.add_re, hconj, mul_comm z' (starRingEnd ℂ (z t)), two_mul]
  rw [hfn, ← hval]
  exact hre

/-- Time derivative of the squared modulus `‖z t‖ ^ 2` along a solution of the complex Riccati
equation. -/
theorem hasDerivAt_normSq_of_isComplexRiccatiSolOn {c₀ c₁ c₂ : ℝ → ℂ} {S : Set ℝ} {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ S z) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => ‖z s‖ ^ 2)
      (2 * (starRingEnd ℂ (c₀ t) * z t + (c₁ t + c₂ t * z t) * (‖z t‖ ^ 2 : ℂ)).re) t := by
  have hderiv := hasDerivAt_normSq_of_hasDerivAt (hz t ht)
  have hnormSq : z t * starRingEnd ℂ (z t) = (‖z t‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have halg : (starRingEnd ℂ (z t) * riccatiRHS c₀ c₁ c₂ t (z t)).re =
      (starRingEnd ℂ (c₀ t) * z t + (c₁ t + c₂ t * z t) * (‖z t‖ ^ 2 : ℂ)).re := by
    rw [riccatiRHS]
    have h1 : starRingEnd ℂ (z t) * (c₀ t + c₁ t * z t + c₂ t * z t ^ 2) =
        starRingEnd ℂ (starRingEnd ℂ (c₀ t) * z t) +
          (c₁ t + c₂ t * z t) * (z t * starRingEnd ℂ (z t)) := by
      rw [map_mul, Complex.conj_conj]
      ring
    rw [h1, hnormSq, Complex.add_re, Complex.conj_re, ← Complex.add_re]
  simpa only [halg] using hderiv

/-- Non-strict boundary inwardness condition on the unit circle ensuring forward invariance of the
closed unit disc for the complex Riccati equation. -/
def IsRiccatiDiscInwardOn (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ z : Circle, (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re ≤ 0

/-- Strict boundary inwardness condition on the unit circle ensuring trajectories enter the open
unit disc. -/
def IsStrictRiccatiDiscInwardOn (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ z : Circle, (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re < 0

/-- Unfolding lemma for `IsRiccatiDiscInwardOn`. -/
theorem isRiccatiDiscInwardOn_def (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) :
    IsRiccatiDiscInwardOn c₀ c₁ c₂ S ↔
      ∀ t ∈ S, ∀ z : Circle, (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re ≤ 0 :=
  Iff.rfl

/-- Unfolding lemma for `IsStrictRiccatiDiscInwardOn`. -/
theorem isStrictRiccatiDiscInwardOn_def (c₀ c₁ c₂ : ℝ → ℂ) (S : Set ℝ) :
    IsStrictRiccatiDiscInwardOn c₀ c₁ c₂ S ↔
      ∀ t ∈ S, ∀ z : Circle, (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re < 0 :=
  Iff.rfl

/-- Strict boundary inwardness implies non-strict boundary inwardness. -/
theorem IsStrictRiccatiDiscInwardOn.isRiccatiDiscInwardOn {c₀ c₁ c₂ : ℝ → ℂ} {S : Set ℝ}
    (h : IsStrictRiccatiDiscInwardOn c₀ c₁ c₂ S) : IsRiccatiDiscInwardOn c₀ c₁ c₂ S :=
  fun t ht z => (h t ht z).le

private lemma riccati_normSq_deriv_le_outside {c₀ c₁ c₂ : ℝ → ℂ} {S : Set ℝ}
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ S) {t : ℝ} (ht : t ∈ S) {w : ℂ}
    (hw1 : 1 ≤ ‖w‖) (hw2 : ‖w‖ ≤ 2) :
    2 * (starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (‖w‖ ^ 2 : ℂ)).re ≤
      (4 * ‖c₀ t‖ + 8 * ‖c₂ t‖) * (‖w‖ ^ 2 - 1) := by
  set r : ℝ := ‖w‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hw1
  have hu_norm : ‖w / (r : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  let u : Circle := ⟨w / (r : ℂ), mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hw_eq : w = (r : ℂ) * (u : ℂ) := by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    change w = (r : ℂ) * (w / (r : ℂ))
    rw [mul_div_cancel₀ w hr0]
  set A : ℂ := starRingEnd ℂ (c₀ t) * (u : ℂ)
  set B : ℂ := c₁ t
  set C : ℂ := c₂ t * (u : ℂ)
  have halg : starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (r ^ 2 : ℂ) =
      ((r ^ 2 : ℝ) : ℂ) * (A + B + C) + ((r - r ^ 2 : ℝ) : ℂ) * A +
        ((r ^ 3 - r ^ 2 : ℝ) : ℂ) * C := by
    rw [hw_eq]
    simp only [A, B, C]
    push_cast
    ring
  have hre : (starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (r ^ 2 : ℂ)).re =
      r ^ 2 * (A + B + C).re + (r - r ^ 2) * A.re + (r ^ 3 - r ^ 2) * C.re := by
    rw [halg, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  have hin_u : (A + B + C).re ≤ 0 := hin t ht u
  have hterm1 : 2 * (r ^ 2 * (A + B + C).re) ≤ 0 := by
    have hprod : r ^ 2 * (A + B + C).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hin_u
    linarith
  have hA_norm : ‖A‖ = ‖c₀ t‖ := by
    simp [A, Circle.norm_coe]
  have hC_norm : ‖C‖ = ‖c₂ t‖ := by
    simp [C, Circle.norm_coe]
  have hA_re : -A.re ≤ ‖c₀ t‖ := by
    rw [← hA_norm]
    exact (abs_le.mp (Complex.abs_re_le_norm A)).1 |> neg_le_of_neg_le
  have hC_re : C.re ≤ ‖c₂ t‖ := by
    rw [← hC_norm]
    exact Complex.re_le_norm C
  have hr_sub_nonneg : 0 ≤ r ^ 2 - r := by nlinarith
  have hr_cube_nonneg : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith
  have hterm2 : 2 * ((r - r ^ 2) * A.re) ≤ 4 * ‖c₀ t‖ * (r ^ 2 - 1) := by
    have hstep1 : 2 * ((r - r ^ 2) * A.re) = 2 * (r ^ 2 - r) * (-A.re) := by ring
    have hstep2 : 2 * (r ^ 2 - r) * (-A.re) ≤ 2 * (r ^ 2 - r) * ‖c₀ t‖ :=
      mul_le_mul_of_nonneg_left hA_re (by positivity)
    have hpoly : 2 * (r ^ 2 - r) ≤ 4 * (r ^ 2 - 1) := by nlinarith
    have hstep3 : 2 * (r ^ 2 - r) * ‖c₀ t‖ ≤ 4 * (r ^ 2 - 1) * ‖c₀ t‖ :=
      mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    linarith [show 4 * (r ^ 2 - 1) * ‖c₀ t‖ = 4 * ‖c₀ t‖ * (r ^ 2 - 1) by ring]
  have hterm3 : 2 * ((r ^ 3 - r ^ 2) * C.re) ≤ 8 * ‖c₂ t‖ * (r ^ 2 - 1) := by
    have hstep1 : 2 * ((r ^ 3 - r ^ 2) * C.re) ≤ 2 * (r ^ 3 - r ^ 2) * ‖c₂ t‖ := by
      have h' : 2 * (r ^ 3 - r ^ 2) * C.re ≤ 2 * (r ^ 3 - r ^ 2) * ‖c₂ t‖ :=
        mul_le_mul_of_nonneg_left hC_re (by positivity)
      linarith
    have hpoly : 2 * (r ^ 3 - r ^ 2) ≤ 8 * (r ^ 2 - 1) := by nlinarith
    have hstep2 : 2 * (r ^ 3 - r ^ 2) * ‖c₂ t‖ ≤ 8 * (r ^ 2 - 1) * ‖c₂ t‖ :=
      mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    linarith [show 8 * (r ^ 2 - 1) * ‖c₂ t‖ = 8 * ‖c₂ t‖ * (r ^ 2 - 1) by ring]
  rw [hre]
  linarith

/-- Forward invariance of the closed unit disc on `[0, T]` for complex Riccati solutions
satisfying non-strict boundary inwardness. -/
theorem norm_le_one_on_Icc_of_isComplexRiccatiSolOn {c₀ c₁ c₂ : ℝ → ℂ} {T : ℝ}
    (hc₀ : ContinuousOn c₀ (Icc 0 T)) (hc₂ : ContinuousOn c₂ (Icc 0 T)) {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 T) z)
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 T)) (hz0 : ‖z 0‖ ≤ 1) :
    ∀ t ∈ Icc 0 T, ‖z t‖ ≤ 1 := by
  have hz_cont : ContinuousOn z (Icc 0 T) := fun s hs =>
    (hz s hs).differentiableAt.continuousAt.continuousWithinAt
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀_mem, ht₀_gt⟩
  set M : ℝ := min ‖z t₀‖ (3 / 2)
  have hM_gt : 1 < M := lt_min ht₀_gt (by norm_num)
  have hM_le_t₀ : M ≤ ‖z t₀‖ := min_le_left _ _
  have hM_le_two : M ≤ 3 / 2 := min_le_right _ _
  have ht₀_sub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀_mem.2
  let S₂ : Set ℝ := {s ∈ Icc 0 t₀ | M ≤ ‖z s‖}
  have hS₂_ne : S₂.Nonempty := ⟨t₀, ⟨ht₀_mem.1, le_rfl⟩, hM_le_t₀⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ hs => hs.1.1⟩
  have hS₂_closed : IsClosed S₂ :=
    (hz_cont.mono ht₀_sub).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have ht₂_pos : 0 < t₂ := by
    rcases eq_or_lt_of_le ht₂_mem.1.1 with h0 | hpos
    · exfalso
      have hM0 : M ≤ ‖z 0‖ := h0 ▸ ht₂_mem.2
      linarith
    · exact hpos
  have hlt_M : ∀ s ∈ Ico 0 t₂, ‖z s‖ < M := by
    intro s hs
    by_contra hge
    push Not at hge
    have hsS₂ : s ∈ S₂ := ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hge⟩
    exact (csInf_le hS₂_bdd hsS₂).not_gt hs.2
  have ht₂_le_M : ‖z t₂‖ ≤ M := by
    have htend : Tendsto (fun s => ‖z s‖) (𝓝[<] t₂) (𝓝 ‖z t₂‖) :=
      (hz t₂ (ht₀_sub ht₂_mem.1)).differentiableAt.continuousAt.norm.continuousWithinAt
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with s hs
    exact (hlt_M s ⟨hs.1.le, hs.2⟩).le
  have ht₂_norm : ‖z t₂‖ = M := le_antisymm ht₂_le_M ht₂_mem.2
  have ht₂_sub : Icc 0 t₂ ⊆ Icc 0 T := fun s hs => ht₀_sub ⟨hs.1, hs.2.trans ht₂_mem.1.2⟩
  let S₁ : Set ℝ := {s ∈ Icc 0 t₂ | ‖z s‖ ≤ 1}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, ht₂_pos.le⟩, hz0⟩
  have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun _ hs => hs.1.2⟩
  have hS₁_closed : IsClosed S₁ :=
    (hz_cont.mono ht₂_sub).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set a : ℝ := sSup S₁
  have ha_mem : a ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have ha_lt_t₂ : a < t₂ := by
    rcases eq_or_lt_of_le ha_mem.1.2 with hEq | hlt
    · exfalso
      have ha_le : ‖z t₂‖ ≤ 1 := hEq ▸ ha_mem.2
      linarith
    · exact hlt
  have hgt_one : ∀ s ∈ Ioc a t₂, 1 < ‖z s‖ := by
    intro s hs
    by_contra hle
    push Not at hle
    have hsS₁ : s ∈ S₁ := ⟨⟨ha_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
    exact (le_csSup hS₁_bdd hsS₁).not_gt hs.1
  have ha_ge_one : 1 ≤ ‖z a‖ := by
    have htend : Tendsto (fun s => ‖z s‖) (𝓝[>] a) (𝓝 ‖z a‖) :=
      (hz a (ht₂_sub ha_mem.1)).differentiableAt.continuousAt.norm.continuousWithinAt
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioc_mem_nhdsGT ha_lt_t₂] with s hs
    exact (hgt_one s hs).le
  have ha_norm : ‖z a‖ = 1 := le_antisymm ha_mem.2 ha_ge_one
  have hat₂_sub : Icc a t₂ ⊆ Icc 0 T := fun s hs =>
    ht₂_sub ⟨ha_mem.1.1.trans hs.1, hs.2⟩
  let f : ℝ → ℝ := fun s => ‖z s‖ ^ 2 - 1
  let f' : ℝ → ℝ := fun s =>
    2 * (starRingEnd ℂ (c₀ s) * z s + (c₁ s + c₂ s * z s) * (‖z s‖ ^ 2 : ℂ)).re
  let q : ℝ → ℝ := fun s => 4 * ‖c₀ s‖ + 8 * ‖c₂ s‖
  have hf_cont : ContinuousOn f (Icc a t₂) :=
    ((hz_cont.mono hat₂_sub).norm.pow 2).sub continuousOn_const
  have hq_cont_Icc : ContinuousOn q (Icc a t₂) :=
    (continuousOn_const.mul (hc₀.mono hat₂_sub).norm).add
      (continuousOn_const.mul (hc₂.mono hat₂_sub).norm)
  have hq_cont_Ioo : ContinuousOn q (Ioo a t₂) := hq_cont_Icc.mono Ioo_subset_Icc_self
  have hq_int : IntervalIntegrable q volume a t₂ :=
    hq_cont_Icc.intervalIntegrable_of_Icc ha_lt_t₂.le
  have hf_deriv : ∀ s ∈ Ioo a t₂, HasDerivAt f (f' s) s := fun s hs =>
    (hasDerivAt_normSq_of_isComplexRiccatiSolOn hz (hat₂_sub (Ioo_subset_Icc_self hs))).sub_const 1
  have hineq : ∀ s ∈ Ioo a t₂, f' s ≤ q s * f s := by
    intro s hs
    have hs1 : 1 ≤ ‖z s‖ := (hgt_one s ⟨hs.1, hs.2.le⟩).le
    have hs2 : ‖z s‖ ≤ 2 :=
      (hlt_M s ⟨ha_mem.1.1.trans hs.1.le, hs.2⟩).le.trans (by linarith)
    exact riccati_normSq_deriv_le_outside hin (hat₂_sub (Ioo_subset_Icc_self hs)) hs1 hs2
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ha_lt_t₂.le
    hf_cont hq_cont_Ioo hq_int hf_deriv hineq
  have hfa : f a = 0 := by simp [f, ha_norm]
  rw [hfa, zero_mul] at hcomp
  have hft₂ : 0 < f t₂ := by
    dsimp [f]
    nlinarith
  exact hcomp.not_gt hft₂

/-- Forward invariance of the closed unit disc on `[0, ∞)` for complex Riccati solutions
satisfying non-strict boundary inwardness. -/
theorem norm_le_one_of_isComplexRiccatiSolOn {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : ContinuousOn c₀ (Ici 0)) (hc₂ : ContinuousOn c₂ (Ici 0)) {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) z)
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Ici 0)) (hz0 : ‖z 0‖ ≤ 1) :
    ∀ t : ℝ, 0 < t → ‖z t‖ ≤ 1 := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  exact norm_le_one_on_Icc_of_isComplexRiccatiSolOn (hc₀.mono hsub) (hc₂.mono hsub)
    (fun s hs => hz s (hsub hs)) (fun s hs => hin s (hsub hs)) hz0 t ⟨ht.le, le_rfl⟩

/-- A real function attaining its maximum on `[0, t₀]` at the right endpoint `t₀ > 0` has
nonnegative derivative at `t₀`. -/
theorem deriv_nonneg_of_le_on_Icc {t₀ : ℝ} {g : ℝ → ℝ} {g' : ℝ} (ht₀ : 0 < t₀)
    (hle : ∀ s ∈ Icc 0 t₀, g s ≤ g t₀) (hg : HasDerivAt g g' t₀) : 0 ≤ g' := by
  have htend : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsLT_le_nhdsNE t₀)
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle s ⟨hs.1.le, hs.2.le⟩)) (sub_neg.mpr hs.2).le

/-- Under strict boundary inwardness on the unit circle, any complex Riccati solution starting in
the closed unit disc enters the open unit disc immediately for `t ∈ (0, T]`. -/
theorem norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn {c₀ c₁ c₂ : ℝ → ℂ} {T : ℝ}
    (hc₀ : ContinuousOn c₀ (Icc 0 T)) (hc₂ : ContinuousOn c₂ (Icc 0 T)) {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 T) z)
    (hstrict : IsStrictRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 T)) (hz0 : ‖z 0‖ ≤ 1) :
    ∀ t ∈ Ioc 0 T, ‖z t‖ < 1 := by
  have hle : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ 1 :=
    norm_le_one_on_Icc_of_isComplexRiccatiSolOn hc₀ hc₂ hz hstrict.isRiccatiDiscInwardOn hz0
  intro t ht
  by_contra hnot
  push Not at hnot
  have hzt_norm : ‖z t‖ = 1 := le_antisymm (hle t ⟨ht.1.le, ht.2⟩) hnot
  let u : Circle := ⟨z t, mem_sphere_zero_iff_norm.mpr hzt_norm⟩
  have hg_le : ∀ s ∈ Icc 0 t, ‖z s‖ ^ 2 ≤ ‖z t‖ ^ 2 := by
    intro s hs
    have hs1 : ‖z s‖ ≤ 1 := hle s ⟨hs.1, hs.2.trans ht.2⟩
    have hs0 : 0 ≤ ‖z s‖ := norm_nonneg _
    rw [hzt_norm, one_pow]
    nlinarith
  have hg_deriv := hasDerivAt_normSq_of_isComplexRiccatiSolOn hz ⟨ht.1.le, ht.2⟩
  have hg_nonneg : 0 ≤ 2 * (starRingEnd ℂ (c₀ t) * z t +
      (c₁ t + c₂ t * z t) * (‖z t‖ ^ 2 : ℂ)).re :=
    deriv_nonneg_of_le_on_Icc ht.1 hg_le hg_deriv
  have hg_neg : 2 * (starRingEnd ℂ (c₀ t) * z t +
      (c₁ t + c₂ t * z t) * (‖z t‖ ^ 2 : ℂ)).re < 0 := by
    have hu : (u : ℂ) = z t := rfl
    have hre : starRingEnd ℂ (c₀ t) * z t + (c₁ t + c₂ t * z t) * (‖z t‖ ^ 2 : ℂ) =
        starRingEnd ℂ (c₀ t) * (u : ℂ) + c₁ t + c₂ t * (u : ℂ) := by
      rw [hzt_norm, hu]
      push_cast
      ring
    rw [hre]
    linarith [hstrict t ⟨ht.1.le, ht.2⟩ u]
  exact hg_nonneg.not_gt hg_neg

/-! ### Boundary Inwardness for Oscillator and Theta-Neuron Models -/

/-- Exact boundary real-part identity on the unit circle for the driven phase-oscillator
Ott–Antonsen Riccati equation. -/
theorem oscillator_riccati_boundary_re (γ ω₀ : ℝ) (W : ℝ → ℂ) (t : ℝ) (z : Circle) :
    (starRingEnd ℂ ((oscillatorRiccatiCoeffs γ ω₀ W).1 t) * (z : ℂ) +
      (oscillatorRiccatiCoeffs γ ω₀ W).2.1 t +
      (oscillatorRiccatiCoeffs γ ω₀ W).2.2 t * (z : ℂ)).re = -γ := by
  dsimp only [oscillatorRiccatiCoeffs]
  rw [map_mul, map_div₀, map_one, map_ofNat]
  have halg : (1 / 2 : ℂ) * starRingEnd ℂ (W t) * (z : ℂ) + ((-γ : ℂ) + Complex.I * (ω₀ : ℂ)) +
      (-(1 / 2 : ℂ) * starRingEnd ℂ (W t)) * (z : ℂ) = (-γ : ℂ) + Complex.I * (ω₀ : ℂ) := by
    ring
  rw [halg]
  simp

/-- Exact boundary real-part identity on the unit circle for the theta-neuron Ott–Antonsen
Riccati equation. -/
theorem thetaNeuron_riccati_boundary_re (γ η₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) (z : Circle) :
    (starRingEnd ℂ ((thetaNeuronRiccatiCoeffs γ η₀ J).1 t) * (z : ℂ) +
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.1 t +
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 t * (z : ℂ)).re = -γ * ((z : ℂ).re + 1) := by
  have hconj :
      starRingEnd ℂ ((thetaNeuronRiccatiCoeffs γ η₀ J).1 t) =
        (1 / 2 : ℂ) * ((-γ : ℂ) - Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ)) := by
    simp [thetaNeuronRiccatiCoeffs, map_ofNat]
    ring
  rw [hconj]
  dsimp only [thetaNeuronRiccatiCoeffs]
  have h1 :
      (1 / 2 : ℂ) * ((-γ : ℂ) - Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ)) * (z : ℂ) +
        ((-γ : ℂ) + Complex.I * ((η₀ + J t + 1 : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * ((-γ : ℂ) + Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ)) * (z : ℂ) =
      (-γ : ℂ) * (z : ℂ) + (-γ : ℂ) + Complex.I * ((η₀ + J t + 1 : ℝ) : ℂ) := by
    ring
  rw [h1]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Non-strict boundary inwardness holds for the oscillator Ott–Antonsen equation whenever
`0 ≤ γ`. -/
theorem isRiccatiDiscInward_oscillator {γ : ℝ} (hγ : 0 ≤ γ) (ω₀ : ℝ) (W : ℝ → ℂ) (S : Set ℝ) :
    IsRiccatiDiscInwardOn (oscillatorRiccatiCoeffs γ ω₀ W).1
      (oscillatorRiccatiCoeffs γ ω₀ W).2.1 (oscillatorRiccatiCoeffs γ ω₀ W).2.2 S := by
  intro t _ z
  rw [oscillator_riccati_boundary_re]
  linarith

/-- Strict boundary inwardness holds for the oscillator Ott–Antonsen equation whenever `0 < γ`. -/
theorem isStrictRiccatiDiscInward_oscillator {γ : ℝ} (hγ : 0 < γ) (ω₀ : ℝ) (W : ℝ → ℂ)
    (S : Set ℝ) :
    IsStrictRiccatiDiscInwardOn (oscillatorRiccatiCoeffs γ ω₀ W).1
      (oscillatorRiccatiCoeffs γ ω₀ W).2.1 (oscillatorRiccatiCoeffs γ ω₀ W).2.2 S := by
  intro t _ z
  rw [oscillator_riccati_boundary_re]
  linarith

/-- Non-strict boundary inwardness holds for the theta-neuron Ott–Antonsen equation whenever
`0 ≤ γ`. -/
theorem isRiccatiDiscInward_thetaNeuron {γ : ℝ} (hγ : 0 ≤ γ) (η₀ : ℝ) (J : ℝ → ℝ) (S : Set ℝ) :
    IsRiccatiDiscInwardOn (thetaNeuronRiccatiCoeffs γ η₀ J).1
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.1 (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 S := by
  intro t _ z
  rw [thetaNeuron_riccati_boundary_re]
  have hre : -1 ≤ (z : ℂ).re := by
    have h := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h
    exact (abs_le.mp h).1
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (by linarith)

/-- Strict boundary inwardness holds for the theta-neuron Ott–Antonsen equation at every point
`z ≠ -1` of the unit circle whenever `0 < γ`. -/
theorem isStrictRiccatiDiscInward_thetaNeuron_compl_neg_one {γ : ℝ} (hγ : 0 < γ) (η₀ : ℝ)
    (J : ℝ → ℝ) (t : ℝ) {z : Circle} (hz : (z : ℂ) ≠ -1) :
    (starRingEnd ℂ ((thetaNeuronRiccatiCoeffs γ η₀ J).1 t) * (z : ℂ) +
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.1 t +
      (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 t * (z : ℂ)).re < 0 := by
  rw [thetaNeuron_riccati_boundary_re]
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hnormSq := Circle.normSq_coe z
    rwa [Complex.normSq_apply, ← sq, ← sq] at hnormSq
  have hre_ge : -1 ≤ (z : ℂ).re := by
    have h := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h
    exact (abs_le.mp h).1
  have hre_gt : -1 < (z : ℂ).re := by
    refine lt_of_le_of_ne hre_ge ?_
    intro hEq
    have him0 : (z : ℂ).im = 0 := by
      have him_sq : (z : ℂ).im ^ 2 = 0 := by
        rw [← hEq] at hsq
        linarith
      exact sq_eq_zero_iff.mp him_sq
    exact hz (Complex.ext (by simpa using hEq.symm) (by simpa using him0))
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) (by linarith)

end

end Papers.arxiv_2206_01481
