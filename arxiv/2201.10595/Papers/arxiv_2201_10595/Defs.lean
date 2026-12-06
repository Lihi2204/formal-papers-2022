module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Complex matter field
   universal models with optimal scaling for solving combinatorial optimization problems",
   arXiv:2201.10595, https://arxiv.org/abs/2201.10595. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.Combinatorics.SimpleGraph.PhaseColoring

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Matter Field Universal Models: Core Hamiltonians, Dynamics & Universality

This module formalizes the foundational complex-oscillator representation, spin/phase Hamiltonians,
gain-dissipative dynamical equations, Fejér/CFH phase kernels, and Ising/NP-completeness
universality results from `arXiv:2201.10595v1` (`main.tex` lines 61–94, 164–165), under standard
Lean axioms:

- **Eq. (1) (`main.tex:63–66`)**: Complex optical-optimizer Hamiltonian `H_G` (with
  Hermitian-pair reality `mul_star_add_conj_eq_two_re`), classical Ising Hamiltonian `H_I`, and
  classical XY Hamiltonian `H_{XY}`, proving exact specialization `H_G = H_I` on unit-amplitude
  binary phases `{0, π}` and `H_G = H_{XY}` on unit-amplitude continuous phases.
- **Eqs. (2)–(3) (`main.tex:69–77`)**: Coherent Ising machine (`cimVectorField`,
  `cimVectorFieldAt`) and polariton condensate / degenerate laser (`polaritonVectorField`,
  `polaritonVectorFieldAt`) dynamical vector fields with both constant and time-dependent annealing
  schedules `γ(t), h(t)`, proving polariton-to-CIM reductions and exact `HasDerivAt` Lyapunov
  identities (`hasDerivAt_cimPotential_along_flow`, `hasDerivAt_cimPotentialAt_along_flow`) along
  smooth trajectories for symmetric couplings.
- **Eq. (4) (`main.tex:79–83`)**: Explicit Hopfield projection functions (`hopfieldSgn`,
  `hopfieldTanh`, `hopfieldTanhInv`), Hopfield Hamiltonian `hopfieldHamiltonian` (`H_H` with
  antiderivative term `∫_0^{g_i} g⁻¹(x) dx` and time-dependent `hopfieldHamiltonianAt`), vector
  fields (`hopfieldVectorField`, `hopfieldVectorFieldAt`), gradient-descent energy dissipation along
  smooth Eq. (4) flows (`hasDerivAt_hopfieldHamiltonian_along_flow`,
  `hasDerivAt_hopfieldHamiltonian_tanh_along_flow`), and general gradient-descent chain-rule lemma
  (`hasDerivAt_hopfield_gradient_descent`).
- **Eq. (5) (`main.tex:87–93, 164`)**: Complex Field Hamiltonian (CFH) phase kernel `φ_k` and
  bivariate kernel `Φ_k`, exact algebraic universality representing every classical Ising
  Hamiltonian via `Φ_2` and `π`-phase shifts, and `NP`-completeness bridges
  (`kColoring_npComplete`, `tsp_npComplete`, `maxCut_npComplete`,
  `cfhZeroEnergyColoringSet_npComplete`) to `Cslib.Complexity.{KColoring, TSP, MaxCut}`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2201_10595

open PaperLib

universe u

variable {V : Type u}

/-! ### 1. Complex Oscillator Polar Representation & Binary Phases (`main.tex:61–66`) -/

/-- Complex oscillator field `ψ = a * exp(i θ)` with real amplitude `a` and phase `θ`
(`main.tex:61`). -/
noncomputable def complexOscillator (a θ : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Polar exponential representation `complexOscillator a θ = a * exp(i θ)`. -/
theorem complexOscillator_eq_mul_exp (a θ : ℝ) :
    complexOscillator a θ = (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- Norm of `complexOscillator a θ` equals `|a|` for any real amplitude `a`. -/
theorem norm_complexOscillator (a θ : ℝ) : ‖complexOscillator a θ‖ = |a| := by
  unfold complexOscillator
  have hexp : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Norm of `complexOscillator a θ` for nonnegative amplitude `a ≥ 0`. -/
theorem norm_complexOscillator_of_nonneg {a : ℝ} (ha : 0 ≤ a) (θ : ℝ) :
    ‖complexOscillator a θ‖ = a := by
  unfold complexOscillator
  have hexp : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ha]

/-- Norm of a unit-amplitude complex oscillator `complexOscillator 1 θ`. -/
@[simp]
theorem norm_complexOscillator_one (θ : ℝ) : ‖complexOscillator 1 θ‖ = 1 :=
  norm_complexOscillator_of_nonneg zero_le_one θ

/-- Predicate that a phase `θ` takes binary Ising values `0` or `π` (`main.tex:66`). -/
def IsBinaryPhase (θ : ℝ) : Prop :=
  θ = 0 ∨ θ = Real.pi

/-- Map from an Ising spin `s : ℤˣ` (`±1`) to its binary phase in `{0, π}`. -/
noncomputable def spinToBinaryPhase (s : ℤˣ) : ℝ :=
  if s = 1 then 0 else Real.pi

theorem isBinaryPhase_spinToBinaryPhase (s : ℤˣ) : IsBinaryPhase (spinToBinaryPhase s) := by
  unfold spinToBinaryPhase IsBinaryPhase
  split_ifs <;> simp

/-- Unit-amplitude oscillator at `spinToBinaryPhase s` equals `(s : ℂ) ∈ {+1, -1}`. -/
theorem complexOscillator_one_spinToBinaryPhase (s : ℤˣ) :
    complexOscillator 1 (spinToBinaryPhase s) = ((s : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [complexOscillator, spinToBinaryPhase]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [complexOscillator, spinToBinaryPhase, hne, ite_false, Complex.ofReal_one, one_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [mul_comm, Complex.exp_pi_mul_I]

/-! ### 2. Ising, XY, and General Complex Optical-Optimizer Hamiltonians (`main.tex:61–66`) -/

/-- Classical Ising Hamiltonian `H_I(s) = -∑_{i} ∑_{j ≠ i} W_{ij} s_i s_j` (`main.tex:61`). -/
noncomputable def isingHamiltonian [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (s : V → ℤˣ) : ℝ :=
  -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)

/-- Classical XY Hamiltonian `H_{XY}(θ) = -∑_{i} ∑_{j ≠ i} W_{ij} cos(θ_i - θ_j)`
(`main.tex:66`). -/
noncomputable def xyHamiltonian [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (θ : V → ℝ) : ℝ :=
  -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * Real.cos (θ i - θ j)

/-- Complex optical-optimizer Hamiltonian `H_G(ψ) = -(1/2) ∑_{i, j ≠ i} W_{ij} (ψ_i ψ_j^* + c.c.)`
(`Eq. (1)`, , `main.tex:63–65`). -/
noncomputable def generalComplexHamiltonian [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (ψ : V → ℂ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i,
      W i j * (ψ i * star (ψ j) + star (ψ i) * ψ j).re

/-- Each Hermitian pair `ψ_i ψ_j^* + ψ_i^* ψ_j` in Eq. (1) has zero imaginary part and equals
`2 * Re(ψ_i ψ_j^*)`. -/
theorem mul_star_add_conj_eq_two_re (z w : ℂ) :
    z * star w + star z * w = ((2 * ((z.re * w.re + z.im * w.im) : ℝ)) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- Coordinate expansion `H_G(ψ) = -∑_{i, j ≠ i} W_{ij} (Re ψ_i Re ψ_j + Im ψ_i Im ψ_j)`. -/
theorem generalComplexHamiltonian_eq_re_im [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (ψ : V → ℂ) :
    generalComplexHamiltonian W ψ =
      -∑ i : V, ∑ j ∈ Finset.univ.erase i,
          W i j * ((ψ i).re * (ψ j).re + (ψ i).im * (ψ j).im) := by
  unfold generalComplexHamiltonian
  have hterm (i j : V) :
      W i j * (ψ i * star (ψ j) + star (ψ i) * ψ j).re =
        2 * (W i j * ((ψ i).re * (ψ j).re + (ψ i).im * (ψ j).im)) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Reduction of `H_G` to `H_I` (`main.tex:66`)**: when amplitudes are `a_i = 1` and phases take
binary Ising values `{0, π}` (`spinToBinaryPhase (s i)`), `H_G` equals `H_I`. -/
theorem generalComplexHamiltonian_eq_isingHamiltonian [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (s : V → ℤˣ) :
    generalComplexHamiltonian W (fun i ↦ complexOscillator 1 (spinToBinaryPhase (s i))) =
      isingHamiltonian W s := by
  rw [generalComplexHamiltonian_eq_re_im]
  unfold isingHamiltonian
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [complexOscillator_one_spinToBinaryPhase, complexOscillator_one_spinToBinaryPhase]
  simp only [Complex.intCast_re, Complex.intCast_im, mul_zero, add_zero]
  ring

/-- Binary-phase converse (`main.tex:66`): any unit-amplitude configuration with phases in `{0, π}`
evaluates `H_G` identically to `H_I` on the corresponding Ising spin configuration. -/
theorem exists_ising_of_binary_phases [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    {θ : V → ℝ} (hθ : ∀ i, IsBinaryPhase (θ i)) :
    ∃ s : V → ℤˣ,
      generalComplexHamiltonian W (fun i ↦ complexOscillator 1 (θ i)) = isingHamiltonian W s := by
  classical
  let s : V → ℤˣ := fun i ↦ if θ i = 0 then 1 else -1
  refine ⟨s, ?_⟩
  have hph (i : V) : spinToBinaryPhase (s i) = θ i := by
    rcases hθ i with h0 | hpi
    · simp [s, spinToBinaryPhase, h0]
    · have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      have hneg : (-1 : ℤˣ) ≠ 1 := by decide
      simp [s, spinToBinaryPhase, hpi, hpi0, hneg]
  simp_rw [← hph]
  exact generalComplexHamiltonian_eq_isingHamiltonian W s

/-- **Reduction of `H_G` to Classical XY (`main.tex:66`)**: when amplitudes are `a_i = 1` and
phases `θ : V → ℝ` are free, `H_G` coincides with `xyHamiltonian W θ`. -/
theorem generalComplexHamiltonian_eq_xyHamiltonian [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (θ : V → ℝ) :
    generalComplexHamiltonian W (fun i ↦ complexOscillator 1 (θ i)) = xyHamiltonian W θ := by
  rw [generalComplexHamiltonian_eq_re_im]
  unfold xyHamiltonian
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcos (x : ℝ) : (complexOscillator 1 x).re = Real.cos x := by
    unfold complexOscillator
    rw [Complex.ofReal_one, one_mul, mul_comm, Complex.exp_ofReal_mul_I_re]
  have hsin (x : ℝ) : (complexOscillator 1 x).im = Real.sin x := by
    unfold complexOscillator
    rw [Complex.ofReal_one, one_mul, mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [hcos, hcos, hsin, hsin, Real.cos_sub]

/-! ### 3. Gain-Dissipative Dynamics & `HasDerivAt` Lyapunov Descent (`main.tex:69–83`) -/

/-- Wirtinger gradient `δH_G / δψ_i^* = -∑_{j ≠ i} W_{ij} ψ_j` for symmetric couplings
(`main.tex:69, 75`). -/
noncomputable def wirtingerGradHG [Fintype V] [DecidableEq V] (W : V → V → ℝ) (ψ : V → ℂ)
    (i : V) : ℂ :=
  -∑ j ∈ Finset.univ.erase i, (W i j : ℂ) * ψ j

/-- Coherent Ising machine (CIM) gain-dissipative vector field
`dψ_i / dt = γ ψ_i^* - ψ_i - |ψ_i|² ψ_i - δH_G / δψ_i^*` (`Eq. (2)`, ,
`main.tex:69`). -/
noncomputable def cimVectorField [Fintype V] [DecidableEq V] (γ : ℝ) (W : V → V → ℝ)
    (ψ : V → ℂ) (i : V) : ℂ :=
  (γ : ℂ) * star (ψ i) - ψ i - ((‖ψ i‖ ^ 2 : ℝ) : ℂ) * ψ i - wirtingerGradHG W ψ i

/-- Real Lyapunov potential generating the autonomous CIM gradient flow (`Eq. (2)`):
`V_{CIM}(ψ) = H_G(ψ) + ∑_i (‖ψ_i‖² + (1/2)‖ψ_i‖⁴ - γ Re(ψ_i²))`. -/
noncomputable def cimPotential [Fintype V] [DecidableEq V] (γ : ℝ) (W : V → V → ℝ)
    (ψ : V → ℂ) : ℝ :=
  generalComplexHamiltonian W ψ +
    ∑ i : V, (‖ψ i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ i‖ ^ 4 - γ * ((ψ i) ^ 2).re)

/-- Polariton condensate / degenerate laser vector field
`dψ_i / dt = (γ - |ψ_i|²) ψ_i - i U₀ |ψ_i|² ψ_i - δH_G / δψ_i^* + h ψ_i^*`
(`Eq. (3)`, , `main.tex:75`). -/
noncomputable def polaritonVectorField [Fintype V] [DecidableEq V] (γ U₀ h : ℝ)
    (W : V → V → ℝ) (ψ : V → ℂ) (i : V) : ℂ :=
  (((γ - ‖ψ i‖ ^ 2 : ℝ) : ℂ) - Complex.I * (U₀ : ℂ) * ((‖ψ i‖ ^ 2 : ℝ) : ℂ)) * ψ i -
    wirtingerGradHG W ψ i + (h : ℂ) * star (ψ i)

/-- At vanishing Kerr self-interaction `U₀ = 0` and linear loss `γ = -1`, the polariton vector
field (`Eq. (3)`) reduces identically to the CIM vector field (`Eq. (2)`). -/
theorem polaritonVectorField_zero_selfInteraction [Fintype V] [DecidableEq V] (h : ℝ)
    (W : V → V → ℝ) (ψ : V → ℂ) (i : V) :
    polaritonVectorField (-1) 0 h W ψ i = cimVectorField h W ψ i := by
  unfold polaritonVectorField cimVectorField
  push_cast
  ring

/-- Time-dependent Coherent Ising Machine (CIM) gain-dissipative vector field
`dψ_i / dt = γ(t) ψ_i^* - ψ_i - |ψ_i|² ψ_i - δH_G / δψ_i^*` with annealing gain schedule
`γ : ℝ → ℝ` (`Eq. (2)`, `main.tex:69`). -/
noncomputable def cimVectorFieldAt [Fintype V] [DecidableEq V] (γ : ℝ → ℝ) (W : V → V → ℝ)
    (t : ℝ) (ψ : V → ℂ) (i : V) : ℂ :=
  cimVectorField (γ t) W ψ i

/-- Time-dependent CIM Lyapunov potential `V_{CIM}(t, ψ)` generated by the gain schedule
`γ : ℝ → ℝ` (`Eq. (2)`, `main.tex:69`). -/
noncomputable def cimPotentialAt [Fintype V] [DecidableEq V] (γ : ℝ → ℝ) (W : V → V → ℝ)
    (t : ℝ) (ψ : V → ℂ) : ℝ :=
  cimPotential (γ t) W ψ

/-- Time-dependent polariton condensate / degenerate laser vector field
`dψ_i / dt = (γ(t) - |ψ_i|²) ψ_i - i U₀ |ψ_i|² ψ_i - δH_G / δψ_i^* + h(t) ψ_i^*`
with time-dependent gain `γ : ℝ → ℝ` and resonant pump `h : ℝ → ℝ` (`Eq. (3)`, `main.tex:75`). -/
noncomputable def polaritonVectorFieldAt [Fintype V] [DecidableEq V] (γ : ℝ → ℝ) (U₀ : ℝ)
    (h : ℝ → ℝ) (W : V → V → ℝ) (t : ℝ) (ψ : V → ℂ) (i : V) : ℂ :=
  polaritonVectorField (γ t) U₀ (h t) W ψ i

/-- Constant-schedule specialization of `cimVectorFieldAt` to `cimVectorField`. -/
theorem cimVectorFieldAt_const [Fintype V] [DecidableEq V] (γ : ℝ) (W : V → V → ℝ) (t : ℝ)
    (ψ : V → ℂ) (i : V) :
    cimVectorFieldAt (fun _ ↦ γ) W t ψ i = cimVectorField γ W ψ i := by
  unfold cimVectorFieldAt
  rfl

/-- Constant-schedule specialization of `polaritonVectorFieldAt` to `polaritonVectorField`. -/
theorem polaritonVectorFieldAt_const [Fintype V] [DecidableEq V] (γ U₀ h : ℝ) (W : V → V → ℝ)
    (t : ℝ) (ψ : V → ℂ) (i : V) :
    polaritonVectorFieldAt (fun _ ↦ γ) U₀ (fun _ ↦ h) W t ψ i =
      polaritonVectorField γ U₀ h W ψ i := by
  unfold polaritonVectorFieldAt
  rfl

/-- At vanishing Kerr self-interaction `U₀ = 0` and linear loss `γ(t) = -1`, the time-dependent
polariton vector field (`Eq. (3)`) reduces identically to the time-dependent CIM vector field
(`Eq. (2)`). -/
theorem polaritonVectorFieldAt_zero_selfInteraction [Fintype V] [DecidableEq V] (h : ℝ → ℝ)
    (W : V → V → ℝ) (t : ℝ) (ψ : V → ℂ) (i : V) :
    polaritonVectorFieldAt (fun _ ↦ -1) 0 h W t ψ i = cimVectorFieldAt h W t ψ i :=
  polaritonVectorField_zero_selfInteraction (h t) W ψ i

private lemma hasDerivAt_generalComplexHamiltonian [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) {ψ : ℝ → V → ℂ} {ψ' : V → ℂ} {t₀ : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun t ↦ ψ t i) (ψ' i) t₀) :
    HasDerivAt (fun t ↦ generalComplexHamiltonian W (ψ t))
      (2 * ∑ i : V, (wirtingerGradHG W (ψ t₀) i * star (ψ' i)).re) t₀ := by
  have hre (i : V) : HasDerivAt (fun t ↦ (ψ t i).re) (ψ' i).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
  have him (i : V) : HasDerivAt (fun t ↦ (ψ t i).im) (ψ' i).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
  have hpair (i j : V) :
      HasDerivAt
        (fun t ↦ W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im))
        (W i j * (((ψ' i).re * (ψ t₀ j).re + (ψ t₀ i).re * (ψ' j).re) +
          ((ψ' i).im * (ψ t₀ j).im + (ψ t₀ i).im * (ψ' j).im))) t₀ :=
    (((hre i).mul (hre j)).add ((him i).mul (him j))).const_mul (W i j)
  have hinner_sum (i : V) :
      HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.univ.erase i,
          W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im))
        (∑ j ∈ Finset.univ.erase i,
          W i j * (((ψ' i).re * (ψ t₀ j).re + (ψ t₀ i).re * (ψ' j).re) +
            ((ψ' i).im * (ψ t₀ j).im + (ψ t₀ i).im * (ψ' j).im))) t₀ := by
    have hs := HasDerivAt.sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hpair i j
    have hfeq :
        (∑ j ∈ Finset.univ.erase i,
            fun t ↦ W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im)) =
          fun t ↦ ∑ j ∈ Finset.univ.erase i,
            W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im) := by
      ext t
      simp
    rwa [hfeq] at hs
  have hsum :
      HasDerivAt
        (fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i,
          W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im))
        (-∑ i : V, ∑ j ∈ Finset.univ.erase i,
          W i j * (((ψ' i).re * (ψ t₀ j).re + (ψ t₀ i).re * (ψ' j).re) +
            ((ψ' i).im * (ψ t₀ j).im + (ψ t₀ i).im * (ψ' j).im))) t₀ := by
    have hs := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hinner_sum i).neg
    have hfeq :
        (-(∑ i : V, fun t ↦ ∑ j ∈ Finset.univ.erase i,
            W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im))) =
          fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i,
            W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im) := by
      ext t
      simp
    rwa [hfeq] at hs
  have hfun :
      (fun t ↦ generalComplexHamiltonian W (ψ t)) =
        fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i,
          W i j * ((ψ t i).re * (ψ t j).re + (ψ t i).im * (ψ t j).im) := by
    ext t
    exact generalComplexHamiltonian_eq_re_im W (ψ t)
  rw [hfun]
  convert hsum using 1
  -- Symmetrize the off-diagonal double sum via `W i j = W j i`.
  let f : V → V → ℝ := fun i j ↦
    if i = j then 0 else W i j * ((ψ' i).re * (ψ t₀ j).re + (ψ' i).im * (ψ t₀ j).im)
  have hf_erase (i : V) :
      (∑ j ∈ Finset.univ.erase i,
        W i j * ((ψ' i).re * (ψ t₀ j).re + (ψ' i).im * (ψ t₀ j).im)) =
        ∑ j : V, f i j := by
    rw [← Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i)]
    simp only [f, ite_true, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ite_false]
  have hg_erase (i : V) :
      (∑ j ∈ Finset.univ.erase i,
        W i j * ((ψ t₀ i).re * (ψ' j).re + (ψ t₀ i).im * (ψ' j).im)) =
        ∑ j : V, f j i := by
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ f j i) (Finset.mem_univ i)]
    simp only [f, ite_true, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [hji, ite_false, hW i j]
    ring
  have hsplit :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        W i j * (((ψ' i).re * (ψ t₀ j).re + (ψ t₀ i).re * (ψ' j).re) +
          ((ψ' i).im * (ψ t₀ j).im + (ψ t₀ i).im * (ψ' j).im))) =
        (∑ i : V, ∑ j : V, f i j) + ∑ i : V, ∑ j : V, f j i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf_erase i, ← hg_erase i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hswap : (∑ i : V, ∑ j : V, f j i) = ∑ i : V, ∑ j : V, f i j := Finset.sum_comm
  have hwirt (i : V) :
      (wirtingerGradHG W (ψ t₀) i * star (ψ' i)).re = -∑ j : V, f i j := by
    rw [← hf_erase i]
    unfold wirtingerGradHG
    simp only [neg_mul, Complex.neg_re, neg_inj, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hwirt]
  rw [hsplit, hswap, Finset.sum_neg_distrib]
  ring

/-- **CIM Lyapunov Dissipation Theorem (`Eq. (2)`, `main.tex:69`)**: along any differentiable
trajectory solving `dψ_i / dt = cimVectorField γ W ψ i` with symmetric couplings `W`, the CIM
potential `cimPotential γ W (ψ t)` has time derivative `-2 ∑_i ‖ψ'_i‖² ≤ 0`. -/
theorem hasDerivAt_cimPotential_along_flow [Fintype V] [DecidableEq V]
    {γ : ℝ} {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i)
    {ψ : ℝ → V → ℂ} {ψ' : V → ℂ} {t₀ : ℝ}
    (hderiv : ∀ i, HasDerivAt (fun t ↦ ψ t i) (ψ' i) t₀)
    (hflow : ∀ i, ψ' i = cimVectorField γ W (ψ t₀) i) :
    HasDerivAt (fun t ↦ cimPotential γ W (ψ t)) (-2 * ∑ i : V, ‖ψ' i‖ ^ 2) t₀ ∧
      -2 * ∑ i : V, ‖ψ' i‖ ^ 2 ≤ 0 := by
  refine ⟨?_, ?_⟩
  · have hHG := hasDerivAt_generalComplexHamiltonian hW hderiv
    have hre (i : V) : HasDerivAt (fun t ↦ (ψ t i).re) (ψ' i).re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
    have him (i : V) : HasDerivAt (fun t ↦ (ψ t i).im) (ψ' i).im t₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
    have hnorm2 (i : V) :
        HasDerivAt (fun t ↦ ‖ψ t i‖ ^ 2)
          (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im)) t₀ := by
      have heq : (fun t ↦ ‖ψ t i‖ ^ 2) = fun t ↦ (ψ t i).re ^ 2 + (ψ t i).im ^ 2 := by
        ext t
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [heq]
      convert ((hre i).pow 2).add ((him i).pow 2) using 1
      ring
    have hnorm4 (i : V) :
        HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4)
          (2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im)) t₀ := by
      have heq : (fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4) =
          fun t ↦ (1 / 2 : ℝ) * (‖ψ t i‖ ^ 2) ^ 2 := by
        ext t
        ring
      rw [heq]
      convert ((hnorm2 i).pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    have hsq_re (i : V) :
        HasDerivAt (fun t ↦ γ * ((ψ t i) ^ 2).re)
          (2 * γ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im)) t₀ := by
      have heq : (fun t ↦ γ * ((ψ t i) ^ 2).re) =
          fun t ↦ γ * ((ψ t i).re ^ 2 - (ψ t i).im ^ 2) := by
        ext t
        simp only [sq, Complex.mul_re]
      rw [heq]
      convert (((hre i).pow 2).sub ((him i).pow 2)).const_mul γ using 1
      ring
    have hloc :
        HasDerivAt
          (fun t ↦ ∑ i : V, (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ * ((ψ t i) ^ 2).re))
          (∑ i : V,
            (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) +
              2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) -
              2 * γ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im))) t₀ := by
      have hs := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        ((hnorm2 i).add (hnorm4 i)).sub (hsq_re i)
      have hfeq :
          (∑ i : V, (((fun t ↦ ‖ψ t i‖ ^ 2) + fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4) -
              fun t ↦ γ * ((ψ t i) ^ 2).re)) =
            fun t ↦ ∑ i : V,
              (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ * ((ψ t i) ^ 2).re) := by
        ext t
        simp
      rwa [hfeq] at hs
    have hcomb := hHG.add hloc
    have hpot_eq :
        ((fun t ↦ generalComplexHamiltonian W (ψ t)) +
            fun t ↦ ∑ i : V,
              (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ * ((ψ t i) ^ 2).re)) =
          fun t ↦ cimPotential γ W (ψ t) := rfl
    rw [hpot_eq] at hcomb
    convert hcomb using 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm (i : V) :
        -2 * ‖ψ' i‖ ^ 2 =
          2 * (wirtingerGradHG W (ψ t₀) i * star (ψ' i)).re +
            (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) +
              2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) -
              2 * γ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im)) := by
      have hw :
          wirtingerGradHG W (ψ t₀) i =
            (γ : ℂ) * star (ψ t₀ i) - ψ t₀ i - ((‖ψ t₀ i‖ ^ 2 : ℝ) : ℂ) * ψ t₀ i - ψ' i := by
        have hf := hflow i
        unfold cimVectorField at hf
        linear_combination hf
      rw [hw]
      have hsq' : ‖ψ' i‖ ^ 2 = (ψ' i).re ^ 2 + (ψ' i).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hsq']
      simp only [sub_mul, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  · have hsum_nonneg : 0 ≤ ∑ i : V, ‖ψ' i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- **Time-Dependent CIM Lyapunov Identity (`Eq. (2)`, `main.tex:69`)**: along any
differentiable trajectory solving `dψ_i / dt = cimVectorFieldAt γ W t₀ (ψ t₀) i` with
differentiable gain schedule `γ : ℝ → ℝ` (`HasDerivAt γ γ' t₀`) and symmetric couplings `W`,
`cimPotentialAt γ W t (ψ t)` satisfies
`d/dt V_{CIM}(t, ψ(t)) = -2 ∑_i ‖ψ'_i‖² - γ'(t₀) ∑_i Re(ψ_i(t₀)²)`.
At constant gain (`γ' = 0`), this specializes to `hasDerivAt_cimPotential_along_flow`. -/
theorem hasDerivAt_cimPotentialAt_along_flow [Fintype V] [DecidableEq V]
    {γ : ℝ → ℝ} {γ' : ℝ} {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i)
    {ψ : ℝ → V → ℂ} {ψ' : V → ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ γ' t₀)
    (hderiv : ∀ i, HasDerivAt (fun t ↦ ψ t i) (ψ' i) t₀)
    (hflow : ∀ i, ψ' i = cimVectorFieldAt γ W t₀ (ψ t₀) i) :
    HasDerivAt (fun t ↦ cimPotentialAt γ W t (ψ t))
      (-2 * ∑ i : V, ‖ψ' i‖ ^ 2 - γ' * ∑ i : V, ((ψ t₀ i) ^ 2).re) t₀ := by
  have hHG := hasDerivAt_generalComplexHamiltonian hW hderiv
  have hre (i : V) : HasDerivAt (fun t ↦ (ψ t i).re) (ψ' i).re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
  have him (i : V) : HasDerivAt (fun t ↦ (ψ t i).im) (ψ' i).im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hderiv i)
  have hnorm2 (i : V) :
      HasDerivAt (fun t ↦ ‖ψ t i‖ ^ 2)
        (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im)) t₀ := by
    have heq : (fun t ↦ ‖ψ t i‖ ^ 2) = fun t ↦ (ψ t i).re ^ 2 + (ψ t i).im ^ 2 := by
      ext t
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [heq]
    convert ((hre i).pow 2).add ((him i).pow 2) using 1
    ring
  have hnorm4 (i : V) :
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4)
        (2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im)) t₀ := by
    have heq : (fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4) =
        fun t ↦ (1 / 2 : ℝ) * (‖ψ t i‖ ^ 2) ^ 2 := by
      ext t
      ring
    rw [heq]
    convert ((hnorm2 i).pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hsq_re_base (i : V) :
      HasDerivAt (fun t ↦ ((ψ t i) ^ 2).re)
        (2 * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im)) t₀ := by
    have heq : (fun t ↦ ((ψ t i) ^ 2).re) = fun t ↦ (ψ t i).re ^ 2 - (ψ t i).im ^ 2 := by
      ext t
      simp only [sq, Complex.mul_re]
    rw [heq]
    convert ((hre i).pow 2).sub ((him i).pow 2) using 1
    ring
  have hsq_re (i : V) :
      HasDerivAt (fun t ↦ γ t * ((ψ t i) ^ 2).re)
        (γ' * ((ψ t₀ i) ^ 2).re +
          2 * γ t₀ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im)) t₀ := by
    convert hγ.mul (hsq_re_base i) using 1
    ring
  have hloc :
      HasDerivAt
        (fun t ↦ ∑ i : V, (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ t * ((ψ t i) ^ 2).re))
        (∑ i : V,
          (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) +
            2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) -
            (γ' * ((ψ t₀ i) ^ 2).re +
              2 * γ t₀ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im)))) t₀ := by
    have hs := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      ((hnorm2 i).add (hnorm4 i)).sub (hsq_re i)
    have hfeq :
        (∑ i : V, (((fun t ↦ ‖ψ t i‖ ^ 2) + fun t ↦ (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4) -
            fun t ↦ γ t * ((ψ t i) ^ 2).re)) =
          fun t ↦ ∑ i : V,
            (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ t * ((ψ t i) ^ 2).re) := by
      ext t
      simp
    rwa [hfeq] at hs
  have hcomb := hHG.add hloc
  have hpot_eq :
      ((fun t ↦ generalComplexHamiltonian W (ψ t)) +
          fun t ↦ ∑ i : V,
            (‖ψ t i‖ ^ 2 + (1 / 2 : ℝ) * ‖ψ t i‖ ^ 4 - γ t * ((ψ t i) ^ 2).re)) =
        fun t ↦ cimPotentialAt γ W t (ψ t) := rfl
  rw [hpot_eq] at hcomb
  convert hcomb using 1
  have hterm (i : V) :
      -2 * ‖ψ' i‖ ^ 2 - γ' * ((ψ t₀ i) ^ 2).re =
        2 * (wirtingerGradHG W (ψ t₀) i * star (ψ' i)).re +
          (2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) +
            2 * ‖ψ t₀ i‖ ^ 2 * ((ψ t₀ i).re * (ψ' i).re + (ψ t₀ i).im * (ψ' i).im) -
            (γ' * ((ψ t₀ i) ^ 2).re +
              2 * γ t₀ * ((ψ t₀ i).re * (ψ' i).re - (ψ t₀ i).im * (ψ' i).im))) := by
    have hw :
        wirtingerGradHG W (ψ t₀) i =
          (γ t₀ : ℂ) * star (ψ t₀ i) - ψ t₀ i - ((‖ψ t₀ i‖ ^ 2 : ℝ) : ℂ) * ψ t₀ i - ψ' i := by
      have hf := hflow i
      unfold cimVectorFieldAt cimVectorField at hf
      linear_combination hf
    rw [hw]
    have hsq' : ‖ψ' i‖ ^ 2 = (ψ' i).re ^ 2 + (ψ' i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsq']
    simp only [sub_mul, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Signum projection nonlinearity `g(x) = sgn(x)` for Hopfield networks (`Eq. (4)`,
`main.tex:83`). -/
noncomputable def hopfieldSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem hopfieldSgn_pos {x : ℝ} (hx : 0 < x) : hopfieldSgn x = 1 := by
  simp [hopfieldSgn, hx]

theorem hopfieldSgn_neg {x : ℝ} (hx : x < 0) : hopfieldSgn x = -1 := by
  simp [hopfieldSgn, hx, not_lt_of_gt hx]

theorem hopfieldSgn_zero : hopfieldSgn 0 = 0 := by
  simp [hopfieldSgn]

/-- Smooth hyperbolic-tangent Hopfield projection `g(x) = tanh(l x)` with gain slope `l`
(`Eq. (4)`, `main.tex:83`). -/
noncomputable def hopfieldTanh (l x : ℝ) : ℝ :=
  Real.tanh (l * x)

/-- Inverse of `hopfieldTanh l` on `(-1, 1)` for `l ≠ 0`: `g⁻¹(y) = artanh(y) / l`
(`Eq. (4)`, `main.tex:80–83`). -/
noncomputable def hopfieldTanhInv (l y : ℝ) : ℝ :=
  Real.artanh y / l

theorem hopfieldTanhInv_hopfieldTanh {l : ℝ} (hl : l ≠ 0) (x : ℝ) :
    hopfieldTanhInv l (hopfieldTanh l x) = x := by
  rw [hopfieldTanhInv, hopfieldTanh, Real.artanh_tanh]
  field_simp [hl]

theorem hopfieldTanh_hopfieldTanhInv {l : ℝ} (hl : l ≠ 0) {y : ℝ} (hy : y ∈ Set.Ioo (-1) 1) :
    hopfieldTanh l (hopfieldTanhInv l y) = y := by
  rw [hopfieldTanh, hopfieldTanhInv]
  have hmul : l * (Real.artanh y / l) = Real.artanh y := by field_simp [hl]
  rw [hmul, Real.tanh_artanh hy]

theorem hasDerivAt_hopfieldTanh (l x : ℝ) :
    HasDerivAt (hopfieldTanh l) (l / Real.cosh (l * x) ^ 2) x := by
  have htanh : HasDerivAt Real.tanh (1 / Real.cosh (l * x) ^ 2) (l * x) := by
    have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := by
      ext y
      exact Real.tanh_eq_sinh_div_cosh y
    rw [hfun]
    have hdiv := (Real.hasDerivAt_sinh (l * x)).div (Real.hasDerivAt_cosh (l * x))
      (Real.cosh_pos (l * x)).ne'
    convert hdiv using 1
    have hid : Real.cosh (l * x) ^ 2 - Real.sinh (l * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hsq :
        Real.cosh (l * x) * Real.cosh (l * x) - Real.sinh (l * x) * Real.sinh (l * x) = 1 := by
      simpa only [sq] using hid
    rw [hsq]
  have hlin : HasDerivAt (fun y : ℝ ↦ l * y) l x := by
    simpa using (hasDerivAt_id x).const_mul l
  have hcomp : HasDerivAt (hopfieldTanh l) ((1 / Real.cosh (l * x) ^ 2) * l) x :=
    htanh.comp x hlin
  refine hcomp.congr_deriv ?_
  ring

/-- Hopfield Hamiltonian (`Eq. (4)`, `main.tex:80`) on real field parts `g_i = g(Re ψ_i)`:
`H_H(ψ) = -∑_{i, j ≠ i} W_{ij} g(Re ψ_j) - γ ∑_i ∫_0^{g(Re ψ_i)} g⁻¹(x) dx`. -/
noncomputable def hopfieldHamiltonian [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (γ : ℝ) (g gInv : ℝ → ℝ) (ψ : V → ℂ) : ℝ :=
  -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * g (ψ j).re -
    γ * ∑ i : V, ∫ x in (0 : ℝ)..(g (ψ i).re), gInv x

/-- Time-dependent Hopfield Hamiltonian (`Eq. (4)`, `main.tex:80–83`) with schedules `γ(t)` and
`l(t)` (for e.g. `g(l, x) = tanh(l x)`). -/
noncomputable def hopfieldHamiltonianAt [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (γ l : ℝ → ℝ) (g gInv : ℝ → ℝ → ℝ) (t : ℝ) (ψ : V → ℂ) : ℝ :=
  hopfieldHamiltonian W (γ t) (g (l t)) (gInv (l t)) ψ

/-- Partial derivative `∂H_H / ∂(Re ψ_k) = -((∑_{i ≠ k} W_{ik}) + γ Re ψ_k) g'(Re ψ_k)` of
`hopfieldHamiltonian` (`Eq. (4)`, `main.tex:80`). -/
noncomputable def hopfieldPartialDeriv [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (γ : ℝ) (g' : ℝ → ℝ) (ψ : V → ℂ) (k : V) : ℝ :=
  -((∑ i ∈ Finset.univ.erase k, W i k) + γ * (ψ k).re) * g' (ψ k).re

/-- Continuous Hopfield gradient-descent vector field
`d(Re ψ_k)/dt = -∂H_H / ∂(Re ψ_k)` (`Eq. (4)`, `main.tex:80`). -/
noncomputable def hopfieldVectorField [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (γ : ℝ) (g' : ℝ → ℝ) (ψ : V → ℂ) (k : V) : ℝ :=
  -hopfieldPartialDeriv W γ g' ψ k

/-- Time-dependent continuous Hopfield vector field (`Eq. (4)`, `main.tex:80–83`) with schedules
`γ(t)` and `l(t)`. -/
noncomputable def hopfieldVectorFieldAt [Fintype V] [DecidableEq V] (W : V → V → ℝ)
    (γ l : ℝ → ℝ) (g' : ℝ → ℝ → ℝ) (t : ℝ) (ψ : V → ℂ) (k : V) : ℝ :=
  hopfieldVectorField W (γ t) (g' (l t)) ψ k

/-- Chain rule for `hopfieldHamiltonian` (`Eq. (4)`, `main.tex:80`) along any differentiable
trajectory `t ↦ ψ t` with `d(Re ψ_k)/dt = u'_k`. -/
theorem hasDerivAt_hopfieldHamiltonian [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} {g gInv g' : ℝ → ℝ}
    {ψ : ℝ → V → ℂ} {u' : V → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_ord : s.OrdConnected) (hs0 : (0 : ℝ) ∈ s)
    (hsg : ∀ k, g (ψ t₀ k).re ∈ s) (hcont : ContinuousOn gInv s)
    (hu : ∀ k, HasDerivAt (fun t ↦ (ψ t k).re) (u' k) t₀)
    (hg : ∀ k, HasDerivAt g (g' (ψ t₀ k).re) (ψ t₀ k).re)
    (hinv : ∀ k, gInv (g (ψ t₀ k).re) = (ψ t₀ k).re) :
    HasDerivAt (fun t ↦ hopfieldHamiltonian W γ g gInv (ψ t))
      (∑ k : V, hopfieldPartialDeriv W γ g' (ψ t₀) k * u' k) t₀ := by
  have hg_comp (k : V) :
      HasDerivAt (fun t ↦ g (ψ t k).re) (g' (ψ t₀ k).re * u' k) t₀ :=
    (hg k).comp t₀ (hu k)
  have hint_deriv (k : V) :
      HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(g (ψ t k).re), gInv x)
        ((ψ t₀ k).re * (g' (ψ t₀ k).re * u' k)) t₀ := by
    have hint : IntervalIntegrable gInv MeasureTheory.volume 0 (g (ψ t₀ k).re) :=
      (hcont.mono (hs_ord.uIcc_subset hs0 (hsg k))).intervalIntegrable
    have hnhds : s ∈ nhds (g (ψ t₀ k).re) := hs_open.mem_nhds (hsg k)
    have hcont_at : ContinuousAt gInv (g (ψ t₀ k).re) := hcont.continuousAt hnhds
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter hs_open (g (ψ t₀ k).re) (hsg k)) hcont_at
    have hcomp := hftc.comp t₀ (hg_comp k)
    simpa only [Function.comp_def, hinv k] using hcomp
  have hcouple :
      HasDerivAt (fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re)
        (-∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * (g' (ψ t₀ j).re * u' j)) t₀ := by
    have hinner (i : V) :
        HasDerivAt (fun t ↦ ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re)
          (∑ j ∈ Finset.univ.erase i, W i j * (g' (ψ t₀ j).re * u' j)) t₀ := by
      have hs := HasDerivAt.sum fun j (_ : j ∈ Finset.univ.erase i) ↦ (hg_comp j).const_mul (W i j)
      have hfeq : (∑ j ∈ Finset.univ.erase i, fun t ↦ W i j * g (ψ t j).re) =
          fun t ↦ ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re := by
        ext t; simp
      rwa [hfeq] at hs
    have hs := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hinner i).neg
    have hfeq : (-(∑ i : V, fun t ↦ ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re)) =
        fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re := by
      ext t; simp
    rwa [hfeq] at hs
  have hpot :
      HasDerivAt (fun t ↦ γ * ∑ k : V, ∫ x in (0 : ℝ)..(g (ψ t k).re), gInv x)
        (γ * ∑ k : V, (ψ t₀ k).re * (g' (ψ t₀ k).re * u' k)) t₀ := by
    have hs := (HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hint_deriv k).const_mul γ
    have hfeq : (fun t ↦ γ * ∑ k : V, ∫ x in (0 : ℝ)..(g (ψ t k).re), gInv x) =
        fun t ↦ γ * (∑ k : V, fun s ↦ ∫ x in (0 : ℝ)..(g (ψ s k).re), gInv x) t := by
      ext t; simp
    rw [hfeq]
    exact hs
  have hsub := hcouple.sub hpot
  have hfun :
      ((fun t ↦ -∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * g (ψ t j).re) -
          fun t ↦ γ * ∑ k : V, ∫ x in (0 : ℝ)..(g (ψ t k).re), gInv x) =
        fun t ↦ hopfieldHamiltonian W γ g gInv (ψ t) := rfl
  rw [hfun] at hsub
  convert hsub using 1
  let F : V → V → ℝ := fun i j ↦ if i = j then 0 else W i j * (g' (ψ t₀ j).re * u' j)
  have hswap :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * (g' (ψ t₀ j).re * u' j)) =
        ∑ k : V, (∑ i ∈ Finset.univ.erase k, W i k) * (g' (ψ t₀ k).re * u' k) := by
    have h1 :
        (∑ i : V, ∑ j ∈ Finset.univ.erase i, W i j * (g' (ψ t₀ j).re * u' j)) =
          ∑ i : V, ∑ j : V, F i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_add Finset.univ (F i) (Finset.mem_univ i)]
      simp only [F, ite_true, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [hij, ite_false]
    have h2 :
        (∑ k : V, (∑ i ∈ Finset.univ.erase k, W i k) * (g' (ψ t₀ k).re * u' k)) =
          ∑ k : V, ∑ i : V, F i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_erase_add Finset.univ (fun i ↦ F i k) (Finset.mem_univ k)]
      simp only [F, ite_true, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      simp only [hik, ite_false]
    rw [h1, h2, Finset.sum_comm]
  rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold hopfieldPartialDeriv
  ring

/-- **Hopfield Energy Dissipation Along Eq. (4) Flow (`main.tex:79–83`)**:
along any differentiable trajectory solving `d(Re ψ_k)/dt = hopfieldVectorField W γ g' ψ k`,
the Hopfield Hamiltonian `hopfieldHamiltonian W γ g gInv (ψ t)` satisfies
`d/dt H_H(ψ(t)) = -∑_k (u'_k)² ≤ 0`. -/
theorem hasDerivAt_hopfieldHamiltonian_along_flow [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} {g gInv g' : ℝ → ℝ}
    {ψ : ℝ → V → ℂ} {u' : V → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_ord : s.OrdConnected) (hs0 : (0 : ℝ) ∈ s)
    (hsg : ∀ k, g (ψ t₀ k).re ∈ s) (hcont : ContinuousOn gInv s)
    (hu : ∀ k, HasDerivAt (fun t ↦ (ψ t k).re) (u' k) t₀)
    (hg : ∀ k, HasDerivAt g (g' (ψ t₀ k).re) (ψ t₀ k).re)
    (hinv : ∀ k, gInv (g (ψ t₀ k).re) = (ψ t₀ k).re)
    (hflow : ∀ k, u' k = hopfieldVectorField W γ g' (ψ t₀) k) :
    HasDerivAt (fun t ↦ hopfieldHamiltonian W γ g gInv (ψ t)) (-∑ k : V, (u' k) ^ 2) t₀ ∧
      -∑ k : V, (u' k) ^ 2 ≤ 0 := by
  have hchain := hasDerivAt_hopfieldHamiltonian (W := W) (γ := γ)
    hs_open hs_ord hs0 hsg hcont hu hg hinv
  refine ⟨?_, ?_⟩
  · convert hchain using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf := hflow k
    unfold hopfieldVectorField at hf
    rw [hf]
    ring
  · have hnonneg : 0 ≤ ∑ k : V, (u' k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- **Concrete `tanh(l x)` Hopfield Dissipation (`Eq. (4)`, `main.tex:79–83`)**:
for `g(x) = tanh(l x)` (`l > 0`) and `g⁻¹(y) = artanh(y) / l`, any trajectory solving
`d(Re ψ_k)/dt = hopfieldVectorField W γ (fun x ↦ l / cosh(l x)²) (ψ t₀) k` satisfies
`d/dt H_H(ψ(t)) = -∑_k (u'_k)² ≤ 0`. -/
theorem hasDerivAt_hopfieldHamiltonian_tanh_along_flow [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ l : ℝ} (hl : 0 < l)
    {ψ : ℝ → V → ℂ} {u' : V → ℝ} {t₀ : ℝ}
    (hu : ∀ k, HasDerivAt (fun t ↦ (ψ t k).re) (u' k) t₀)
    (hflow : ∀ k, u' k =
      hopfieldVectorField W γ (fun x ↦ l / Real.cosh (l * x) ^ 2) (ψ t₀) k) :
    HasDerivAt
        (fun t ↦ hopfieldHamiltonian W γ (hopfieldTanh l) (hopfieldTanhInv l) (ψ t))
        (-∑ k : V, (u' k) ^ 2) t₀ ∧
      -∑ k : V, (u' k) ^ 2 ≤ 0 := by
  have hcont_artanh : ContinuousOn (hopfieldTanhInv l) (Set.Ioo (-1) 1) := by
    have hlog :
        ContinuousOn (fun y : ℝ ↦ (1 / 2 * Real.log ((1 + y) / (1 - y))) / l) (Set.Ioo (-1) 1) := by
      refine (ContinuousOn.mul continuousOn_const ?_).div_const l
      refine ContinuousOn.log ?_ fun y hy ↦ ?_
      · refine ContinuousOn.div (continuousOn_const.add continuousOn_id)
          (continuousOn_const.sub continuousOn_id) fun y hy ↦ ?_
        linarith [hy.1, hy.2]
      · exact (div_pos (by linarith [hy.1]) (by linarith [hy.2])).ne'
    refine hlog.congr fun y hy ↦ ?_
    rw [hopfieldTanhInv, Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hy_mem (k : V) : hopfieldTanh l (ψ t₀ k).re ∈ Set.Ioo (-1) 1 :=
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  exact hasDerivAt_hopfieldHamiltonian_along_flow isOpen_Ioo Set.ordConnected_Ioo
    ⟨by norm_num, by norm_num⟩ hy_mem hcont_artanh hu
    (fun k ↦ hasDerivAt_hopfieldTanh l (ψ t₀ k).re)
    (fun k ↦ hopfieldTanhInv_hopfieldTanh hl.ne' (ψ t₀ k).re)
    hflow

/-- General gradient-descent chain-rule rate (`Eq. (4)`, `main.tex:80`):
along any differentiable trajectory `u : ℝ → V → ℝ` solving `du_i / dt = -grad_i`, the potential
`E(u(t))` satisfies `d/dt E(u(t)) = -∑_i (u'_i)² ≤ 0`. -/
theorem hasDerivAt_hopfield_gradient_descent [Fintype V]
    {E : (V → ℝ) → ℝ} {grad : (V → ℝ) → V → ℝ} {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ}
    (hchain : HasDerivAt (fun t ↦ E (u t)) (∑ i : V, grad (u t₀) i * u' i) t₀)
    (hflow : ∀ i, u' i = -grad (u t₀) i) :
    HasDerivAt (fun t ↦ E (u t)) (-∑ i : V, (u' i) ^ 2) t₀ ∧ -∑ i : V, (u' i) ^ 2 ≤ 0 := by
  refine ⟨?_, ?_⟩
  · convert hchain using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hflow i]
    ring
  · have hnonneg : 0 ≤ ∑ i : V, (u' i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-! ### 4. CFH Basis Kernels (`main.tex:87–93`), Ising Universality & `NP`-Completeness -/

/-- Univariate CFH phase kernel `φ_k(θ) = ‖∑_{m < k} exp(i m θ)‖²` (`main.tex:87–88`). -/
public noncomputable abbrev cfhPhaseKernel (k : ℕ) (θ : ℝ) : ℝ :=
  SimpleGraph.fejerTrigKernel k θ

/-- Bivariate CFH basis kernel `Φ_k(ψ_v, ψ_u) = ‖∑_{m < k} (ψ_v ψ_u^*)^m‖²`
(`Eq. (5)`, , `main.tex:90–93`). -/
public noncomputable abbrev cfhPairKernel (k : ℕ) (z w : ℂ) : ℝ :=
  SimpleGraph.complexFejerKernel k z w

/-- Nonnegativity of `cfhPairKernel`. -/
theorem cfhPairKernel_nonneg (k : ℕ) (z w : ℂ) : 0 ≤ cfhPairKernel k z w :=
  SimpleGraph.complexFejerKernel_nonneg k z w

/-- Geometric-polynomial norm-squared formula for `cfhPairKernel`. -/
theorem cfhPairKernel_eq_norm_geom_sum_sq (k : ℕ) (z w : ℂ) :
    cfhPairKernel k z w = ‖∑ m ∈ Finset.range k, (z * star w) ^ m‖ ^ 2 :=
  SimpleGraph.complexFejerKernel_eq_norm_geom_sum_sq k z w

/-- Hermitian symmetry `Φ_k(z, w) = Φ_k(w, z)` of `cfhPairKernel`. -/
theorem cfhPairKernel_symm (k : ℕ) (z w : ℂ) : cfhPairKernel k z w = cfhPairKernel k w z :=
  SimpleGraph.complexFejerKernel_symm k z w

/-- Global `U(1)` gauge invariance `Φ_k(α z, α w) = Φ_k(z, w)` for `‖α‖ = 1`. -/
theorem cfhPairKernel_mul_left_of_norm_eq_one (k : ℕ) {α : ℂ} (hα : ‖α‖ = 1) (z w : ℂ) :
    cfhPairKernel k (α * z) (α * w) = cfhPairKernel k z w :=
  SimpleGraph.complexFejerKernel_mul_left_of_norm_eq_one k hα z w

/-- Zero locus `Φ_k(z, w) = 0 ↔ z^k = w^k ∧ z ≠ w` when `‖w‖ = 1` and `k ≥ 1`. -/
theorem cfhPairKernel_eq_zero_iff_of_norm_eq_one {k : ℕ} (hk : 1 ≤ k) {z w : ℂ} (hw : ‖w‖ = 1) :
    cfhPairKernel k z w = 0 ↔ z ^ k = w ^ k ∧ z ≠ w :=
  SimpleGraph.complexFejerKernel_eq_zero_iff_of_norm_eq_one hk hw

/-- Exact trigonometric identity `φ_k(θ) = sin²(k θ / 2) / sin²(θ / 2)` for `sin(θ / 2) ≠ 0` and
`φ_k(0) = k²` (`main.tex:87–88`). -/
theorem cfhPhaseKernel_identities (k : ℕ) :
    cfhPhaseKernel k 0 = (k : ℝ) ^ 2 ∧
      ∀ θ : ℝ, Real.sin (θ / 2) ≠ 0 →
        cfhPhaseKernel k θ = Real.sin ((k : ℝ) * θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2 :=
  ⟨SimpleGraph.fejerTrigKernel_zero_angle k,
    fun _ hsin ↦ SimpleGraph.fejerTrigKernel_eq_sin_sq_div k hsin⟩

/-- Exact root characterization at discrete phase angles `2π j / k` (`main.tex:88`): `φ_k` vanishes
if and only if `k ∤ j`, whereas for `j = k ≠ 0` (`θ = 2π`) it takes value `k² > 0` (`k ≥ 1`). -/
theorem cfhPhaseKernel_discrete_roots {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    (cfhPhaseKernel k (2 * Real.pi * j / k) = 0 ↔ ¬ (k : ℤ) ∣ j) ∧
      cfhPhaseKernel k (2 * Real.pi * (k : ℤ) / k) = (k : ℝ) ^ 2 := by
  refine ⟨SimpleGraph.fejerTrigKernel_two_pi_div_eq_zero_iff hk j, ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 2 * Real.pi * ((k : ℤ) : ℝ) / (k : ℝ) = 2 * Real.pi * (1 : ℤ) := by
    push_cast
    field_simp [hk0]
  rw [hdiv]
  exact SimpleGraph.fejerTrigKernel_two_pi_int_mul k 1

/-- Exact rational quotient identity `Φ_k(ψ_v, ψ_u) = ‖(1 - (ψ_v ψ_u^*)^k) / (1 - ψ_v ψ_u^*)‖²`
away from `ψ_v ψ_u^* = 1` (`Eq. (5)`, `main.tex:90`). -/
theorem cfhPairKernel_eq_quotient (k : ℕ) {z w : ℂ} (h : z * star w ≠ 1) :
    cfhPairKernel k z w = ‖(1 - (z * star w) ^ k) / (1 - z * star w)‖ ^ 2 :=
  SimpleGraph.complexFejerKernel_eq_norm_div_sq k h

/-- **CFH Universality over Classical Ising Hamiltonians (`main.tex:164`)**: every classical Ising
Hamiltonian `H_I(s)` is expressed identically in the CFH basis `{Φ_k, ψ ↦ ψ exp(i θ)}` via `Φ_2`
and `π`-phase shifts `exp(i π)`. -/
theorem isingHamiltonian_eq_cfhPairKernel_two [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (s : V → ℤˣ) :
    isingHamiltonian W s =
      (1 / 4 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i,
        W i j *
          (cfhPairKernel 2 ((s i : ℤ) : ℂ)
              (((s j : ℤ) : ℂ) * Complex.exp (Complex.I * Real.pi)) -
            cfhPairKernel 2 ((s i : ℤ) : ℂ) ((s j : ℤ) : ℂ)) := by
  unfold isingHamiltonian cfhPairKernel
  simp_rw [SimpleGraph.complexFejerKernel_eq_norm_geom_sum_sq]
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hexp]
  have hterm (i j : V) :
      W i j *
          (‖∑ m ∈ Finset.range 2, (((s i : ℤ) : ℂ) * star (((s j : ℤ) : ℂ) * (-1))) ^ m‖ ^ 2 -
            ‖∑ m ∈ Finset.range 2, (((s i : ℤ) : ℂ) * star ((s j : ℤ) : ℂ)) ^ m‖ ^ 2) =
        -4 * (W i j * ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)) := by
    rcases Int.units_eq_one_or (s i) with hi | hi <;>
      rcases Int.units_eq_one_or (s j) with hj | hj <;>
      simp [hi, hj, Finset.sum_range_succ] <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-! ### 5. Upstream `Cslib.Complexity` `NP`-Completeness Recalls & CFH Decision Hardness -/

/-- Recall of `NP`-completeness of `k`-coloring (`k ≥ 3`) from `CslibFrontier`
(`main.tex:44, 87`). -/
public theorem kColoring_npComplete {k : ℕ} (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete Cslib.Complexity.encGraph (Cslib.Complexity.KColoring k) :=
  Cslib.Complexity.KColoring_npComplete hk

/-- Recall of `NP`-completeness of the Travelling Salesman Problem from `CslibFrontier`
(`main.tex:44, 117`). -/
public theorem tsp_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encTSP Cslib.Complexity.TSP :=
  Cslib.Complexity.TSP_npComplete

/-- Recall of `NP`-completeness of weighted `MaxCut` from `CslibFrontier` (`main.tex:44`). -/
public theorem maxCut_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encMaxCut Cslib.Complexity.MaxCut :=
  Cslib.Complexity.MaxCut_npComplete

/-- Decision set of encoded graphs admitting a unit-amplitude complex oscillator field with zero
order-`k` CFH coloring energy (`Eq. (5)`, `main.tex:90, 164`). -/
def cfhZeroEnergyColoringSet (k : ℕ) : Set Cslib.Complexity.Graph :=
  {G | ∃ ψ : {v : ℕ // v ∈ (G.vertices.toFinset : Set ℕ)} → ℂ,
    (∀ v, ‖ψ v‖ = 1) ∧
      @SimpleGraph.phaseColoringEnergy {v : ℕ // v ∈ (G.vertices.toFinset : Set ℕ)} _
        (G.toSimpleGraph.induce (G.vertices.toFinset : Set ℕ))
        (Classical.decRel _) k ψ = 0}

/-- **`NP`-Completeness of CFH Zero-Energy Ground-State Existence (`k ≥ 3`, `main.tex:90, 164`)**:
deciding whether a graph admits a unit-amplitude complex field `ψ` with zero CFH energy is
identical to `Cslib.Complexity.KColoring k` and is therefore `NP`-complete for all `k ≥ 3`. -/
theorem cfhZeroEnergyColoringSet_npComplete {k : ℕ} (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete Cslib.Complexity.encGraph (cfhZeroEnergyColoringSet k) := by
  have heq : cfhZeroEnergyColoringSet k = Cslib.Complexity.KColoring k := by
    ext G
    have hset : (G.vertices.toFinset : Set ℕ) = {v | v ∈ G.vertices} := by
      ext v
      simp
    simp only [cfhZeroEnergyColoringSet, Cslib.Complexity.KColoring, Set.mem_ofPred_eq]
    rw [← hset]
    exact @SimpleGraph.exists_unit_phaseColoringEnergy_eq_zero_iff_colorable
      {v : ℕ // v ∈ (G.vertices.toFinset : Set ℕ)} _
      (G.toSimpleGraph.induce (G.vertices.toFinset : Set ℕ))
      (Classical.decRel _) k (by omega : 1 ≤ k)
  rw [heq]
  exact Cslib.Complexity.KColoring_npComplete hk

end Papers.arxiv_2201_10595
