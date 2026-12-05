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

public import Papers.arxiv_2206_01481.MoebiusInterpolation
public import Papers.arxiv_2206_01481.TravellingChimera

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Stability Eigenvalue Problem, Splay States, and Intended-Domain Witnesses

This module formalizes Section 5.3 of Oleh Omel'chenko (*Periodic orbits in the Ott-Antonsen
manifold*, `arXiv:2206.01481v1`), including the coupled linearized stability eigenvalue problem
around travelling waves, its conjugation symmetry and continuous-symmetry zero-modes, the exact
splay-state wave ansatz and dispersion relation under trigonometric coupling, and concrete
non-degenerate intended-domain witnesses for the paper's main propositions and theorems.

## Main declarations

* `linearizedDampingCoeff`, `IsLinearizedEigenpair`, `isLinearizedEigenpair_conj_swap`,
  `isLinearizedEigenpair_phase_zeroMode`: linearized stability eigenvalue system around a
  travelling wave, $\mathbb{Z}_2$ conjugation symmetry of eigenvalues, and the rotational
  Goldstone zero-mode $\lambda = 0$.
* `splayStateProfile`, `travellingWaveAnsatz_splayStateProfile`,
  `spatialConvolution_trigCouplingKernel_splayStateProfile`,
  `splayState_isTravellingWaveProfileEq_iff`, `splayState_selfConsistentTravellingWave`:
  splay-state travelling wave ansatz, exact dispersion relation for $\gamma$ and $\Omega + s$,
  and exact non-trivial travelling-wave solutions of the self-consistency equation.
* `witness_oscillator_poincare`, `witness_thetaNeuron_poincare`,
  `witness_moebius_interpolation`, `witness_travelling_chimera_splay`: concrete non-degenerate
  intended-domain instantiations of Propositions 3.1, 3.3, and 3.6, Section 4 three-point
  Möbius interpolation, and Section 5 travelling-wave self-consistency.

## Source correspondence

* Section 5.3, Eqs. (28)–(29) and damping coefficient $\eta(x)$ (lines 766–774):
  `linearizedDampingCoeff`, `IsLinearizedEigenpair`, `isLinearizedEigenpair_conj_swap`,
  `isLinearizedEigenpair_phase_zeroMode`.
* Section 5.3, Eq. (30) (`Eq:Splay`, lines 816–823): `splayStateProfile`,
  `travellingWaveAnsatz_splayStateProfile`, `splayState_isTravellingWaveProfileEq_iff`,
  `splayState_selfConsistentTravellingWave`.
* Sections 3–5 non-degenerate intended-domain sanity checks: `witness_oscillator_poincare`,
  `witness_thetaNeuron_poincare`, `witness_moebius_interpolation`,
  `witness_travelling_chimera_splay`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

noncomputable section

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

private lemma travellingWaveProfileRHS_eq (G : ℝ → ℝ) (γ α : ℝ) (a : ℝ → ℂ) (x : ℝ) :
    travellingWaveProfileRHS G γ α a x =
      -(γ : ℂ) * a x +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G a x -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (a x) ^ 2 *
          spatialConvolution G (fun y => starRingEnd ℂ (a y)) x :=
  rfl

private lemma periodicL2Inner_eq (φ ψ : ℝ → ℂ) :
    periodicL2Inner φ ψ =
      (1 / (2 * (Real.pi : ℂ))) * ∫ x in (-Real.pi)..Real.pi, φ x * starRingEnd ℂ (ψ x) :=
  rfl

private lemma trigCouplingKernel_eq (A B x : ℝ) :
    trigCouplingKernel A B x = (1 / (2 * Real.pi)) * (1 + A * Real.cos x + B * Real.sin x) :=
  rfl

private lemma trigModeOne_eq (x : ℝ) : trigModeOne x = 1 := rfl

private lemma trigModeTwo_eq (x : ℝ) : trigModeTwo x = Complex.exp (Complex.I * (x : ℂ)) := rfl

private lemma trigModeThree_eq (x : ℝ) : trigModeThree x = Complex.exp (-Complex.I * (x : ℂ)) := rfl

private lemma threeModeAnsatz_eq (w₀ w₁ w₂ : ℂ) (x : ℝ) :
    threeModeAnsatz w₀ w₁ w₂ x =
      w₀ + w₁ * Complex.exp (Complex.I * (x : ℂ)) + w₂ * Complex.exp (-Complex.I * (x : ℂ)) :=
  rfl

private lemma thetaNeuronOARHS_eq (γ η₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    thetaNeuronOARHS γ η₀ J t z =
      (((-γ : ℂ) + Complex.I * (η₀ : ℂ) + Complex.I * (J t : ℂ)) * (1 + z) ^ 2 -
        Complex.I * (1 - z) ^ 2) / 2 :=
  rfl

/-! ### Linearized Stability Eigenvalue Problem (Section 5.3) -/

/-- Complex damping coefficient `η(x) = γ + i Ω + e^{iα} a(x) (𝒢 ā)(x)` appearing in the
linearized stability eigenvalue problem around a travelling wave profile `a`. -/
def linearizedDampingCoeff (G : ℝ → ℝ) (γ α Ω : ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  (γ : ℂ) + Complex.I * (Ω : ℂ) +
    Complex.exp (Complex.I * (α : ℂ)) * a x *
      spatialConvolution G (fun y => starRingEnd ℂ (a y)) x

/-- Unfolding lemma for `linearizedDampingCoeff`. -/
lemma linearizedDampingCoeff_def (G : ℝ → ℝ) (γ α Ω : ℝ) (a : ℝ → ℂ) (x : ℝ) :
    linearizedDampingCoeff G γ α Ω a x =
      (γ : ℂ) + Complex.I * (Ω : ℂ) +
        Complex.exp (Complex.I * (α : ℂ)) * a x *
          spatialConvolution G (fun y => starRingEnd ℂ (a y)) x :=
  rfl

/-- Predicate stating that `(v_plus, v_minus)` is a `2π`-periodic eigenfunction with complex
eigenvalue `lam` of the nonlocal Ott–Antonsen equation linearized around the travelling wave
`(a, s, Ω)`. -/
def IsLinearizedEigenpair (G : ℝ → ℝ) (γ α s Ω : ℝ) (a : ℝ → ℂ) (lam : ℂ)
    (v_plus v_minus : ℝ → ℂ) : Prop :=
  Function.Periodic v_plus (2 * Real.pi) ∧
  Function.Periodic v_minus (2 * Real.pi) ∧
  ∀ x : ℝ,
    (∃ vp' : ℂ, HasDerivAt v_plus vp' x ∧
      lam * v_plus x = (s : ℂ) * vp' - linearizedDampingCoeff G γ α Ω a x * v_plus x +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G v_plus x -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (a x) ^ 2 *
          spatialConvolution G v_minus x) ∧
    (∃ vm' : ℂ, HasDerivAt v_minus vm' x ∧
      lam * v_minus x = (s : ℂ) * vm' -
        starRingEnd ℂ (linearizedDampingCoeff G γ α Ω a x) * v_minus x +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * spatialConvolution G v_minus x -
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (starRingEnd ℂ (a x)) ^ 2 *
          spatialConvolution G v_plus x)

/-- Conjugation symmetry of the linearized stability eigenvalue problem: if `(v_+, v_-)` has
eigenvalue `λ`, then `(v̄_-, v̄_+)` has conjugate eigenvalue `λ̄`. -/
theorem isLinearizedEigenpair_conj_swap {G : ℝ → ℝ} {γ α s Ω : ℝ} {a : ℝ → ℂ} {lam : ℂ}
    {v_plus v_minus : ℝ → ℂ}
    (heig : IsLinearizedEigenpair G γ α s Ω a lam v_plus v_minus) :
    IsLinearizedEigenpair G γ α s Ω a (starRingEnd ℂ lam)
      (fun x => starRingEnd ℂ (v_minus x)) (fun x => starRingEnd ℂ (v_plus x)) := by
  rcases heig with ⟨hp_per, hm_per, heq⟩
  refine ⟨fun x => by dsimp only; rw [hm_per x], fun x => by dsimp only; rw [hp_per x], fun x => ?_⟩
  obtain ⟨⟨vp', hvp_d, hvp_eq⟩, ⟨vm', hvm_d, hvm_eq⟩⟩ := heq x
  refine ⟨⟨starRingEnd ℂ vm', hvm_d.star, ?_⟩, ⟨starRingEnd ℂ vp', hvp_d.star, ?_⟩⟩
  · have hconj := congrArg (starRingEnd ℂ) hvm_eq
    simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, map_pow, map_neg,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply, starRingEnd_spatialConvolution,
      ← Complex.exp_conj, neg_neg] at hconj
    exact hconj
  · have hconj := congrArg (starRingEnd ℂ) hvp_eq
    simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, map_pow, map_neg,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_spatialConvolution,
      ← Complex.exp_conj, neg_neg] at hconj
    exact hconj

/-- Rotational Goldstone zero-mode: for every `2π`-periodic solution `a` of the travelling-wave
profile equation, `(i a, -i ā)` is an eigenfunction of the linearized operator with `λ = 0`. -/
theorem isLinearizedEigenpair_phase_zeroMode {G : ℝ → ℝ} {γ α s Ω : ℝ} {a : ℝ → ℂ}
    (ha_per : Function.Periodic a (2 * Real.pi))
    (hprof : IsTravellingWaveProfileEq G γ α s Ω a) :
    IsLinearizedEigenpair G γ α s Ω a 0
      (fun x => Complex.I * a x) (fun x => -Complex.I * starRingEnd ℂ (a x)) := by
  have h1 : IsLinearizedEigenpair G γ α s Ω a 0
      (fun x => Complex.I * a x) (fun x => -Complex.I * starRingEnd ℂ (a x)) := by
    refine ⟨fun x => by dsimp only; rw [ha_per x],
      fun x => by dsimp only; rw [ha_per x], fun x => ?_⟩
    obtain ⟨a', ha', heq⟩ := hprof x
    have hconv1 : spatialConvolution G (fun y => Complex.I * a y) x =
        Complex.I * spatialConvolution G a x := by
      have hfn : (fun y => Complex.I * a y) = fun y => a y * Complex.I :=
        funext fun y => mul_comm _ _
      rw [hfn, spatialConvolution_mul_const, mul_comm]
    have hconv2 : spatialConvolution G (fun y => -Complex.I * starRingEnd ℂ (a y)) x =
        -Complex.I * spatialConvolution G (fun y => starRingEnd ℂ (a y)) x := by
      have hfn : (fun y => -Complex.I * starRingEnd ℂ (a y)) =
          fun y => starRingEnd ℂ (a y) * (-Complex.I) := funext fun y => mul_comm _ _
      rw [hfn, spatialConvolution_mul_const, mul_comm]
    have heq_vp : (0 : ℂ) * (Complex.I * a x) =
        (s : ℂ) * (Complex.I * a') -
          linearizedDampingCoeff G γ α Ω a x * (Complex.I * a x) +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
            spatialConvolution G (fun y => Complex.I * a y) x -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (a x) ^ 2 *
            spatialConvolution G (fun y => -Complex.I * starRingEnd ℂ (a y)) x := by
      rw [hconv1, hconv2, linearizedDampingCoeff_def]
      rw [travellingWaveProfileRHS_eq] at heq
      have hdiff0 : Complex.I * (Ω : ℂ) * a x - (s : ℂ) * a' -
          (-(γ : ℂ) * a x +
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G a x -
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * a x ^ 2 *
              spatialConvolution G (fun y => starRingEnd ℂ (a y)) x) = 0 :=
        sub_eq_zero.mpr heq
      calc (0 : ℂ) * (Complex.I * a x) = -Complex.I * 0 := by ring
        _ = -Complex.I * (Complex.I * (Ω : ℂ) * a x - (s : ℂ) * a' -
              (-(γ : ℂ) * a x +
                (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G a x -
                (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * a x ^ 2 *
                  spatialConvolution G (fun y => starRingEnd ℂ (a y)) x)) := by rw [hdiff0]
        _ = (s : ℂ) * (Complex.I * a') -
              ((γ : ℂ) + Complex.I * (Ω : ℂ) + Complex.exp (Complex.I * (α : ℂ)) * a x *
                spatialConvolution G (fun y => starRingEnd ℂ (a y)) x) * (Complex.I * a x) +
              (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
                (Complex.I * spatialConvolution G a x) -
              (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * a x ^ 2 *
                (-Complex.I * spatialConvolution G (fun y => starRingEnd ℂ (a y)) x) := by
              ring_nf
    have hvm_d : HasDerivAt (fun y => -Complex.I * starRingEnd ℂ (a y))
        (-Complex.I * starRingEnd ℂ a') x :=
      ha'.star.const_mul (-Complex.I)
    have hconj_eq := congrArg (starRingEnd ℂ) heq
    rw [travellingWaveProfileRHS_eq] at hconj_eq
    simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat,
      map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal, starRingEnd_spatialConvolution,
      ← Complex.exp_conj, neg_neg] at hconj_eq
    have hss : (fun y : ℝ => starRingEnd ℂ (starRingEnd ℂ (a y))) = a :=
      funext fun y => star_star (a y)
    rw [hss] at hconj_eq
    have harg1 : starRingEnd ℂ (Complex.I * (α : ℂ)) = -Complex.I * (α : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have heq_vm : (0 : ℂ) * (-Complex.I * starRingEnd ℂ (a x)) =
        (s : ℂ) * (-Complex.I * starRingEnd ℂ a') -
          starRingEnd ℂ (linearizedDampingCoeff G γ α Ω a x) *
            (-Complex.I * starRingEnd ℂ (a x)) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
            spatialConvolution G (fun y => -Complex.I * starRingEnd ℂ (a y)) x -
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * (starRingEnd ℂ (a x)) ^ 2 *
            spatialConvolution G (fun y => Complex.I * a y) x := by
      rw [hconv1, hconv2, linearizedDampingCoeff_def]
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        starRingEnd_spatialConvolution, ← Complex.exp_conj, harg1]
      rw [hss]
      have hdiff0 : -Complex.I * (Ω : ℂ) * starRingEnd ℂ (a x) - (s : ℂ) * starRingEnd ℂ a' -
          (-(γ : ℂ) * starRingEnd ℂ (a x) +
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
              spatialConvolution G (fun y => starRingEnd ℂ (a y)) x -
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * starRingEnd ℂ (a x) ^ 2 *
              spatialConvolution G a x) = 0 :=
        sub_eq_zero.mpr hconj_eq
      calc (0 : ℂ) * (-Complex.I * starRingEnd ℂ (a x)) = Complex.I * 0 := by ring
        _ = Complex.I * (-Complex.I * (Ω : ℂ) * starRingEnd ℂ (a x) - (s : ℂ) * starRingEnd ℂ a' -
              (-(γ : ℂ) * starRingEnd ℂ (a x) +
                (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
                  spatialConvolution G (fun y => starRingEnd ℂ (a y)) x -
                (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * starRingEnd ℂ (a x) ^ 2 *
                  spatialConvolution G a x)) := by rw [hdiff0]
        _ = (s : ℂ) * (-Complex.I * starRingEnd ℂ a') -
              ((γ : ℂ) + -Complex.I * (Ω : ℂ) + Complex.exp (-Complex.I * (α : ℂ)) *
                starRingEnd ℂ (a x) * spatialConvolution G a x) *
                (-Complex.I * starRingEnd ℂ (a x)) +
              (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
                (-Complex.I * spatialConvolution G (fun y => starRingEnd ℂ (a y)) x) -
              (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * starRingEnd ℂ (a x) ^ 2 *
                (Complex.I * spatialConvolution G a x) := by
              ring_nf
    exact ⟨⟨Complex.I * a', ha'.const_mul Complex.I, heq_vp⟩,
      ⟨-Complex.I * starRingEnd ℂ a', hvm_d, heq_vm⟩⟩
  exact h1

/-! ### Splay States and Exact Dispersion Relation (Eq. 30) -/

/-- Splay-state wave profile `a(x) = r e^{-i x}` of amplitude `r`. -/
def splayStateProfile (r x : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ))

/-- Unfolding lemma for `splayStateProfile`. -/
lemma splayStateProfile_def (r x : ℝ) :
    splayStateProfile r x = (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) :=
  rfl

/-- Splay-state travelling wave factorization `z(x, t) = r e^{-i(x - s t)} e^{i Ω t} =
r e^{-ix} e^{i(Ω + s)t}` from Eq. (30). -/
theorem travellingWaveAnsatz_splayStateProfile (r s Ω x t : ℝ) :
    travellingWaveAnsatz (splayStateProfile r) s Ω x t =
      (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
        Complex.exp (Complex.I * (((Ω + s) * t : ℝ) : ℂ)) := by
  rw [travellingWaveAnsatz_def, splayStateProfile_def, mul_assoc (r : ℂ), ← Complex.exp_add,
    mul_assoc (r : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma periodicL2Inner_splay_modes (r : ℝ) :
    periodicL2Inner (splayStateProfile r) trigModeOne = 0 ∧
    periodicL2Inner (splayStateProfile r) trigModeTwo = 0 ∧
    periodicL2Inner (splayStateProfile r) trigModeThree = (r : ℂ) ∧
    periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeOne = 0 ∧
    periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeTwo = (r : ℂ) ∧
    periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeThree = 0 := by
  have h1 : periodicL2Inner (splayStateProfile r) trigModeOne =
      (r : ℂ) * periodicL2Inner trigModeThree trigModeOne := by
    rw [periodicL2Inner_eq, periodicL2Inner_eq]
    dsimp only [splayStateProfile]
    have hfn : (fun x : ℝ => (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
        starRingEnd ℂ (trigModeOne x)) =
        fun x : ℝ => (r : ℂ) * (trigModeThree x *
          starRingEnd ℂ (trigModeOne x)) := funext fun x => by rw [trigModeThree_eq]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  have h2 : periodicL2Inner (splayStateProfile r) trigModeTwo =
      (r : ℂ) * periodicL2Inner trigModeThree trigModeTwo := by
    rw [periodicL2Inner_eq, periodicL2Inner_eq]
    dsimp only [splayStateProfile]
    have hfn : (fun x : ℝ => (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
        starRingEnd ℂ (trigModeTwo x)) =
        fun x : ℝ => (r : ℂ) * (trigModeThree x *
          starRingEnd ℂ (trigModeTwo x)) := funext fun x => by rw [trigModeThree_eq]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  have h3 : periodicL2Inner (splayStateProfile r) trigModeThree =
      (r : ℂ) * periodicL2Inner trigModeThree trigModeThree := by
    rw [periodicL2Inner_eq, periodicL2Inner_eq]
    dsimp only [splayStateProfile]
    have hfn : (fun x : ℝ => (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
        starRingEnd ℂ (trigModeThree x)) =
        fun x : ℝ => (r : ℂ) * (trigModeThree x *
          starRingEnd ℂ (trigModeThree x)) := funext fun x => by rw [trigModeThree_eq]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  have hconj : (fun y : ℝ => starRingEnd ℂ (splayStateProfile r y)) =
      fun y : ℝ => (r : ℂ) * trigModeTwo y := by
    ext y
    dsimp only [splayStateProfile]
    rw [trigModeTwo_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hc1 : periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeOne =
      (r : ℂ) * periodicL2Inner trigModeTwo trigModeOne := by
    rw [hconj, periodicL2Inner_eq, periodicL2Inner_eq]
    have hfn : (fun x : ℝ => (r : ℂ) * trigModeTwo x * starRingEnd ℂ (trigModeOne x)) =
        fun x : ℝ => (r : ℂ) * (trigModeTwo x * starRingEnd ℂ (trigModeOne x)) :=
      funext fun x => by ring
    rw [hfn, intervalIntegral.integral_const_mul]; ring
  have hc2 : periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeTwo =
      (r : ℂ) * periodicL2Inner trigModeTwo trigModeTwo := by
    rw [hconj, periodicL2Inner_eq, periodicL2Inner_eq]
    have hfn : (fun x : ℝ => (r : ℂ) * trigModeTwo x * starRingEnd ℂ (trigModeTwo x)) =
        fun x : ℝ => (r : ℂ) * (trigModeTwo x * starRingEnd ℂ (trigModeTwo x)) :=
      funext fun x => by ring
    rw [hfn, intervalIntegral.integral_const_mul]; ring
  have hc3 : periodicL2Inner (fun y => starRingEnd ℂ (splayStateProfile r y)) trigModeThree =
      (r : ℂ) * periodicL2Inner trigModeTwo trigModeThree := by
    rw [hconj, periodicL2Inner_eq, periodicL2Inner_eq]
    have hfn : (fun x : ℝ => (r : ℂ) * trigModeTwo x * starRingEnd ℂ (trigModeThree x)) =
        fun x : ℝ => (r : ℂ) * (trigModeTwo x * starRingEnd ℂ (trigModeThree x)) :=
      funext fun x => by ring
    rw [hfn, intervalIntegral.integral_const_mul]; ring
  have hinner_modes :
      periodicL2Inner trigModeThree trigModeOne = 0 ∧
      periodicL2Inner trigModeThree trigModeTwo = 0 ∧
      periodicL2Inner trigModeThree trigModeThree = 1 ∧
      periodicL2Inner trigModeTwo trigModeOne = 0 ∧
      periodicL2Inner trigModeTwo trigModeTwo = 1 ∧
      periodicL2Inner trigModeTwo trigModeThree = 0 := by
    have h3 : ∀ x : ℝ, threeModeAnsatz (periodicL2Inner trigModeThree trigModeOne)
        (periodicL2Inner trigModeThree trigModeTwo)
        (periodicL2Inner trigModeThree trigModeThree - 1) x = 0 := by
      intro x
      have hsc := spatialConvolution_trigCouplingKernel 2 0 (u := trigModeThree)
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-Real.pi) Real.pi) x
      -- Direct evaluation of `𝒢(e^{-iy})(x) = e^{-ix}` for `A = 2, B = 0`
      have heval : spatialConvolution (trigCouplingKernel 2 0) trigModeThree x =
          trigModeThree x := by
        rw [spatialConvolution_def]
        simp only [trigCouplingKernel_eq, trigModeThree_eq]
        have hker : (fun y : ℝ => (((1 / (2 * Real.pi)) *
            (1 + 2 * Real.cos (x - y) + 0 * Real.sin (x - y)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (y : ℂ))) =
            fun y : ℝ => (1 / (2 * (Real.pi : ℂ))) *
              (Complex.exp (-Complex.I * (y : ℂ)) +
                Complex.exp (Complex.I * (x : ℂ)) *
                  Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (y : ℂ)) +
                Complex.exp (-Complex.I * (x : ℂ)) * 1) := by
          ext y
          have hcos : Complex.cos ((x - y : ℝ) : ℂ) =
              (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) +
                Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ))) / 2 := by
            rw [Complex.cos]; congr 1; push_cast; ring_nf
          push_cast at hcos ⊢
          rw [hcos]
          simp only [zero_mul, add_zero]
          have h2a : Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) *
              Complex.exp (-Complex.I * (y : ℂ)) =
              Complex.exp (Complex.I * (x : ℂ)) *
                Complex.exp (-2 * Complex.I * (y : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
          have h2b : Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ))) *
              Complex.exp (-Complex.I * (y : ℂ)) = Complex.exp (-Complex.I * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
          calc (1 / (2 * (Real.pi : ℂ))) *
                (1 + 2 * ((Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) +
                  Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ)))) / 2)) *
                Complex.exp (-Complex.I * (y : ℂ))
              = (1 / (2 * (Real.pi : ℂ))) *
                  (Complex.exp (-Complex.I * (y : ℂ)) +
                    Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) *
                      Complex.exp (-Complex.I * (y : ℂ)) +
                    Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ))) *
                      Complex.exp (-Complex.I * (y : ℂ))) := by ring
            _ = (1 / (2 * (Real.pi : ℂ))) *
                  (Complex.exp (-Complex.I * (y : ℂ)) +
                    Complex.exp (Complex.I * (x : ℂ)) *
                      Complex.exp (-2 * Complex.I * (y : ℂ)) +
                    Complex.exp (-Complex.I * (x : ℂ)) * 1) := by rw [h2a, h2b, mul_one]
        rw [hker, intervalIntegral.integral_const_mul]
        have hint_n : ∀ n : ℤ, n ≠ 0 →
            ∫ y in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * Complex.I * (y : ℂ)) = 0 := by
          intro n hn
          have hnI : (n : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
          have hint : IntervalIntegrable
              (fun y : ℝ => Complex.exp ((n : ℂ) * Complex.I * (y : ℂ)))
              volume (-Real.pi) Real.pi :=
            (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
          have hderiv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
              HasDerivAt (fun t : ℝ => Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) /
                ((n : ℂ) * Complex.I))
                (Complex.exp ((n : ℂ) * Complex.I * (y : ℂ))) y := fun y _ => by
            have hlin1 : HasDerivAt (fun t : ℝ => (n : ℂ) * Complex.I * (t : ℂ))
                ((n : ℂ) * Complex.I) y := by
              simpa using ((hasDerivAt_id y).ofReal_comp).const_mul ((n : ℂ) * Complex.I)
            refine (hlin1.cexp.div_const ((n : ℂ) * Complex.I)).congr_deriv ?_
            field_simp [hnI]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
            ← sub_div, div_eq_zero_iff]
          left; rw [sub_eq_zero]; push_cast
          have hp : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
              Complex.exp ((n : ℂ) * Complex.I * -(Real.pi : ℂ) +
                (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by congr 1; ring
          rw [hp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hi1 : ∫ y in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (y : ℂ)) = 0 := by
          have hfn : (fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ))) =
              fun y : ℝ => Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (y : ℂ)) :=
            funext fun y => by push_cast; ring_nf
          rw [hfn]; exact hint_n (-1) (by decide)
        have hi2 : ∫ y in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (x : ℂ)) *
              Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (y : ℂ)) = 0 := by
          rw [intervalIntegral.integral_const_mul, hint_n (-2) (by decide), mul_zero]
        have hi3 : ∫ _ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (x : ℂ)) * (1 : ℂ) =
            Complex.exp (-Complex.I * (x : ℂ)) * (2 * (Real.pi : ℂ)) := by
          rw [mul_one, intervalIntegral.integral_const, Complex.real_smul]
          push_cast; ring
        have hintA : IntervalIntegrable (fun y : ℝ => Complex.exp (-Complex.I * (y : ℂ)))
            volume (-Real.pi) Real.pi :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        have hintB : IntervalIntegrable (fun y : ℝ => Complex.exp (Complex.I * (x : ℂ)) *
            Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (y : ℂ))) volume (-Real.pi) Real.pi :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        have hintC : IntervalIntegrable
            (fun _ : ℝ => Complex.exp (-Complex.I * (x : ℂ)) * (1 : ℂ))
            volume (-Real.pi) Real.pi := continuous_const.intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hintA.add hintB) hintC,
          intervalIntegral.integral_add hintA hintB, hi1, hi2, hi3]
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        field_simp [h2pi]
        ring
      rw [heval] at hsc
      simp only [threeModeAnsatz_eq, trigModeOne_eq, trigModeTwo_eq, trigModeThree_eq] at hsc ⊢
      push_cast at hsc
      linear_combination -hsc
    obtain ⟨h31, h32, h33⟩ := trigModes_linearIndependent h3
    have h33' : periodicL2Inner trigModeThree trigModeThree = 1 := sub_eq_zero.mp h33
    have h2 : ∀ x : ℝ, threeModeAnsatz (periodicL2Inner trigModeTwo trigModeOne)
        (periodicL2Inner trigModeTwo trigModeTwo - 1)
        (periodicL2Inner trigModeTwo trigModeThree) x = 0 := by
      intro x
      have hsc := spatialConvolution_trigCouplingKernel 2 0 (u := trigModeTwo)
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-Real.pi) Real.pi) x
      have heval : spatialConvolution (trigCouplingKernel 2 0) trigModeTwo x = trigModeTwo x := by
        rw [spatialConvolution_def]
        simp only [trigCouplingKernel_eq, trigModeTwo_eq]
        have hker : (fun y : ℝ => (((1 / (2 * Real.pi)) *
            (1 + 2 * Real.cos (x - y) + 0 * Real.sin (x - y)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (y : ℂ))) =
            fun y : ℝ => (1 / (2 * (Real.pi : ℂ))) *
              (Complex.exp (Complex.I * (y : ℂ)) +
                Complex.exp (Complex.I * (x : ℂ)) * 1 +
                Complex.exp (-Complex.I * (x : ℂ)) *
                  Complex.exp (((2 : ℤ) : ℂ) * Complex.I * (y : ℂ))) := by
          ext y
          have hcos : Complex.cos ((x - y : ℝ) : ℂ) =
              (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) +
                Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ))) / 2 := by
            rw [Complex.cos]; congr 1; push_cast; ring_nf
          push_cast at hcos ⊢
          rw [hcos]
          simp only [zero_mul, add_zero]
          have h2a : Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) *
              Complex.exp (Complex.I * (y : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
          have h2b : Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ))) *
              Complex.exp (Complex.I * (y : ℂ)) =
              Complex.exp (-Complex.I * (x : ℂ)) *
                Complex.exp (2 * Complex.I * (y : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
          calc (1 / (2 * (Real.pi : ℂ))) *
                (1 + 2 * ((Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) +
                  Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ)))) / 2)) *
                Complex.exp (Complex.I * (y : ℂ))
              = (1 / (2 * (Real.pi : ℂ))) *
                  (Complex.exp (Complex.I * (y : ℂ)) +
                    Complex.exp (Complex.I * ((x : ℂ) - (y : ℂ))) *
                      Complex.exp (Complex.I * (y : ℂ)) +
                    Complex.exp (-Complex.I * ((x : ℂ) - (y : ℂ))) *
                      Complex.exp (Complex.I * (y : ℂ))) := by ring
            _ = (1 / (2 * (Real.pi : ℂ))) *
                  (Complex.exp (Complex.I * (y : ℂ)) +
                    Complex.exp (Complex.I * (x : ℂ)) * 1 +
                    Complex.exp (-Complex.I * (x : ℂ)) *
                      Complex.exp (2 * Complex.I * (y : ℂ))) := by
                  rw [h2a, h2b, mul_one]
        rw [hker, intervalIntegral.integral_const_mul]
        have hint_n : ∀ n : ℤ, n ≠ 0 →
            ∫ y in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * Complex.I * (y : ℂ)) = 0 := by
          intro n hn
          have hnI : (n : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
          have hint : IntervalIntegrable
              (fun y : ℝ => Complex.exp ((n : ℂ) * Complex.I * (y : ℂ)))
              volume (-Real.pi) Real.pi :=
            (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
          have hderiv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
              HasDerivAt (fun t : ℝ => Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) /
                ((n : ℂ) * Complex.I))
                (Complex.exp ((n : ℂ) * Complex.I * (y : ℂ))) y := fun y _ => by
            have hlin1 : HasDerivAt (fun t : ℝ => (n : ℂ) * Complex.I * (t : ℂ))
                ((n : ℂ) * Complex.I) y := by
              simpa using ((hasDerivAt_id y).ofReal_comp).const_mul ((n : ℂ) * Complex.I)
            refine (hlin1.cexp.div_const ((n : ℂ) * Complex.I)).congr_deriv ?_
            field_simp [hnI]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
            ← sub_div, div_eq_zero_iff]
          left; rw [sub_eq_zero]; push_cast
          have hp : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
              Complex.exp ((n : ℂ) * Complex.I * -(Real.pi : ℂ) +
                (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by congr 1; ring
          rw [hp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hi1 : ∫ y in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (y : ℂ)) = 0 := by
          have hfn : (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ))) =
              fun y : ℝ => Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (y : ℂ)) :=
            funext fun y => by push_cast; ring_nf
          rw [hfn]; exact hint_n 1 (by decide)
        have hi2 : ∫ _ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (x : ℂ)) * (1 : ℂ) =
            Complex.exp (Complex.I * (x : ℂ)) * (2 * (Real.pi : ℂ)) := by
          rw [mul_one, intervalIntegral.integral_const, Complex.real_smul]
          push_cast; ring
        have hi3 : ∫ y in (-Real.pi)..Real.pi,
            Complex.exp (-Complex.I * (x : ℂ)) *
              Complex.exp (((2 : ℤ) : ℂ) * Complex.I * (y : ℂ)) = 0 := by
          rw [intervalIntegral.integral_const_mul, hint_n 2 (by decide), mul_zero]
        have hintA : IntervalIntegrable (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
            volume (-Real.pi) Real.pi :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
        have hintB : IntervalIntegrable
            (fun _ : ℝ => Complex.exp (Complex.I * (x : ℂ)) * (1 : ℂ))
            volume (-Real.pi) Real.pi := continuous_const.intervalIntegrable _ _
        have hintC : IntervalIntegrable (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ)) *
            Complex.exp (((2 : ℤ) : ℂ) * Complex.I * (y : ℂ))) volume (-Real.pi) Real.pi :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add (hintA.add hintB) hintC,
          intervalIntegral.integral_add hintA hintB, hi1, hi2, hi3]
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        field_simp [h2pi]
        ring
      rw [heval] at hsc
      simp only [threeModeAnsatz_eq, trigModeOne_eq, trigModeTwo_eq, trigModeThree_eq] at hsc ⊢
      push_cast at hsc
      linear_combination -hsc
    obtain ⟨h21, h22, h23⟩ := trigModes_linearIndependent h2
    exact ⟨h31, h32, h33', h21, sub_eq_zero.mp h22, h23⟩
  obtain ⟨h31, h32, h33', h21, h22', h23⟩ := hinner_modes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h31, mul_zero]
  · rw [h2, h32, mul_zero]
  · rw [h3, h33', mul_one]
  · rw [hc1, h21, mul_zero]
  · rw [hc2, h22', mul_one]
  · rw [hc3, h23, mul_zero]

/-- Action of the trigonometric convolution operator on a splay state and its conjugate. -/
theorem spatialConvolution_trigCouplingKernel_splayStateProfile (A B r x : ℝ) :
    spatialConvolution (trigCouplingKernel A B) (splayStateProfile r) x =
      (((A : ℂ) + (B : ℂ) * Complex.I) / 2) * splayStateProfile r x ∧
    spatialConvolution (trigCouplingKernel A B)
      (fun y => starRingEnd ℂ (splayStateProfile r y)) x =
      (((A : ℂ) - (B : ℂ) * Complex.I) / 2) * starRingEnd ℂ (splayStateProfile r x) := by
  have hint1 : IntervalIntegrable (splayStateProfile r) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y => starRingEnd ℂ (splayStateProfile r y))
      volume (-Real.pi) Real.pi :=
    (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
  obtain ⟨h1, h2, h3, hc1, hc2, hc3⟩ := periodicL2Inner_splay_modes r
  refine ⟨?_, ?_⟩
  · rw [spatialConvolution_trigCouplingKernel A B hint1 x, h1, h2, h3, trigModeThree_eq]
    dsimp only [splayStateProfile]
    ring
  · rw [spatialConvolution_trigCouplingKernel A B hint2 x, hc1, hc2, hc3, trigModeTwo_eq]
    dsimp only [splayStateProfile]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have harg : starRingEnd ℂ (-Complex.I * (x : ℂ)) = Complex.I * (x : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [harg]
    ring

/-- Exact splay-state dispersion relation: for `r ≠ 0`, `a(x) = r e^{-ix}` solves the
travelling-wave profile equation with trigonometric coupling `G(x) = (1 + A cos x + B sin x)/(2π)`
if and only if `γ = ((1 - r^2) / 4) (A cos α + B sin α)` and
`Ω + s = ((1 + r^2) / 4) (B cos α - A sin α)`. -/
theorem splayState_isTravellingWaveProfileEq_iff (A B γ α s Ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    IsTravellingWaveProfileEq (trigCouplingKernel A B) γ α s Ω (splayStateProfile r) ↔
      γ = ((1 - r ^ 2) / 4) * (A * Real.cos α + B * Real.sin α) ∧
      Ω + s = ((1 + r ^ 2) / 4) * (B * Real.cos α - A * Real.sin α) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (splayStateProfile r) (-Complex.I * splayStateProfile r x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I)
    refine (hlin.cexp.const_mul (r : ℂ)).congr_deriv ?_
    dsimp only [splayStateProfile]
    ring
  have hexp_split :
      Complex.exp (-Complex.I * (α : ℂ)) * (((A : ℂ) + (B : ℂ) * Complex.I) / 2) / 2 -
      Complex.exp (Complex.I * (α : ℂ)) * (((A : ℂ) - (B : ℂ) * Complex.I) / 2) * (r : ℂ) ^ 2 / 2 =
      ((((1 - r ^ 2) / 4) * (A * Real.cos α + B * Real.sin α) : ℝ) : ℂ) +
        Complex.I * ((((1 + r ^ 2) / 4) * (B * Real.cos α - A * Real.sin α) : ℝ) : ℂ) := by
    have h1 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hrhs_eval : ∀ x : ℝ,
      travellingWaveProfileRHS (trigCouplingKernel A B) γ α (splayStateProfile r) x =
        splayStateProfile r x *
          ((-(γ : ℂ) + (((1 - r ^ 2) / 4) * (A * Real.cos α + B * Real.sin α) : ℝ)) +
            Complex.I * ((((1 + r ^ 2) / 4) * (B * Real.cos α - A * Real.sin α) : ℝ) : ℂ)) := by
    intro x
    obtain ⟨hc1, hc2⟩ := spatialConvolution_trigCouplingKernel_splayStateProfile A B r x
    rw [travellingWaveProfileRHS_eq, hc1, hc2]
    have hsq_conj : (splayStateProfile r x) ^ 2 * starRingEnd ℂ (splayStateProfile r x) =
        splayStateProfile r x * (r : ℂ) ^ 2 := by
      dsimp only [splayStateProfile]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have harg : starRingEnd ℂ (-Complex.I * (x : ℂ)) = Complex.I * (x : ℂ) := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [harg]
      have hzero : -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 := by ring
      calc ((r : ℂ) * Complex.exp (-Complex.I * (x : ℂ))) ^ 2 *
            ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
          = (r : ℂ) * (r : ℂ) ^ 2 * Complex.exp (-Complex.I * (x : ℂ)) *
              (Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ))) := by ring
        _ = (r : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) * (r : ℂ) ^ 2 := by
            rw [← Complex.exp_add, hzero, Complex.exp_zero, mul_one]; ring
    calc -(γ : ℂ) * splayStateProfile r x +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
            ((((A : ℂ) + (B : ℂ) * Complex.I) / 2) * splayStateProfile r x) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (splayStateProfile r x) ^ 2 *
            ((((A : ℂ) - (B : ℂ) * Complex.I) / 2) * starRingEnd ℂ (splayStateProfile r x))
        = -(γ : ℂ) * splayStateProfile r x +
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
              (((A : ℂ) + (B : ℂ) * Complex.I) / 2) * splayStateProfile r x -
            (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
              (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
              ((splayStateProfile r x) ^ 2 * starRingEnd ℂ (splayStateProfile r x)) := by ring
      _ = splayStateProfile r x * (-(γ : ℂ) +
            (Complex.exp (-Complex.I * (α : ℂ)) * (((A : ℂ) + (B : ℂ) * Complex.I) / 2) / 2 -
              Complex.exp (Complex.I * (α : ℂ)) * (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
                (r : ℂ) ^ 2 / 2)) := by rw [hsq_conj]; ring
      _ = splayStateProfile r x *
            ((-(γ : ℂ) + (((1 - r ^ 2) / 4) * (A * Real.cos α + B * Real.sin α) : ℝ)) +
              Complex.I * ((((1 + r ^ 2) / 4) * (B * Real.cos α - A * Real.sin α) : ℝ) : ℂ)) := by
          rw [hexp_split]; ring
  have hsplay_ne : ∀ x : ℝ, splayStateProfile r x ≠ 0 := fun x =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (Complex.exp_ne_zero _)
  constructor
  · intro hprof
    obtain ⟨a', ha', heq⟩ := hprof 0
    have ha'_eq : a' = -Complex.I * splayStateProfile r 0 := ((hderiv 0).unique ha').symm
    rw [ha'_eq, hrhs_eval 0] at heq
    have hlhs : Complex.I * (Ω : ℂ) * splayStateProfile r 0 -
        (s : ℂ) * (-Complex.I * splayStateProfile r 0) =
        splayStateProfile r 0 * (Complex.I * (((Ω + s : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hlhs] at heq
    have hcoeff := mul_left_cancel₀ (hsplay_ne 0) heq
    have hre := congrArg Complex.re hcoeff
    have him := congrArg Complex.im hcoeff
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, sub_self, Complex.add_re, Complex.neg_re, Complex.mul_im,
      Complex.add_im, Complex.neg_im, add_zero, neg_zero] at hre him
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hγ_eq, hΩ_eq⟩ x
    refine ⟨-Complex.I * splayStateProfile r x, hderiv x, ?_⟩
    rw [hrhs_eval x, hγ_eq, ← hΩ_eq]
    push_cast
    ring

/-- Every splay state with `0 < r < 1`, `s ≠ 0`, `γ ≠ 0` satisfying the splay dispersion relation
solves the nonlocal Ott–Antonsen PDE and induces a self-consistent travelling wave. -/
theorem splayState_selfConsistentTravellingWave (A B γ α s Ω : ℝ) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hs : s ≠ 0) (hγ : γ ≠ 0)
    (hγ_eq : γ = ((1 - r ^ 2) / 4) * (A * Real.cos α + B * Real.sin α))
    (hΩ_eq : Ω + s = ((1 + r ^ 2) / 4) * (B * Real.cos α - A * Real.sin α)) :
    let a := splayStateProfile r
    let w := fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
      spatialConvolution (trigCouplingKernel A B) a x
    IsNonlocalOASol (trigCouplingKernel A B) γ α (travellingWaveAnsatz a s Ω) ∧
    SelfConsistentTravellingWave (trigCouplingKernel A B) γ α s Ω w ∧
    riccatiSolutionOperator w (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)) = a := by
  intro a w
  have ha_per : Function.Periodic a (2 * Real.pi) := fun x => by
    dsimp only [a, splayStateProfile]
    have harg : -Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (x : ℂ) + (-1 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have ha_norm : ∀ x : ℝ, ‖a x‖ < 1 := fun x => by
    dsimp only [a, splayStateProfile]
    have harg : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hr_pos.le]
    exact hr_lt
  have hG_cont : Continuous (trigCouplingKernel A B) := by
    have hfn : trigCouplingKernel A B =
        fun x => (1 / (2 * Real.pi)) * (1 + A * Real.cos x + B * Real.sin x) :=
      funext (trigCouplingKernel_eq A B)
    rw [hfn]
    exact continuous_const.mul
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
        (continuous_const.mul Real.continuous_sin))
  have hG_per : Function.Periodic (trigCouplingKernel A B) (2 * Real.pi) := fun x => by
    rw [trigCouplingKernel_eq, trigCouplingKernel_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hprof : IsTravellingWaveProfileEq (trigCouplingKernel A B) γ α s Ω a :=
    (splayState_isTravellingWaveProfileEq_iff A B γ α s Ω hr_pos.ne').mpr ⟨hγ_eq, hΩ_eq⟩
  have hsol : IsNonlocalOASol (trigCouplingKernel A B) γ α (travellingWaveAnsatz a s Ω) :=
    (isNonlocalOASol_travellingWaveAnsatz_iff hG_per ha_per hs γ α Ω).mpr hprof
  exact ⟨hsol, travellingWave_selfConsistent hG_cont hG_per ha_per ha_norm hs hγ hsol⟩

/-! ### Non-Degenerate Intended-Domain Witnesses -/

private lemma real_sinh_le_self_of_nonpos {u : ℝ} (hu : u ≤ 0) : Real.sinh u ≤ u := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun x _ =>
        ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        have hd : deriv (fun y : ℝ => Real.sinh y - y) x = Real.cosh x - 1 :=
          ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv
        rw [hd]
        exact sub_nonneg.mpr (Real.one_le_cosh x))
  have hle := hmono hu (le_rfl : (0 : ℝ) ≤ 0) hu
  simp only [Real.sinh_zero, sub_self] at hle
  linarith

/-- Intended-domain witness for Propositions 3.1 and 3.3 on the driven phase-oscillator
Ott–Antonsen equation with genuinely time-dependent periodic forcing `W(t) = e^{i t}` and
`γ = 1, ω₀ = 1`. -/
theorem witness_oscillator_poincare :
    let W : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ))
    let c := oscillatorRiccatiCoeffs 1 1 W
    let hc := continuous_oscillatorRiccatiCoeffs (γ := 1) (ω₀ := 1)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    let ℳ := riccatiPoincareMap c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2
    MapsClosedDiscIntoOpenDisc ℳ ∧
    HasUniqueAttractorInDisc c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2 ∧
    (∃ z : ℝ → ℂ,
      (∀ t : ℝ, HasDerivAt z (oscillatorOARHS 1 1 W t (z t)) t) ∧
      Function.Periodic z (2 * Real.pi) ∧ (∀ t : ℝ, ‖z t‖ < 1)) := by
  have hW_per : Function.Periodic (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) (2 * Real.pi) :=
    fun t => by
      dsimp only
      have harg : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨hmaps, hattr, z, hz_sol, hz_per, hz_lt, _⟩ :=
    oscillator_poincare_periodic_sol zero_lt_one 1
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) hW_per
  exact ⟨hmaps, hattr, z, hz_sol, hz_per, hz_lt⟩

/-- Intended-domain witness for Proposition 3.6 on the theta-neuron Ott–Antonsen equation at
`γ = 1, η₀ = 0, J(t) = 0`, using the explicit Cayley-tangent backward orbit starting at
`z(0) = -1` and proving `‖z(-2π)‖ ≠ 1`. -/
theorem witness_thetaNeuron_poincare :
    let c := thetaNeuronRiccatiCoeffs 1 0 (fun _ => 0)
    let hc := continuous_thetaNeuronRiccatiCoeffs (γ := 1) (η₀ := 0) continuous_const
    let ℳ := riccatiPoincareMap c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2
    MapsClosedDiscIntoOpenDisc ℳ ∧
    HasUniqueAttractorInDisc c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2 := by
  let μ : ℂ := ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)
  have hμ_sq : μ ^ 2 = Complex.I := by
    dsimp only [μ]
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; rfl
    have h2_ne : ((Real.sqrt 2 : ℂ)) ^ 2 ≠ 0 := by rw [h2]; norm_num
    rw [div_pow, div_eq_iff h2_ne, h2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hI2
  let w : ℝ → ℂ := fun t => -μ * Complex.sin (μ * (t : ℂ)) / Complex.cos (μ * (t : ℂ))
  let ζ : ℝ → ℂ := fun t => (w t - 1) / (w t + 1)
  have hsin_split : ∀ t : ℝ,
      Complex.sin (μ * (t : ℂ)) =
        ((Real.sin (t / Real.sqrt 2) * Real.cosh (t / Real.sqrt 2) : ℝ) : ℂ) +
        ((Real.cos (t / Real.sqrt 2) * Real.sinh (t / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
    intro t
    have harg : μ * (t : ℂ) =
        ((t / Real.sqrt 2 : ℝ) : ℂ) + ((t / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [μ]; push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  have hcos_split : ∀ t : ℝ,
      Complex.cos (μ * (t : ℂ)) =
        ((Real.cos (t / Real.sqrt 2) * Real.cosh (t / Real.sqrt 2) : ℝ) : ℂ) -
        ((Real.sin (t / Real.sqrt 2) * Real.sinh (t / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
    intro t
    have harg : μ * (t : ℂ) =
        ((t / Real.sqrt 2 : ℝ) : ℂ) + ((t / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [μ]; push_cast; ring
    rw [harg, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    push_cast; ring
  have hcos_normSq : ∀ t : ℝ,
      Complex.normSq (Complex.cos (μ * (t : ℂ))) =
        Real.cos (t / Real.sqrt 2) ^ 2 + Real.sinh (t / Real.sqrt 2) ^ 2 := by
    intro t
    rw [hcos_split t]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
    have hch := Real.cosh_sq_sub_sinh_sq (t / Real.sqrt 2)
    have htr := Real.sin_sq_add_cos_sq (t / Real.sqrt 2)
    linear_combination
      Real.cos (t / Real.sqrt 2) ^ 2 * hch + Real.sinh (t / Real.sqrt 2) ^ 2 * htr
  have hsin_normSq : ∀ t : ℝ,
      Complex.normSq (Complex.sin (μ * (t : ℂ))) =
        Real.sin (t / Real.sqrt 2) ^ 2 + Real.sinh (t / Real.sqrt 2) ^ 2 := by
    intro t
    rw [hsin_split t]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    have hch := Real.cosh_sq_sub_sinh_sq (t / Real.sqrt 2)
    have htr := Real.sin_sq_add_cos_sq (t / Real.sqrt 2)
    linear_combination
      Real.sin (t / Real.sqrt 2) ^ 2 * hch + Real.sinh (t / Real.sqrt 2) ^ 2 * htr
  have hcos_ne : ∀ t : ℝ, Complex.cos (μ * (t : ℂ)) ≠ 0 := by
    intro t hzero
    have hns := congrArg Complex.normSq hzero
    rw [map_zero, hcos_normSq t] at hns
    have hsq1 := sq_nonneg (Real.cos (t / Real.sqrt 2))
    have hsq2 := sq_nonneg (Real.sinh (t / Real.sqrt 2))
    have hs0 : Real.sinh (t / Real.sqrt 2) = 0 := by nlinarith
    have hu0 : t / Real.sqrt 2 = 0 := Real.sinh_eq_zero.mp hs0
    rw [hu0, Real.cos_zero, Real.sinh_zero] at hns
    norm_num at hns
  have hw_parts : ∀ t : ℝ,
      let u := t / Real.sqrt 2
      let den := Real.sqrt 2 * (Real.cos u ^ 2 + Real.sinh u ^ 2)
      (w t).re = (Real.cosh u * Real.sinh u - Real.sin u * Real.cos u) / den ∧
      (w t).im = -(Real.cosh u * Real.sinh u + Real.sin u * Real.cos u) / den ∧
      Complex.normSq (w t) =
        (Real.sin u ^ 2 + Real.sinh u ^ 2) / (Real.cos u ^ 2 + Real.sinh u ^ 2) := by
    intro t u den
    have hc_ne : Complex.cos (μ * (t : ℂ)) ≠ 0 := hcos_ne t
    have hden_pos : 0 < Real.cos u ^ 2 + Real.sinh u ^ 2 := by
      rw [← hcos_normSq t]
      exact Complex.normSq_pos.mpr hc_ne
    have hμ_ns : Complex.normSq μ = 1 := by
      dsimp only [μ]
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
      simp [Complex.normSq_apply]
    have hns_w : Complex.normSq (w t) =
        (Real.sin u ^ 2 + Real.sinh u ^ 2) / (Real.cos u ^ 2 + Real.sinh u ^ 2) := by
      dsimp only [w]
      rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_neg, hμ_ns, one_mul,
        hsin_normSq t, hcos_normSq t]
    have hw_div : w t =
        (-μ * Complex.sin (μ * (t : ℂ)) * starRingEnd ℂ (Complex.cos (μ * (t : ℂ)))) /
          ((Complex.normSq (Complex.cos (μ * (t : ℂ))) : ℝ) : ℂ) := by
      dsimp only [w]
      rw [div_eq_div_iff hc_ne
        (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hc_ne).ne')]
      calc -μ * Complex.sin (μ * (t : ℂ)) * ↑(Complex.normSq (Complex.cos (μ * (t : ℂ))))
          = -μ * Complex.sin (μ * (t : ℂ)) *
              (Complex.cos (μ * (t : ℂ)) * starRingEnd ℂ (Complex.cos (μ * (t : ℂ)))) := by
            rw [Complex.mul_conj]
        _ = -μ * Complex.sin (μ * (t : ℂ)) * starRingEnd ℂ (Complex.cos (μ * (t : ℂ))) *
              Complex.cos (μ * (t : ℂ)) := by ring
    have hnum_eq :
        -μ * Complex.sin (μ * (t : ℂ)) * starRingEnd ℂ (Complex.cos (μ * (t : ℂ))) =
          (((Real.cosh u * Real.sinh u - Real.sin u * Real.cos u) / Real.sqrt 2 : ℝ) : ℂ) +
          ((-(Real.cosh u * Real.sinh u + Real.sin u * Real.cos u) / Real.sqrt 2 : ℝ) : ℂ) *
            Complex.I := by
      rw [hsin_split t, hcos_split t]
      dsimp only [μ]
      have hch := Real.cosh_sq_sub_sinh_sq u
      have htr := Real.sin_sq_add_cos_sq u
      have h1 : Real.sin u * Real.cos u * (Real.cosh u ^ 2 - Real.sinh u ^ 2) =
          Real.sin u * Real.cos u := by rw [hch, mul_one]
      have h2 : Real.cosh u * Real.sinh u * (Real.sin u ^ 2 + Real.cos u ^ 2) =
          Real.cosh u * Real.sinh u := by rw [htr, mul_one]
      have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      apply Complex.ext <;>
        · dsimp only [u] at h1 h2 ⊢
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
            Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
            mul_zero, sub_zero, add_zero, zero_add, mul_one]
          field_simp [hs2_ne]
          nlinarith
    have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    refine ⟨?_, ?_, hns_w⟩
    · rw [hw_div, hnum_eq, hcos_normSq t]
      simp only [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      dsimp only [u, den]
      field_simp [hs2_ne, hden_pos.ne']
      ring
    · rw [hw_div, hnum_eq, hcos_normSq t]
      simp only [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im]
      dsimp only [u, den]
      field_simp [hs2_ne, hden_pos.ne']
      ring
  have hw_plus_ne : ∀ t ≤ 0, w t + 1 ≠ 0 := by
    intro t ht hzero
    have hw_eq : w t = -1 := eq_neg_of_add_eq_zero_left hzero
    obtain ⟨hre, him, hns⟩ := hw_parts t
    set u := t / Real.sqrt 2
    have hu_nonpos : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (Real.sqrt_nonneg 2)
    have hden_pos : 0 < Real.cos u ^ 2 + Real.sinh u ^ 2 := by
      rw [← hcos_normSq t]; exact Complex.normSq_pos.mpr (hcos_ne t)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hre1 : (w t).re = -1 := by rw [hw_eq]; simp
    have him0 : (w t).im = 0 := by rw [hw_eq]; simp
    have hns1 : Complex.normSq (w t) = 1 := by rw [hw_eq]; simp
    rw [hre1] at hre
    rw [him0] at him
    rw [hns1] at hns
    have hsin_sq : Real.sin u ^ 2 = Real.cos u ^ 2 := by
      have h1 := (div_eq_one_iff_eq hden_pos.ne').mp hns.symm
      linarith
    have hcos_sq : Real.cos u ^ 2 = 1 / 2 := by
      have htr := Real.sin_sq_add_cos_sq u
      linarith
    have hsin_half : Real.sin u ^ 2 = 1 / 2 := hsin_sq.trans hcos_sq
    have hprod_eq : Real.sin u * Real.cos u = -(Real.cosh u * Real.sinh u) := by
      have h1 := (div_eq_zero_iff.mp him.symm).resolve_right (mul_ne_zero hs2_pos.ne' hden_pos.ne')
      linarith
    have hlin_eq : 2 * (Real.cosh u * Real.sinh u) =
        -Real.sqrt 2 * (1 / 2 + Real.sinh u ^ 2) := by
      have h1 := (div_eq_iff (mul_ne_zero hs2_pos.ne' hden_pos.ne')).mp hre.symm
      rw [hprod_eq, hcos_sq] at h1
      linarith
    have hch_sh : Real.cosh u ^ 2 * Real.sinh u ^ 2 = 1 / 4 := by
      have hsq : (Real.sin u * Real.cos u) ^ 2 = (-(Real.cosh u * Real.sinh u)) ^ 2 :=
        congrArg (· ^ 2) hprod_eq
      linear_combination -hsq + Real.sin u ^ 2 * hcos_sq + (1 / 2) * hsin_half
    have hsq_eq : 2 * (1 / 2 + Real.sinh u ^ 2) ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hlin_eq
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq2 : 4 * (Real.cosh u ^ 2 * Real.sinh u ^ 2) =
          2 * (1 / 2 + Real.sinh u ^ 2) ^ 2 := by
        linear_combination hsq + (1 / 2 + Real.sinh u ^ 2) ^ 2 * hs2_sq
      linarith
    have hsh_lt : Real.sinh u ^ 2 < 1 / 2 := by
      nlinarith [sq_nonneg (Real.sinh u)]
    by_cases hu_small : u ≤ -3 / 4
    · have hsh_le : Real.sinh u ≤ -3 / 4 := (real_sinh_le_self_of_nonpos hu_nonpos).trans hu_small
      nlinarith
    · push Not at hu_small
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hcos_gt : Real.cos (Real.pi / 4) < Real.cos u := by
        rw [← Real.cos_neg u]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hu_nonpos)
          (by linarith) (by linarith)
      rw [Real.cos_pi_div_four] at hcos_gt
      have hpos1 : 0 < Real.sqrt 2 / 2 := by positivity
      have hsq_gt : (Real.sqrt 2 / 2) ^ 2 < Real.cos u ^ 2 := by nlinarith
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
  have hζ_zero : ζ 0 = -1 := by
    dsimp only [ζ, w]
    simp
  have hζ_sol : ∀ t ∈ Icc (-2 * Real.pi) 0,
      HasDerivAt ζ (thetaNeuronOARHS 1 0 (fun _ => 0) t (ζ t)) t := by
    intro t ht
    have hc_ne : Complex.cos (μ * (t : ℂ)) ≠ 0 := hcos_ne t
    have hwp_ne : w t + 1 ≠ 0 := hw_plus_ne t ht.2
    have harg_d : HasDerivAt (fun s : ℝ => μ * (s : ℂ)) μ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul μ
    have hsin_d : HasDerivAt (fun s : ℝ => -μ * Complex.sin (μ * (s : ℂ)))
        (-μ * (Complex.cos (μ * (t : ℂ)) * μ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.sin (μ * (s : ℂ)))
          (Complex.cos (μ * (t : ℂ)) * μ) t := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          (Complex.hasDerivAt_sin (μ * (t : ℂ))).scomp t harg_d
      exact h1.const_mul (-μ)
    have hcos_d : HasDerivAt (fun s : ℝ => Complex.cos (μ * (s : ℂ)))
        (-Complex.sin (μ * (t : ℂ)) * μ) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (Complex.hasDerivAt_cos (μ * (t : ℂ))).scomp t harg_d
    have hw_d : HasDerivAt w (-w t ^ 2 - Complex.I) t := by
      refine (hsin_d.div hcos_d hc_ne).congr_deriv ?_
      dsimp only [w]
      have hpyth := Complex.sin_sq_add_cos_sq (μ * (t : ℂ))
      have hdiv_sq : (-μ * Complex.sin (μ * (t : ℂ)) / Complex.cos (μ * (t : ℂ))) ^ 2 *
          Complex.cos (μ * (t : ℂ)) ^ 2 = μ ^ 2 * Complex.sin (μ * (t : ℂ)) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc_ne)]; ring
      rw [div_eq_iff (pow_ne_zero 2 hc_ne)]
      calc (-μ * (Complex.cos (μ * (t : ℂ)) * μ) * Complex.cos (μ * (t : ℂ)) -
            -μ * Complex.sin (μ * (t : ℂ)) * (-Complex.sin (μ * (t : ℂ)) * μ))
          = -μ ^ 2 * (Complex.sin (μ * (t : ℂ)) ^ 2 + Complex.cos (μ * (t : ℂ)) ^ 2) := by ring
        _ = -Complex.I * 1 := by rw [hμ_sq, hpyth]
        _ = -(μ ^ 2 * Complex.sin (μ * (t : ℂ)) ^ 2) -
              Complex.I * Complex.cos (μ * (t : ℂ)) ^ 2 := by
              rw [hμ_sq, ← mul_one Complex.I, ← hpyth]; ring
        _ = -((-μ * Complex.sin (μ * (t : ℂ)) / Complex.cos (μ * (t : ℂ))) ^ 2 *
              Complex.cos (μ * (t : ℂ)) ^ 2) - Complex.I * Complex.cos (μ * (t : ℂ)) ^ 2 := by
              rw [hdiv_sq]
        _ = (-(-μ * Complex.sin (μ * (t : ℂ)) / Complex.cos (μ * (t : ℂ))) ^ 2 - Complex.I) *
              Complex.cos (μ * (t : ℂ)) ^ 2 := by ring
    refine ((hw_d.sub_const 1).div (hw_d.add_const 1) hwp_ne).congr_deriv ?_
    rw [thetaNeuronOARHS_eq]
    dsimp only [ζ]
    push_cast
    field_simp [hwp_ne]
    ring
  have hζ_neg : ‖ζ (-2 * Real.pi)‖ ≠ 1 := by
    intro hnorm
    have hwp_ne : w (-2 * Real.pi) + 1 ≠ 0 :=
      hw_plus_ne (-2 * Real.pi) (by linarith [Real.pi_pos])
    have hns_eq : Complex.normSq (w (-2 * Real.pi) - 1) =
        Complex.normSq (w (-2 * Real.pi) + 1) := by
      have h1 : ‖w (-2 * Real.pi) - 1‖ = ‖w (-2 * Real.pi) + 1‖ := by
        dsimp only [ζ] at hnorm
        rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hwp_ne)] at hnorm
        exact hnorm
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h1]
    have hre_zero : (w (-2 * Real.pi)).re = 0 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero, Complex.add_re, Complex.add_im, add_zero] at hns_eq
      linarith
    obtain ⟨hre, _, _⟩ := hw_parts (-2 * Real.pi)
    set u := -2 * Real.pi / Real.sqrt 2
    have hden_pos : 0 < Real.cos u ^ 2 + Real.sinh u ^ 2 := by
      rw [← hcos_normSq (-2 * Real.pi)]; exact Complex.normSq_pos.mpr (hcos_ne (-2 * Real.pi))
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnum_zero : Real.cosh u * Real.sinh u - Real.sin u * Real.cos u = 0 := by
      rw [hre_zero] at hre
      exact (div_eq_zero_iff.mp hre.symm).resolve_right
        (mul_ne_zero hs2_pos.ne' hden_pos.ne')
    have h2u_eq : Real.sinh (2 * u) = Real.sin (2 * u) := by
      rw [Real.sinh_two_mul, Real.sin_two_mul]; linarith
    have hs2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hu_lt : 2 * u < -4 := by
      dsimp only [u]
      rw [mul_div_assoc', div_lt_iff₀ hs2_pos]
      nlinarith
    have hsh_le : Real.sinh (2 * u) ≤ 2 * u := real_sinh_le_self_of_nonpos (by linarith)
    have hsin_ge : -1 ≤ Real.sin (2 * u) := Real.neg_one_le_sin (2 * u)
    linarith
  obtain ⟨hmaps, hattr, _⟩ :=
    thetaNeuron_poincare_periodic_sol zero_lt_one 0 continuous_const (fun _ => rfl)
      hζ_sol hζ_zero hζ_neg
  exact ⟨hmaps, hattr⟩

/-- Intended-domain witness for Section 4 three-point Möbius interpolation on the invertible
matrix `g = [[2, 1], [1, 2]]` evaluated at three distinct points `0, 1/2, -1/2`. -/
theorem witness_moebius_interpolation :
    let g : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℂ), 1; 1, 2] (by norm_num)
    let z₁ : ℂ := 0
    let z₂ : ℂ := 1 / 2
    let z₃ : ℂ := -1 / 2
    let w₁ : ℂ := (g 0 0 * z₁ + g 0 1) / (g 1 0 * z₁ + g 1 1)
    let w₂ : ℂ := (g 0 0 * z₂ + g 0 1) / (g 1 0 * z₂ + g 1 1)
    let w₃ : ℂ := (g 0 0 * z₃ + g 0 1) / (g 1 0 * z₃ + g 1 1)
    ∃ hdet : (moebiusInterpMatrix z₁ z₂ z₃ w₁ w₂ w₃).det ≠ 0,
      ∀ x : OnePoint ℂ, moebiusInterpGL z₁ z₂ z₃ w₁ w₂ w₃ hdet • x = g • x := by
  intro g z₁ z₂ z₃ w₁ w₂ w₃
  have hz₁₂ : z₁ ≠ z₂ := by dsimp only [z₁, z₂]; norm_num
  have hz₂₃ : z₂ ≠ z₃ := by dsimp only [z₂, z₃]; norm_num
  have hz₁₃ : z₁ ≠ z₃ := by dsimp only [z₁, z₃]; norm_num
  have hd₁ : g 1 0 * z₁ + g 1 1 ≠ 0 := by dsimp only [g, z₁]; norm_num
  have hd₂ : g 1 0 * z₂ + g 1 1 ≠ 0 := by dsimp only [g, z₂]; norm_num
  have hd₃ : g 1 0 * z₃ + g 1 1 ≠ 0 := by dsimp only [g, z₃]; norm_num
  exact ⟨moebiusInterpMatrix_det_ne_zero g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ rfl rfl rfl,
    moebiusInterpGL_smul_eq g hz₁₂ hz₂₃ hz₁₃ hd₁ hd₂ hd₃ rfl rfl rfl⟩

/-- Intended-domain witness for Section 5 travelling-wave self-consistency and pinning
reduction on a non-trivial splay wave `a(x) = (1/2) e^{-ix}` at `A = 8, B = 4, γ = 3/2,
α = 0, s = 1, Ω = 1/4`. -/
theorem witness_travelling_chimera_splay :
    ∃ (_ξ _φ p q : ℝ) (w_star : ℂ),
      let w := threeModeAnsatz (p : ℂ) (q : ℂ) w_star
      SelfConsistentTravellingWave (trigCouplingKernel 8 4) (3 / 2) 0 1 (1 / 4) w ∧
      SatisfiesPinningOne w ∧ SatisfiesPinningTwo w := by
  have hγ_eq : (3 / 2 : ℝ) =
      ((1 - (1 / 2 : ℝ) ^ 2) / 4) * (8 * Real.cos 0 + 4 * Real.sin 0) := by
    simp; norm_num
  have hΩ_eq : (1 / 4 : ℝ) + 1 =
      ((1 + (1 / 2 : ℝ) ^ 2) / 4) * (4 * Real.cos 0 - 8 * Real.sin 0) := by
    simp; norm_num
  obtain ⟨_, hsc, _⟩ :=
    splayState_selfConsistentTravellingWave 8 4 (3 / 2) 0 1 (1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      one_ne_zero (by norm_num : (3 / 2 : ℝ) ≠ 0) hγ_eq hΩ_eq
  obtain ⟨ξ, φ, p, q, w_star, hw_eq, hsc_pin, hpin1, hpin2⟩ :=
    selfConsistentTravellingWave_exists_pinned_representative 8 4 (3 / 2) 0 1 (1 / 4) hsc
  refine ⟨ξ, φ, p, q, w_star, ?_⟩
  dsimp only
  rw [← hw_eq]
  exact ⟨hsc_pin, hpin1, hpin2⟩

end

end Papers.arxiv_2206_01481
