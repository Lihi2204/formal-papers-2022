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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_01481.RiccatiPoincare

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Travelling Chimera States and Finite-Rank Self-Consistency Reduction

This module formalizes Sections 5.1 and 5.2 of Oleh Omel'chenko (*Periodic orbits in the
Ott-Antonsen manifold*, `arXiv:2206.01481v1`), verified under the standard Lean axioms.

## Main declarations

* `spatialConvolution`, `travellingWaveAnsatz`, `IsNonlocalOASol`,
  `travellingWaveProfileRHS`, `IsTravellingWaveProfileEq`: nonlocal Ott–Antonsen
  integro-differential equation and its travelling-wave profile ODE.
* `isNonlocalOASol_travellingWaveAnsatz_iff`, `isTravellingWaveProfileEq_iff_riccati`:
  exact equivalence between travelling waves and the periodic complex Riccati equation.
* `riccatiSolutionOperator`, `riccatiSolutionOperator_spec`,
  `riccatiSolutionOperator_eq_of_sol`: unique `2π`-periodic Riccati solution operator
  `𝒰(w, ζ)` in the open unit disc `𝔻` for `Re ζ ≠ 0`.
* `SelfConsistentTravellingWave`, `selfConsistentTravellingWave_travellingWave`,
  `travellingWave_selfConsistent`, `selfConsistentTravellingWave_translate_rotate`,
  `SatisfiesPinningOne`, `SatisfiesPinningTwo`: self-consistency equation, equivalence with
  travelling waves, continuous phase/translation symmetries, and pinning conditions.
* `trigCouplingKernel`, `trigCouplingKernel_eq_exp`, `periodicL2Inner`, `trigModeOne`,
  `trigModeTwo`, `trigModeThree`, `spatialConvolution_trigCouplingKernel`,
  `selfConsistentTravellingWave_exists_threeMode`,
  `selfConsistentTravellingWave_exists_pinned_representative`,
  `selfConsistentTravellingWave_threeMode_iff_system`: finite-rank trigonometric coupling,
  symmetry gauge-fixing, and reduction to the three-equation complex system.

## Source correspondence

* Section 5, Eqs. (16)–(17) (`Eq:OA`, `Eq:Ansatz`): `spatialConvolution`, `travellingWaveAnsatz`,
  `IsNonlocalOASol`.
* Section 5.1, Eqs. (18)–(21) (`Eq:a:old`, `Eq:a`, `Def:zeta:w`, `Eq:SC`):
  `isNonlocalOASol_travellingWaveAnsatz_iff`, `isTravellingWaveProfileEq_iff_riccati`,
  `riccatiSolutionOperator`, `SelfConsistentTravellingWave`.
* Section 5.1, Remark 5.1 (`Remark:Invariance`) and Eqs. (22)–(23) (`Eq:Pinning:1`,
  `Eq:Pinning:2`): `selfConsistentTravellingWave_translate_rotate`, `SatisfiesPinningOne`,
  `SatisfiesPinningTwo`.
* Section 5.2, Eqs. (24)–(27) (`Def:G`, `Eq:Representation`, `Def:w:general`) and system
  (lines 736–743): `trigCouplingKernel`, `spatialConvolution_trigCouplingKernel`,
  `selfConsistentTravellingWave_exists_threeMode`,
  `selfConsistentTravellingWave_exists_pinned_representative`,
  `selfConsistentTravellingWave_threeMode_iff_system`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

noncomputable section

open Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

/-! ### Nonlocal Ott–Antonsen PDE and Travelling-Wave Riccati Reduction -/

/-- Spatial convolution integral operator `(𝒢 φ)(x) = ∫_{-π}^{π} G(x - y) φ(y) dy` with real
kernel `G`. -/
def spatialConvolution (G : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (-Real.pi)..Real.pi, (G (x - y) : ℂ) * φ y

/-- Unfolding formula for `spatialConvolution`. -/
lemma spatialConvolution_def (G : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    spatialConvolution G φ x = ∫ y in (-Real.pi)..Real.pi, (G (x - y) : ℂ) * φ y :=
  rfl

/-- Travelling-wave ansatz `z(x, t) = a(x - s t) exp(i Ω t)`. -/
def travellingWaveAnsatz (a : ℝ → ℂ) (s Ω x t : ℝ) : ℂ :=
  a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))

/-- Unfolding formula for `travellingWaveAnsatz`. -/
lemma travellingWaveAnsatz_def (a : ℝ → ℂ) (s Ω x t : ℝ) :
    travellingWaveAnsatz a s Ω x t = a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) :=
  rfl

/-- Right-hand side of the nonlocal Ott–Antonsen equation evaluated at profile `a` and point `x`. -/
def travellingWaveProfileRHS (G : ℝ → ℝ) (γ α : ℝ) (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(γ : ℂ) * a x +
    (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G a x -
    (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (a x) ^ 2 *
      spatialConvolution G (fun y => starRingEnd ℂ (a y)) x

/-- Predicate holding when `z(x, t)` satisfies the nonlocal Ott–Antonsen integro-differential
equation on `ℝ × ℝ`. -/
def IsNonlocalOASol (G : ℝ → ℝ) (γ α : ℝ) (z : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, HasDerivAt (fun τ => z x τ)
    (-(γ : ℂ) * z x t +
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G (fun y => z y t) x -
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (z x t) ^ 2 *
        spatialConvolution G (fun y => starRingEnd ℂ (z y t)) x) t

/-- Predicate holding when a wave profile `a : ℝ → ℂ` satisfies the travelling-wave profile ODE
`i Ω a - s a' = -γ a + (1/2) e^{-iα} 𝒢 a - (1/2) e^{iα} a^2 𝒢 ā`. -/
def IsTravellingWaveProfileEq (G : ℝ → ℝ) (γ α s Ω : ℝ) (a : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, ∃ a' : ℂ, HasDerivAt a a' x ∧
    Complex.I * (Ω : ℂ) * a x - (s : ℂ) * a' = travellingWaveProfileRHS G γ α a x

/-- Translation equivariance of `spatialConvolution` on `2π`-periodic kernels and inputs. -/
theorem spatialConvolution_translate {G : ℝ → ℝ} (hG : Function.Periodic G (2 * Real.pi))
    {φ : ℝ → ℂ} (hφ : Function.Periodic φ (2 * Real.pi)) (x ξ : ℝ) :
    spatialConvolution G (fun y => φ (y - ξ)) x = spatialConvolution G φ (x - ξ) := by
  let f : ℝ → ℂ := fun y => (G (x - y) : ℂ) * φ (y - ξ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun y => by
    dsimp only [f]
    have h1 : x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi := by ring
    have h2 : y + 2 * Real.pi - ξ = (y - ξ) + 2 * Real.pi := by ring
    rw [h1, h2, hG.sub_eq]
    rw [hφ (y - ξ)]
  have hshift : ∫ y in (-Real.pi)..Real.pi, f (y + ξ) = ∫ y in (-Real.pi)..Real.pi, f y := by
    have hcomp : ∫ y in (-Real.pi)..Real.pi, f (y + ξ) =
        ∫ y in (-Real.pi + ξ)..(Real.pi + ξ), f y :=
      intervalIntegral.integral_comp_add_right f ξ
    have hper_int := hf_per.intervalIntegral_add_eq (-Real.pi + ξ) (-Real.pi)
    have ha : (-Real.pi + ξ) + 2 * Real.pi = Real.pi + ξ := by ring
    have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [ha, hb] at hper_int
    exact hcomp.trans hper_int
  calc spatialConvolution G (fun y => φ (y - ξ)) x
      = ∫ y in (-Real.pi)..Real.pi, f y := rfl
    _ = ∫ y in (-Real.pi)..Real.pi, f (y + ξ) := hshift.symm
    _ = spatialConvolution G φ (x - ξ) := by
      dsimp only [spatialConvolution, f]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hsub : x - (y + ξ) = x - ξ - y := by ring
      have hadd : y + ξ - ξ = y := add_sub_cancel_right y ξ
      rw [hsub, hadd]

/-- Scaling equivariance of `spatialConvolution`. -/
theorem spatialConvolution_mul_const (G : ℝ → ℝ) (φ : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    spatialConvolution G (fun y => φ y * c) x = spatialConvolution G φ x * c := by
  dsimp only [spatialConvolution]
  have hfn : (fun y => (G (x - y) : ℂ) * (φ y * c)) =
      fun y => ((G (x - y) : ℂ) * φ y) * c := funext fun y => by ring
  rw [hfn, intervalIntegral.integral_mul_const]

/-- Complex conjugation commutes with `spatialConvolution` for real-valued kernels `G`. -/
theorem starRingEnd_spatialConvolution (G : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    starRingEnd ℂ (spatialConvolution G φ x) =
      spatialConvolution G (fun y => starRingEnd ℂ (φ y)) x := by
  dsimp only [spatialConvolution, intervalIntegral]
  simp only [map_sub, ← integral_conj]
  congr 1 <;>
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal]

/-- A `2π`-periodic travelling wave `z(x, t) = a(x - s t) exp(i Ω t)` with speed `s ≠ 0` solves
the nonlocal Ott–Antonsen equation if and only if `a` satisfies the travelling-wave profile
equation. -/
theorem isNonlocalOASol_travellingWaveAnsatz_iff {G : ℝ → ℝ}
    (hG : Function.Periodic G (2 * Real.pi)) {a : ℝ → ℂ}
    (ha : Function.Periodic a (2 * Real.pi)) {s : ℝ} (hs : s ≠ 0) (γ α Ω : ℝ) :
    IsNonlocalOASol G γ α (travellingWaveAnsatz a s Ω) ↔
      IsTravellingWaveProfileEq G γ α s Ω a := by
  have ha_conj : Function.Periodic (fun y => starRingEnd ℂ (a y)) (2 * Real.pi) := fun y => by
    dsimp only; rw [ha y]
  have hconv_z : ∀ x t : ℝ,
      spatialConvolution G (fun y => travellingWaveAnsatz a s Ω y t) x =
        spatialConvolution G a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by
    intro x t
    rw [show (fun y => travellingWaveAnsatz a s Ω y t) =
      fun y => a (y - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) from rfl,
      spatialConvolution_mul_const, spatialConvolution_translate hG ha]
  have hconv_conj : ∀ x t : ℝ,
      spatialConvolution G (fun y => starRingEnd ℂ (travellingWaveAnsatz a s Ω y t)) x =
        spatialConvolution G (fun y => starRingEnd ℂ (a y)) (x - s * t) *
          Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) := by
    intro x t
    have hconj_fn : (fun y => starRingEnd ℂ (travellingWaveAnsatz a s Ω y t)) =
        fun y => starRingEnd ℂ (a (y - s * t)) *
          Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) := by
      ext y
      dsimp only [travellingWaveAnsatz]
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hconj_fn, spatialConvolution_mul_const, spatialConvolution_translate hG ha_conj]
  have hrhs_rel : ∀ x t : ℝ,
      (-(γ : ℂ) * travellingWaveAnsatz a s Ω x t +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
          spatialConvolution G (fun y => travellingWaveAnsatz a s Ω y t) x -
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          (travellingWaveAnsatz a s Ω x t) ^ 2 *
          spatialConvolution G (fun y => starRingEnd ℂ (travellingWaveAnsatz a s Ω y t)) x) =
      travellingWaveProfileRHS G γ α a (x - s * t) *
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by
    intro x t
    rw [hconv_z, hconv_conj]
    dsimp only [travellingWaveAnsatz, travellingWaveProfileRHS]
    have hexp_sq : Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) ^ 2 *
        Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by
      rw [sq, mul_assoc, ← Complex.exp_add]
      have harg : Complex.I * ((Ω * t : ℝ) : ℂ) + -Complex.I * ((Ω * t : ℝ) : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero, mul_one]
    calc -(γ : ℂ) * (a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) +
          (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
            (spatialConvolution G a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
            (a (x - s * t) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ))) ^ 2 *
            (spatialConvolution G (fun y => starRingEnd ℂ (a y)) (x - s * t) *
              Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ)))
        = (-(γ : ℂ) * a (x - s * t) +
            (1 / 2 : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
              spatialConvolution G a (x - s * t)) *
            Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) -
          (1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (a (x - s * t)) ^ 2 *
            spatialConvolution G (fun y => starRingEnd ℂ (a y)) (x - s * t) *
            (Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) ^ 2 *
              Complex.exp (-Complex.I * ((Ω * t : ℝ) : ℂ))) := by ring
      _ = travellingWaveProfileRHS G γ α a (x - s * t) *
            Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by
          rw [hexp_sq]; unfold travellingWaveProfileRHS; ring
  constructor
  · intro hsol x
    have h0 := hsol x 0
    rw [hrhs_rel] at h0
    simp only [mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h0
    have hexp_deriv : HasDerivAt (fun τ : ℝ => Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)))
        (-Complex.I * (Ω : ℂ)) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ => -Complex.I * ((Ω * τ : ℝ) : ℂ))
          (-Complex.I * (Ω : ℂ)) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ => ((Ω * τ : ℝ) : ℂ)) (Ω : ℂ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Ω).ofReal_comp
        simpa using h1.const_mul (-Complex.I)
      simpa using hlin.cexp
    have hprod := h0.mul hexp_deriv
    change HasDerivAt (fun τ => travellingWaveAnsatz a s Ω x τ *
        Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ))) _ 0 at hprod
    have hfn_eq : (fun τ => travellingWaveAnsatz a s Ω x τ *
        Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ))) = fun τ => a (x - s * τ) := by
      ext τ
      dsimp only [travellingWaveAnsatz]
      rw [mul_assoc, ← Complex.exp_add]
      have harg : Complex.I * ((Ω * τ : ℝ) : ℂ) + -Complex.I * ((Ω * τ : ℝ) : ℂ) = 0 := by ring
      rw [harg, Complex.exp_zero, mul_one]
    rw [hfn_eq] at hprod
    have hlin_u : HasDerivAt (fun u : ℝ => (x - u) / s) (-1 / s) x := by
      simpa using (((hasDerivAt_id x).const_sub x).div_const s)
    have hprod0 : HasDerivAt (fun τ => a (x - s * τ))
        (travellingWaveProfileRHS G γ α a x *
          Complex.exp (-Complex.I * (((Ω * 0 : ℝ) : ℂ))) +
          travellingWaveAnsatz a s Ω x 0 * (-Complex.I * (Ω : ℂ))) ((x - x) / s) := by
      simpa [sub_self, zero_div] using hprod
    have hcomp := hprod0.scomp x hlin_u
    have hcomp_fn : ((fun τ => a (x - s * τ)) ∘ fun u => (x - u) / s) = a := by
      ext u
      dsimp only [Function.comp_def]
      rw [mul_div_cancel₀ _ hs, sub_sub_cancel]
    rw [hcomp_fn] at hcomp
    refine ⟨((-1 / s : ℝ) : ℂ) * (travellingWaveProfileRHS G γ α a x *
        Complex.exp (-Complex.I * (((Ω * 0 : ℝ) : ℂ))) +
        travellingWaveAnsatz a s Ω x 0 * (-Complex.I * (Ω : ℂ))),
      hcomp, ?_⟩
    simp only [mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      travellingWaveAnsatz]
    push_cast
    field_simp [hs]
    ring
  · intro hprof x t
    rw [hrhs_rel]
    obtain ⟨a', ha'_deriv, ha'_eq⟩ := hprof (x - s * t)
    have hinner : HasDerivAt (fun τ : ℝ => x - s * τ) (-s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_sub x
    have ha_comp : HasDerivAt (fun τ => a (x - s * τ)) (a' * (-s : ℂ)) t :=
      (ha'_deriv.scomp t hinner).congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
    have hexp_deriv : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.I * ((Ω * τ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * (Complex.I * (Ω : ℂ))) t := by
      have hlin : HasDerivAt (fun τ : ℝ => Complex.I * ((Ω * τ : ℝ) : ℂ))
          (Complex.I * (Ω : ℂ)) t := by
        have h1 : HasDerivAt (fun τ : ℝ => ((Ω * τ : ℝ) : ℂ)) (Ω : ℂ) t := by
          simpa using ((hasDerivAt_id t).const_mul Ω).ofReal_comp
        simpa using h1.const_mul Complex.I
      exact hlin.cexp
    refine (ha_comp.mul hexp_deriv).congr_deriv ?_
    calc a' * (-s : ℂ) * Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) +
          a (x - s * t) * (Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) * (Complex.I * (Ω : ℂ)))
        = (Complex.I * (Ω : ℂ) * a (x - s * t) - (s : ℂ) * a') *
            Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by ring
      _ = travellingWaveProfileRHS G γ α a (x - s * t) *
            Complex.exp (Complex.I * ((Ω * t : ℝ) : ℂ)) := by rw [ha'_eq]

private lemma riccatiRHS_eq (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    riccatiRHS c₀ c₁ c₂ t z = c₀ t + c₁ t * z + c₂ t * z ^ 2 :=
  rfl

/-- For `s ≠ 0`, the travelling-wave profile equation is equivalent to the complex Riccati
equation `a' = w(x) + ζ a - w̄(x) a^2` with `ζ = (γ + i Ω) / s` and
`w(x) = -(1 / (2 s)) e^{-iα} (𝒢 a)(x)`. -/
theorem isTravellingWaveProfileEq_iff_riccati (G : ℝ → ℝ) {γ α s Ω : ℝ} (hs : s ≠ 0)
    (a : ℝ → ℂ) :
    IsTravellingWaveProfileEq G γ α s Ω a ↔
      IsComplexRiccatiSol
        (fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
          spatialConvolution G a x)
        (fun _ => ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ))
        (fun x => -starRingEnd ℂ
          (-(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
            spatialConvolution G a x))
        a := by
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hconj_w : ∀ x : ℝ,
      -starRingEnd ℂ (-(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
        spatialConvolution G a x) =
      (1 / (2 * (s : ℂ))) * Complex.exp (Complex.I * (α : ℂ)) *
        spatialConvolution G (fun y => starRingEnd ℂ (a y)) x := by
    intro x
    rw [map_mul, map_mul, map_neg, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
      ← Complex.exp_conj, starRingEnd_spatialConvolution]
    have harg : starRingEnd ℂ (-Complex.I * (α : ℂ)) = Complex.I * (α : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [harg]
    ring
  constructor
  · intro hprof x
    obtain ⟨a', ha', heq⟩ := hprof x
    refine ha'.congr_deriv ?_
    rw [riccatiRHS_eq, hconj_w]
    dsimp only [travellingWaveProfileRHS] at heq
    rw [neg_mul Complex.I (α : ℂ)] at heq
    have hmul : -(s : ℂ) * a' =
        -(s : ℂ) * (-(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
          spatialConvolution G a x +
          (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)) * a x +
          (1 / (2 * (s : ℂ))) * Complex.exp (Complex.I * (α : ℂ)) *
            spatialConvolution G (fun y => starRingEnd ℂ (a y)) x * a x ^ 2) := by
      field_simp [hs_c]
      linear_combination 2 * heq
    exact mul_left_cancel₀ (neg_ne_zero.mpr hs_c) hmul
  · intro hric x
    refine ⟨_, hric x, ?_⟩
    rw [riccatiRHS_eq, hconj_w]
    dsimp only [travellingWaveProfileRHS]
    field_simp [hs_c]
    ring

/-! ### Riccati Solution Operator `𝒰(w, ζ)` -/

/-- Exact boundary real-part identity `(w̄(x) z + ζ - w̄(x) z).re = ζ.re` on the unit circle. -/
theorem travellingRiccati_boundary_re (w : ℝ → ℂ) (ζ : ℂ) (x : ℝ) (z : Circle) :
    (starRingEnd ℂ (w x) * (z : ℂ) + ζ + (-starRingEnd ℂ (w x)) * (z : ℂ)).re = ζ.re := by
  have halg : starRingEnd ℂ (w x) * (z : ℂ) + ζ + (-starRingEnd ℂ (w x)) * (z : ℂ) = ζ := by ring
  rw [halg]

/-- Whenever `w` is continuous and `2π`-periodic and `Re ζ ≠ 0`, the complex Riccati equation
`a' = w(x) + ζ a - w̄(x) a^2` has a unique `2π`-periodic solution lying entirely in `𝔻`. -/
theorem existsUnique_periodic_disc_riccati_sol {w : ℝ → ℂ} (hw : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    ∃ a : ℝ → ℂ,
      IsComplexRiccatiSol w (fun _ => ζ) (fun x => -starRingEnd ℂ (w x)) a ∧
      Function.Periodic a (2 * Real.pi) ∧
      (∀ x : ℝ, ‖a x‖ < 1) ∧
      ∀ b : ℝ → ℂ, IsComplexRiccatiSol w (fun _ => ζ) (fun x => -starRingEnd ℂ (w x)) b →
        Function.Periodic b (2 * Real.pi) → ‖b 0‖ ≤ 1 → b = a := by
  have hc₂ : Continuous fun x => -starRingEnd ℂ (w x) := (continuous_star.comp hw).neg
  have hp₂ : Function.Periodic (fun x => -starRingEnd ℂ (w x)) (2 * Real.pi) := fun x => by
    dsimp only; rw [hw_per x]
  rcases lt_or_gt_of_ne hζ with hneg | hpos
  · have hstrict : IsStrictRiccatiDiscInwardOn w (fun _ => ζ)
        (fun x => -starRingEnd ℂ (w x)) (Icc 0 (2 * Real.pi)) := fun x _ z => by
      rw [travellingRiccati_boundary_re]; exact hneg
    obtain ⟨_, _, z_s, _, _, _, ⟨a, ha_sol, ha_per, ha_lt, _, ha_uniq⟩, _⟩ :=
      proposition_sln hw continuous_const hc₂ hw_per (fun _ => rfl) hp₂ hstrict
    exact ⟨a, ha_sol, ha_per, ha_lt, ha_uniq⟩
  · have hout : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ z : Circle,
        0 < (starRingEnd ℂ (w x) * (z : ℂ) + ζ + (-starRingEnd ℂ (w x)) * (z : ℂ)).re :=
      fun x _ z => by rw [travellingRiccati_boundary_re]; exact hpos
    obtain ⟨_, _, z_u, _, _, _, ⟨a, ha_sol, ha_per, ha_lt, _, ha_uniq⟩, _⟩ :=
      remark_minus hw continuous_const hc₂ hw_per (fun _ => rfl) hp₂ hout
    exact ⟨a, ha_sol, ha_per, ha_lt, ha_uniq⟩

/-- Solution operator `𝒰(w, ζ)` returning the unique `2π`-periodic solution in `𝔻` of
`a' = w(x) + ζ a - w̄(x) a^2` when `w` is continuous `2π`-periodic and `Re ζ ≠ 0` (and `0`
otherwise). -/
def riccatiSolutionOperator (w : ℝ → ℂ) (ζ : ℂ) : ℝ → ℂ := by
  classical
  exact if h : Continuous w ∧ Function.Periodic w (2 * Real.pi) ∧ ζ.re ≠ 0 then
    Classical.choose (existsUnique_periodic_disc_riccati_sol h.1 h.2.1 h.2.2)
  else 0

/-- Specification theorem for `riccatiSolutionOperator` when `w` is continuous `2π`-periodic and
`Re ζ ≠ 0`. -/
theorem riccatiSolutionOperator_spec {w : ℝ → ℂ} (hw : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    let a := riccatiSolutionOperator w ζ
    IsComplexRiccatiSol w (fun _ => ζ) (fun x => -starRingEnd ℂ (w x)) a ∧
    Function.Periodic a (2 * Real.pi) ∧
    (∀ x : ℝ, ‖a x‖ < 1) ∧
    ∀ b : ℝ → ℂ, IsComplexRiccatiSol w (fun _ => ζ) (fun x => -starRingEnd ℂ (w x)) b →
      Function.Periodic b (2 * Real.pi) → ‖b 0‖ ≤ 1 → b = a := by
  have h : Continuous w ∧ Function.Periodic w (2 * Real.pi) ∧ ζ.re ≠ 0 := ⟨hw, hw_per, hζ⟩
  have heq : riccatiSolutionOperator w ζ =
      Classical.choose (existsUnique_periodic_disc_riccati_sol hw hw_per hζ) := by
    rw [riccatiSolutionOperator]
    split_ifs with h1
    · rfl
    · exact (h1 h).elim
  rw [heq]
  exact Classical.choose_spec (existsUnique_periodic_disc_riccati_sol hw hw_per hζ)

/-- Any `2π`-periodic Riccati solution `b` with `‖b 0‖ ≤ 1` equals `riccatiSolutionOperator w ζ`. -/
theorem riccatiSolutionOperator_eq_of_sol {w b : ℝ → ℂ} (hw : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) {ζ : ℂ} (hζ : ζ.re ≠ 0)
    (hb_sol : IsComplexRiccatiSol w (fun _ => ζ) (fun x => -starRingEnd ℂ (w x)) b)
    (hb_per : Function.Periodic b (2 * Real.pi)) (hb0 : ‖b 0‖ ≤ 1) :
    riccatiSolutionOperator w ζ = b :=
  ((riccatiSolutionOperator_spec hw hw_per hζ).2.2.2 b hb_sol hb_per hb0).symm

private lemma zeta_re_ne_zero {γ Ω s : ℝ} (hs : s ≠ 0) (hγ : γ ≠ 0) :
    (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)).re ≠ 0 := by
  have hre : (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)).re = γ / s := by
    have hsplit : ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ) =
        ((γ / s : ℝ) : ℂ) + Complex.I * ((Ω / s : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    simp
  rw [hre]
  exact div_ne_zero hγ hs

/-! ### Self-Consistency Equation, Equivalence, Symmetries, and Pinning -/

/-- Self-consistency equation `-2 s e^{iα} w = 𝒢 𝒰(w, (γ + i Ω) / s)` for travelling waves. -/
def SelfConsistentTravellingWave (G : ℝ → ℝ) (γ α s Ω : ℝ) (w : ℝ → ℂ) : Prop :=
  Continuous w ∧ Function.Periodic w (2 * Real.pi) ∧ s ≠ 0 ∧ γ ≠ 0 ∧
  ∀ x : ℝ, -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w x =
    spatialConvolution G
      (riccatiSolutionOperator w (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ))) x

/-- Every solution of the self-consistency equation yields a `2π`-periodic travelling wave
solution of the nonlocal Ott–Antonsen equation inside `𝔻`. -/
theorem selfConsistentTravellingWave_travellingWave {G : ℝ → ℝ}
    (hG : Function.Periodic G (2 * Real.pi)) {γ α s Ω : ℝ} {w : ℝ → ℂ}
    (hsc : SelfConsistentTravellingWave G γ α s Ω w) :
    let a := riccatiSolutionOperator w (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ))
    Continuous a ∧ Function.Periodic a (2 * Real.pi) ∧ (∀ x : ℝ, ‖a x‖ < 1) ∧
      IsNonlocalOASol G γ α (travellingWaveAnsatz a s Ω) := by
  rcases hsc with ⟨hw, hw_per, hs, hγ, heq⟩
  set ζ : ℂ := ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)
  have hζ : ζ.re ≠ 0 := zeta_re_ne_zero hs hγ
  obtain ⟨ha_sol, ha_per, ha_lt, _⟩ := riccatiSolutionOperator_spec hw hw_per hζ
  have ha_cont : Continuous (riccatiSolutionOperator w ζ) :=
    continuous_iff_continuousAt.mpr fun x => (ha_sol x).differentiableAt.continuousAt
  have hw_eq : w = fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
      spatialConvolution G (riccatiSolutionOperator w ζ) x := by
    ext x
    have hx := heq x
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hexp_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_inv : Complex.exp (-Complex.I * (α : ℂ)) *
        Complex.exp (Complex.I * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (α : ℂ) + Complex.I * (α : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc w x = -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
            (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w x) := by
          have h1 : -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
              (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w x) =
              (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) * w x := by
            field_simp [hs_c]
          rw [h1, hexp_inv, one_mul]
      _ = -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
            spatialConvolution G (riccatiSolutionOperator w ζ) x := by rw [hx]
  have ha_sol' : IsComplexRiccatiSol
      (fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
        spatialConvolution G (riccatiSolutionOperator w ζ) x)
      (fun _ => ζ)
      (fun x => -starRingEnd ℂ
        (-(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
          spatialConvolution G (riccatiSolutionOperator w ζ) x))
      (riccatiSolutionOperator w ζ) := by
    intro x
    have h1 := ha_sol x
    have hwx := congrFun hw_eq x
    simp only [riccatiRHS_eq] at h1 ⊢
    rw [← hwx]
    exact h1
  refine ⟨ha_cont, ha_per, ha_lt, ?_⟩
  exact (isNonlocalOASol_travellingWaveAnsatz_iff hG ha_per hs γ α Ω).mpr
    ((isTravellingWaveProfileEq_iff_riccati G hs _).mpr ha_sol')

/-- Conversely, every `2π`-periodic travelling-wave solution of the nonlocal Ott–Antonsen
equation inside `𝔻` (for `s ≠ 0`, `γ ≠ 0`, and continuous `G`) induces a solution of the
self-consistency equation. -/
theorem travellingWave_selfConsistent {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG_per : Function.Periodic G (2 * Real.pi)) {a : ℝ → ℂ}
    (ha_per : Function.Periodic a (2 * Real.pi)) (ha_lt : ∀ x : ℝ, ‖a x‖ < 1)
    {γ α s Ω : ℝ} (hs : s ≠ 0) (hγ : γ ≠ 0)
    (hsol : IsNonlocalOASol G γ α (travellingWaveAnsatz a s Ω)) :
    let w := fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
      spatialConvolution G a x
    SelfConsistentTravellingWave G γ α s Ω w ∧
      riccatiSolutionOperator w (((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)) = a := by
  have hprof := (isNonlocalOASol_travellingWaveAnsatz_iff hG_per ha_per hs γ α Ω).mp hsol
  have hric := (isTravellingWaveProfileEq_iff_riccati G hs a).mp hprof
  have ha_cont : Continuous a :=
    continuous_iff_continuousAt.mpr fun x => (hric x).differentiableAt.continuousAt
  have hconv_cont : Continuous (spatialConvolution G a) := by
    unfold spatialConvolution
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => (G (x - y) : ℂ) * a y) ?_ (-Real.pi) Real.pi
    exact (Complex.continuous_ofReal.comp
      (hG_cont.comp (continuous_fst.sub continuous_snd))).mul (ha_cont.comp continuous_snd)
  have hconv_per : Function.Periodic (spatialConvolution G a) (2 * Real.pi) := fun x => by
    dsimp only [spatialConvolution]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hsub : x + 2 * Real.pi - y = (x - y) + 2 * Real.pi := by ring
    rw [hsub, hG_per (x - y)]
  set w : ℝ → ℂ := fun x => -(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) *
    spatialConvolution G a x
  have hw_cont : Continuous w := continuous_const.mul hconv_cont
  have hw_per : Function.Periodic w (2 * Real.pi) := fun x => by
    dsimp only [w]; rw [hconv_per x]
  set ζ : ℂ := ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)
  have hζ : ζ.re ≠ 0 := zeta_re_ne_zero hs hγ
  have hu_eq : riccatiSolutionOperator w ζ = a :=
    riccatiSolutionOperator_eq_of_sol hw_cont hw_per hζ hric ha_per (ha_lt 0).le
  refine ⟨⟨hw_cont, hw_per, hs, hγ, fun x => ?_⟩, hu_eq⟩
  rw [hu_eq]
  dsimp only [w]
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hexp_mul : Complex.exp (Complex.I * (α : ℂ)) *
      Complex.exp (-Complex.I * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (α : ℂ) + -Complex.I * (α : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
        (-(1 / (2 * (s : ℂ))) * Complex.exp (-Complex.I * (α : ℂ)) * spatialConvolution G a x)
      = (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α : ℂ))) *
          spatialConvolution G a x := by field_simp [hs_c]
    _ = spatialConvolution G a x := by rw [hexp_mul, one_mul]

/-- Translation and complex-phase rotation equivariance of `riccatiSolutionOperator`. -/
theorem riccatiSolutionOperator_translate_rotate {w : ℝ → ℂ} (hw : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) {ζ : ℂ} (hζ : ζ.re ≠ 0) (ξ φ : ℝ) :
    riccatiSolutionOperator (fun x => w (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) ζ =
      fun x => riccatiSolutionOperator w ζ (x - ξ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  obtain ⟨ha_sol, ha_per, ha_lt, _⟩ := riccatiSolutionOperator_spec hw hw_per hζ
  set a := riccatiSolutionOperator w ζ
  let w' : ℝ → ℂ := fun x => w (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))
  let b : ℝ → ℂ := fun x => a (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))
  have hw'_cont : Continuous w' :=
    (hw.comp (continuous_id.sub continuous_const)).mul continuous_const
  have hw'_per : Function.Periodic w' (2 * Real.pi) := fun x => by
    dsimp only [w']
    have hsub : x + 2 * Real.pi - ξ = (x - ξ) + 2 * Real.pi := by ring
    rw [hsub, hw_per (x - ξ)]
  have hb_per : Function.Periodic b (2 * Real.pi) := fun x => by
    dsimp only [b]
    have hsub : x + 2 * Real.pi - ξ = (x - ξ) + 2 * Real.pi := by ring
    rw [hsub, ha_per (x - ξ)]
  have hb0 : ‖b 0‖ ≤ 1 := by
    dsimp only [b]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (ha_lt (0 - ξ)).le
  have hb_sol : IsComplexRiccatiSol w' (fun _ => ζ) (fun x => -starRingEnd ℂ (w' x)) b := by
    intro x
    have hshift : HasDerivAt (fun s => a (s - ξ)) (riccatiRHS w (fun _ => ζ)
        (fun s => -starRingEnd ℂ (w s)) (x - ξ) (a (x - ξ))) x := by
      simpa [Function.comp_def] using (ha_sol (x - ξ)).scomp x ((hasDerivAt_id x).sub_const ξ)
    refine (hshift.mul_const (Complex.exp (Complex.I * (φ : ℂ)))).congr_deriv ?_
    rw [riccatiRHS_eq, riccatiRHS_eq]
    dsimp only [w', b]
    rw [map_mul, ← Complex.exp_conj]
    have hexp_conj : starRingEnd ℂ (Complex.I * (φ : ℂ)) = -(Complex.I * (φ : ℂ)) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hexp_cancel : Complex.exp (-(Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp_inv : Complex.exp (-(Complex.I * (φ : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ)) ^ 2 = Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [sq, ← mul_assoc, hexp_cancel, one_mul]
    rw [hexp_conj]
    calc (w (x - ξ) + ζ * a (x - ξ) + -starRingEnd ℂ (w (x - ξ)) * a (x - ξ) ^ 2) *
          Complex.exp (Complex.I * (φ : ℂ))
        = w (x - ξ) * Complex.exp (Complex.I * (φ : ℂ)) +
            ζ * (a (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) -
            starRingEnd ℂ (w (x - ξ)) * a (x - ξ) ^ 2 *
              (Complex.exp (-(Complex.I * (φ : ℂ))) *
                Complex.exp (Complex.I * (φ : ℂ)) ^ 2) := by rw [hexp_inv]; ring
      _ = w (x - ξ) * Complex.exp (Complex.I * (φ : ℂ)) +
            ζ * (a (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) +
            -(starRingEnd ℂ (w (x - ξ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) *
              (a (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 := by ring
  change riccatiSolutionOperator w' ζ = b
  exact riccatiSolutionOperator_eq_of_sol hw'_cont hw'_per hζ hb_sol hb_per hb0

/-- Continuous translation and phase-rotation symmetry of the self-consistency equation. -/
theorem selfConsistentTravellingWave_translate_rotate {G : ℝ → ℝ}
    (hG : Function.Periodic G (2 * Real.pi)) {γ α s Ω : ℝ} {w₀ : ℝ → ℂ}
    (hsc : SelfConsistentTravellingWave G γ α s Ω w₀) (ξ φ : ℝ) :
    SelfConsistentTravellingWave G γ α s Ω
      (fun x => w₀ (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  rcases hsc with ⟨hw₀, hw₀_per, hs, hγ, heq⟩
  set ζ : ℂ := ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)
  have hζ : ζ.re ≠ 0 := zeta_re_ne_zero hs hγ
  have ha_per : Function.Periodic (riccatiSolutionOperator w₀ ζ) (2 * Real.pi) :=
    (riccatiSolutionOperator_spec hw₀ hw₀_per hζ).2.1
  refine ⟨(hw₀.comp (continuous_id.sub continuous_const)).mul continuous_const,
    fun x => by
      dsimp only
      have hsub : x + 2 * Real.pi - ξ = (x - ξ) + 2 * Real.pi := by ring
      rw [hsub, hw₀_per (x - ξ)],
    hs, hγ, fun x => ?_⟩
  rw [riccatiSolutionOperator_translate_rotate hw₀ hw₀_per hζ ξ φ,
    spatialConvolution_mul_const, spatialConvolution_translate hG ha_per, ← heq (x - ξ)]
  ring

/-- First pinning condition `Im(∫_{-π}^{π} w(x) dx) = 0`. -/
def SatisfiesPinningOne (w : ℝ → ℂ) : Prop :=
  (∫ x in (-Real.pi)..Real.pi, w x).im = 0

/-- Second pinning condition `Im(∫_{-π}^{π} w(x) e^{-ix} dx) = 0`. -/
def SatisfiesPinningTwo (w : ℝ → ℂ) : Prop :=
  (∫ x in (-Real.pi)..Real.pi, w x * Complex.exp (-Complex.I * (x : ℂ))).im = 0

/-! ### Trigonometric Coupling, Finite-Rank Reduction, and Three-Equation System -/

/-- Trigonometric coupling kernel `G(x) = (1 / (2π)) (1 + A cos x + B sin x)`. -/
def trigCouplingKernel (A B x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + A * Real.cos x + B * Real.sin x)

/-- Complex exponential expansion of `trigCouplingKernel`. -/
theorem trigCouplingKernel_eq_exp (A B x : ℝ) :
    (trigCouplingKernel A B x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        (1 + (((A : ℂ) - (B : ℂ) * Complex.I) / 2) * Complex.exp (Complex.I * (x : ℂ)) +
          (((A : ℂ) + (B : ℂ) * Complex.I) / 2) * Complex.exp (-Complex.I * (x : ℂ))) := by
  dsimp only [trigCouplingKernel]
  push_cast
  have he1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
  have he2 : -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) := by ring
  have hcos : Complex.cos (x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) / 2 := by
    rw [Complex.cos, he1, he2]
  have hsin : Complex.sin (x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) -
        Complex.exp (-Complex.I * (x : ℂ))) / (2 * Complex.I) := by
    rw [Complex.sin, he1, he2]
    generalize Complex.exp (Complex.I * (x : ℂ)) = e₁
    generalize Complex.exp (-Complex.I * (x : ℂ)) = e₂
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hI2 : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
    field_simp [hI]
    linear_combination (e₂ - e₁) * hI2
  rw [hcos, hsin]
  generalize Complex.exp (Complex.I * (x : ℂ)) = e₁
  generalize Complex.exp (-Complex.I * (x : ℂ)) = e₂
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  linear_combination ((B : ℂ) * (e₁ - e₂)) * Complex.I_sq

/-- Normalized `L^2([-π, π])` inner product `⟨φ, ψ⟩ = (1 / (2π)) ∫_{-π}^{π} φ(x) ψ̄(x) dx`. -/
def periodicL2Inner (φ ψ : ℝ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ x in (-Real.pi)..Real.pi, φ x * starRingEnd ℂ (ψ x)

/-- First Fourier mode `ψ₁(x) = 1`. -/
def trigModeOne (_ : ℝ) : ℂ := 1

/-- Second Fourier mode `ψ₂(x) = e^{i x}`. -/
def trigModeTwo (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

/-- Third Fourier mode `ψ₃(x) = e^{-i x}`. -/
def trigModeThree (x : ℝ) : ℂ := Complex.exp (-Complex.I * (x : ℂ))

/-- Three-mode trigonometric ansatz `w(x) = w₀ + w₁ e^{i x} + w₂ e^{-i x}`. -/
def threeModeAnsatz (w₀ w₁ w₂ : ℂ) (x : ℝ) : ℂ :=
  w₀ + w₁ * Complex.exp (Complex.I * (x : ℂ)) + w₂ * Complex.exp (-Complex.I * (x : ℂ))

private lemma integral_exp_int_mul_I_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * Complex.I * (x : ℂ)) = 0 := by
  have hnI : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  let F : ℝ → ℂ := fun x => Complex.exp ((n : ℂ) * Complex.I * (x : ℂ)) / ((n : ℂ) * Complex.I)
  have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt F (Complex.exp ((n : ℂ) * Complex.I * (x : ℂ))) x := fun x _ => by
    have hlin : HasDerivAt (fun t : ℝ => (n : ℂ) * Complex.I * (t : ℂ))
        ((n : ℂ) * Complex.I) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      simpa using h1.const_mul ((n : ℂ) * Complex.I)
    have hexp := hlin.cexp.div_const ((n : ℂ) * Complex.I)
    refine hexp.congr_deriv ?_
    field_simp [hnI]
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp ((n : ℂ) * Complex.I * (x : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [← sub_div, div_eq_zero_iff]
  left
  rw [sub_eq_zero]
  push_cast
  have h1 : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) =
      Complex.exp ((n : ℂ) * Complex.I * -(Real.pi : ℂ) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    congr 1; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodicL2Inner_trig_ortho :
    periodicL2Inner trigModeOne trigModeOne = 1 ∧
    periodicL2Inner trigModeTwo trigModeTwo = 1 ∧
    periodicL2Inner trigModeThree trigModeThree = 1 ∧
    periodicL2Inner trigModeOne trigModeTwo = 0 ∧
    periodicL2Inner trigModeOne trigModeThree = 0 ∧
    periodicL2Inner trigModeTwo trigModeOne = 0 ∧
    periodicL2Inner trigModeTwo trigModeThree = 0 ∧
    periodicL2Inner trigModeThree trigModeOne = 0 ∧
    periodicL2Inner trigModeThree trigModeTwo = 0 := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have h11 : periodicL2Inner trigModeOne trigModeOne = 1 := by
    dsimp only [periodicL2Inner, trigModeOne]
    simp only [map_one, mul_one, intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    have hsub : ((Real.pi : ℂ) - (-Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by ring
    rw [hsub]
    field_simp [h2pi]
  have h22 : periodicL2Inner trigModeTwo trigModeTwo = 1 := by
    have heq : (fun x => trigModeTwo x * starRingEnd ℂ (trigModeTwo x)) =
        fun x => trigModeOne x * starRingEnd ℂ (trigModeOne x) := by
      ext x
      dsimp only [trigModeTwo, trigModeOne]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (x : ℂ) + starRingEnd ℂ (Complex.I * (x : ℂ)) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero, map_one, mul_one]
    dsimp only [periodicL2Inner] at h11 ⊢
    rw [heq]; exact h11
  have h33 : periodicL2Inner trigModeThree trigModeThree = 1 := by
    have heq : (fun x => trigModeThree x * starRingEnd ℂ (trigModeThree x)) =
        fun x => trigModeOne x * starRingEnd ℂ (trigModeOne x) := by
      ext x
      dsimp only [trigModeThree, trigModeOne]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -Complex.I * (x : ℂ) + starRingEnd ℂ (-Complex.I * (x : ℂ)) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero, map_one, mul_one]
    dsimp only [periodicL2Inner] at h11 ⊢
    rw [heq]; exact h11
  have h12 : periodicL2Inner trigModeOne trigModeTwo = 0 := by
    dsimp only [periodicL2Inner, trigModeOne, trigModeTwo]
    have hfn : (fun x : ℝ => (1 : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) =
        fun x : ℝ => Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x
      rw [one_mul, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  have h13 : periodicL2Inner trigModeOne trigModeThree = 0 := by
    dsimp only [periodicL2Inner, trigModeOne, trigModeThree]
    have hfn : (fun x : ℝ => (1 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ)))) =
        fun x : ℝ => Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x
      rw [one_mul, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  have h21 : periodicL2Inner trigModeTwo trigModeOne = 0 := by
    dsimp only [periodicL2Inner, trigModeTwo, trigModeOne]
    have hfn : (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) * starRingEnd ℂ (1 : ℂ)) =
        fun x : ℝ => Complex.exp (((1 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x; simp
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  have h23 : periodicL2Inner trigModeTwo trigModeThree = 0 := by
    dsimp only [periodicL2Inner, trigModeTwo, trigModeThree]
    have hfn : (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ)))) =
        fun x : ℝ => Complex.exp (((2 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  have h31 : periodicL2Inner trigModeThree trigModeOne = 0 := by
    dsimp only [periodicL2Inner, trigModeThree, trigModeOne]
    have hfn : (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) * starRingEnd ℂ (1 : ℂ)) =
        fun x : ℝ => Complex.exp (((-1 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x; simp
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  have h32 : periodicL2Inner trigModeThree trigModeTwo = 0 := by
    dsimp only [periodicL2Inner, trigModeThree, trigModeTwo]
    have hfn : (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) =
        fun x : ℝ => Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
      ext x
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hfn, integral_exp_int_mul_I_eq_zero (by decide), mul_zero]
  exact ⟨h11, h22, h33, h12, h13, h21, h23, h31, h32⟩

/-- Linear independence of the three trigonometric basis functions `1`, `e^{ix}`, `e^{-ix}`. -/
theorem trigModes_linearIndependent {c₀ c₁ c₂ : ℂ}
    (h : ∀ x : ℝ, threeModeAnsatz c₀ c₁ c₂ x = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨h11, h22, h33, h12, h13, h21, h23, h31, h32⟩ := periodicL2Inner_trig_ortho
  have hproj : ∀ ψ : ℝ → ℂ, Continuous ψ →
      c₀ * periodicL2Inner trigModeOne ψ + c₁ * periodicL2Inner trigModeTwo ψ +
        c₂ * periodicL2Inner trigModeThree ψ = 0 := by
    intro ψ hψ
    have hint1 : IntervalIntegrable (fun x => trigModeOne x * starRingEnd ℂ (ψ x))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (continuous_star.comp hψ)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x => trigModeTwo x * starRingEnd ℂ (ψ x))
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_star.comp hψ)).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun x => trigModeThree x * starRingEnd ℂ (ψ x))
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_star.comp hψ)).intervalIntegrable _ _
    have hzero : periodicL2Inner (threeModeAnsatz c₀ c₁ c₂) ψ = 0 := by
      dsimp only [periodicL2Inner]
      simp [h]
    have hlin : periodicL2Inner (threeModeAnsatz c₀ c₁ c₂) ψ =
        c₀ * periodicL2Inner trigModeOne ψ + c₁ * periodicL2Inner trigModeTwo ψ +
          c₂ * periodicL2Inner trigModeThree ψ := by
      unfold trigModeOne at hint1
      unfold trigModeTwo at hint2
      unfold trigModeThree at hint3
      unfold periodicL2Inner threeModeAnsatz trigModeOne trigModeTwo trigModeThree
      have hfn : (fun x : ℝ => (c₀ + c₁ * Complex.exp (Complex.I * (x : ℂ)) +
          c₂ * Complex.exp (-Complex.I * (x : ℂ))) * starRingEnd ℂ (ψ x)) =
          fun x : ℝ => c₀ * (1 * starRingEnd ℂ (ψ x)) +
            c₁ * (Complex.exp (Complex.I * (x : ℂ)) * starRingEnd ℂ (ψ x)) +
            c₂ * (Complex.exp (-Complex.I * (x : ℂ)) * starRingEnd ℂ (ψ x)) := funext fun x => by
        ring
      rw [hfn, intervalIntegral.integral_add (hint1.const_mul c₀ |>.add (hint2.const_mul c₁))
        (hint3.const_mul c₂), intervalIntegral.integral_add (hint1.const_mul c₀)
        (hint2.const_mul c₁)]
      simp only [intervalIntegral.integral_const_mul]
      ring
    rw [← hlin, hzero]
  have hc₀ := hproj trigModeOne continuous_const
  have hc₁ := hproj trigModeTwo
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hc₂ := hproj trigModeThree
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [h11, h21, h31] at hc₀
  rw [h12, h22, h32] at hc₁
  rw [h13, h23, h33] at hc₂
  exact ⟨by linear_combination hc₀, by linear_combination hc₁, by linear_combination hc₂⟩

/-- Finite-rank representation `(𝒢 u)(x) = ⟨u, ψ₁⟩ + ((A - B i)/2) ⟨u, ψ₂⟩ e^{ix} +
((A + B i)/2) ⟨u, ψ₃⟩ e^{-ix}` for the trigonometric coupling kernel. -/
theorem spatialConvolution_trigCouplingKernel (A B : ℝ) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume (-Real.pi) Real.pi) (x : ℝ) :
    spatialConvolution (trigCouplingKernel A B) u x =
      periodicL2Inner u trigModeOne * trigModeOne x +
        (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner u trigModeTwo * trigModeTwo x +
        (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner u trigModeThree * trigModeThree x := by
  let α₁ : ℂ := (1 / (2 * (Real.pi : ℂ))) * trigModeOne x
  let α₂ : ℂ := (1 / (2 * (Real.pi : ℂ))) * (((A : ℂ) - (B : ℂ) * Complex.I) / 2) * trigModeTwo x
  let α₃ : ℂ := (1 / (2 * (Real.pi : ℂ))) * (((A : ℂ) + (B : ℂ) * Complex.I) / 2) * trigModeThree x
  have h1 : IntervalIntegrable (fun y => u y * starRingEnd ℂ (trigModeOne y))
      volume (-Real.pi) Real.pi := by
    simpa [trigModeOne] using hu
  have h2 : IntervalIntegrable (fun y => u y * starRingEnd ℂ (trigModeTwo y))
      volume (-Real.pi) Real.pi :=
    hu.mul_continuousOn
      ((continuous_star.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
  have h3 : IntervalIntegrable (fun y => u y * starRingEnd ℂ (trigModeThree y))
      volume (-Real.pi) Real.pi :=
    hu.mul_continuousOn
      ((continuous_star.comp (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn)
  have hker : (fun y => (trigCouplingKernel A B (x - y) : ℂ) * u y) =
      fun y => α₁ * (u y * starRingEnd ℂ (trigModeOne y)) +
        α₂ * (u y * starRingEnd ℂ (trigModeTwo y)) +
        α₃ * (u y * starRingEnd ℂ (trigModeThree y)) := by
    ext y
    rw [trigCouplingKernel_eq_exp]
    dsimp only [α₁, α₂, α₃, trigModeOne, trigModeTwo, trigModeThree]
    rw [← Complex.exp_conj, ← Complex.exp_conj]
    have h2' : Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) *
          Complex.exp (starRingEnd ℂ (Complex.I * (y : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; simp [Complex.conj_I, Complex.conj_ofReal]; ring
    have h3' : Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (x : ℂ)) *
          Complex.exp (starRingEnd ℂ (-Complex.I * (y : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; simp [Complex.conj_I, Complex.conj_ofReal]; ring
    rw [h2', h3', map_one]
    ring
  dsimp only [spatialConvolution, periodicL2Inner]
  rw [hker, intervalIntegral.integral_add ((h1.const_mul α₁).add (h2.const_mul α₂))
    (h3.const_mul α₃), intervalIntegral.integral_add (h1.const_mul α₁) (h2.const_mul α₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [α₁, α₂, α₃]
  ring

/-- Every solution `w` of the self-consistency equation with trigonometric coupling kernel has the
three-mode form `w(x) = w₀ + w₁ e^{i x} + w₂ e^{-i x}` with unique coefficients. -/
theorem selfConsistentTravellingWave_exists_threeMode (A B γ α s Ω : ℝ) {w : ℝ → ℂ}
    (hsc : SelfConsistentTravellingWave (trigCouplingKernel A B) γ α s Ω w) :
    ∃! c : ℂ × ℂ × ℂ, w = threeModeAnsatz c.1 c.2.1 c.2.2 := by
  rcases hsc with ⟨hw, hw_per, hs, hγ, heq⟩
  set ζ : ℂ := ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)
  have hζ : ζ.re ≠ 0 := zeta_re_ne_zero hs hγ
  set a := riccatiSolutionOperator w ζ
  have ha_cont : Continuous a := continuous_iff_continuousAt.mpr fun x =>
    ((riccatiSolutionOperator_spec hw hw_per hζ).1 x).differentiableAt.continuousAt
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hexp_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  let κ : ℂ := (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)))⁻¹
  let c₀ : ℂ := κ * periodicL2Inner a trigModeOne
  let c₁ : ℂ := κ * (((A : ℂ) - (B : ℂ) * Complex.I) / 2) * periodicL2Inner a trigModeTwo
  let c₂ : ℂ := κ * (((A : ℂ) + (B : ℂ) * Complex.I) / 2) * periodicL2Inner a trigModeThree
  have hw_eq : w = threeModeAnsatz c₀ c₁ c₂ := by
    ext x
    have hx := heq x
    rw [spatialConvolution_trigCouplingKernel A B (ha_cont.intervalIntegrable _ _) x] at hx
    have hmul := congrArg (κ * ·) hx
    have hκ_ne : -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hs_c) hexp_ne
    rw [← mul_assoc, inv_mul_cancel₀ hκ_ne, one_mul] at hmul
    rw [hmul]
    dsimp only [threeModeAnsatz, c₀, c₁, c₂, trigModeOne, trigModeTwo, trigModeThree]
    ring
  refine ⟨(c₀, c₁, c₂), hw_eq, ?_⟩
  rintro ⟨d₀, d₁, d₂⟩ hd
  have hdiff : ∀ x : ℝ, threeModeAnsatz (d₀ - c₀) (d₁ - c₁) (d₂ - c₂) x = 0 := fun x => by
    have h1 := congrFun (hd.symm.trans hw_eq) x
    dsimp only [threeModeAnsatz] at h1 ⊢
    linear_combination h1
  obtain ⟨h0, h1, h2⟩ := trigModes_linearIndependent hdiff
  ext <;> simp [sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2]

/-- On three-mode functions `w₀ + w₁ e^{ix} + w₂ e^{-ix}`, the two pinning conditions hold if
and only if `w₀.im = 0` and `w₁.im = 0`. -/
theorem threeModeAnsatz_pinning_iff (w₀ w₁ w₂ : ℂ) :
    (SatisfiesPinningOne (threeModeAnsatz w₀ w₁ w₂) ↔ w₀.im = 0) ∧
    (SatisfiesPinningTwo (threeModeAnsatz w₀ w₁ w₂) ↔ w₁.im = 0) := by
  obtain ⟨h11, _, _, _, _, h21, _, h31, _⟩ := periodicL2Inner_trig_ortho
  have hint1 : IntervalIntegrable trigModeOne volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hint2 : IntervalIntegrable trigModeTwo volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hint3 : IntervalIntegrable trigModeThree volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h0_int : ∫ x in (-Real.pi)..Real.pi, threeModeAnsatz w₀ w₁ w₂ x =
      (2 * (Real.pi : ℂ)) * w₀ := by
    have heq : (fun x => threeModeAnsatz w₀ w₁ w₂ x) =
        fun x => w₀ * trigModeOne x + w₁ * trigModeTwo x + w₂ * trigModeThree x :=
      funext fun x => by
        dsimp only [threeModeAnsatz, trigModeOne, trigModeTwo, trigModeThree]; ring
    rw [heq, intervalIntegral.integral_add ((hint1.const_mul w₀).add (hint2.const_mul w₁))
      (hint3.const_mul w₂), intervalIntegral.integral_add (hint1.const_mul w₀)
      (hint2.const_mul w₁), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i1 : ∫ x in (-Real.pi)..Real.pi, trigModeOne x = 2 * (Real.pi : ℂ) := by
      have h := congrArg ((2 * (Real.pi : ℂ)) * ·) h11
      dsimp only [periodicL2Inner, trigModeOne] at h
      simp only [map_one, mul_one] at h
      field_simp [h2pi_ne] at h
      exact h
    have i2 : ∫ x in (-Real.pi)..Real.pi, trigModeTwo x = 0 := by
      have h := congrArg ((2 * (Real.pi : ℂ)) * ·) h21
      dsimp only [periodicL2Inner, trigModeOne] at h
      simp only [map_one, mul_one] at h
      field_simp [h2pi_ne] at h
      simpa using h
    have i3 : ∫ x in (-Real.pi)..Real.pi, trigModeThree x = 0 := by
      have h := congrArg ((2 * (Real.pi : ℂ)) * ·) h31
      dsimp only [periodicL2Inner, trigModeOne] at h
      simp only [map_one, mul_one] at h
      field_simp [h2pi_ne] at h
      simpa using h
    rw [i1, i2, i3]; ring
  have h1_int : ∫ x in (-Real.pi)..Real.pi,
      threeModeAnsatz w₀ w₁ w₂ x * Complex.exp (-Complex.I * (x : ℂ)) =
      (2 * (Real.pi : ℂ)) * w₁ := by
    have heq : (fun x => threeModeAnsatz w₀ w₁ w₂ x * Complex.exp (-Complex.I * (x : ℂ))) =
        fun x => w₀ * trigModeThree x + w₁ * trigModeOne x +
          w₂ * Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := funext fun x => by
      dsimp only [threeModeAnsatz, trigModeOne, trigModeTwo, trigModeThree]
      have h12 : Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have h23 : Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) =
          Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (w₀ + w₁ * Complex.exp (Complex.I * (x : ℂ)) +
            w₂ * Complex.exp (-Complex.I * (x : ℂ))) * Complex.exp (-Complex.I * (x : ℂ))
          = w₀ * Complex.exp (-Complex.I * (x : ℂ)) +
              w₁ * (Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ))) +
              w₂ * (Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ))) := by
            ring
        _ = w₀ * Complex.exp (-Complex.I * (x : ℂ)) + w₁ * 1 +
              w₂ * Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (x : ℂ)) := by rw [h12, h23]
    have hint23 : IntervalIntegrable
        (fun x : ℝ => Complex.exp (((-2 : ℤ) : ℂ) * Complex.I * (x : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_add ((hint3.const_mul w₀).add (hint1.const_mul w₁))
      (hint23.const_mul w₂), intervalIntegral.integral_add (hint3.const_mul w₀)
      (hint1.const_mul w₁), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i1 : ∫ x in (-Real.pi)..Real.pi, trigModeOne x = 2 * (Real.pi : ℂ) := by
      have h := congrArg ((2 * (Real.pi : ℂ)) * ·) h11
      dsimp only [periodicL2Inner, trigModeOne] at h
      simp only [map_one, mul_one] at h
      field_simp [h2pi_ne] at h
      exact h
    have i3 : ∫ x in (-Real.pi)..Real.pi, trigModeThree x = 0 := by
      have h := congrArg ((2 * (Real.pi : ℂ)) * ·) h31
      dsimp only [periodicL2Inner, trigModeOne] at h
      simp only [map_one, mul_one] at h
      field_simp [h2pi_ne] at h
      simpa using h
    rw [i1, i3, integral_exp_int_mul_I_eq_zero (by decide)]; ring
  refine ⟨?_, ?_⟩
  · dsimp only [SatisfiesPinningOne]
    rw [h0_int]
    have him : ((2 * (Real.pi : ℂ)) * w₀).im = (2 * Real.pi) * w₀.im := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
      rw [← hcast, Complex.im_ofReal_mul]
    rw [him, mul_eq_zero, or_iff_right Real.two_pi_pos.ne']
  · dsimp only [SatisfiesPinningTwo]
    rw [h1_int]
    have him : ((2 * (Real.pi : ℂ)) * w₁).im = (2 * Real.pi) * w₁.im := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
      rw [← hcast, Complex.im_ofReal_mul]
    rw [him, mul_eq_zero, or_iff_right Real.two_pi_pos.ne']

private lemma trigCouplingKernel_periodic (A B : ℝ) :
    Function.Periodic (trigCouplingKernel A B) (2 * Real.pi) := fun x => by
  dsimp only [trigCouplingKernel]
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma mul_exp_neg_arg_eq_norm (z : ℂ) :
    z * Complex.exp (-Complex.I * ((Complex.arg z : ℝ) : ℂ)) = (‖z‖ : ℂ) := by
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  calc z * Complex.exp (-Complex.I * ((Complex.arg z : ℝ) : ℂ))
      = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * ((Complex.arg z : ℝ) : ℂ)) := by rw [hpolar]
    _ = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * ((Complex.arg z : ℝ) : ℂ))) := by ring
    _ = (‖z‖ : ℂ) * 1 := by
        congr 1
        rw [← Complex.exp_add]
        have h0 : (Complex.arg z : ℂ) * Complex.I +
            -Complex.I * ((Complex.arg z : ℝ) : ℂ) = 0 := by ring
        rw [h0, Complex.exp_zero]
    _ = (‖z‖ : ℂ) := mul_one _

/-- Every solution of the self-consistency equation with trigonometric coupling can be shifted
and phase-rotated via continuous symmetries into a pinned solution
`w(x) = p + q e^{i x} + w_* e^{-i x}` with `p, q ∈ ℝ`. -/
theorem selfConsistentTravellingWave_exists_pinned_representative (A B γ α s Ω : ℝ) {w₀ : ℝ → ℂ}
    (hsc : SelfConsistentTravellingWave (trigCouplingKernel A B) γ α s Ω w₀) :
    ∃ (ξ φ p q : ℝ) (w_star : ℂ),
      let w := fun x => w₀ (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))
      w = threeModeAnsatz (p : ℂ) (q : ℂ) w_star ∧
      SelfConsistentTravellingWave (trigCouplingKernel A B) γ α s Ω w ∧
      SatisfiesPinningOne w ∧ SatisfiesPinningTwo w := by
  obtain ⟨⟨c₀, c₁, c₂⟩, hw₀_eq, _⟩ :=
    selfConsistentTravellingWave_exists_threeMode A B γ α s Ω hsc
  let φ : ℝ := -Complex.arg c₀
  let u₁ : ℂ := c₁ * Complex.exp (Complex.I * (φ : ℂ))
  let ξ : ℝ := Complex.arg u₁
  let w_star : ℂ := c₂ * Complex.exp (Complex.I * (φ : ℂ)) *
    Complex.exp (Complex.I * (ξ : ℂ))
  have hw_eq : (fun x => w₀ (x - ξ) * Complex.exp (Complex.I * (φ : ℂ))) =
      threeModeAnsatz (‖c₀‖ : ℂ) (‖u₁‖ : ℂ) w_star := by
    ext x
    rw [hw₀_eq]
    dsimp only [threeModeAnsatz]
    have hc₀ : c₀ * Complex.exp (Complex.I * (φ : ℂ)) = (‖c₀‖ : ℂ) := by
      have harg : Complex.I * (φ : ℂ) = -Complex.I * ((Complex.arg c₀ : ℝ) : ℂ) := by
        dsimp only [φ]; push_cast; ring
      rw [harg, mul_exp_neg_arg_eq_norm]
    have hc₁ : c₁ * Complex.exp (Complex.I * ((x - ξ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ : ℂ)) =
        (‖u₁‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
      have hexp1 : Complex.exp (Complex.I * ((x - ξ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (x : ℂ)) *
            Complex.exp (-Complex.I * ((Complex.arg u₁ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [ξ]; push_cast; ring
      calc c₁ * Complex.exp (Complex.I * ((x - ξ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ))
          = (u₁ * Complex.exp (-Complex.I * ((Complex.arg u₁ : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (x : ℂ)) := by
            rw [hexp1]; dsimp only [u₁]; ring
        _ = (‖u₁‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
            rw [mul_exp_neg_arg_eq_norm]
    have hc₂ : c₂ * Complex.exp (-Complex.I * ((x - ξ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ : ℂ)) =
        w_star * Complex.exp (-Complex.I * (x : ℂ)) := by
      have hexp2 : Complex.exp (-Complex.I * ((x - ξ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (ξ : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp2]; dsimp only [w_star]; ring
    calc (c₀ + c₁ * Complex.exp (Complex.I * ((x - ξ : ℝ) : ℂ)) +
          c₂ * Complex.exp (-Complex.I * ((x - ξ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ))
        = c₀ * Complex.exp (Complex.I * (φ : ℂ)) +
            c₁ * Complex.exp (Complex.I * ((x - ξ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ : ℂ)) +
            c₂ * Complex.exp (-Complex.I * ((x - ξ : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (φ : ℂ)) := by ring
      _ = (‖c₀‖ : ℂ) + (‖u₁‖ : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
            w_star * Complex.exp (-Complex.I * (x : ℂ)) := by rw [hc₀, hc₁, hc₂]
  refine ⟨ξ, φ, ‖c₀‖, ‖u₁‖, w_star, hw_eq,
    selfConsistentTravellingWave_translate_rotate (trigCouplingKernel_periodic A B) hsc ξ φ,
    ?_, ?_⟩
  · rw [hw_eq]
    exact (threeModeAnsatz_pinning_iff (‖c₀‖ : ℂ) (‖u₁‖ : ℂ) w_star).1.mpr (Complex.ofReal_im _)
  · rw [hw_eq]
    exact (threeModeAnsatz_pinning_iff (‖c₀‖ : ℂ) (‖u₁‖ : ℂ) w_star).2.mpr (Complex.ofReal_im _)

/-- Equivalence of the self-consistency equation on `w(x) = p + q e^{ix} + w_* e^{-ix}` with
the finite-dimensional three-equation complex system. -/
theorem selfConsistentTravellingWave_threeMode_iff_system (A B γ α : ℝ) {s Ω p q : ℝ}
    (hs : s ≠ 0) (hγ : γ ≠ 0) (w_star : ℂ) :
    let w := threeModeAnsatz (p : ℂ) (q : ℂ) w_star
    let ζ := ((γ : ℂ) + Complex.I * (Ω : ℂ)) / (s : ℂ)
    SelfConsistentTravellingWave (trigCouplingKernel A B) γ α s Ω w ↔
      (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (p : ℂ) =
        periodicL2Inner (riccatiSolutionOperator w ζ) trigModeOne) ∧
      (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (q : ℂ) =
        (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeTwo) ∧
      (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w_star =
        (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeThree) := by
  intro w ζ
  have hw_cont : Continuous w := by
    dsimp only [w, threeModeAnsatz]
    exact (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).add
      (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hw_per : Function.Periodic w (2 * Real.pi) := fun x => by
    dsimp only [w, threeModeAnsatz]
    have h1 : Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    have h2 : -Complex.I * ((x + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (x : ℂ) + (-1 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_one]
  have hζ : ζ.re ≠ 0 := zeta_re_ne_zero hs hγ
  have ha_cont : Continuous (riccatiSolutionOperator w ζ) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((riccatiSolutionOperator_spec hw_cont hw_per hζ).1 x).differentiableAt.continuousAt
  constructor
  · rintro ⟨_, _, _, _, heq⟩
    have hdiff : ∀ x : ℝ, threeModeAnsatz
        (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (p : ℂ) -
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeOne)
        (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (q : ℂ) -
          (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
            periodicL2Inner (riccatiSolutionOperator w ζ) trigModeTwo)
        (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w_star -
          (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
            periodicL2Inner (riccatiSolutionOperator w ζ) trigModeThree) x = 0 := by
      intro x
      have hx := heq x
      rw [spatialConvolution_trigCouplingKernel A B (ha_cont.intervalIntegrable _ _) x] at hx
      change -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          ((p : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
            w_star * Complex.exp (-Complex.I * (x : ℂ))) =
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeOne * 1 +
            (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
              periodicL2Inner (riccatiSolutionOperator w ζ) trigModeTwo *
              Complex.exp (Complex.I * (x : ℂ)) +
            (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
              periodicL2Inner (riccatiSolutionOperator w ζ) trigModeThree *
              Complex.exp (-Complex.I * (x : ℂ)) at hx
      dsimp only [threeModeAnsatz]
      linear_combination hx
    obtain ⟨h1, h2, h3⟩ := trigModes_linearIndependent hdiff
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hw_cont, hw_per, hs, hγ, fun x => ?_⟩
    rw [spatialConvolution_trigCouplingKernel A B (ha_cont.intervalIntegrable _ _) x]
    change -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
        ((p : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
          w_star * Complex.exp (-Complex.I * (x : ℂ))) =
      periodicL2Inner (riccatiSolutionOperator w ζ) trigModeOne * 1 +
        (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeTwo *
          Complex.exp (Complex.I * (x : ℂ)) +
        (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
          periodicL2Inner (riccatiSolutionOperator w ζ) trigModeThree *
          Complex.exp (-Complex.I * (x : ℂ))
    calc -2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          ((p : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (x : ℂ)) +
            w_star * Complex.exp (-Complex.I * (x : ℂ)))
        = (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (p : ℂ)) * 1 +
            (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (q : ℂ)) *
              Complex.exp (Complex.I * (x : ℂ)) +
            (-2 * (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * w_star) *
              Complex.exp (-Complex.I * (x : ℂ)) := by ring
      _ = periodicL2Inner (riccatiSolutionOperator w ζ) trigModeOne * 1 +
            (((A : ℂ) - (B : ℂ) * Complex.I) / 2) *
              periodicL2Inner (riccatiSolutionOperator w ζ) trigModeTwo *
              Complex.exp (Complex.I * (x : ℂ)) +
            (((A : ℂ) + (B : ℂ) * Complex.I) / 2) *
              periodicL2Inner (riccatiSolutionOperator w ζ) trigModeThree *
              Complex.exp (-Complex.I * (x : ℂ)) := by rw [h1, h2, h3]

end

end Papers.arxiv_2206_01481
