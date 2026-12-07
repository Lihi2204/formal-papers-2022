module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_12895.Equations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar NLS to Kundu–Eckhaus Gauge Transformation

Proves the differential gauge identity relating the scalar nonlinear Schrödinger equation to the
scalar Kundu–Eckhaus equation, constructs both the fixed-endpoint gauge phase (`t = 0`) and the
full boundary-flux-corrected gauge phase for `arXiv:2211.12895v2`, and exhibits a plane-wave
counterexample when the `t = 0` probability current is nonzero, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».scalarKunduPhase`, `scalarKunduGauge`: fixed-endpoint scalar gauge
  phase `\theta(t, z) = \alpha \int_0^t |\widehat{p}(\tau, z)|^2 \, d\tau` and transformed field.
* `Papers.«arxiv-2211.12895».scalarKunduFullPhase`, `scalarKunduFullGauge`: boundary-flux-adjusted
  scalar gauge phase and transformed field.
* `Papers.«arxiv-2211.12895».scalar_nls_kundu_gauge_identity`: differential identity relating the
  Kundu–Eckhaus operator on `\widehat{p} e^{-i\theta}` to the NLS operator on `\widehat{p}`.
* `Papers.«arxiv-2211.12895».isScalarKunduEckhausSolution_of_isScalarNLSSolution`: fixed-endpoint
  gauge theorem under vanishing `t = 0` probability current.
* `Papers.«arxiv-2211.12895».isScalarKunduEckhausSolution_fullGauge_of_isScalarNLSSolution`:
  unconditional gauge theorem for `scalarKunduFullGauge`.
* `Papers.«arxiv-2211.12895».scalarKunduGauge_nls_counterexample`: plane-wave counterexample when
  the `t = 0` boundary flux is omitted.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Introduction (`\label{eq.Kundu}` and the unnumbered display following it):
    `scalarKunduPhase`, `scalarKunduGauge`, `scalarKunduFullPhase`, `scalarKunduFullGauge`,
    `scalar_nls_kundu_gauge_identity`, `isScalarKunduEckhausSolution_of_isScalarNLSSolution`,
    `isScalarKunduEckhausSolution_fullGauge_of_isScalarNLSSolution`,
    `scalarKunduGauge_nls_counterexample`.

## Formalization notes

* In `arXiv:2211.12895v2` (Introduction, p. 2, unnumbered display after `\eqref{eq.Kundu}`),
  the gauge phase is written as an indefinite integral `\theta = \alpha \int |p|^2 \, dt`
  without specifying its `z`-dependent integration constant. Fixing the lower limit at `t = 0`
  via `\theta(t, z) = \alpha \int_0^t |\widehat{p}(\tau, z)|^2 \, d\tau` yields
  `\theta_z(t, z) = 2\alpha \mathrm{Im}(\widehat{p}(t, z)\overline{\widehat{p}_t(t, z)}) -
  2\alpha \mathrm{Im}(\widehat{p}(0, z)\overline{\widehat{p}_t(0, z)})`, which solves the
  Kundu–Eckhaus equation if and only if the `t = 0` probability current vanishes
  (`scalarKunduGauge_nls_counterexample` exhibits `\widehat{p}(t, z) = \exp(i(t - z))` for
  `\sigma = 0, \alpha = 1`). Including the `z`-boundary integral
  `2\alpha \int_0^z \mathrm{Im}(\widehat{p}(0, \zeta)\overline{\widehat{p}_t(0, \zeta)}) \, d\zeta`
  (`scalarKunduFullPhase`) yields an unconditional gauge transformation.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex MeasureTheory
open scoped Topology

/-- Gauge phase `θ(t, z) = α ∫₀ᵗ |whp(τ, z)|² dτ` for the scalar Kundu–Eckhaus transformation. -/
noncomputable def scalarKunduPhase (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) : ℝ :=
  α * ∫ τ in (0 : ℝ)..t, Complex.normSq (whp τ z)

theorem scalarKunduPhase_def (α : ℝ) (whp : ℝ → ℝ → ℂ) :
    scalarKunduPhase α whp = fun t z ↦ α * ∫ τ in (0 : ℝ)..t, Complex.normSq (whp τ z) := by rfl

@[simp, grind =]
theorem scalarKunduPhase_apply (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    scalarKunduPhase α whp t z = α * ∫ τ in (0 : ℝ)..t, Complex.normSq (whp τ z) := by rfl

/-- Gauge-transformed scalar field `p(t, z) = whp(t, z) * exp(-i θ(t, z))`. -/
noncomputable def scalarKunduGauge (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) : ℂ :=
  whp t z * Complex.exp (-Complex.I * (scalarKunduPhase α whp t z : ℂ))

theorem scalarKunduGauge_def (α : ℝ) (whp : ℝ → ℝ → ℂ) :
    scalarKunduGauge α whp =
      fun t z ↦ whp t z * Complex.exp (-Complex.I * (scalarKunduPhase α whp t z : ℂ)) := by rfl

@[simp, grind =]
theorem scalarKunduGauge_apply (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    scalarKunduGauge α whp t z =
      whp t z * Complex.exp (-Complex.I * (scalarKunduPhase α whp t z : ℂ)) := by rfl

/-- Full gauge phase including the `z`-boundary flux integral so that `∂_t θ = α |whp|²`
and `∂_z θ = 2 α Im(whp * conj(whp_t))` hold identically for any `C³` NLS solution. -/
noncomputable def scalarKunduFullPhase (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) : ℝ :=
  scalarKunduPhase α whp t z +
    2 * α * ∫ ζ in (0 : ℝ)..z, (whp 0 ζ * star (dt whp 0 ζ)).im

theorem scalarKunduFullPhase_def (α : ℝ) (whp : ℝ → ℝ → ℂ) :
    scalarKunduFullPhase α whp = fun t z ↦
      scalarKunduPhase α whp t z +
        2 * α * ∫ ζ in (0 : ℝ)..z, (whp 0 ζ * star (dt whp 0 ζ)).im := by rfl

@[simp, grind =]
theorem scalarKunduFullPhase_apply (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    scalarKunduFullPhase α whp t z =
      scalarKunduPhase α whp t z +
        2 * α * ∫ ζ in (0 : ℝ)..z, (whp 0 ζ * star (dt whp 0 ζ)).im := by rfl

/-- Full gauge-transformed scalar field `p(t, z) = whp(t, z) * exp(-i θ_full(t, z))`. -/
noncomputable def scalarKunduFullGauge (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) : ℂ :=
  whp t z * Complex.exp (-Complex.I * (scalarKunduFullPhase α whp t z : ℂ))

theorem scalarKunduFullGauge_def (α : ℝ) (whp : ℝ → ℝ → ℂ) :
    scalarKunduFullGauge α whp = fun t z ↦
      whp t z * Complex.exp (-Complex.I * (scalarKunduFullPhase α whp t z : ℂ)) := by rfl

@[simp, grind =]
theorem scalarKunduFullGauge_apply (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    scalarKunduFullGauge α whp t z =
      whp t z * Complex.exp (-Complex.I * (scalarKunduFullPhase α whp t z : ℂ)) := by rfl

private lemma normSq_mul_exp_neg_I (w : ℂ) (r : ℝ) :
    Complex.normSq (w * Complex.exp (-Complex.I * (r : ℂ))) = Complex.normSq w := by
  have h1 : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.normSq_mul, h1, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I]
  ring

/-- Pointwise squared modulus preservation under the fixed-endpoint scalar Kundu–Eckhaus gauge. -/
@[grind =]
theorem normSq_scalarKunduGauge (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    Complex.normSq (scalarKunduGauge α whp t z) = Complex.normSq (whp t z) := by
  rw [scalarKunduGauge_apply]
  exact normSq_mul_exp_neg_I _ _

/-- Pointwise squared modulus preservation under the boundary-flux-adjusted scalar gauge. -/
@[grind =]
theorem normSq_scalarKunduFullGauge (α : ℝ) (whp : ℝ → ℝ → ℂ) (t z : ℝ) :
    Complex.normSq (scalarKunduFullGauge α whp t z) = Complex.normSq (whp t z) := by
  rw [scalarKunduFullGauge_apply]
  exact normSq_mul_exp_neg_I _ _

private lemma contDiff_uncurry_t {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : WithTop ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (z : ℝ) :
    ContDiff ℝ n (fun τ ↦ f τ z) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_uncurry_z {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : WithTop ℕ∞} (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (fun ζ ↦ f t ζ) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma contDiff_dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dt f)) := by
  have h1 : (Function.uncurry (dt f)) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, z⟩
    rw [Function.uncurry_apply_pair, dt_def]
    have hcomp : HasDerivAt (fun τ ↦ Function.uncurry f (τ, z))
        (fderiv ℝ (Function.uncurry f) (t, z) (1, 0)) t := by
      have hf' := (hf.differentiable (by simp) (t, z)).hasFDerivAt
      have hg : HasDerivAt (fun τ : ℝ ↦ (τ, z)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact hf'.comp_hasDerivAt t hg
    exact hcomp.deriv
  rw [h1]
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private lemma contDiff_dz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry (dz f)) := by
  have h1 : (Function.uncurry (dz f)) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, z⟩
    rw [Function.uncurry_apply_pair, dz_def]
    have hcomp : HasDerivAt (fun ζ ↦ Function.uncurry f (t, ζ))
        (fderiv ℝ (Function.uncurry f) (t, z) (0, 1)) z := by
      have hf' := (hf.differentiable (by simp) (t, z)).hasFDerivAt
      have hg : HasDerivAt (fun ζ : ℝ ↦ (t, ζ)) (0, 1) z :=
        (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
      exact hf'.comp_hasDerivAt z hg
    exact hcomp.deriv
  rw [h1]
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private lemma hasDerivAt_t_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiff ℝ n (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun τ ↦ f τ z) (dt f t z) t := by
  rw [dt_def]
  exact ((contDiff_uncurry_t hf z).differentiable hn t).hasDerivAt

private lemma hasDerivAt_z_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiff ℝ n (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun ζ ↦ f t ζ) (dz f t z) z := by
  rw [dz_def]
  exact ((contDiff_uncurry_z hf t).differentiable hn z).hasDerivAt

private lemma hasDerivAt_ofReal_t {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiff ℝ n (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun τ ↦ (f τ z : ℂ)) (dt (E := ℝ) f t z : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_t_of_contDiff hn hf t z)

private lemma hasDerivAt_ofReal_z {f : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiff ℝ n (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun ζ ↦ (f t ζ : ℂ)) (dz (E := ℝ) f t z : ℂ) z :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_z_of_contDiff hn hf t z)

private lemma hasDerivAt_dt_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 2) (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun τ ↦ dt f τ z) (dtt f t z) t := by
  rw [dtt_def]
  have hdt : ContDiff ℝ (n + 1) (Function.uncurry (dt f)) := contDiff_dt hf
  exact ((contDiff_uncurry_t hdt z).differentiable (by simp) t).hasDerivAt

/-- Differential identity relating the Kundu–Eckhaus operator on `p = whp * exp(-i θ)` to the
NLS operator on `whp` for any `C²` real phase `θ` with `∂_t θ = α |whp|²`. -/
theorem scalar_nls_kundu_gauge_identity (σ α : ℝ) (whp : ℝ → ℝ → ℂ) (θ : ℝ → ℝ → ℝ)
    (hwhp : ContDiff ℝ 2 (Function.uncurry whp)) (hθ : ContDiff ℝ 2 (Function.uncurry θ))
    (hθt : ∀ t z, dt θ t z = α * Complex.normSq (whp t z)) (t z : ℝ) :
    let p : ℝ → ℝ → ℂ := fun τ ζ ↦ whp τ ζ * Complex.exp (-Complex.I * (θ τ ζ : ℂ))
    Complex.I * dz p t z + dtt p t z - 2 * (σ : ℂ) * (Complex.normSq (p t z) : ℂ) * p t z +
      (α : ℂ) ^ 2 * (Complex.normSq (p t z) : ℂ) ^ 2 * p t z +
      2 * Complex.I * (α : ℂ) * dt (fun τ ζ ↦ (Complex.normSq (p τ ζ) : ℂ)) t z * p t z =
    (Complex.I * dz whp t z + dtt whp t z -
      2 * (σ : ℂ) * (Complex.normSq (whp t z) : ℂ) * whp t z +
      ((dz (E := ℝ) θ t z : ℂ) -
        (α : ℂ) * (2 * ((whp t z * star (dt whp t z)).im : ℂ))) * whp t z) *
      Complex.exp (-Complex.I * (θ t z : ℂ)) := by
  intro p
  have hn2 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hexp_z : HasDerivAt (fun ζ ↦ Complex.exp (-Complex.I * (θ t ζ : ℂ)))
      (Complex.exp (-Complex.I * (θ t z : ℂ)) * (-Complex.I * (dz (E := ℝ) θ t z : ℂ))) z := by
    have h1 := (hasDerivAt_ofReal_z hn2 hθ t z).const_mul (-Complex.I)
    simpa using h1.cexp
  have hp_z : HasDerivAt (fun ζ ↦ p t ζ)
      (dz whp t z * Complex.exp (-Complex.I * (θ t z : ℂ)) +
        whp t z * (Complex.exp (-Complex.I * (θ t z : ℂ)) *
          (-Complex.I * (dz (E := ℝ) θ t z : ℂ)))) z :=
    (hasDerivAt_z_of_contDiff hn2 hwhp t z).mul hexp_z
  have hdzp : dz p t z =
      (dz whp t z - Complex.I * (dz (E := ℝ) θ t z : ℂ) * whp t z) *
        Complex.exp (-Complex.I * (θ t z : ℂ)) := by
    rw [dz_def, hp_z.deriv]
    ring
  have hpt_all : ∀ τ, dt p τ z =
      (dt whp τ z - Complex.I * (α : ℂ) * (Complex.normSq (whp τ z) : ℂ) * whp τ z) *
        Complex.exp (-Complex.I * (θ τ z : ℂ)) := by
    intro τ
    have hexp_τ : HasDerivAt (fun u ↦ Complex.exp (-Complex.I * (θ u z : ℂ)))
        (Complex.exp (-Complex.I * (θ τ z : ℂ)) * (-Complex.I * (dt (E := ℝ) θ τ z : ℂ))) τ := by
      have h1 := (hasDerivAt_ofReal_t hn2 hθ τ z).const_mul (-Complex.I)
      simpa using h1.cexp
    have hp_τ : HasDerivAt (fun u ↦ p u z)
        (dt whp τ z * Complex.exp (-Complex.I * (θ τ z : ℂ)) +
          whp τ z * (Complex.exp (-Complex.I * (θ τ z : ℂ)) *
            (-Complex.I * (dt (E := ℝ) θ τ z : ℂ)))) τ :=
      (hasDerivAt_t_of_contDiff hn2 hwhp τ z).mul hexp_τ
    rw [dt_def, hp_τ.deriv, hθt τ z]
    push_cast
    ring
  have hnsq_deriv : ∀ τ, HasDerivAt (fun u ↦ (Complex.normSq (whp u z) : ℂ))
      (dt whp τ z * star (whp τ z) + whp τ z * star (dt whp τ z)) τ := by
    intro τ
    have hwhp_τ := hasDerivAt_t_of_contDiff hn2 hwhp τ z
    have hconj_τ : HasDerivAt (fun u ↦ star (whp u z)) (star (dt whp τ z)) τ :=
      hwhp_τ.star
    have hmul := hwhp_τ.mul hconj_τ
    convert hmul using 1
    ext u
    exact (Complex.mul_conj (whp u z)).symm
  have hnsq_p_eq : (fun τ ζ ↦ (Complex.normSq (p τ ζ) : ℂ)) =
      (fun τ ζ ↦ (Complex.normSq (whp τ ζ) : ℂ)) := by
    ext τ ζ
    congr 1
    exact normSq_mul_exp_neg_I _ _
  have hdt_nsq : dt (fun τ ζ ↦ (Complex.normSq (p τ ζ) : ℂ)) t z =
      dt whp t z * star (whp t z) + whp t z * star (dt whp t z) := by
    rw [hnsq_p_eq, dt_def, (hnsq_deriv t).deriv]
  have hdtt_p : dtt p t z =
      (dtt whp t z -
        Complex.I * (α : ℂ) *
          (dt whp t z * star (whp t z) + whp t z * star (dt whp t z)) * whp t z -
        2 * Complex.I * (α : ℂ) * (Complex.normSq (whp t z) : ℂ) * dt whp t z -
        (α : ℂ) ^ 2 * (Complex.normSq (whp t z) : ℂ) ^ 2 * whp t z) *
        Complex.exp (-Complex.I * (θ t z : ℂ)) := by
    rw [dtt_def]
    have heq : (fun τ ↦ dt p τ z) = (fun τ ↦
        (dt whp τ z - Complex.I * (α : ℂ) * (Complex.normSq (whp τ z) : ℂ) * whp τ z) *
          Complex.exp (-Complex.I * (θ τ z : ℂ))) := funext hpt_all
    rw [heq]
    have hwhp_t := hasDerivAt_t_of_contDiff hn2 hwhp t z
    have hdtt_t := hasDerivAt_dt_of_contDiff (n := 0) hwhp t z
    have h1 : HasDerivAt
        (fun τ ↦ dt whp τ z - Complex.I * (α : ℂ) * (Complex.normSq (whp τ z) : ℂ) * whp τ z)
        (dtt whp t z -
          ((Complex.I * (α : ℂ) * (dt whp t z * star (whp t z) + whp t z * star (dt whp t z))) *
            whp t z +
           (Complex.I * (α : ℂ) * (Complex.normSq (whp t z) : ℂ)) * dt whp t z)) t := by
      refine hdtt_t.sub ?_
      exact (((hnsq_deriv t).const_mul (Complex.I * (α : ℂ))).mul hwhp_t)
    have hexp_t : HasDerivAt (fun τ ↦ Complex.exp (-Complex.I * (θ τ z : ℂ)))
        (Complex.exp (-Complex.I * (θ t z : ℂ)) * (-Complex.I * (dt (E := ℝ) θ t z : ℂ))) t := by
      have h2 := (hasDerivAt_ofReal_t hn2 hθ t z).const_mul (-Complex.I)
      simpa using h2.cexp
    have hmul : HasDerivAt
        (fun τ ↦ (dt whp τ z - Complex.I * (α : ℂ) * (Complex.normSq (whp τ z) : ℂ) * whp τ z) *
          Complex.exp (-Complex.I * (θ τ z : ℂ)))
        ((dtt whp t z -
          ((Complex.I * (α : ℂ) * (dt whp t z * star (whp t z) + whp t z * star (dt whp t z))) *
            whp t z +
           (Complex.I * (α : ℂ) * (Complex.normSq (whp t z) : ℂ)) * dt whp t z)) *
          Complex.exp (-Complex.I * (θ t z : ℂ)) +
         (dt whp t z - Complex.I * (α : ℂ) * (Complex.normSq (whp t z) : ℂ) * whp t z) *
          (Complex.exp (-Complex.I * (θ t z : ℂ)) * (-Complex.I * (dt (E := ℝ) θ t z : ℂ)))) t :=
      h1.mul hexp_t
    rw [hmul.deriv, hθt t z]
    push_cast
    linear_combination
      ((α : ℂ) ^ 2 * whp t z * (Complex.normSq (whp t z) : ℂ) ^ 2 *
        Complex.exp (-Complex.I * (θ t z : ℂ))) * Complex.I_mul_I
  have hnsq_val : (Complex.normSq (p t z) : ℂ) = (Complex.normSq (whp t z) : ℂ) := by
    have := congr_fun (congr_fun hnsq_p_eq t) z
    simpa using this
  have him : 2 * Complex.I * ((whp t z * star (dt whp t z)).im : ℂ) =
      whp t z * star (dt whp t z) - dt whp t z * star (whp t z) := by
    have hsub := Complex.sub_conj (whp t z * star (dt whp t z))
    have hstar : star (whp t z * star (dt whp t z)) = dt whp t z * star (whp t z) := by
      rw [star_mul, star_star, mul_comm]
    have hsub' : (whp t z * star (dt whp t z)) - star (whp t z * star (dt whp t z)) =
        2 * ((whp t z * star (dt whp t z)).im : ℂ) * Complex.I := by
      simpa [RCLike.star_def] using hsub
    rw [hstar] at hsub'
    rw [hsub']
    ring
  rw [hdzp, hdtt_p, hdt_nsq, hnsq_val]
  have hmc : whp t z * star (whp t z) = (Complex.normSq (whp t z) : ℂ) :=
    Complex.mul_conj (whp t z)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hsub : (α : ℂ) * (2 * ((whp t z * star (dt whp t z)).im : ℂ)) =
      -(α : ℂ) * Complex.I *
        (whp t z * star (dt whp t z) - dt whp t z * star (whp t z)) := by
    rw [← him]
    linear_combination
      (α : ℂ) * (2 * ((whp t z * star (dt whp t z)).im : ℂ)) * hI2
  change (Complex.I * ((dz whp t z - Complex.I * (dz (E := ℝ) θ t z : ℂ) * whp t z) *
      Complex.exp (-Complex.I * (θ t z : ℂ))) +
    (dtt whp t z -
      Complex.I * (α : ℂ) *
        (dt whp t z * star (whp t z) + whp t z * star (dt whp t z)) * whp t z -
      2 * Complex.I * (α : ℂ) * (Complex.normSq (whp t z) : ℂ) * dt whp t z -
      (α : ℂ) ^ 2 * (Complex.normSq (whp t z) : ℂ) ^ 2 * whp t z) *
      Complex.exp (-Complex.I * (θ t z : ℂ)) -
    2 * (σ : ℂ) * (Complex.normSq (whp t z) : ℂ) *
      (whp t z * Complex.exp (-Complex.I * (θ t z : ℂ))) +
    (α : ℂ) ^ 2 * (Complex.normSq (whp t z) : ℂ) ^ 2 *
      (whp t z * Complex.exp (-Complex.I * (θ t z : ℂ))) +
    2 * Complex.I * (α : ℂ) * (dt whp t z * star (whp t z) + whp t z * star (dt whp t z)) *
      (whp t z * Complex.exp (-Complex.I * (θ t z : ℂ)))) = _
  rw [← hmc, hsub]
  linear_combination
    -((dz (E := ℝ) θ t z : ℂ) * whp t z * Complex.exp (-Complex.I * (θ t z : ℂ))) * hI2

private lemma contDiff_integral_param {f : ℝ → ℝ → ℝ} {k : ℕ∞}
    (hf : ContDiff ℝ k (Function.uncurry f)) :
    ContDiff ℝ k (fun q : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..q.1, f τ q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..q.1, f τ q.2) =
      fun q : ℝ × ℝ ↦ q.1 • ∫ s in (0 : ℝ)..1, f (q.1 * s) q.2 := by
    ext ⟨t, z⟩
    have hs := (intervalIntegral.smul_integral_comp_mul_left
      (f := fun τ ↦ f τ z) t (a := 0) (b := 1)).symm
    simpa using hs
  rw [heq]
  have harg : ContDiff ℝ k (fun p : (ℝ × ℝ) × ℝ ↦ f (p.1.1 * p.2) p.1.2) :=
    hf.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
  exact contDiff_fst.smul harg.parametric_intervalIntegral

private lemma contDiff_antideriv_1d {h : ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ k h) :
    ContDiff ℝ (k + 1) (fun z ↦ ∫ ζ in (0 : ℝ)..z, h ζ) := by
  rw [contDiff_succ_iff_deriv]
  have hderiv : ∀ z, HasDerivAt (fun u ↦ ∫ ζ in (0 : ℝ)..u, h ζ) (h z) z := by
    intro z
    exact intervalIntegral.integral_hasDerivAt_right
      (hh.continuous.intervalIntegrable 0 z)
      (hh.continuous.stronglyMeasurableAtFilter volume (𝓝 z))
      hh.continuous.continuousAt
  refine ⟨fun z ↦ (hderiv z).differentiableAt, by simp, ?_⟩
  have heq : deriv (fun u ↦ ∫ ζ in (0 : ℝ)..u, h ζ) = h := funext fun z ↦ (hderiv z).deriv
  rwa [heq]

private lemma contDiff_normSq_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {g : α → ℂ} {k : WithTop ℕ∞} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ Complex.normSq (g x)) := by
  have heq : (fun x ↦ Complex.normSq (g x)) =
      fun x ↦ (g x).re * (g x).re + (g x).im * (g x).im := by
    ext x
    rw [Complex.normSq_apply]
  rw [heq]
  have hre : ContDiff ℝ k (fun x ↦ (g x).re) := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ k (fun x ↦ (g x).im) := Complex.imCLM.contDiff.comp hg
  exact (hre.mul hre).add (him.mul him)

private lemma hasDerivAt_flux_t {whp : ℝ → ℝ → ℂ}
    (hsmooth : ContDiff ℝ 3 (Function.uncurry whp)) (τ z : ℝ) :
    HasDerivAt (fun u ↦ 2 * (whp u z * star (dt whp u z)).im)
      (2 * ((dt whp τ z * star (dt whp τ z) + whp τ z * star (dtt whp τ z)).im)) τ := by
  have hn3 : (3 : WithTop ℕ∞) ≠ 0 := by decide
  have h1 : HasDerivAt (fun u ↦ whp u z * star (dt whp u z))
      (dt whp τ z * star (dt whp τ z) + whp τ z * star (dtt whp τ z)) τ :=
    (hasDerivAt_t_of_contDiff hn3 hsmooth τ z).mul
      (hasDerivAt_dt_of_contDiff (n := 1) hsmooth τ z).star
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h1).const_mul (2 : ℝ)
  exact h2

private lemma nls_flux_identity {σ : ℝ} {whp : ℝ → ℝ → ℂ}
    (hsmooth : ContDiff ℝ 3 (Function.uncurry whp))
    (hnls : IsScalarNLSSolution σ whp) (t z : ℝ) :
    dz (fun τ ζ ↦ Complex.normSq (whp τ ζ)) t z =
      dt (fun τ ζ ↦ 2 * (whp τ ζ * star (dt whp τ ζ)).im) t z := by
  have hn3 : (3 : WithTop ℕ∞) ≠ 0 := by decide
  have hnsq_z : HasDerivAt (fun ζ ↦ Complex.normSq (whp t ζ))
      (2 * (dz whp t z * star (whp t z)).re) z := by
    have h1 : HasDerivAt (fun ζ ↦ whp t ζ * star (whp t ζ))
        (dz whp t z * star (whp t z) + whp t z * star (dz whp t z)) z :=
      (hasDerivAt_z_of_contDiff hn3 hsmooth t z).mul
        (hasDerivAt_z_of_contDiff hn3 hsmooth t z).star
    have h2 : HasDerivAt (fun ζ ↦ ((whp t ζ * star (whp t ζ)).re : ℝ))
        ((dz whp t z * star (whp t z) + whp t z * star (dz whp t z)).re) z :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h1
    have heq : (fun ζ ↦ (whp t ζ * star (whp t ζ)).re) =
        (fun ζ ↦ Complex.normSq (whp t ζ)) := by
      ext ζ
      change (whp t ζ * (starRingEnd ℂ) (whp t ζ)).re = _
      rw [Complex.mul_conj]
      rfl
    rw [heq] at h2
    convert h2 using 1
    have hconj_re : (whp t z * star (dz whp t z)).re = (dz whp t z * star (whp t z)).re := by
      have h4 : star (dz whp t z * star (whp t z)) = whp t z * star (dz whp t z) := by
        rw [star_mul, star_star, mul_comm]
      rw [← h4]
      exact Complex.conj_re _
    rw [Complex.add_re]
    linarith
  have hflux_t : HasDerivAt (fun τ ↦ 2 * (whp τ z * star (dt whp τ z)).im)
      (2 * (whp t z * star (dtt whp t z)).im) t := by
    have h2 := hasDerivAt_flux_t hsmooth t z
    have him0 : (dt whp t z * star (dt whp t z)).im = 0 := by
      change (dt whp t z * (starRingEnd ℂ) (dt whp t z)).im = 0
      rw [Complex.mul_conj]
      exact Complex.ofReal_im _
    rw [Complex.add_im, him0, zero_add] at h2
    exact h2
  rw [dz_def, dt_def, hnsq_z.deriv, hflux_t.deriv]
  rw [isScalarNLSSolution_def] at hnls
  have hpde := hnls.2 t z
  have hdz_eq : dz whp t z =
      Complex.I * dtt whp t z -
        2 * Complex.I * (σ : ℂ) * (Complex.normSq (whp t z) : ℂ) * whp t z := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -Complex.I * hpde + (dz whp t z) * hI2
  rw [hdz_eq]
  have hprod : (Complex.I * dtt whp t z -
      2 * Complex.I * (σ : ℂ) * (Complex.normSq (whp t z) : ℂ) * whp t z) * star (whp t z) =
      Complex.I * (dtt whp t z * star (whp t z)) -
      2 * Complex.I * (σ : ℂ) *
        ((Complex.normSq (whp t z) : ℂ) * (Complex.normSq (whp t z) : ℂ)) := by
    have hmc : whp t z * star (whp t z) = (Complex.normSq (whp t z) : ℂ) :=
      Complex.mul_conj (whp t z)
    linear_combination -(2 * Complex.I * (σ : ℂ) * (Complex.normSq (whp t z) : ℂ)) * hmc
  rw [hprod, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hre2 : (2 * Complex.I * (σ : ℂ) *
      ((Complex.normSq (whp t z) : ℂ) * (Complex.normSq (whp t z) : ℂ))).re = 0 := by
    have heq : 2 * Complex.I * (σ : ℂ) *
        ((Complex.normSq (whp t z) : ℂ) * (Complex.normSq (whp t z) : ℂ)) =
        (((2 * σ * (Complex.normSq (whp t z) * Complex.normSq (whp t z)) : ℝ) : ℂ)) *
          Complex.I := by
      push_cast
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre2]
  have him_conj : (whp t z * star (dtt whp t z)).im = -(dtt whp t z * star (whp t z)).im := by
    have h4 : star (dtt whp t z * star (whp t z)) = whp t z * star (dtt whp t z) := by
      rw [star_mul, star_star, mul_comm]
    rw [← h4]
    exact Complex.conj_im _
  linarith

private lemma hasDerivAt_z_integral {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t z : ℝ) :
    HasDerivAt (fun ζ ↦ ∫ τ in (0 : ℝ)..t, f τ ζ)
      (∫ τ in (0 : ℝ)..t, dz f τ z) z := by
  have hcont_f : Continuous (Function.uncurry f) := hf.continuous
  have hcont_dz : Continuous (Function.uncurry (dz f)) := (contDiff_dz (n := 0) hf).continuous
  obtain ⟨M, hM⟩ := (isCompact_uIcc.prod (isCompact_closedBall z 1)).exists_bound_of_continuousOn
    hcont_dz.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun ζ τ ↦ f τ ζ) (F' := fun ζ τ ↦ dz f τ ζ)
    (x₀ := z) (s := Metric.ball z 1) (a := 0) (b := t) (bound := fun _ ↦ M)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun ζ ↦
      (hcont_f.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hcont_f.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 t)
    (hcont_dz.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ hτ ζ hζ ↦
      hM (τ, ζ) ⟨Set.uIoc_subset_uIcc hτ, Metric.ball_subset_closedBall hζ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ ζ _ ↦
      hasDerivAt_z_of_contDiff (by decide) hf τ ζ)).2

private lemma dz_scalarKunduPhase {σ α : ℝ} {whp : ℝ → ℝ → ℂ}
    (hsmooth : ContDiff ℝ 3 (Function.uncurry whp))
    (hnls : IsScalarNLSSolution σ whp) (t z : ℝ) :
    dz (scalarKunduPhase α whp) t z =
      2 * α * (whp t z * star (dt whp t z)).im -
        2 * α * (whp 0 z * star (dt whp 0 z)).im := by
  have hnsq_c1 : ContDiff ℝ 1 (Function.uncurry (fun τ ζ ↦ Complex.normSq (whp τ ζ))) :=
    (contDiff_normSq_comp hsmooth).of_le (by decide)
  have hz_int := hasDerivAt_z_integral hnsq_c1 t z
  have hphase_z : HasDerivAt (fun ζ ↦ scalarKunduPhase α whp t ζ)
      (α * ∫ τ in (0 : ℝ)..t, dz (fun u v ↦ Complex.normSq (whp u v)) τ z) z := by
    simpa [scalarKunduPhase_apply] using hz_int.const_mul α
  rw [dz_def, hphase_z.deriv]
  have hcongr : (∫ τ in (0 : ℝ)..t, dz (fun u v ↦ Complex.normSq (whp u v)) τ z) =
      ∫ τ in (0 : ℝ)..t, dt (fun u v ↦ 2 * (whp u v * star (dt whp u v)).im) τ z :=
    intervalIntegral.integral_congr fun τ _ ↦ nls_flux_identity hsmooth hnls τ z
  rw [hcongr]
  have hderiv_flux : ∀ τ,
      dt (fun u v ↦ 2 * (whp u v * star (dt whp u v)).im) τ z =
        2 * ((dt whp τ z * star (dt whp τ z) + whp τ z * star (dtt whp τ z)).im) := by
    intro τ
    rw [dt_def, (hasDerivAt_flux_t hsmooth τ z).deriv]
  have hftc : (∫ τ in (0 : ℝ)..t, dt (fun u v ↦ 2 * (whp u v * star (dt whp u v)).im) τ z) =
      2 * (whp t z * star (dt whp t z)).im - 2 * (whp 0 z * star (dt whp 0 z)).im := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ 2 * (whp τ z * star (dt whp τ z)).im) ?_ ?_
    · intro τ _
      rw [hderiv_flux τ]
      exact hasDerivAt_flux_t hsmooth τ z
    · have hcont_dt : Continuous (fun τ ↦ dt whp τ z) :=
        (contDiff_uncurry_t (contDiff_dt hsmooth) z).continuous
      have hdtt_eq : (fun τ ↦ dtt whp τ z) = fun τ ↦ dt (dt whp) τ z := by
        ext τ
        rw [dtt_def, dt_def]
      have hcont_dtt : Continuous (fun τ ↦ dtt whp τ z) := by
        rw [hdtt_eq]
        exact (contDiff_uncurry_t (contDiff_dt (contDiff_dt hsmooth)) z).continuous
      have hcont_expr : Continuous (fun τ ↦
          2 * ((dt whp τ z * star (dt whp τ z) + whp τ z * star (dtt whp τ z)).im)) :=
        continuous_const.mul (Complex.imCLM.continuous.comp
          ((hcont_dt.mul hcont_dt.star).add
            ((contDiff_uncurry_t hsmooth z).continuous.mul hcont_dtt.star)))
      rw [funext hderiv_flux]
      exact hcont_expr.intervalIntegrable 0 t
  rw [hftc]
  ring

private lemma dt_scalarKunduPhase {α : ℝ} {whp : ℝ → ℝ → ℂ}
    (hsmooth : ContDiff ℝ 3 (Function.uncurry whp)) (t z : ℝ) :
    dt (scalarKunduPhase α whp) t z = α * Complex.normSq (whp t z) := by
  have hcont : Continuous (fun τ ↦ Complex.normSq (whp τ z)) :=
    (contDiff_normSq_comp (contDiff_uncurry_t hsmooth z)).continuous
  have ht_int : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, Complex.normSq (whp τ z))
      (Complex.normSq (whp t z)) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt
  rw [dt_def]
  have hphase_t : HasDerivAt (fun u ↦ scalarKunduPhase α whp u z)
      (α * Complex.normSq (whp t z)) t := by
    simpa [scalarKunduPhase_apply] using ht_int.const_mul α
  exact hphase_t.deriv

/-- Gauge transformation from a `C³` scalar NLS solution with vanishing `t = 0` probability
current to a scalar Kundu–Eckhaus solution. -/
theorem isScalarKunduEckhausSolution_of_isScalarNLSSolution (σ α : ℝ) (whp : ℝ → ℝ → ℂ)
    (hsmooth : ContDiff ℝ 3 (Function.uncurry whp))
    (hnls : IsScalarNLSSolution σ whp)
    (hflux : ∀ z, (whp 0 z * star (dt whp 0 z)).im = 0) :
    IsScalarKunduEckhausSolution σ α (scalarKunduGauge α whp) := by
  rw [isScalarKunduEckhausSolution_def]
  have hwhp2 : ContDiff ℝ 2 (Function.uncurry whp) := hsmooth.of_le (by decide)
  have hnsq2 : ContDiff ℝ (2 : ℕ∞) (Function.uncurry (fun τ ζ ↦ Complex.normSq (whp τ ζ))) :=
    contDiff_normSq_comp hwhp2
  have hphase2 : ContDiff ℝ 2 (Function.uncurry (scalarKunduPhase α whp)) := by
    rw [scalarKunduPhase_def]
    exact contDiff_const.mul (contDiff_integral_param hnsq2)
  refine ⟨?_, ?_⟩
  · have hg : Function.uncurry (scalarKunduGauge α whp) = fun q : ℝ × ℝ ↦
        Function.uncurry whp q *
          Complex.exp (-Complex.I *
            ((Function.uncurry (scalarKunduPhase α whp) q : ℝ) : ℂ)) := by
      ext ⟨t, z⟩
      simp [scalarKunduGauge_apply]
    rw [hg]
    exact hwhp2.mul (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hphase2)))
  · intro t z
    dsimp only
    have hid := scalar_nls_kundu_gauge_identity σ α whp (scalarKunduPhase α whp)
      hwhp2 hphase2 (fun τ ζ ↦ dt_scalarKunduPhase hsmooth τ ζ) t z
    rw [← scalarKunduGauge_def] at hid
    rw [hid]
    have hdz_th := dz_scalarKunduPhase (α := α) hsmooth hnls t z
    rw [hflux z] at hdz_th
    have hcoeff : (dz (E := ℝ) (scalarKunduPhase α whp) t z : ℂ) -
        (α : ℂ) * (2 * ((whp t z * star (dt whp t z)).im : ℂ)) = 0 := by
      rw [hdz_th]
      push_cast
      ring
    rw [isScalarNLSSolution_def] at hnls
    have hpde := hnls.2 t z
    rw [hpde, hcoeff]
    ring

/-- Unconditional gauge transformation from any `C³` scalar NLS solution to a scalar
Kundu–Eckhaus solution using `scalarKunduFullGauge`. -/
theorem isScalarKunduEckhausSolution_fullGauge_of_isScalarNLSSolution (σ α : ℝ)
    (whp : ℝ → ℝ → ℂ) (hsmooth : ContDiff ℝ 3 (Function.uncurry whp))
    (hnls : IsScalarNLSSolution σ whp) :
    IsScalarKunduEckhausSolution σ α (scalarKunduFullGauge α whp) := by
  rw [isScalarKunduEckhausSolution_def]
  have hwhp2 : ContDiff ℝ 2 (Function.uncurry whp) := hsmooth.of_le (by decide)
  have hnsq2 : ContDiff ℝ (2 : ℕ∞) (Function.uncurry (fun τ ζ ↦ Complex.normSq (whp τ ζ))) :=
    contDiff_normSq_comp hwhp2
  have hphase2 : ContDiff ℝ 2 (Function.uncurry (scalarKunduPhase α whp)) := by
    rw [scalarKunduPhase_def]
    exact contDiff_const.mul (contDiff_integral_param hnsq2)
  have hbdry2 : ContDiff ℝ 2 (fun z : ℝ ↦ (whp 0 z * star (dt whp 0 z)).im) := by
    have h0 : ContDiff ℝ 2 (fun z : ℝ ↦ whp 0 z) := contDiff_uncurry_z hwhp2 0
    have h1 : ContDiff ℝ 2 (fun z : ℝ ↦ dt whp 0 z) :=
      contDiff_uncurry_z (contDiff_dt hsmooth) 0
    exact Complex.imCLM.contDiff.comp (h0.mul (Complex.conjCLE.contDiff.comp h1))
  have hfull2 : ContDiff ℝ 2 (Function.uncurry (scalarKunduFullPhase α whp)) := by
    have heq : Function.uncurry (scalarKunduFullPhase α whp) =
        fun q : ℝ × ℝ ↦ Function.uncurry (scalarKunduPhase α whp) q +
          2 * α * ∫ ζ in (0 : ℝ)..q.2, (whp 0 ζ * star (dt whp 0 ζ)).im := by
      ext ⟨t, z⟩
      simp [scalarKunduFullPhase_apply]
    rw [heq]
    have hint3 : ContDiff ℝ 3 (fun q : ℝ × ℝ ↦
        ∫ ζ in (0 : ℝ)..q.2, (whp 0 ζ * star (dt whp 0 ζ)).im) :=
      (contDiff_antideriv_1d hbdry2).comp contDiff_snd
    exact hphase2.add (contDiff_const.mul (hint3.of_le (by decide)))
  refine ⟨?_, ?_⟩
  · have hg : Function.uncurry (scalarKunduFullGauge α whp) = fun q : ℝ × ℝ ↦
        Function.uncurry whp q *
          Complex.exp (-Complex.I *
            ((Function.uncurry (scalarKunduFullPhase α whp) q : ℝ) : ℂ)) := by
      ext ⟨t, z⟩
      simp [scalarKunduFullGauge_apply]
    rw [hg]
    exact hwhp2.mul (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hfull2)))
  · intro t z
    dsimp only
    have hfull_t : ∀ τ ζ, dt (scalarKunduFullPhase α whp) τ ζ = α * Complex.normSq (whp τ ζ) := by
      intro τ ζ
      rw [dt_def]
      have heq : (fun u ↦ scalarKunduFullPhase α whp u ζ) =
          (fun u ↦ scalarKunduPhase α whp u ζ +
            2 * α * ∫ v in (0 : ℝ)..ζ, (whp 0 v * star (dt whp 0 v)).im) := by
        ext u
        exact scalarKunduFullPhase_apply α whp u ζ
      rw [heq, deriv_add_const, ← dt_def]
      exact dt_scalarKunduPhase hsmooth τ ζ
    have hid := scalar_nls_kundu_gauge_identity σ α whp (scalarKunduFullPhase α whp)
      hwhp2 hfull2 hfull_t t z
    rw [← scalarKunduFullGauge_def] at hid
    rw [hid]
    have hdz_full : dz (E := ℝ) (scalarKunduFullPhase α whp) t z =
        2 * α * (whp t z * star (dt whp t z)).im := by
      rw [dz_def]
      have h1 : HasDerivAt (fun ζ ↦ scalarKunduPhase α whp t ζ)
          (dz (E := ℝ) (scalarKunduPhase α whp) t z) z :=
        hasDerivAt_z_of_contDiff (by decide) hphase2 t z
      have h2 : HasDerivAt (fun u ↦ ∫ ζ in (0 : ℝ)..u, (whp 0 ζ * star (dt whp 0 ζ)).im)
          ((whp 0 z * star (dt whp 0 z)).im) z :=
        intervalIntegral.integral_hasDerivAt_right
          (hbdry2.continuous.intervalIntegrable 0 z)
          (hbdry2.continuous.stronglyMeasurableAtFilter volume (𝓝 z))
          hbdry2.continuous.continuousAt
      have h3 := h1.add (h2.const_mul (2 * α))
      have heq : (fun ζ ↦ scalarKunduFullPhase α whp t ζ) =
          (fun ζ ↦ scalarKunduPhase α whp t ζ +
            2 * α * ∫ u in (0 : ℝ)..ζ, (whp 0 u * star (dt whp 0 u)).im) := by
        ext ζ
        exact scalarKunduFullPhase_apply α whp t ζ
      rw [heq]
      convert h3.deriv using 1
      rw [dz_scalarKunduPhase (α := α) hsmooth hnls t z]
      ring
    have hcoeff : (dz (E := ℝ) (scalarKunduFullPhase α whp) t z : ℂ) -
        (α : ℂ) * (2 * ((whp t z * star (dt whp t z)).im : ℂ)) = 0 := by
      rw [hdz_full]
      push_cast
      ring
    rw [isScalarNLSSolution_def] at hnls
    have hpde := hnls.2 t z
    rw [hpde, hcoeff]
    ring

/-- Counterexample showing that fixing the lower integration limit at `0` in `scalarKunduPhase`
without the `t = 0` flux condition fails on the plane wave `whp(t, z) = exp(i (t - z))` for
`σ = 0` and `α = 1`. -/
theorem scalarKunduGauge_nls_counterexample :
    ∃ (σ α : ℝ) (whp : ℝ → ℝ → ℂ),
      ContDiff ℝ 3 (Function.uncurry whp) ∧
      IsScalarNLSSolution σ whp ∧
      ¬ IsScalarKunduEckhausSolution σ α (scalarKunduGauge α whp) := by
  refine ⟨0, 1, fun t z ↦ Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ))), ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ Complex.I * ((q.1 : ℂ) - (q.2 : ℂ))) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
        (Complex.ofRealCLM.contDiff.comp contDiff_snd))
    exact (ContDiff.cexp hlin).of_le (by decide)
  · rw [isScalarNLSSolution_def]
    refine ⟨?_, ?_⟩
    · have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ Complex.I * ((q.1 : ℂ) - (q.2 : ℂ))) :=
        contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
          (Complex.ofRealCLM.contDiff.comp contDiff_snd))
      exact (ContDiff.cexp hlin).of_le (by decide)
    · intro t z
      have hdz : HasDerivAt (fun ζ : ℝ ↦ Complex.exp (Complex.I * ((t : ℂ) - (ζ : ℂ))))
          (-Complex.I * Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ)))) z := by
        have h1 : HasDerivAt (fun ζ : ℝ ↦ Complex.I * ((t : ℂ) - (ζ : ℂ))) (-Complex.I) z := by
          have hsub := (hasDerivAt_const z (t : ℂ)).sub Complex.ofRealCLM.hasFDerivAt.hasDerivAt
          simpa using hsub.const_mul Complex.I
        simpa [mul_comm] using h1.cexp
      have hdt : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * ((u : ℂ) - (z : ℂ))))
          (Complex.I * Complex.exp (Complex.I * ((τ : ℂ) - (z : ℂ)))) τ := by
        intro τ
        have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u : ℂ) - (z : ℂ))) Complex.I τ := by
          have hsub := Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub (hasDerivAt_const τ (z : ℂ))
          simpa using hsub.const_mul Complex.I
        simpa [mul_comm] using h1.cexp
      have hdtt : HasDerivAt
          (fun τ : ℝ ↦ dt (fun u v ↦ Complex.exp (Complex.I * ((u : ℂ) - (v : ℂ)))) τ z)
          (-Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ)))) t := by
        have heq : (fun τ : ℝ ↦ dt (fun u v ↦
            Complex.exp (Complex.I * ((u : ℂ) - (v : ℂ)))) τ z) =
            (fun τ : ℝ ↦ Complex.I * Complex.exp (Complex.I * ((τ : ℂ) - (z : ℂ)))) := by
          ext τ
          rw [dt_def, (hdt τ).deriv]
        rw [heq]
        have h1 := (hdt t).const_mul Complex.I
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        convert h1 using 1
        linear_combination -Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ))) * hI2
      rw [dz_def, hdz.deriv, dtt_def, hdtt.deriv]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ))) * hI2
  · rw [isScalarKunduEckhausSolution_def]
    rintro ⟨_, hpde⟩
    have hp00 := hpde 0 0
    dsimp only at hp00
    have hp_eq :
        scalarKunduGauge 1 (fun t z ↦ Complex.exp (Complex.I * ((t : ℂ) - (z : ℂ)))) =
        fun _ (z : ℝ) ↦ Complex.exp (-Complex.I * (z : ℂ)) := by
      ext t z
      rw [scalarKunduGauge_apply, scalarKunduPhase_apply]
      have hnsq : (fun τ : ℝ ↦ Complex.normSq (Complex.exp (Complex.I * ((τ : ℂ) - (z : ℂ))))) =
          fun _ ↦ (1 : ℝ) := by
        ext τ
        have h1 : Complex.I * ((τ : ℂ) - (z : ℂ)) = ((τ - z : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [h1, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        ring
      rw [hnsq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, one_mul]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hp_eq] at hp00
    have hnsq_p : (fun τ ζ : ℝ ↦ (Complex.normSq (Complex.exp (-Complex.I * (ζ : ℂ))) : ℂ)) =
        fun _ _ ↦ (1 : ℂ) := by
      ext τ ζ
      have h1 : -Complex.I * (ζ : ℂ) = ((-ζ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h1, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hdt_nsq : dt (fun τ ζ : ℝ ↦ (Complex.normSq (Complex.exp (-Complex.I * (ζ : ℂ))) : ℂ))
        0 0 = 0 := by
      rw [hnsq_p, dt_def, deriv_const]
    have hdz_p : dz (fun _ (ζ : ℝ) ↦ Complex.exp (-Complex.I * (ζ : ℂ))) 0 0 = -Complex.I := by
      have h1 : HasDerivAt (fun ζ : ℝ ↦ Complex.exp (-Complex.I * (ζ : ℂ)))
          (-Complex.I * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) 0 := by
        have h2 := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt).const_mul
          (-Complex.I)
        simpa [mul_comm] using h2.cexp
      rw [dz_def, h1.deriv]
      simp
    have hdtt_p : dtt (fun _ (ζ : ℝ) ↦ Complex.exp (-Complex.I * (ζ : ℂ))) 0 0 = 0 := by
      have heq : (fun τ : ℝ ↦ dt (fun _ (ζ : ℝ) ↦ Complex.exp (-Complex.I * (ζ : ℂ))) τ 0) =
          fun _ ↦ 0 := by
        ext τ
        rw [dt_def, deriv_const]
      rw [dtt_def, heq, deriv_const]
    rw [hdt_nsq, hdz_p, hdtt_p] at hp00
    have hnsq00 : Complex.normSq (Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))) = 1 := by
      simp
    rw [hnsq00] at hp00
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hval : Complex.I * (-Complex.I) + 0 - 2 * ((0 : ℝ) : ℂ) * ↑(1 : ℝ) *
        Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) +
        ((1 : ℝ) : ℂ) ^ 2 * ↑(1 : ℝ) ^ 2 * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) +
        2 * Complex.I * ((1 : ℝ) : ℂ) * 0 * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 2 := by
      simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero]
      linear_combination -hI2
    rw [hval] at hp00
    norm_num at hp00

end Papers.arxiv_2211_12895
