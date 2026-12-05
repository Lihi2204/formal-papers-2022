module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.Analysis.Holder.Normed
import TauCeti.Topology.MetricSpace.Holder

/-!
# Core Definitions for Nonlinear Higher-Order Cauchy–Riemann Systems (`arXiv:2206.08314v1`)

This module defines the fundamental analytic objects used throughout the formalization of Yifei
Pan's paper *On local existence of solutions for nonlinear systems of Cauchy-Riemann operator of
any order in the plane* (`arXiv:2206.08314v1`):

- Within-disk Wirtinger derivatives `wirtingerDerivOn`, `conjWirtingerDerivOn`, and their
  iterated compositions `wirtingerIter` on closed disks `closedBall (0 : ℂ) R`, agreeing with
  `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv` on the open disk `ball (0 : ℂ) R`.
- The closed-disk Hölder seminorm `holderSeminorm`, supremum norm `diskSupNorm`, algebra norm
  `diskHolderNorm` (`‖f‖ = |f|_D + (2R)^α H_α[f]`), higher-order seminorm `diskCkNorm`
  (`‖f‖^{(k)} = max_{i+j=k} ‖∂^i ∂̄^j f‖`), and regularity predicates `IsDiskCkAlpha` and
  `IsDiskCkAlphaZero`.
- The degree-`k` Wirtinger Taylor polynomial `wirtingerTaylor` (with exact multinomial weights
  `1 / (i! j!)`).
- The disk Cauchy–Green operator `cauchyGreenOp` (`T`), Cauchy boundary integral
  `cauchyBoundaryOp` (`S`), conjugate boundary integral `conjCauchyBoundaryOp` (`S_b`),
  higher-order singular integral operator `highOrderCauchyOp` (`^{k+2} T`), their bounded-domain
  versions (`cauchyGreenDomainOp`, `highOrderCauchyDomainOp`), and conjugate counterparts.
- The jet vector space `JetSpace m n` and jet evaluation map `jetEval` for `ℂ^n`-valued maps.

## Main declarations

- `wirtingerDerivOn`, `conjWirtingerDerivOn`, `wirtingerIter`
- `holderSeminorm`, `diskSupNorm`, `diskHolderNorm`, `diskCkNorm`
- `IsDiskCkAlpha`, `IsDiskCkAlphaZero`
- `wirtingerTaylor`
- `cauchyGreenOp`, `conjCauchyGreenOp`, `cauchyBoundaryOp`, `conjCauchyBoundaryOp`
- `highOrderCauchyOp`, `conjHighOrderCauchyOp`
- `JetSpace`, `jetEval`, `jetDomain`, `IsRhsC1Alpha`

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Sections 1–3
  (lines 82–90, 152–161, 187–196, 236–253, 273–280).

## Formalization notes

- `wirtingerTaylor` includes the binomial coefficients `Nat.choose l i / l! = 1 / (i! j!)`;
  see `Papers/arxiv_2206_08314/README.md` (`## Formalization Notes`) for the omitted binomial
  factor in the source formula.
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 1. Within-Disk Wirtinger Derivatives -/

section Wirtinger

/-- Holomorphic Wirtinger derivative `∂f = ½(∂_x f - i ∂_y f)` taken within a set `s ⊆ ℂ`.
On the interior of `s` this agrees with `TauCeti.wirtingerDeriv f z 1`. -/
noncomputable def wirtingerDerivOn (s : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 - Complex.I * fderivWithin ℝ f s z Complex.I)

/-- Anti-holomorphic Wirtinger derivative `∂̄f = ½(∂_x f + i ∂_y f)` taken within a set `s ⊆ ℂ`.
On the interior of `s` this agrees with `TauCeti.conjWirtingerDeriv f z 1`. -/
noncomputable def conjWirtingerDerivOn (s : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 + Complex.I * fderivWithin ℝ f s z Complex.I)

/-- Unapplied defining equation for `wirtingerDerivOn`. -/
theorem wirtingerDerivOn_def (s : Set ℂ) (f : ℂ → ℂ) :
    wirtingerDerivOn s f = fun z ↦
      (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 - Complex.I * fderivWithin ℝ f s z Complex.I) := by
  rfl

/-- Evaluation formula for `wirtingerDerivOn`. -/
@[simp]
theorem wirtingerDerivOn_apply (s : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    wirtingerDerivOn s f z =
      (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 - Complex.I * fderivWithin ℝ f s z Complex.I) := by
  rfl

/-- Unapplied defining equation for `conjWirtingerDerivOn`. -/
theorem conjWirtingerDerivOn_def (s : Set ℂ) (f : ℂ → ℂ) :
    conjWirtingerDerivOn s f = fun z ↦
      (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 + Complex.I * fderivWithin ℝ f s z Complex.I) := by
  rfl

/-- Evaluation formula for `conjWirtingerDerivOn`. -/
@[simp]
theorem conjWirtingerDerivOn_apply (s : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    conjWirtingerDerivOn s f z =
      (2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 + Complex.I * fderivWithin ℝ f s z Complex.I) := by
  rfl

/-- Iterated Wirtinger derivative `∂^i ∂̄^j f` taken within a set `s ⊆ ℂ`: first apply `∂̄`
`j` times, then apply `∂` `i` times. -/
noncomputable def wirtingerIter (s : Set ℂ) (i j : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (wirtingerDerivOn s)^[i] ((conjWirtingerDerivOn s)^[j] f)

/-- Unapplied defining equation for `wirtingerIter`. -/
theorem wirtingerIter_def (s : Set ℂ) (i j : ℕ) (f : ℂ → ℂ) :
    wirtingerIter s i j f = (wirtingerDerivOn s)^[i] ((conjWirtingerDerivOn s)^[j] f) := by
  rfl

/-- Zeroth-order iterated Wirtinger derivative is the function itself. -/
@[simp]
theorem wirtingerIter_zero_zero (s : Set ℂ) (f : ℂ → ℂ) :
    wirtingerIter s 0 0 f = f := by
  rfl

/-- Incrementing the holomorphic differentiation order applies `∂`. -/
@[simp]
theorem wirtingerIter_succ_left (s : Set ℂ) (i j : ℕ) (f : ℂ → ℂ) :
    wirtingerIter s (i + 1) j f = wirtingerDerivOn s (wirtingerIter s i j f) := by
  simp [wirtingerIter_def, Function.iterate_succ_apply']

/-- Incrementing the anti-holomorphic differentiation order when `i = 0` applies `∂̄`. -/
@[simp]
theorem wirtingerIter_zero_succ (s : Set ℂ) (j : ℕ) (f : ℂ → ℂ) :
    wirtingerIter s 0 (j + 1) f = conjWirtingerDerivOn s (wirtingerIter s 0 j f) := by
  simp [wirtingerIter_def, Function.iterate_succ_apply']

/-- `wirtingerIter s 1 0` is `wirtingerDerivOn s`. -/
theorem wirtingerIter_one_zero (s : Set ℂ) (f : ℂ → ℂ) :
    wirtingerIter s 1 0 f = wirtingerDerivOn s f := by
  rfl

/-- `wirtingerIter s 0 1` is `conjWirtingerDerivOn s`. -/
theorem wirtingerIter_zero_one (s : Set ℂ) (f : ℂ → ℂ) :
    wirtingerIter s 0 1 f = conjWirtingerDerivOn s f := by
  rfl

/-- On an interior point `z` of `s`, `wirtingerDerivOn s f z` agrees with
`TauCeti.wirtingerDeriv f z 1`. -/
theorem wirtingerDerivOn_eq_tauCeti_of_mem_nhds {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) :
    wirtingerDerivOn s f z = TauCeti.wirtingerDeriv f z 1 := by
  simp only [wirtingerDerivOn_apply, fderivWithin_of_mem_nhds hs,
    TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]

/-- On an interior point `z` of `s`, `conjWirtingerDerivOn s f z` agrees with
`TauCeti.conjWirtingerDeriv f z 1`. -/
theorem conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) :
    conjWirtingerDerivOn s f z = TauCeti.conjWirtingerDeriv f z 1 := by
  simp only [conjWirtingerDerivOn_apply, fderivWithin_of_mem_nhds hs,
    TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]

/-- On a closed disk `closedBall 0 R` (`0 < R`), `UniqueDiffOn ℝ (closedBall (0 : ℂ) R)` holds. -/
theorem uniqueDiffOn_closedBall_zero {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (closedBall (0 : ℂ) R) :=
  uniqueDiffOn_convex (convex_closedBall (0 : ℂ) R)
    ⟨0, by rw [interior_closedBall (0 : ℂ) hR.ne']; exact mem_ball_self hR⟩

/-- Reconstructing `fderivWithin ℝ f s z v` from `∂` and `∂̄` on `s`. -/
theorem fderivWithin_apply_eq_wirtinger {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (v : ℂ) :
    fderivWithin ℝ f s z v =
      v * wirtingerDerivOn s f z + conj v * conjWirtingerDerivOn s f z := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  simp only [wirtingerDerivOn_apply, conjWirtingerDerivOn_apply]
  have hre : v + conj v = 2 * (v.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have him : v - conj v = 2 * (v.im : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (v.re : ℂ) * fderivWithin ℝ f s z 1 + (v.im : ℂ) * fderivWithin ℝ f s z Complex.I
        = (2 : ℂ)⁻¹ * ((2 * (v.re : ℂ)) * fderivWithin ℝ f s z 1 -
            (2 * (v.im : ℂ) * Complex.I) * (Complex.I * fderivWithin ℝ f s z Complex.I)) := by
          linear_combination ((v.im : ℂ) * fderivWithin ℝ f s z Complex.I) * hI2
    _ = (2 : ℂ)⁻¹ * ((v + conj v) * fderivWithin ℝ f s z 1 -
            (v - conj v) * (Complex.I * fderivWithin ℝ f s z Complex.I)) := by
          rw [hre, him]
    _ = v * ((2 : ℂ)⁻¹ * (fderivWithin ℝ f s z 1 - Complex.I * fderivWithin ℝ f s z Complex.I)) +
          conj v * ((2 : ℂ)⁻¹ *
            (fderivWithin ℝ f s z 1 + Complex.I * fderivWithin ℝ f s z Complex.I)) := by
          ring

/-- `wirtingerDerivOn` depends only on the values of `f` on `s`. -/
theorem wirtingerDerivOn_congr {s : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hfg : EqOn f g s) (hz : z ∈ s) :
    wirtingerDerivOn s f z = wirtingerDerivOn s g z := by
  simp only [wirtingerDerivOn_apply, fderivWithin_congr hfg (hfg hz)]

/-- `conjWirtingerDerivOn` depends only on the values of `f` on `s`. -/
theorem conjWirtingerDerivOn_congr {s : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hfg : EqOn f g s) (hz : z ∈ s) :
    conjWirtingerDerivOn s f z = conjWirtingerDerivOn s g z := by
  simp only [conjWirtingerDerivOn_apply, fderivWithin_congr hfg (hfg hz)]

/-- `wirtingerIter` depends only on the values of `f` on `s`. -/
theorem wirtingerIter_congr {s : Set ℂ} {i j : ℕ} {f g : ℂ → ℂ}
    (hfg : EqOn f g s) : EqOn (wirtingerIter s i j f) (wirtingerIter s i j g) s := by
  induction i with
  | zero =>
    induction j with
    | zero => exact hfg
    | succ j ih =>
      intro z hz
      simp only [wirtingerIter_zero_succ]
      exact conjWirtingerDerivOn_congr ih hz
  | succ i ih =>
    intro z hz
    simp only [wirtingerIter_succ_left]
    exact wirtingerDerivOn_congr ih hz

/-- Conjugation intertwines `∂` and `∂̄`: `conj (∂f) = ∂̄(conj f)`. -/
theorem conj_wirtingerDerivOn {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableWithinAt ℝ f s z) (hs : UniqueDiffWithinAt ℝ s z) :
    conj (wirtingerDerivOn s f z) = conjWirtingerDerivOn s (fun w ↦ conj (f w)) z := by
  have hcomp : fderivWithin ℝ (fun w ↦ conj (f w)) s z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderivWithin ℝ f s z) := by
    have h1 : HasFDerivWithinAt Complex.conjCLE (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f '' s) (f z) :=
      Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt
    exact (h1.comp z hf.hasFDerivWithinAt (mapsTo_image f s)).fderivWithin hs
  simp only [wirtingerDerivOn_apply, conjWirtingerDerivOn_apply, hcomp,
    ContinuousLinearMap.comp_apply, map_mul, map_inv₀, map_ofNat,
    map_sub, Complex.conj_I, neg_mul, sub_neg_eq_add]
  rfl

/-- Conjugation intertwines `∂̄` and `∂`: `conj (∂̄f) = ∂(conj f)`. -/
theorem conj_conjWirtingerDerivOn {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableWithinAt ℝ f s z) (hs : UniqueDiffWithinAt ℝ s z) :
    conj (conjWirtingerDerivOn s f z) = wirtingerDerivOn s (fun w ↦ conj (f w)) z := by
  have hcomp : fderivWithin ℝ (fun w ↦ conj (f w)) s z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderivWithin ℝ f s z) := by
    have h1 : HasFDerivWithinAt Complex.conjCLE (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f '' s) (f z) :=
      Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt
    exact (h1.comp z hf.hasFDerivWithinAt (mapsTo_image f s)).fderivWithin hs
  simp only [wirtingerDerivOn_apply, conjWirtingerDerivOn_apply, hcomp,
    ContinuousLinearMap.comp_apply, map_mul, map_inv₀, map_ofNat,
    map_add, Complex.conj_I, neg_mul, ← sub_eq_add_neg]
  rfl

/-- `∂` and `∂̄` commute at `C^2` points inside an open set. -/
theorem wirtingerDerivOn_conjWirtingerDerivOn_comm_of_isOpen {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    wirtingerDerivOn U (conjWirtingerDerivOn U f) z =
      conjWirtingerDerivOn U (wirtingerDerivOn U f) z := by
  have hf2 : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
  have hsymm : fderiv ℝ (fderiv ℝ f) z 1 Complex.I = fderiv ℝ (fderiv ℝ f) z Complex.I 1 :=
    (hf2.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hnhds : U ∈ 𝓝 z := hU.mem_nhds hz
  have h1 : conjWirtingerDerivOn U f =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I) := by
    filter_upwards [hnhds] with w hw
    simp only [conjWirtingerDerivOn_apply, fderivWithin_of_mem_nhds (hU.mem_nhds hw)]
  have h2 : wirtingerDerivOn U f =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) := by
    filter_upwards [hnhds] with w hw
    simp only [wirtingerDerivOn_apply, fderivWithin_of_mem_nhds (hU.mem_nhds hw)]
  have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hfd_apply (v : ℂ) :
      HasFDerivAt (fun w ↦ fderiv ℝ f w v)
        ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hfd
  have hA : HasFDerivAt
      (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I))
      ((ContinuousLinearMap.lsmul ℝ ℂ (2 : ℂ)⁻¹).comp
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ f) z)) +
          (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
            ((ContinuousLinearMap.apply ℝ ℂ Complex.I).comp (fderiv ℝ (fderiv ℝ f) z)))) z :=
    (ContinuousLinearMap.lsmul ℝ ℂ (2 : ℂ)⁻¹).hasFDerivAt.comp z
      ((hfd_apply 1).add ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).hasFDerivAt.comp z
        (hfd_apply Complex.I)))
  have hB : HasFDerivAt
      (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I))
      ((ContinuousLinearMap.lsmul ℝ ℂ (2 : ℂ)⁻¹).comp
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ f) z)) -
          (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
            ((ContinuousLinearMap.apply ℝ ℂ Complex.I).comp (fderiv ℝ (fderiv ℝ f) z)))) z :=
    (ContinuousLinearMap.lsmul ℝ ℂ (2 : ℂ)⁻¹).hasFDerivAt.comp z
      ((hfd_apply 1).sub ((ContinuousLinearMap.lsmul ℝ ℂ Complex.I).hasFDerivAt.comp z
        (hfd_apply Complex.I)))
  rw [wirtingerDerivOn_apply, conjWirtingerDerivOn_apply,
    fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds,
    h1.fderiv_eq, h2.fderiv_eq, hA.fderiv, hB.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, hsymm]
  ring

/-- `ContDiffOn ℝ (k + 1)` propagates to `wirtingerDerivOn`. -/
theorem contDiffOn_wirtingerDerivOn {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {k : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f s) :
    ContDiffOn ℝ k (wirtingerDerivOn s f) s := by
  have hfd : ContDiffOn ℝ k (fderivWithin ℝ f s) s := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast] at hf
    exact ((contDiffOn_succ_iff_fderivWithin hs).mp hf).2.2
  have h1 : ContDiffOn ℝ k (fun z ↦ fderivWithin ℝ f s z 1) s :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ k (fun z ↦ fderivWithin ℝ f s z Complex.I) s :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

/-- `ContDiffOn ℝ (k + 1)` propagates to `conjWirtingerDerivOn`. -/
theorem contDiffOn_conjWirtingerDerivOn {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {k : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f s) :
    ContDiffOn ℝ k (conjWirtingerDerivOn s f) s := by
  have hfd : ContDiffOn ℝ k (fderivWithin ℝ f s) s := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast] at hf
    exact ((contDiffOn_succ_iff_fderivWithin hs).mp hf).2.2
  have h1 : ContDiffOn ℝ k (fun z ↦ fderivWithin ℝ f s z 1) s :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hI : ContDiffOn ℝ k (fun z ↦ fderivWithin ℝ f s z Complex.I) s :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))

/-- `ContDiffOn ℝ m` implies `ContDiffOn ℝ ((m - (i + j) : ℕ))` for `wirtingerIter s i j f`. -/
theorem contDiffOn_wirtingerIter {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {m i j : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ m f s) (hij : i + j ≤ m) :
    ContDiffOn ℝ ((m - (i + j) : ℕ)) (wirtingerIter s i j f) s := by
  induction i generalizing m with
  | zero =>
    induction j generalizing m with
    | zero => simpa using hf
    | succ j ih =>
      simp only [wirtingerIter_zero_succ]
      have h1 : ContDiffOn ℝ ((m - j : ℕ)) (wirtingerIter s 0 j f) s := by
        simpa using ih hf (by omega)
      have h2 : m - j = (m - (0 + (j + 1))) + 1 := by omega
      rw [h2] at h1
      exact contDiffOn_conjWirtingerDerivOn hs h1
  | succ i ih =>
    simp only [wirtingerIter_succ_left]
    have h1 : ContDiffOn ℝ ((m - (i + j) : ℕ)) (wirtingerIter s i j f) s := ih hf (by omega)
    have h2 : m - (i + j) = (m - (i + 1 + j)) + 1 := by omega
    rw [h2] at h1
    exact contDiffOn_wirtingerDerivOn hs h1

/-- `∂` and `∂̄` commute on `closedBall 0 R` (`R > 0`) for `ContDiffOn ℝ 2 f (closedBall 0 R)`. -/
theorem wirtingerDerivOn_conjWirtingerDerivOn_comm_closedBall {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f (closedBall (0 : ℂ) R)) :
    EqOn (wirtingerDerivOn (closedBall (0 : ℂ) R) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (wirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (closedBall (0 : ℂ) R) := by
  have hu := uniqueDiffOn_closedBall_zero hR
  have hc1 : ContinuousOn
      (wirtingerDerivOn (closedBall (0 : ℂ) R) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (closedBall (0 : ℂ) R) :=
    (contDiffOn_wirtingerDerivOn hu (contDiffOn_conjWirtingerDerivOn hu hf)).continuousOn
  have hc2 : ContinuousOn
      (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (wirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (closedBall (0 : ℂ) R) :=
    (contDiffOn_conjWirtingerDerivOn hu (contDiffOn_wirtingerDerivOn hu hf)).continuousOn
  have hball : EqOn
      (wirtingerDerivOn (closedBall (0 : ℂ) R) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (wirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (ball (0 : ℂ) R) := by
    intro z hz
    have hnhds : closedBall (0 : ℂ) R ∈ 𝓝 z := closedBall_mem_nhds_of_mem hz
    have hbnhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have heq_conj : conjWirtingerDerivOn (closedBall (0 : ℂ) R) f =ᶠ[𝓝 z]
        conjWirtingerDerivOn (ball (0 : ℂ) R) f := by
      filter_upwards [hbnhds] with w hw
      rw [conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds (closedBall_mem_nhds_of_mem hw),
        conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds (isOpen_ball.mem_nhds hw)]
    have heq_wirt : wirtingerDerivOn (closedBall (0 : ℂ) R) f =ᶠ[𝓝 z]
        wirtingerDerivOn (ball (0 : ℂ) R) f := by
      filter_upwards [hbnhds] with w hw
      rw [wirtingerDerivOn_eq_tauCeti_of_mem_nhds (closedBall_mem_nhds_of_mem hw),
        wirtingerDerivOn_eq_tauCeti_of_mem_nhds (isOpen_ball.mem_nhds hw)]
    rw [wirtingerDerivOn_eq_tauCeti_of_mem_nhds hnhds,
      conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds hnhds,
      heq_conj.wirtingerDeriv_eq, heq_wirt.conjWirtingerDeriv_eq,
      ← wirtingerDerivOn_eq_tauCeti_of_mem_nhds hbnhds,
      ← conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds hbnhds]
    exact wirtingerDerivOn_conjWirtingerDerivOn_comm_of_isOpen isOpen_ball hz
      (hf.mono ball_subset_closedBall)
  intro z hz
  have hz_cl : z ∈ closure (ball (0 : ℂ) R) := by
    rwa [closure_ball (0 : ℂ) hR.ne']
  have hball_sub : ball (0 : ℂ) R ⊆ closedBall (0 : ℂ) R := ball_subset_closedBall
  have h1 : Tendsto
      (wirtingerDerivOn (closedBall (0 : ℂ) R) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (𝓝[ball (0 : ℂ) R] z)
      (𝓝 (wirtingerDerivOn (closedBall (0 : ℂ) R)
        (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z)) :=
    (hc1 z hz).mono_left (nhdsWithin_mono z hball_sub)
  have h2 : Tendsto
      (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (wirtingerDerivOn (closedBall (0 : ℂ) R) f))
      (𝓝[ball (0 : ℂ) R] z)
      (𝓝 (conjWirtingerDerivOn (closedBall (0 : ℂ) R)
        (wirtingerDerivOn (closedBall (0 : ℂ) R) f) z)) :=
    (hc2 z hz).mono_left (nhdsWithin_mono z hball_sub)
  have : (𝓝[ball (0 : ℂ) R] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hball hw).symm))

end Wirtinger

/-! ### 2. Hölder Seminorms, Norms, and `C^{k+α}(D_R)` Regularity -/

section HolderNorms

/-- Supremum norm `|f|_D = sup_{z ∈ D} ‖f z‖` on the closed disk `D_R = closedBall 0 R`. -/
noncomputable def diskSupNorm {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) (f : ℂ → E) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' closedBall (0 : ℂ) R)

/-- Unapplied defining equation for `diskSupNorm`. -/
theorem diskSupNorm_def {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) (f : ℂ → E) :
    diskSupNorm R f = sSup ((fun z ↦ ‖f z‖) '' closedBall (0 : ℂ) R) := by
  rfl

/-- The `α`-Hölder seminorm `H_α[f]` on the closed disk `D_R = closedBall 0 R`, expressed via
Mathlib's `nnHolderNorm` on the subtype `closedBall (0 : ℂ) R`. -/
noncomputable def holderSeminorm {E : Type*} [MetricSpace E]
    (α : ℝ≥0) (R : ℝ) (f : ℂ → E) : ℝ :=
  (nnHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f) : ℝ)

/-- Unapplied defining equation for `holderSeminorm`. -/
theorem holderSeminorm_def {E : Type*} [MetricSpace E]
    (α : ℝ≥0) (R : ℝ) (f : ℂ → E) :
    holderSeminorm α R f = (nnHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f) : ℝ) := by
  rfl

/-- `holderSeminorm` is always nonnegative. -/
theorem holderSeminorm_nonneg {E : Type*} [MetricSpace E]
    (α : ℝ≥0) (R : ℝ) (f : ℂ → E) : 0 ≤ holderSeminorm α R f :=
  NNReal.coe_nonneg _

/-- The algebra norm `‖f‖ = |f|_D + (2R)^α H_α[f]` on `C^α(D_R)` (Section 2.1 of the paper). -/
noncomputable def diskHolderNorm {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (f : ℂ → E) : ℝ :=
  diskSupNorm R f + (2 * R) ^ (α : ℝ) * holderSeminorm α R f

/-- Unapplied defining equation for `diskHolderNorm`. -/
theorem diskHolderNorm_def {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (f : ℂ → E) :
    diskHolderNorm α R f = diskSupNorm R f + (2 * R) ^ (α : ℝ) * holderSeminorm α R f := by
  rfl

/-- Higher-order seminorm `‖f‖^{(k)} = max_{i + j = k} ‖∂^i ∂̄^j f‖` on `C^{k+α}(D_R)`
(Section 2.2 of the paper). -/
noncomputable def diskCkNorm (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    (fun i ↦ diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f))

/-- Unapplied defining equation for `diskCkNorm`. -/
theorem diskCkNorm_def (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    diskCkNorm k α R f =
      (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
        (fun i ↦ diskHolderNorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) := by
  rfl

/-- For `k = 0`, `diskCkNorm 0 α R f = diskHolderNorm α R f`. -/
@[simp]
theorem diskCkNorm_zero (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    diskCkNorm 0 α R f = diskHolderNorm α R f := by
  simp [diskCkNorm_def]

/-- Predicate that `f : ℂ → ℂ` belongs to `C^{k+α}(D_R)`: `f` is `C^k` on `closedBall 0 R`
and every `k`-th order Wirtinger derivative `∂^i ∂̄^j f` (`i + j = k`) is `α`-Hölder on
`closedBall 0 R`. -/
def IsDiskCkAlpha (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ k f (closedBall (0 : ℂ) R) ∧
    ∀ i j : ℕ, i + j = k →
      MemHolder α
        ((closedBall (0 : ℂ) R).domRestrict (wirtingerIter (closedBall (0 : ℂ) R) i j f))

/-- Unapplied defining equation for `IsDiskCkAlpha`. -/
theorem isDiskCkAlpha_def (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    IsDiskCkAlpha k α R f =
      (ContDiffOn ℝ k f (closedBall (0 : ℂ) R) ∧
        ∀ i j : ℕ, i + j = k →
          MemHolder α
            ((closedBall (0 : ℂ) R).domRestrict
              (wirtingerIter (closedBall (0 : ℂ) R) i j f))) := by
  rfl

/-- Characterization of `IsDiskCkAlpha`. -/
@[simp]
theorem isDiskCkAlpha_iff {k : ℕ} {α : ℝ≥0} {R : ℝ} {f : ℂ → ℂ} :
    IsDiskCkAlpha k α R f ↔
      ContDiffOn ℝ k f (closedBall (0 : ℂ) R) ∧
        ∀ i j : ℕ, i + j = k →
          MemHolder α
            ((closedBall (0 : ℂ) R).domRestrict
              (wirtingerIter (closedBall (0 : ℂ) R) i j f)) := by
  rfl

/-- Predicate that `f : ℂ → ℂ` belongs to `C_0^{k+α}(D_R)`: `f ∈ C^{k+α}(D_R)` and all
Wirtinger derivatives of order `≤ k - 1` vanish at the origin (for `k ≥ 1`; vacuous for `k = 0`). -/
def IsDiskCkAlphaZero (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) : Prop :=
  IsDiskCkAlpha k α R f ∧
    ∀ i j : ℕ, i + j < k → wirtingerIter (closedBall (0 : ℂ) R) i j f 0 = 0

/-- Unapplied defining equation for `IsDiskCkAlphaZero`. -/
theorem isDiskCkAlphaZero_def (k : ℕ) (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    IsDiskCkAlphaZero k α R f =
      (IsDiskCkAlpha k α R f ∧
        ∀ i j : ℕ, i + j < k → wirtingerIter (closedBall (0 : ℂ) R) i j f 0 = 0) := by
  rfl

/-- Characterization of `IsDiskCkAlphaZero`. -/
@[simp]
theorem isDiskCkAlphaZero_iff {k : ℕ} {α : ℝ≥0} {R : ℝ} {f : ℂ → ℂ} :
    IsDiskCkAlphaZero k α R f ↔
      IsDiskCkAlpha k α R f ∧
        ∀ i j : ℕ, i + j < k → wirtingerIter (closedBall (0 : ℂ) R) i j f 0 = 0 := by
  rfl

/-- `HolderOnWith` on `closedBall 0 R` for `f` implies `holderSeminorm α R f ≤ C`. -/
theorem holderSeminorm_le_of_holderOnWith {E : Type*} [MetricSpace E]
    {α C : ℝ≥0} {R : ℝ} {f : ℂ → E}
    (hf : HolderOnWith C α f (closedBall (0 : ℂ) R)) :
    holderSeminorm α R f ≤ C := by
  rw [holderSeminorm_def]
  have hrest : HolderWith C α ((closedBall (0 : ℂ) R).domRestrict f) :=
    HolderWith.restrict_iff.mpr hf
  exact_mod_cast hrest.nnholderNorm_le

/-- `MemHolder` on `closedBall 0 R` gives the pointwise Hölder bound with constant
`holderSeminorm α R f`. -/
theorem norm_sub_le_holderSeminorm {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {R : ℝ} {f : ℂ → E}
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f))
    {z z' : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R) :
    ‖f z - f z'‖ ≤ holderSeminorm α R f * ‖z - z'‖ ^ (α : ℝ) := by
  have h := hf.holderWith.dist_le (⟨z, hz⟩ : closedBall (0 : ℂ) R)
    (⟨z', hz'⟩ : closedBall (0 : ℂ) R)
  simpa only [domRestrict_apply, dist_eq_norm, Subtype.dist_eq, holderSeminorm_def] using h

/-- `diskSupNorm` bounds pointwise norms on `closedBall 0 R` for continuous functions. -/
theorem norm_le_diskSupNorm {E : Type*} [SeminormedAddCommGroup E]
    {R : ℝ} {f : ℂ → E} (hf : ContinuousOn f (closedBall (0 : ℂ) R))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ diskSupNorm R f := by
  rw [diskSupNorm_def]
  have hbdd : BddAbove ((fun w ↦ ‖f w‖) '' closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn hf.norm).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- `diskSupNorm R f ≤ M` when `0 ≤ R` and `‖f z‖ ≤ M` on `closedBall 0 R`. -/
theorem diskSupNorm_le {E : Type*} [SeminormedAddCommGroup E]
    {R M : ℝ} (hR : 0 ≤ R) {f : ℂ → E}
    (hf : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) :
    diskSupNorm R f ≤ M := by
  rw [diskSupNorm_def]
  apply csSup_le
  · exact ⟨‖f 0‖, 0, mem_closedBall_self hR, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hf z hz

/-- `diskSupNorm R f` is nonnegative when `0 ≤ R` and `f` is continuous on `closedBall 0 R`. -/
theorem diskSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {R : ℝ} (hR : 0 ≤ R) {f : ℂ → E} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) :
    0 ≤ diskSupNorm R f :=
  (norm_nonneg (f 0)).trans (norm_le_diskSupNorm hf (mem_closedBall_self hR))

end HolderNorms

/-! ### 3. Wirtinger Taylor Polynomial -/

section Taylor

/-- Degree-`k` Wirtinger Taylor polynomial of `f` at `z` evaluated at `ζ`:
`P_k(ζ, z) = ∑_{l=0}^k (1/l!) ∑_{i+j=l} (l choose i) ∂^i ∂̄^j f(z) (ζ - z)^i (ζ̄ - z̄)^j`
`= ∑_{l=0}^k ∑_{i=0}^l (1/(i! (l-i)!)) ∂^i ∂̄^{l-i} f(z) (ζ - z)^i (ζ̄ - z̄)^{l-i}`. -/
noncomputable def wirtingerTaylor (s : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (ζ z : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (k + 1),
    ∑ i ∈ Finset.range (l + 1),
      (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
        wirtingerIter s i (l - i) f z * (ζ - z) ^ i * (conj (ζ - z)) ^ (l - i)

/-- Unapplied defining equation for `wirtingerTaylor`. -/
theorem wirtingerTaylor_def (s : Set ℂ) (k : ℕ) (f : ℂ → ℂ) :
    wirtingerTaylor s k f = fun ζ z ↦
      ∑ l ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.range (l + 1),
          (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter s i (l - i) f z * (ζ - z) ^ i * (conj (ζ - z)) ^ (l - i) := by
  rfl

/-- Evaluation formula for `wirtingerTaylor`. -/
theorem wirtingerTaylor_apply (s : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (ζ z : ℂ) :
    wirtingerTaylor s k f ζ z =
      ∑ l ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.range (l + 1),
          (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter s i (l - i) f z * (ζ - z) ^ i * (conj (ζ - z)) ^ (l - i) := by
  rfl

/-- The degree-0 Wirtinger Taylor polynomial is the constant `f z`. -/
@[simp]
theorem wirtingerTaylor_zero (s : Set ℂ) (f : ℂ → ℂ) (ζ z : ℂ) :
    wirtingerTaylor s 0 f ζ z = f z := by
  simp [wirtingerTaylor_apply]

/-- Successor identity splitting off the homogeneous degree `k + 1` term of `wirtingerTaylor`. -/
theorem wirtingerTaylor_succ (s : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (ζ z : ℂ) :
    wirtingerTaylor s (k + 1) f ζ z =
      wirtingerTaylor s k f ζ z +
        ∑ i ∈ Finset.range (k + 2),
          (((Nat.factorial i * Nat.factorial (k + 1 - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter s i (k + 1 - i) f z * (ζ - z) ^ i * (conj (ζ - z)) ^ (k + 1 - i) := by
  simp only [wirtingerTaylor_apply, Finset.sum_range_succ]

/-- Binomial-coefficient form `1 / (i! (l-i)!) = (l choose i) / l!`. -/
theorem inv_factorial_mul_factorial_eq_choose (l i : ℕ) (hi : i ≤ l) :
    (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) =
      ((Nat.choose l i : ℂ) / (Nat.factorial l : ℂ)) := by
  have hchoose := Nat.choose_mul_factorial_mul_factorial hi
  have hfl : (Nat.factorial l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfi : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfli : (Nat.factorial (l - i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - i))
  have hmul : (Nat.choose l i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (l - i) : ℂ) =
      (Nat.factorial l : ℂ) := by exact_mod_cast hchoose
  rw [Nat.cast_mul]
  field_simp [hfl, hfi, hfli]
  linear_combination hmul.symm

end Taylor

/-! ### 4. Cauchy–Green, Boundary, and Higher-Order Integral Operators -/

section IntegralOperators

/-- Domain Cauchy–Green operator `T_Δ f(z) = (-1/(2πi)) ∫_Δ f(ζ)/(ζ-z) dζ̄∧dζ`
`= (1/π) ∫_Δ (z - ζ)⁻¹ f(ζ) dA(ζ)` (using `dζ̄ ∧ dζ = 2i dA`). -/
noncomputable def cauchyGreenDomainOp (Δ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ ζ in Δ, (z - ζ)⁻¹ * f ζ

/-- Unapplied defining equation for `cauchyGreenDomainOp`. -/
theorem cauchyGreenDomainOp_def (Δ : Set ℂ) (f : ℂ → ℂ) :
    cauchyGreenDomainOp Δ f = fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ ζ in Δ, (z - ζ)⁻¹ * f ζ := by
  rfl

/-- Evaluation formula for `cauchyGreenDomainOp`. -/
@[simp]
theorem cauchyGreenDomainOp_apply (Δ : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyGreenDomainOp Δ f z = (Real.pi : ℂ)⁻¹ * ∫ ζ in Δ, (z - ζ)⁻¹ * f ζ := by
  rfl

/-- Disk Cauchy–Green operator `T f(z)` on `D_R = closedBall 0 R`. -/
noncomputable def cauchyGreenOp (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  cauchyGreenDomainOp (ball (0 : ℂ) R) f z

/-- Unapplied defining equation for `cauchyGreenOp`. -/
theorem cauchyGreenOp_def (R : ℝ) (f : ℂ → ℂ) :
    cauchyGreenOp R f = fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) R, (z - ζ)⁻¹ * f ζ := by
  rfl

/-- Evaluation formula for `cauchyGreenOp`. -/
@[simp]
theorem cauchyGreenOp_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyGreenOp R f z = (Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) R, (z - ζ)⁻¹ * f ζ := by
  rfl

/-- `cauchyGreenOp` equals `TauCeti.cauchyTransform` of the indicator of `ball 0 R`. -/
theorem cauchyGreenOp_eq_tauCeti_cauchyTransform (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyGreenOp R f z = TauCeti.cauchyTransform ((ball (0 : ℂ) R).indicator f) z := by
  rw [cauchyGreenOp_apply, TauCeti.cauchyTransform_apply, smul_eq_mul]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  congr 1; funext ζ
  by_cases hζ : ζ ∈ ball (0 : ℂ) R <;> simp [hζ]

/-- `ball c R` and `closedBall c R` agree almost everywhere under Lebesgue measure on `ℂ`. -/
theorem ball_ae_eq_closedBall (c : ℂ) (R : ℝ) :
    (ball c R : Set ℂ) =ᵐ[volume] closedBall c R := by
  have hmeas_zero : volume (sphere c R) = 0 := by
    have hdiff : closedBall c R \ ball c R = sphere c R := closedBall_sdiff_ball
    have hfin : volume (ball c R) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    rw [← hdiff, measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hfin,
      Complex.volume_closedBall, Complex.volume_ball, tsub_self]
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hemp : ball c R \ closedBall c R = ∅ := Set.sdiff_eq_empty.mpr ball_subset_closedBall
    rw [hemp, measure_empty]
  · rw [closedBall_sdiff_ball]
    exact hmeas_zero

/-- `cauchyGreenOp` can equally be integrated over `closedBall 0 R` (sphere has measure zero). -/
theorem cauchyGreenOp_eq_setIntegral_closedBall (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyGreenOp R f z = (Real.pi : ℂ)⁻¹ * ∫ ζ in closedBall (0 : ℂ) R, (z - ζ)⁻¹ * f ζ := by
  rw [cauchyGreenOp_apply]
  congr 1
  exact setIntegral_congr_set (ball_ae_eq_closedBall (0 : ℂ) R)

/-- Conjugate Cauchy–Green operator `T̄ f(z) = conj (T (conj f) z)`. -/
noncomputable def conjCauchyGreenOp (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (cauchyGreenOp R (fun ζ ↦ conj (f ζ)) z)

/-- Unapplied defining equation for `conjCauchyGreenOp`. -/
theorem conjCauchyGreenOp_def (R : ℝ) (f : ℂ → ℂ) :
    conjCauchyGreenOp R f = fun z ↦ conj (cauchyGreenOp R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- Evaluation formula for `conjCauchyGreenOp`. -/
@[simp]
theorem conjCauchyGreenOp_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conjCauchyGreenOp R f z = conj (cauchyGreenOp R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- Cauchy boundary integral `S f(z) = (1/(2πi)) ∮_{|ζ|=R} f(ζ)/(ζ - z) dζ`. -/
noncomputable def cauchyBoundaryOp (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), R), (ζ - z)⁻¹ * f ζ

/-- Unapplied defining equation for `cauchyBoundaryOp`. -/
theorem cauchyBoundaryOp_def (R : ℝ) (f : ℂ → ℂ) :
    cauchyBoundaryOp R f =
      fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), R), (ζ - z)⁻¹ * f ζ := by
  rfl

/-- Evaluation formula for `cauchyBoundaryOp`. -/
@[simp]
theorem cauchyBoundaryOp_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    cauchyBoundaryOp R f z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C((0 : ℂ), R), (ζ - z)⁻¹ * f ζ := by
  rfl

/-- Conjugate Cauchy boundary integral `S̄ f(z) = conj (S (conj f) z)`. -/
noncomputable def conjCauchyBoundaryBarOp (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (cauchyBoundaryOp R (fun ζ ↦ conj (f ζ)) z)

/-- Unapplied defining equation for `conjCauchyBoundaryBarOp`. -/
theorem conjCauchyBoundaryBarOp_def (R : ℝ) (f : ℂ → ℂ) :
    conjCauchyBoundaryBarOp R f =
      fun z ↦ conj (cauchyBoundaryOp R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- Evaluation formula for `conjCauchyBoundaryBarOp`. -/
@[simp]
theorem conjCauchyBoundaryBarOp_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conjCauchyBoundaryBarOp R f z = conj (cauchyBoundaryOp R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- The boundary operator `S_b f(z) = (1/(2πi)) ∫_{|ζ|=R} f(ζ)/(ζ - z) dζ̄`
(Section 3.1 of the paper). -/
noncomputable def conjCauchyBoundaryOp (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      conj (deriv (circleMap (0 : ℂ) R) θ) * ((circleMap (0 : ℂ) R θ - z)⁻¹ *
        f (circleMap (0 : ℂ) R θ))

/-- Unapplied defining equation for `conjCauchyBoundaryOp`. -/
theorem conjCauchyBoundaryOp_def (R : ℝ) (f : ℂ → ℂ) :
    conjCauchyBoundaryOp R f = fun z ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) * ((circleMap (0 : ℂ) R θ - z)⁻¹ *
            f (circleMap (0 : ℂ) R θ)) := by
  rfl

/-- Evaluation formula for `conjCauchyBoundaryOp`. -/
@[simp]
theorem conjCauchyBoundaryOp_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conjCauchyBoundaryOp R f z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (deriv (circleMap (0 : ℂ) R) θ) * ((circleMap (0 : ℂ) R θ - z)⁻¹ *
            f (circleMap (0 : ℂ) R θ)) := by
  rfl

/-- Higher-order singular integral operator `^{k+2} T_Δ f(z)` on a bounded domain `Δ`, using the
Taylor expansion of `f` within a reference domain `s`:
`^{k+2} T_Δ f(z) = (-(k+1)! / (2πi)) ∫_Δ (f(ζ) - P_k(ζ, z)) / (ζ - z)^{k+2} dζ̄∧dζ`
`= -((k+1)! / π) ∫_Δ (f(ζ) - P_k(ζ, z)) / (ζ - z)^{k+2} dA(ζ)`. -/
noncomputable def highOrderCauchyDomainOp (s Δ : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(((Nat.factorial (k + 1) : ℕ) : ℂ) / (Real.pi : ℂ)) *
    ∫ ζ in Δ, (f ζ - wirtingerTaylor s k f ζ z) / (ζ - z) ^ (k + 2)

/-- Unapplied defining equation for `highOrderCauchyDomainOp`. -/
theorem highOrderCauchyDomainOp_def (s Δ : Set ℂ) (k : ℕ) (f : ℂ → ℂ) :
    highOrderCauchyDomainOp s Δ k f = fun z ↦
      -(((Nat.factorial (k + 1) : ℕ) : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in Δ, (f ζ - wirtingerTaylor s k f ζ z) / (ζ - z) ^ (k + 2) := by
  rfl

/-- Evaluation formula for `highOrderCauchyDomainOp`. -/
@[simp]
theorem highOrderCauchyDomainOp_apply (s Δ : Set ℂ) (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    highOrderCauchyDomainOp s Δ k f z =
      -(((Nat.factorial (k + 1) : ℕ) : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in Δ, (f ζ - wirtingerTaylor s k f ζ z) / (ζ - z) ^ (k + 2) := by
  rfl

/-- Disk higher-order singular integral operator `^{k+2} T f(z)` on `D_R = closedBall 0 R`.
For `k = 0`, this is `^2 T f(z) = -(1/π) ∫_D (f(ζ) - f(z)) / (ζ - z)^2 dA(ζ)`. -/
noncomputable def highOrderCauchyOp (k : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  highOrderCauchyDomainOp (closedBall (0 : ℂ) R) (ball (0 : ℂ) R) k f z

/-- Unapplied defining equation for `highOrderCauchyOp`. -/
theorem highOrderCauchyOp_def (k : ℕ) (R : ℝ) (f : ℂ → ℂ) :
    highOrderCauchyOp k R f = fun z ↦
      -(((Nat.factorial (k + 1) : ℕ) : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in ball (0 : ℂ) R,
          (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ z) / (ζ - z) ^ (k + 2) := by
  rfl

/-- Evaluation formula for `highOrderCauchyOp`. -/
@[simp]
theorem highOrderCauchyOp_apply (k : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    highOrderCauchyOp k R f z =
      -(((Nat.factorial (k + 1) : ℕ) : ℂ) / (Real.pi : ℂ)) *
        ∫ ζ in ball (0 : ℂ) R,
          (f ζ - wirtingerTaylor (closedBall (0 : ℂ) R) k f ζ z) / (ζ - z) ^ (k + 2) := by
  rfl

/-- For `k = 0`, `highOrderCauchyOp 0 R f` is `^2 T f(z) = -(1/π) ∫_D (f(ζ) - f(z))/(ζ-z)^2 dA`. -/
theorem highOrderCauchyOp_zero_apply (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    highOrderCauchyOp 0 R f z =
      -(Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) R, (f ζ - f z) / (ζ - z) ^ 2 := by
  simp [highOrderCauchyOp_apply, div_eq_mul_inv]

/-- Conjugate higher-order operator `^{k+2} T̄ f(z) = conj (^{k+2} T (conj f) z)`. -/
noncomputable def conjHighOrderCauchyOp (k : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (highOrderCauchyOp k R (fun ζ ↦ conj (f ζ)) z)

/-- Unapplied defining equation for `conjHighOrderCauchyOp`. -/
theorem conjHighOrderCauchyOp_def (k : ℕ) (R : ℝ) (f : ℂ → ℂ) :
    conjHighOrderCauchyOp k R f =
      fun z ↦ conj (highOrderCauchyOp k R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- Evaluation formula for `conjHighOrderCauchyOp`. -/
@[simp]
theorem conjHighOrderCauchyOp_apply (k : ℕ) (R : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conjHighOrderCauchyOp k R f z = conj (highOrderCauchyOp k R (fun ζ ↦ conj (f ζ)) z) := by
  rfl

/-- Iterated operator `T^ν T̄^μ h` (first `μ` applications of `T̄`, then `ν` of `T`). -/
noncomputable def iteratedCauchyOp (R : ℝ) (ν μ : ℕ) (h : ℂ → ℂ) : ℂ → ℂ :=
  (cauchyGreenOp R)^[ν] ((conjCauchyGreenOp R)^[μ] h)

/-- Unapplied defining equation for `iteratedCauchyOp`. -/
theorem iteratedCauchyOp_def (R : ℝ) (ν μ : ℕ) (h : ℂ → ℂ) :
    iteratedCauchyOp R ν μ h = (cauchyGreenOp R)^[ν] ((conjCauchyGreenOp R)^[μ] h) := by
  rfl

/-- `iteratedCauchyOp R 0 0 h = h`. -/
@[simp]
theorem iteratedCauchyOp_zero_zero (R : ℝ) (h : ℂ → ℂ) :
    iteratedCauchyOp R 0 0 h = h := by
  rfl

/-- `iteratedCauchyOp R (ν + 1) μ h = T (T^ν T̄^μ h)`. -/
@[simp]
theorem iteratedCauchyOp_succ_left (R : ℝ) (ν μ : ℕ) (h : ℂ → ℂ) :
    iteratedCauchyOp R (ν + 1) μ h = cauchyGreenOp R (iteratedCauchyOp R ν μ h) := by
  simp [iteratedCauchyOp_def, Function.iterate_succ_apply']

/-- `iteratedCauchyOp R 0 (μ + 1) h = T̄ (T̄^μ h)`. -/
@[simp]
theorem iteratedCauchyOp_zero_succ (R : ℝ) (μ : ℕ) (h : ℂ → ℂ) :
    iteratedCauchyOp R 0 (μ + 1) h = conjCauchyGreenOp R (iteratedCauchyOp R 0 μ h) := by
  simp [iteratedCauchyOp_def, Function.iterate_succ_apply']

end IntegralOperators

/-! ### 5. Jet Spaces for Nonlinear Systems -/

section JetSpaces

/-- Single-order Wirtinger jet coordinates of order `p` for an `n`-component map `u : ℂ → ℂ^n`:
indexed by component `j : Fin n` and holomorphic differentiation order `i : Fin (p + 1)`
(representing `∂^i ∂̄^{p-i} u_j`), equipped with the product supremum norm `|v| = max |v_j|`. -/
abbrev OrderJet (p n : ℕ) : Type := Fin n → Fin (p + 1) → ℂ

/-- Total `(m - 1)`-jet space `∏_{p < m} ℂ^{n(p+1)}` for an `m`-th order system in `n` unknowns,
equipped with the supremum norm (`Pi.norm_def`). -/
abbrev JetSpace (m n : ℕ) : Type := (p : Fin m) → OrderJet p.1 n

/-- Domain `Ω = D_R × JetSpace m n` of the right-hand side `a(z, u, D^1 u, ..., D^{m-1} u)`. -/
abbrev JetInput (m n : ℕ) : Type := ℂ × JetSpace m n

/-- Evaluation of the `(m - 1)`-jet `(u, D^1 u, ..., D^{m-1} u)` of `u : ℂ → (Fin n → ℂ)`
within `s ⊆ ℂ` at point `z : ℂ`. -/
noncomputable def jetEval (s : Set ℂ) (m n : ℕ) (u : ℂ → (Fin n → ℂ)) (z : ℂ) : JetSpace m n :=
  fun p j i ↦ wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ u w j) z

/-- Unapplied defining equation for `jetEval`. -/
theorem jetEval_def (s : Set ℂ) (m n : ℕ) (u : ℂ → (Fin n → ℂ)) :
    jetEval s m n u =
      fun z p j i ↦ wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ u w j) z := by
  rfl

/-- Evaluation formula for `jetEval`. -/
@[simp]
theorem jetEval_apply (s : Set ℂ) (m n : ℕ) (u : ℂ → (Fin n → ℂ)) (z : ℂ)
    (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    jetEval s m n u z p j i = wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ u w j) z := by
  rfl

/-- Domain `Ω_R = closedBall 0 R ×ˢ univ` in `JetInput m n`. -/
noncomputable def jetDomain (m n : ℕ) (R : ℝ) : Set (JetInput m n) :=
  closedBall (0 : ℂ) R ×ˢ (Set.univ : Set (JetSpace m n))

/-- Unapplied defining equation for `jetDomain`. -/
theorem jetDomain_def (m n : ℕ) (R : ℝ) :
    jetDomain m n R = closedBall (0 : ℂ) R ×ˢ (Set.univ : Set (JetSpace m n)) := by
  rfl

/-- Membership characterization for `jetDomain`. -/
@[simp]
theorem mem_jetDomain_iff {m n : ℕ} {R : ℝ} {q : JetInput m n} :
    q ∈ jetDomain m n R ↔ q.1 ∈ closedBall (0 : ℂ) R := by
  simp [jetDomain_def]

/-- Class `C^{1+α}` regularity of a nonlinear right-hand side `a : JetInput m n → (Fin n → ℂ)`
on `Ω_R = closedBall 0 R ×ˢ univ`: `a` is `C^1` on `jetDomain m n R` and its Fréchet derivative
is `α`-Hölder on every compact subset `closedBall 0 R ×ˢ closedBall 0 M`. -/
def IsRhsC1Alpha (m n : ℕ) (α : ℝ≥0) (R : ℝ) (a : JetInput m n → (Fin n → ℂ)) : Prop :=
  ContDiffOn ℝ 1 a (jetDomain m n R) ∧
    ∀ M : ℝ, 0 ≤ M →
      MemHolder α
        ((closedBall (0 : ℂ) R ×ˢ closedBall (0 : JetSpace m n) M).domRestrict
          (fderivWithin ℝ a (jetDomain m n R)))

/-- Unapplied defining equation for `IsRhsC1Alpha`. -/
theorem isRhsC1Alpha_def (m n : ℕ) (α : ℝ≥0) (R : ℝ) (a : JetInput m n → (Fin n → ℂ)) :
    IsRhsC1Alpha m n α R a =
      (ContDiffOn ℝ 1 a (jetDomain m n R) ∧
        ∀ M : ℝ, 0 ≤ M →
          MemHolder α
            ((closedBall (0 : ℂ) R ×ˢ closedBall (0 : JetSpace m n) M).domRestrict
              (fderivWithin ℝ a (jetDomain m n R)))) := by
  rfl

/-- Characterization of `IsRhsC1Alpha`. -/
@[simp]
theorem isRhsC1Alpha_iff {m n : ℕ} {α : ℝ≥0} {R : ℝ} {a : JetInput m n → (Fin n → ℂ)} :
    IsRhsC1Alpha m n α R a ↔
      ContDiffOn ℝ 1 a (jetDomain m n R) ∧
        ∀ M : ℝ, 0 ≤ M →
          MemHolder α
            ((closedBall (0 : ℂ) R ×ˢ closedBall (0 : JetSpace m n) M).domRestrict
              (fderivWithin ℝ a (jetDomain m n R))) := by
  rfl

end JetSpaces

end Papers.arxiv_2206_08314
