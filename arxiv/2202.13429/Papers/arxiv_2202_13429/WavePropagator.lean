module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizuo Liu, Wei Cai, "DeepPropNet -- A
   Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators",
   arXiv:2202.13429, https://arxiv.org/abs/2202.13429v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.Duhamel
public import Mathlib.Topology.Algebra.Support

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Constant-Speed Wave Propagator and Recursive Time-Block Decomposition

This module formalizes Section 1 (`sec:evoop`) of Liu and Cai (2022), *DeepPropNet -- A Recursive
Deep Propagator Neural Network for Learning Evolution PDE Operators* (`arXiv:2202.13429`).

Using the paper's spatial-first argument convention `(x, t)` for `u f : ℝ → ℝ → ℝ`, we formalize:

1. **Inhomogeneous 1D wave PDE**: the residual `waveResidual c u f x t` for
   `\partial_{tt} u - c^2 \partial_{xx} u = f`, together with classical global and half-open
   solution predicates `IsWaveCauchySolution` and `IsWaveCauchySolutionOn`.
2. **Exact constant-speed d'Alembert--Duhamel propagator**: `wavePropagator c u₀ v₀ f x t`, proved
   equivalent (for `c ≠ 0`) to the time-rescaled `TauCeti.PDE.dAlembert` and
   `TauCeti.PDE.waveDuhamel` operators via `wavePropagator_eq_dAlembert_add_waveDuhamel`. From this
   bridge we deduce global and local representation/uniqueness (`eq_wavePropagator_of_wave_pde`,
   `eq_wavePropagator_of_wave_pde_on`) and existence for the homogeneous problem
   (`isWaveCauchySolution_wavePropagator_zero`).
3. **Time-block partition and recursive semigroup property**: uniform grid nodes `timeNode T N i`,
   the shifted block propagator `stepWavePropagator`, recursive state iteration
   `recursiveWaveState`, semigroup composition (`eq_stepWavePropagator_of_wave_pde`), and the
   inductive block recovery theorems (`recursiveWaveState_eq_of_wave_pde`,
   `eq_recursive_block_of_wave_pde`, `eq_recursive_timeNode_block_of_wave_pde`).
4. **Source erratum counterexample**: the published Duhamel term in `arXiv:2202.13429v1` prints
   the upper spatial integration limit as `x + c(t + \tau)` (`printedDalembFormula`) rather than
   `x + c(t - \tau)`. For the explicit continuous compactly supported source `erratumSource₁` on
   `[3/2, 5/2] × [0, 1]` with zero initial data and `c = 1`, we prove that the true solution at
   `(x, t) = (0, 1)` is `0` while `printedDalembFormula` is strictly positive, so the printed
   formula fails to solve the Cauchy problem.

## Main declarations

* `Papers.arxiv_2202_13429.waveResidual`,
  `Papers.arxiv_2202_13429.IsWaveCauchySolution`,
  `Papers.arxiv_2202_13429.IsWaveCauchySolutionOn`
* `Papers.arxiv_2202_13429.wavePropagator`,
  `Papers.arxiv_2202_13429.wavePropagator_eq_dAlembert_add_waveDuhamel`,
  `Papers.arxiv_2202_13429.eq_wavePropagator_of_wave_pde`,
  `Papers.arxiv_2202_13429.isWaveCauchySolution_wavePropagator_zero`
* `Papers.arxiv_2202_13429.timeNode`,
  `Papers.arxiv_2202_13429.stepWavePropagator`,
  `Papers.arxiv_2202_13429.recursiveWaveState`,
  `Papers.arxiv_2202_13429.eq_stepWavePropagator_of_wave_pde`,
  `Papers.arxiv_2202_13429.recursiveWaveState_eq_of_wave_pde`,
  `Papers.arxiv_2202_13429.eq_recursive_block_of_wave_pde`
* `Papers.arxiv_2202_13429.printedDalembFormula`,
  `Papers.arxiv_2202_13429.erratumSource₁`,
  `Papers.arxiv_2202_13429.erratumSource₁_def`,
  `Papers.arxiv_2202_13429.continuous_erratumSource₁`,
  `Papers.arxiv_2202_13429.support_erratumSource₁_subset`,
  `Papers.arxiv_2202_13429.hasCompactSupport_erratumSource₁`,
  `Papers.arxiv_2202_13429.wavePropagator_erratumSource₁_eq_zero`,
  `Papers.arxiv_2202_13429.printedDalembFormula_erratumSource₁_pos`,
  `Papers.arxiv_2202_13429.printedDalembFormula_erratumSource₁_ne`,
  `Papers.arxiv_2202_13429.not_isWaveCauchySolution_printedDalembFormula_erratumSource₁`

## Source correspondence

* `DeepPropNet6.tex`: Section 1,
  `waveResidual` / `IsWaveCauchySolution` (`\eqref{1dwave}`), `wavePropagator`
  (`\eqref{Dalemb}` repaired), `timeNode` (`\eqref{mesh}`), `stepWavePropagator` and
  `recursiveWaveState` (`\eqref{propag2}`).

## Formalization Notes

* `arXiv:2202.13429v1` (`DeepPropNet6.tex`, `\eqref{Dalemb}`, lines 127--131): the printed upper
  limit of the inner Duhamel spatial integral is `x + c(t + \tau)` instead of `x + c(t - \tau)`.
  Formalized in `printedDalembFormula` and refuted on genuine Cauchy data by `erratumSource₁`.
-/

@[expose] public section

namespace Papers.arxiv_2202_13429

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

/-! ### Inhomogeneous 1D wave PDE -/

section WavePDE

/-- Pointwise residual `\partial_{tt} u(x, t) - c^2 \partial_{xx} u(x, t) - f(x, t)` for the
one-dimensional inhomogeneous wave equation using spatial-first arguments `(x, t)`. -/
noncomputable def waveResidual (c : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (u x) s) t - c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x - f x t

/-- Unfolding lemma for `waveResidual`. -/
theorem waveResidual_def (c : ℝ) (u f : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveResidual c u f x t =
      deriv (fun s ↦ deriv (u x) s) t -
        c ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x - f x t :=
  rfl

/-- Classical global solution predicate for the 1D inhomogeneous wave PDE
`\partial_{tt} u - c^2 \partial_{xx} u = f` on `ℝ × ℝ`. -/
def IsWaveCauchySolution (c : ℝ) (u f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧ ∀ x t : ℝ, waveResidual c u f x t = 0

/-- Unfolding lemma for `IsWaveCauchySolution`. -/
theorem isWaveCauchySolution_def (c : ℝ) (u f : ℝ → ℝ → ℝ) :
    IsWaveCauchySolution c u f ↔
      ContDiff ℝ 2 (Function.uncurry u) ∧ ∀ x t : ℝ, waveResidual c u f x t = 0 :=
  Iff.rfl

/-- Classical local solution predicate for the 1D inhomogeneous wave PDE on `ℝ × [0, T)`. -/
def IsWaveCauchySolutionOn (T c : ℝ) (u f : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
    ∀ x : ℝ, ∀ t ∈ Ioo 0 T, waveResidual c u f x t = 0

/-- Unfolding lemma for `IsWaveCauchySolutionOn`. -/
theorem isWaveCauchySolutionOn_def (T c : ℝ) (u f : ℝ → ℝ → ℝ) :
    IsWaveCauchySolutionOn T c u f ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
        ∀ x : ℝ, ∀ t ∈ Ioo 0 T, waveResidual c u f x t = 0 :=
  Iff.rfl

/-- Any global classical solution restricts to a classical solution on `ℝ × [0, T)`. -/
theorem IsWaveCauchySolution.isWaveCauchySolutionOn {c : ℝ} {u f : ℝ → ℝ → ℝ}
    (h : IsWaveCauchySolution c u f) (T : ℝ) :
    IsWaveCauchySolutionOn T c u f :=
  ⟨h.1.contDiffOn, fun x t _ ↦ h.2 x t⟩

end WavePDE

/-! ### Exact constant-speed d'Alembert--Duhamel propagator -/

section WavePropagator

/-- Exact constant-speed d'Alembert--Duhamel propagator for
`\partial_{tt} u - c^2 \partial_{xx} u = f` with Cauchy data `u(x, 0) = u₀(x)` and
`\partial_t u(x, 0) = v₀(x)`. -/
noncomputable def wavePropagator (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
    (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) +
    (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ)

/-- Unfolding lemma for `wavePropagator`. -/
theorem wavePropagator_def (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wavePropagator c u₀ v₀ f x t =
      (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) +
        (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ) :=
  rfl

/-- At `t = 0`, `wavePropagator` recovers the initial displacement `u₀ x`. -/
@[simp, grind =]
theorem wavePropagator_time_zero (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    wavePropagator c u₀ v₀ f x 0 = u₀ x := by
  simp [wavePropagator_def]
  ring

/-- Simplification of `wavePropagator` when the forcing term `f` vanishes identically. -/
@[simp]
theorem wavePropagator_zero_source (c : ℝ) (u₀ v₀ : ℝ → ℝ) (x t : ℝ) :
    wavePropagator c u₀ v₀ 0 x t =
      (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) := by
  simp [wavePropagator_def]

/-- Simplification of `wavePropagator` when both initial Cauchy data vanish. -/
@[simp]
theorem wavePropagator_zero_data (c : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wavePropagator c 0 0 f x t =
      (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ) := by
  simp [wavePropagator_def]

/-- With zero Cauchy data and zero source, `wavePropagator` vanishes identically. -/
theorem wavePropagator_zero_all (c x t : ℝ) : wavePropagator c 0 0 0 x t = 0 := by
  simp [wavePropagator_def]

/-- Negating the wave speed `c` leaves `wavePropagator` unchanged. -/
theorem wavePropagator_neg_speed (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wavePropagator (-c) u₀ v₀ f x t = wavePropagator c u₀ v₀ f x t := by
  rw [wavePropagator_def, wavePropagator_def]
  have hinv : (2 * -c)⁻¹ = -(2 * c)⁻¹ := by
    rw [mul_neg, inv_neg]
  have h1 : u₀ (x - -c * t) + u₀ (x + -c * t) = u₀ (x - c * t) + u₀ (x + c * t) := by
    rw [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have h2 : (2 * -c)⁻¹ * (∫ ξ in x - -c * t..x + -c * t, v₀ ξ) =
      (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) := by
    rw [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, integral_symm (x - c * t) (x + c * t), hinv]
    ring
  have h3 : (2 * -c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - -c * (t - τ)..x + -c * (t - τ), f ξ τ) =
      (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ) := by
    have hin : ∀ τ, ∫ ξ in x - -c * (t - τ)..x + -c * (t - τ), f ξ τ =
        -∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ := fun τ ↦ by
      rw [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, integral_symm]
    simp_rw [hin, intervalIntegral.integral_neg]
    rw [hinv]
    ring
  rw [h1, h2, h3]

/-- Domain-of-dependence congruence for `wavePropagator`. -/
theorem wavePropagator_congr {c : ℝ} {u₀ u₀' v₀ v₀' : ℝ → ℝ} {f f' : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₀_left : u₀ (x - c * t) = u₀' (x - c * t))
    (hu₀_right : u₀ (x + c * t) = u₀' (x + c * t))
    (hv₀ : EqOn v₀ v₀' (uIcc (x - c * t) (x + c * t)))
    (hf : ∀ τ ∈ uIcc (0 : ℝ) t,
      ∀ ξ ∈ uIcc (x - c * (t - τ)) (x + c * (t - τ)), f ξ τ = f' ξ τ) :
    wavePropagator c u₀ v₀ f x t = wavePropagator c u₀' v₀' f' x t := by
  rw [wavePropagator_def, wavePropagator_def, hu₀_left, hu₀_right, integral_congr hv₀]
  congr 2
  exact integral_congr fun τ hτ ↦ integral_congr fun ξ hξ ↦ hf τ hτ ξ hξ

/-- Exact algebraic bridge between the constant-speed propagator `wavePropagator` and
`TauCeti.PDE.dAlembert` plus `TauCeti.PDE.waveDuhamel` via the time rescaling `s = c * t`. -/
theorem wavePropagator_eq_dAlembert_add_waveDuhamel {c : ℝ} (hc : c ≠ 0) (u₀ v₀ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    wavePropagator c u₀ v₀ f x t =
      TauCeti.PDE.dAlembert u₀ (c⁻¹ • v₀) (c * t) x +
        TauCeti.PDE.waveDuhamel (fun s ξ ↦ c⁻¹ ^ 2 * f ξ (s / c)) (c * t) x := by
  rw [wavePropagator_def, TauCeti.PDE.dAlembert_def, TauCeti.PDE.waveDuhamel_def]
  simp only [smul_eq_mul, Pi.smul_apply]
  have hd : (2 : ℝ)⁻¹ * (u₀ (x + c * t) + u₀ (x - c * t)) +
      (2 : ℝ)⁻¹ * (∫ y in x - c * t..x + c * t, c⁻¹ * v₀ y) =
      (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) := by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← mul_inv_rev, mul_comm c 2,
      add_comm (u₀ (x + c * t))]
  have hw : (2 : ℝ)⁻¹ * (∫ s in (0 : ℝ)..c * t, ∫ y in x - c * t + s..x + c * t - s,
      c⁻¹ ^ 2 * f y (s / c)) =
      (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ) := by
    have hin : ∀ τ : ℝ, ∫ y in x - c * t + c * τ..x + c * t - c * τ,
        c⁻¹ ^ 2 * f y ((c * τ) / c) =
        c⁻¹ ^ 2 * ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ := fun τ ↦ by
      rw [intervalIntegral.integral_const_mul, mul_div_cancel_left₀ τ hc]
      congr 1
      have ha : x - c * t + c * τ = x - c * (t - τ) := by ring
      have hb : x + c * t - c * τ = x + c * (t - τ) := by ring
      rw [ha, hb]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := t)
      (fun s ↦ ∫ y in x - c * t + s..x + c * t - s, c⁻¹ ^ 2 * f y (s / c)) hc
    simp only [mul_zero, smul_eq_mul] at hcomp
    have houter : (∫ τ in (0 : ℝ)..t, ∫ y in x - c * t + c * τ..x + c * t - c * τ,
        c⁻¹ ^ 2 * f y ((c * τ) / c)) =
        c⁻¹ ^ 2 * ∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ hin τ
    have heq := congrArg (c * ·) hcomp
    have hinv : c * (c⁻¹ * ∫ s in (0 : ℝ)..c * t, ∫ y in x - c * t + s..x + c * t - s,
        c⁻¹ ^ 2 * f y (s / c)) =
        ∫ s in (0 : ℝ)..c * t, ∫ y in x - c * t + s..x + c * t - s, c⁻¹ ^ 2 * f y (s / c) := by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [hinv, houter] at heq
    rw [← heq]
    have hcoeff : (2 : ℝ)⁻¹ * (c * (c⁻¹ ^ 2 *
        ∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ)) =
        ((2 : ℝ)⁻¹ * (c * c⁻¹ ^ 2)) *
          ∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t - τ), f ξ τ := by
      ring
    rw [hcoeff]
    congr 1
    field_simp [hc]
  rw [hd, hw, add_assoc]

/-- Specialization of `wavePropagator_eq_dAlembert_add_waveDuhamel` to zero forcing `f = 0`. -/
theorem wavePropagator_zero_eq_dAlembert {c : ℝ} (hc : c ≠ 0) (u₀ v₀ : ℝ → ℝ) (x t : ℝ) :
    wavePropagator c u₀ v₀ 0 x t = TauCeti.PDE.dAlembert u₀ (c⁻¹ • v₀) (c * t) x := by
  have h := wavePropagator_eq_dAlembert_add_waveDuhamel hc u₀ v₀ 0 x t
  have hzero : (fun s ξ ↦ c⁻¹ ^ 2 * (0 : ℝ → ℝ → ℝ) ξ (s / c)) = 0 := by
    ext s ξ
    simp
  rw [h, hzero, TauCeti.PDE.waveDuhamel_zero, add_zero]

private lemma contDiff_slice_time {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (x : ℝ) : ContDiff ℝ 2 (u x) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

private lemma deriv_comp_div_const {g : ℝ → ℝ} (hg : Differentiable ℝ g) {c : ℝ}
    (r : ℝ) : deriv (fun a ↦ g (a / c)) r = c⁻¹ * deriv g (r / c) := by
  have h1 : HasDerivAt (fun a : ℝ ↦ a / c) c⁻¹ r := by
    simpa [one_div] using (hasDerivAt_id r).div_const c
  have h2 := (hg (r / c)).hasDerivAt.scomp r h1
  change HasDerivAt (fun a ↦ g (a / c)) _ r at h2
  simpa [smul_eq_mul, mul_comm] using h2.deriv

private lemma deriv_deriv_comp_div_const {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {c : ℝ}
    (s : ℝ) :
    deriv (fun r ↦ deriv (fun a ↦ g (a / c)) r) s =
      c⁻¹ ^ 2 * deriv (fun q ↦ deriv g q) (s / c) := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hfun : (fun r ↦ deriv (fun a ↦ g (a / c)) r) = fun r ↦ c⁻¹ * deriv g (r / c) :=
    funext fun r ↦ deriv_comp_div_const hg1 r
  rw [hfun]
  have hd1 : HasDerivAt (fun a : ℝ ↦ a / c) c⁻¹ s := by
    simpa [one_div] using (hasDerivAt_id s).div_const c
  have hφ : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have h2 := ((hφ (s / c)).hasDerivAt.scomp s hd1).const_mul c⁻¹
  change HasDerivAt (fun r ↦ c⁻¹ * deriv g (r / c)) _ s at h2
  rw [h2.deriv]
  simp only [smul_eq_mul]
  ring

private lemma deriv_comp_mul_left_real {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c r : ℝ) :
    deriv (fun a ↦ g (c * a)) r = c * deriv g (c * r) := by
  have h1 : HasDerivAt (fun a : ℝ ↦ c * a) c r := by
    simpa using (hasDerivAt_id r).const_mul c
  have h2 := (hg (c * r)).hasDerivAt.scomp r h1
  change HasDerivAt (fun a ↦ g (c * a)) _ r at h2
  simpa [smul_eq_mul, mul_comm] using h2.deriv

private lemma deriv_deriv_comp_mul_left_real {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (c t : ℝ) :
    deriv (fun r ↦ deriv (fun a ↦ g (c * a)) r) t =
      c ^ 2 * deriv (fun r ↦ deriv g r) (c * t) := by
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hfun : (fun r ↦ deriv (fun a ↦ g (c * a)) r) = fun r ↦ c * deriv g (c * r) :=
    funext fun r ↦ deriv_comp_mul_left_real hg1 c r
  rw [hfun]
  have hd1 : HasDerivAt (fun a : ℝ ↦ c * a) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hφ : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have h2 := ((hφ (c * t)).hasDerivAt.scomp t hd1).const_mul c
  change HasDerivAt (fun r ↦ c * deriv g (c * r)) _ t at h2
  rw [h2.deriv]
  simp only [smul_eq_mul]
  ring

/-- **Representation and uniqueness theorem (non-zero speed).** Any global `C²` solution `u` of
`\partial_{tt} u - c^2 \partial_{xx} u = f` (`c ≠ 0`) with continuous source `f` equals
`wavePropagator` applied to its own Cauchy data `(u(·, 0), \partial_t u(·, 0))`. -/
theorem eq_wavePropagator_of_wave_pde_ne_zero {c : ℝ} (hc : c ≠ 0) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hf : Continuous (Function.uncurry f))
    (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0) (x t : ℝ) :
    u x t = wavePropagator c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f x t := by
  let U : ℝ → ℝ → ℝ := fun s y ↦ u y (s / c)
  let W : ℝ → ℝ → ℝ := fun s y ↦ c⁻¹ ^ 2 * f y (s / c)
  have hU : ContDiff ℝ 2 (Function.uncurry U) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Function.uncurry u (p.2, p.1 / c)
    exact hu.comp (contDiff_snd.prodMk (contDiff_fst.div_const c))
  have hW : Continuous (Function.uncurry W) := by
    change Continuous fun p : ℝ × ℝ ↦ c⁻¹ ^ 2 * Function.uncurry f (p.2, p.1 / c)
    exact continuous_const.mul (hf.comp (continuous_snd.prodMk (continuous_fst.div_const c)))
  have hU_pde : ∀ s y : ℝ,
      deriv (fun r ↦ deriv (fun a ↦ U a y) r) s = deriv (deriv (U s)) y + W s y := by
    intro s y
    have hdt : deriv (fun r ↦ deriv (fun a ↦ U a y) r) s =
        c⁻¹ ^ 2 * deriv (fun q ↦ deriv (u y) q) (s / c) :=
      deriv_deriv_comp_div_const (contDiff_slice_time hu y) s
    have hpde : deriv (fun q ↦ deriv (u y) q) (s / c) =
        c ^ 2 * deriv (fun z ↦ deriv (fun w ↦ u w (s / c)) z) y + f y (s / c) := by
      have h := hwave y (s / c)
      rw [waveResidual_def] at h
      linarith
    have hux : deriv (deriv (U s)) y =
        deriv (fun z ↦ deriv (fun w ↦ u w (s / c)) z) y := rfl
    rw [hdt, hpde, hux]
    change c⁻¹ ^ 2 * (c ^ 2 * deriv (deriv (U s)) y + f y (s / c)) =
      deriv (deriv (U s)) y + c⁻¹ ^ 2 * f y (s / c)
    rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel hU hW hU_pde (c * t) x
  have hU0 : U 0 = fun y ↦ u y 0 := by
    ext y
    simp [U]
  have hUt0 : (fun y ↦ deriv (fun s ↦ U s y) 0) = c⁻¹ • fun y ↦ deriv (u y) 0 := by
    ext y
    have hg : Differentiable ℝ (u y) := (contDiff_slice_time hu y).differentiable two_ne_zero
    simp [U, deriv_comp_div_const hg]
  have hUt : U (c * t) x = u x t := by
    simp [U, mul_div_cancel_left₀ t hc]
  rw [hUt, hU0, hUt0] at hrep
  rw [hrep, wavePropagator_eq_dAlembert_add_waveDuhamel hc]

/-- **Representation and uniqueness theorem.** For `0 < c`, any global `C²` solution `u` of
`\partial_{tt} u - c^2 \partial_{xx} u = f` with continuous `f` equals `wavePropagator` applied to
its Cauchy data `(u(·, 0), \partial_t u(·, 0))` for all `x t : ℝ`. -/
theorem eq_wavePropagator_of_wave_pde {c : ℝ} (hc : 0 < c) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hf : Continuous (Function.uncurry f))
    (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0) (x t : ℝ) :
    u x t = wavePropagator c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f x t :=
  eq_wavePropagator_of_wave_pde_ne_zero hc.ne' hu hf hwave x t

/-- Local representation theorem on `[0, T) × ℝ`: for `0 < c`, any `C²` solution `u` of
`\partial_{tt} u - c^2 \partial_{xx} u = f` on `ℝ × [0, T)` with continuous `f` equals
`wavePropagator` on `ℝ × [0, T)`. -/
theorem eq_wavePropagator_of_wave_pde_on {T c : ℝ} (hc : 0 < c) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ico 0 T))
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Ico 0 T))
    (hwave : ∀ x : ℝ, ∀ t ∈ Ioo 0 T, waveResidual c u f x t = 0)
    (hdiff0 : ∀ y : ℝ, DifferentiableAt ℝ (u y) 0) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u x t = wavePropagator c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f x t := by
  let U : ℝ → ℝ → ℝ := fun s y ↦ u y (s / c)
  let W : ℝ → ℝ → ℝ := fun s y ↦ c⁻¹ ^ 2 * f y (s / c)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1 / c)) (Ico 0 (c * T) ×ˢ univ)
      (univ ×ˢ Ico 0 T) := by
    rintro ⟨s, y⟩ ⟨hs, _⟩
    refine ⟨mem_univ y, div_nonneg hs.1 hc.le, ?_⟩
    exact (div_lt_iff₀ hc).2 (by simpa [mul_comm] using hs.2)
  have hU : ContDiffOn ℝ 2 (Function.uncurry U) (Ico 0 (c * T) ×ˢ univ) := by
    change ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Function.uncurry u (p.2, p.1 / c))
      (Ico 0 (c * T) ×ˢ univ)
    exact hu.comp (contDiff_snd.prodMk (contDiff_fst.div_const c)).contDiffOn hmaps
  have hW : ContinuousOn (Function.uncurry W) (Ico 0 (c * T) ×ˢ univ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ c⁻¹ ^ 2 * Function.uncurry f (p.2, p.1 / c))
      (Ico 0 (c * T) ×ˢ univ)
    exact continuousOn_const.mul
      (hf.comp (continuous_snd.prodMk (continuous_fst.div_const c)).continuousOn hmaps)
  have hU_pde : ∀ s ∈ Ioo 0 (c * T), ∀ y : ℝ,
      deriv (fun r ↦ deriv (fun a ↦ U a y) r) s = deriv (deriv (U s)) y + W s y := by
    intro s hs y
    have hs_div : s / c ∈ Ioo 0 T := ⟨div_pos hs.1 hc, (div_lt_iff₀ hc).2 (by linarith [hs.2])⟩
    have hnb : Ico 0 T ∈ 𝓝 (s / c) :=
      mem_nhds_iff.mpr ⟨Ioo 0 T, Ioo_subset_Ico_self, isOpen_Ioo, hs_div⟩
    have hslice_at : ContDiffAt ℝ 2 (u y) (s / c) := by
      have hsub : MapsTo (fun q : ℝ ↦ (y, q)) (Ico 0 T) (univ ×ˢ Ico 0 T) :=
        fun q hq ↦ ⟨mem_univ y, hq⟩
      exact (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn hsub).contDiffAt hnb
    have hderiv_phi : DifferentiableAt ℝ (fun a ↦ deriv (u y) a) (s / c) :=
      (hslice_at.derivWithin one_add_one_eq_two.le).differentiableAt one_ne_zero
    have h_ev : (fun r ↦ deriv (fun a ↦ U a y) r) =ᶠ[𝓝 s]
        fun r ↦ c⁻¹ * deriv (u y) (r / c) := by
      have hopen : IsOpen {r : ℝ | r / c ∈ Ioo 0 T} :=
        isOpen_Ioo.preimage (continuous_id.div_const c)
      filter_upwards [hopen.mem_nhds hs_div] with r hr
      have hr_at : DifferentiableAt ℝ (u y) (r / c) := by
        have hr_nb : Ico 0 T ∈ 𝓝 (r / c) :=
          mem_nhds_iff.mpr ⟨Ioo 0 T, Ioo_subset_Ico_self, isOpen_Ioo, hr⟩
        have hsub : MapsTo (fun q : ℝ ↦ (y, q)) (Ico 0 T) (univ ×ˢ Ico 0 T) :=
          fun q hq ↦ ⟨mem_univ y, hq⟩
        exact ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn hsub).contDiffAt
          hr_nb).differentiableAt two_ne_zero
      have hcomp := hr_at.hasDerivAt.scomp r
        (by simpa [one_div] using (hasDerivAt_id r).div_const c)
      change HasDerivAt (fun a ↦ U a y) _ r at hcomp
      simpa [smul_eq_mul, mul_comm] using hcomp.deriv
    have hdt : deriv (fun r ↦ deriv (fun a ↦ U a y) r) s =
        c⁻¹ ^ 2 * deriv (fun q ↦ deriv (u y) q) (s / c) := by
      rw [h_ev.deriv_eq]
      have hd1 : HasDerivAt (fun a : ℝ ↦ a / c) c⁻¹ s := by
        simpa [one_div] using (hasDerivAt_id s).div_const c
      have h2 := (hderiv_phi.hasDerivAt.scomp s hd1).const_mul c⁻¹
      change HasDerivAt (fun r ↦ c⁻¹ * deriv (u y) (r / c)) _ s at h2
      rw [h2.deriv]
      simp only [smul_eq_mul]
      ring
    have hpde : deriv (fun q ↦ deriv (u y) q) (s / c) =
        c ^ 2 * deriv (fun z ↦ deriv (fun w ↦ u w (s / c)) z) y + f y (s / c) := by
      have h := hwave y (s / c) hs_div
      rw [waveResidual_def] at h
      linarith
    have hux : deriv (deriv (U s)) y =
        deriv (fun z ↦ deriv (fun w ↦ u w (s / c)) z) y := rfl
    rw [hdt, hpde, hux]
    change c⁻¹ ^ 2 * (c ^ 2 * deriv (deriv (U s)) y + f y (s / c)) =
      deriv (deriv (U s)) y + c⁻¹ ^ 2 * f y (s / c)
    rw [mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  have hdiff0_U : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ U s y) 0 := fun y ↦ by
    have hy0 : HasDerivAt (u y) (deriv (u y) 0) ((0 : ℝ) / c) := by
      simpa only [zero_div] using (hdiff0 y).hasDerivAt
    have hcomp := hy0.scomp (0 : ℝ)
      (by simpa [one_div] using (hasDerivAt_id (0 : ℝ)).div_const c)
    change HasDerivAt (fun s ↦ U s y) _ 0 at hcomp
    exact hcomp.differentiableAt
  have hct : c * t ∈ Ico 0 (c * T) :=
    ⟨mul_nonneg hc.le ht.1, mul_lt_mul_of_pos_left ht.2 hc⟩
  have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico_deriv hU hW hU_pde hdiff0_U hct x
  have hU0 : U 0 = fun y ↦ u y 0 := by
    ext y
    simp [U]
  have hUt0 : (fun y ↦ deriv (fun s ↦ U s y) 0) = c⁻¹ • fun y ↦ deriv (u y) 0 := by
    ext y
    have hy0 : HasDerivAt (u y) (deriv (u y) 0) ((0 : ℝ) / c) := by
      simpa only [zero_div] using (hdiff0 y).hasDerivAt
    have hcomp := hy0.scomp (0 : ℝ)
      (by simpa [one_div] using (hasDerivAt_id (0 : ℝ)).div_const c)
    change HasDerivAt (fun s ↦ U s y) _ 0 at hcomp
    simpa [smul_eq_mul, mul_comm] using hcomp.deriv
  have hUt : U (c * t) x = u x t := by
    simp [U, mul_div_cancel_left₀ t hc.ne']
  rw [hUt, hU0, hUt0] at hrep
  rw [hrep, wavePropagator_eq_dAlembert_add_waveDuhamel hc.ne']

/-- **Homogeneous forward solution.** For `c ≠ 0`, `u₀ ∈ C²`, and `v₀ ∈ C¹`,
`wavePropagator c u₀ v₀ 0` is `C²` and solves `\partial_{tt} u - c^2 \partial_{xx} u = 0`. -/
theorem isWaveCauchySolution_wavePropagator_zero {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℝ → ℝ}
    (hu₀ : ContDiff ℝ 2 u₀) (hv₀ : ContDiff ℝ 1 v₀) :
    IsWaveCauchySolution c (wavePropagator c u₀ v₀ 0) 0 := by
  let d := TauCeti.PDE.dAlembert u₀ (c⁻¹ • v₀)
  have hd_eq : ∀ x t : ℝ, wavePropagator c u₀ v₀ 0 x t = d (c * t) x :=
    wavePropagator_zero_eq_dAlembert hc u₀ v₀
  have hv₀' : ContDiff ℝ 1 (c⁻¹ • v₀) := hv₀.const_smul c⁻¹
  have hd_C2 : ContDiff ℝ 2 (Function.uncurry d) :=
    TauCeti.PDE.contDiff_dAlembert hu₀ hv₀'
  refine ⟨?_, fun x t ↦ ?_⟩
  · have huncurry : Function.uncurry (wavePropagator c u₀ v₀ 0) =
        fun p : ℝ × ℝ ↦ Function.uncurry d (c * p.2, p.1) := by
      ext ⟨x, t⟩
      exact hd_eq x t
    rw [huncurry]
    exact hd_C2.comp ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst)
  · have hdt_fun : wavePropagator c u₀ v₀ 0 x = fun s ↦ d (c * s) x :=
      funext (hd_eq x)
    have hdx_fun : (fun z ↦ wavePropagator c u₀ v₀ 0 z t) = d (c * t) :=
      funext fun z ↦ hd_eq z t
    have hd_slice : ContDiff ℝ 2 (fun s ↦ d s x) :=
      hd_C2.comp (contDiff_id.prodMk contDiff_const)
    have hdt : deriv (fun s ↦ deriv (wavePropagator c u₀ v₀ 0 x) s) t =
        c ^ 2 * deriv (fun r ↦ deriv (fun a ↦ d a x) r) (c * t) := by
      rw [hdt_fun]
      exact deriv_deriv_comp_mul_left_real hd_slice c t
    have hwave := TauCeti.PDE.deriv_deriv_dAlembert hu₀ hv₀' (c * t) x
    rw [waveResidual_def, hdt, hdx_fun, hwave]
    change c ^ 2 * deriv (deriv (d (c * t))) x - c ^ 2 * deriv (deriv (d (c * t))) x - 0 = 0
    ring

/-- At `t = 0`, the time derivative of the homogeneous propagator `wavePropagator c u₀ v₀ 0`
equals the initial velocity `v₀`. -/
theorem deriv_wavePropagator_zero_at_zero {c : ℝ} (hc : c ≠ 0) {u₀ v₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) (hv₀ : Continuous v₀) (x : ℝ) :
    deriv (fun t ↦ wavePropagator c u₀ v₀ 0 x t) 0 = v₀ x := by
  have hfun : (fun t ↦ wavePropagator c u₀ v₀ 0 x t) =
      fun t ↦ TauCeti.PDE.dAlembert u₀ (c⁻¹ • v₀) (c * t) x :=
    funext (wavePropagator_zero_eq_dAlembert hc u₀ v₀ x)
  rw [hfun]
  have hv₀' : Continuous (c⁻¹ • v₀) := continuous_const.smul hv₀
  have hd := TauCeti.PDE.hasDerivAt_dAlembert_time hu₀ hv₀'
  have hdiff : Differentiable ℝ (fun s ↦ TauCeti.PDE.dAlembert u₀ (c⁻¹ • v₀) s x) :=
    fun s ↦ (hd s x).differentiableAt
  rw [deriv_comp_mul_left_real hdiff c 0, mul_zero,
    TauCeti.PDE.deriv_dAlembert_zero hu₀ hv₀' x]
  simp [hc]

end WavePropagator

/-! ### Time-block partition and recursive semigroup property -/

section TimePartition

/-- Uniform time-grid node `t_i = i * (T / N)` for a partition of `[0, T]` into `N` steps. -/
noncomputable def timeNode (T : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * (T / N)

/-- Unfolding lemma for `timeNode`. -/
theorem timeNode_def (T : ℝ) (N i : ℕ) : timeNode T N i = (i : ℝ) * (T / N) :=
  rfl

/-- The initial grid node is `t_0 = 0`. -/
@[simp]
theorem timeNode_zero (T : ℝ) (N : ℕ) : timeNode T N 0 = 0 := by
  simp [timeNode_def]

/-- For `N ≠ 0`, the final grid node equals `t_N = T`. -/
@[simp]
theorem timeNode_natCast (T : ℝ) {N : ℕ} (hN : N ≠ 0) : timeNode T N N = T := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [timeNode_def]
  field_simp [hNR]

/-- Step-advance identity `t_{i+1} = t_i + T / N`. -/
theorem timeNode_succ (T : ℝ) (N i : ℕ) :
    timeNode T N (i + 1) = timeNode T N i + T / N := by
  rw [timeNode_def, timeNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Additivity of uniform grid nodes `t_{i + j} = t_i + t_j`. -/
theorem timeNode_add (T : ℝ) (N i j : ℕ) :
    timeNode T N (i + j) = timeNode T N i + timeNode T N j := by
  rw [timeNode_def, timeNode_def, timeNode_def, Nat.cast_add]
  ring

/-- Monotonicity of `timeNode T N` when `0 ≤ T`. -/
theorem timeNode_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : Monotone (timeNode T N) := by
  intro i j hij
  rw [timeNode_def, timeNode_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hT (Nat.cast_nonneg N))

/-- Strict monotonicity of `timeNode T N` when `0 < T` and `0 < N`. -/
theorem timeNode_strictMono {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    StrictMono (timeNode T N) := by
  intro i j hij
  rw [timeNode_def, timeNode_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hT (Nat.cast_pos.mpr hN))

/-- Grid nodes with index `i ≤ N` lie in `[0, T]` when `0 ≤ T`. -/
theorem timeNode_mem_Icc {T : ℝ} {N i : ℕ} (hT : 0 ≤ T) (hi : i ≤ N) :
    timeNode T N i ∈ Icc 0 T := by
  refine ⟨mul_nonneg (Nat.cast_nonneg i) (div_nonneg hT (Nat.cast_nonneg N)), ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.le_zero.mp hi, hT]
  · calc
      timeNode T N i ≤ timeNode T N N := timeNode_mono hT N hi
      _ = T := timeNode_natCast T hN

end TimePartition

section Semigroup

/-- Time-shifted single-block wave propagator advancing from Cauchy data `(uInit, vInit)` at
time `tStart` over an elapsed interval `s` with shifted forcing `(ξ, τ) ↦ f ξ (tStart + τ)`. -/
noncomputable def stepWavePropagator (c : ℝ) (f : ℝ → ℝ → ℝ) (tStart : ℝ)
    (uInit vInit : ℝ → ℝ) (x s : ℝ) : ℝ :=
  wavePropagator c uInit vInit (fun ξ τ ↦ f ξ (tStart + τ)) x s

/-- Unfolding lemma for `stepWavePropagator`. -/
theorem stepWavePropagator_def (c : ℝ) (f : ℝ → ℝ → ℝ) (tStart : ℝ)
    (uInit vInit : ℝ → ℝ) (x s : ℝ) :
    stepWavePropagator c f tStart uInit vInit x s =
      wavePropagator c uInit vInit (fun ξ τ ↦ f ξ (tStart + τ)) x s :=
  rfl

/-- At zero elapsed time `s = 0`, `stepWavePropagator` returns `uInit x`. -/
@[simp]
theorem stepWavePropagator_zero (c : ℝ) (f : ℝ → ℝ → ℝ) (tStart : ℝ)
    (uInit vInit : ℝ → ℝ) (x : ℝ) :
    stepWavePropagator c f tStart uInit vInit x 0 = uInit x := by
  simp [stepWavePropagator_def]

/-- Starting at `tStart = 0`, `stepWavePropagator` coincides with `wavePropagator`. -/
@[simp]
theorem stepWavePropagator_at_zero_start (c : ℝ) (f : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (x s : ℝ) :
    stepWavePropagator c f 0 u₀ v₀ x s = wavePropagator c u₀ v₀ f x s := by
  simp [stepWavePropagator_def]

/-- Causal block congruence: for `0 ≤ s`, `stepWavePropagator` at elapsed time `s` depends on `f`
only through its values on the time slab `[tStart, tStart + s]`. -/
theorem stepWavePropagator_congr_block {c : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ} {tStart : ℝ}
    (uInit vInit : ℝ → ℝ) {x s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ ξ : ℝ, ∀ t ∈ Icc tStart (tStart + s), f₁ ξ t = f₂ ξ t) :
    stepWavePropagator c f₁ tStart uInit vInit x s =
      stepWavePropagator c f₂ tStart uInit vInit x s := by
  rw [stepWavePropagator_def, stepWavePropagator_def]
  refine wavePropagator_congr rfl rfl (fun _ _ ↦ rfl) fun τ hτ ξ _ ↦ ?_
  rw [uIcc_of_le hs] at hτ
  exact hf ξ (tStart + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

/-- Recursive Cauchy-state iterator over uniform time steps of length `dt`: step `k` holds
`(u_k, v_k)` obtained by iterating `stepWavePropagator` and its time-derivative at `s = dt`. -/
noncomputable def recursiveWaveState (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (dt : ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (u₀, v₀)
  | k + 1 =>
    let prev := recursiveWaveState c u₀ v₀ f dt k
    (fun y ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y dt,
      fun y ↦ deriv (fun s ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y s) dt)

/-- Base step `k = 0` of `recursiveWaveState`. -/
@[simp]
theorem recursiveWaveState_zero (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (dt : ℝ) :
    recursiveWaveState c u₀ v₀ f dt 0 = (u₀, v₀) :=
  rfl

/-- Inductive step `k + 1` of `recursiveWaveState`. -/
@[simp]
theorem recursiveWaveState_succ (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (dt : ℝ) (k : ℕ) :
    recursiveWaveState c u₀ v₀ f dt (k + 1) =
      let prev := recursiveWaveState c u₀ v₀ f dt k
      (fun y ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y dt,
        fun y ↦ deriv (fun s ↦ stepWavePropagator c f ((k : ℝ) * dt) prev.1 prev.2 y s) dt) :=
  rfl

/-- **Propagator semigroup composition.** For any `0 < c`, `C²` solution `u` of
`\partial_{tt} u - c^2 \partial_{xx} u = f` with continuous `f`, and any `tStart s : ℝ`,
`u x (tStart + s)` is given by `stepWavePropagator` from the Cauchy state at `tStart`. -/
theorem eq_stepWavePropagator_of_wave_pde {c : ℝ} (hc : 0 < c) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hf : Continuous (Function.uncurry f))
    (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0) (tStart x s : ℝ) :
    u x (tStart + s) =
      stepWavePropagator c f tStart (fun y ↦ u y tStart) (fun y ↦ deriv (u y) tStart) x s := by
  let uShift : ℝ → ℝ → ℝ := fun y r ↦ u y (tStart + r)
  let fShift : ℝ → ℝ → ℝ := fun y r ↦ f y (tStart + r)
  have huShift : ContDiff ℝ 2 (Function.uncurry uShift) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ Function.uncurry u (p.1, tStart + p.2)
    exact hu.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  have hfShift : Continuous (Function.uncurry fShift) := by
    change Continuous fun p : ℝ × ℝ ↦ Function.uncurry f (p.1, tStart + p.2)
    exact hf.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hwaveShift : ∀ y r : ℝ, waveResidual c uShift fShift y r = 0 := by
    intro y r
    have h1 : deriv (uShift y) = fun q ↦ deriv (u y) (tStart + q) := by
      ext q
      exact deriv_comp_const_add (u y) tStart q
    have h2 : deriv (fun q ↦ deriv (uShift y) q) r =
        deriv (fun q ↦ deriv (u y) q) (tStart + r) := by
      rw [h1]
      exact deriv_comp_const_add (deriv (u y)) tStart r
    have hx : deriv (fun z ↦ deriv (fun w ↦ uShift w r) z) y =
        deriv (fun z ↦ deriv (fun w ↦ u w (tStart + r)) z) y := rfl
    rw [waveResidual_def, h2, hx]
    exact hwave y (tStart + r)
  have hrep := eq_wavePropagator_of_wave_pde hc huShift hfShift hwaveShift x s
  have hu0 : (fun y ↦ uShift y 0) = fun y ↦ u y tStart := by
    ext y
    simp [uShift]
  have hv0 : (fun y ↦ deriv (uShift y) 0) = fun y ↦ deriv (u y) tStart := by
    ext y
    change deriv (fun r ↦ u y (tStart + r)) 0 = deriv (u y) tStart
    rw [deriv_comp_const_add (u y) tStart 0, add_zero]
  rw [hu0, hv0] at hrep
  exact hrep

/-- **Recursive state recovery.** For any `0 < c`, `C²` solution `u` of
`\partial_{tt} u - c^2 \partial_{xx} u = f` with continuous `f`, the `k`-th iterate of
`recursiveWaveState` from `(u(·, 0), \partial_t u(·, 0))` recovers
`(u(·, k·dt), \partial_t u(·, k·dt))`. -/
theorem recursiveWaveState_eq_of_wave_pde {c : ℝ} (hc : 0 < c) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hf : Continuous (Function.uncurry f))
    (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0) (dt : ℝ) (k : ℕ) :
    (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).1 =
        (fun y ↦ u y ((k : ℝ) * dt)) ∧
      (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).2 =
        (fun y ↦ deriv (u y) ((k : ℝ) * dt)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hstep : ∀ y s : ℝ,
        stepWavePropagator c f ((k : ℝ) * dt)
            (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).1
            (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).2 y s =
          u y ((k : ℝ) * dt + s) := by
      intro y s
      rw [ih1, ih2]
      exact (eq_stepWavePropagator_of_wave_pde hc hu hf hwave ((k : ℝ) * dt) y s).symm
    have hcast : ((k + 1 : ℕ) : ℝ) * dt = (k : ℝ) * dt + dt := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    constructor
    · ext y
      rw [recursiveWaveState_succ]
      dsimp only
      rw [hstep y dt, ← hcast]
    · ext y
      have hfun : (fun s ↦ stepWavePropagator c f ((k : ℝ) * dt)
          (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).1
          (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt k).2 y s) =
          fun s ↦ u y ((k : ℝ) * dt + s) := funext (hstep y)
      rw [recursiveWaveState_succ]
      dsimp only
      rw [hfun, hcast, deriv_comp_const_add (u y) ((k : ℝ) * dt) dt]

/-- **Recursive block reproduction.** Evaluating `stepWavePropagator` from the `i`-th recursive
state reproduces `u x t` on every block (for all `x t : ℝ`). -/
theorem eq_recursive_block_of_wave_pde {c : ℝ} (hc : 0 < c) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hf : Continuous (Function.uncurry f))
    (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0) (dt : ℝ) (i : ℕ) (x t : ℝ) :
    stepWavePropagator c f ((i : ℝ) * dt)
        (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt i).1
        (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f dt i).2
        x (t - (i : ℝ) * dt) = u x t := by
  have hstate := recursiveWaveState_eq_of_wave_pde hc hu hf hwave dt i
  rw [hstate.1, hstate.2]
  have hsemi :=
    (eq_stepWavePropagator_of_wave_pde hc hu hf hwave ((i : ℝ) * dt) x (t - (i : ℝ) * dt)).symm
  simpa [add_sub_cancel] using hsemi

/-- **Uniform time-grid block reproduction with causal block forcing.** On `[t_i, t_{i+1}]`,
evaluating `stepWavePropagator` at `t_i = timeNode T N i` with any source `fBlock` matching `f`
on `ℝ × [t_i, t_{i+1}]` reproduces `u x t`. -/
theorem eq_recursive_timeNode_block_of_wave_pde {c T : ℝ} (hc : 0 < c) {N : ℕ}
    {u f fBlock : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hf : Continuous (Function.uncurry f)) (hwave : ∀ x t : ℝ, waveResidual c u f x t = 0)
    (i : ℕ) (x t : ℝ) (ht : t ∈ Icc (timeNode T N i) (timeNode T N (i + 1)))
    (hfBlock : ∀ ξ : ℝ, ∀ τ ∈ Icc (timeNode T N i) (timeNode T N (i + 1)),
      fBlock ξ τ = f ξ τ) :
    stepWavePropagator c fBlock (timeNode T N i)
        (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f (T / N) i).1
        (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f (T / N) i).2
        x (t - timeNode T N i) = u x t := by
  have hs : 0 ≤ t - timeNode T N i := sub_nonneg.mpr ht.1
  have hcongr := stepWavePropagator_congr_block
    (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f (T / N) i).1
    (recursiveWaveState c (fun y ↦ u y 0) (fun y ↦ deriv (u y) 0) f (T / N) i).2
    (c := c) (tStart := timeNode T N i) (x := x) hs fun ξ τ hτ ↦ by
      refine hfBlock ξ τ ⟨hτ.1, hτ.2.trans ?_⟩
      simpa [add_sub_cancel] using ht.2
  rw [hcongr, timeNode_def]
  exact eq_recursive_block_of_wave_pde hc hu hf hwave (T / N) i x t

/-- Witness instantiating `recursiveWaveState_eq_of_wave_pde` on the homogeneous wave solution
generated by `C²` displacement `u₀` and `C¹` velocity `v₀`. -/
theorem recursiveWaveState_wavePropagator_zero {c : ℝ} (hc : 0 < c) {u₀ v₀ : ℝ → ℝ}
    (hu₀ : ContDiff ℝ 2 u₀) (hv₀ : ContDiff ℝ 1 v₀) (dt : ℝ) (k : ℕ) :
    (recursiveWaveState c u₀ v₀ 0 dt k).1 =
        (fun y ↦ wavePropagator c u₀ v₀ 0 y ((k : ℝ) * dt)) ∧
      (recursiveWaveState c u₀ v₀ 0 dt k).2 =
        (fun y ↦ deriv (wavePropagator c u₀ v₀ 0 y) ((k : ℝ) * dt)) := by
  have hsol := isWaveCauchySolution_wavePropagator_zero hc.ne' hu₀ hv₀
  have hu0 : (fun y ↦ wavePropagator c u₀ v₀ 0 y 0) = u₀ := by
    ext y
    exact wavePropagator_time_zero c u₀ v₀ 0 y
  have hv0 : (fun y ↦ deriv (wavePropagator c u₀ v₀ 0 y) 0) = v₀ := by
    ext y
    exact deriv_wavePropagator_zero_at_zero hc.ne'
      (hu₀.differentiable two_ne_zero) hv₀.continuous y
  have hrec := recursiveWaveState_eq_of_wave_pde hc hsol.1 continuous_const hsol.2 dt k
  rwa [hu0, hv0] at hrec

/-- Explicit inhomogeneous polynomial witness `(1 / 2) * t ^ 2` for `wavePropagator` and
`recursiveWaveState` with unit forcing `f = 1` and zero initial Cauchy data. -/
theorem wavePropagator_poly_witness {c : ℝ} (hc : 0 < c) (dt : ℝ) (k : ℕ) (x t : ℝ) :
    (1 / 2 : ℝ) * t ^ 2 = wavePropagator c 0 0 (fun _ _ ↦ 1) x t ∧
      (recursiveWaveState c 0 0 (fun _ _ ↦ 1) dt k).1 x = (1 / 2 : ℝ) * ((k : ℝ) * dt) ^ 2 := by
  let u : ℝ → ℝ → ℝ := fun _ s ↦ (1 / 2 : ℝ) * s ^ 2
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hu : ContDiff ℝ 2 (Function.uncurry u) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2 ^ 2
    exact contDiff_const.mul (contDiff_snd.pow 2)
  have hwave : ∀ y s : ℝ, waveResidual c u f y s = 0 := by
    intro y s
    have ht1 : deriv (u y) = fun r ↦ r := by
      ext r
      have hd : HasDerivAt (fun a : ℝ ↦ (1 / 2 : ℝ) * a ^ 2) r r := by
        simpa using (((hasDerivAt_id r).pow 2).const_mul (1 / 2 : ℝ))
      exact hd.deriv
    have ht2 : deriv (fun r ↦ deriv (u y) r) s = 1 := by
      rw [ht1]
      exact (hasDerivAt_id s).deriv
    have hx : deriv (fun w ↦ deriv (fun z ↦ u z s) w) y = 0 := by
      have hx1 : (fun w ↦ deriv (fun z ↦ u z s) w) = 0 := by
        ext w
        simp [u]
      rw [hx1]
      simp
    rw [waveResidual_def, ht2, hx]
    norm_num [f]
  have hu0 : (fun y ↦ u y 0) = 0 := by
    ext y
    simp [u]
  have hv0 : (fun y ↦ deriv (u y) 0) = 0 := by
    ext y
    have hd : HasDerivAt (fun a : ℝ ↦ (1 / 2 : ℝ) * a ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ))
    exact hd.deriv
  have hrep := eq_wavePropagator_of_wave_pde hc hu continuous_const hwave x t
  have hrec := recursiveWaveState_eq_of_wave_pde hc hu continuous_const hwave dt k
  rw [hu0, hv0] at hrep hrec
  exact ⟨hrep, congrFun hrec.1 x⟩

end Semigroup

/-! ### Source erratum #1 counterexample (`\eqref{Dalemb}`, lines 127--131) -/

section Erratum1

/-- The printed integral formula with upper spatial integration limit `x + c * (t + τ)`
instead of `x + c * (t - τ)`. -/
noncomputable def printedDalembFormula (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
    (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) +
    (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t + τ), f ξ τ)

/-- Unfolding lemma for `printedDalembFormula`. -/
theorem printedDalembFormula_def (c : ℝ) (u₀ v₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    printedDalembFormula c u₀ v₀ f x t =
      (2 : ℝ)⁻¹ * (u₀ (x - c * t) + u₀ (x + c * t)) +
        (2 * c)⁻¹ * (∫ ξ in x - c * t..x + c * t, v₀ ξ) +
        (2 * c)⁻¹ * (∫ τ in (0 : ℝ)..t, ∫ ξ in x - c * (t - τ)..x + c * (t + τ), f ξ τ) :=
  rfl

/-- Explicit continuous, nonnegative source supported inside `[3/2, 5/2] × [0, 1]` used to
refute `printedDalembFormula`. -/
noncomputable def erratumSource₁ (ξ τ : ℝ) : ℝ :=
  max 0 (1 - 4 * (ξ - 2) ^ 2) * max 0 (1 - 4 * (τ - 1 / 2) ^ 2)

/-- Unfolding lemma for `erratumSource₁`. -/
theorem erratumSource₁_def (ξ τ : ℝ) :
    erratumSource₁ ξ τ = max 0 (1 - 4 * (ξ - 2) ^ 2) * max 0 (1 - 4 * (τ - 1 / 2) ^ 2) :=
  rfl

/-- Pointwise nonnegativity of `erratumSource₁`. -/
theorem erratumSource₁_nonneg (ξ τ : ℝ) : 0 ≤ erratumSource₁ ξ τ :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

/-- Joint continuity of `Function.uncurry erratumSource₁`. -/
theorem continuous_erratumSource₁ : Continuous (Function.uncurry erratumSource₁) := by
  change Continuous fun p : ℝ × ℝ ↦
    max 0 (1 - 4 * (p.1 - 2) ^ 2) * max 0 (1 - 4 * (p.2 - 1 / 2) ^ 2)
  fun_prop

/-- The support of `Function.uncurry erratumSource₁` is contained in `[3/2, 5/2] × [0, 1]`. -/
theorem support_erratumSource₁_subset :
    Function.support (Function.uncurry erratumSource₁) ⊆ Icc (3 / 2 : ℝ) (5 / 2) ×ˢ Icc 0 1 := by
  intro ⟨ξ, τ⟩ hp
  rw [Function.mem_support, Function.uncurry_apply_pair, erratumSource₁_def] at hp
  have h1 : max 0 (1 - 4 * (ξ - 2) ^ 2) ≠ 0 := left_ne_zero_of_mul hp
  have h2 : max 0 (1 - 4 * (τ - 1 / 2) ^ 2) ≠ 0 := right_ne_zero_of_mul hp
  have hξ : 0 < 1 - 4 * (ξ - 2) ^ 2 := by
    by_contra hle
    exact h1 (max_eq_left (not_lt.mp hle))
  have hτ : 0 < 1 - 4 * (τ - 1 / 2) ^ 2 := by
    by_contra hle
    exact h2 (max_eq_left (not_lt.mp hle))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- `Function.uncurry erratumSource₁` has compact support. -/
theorem hasCompactSupport_erratumSource₁ :
    HasCompactSupport (Function.uncurry erratumSource₁) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    support_erratumSource₁_subset

/-- Outside `(3/2, 5/2)` in space (in particular for `ξ ≤ 3/2`), `erratumSource₁` vanishes. -/
private lemma erratumSource₁_eq_zero_of_le {ξ τ : ℝ} (hξ : ξ ≤ 3 / 2) :
    erratumSource₁ ξ τ = 0 := by
  rw [erratumSource₁_def]
  have hneg : 1 - 4 * (ξ - 2) ^ 2 ≤ 0 := by nlinarith
  simp [max_eq_left hneg]

/-- For `c = 1`, zero Cauchy data `(0, 0)`, and source `erratumSource₁`, the exact
d'Alembert--Duhamel solution at `(x, t) = (0, 1)` vanishes because the spatial cone
`[-(1 - τ), 1 - τ] ⊆ [-1, 1]` is disjoint from the support `[3/2, 5/2] × [0, 1]`. -/
theorem wavePropagator_erratumSource₁_eq_zero :
    wavePropagator 1 0 0 erratumSource₁ 0 1 = 0 := by
  rw [wavePropagator_zero_data]
  have hinner : ∀ τ ∈ uIcc (0 : ℝ) 1,
      ∫ ξ in 0 - 1 * (1 - τ)..0 + 1 * (1 - τ), erratumSource₁ ξ τ = 0 := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hcongr : (∫ ξ in 0 - 1 * (1 - τ)..0 + 1 * (1 - τ), erratumSource₁ ξ τ) =
        ∫ _ in 0 - 1 * (1 - τ)..0 + 1 * (1 - τ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      have hle : 0 - 1 * (1 - τ) ≤ 0 + 1 * (1 - τ) := by linarith [hτ.2]
      rw [uIcc_of_le hle] at hξ
      exact erratumSource₁_eq_zero_of_le (by linarith [hξ.2, hτ.1])
    rw [hcongr, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hinner]
  simp

/-- By contrast, `printedDalembFormula` at `(x, t) = (0, 1)` integrates over `[-(1 - τ), 1 + τ]`,
which overlaps `[3/2, 5/2] × [0, 1]` and gives a strictly positive value. -/
theorem printedDalembFormula_erratumSource₁_pos :
    0 < printedDalembFormula 1 0 0 erratumSource₁ 0 1 := by
  rw [printedDalembFormula_def]
  simp only [Pi.zero_apply, add_zero, mul_zero, intervalIntegral.integral_zero, zero_add,
    one_mul, zero_sub]
  refine mul_pos (by norm_num) ?_
  let g : ℝ → ℝ := fun τ ↦ ∫ ξ in -(1 - τ)..(1 + τ), erratumSource₁ ξ τ
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hF : ContinuousOn (Function.uncurry erratumSource₁) (Icc (-1 : ℝ) 2 ×ˢ Icc 0 1) :=
      continuous_erratumSource₁.continuousOn
    refine intervalIntegral.continuousOn_integral_of_continuousOn hF
      (continuousOn_const.sub continuousOn_id).neg (continuousOn_const.add continuousOn_id)
      (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hg_nonneg : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 ≤ g τ := fun τ hτ ↦
    intervalIntegral.integral_nonneg (by linarith [hτ.1]) fun ξ _ ↦ erratumSource₁_nonneg ξ τ
  have hg_pos : 0 < g (3 / 4) := by
    have hslice :
        ContinuousOn (fun ξ ↦ erratumSource₁ ξ (3 / 4)) (Icc (-(1 - 3 / 4)) (1 + 3 / 4)) :=
      (continuous_erratumSource₁.comp (continuous_id.prodMk continuous_const)).continuousOn
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) continuousOn_const hslice (fun ξ _ ↦ erratumSource₁_nonneg ξ (3 / 4))
        ⟨13 / 8, ⟨by norm_num, by norm_num⟩, by norm_num [erratumSource₁_def]⟩
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hg_cont hg_nonneg
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, hg_pos⟩

/-- The printed formula `printedDalembFormula` disagrees with the exact d'Alembert--Duhamel
solution at `(x, t) = (0, 1)` for `c = 1`, zero initial data, and `erratumSource₁`. -/
theorem printedDalembFormula_erratumSource₁_ne :
    printedDalembFormula 1 0 0 erratumSource₁ 0 1 ≠
      wavePropagator 1 0 0 erratumSource₁ 0 1 := by
  rw [wavePropagator_erratumSource₁_eq_zero]
  exact printedDalembFormula_erratumSource₁_pos.ne'

private lemma printedDalembFormula_erratumSource₁_zero_of_nonpos (y : ℝ) {t : ℝ} (ht : t ≤ 0) :
    printedDalembFormula 1 0 0 erratumSource₁ y t = 0 := by
  rw [printedDalembFormula_def]
  simp only [Pi.zero_apply, add_zero, mul_zero, intervalIntegral.integral_zero, zero_add,
    one_mul]
  have hout : (∫ τ in (0 : ℝ)..t, ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ) = 0 := by
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    have hcongr : (∫ τ in t..0, ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ) =
        ∫ _ in t..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht] at hτ
      have hτ0 : 1 - 4 * (τ - 1 / 2) ^ 2 ≤ 0 := by nlinarith [hτ.2]
      have hzero : ∀ ξ, erratumSource₁ ξ τ = 0 := fun ξ ↦ by
        rw [erratumSource₁_def, max_eq_left hτ0, mul_zero]
      simp [hzero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hout, mul_zero]

private lemma printedDalembFormula_erratumSource₁_abs_le (y t : ℝ) :
    |printedDalembFormula 1 0 0 erratumSource₁ y t| ≤ |t| ^ 2 := by
  rw [printedDalembFormula_def]
  simp only [Pi.zero_apply, add_zero, mul_zero, intervalIntegral.integral_zero, zero_add,
    one_mul]
  have hle1 : ∀ ξ τ : ℝ, ‖erratumSource₁ ξ τ‖ ≤ 1 := fun ξ τ ↦ by
    rw [Real.norm_of_nonneg (erratumSource₁_nonneg ξ τ), erratumSource₁_def]
    have h1 : max 0 (1 - 4 * (ξ - 2) ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith)
    have h2 : max 0 (1 - 4 * (τ - 1 / 2) ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith)
    exact (mul_le_mul h1 h2 (le_max_left _ _) zero_le_one).trans (by norm_num)
  have hinner : ∀ τ : ℝ, ‖∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ‖ ≤ 2 * |t| :=
    fun τ ↦ by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := y - (t - τ)) (b := y + (t + τ)) (f := fun ξ ↦ erratumSource₁ ξ τ) (C := 1)
        fun ξ _ ↦ hle1 ξ τ
      have hlen : |y + (t + τ) - (y - (t - τ))| = 2 * |t| := by
        rw [show y + (t + τ) - (y - (t - τ)) = 2 * t by ring, abs_mul, abs_two]
      rw [hlen, one_mul] at hb
      exact hb
  have houter : ‖∫ τ in (0 : ℝ)..t, ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ‖ ≤
      2 * |t| * |t| := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t)
      (f := fun τ ↦ ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ) (C := 2 * |t|)
      fun τ _ ↦ hinner τ
    simpa [sub_zero] using hb
  calc
    |(2 * 1)⁻¹ * ∫ τ in (0 : ℝ)..t, ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ|
        = (2 : ℝ)⁻¹ * ‖∫ τ in (0 : ℝ)..t,
            ∫ ξ in y - (t - τ)..y + (t + τ), erratumSource₁ ξ τ‖ := by
          rw [mul_one, abs_mul, abs_of_nonneg (by norm_num), Real.norm_eq_abs]
    _ ≤ (2 : ℝ)⁻¹ * (2 * |t| * |t|) := mul_le_mul_of_nonneg_left houter (by norm_num)
    _ = |t| ^ 2 := by ring

private lemma hasDerivAt_printedDalembFormula_erratumSource₁_zero (y : ℝ) :
    HasDerivAt (fun t ↦ printedDalembFormula 1 0 0 erratumSource₁ y t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm ?_
    (by simpa [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  intro t
  rw [printedDalembFormula_erratumSource₁_zero_of_nonpos y le_rfl]
  simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  by_cases ht : t = 0
  · subst ht
    simp
  · calc
      |t|⁻¹ * |printedDalembFormula 1 0 0 erratumSource₁ y t|
          ≤ |t|⁻¹ * |t| ^ 2 := mul_le_mul_of_nonneg_left
            (printedDalembFormula_erratumSource₁_abs_le y t) (inv_nonneg.mpr (abs_nonneg t))
      _ = |t| := by
            rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

/-- **Refutation of the printed d'Alembert--Duhamel formula.**
`printedDalembFormula 1 0 0 erratumSource₁` fails to be a global classical solution of
`\partial_{tt} u - \partial_{xx} u = erratumSource₁`. -/
theorem not_isWaveCauchySolution_printedDalembFormula_erratumSource₁ :
    ¬ IsWaveCauchySolution 1 (printedDalembFormula 1 0 0 erratumSource₁) erratumSource₁ := by
  rintro ⟨hu, hwave⟩
  have hrep := eq_wavePropagator_of_wave_pde zero_lt_one hu continuous_erratumSource₁ hwave 0 1
  have hu0 : (fun y ↦ printedDalembFormula 1 0 0 erratumSource₁ y 0) = 0 := by
    ext y
    exact printedDalembFormula_erratumSource₁_zero_of_nonpos y le_rfl
  have hv0 : (fun y ↦ deriv (printedDalembFormula 1 0 0 erratumSource₁ y) 0) = 0 := by
    ext y
    exact (hasDerivAt_printedDalembFormula_erratumSource₁_zero y).deriv
  rw [hu0, hv0] at hrep
  exact printedDalembFormula_erratumSource₁_ne hrep

/-- Stronger refutation on `ℝ × [0, 2)`: `printedDalembFormula 1 0 0 erratumSource₁` already
fails to be a classical solution of `\partial_{tt} u - \partial_{xx} u = erratumSource₁` on
the nonnegative time slab `[0, 2)`. -/
theorem not_isWaveCauchySolutionOn_printedDalembFormula_erratumSource₁ :
    ¬ IsWaveCauchySolutionOn 2 1 (printedDalembFormula 1 0 0 erratumSource₁) erratumSource₁ := by
  rintro ⟨hu, hwave⟩
  have hrep := eq_wavePropagator_of_wave_pde_on (T := 2) zero_lt_one hu
    continuous_erratumSource₁.continuousOn hwave
    (fun y ↦ (hasDerivAt_printedDalembFormula_erratumSource₁_zero y).differentiableAt)
    ⟨zero_le_one, one_lt_two⟩ 0
  have hu0 : (fun y ↦ printedDalembFormula 1 0 0 erratumSource₁ y 0) = 0 := by
    ext y
    exact printedDalembFormula_erratumSource₁_zero_of_nonpos y le_rfl
  have hv0 : (fun y ↦ deriv (printedDalembFormula 1 0 0 erratumSource₁ y) 0) = 0 := by
    ext y
    exact (hasDerivAt_printedDalembFormula_erratumSource₁_zero y).deriv
  rw [hu0, hv0] at hrep
  exact printedDalembFormula_erratumSource₁_ne hrep

end Erratum1

end Papers.arxiv_2202_13429
