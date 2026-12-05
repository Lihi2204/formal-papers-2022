module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_06467.ModularBurgers

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Energy Estimates and Interface Jump Equivalence for Multiple Shocks

This module formalizes the interface jump equivalence and moving-boundary mass and energy balance
laws of Section 2 of Pelinovsky and de Rijk (`arXiv:2205.06467`) for solutions
of the one-dimensional modular Burgers' equation $\partial_t u = \partial_x |u| + \partial_{xx} u$.

## Main declarations

* `Papers.arxiv_2205_06467.interface_deriv2_jump_of_neg_to_pos`,
  `Papers.arxiv_2205_06467.interface_deriv2_jump_of_pos_to_neg`,
  `Papers.arxiv_2205_06467.interface_deriv2_jump_iff_timeDeriv_eq`,
  `Papers.arxiv_2205_06467.interface_deriv2_jump_of_continuousAt_timeDeriv`: equivalence between
  continuity of $\partial_t u$ across a sign-switching interface $x_0$ and the second-derivative
  jump condition $[u_{xx}]^+_-(t, x_0) = -2 |u_x(t, x_0)|$.
* `Papers.arxiv_2205_06467.compactIntervalMass`,
  `Papers.arxiv_2205_06467.compactIntervalEnergy`,
  `Papers.arxiv_2205_06467.deriv_left_interface_nonneg`,
  `Papers.arxiv_2205_06467.deriv_right_interface_nonpos`: inter-interface mass and $L^2$-energy
  functionals and boundary slope signs.
* `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalMass`,
  `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalMass_of_modularBurgers`,
  `Papers.arxiv_2205_06467.deriv_compactIntervalMass_nonpos`,
  `Papers.arxiv_2205_06467.antitoneOn_compactIntervalMass`,
  `Papers.arxiv_2205_06467.strictAntiOn_compactIntervalMass`,
  `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalMass_of_neg`: moving-boundary mass balance
  and temporal monotonicity on positive and negative inter-interface regions.
* `Papers.arxiv_2205_06467.hasDerivAt_compactIntervalEnergy`,
  `Papers.arxiv_2205_06467.deriv_compactIntervalEnergy_nonpos`,
  `Papers.arxiv_2205_06467.deriv_compactIntervalEnergy_neg`,
  `Papers.arxiv_2205_06467.strictAntiOn_compactIntervalEnergy`: moving-boundary $L^2$-energy
  dissipation and strict temporal decrease.

## Source correspondence

- Paper: Dmitry E. Pelinovsky and Björn de Rijk, *Extinction of multiple shocks in the modular
  Burgers' equation* (`MBevaporation7.tex`, `arXiv:2205.06467`, updated 2022-06-16, Section 2
  `\label{sec-3}`).
- `\label{interface-eq}`: `interface_deriv2_jump_of_neg_to_pos`,
  `interface_deriv2_jump_of_pos_to_neg`, `interface_deriv2_jump_iff_timeDeriv_eq`,
  `interface_deriv2_jump_of_continuousAt_timeDeriv`.
- `\label{lin-Bur}`, `\label{reduction-1}`: `compactIntervalMass`,
  `deriv_left_interface_nonneg`, `deriv_right_interface_nonpos`, `hasDerivAt_compactIntervalMass`,
  `hasDerivAt_compactIntervalMass_of_modularBurgers`, `deriv_compactIntervalMass_nonpos`,
  `deriv_compactIntervalMass_neg_iff`, `antitoneOn_compactIntervalMass`,
  `strictAntiOn_compactIntervalMass`, `hasDerivAt_compactIntervalMass_of_neg`.
- `\label{reduction-2}`: `compactIntervalEnergy`, `hasDerivAt_compactIntervalEnergy`,
  `deriv_compactIntervalEnergy_nonpos`, `deriv_compactIntervalEnergy_neg`,
  `strictAntiOn_compactIntervalEnergy`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter MeasureTheory Set Topology

/-! ### Interface jump condition and $\partial_t u$-continuity equivalence -/

section InterfaceJumpEquivalence

private lemma eventually_eventually_nhds_of_nhdsGT {p : ℝ → Prop} {x₀ : ℝ}
    (h : ∀ᶠ y in 𝓝[>] x₀, p y) :
    ∀ᶠ y in 𝓝[>] x₀, ∀ᶠ z in 𝓝 y, p z := by
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp h
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx₀U), self_mem_nhdsWithin] with
    y hyU hygt
  filter_upwards [(hU_open.inter isOpen_Ioi).mem_nhds ⟨hyU, hygt⟩] with z hz
  exact hU_sub hz

private lemma eventually_eventually_nhds_of_nhdsLT {p : ℝ → Prop} {x₀ : ℝ}
    (h : ∀ᶠ y in 𝓝[<] x₀, p y) :
    ∀ᶠ y in 𝓝[<] x₀, ∀ᶠ z in 𝓝 y, p z := by
  obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp h
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hx₀U), self_mem_nhdsWithin] with
    y hyU hylt
  filter_upwards [(hU_open.inter isOpen_Iio).mem_nhds ⟨hyU, hylt⟩] with z hz
  exact hU_sub hz

private lemma deriv_nonneg_of_neg_to_pos {f : ℝ → ℝ} {x₀ : ℝ} (hf : DifferentiableAt ℝ f x₀)
    (hleft : ∀ᶠ y in 𝓝[<] x₀, f y < 0) (hright : ∀ᶠ y in 𝓝[>] x₀, 0 < f y) :
    0 ≤ deriv f x₀ := by
  have hf0 : f x₀ = 0 := le_antisymm
    (le_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hleft.mono fun _ hy ↦ hy.le))
    (ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hright.mono fun _ hy ↦ hy.le))
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt).2 ?_
  filter_upwards [self_mem_nhdsWithin, hright] with y hy hpos
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonneg hpos.le (sub_nonneg.mpr (mem_Ioi.mp hy).le)

private lemma deriv_nonpos_of_pos_to_neg {f : ℝ → ℝ} {x₀ : ℝ} (hf : DifferentiableAt ℝ f x₀)
    (hleft : ∀ᶠ y in 𝓝[<] x₀, 0 < f y) (hright : ∀ᶠ y in 𝓝[>] x₀, f y < 0) :
    deriv f x₀ ≤ 0 := by
  have hf0 : f x₀ = 0 := le_antisymm
    (le_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hright.mono fun _ hy ↦ hy.le))
    (ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hleft.mono fun _ hy ↦ hy.le))
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt).2 ?_
  filter_upwards [self_mem_nhdsWithin, hright] with y hy hneg
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr (mem_Ioi.mp hy).le)

/-- Across a negative-to-positive interface $x_0$ where $u(t, \cdot)$ is differentiable with
continuous spatial derivative, one-sided limits of $u_t$ and $u_{xx}$ satisfy
$u_t(t, x_0 + 0) - u_t(t, x_0 - 0) = 2 |u_x(t, x_0)| +
(u_{xx}(t, x_0 + 0) - u_{xx}(t, x_0 - 0))$. -/
theorem interface_deriv2_jump_of_neg_to_pos {u : ℝ → ℝ → ℝ}
    {t x₀ uxxPos uxxNeg utPos utNeg : ℝ}
    (hux_diff : DifferentiableAt ℝ (u t) x₀)
    (hux_cont : ContinuousAt (deriv (u t)) x₀)
    (huxx_pos : Tendsto (deriv (deriv (u t))) (𝓝[>] x₀) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t))) (𝓝[<] x₀) (𝓝 uxxNeg))
    (hut_pos : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[>] x₀) (𝓝 utPos))
    (hut_neg : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[<] x₀) (𝓝 utNeg))
    (hsign_neg : ∀ᶠ y in 𝓝[<] x₀, u t y < 0)
    (hsign_pos : ∀ᶠ y in 𝓝[>] x₀, 0 < u t y)
    (hpde_neg : ∀ᶠ y in 𝓝[<] x₀, modularBurgersResidual u t y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] x₀, modularBurgersResidual u t y = 0) :
    utPos - utNeg = 2 * |deriv (u t) x₀| + (uxxPos - uxxNeg) := by
  have hslope : 0 ≤ deriv (u t) x₀ := deriv_nonneg_of_neg_to_pos hux_diff hsign_neg hsign_pos
  have heq_pos : (fun y ↦ deriv (fun s ↦ u s y) t) =ᶠ[𝓝[>] x₀]
      fun y ↦ deriv (u t) y + deriv (deriv (u t)) y := by
    filter_upwards [eventually_eventually_nhds_of_nhdsGT hsign_pos, hpde_pos] with y hy hpde
    exact (modularBurgersResidual_eq_zero_iff_of_eventually_pos hy).mp hpde
  have heq_neg : (fun y ↦ deriv (fun s ↦ u s y) t) =ᶠ[𝓝[<] x₀]
      fun y ↦ -deriv (u t) y + deriv (deriv (u t)) y := by
    filter_upwards [eventually_eventually_nhds_of_nhdsLT hsign_neg, hpde_neg] with y hy hpde
    exact (modularBurgersResidual_eq_zero_iff_of_eventually_neg hy).mp hpde
  have hlim_pos : utPos = deriv (u t) x₀ + uxxPos := tendsto_nhds_unique hut_pos
    (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).add huxx_pos).congr' heq_pos.symm)
  have hlim_neg : utNeg = -deriv (u t) x₀ + uxxNeg := tendsto_nhds_unique hut_neg
    (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.add huxx_neg).congr' heq_neg.symm)
  rw [hlim_pos, hlim_neg, abs_of_nonneg hslope]
  ring

/-- Across a positive-to-negative interface $x_0$ where $u(t, \cdot)$ is differentiable with
continuous spatial derivative, one-sided limits of $u_t$ and $u_{xx}$ satisfy
$u_t(t, x_0 + 0) - u_t(t, x_0 - 0) = 2 |u_x(t, x_0)| +
(u_{xx}(t, x_0 + 0) - u_{xx}(t, x_0 - 0))$. -/
theorem interface_deriv2_jump_of_pos_to_neg {u : ℝ → ℝ → ℝ}
    {t x₀ uxxPos uxxNeg utPos utNeg : ℝ}
    (hux_diff : DifferentiableAt ℝ (u t) x₀)
    (hux_cont : ContinuousAt (deriv (u t)) x₀)
    (huxx_pos : Tendsto (deriv (deriv (u t))) (𝓝[>] x₀) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t))) (𝓝[<] x₀) (𝓝 uxxNeg))
    (hut_pos : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[>] x₀) (𝓝 utPos))
    (hut_neg : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[<] x₀) (𝓝 utNeg))
    (hsign_pos : ∀ᶠ y in 𝓝[<] x₀, 0 < u t y)
    (hsign_neg : ∀ᶠ y in 𝓝[>] x₀, u t y < 0)
    (hpde_pos : ∀ᶠ y in 𝓝[<] x₀, modularBurgersResidual u t y = 0)
    (hpde_neg : ∀ᶠ y in 𝓝[>] x₀, modularBurgersResidual u t y = 0) :
    utPos - utNeg = 2 * |deriv (u t) x₀| + (uxxPos - uxxNeg) := by
  have hslope : deriv (u t) x₀ ≤ 0 := deriv_nonpos_of_pos_to_neg hux_diff hsign_pos hsign_neg
  have heq_pos : (fun y ↦ deriv (fun s ↦ u s y) t) =ᶠ[𝓝[>] x₀]
      fun y ↦ -deriv (u t) y + deriv (deriv (u t)) y := by
    filter_upwards [eventually_eventually_nhds_of_nhdsGT hsign_neg, hpde_neg] with y hy hpde
    exact (modularBurgersResidual_eq_zero_iff_of_eventually_neg hy).mp hpde
  have heq_neg : (fun y ↦ deriv (fun s ↦ u s y) t) =ᶠ[𝓝[<] x₀]
      fun y ↦ deriv (u t) y + deriv (deriv (u t)) y := by
    filter_upwards [eventually_eventually_nhds_of_nhdsLT hsign_pos, hpde_pos] with y hy hpde
    exact (modularBurgersResidual_eq_zero_iff_of_eventually_pos hy).mp hpde
  have hlim_pos : utPos = -deriv (u t) x₀ + uxxPos := tendsto_nhds_unique hut_pos
    (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).neg.add huxx_pos).congr' heq_pos.symm)
  have hlim_neg : utNeg = deriv (u t) x₀ + uxxNeg := tendsto_nhds_unique hut_neg
    (((hux_cont.tendsto.mono_left nhdsWithin_le_nhds).add huxx_neg).congr' heq_neg.symm)
  rw [hlim_pos, hlim_neg, abs_of_nonpos hslope]
  ring

/-- Unified interface jump equivalence across any sign-switching interface $x_0$: when
$u_x(t, \cdot)$ is continuous at $x_0$, the one-sided limits of $u_t$ match if and only if
$[u_{xx}]^+_-(t, x_0) = -2 |u_x(t, x_0)|$. -/
theorem interface_deriv2_jump_iff_timeDeriv_eq {u : ℝ → ℝ → ℝ}
    {t x₀ uxxPos uxxNeg utPos utNeg : ℝ}
    (hux_diff : DifferentiableAt ℝ (u t) x₀)
    (hux_cont : ContinuousAt (deriv (u t)) x₀)
    (huxx_pos : Tendsto (deriv (deriv (u t))) (𝓝[>] x₀) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t))) (𝓝[<] x₀) (𝓝 uxxNeg))
    (hut_pos : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[>] x₀) (𝓝 utPos))
    (hut_neg : Tendsto (fun y ↦ deriv (fun s ↦ u s y) t) (𝓝[<] x₀) (𝓝 utNeg))
    (hsign : ((∀ᶠ y in 𝓝[<] x₀, u t y < 0) ∧ (∀ᶠ y in 𝓝[>] x₀, 0 < u t y)) ∨
      ((∀ᶠ y in 𝓝[<] x₀, 0 < u t y) ∧ (∀ᶠ y in 𝓝[>] x₀, u t y < 0)))
    (hpde_neg : ∀ᶠ y in 𝓝[<] x₀, modularBurgersResidual u t y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] x₀, modularBurgersResidual u t y = 0) :
    utPos = utNeg ↔ uxxPos - uxxNeg = -2 * |deriv (u t) x₀| := by
  have hrel : utPos - utNeg = 2 * |deriv (u t) x₀| + (uxxPos - uxxNeg) := by
    rcases hsign with ⟨hn, hp⟩ | ⟨hp, hn⟩
    · exact interface_deriv2_jump_of_neg_to_pos hux_diff hux_cont huxx_pos huxx_neg
        hut_pos hut_neg hn hp hpde_neg hpde_pos
    · exact interface_deriv2_jump_of_pos_to_neg hux_diff hux_cont huxx_pos huxx_neg
        hut_pos hut_neg hp hn hpde_neg hpde_pos
  constructor <;> intro h <;> linarith

/-- Automatic second-derivative jump condition $[u_{xx}]^+_-(t, x_0) = -2 |u_x(t, x_0)|$ across a
sign-switching interface $x_0$ whenever $y \mapsto u_t(t, y)$ is continuous at $x_0$. -/
theorem interface_deriv2_jump_of_continuousAt_timeDeriv {u : ℝ → ℝ → ℝ}
    {t x₀ uxxPos uxxNeg : ℝ}
    (hux_diff : DifferentiableAt ℝ (u t) x₀)
    (hux_cont : ContinuousAt (deriv (u t)) x₀)
    (hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) t) x₀)
    (huxx_pos : Tendsto (deriv (deriv (u t))) (𝓝[>] x₀) (𝓝 uxxPos))
    (huxx_neg : Tendsto (deriv (deriv (u t))) (𝓝[<] x₀) (𝓝 uxxNeg))
    (hsign : ((∀ᶠ y in 𝓝[<] x₀, u t y < 0) ∧ (∀ᶠ y in 𝓝[>] x₀, 0 < u t y)) ∨
      ((∀ᶠ y in 𝓝[<] x₀, 0 < u t y) ∧ (∀ᶠ y in 𝓝[>] x₀, u t y < 0)))
    (hpde_neg : ∀ᶠ y in 𝓝[<] x₀, modularBurgersResidual u t y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] x₀, modularBurgersResidual u t y = 0) :
    uxxPos - uxxNeg = -2 * |deriv (u t) x₀| :=
  (interface_deriv2_jump_iff_timeDeriv_eq hux_diff hux_cont huxx_pos huxx_neg
    (hut_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (hut_cont.tendsto.mono_left nhdsWithin_le_nhds)
    hsign hpde_neg hpde_pos).mp rfl

end InterfaceJumpEquivalence

/-! ### Compact-interval mass and energy functionals and endpoint slope signs -/

section MassAndEnergyDefs

/-- Compact-region mass functional $\int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x$ between two
consecutive interfaces $\xi_1(t)$ and $\xi_2(t)$. -/
def compactIntervalMass (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in ξ₁ t..ξ₂ t, u t x

theorem compactIntervalMass_def (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) :
    compactIntervalMass u ξ₁ ξ₂ = fun t ↦ ∫ x in ξ₁ t..ξ₂ t, u t x := by
  rfl

@[simp, grind =]
theorem compactIntervalMass_apply (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) (t : ℝ) :
    compactIntervalMass u ξ₁ ξ₂ t = ∫ x in ξ₁ t..ξ₂ t, u t x := by
  rfl

/-- Compact-region $L^2$-energy functional $\int_{\xi_1(t)}^{\xi_2(t)} u(t, x)^2\,\mathrm{d}x$
between two consecutive interfaces $\xi_1(t)$ and $\xi_2(t)$. -/
def compactIntervalEnergy (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in ξ₁ t..ξ₂ t, u t x ^ 2

theorem compactIntervalEnergy_def (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) :
    compactIntervalEnergy u ξ₁ ξ₂ = fun t ↦ ∫ x in ξ₁ t..ξ₂ t, u t x ^ 2 := by
  rfl

@[simp, grind =]
theorem compactIntervalEnergy_apply (u : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ → ℝ) (t : ℝ) :
    compactIntervalEnergy u ξ₁ ξ₂ t = ∫ x in ξ₁ t..ξ₂ t, u t x ^ 2 := by
  rfl

/-- Vanishing of `compactIntervalMass` when the moving endpoints coincide
($\xi_1(t) = \xi_2(t)$). -/
theorem compactIntervalMass_eq_zero_of_eq (u : ℝ → ℝ → ℝ) {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (h : ξ₁ t = ξ₂ t) :
    compactIntervalMass u ξ₁ ξ₂ t = 0 := by
  simp [compactIntervalMass_apply, h]

/-- Vanishing of `compactIntervalEnergy` when the moving endpoints coincide
($\xi_1(t) = \xi_2(t)$). -/
theorem compactIntervalEnergy_eq_zero_of_eq (u : ℝ → ℝ → ℝ) {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (h : ξ₁ t = ξ₂ t) :
    compactIntervalEnergy u ξ₁ ξ₂ t = 0 := by
  simp [compactIntervalEnergy_apply, h]

/-- Nonnegativity of `compactIntervalEnergy` whenever $\xi_1(t) \le \xi_2(t)$. -/
theorem compactIntervalEnergy_nonneg (u : ℝ → ℝ → ℝ) {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t ≤ ξ₂ t) :
    0 ≤ compactIntervalEnergy u ξ₁ ξ₂ t :=
  intervalIntegral.integral_nonneg hξ fun x _ ↦ sq_nonneg (u t x)

/-- At the left interface $\xi_1(t)$ of a positive region $(\xi_1(t), \xi_2(t))$, the spatial slope
satisfies $0 \le u_x(t, \xi_1(t))$. -/
theorem deriv_left_interface_nonneg {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hu_a : u t a = 0) (hu_pos : ∀ x ∈ Ioo a b, 0 < u t x)
    (hdiff : DifferentiableAt ℝ (u t) a) :
    0 ≤ deriv (u t) a := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt).2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hxa hxb
  rw [slope_def_field, hu_a, sub_zero]
  exact div_nonneg (hu_pos x ⟨hxa, hxb⟩).le (sub_nonneg.mpr (mem_Ioi.mp hxa).le)

/-- At the right interface $\xi_2(t)$ of a positive region $(\xi_1(t), \xi_2(t))$, the spatial slope
satisfies $u_x(t, \xi_2(t)) \le 0$. -/
theorem deriv_right_interface_nonpos {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hu_b : u t b = 0) (hu_pos : ∀ x ∈ Ioo a b, 0 < u t x)
    (hdiff : DifferentiableAt ℝ (u t) b) :
    deriv (u t) b ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt).1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with x hxb hxa
  rw [slope_def_field, hu_b, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hu_pos x ⟨hxa, hxb⟩).le (sub_nonpos.mpr (mem_Iio.mp hxb).le)

/-- At the left interface $a$ of a negative region $(a, b)$, the spatial slope satisfies
$u_x(t, a) \le 0$. -/
theorem deriv_left_interface_nonpos_of_neg {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hu_a : u t a = 0) (hu_neg : ∀ x ∈ Ioo a b, u t x < 0)
    (hdiff : DifferentiableAt ℝ (u t) a) :
    deriv (u t) a ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt).2 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hxa hxb
  rw [slope_def_field, hu_a, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hu_neg x ⟨hxa, hxb⟩).le
    (sub_nonneg.mpr (mem_Ioi.mp hxa).le)

/-- At the right interface $b$ of a negative region $(a, b)$, the spatial slope satisfies
$0 \le u_x(t, b)$. -/
theorem deriv_right_interface_nonneg_of_neg {u : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hu_b : u t b = 0) (hu_neg : ∀ x ∈ Ioo a b, u t x < 0)
    (hdiff : DifferentiableAt ℝ (u t) b) :
    0 ≤ deriv (u t) b := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff.hasDerivAt).1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with x hxb hxa
  rw [slope_def_field, hu_b, sub_zero]
  exact div_nonneg_of_nonpos (hu_neg x ⟨hxa, hxb⟩).le (sub_nonpos.mpr (mem_Iio.mp hxb).le)

/-- Strict positivity of `compactIntervalMass` on a positive inter-interface region. -/
theorem compactIntervalMass_pos {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_cont : ContinuousOn (u t) (Icc (ξ₁ t) (ξ₂ t)))
    (hu_b : u t (ξ₂ t) = 0)
    (hu_pos : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x) :
    0 < compactIntervalMass u ξ₁ ξ₂ t := by
  rw [compactIntervalMass_apply]
  refine intervalIntegral.integral_pos hξ hu_cont (fun x hx ↦ ?_) ?_
  · rcases hx.2.eq_or_lt with rfl | hlt
    · simp [hu_b]
    · exact (hu_pos x ⟨hx.1, hlt⟩).le
  · refine ⟨(ξ₁ t + ξ₂ t) / 2, ⟨by linarith, by linarith⟩, hu_pos _ ⟨by linarith, by linarith⟩⟩

/-- Strict positivity of `compactIntervalEnergy` whenever $u(t, \cdot)$ is continuous on
$[\xi_1(t), \xi_2(t)]$ and nonzero at some interior point. -/
theorem compactIntervalEnergy_pos {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_cont : ContinuousOn (u t) (Icc (ξ₁ t) (ξ₂ t)))
    (h_ne : ∃ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x ≠ 0) :
    0 < compactIntervalEnergy u ξ₁ ξ₂ t := by
  obtain ⟨x₀, hx₀, hne₀⟩ := h_ne
  rw [compactIntervalEnergy_apply]
  exact intervalIntegral.integral_pos hξ (hu_cont.pow 2)
    (fun x _ ↦ sq_nonneg (u t x)) ⟨x₀, Ioo_subset_Icc_self hx₀, sq_pos_of_ne_zero hne₀⟩

end MassAndEnergyDefs

/-! ### Moving-boundary differentiation helpers from space-time $C^1$ regularity -/

section MovingBoundaryHelpers

/-- Joint continuity and continuous space/time partial derivatives extracted from
`ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ)` on an open time set `I`. -/
theorem contDiffOn_time_space_derivs {u : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ)) :
    ContinuousOn (Function.uncurry u) (I ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ u s x) t) (I ×ˢ univ) ∧
      ContinuousOn (Function.uncurry fun t x ↦ deriv (u t) x) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t) ∧
      (∀ t ∈ I, ∀ x : ℝ, HasDerivAt (u t) (deriv (u t) x) x) := by
  have hopen : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hfderiv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p)
      (I ×ˢ univ) := hu.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hd_at : ∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry u) (t, x) := fun t ht x ↦
    (hu.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).differentiableAt
      (hopen.mem_nhds ⟨ht, mem_univ x⟩)
  have h_time : ∀ t ∈ I, ∀ x : ℝ,
      HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := fun t ht x ↦
    (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (s, x)) t (hd_at t ht x).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h_space : ∀ t ∈ I, ∀ x : ℝ,
      HasDerivAt (u t) (fderiv ℝ (Function.uncurry u) (t, x) (0, 1)) x := fun t ht x ↦
    (HasFDerivAt.comp_hasDerivAt (f := fun y ↦ (t, y)) x (hd_at t ht x).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id' x))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hu.continuousOn, ?_, ?_,
    fun t ht x ↦ (h_time t ht x).differentiableAt.hasDerivAt,
    fun t ht x ↦ (h_space t ht x).differentiableAt.hasDerivAt⟩
  · refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      hfderiv_cont).congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    exact (h_time t ht x).deriv
  · refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      hfderiv_cont).congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    exact (h_space t ht x).deriv

private lemma hasDerivAt_moving_integral_of_zero_endpoints
    {G Gt : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {I : Set ℝ} {t ξ₁' ξ₂' : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hG : ContinuousOn (Function.uncurry G) (I ×ˢ univ))
    (hGt : ContinuousOn (Function.uncurry Gt) (I ×ˢ univ))
    (hdG : ∀ s ∈ I, ∀ x : ℝ, HasDerivAt (fun τ ↦ G τ x) (Gt s x) s)
    (hξ₁ : HasDerivAt ξ₁ ξ₁' t) (hξ₂ : HasDerivAt ξ₂ ξ₂' t)
    (hG_ξ₁ : G t (ξ₁ t) = 0) (hG_ξ₂ : G t (ξ₂ t) = 0) :
    HasDerivAt (fun s ↦ ∫ x in ξ₁ s..ξ₂ s, G s x)
      (∫ x in ξ₁ t..ξ₂ t, Gt t x) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI t ht
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  have hsub_I : Icc (t - r / 2) (t + r / 2) ⊆ I := fun s hs ↦ hr_sub (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
  let A := min (ξ₁ t) (ξ₂ t) - 1
  let B := max (ξ₁ t) (ξ₂ t) + 1
  have hξ₁_mem : ∀ᶠ s in 𝓝 t, ξ₁ s ∈ Icc A B := hξ₁.continuousAt.eventually
    (Icc_mem_nhds (by dsimp [A]; linarith [min_le_left (ξ₁ t) (ξ₂ t)])
      (by dsimp [B]; linarith [le_max_left (ξ₁ t) (ξ₂ t)]))
  have hξ₂_mem : ∀ᶠ s in 𝓝 t, ξ₂ s ∈ Icc A B := hξ₂.continuousAt.eventually
    (Icc_mem_nhds (by dsimp [A]; linarith [min_le_right (ξ₁ t) (ξ₂ t)])
      (by dsimp [B]; linarith [le_max_right (ξ₁ t) (ξ₂ t)]))
  have hswap_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1))
      (Icc A B ×ˢ Icc (t - r / 2) (t + r / 2)) :=
    continuousOn_snd.prodMk continuousOn_fst
  have hswap_maps : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
      (Icc A B ×ˢ Icc (t - r / 2) (t + r / 2)) (I ×ˢ univ) :=
    fun p hp ↦ ⟨hsub_I hp.2, mem_univ p.1⟩
  have hd := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun x s ↦ G s x) (Ft := fun x s ↦ Gt s x) hδ_pos
    (hG.comp hswap_cont hswap_maps) (hGt.comp hswap_cont hswap_maps)
    (fun x _ s hs ↦ hdG s (hsub_I hs) x) hξ₁_mem hξ₂_mem hξ₁ hξ₂
  exact hd.congr_deriv (by rw [hG_ξ₁, hG_ξ₂]; ring)

end MovingBoundaryHelpers

/-! ### Mass balance `\eqref{reduction-1}` and monotonicity -/

section MassBalance

/-- Moving-boundary mass balance `\eqref{reduction-1}`: for a $C^1$ solution of the linear
advection-diffusion reduction $u_t = u_x + u_{xx}$ on $(\xi_1(t), \xi_2(t))$ vanishing at both
interfaces,
$\frac{\mathrm{d}}{\mathrm{d}t} \int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x =
u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$. -/
theorem hasDerivAt_compactIntervalMass {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {I : Set ℝ}
    {t ξ₁' ξ₂' : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ₁ : HasDerivAt ξ₁ ξ₁' t) (hξ₂ : HasDerivAt ξ₂ ξ₂' t)
    (hξ_le : ξ₁ t ≤ ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (huxx_diff : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      deriv (fun s ↦ u s x) t = deriv (u t) x + deriv (deriv (u t)) x) :
    HasDerivAt (compactIntervalMass u ξ₁ ξ₂)
      (deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t)) t := by
  obtain ⟨hu_cont, hut_cont, hux_cont, hd_time, hd_space⟩ :=
    contDiffOn_time_space_derivs hI hu_c1
  have hleib := hasDerivAt_moving_integral_of_zero_endpoints hI ht hu_cont hut_cont hd_time
    hξ₁ hξ₂ hu_ξ₁ hu_ξ₂
  have hut_sl : ContinuousOn (fun x ↦ deriv (fun s ↦ u s x) t) (Icc (ξ₁ t) (ξ₂ t)) :=
    hut_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
  have hprim_cont : ContinuousOn (fun x ↦ u t x + deriv (u t) x) (Icc (ξ₁ t) (ξ₂ t)) :=
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩).add
      (hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩)
  have hprim_deriv : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      HasDerivAt (fun y ↦ u t y + deriv (u t) y) (deriv (fun s ↦ u s x) t) x := fun x hx ↦
    ((hd_space t ht x).add (huxx_diff x hx).hasDerivAt).congr_deriv (hpde x hx).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_le hprim_cont hprim_deriv
    (hut_sl.intervalIntegrable_of_Icc hξ_le)
  refine hleib.congr_deriv ?_
  rw [hftc, hu_ξ₁, hu_ξ₂]
  ring

/-- Moving-boundary mass balance on a negative inter-interface region solving
$u_t = -u_x + u_{xx}$:
$\frac{\mathrm{d}}{\mathrm{d}t} \int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x =
u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$. -/
theorem hasDerivAt_compactIntervalMass_of_neg {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {I : Set ℝ}
    {t ξ₁' ξ₂' : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ₁ : HasDerivAt ξ₁ ξ₁' t) (hξ₂ : HasDerivAt ξ₂ ξ₂' t)
    (hξ_le : ξ₁ t ≤ ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (huxx_diff : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      deriv (fun s ↦ u s x) t = -deriv (u t) x + deriv (deriv (u t)) x) :
    HasDerivAt (compactIntervalMass u ξ₁ ξ₂)
      (deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t)) t := by
  obtain ⟨hu_cont, hut_cont, hux_cont, hd_time, hd_space⟩ :=
    contDiffOn_time_space_derivs hI hu_c1
  have hleib := hasDerivAt_moving_integral_of_zero_endpoints hI ht hu_cont hut_cont hd_time
    hξ₁ hξ₂ hu_ξ₁ hu_ξ₂
  have hut_sl : ContinuousOn (fun x ↦ deriv (fun s ↦ u s x) t) (Icc (ξ₁ t) (ξ₂ t)) :=
    hut_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
  have hprim_cont : ContinuousOn (fun x ↦ -u t x + deriv (u t) x) (Icc (ξ₁ t) (ξ₂ t)) :=
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩).neg.add
      (hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩)
  have hprim_deriv : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      HasDerivAt (fun y ↦ -u t y + deriv (u t) y) (deriv (fun s ↦ u s x) t) x := fun x hx ↦
    ((hd_space t ht x).neg.add (huxx_diff x hx).hasDerivAt).congr_deriv (hpde x hx).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_le hprim_cont hprim_deriv
    (hut_sl.intervalIntegrable_of_Icc hξ_le)
  refine hleib.congr_deriv ?_
  rw [hftc, hu_ξ₁, hu_ξ₂]
  ring

/-- Nonpositivity $u_x(t, \xi_2(t)) - u_x(t, \xi_1(t)) \le 0$ of the rate of change of mass on a
positive inter-interface region $(\xi_1(t), \xi_2(t))$. -/
theorem deriv_compactIntervalMass_nonpos {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (hu_pos : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x)
    (hdiff₁ : DifferentiableAt ℝ (u t) (ξ₁ t))
    (hdiff₂ : DifferentiableAt ℝ (u t) (ξ₂ t)) :
    deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t) ≤ 0 := by
  linarith [deriv_left_interface_nonneg hξ hu_ξ₁ hu_pos hdiff₁,
    deriv_right_interface_nonpos hξ hu_ξ₂ hu_pos hdiff₂]

/-- Nonnegativity $0 \le u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$ on a negative inter-interface region
$(\xi_1(t), \xi_2(t))$. -/
theorem deriv_compactIntervalMass_nonneg_of_neg {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (hu_neg : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x < 0)
    (hdiff₁ : DifferentiableAt ℝ (u t) (ξ₁ t))
    (hdiff₂ : DifferentiableAt ℝ (u t) (ξ₂ t)) :
    0 ≤ deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t) := by
  linarith [deriv_left_interface_nonpos_of_neg hξ hu_ξ₁ hu_neg hdiff₁,
    deriv_right_interface_nonneg_of_neg hξ hu_ξ₂ hu_neg hdiff₂]

/-- On a positive inter-interface region $(\xi_1(t), \xi_2(t))$, the mass rate
$u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$ is strictly negative if and only if at least one endpoint
slope is nonzero. -/
theorem deriv_compactIntervalMass_neg_iff {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (hu_pos : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x)
    (hdiff₁ : DifferentiableAt ℝ (u t) (ξ₁ t))
    (hdiff₂ : DifferentiableAt ℝ (u t) (ξ₂ t)) :
    deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t) < 0 ↔
      deriv (u t) (ξ₁ t) ≠ 0 ∨ deriv (u t) (ξ₂ t) ≠ 0 := by
  have h1 := deriv_left_interface_nonneg hξ hu_ξ₁ hu_pos hdiff₁
  have h2 := deriv_right_interface_nonpos hξ hu_ξ₂ hu_pos hdiff₂
  constructor
  · intro hlt
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    linarith [hboth.1, hboth.2]
  · rintro (hne1 | hne2)
    · linarith [lt_of_le_of_ne h1 hne1.symm]
    · linarith [lt_of_le_of_ne h2 hne2]

/-- The compact-interval mass $\int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x$ is nonincreasing in
time on any open interval $(t_0, t_1)$ where $u > 0$ satisfies `\eqref{lin-Bur}`. -/
theorem antitoneOn_compactIntervalMass {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ univ))
    (hξ₁ : DifferentiableOn ℝ ξ₁ (Ioo t₀ t₁))
    (hξ₂ : DifferentiableOn ℝ ξ₂ (Ioo t₀ t₁))
    (hξ_lt : ∀ t ∈ Ioo t₀ t₁, ξ₁ t < ξ₂ t)
    (hu_ξ₁ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₁ t) = 0)
    (hu_ξ₂ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₂ t) = 0)
    (hu_pos : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x)
    (huxx_diff : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      deriv (fun s ↦ u s x) t = deriv (u t) x + deriv (deriv (u t)) x) :
    AntitoneOn (compactIntervalMass u ξ₁ ξ₂) (Ioo t₀ t₁) := by
  obtain ⟨_, _, _, _, hd_space⟩ := contDiffOn_time_space_derivs isOpen_Ioo hu_c1
  have hd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (compactIntervalMass u ξ₁ ξ₂)
      (deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t)) t := fun t ht ↦
    hasDerivAt_compactIntervalMass isOpen_Ioo ht hu_c1
      ((hξ₁ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      ((hξ₂ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      (hξ_lt t ht).le (hu_ξ₁ t ht) (hu_ξ₂ t ht) (huxx_diff t ht) (hpde t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo t₀ t₁)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioo] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  exact deriv_compactIntervalMass_nonpos (hξ_lt t ht) (hu_ξ₁ t ht) (hu_ξ₂ t ht) (hu_pos t ht)
    (hd_space t ht (ξ₁ t)).differentiableAt (hd_space t ht (ξ₂ t)).differentiableAt

/-- Moving-boundary mass balance `\eqref{reduction-1}` directly for a $C^1$ solution of the
modular Burgers' equation $\partial_t u = \partial_x |u| + \partial_{xx} u$ that is strictly
positive on $(\xi_1(t), \xi_2(t))$ and vanishes at both interfaces:
$\frac{\mathrm{d}}{\mathrm{d}t} \int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x =
u_x(t, \xi_2(t)) - u_x(t, \xi_1(t))$. -/
theorem hasDerivAt_compactIntervalMass_of_modularBurgers {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ}
    {I : Set ℝ} {t ξ₁' ξ₂' : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ₁ : HasDerivAt ξ₁ ξ₁' t) (hξ₂ : HasDerivAt ξ₂ ξ₂' t)
    (hξ_le : ξ₁ t ≤ ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (hu_pos : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x)
    (huxx_diff : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), modularBurgersResidual u t x = 0) :
    HasDerivAt (compactIntervalMass u ξ₁ ξ₂)
      (deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t)) t := by
  refine hasDerivAt_compactIntervalMass hI ht hu_c1 hξ₁ hξ₂ hξ_le hu_ξ₁ hu_ξ₂ huxx_diff ?_
  intro x hx
  refine (modularBurgersResidual_eq_zero_iff_of_eventually_pos ?_).mp (hpde x hx)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact hu_pos y hy

/-- Strict temporal decrease (`StrictAntiOn`) of the positive compact-interval mass
$\int_{\xi_1(t)}^{\xi_2(t)} u(t, x)\,\mathrm{d}x$ on any open time interval $(t_0, t_1)$ where
$u > 0$ satisfies `\eqref{lin-Bur}` and at least one endpoint slope $u_x(t, \xi_1(t))$ or
$u_x(t, \xi_2(t))$ is nonzero. -/
theorem strictAntiOn_compactIntervalMass {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ univ))
    (hξ₁ : DifferentiableOn ℝ ξ₁ (Ioo t₀ t₁))
    (hξ₂ : DifferentiableOn ℝ ξ₂ (Ioo t₀ t₁))
    (hξ_lt : ∀ t ∈ Ioo t₀ t₁, ξ₁ t < ξ₂ t)
    (hu_ξ₁ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₁ t) = 0)
    (hu_ξ₂ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₂ t) = 0)
    (hu_pos : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x)
    (huxx_diff : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
      deriv (fun s ↦ u s x) t = deriv (u t) x + deriv (deriv (u t)) x)
    (hslope_nz : ∀ t ∈ Ioo t₀ t₁, deriv (u t) (ξ₁ t) ≠ 0 ∨ deriv (u t) (ξ₂ t) ≠ 0) :
    StrictAntiOn (compactIntervalMass u ξ₁ ξ₂) (Ioo t₀ t₁) := by
  obtain ⟨_, _, _, _, hd_space⟩ := contDiffOn_time_space_derivs isOpen_Ioo hu_c1
  have hd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (compactIntervalMass u ξ₁ ξ₂)
      (deriv (u t) (ξ₂ t) - deriv (u t) (ξ₁ t)) t := fun t ht ↦
    hasDerivAt_compactIntervalMass isOpen_Ioo ht hu_c1
      ((hξ₁ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      ((hξ₂ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      (hξ_lt t ht).le (hu_ξ₁ t ht) (hu_ξ₂ t ht) (huxx_diff t ht) (hpde t ht)
  refine strictAntiOn_of_deriv_neg (convex_Ioo t₀ t₁)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  exact (deriv_compactIntervalMass_neg_iff (hξ_lt t ht) (hu_ξ₁ t ht) (hu_ξ₂ t ht) (hu_pos t ht)
    (hd_space t ht (ξ₁ t)).differentiableAt (hd_space t ht (ξ₂ t)).differentiableAt).mpr
    (hslope_nz t ht)

end MassBalance

/-! ### Energy dissipation `\eqref{reduction-2}` and strict decrease -/

section EnergyDissipation

/-- Moving-boundary $L^2$-energy dissipation `\eqref{reduction-2}`: for any $C^1$ solution of the
modular Burgers' equation $\partial_t u = \partial_x |u| + \partial_{xx} u$ on a sign-definite
inter-interface interval $(\xi_1(t), \xi_2(t))$ ($u \neq 0$ throughout $(\xi_1(t), \xi_2(t))$)
vanishing at both interfaces,
$\frac{\mathrm{d}}{\mathrm{d}t} \int_{\xi_1(t)}^{\xi_2(t)} u(t, x)^2\,\mathrm{d}x =
-2 \int_{\xi_1(t)}^{\xi_2(t)} u_x(t, x)^2\,\mathrm{d}x$. -/
theorem hasDerivAt_compactIntervalEnergy {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {I : Set ℝ}
    {t ξ₁' ξ₂' : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ₁ : HasDerivAt ξ₁ ξ₁' t) (hξ₂ : HasDerivAt ξ₂ ξ₂' t)
    (hξ_le : ξ₁ t ≤ ξ₂ t)
    (hu_ξ₁ : u t (ξ₁ t) = 0) (hu_ξ₂ : u t (ξ₂ t) = 0)
    (hu_ne : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x ≠ 0)
    (huxx_diff : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), modularBurgersResidual u t x = 0) :
    HasDerivAt (compactIntervalEnergy u ξ₁ ξ₂)
      (-2 * ∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2) t := by
  obtain ⟨hu_cont, hut_cont, hux_cont, hd_time, hd_space⟩ :=
    contDiffOn_time_space_derivs hI hu_c1
  have hG_cont : ContinuousOn (Function.uncurry fun s x ↦ u s x ^ 2) (I ×ˢ univ) :=
    hu_cont.pow 2
  have hGt_cont : ContinuousOn (Function.uncurry fun s x ↦ 2 * (u s x * deriv (fun τ ↦ u τ x) s))
      (I ×ˢ univ) := continuousOn_const.mul (hu_cont.mul hut_cont)
  have hleib := hasDerivAt_moving_integral_of_zero_endpoints
    hI ht hG_cont hGt_cont
    (fun s hs x ↦ by
      have hd := hd_time s hs x
      exact ((hd.mul hd).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ sq (u τ x))).congr_deriv (by ring))
    hξ₁ hξ₂ (by simp [hu_ξ₁]) (by simp [hu_ξ₂])
  refine hleib.congr_deriv ?_
  rcases hξ_le.eq_or_lt with h_eq | hξ_lt
  · simp [h_eq]
  have hsign : (∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), 0 < u t x) ∨ (∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x < 0) := by
    let m := (ξ₁ t + ξ₂ t) / 2
    have hm : m ∈ Ioo (ξ₁ t) (ξ₂ t) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hu_sl : ContinuousOn (u t) (Ioo (ξ₁ t) (ξ₂ t)) :=
      hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
    rcases (hu_ne m hm).lt_or_gt with hm_neg | hm_pos
    · right
      intro x hx
      by_contra hx_nneg
      have hx_pos : 0 < u t x := lt_of_le_of_ne (not_lt.mp hx_nneg) (hu_ne x hx).symm
      obtain ⟨z, hz, hz0⟩ := (isPreconnected_Ioo.image (u t) hu_sl).ordConnected.out
        (mem_image_of_mem (u t) hm) (mem_image_of_mem (u t) hx) ⟨hm_neg.le, hx_pos.le⟩
      exact hu_ne z hz hz0
    · left
      intro x hx
      by_contra hx_npos
      have hx_neg : u t x < 0 := lt_of_le_of_ne (not_lt.mp hx_npos) (hu_ne x hx)
      obtain ⟨z, hz, hz0⟩ := (isPreconnected_Ioo.image (u t) hu_sl).ordConnected.out
        (mem_image_of_mem (u t) hx) (mem_image_of_mem (u t) hm) ⟨hx_neg.le, hm_pos.le⟩
      exact hu_ne z hz hz0
  have hu_sl : ContinuousOn (u t) (Icc (ξ₁ t) (ξ₂ t)) :=
    hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
  have hux_sl : ContinuousOn (deriv (u t)) (Icc (ξ₁ t) (ξ₂ t)) :=
    hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
  have hut_sl : ContinuousOn (fun x ↦ deriv (fun s ↦ u s x) t) (Icc (ξ₁ t) (ξ₂ t)) :=
    hut_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩
  have hint_lhs : IntervalIntegrable (fun x ↦ 2 * (u t x * deriv (fun s ↦ u s x) t))
      volume (ξ₁ t) (ξ₂ t) :=
    (continuousOn_const.mul (hu_sl.mul hut_sl)).intervalIntegrable_of_Icc hξ_le
  have hint_rhs : IntervalIntegrable (fun x ↦ 2 * deriv (u t) x ^ 2) volume (ξ₁ t) (ξ₂ t) :=
    (continuousOn_const.mul (hux_sl.pow 2)).intervalIntegrable_of_Icc hξ_le
  rcases hsign with hpos | hneg
  · have hprim_cont : ContinuousOn (fun x ↦ u t x ^ 2 + 2 * u t x * deriv (u t) x)
        (Icc (ξ₁ t) (ξ₂ t)) :=
      (hu_sl.pow 2).add ((continuousOn_const.mul hu_sl).mul hux_sl)
    have hprim_deriv : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
        HasDerivAt (fun y ↦ u t y ^ 2 + 2 * u t y * deriv (u t) y)
          (2 * (u t x * deriv (fun s ↦ u s x) t) + 2 * deriv (u t) x ^ 2) x := by
      intro x hx
      have hdu := hd_space t ht x
      have hsq : HasDerivAt (fun y ↦ u t y ^ 2) (2 * u t x * deriv (u t) x) x :=
        ((hdu.mul hdu).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ sq (u t y))).congr_deriv (by ring)
      have hprod : HasDerivAt (fun y ↦ 2 * u t y * deriv (u t) y)
          (2 * deriv (u t) x ^ 2 + 2 * u t x * deriv (deriv (u t)) x) x :=
        ((hdu.const_mul 2).mul (huxx_diff x hx).hasDerivAt).congr_deriv (by ring)
      have hpde_x : deriv (fun s ↦ u s x) t = deriv (u t) x + deriv (deriv (u t)) x := by
        refine (modularBurgersResidual_eq_zero_iff_of_eventually_pos ?_).mp (hpde x hx)
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hpos y hy
      exact (hsq.add hprod).congr_deriv (by rw [hpde_x]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_le hprim_cont hprim_deriv
      (hint_lhs.add hint_rhs)
    rw [intervalIntegral.integral_add hint_lhs hint_rhs,
      intervalIntegral.integral_const_mul 2 (fun x ↦ deriv (u t) x ^ 2), hu_ξ₁, hu_ξ₂] at hftc
    linarith
  · have hprim_cont : ContinuousOn (fun x ↦ -(u t x ^ 2) + 2 * u t x * deriv (u t) x)
        (Icc (ξ₁ t) (ξ₂ t)) :=
      (hu_sl.pow 2).neg.add ((continuousOn_const.mul hu_sl).mul hux_sl)
    have hprim_deriv : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t),
        HasDerivAt (fun y ↦ -(u t y ^ 2) + 2 * u t y * deriv (u t) y)
          (2 * (u t x * deriv (fun s ↦ u s x) t) + 2 * deriv (u t) x ^ 2) x := by
      intro x hx
      have hdu := hd_space t ht x
      have hsq : HasDerivAt (fun y ↦ -(u t y ^ 2)) (-2 * u t x * deriv (u t) x) x :=
        (((hdu.mul hdu).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ sq (u t y))).neg).congr_deriv (by ring)
      have hprod : HasDerivAt (fun y ↦ 2 * u t y * deriv (u t) y)
          (2 * deriv (u t) x ^ 2 + 2 * u t x * deriv (deriv (u t)) x) x :=
        ((hdu.const_mul 2).mul (huxx_diff x hx).hasDerivAt).congr_deriv (by ring)
      have hpde_x : deriv (fun s ↦ u s x) t = -deriv (u t) x + deriv (deriv (u t)) x := by
        refine (modularBurgersResidual_eq_zero_iff_of_eventually_neg ?_).mp (hpde x hx)
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hneg y hy
      exact (hsq.add hprod).congr_deriv (by rw [hpde_x]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_le hprim_cont hprim_deriv
      (hint_lhs.add hint_rhs)
    rw [intervalIntegral.integral_add hint_lhs hint_rhs,
      intervalIntegral.integral_const_mul 2 (fun x ↦ deriv (u t) x ^ 2), hu_ξ₁, hu_ξ₂] at hftc
    linarith

/-- Nonpositivity $-2 \int_{\xi_1(t)}^{\xi_2(t)} u_x(t, x)^2\,\mathrm{d}x \le 0$ of the energy
dissipation rate when $\xi_1(t) \le \xi_2(t)$. -/
theorem deriv_compactIntervalEnergy_nonpos (u : ℝ → ℝ → ℝ) {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t ≤ ξ₂ t) :
    -2 * (∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2) ≤ 0 := by
  have hint : 0 ≤ ∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2 :=
    intervalIntegral.integral_nonneg hξ fun x _ ↦ sq_nonneg (deriv (u t) x)
  linarith

/-- Strict negativity $-2 \int_{\xi_1(t)}^{\xi_2(t)} u_x(t, x)^2\,\mathrm{d}x < 0$ of the energy
dissipation rate whenever $u(t, \cdot)$ is continuous on $[\xi_1(t), \xi_2(t)]$, has continuous
spatial derivative on $[\xi_1(t), \xi_2(t)]$, vanishes at $\xi_1(t)$, and takes a nonzero value on
$(\xi_1(t), \xi_2(t))$. -/
theorem deriv_compactIntervalEnergy_neg {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t : ℝ}
    (hξ : ξ₁ t < ξ₂ t)
    (hu_cont : ContinuousOn (u t) (Icc (ξ₁ t) (ξ₂ t)))
    (hux_cont : ContinuousOn (deriv (u t)) (Icc (ξ₁ t) (ξ₂ t)))
    (hd_space : ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (u t) x)
    (hu_ξ₁ : u t (ξ₁ t) = 0)
    (hu_ne : ∃ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x ≠ 0) :
    -2 * (∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2) < 0 := by
  obtain ⟨x₀, hx₀, hne₀⟩ := hu_ne
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (u t) hx₀.1
    (hu_cont.mono (Icc_subset_Icc_right hx₀.2.le))
    (fun x hx ↦ (hd_space x ⟨hx.1, hx.2.trans hx₀.2⟩).differentiableWithinAt)
  have hc_pos : 0 < deriv (u t) c ^ 2 := by
    rw [hc_eq, hu_ξ₁, sub_zero]
    exact sq_pos_of_ne_zero (div_ne_zero hne₀ (sub_ne_zero.mpr hx₀.1.ne'))
  have hint_pos : 0 < ∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2 :=
    intervalIntegral.integral_pos hξ (hux_cont.pow 2) (fun x _ ↦ sq_nonneg _)
      ⟨c, ⟨hc.1.le, hc.2.le.trans hx₀.2.le⟩, hc_pos⟩
  linarith

/-- Strict temporal decrease (`StrictAntiOn`) of the inter-interface $L^2$-energy
$\int_{\xi_1(t)}^{\xi_2(t)} u(t, x)^2\,\mathrm{d}x$ on any open time interval $(t_0, t_1)$ where
$\xi_1(t) < \xi_2(t)$ are consecutive interfaces of a $C^1$ solution of the modular Burgers'
equation. -/
theorem strictAntiOn_compactIntervalEnergy {u : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₀ t₁ ×ˢ univ))
    (hξ₁ : DifferentiableOn ℝ ξ₁ (Ioo t₀ t₁))
    (hξ₂ : DifferentiableOn ℝ ξ₂ (Ioo t₀ t₁))
    (hξ_lt : ∀ t ∈ Ioo t₀ t₁, ξ₁ t < ξ₂ t)
    (hu_ξ₁ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₁ t) = 0)
    (hu_ξ₂ : ∀ t ∈ Ioo t₀ t₁, u t (ξ₂ t) = 0)
    (hu_ne : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), u t x ≠ 0)
    (huxx_diff : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₀ t₁, ∀ x ∈ Ioo (ξ₁ t) (ξ₂ t), modularBurgersResidual u t x = 0) :
    StrictAntiOn (compactIntervalEnergy u ξ₁ ξ₂) (Ioo t₀ t₁) := by
  obtain ⟨hu_cont, _, hux_cont, _, hd_space⟩ :=
    contDiffOn_time_space_derivs isOpen_Ioo hu_c1
  have hd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (compactIntervalEnergy u ξ₁ ξ₂)
      (-2 * ∫ x in ξ₁ t..ξ₂ t, deriv (u t) x ^ 2) t := fun t ht ↦
    hasDerivAt_compactIntervalEnergy isOpen_Ioo ht hu_c1
      ((hξ₁ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      ((hξ₂ t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
      (hξ_lt t ht).le (hu_ξ₁ t ht) (hu_ξ₂ t ht) (hu_ne t ht) (huxx_diff t ht) (hpde t ht)
  refine strictAntiOn_of_deriv_neg (convex_Ioo t₀ t₁)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  have hlt := hξ_lt t ht
  exact deriv_compactIntervalEnergy_neg hlt
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩)
    (hux_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩)
    (fun x _ ↦ (hd_space t ht x).differentiableAt)
    (hu_ξ₁ t ht)
    ⟨(ξ₁ t + ξ₂ t) / 2, ⟨by linarith, by linarith⟩,
      hu_ne t ht ((ξ₁ t + ξ₂ t) / 2) ⟨by linarith, by linarith⟩⟩

end EnergyDissipation

end Papers.arxiv_2205_06467
