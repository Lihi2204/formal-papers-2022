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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2205_06467.EnergyEstimates
public import Papers.arxiv_2205_06467.OddInterfaceDynamics
public import Papers.arxiv_2205_06467.RescaledDiscretization

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Consistency of Finite-Time Extinction Scaling Laws

This module formalizes Subsection 3.4 of Pelinovsky and de Rijk (`arXiv:2205.06467`, updated
2022-06-16),
establishing analytical consistency of the extinction scaling laws $\xi(t) \sim \sqrt{t_0 - t}$,
$\xi'(t) \sim -(t_0 - t)^{-1/2}$, $|\mathcal{M}(t)| \sim (t_0 - t)^2$, and
$\mathcal{E}(t) \sim \sqrt{(t_0 - t)^7}$ as $t \to t_0^-$, together with direct PDE
specializations to `compactIntervalMass`, `compactIntervalEnergy`, `rescaledCompactMass`, and
`rescaledCompactEnergy`, equivalence of the physical and rescaled zero-extinction limits, and an
unconditional non-vacuity witness on $(0, 1)$.

## Main declarations

- `Papers.arxiv_2205_06467.tendsto_sqrt_mul_deriv_interface_extinction`,
  `Papers.arxiv_2205_06467.tendsto_interface_div_sqrt_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_interface_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_interface_extinction_of_odd_bvp`: interface position
  and velocity scaling laws `\eqref{scaling-law}` from the interface ODE
  `\eqref{dynamics-interface}`.
- `Papers.arxiv_2205_06467.tendsto_abs_compact_mass_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_abs_compact_mass_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_compactIntervalMass_extinction_of_pde`,
  `Papers.arxiv_2205_06467.tendsto_rescaledCompactMass_zero_iff`,
  `Papers.arxiv_2205_06467.isEquivalent_rescaledCompactMass_extinction_of_pde`: compact-region
  mass scaling $|\mathcal{M}(t)| \sim (|K| / 2) (t_0 - t)^2$ via `\eqref{reduction-1}`.
- `Papers.arxiv_2205_06467.tendsto_compact_energy_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_compact_energy_extinction`,
  `Papers.arxiv_2205_06467.isEquivalent_compactIntervalEnergy_extinction_of_pde`,
  `Papers.arxiv_2205_06467.tendsto_rescaledCompactEnergy_zero_iff`,
  `Papers.arxiv_2205_06467.isEquivalent_rescaledCompactEnergy_extinction_of_pde`: compact-region
  energy scaling $\mathcal{E}(t) \sim (4 L / 7) \sqrt{(t_0 - t)^7}$ via `\eqref{reduction-2}`.
- `Papers.arxiv_2205_06467.scalingLaws_witness`: unconditional non-vacuity witness simultaneously
  instantiating the interface, mass, and energy extinction scaling laws on $(0, 1)$.

## Source correspondence

`MBevaporation7.tex`:
- Subsection 3.4 (`\label{sec-5}`, lines 381–392):
  `tendsto_sqrt_mul_deriv_interface_extinction`, `tendsto_interface_div_sqrt_extinction`,
  `isEquivalent_interface_extinction`, `isEquivalent_interface_extinction_of_odd_bvp`.
- Subsection 3.4 (`\label{scaling-law-mass}`, lines 441–451):
  `tendsto_abs_compact_mass_extinction`, `isEquivalent_abs_compact_mass_extinction`,
  `isEquivalent_compactIntervalMass_extinction_of_pde`, `tendsto_rescaledCompactMass_zero_iff`,
  `isEquivalent_rescaledCompactMass_extinction_of_pde`, `tendsto_compact_energy_extinction`,
  `isEquivalent_compact_energy_extinction`, `isEquivalent_compactIntervalEnergy_extinction_of_pde`,
  `tendsto_rescaledCompactEnergy_zero_iff`, `isEquivalent_rescaledCompactEnergy_extinction_of_pde`,
  `scalingLaws_witness`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter MeasureTheory Set Topology
open scoped Asymptotics

/-! ### Analytical asymptotic consistency of finite-time extinction scaling laws -/

section ScalingLaws

private lemma tendsto_sqrt_sub_nhdsLT (t₀ : ℝ) :
    Tendsto (fun t ↦ Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 0) := by
  have hcont : Continuous fun t : ℝ ↦ Real.sqrt (t₀ - t) := by fun_prop
  simpa using (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds

private lemma isEquivalent_of_tendsto_div_of_ne_zero {f g : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hlim : Tendsto (fun t ↦ f t / g t) l (𝓝 c)) (hc : c ≠ 0)
    (hg : ∀ᶠ t in l, g t ≠ 0) :
    f ~[l] fun t ↦ c * g t := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Tendsto (fun t ↦ (f t / g t) / c) l (𝓝 1) := by
      simpa [div_self hc] using hlim.div_const c
    refine hdiv.congr' ?_
    filter_upwards [hg] with t hgt
    simp only [Pi.div_apply]; field_simp [hc, hgt]
  · filter_upwards [hg] with t hgt
    exact mul_ne_zero hc hgt

/-- Interface velocity scaling consistency `\eqref{scaling-law}`: if
$\xi'(t) = 1 - u_{xx}(t, \xi(t)^-) / u_x(t, \xi(t))$ on $(t_1, t_0)$,
$u_x(t, \xi(t)) / (t_0 - t) \to A \ne 0$, and $u_{xx}(t, \xi(t)^-) / \sqrt{t_0 - t} \to B$ as
$t \to t_0^-$, then $\sqrt{t_0 - t}\,\xi'(t) \to -B / A$. -/
theorem tendsto_sqrt_mul_deriv_interface_extinction {ξ ux uxxNeg : ℝ → ℝ} {t₁ t₀ A B : ℝ}
    (ht : t₁ < t₀)
    (hODE : ∀ t ∈ Ioo t₁ t₀, ux t ≠ 0 ∧ HasDerivAt ξ (1 - uxxNeg t / ux t) t)
    (hux : Tendsto (fun t ↦ ux t / (t₀ - t)) (𝓝[<] t₀) (𝓝 A)) (hA : A ≠ 0)
    (huxx : Tendsto (fun t ↦ uxxNeg t / Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 B)) :
    Tendsto (fun t ↦ Real.sqrt (t₀ - t) * deriv ξ t) (𝓝[<] t₀) (𝓝 (-B / A)) := by
  have hlim : Tendsto
      (fun t ↦ Real.sqrt (t₀ - t) - (uxxNeg t / Real.sqrt (t₀ - t)) / (ux t / (t₀ - t)))
      (𝓝[<] t₀) (𝓝 (-B / A)) := by
    simpa [neg_div] using (tendsto_sqrt_sub_nhdsLT t₀).sub (huxx.div hux hA)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  obtain ⟨hux_ne, hξ_deriv⟩ := hODE t ht_mem
  have hpos : 0 < t₀ - t := sub_pos.mpr ht_mem.2
  let s := Real.sqrt (t₀ - t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hsq : s ^ 2 = t₀ - t := Real.sq_sqrt hpos.le
  calc s - (uxxNeg t / s) / (ux t / (t₀ - t))
      = s - (uxxNeg t / s) / (ux t / s ^ 2) := by rw [hsq]
    _ = s * (1 - uxxNeg t / ux t) := by field_simp [hux_ne, hs_pos.ne']
    _ = s * deriv ξ t := by rw [hξ_deriv.deriv]

/-- Interface position scaling consistency `\eqref{scaling-law}`: under the hypotheses of
`tendsto_sqrt_mul_deriv_interface_extinction` together with $\xi(t) \to 0$ as $t \to t_0^-$,
$\xi(t) / \sqrt{t_0 - t} \to 2 (B / A)$ as $t \to t_0^-$. -/
theorem tendsto_interface_div_sqrt_extinction {ξ ux uxxNeg : ℝ → ℝ} {t₁ t₀ A B : ℝ}
    (ht : t₁ < t₀)
    (hODE : ∀ t ∈ Ioo t₁ t₀, ux t ≠ 0 ∧ HasDerivAt ξ (1 - uxxNeg t / ux t) t)
    (hξ0 : Tendsto ξ (𝓝[<] t₀) (𝓝 0))
    (hux : Tendsto (fun t ↦ ux t / (t₀ - t)) (𝓝[<] t₀) (𝓝 A)) (hA : A ≠ 0)
    (huxx : Tendsto (fun t ↦ uxxNeg t / Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 B)) :
    Tendsto (fun t ↦ ξ t / Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 (2 * (B / A))) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (t₀ - t)
  let g' : ℝ → ℝ := fun t ↦ -(1 / (2 * Real.sqrt (t₀ - t)))
  have hg_deriv : ∀ t ∈ Ioo t₁ t₀, HasDerivAt g (g' t) t := by
    intro t ht_mem
    have hpos : 0 < t₀ - t := sub_pos.mpr ht_mem.2
    have hsub : HasDerivAt (fun s ↦ t₀ - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub t₀
    exact ((Real.hasDerivAt_sqrt hpos.ne').comp t hsub).congr_deriv (by ring)
  have hg'_ne : ∀ t ∈ Ioo t₁ t₀, g' t ≠ 0 := fun t ht_mem ↦
    neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (sub_pos.mpr ht_mem.2)).ne'))
  have hvel := tendsto_sqrt_mul_deriv_interface_extinction ht hODE hux hA huxx
  have hdiv : Tendsto (fun t ↦ (1 - uxxNeg t / ux t) / g' t) (𝓝[<] t₀) (𝓝 (2 * (B / A))) := by
    have hmul := hvel.const_mul (-2)
    have hlim_eq : -2 * (-B / A) = 2 * (B / A) := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    have hsqrt_pos : 0 < Real.sqrt (t₀ - t) := Real.sqrt_pos.mpr (sub_pos.mpr ht_mem.2)
    rw [(hODE t ht_mem).2.deriv]; dsimp [g']; field_simp [hsqrt_pos.ne']
  exact HasDerivAt.lhopital_zero_left_on_Ioo ht (fun t ht_mem ↦ (hODE t ht_mem).2)
    hg_deriv hg'_ne hξ0 (tendsto_sqrt_sub_nhdsLT t₀) hdiv

/-- Asymptotic equivalence (`~[𝓝[<] t₀]`) form of `\eqref{scaling-law}` for $\xi'(t)$ and
$\xi(t)$ when $A \ne 0$ and $B \ne 0$. -/
theorem isEquivalent_interface_extinction {ξ ux uxxNeg : ℝ → ℝ} {t₁ t₀ A B : ℝ}
    (ht : t₁ < t₀)
    (hODE : ∀ t ∈ Ioo t₁ t₀, ux t ≠ 0 ∧ HasDerivAt ξ (1 - uxxNeg t / ux t) t)
    (hξ0 : Tendsto ξ (𝓝[<] t₀) (𝓝 0))
    (hux : Tendsto (fun t ↦ ux t / (t₀ - t)) (𝓝[<] t₀) (𝓝 A)) (hA : A ≠ 0)
    (huxx : Tendsto (fun t ↦ uxxNeg t / Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 B)) (hB : B ≠ 0) :
    deriv ξ ~[𝓝[<] t₀] (fun t ↦ (-B / A) * (Real.sqrt (t₀ - t))⁻¹) ∧
      ξ ~[𝓝[<] t₀] (fun t ↦ (2 * (B / A)) * Real.sqrt (t₀ - t)) := by
  have hc1 : -B / A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hA
  have hc2 : 2 * (B / A) ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero hB hA)
  have hsqrt_ne : ∀ᶠ t in 𝓝[<] t₀, Real.sqrt (t₀ - t) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    exact (Real.sqrt_pos.mpr (sub_pos.mpr ht_mem.2)).ne'
  have hinv_ne : ∀ᶠ t in 𝓝[<] t₀, (Real.sqrt (t₀ - t))⁻¹ ≠ 0 :=
    hsqrt_ne.mono fun _ h ↦ inv_ne_zero h
  have hvel : Tendsto (fun t ↦ deriv ξ t / (Real.sqrt (t₀ - t))⁻¹) (𝓝[<] t₀) (𝓝 (-B / A)) :=
    (tendsto_sqrt_mul_deriv_interface_extinction ht hODE hux hA huxx).congr fun _ ↦ by
      rw [div_inv_eq_mul, mul_comm]
  exact ⟨isEquivalent_of_tendsto_div_of_ne_zero hvel hc1 hinv_ne,
    isEquivalent_of_tendsto_div_of_ne_zero
      (tendsto_interface_div_sqrt_extinction ht hODE hξ0 hux hA huxx) hc2 hsqrt_ne⟩

/-- PDE specialization of `isEquivalent_interface_extinction` deriving the ODE
$\xi'(t) = 1 - u_{xx}(t, \xi(t)^-) / u_x(t, \xi(t))$ directly from the odd three-interface
boundary-value problem `\eqref{num-Burg}`–`\eqref{dynamics-interface}`. -/
theorem isEquivalent_interface_extinction_of_odd_bvp
    {u : ℝ → ℝ → ℝ} {ξ uxxPos uxxNeg : ℝ → ℝ} {t₁ t₀ A B : ℝ}
    (ht : t₁ < t₀)
    (hu_diff : ∀ t ∈ Ioo t₁ t₀, DifferentiableAt ℝ (Function.uncurry u) (t, ξ t))
    (hξ_diff : DifferentiableOn ℝ ξ (Ioo t₁ t₀))
    (hzero : ∀ t ∈ Ioo t₁ t₀, u t (ξ t) = 0)
    (hux_cont : ∀ t ∈ Ioo t₁ t₀, ContinuousAt (deriv (u t)) (ξ t))
    (hut_cont : ∀ t ∈ Ioo t₁ t₀, ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) t) (ξ t))
    (huxx_pos : ∀ t ∈ Ioo t₁ t₀, Tendsto (deriv (deriv (u t))) (𝓝[>] (ξ t)) (𝓝 (uxxPos t)))
    (huxx_neg : ∀ t ∈ Ioo t₁ t₀, Tendsto (deriv (deriv (u t))) (𝓝[<] (ξ t)) (𝓝 (uxxNeg t)))
    (hsign_neg : ∀ t ∈ Ioo t₁ t₀, ∀ᶠ y in 𝓝[<] (ξ t), u t y < 0)
    (hsign_pos : ∀ t ∈ Ioo t₁ t₀, ∀ᶠ y in 𝓝[>] (ξ t), 0 < u t y)
    (hpde_neg : ∀ t ∈ Ioo t₁ t₀, ∀ᶠ y in 𝓝[<] (ξ t), modularBurgersResidual u t y = 0)
    (hpde_pos : ∀ t ∈ Ioo t₁ t₀, ∀ᶠ y in 𝓝[>] (ξ t), modularBurgersResidual u t y = 0)
    (hslope_pos : ∀ t ∈ Ioo t₁ t₀, 0 < deriv (u t) (ξ t))
    (hξ0 : Tendsto ξ (𝓝[<] t₀) (𝓝 0))
    (hux : Tendsto (fun t ↦ deriv (u t) (ξ t) / (t₀ - t)) (𝓝[<] t₀) (𝓝 A)) (hA : A ≠ 0)
    (huxx : Tendsto (fun t ↦ uxxNeg t / Real.sqrt (t₀ - t)) (𝓝[<] t₀) (𝓝 B)) (hB : B ≠ 0) :
    deriv ξ ~[𝓝[<] t₀] (fun t ↦ (-B / A) * (Real.sqrt (t₀ - t))⁻¹) ∧
      ξ ~[𝓝[<] t₀] (fun t ↦ (2 * (B / A)) * Real.sqrt (t₀ - t)) := by
  have hODE : ∀ t ∈ Ioo t₁ t₀,
      deriv (u t) (ξ t) ≠ 0 ∧ HasDerivAt ξ (1 - uxxNeg t / deriv (u t) (ξ t)) t := by
    intro t ht_mem
    have hξ_at : HasDerivAt ξ (deriv ξ t) t :=
      ((hξ_diff t ht_mem).differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
    have hzero_ev : ∀ᶠ s in 𝓝 t, u s (ξ s) = 0 := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      exact hzero s hs
    have hvel := (interface_deriv_eq_of_odd_bvp (hu_diff t ht_mem) hξ_at hzero_ev
      (hux_cont t ht_mem) (hut_cont t ht_mem) (huxx_pos t ht_mem) (huxx_neg t ht_mem)
      (hsign_neg t ht_mem) (hsign_pos t ht_mem) (hpde_neg t ht_mem) (hpde_pos t ht_mem)
      (hslope_pos t ht_mem)).2
    exact ⟨(hslope_pos t ht_mem).ne', hvel ▸ hξ_at⟩
  exact isEquivalent_interface_extinction ht hODE hξ0 hux hA huxx hB

/-- Compact-region mass scaling consistency `\eqref{scaling-law-mass}`: if $\mathcal{M}'(t) = f(t)$
on $(t_1, t_0)$, $\mathcal{M}(t) \to 0$, and $f(t) / (t_0 - t) \to K$ as $t \to t_0^-$, then
$|\mathcal{M}(t)| / (t_0 - t)^2 \to |K| / 2$ as $t \to t_0^-$. -/
theorem tendsto_abs_compact_mass_extinction {Mc f : ℝ → ℝ} {t₁ t₀ K : ℝ}
    (ht : t₁ < t₀) (hMc : ∀ t ∈ Ioo t₁ t₀, HasDerivAt Mc (f t) t)
    (hMc0 : Tendsto Mc (𝓝[<] t₀) (𝓝 0))
    (hf : Tendsto (fun t ↦ f t / (t₀ - t)) (𝓝[<] t₀) (𝓝 K)) :
    Tendsto (fun t ↦ |Mc t| / (t₀ - t) ^ 2) (𝓝[<] t₀) (𝓝 (|K| / 2)) := by
  let g : ℝ → ℝ := fun t ↦ (t₀ - t) ^ 2
  let g' : ℝ → ℝ := fun t ↦ -2 * (t₀ - t)
  have hg_deriv : ∀ t ∈ Ioo t₁ t₀, HasDerivAt g (g' t) t := fun t _ ↦
    ((hasDerivAt_pow 2 (t₀ - t)).comp t
      (by simpa using (hasDerivAt_id t).const_sub t₀)).congr_deriv (by ring)
  have hg'_ne : ∀ t ∈ Ioo t₁ t₀, g' t ≠ 0 := fun t ht_mem ↦
    mul_ne_zero (by norm_num) (sub_pos.mpr ht_mem.2).ne'
  have hg0 : Tendsto g (𝓝[<] t₀) (𝓝 0) := by
    have hcont : Continuous g := by fun_prop
    simpa [g] using (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t ↦ f t / g' t) (𝓝[<] t₀) (𝓝 (-(K / 2))) := by
    have hmul := hf.const_mul (-(1 / 2))
    have heq : -(1 / 2) * K = -(K / 2) := by ring
    rw [heq] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    dsimp [g']; field_simp [(sub_pos.mpr ht_mem.2).ne']
  have habs := (HasDerivAt.lhopital_zero_left_on_Ioo ht hMc hg_deriv hg'_ne hMc0 hg0 hdiv).abs
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have hlim_abs : |-(K / 2)| = |K| / 2 := by rw [abs_neg, abs_div, habs2]
  rw [hlim_abs] at habs
  exact habs.congr fun t ↦ by rw [abs_div, abs_of_nonneg (sq_nonneg (t₀ - t))]

/-- Asymptotic equivalence $|\mathcal{M}(t)| \sim (|K| / 2) (t_0 - t)^2$ as $t \to t_0^-$ when
$K \ne 0$. -/
theorem isEquivalent_abs_compact_mass_extinction {Mc f : ℝ → ℝ} {t₁ t₀ K : ℝ}
    (ht : t₁ < t₀) (hMc : ∀ t ∈ Ioo t₁ t₀, HasDerivAt Mc (f t) t)
    (hMc0 : Tendsto Mc (𝓝[<] t₀) (𝓝 0))
    (hf : Tendsto (fun t ↦ f t / (t₀ - t)) (𝓝[<] t₀) (𝓝 K)) (hK : K ≠ 0) :
    (fun t ↦ |Mc t|) ~[𝓝[<] t₀] fun t ↦ (|K| / 2) * (t₀ - t) ^ 2 := by
  have hc : |K| / 2 ≠ 0 := div_ne_zero (abs_ne_zero.mpr hK) two_ne_zero
  have hg : ∀ᶠ t in 𝓝[<] t₀, (t₀ - t) ^ 2 ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    exact pow_ne_zero 2 (sub_pos.mpr ht_mem.2).ne'
  exact isEquivalent_of_tendsto_div_of_ne_zero
    (tendsto_abs_compact_mass_extinction ht hMc hMc0 hf) hc hg

/-- PDE specialization of `\eqref{scaling-law-mass}` for `compactIntervalMass u (fun _ ↦ 0) ξ`
derived from the moving-boundary mass balance `hasDerivAt_compactIntervalMass_of_neg` on the
negative region $(0, \xi(t))$. -/
theorem isEquivalent_compactIntervalMass_extinction_of_pde
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ K : ℝ}
    (ht : t₁ < t₀)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₁ t₀ ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ (Ioo t₁ t₀))
    (hξ_nonneg : ∀ t ∈ Ioo t₁ t₀, 0 ≤ ξ t)
    (hu_zero_0 : ∀ t ∈ Ioo t₁ t₀, u t 0 = 0)
    (hu_zero_ξ : ∀ t ∈ Ioo t₁ t₀, u t (ξ t) = 0)
    (huxx_diff : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t),
      deriv (fun s ↦ u s x) t = -deriv (u t) x + deriv (deriv (u t)) x)
    (hM0 : Tendsto (compactIntervalMass u (fun _ ↦ 0) ξ) (𝓝[<] t₀) (𝓝 0))
    (hf : Tendsto (fun t ↦ (deriv (u t) (ξ t) - deriv (u t) 0) / (t₀ - t)) (𝓝[<] t₀) (𝓝 K))
    (hK : K ≠ 0) :
    (fun t ↦ |compactIntervalMass u (fun _ ↦ 0) ξ t|) ~[𝓝[<] t₀]
      fun t ↦ (|K| / 2) * (t₀ - t) ^ 2 := by
  have hMc : ∀ t ∈ Ioo t₁ t₀,
      HasDerivAt (compactIntervalMass u (fun _ ↦ 0) ξ) (deriv (u t) (ξ t) - deriv (u t) 0) t :=
    fun t ht_mem ↦ hasDerivAt_compactIntervalMass_of_neg isOpen_Ioo ht_mem hu_c1
      (hasDerivAt_const t (0 : ℝ))
      ((hξ_diff t ht_mem).differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
      (hξ_nonneg t ht_mem) (hu_zero_0 t ht_mem) (hu_zero_ξ t ht_mem)
      (huxx_diff t ht_mem) (hpde t ht_mem)
  exact isEquivalent_abs_compact_mass_extinction ht hMc hM0 hf hK

/-- Equivalence of the zero-mass extinction limits as $t \to t_0^-$ for the rescaled compact
mass `rescaledCompactMass (rescaledProfile u ξ) ξ` and the physical compact-interval mass
`compactIntervalMass u (fun _ ↦ 0) ξ` when $0 < \xi(t)$ on $(t_1, t_0)$. -/
theorem tendsto_rescaledCompactMass_zero_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ : ℝ}
    (ht : t₁ < t₀) (hξ : ∀ t ∈ Ioo t₁ t₀, 0 < ξ t) :
    Tendsto (rescaledCompactMass (rescaledProfile u ξ) ξ) (𝓝[<] t₀) (𝓝 0) ↔
      Tendsto (compactIntervalMass u (fun _ ↦ 0) ξ) (𝓝[<] t₀) (𝓝 0) := by
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  exact rescaledCompactMass_rescaledProfile_eq_compactIntervalMass (hξ t ht_mem)

/-- Rescaled compact-mass scaling `|rescaledCompactMass (rescaledProfile u ξ) ξ t| ~ (|K| / 2) *
(t₀ - t)^2` matching `\eqref{scaling-law-mass}`. -/
theorem isEquivalent_rescaledCompactMass_extinction_of_pde
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ K : ℝ}
    (ht : t₁ < t₀)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₁ t₀ ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ (Ioo t₁ t₀))
    (hξ_pos : ∀ t ∈ Ioo t₁ t₀, 0 < ξ t)
    (hu_zero_0 : ∀ t ∈ Ioo t₁ t₀, u t 0 = 0)
    (hu_zero_ξ : ∀ t ∈ Ioo t₁ t₀, u t (ξ t) = 0)
    (huxx_diff : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t),
      deriv (fun s ↦ u s x) t = -deriv (u t) x + deriv (deriv (u t)) x)
    (hM0 : Tendsto (rescaledCompactMass (rescaledProfile u ξ) ξ) (𝓝[<] t₀) (𝓝 0))
    (hf : Tendsto (fun t ↦ (deriv (u t) (ξ t) - deriv (u t) 0) / (t₀ - t)) (𝓝[<] t₀) (𝓝 K))
    (hK : K ≠ 0) :
    (fun t ↦ |rescaledCompactMass (rescaledProfile u ξ) ξ t|) ~[𝓝[<] t₀]
      fun t ↦ (|K| / 2) * (t₀ - t) ^ 2 := by
  have heqv := isEquivalent_compactIntervalMass_extinction_of_pde ht hu_c1 hξ_diff
    (fun t ht_mem ↦ (hξ_pos t ht_mem).le) hu_zero_0 hu_zero_ξ huxx_diff hpde
    ((tendsto_rescaledCompactMass_zero_iff ht hξ_pos).mp hM0) hf hK
  refine heqv.congr_left ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  rw [rescaledCompactMass_rescaledProfile_eq_compactIntervalMass (hξ_pos t ht_mem)]

private lemma hasDerivAt_pow_three_mul_sqrt_sub {t₀ t : ℝ} (hpos : 0 < t₀ - t) :
    HasDerivAt (fun τ ↦ (t₀ - τ) ^ 3 * Real.sqrt (t₀ - τ))
      (-(7 / 2) * (t₀ - t) ^ 2 * Real.sqrt (t₀ - t)) t := by
  let s := Real.sqrt (t₀ - t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hsub : HasDerivAt (fun τ ↦ t₀ - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hp3 : HasDerivAt (fun τ ↦ (t₀ - τ) ^ 3) (3 * (t₀ - t) ^ 2 * (-1)) t :=
    (hasDerivAt_pow 3 (t₀ - t)).comp t hsub
  have hsq_d : HasDerivAt (fun τ ↦ Real.sqrt (t₀ - τ)) (1 / (2 * s) * (-1)) t :=
    (Real.hasDerivAt_sqrt hpos.ne').comp t hsub
  refine (hp3.mul hsq_d).congr_deriv ?_
  have hs2 : t₀ - t = s ^ 2 := (Real.sq_sqrt hpos.le).symm
  change 3 * (t₀ - t) ^ 2 * -1 * s + (t₀ - t) ^ 3 * (1 / (2 * s) * -1) =
    -(7 / 2) * (t₀ - t) ^ 2 * s
  calc 3 * (t₀ - t) ^ 2 * -1 * s + (t₀ - t) ^ 3 * (1 / (2 * s) * -1)
      = 3 * (s ^ 2) ^ 2 * -1 * s + (s ^ 2) ^ 3 * (1 / (2 * s) * -1) := by rw [hs2]
    _ = -(7 / 2) * (s ^ 2) ^ 2 * s := by field_simp [hs_pos.ne']; ring
    _ = -(7 / 2) * (t₀ - t) ^ 2 * s := by rw [← hs2]

/-- Compact-region energy scaling consistency `\eqref{scaling-law-mass}`: if
$\mathcal{E}'(t) = -2 D(t)$ on $(t_1, t_0)$, $\mathcal{E}(t) \to 0$, and
$D(t) / ((t_0 - t)^2 \sqrt{t_0 - t}) \to L$ as $t \to t_0^-$, then
$\mathcal{E}(t) / \sqrt{(t_0 - t)^7} \to 4 L / 7$ as $t \to t_0^-$. -/
theorem tendsto_compact_energy_extinction {Ec D : ℝ → ℝ} {t₁ t₀ L : ℝ}
    (ht : t₁ < t₀) (hEc : ∀ t ∈ Ioo t₁ t₀, HasDerivAt Ec (-2 * D t) t)
    (hEc0 : Tendsto Ec (𝓝[<] t₀) (𝓝 0))
    (hD : Tendsto (fun t ↦ D t / ((t₀ - t) ^ 2 * Real.sqrt (t₀ - t))) (𝓝[<] t₀) (𝓝 L)) :
    Tendsto (fun t ↦ Ec t / Real.sqrt ((t₀ - t) ^ 7)) (𝓝[<] t₀) (𝓝 (4 * L / 7)) := by
  let g : ℝ → ℝ := fun t ↦ (t₀ - t) ^ 3 * Real.sqrt (t₀ - t)
  let g' : ℝ → ℝ := fun t ↦ -(7 / 2) * (t₀ - t) ^ 2 * Real.sqrt (t₀ - t)
  have hg_deriv : ∀ t ∈ Ioo t₁ t₀, HasDerivAt g (g' t) t := fun _ ht_mem ↦
    hasDerivAt_pow_three_mul_sqrt_sub (sub_pos.mpr ht_mem.2)
  have hg'_ne : ∀ t ∈ Ioo t₁ t₀, g' t ≠ 0 := fun t ht_mem ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_pos.mpr ht_mem.2).ne'))
      (Real.sqrt_pos.mpr (sub_pos.mpr ht_mem.2)).ne'
  have hg0 : Tendsto g (𝓝[<] t₀) (𝓝 0) := by
    have hcont : Continuous g := by fun_prop
    simpa [g] using (hcont.tendsto t₀).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t ↦ -2 * D t / g' t) (𝓝[<] t₀) (𝓝 (4 * L / 7)) := by
    have hmul := hD.const_mul (4 / 7)
    have heq : (4 / 7) * L = 4 * L / 7 := by ring
    rw [heq] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    have hpos : 0 < t₀ - t := sub_pos.mpr ht_mem.2
    have hsqrt_pos : 0 < Real.sqrt (t₀ - t) := Real.sqrt_pos.mpr hpos
    dsimp [g']; field_simp [hpos.ne', hsqrt_pos.ne']; ring
  refine (HasDerivAt.lhopital_zero_left_on_Ioo ht hEc hg_deriv hg'_ne hEc0 hg0 hdiv).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  have hpos : 0 ≤ t₀ - t := (sub_pos.mpr ht_mem.2).le
  have hpow7 : Real.sqrt ((t₀ - t) ^ 7) = g t := by
    have h7 : (t₀ - t) ^ 7 = ((t₀ - t) ^ 3) ^ 2 * (t₀ - t) := by ring
    rw [h7, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hpos 3)]
  rw [hpow7]

/-- Asymptotic equivalence $\mathcal{E}(t) \sim (4 L / 7) \sqrt{(t_0 - t)^7}$ with positive
prefactor $4 L / 7 > 0$ as $t \to t_0^-$ when $0 < L$. -/
theorem isEquivalent_compact_energy_extinction {Ec D : ℝ → ℝ} {t₁ t₀ L : ℝ}
    (ht : t₁ < t₀) (hEc : ∀ t ∈ Ioo t₁ t₀, HasDerivAt Ec (-2 * D t) t)
    (hEc0 : Tendsto Ec (𝓝[<] t₀) (𝓝 0))
    (hD : Tendsto (fun t ↦ D t / ((t₀ - t) ^ 2 * Real.sqrt (t₀ - t))) (𝓝[<] t₀) (𝓝 L))
    (hL : 0 < L) :
    0 < 4 * L / 7 ∧
      Ec ~[𝓝[<] t₀] fun t ↦ (4 * L / 7) * Real.sqrt ((t₀ - t) ^ 7) := by
  have hc : 0 < 4 * L / 7 := by positivity
  have hg : ∀ᶠ t in 𝓝[<] t₀, Real.sqrt ((t₀ - t) ^ 7) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    exact (Real.sqrt_pos.mpr (pow_pos (sub_pos.mpr ht_mem.2) 7)).ne'
  exact ⟨hc, isEquivalent_of_tendsto_div_of_ne_zero
    (tendsto_compact_energy_extinction ht hEc hEc0 hD) hc.ne' hg⟩

/-- PDE specialization of `\eqref{scaling-law-mass}` for `compactIntervalEnergy u (fun _ ↦ 0) ξ`
derived from the moving-boundary energy dissipation law `hasDerivAt_compactIntervalEnergy`. -/
theorem isEquivalent_compactIntervalEnergy_extinction_of_pde
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ L : ℝ}
    (ht : t₁ < t₀)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₁ t₀ ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ (Ioo t₁ t₀))
    (hξ_nonneg : ∀ t ∈ Ioo t₁ t₀, 0 ≤ ξ t)
    (hu_zero_0 : ∀ t ∈ Ioo t₁ t₀, u t 0 = 0)
    (hu_zero_ξ : ∀ t ∈ Ioo t₁ t₀, u t (ξ t) = 0)
    (hu_ne : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), u t x ≠ 0)
    (huxx_diff : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), modularBurgersResidual u t x = 0)
    (hE0 : Tendsto (compactIntervalEnergy u (fun _ ↦ 0) ξ) (𝓝[<] t₀) (𝓝 0))
    (hD : Tendsto (fun t ↦ (∫ x in (0 : ℝ)..(ξ t), deriv (u t) x ^ 2) /
      ((t₀ - t) ^ 2 * Real.sqrt (t₀ - t))) (𝓝[<] t₀) (𝓝 L))
    (hL : 0 < L) :
    0 < 4 * L / 7 ∧
      compactIntervalEnergy u (fun _ ↦ 0) ξ ~[𝓝[<] t₀]
        fun t ↦ (4 * L / 7) * Real.sqrt ((t₀ - t) ^ 7) := by
  have hEc : ∀ t ∈ Ioo t₁ t₀,
      HasDerivAt (compactIntervalEnergy u (fun _ ↦ 0) ξ)
        (-2 * ∫ x in (0 : ℝ)..(ξ t), deriv (u t) x ^ 2) t :=
    fun t ht_mem ↦ hasDerivAt_compactIntervalEnergy isOpen_Ioo ht_mem hu_c1
      (hasDerivAt_const t (0 : ℝ))
      ((hξ_diff t ht_mem).differentiableAt (Ioo_mem_nhds ht_mem.1 ht_mem.2)).hasDerivAt
      (hξ_nonneg t ht_mem) (hu_zero_0 t ht_mem) (hu_zero_ξ t ht_mem)
      (hu_ne t ht_mem) (huxx_diff t ht_mem) (hpde t ht_mem)
  exact isEquivalent_compact_energy_extinction ht hEc hE0 hD hL

/-- Equivalence of the zero-energy extinction limits as $t \to t_0^-$ for the rescaled compact
energy `rescaledCompactEnergy (rescaledProfile u ξ) ξ` and the physical compact-interval energy
`compactIntervalEnergy u (fun _ ↦ 0) ξ` when $0 < \xi(t)$ on $(t_1, t_0)$. -/
theorem tendsto_rescaledCompactEnergy_zero_iff {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ : ℝ}
    (ht : t₁ < t₀) (hξ : ∀ t ∈ Ioo t₁ t₀, 0 < ξ t) :
    Tendsto (rescaledCompactEnergy (rescaledProfile u ξ) ξ) (𝓝[<] t₀) (𝓝 0) ↔
      Tendsto (compactIntervalEnergy u (fun _ ↦ 0) ξ) (𝓝[<] t₀) (𝓝 0) := by
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  exact rescaledCompactEnergy_rescaledProfile_eq_compactIntervalEnergy (hξ t ht_mem)

/-- Rescaled compact-energy scaling `rescaledCompactEnergy (rescaledProfile u ξ) ξ t ~ (4 L / 7) *
√((t₀ - t)^7)` matching `\eqref{scaling-law-mass}`. -/
theorem isEquivalent_rescaledCompactEnergy_extinction_of_pde
    {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t₁ t₀ L : ℝ}
    (ht : t₁ < t₀)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo t₁ t₀ ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ (Ioo t₁ t₀))
    (hξ_pos : ∀ t ∈ Ioo t₁ t₀, 0 < ξ t)
    (hu_zero_0 : ∀ t ∈ Ioo t₁ t₀, u t 0 = 0)
    (hu_zero_ξ : ∀ t ∈ Ioo t₁ t₀, u t (ξ t) = 0)
    (hu_ne : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), u t x ≠ 0)
    (huxx_diff : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Ioo t₁ t₀, ∀ x ∈ Ioo 0 (ξ t), modularBurgersResidual u t x = 0)
    (hE0 : Tendsto (rescaledCompactEnergy (rescaledProfile u ξ) ξ) (𝓝[<] t₀) (𝓝 0))
    (hD : Tendsto (fun t ↦ (∫ x in (0 : ℝ)..(ξ t), deriv (u t) x ^ 2) /
      ((t₀ - t) ^ 2 * Real.sqrt (t₀ - t))) (𝓝[<] t₀) (𝓝 L))
    (hL : 0 < L) :
    0 < 4 * L / 7 ∧
      rescaledCompactEnergy (rescaledProfile u ξ) ξ ~[𝓝[<] t₀]
        fun t ↦ (4 * L / 7) * Real.sqrt ((t₀ - t) ^ 7) := by
  obtain ⟨hpos, heqv⟩ := isEquivalent_compactIntervalEnergy_extinction_of_pde ht hu_c1 hξ_diff
    (fun t ht_mem ↦ (hξ_pos t ht_mem).le) hu_zero_0 hu_zero_ξ hu_ne huxx_diff hpde
    ((tendsto_rescaledCompactEnergy_zero_iff ht hξ_pos).mp hE0) hD hL
  refine ⟨hpos, heqv.congr_left ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
  rw [rescaledCompactEnergy_rescaledProfile_eq_compactIntervalEnergy (hξ_pos t ht_mem)]

/-- Unconditional non-vacuity witness on $(0, 1)$ ($t_0 = 1$, $A = 1$, $B = 1/2$, $K = 2$,
$L = 7/4$) simultaneously instantiating `isEquivalent_interface_extinction`,
`isEquivalent_abs_compact_mass_extinction`, and `isEquivalent_compact_energy_extinction`. -/
theorem scalingLaws_witness :
    (deriv (fun t ↦ Real.sqrt (1 - t)) ~[𝓝[<] (1 : ℝ)]
        (fun t ↦ (-(1 / 2 : ℝ) / 1) * (Real.sqrt (1 - t))⁻¹) ∧
      (fun t ↦ Real.sqrt (1 - t)) ~[𝓝[<] (1 : ℝ)]
        (fun t ↦ (2 * ((1 / 2 : ℝ) / 1)) * Real.sqrt (1 - t))) ∧
    ((fun t : ℝ ↦ |-(1 - t) ^ 2|) ~[𝓝[<] (1 : ℝ)]
      fun t ↦ (|(2 : ℝ)| / 2) * (1 - t) ^ 2) ∧
    (0 < 4 * (7 / 4 : ℝ) / 7 ∧
      (fun t : ℝ ↦ (1 - t) ^ 3 * Real.sqrt (1 - t)) ~[𝓝[<] (1 : ℝ)]
        fun t ↦ (4 * (7 / 4 : ℝ) / 7) * Real.sqrt ((1 - t) ^ 7)) := by
  have ht : (0 : ℝ) < 1 := by norm_num
  let ξ : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t)
  let ux : ℝ → ℝ := fun t ↦ 1 - t
  let uxxNeg : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.sqrt (1 - t) + (1 - t)
  let Mc : ℝ → ℝ := fun t ↦ -(1 - t) ^ 2
  let f : ℝ → ℝ := fun t ↦ 2 * (1 - t)
  let Ec : ℝ → ℝ := fun t ↦ (1 - t) ^ 3 * Real.sqrt (1 - t)
  let D : ℝ → ℝ := fun t ↦ (7 / 4 : ℝ) * (1 - t) ^ 2 * Real.sqrt (1 - t)
  have hODE : ∀ t ∈ Ioo (0 : ℝ) 1, ux t ≠ 0 ∧ HasDerivAt ξ (1 - uxxNeg t / ux t) t := by
    intro t ht_mem
    have hpos : 0 < 1 - t := sub_pos.mpr ht_mem.2
    let s := Real.sqrt (1 - t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : 1 - t = s ^ 2 := (Real.sq_sqrt hpos.le).symm
    have hsub : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    refine ⟨hpos.ne', ((Real.hasDerivAt_sqrt hpos.ne').comp t hsub).congr_deriv ?_⟩
    dsimp [ux, uxxNeg]
    change 1 / (2 * s) * -1 = 1 - ((1 / 2 : ℝ) * s + (1 - t)) / (1 - t)
    rw [hs2]
    field_simp [hs_pos.ne']
    ring
  have hux : Tendsto (fun t ↦ ux t / (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    dsimp [ux]
    exact (div_self (sub_pos.mpr ht_mem.2).ne').symm
  have huxx : Tendsto (fun t ↦ uxxNeg t / Real.sqrt (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 / 2 + Real.sqrt (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_sqrt_sub_nhdsLT 1)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    have hpos : 0 < 1 - t := sub_pos.mpr ht_mem.2
    let s := Real.sqrt (1 - t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : 1 - t = s ^ 2 := (Real.sq_sqrt hpos.le).symm
    dsimp [uxxNeg]
    change 1 / 2 + s = ((1 / 2 : ℝ) * s + (1 - t)) / s
    rw [hs2]
    field_simp [hs_pos.ne']
  have hMc : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Mc (f t) t := by
    intro t _
    have hsub : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact ((hasDerivAt_pow 2 (1 - t)).comp t hsub).neg.congr_deriv (by dsimp [f]; ring)
  have hMc0 : Tendsto Mc (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous Mc := by fun_prop
    simpa [Mc] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hf : Tendsto (fun t ↦ f t / (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    dsimp [f]
    field_simp [(sub_pos.mpr ht_mem.2).ne']
  have hEc : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Ec (-2 * D t) t := by
    intro t ht_mem
    refine (hasDerivAt_pow_three_mul_sqrt_sub (sub_pos.mpr ht_mem.2)).congr_deriv ?_
    dsimp [D]; ring
  have hEc0 : Tendsto Ec (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : Continuous Ec := by fun_prop
    simpa [Ec] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun t ↦ D t / ((1 - t) ^ 2 * Real.sqrt (1 - t))) (𝓝[<] (1 : ℝ))
      (𝓝 (7 / 4 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht_mem
    have hpos : 0 < 1 - t := sub_pos.mpr ht_mem.2
    have hs_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hpos
    dsimp [D]
    field_simp [hpos.ne', hs_pos.ne']
  exact ⟨isEquivalent_interface_extinction ht hODE (tendsto_sqrt_sub_nhdsLT 1)
      hux one_ne_zero huxx (by norm_num),
    isEquivalent_abs_compact_mass_extinction ht hMc hMc0 hf (by norm_num),
    isEquivalent_compact_energy_extinction ht hEc hEc0 hD (by norm_num)⟩

end ScalingLaws

end Papers.arxiv_2205_06467
