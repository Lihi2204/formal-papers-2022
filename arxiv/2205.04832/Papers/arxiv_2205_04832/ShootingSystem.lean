/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Iuorio, Christian Kuehn,
   "Single-spike solutions to the 1D shadow Gierer-Meinhardt problem", arXiv:2205.04832 (v1),
   https://arxiv.org/abs/2205.04832, DOI: https://doi.org/10.1016/j.aml.2022.108147. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Papers.arxiv_2205_04832.ExplicitSpike
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Shooting Reformulation, Asymptotic Uniqueness, and Artificial BC Analysis

Formalizes Section 3 (`\eqref{eq:inspSYS}`, `\eqref{eq:SYSBC}`, `\eqref{eq:artBC}`, and Figure 1)
together with the repaired asymptotic uniqueness of `\eqref{eq:inspN1}` from Annalisa Iuorio and
Christian Kuehn, *Single-spike solutions to the 1D shadow Gierer-Meinhardt problem*
(`arXiv:2205.04832v1`).

## Main declarations

* `Papers.arxiv_2205_04832.IsSpikePlanarODE`, `Papers.arxiv_2205_04832.IsSpikeShootingSol`:
  first-order planar ODE `\eqref{eq:inspSYS}` and peak shooting IVP `\eqref{eq:SYSBC}`, bridged
  to `Papers.arxiv_2205_04832.IsRescaledSpikeODE` and `ODE.IsPlanarSystemSol`, with uniqueness
  and energy APIs.
* `Papers.arxiv_2205_04832.clampedSpikeField`,
  `Papers.arxiv_2205_04832.lipschitzWith_clampedSpikeField`,
  `Papers.arxiv_2205_04832.clampedEnergyV`,
  `Papers.arxiv_2205_04832.hasDerivAt_clampedEnergyV`: globally Lipschitz clamped vector field
  on `ℝ × ℝ` and its `C¹` modified energy potential.
* `Papers.arxiv_2205_04832.shootCurve`, `Papers.arxiv_2205_04832.shootU`,
  `Papers.arxiv_2205_04832.shootV`, `Papers.arxiv_2205_04832.isSpikeShootingSol_shoot`,
  `Papers.arxiv_2205_04832.shoot_at_peak_eq_spikeSol`, `Papers.arxiv_2205_04832.dist_shoot_le`:
  global shooting map via `ODE.globalSolution`, energy-IVT positivity trap on `(0, u_s(ρ*))`,
  spike recovery, and Lipschitz continuity in `a`.
* `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_zero`,
  `Papers.arxiv_2205_04832.eq_spikeSol_of_isRescaledInnerSpikeSol`,
  `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_zero_atBot`,
  `Papers.arxiv_2205_04832.eq_spikeSol_of_tendsto_add_zero`: repaired asymptotic uniqueness of
  `spikeSol` under `u(ρ) → 0` (`ρ → ±∞`) or `u(ρ) + v(ρ) → 0` (`ρ → +∞`), plus direct BVP
  uniqueness for `IsRescaledInnerSpikeSol` (`\eqref{eq:inspN1}`).
* `Papers.arxiv_2205_04832.exists_interval_shooting_satisfies_artBC`,
  `Papers.arxiv_2205_04832.not_unique_artBC_at_p2_rho10`: non-uniqueness under `\eqref{eq:artBC}`,
  instantiated at `p = 2, ρ* = 0, ρ_l = 10, δ = 0.1, η = 0.01`.
* `Papers.arxiv_2205_04832.spikeSol_peak_ordered_fig1`,
  `Papers.arxiv_2205_04832.fig1_shooting_witnesses`: Figure 1 peak height ordering
  `u_s(4) < u_s(3) < u_s(2)` and exact shooting witnesses for `p ∈ {2, 3, 4}` at inner (`ρ* = 0`)
  and boundary (`ρ* = L / ε`) peaks.

## Source correspondence

* Source: `Arxiv_IK.tex`, Sections 2–3 (`lines 118–125, 174–222`).
* `\eqref{eq:inspSYS}`, `\eqref{eq:SYSBC}` (`lines 179–193`): `IsSpikePlanarODE`,
  `IsSpikeShootingSol`, `shootCurve`, `shootU`, `shootV`, `isSpikeShootingSol_shoot`,
  `shoot_at_peak_eq_spikeSol`.
* `\eqref{eq:inspN1}` (`lines 120–125`) & `lines 195–197`: `eq_spikeSol_of_tendsto_zero`,
  `eq_spikeSol_of_isRescaledInnerSpikeSol`, `eq_spikeSol_of_tendsto_zero_atBot`,
  `eq_spikeSol_of_tendsto_add_zero`.
* `\eqref{eq:artBC}` (`lines 193–199`): `exists_interval_shooting_satisfies_artBC`,
  `not_unique_artBC_at_p2_rho10`.
* Figure 1 (`lines 202–221`): `spikeSol_peak_ordered_fig1`, `fig1_shooting_witnesses`.

## Formalization Notes

Statement discrepancy at `\eqref{eq:artBC}` (`lines 193–199`): Step 2 asserts that solving
`\eqref{eq:inspSYS}`–`\eqref{eq:SYSBC}` selects a unique `a ∈ [u_s(ρ*) - δ, u_s(ρ*) + δ]`
satisfying `u(ρ_l) + v(ρ_l) ≤ η`. By continuous dependence on `a` and the energy-IVT positivity
trap, an open interval of `a < u_s(ρ*)` yields distinct global positive solutions satisfying
`\eqref{eq:artBC}` (`exists_interval_shooting_satisfies_artBC`, refuted concretely at `p = 2,
ρ* = 0, ρ_l = 10, δ = 0.1, η = 0.01` in `not_unique_artBC_at_p2_rho10`). Uniqueness is restored
by asymptotic decay `u(ρ) → 0` or `u(ρ) + v(ρ) → 0` (`eq_spikeSol_of_tendsto_zero`,
`eq_spikeSol_of_tendsto_add_zero`).
-/

public section

namespace Papers.arxiv_2205_04832

open Filter Set Topology
open scoped NNReal

/-! ### 1. Canonical Planar ODE and Shooting Formulation (`lines 179–193`) -/

/-- Canonical first-order planar ODE `\eqref{eq:inspSYS}` for positive single-spike solutions:
`u' = v`, `v' = u - u^p`, `u > 0` on `ℝ`. -/
def IsSpikePlanarODE (p : ℝ) (u v : ℝ → ℝ) : Prop :=
  (∀ ρ : ℝ, HasDerivAt u (v ρ) ρ ∧ HasDerivAt v (u ρ - u ρ ^ p) ρ) ∧ ∀ ρ : ℝ, 0 < u ρ

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsSpikePlanarODE`. -/
theorem isSpikePlanarODE_def (p : ℝ) (u v : ℝ → ℝ) :
    IsSpikePlanarODE p u v =
      ((∀ ρ : ℝ, HasDerivAt u (v ρ) ρ ∧ HasDerivAt v (u ρ - u ρ ^ p) ρ) ∧
        ∀ ρ : ℝ, 0 < u ρ) := by
  rfl

@[simp, grind =]
theorem isSpikePlanarODE_iff (p : ℝ) (u v : ℝ → ℝ) :
    IsSpikePlanarODE p u v ↔
      (∀ ρ : ℝ, HasDerivAt u (v ρ) ρ ∧ HasDerivAt v (u ρ - u ρ ^ p) ρ) ∧ ∀ ρ : ℝ, 0 < u ρ := by
  exact Iff.rfl

/-- Shooting initial-value formulation `\eqref{eq:inspSYS}`–`\eqref{eq:SYSBC}` with peak height
`u(ρ*) = a` and zero slope `v(ρ*) = 0`. -/
def IsSpikeShootingSol (p ρStar a : ℝ) (u v : ℝ → ℝ) : Prop :=
  IsSpikePlanarODE p u v ∧ u ρStar = a ∧ v ρStar = 0

/-- Explicit defining formula for `Papers.arxiv_2205_04832.IsSpikeShootingSol`. -/
theorem isSpikeShootingSol_def (p ρStar a : ℝ) (u v : ℝ → ℝ) :
    IsSpikeShootingSol p ρStar a u v =
      (IsSpikePlanarODE p u v ∧ u ρStar = a ∧ v ρStar = 0) := by
  rfl

@[simp, grind =]
theorem isSpikeShootingSol_iff (p ρStar a : ℝ) (u v : ℝ → ℝ) :
    IsSpikeShootingSol p ρStar a u v ↔
      IsSpikePlanarODE p u v ∧ u ρStar = a ∧ v ρStar = 0 := by
  exact Iff.rfl

/-- Equivalence between `IsSpikePlanarODE` and the second-order predicate `IsRescaledSpikeODE`. -/
theorem isSpikePlanarODE_iff_isRescaledSpikeODE (p : ℝ) (u v : ℝ → ℝ) :
    IsSpikePlanarODE p u v ↔ IsRescaledSpikeODE p u ∧ v = deriv u := by
  rw [isSpikePlanarODE_iff, isRescaledSpikeODE_iff]
  refine ⟨fun ⟨hode, hpos⟩ ↦ ?_, fun ⟨⟨hode, hpos⟩, hv⟩ ↦ ?_⟩
  · have hv : v = deriv u := funext fun ρ ↦ (hode ρ).1.deriv.symm
    subst hv
    exact ⟨⟨hode, hpos⟩, rfl⟩
  · subst hv
    exact ⟨hode, hpos⟩

/-- Equivalence between `IsSpikePlanarODE` and `ODE.IsPlanarSystemSol (-1) (-1) p` for positive
trajectories. -/
theorem isSpikePlanarODE_iff_isPlanarSystemSol (p : ℝ) (u v : ℝ → ℝ) :
    IsSpikePlanarODE p u v ↔ ODE.IsPlanarSystemSol (-1) (-1) p u v ∧ ∀ ρ : ℝ, 0 < u ρ := by
  rw [isSpikePlanarODE_iff, ODE.isPlanarSystemSol_iff]
  have hforce : ∀ {x : ℝ}, 0 < x → ODE.planarForceQ (-1) (-1) p x = x - x ^ p := fun hx ↦ by
    rw [ODE.planarForceQ_of_pos hx]; ring
  exact ⟨fun ⟨hode, hpos⟩ ↦ ⟨fun ρ ↦ ⟨(hode ρ).1, by simpa only [hforce (hpos ρ)] using
    (hode ρ).2⟩, hpos⟩, fun ⟨hode, hpos⟩ ↦ ⟨fun ρ ↦ ⟨(hode ρ).1, by
    simpa only [hforce (hpos ρ)] using (hode ρ).2⟩, hpos⟩⟩

/-- The explicit profile `spikeSol p ρStar` and its derivative satisfy `IsSpikePlanarODE`. -/
theorem isSpikePlanarODE_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    IsSpikePlanarODE p (spikeSol p ρStar) (deriv (spikeSol p ρStar)) :=
  (isSpikePlanarODE_iff_isRescaledSpikeODE p _ _).mpr ⟨isRescaledSpikeODE_spikeSol hp ρStar, rfl⟩

/-- The explicit profile `spikeSol p ρStar` solves the shooting problem at peak height
`a = spikeSol p ρStar ρStar`. -/
theorem isSpikeShootingSol_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    IsSpikeShootingSol p ρStar (spikeSol p ρStar ρStar)
      (spikeSol p ρStar) (deriv (spikeSol p ρStar)) := by
  have hinner := isRescaledInnerSpikeSol_spikeSol hp ρStar
  rw [isRescaledInnerSpikeSol_iff] at hinner
  exact ⟨isSpikePlanarODE_spikeSol hp ρStar, rfl, hinner.2.1⟩

/-- Global Cauchy uniqueness for `IsSpikePlanarODE` when `1 < p`. -/
theorem IsSpikePlanarODE.eq_of_eq_at {p : ℝ} (hp : 1 < p) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSpikePlanarODE p u₁ v₁) (h₂ : IsSpikePlanarODE p u₂ v₂) {ρ₀ : ℝ}
    (hu₀ : u₁ ρ₀ = u₂ ρ₀) (hv₀ : v₁ ρ₀ = v₂ ρ₀) (ρ : ℝ) : u₁ ρ = u₂ ρ ∧ v₁ ρ = v₂ ρ :=
  ((isSpikePlanarODE_iff_isPlanarSystemSol p u₁ v₁).mp h₁).1.eq_of_eq_at hp
    ((isSpikePlanarODE_iff_isPlanarSystemSol p u₂ v₂).mp h₂).1 hu₀ hv₀ ρ

/-- Global uniqueness of shooting solutions sharing the same peak height `a` when `1 < p`. -/
theorem IsSpikeShootingSol.eq_of_eq_at {p : ℝ} (hp : 1 < p) {ρStar a : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : IsSpikeShootingSol p ρStar a u₁ v₁)
    (h₂ : IsSpikeShootingSol p ρStar a u₂ v₂) (ρ : ℝ) : u₁ ρ = u₂ ρ ∧ v₁ ρ = v₂ ρ :=
  h₁.1.eq_of_eq_at hp h₂.1 (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.trans h₂.2.2.symm) ρ

/-- Identification of the peak amplitude `spikeSol p ρStar ρStar` with `ODE.planarZeroIntercept`. -/
theorem spikeSol_at_peak_eq_planarZeroIntercept {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    spikeSol p ρStar ρStar = ODE.planarZeroIntercept (-1) p := by
  rw [spikeSol_at_peak hp ρStar, ODE.planarZeroIntercept_apply]
  simp [add_comm]

/-- Conservation of planar Hamiltonian energy `ODE.planarEnergyE (-1) (-1) p` along any
`IsSpikePlanarODE` trajectory for `0 < p`. -/
theorem planarEnergyE_eq_const_of_isSpikePlanarODE {p : ℝ} (hp : 0 < p) {u v : ℝ → ℝ}
    (h : IsSpikePlanarODE p u v) (ρ ρ₀ : ℝ) :
    ODE.planarEnergyE (-1) (-1) p (u ρ) (v ρ) = ODE.planarEnergyE (-1) (-1) p (u ρ₀) (v ρ₀) :=
  ODE.planarEnergyE_eq_const_of_isPlanarSystemSol hp
    ((isSpikePlanarODE_iff_isPlanarSystemSol p u v).mp h).1 ρ ρ₀

private lemma planarPotentialU_neg_one_factor {p x : ℝ} (hp : -1 < p) (hx : 0 < x) :
    ODE.planarPotentialU (-1) (-1) p x = 2 / (p + 1) * x ^ 2 * (x ^ (p - 1) - (p + 1) / 2) := by
  have hpow : |x| ^ (p + 1) = x ^ 2 * x ^ (p - 1) := by
    rw [abs_of_pos hx, show p + 1 = (2 : ℝ) + (p - 1) by ring, Real.rpow_add hx,
      show (2 : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
  rw [ODE.planarPotentialU_apply, hpow]; field_simp [show p + 1 ≠ 0 by linarith]; ring

/-- The planar potential vanishes at the spike peak height `spikeSol p ρStar ρStar`. -/
theorem planarPotentialU_at_spikePeak {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    ODE.planarPotentialU (-1) (-1) p (spikeSol p ρStar ρStar) = 0 := by
  rw [spikeSol_at_peak_eq_planarZeroIntercept hp ρStar]
  exact (ODE.planarPotentialU_neg_one_eq_zero_iff_of_mu_neg (by norm_num) (by linarith) hp.ne'
    _).mpr (Or.inr (Or.inl rfl))

private lemma spikePeak_rpow_sub_one {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    spikeSol p ρStar ρStar ^ (p - 1) = (p + 1) / 2 := by
  rw [spikeSol_at_peak_eq_planarZeroIntercept hp ρStar,
    ODE.planarZeroIntercept_rpow_sub_one (-1) (by linarith) hp.ne']; norm_num

/-- For `1 < p` and `a ∈ (0, spikeSol p ρStar ρStar)`, the planar potential `U(a)` is strictly
negative. -/
theorem planarPotentialU_neg_of_mem_Ioo {p : ℝ} (hp : 1 < p) {ρStar a : ℝ}
    (ha : a ∈ Set.Ioo 0 (spikeSol p ρStar ρStar)) :
    ODE.planarPotentialU (-1) (-1) p a < 0 := by
  have hlt : a ^ (p - 1) < (p + 1) / 2 :=
    spikePeak_rpow_sub_one hp ρStar ▸ Real.rpow_lt_rpow ha.1.le ha.2 (sub_pos.mpr hp)
  have hcoef : 0 < 2 / (p + 1) * a ^ 2 :=
    mul_pos (div_pos two_pos (by linarith)) (sq_pos_of_pos ha.1)
  rw [planarPotentialU_neg_one_factor (by linarith) ha.1]
  exact mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hlt)

/-- For `1 < p` and `spikeSol p ρStar ρStar ≤ x`, the planar potential `U(x)` is nonnegative. -/
theorem planarPotentialU_nonneg_of_ge_spikePeak {p : ℝ} (hp : 1 < p) {ρStar x : ℝ}
    (hx : spikeSol p ρStar ρStar ≤ x) : 0 ≤ ODE.planarPotentialU (-1) (-1) p x := by
  have hpeak_pos : 0 < spikeSol p ρStar ρStar := spikeSol_pos (by linarith) ρStar ρStar
  have hle : (p + 1) / 2 ≤ x ^ (p - 1) :=
    spikePeak_rpow_sub_one hp ρStar ▸ Real.rpow_le_rpow hpeak_pos.le hx (sub_pos.mpr hp).le
  rw [planarPotentialU_neg_one_factor (by linarith) (hpeak_pos.trans_le hx)]
  exact mul_nonneg (mul_nonneg (div_pos two_pos (by linarith)).le (sq_nonneg x))
    (sub_nonneg.mpr hle)

/-- Non-vacuity witness: the constant equilibrium `(1, 0)` solves `IsSpikePlanarODE`. -/
theorem isSpikePlanarODE_const_one (p : ℝ) : IsSpikePlanarODE p (fun _ ↦ 1) (fun _ ↦ 0) :=
  ⟨fun ρ ↦ ⟨hasDerivAt_const ρ 1, by simpa using hasDerivAt_const ρ (0 : ℝ)⟩, fun _ ↦ zero_lt_one⟩

/-- Non-vacuity witness: `(1, 0)` solves the shooting problem with `a = 1`. -/
theorem isSpikeShootingSol_const_one (p ρStar : ℝ) :
    IsSpikeShootingSol p ρStar 1 (fun _ ↦ 1) (fun _ ↦ 0) :=
  ⟨isSpikePlanarODE_const_one p, rfl, rfl⟩

/-- Non-tautology check: `u = 0` violates strict positivity of `IsSpikePlanarODE`. -/
theorem not_isSpikePlanarODE_const_zero (p : ℝ) (v : ℝ → ℝ) : ¬ IsSpikePlanarODE p (fun _ ↦ 0) v :=
  fun ⟨_, hpos⟩ ↦ (hpos 0).false

/-- Non-tautology check: `u ≡ 2` cannot solve the shooting problem for `1 < p`. -/
theorem not_isSpikeShootingSol_const_two {p : ℝ} (hp : 1 < p) (ρStar : ℝ) (v : ℝ → ℝ) :
    ¬ IsSpikeShootingSol p ρStar 2 (fun _ ↦ 2) v := by
  rintro ⟨⟨hode, _⟩, _, _⟩
  have hv_eq : ∀ ρ, v ρ = 0 := fun ρ ↦ ((hasDerivAt_const ρ (2 : ℝ)).unique (hode ρ).1).symm
  have hd : HasDerivAt v 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (.of_forall hv_eq)
  have h2 : (2 : ℝ) - (2 : ℝ) ^ p = 0 := (hode 0).2.unique hd
  have h2p : (2 : ℝ) < (2 : ℝ) ^ p := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  linarith

/-! ### 2. Globally Lipschitz Clamped Shooting Map and Positivity Trap -/

/-- Globally Lipschitz clamped planar vector field `(u, v) ↦ (v, u - clamp_{[0, B]}(u)^p)`. -/
noncomputable def clampedSpikeField (p B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, z.1 - (max 0 (min z.1 B)) ^ p)

/-- Explicit defining formula for `Papers.arxiv_2205_04832.clampedSpikeField`. -/
theorem clampedSpikeField_def (p B : ℝ) :
    clampedSpikeField p B = fun z ↦ (z.2, z.1 - (max 0 (min z.1 B)) ^ p) := by
  rfl

@[simp, grind =]
theorem clampedSpikeField_apply (p B : ℝ) (z : ℝ × ℝ) :
    clampedSpikeField p B z = (z.2, z.1 - (max 0 (min z.1 B)) ^ p) := by
  rfl

private lemma clamp_sub_le (B x y : ℝ) :
    max 0 (min x B) - max 0 (min y B) ≤ |x - y| := by
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : min x B ≤ min y B + |x - y| := by
    rcases le_total y B with hyB | hBy
    · rw [min_eq_left hyB]; exact (min_le_left x B).trans (by linarith)
    · rw [min_eq_right hBy]
      exact (min_le_right x B).trans (by linarith [abs_nonneg (x - y)])
  exact sub_le_iff_le_add.mpr
    (max_le (by positivity) (by linarith [le_max_right (0 : ℝ) (min y B)]))

private lemma abs_clamp_sub_le (B x y : ℝ) :
    |max 0 (min x B) - max 0 (min y B)| ≤ |x - y| :=
  abs_le.mpr ⟨by linarith [clamp_sub_le B y x, abs_sub_comm x y], clamp_sub_le B x y⟩

/-- Global Lipschitz bound for `clampedSpikeField p B` when `1 < p` and `0 ≤ B`. -/
theorem lipschitzWith_clampedSpikeField {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B) :
    LipschitzWith (⟨1 + p * B ^ (p - 1), by positivity⟩ : ℝ≥0) (clampedSpikeField p B) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  set c₁ : ℝ := max 0 (min z₁.1 B)
  set c₂ : ℝ := max 0 (min z₂.1 B)
  have hc₁_le : c₁ ≤ B := max_le hB (min_le_right z₁.1 B)
  have hc₂_le : c₂ ≤ B := max_le hB (min_le_right z₂.1 B)
  have hQ := ODE.abs_planarForceQ_sub_le_of_one_lt 0 1 hp
    (abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min z₁.1 B)], hc₁_le⟩)
    (abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min z₂.1 B)], hc₂_le⟩)
  rw [ODE.planarForceQ_of_nonneg (by linarith) (le_max_left 0 _),
    ODE.planarForceQ_of_nonneg (by linarith) (le_max_left 0 _)] at hQ
  simp only [neg_zero, zero_mul, zero_add, one_mul, abs_zero, abs_one] at hQ
  have hpow : |c₁ ^ p - c₂ ^ p| ≤ p * B ^ (p - 1) * |z₁.1 - z₂.1| :=
    hQ.trans (mul_le_mul_of_nonneg_left (abs_clamp_sub_le B z₁.1 z₂.1) (by positivity))
  have hd1 : |z₁.1 - z₂.1| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |z₁.2 - z₂.2| ≤ dist z₁ z₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have htri : |(z₁.1 - c₁ ^ p) - (z₂.1 - c₂ ^ p)| ≤ |z₁.1 - z₂.1| + |c₁ ^ p - c₂ ^ p| := by
    rw [show (z₁.1 - c₁ ^ p) - (z₂.1 - c₂ ^ p) = (z₁.1 - z₂.1) - (c₁ ^ p - c₂ ^ p) by ring]
    exact abs_sub _ _
  have h2 : |(z₁.1 - c₁ ^ p) - (z₂.1 - c₂ ^ p)| ≤ (1 + p * B ^ (p - 1)) * dist z₁ z₂ := by
    linarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ p * B ^ (p - 1) by positivity)]
  have h1 : |z₁.2 - z₂.2| ≤ (1 + p * B ^ (p - 1)) * dist z₁ z₂ := by
    nlinarith [show 0 ≤ p * B ^ (p - 1) by positivity, dist_nonneg (x := z₁) (y := z₂)]
  rw [clampedSpikeField_apply, clampedSpikeField_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le h1 h2

/-- Modified `C¹` potential associated with `clampedSpikeField p B`, matching
`ODE.planarPotentialU (-1) (-1) p` on `(0, B]` and extending quadratically outside `[0, B]`. -/
noncomputable def clampedEnergyV (p B u : ℝ) : ℝ :=
  if u ≤ 0 then -u ^ 2
  else if u ≤ B then ODE.planarPotentialU (-1) (-1) p u
  else -u ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (u - B)

/-- Explicit defining formula for `Papers.arxiv_2205_04832.clampedEnergyV`. -/
theorem clampedEnergyV_def (p B : ℝ) :
    clampedEnergyV p B = fun u ↦
      if u ≤ 0 then -u ^ 2
      else if u ≤ B then ODE.planarPotentialU (-1) (-1) p u
      else -u ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (u - B) := by
  rfl

@[simp, grind =]
theorem clampedEnergyV_apply (p B u : ℝ) :
    clampedEnergyV p B u =
      if u ≤ 0 then -u ^ 2
      else if u ≤ B then ODE.planarPotentialU (-1) (-1) p u
      else -u ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (u - B) := by
  rfl

theorem clampedEnergyV_zero (p B : ℝ) : clampedEnergyV p B 0 = 0 := by
  simp [clampedEnergyV_apply]

theorem clampedEnergyV_of_mem_Icc {p B u : ℝ} (hp : p ≠ -1) (hu0 : 0 ≤ u) (huB : u ≤ B) :
    clampedEnergyV p B u = ODE.planarPotentialU (-1) (-1) p u := by
  rcases hu0.eq_or_lt with rfl | hpos
  · rw [clampedEnergyV_zero, ODE.planarPotentialU_zero hp]
  · simp [clampedEnergyV_apply, not_le.mpr hpos, huB]

theorem clampedEnergyV_of_ge {p B u : ℝ} (hB : 0 < B) (huB : B ≤ u) :
    clampedEnergyV p B u = -u ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (u - B) := by
  rcases huB.eq_or_lt with rfl | hgt
  · simp only [clampedEnergyV_apply, not_le.mpr hB, ↓reduceIte, le_refl,
      ODE.planarPotentialU_apply, abs_of_pos hB]
    ring
  · simp [clampedEnergyV_apply, not_le.mpr (hB.trans hgt), not_le.mpr hgt]

private lemma hasDerivAt_quadTail (p B u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -x ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (x - B))
      (-2 * (u - B ^ p)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).fun_neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * B ^ p * (x - B)) (2 * B ^ p) u := by
    simpa using (((hasDerivAt_id u).sub_const B).const_mul (2 * B ^ p))
  exact ((h1.fun_add (hasDerivAt_const u _)).fun_add h2).congr_deriv (by ring)

/-- Global `C¹` derivative of `clampedEnergyV p B` on `ℝ` for `1 < p` and `0 < B`:
`V'(u) = -2 * (u - clamp_{[0, B]}(u)^p)`. -/
theorem hasDerivAt_clampedEnergyV {p B : ℝ} (hp : 1 < p) (hB : 0 < B) (u : ℝ) :
    HasDerivAt (clampedEnergyV p B) (-2 * (u - (max 0 (min u B)) ^ p)) u := by
  have hp0 : p ≠ 0 := by linarith
  have hp_neg1 : p ≠ -1 := by linarith
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hd : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).fun_neg).congr_deriv (by ring)
    have hev : (fun x : ℝ ↦ -x ^ 2) =ᶠ[𝓝 u] clampedEnergyV p B := by
      filter_upwards [Iio_mem_nhds hu0] with x hx; simp [clampedEnergyV_apply, hx.le]
    refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [max_eq_left (min_le_of_left_le hu0.le), Real.zero_rpow hp0]; ring
  · have hL : HasDerivWithinAt (clampedEnergyV p B) 0 (Iic 0) 0 :=
      (by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).fun_neg).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ -x ^ 2) 0 (Iic 0) 0).congr
        (fun x hx ↦ by simp [clampedEnergyV_apply, mem_Iic.mp hx]) (by simp)
    have hR : HasDerivWithinAt (clampedEnergyV p B) 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (ODE.planarPotentialU (-1) (-1) p) 0 (Icc 0 B) 0 := by
        simpa [ODE.planarForceQ_zero] using
          (ODE.hasDerivAt_planarPotentialU (-1) (-1) (q := p) (by linarith) 0).hasDerivWithinAt
      have hcc := hd.congr (fun x hx ↦ clampedEnergyV_of_mem_Icc hp_neg1 hx.1 hx.2)
        (by rw [clampedEnergyV_zero, ODE.planarPotentialU_zero hp_neg1])
      refine hcc.mono_of_mem_nhdsWithin ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB), self_mem_nhdsWithin]
        with x hxB hx0
      exact ⟨hx0, hxB.le⟩
    have hU := hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hL.union hR)
    refine hU.congr_deriv ?_
    rw [min_eq_left hB.le, max_self, Real.zero_rpow hp0]; ring
  · rcases lt_trichotomy u B with huB | huB | huB
    · have hd := ODE.hasDerivAt_planarPotentialU (-1) (-1) (q := p) (by linarith) u
      have hev : ODE.planarPotentialU (-1) (-1) p =ᶠ[𝓝 u] clampedEnergyV p B := by
        filter_upwards [Ioo_mem_nhds hu0 huB] with x hx
        exact (clampedEnergyV_of_mem_Icc hp_neg1 hx.1.le hx.2.le).symm
      refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [ODE.planarForceQ_of_pos hu0, min_eq_left huB.le, max_eq_right hu0.le]; ring
    · rw [huB]
      have hL : HasDerivWithinAt (clampedEnergyV p B) (-2 * (B - B ^ p)) (Iic B) B := by
        have hd : HasDerivWithinAt (ODE.planarPotentialU (-1) (-1) p)
            (-2 * ODE.planarForceQ (-1) (-1) p B) (Icc 0 B) B :=
          (ODE.hasDerivAt_planarPotentialU (-1) (-1) (q := p) (by linarith) B).hasDerivWithinAt
        have hcc := hd.congr (fun x hx ↦ clampedEnergyV_of_mem_Icc hp_neg1 hx.1 hx.2)
          (clampedEnergyV_of_mem_Icc hp_neg1 hB.le le_rfl)
        have hic : HasDerivWithinAt (clampedEnergyV p B)
            (-2 * ODE.planarForceQ (-1) (-1) p B) (Iic B) B := by
          refine hcc.mono_of_mem_nhdsWithin ?_
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hB), self_mem_nhdsWithin]
            with x hx0 hxB
          exact ⟨hx0.le, hxB⟩
        refine hic.congr_deriv ?_
        rw [ODE.planarForceQ_of_pos hB]; ring
      have hR : HasDerivWithinAt (clampedEnergyV p B) (-2 * (B - B ^ p)) (Ici B) B :=
        (hasDerivAt_quadTail p B B).hasDerivWithinAt.congr
          (fun x hx ↦ clampedEnergyV_of_ge hB hx) (clampedEnergyV_of_ge hB le_rfl)
      have hU := hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := B)]; exact hL.union hR)
      refine hU.congr_deriv ?_
      rw [min_self, max_eq_right hB.le]
    · have hev : (fun x : ℝ ↦ -x ^ 2 + 2 / (p + 1) * B ^ (p + 1) + 2 * B ^ p * (x - B)) =ᶠ[𝓝 u]
          clampedEnergyV p B := by
        filter_upwards [Ioi_mem_nhds huB] with x hx
        exact (clampedEnergyV_of_ge hB hx.le).symm
      refine ((hasDerivAt_quadTail p B u).congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [min_eq_right huB.le, max_eq_right hB.le]

private lemma clampedEnergyV_add_sq_eq_const {p B : ℝ} (hp : 1 < p) (hB : 0 < B)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (clampedSpikeField p B (γ t)) t) (t t₀ : ℝ) :
    (γ t).2 ^ 2 + clampedEnergyV p B (γ t).1 = (γ t₀).2 ^ 2 + clampedEnergyV p B (γ t₀).1 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ (γ r).2 ^ 2 + clampedEnergyV p B (γ r).1) 0 s := by
    intro s
    have hf : HasDerivAt (fun r ↦ (γ r).1) (γ s).2 s :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
        (hγ s)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    have hs : HasDerivAt (fun r ↦ (γ r).2) ((γ s).1 - (max 0 (min (γ s).1 B)) ^ p) s :=
      (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
        (hγ s)).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [ContinuousLinearMap.coe_snd', clampedSpikeField_apply])
    have hV := (hasDerivAt_clampedEnergyV hp hB (γ s).1).comp s hf
    exact ((hs.pow 2).fun_add hV).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t t₀

/-- Global solution curve of the clamped shooting IVP started at `(a, 0)` at `ρ = ρ*`
(`ODE.globalSolution` evaluated at `ρ - ρ*` for `1 < p`, and `(a, 0)` otherwise). -/
noncomputable def shootCurve (p ρStar a ρ : ℝ) : ℝ × ℝ :=
  if hp : 1 < p then
    ODE.globalSolution (clampedSpikeField p (spikeSol p ρStar ρStar))
      (lipschitzWith_clampedSpikeField hp (spikeSol_pos (by linarith) ρStar ρStar).le)
      (a, 0) (ρ - ρStar)
  else (a, 0)

/-- Explicit defining formula for `Papers.arxiv_2205_04832.shootCurve`. -/
theorem shootCurve_def (p ρStar a : ℝ) :
    shootCurve p ρStar a = fun ρ ↦
      if hp : 1 < p then
        ODE.globalSolution (clampedSpikeField p (spikeSol p ρStar ρStar))
          (lipschitzWith_clampedSpikeField hp (spikeSol_pos (by linarith) ρStar ρStar).le)
          (a, 0) (ρ - ρStar)
      else (a, 0) := by
  rfl

@[simp, grind =]
theorem shootCurve_apply (p ρStar a ρ : ℝ) :
    shootCurve p ρStar a ρ =
      if hp : 1 < p then
        ODE.globalSolution (clampedSpikeField p (spikeSol p ρStar ρStar))
          (lipschitzWith_clampedSpikeField hp (spikeSol_pos (by linarith) ρStar ρStar).le)
          (a, 0) (ρ - ρStar)
      else (a, 0) := by
  rfl

/-- First component `u(ρ)` of the global shooting map `shootCurve`. -/
noncomputable def shootU (p ρStar a ρ : ℝ) : ℝ :=
  (shootCurve p ρStar a ρ).1

/-- Explicit defining formula for `Papers.arxiv_2205_04832.shootU`. -/
theorem shootU_def (p ρStar a : ℝ) : shootU p ρStar a = fun ρ ↦ (shootCurve p ρStar a ρ).1 := by
  rfl

@[simp, grind =]
theorem shootU_apply (p ρStar a ρ : ℝ) :
    shootU p ρStar a ρ = (shootCurve p ρStar a ρ).1 := by
  rfl

/-- Second component `v(ρ)` of the global shooting map `shootCurve`. -/
noncomputable def shootV (p ρStar a ρ : ℝ) : ℝ :=
  (shootCurve p ρStar a ρ).2

/-- Explicit defining formula for `Papers.arxiv_2205_04832.shootV`. -/
theorem shootV_def (p ρStar a : ℝ) : shootV p ρStar a = fun ρ ↦ (shootCurve p ρStar a ρ).2 := by
  rfl

@[simp, grind =]
theorem shootV_apply (p ρStar a ρ : ℝ) :
    shootV p ρStar a ρ = (shootCurve p ρStar a ρ).2 := by
  rfl

theorem shootCurve_of_one_lt {p : ℝ} (hp : 1 < p) (ρStar a ρ : ℝ) :
    shootCurve p ρStar a ρ =
      ODE.globalSolution (clampedSpikeField p (spikeSol p ρStar ρStar))
        (lipschitzWith_clampedSpikeField hp (spikeSol_pos (by linarith) ρStar ρStar).le)
        (a, 0) (ρ - ρStar) := by
  rw [shootCurve_apply]; split_ifs; rfl

theorem shootCurve_at_peak (p ρStar a : ℝ) : shootCurve p ρStar a ρStar = (a, 0) := by
  rw [shootCurve_apply]; split_ifs
  · rw [sub_self]; exact ODE.globalSolution_zero _ _ _
  · rfl

theorem shootU_at_peak (p ρStar a : ℝ) : shootU p ρStar a ρStar = a := by
  rw [shootU_apply, shootCurve_at_peak]

theorem shootV_at_peak (p ρStar a : ℝ) : shootV p ρStar a ρStar = 0 := by
  rw [shootV_apply, shootCurve_at_peak]

private lemma hasDerivAt_shootCurve {p : ℝ} (hp : 1 < p) (ρStar a ρ : ℝ) :
    HasDerivAt (shootCurve p ρStar a)
      (clampedSpikeField p (spikeSol p ρStar ρStar) (shootCurve p ρStar a ρ)) ρ := by
  have hB : 0 ≤ spikeSol p ρStar ρStar := (spikeSol_pos (by linarith) ρStar ρStar).le
  have hd : HasDerivAt (fun r : ℝ ↦ r - ρStar) 1 ρ := (hasDerivAt_id' ρ).sub_const ρStar
  have hscomp := (ODE.hasDerivAt_globalSolution (clampedSpikeField p (spikeSol p ρStar ρStar))
    (lipschitzWith_clampedSpikeField hp hB) (a, 0) (ρ - ρStar)).scomp ρ hd
  refine (hscomp.congr_of_eventuallyEq (.of_forall fun r ↦
    shootCurve_of_one_lt hp ρStar a r)).congr_deriv ?_
  rw [one_smul, ← shootCurve_of_one_lt hp]

/-- Positivity trap and global shooting solvability: for every `1 < p`, `ρ* : ℝ`, and
`a ∈ (0, spikeSol p ρ* ρ*)`, the global shooting trajectory remains strictly inside `(0, u_s(ρ*))`
for all `ρ : ℝ` and solves `\eqref{eq:inspSYS}`–`\eqref{eq:SYSBC}`. -/
theorem isSpikeShootingSol_shoot {p : ℝ} (hp : 1 < p) (ρStar : ℝ) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (spikeSol p ρStar ρStar)) :
    (∀ ρ : ℝ, shootU p ρStar a ρ ∈ Set.Ioo 0 (spikeSol p ρStar ρStar)) ∧
      IsSpikeShootingSol p ρStar a (shootU p ρStar a) (shootV p ρStar a) := by
  set B : ℝ := spikeSol p ρStar ρStar
  have hB : 0 < B := spikeSol_pos (by linarith) ρStar ρStar
  have hγ : ∀ ρ, HasDerivAt (shootCurve p ρStar a)
      (clampedSpikeField p B (shootCurve p ρStar a ρ)) ρ := hasDerivAt_shootCurve hp ρStar a
  have hE : ∀ ρ : ℝ, shootV p ρStar a ρ ^ 2 + clampedEnergyV p B (shootU p ρStar a ρ) =
      ODE.planarPotentialU (-1) (-1) p a := fun ρ ↦ by
    have hc := clampedEnergyV_add_sq_eq_const hp hB hγ ρ ρStar
    rw [shootCurve_at_peak] at hc
    simpa only [shootU_apply, shootV_apply, zero_pow two_ne_zero, zero_add,
      clampedEnergyV_of_mem_Icc (by linarith : p ≠ -1) ha.1.le ha.2.le] using hc
  have hU_neg : ODE.planarPotentialU (-1) (-1) p a < 0 := planarPotentialU_neg_of_mem_Ioo hp ha
  have hV_neg : ∀ ρ : ℝ, clampedEnergyV p B (shootU p ρStar a ρ) < 0 := fun ρ ↦ by
    linarith [hE ρ, sq_nonneg (shootV p ρStar a ρ)]
  have hne0 : ∀ ρ : ℝ, shootU p ρStar a ρ ≠ 0 := fun ρ h0 ↦ by
    have := hV_neg ρ; rw [h0, clampedEnergyV_zero] at this; exact lt_irrefl 0 this
  have hneB : ∀ ρ : ℝ, shootU p ρStar a ρ ≠ B := fun ρ hB_eq ↦ by
    have := hV_neg ρ
    rw [hB_eq, clampedEnergyV_of_mem_Icc (by linarith : p ≠ -1) hB.le le_rfl,
      planarPotentialU_at_spikePeak hp ρStar] at this
    exact lt_irrefl 0 this
  have hcont : Continuous (shootU p ρStar a) := continuous_iff_continuousAt.mpr fun ρ ↦
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ρ (hγ ρ)).continuousAt
  have hmem : ∀ ρ : ℝ, shootU p ρStar a ρ ∈ Set.Ioo 0 B := fun ρ ↦ ⟨by_contra fun hle ↦ by
    obtain ⟨ρ₀, hρ₀⟩ := intermediate_value_univ ρ ρStar hcont
      ⟨not_lt.mp hle, (shootU_at_peak p ρStar a ▸ ha.1).le⟩
    exact hne0 ρ₀ hρ₀, by_contra fun hge ↦ by
    obtain ⟨ρ₀, hρ₀⟩ := intermediate_value_univ ρStar ρ hcont
      ⟨(shootU_at_peak p ρStar a ▸ ha.2).le, not_lt.mp hge⟩
    exact hneB ρ₀ hρ₀⟩
  refine ⟨hmem, ⟨fun ρ ↦ ⟨?_, ?_⟩, fun ρ ↦ (hmem ρ).1⟩,
    shootU_at_peak p ρStar a, shootV_at_peak p ρStar a⟩
  · have hfst : Prod.fst ∘ shootCurve p ρStar a = shootU p ρStar a := rfl
    simpa only [hfst, clampedSpikeField_apply, ContinuousLinearMap.coe_fst', shootV_apply] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ρ (hγ ρ)
  · have hsnd : Prod.snd ∘ shootCurve p ρStar a = shootV p ρStar a := rfl
    have hclamp : max 0 (min (shootCurve p ρStar a ρ).1 B) = (shootCurve p ρStar a ρ).1 := by
      rw [← shootU_apply p ρStar a ρ, min_eq_left (hmem ρ).2.le, max_eq_right (hmem ρ).1.le]
    simpa only [hsnd, clampedSpikeField_apply, ContinuousLinearMap.coe_snd',
      hclamp, shootU_apply] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ρ (hγ ρ)

/-- At the analytical peak height `a = spikeSol p ρ* ρ*`, the global shooting solution recovers
`spikeSol p ρ*` and its derivative identically on `ℝ`. -/
theorem shoot_at_peak_eq_spikeSol {p : ℝ} (hp : 1 < p) (ρStar : ℝ) :
    shootU p ρStar (spikeSol p ρStar ρStar) = spikeSol p ρStar ∧
      shootV p ρStar (spikeSol p ρStar ρStar) = deriv (spikeSol p ρStar) := by
  set B : ℝ := spikeSol p ρStar ρStar
  have hB : 0 ≤ B := (spikeSol_pos (by linarith) ρStar ρStar).le
  set γ : ℝ → ℝ × ℝ := fun t ↦ (spikeSol p ρStar (ρStar + t), deriv (spikeSol p ρStar) (ρStar + t))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (clampedSpikeField p B (γ t)) t := fun t ↦ by
    have hshift : HasDerivAt (fun s : ℝ ↦ ρStar + s) 1 t := (hasDerivAt_id t).const_add ρStar
    have h1 := ((hasDerivAt_spikeSol hp ρStar (ρStar + t)).congr_deriv
      (deriv_spikeSol hp ρStar (ρStar + t)).symm).comp t hshift
    have h2 := (hasSecondDerivAt_spikeSol hp ρStar (ρStar + t)).comp t hshift
    have hclamp : max 0 (min (spikeSol p ρStar (ρStar + t)) B) = spikeSol p ρStar (ρStar + t) := by
      rw [min_eq_left (isMaxOn_spikeSol hp ρStar (mem_univ _)),
        max_eq_right (spikeSol_pos (by linarith) ρStar _).le]
    refine ((h1.prodMk h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    simp only [clampedSpikeField_apply, γ, hclamp, mul_one]
  have huniq := ODE.eq_globalSolution (clampedSpikeField p B)
    (lipschitzWith_clampedSpikeField hp hB) hγ_deriv
  have hγ0 : γ 0 = (B, 0) := by
    have hinner := isRescaledInnerSpikeSol_spikeSol hp ρStar
    rw [isRescaledInnerSpikeSol_iff] at hinner; simp [γ, B, hinner.2.1]
  rw [hγ0] at huniq
  have heq : ∀ ρ : ℝ, shootCurve p ρStar B ρ = (spikeSol p ρStar ρ, deriv (spikeSol p ρStar) ρ) :=
    fun ρ ↦ by
      have hρ := congrFun huniq (ρ - ρStar); simp only [γ, add_sub_cancel] at hρ
      rw [shootCurve_of_one_lt hp, ← hρ]
  exact ⟨funext fun ρ ↦ by rw [shootU_apply, heq ρ], funext fun ρ ↦ by rw [shootV_apply, heq ρ]⟩

/-- Exponential Lipschitz dependence of the shooting curve on the initial peak height `a`. -/
theorem dist_shoot_le {p : ℝ} (hp : 1 < p) (ρStar a₁ a₂ ρ : ℝ) :
    dist (shootCurve p ρStar a₁ ρ) (shootCurve p ρStar a₂ ρ) ≤
      |a₁ - a₂| * Real.exp ((1 + p * spikeSol p ρStar ρStar ^ (p - 1)) * |ρ - ρStar|) := by
  have hB : 0 ≤ spikeSol p ρStar ρStar := (spikeSol_pos (by linarith) ρStar ρStar).le
  have h := ODE.dist_globalSolution_le (clampedSpikeField p (spikeSol p ρStar ρStar))
    (lipschitzWith_clampedSpikeField hp hB) (a₁, 0) (a₂, 0) (ρ - ρStar)
  have hdist0 : dist (a₁, (0 : ℝ)) (a₂, (0 : ℝ)) = |a₁ - a₂| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_zero, max_eq_left (abs_nonneg _)]
  rw [shootCurve_of_one_lt hp, shootCurve_of_one_lt hp, ← hdist0]
  exact h

/-! ### 3. Repaired Asymptotic Uniqueness (`lines 120–125, 195–197`) -/

private lemma eq_spikePeak_of_energy_zero {p ρStar a : ℝ} (hp : 1 < p) (ha : 0 < a)
    (hU : ODE.planarPotentialU (-1) (-1) p a = 0) : a = spikeSol p ρStar ρStar := by
  rw [ODE.planarPotentialU_neg_one_eq_zero_iff_of_mu_neg (by norm_num) (by linarith) hp.ne' a] at hU
  rcases hU with rfl | hpos | hneg
  · exact absurd rfl ha.ne'
  · rw [spikeSol_at_peak_eq_planarZeroIntercept hp ρStar]; exact hpos
  · linarith [ODE.planarZeroIntercept_pos (μ := -1) (q := p) (by norm_num) (by linarith)]

/-- Repaired uniqueness under far-field decay as `ρ → +∞`: any positive shooting solution of
`\eqref{eq:inspSYS}`–`\eqref{eq:SYSBC}` satisfying `u(ρ) → 0` as `ρ → +∞` has peak height
`a = u_s(ρ*)` and coincides identically with `(u_s, u_s')`. -/
theorem eq_spikeSol_of_tendsto_zero {p ρStar a : ℝ} {u v : ℝ → ℝ} (hp : 1 < p)
    (hsol : IsSpikeShootingSol p ρStar a u v) (htend : Tendsto u atTop (𝓝 0)) :
    a = spikeSol p ρStar ρStar ∧ u = spikeSol p ρStar ∧ v = deriv (spikeSol p ρStar) := by
  rcases hsol with ⟨hode, huPeak, hvPeak⟩
  have hE : ∀ ρ : ℝ, v ρ ^ 2 + ODE.planarPotentialU (-1) (-1) p (u ρ) =
      ODE.planarPotentialU (-1) (-1) p a := fun ρ ↦ by
    have hc := planarEnergyE_eq_const_of_isSpikePlanarODE (by linarith) hode ρ ρStar
    rwa [ODE.planarEnergyE_apply, ODE.planarEnergyE_apply, huPeak, hvPeak,
      show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add] at hc
  have hUtend : Tendsto (fun ρ ↦ ODE.planarPotentialU (-1) (-1) p (u ρ)) atTop (𝓝 0) := by
    have hc :=
      (ODE.continuous_planarPotentialU_of_neg_one_lt (-1) (-1) (by linarith : -1 < p)).tendsto 0
    rw [ODE.planarPotentialU_zero (by linarith)] at hc; exact hc.comp htend
  have hU0 : ODE.planarPotentialU (-1) (-1) p a = 0 := by
    rcases lt_trichotomy (ODE.planarPotentialU (-1) (-1) p a) 0 with hneg | heq | hpos
    · obtain ⟨R, hR⟩ := eventually_atTop.mp (hUtend.eventually (Ioi_mem_nhds hneg))
      exact absurd (sq_nonneg (v R)) (not_le.mpr (by linarith [hE R, mem_Ioi.mp (hR R le_rfl)]))
    · exact heq
    · obtain ⟨R, hR⟩ := eventually_atTop.mp (hUtend.eventually (Iio_mem_nhds (half_pos hpos)))
      set c : ℝ := Real.sqrt (ODE.planarPotentialU (-1) (-1) p a / 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (half_pos hpos)
      have hv_ge : ∀ ρ ≥ R, c ≤ |v ρ| := fun ρ hρ ↦ by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [hE ρ, mem_Iio.mp (hR ρ hρ)])
      have hv_ne : ∀ ρ ≥ R, v ρ ≠ 0 := fun ρ hρ hv0 ↦ by
        have := hv_ge ρ hρ; rw [hv0, abs_zero] at this; linarith
      have hv_cont : Continuous v :=
        ((isSpikePlanarODE_iff_isPlanarSystemSol p u v).mp hode).1.continuous_right
      have hu_cont : Continuous u :=
        ((isSpikePlanarODE_iff_isPlanarSystemSol p u v).mp hode).1.continuous_left
      rcases lt_or_gt_of_ne (hv_ne R le_rfl) with hvR_neg | hvR_pos
      · have hv_le : ∀ ρ ≥ R, v ρ ≤ -c := fun ρ hρ ↦ by
          have hv_neg : v ρ < 0 := by_contra fun hge ↦ by
            obtain ⟨ρ₀, hmem, heq0⟩ := intermediate_value_Icc hρ hv_cont.continuousOn
              ⟨hvR_neg.le, not_lt.mp hge⟩
            exact hv_ne ρ₀ hmem.1 heq0
          linarith [abs_of_neg hv_neg ▸ hv_ge ρ hρ]
        have hanti : AntitoneOn (fun ρ ↦ u ρ + c * ρ) (Ici R) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici R)
            (hu_cont.add (continuous_const.mul continuous_id)).continuousOn
            (fun ρ _ ↦ ((hode.1 ρ).1.fun_add
              ((hasDerivAt_id' ρ).const_mul c)).differentiableAt.differentiableWithinAt)
            fun ρ hρ ↦ ?_
          rw [interior_Ici] at hρ
          have hderiv : deriv (fun r ↦ u r + c * r) ρ = v ρ + c := by
            simpa using ((hode.1 ρ).1.fun_add ((hasDerivAt_id' ρ).const_mul c)).deriv
          rw [hderiv]; linarith [hv_le ρ hρ.le]
        set ρ₁ : ℝ := max R (R + u R / c + 1)
        have hle : u ρ₁ + c * ρ₁ ≤ u R + c * R :=
          hanti self_mem_Ici (le_max_left _ _) (le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left (le_max_right R (R + u R / c + 1)) hc_pos.le
        have hdiv : c * (u R / c) = u R := mul_div_cancel₀ _ hc_pos.ne'
        exact absurd (hode.2 ρ₁) (not_lt.mpr (by nlinarith))
      · have hv_ge' : ∀ ρ ≥ R, c ≤ v ρ := fun ρ hρ ↦ by
          have hv_pos : 0 < v ρ := by_contra fun hle ↦ by
            obtain ⟨ρ₀, hmem, heq0⟩ := intermediate_value_Icc' hρ hv_cont.continuousOn
              ⟨not_lt.mp hle, hvR_pos.le⟩
            exact hv_ne ρ₀ hmem.1 heq0
          linarith [abs_of_pos hv_pos ▸ hv_ge ρ hρ]
        have hmono : MonotoneOn (fun ρ ↦ u ρ - c * ρ) (Ici R) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici R)
            (hu_cont.sub (continuous_const.mul continuous_id)).continuousOn
            (fun ρ _ ↦ ((hode.1 ρ).1.fun_sub
              ((hasDerivAt_id' ρ).const_mul c)).differentiableAt.differentiableWithinAt)
            fun ρ hρ ↦ ?_
          rw [interior_Ici] at hρ
          have hderiv : deriv (fun r ↦ u r - c * r) ρ = v ρ - c := by
            simpa using ((hode.1 ρ).1.fun_sub ((hasDerivAt_id' ρ).const_mul c)).deriv
          rw [hderiv]; linarith [hv_ge' ρ hρ.le]
        obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
        set ρ₁ : ℝ := max R (max R₁ (R + (1 - u R) / c))
        have hle : u R - c * R ≤ u ρ₁ - c * ρ₁ :=
          hmono self_mem_Ici (le_max_left _ _) (le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left
          (le_trans (le_max_right R₁ (R + (1 - u R) / c))
            (le_max_right R (max R₁ (R + (1 - u R) / c)))) hc_pos.le
        have hdiv : c * ((1 - u R) / c) = 1 - u R := mul_div_cancel₀ _ hc_pos.ne'
        have hsmall : u ρ₁ < 1 :=
          mem_Iio.mp (hR₁ ρ₁ (le_trans (le_max_left _ _) (le_max_right _ _)))
        nlinarith
  have ha_eq : a = spikeSol p ρStar ρStar :=
    eq_spikePeak_of_energy_zero hp (huPeak ▸ hode.2 ρStar) hU0
  have hsol' : IsSpikeShootingSol p ρStar (spikeSol p ρStar ρStar) u v :=
    ha_eq ▸ ⟨hode, huPeak, hvPeak⟩
  have heq := fun ρ ↦ hsol'.eq_of_eq_at hp (isSpikeShootingSol_spikeSol hp ρStar) ρ
  exact ⟨ha_eq, funext fun ρ ↦ (heq ρ).1, funext fun ρ ↦ (heq ρ).2⟩

/-- Direct uniqueness for the Section 2 rescaled inner-spike BVP `\eqref{eq:inspN1}`: every
positive solution of `IsRescaledInnerSpikeSol p ρStar` coincides identically with
`spikeSol p ρStar` (and is therefore radially symmetric and strictly unimodal). -/
theorem eq_spikeSol_of_isRescaledInnerSpikeSol {p ρStar : ℝ} {u : ℝ → ℝ} (hp : 1 < p)
    (hu : IsRescaledInnerSpikeSol p ρStar u) : u = spikeSol p ρStar := by
  rw [isRescaledInnerSpikeSol_iff] at hu
  have hshoot : IsSpikeShootingSol p ρStar (u ρStar) u (deriv u) :=
    ⟨(isSpikePlanarODE_iff_isRescaledSpikeODE p u (deriv u)).mpr ⟨hu.1, rfl⟩, rfl, hu.2.1⟩
  exact (eq_spikeSol_of_tendsto_zero hp hshoot hu.2.2).2.1

private lemma tendsto_const_sub_atTop_atBot (c : ℝ) : Tendsto (fun ρ : ℝ ↦ c - ρ) atTop atBot := by
  simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot

/-- Repaired uniqueness under far-field decay as `ρ → -∞`, obtained by reflecting across `ρ*`
via `ODE.IsPlanarSystemSol.reflectYAt`. -/
theorem eq_spikeSol_of_tendsto_zero_atBot {p ρStar a : ℝ} {u v : ℝ → ℝ} (hp : 1 < p)
    (hsol : IsSpikeShootingSol p ρStar a u v) (htend : Tendsto u atBot (𝓝 0)) :
    a = spikeSol p ρStar ρStar ∧ u = spikeSol p ρStar ∧ v = deriv (spikeSol p ρStar) := by
  set uRefl : ℝ → ℝ := fun ρ ↦ u (2 * ρStar - ρ)
  set vRefl : ℝ → ℝ := fun ρ ↦ -v (2 * ρStar - ρ)
  have hPS := ((isSpikePlanarODE_iff_isPlanarSystemSol p u v).mp hsol.1).1.reflectYAt ρStar
  have hodeRefl : IsSpikePlanarODE p uRefl vRefl :=
    (isSpikePlanarODE_iff_isPlanarSystemSol p uRefl vRefl).mpr ⟨hPS, fun ρ ↦ hsol.1.2 _⟩
  have hsolRefl : IsSpikeShootingSol p ρStar a uRefl vRefl :=
    ⟨hodeRefl, by simp [uRefl, two_mul, hsol.2.1], by simp [vRefl, two_mul, hsol.2.2]⟩
  have ha_eq :=
    (eq_spikeSol_of_tendsto_zero hp hsolRefl (htend.comp (tendsto_const_sub_atTop_atBot _))).1
  have hsol' : IsSpikeShootingSol p ρStar (spikeSol p ρStar ρStar) u v := ha_eq ▸ hsol
  have heq := fun ρ ↦ hsol'.eq_of_eq_at hp (isSpikeShootingSol_spikeSol hp ρStar) ρ
  exact ⟨ha_eq, funext fun ρ ↦ (heq ρ).1, funext fun ρ ↦ (heq ρ).2⟩

/-- Repaired uniqueness under the Robin asymptotic condition `u(ρ) + v(ρ) → 0` as `ρ → +∞`:
using the integrating factor `e^ρ (u(ρ) - ε / 2)`, `u(ρ) + v(ρ) → 0` forces `u(ρ) → 0`. -/
theorem eq_spikeSol_of_tendsto_add_zero {p ρStar a : ℝ} {u v : ℝ → ℝ} (hp : 1 < p)
    (hsol : IsSpikeShootingSol p ρStar a u v)
    (htend : Tendsto (fun ρ ↦ u ρ + v ρ) atTop (𝓝 0)) :
    a = spikeSol p ρStar ρStar ∧ u = spikeSol p ρStar ∧ v = deriv (spikeSol p ρStar) := by
  have hu_cont : Continuous u :=
    ((isSpikePlanarODE_iff_isPlanarSystemSol p u v).mp hsol.1).1.continuous_left
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hε)))
    set f : ℝ → ℝ := fun ρ ↦ Real.exp ρ * (u ρ - ε / 2)
    have hf_deriv : ∀ ρ : ℝ, HasDerivAt f (Real.exp ρ * (u ρ + v ρ - ε / 2)) ρ := fun ρ ↦
      ((Real.hasDerivAt_exp ρ).fun_mul ((hsol.1.1 ρ).1.sub_const (ε / 2))).congr_deriv (by ring)
    have hf_anti : AntitoneOn f (Ici R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici R)
        (Real.continuous_exp.mul (hu_cont.sub continuous_const)).continuousOn
        (fun ρ _ ↦ (hf_deriv ρ).differentiableAt.differentiableWithinAt) fun ρ hρ ↦ ?_
      rw [interior_Ici] at hρ; rw [(hf_deriv ρ).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ρ).le
        (sub_nonpos.mpr (mem_Iio.mp (hR ρ hρ.le)).le)
    have hexp_tend : Tendsto (fun ρ ↦ Real.exp (R - ρ) * |u R - ε / 2|) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_const_sub_atTop_atBot R)).mul_const
        |u R - ε / 2|
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hexp_tend.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨max R R₁, fun ρ hρ ↦ ?_⟩
    have hle : f ρ ≤ f R :=
      hf_anti self_mem_Ici (le_trans (le_max_left _ _) hρ) (le_trans (le_max_left _ _) hρ)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-ρ)).le
    dsimp only [f] at hmul
    have hL : Real.exp ρ * (u ρ - ε / 2) * Real.exp (-ρ) = u ρ - ε / 2 := by
      rw [mul_comm (Real.exp ρ), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hR' : Real.exp R * (u R - ε / 2) * Real.exp (-ρ) = Real.exp (R - ρ) * (u R - ε / 2) := by
      rw [mul_right_comm, ← Real.exp_add, ← sub_eq_add_neg]
    have hbound := mul_le_mul_of_nonneg_left (le_abs_self (u R - ε / 2)) (Real.exp_pos (R - ρ)).le
    have hsmall : Real.exp (R - ρ) * |u R - ε / 2| < ε / 2 :=
      mem_Iio.mp (hR₁ ρ (le_trans (le_max_right _ _) hρ))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hsol.1.2 ρ)]; linarith
  exact eq_spikeSol_of_tendsto_zero hp hsol hu_tend

/-! ### 4. Artificial BC `\eqref{eq:artBC}` and Figure 1 (`lines 193–221`) -/

/-- Non-uniqueness theorem under the artificial boundary inequality `\eqref{eq:artBC}`: whenever
`u_s(ρ_l) + u_s'(ρ_l) < η` and `δ > 0`, an entire open interval `(u_s(ρ*) - δ', u_s(ρ*))`
yields distinct global positive shooting solutions satisfying `a ∈ [u_s(ρ*) - δ, u_s(ρ*) + δ]`
and `u(ρ_l) + v(ρ_l) ≤ η`. -/
theorem exists_interval_shooting_satisfies_artBC {p : ℝ} (hp : 1 < p) (ρStar ρ_l δ η : ℝ)
    (hδ : 0 < δ) (hη : spikeSol p ρStar ρ_l + deriv (spikeSol p ρStar) ρ_l < η) :
    ∃ δ' > 0, δ' ≤ δ ∧ δ' < spikeSol p ρStar ρStar ∧
      (∀ a ∈ Set.Ioo (spikeSol p ρStar ρStar - δ') (spikeSol p ρStar ρStar),
        a ∈ Set.Icc (spikeSol p ρStar ρStar - δ) (spikeSol p ρStar ρStar + δ) ∧
        IsSpikeShootingSol p ρStar a (shootU p ρStar a) (shootV p ρStar a) ∧
        shootU p ρStar a ρ_l + shootV p ρStar a ρ_l ≤ η ∧
        shootU p ρStar a ≠ spikeSol p ρStar) ∧
      (∀ a₁ a₂ : ℝ, a₁ ≠ a₂ → shootU p ρStar a₁ ≠ shootU p ρStar a₂) := by
  set aStar : ℝ := spikeSol p ρStar ρStar
  have haStar_pos : 0 < aStar := spikeSol_pos (by linarith) ρStar ρStar
  set gap : ℝ := η - (spikeSol p ρStar ρ_l + deriv (spikeSol p ρStar) ρ_l)
  have hgap : 0 < gap := sub_pos.mpr hη
  set C : ℝ := Real.exp ((1 + p * aStar ^ (p - 1)) * |ρ_l - ρStar|)
  have hC : 0 < C := Real.exp_pos _
  set δ' : ℝ := min (δ / 2) (min (aStar / 2) (gap / (2 * C)))
  have hδ' : 0 < δ' :=
    lt_min (half_pos hδ) (lt_min (half_pos haStar_pos) (div_pos hgap (mul_pos two_pos hC)))
  refine ⟨δ', hδ', (min_le_left _ _).trans (half_le_self hδ.le),
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self haStar_pos)), ?_, ?_⟩
  · intro a ha
    have ha_pos : 0 < a := by
      have h1 : δ' ≤ aStar / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [ha.1]
    have hIcc : a ∈ Set.Icc (aStar - δ) (aStar + δ) :=
      ⟨by linarith [ha.1, (min_le_left (δ / 2) _ : δ' ≤ δ / 2)], by linarith [ha.2, hδ]⟩
    have hsol := (isSpikeShootingSol_shoot hp ρStar ⟨ha_pos, ha.2⟩).2
    have hdist := dist_shoot_le hp ρStar a aStar ρ_l
    have hpeak_eq := shoot_at_peak_eq_spikeSol hp ρStar
    have hu_diff : |shootU p ρStar a ρ_l - spikeSol p ρStar ρ_l| ≤ |a - aStar| * C := by
      rw [← hpeak_eq.1, shootU_apply, shootU_apply]
      exact (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _ :
        _ ≤ dist (shootCurve p ρStar a ρ_l) (shootCurve p ρStar aStar ρ_l)).trans hdist
    have hv_diff : |shootV p ρStar a ρ_l - deriv (spikeSol p ρStar) ρ_l| ≤ |a - aStar| * C := by
      rw [← hpeak_eq.2, shootV_apply, shootV_apply]
      exact (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _ :
        _ ≤ dist (shootCurve p ρStar a ρ_l) (shootCurve p ρStar aStar ρ_l)).trans hdist
    have habs_a : |a - aStar| ≤ gap / (2 * C) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ha.2)]
      exact (by linarith [ha.1] : aStar - a ≤ δ').trans
        ((min_le_right _ _).trans (min_le_right _ _))
    have h2C : 2 * (|a - aStar| * C) ≤ gap := by
      calc 2 * (|a - aStar| * C) = |a - aStar| * (2 * C) := by ring
        _ ≤ (gap / (2 * C)) * (2 * C) := mul_le_mul_of_nonneg_right habs_a (by positivity)
        _ = gap := div_mul_cancel₀ _ (mul_pos two_pos hC).ne'
    have hne : shootU p ρStar a ≠ spikeSol p ρStar := fun heq ↦ by
      have h0 := congrFun heq ρStar; rw [shootU_at_peak] at h0; exact ha.2.ne h0
    exact ⟨hIcc, hsol, by linarith [(abs_le.mp hu_diff).2, (abs_le.mp hv_diff).2], hne⟩
  · intro a₁ a₂ hne heq
    have h0 := congrFun heq ρStar; rw [shootU_at_peak, shootU_at_peak] at h0; exact hne h0

private lemma spikeSol_two_zero_ten_add_deriv_lt :
    spikeSol 2 0 10 + deriv (spikeSol 2 0) 10 < 1 / 100 := by
  have hexp5 : (32 : ℝ) < Real.exp 5 := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    rw [show Real.exp 5 = Real.exp 1 ^ 5 by simp [← Real.exp_nat_mul]]
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < Real.exp 1),
      pow_pos (by linarith : (0 : ℝ) < Real.exp 1) 3,
      pow_pos (by linarith : (0 : ℝ) < Real.exp 1) 4]
  have hcosh5 : (16 : ℝ) < Real.cosh 5 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-5 : ℝ)]
  have hu10 : spikeSol 2 0 10 < 1 / 100 := by
    rw [spikeSol_two_eq, show (10 - 0 : ℝ) / 2 = 5 by norm_num]
    have hsq : (256 : ℝ) < Real.cosh 5 ^ 2 := by nlinarith
    rw [div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos 5))]; linarith
  have hd10 : deriv (spikeSol 2 0) 10 < 0 := by
    rw [deriv_spikeSol (by norm_num) 0 10, show (2 - 1 : ℝ) / 2 * (10 - 0) = 5 by norm_num]
    have htanh5 : 0 < Real.tanh 5 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 5)
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr htanh5) (spikeSol_pos (by norm_num) 0 10)
  linarith

/-- Concrete refutation of shooting uniqueness under `\eqref{eq:artBC}` at the paper's exact
parameters `p = 2, ρ* = 0, ρ_l = 10, δ = 1/10, η = 1/100`. -/
theorem not_unique_artBC_at_p2_rho10 :
    ∃ a₁ a₂ : ℝ, ∃ u₁ v₁ u₂ v₂ : ℝ → ℝ,
      a₁ ≠ a₂ ∧ u₁ ≠ u₂ ∧
      a₁ ∈ Set.Icc (spikeSol 2 0 0 - 1 / 10) (spikeSol 2 0 0 + 1 / 10) ∧
      a₂ ∈ Set.Icc (spikeSol 2 0 0 - 1 / 10) (spikeSol 2 0 0 + 1 / 10) ∧
      IsSpikeShootingSol 2 0 a₁ u₁ v₁ ∧ u₁ 10 + v₁ 10 ≤ 1 / 100 ∧
      IsSpikeShootingSol 2 0 a₂ u₂ v₂ ∧ u₂ 10 + v₂ 10 ≤ 1 / 100 := by
  obtain ⟨δ', hδ', _, _, hball, hinj⟩ := exists_interval_shooting_satisfies_artBC
    (by norm_num : (1 : ℝ) < 2) 0 10 (1 / 10) (1 / 100) (by norm_num)
    spikeSol_two_zero_ten_add_deriv_lt
  have h1 := hball (spikeSol 2 0 0 - δ' / 2) ⟨by linarith, by linarith⟩
  have h2 := hball (spikeSol 2 0 0 - δ' / 3) ⟨by linarith, by linarith⟩
  have hne : spikeSol 2 0 0 - δ' / 2 ≠ spikeSol 2 0 0 - δ' / 3 := by linarith
  exact ⟨_, _, shootU 2 0 _, shootV 2 0 _, shootU 2 0 _, shootV 2 0 _,
    hne, hinj _ _ hne, h1.1, h2.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1⟩

/-- Figure 1 peak height ordering (`lines 202–221`): `u_s(ρ*; p = 4) < u_s(ρ*; p = 3) < u_s(ρ*;
p = 2)`. -/
theorem spikeSol_peak_ordered_fig1 (ρStar : ℝ) :
    spikeSol 4 ρStar ρStar < spikeSol 3 ρStar ρStar ∧
      spikeSol 3 ρStar ρStar < spikeSol 2 ρStar ρStar := by
  obtain ⟨h2, h3, h4⟩ := spikeSol_peak_values ρStar
  rw [h2, h3, h4]
  refine ⟨?_, (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have hpow : ((5 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 < Real.sqrt 2 ^ 6 := by
    have hleft : ((5 / 2 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = 25 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hright : Real.sqrt 2 ^ 6 = 8 := by
      calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
        _ = 2 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 8 := by norm_num
    linarith
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp hpow

/-- Figure 1 exact shooting witnesses for `p ∈ {2, 3, 4}` at both inner (`ρ* = 0`) and boundary
(`ρ* = L / ε`, `0 < ε`) peaks (`lines 202–221`). -/
theorem fig1_shooting_witnesses (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ p ∈ ({2, 3, 4} : Set ℝ),
      (IsSpikeShootingSol p 0 (spikeSol p 0 0) (shootU p 0 (spikeSol p 0 0))
          (shootV p 0 (spikeSol p 0 0)) ∧
        shootU p 0 (spikeSol p 0 0) = spikeSol p 0 ∧
        shootV p 0 (spikeSol p 0 0) = deriv (spikeSol p 0)) ∧
      (IsSpikeShootingSol p (L / ε) (spikeSol p (L / ε) (L / ε))
          (shootU p (L / ε) (spikeSol p (L / ε) (L / ε)))
          (shootV p (L / ε) (spikeSol p (L / ε) (L / ε))) ∧
        shootU p (L / ε) (spikeSol p (L / ε) (L / ε)) = spikeSol p (L / ε) ∧
        shootV p (L / ε) (spikeSol p (L / ε) (L / ε)) = deriv (spikeSol p (L / ε)) ∧
        spikeSol p (L / ε) (L / ε) = spikeSolX p ε L L ∧
        deriv (spikeSolX p ε L) L = 0) := by
  intro p hp
  have hp1 : 1 < p := by rcases hp with rfl | rfl | rfl <;> norm_num
  obtain ⟨hu0, hv0⟩ := shoot_at_peak_eq_spikeSol hp1 0
  obtain ⟨huB, hvB⟩ := shoot_at_peak_eq_spikeSol hp1 (L / ε)
  refine ⟨⟨?_, hu0, hv0⟩, ⟨?_, huB, hvB, (spikeSolX_eq_spikeSol hε L L).symm,
    (deriv_spikeSolX_eq_zero_iff hp1 hε L L).mpr rfl⟩⟩
  · rw [hu0, hv0]; exact isSpikeShootingSol_spikeSol hp1 0
  · rw [huB, hvB]; exact isSpikeShootingSol_spikeSol hp1 (L / ε)

end Papers.arxiv_2205_04832
