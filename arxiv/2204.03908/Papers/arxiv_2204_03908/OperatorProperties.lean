module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxiao Cui, Yonghui Xia, "Second-order
   differential equation with indefinite and repulsive singularities", arXiv:2204.03908 (v3),
   https://arxiv.org/abs/2204.03908, DOI: https://doi.org/10.1007/s40840-023-01497-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.FixedPoint.ConeDegree
public import PaperLib.Analysis.ODE.PeriodicGreen.Basic
public import Papers.arxiv_2204_03908.Equations

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nonlinear Green Integral Operator and Cone-Annulus Estimates

This module constructs the nonlinear Green integral operator `integralOp` on
`FunctionalSpaces.PeriodicC1`
associated to the transformed second-order singular periodic ODE, establishes fixed-point
soundness for `IsTransformedSol` and `IsSol`, and proves the four shared cone-annulus operator steps
(cone invariance, complete continuity via Arzelà–Ascoli, outer norm contraction with
`H2Condition` asymptotic radius lemma, and inner ray avoidance) together with the combined
cone-annulus existence theorem.

## Main declarations

- `Papers.arxiv_2204_03908.integralOp`, `Papers.arxiv_2204_03908.integralOp_def`,
  `Papers.arxiv_2204_03908.integralOp_apply`,
  `Papers.arxiv_2204_03908.integralOp_derivFun_apply`,
  `Papers.arxiv_2204_03908.integralOp_apply_eq_integral`,
  `Papers.arxiv_2204_03908.integralOp_derivFun_eq_integral`: nonlinear Green integral operator
  and its kernel integral formulas.
- `Papers.arxiv_2204_03908.isTransformedSol_of_fixedPoint`,
  `Papers.arxiv_2204_03908.isSol_of_fixedPoint`: fixed-point soundness for transformed and
  original
  singular solutions.
- `Papers.arxiv_2204_03908.integralOp_mapsTo_posPeriodicCone`: Step 1 (positive periodic cone
  invariance under nonnegative forcing).
- `Papers.arxiv_2204_03908.isCompletelyContinuousOn_integralOp`: Step 2 (complete continuity on
  cone annuli).
- `Papers.arxiv_2204_03908.H2Condition`, `Papers.arxiv_2204_03908.h2Condition_def`,
  `Papers.arxiv_2204_03908.h2Condition_iff`,
  `Papers.arxiv_2204_03908.norm_integralOp_le_of_bound`,
  `Papers.arxiv_2204_03908.exists_outerRadius_of_sublinear`: Step 3 (outer sphere norm bound and
  sublinear asymptotic radius selection).
- `Papers.arxiv_2204_03908.rayAvoidance_integralOp_of_integral_ge`,
  `Papers.arxiv_2204_03908.exists_transformedSol_of_coneAnnulus_bounds`,
  `Papers.arxiv_2204_03908.exists_sol_of_coneAnnulus_bounds`: Step 4 (inner sphere ray avoidance
  and combined cone-annulus existence).

## Source correspondence

- `indefinite-repulsive-2022-4-27.tex`:
  - Section 3, Definition of $\mathcal{T}$ and Steps 1–4 of Theorems 3.1–3.3, lines 247–364:
    `Papers.arxiv_2204_03908.integralOp`,
    `Papers.arxiv_2204_03908.isTransformedSol_of_fixedPoint`,
    `Papers.arxiv_2204_03908.integralOp_mapsTo_posPeriodicCone`,
    `Papers.arxiv_2204_03908.isCompletelyContinuousOn_integralOp`,
    `Papers.arxiv_2204_03908.H2Condition`,
    `Papers.arxiv_2204_03908.norm_integralOp_le_of_bound`,
    `Papers.arxiv_2204_03908.exists_outerRadius_of_sublinear`,
    `Papers.arxiv_2204_03908.rayAvoidance_integralOp_of_integral_ge`, and
    `Papers.arxiv_2204_03908.exists_transformedSol_of_coneAnnulus_bounds`.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped Interval NNReal

namespace Papers.arxiv_2204_03908

open FunctionalSpaces FixedPoint

/-! ### 1. Nonlinear Green Integral Operator and Fixed-Point Soundness -/

private lemma continuous_div_transformExp {q : ℝ → ℝ} (hq : Continuous q) (ρ₁ : ℝ) :
    Continuous (fun t ↦ q t / transformExp ρ₁) :=
  hq.div_const (transformExp ρ₁)

private lemma periodic_div_transformExp {ω : ℝ} {q : ℝ → ℝ} (hq : Function.Periodic q ω)
    (ρ₁ : ℝ) : Function.Periodic (fun t ↦ q t / transformExp ρ₁) ω := fun t ↦ by
  dsimp only
  rw [hq t]

private lemma continuous_rhsFun_of_mem_posPeriodicCone {ω σ δ ρ₁ ρ₂ : ℝ} {b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hb : Continuous b) (hc : Continuous c) (he : Continuous e)
    (hyK : y ∈ posPeriodicCone ω σ δ) :
    Continuous (rhsFun b c e ρ₁ ρ₂ y) := by
  by_cases hy0 : y = 0
  · subst hy0
    have hfun : rhsFun b c e ρ₁ ρ₂ (0 : PeriodicC1 ω ℝ) = fun t ↦
        (c t / transformExp ρ₁) * (0 : ℝ) ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) +
          (e t / transformExp ρ₁) * (0 : ℝ) ^ (1 - transformExp ρ₁) +
          b t / transformExp ρ₁ := by
      ext t
      simp [rhsFun_apply]
    rw [hfun]
    exact (((hc.div_const _).mul continuous_const).add
      ((he.div_const _).mul continuous_const)).add (hb.div_const _)
  · exact continuous_rhsFun hb hc he
      (pos_of_mem_posPeriodicCone_of_ne_zero hω hσ hyK hy0)

/-- Nonlinear Green integral operator `y ↦ ODE.periodicSol ω p (q / α) (rhsFun b c e ρ₁ ρ₂ y)`
acting on `FunctionalSpaces.PeriodicC1 ω ℝ`. -/
def integralOp (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : PeriodicC1 ω ℝ) :
    PeriodicC1 ω ℝ :=
  ODE.periodicSol ω p (fun t ↦ q t / transformExp ρ₁) (rhsFun b c e ρ₁ ρ₂ y)

/-- Definitional equality expanding `Papers.arxiv_2204_03908.integralOp`. -/
theorem integralOp_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : PeriodicC1 ω ℝ) :
    integralOp ω p q b c e ρ₁ ρ₂ y =
      ODE.periodicSol ω p (fun t ↦ q t / transformExp ρ₁) (rhsFun b c e ρ₁ ρ₂ y) := rfl

@[simp, grind =]
theorem integralOp_apply (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ)
    (y : PeriodicC1 ω ℝ) (t : ℝ) :
    integralOp ω p q b c e ρ₁ ρ₂ y t =
      ODE.periodicSol ω p (fun s ↦ q s / transformExp ρ₁) (rhsFun b c e ρ₁ ρ₂ y) t := rfl

@[simp, grind =]
theorem integralOp_derivFun_apply (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ)
    (y : PeriodicC1 ω ℝ) (t : ℝ) :
    (integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t =
      (ODE.periodicSol ω p (fun s ↦ q s / transformExp ρ₁) (rhsFun b c e ρ₁ ρ₂ y)).derivFun t :=
  rfl

/-- Green integral representation of `integralOp ω p q b c e ρ₁ ρ₂ y` on `[0, ω]` for an
everywhere positive `FunctionalSpaces.PeriodicC1 ω ℝ` function under periodic nonresonance. -/
theorem integralOp_apply_eq_integral {ω ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hres : ODE.IsPeriodicNonresonant ω p (fun t ↦ q t / transformExp ρ₁))
    (hy_pos : ∀ t, 0 < y t) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    integralOp ω p q b c e ρ₁ ρ₂ y t =
      ∫ s in (0 : ℝ)..ω,
        ODE.periodicGreen ω p (fun r ↦ q r / transformExp ρ₁) t s * rhsFun b c e ρ₁ ρ₂ y s :=
  ODE.periodicSol_apply_eq_integral hω hp_cont hp_per (continuous_div_transformExp hq_cont ρ₁)
    (periodic_div_transformExp hq_per ρ₁) (continuous_rhsFun hb_cont hc_cont he_cont hy_pos)
    (periodic_rhsFun hb_per hc_per he_per) hres ht

/-- Green derivative integral representation of `(integralOp ω p q b c e ρ₁ ρ₂ y).derivFun` on
`[0, ω]` for an everywhere positive `FunctionalSpaces.PeriodicC1 ω ℝ` function under periodic
nonresonance. -/
theorem integralOp_derivFun_eq_integral {ω ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hres : ODE.IsPeriodicNonresonant ω p (fun t ↦ q t / transformExp ρ₁))
    (hy_pos : ∀ t, 0 < y t) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    (integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t =
      ∫ s in (0 : ℝ)..ω,
        ODE.periodicGreenDt ω p (fun r ↦ q r / transformExp ρ₁) t s * rhsFun b c e ρ₁ ρ₂ y s :=
  ODE.periodicSol_derivFun_eq_integral hω hp_cont hp_per (continuous_div_transformExp hq_cont ρ₁)
    (periodic_div_transformExp hq_per ρ₁) (continuous_rhsFun hb_cont hc_cont he_cont hy_pos)
    (periodic_rhsFun hb_per hc_per he_per) hres ht

/-- Fixed-point soundness: every nonzero element `y` in the positive periodic cone fixing
`integralOp ω p q b c e ρ₁ ρ₂` solves the transformed equation `IsTransformedSol`. -/
theorem isTransformedSol_of_fixedPoint {ω ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hy_ne : y ≠ 0) (hfix : integralOp ω p q b c e ρ₁ ρ₂ y = y) :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ y := by
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hl_per := periodic_div_transformExp hq_per ρ₁
  have hσ_pos := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hy_pos : ∀ t, 0 < y t :=
    pos_of_mem_posPeriodicCone_of_ne_zero hω hσ_pos hyK hy_ne
  refine (isTransformedSol_iff_periodicC1_ode hp_cont hq_cont hb_cont hc_cont he_cont y).mpr
    ⟨hy_pos, fun t ↦ ?_⟩
  have hderiv := ODE.periodicSol_hasDerivAt_derivFun hω hp_cont hp_per hl_cont hl_per
    (h := rhsFun b c e ρ₁ ρ₂ y) (continuous_rhsFun hb_cont hc_cont he_cont hy_pos)
    (periodic_rhsFun hb_per hc_per he_per) hpos.1 t
  rw [integralOp_def] at hfix
  simpa only [hfix] using hderiv

/-- Under `0 < ρ₁`, every nonzero fixed point `y` of `integralOp ω p q b c e ρ₁ ρ₂` in the
positive periodic cone produces a positive `ω`-periodic `C²` solution `t ↦ (y t) ^ transformExp ρ₁`
of the original singular equation `IsSol`. -/
theorem isSol_of_fixedPoint {ω ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω) (hρ₁ : 0 < ρ₁)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hy_ne : y ≠ 0) (hfix : integralOp ω p q b c e ρ₁ ρ₂ y = y) :
    IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) :=
  isSol_rpow_of_isTransformedSol hρ₁
    (isTransformedSol_of_fixedPoint hω hp_cont hp_per hq_cont hq_per hb_cont hb_per hc_cont hc_per
      he_cont he_per hpos hyK hy_ne hfix)

/-! ### 2. Step 1: Positive Periodic Cone Invariance -/

/-- Step 1: Under `ODE.IsPositivePeriodicGreen` and nonnegativity of `rhsFun` on `[0, ω]` across
the cone annulus `coneAnnulus K r R` (`0 < r`), `integralOp` maps `coneAnnulus K r R` into `K`. -/
theorem integralOp_mapsTo_posPeriodicCone {ω r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    (hω : 0 < ω) (hr : 0 < r)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hrhs_nn : ∀ y ∈ coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t) :
    MapsTo (integralOp ω p q b c e ρ₁ ρ₂)
      (coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R)
      (posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) := by
  intro y hy
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hl_per := periodic_div_transformExp hq_per ρ₁
  have hσ_pos := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hy_pos : ∀ t, 0 < y t :=
    pos_of_mem_posPeriodicCone_of_ne_zero hω hσ_pos hy.1 (ne_zero_of_mem_coneAnnulus hr hy)
  exact ODE.periodicSol_mem_posPeriodicCone hω hp_cont hp_per hl_cont hl_per
    (continuous_rhsFun hb_cont hc_cont he_cont hy_pos) (periodic_rhsFun hb_per hc_per he_per)
    hpos (hrhs_nn y hy)

/-! ### 3. Step 2: Complete Continuity on Cone Annuli -/

private lemma exists_rhsFun_bound_coneAnnulus {ω σ δ r R ρ₁ ρ₂ : ℝ} {b c e : ℝ → ℝ}
    {y₀ : PeriodicC1 ω ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hr : 0 < r)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hy₀ : y₀ ∈ coneAnnulus (posPeriodicCone ω σ δ) r R) :
    ∃ M ≥ 0, ∀ y ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
      ∀ t : ℝ, |rhsFun b c e ρ₁ ρ₂ y t| ≤ M := by
  let α := transformExp ρ₁
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦
    (c q.1 / α) * q.2.1 ^ (1 - α - α * ρ₂) + (e q.1 / α) * q.2.1 ^ (1 - α) +
      (1 - α) * (q.2.2 ^ 2 / q.2.1) + b q.1 / α
  let K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 ω ×ˢ (Icc (σ * r) R ×ˢ Icc (-R) R)
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmemK₀ : ∀ y ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
      ∀ t ∈ Icc 0 ω, (t, y t, y.derivFun t) ∈ K₀ := by
    intro y hy t ht
    refine ⟨ht, ⟨?_, ?_⟩, ?_⟩
    · calc σ * r ≤ σ * ‖y‖ := mul_le_mul_of_nonneg_left hy.2.1 hσ.le
        _ ≤ y t := sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hy.1 t
    · exact ((le_abs_self (y t)).trans (Real.norm_eq_abs _ ▸ y.norm_apply_le t)).trans hy.2.2
    · exact abs_le.mp ((Real.norm_eq_abs _ ▸ y.norm_derivFun_apply_le t).trans hy.2.2)
  have hK₀_ne : K₀.Nonempty := ⟨(0, y₀ 0, y₀.derivFun 0), hmemK₀ y₀ hy₀ 0 ⟨le_rfl, hω.le⟩⟩
  have hF_cont : ContinuousOn (fun q ↦ |F q|) K₀ := by
    refine ContinuousOn.abs fun q hq ↦ ?_
    have hq_pos : 0 < q.2.1 := lt_of_lt_of_le (mul_pos hσ hr) hq.2.1.1
    have hq_ne : q.2.1 ≠ 0 := hq_pos.ne'
    have h_t : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1) q := continuousAt_fst
    have h_x : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q :=
      continuousAt_fst.comp continuousAt_snd
    have h_v : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q :=
      continuousAt_snd.comp continuousAt_snd
    have h_c : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ c p.1 / α) q :=
      (hc_cont.continuousAt.comp h_t).div_const α
    have h_e : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ e p.1 / α) q :=
      (he_cont.continuousAt.comp h_t).div_const α
    have h_b : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ b p.1 / α) q :=
      (hb_cont.continuousAt.comp h_t).div_const α
    have h_p1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ (1 - α - α * ρ₂)) q :=
      h_x.rpow_const (Or.inl hq_ne)
    have h_p2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ (1 - α)) q :=
      h_x.rpow_const (Or.inl hq_ne)
    have h_q : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 / p.2.1) q :=
      (h_v.pow 2).div h_x hq_ne
    exact ((((h_c.mul h_p1).add (h_e.mul h_p2)).add
      (continuousAt_const.mul h_q)).add h_b).continuousWithinAt
  obtain ⟨q_max, -, hmax⟩ := hK₀.exists_isMaxOn hK₀_ne hF_cont
  refine ⟨|F q_max|, abs_nonneg _, fun y hy t ↦ ?_⟩
  obtain ⟨s, hs, hseq⟩ := (periodic_rhsFun hb_per hc_per he_per (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (y := y)).exists_mem_Ico₀ hω t
  have hs_mem := hmemK₀ y hy s (Ico_subset_Icc_self hs)
  have hle : |F (s, y s, y.derivFun s)| ≤ |F q_max| := hmax hs_mem
  simpa only [F, hseq, rhsFun_apply] using hle

/-- Step 2: Under `ODE.IsPositivePeriodicGreen` and `0 < ω`, `0 < r`, `integralOp` is completely
continuous on the cone annulus `coneAnnulus K r R`. -/
theorem isCompletelyContinuousOn_integralOp {ω r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    (hω : 0 < ω) (hr : 0 < r)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁)) :
    IsCompletelyContinuousOn (integralOp ω p q b c e ρ₁ ρ₂)
      (coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R) := by
  let l : ℝ → ℝ := fun t ↦ q t / transformExp ρ₁
  let σ : ℝ := ODE.periodicConeSigma ω p l
  let δ : ℝ := ODE.periodicConeDelta ω p l
  let K : Set (PeriodicC1 ω ℝ) := posPeriodicCone ω σ δ
  have hl_cont : Continuous l := continuous_div_transformExp hq_cont ρ₁
  have hl_per : Function.Periodic l ω := periodic_div_transformExp hq_per ρ₁
  have hσ_pos : 0 < σ := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := ODE.periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hD := ODE.one_half_le_periodicGreenDtMax hω.le hp_cont hl_cont hpos.1
  let C : ℝ := (ODE.periodicGreenMax ω p l + ODE.periodicGreenDtMax ω p l) * ω
  have hC_pos : 0 < C := mul_pos (by linarith) hω
  refine ⟨Metric.continuousOn_iff.mpr fun u hu ε hε ↦ ?_, fun S hS _ ↦ ?_⟩
  · obtain ⟨η, hη, hunif⟩ := uniformContinuous_rhsFun_coneAnnulus (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      hω hσ_pos hr hb_cont hc_cont he_cont (ε / (2 * C)) (by positivity)
    refine ⟨η, hη, fun v hv hvu ↦ ?_⟩
    rw [dist_eq_norm] at hvu ⊢
    have hu_pos : ∀ t, 0 < u t := pos_of_mem_posPeriodicCone_of_ne_zero
      hω hσ_pos hu.1 (ne_zero_of_mem_coneAnnulus hr hu)
    have hv_pos : ∀ t, 0 < v t := pos_of_mem_posPeriodicCone_of_ne_zero
      hω hσ_pos hv.1 (ne_zero_of_mem_coneAnnulus hr hv)
    have hnorm := ODE.norm_periodicSol_sub_le hω hp_cont hp_per hl_cont hl_per
      (h₁ := rhsFun b c e ρ₁ ρ₂ v) (h₂ := rhsFun b c e ρ₁ ρ₂ u)
      (continuous_rhsFun hb_cont hc_cont he_cont hv_pos) (periodic_rhsFun hb_per hc_per he_per)
      (continuous_rhsFun hb_cont hc_cont he_cont hu_pos) (periodic_rhsFun hb_per hc_per he_per)
      hpos
    have hmax_cont : Continuous fun t ↦
        |rhsFun b c e ρ₁ ρ₂ v t - rhsFun b c e ρ₁ ρ₂ u t| :=
      ((continuous_rhsFun hb_cont hc_cont he_cont hv_pos).sub
        (continuous_rhsFun hb_cont hc_cont he_cont hu_pos)).abs
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_eq_periodicFunMax hω.le hmax_cont
    have hdiff_le : periodicFunMax ω
        (fun t ↦ |rhsFun b c e ρ₁ ρ₂ v t - rhsFun b c e ρ₁ ρ₂ u t|) ≤ ε / (2 * C) := by
      rw [← ht₀_eq]
      exact hunif v hv u hu hvu t₀ ht₀
    have hC_nn : 0 ≤ C := hC_pos.le
    calc ‖integralOp ω p q b c e ρ₁ ρ₂ v - integralOp ω p q b c e ρ₁ ρ₂ u‖
        ≤ C * periodicFunMax ω
            (fun t ↦ |rhsFun b c e ρ₁ ρ₂ v t - rhsFun b c e ρ₁ ρ₂ u t|) := hnorm
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hdiff_le hC_nn
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε
  · rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp
    obtain ⟨M_rhs, hM_rhs_nn, hM_rhs⟩ := exists_rhsFun_bound_coneAnnulus (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      hω hσ_pos hr hb_cont hb_per hc_cont hc_per he_cont he_per (hS hy₀)
    let M₀ : ℝ := C * M_rhs
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg hC_pos.le hM_rhs_nn
    have hT_bound : ∀ y ∈ S, ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ M₀ := fun y hy ↦ by
      have hy_ann := hS hy
      have hy_pos : ∀ t, 0 < y t := pos_of_mem_posPeriodicCone_of_ne_zero hω hσ_pos
        hy_ann.1 (ne_zero_of_mem_coneAnnulus hr hy_ann)
      have hsol0 := ODE.periodicSol_zero hω hp_cont hp_per hl_cont hl_per hpos.1
      have hnorm := ODE.norm_periodicSol_sub_le hω hp_cont hp_per hl_cont hl_per
        (h₁ := rhsFun b c e ρ₁ ρ₂ y) (h₂ := (0 : ℝ → ℝ))
        (continuous_rhsFun hb_cont hc_cont he_cont hy_pos) (periodic_rhsFun hb_per hc_per he_per)
        continuous_const (fun _ ↦ rfl) hpos
      rw [hsol0, sub_zero] at hnorm
      have hmax_cont : Continuous fun t ↦ |rhsFun b c e ρ₁ ρ₂ y t - 0| :=
        ((continuous_rhsFun hb_cont hc_cont he_cont hy_pos).sub continuous_const).abs
      obtain ⟨t₀, _, ht₀_eq⟩ := exists_eq_periodicFunMax hω.le hmax_cont
      have hle_M : periodicFunMax ω (fun t ↦ |rhsFun b c e ρ₁ ρ₂ y t - 0|) ≤ M_rhs := by
        rw [← ht₀_eq, sub_zero]
        exact hM_rhs y hy_ann t₀
      exact hnorm.trans (mul_le_mul_of_nonneg_left hle_M hC_pos.le)
    have hbdd_img : Bornology.IsBounded (integralOp ω p q b c e ρ₁ ρ₂ '' S) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨M₀, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hT_bound y hy
    let P_max : ℝ := periodicFunMax ω (fun t ↦ |p t|)
    let L_max : ℝ := periodicFunMax ω (fun t ↦ |l t|)
    have hP_bound : ∀ t, |p t| ≤ P_max := fun t ↦
      le_periodicFunMax hω hp_cont.abs (fun s ↦ by dsimp; rw [hp_per s]) t
    have hL_bound : ∀ t, |l t| ≤ L_max := fun t ↦
      le_periodicFunMax hω hl_cont.abs (fun s ↦ by dsimp; rw [hl_per s]) t
    have hP_nn : 0 ≤ P_max := (abs_nonneg _).trans (hP_bound 0)
    have hL_nn : 0 ≤ L_max := (abs_nonneg _).trans (hL_bound 0)
    let C_lip : ℝ := (P_max + L_max) * M₀ + M_rhs
    have hC_lip_nn : 0 ≤ C_lip := by positivity
    let L : ℝ≥0 := ⟨C_lip, hC_lip_nn⟩
    have hLip : ∀ u ∈ integralOp ω p q b c e ρ₁ ρ₂ '' S,
        LipschitzWith L (u.derivFun : ℝ → ℝ) := by
      rintro u ⟨y, hy, rfl⟩
      have hy_ann := hS hy
      have hy_pos : ∀ t, 0 < y t := pos_of_mem_posPeriodicCone_of_ne_zero hω hσ_pos
        hy_ann.1 (ne_zero_of_mem_coneAnnulus hr hy_ann)
      have hderiv := ODE.periodicSol_hasDerivAt_derivFun hω hp_cont hp_per hl_cont hl_per
        (h := rhsFun b c e ρ₁ ρ₂ y) (continuous_rhsFun hb_cont hc_cont he_cont hy_pos)
        (periodic_rhsFun hb_per hc_per he_per) hpos.1
      have hu_norm : ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ M₀ := hT_bound y hy
      refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, integralOp_def, (hderiv t).deriv]
      rw [← integralOp_def]
      have hd_le : |(integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t| ≤ M₀ :=
        (Real.norm_eq_abs _ ▸ (integralOp ω p q b c e ρ₁ ρ₂ y).norm_derivFun_apply_le t).trans
          hu_norm
      have hu_le : |integralOp ω p q b c e ρ₁ ρ₂ y t| ≤ M₀ :=
        (Real.norm_eq_abs _ ▸ (integralOp ω p q b c e ρ₁ ρ₂ y).norm_apply_le t).trans hu_norm
      calc |-p t * (integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t -
              l t * integralOp ω p q b c e ρ₁ ρ₂ y t + rhsFun b c e ρ₁ ρ₂ y t|
          ≤ |-p t * (integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t -
              l t * integralOp ω p q b c e ρ₁ ρ₂ y t| + |rhsFun b c e ρ₁ ρ₂ y t| :=
            abs_add_le _ _
        _ ≤ (|-p t * (integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t| +
              |l t * integralOp ω p q b c e ρ₁ ρ₂ y t|) + |rhsFun b c e ρ₁ ρ₂ y t| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |p t| * |(integralOp ω p q b c e ρ₁ ρ₂ y).derivFun t| +
              |l t| * |integralOp ω p q b c e ρ₁ ρ₂ y t| + |rhsFun b c e ρ₁ ρ₂ y t| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ P_max * M₀ + L_max * M₀ + M_rhs :=
            add_le_add (add_le_add (mul_le_mul (hP_bound t) hd_le (abs_nonneg _) hP_nn)
              (mul_le_mul (hL_bound t) hu_le (abs_nonneg _) hL_nn)) (hM_rhs y hy_ann t)
        _ = (L : ℝ) := by change P_max * M₀ + L_max * M₀ + M_rhs = C_lip; dsimp [C_lip]; ring
    exact PeriodicC1.isCompact_closure_of_isBounded_of_lipschitzDeriv hω hbdd_img hLip

/-! ### 4. Step 3: Outer Norm Contraction and Sublinear Radius Selection -/

/-- The asymptotic growth condition `(1 - α) * (G* + δ * G_*) * δ² * ω / σ < 1` controlling the
linear derivative term on the outer cone sphere. -/
def H2Condition (ω : ℝ) (p q : ℝ → ℝ) (ρ₁ : ℝ) : Prop :=
  let α := transformExp ρ₁
  let l := fun t ↦ q t / α
  let Gmax := ODE.periodicGreenMax ω p l
  let Gmin := ODE.periodicGreenMin ω p l
  let σ := ODE.periodicConeSigma ω p l
  let δ := ODE.periodicConeDelta ω p l
  (1 - α) * (Gmax + δ * Gmin) * δ ^ 2 * ω / σ < 1

/-- Definitional equality expanding `Papers.arxiv_2204_03908.H2Condition`. -/
theorem h2Condition_def (ω : ℝ) (p q : ℝ → ℝ) (ρ₁ : ℝ) :
    H2Condition ω p q ρ₁ =
      (let α := transformExp ρ₁
       let l := fun t ↦ q t / α
       let Gmax := ODE.periodicGreenMax ω p l
       let Gmin := ODE.periodicGreenMin ω p l
       let σ := ODE.periodicConeSigma ω p l
       let δ := ODE.periodicConeDelta ω p l
       (1 - α) * (Gmax + δ * Gmin) * δ ^ 2 * ω / σ < 1) := rfl

@[simp, grind =]
theorem h2Condition_iff (ω : ℝ) (p q : ℝ → ℝ) (ρ₁ : ℝ) :
    H2Condition ω p q ρ₁ ↔
      (1 - transformExp ρ₁) *
          (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
            ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
              ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 * ω /
        ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) < 1 :=
  Iff.rfl

/-- Step 3a: Outer-sphere norm contraction for `integralOp` from a uniform upper bound `B` on
`rhsFun` over `[0, ω]`. -/
theorem norm_integralOp_le_of_bound {ω B ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hrhs_nn : ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t)
    (hrhs_le : ∀ t ∈ Icc 0 ω, rhsFun b c e ρ₁ ρ₂ y t ≤ B)
    (hB : (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
        ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
          ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) * B * ω ≤ ‖y‖) :
    ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖ := by
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hl_per := periodic_div_transformExp hq_per ρ₁
  have hσ_pos := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hrhs_cont := continuous_rhsFun_of_mem_posPeriodicCone (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    hω hσ_pos hb_cont hc_cont he_cont hyK
  have hrhs_per := periodic_rhsFun hb_per hc_per he_per (ρ₁ := ρ₁) (ρ₂ := ρ₂) (y := y)
  have hnorm := ODE.norm_periodicSol_le_of_nonneg hω hp_cont hp_per hl_cont hl_per
    hrhs_cont hrhs_per hpos hrhs_nn
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := ODE.periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hδ := ODE.periodicConeDelta_pos hω.le hp_cont hl_cont hpos
  have hcoeff_nn : 0 ≤ ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
      ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
        ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) := by
    nlinarith [hm, hmM, hδ]
  have hint_le : ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s ≤ B * ω := by
    calc ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s
        ≤ ∫ _ in (0 : ℝ)..ω, B :=
          intervalIntegral.integral_mono_on hω.le (hrhs_cont.intervalIntegrable 0 ω)
            (continuous_const.intervalIntegrable 0 ω) hrhs_le
      _ = B * ω := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  calc ‖integralOp ω p q b c e ρ₁ ρ₂ y‖
      ≤ (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
          ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s := hnorm
    _ ≤ (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) * (B * ω) :=
        mul_le_mul_of_nonneg_left hint_le hcoeff_nn
    _ = (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) * B * ω := by ring
    _ ≤ ‖y‖ := hB

/-- Step 3b: Sublinear asymptotic radius selection: for any `r > 0`, exponents `θ₁, θ₂ < 1`, and
slope `k < 1`, there exists `R > r` satisfying `A₁ * R ^ θ₁ + A₂ * R ^ θ₂ + k * R + A₃ ≤ R`. -/
theorem exists_outerRadius_of_sublinear {r A₁ A₂ A₃ k θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hk : k < 1) (hθ₁ : θ₁ < 1) (hθ₂ : θ₂ < 1) :
    ∃ R > r, A₁ * R ^ θ₁ + A₂ * R ^ θ₂ + k * R + A₃ ≤ R := by
  have h1 : Tendsto (fun R : ℝ ↦ R ^ (-(1 - θ₁))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)
  have h2 : Tendsto (fun R : ℝ ↦ R ^ (-(1 - θ₂))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hθ₂)
  have hsum : Tendsto
      (fun R : ℝ ↦ A₁ * R ^ (-(1 - θ₁)) + A₂ * R ^ (-(1 - θ₂)) + A₃ * R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).add
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hev1 : ∀ᶠ R in atTop,
      A₁ * R ^ (-(1 - θ₁)) + A₂ * R ^ (-(1 - θ₂)) + A₃ * R⁻¹ < 1 - k :=
    (tendsto_order.mp hsum).2 (1 - k) (sub_pos.mpr hk)
  obtain ⟨R, hR_lt, hRr⟩ := (hev1.and (eventually_gt_atTop r)).exists
  have hR_pos : 0 < R := hr.trans hRr
  have hr1 : R ^ θ₁ / R = R ^ (-(1 - θ₁)) := by
    rw [← Real.rpow_sub_one hR_pos.ne']
    congr 1
    ring
  have hr2 : R ^ θ₂ / R = R ^ (-(1 - θ₂)) := by
    rw [← Real.rpow_sub_one hR_pos.ne']
    congr 1
    ring
  have hdiv : (A₁ * R ^ θ₁ + A₂ * R ^ θ₂ + A₃) / R < 1 - k := by
    calc (A₁ * R ^ θ₁ + A₂ * R ^ θ₂ + A₃) / R
        = A₁ * (R ^ θ₁ / R) + A₂ * (R ^ θ₂ / R) + A₃ * R⁻¹ := by ring
      _ = A₁ * R ^ (-(1 - θ₁)) + A₂ * R ^ (-(1 - θ₂)) + A₃ * R⁻¹ := by rw [hr1, hr2]
      _ < 1 - k := hR_lt
  have hmul : A₁ * R ^ θ₁ + A₂ * R ^ θ₂ + A₃ < (1 - k) * R := (div_lt_iff₀ hR_pos).mp hdiv
  refine ⟨R, hRr, ?_⟩
  linarith

/-! ### 5. Step 4: Inner Ray Avoidance and Combined Cone-Annulus Existence -/

/-- Step 4: Inner-sphere ray avoidance `y ≠ integralOp ... y + c₀ • const 1` (`c₀ > 0`) on
`K ∩ ∂B(0, r)` when `rhsFun` is nonnegative on `[0, ω]` and its Green integral lower bound is at
least `r`. -/
theorem rayAvoidance_integralOp_of_integral_ge {ω r ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    {y : PeriodicC1 ω ℝ} (hω : 0 < ω)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hyK : y ∈ posPeriodicCone ω
      (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
      (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)))
    (hy_norm : ‖y‖ = r)
    (hrhs_nn : ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t)
    (h_int : r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
      ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    y ≠ integralOp ω p q b c e ρ₁ ρ₂ y + c₀ • PeriodicC1.const (T := ω) (1 : ℝ) := by
  intro heq
  have h0 := DFunLike.congr_fun heq 0
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hl_per := periodic_div_transformExp hq_per ρ₁
  have hσ_pos := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hrhs_cont := continuous_rhsFun_of_mem_posPeriodicCone (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    hω hσ_pos hb_cont hc_cont he_cont hyK
  have hrhs_per := periodic_rhsFun hb_per hc_per he_per (ρ₁ := ρ₁) (ρ₂ := ρ₂) (y := y)
  have hge := ODE.periodicSol_apply_ge_of_nonneg hω hp_cont hp_per hl_cont hl_per
    hrhs_cont hrhs_per hpos hrhs_nn 0
  have hy0_le : y 0 ≤ r :=
    (le_abs_self (y 0)).trans ((Real.norm_eq_abs _ ▸ y.norm_apply_le 0).trans hy_norm.le)
  have hT0 : r ≤ integralOp ω p q b c e ρ₁ ρ₂ y 0 := by
    rw [integralOp_apply]
    exact h_int.trans hge
  have hval :
      (integralOp ω p q b c e ρ₁ ρ₂ y + c₀ • PeriodicC1.const (T := ω) (1 : ℝ)) 0 =
        integralOp ω p q b c e ρ₁ ρ₂ y 0 + c₀ := by
    simp
  linarith

/-- Combined cone-annulus fixed-point existence for `IsTransformedSol`: under
`ODE.IsPositivePeriodicGreen`, nonnegativity of `rhsFun` on `coneAnnulus K r R`, outer sphere norm
contraction on `‖y‖ = R`, and inner sphere integral lower bound on `‖y‖ = r`, `integralOp` admits
a fixed point `y ∈ coneAnnulus K r R` solving the transformed equation. -/
theorem exists_transformedSol_of_coneAnnulus_bounds {ω r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    (hω : 0 < ω) (hr : 0 < r) (hrR : r < R)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hrhs_nn : ∀ y ∈ coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t)
    (h_outer : ∀ y ∈ posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)),
      ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖)
    (h_inner : ∀ y ∈ posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)),
      ‖y‖ = r → r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
        ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s) :
    ∃ y ∈ coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y := by
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hσ_pos := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hσ_lt := ODE.periodicConeSigma_lt_one hω.le hp_cont hl_cont hpos
  have hδ_pos := ODE.periodicConeDelta_pos hω.le hp_cont hl_cont hpos
  have hK := isProperConvexCone_posPeriodicCone hω hσ_pos
    (δ := ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))
  have hT_cc := isCompletelyContinuousOn_integralOp (R := R) (ρ₂ := ρ₂) hω hr hp_cont hp_per
    hq_cont hq_per hb_cont hb_per hc_cont hc_per he_cont he_per hpos
  have hT_maps := integralOp_mapsTo_posPeriodicCone hω hr hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hrhs_nn
  let y₀ : PeriodicC1 ω ℝ := PeriodicC1.const (T := ω) (1 : ℝ)
  have hy₀K := const_one_mem_posPeriodicCone hω hσ_lt.le hδ_pos.le
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [y₀] using DFunLike.congr_fun h0 0
    exact one_ne_zero h1
  have h_ray : ∀ y ∈ posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)),
      ‖y‖ = r → ∀ c₀ : ℝ, 0 < c₀ → y ≠ integralOp ω p q b c e ρ₁ ρ₂ y + c₀ • y₀ :=
    fun y hyK hyr c₀ hc₀ ↦ rayAvoidance_integralOp_of_integral_ge hω hp_cont hp_per hq_cont hq_per
      hb_cont hb_per hc_cont hc_per he_cont he_per hpos hyK hyr
      (hrhs_nn y ⟨hyK, hyr.ge, hyr.le.trans hrR.le⟩) (h_inner y hyK hyr) hc₀
  obtain ⟨y, hy_ann, hfix⟩ :=
    exists_fixedPoint_coneAnnulus_of_ray_norm_le_of_isCompletelyContinuousOn
      hK hr hrR hT_cc hT_maps h_outer hy₀K hy₀_ne h_ray
  exact ⟨y, hy_ann, isTransformedSol_of_fixedPoint hω hp_cont hp_per hq_cont hq_per
    hb_cont hb_per hc_cont hc_per he_cont he_per hpos hy_ann.1
    (ne_zero_of_mem_coneAnnulus hr hy_ann) hfix⟩

/-- Combined cone-annulus fixed-point existence yielding both `IsTransformedSol` in
`coneAnnulus K r R` and `IsSol` via `x = y ^ transformExp ρ₁` (`0 < ρ₁`). -/
theorem exists_sol_of_coneAnnulus_bounds {ω r R ρ₁ ρ₂ : ℝ} {p q b c e : ℝ → ℝ}
    (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hr : 0 < r) (hrR : r < R)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hq_cont : Continuous q) (hq_per : Function.Periodic q ω)
    (hb_cont : Continuous b) (hb_per : Function.Periodic b ω)
    (hc_cont : Continuous c) (hc_per : Function.Periodic c ω)
    (he_cont : Continuous e) (he_per : Function.Periodic e ω)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁))
    (hrhs_nn : ∀ y ∈ coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      ∀ t ∈ Icc 0 ω, 0 ≤ rhsFun b c e ρ₁ ρ₂ y t)
    (h_outer : ∀ y ∈ posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)),
      ‖y‖ = R → ‖integralOp ω p q b c e ρ₁ ρ₂ y‖ ≤ ‖y‖)
    (h_inner : ∀ y ∈ posPeriodicCone ω
        (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)),
      ‖y‖ = r → r ≤ ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
        ∫ s in (0 : ℝ)..ω, rhsFun b c e ρ₁ ρ₂ y s) :
    ∃ y ∈ coneAnnulus
        (posPeriodicCone ω
          (ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁))
          (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁))) r R,
      IsTransformedSol ω p q b c e ρ₁ ρ₂ y ∧
        IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  obtain ⟨y, hy_ann, hy_sol⟩ := exists_transformedSol_of_coneAnnulus_bounds hω hr hrR
    hp_cont hp_per hq_cont hq_per hb_cont hb_per hc_cont hc_per he_cont he_per hpos
    hrhs_nn h_outer h_inner
  exact ⟨y, hy_ann, hy_sol, isSol_rpow_of_isTransformedSol hρ₁ hy_sol⟩

/-! ### 6. Structural `H2Condition` Properties and Concrete Witnesses -/

/-- Strict positivity of the `H2Condition` left-hand side under `0 < ω`, `0 < ρ₁`, and
`ODE.IsPositivePeriodicGreen` (guarding against zero-denominator collapse). -/
theorem h2Condition_lhs_pos {ω ρ₁ : ℝ} {p q : ℝ → ℝ}
    (hω : 0 < ω) (hρ₁ : 0 < ρ₁) (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁)) :
    0 < (1 - transformExp ρ₁) *
        (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
          ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁) *
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
        (ODE.periodicConeDelta ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 * ω /
      ODE.periodicConeSigma ω p (fun t ↦ q t / transformExp ρ₁) := by
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have h1α := one_sub_transformExp_pos hρ₁
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := ODE.periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hM : 0 < ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) := hm.trans_le hmM
  have hσ := ODE.periodicConeSigma_pos hω.le hp_cont hl_cont hpos
  have hδ := ODE.periodicConeDelta_pos hω.le hp_cont hl_cont hpos
  positivity

/-- Equivalent kernel-extremum form `(1 - α) * (G* + D)² * D² * ω / G_*^3 < 1` of
`H2Condition` under `ODE.IsPositivePeriodicGreen`. -/
theorem h2Condition_iff_div_cube {ω ρ₁ : ℝ} {p q : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hpos : ODE.IsPositivePeriodicGreen ω p (fun t ↦ q t / transformExp ρ₁)) :
    H2Condition ω p q ρ₁ ↔
      (1 - transformExp ρ₁) *
          (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
            ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 *
          (ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 * ω /
        (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) ^ 3 < 1 := by
  have hl_cont := continuous_div_transformExp hq_cont ρ₁
  have hm := ODE.periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := ODE.periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hD := ODE.one_half_le_periodicGreenDtMax hω.le hp_cont hl_cont hpos.1
  have hden : ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
      ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁) ≠ 0 := by linarith
  rw [h2Condition_iff, ODE.periodicConeSigma_def, ODE.periodicConeDelta_def]
  have heq :
      (1 - transformExp ρ₁) *
          (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
            ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁) /
              ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) *
              ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) *
          (ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁) /
            ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 * ω /
        (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁) /
          (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
            ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁))) =
      (1 - transformExp ρ₁) *
          (ODE.periodicGreenMax ω p (fun t ↦ q t / transformExp ρ₁) +
            ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 *
          (ODE.periodicGreenDtMax ω p (fun t ↦ q t / transformExp ρ₁)) ^ 2 * ω /
        (ODE.periodicGreenMin ω p (fun t ↦ q t / transformExp ρ₁)) ^ 3 := by
    field_simp [hm.ne', hden]
  rw [heq]

/-- Non-vacuity witness for `exists_outerRadius_of_sublinear` with `r = 1`, `k = 1 / 2`,
`θ₁ = 1 / 2`, `θ₂ = -1 / 2`. -/
theorem exists_outerRadius_of_sublinear_witness :
    ∃ R > (1 : ℝ), (1 : ℝ) * R ^ (1 / 2 : ℝ) + 1 * R ^ (-1 / 2 : ℝ) + (1 / 2 : ℝ) * R + 1 ≤ R :=
  exists_outerRadius_of_sublinear zero_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness witness for `exists_outerRadius_of_sublinear`: `k < 1` cannot be weakened to
`k ≤ 1`. -/
theorem not_exists_outerRadius_of_k_eq_one :
    ¬ ∃ R > (1 : ℝ), (0 : ℝ) * R ^ (0 : ℝ) + 0 * R ^ (0 : ℝ) + 1 * R + 1 ≤ R := by
  rintro ⟨R, _, hR⟩
  linarith

/-! ### 5. Unconditional Damped Constant-Coefficient Green Kernel Bounds and Witnesses -/

private lemma linearPropagator_const_two_one (t s a b : ℝ) :
    TauCeti.linearPropagator (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) t s (a, b) =
      (Real.exp (-(t - s)) * (a + (a + b) * (t - s)),
        Real.exp (-(t - s)) * (b - (a + b) * (t - s))) := by
  set M₀ := ODE.secondOrderCompanionCLM (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hM₀ : Continuous M₀ :=
    ODE.continuous_secondOrderCompanionCLM continuous_const continuous_const
  let w₁ : ℝ → ℝ := fun τ ↦ Real.exp (-(τ - s)) * (a + (a + b) * (τ - s))
  let w₂ : ℝ → ℝ := fun τ ↦ Real.exp (-(τ - s)) * (b - (a + b) * (τ - s))
  let w : ℝ → ℝ × ℝ := fun τ ↦ (w₁ τ, w₂ τ)
  have hw : ∀ τ : ℝ, HasDerivAt w (M₀ τ (w τ)) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(r - s)) (-1) τ :=
      (((hasDerivAt_id' τ).sub_const s).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r - s))) (Real.exp (-(τ - s)) * (-1)) τ :=
      hlin.exp
    have hp0 : HasDerivAt (fun r : ℝ ↦ (a + b) * (r - s)) (a + b) τ :=
      (((hasDerivAt_id' τ).sub_const s).const_mul (a + b)).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun r : ℝ ↦ a + (a + b) * (r - s)) (a + b) τ :=
      ((hasDerivAt_const τ a).add hp0).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun r : ℝ ↦ b - (a + b) * (r - s)) (-(a + b)) τ :=
      ((hasDerivAt_const τ b).sub hp0).congr_deriv (by ring)
    have hd1 : HasDerivAt w₁ (w₂ τ) τ :=
      (hexp.mul hp1).congr_deriv (by dsimp [w₂]; ring)
    have hd2 : HasDerivAt w₂ (-2 * w₂ τ - 1 * w₁ τ) τ :=
      (hexp.mul hp2).congr_deriv (by dsimp [w₁, w₂]; ring)
    simpa only [w, M₀, ODE.secondOrderCompanionCLM_apply] using hd1.prodMk hd2
  have heq := TauCeti.eq_linearPropagator_apply hM₀ hw t s
  have hws : w s = (a, b) := by simp [w, w₁, w₂]
  rw [hws] at heq
  exact heq.symm

private def dampedTwoOneResolventCLM (ω : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        (((Real.exp (2 * ω) - (1 - ω) * Real.exp ω) * x.1 + ω * Real.exp ω * x.2) /
            (Real.exp ω - 1) ^ 2,
          ((-ω * Real.exp ω * x.1 + (Real.exp (2 * ω) - (1 + ω) * Real.exp ω) * x.2) /
            (Real.exp ω - 1) ^ 2))
      map_add' := fun x y ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun c x ↦ Prod.ext (by dsimp; ring) (by dsimp; ring) }

private lemma dampedTwoOneResolventCLM_apply (ω u v : ℝ) :
    dampedTwoOneResolventCLM ω (u, v) =
      (((Real.exp (2 * ω) - (1 - ω) * Real.exp ω) * u + ω * Real.exp ω * v) /
          (Real.exp ω - 1) ^ 2,
        ((-ω * Real.exp ω * u + (Real.exp (2 * ω) - (1 + ω) * Real.exp ω) * v) /
          (Real.exp ω - 1) ^ 2)) := rfl

private lemma exp_sub_one_ne_zero {ω : ℝ} (hω : 0 < ω) : Real.exp ω - 1 ≠ 0 := by
  linarith [Real.one_lt_exp_iff.mpr hω]

private lemma one_sub_dyson_mul_dampedTwoOneResolventCLM {ω : ℝ} (hω : 0 < ω) :
    (1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω) *
        dampedTwoOneResolventCLM ω = 1 := by
  have hden : Real.exp ω - 1 ≠ 0 := exp_sub_one_ne_zero hω
  have hexp_neg : Real.exp (-ω) = (Real.exp ω)⁻¹ := Real.exp_neg ω
  have hexp_two : Real.exp (2 * ω) = Real.exp ω ^ 2 := by
    rw [show 2 * ω = ω + ω by ring, Real.exp_add, sq]
  have hexp_ne : Real.exp ω ≠ 0 := (Real.exp_pos ω).ne'
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    ← TauCeti.linearPropagator_zero_right, dampedTwoOneResolventCLM_apply, one_apply_eq_self,
    linearPropagator_const_two_one, sub_zero, hexp_neg, hexp_two]
  exact Prod.ext (by dsimp; field_simp [hden, hexp_ne]; ring)
    (by dsimp; field_simp [hden, hexp_ne]; ring)

private lemma dampedTwoOneResolventCLM_mul_one_sub_dyson {ω : ℝ} (hω : 0 < ω) :
    dampedTwoOneResolventCLM ω *
        (1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω) =
      1 := by
  have hden : Real.exp ω - 1 ≠ 0 := exp_sub_one_ne_zero hω
  have hexp_neg : Real.exp (-ω) = (Real.exp ω)⁻¹ := Real.exp_neg ω
  have hexp_two : Real.exp (2 * ω) = Real.exp ω ^ 2 := by
    rw [show 2 * ω = ω + ω by ring, Real.exp_add, sq]
  have hexp_ne : Real.exp ω ≠ 0 := (Real.exp_pos ω).ne'
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    ← TauCeti.linearPropagator_zero_right, linearPropagator_const_two_one, sub_zero,
    Prod.mk_sub_mk, dampedTwoOneResolventCLM_apply, hexp_neg, hexp_two]
  exact Prod.ext (by dsimp; field_simp [hden, hexp_ne]; ring)
    (by dsimp; field_simp [hden, hexp_ne]; ring)

private lemma isPeriodicNonresonant_const_two_one {ω : ℝ} (hω : 0 < ω) :
    ODE.IsPeriodicNonresonant ω (fun _ ↦ 2) (fun _ ↦ 1) :=
  ⟨⟨1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω,
    dampedTwoOneResolventCLM ω,
    one_sub_dyson_mul_dampedTwoOneResolventCLM hω,
    dampedTwoOneResolventCLM_mul_one_sub_dyson hω⟩, rfl⟩

private lemma inverse_one_sub_dyson_const_two_one {ω : ℝ} (hω : 0 < ω) :
    Ring.inverse
        (1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω) =
      dampedTwoOneResolventCLM ω := by
  let u : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))ˣ :=
    ⟨1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω,
      dampedTwoOneResolventCLM ω,
      one_sub_dyson_mul_dampedTwoOneResolventCLM hω,
      dampedTwoOneResolventCLM_mul_one_sub_dyson hω⟩
  exact Ring.inverse_unit u

private lemma propagator_dampedTwoOneResolvent_apply {ω : ℝ} (hω : 0 < ω) (c t s : ℝ) :
    TauCeti.linearPropagator (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) t 0
        (Ring.inverse
          (1 - TauCeti.dysonSeriesLeft (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) ω)
          (TauCeti.linearPropagator
            (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) c s (0, 1))) =
      (Real.exp (ω - (t + c - s)) * ((t + c - s) * (Real.exp ω - 1) + ω) /
          (Real.exp ω - 1) ^ 2,
        Real.exp (ω - (t + c - s)) * ((1 - (t + c - s)) * (Real.exp ω - 1) - ω) /
          (Real.exp ω - 1) ^ 2) := by
  have hden : Real.exp ω - 1 ≠ 0 := exp_sub_one_ne_zero hω
  have hexp_ne : Real.exp ω ≠ 0 := (Real.exp_pos ω).ne'
  have hexp_t : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hexp_cs : Real.exp (-(c - s)) = Real.exp s / Real.exp c := by
    rw [show -(c - s) = s - c by ring, Real.exp_sub]
  have hexp_c_ne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hexp_t_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hexp_two : Real.exp (2 * ω) = Real.exp ω ^ 2 := by
    rw [show 2 * ω = ω + ω by ring, Real.exp_add, sq]
  have hexp_comb : Real.exp (ω - (t + c - s)) =
      Real.exp ω * Real.exp s / (Real.exp t * Real.exp c) := by
    rw [show ω - (t + c - s) = (ω + s) - (t + c) by ring, Real.exp_sub, Real.exp_add, Real.exp_add]
  rw [inverse_one_sub_dyson_const_two_one hω,
    linearPropagator_const_two_one c s, dampedTwoOneResolventCLM_apply,
    linearPropagator_const_two_one t 0, sub_zero, hexp_t, hexp_cs, hexp_two, hexp_comb]
  exact Prod.ext (by dsimp; field_simp [hden, hexp_ne, hexp_c_ne, hexp_t_ne]; ring)
    (by dsimp; field_simp [hden, hexp_ne, hexp_c_ne, hexp_t_ne]; ring)

private lemma exp_half_bounds : (164 : ℝ) / 100 < Real.exp (1 / 2) ∧
    Real.exp (1 / 2) < 165 / 100 := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he_gt : (271 : ℝ) / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  constructor <;> nlinarith

private lemma damped_half_green_bounds {c t s : ℝ} (hu0 : 0 ≤ t + c - s)
    (hu1 : t + c - s ≤ 1 / 2) :
    (7 : ℝ) / 4 ≤
        (TauCeti.linearPropagator (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) t 0
          (Ring.inverse
            (1 - TauCeti.dysonSeriesLeft
              (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) (1 / 2))
            (TauCeti.linearPropagator
              (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) c s (0, 1)))).1 ∧
      (TauCeti.linearPropagator (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) t 0
        (Ring.inverse
          (1 - TauCeti.dysonSeriesLeft
            (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) (1 / 2))
          (TauCeti.linearPropagator
            (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) c s (0, 1)))).1 ≤
        (7 : ℝ) / 2 ∧
      |(TauCeti.linearPropagator (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) t 0
        (Ring.inverse
          (1 - TauCeti.dysonSeriesLeft
            (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) (1 / 2))
          (TauCeti.linearPropagator
            (ODE.secondOrderCompanionCLM (fun _ ↦ 2) (fun _ ↦ 1)) c s (0, 1)))).2| ≤
        (3 : ℝ) / 4 := by
  rw [propagator_dampedTwoOneResolvent_apply (by norm_num : (0 : ℝ) < 1 / 2) c t s]
  dsimp only
  set u := t + c - s
  set s₀ := Real.exp (1 / 2)
  have hs₀ := exp_half_bounds
  have hden_pos : 0 < (s₀ - 1) ^ 2 := by nlinarith [hs₀.1]
  have hexp_low : 3 / 2 - u ≤ Real.exp (1 / 2 - u) := by
    linarith [Real.add_one_le_exp (1 / 2 - u)]
  have hexp_up : Real.exp (1 / 2 - u) ≤ s₀ :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_nn : 0 ≤ Real.exp (1 / 2 - u) := (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    have hfac_nn : 0 ≤ u * (s₀ - 1) + 1 / 2 := by nlinarith [hs₀.1]
    have h1 : (3 / 2 - u) * (u * (s₀ - 1) + 1 / 2) ≤
        Real.exp (1 / 2 - u) * (u * (s₀ - 1) + 1 / 2) :=
      mul_le_mul_of_nonneg_right hexp_low hfac_nn
    have h2 : (3 : ℝ) / 4 ≤ (3 / 2 - u) * (u * (s₀ - 1) + 1 / 2) := by
      have hsub_nn : 0 ≤ 3 / 2 - u := by linarith
      have hfac_ge : (16 / 25 : ℝ) * u + 1 / 2 ≤ u * (s₀ - 1) + 1 / 2 := by nlinarith [hs₀.1]
      have hquad : (3 : ℝ) / 4 ≤ (3 / 2 - u) * ((16 / 25) * u + 1 / 2) := by
        have hid : (3 / 2 - u) * ((16 / 25) * u + 1 / 2) =
            (3 : ℝ) / 4 + u * (23 / 50 - (16 / 25) * u) := by ring
        nlinarith [hid]
      exact hquad.trans (mul_le_mul_of_nonneg_left hfac_ge hsub_nn)
    have h3 : (7 : ℝ) / 4 * (s₀ - 1) ^ 2 < 3 / 4 := by nlinarith [hs₀.1, hs₀.2]
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hfac_nn : 0 ≤ u * (s₀ - 1) + 1 / 2 := by nlinarith [hs₀.1]
    have h1 : Real.exp (1 / 2 - u) * (u * (s₀ - 1) + 1 / 2) ≤
        s₀ * (u * (s₀ - 1) + 1 / 2) :=
      mul_le_mul_of_nonneg_right hexp_up hfac_nn
    have h2 : s₀ * (u * (s₀ - 1) + 1 / 2) < 7 / 5 := by nlinarith [hs₀.1, hs₀.2]
    have h3 : (7 : ℝ) / 5 < 7 / 2 * (s₀ - 1) ^ 2 := by nlinarith [hs₀.1, hs₀.2]
    linarith
  · rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_mul, abs_of_nonneg hexp_nn]
    have hlin_abs : |(1 - u) * (s₀ - 1) - 1 / 2| ≤ 9 / 50 :=
      abs_le.mpr ⟨by nlinarith [hs₀.1, hs₀.2], by nlinarith [hs₀.1, hs₀.2]⟩
    have h1 : Real.exp (1 / 2 - u) * |(1 - u) * (s₀ - 1) - 1 / 2| ≤ s₀ * (9 / 50) :=
      mul_le_mul hexp_up hlin_abs (abs_nonneg _) (by linarith [hs₀.1])
    have h2 : s₀ * (9 / 50) < (3 : ℝ) / 4 * (s₀ - 1) ^ 2 := by nlinarith [hs₀.1, hs₀.2]
    linarith

/-- Unconditional positivity of the damped periodic Green's kernel on `[0, 1 / 2]²` for `p ≡ 2`,
`q ≡ 1 / 3`, `ρ₁ = 2` (`l = q / α ≡ 1`), together with explicit bounds `7 / 4 ≤ G_*`,
`G^* ≤ 7 / 2`, `M_G ≤ 3 / 4`, and `H2Condition (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) 2`. -/
theorem isPositivePeriodicGreen_and_h2Condition_damped_half :
    ODE.IsPositivePeriodicGreen (1 / 2) (fun _ ↦ (2 : ℝ))
        (fun _ ↦ (1 / 3 : ℝ) / transformExp 2) ∧
      H2Condition (1 / 2) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 / 3 : ℝ)) 2 := by
  have hl_eq : (fun _ : ℝ ↦ (1 / 3 : ℝ) / transformExp 2) = (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext _; rw [transformExp_def]; norm_num
  have hres1 : ODE.IsPeriodicNonresonant (1 / 2) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    isPeriodicNonresonant_const_two_one (by norm_num)
  have hG_bounds : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (7 : ℝ) / 4 ≤ ODE.periodicGreen (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) t s ∧
        ODE.periodicGreen (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) t s ≤ 7 / 2 := by
    intro t ht s hs
    rcases le_or_gt s t with hst | hts
    · rw [ODE.periodicGreen_of_le hst, ODE.periodicGreenLower_def]
      have hb := damped_half_green_bounds (c := 0) (t := t) (s := s)
        (by linarith) (by linarith [ht.2, hs.1])
      exact ⟨hb.1, hb.2.1⟩
    · rw [ODE.periodicGreen_of_lt hts, ODE.periodicGreenUpper_def]
      have hb := damped_half_green_bounds (c := 1 / 2) (t := t) (s := s)
        (by linarith [ht.1, hs.2]) (by linarith)
      exact ⟨hb.1, hb.2.1⟩
  have hpos1 : ODE.IsPositivePeriodicGreen (1 / 2) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    ⟨hres1, fun t ht s hs ↦ by linarith [(hG_bounds t ht s hs).1]⟩
  have hGmin_ge : (7 : ℝ) / 4 ≤ ODE.periodicGreenMin (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) := by
    rw [ODE.periodicGreenMin_def]
    refine le_csInf ⟨ODE.periodicGreen (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) 0 0, (0, 0),
      ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact (hG_bounds t ht s hs).1
  have hGmax_le : ODE.periodicGreenMax (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) ≤ 7 / 2 := by
    rw [ODE.periodicGreenMax_def]
    refine csSup_le ⟨ODE.periodicGreen (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) 0 0, (0, 0),
      ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact (hG_bounds t ht s hs).2
  have hMG_le : ODE.periodicGreenDtMax (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1) ≤ 3 / 4 := by
    rw [ODE.periodicGreenDtMax_def]
    refine max_le_iff.mpr ⟨?_, ?_⟩
    · refine csSup_le ⟨|ODE.periodicGreenDtLower (fun _ ↦ 2) (fun _ ↦ 1) (1 / 2) 0 0|, (0, 0),
        ⟨le_rfl, le_rfl, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨⟨t, s⟩, ⟨hs0, hst, htω⟩, rfl⟩
      dsimp only at hs0 hst htω ⊢
      rw [ODE.periodicGreenDtLower_def]
      exact (damped_half_green_bounds (c := 0) (t := t) (s := s)
        (by linarith) (by linarith)).2.2
    · refine csSup_le ⟨|ODE.periodicGreenDtUpper (fun _ ↦ 2) (fun _ ↦ 1) (1 / 2) 0 0|, (0, 0),
        ⟨le_rfl, le_rfl, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨⟨t, s⟩, ⟨ht0, hts, hsω⟩, rfl⟩
      dsimp only at ht0 hts hsω ⊢
      rw [ODE.periodicGreenDtUpper_def]
      exact (damped_half_green_bounds (c := 1 / 2) (t := t) (s := s)
        (by linarith) (by linarith)).2.2
  have hpos : ODE.IsPositivePeriodicGreen (1 / 2) (fun _ ↦ (2 : ℝ))
      (fun _ ↦ (1 / 3 : ℝ) / transformExp 2) := by
    rwa [hl_eq]
  refine ⟨hpos, ?_⟩
  rw [h2Condition_iff_div_cube (by norm_num) continuous_const continuous_const hpos, hl_eq]
  set Gmin := ODE.periodicGreenMin (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1)
  set Gmax := ODE.periodicGreenMax (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1)
  set MG := ODE.periodicGreenDtMax (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1)
  have hMG_ge : (1 : ℝ) / 2 ≤ MG :=
    ODE.one_half_le_periodicGreenDtMax (by norm_num) continuous_const continuous_const hres1
  have hGmin_le_Gmax : Gmin ≤ Gmax :=
    ODE.periodicGreenMin_le_periodicGreenMax (by norm_num) continuous_const continuous_const hres1
  have hGmin_pos : 0 < Gmin := by linarith
  have hα : 1 - transformExp 2 = 2 / 3 := by rw [transformExp_def]; norm_num
  rw [hα, div_lt_one (by positivity)]
  have hsq1 : (Gmax + MG) ^ 2 ≤ (7 / 2 + (3 : ℝ) / 4) ^ 2 := by nlinarith
  have hsq2 : MG ^ 2 ≤ ((3 : ℝ) / 4) ^ 2 := by nlinarith
  have hsq_gmin : ((7 : ℝ) / 4) ^ 2 ≤ Gmin ^ 2 := by nlinarith
  have hcube : ((7 : ℝ) / 4) ^ 3 ≤ Gmin ^ 3 := by
    calc ((7 : ℝ) / 4) ^ 3 = ((7 : ℝ) / 4) ^ 2 * (7 / 4) := by ring
      _ ≤ Gmin ^ 2 * Gmin := by nlinarith
      _ = Gmin ^ 3 := by ring
  nlinarith

/-- Unconditional non-vacuity check instantiating `isCompletelyContinuousOn_integralOp` on constant
damped parameters `ω = 1 / 2, p ≡ 2, q ≡ 1 / 3, b ≡ -1, c ≡ 1, e ≡ 10, ρ₁ = 2, ρ₂ = 1` over
`coneAnnulus K 1 2`. -/
theorem integralOp_isCompletelyContinuousOn_witness :
    IsCompletelyContinuousOn
      (integralOp (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 10) 2 1)
      (coneAnnulus
        (posPeriodicCone (1 / 2)
          (ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))
          (ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2)))
        1 2) :=
  isCompletelyContinuousOn_integralOp (by norm_num) zero_lt_one
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) isPositivePeriodicGreen_and_h2Condition_damped_half.1

/-- Unconditional end-to-end witness assembling Steps 1–4 (`exists_sol_of_coneAnnulus_bounds`,
`norm_integralOp_le_of_bound`, and `exists_outerRadius_of_sublinear`) for damped parameters
`ω = 1 / 2, p ≡ 2, q ≡ 1 / 3, b ≡ 0, c ≡ 1, e ≡ 10, ρ₁ = 2, ρ₂ = 1`. -/
theorem exists_sol_witness_of_bounds :
    ∃ r > (0 : ℝ), ∃ R > r, ∃ y ∈ coneAnnulus
        (posPeriodicCone (1 / 2)
          (ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))
          (ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) (fun _ ↦ (1 / 3 : ℝ) / transformExp 2))) r R,
      IsTransformedSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 1 y ∧
        IsSol (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 1 (fun t ↦ (y t) ^ transformExp 2) := by
  have ⟨hpos, hH2⟩ := isPositivePeriodicGreen_and_h2Condition_damped_half
  have hω : (0 : ℝ) < 1 / 2 := by norm_num
  let l : ℝ → ℝ := fun _ ↦ (1 / 3 : ℝ) / transformExp 2
  let Gmin : ℝ := ODE.periodicGreenMin (1 / 2) (fun _ ↦ 2) l
  let Gmax : ℝ := ODE.periodicGreenMax (1 / 2) (fun _ ↦ 2) l
  let σ : ℝ := ODE.periodicConeSigma (1 / 2) (fun _ ↦ 2) l
  let δ : ℝ := ODE.periodicConeDelta (1 / 2) (fun _ ↦ 2) l
  let K : Set (PeriodicC1 (1 / 2) ℝ) := posPeriodicCone (1 / 2) σ δ
  have hm := ODE.periodicGreenMin_pos hω.le continuous_const continuous_const hpos
  have hσ := ODE.periodicConeSigma_pos hω.le continuous_const continuous_const hpos
  have hδ := ODE.periodicConeDelta_pos hω.le continuous_const continuous_const hpos
  let r : ℝ := min 1 (((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ))
  have hr_pos : 0 < r := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hα : transformExp 2 = 1 / 3 := by rw [transformExp_def]; norm_num
  have h_exp1 : 1 - transformExp 2 - transformExp 2 * 1 = 1 / 3 := by rw [hα]; norm_num
  have h_exp2 : 1 - transformExp 2 = 2 / 3 := by rw [hα]; norm_num
  have hH2' : (2 / 3 : ℝ) * (Gmax + δ * Gmin) * δ ^ 2 * (1 / 2) / σ < 1 := by
    dsimp only [Gmax, Gmin, δ, σ, l]
    rw [h2Condition_iff, show (1 : ℝ) - transformExp 2 = 2 / 3 by rw [hα]; norm_num] at hH2
    exact hH2
  obtain ⟨R, hrR, hR_ineq⟩ := exists_outerRadius_of_sublinear hr_pos hH2'
    (A₁ := (Gmax + δ * Gmin) * (3 / 2)) (A₂ := (Gmax + δ * Gmin) * 15) (A₃ := 0)
    (θ₁ := 1 / 3) (θ₂ := 2 / 3) (by norm_num) (by norm_num)
  have hrhs_nn : ∀ y ∈ coneAnnulus K r R, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      0 ≤ rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y t := by
    intro y hy t _
    have hy_pos : 0 < y t :=
      pos_of_mem_posPeriodicCone_of_ne_zero hω hσ hy.1
        (ne_zero_of_mem_coneAnnulus hr_pos hy) t
    rw [rhsFun_apply, h_exp1, h_exp2, hα]
    have h1 : 0 ≤ (1 / (1 / 3 : ℝ)) * (y t) ^ (1 / 3 : ℝ) := by positivity
    have h2 : 0 ≤ (10 / (1 / 3 : ℝ)) * (y t) ^ (2 / 3 : ℝ) := by positivity
    have h3 : 0 ≤ (2 / 3 : ℝ) * ((y.derivFun t) ^ 2 / y t) := by positivity
    linarith
  have h_outer : ∀ y ∈ K, ‖y‖ = R →
      ‖integralOp (1 / 2) (fun _ ↦ 2) (fun _ ↦ 1 / 3) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10)
          2 1 y‖ ≤ ‖y‖ := by
    intro y hyK hyR
    have hR_pos : 0 < R := hr_pos.trans hrR
    let B : ℝ := 3 * R ^ (1 / 3 : ℝ) + 30 * R ^ (2 / 3 : ℝ) + (2 / 3 : ℝ) * (δ ^ 2 / σ) * R
    have hy_nn : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        0 ≤ rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y t := fun t ht ↦
      hrhs_nn y ⟨hyK, hyR.ge.trans' hrR.le, hyR.le⟩ t ht
    have hy_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y t ≤ B := by
      intro t _
      have hy_low : σ * R ≤ y t := by
        rw [← hyR]
        exact sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK t
      have hy_pos : 0 < y t := (mul_pos hσ hR_pos).trans_le hy_low
      have hy_up : y t ≤ R :=
        (le_abs_self (y t)).trans ((Real.norm_eq_abs _ ▸ y.norm_apply_le t).trans hyR.le)
      have hd_up : |y.derivFun t| ≤ δ * R := by
        have h1 := hyK.2 t
        nlinarith [hδ]
      have hpow1 : (y t) ^ (1 / 3 : ℝ) ≤ R ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_up (by norm_num)
      have hpow2 : (y t) ^ (2 / 3 : ℝ) ≤ R ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_up (by norm_num)
      have hsq : (y.derivFun t) ^ 2 / y t ≤ (δ ^ 2 / σ) * R := by
        have hnum : (y.derivFun t) ^ 2 ≤ (δ * R) ^ 2 := by
          rw [← sq_abs (y.derivFun t)]
          exact sq_le_sq' (by linarith [abs_nonneg (y.derivFun t), mul_nonneg hδ.le hR_pos.le])
            hd_up
        calc (y.derivFun t) ^ 2 / y t ≤ (δ * R) ^ 2 / (σ * R) :=
              div_le_div₀ (by positivity) hnum (mul_pos hσ hR_pos) hy_low
          _ = (δ ^ 2 / σ) * R := by field_simp [hR_pos.ne', hσ.ne']
      rw [rhsFun_apply, h_exp1, h_exp2, hα]
      dsimp [B]
      nlinarith
    have hB : (Gmax + δ * Gmin) * B * (1 / 2) ≤ ‖y‖ := by
      rw [hyR]
      calc (Gmax + δ * Gmin) * B * (1 / 2)
          = (Gmax + δ * Gmin) * (3 / 2) * R ^ (1 / 3 : ℝ) +
              (Gmax + δ * Gmin) * 15 * R ^ (2 / 3 : ℝ) +
              (2 / 3 : ℝ) * (Gmax + δ * Gmin) * δ ^ 2 * (1 / 2) / σ * R + 0 := by
            dsimp [B]; ring
        _ ≤ R := hR_ineq
    exact norm_integralOp_le_of_bound hω continuous_const (fun _ ↦ rfl) continuous_const
      (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
      continuous_const (fun _ ↦ rfl) hpos hyK hy_nn hy_le hB
  have h_inner : ∀ y ∈ K, ‖y‖ = r →
      r ≤ Gmin * ∫ s in (0 : ℝ)..(1 / 2), rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y s := by
    intro y hyK hyr
    have hy_low : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        3 * (σ * r) ^ (1 / 3 : ℝ) ≤ rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y s := by
      intro s _
      have hs_low : σ * r ≤ y s := by
        rw [← hyr]
        exact sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hyK s
      have hs_pos : 0 < y s := (mul_pos hσ hr_pos).trans_le hs_low
      have hpow1 : (σ * r) ^ (1 / 3 : ℝ) ≤ (y s) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hσ.le hr_pos.le) hs_low (by norm_num)
      have h2_nn : 0 ≤ (y s) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hs_pos.le _
      have h3_nn : 0 ≤ (y.derivFun s) ^ 2 / y s := div_nonneg (sq_nonneg _) hs_pos.le
      rw [rhsFun_apply, h_exp1, h_exp2, hα]
      nlinarith
    have hrhs_cont : Continuous (rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y) :=
      continuous_rhsFun_of_mem_posPeriodicCone hω hσ continuous_const continuous_const
        continuous_const hyK
    have hint_ge : (3 / 2 : ℝ) * (σ * r) ^ (1 / 3 : ℝ) ≤
        ∫ s in (0 : ℝ)..(1 / 2), rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y s := by
      calc (3 / 2 : ℝ) * (σ * r) ^ (1 / 3 : ℝ)
          = ∫ _ in (0 : ℝ)..(1 / 2), 3 * (σ * r) ^ (1 / 3 : ℝ) := by
            simp [intervalIntegral.integral_const]; ring
        _ ≤ ∫ s in (0 : ℝ)..(1 / 2), rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y s :=
            intervalIntegral.integral_mono_on hω.le
              (continuous_const.intervalIntegrable 0 (1 / 2))
              (hrhs_cont.intervalIntegrable 0 (1 / 2)) hy_low
    have hr_sub : r ^ (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ) := by
      have hr_le : r ≤ (((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := min_le_right _ _
      calc r ^ (2 / 3 : ℝ)
          ≤ (((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hr_pos.le hr_le (by norm_num)
        _ = (3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
              Real.rpow_one]
    have hr_mul : r ≤ ((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) * r ^ (1 / 3 : ℝ) := by
      calc r = r ^ (2 / 3 + 1 / 3 : ℝ) := by norm_num
        _ = r ^ (2 / 3 : ℝ) * r ^ (1 / 3 : ℝ) := Real.rpow_add hr_pos _ _
        _ ≤ ((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) * r ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hr_sub (Real.rpow_nonneg hr_pos.le _)
    calc r ≤ ((3 / 2 : ℝ) * Gmin * σ ^ (1 / 3 : ℝ)) * r ^ (1 / 3 : ℝ) := hr_mul
      _ = Gmin * ((3 / 2 : ℝ) * (σ ^ (1 / 3 : ℝ) * r ^ (1 / 3 : ℝ))) := by ring
      _ = Gmin * ((3 / 2 : ℝ) * (σ * r) ^ (1 / 3 : ℝ)) := by rw [← Real.mul_rpow hσ.le hr_pos.le]
      _ ≤ Gmin * ∫ s in (0 : ℝ)..(1 / 2),
            rhsFun (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 10) 2 1 y s :=
          mul_le_mul_of_nonneg_left hint_ge hm.le
  obtain ⟨y, hy_ann, hy_t, hy_s⟩ := exists_sol_of_coneAnnulus_bounds hω (by norm_num)
    hr_pos hrR continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)
    continuous_const (fun _ ↦ rfl) hpos hrhs_nn h_outer h_inner
  exact ⟨r, hr_pos, R, hrR, y, hy_ann, hy_t, hy_s⟩

end Papers.arxiv_2204_03908

end
