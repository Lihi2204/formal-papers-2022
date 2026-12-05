/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.PlanarOrbits
public import PaperLib.Analysis.ODE.Hill.FloquetMonodromy

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Derivative of the Period Map via Floquet Monodromy

Formalization of Lemma `\ref{teo1}` in Section 3 of Giovana Alves and Fábio Natali,
*Monotonicity of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$*
(`arXiv:2212.07561`), built in Lean under standard Lean axioms on top of
`Papers.«arxiv-2212.07561».PlanarOrbits` and `PaperLib.Analysis.ODE.Hill.FloquetMonodromy`.

For both the positive periodic family (`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`) and the
sign-changing periodic family (`k : ℕ`, `1 < k`, `Odd k`, `0 < B`), the derivative `p = φ'`
belongs to the kernel of the linearized Hill operator `ℒ = -∂_x² + 1 - k φ^{k - 1}`, and the
period map satisfies `∂L/∂B = -θ`, where `θ` is the Floquet monodromy shift of the normalized
companion solution `ȳ` satisfying `W(p, ȳ) ≡ 1` and `ȳ'(0) = 0`.

## Main declarations

* `floquetShift_neg_eq`, `normalizedFloquetSol_neg_eq`: invariance of the normalized Floquet
  monodromy shift under `p ↦ -p`.
* `isHillSol_deriv_posPeriodicProfile`, `hasDerivAt_posPeriodMap`,
  `deriv_posPeriodMap_eq_neg_floquetShift`: linearized kernel element and Lemma `\ref{teo1}`
  (`∂L/∂B = -θ`) for the positive periodic family.
* `isHillSol_deriv_signChangingPeriodicProfile`, `hasDerivAt_signChangingPeriodMap`,
  `deriv_signChangingPeriodMap_eq_neg_floquetShift`: linearized kernel element and Lemma
  `\ref{teo1}` (`∂L/∂B = -θ`) for the sign-changing periodic family.

## Source correspondence

* `monot-per-map3-ip.tex`, Section 3 (lines 279–363):
  linearized Hill operator `\label{operator}`, `\label{y}`, `\label{theta}`, and Lemma
  `\label{teo1}` (`\frac{\partial L}{\partial B} = -\theta`).

## Source note

In `monot-per-map3-ip.tex` (lines 355 and 362), the authors
dropped a minus sign when writing `\partial_B \varphi(0) = 1 / \varphi''(0)` and
`\bar{y} = -\partial_B \varphi`. Differentiating the energy identity `\mathcal{E}(\varphi, 0) = B`
with respect to `B` yields `-\varphi''(0) \partial_B \varphi(0) = 1`, giving
`\partial_B \varphi(0) = -1 / \varphi''(0)` and `\bar{y} = +\partial_B \varphi`. The two minus
signs cancel, so the target identity `\partial L / \partial B = -\theta` holds verbatim.
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

/-! ### 1. Floquet Monodromy Invariance under Sign Flip -/

private lemma periodic_neg {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (-f) L := fun x ↦ by
  simp [hper x]

private lemma contDiff_two_differentiable {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ u :=
  hu.differentiable (by decide)

private lemma contDiff_two_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := by
  have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := u)
  norm_num at h
  exact (h.mp hu).2

private lemma contDiff_two_differentiable_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (deriv u) :=
  (contDiff_two_deriv hu).differentiable one_ne_zero

private lemma isHillSol_differentiable {Q u : ℝ → ℝ} (hu : IsHillSol Q u) :
    Differentiable ℝ u :=
  contDiff_two_differentiable (isHillSol_iff Q u |>.mp hu).1

private lemma normalizedFloquetSol_init_eq {L : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    let yBar := normalizedFloquetSol hQ hp hp_ne hp0
    yBar 0 = -(deriv p 0)⁻¹ ∧ deriv yBar 0 = 0 := by
  intro yBar
  have hyBar : IsHillSol Q yBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hW : hillWronskian p yBar 0 ≠ 0 := by
    rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
  have hdp0 : deriv p 0 ≠ 0 := deriv_zero_ne_zero_of_isHillSol hQ hp hp_ne hp0
  have hy0 : yBar 0 = -(deriv p 0)⁻¹ := by
    have hW0 := hillWronskian_normalizedFloquetSol hQ hp hp_ne hp0 0
    rw [hillWronskian_apply] at hW0
    change p 0 * deriv yBar 0 - deriv p 0 * yBar 0 = 1 at hW0
    rw [hp0, zero_mul, zero_sub] at hW0
    have hmul : deriv p 0 * (-yBar 0) = 1 := by linarith
    linarith [eq_inv_of_mul_eq_one_right hmul]
  have hdy0 : deriv yBar 0 = 0 := by
    set θ := floquetShift hL hQ hperQ hp hperp hp_ne hyBar hW
    have hspec : (fun x ↦ yBar (x + L)) = fun x ↦ yBar x + θ * p x :=
      funext (floquetShift_spec hL hQ hperQ hp hperp hp_ne hyBar hW)
    have hd := congrFun (congrArg deriv hspec) 0
    have hdL : deriv (fun x ↦ yBar (x + L)) 0 = deriv yBar L := by
      rw [deriv_comp_add_const, zero_add]
    have hdR : deriv (fun x ↦ yBar x + θ * p x) 0 = deriv yBar 0 + θ * deriv p 0 := by
      have h1 := (isHillSol_differentiable hyBar 0).hasDerivAt
      have h2 := ((isHillSol_differentiable hp 0).hasDerivAt).const_mul θ
      exact (h1.add h2).deriv
    rw [hdL, hdR] at hd
    have hpeq := (normalizedFloquetSol_period_eq hL hQ hperQ hp hperp hp_ne hp0).2
    have hθ : θ = deriv yBar L / deriv p 0 := hpeq
    rw [hθ, div_mul_cancel₀ _ hdp0] at hd
    linarith
  exact ⟨hy0, hdy0⟩

/-- Negating the periodic kernel element `p ↦ -p` negates the normalized Floquet companion
solution `normalizedFloquetSol`. -/
theorem normalizedFloquetSol_neg_eq {L : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    normalizedFloquetSol hQ hp.neg (neg_ne_zero.mpr hp_ne) (by simp [hp0]) =
      -normalizedFloquetSol hQ hp hp_ne hp0 := by
  let hnp_ne : -p ≠ 0 := neg_ne_zero.mpr hp_ne
  let hnp0 : (-p) 0 = 0 := by simp [hp0]
  let yBar := normalizedFloquetSol hQ hp hp_ne hp0
  let yBarNeg := normalizedFloquetSol hQ hp.neg hnp_ne hnp0
  have hyBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hyBarNeg := normalizedFloquetSol_isHillSol hQ hp.neg hnp_ne hnp0
  have hinit := normalizedFloquetSol_init_eq hL hQ hperQ hp hperp hp_ne hp0
  have hinitNeg := normalizedFloquetSol_init_eq hL hQ hperQ hp.neg (periodic_neg hperp)
    hnp_ne hnp0
  have hdp_neg : deriv (-p) 0 = -deriv p 0 := by
    change deriv (fun x ↦ -p x) 0 = -deriv p 0
    exact deriv.neg
  have h0 : yBarNeg 0 = (-yBar) 0 := by
    rw [show yBarNeg 0 = -(deriv (-p) 0)⁻¹ from hinitNeg.1, hdp_neg, inv_neg, neg_neg]
    rw [Pi.neg_apply, show yBar 0 = -(deriv p 0)⁻¹ from hinit.1, neg_neg]
  have hd0 : deriv yBarNeg 0 = deriv (-yBar) 0 := by
    have hd_neg : deriv (-yBar) 0 = -deriv yBar 0 := by
      change deriv (fun x ↦ -yBar x) 0 = -deriv yBar 0
      exact deriv.neg
    rw [show deriv yBarNeg 0 = 0 from hinitNeg.2, hd_neg,
      show deriv yBar 0 = 0 from hinit.2, neg_zero]
  exact hyBarNeg.eq_of_init_eq hQ hyBar.neg h0 hd0

/-- The normalized Floquet monodromy shift `θ` is invariant under replacing `p` with `-p`. -/
theorem floquetShift_neg_eq {L : ℝ} {Q p : ℝ → ℝ}
    (hL : 0 < L) (hQ : Continuous Q) (hperQ : Function.Periodic Q L)
    (hp : IsHillSol Q p) (hperp : Function.Periodic p L)
    (hp_ne : p ≠ 0) (hp0 : p 0 = 0) :
    let hnp_ne : -p ≠ 0 := neg_ne_zero.mpr hp_ne
    let hnp0 : (-p) 0 = 0 := by simp [hp0]
    let hperp_neg : Function.Periodic (-p) L := fun x ↦ by simp [hperp x]
    floquetShift hL hQ hperQ hp.neg hperp_neg hnp_ne
        (normalizedFloquetSol_isHillSol hQ hp.neg hnp_ne hnp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) =
      floquetShift hL hQ hperQ hp hperp hp_ne
        (normalizedFloquetSol_isHillSol hQ hp hp_ne hp0)
        (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero) := by
  intro hnp_ne hnp0 hperp_neg
  let yBar := normalizedFloquetSol hQ hp hp_ne hp0
  have hyBar := normalizedFloquetSol_isHillSol hQ hp hp_ne hp0
  have hW : hillWronskian p yBar 0 ≠ 0 := by
    rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero
  refine floquetShift_unique hL hQ hperQ hp.neg hperp_neg hnp_ne
    (normalizedFloquetSol_isHillSol hQ hp.neg hnp_ne hnp0) _ fun x ↦ ?_
  rw [normalizedFloquetSol_neg_eq hL hQ hperQ hp hperp hp_ne hp0]
  simp only [Pi.neg_apply, floquetShift_spec hL hQ hperQ hp hperp hp_ne hyBar hW]
  ring

/-! ### 2. Smooth Compactly-Supported ODE Flow and Implicit-Function Period Derivative -/

private noncomputable def intervalBump (a₀ a₁ b₁ b₀ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a₀) / (a₁ - a₀)) *
    Real.smoothTransition ((b₀ - x) / (b₀ - b₁))

private lemma contDiff_intervalBump (a₀ a₁ b₁ b₀ : ℝ) :
    ContDiff ℝ ∞ (intervalBump a₀ a₁ b₁ b₀) := by
  unfold intervalBump
  exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))

private lemma intervalBump_eq_one {a₀ a₁ b₁ b₀ x : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀)
    (hx : x ∈ Icc a₁ b₁) : intervalBump a₀ a₁ b₁ b₀ x = 1 := by
  have h1 : 1 ≤ (x - a₀) / (a₁ - a₀) :=
    (one_le_div (sub_pos.mpr ha)).mpr (sub_le_sub_right hx.1 a₀)
  have h2 : 1 ≤ (b₀ - x) / (b₀ - b₁) :=
    (one_le_div (sub_pos.mpr hb)).mpr (sub_le_sub_left hx.2 b₀)
  simp only [intervalBump, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma intervalBump_eq_zero_left {a₀ a₁ b₁ b₀ x : ℝ} (ha : a₀ < a₁) (hx : x ≤ a₀) :
    intervalBump a₀ a₁ b₁ b₀ x = 0 := by
  have h1 : (x - a₀) / (a₁ - a₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr ha.le)
  simp only [intervalBump, Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma intervalBump_eq_zero_right {a₀ a₁ b₁ b₀ x : ℝ} (hb : b₁ < b₀) (hx : b₀ ≤ x) :
    intervalBump a₀ a₁ b₁ b₀ x = 0 := by
  have h2 : (b₀ - x) / (b₀ - b₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hb.le)
  simp only [intervalBump, Real.smoothTransition.zero_of_nonpos h2, mul_zero]

private noncomputable def cutoffField (y₁ y_a y_b y₂ ξ_a ξ_max : ℝ) (F : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let χ := intervalBump y₁ y_a y_b y₂ p.1 * intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max p.2
  (χ * p.2, χ * F p.1)

private lemma contDiff_cutoffField {y_min y₁ y_a y_b y₂ y_max ξ_a ξ_max : ℝ}
    (hy0 : y_min < y₁) (hy1 : y₁ < y_a) (hy3 : y_b < y₂) (hy4 : y₂ < y_max)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioo y_min y_max)) :
    ContDiff ℝ ∞ (cutoffField y₁ y_a y_b y₂ ξ_a ξ_max F) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hχ : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      intervalBump y₁ y_a y_b y₂ q.1 * intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max q.2) :=
    ((contDiff_intervalBump y₁ y_a y_b y₂).comp contDiff_fst).mul
      ((contDiff_intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max).comp contDiff_snd)
  have hV1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
      (intervalBump y₁ y_a y_b y₂ q.1 *
        intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max q.2) * q.2) p :=
    (hχ.contDiffAt).mul contDiffAt_snd
  have hV2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦
      (intervalBump y₁ y_a y_b y₂ q.1 *
        intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max q.2) * F q.1) p := by
    rcases lt_or_ge p.1 y₁ with hlt | hge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen ((Prod.fst ⁻¹' Iio y₁) : Set (ℝ × ℝ)) :=
        isOpen_Iio.preimage continuous_fst
      filter_upwards [hopen.mem_nhds hlt] with q hq
      rw [intervalBump_eq_zero_left hy1 (le_of_lt hq), zero_mul, zero_mul]
    · rcases lt_or_ge y₂ p.1 with hgt | hle
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have hopen : IsOpen ((Prod.fst ⁻¹' Ioi y₂) : Set (ℝ × ℝ)) :=
          isOpen_Ioi.preimage continuous_fst
        filter_upwards [hopen.mem_nhds hgt] with q hq
        rw [intervalBump_eq_zero_right hy3 (le_of_lt hq), zero_mul, zero_mul]
      · have hp_mem : p.1 ∈ Ioo y_min y_max := ⟨hy0.trans_le hge, hle.trans_lt hy4⟩
        have hF_at : ContDiffAt ℝ ∞ F p.1 := hF.contDiffAt (isOpen_Ioo.mem_nhds hp_mem)
        exact (hχ.contDiffAt).mul (hF_at.comp p contDiffAt_fst)
  exact hV1.prodMk hV2

private lemma hasCompactSupport_cutoffField {y₁ y_a y_b y₂ ξ_a ξ_max : ℝ}
    (hy1 : y₁ < y_a) (hy3 : y_b < y₂) (hξ2 : ξ_a < ξ_max) (F : ℝ → ℝ) :
    HasCompactSupport (cutoffField y₁ y_a y_b y₂ ξ_a ξ_max F) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc y₁ y₂ ×ˢ Icc (-ξ_max) ξ_max))
    (Function.support_subset_iff'.mpr fun p hp ↦ ?_)
  dsimp only [cutoffField]
  have hχ0 : intervalBump y₁ y_a y_b y₂ p.1 *
      intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max p.2 = 0 := by
    by_cases hp1 : p.1 ∈ Icc y₁ y₂
    · have hp2 : p.2 ∉ Icc (-ξ_max) ξ_max := fun h ↦ hp ⟨hp1, h⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hp2
      rcases hp2 with h | h
      · rw [intervalBump_eq_zero_left (by linarith) h.le, mul_zero]
      · rw [intervalBump_eq_zero_right (by linarith) h.le, mul_zero]
    · rw [mem_Icc, not_and_or, not_le, not_le] at hp1
      rcases hp1 with h | h
      · rw [intervalBump_eq_zero_left hy1 h.le, zero_mul]
      · rw [intervalBump_eq_zero_right hy3 h.le, zero_mul]
  simp [hχ0]

private lemma cutoffField_eqOn {y₁ y_a y_b y₂ ξ_a ξ_max : ℝ}
    (hy1 : y₁ < y_a) (hy3 : y_b < y₂) (hξ2 : ξ_a < ξ_max) (F : ℝ → ℝ) :
    EqOn (cutoffField y₁ y_a y_b y₂ ξ_a ξ_max F) (fun p ↦ (p.2, F p.1))
      (Icc y_a y_b ×ˢ Icc (-ξ_a) ξ_a) := by
  intro p hp
  have h1 : intervalBump y₁ y_a y_b y₂ p.1 = 1 :=
    intervalBump_eq_one hy1 hy3 hp.1
  have h2 : intervalBump (-ξ_max) (-ξ_a) ξ_a ξ_max p.2 = 1 :=
    intervalBump_eq_one (by linarith) hξ2 hp.2
  simp [cutoffField, h1, h2]

private lemma contDiffAt_of_hasDerivAt_open {J : Set ℝ} (hJ : IsOpen J)
    {b b' : ℝ → ℝ} (hb : ∀ B ∈ J, HasDerivAt b (b' B) B) (hb' : ContinuousOn b' J)
    {B₀ : ℝ} (hB₀ : B₀ ∈ J) : ContDiffAt ℝ 1 b B₀ := by
  have hdiff : DifferentiableOn ℝ b J :=
    fun B hB ↦ (hb B hB).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (derivWithin b J) J := by
    refine hb'.congr fun B hB ↦ ?_
    rw [derivWithin_of_isOpen hJ hB, (hb B hB).deriv]
  have hcd : ContDiffOn ℝ 1 b J :=
    (contDiffOn_one_iff_derivWithin hJ.uniqueDiffOn).mpr ⟨hdiff, hc⟩
  exact hcd.contDiffAt (hJ.mem_nhds hB₀)

private lemma globalSolution_eq_orbit {V : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) {F : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hV_eq : EqOn V (fun p ↦ (p.2, F p.1)) S)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hode : ∀ x : ℝ, deriv (deriv u) x = F (u x))
    (hmem : ∀ x : ℝ, (u x, deriv u x) ∈ S) (x : ℝ) :
    globalSolution V hV_lip (u 0, deriv u 0) x = (u x, deriv u x) := by
  have hu_diff : Differentiable ℝ u := contDiff_two_differentiable hu
  have hdu_diff : Differentiable ℝ (deriv u) := contDiff_two_differentiable_deriv hu
  let γ : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hγ : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t := fun t ↦ by
    have h1 := (hu_diff t).hasDerivAt
    have h2 := (hdu_diff t).hasDerivAt
    rw [hode t] at h2
    have h12 : HasDerivAt γ (deriv u t, F (u t)) t := h1.prodMk h2
    rwa [← show V (γ t) = (deriv u t, F (u t)) from hV_eq (hmem t)] at h12
  have heq := eq_globalSolution V hV_lip hγ
  exact (congrFun heq x).symm

private lemma fderiv_globalSolution_time {V : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V)
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2))
    (q : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ globalSolution V hV_lip q.1 q.2) q ((0 : ℝ × ℝ), (1 : ℝ)) =
      V (globalSolution V hV_lip q.1 q.2) := by
  let f : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun r ↦ globalSolution V hV_lip r.1 r.2
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hι : HasDerivAt (fun s : ℝ ↦ (q.1, s)) ((0 : ℝ × ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hcomp : HasDerivAt (fun s : ℝ ↦ globalSolution V hV_lip q.1 s)
      (fderiv ℝ f (q.1, q.2) ((0 : ℝ × ℝ), (1 : ℝ))) q.2 :=
    (hf_diff (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2 hι
  have hode := hasDerivAt_globalSolution V hV_lip q.1 q.2
  exact hcomp.unique hode

private lemma fderiv_cutoffField_mem {V : (ℝ × ℝ) → (ℝ × ℝ)} {F F' : ℝ → ℝ}
    {y_a y_b ξ_a : ℝ} (hV_eq : EqOn V (fun p ↦ (p.2, F p.1)) (Icc y_a y_b ×ˢ Icc (-ξ_a) ξ_a))
    {y₀ ξ₀ : ℝ} (hy₀ : y₀ ∈ Ioo y_a y_b) (hξ₀ : ξ₀ ∈ Ioo (-ξ_a) ξ_a)
    (hF : HasDerivAt F (F' y₀) y₀) (v : ℝ × ℝ) :
    fderiv ℝ V (y₀, ξ₀) v = (v.2, F' y₀ * v.1) := by
  have hopen : IsOpen (Ioo y_a y_b ×ˢ Ioo (-ξ_a) ξ_a) := isOpen_Ioo.prod isOpen_Ioo
  have hmem : (y₀, ξ₀) ∈ Ioo y_a y_b ×ˢ Ioo (-ξ_a) ξ_a := ⟨hy₀, hξ₀⟩
  have hev : V =ᶠ[𝓝 (y₀, ξ₀)] fun p : ℝ × ℝ ↦ (p.2, F p.1) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact hV_eq ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.2, F p.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (F' y₀ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (y₀, ξ₀) :=
    hasFDerivAt_snd.prodMk (hF.comp_hasFDerivAt (y₀, ξ₀) hasFDerivAt_fst)
  have hdV := hd.congr_of_eventuallyEq hev
  rw [hdV.fderiv]
  simp [smul_eq_mul]

private lemma variational_isHillSol {V : (ℝ × ℝ) → (ℝ × ℝ)} {K : ℝ≥0}
    (hV_lip : LipschitzWith K V) (hV_smooth : ContDiff ℝ ∞ V)
    {F F' : ℝ → ℝ} {y_a y_b ξ_a : ℝ}
    (hV_eq : EqOn V (fun p ↦ (p.2, F p.1)) (Icc y_a y_b ×ˢ Icc (-ξ_a) ξ_a))
    (hF_deriv : ∀ y ∈ Ioo y_a y_b, HasDerivAt F (F' y) y)
    {u : ℝ → ℝ} (hu_c2 : ContDiff ℝ 2 u) (hode : ∀ x : ℝ, deriv (deriv u) x = F (u x))
    (hmem : ∀ x : ℝ, u x ∈ Ioo y_a y_b ∧ deriv u x ∈ Ioo (-ξ_a) ξ_a)
    {Q : ℝ → ℝ} (hQ_eq : ∀ x : ℝ, Q x = F' (u x)) (hQ_cont : Continuous Q)
    (d : ℝ × ℝ) :
    let f : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ globalSolution V hV_lip q.1 q.2
    let p₀ : ℝ × ℝ := (u 0, deriv u 0)
    let W_vec : ℝ → ℝ × ℝ := fun x ↦ fderiv ℝ f (p₀, x) (d, 0)
    let w : ℝ → ℝ := fun x ↦ (W_vec x).1
    IsHillSol Q w ∧ w 0 = d.1 ∧ deriv w 0 = d.2 ∧
      ∀ x : ℝ, deriv w x = (W_vec x).2 := by
  intro f p₀ W_vec w
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_globalSolution (n := ⊤) V hV_lip (by simpa using hV_smooth)
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hV_diff : Differentiable ℝ V := hV_smooth.differentiable (by simp)
  have hdf_smooth : ContDiff ℝ ∞ (fderiv ℝ f) :=
    hf_smooth.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hdf_diff : Differentiable ℝ (fderiv ℝ f) := hdf_smooth.differentiable (by simp)
  have hW_vec_deriv : ∀ x : ℝ, HasDerivAt W_vec (fderiv ℝ V (f (p₀, x)) (W_vec x)) x := by
    intro x
    have hι : HasDerivAt (fun t : ℝ ↦ (p₀, t)) ((0 : ℝ × ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x p₀).prodMk (hasDerivAt_id x)
    have hd1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (p₀, t))
        (fderiv ℝ (fderiv ℝ f) (p₀, x) ((0 : ℝ × ℝ), (1 : ℝ))) x :=
      (hdf_diff (p₀, x)).hasFDerivAt.comp_hasDerivAt x hι
    have hdW : HasDerivAt W_vec
        ((fderiv ℝ (fderiv ℝ f) (p₀, x) ((0 : ℝ × ℝ), (1 : ℝ))) (d, 0)) x :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (d, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x hd1
    have hsymm : IsSymmSndFDerivAt ℝ f (p₀, x) :=
      (hf_smooth.contDiffAt (x := (p₀, x))).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ ∞)
    have hsymm_eq : (fderiv ℝ (fderiv ℝ f) (p₀, x) ((0 : ℝ × ℝ), (1 : ℝ))) (d, (0 : ℝ)) =
        (fderiv ℝ (fderiv ℝ f) (p₀, x) (d, (0 : ℝ))) ((0 : ℝ × ℝ), (1 : ℝ)) :=
      hsymm ((0 : ℝ × ℝ), (1 : ℝ)) (d, (0 : ℝ))
    let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ f q ((0 : ℝ × ℝ), (1 : ℝ))
    have hg_eq : g = fun q ↦ V (f q) := funext (fderiv_globalSolution_time hV_lip hf_smooth)
    have hg1 : HasFDerivAt g
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ × ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) (p₀, x))) (p₀, x) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ × ℝ), (1 : ℝ))).hasFDerivAt.comp (p₀, x)
        (hdf_diff (p₀, x)).hasFDerivAt
    have hg2 : HasFDerivAt g ((fderiv ℝ V (f (p₀, x))).comp (fderiv ℝ f (p₀, x))) (p₀, x) := by
      rw [hg_eq]
      exact (hV_diff (f (p₀, x))).hasFDerivAt.comp (p₀, x) (hf_diff (p₀, x)).hasFDerivAt
    have hge := congrArg (fun T ↦ T (d, (0 : ℝ))) (hg1.unique hg2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hge
    rwa [hsymm_eq, hge] at hdW
  have hforbit : ∀ x : ℝ, f (p₀, x) = (u x, deriv u x) := fun x ↦
    globalSolution_eq_orbit hV_lip hV_eq hu_c2 hode
      (fun t ↦ ⟨Ioo_subset_Icc_self (hmem t).1, Ioo_subset_Icc_self (hmem t).2⟩) x
  let v : ℝ → ℝ := fun x ↦ (W_vec x).2
  have hfV : ∀ x : ℝ,
      fderiv ℝ V (f (p₀, x)) (W_vec x) = ((W_vec x).2, Q x * (W_vec x).1) := fun x ↦ by
    rw [hforbit x, hQ_eq x]
    exact fderiv_cutoffField_mem hV_eq (hmem x).1 (hmem x).2 (hF_deriv (u x) (hmem x).1) _
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (v x) x := fun x ↦ by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x (hW_vec_deriv x)
    simp only [Function.comp_def, ContinuousLinearMap.coe_fst', hfV x] at h
    exact h
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (Q x * w x) x := fun x ↦ by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x (hW_vec_deriv x)
    simp only [Function.comp_def, ContinuousLinearMap.coe_snd', hfV x] at h
    exact h
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦
    (hw_deriv x).differentiableAt.continuousAt
  have hdv_eq : deriv v = fun x ↦ Q x * w x := funext fun x ↦ (hv_deriv x).deriv
  have hdw_eq : deriv w = v := funext fun x ↦ (hw_deriv x).deriv
  have hw_c2 : ContDiff ℝ 2 w := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hw_deriv x).differentiableAt, by simp, ?_⟩
    rw [hdw_eq, show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hv_deriv x).differentiableAt, by simp, ?_⟩
    rw [contDiff_zero, hdv_eq]
    exact hQ_cont.mul hw_cont
  have hw_sol : IsHillSol Q w := by
    rw [isHillSol_iff]
    refine ⟨hw_c2, fun x ↦ ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdw_eq,
      (hv_deriv x).deriv]
    ring
  have hinit : W_vec 0 = d := by
    have hzero : (fun p : ℝ × ℝ ↦ f (p, (0 : ℝ))) = id :=
      funext fun p ↦ globalSolution_zero V hV_lip p
    have hd_id : HasFDerivAt (fun p : ℝ × ℝ ↦ f (p, (0 : ℝ)))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p₀ := by
      rw [hzero]; exact hasFDerivAt_id p₀
    have hcomp := (hf_diff (p₀, (0 : ℝ))).hasFDerivAt.comp p₀
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ (0 : ℝ))
    have hd_comp : HasFDerivAt (fun p : ℝ × ℝ ↦ f (p, (0 : ℝ)))
        ((fderiv ℝ f (p₀, (0 : ℝ))).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) p₀ :=
      hcomp
    have huniq := congrArg (fun T ↦ T d) (hd_comp.unique hd_id)
    simpa [W_vec] using huniq
  refine ⟨hw_sol, ?_, ?_, fun x ↦ (hw_deriv x).deriv⟩
  · change (W_vec 0).1 = d.1; rw [hinit]
  · rw [hdw_eq]; change (W_vec 0).2 = d.2; rw [hinit]

private theorem hasDerivAt_periodMap_of_planar_family
    {J : Set ℝ} (hJ : IsOpen J) {B₀ : ℝ} (hB₀ : B₀ ∈ J)
    {b b' L : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {F F' : ℝ → ℝ}
    {y_min y_a y_b y_max ξ_a ξ_max : ℝ}
    (hy₁ : y_min < y_a) (hy₃ : y_b < y_max) (hξ₂ : ξ_a < ξ_max)
    (hF_smooth : ContDiffOn ℝ ∞ F (Ioo y_min y_max))
    (hF_deriv : ∀ y ∈ Ioo y_min y_max, HasDerivAt F (F' y) y)
    (hb_deriv : ∀ B ∈ J, HasDerivAt b (b' B) B)
    (hb'_cont : ContinuousOn b' J)
    (hL_cont : ContinuousAt L B₀)
    (hφ_c2 : ∀ B ∈ J, ContDiff ℝ 2 (φ B))
    (hφ_ode : ∀ B ∈ J, ∀ x : ℝ, deriv (deriv (φ B)) x = F (φ B x))
    (hφ_init : ∀ B ∈ J, φ B 0 = b B ∧ deriv (φ B) 0 = 0)
    (hφ_L : ∀ B ∈ J, deriv (φ B) (L B) = 0)
    (hφ_dd_ne : deriv (deriv (φ B₀)) 0 ≠ 0)
    (hφ_dd_per : deriv (deriv (φ B₀)) (L B₀) = deriv (deriv (φ B₀)) 0)
    (hU₀ : ∃ U₀ ∈ 𝓝 B₀, U₀ ⊆ J ∧
      ∀ B ∈ U₀, ∀ x : ℝ, φ B x ∈ Ioo y_a y_b ∧ deriv (φ B) x ∈ Ioo (-ξ_a) ξ_a)
    {Q : ℝ → ℝ} (hQ_eq : ∀ x : ℝ, Q x = F' (φ B₀ x))
    (hQ_cont : Continuous Q)
    {yBar : ℝ → ℝ} (hyBar_sol : IsHillSol Q yBar)
    (hyBar_init : yBar 0 = -(deriv (deriv (φ B₀)) 0)⁻¹ ∧ deriv yBar 0 = 0)
    (hb'_init : b' B₀ = -(deriv (deriv (φ B₀)) 0)⁻¹) :
    HasDerivAt L (-(deriv yBar (L B₀) / deriv (deriv (φ B₀)) 0)) B₀ := by
  let y₁ := (y_min + y_a) / 2
  let y₂ := (y_b + y_max) / 2
  have hy01 : y_min < y₁ := by dsimp [y₁]; linarith
  have hy1a : y₁ < y_a := by dsimp [y₁]; linarith
  have hyb2 : y_b < y₂ := by dsimp [y₂]; linarith
  have hy2m : y₂ < y_max := by dsimp [y₂]; linarith
  let V := cutoffField y₁ y_a y_b y₂ ξ_a ξ_max F
  have hV_smooth : ContDiff ℝ ∞ V :=
    contDiff_cutoffField hy01 hy1a hyb2 hy2m hF_smooth
  have hV_comp : HasCompactSupport V :=
    hasCompactSupport_cutoffField hy1a hyb2 hξ₂ F
  obtain ⟨K, hV_lip⟩ := hV_smooth.lipschitzWith_of_hasCompactSupport hV_comp (by simp)
  have hV_eq : EqOn V (fun p ↦ (p.2, F p.1)) (Icc y_a y_b ×ˢ Icc (-ξ_a) ξ_a) :=
    cutoffField_eqOn hy1a hyb2 hξ₂ F
  let f : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ globalSolution V hV_lip q.1 q.2
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_globalSolution (n := ⊤) V hV_lip (by simpa using hV_smooth)
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  obtain ⟨U₀, hU₀_nhds, hU₀_sub, hU₀_mem⟩ := hU₀
  have hU₀_eq : ∀ B ∈ U₀, ∀ x : ℝ, f ((b B, 0), x) = (φ B x, deriv (φ B) x) := fun B hB x ↦ by
    have hB_J := hU₀_sub hB
    have hinit := hφ_init B hB_J
    have hmem' : ∀ t : ℝ, (φ B t, deriv (φ B) t) ∈ Icc y_a y_b ×ˢ Icc (-ξ_a) ξ_a := fun t ↦
      ⟨Ioo_subset_Icc_self (hU₀_mem B hB t).1, Ioo_subset_Icc_self (hU₀_mem B hB t).2⟩
    have horb := globalSolution_eq_orbit hV_lip hV_eq (hφ_c2 B hB_J) (hφ_ode B hB_J) hmem' x
    rwa [hinit.1, hinit.2] at horb
  have hB₀_U₀ : B₀ ∈ U₀ := mem_of_mem_nhds hU₀_nhds
  have hF_deriv_ab : ∀ y ∈ Ioo y_a y_b, HasDerivAt F (F' y) y :=
    fun y hy ↦ hF_deriv y ⟨hy₁.trans hy.1, hy.2.trans hy₃⟩
  let d : ℝ × ℝ := (b' B₀, 0)
  let p₀ : ℝ × ℝ := (b B₀, 0)
  have hp₀_eq : p₀ = (φ B₀ 0, deriv (φ B₀) 0) := by
    rw [(hφ_init B₀ hB₀).1, (hφ_init B₀ hB₀).2]
  have hvar := variational_isHillSol hV_lip hV_smooth hV_eq hF_deriv_ab
    (hφ_c2 B₀ hB₀) (hφ_ode B₀ hB₀) (hU₀_mem B₀ hB₀_U₀) hQ_eq hQ_cont d
  dsimp only at hvar
  rw [← hp₀_eq] at hvar
  set W_vec : ℝ → ℝ × ℝ := fun x ↦ fderiv ℝ f (p₀, x) (d, 0)
  set w : ℝ → ℝ := fun x ↦ (W_vec x).1
  have hw_eq_yBar : w = yBar :=
    hvar.1.eq_of_init_eq hQ_cont hyBar_sol
      (hvar.2.1.trans (hb'_init.trans hyBar_init.1.symm))
      (hvar.2.2.1.trans hyBar_init.2.symm)
  let L₀ := L B₀
  let G : ℝ × ℝ → ℝ := fun q ↦ (f ((b q.1, 0), q.2)).2
  have hb_c1 : ContDiffAt ℝ 1 b B₀ :=
    contDiffAt_of_hasDerivAt_open hJ hb_deriv hb'_cont hB₀
  have hG_c1 : ContDiffAt ℝ 1 G (B₀, L₀) := by
    have hmap : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ((b q.1, (0 : ℝ)), q.2)) (B₀, L₀) :=
      ((hb_c1.comp (B₀, L₀) contDiffAt_fst).prodMk contDiffAt_const).prodMk contDiffAt_snd
    have hf1 : ContDiff ℝ 1 f := hf_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hf_comp : ContDiffAt ℝ 1 (f ∘ fun q : ℝ × ℝ ↦ ((b q.1, (0 : ℝ)), q.2)) (B₀, L₀) :=
      (hf1.contDiffAt (x := (p₀, L₀))).comp (B₀, L₀) hmap
    exact contDiffAt_snd.comp (B₀, L₀) hf_comp
  have hG_diff : DifferentiableAt ℝ G (B₀, L₀) := hG_c1.differentiableAt one_ne_zero
  have hG_B : HasDerivAt (fun B ↦ G (B, L₀)) (deriv yBar L₀) B₀ := by
    have hmap : HasDerivAt (fun B ↦ ((b B, (0 : ℝ)), L₀)) (d, (0 : ℝ)) B₀ :=
      ((hb_deriv B₀ hB₀).prodMk (hasDerivAt_const B₀ (0 : ℝ))).prodMk (hasDerivAt_const B₀ L₀)
    have hf_d := (hf_diff (p₀, L₀)).hasFDerivAt.comp_hasDerivAt B₀ hmap
    have hG_d := hasFDerivAt_snd.comp_hasDerivAt B₀ hf_d
    have hdv : (W_vec L₀).2 = deriv yBar L₀ := by
      rw [← hvar.2.2.2 L₀, hw_eq_yBar]
    simpa [G, Function.comp_def, W_vec, hdv] using hG_d
  have hG_B_eq : fderiv ℝ G (B₀, L₀) ((1 : ℝ), (0 : ℝ)) = deriv yBar L₀ := by
    let h1 := hG_diff.hasFDerivAt.comp_hasDerivAt B₀
      ((hasDerivAt_id' B₀).prodMk (hasDerivAt_const B₀ L₀))
    exact h1.unique hG_B
  have hG_L_fun : (fun ℓ : ℝ ↦ G (B₀, ℓ)) = deriv (φ B₀) := funext fun ℓ ↦ by
    dsimp [G]; rw [hU₀_eq B₀ hB₀_U₀ ℓ]
  have hG_L : HasDerivAt (fun ℓ ↦ G (B₀, ℓ)) (deriv (deriv (φ B₀)) 0) L₀ := by
    rw [hG_L_fun, ← hφ_dd_per]
    exact (contDiff_two_differentiable_deriv (hφ_c2 B₀ hB₀) L₀).hasDerivAt
  have hG_L_eq : fderiv ℝ G (B₀, L₀) ((0 : ℝ), (1 : ℝ)) = deriv (deriv (φ B₀)) 0 := by
    let h1 := hG_diff.hasFDerivAt.comp_hasDerivAt L₀
      ((hasDerivAt_const L₀ B₀).prodMk (hasDerivAt_id' L₀))
    exact h1.unique hG_L
  let T_R : ℝ →L[ℝ] ℝ := fderiv ℝ G (B₀, L₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hT_R_apply : ∀ t : ℝ, T_R t = deriv (deriv (φ B₀)) 0 * t := fun t ↦ by
    dsimp [T_R]
    rw [show ((0 : ℝ), t) = t • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_smul, hG_L_eq, smul_eq_mul, mul_comm]
  have hT_R_inv : T_R.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (deriv (deriv (φ B₀)) 0)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext; simp [hT_R_apply, inv_mul_cancel₀ hφ_dd_ne]
    · ext; simp [hT_R_apply, inv_mul_cancel₀ hφ_dd_ne]
  let ψ := hG_c1.implicitFunction one_ne_zero hT_R_inv
  have hψ_deriv : HasDerivAt ψ (-(deriv yBar L₀ / deriv (deriv (φ B₀)) 0)) B₀ := by
    have hstrict := hG_c1.hasStrictFDerivAt_implicitFunction one_ne_zero hT_R_inv
    have h1 := hstrict.hasFDerivAt.hasDerivAt
    have happly : T_R (T_R.inverse (fderiv ℝ G (B₀, L₀) ((1 : ℝ), (0 : ℝ)))) =
        fderiv ℝ G (B₀, L₀) ((1 : ℝ), (0 : ℝ)) :=
      hT_R_inv.self_apply_inverse _
    rw [hT_R_apply, hG_B_eq] at happly
    have heq_inv : T_R.inverse (deriv yBar L₀) = deriv yBar L₀ / deriv (deriv (φ B₀)) 0 :=
      (eq_div_iff hφ_dd_ne).mpr (by linarith)
    change HasDerivAt ψ
      (-((T_R.inverse) (fderiv ℝ G (B₀, L₀) ((1 : ℝ), (0 : ℝ))))) B₀ at h1
    rw [hG_B_eq, heq_inv] at h1
    exact h1
  have hL_eq_ψ : L =ᶠ[𝓝 B₀] ψ := by
    have hev_iff := hG_c1.eventually_apply_eq_iff_implicitFunction one_ne_zero hT_R_inv
    have hcomp_iff : ∀ᶠ B in 𝓝 B₀, G (B, L B) = G (B₀, L₀) ↔ ψ B = L B :=
      (continuousAt_id.prodMk hL_cont).tendsto.eventually hev_iff
    have hG0 : G (B₀, L₀) = 0 := by
      dsimp [G, L₀]; rw [hU₀_eq B₀ hB₀_U₀ (L B₀)]; exact hφ_L B₀ hB₀
    have hGB : ∀ᶠ B in 𝓝 B₀, G (B, L B) = 0 := by
      filter_upwards [hU₀_nhds] with B hB
      dsimp [G]; rw [hU₀_eq B hB (L B)]; exact hφ_L B (hU₀_sub hB)
    filter_upwards [hcomp_iff, hGB] with B hiff hB0
    exact (hiff.mp (hB0.trans hG0.symm)).symm
  exact hψ_deriv.congr_of_eventuallyEq hL_eq_ψ

/-! ### 3. Positive Periodic Family (`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`) -/

private lemma posProfile_quad_aux {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let U := planarPotentialU (-1) (-1) k
    let E := U 1 + posOrbitParamS k B ^ 2
    let y := posLowerTurning k B
    let z := posUpperTurning k B
    y < z ∧ Continuous U ∧
      IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume y z ∧
      (∀ x ∈ Ioo y z, U x < E) := by
  have hs := posOrbitParamS_mem_Ioo hk hB
  have hμq : 0 < (-1 : ℝ) * (1 - k) := by nlinarith
  have hq0 : 0 < k := zero_lt_one.trans hk
  have hε : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num
  have hcp : planarCriticalPoint (-1) k = 1 := by simp [planarCriticalPoint_apply]
  have hy := lowerTurningBranch_spec hμq hq0 hε hs.1 hs.2
  have hz := upperTurningBranch_spec hμq hq0 hε hs.1 hs.2
  rw [hcp] at hy hz
  have hyz : posLowerTurning k B < posUpperTurning k B := by
    rw [posLowerTurning_apply, posUpperTurning_apply]; exact hy.1.2.trans hz.1.1
  have hUc := continuous_planarPotentialU_of_neg_one_lt (-1) (-1) (q := k) (by linarith)
  have hlt : ∀ x ∈ Ioo (posLowerTurning k B) (posUpperTurning k B),
      planarPotentialU (-1) (-1) k x <
        planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := fun x hx ↦ by
    rw [posLowerTurning_apply, posUpperTurning_apply] at hx
    have hoff : positiveEnergyOffset (-1) (-1) k x < posOrbitParamS k B ^ 2 := by
      rcases lt_trichotomy x 1 with h1 | rfl | h2
      · rw [← hy.2]; exact strictAntiOn_positiveEnergyOffset hμq hq0 hε
          ⟨hy.1.1.le, by simpa [hcp] using hy.1.2.le⟩
          ⟨(hy.1.1.trans hx.1).le, by simpa [hcp] using h1.le⟩ hx.1
      · have hzero := positiveEnergyOffset_planarCriticalPoint (-1) (-1) k
        rw [hcp] at hzero; rw [hzero]; exact sq_pos_of_pos hs.1
      · rw [← hz.2]; exact strictMonoOn_positiveEnergyOffset hμq hq0 hε
          (by simpa [hcp] using h2.le) (by simpa [hcp] using hz.1.1.le) hx.2
    rw [positiveEnergyOffset_apply, hcp] at hoff; linarith
  have hEy : planarPotentialU (-1) (-1) k (posLowerTurning k B) =
      planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := by
    have h := hy.2; rw [positiveEnergyOffset_apply, hcp] at h
    rw [posLowerTurning_apply]; linarith
  have hEz : planarPotentialU (-1) (-1) k (posUpperTurning k B) =
      planarPotentialU (-1) (-1) k 1 + posOrbitParamS k B ^ 2 := by
    have h := hz.2; rw [positiveEnergyOffset_apply, hcp] at h
    rw [posUpperTurning_apply]; linarith
  have hspec := posTurning_spec hk hB
  have hQy : 0 < planarForceQ (-1) (-1) k (posLowerTurning k B) := by
    rw [planarForceQ_of_pos hspec.1]; linarith [hspec.2.2.2.2.2.1]
  have hQz : planarForceQ (-1) (-1) k (posUpperTurning k B) < 0 := by
    rw [planarForceQ_of_pos (zero_lt_one.trans hspec.2.2.1)]; linarith [hspec.2.2.2.2.2.2]
  exact ⟨hyz, hUc, intervalIntegrable_inv_sqrt_two_turning hyz
    (hasDerivAt_planarPotentialU (-1) (-1) hq0) hlt hEy hEz hQy hQz, hlt⟩

private lemma posPeriodicProfile_zero {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    posPeriodicProfile k B 0 = posLowerTurning k B := by
  obtain ⟨hyz, hUc, hint, hlt⟩ := posProfile_quad_aux hk hB
  rw [posPeriodicProfile_apply]
  exact asymmPeriodicSol_zero hyz hUc hint hlt

private lemma posPeriodicProfile_mem_Icc {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) (x : ℝ) :
    posPeriodicProfile k B x ∈ Icc (posLowerTurning k B) (posUpperTurning k B) := by
  set L := posPeriodMap k B
  have hper := isLeastPosPeriod_posPeriodicProfile hk hB
  have hLpos : 0 < L := hper.pos
  let n : ℤ := ⌊x / L⌋
  let r : ℝ := x - n * L
  have hr_mem : r ∈ Icc 0 L :=
    ⟨by linarith [(le_div_iff₀ hLpos).mp (Int.floor_le (x / L))],
      by linarith [(div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one (x / L))]⟩
  have hfx : posPeriodicProfile k B x = posPeriodicProfile k B r := by
    have hp := hper.periodic.int_mul n r
    rwa [show r + (n : ℝ) * L = x by dsimp [r]; ring] at hp
  have hmm := posPeriodicProfile_min_max hk hB
  rw [hfx]
  exact ⟨hmm.1.2 ⟨r, hr_mem, rfl⟩, hmm.2.2 ⟨r, hr_mem, rfl⟩⟩

private lemma continuousAt_posPeriodMap {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    ContinuousAt (posPeriodMap k) B := by
  have hμq : 0 < (-1 : ℝ) * (1 - k) := by nlinarith
  have hε : (-1 : ℝ) * |(-1 : ℝ)| = -1 := by norm_num
  have hT := continuousOn_positiveOrbitTimeMap hμq (zero_lt_one.trans hk) hε
  have hS := continuousOn_posOrbitParamS (k := k)
  have hcomp : ContinuousOn (posPeriodMap k) (Ioo (powerWaveMinEnergy k) 0) := by
    rw [posPeriodMap_def]
    exact hT.comp hS fun B' hB' ↦ posOrbitParamS_mem_Ioo hk hB'
  exact (hcomp B hB).continuousAt (isOpen_Ioo.mem_nhds hB)

/-- Linearized Hill equation, periodicity, initial vanishing, and positive initial acceleration
for `deriv (posPeriodicProfile k B)` (`1 < k`, `B ∈ (powerWaveMinEnergy k, 0)`). -/
theorem isHillSol_deriv_posPeriodicProfile {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    IsHillSol (fun x ↦ 1 - k * posPeriodicProfile k B x ^ (k - 1))
        (deriv (posPeriodicProfile k B)) ∧
      Function.Periodic (deriv (posPeriodicProfile k B)) (posPeriodMap k B) ∧
      deriv (posPeriodicProfile k B) ≠ 0 ∧
      deriv (posPeriodicProfile k B) 0 = 0 ∧
      0 < deriv (deriv (posPeriodicProfile k B)) 0 := by
  set φ := posPeriodicProfile k B
  have hsol := isPowerWaveSol_posPeriodicProfile hk hB
  have hpos : ∀ x, 0 < φ x := posPeriodicProfile_pos hk hB
  have hdd_eq : deriv (deriv φ) = fun x ↦ φ x - φ x ^ k := funext fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith
  have hdd_c1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    rw [hdd_eq]
    have hφ1 : ContDiff ℝ 1 φ := hsol.contDiff.of_le (by norm_num)
    refine hφ1.sub ?_
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hφ1.contDiffAt).rpow_const_of_ne (hpos x).ne'
  have hp_c2 : ContDiff ℝ 2 (deriv φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨contDiff_two_differentiable_deriv hsol.contDiff, by simp, hdd_c1⟩
  have hφ_diff : Differentiable ℝ φ := contDiff_two_differentiable hsol.contDiff
  have hdd_deriv : ∀ x : ℝ,
      HasDerivAt (deriv (deriv φ)) ((1 - k * φ x ^ (k - 1)) * deriv φ x) x := fun x ↦ by
    have hrhs : HasDerivAt (fun t ↦ φ t - φ t ^ k)
        ((1 - k * φ x ^ (k - 1)) * deriv φ x) x := by
      have h1 := (hφ_diff x).hasDerivAt
      have h2 := h1.rpow_const (p := k) (Or.inl (hpos x).ne')
      exact (h1.sub h2).congr_deriv (by ring)
    rwa [← hdd_eq] at hrhs
  have hp_sol : IsHillSol (fun x ↦ 1 - k * φ x ^ (k - 1)) (deriv φ) := by
    rw [isHillSol_iff]
    refine ⟨hp_c2, fun x ↦ ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hdd_deriv x).deriv]
    ring
  have hper : Function.Periodic (deriv φ) (posPeriodMap k B) := fun x ↦ by
    have hp := (isLeastPosPeriod_posPeriodicProfile hk hB).periodic
    rw [← deriv_comp_add_const φ (posPeriodMap k B) x,
      show (fun t ↦ φ (t + posPeriodMap k B)) = φ from funext hp]
  have hd0 : deriv φ 0 = 0 := by
    have hmem : (0 : ℝ) ∈ ({0, posPeriodMap k B / 2} : Set ℝ) := Or.inl rfl
    rw [← (deriv_posPeriodicProfile_eq_zero_iff hk hB).1] at hmem
    exact hmem.2
  have hdd0 : 0 < deriv (deriv φ) 0 := by
    rw [hdd_eq]
    have hφ0 : φ 0 = posLowerTurning k B := posPeriodicProfile_zero hk hB
    change 0 < φ 0 - φ 0 ^ k
    rw [hφ0]
    exact (posTurning_spec hk hB).2.2.2.2.2.1
  have hp_ne : deriv φ ≠ 0 := fun h ↦ by
    have : deriv (deriv φ) 0 = 0 := by simp [h]
    linarith
  exact ⟨hp_sol, hper, hp_ne, hd0, hdd0⟩

/-- Derivative formula for the positive-orbit period map: `HasDerivAt (posPeriodMap k) (-θ) B`,
where `θ` is the Floquet monodromy shift of the normalized companion solution. -/
theorem hasDerivAt_posPeriodMap {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let Q := fun x ↦ 1 - k * φ x ^ (k - 1)
    let L := posPeriodMap k B
    let hL : 0 < L := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hQ : Continuous Q :=
      continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
          fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))
    let hperQ : Function.Periodic Q L := fun x ↦ by
      dsimp only [Q, φ, L]
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    let θ := floquetShift hL hQ hperQ hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    HasDerivAt (posPeriodMap k) (-θ) B := by
  intro φ Q L hL hspec hQ hperQ θ
  set b := posLowerTurning k
  set b' : ℝ → ℝ := fun E ↦ -(b E - b E ^ k)⁻¹
  have hb_deriv : ∀ E ∈ Ioo (powerWaveMinEnergy k) 0, HasDerivAt b (b' E) E :=
    fun E hE ↦ hasDerivAt_posLowerTurning hk hE
  have hb_cont : ContinuousOn b (Ioo (powerWaveMinEnergy k) 0) :=
    fun E hE ↦ (hb_deriv E hE).continuousAt.continuousWithinAt
  have hb'_cont : ContinuousOn b' (Ioo (powerWaveMinEnergy k) 0) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀
      (hb_cont.sub (hb_cont.rpow_const fun E hE ↦ Or.inl (posTurning_spec hk hE).1.ne'))
      fun E hE ↦ (posTurning_spec hk hE).2.2.2.2.2.1.ne')
  have hb2_cont : ContinuousAt (posUpperTurning k) B :=
    (hasDerivAt_posUpperTurning hk hB).continuousAt
  set b₁₀ := posLowerTurning k B
  set b₂₀ := posUpperTurning k B
  have hspec₀ := posTurning_spec hk hB
  let y_a := b₁₀ / 2
  let y_min := b₁₀ / 4
  let y_b := b₂₀ + 1
  let y_max := b₂₀ + 4
  let ξ_a := y_b + 1
  let ξ_max := y_b + 2
  have hy₁ : y_min < y_a := by dsimp [y_min, y_a]; linarith [hspec₀.1]
  have hy₃ : y_b < y_max := by dsimp [y_b, y_max]; linarith
  have hξ₂ : ξ_a < ξ_max := by dsimp [ξ_a, ξ_max]; linarith
  have hF_smooth : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y - y ^ k) (Ioo y_min y_max) := by
    intro y hy
    have hypos : 0 < y := (show 0 < y_min by dsimp [y_min]; linarith [hspec₀.1]).trans hy.1
    exact (contDiffAt_id.sub (contDiffAt_id.rpow_const_of_ne hypos.ne')).contDiffWithinAt
  have hF_deriv : ∀ y ∈ Ioo y_min y_max,
      HasDerivAt (fun t : ℝ ↦ t - t ^ k) (1 - k * y ^ (k - 1)) y := fun y hy ↦ by
    have hypos : 0 < y := (show 0 < y_min by dsimp [y_min]; linarith [hspec₀.1]).trans hy.1
    exact ((hasDerivAt_id y).sub ((hasDerivAt_id y).rpow_const (Or.inl hypos.ne'))).congr_deriv
      (by simp only [id_eq]; ring)
  have hU₀ : ∃ U₀ ∈ 𝓝 B, U₀ ⊆ Ioo (powerWaveMinEnergy k) 0 ∧ ∀ E ∈ U₀, ∀ x : ℝ,
      posPeriodicProfile k E x ∈ Ioo y_a y_b ∧
        deriv (posPeriodicProfile k E) x ∈ Ioo (-ξ_a) ξ_a := by
    have h1 : ∀ᶠ E in 𝓝 B, y_a < posLowerTurning k E :=
      (hb_deriv B hB).continuousAt.eventually
        (Ioi_mem_nhds (by dsimp [y_a]; exact half_lt_self hspec₀.1))
    have h2 : ∀ᶠ E in 𝓝 B, posUpperTurning k E < y_b :=
      hb2_cont.eventually (Iio_mem_nhds (lt_add_one b₂₀))
    have h3 : ∀ᶠ E in 𝓝 B, E ∈ Ioo (powerWaveMinEnergy k) 0 := isOpen_Ioo.mem_nhds hB
    refine ⟨{E | E ∈ Ioo (powerWaveMinEnergy k) 0 ∧ y_a < posLowerTurning k E ∧
        posUpperTurning k E < y_b}, h3.and (h1.and h2), fun _ h ↦ h.1, fun E hE x ↦ ?_⟩
    have hmem := posPeriodicProfile_mem_Icc hk hE.1 x
    have hx_mem : posPeriodicProfile k E x ∈ Ioo y_a y_b :=
      ⟨lt_of_lt_of_le hE.2.1 hmem.1, lt_of_le_of_lt hmem.2 hE.2.2⟩
    have hEn := powerWaveEnergy_posPeriodicProfile hk hE.1 x
    rw [powerWaveEnergy_apply] at hEn
    have hpow_nn : 0 ≤ posPeriodicProfile k E x ^ (k + 1) / (k + 1) :=
      div_nonneg (Real.rpow_nonneg (posPeriodicProfile_pos hk hE.1 x).le _) (by linarith)
    have hsq_le : deriv (posPeriodicProfile k E) x ^ 2 ≤ y_b ^ 2 := by
      have h1' : deriv (posPeriodicProfile k E) x ^ 2 ≤ posPeriodicProfile k E x ^ 2 := by
        linarith [hE.1.2]
      have hyb_pos : 0 ≤ y_b := by dsimp [y_b]; linarith [hspec₀.2.2.1]
      have hpos_le : posPeriodicProfile k E x ^ 2 ≤ y_b ^ 2 :=
        sq_le_sq' (by linarith [posPeriodicProfile_pos hk hE.1 x]) hx_mem.2.le
      exact h1'.trans hpos_le
    have habs_le : |deriv (posPeriodicProfile k E) x| ≤ y_b := by
      have h := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by dsimp [y_b]; linarith [hspec₀.2.2.1])] at h
      exact h
    have hd_mem : deriv (posPeriodicProfile k E) x ∈ Ioo (-ξ_a) ξ_a := by
      rw [mem_Ioo]; dsimp [ξ_a]
      constructor <;> [linarith [abs_le.mp habs_le]; linarith [abs_le.mp habs_le]]
    exact ⟨hx_mem, hd_mem⟩
  have hφ_ode : ∀ E ∈ Ioo (powerWaveMinEnergy k) 0, ∀ x : ℝ,
      deriv (deriv (posPeriodicProfile k E)) x =
        posPeriodicProfile k E x - posPeriodicProfile k E x ^ k := fun E hE x ↦ by
    have h2 := (isPowerWaveSol_posPeriodicProfile hk hE).ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith
  have hφ_init : ∀ E ∈ Ioo (powerWaveMinEnergy k) 0,
      posPeriodicProfile k E 0 = b E ∧ deriv (posPeriodicProfile k E) 0 = 0 := fun E hE ↦
    ⟨posPeriodicProfile_zero hk hE, (isHillSol_deriv_posPeriodicProfile hk hE).2.2.2.1⟩
  have hφ_L : ∀ E ∈ Ioo (powerWaveMinEnergy k) 0,
      deriv (posPeriodicProfile k E) (posPeriodMap k E) = 0 := fun E hE ↦ by
    have hp := (isHillSol_deriv_posPeriodicProfile hk hE).2.1 0
    rw [zero_add] at hp
    exact hp.trans (isHillSol_deriv_posPeriodicProfile hk hE).2.2.2.1
  have hφ_dd_per : deriv (deriv φ) L = deriv (deriv φ) 0 := by
    have hp_fn : (fun t ↦ deriv φ (t + L)) = deriv φ := funext hspec.2.1
    have hd := congrFun (congrArg deriv hp_fn) 0
    rwa [deriv_comp_add_const, zero_add] at hd
  let yBar := normalizedFloquetSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1
  have hyBar_sol : IsHillSol Q yBar :=
    normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1
  have hyBar_init := normalizedFloquetSol_init_eq hL hQ hperQ hspec.1 hspec.2.1
    hspec.2.2.1 hspec.2.2.2.1
  have hb'_init : b' B = -(deriv (deriv φ) 0)⁻¹ := by
    change -(posLowerTurning k B - posLowerTurning k B ^ k)⁻¹ = -(deriv (deriv φ) 0)⁻¹
    rw [hφ_ode B hB 0, posPeriodicProfile_zero hk hB]
  have hmain := hasDerivAt_periodMap_of_planar_family isOpen_Ioo hB hy₁ hy₃ hξ₂
    hF_smooth hF_deriv hb_deriv hb'_cont (continuousAt_posPeriodMap hk hB)
    (fun E hE ↦ (isPowerWaveSol_posPeriodicProfile hk hE).contDiff)
    hφ_ode hφ_init hφ_L hspec.2.2.2.2.ne' hφ_dd_per hU₀
    (fun _ ↦ rfl) hQ hyBar_sol hyBar_init hb'_init
  have hθ : θ = deriv yBar L / deriv (deriv φ) 0 :=
    (normalizedFloquetSol_period_eq hL hQ hperQ hspec.1 hspec.2.1
      hspec.2.2.1 hspec.2.2.2.1).2
  rwa [← hθ] at hmain

/-- Pointwise derivative `deriv (posPeriodMap k) B = -θ` (`1 < k`,
`B ∈ (powerWaveMinEnergy k, 0)`). -/
theorem deriv_posPeriodMap_eq_neg_floquetShift {k B : ℝ} (hk : 1 < k)
    (hB : B ∈ Set.Ioo (powerWaveMinEnergy k) 0) :
    let φ := posPeriodicProfile k B
    let Q := fun x ↦ 1 - k * φ x ^ (k - 1)
    let L := posPeriodMap k B
    let hL : 0 < L := (isLeastPosPeriod_posPeriodicProfile hk hB).pos
    let hspec := isHillSol_deriv_posPeriodicProfile hk hB
    let hQ : Continuous Q :=
      continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_posPeriodicProfile hk hB).contDiff.continuous.rpow_const
          fun x ↦ Or.inl (posPeriodicProfile_pos hk hB x).ne'))
    let hperQ : Function.Periodic Q L := fun x ↦ by
      dsimp only [Q, φ, L]
      rw [(isLeastPosPeriod_posPeriodicProfile hk hB).periodic x]
    let θ := floquetShift hL hQ hperQ hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    deriv (posPeriodMap k) B = -θ :=
  (hasDerivAt_posPeriodMap hk hB).deriv

/-! ### 4. Sign-Changing Periodic Family (`k : ℕ`, `1 < k`, `Odd k`, `0 < B`) -/

private lemma signChangingPeriodicProfile_mem_Icc {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) (x : ℝ) :
    signChangingPeriodicProfile k B x ∈
      Icc (-signChangingAmplitude k B) (signChangingAmplitude k B) := by
  set L := signChangingPeriodMap k B
  have hper := isLeastPosPeriod_signChangingPeriodicProfile hk1 hB
  have hLpos : 0 < L := hper.pos
  let n : ℤ := ⌊x / L⌋
  let r : ℝ := x - n * L
  have hr_mem : r ∈ Icc 0 L :=
    ⟨by linarith [(le_div_iff₀ hLpos).mp (Int.floor_le (x / L))],
      by linarith [(div_lt_iff₀ hLpos).mp (Int.lt_floor_add_one (x / L))]⟩
  have hfx : signChangingPeriodicProfile k B x = signChangingPeriodicProfile k B r := by
    have hp := hper.periodic.int_mul n r
    rwa [show r + (n : ℝ) * L = x by dsimp [r]; ring] at hp
  have hmm := signChangingPeriodMap_eq_integral_and_min_max hk1 hkodd hB
  rw [hfx]
  exact ⟨hmm.2.1.2 ⟨r, hr_mem, rfl⟩, hmm.2.2.2 ⟨r, hr_mem, rfl⟩⟩

private lemma continuousAt_signChangingPeriodMap {k : ℕ} (hk1 : 1 < k)
    {B : ℝ} (hB : 0 < B) :
    ContinuousAt (signChangingPeriodMap k) B := by
  have hk_real : (1 : ℝ) < k := by exact_mod_cast hk1
  have hT := continuousOn_signChangingPeriodByVelocity_neg_one_of_one_lt_neg
    (μ := -1) (q := (k : ℝ)) (by norm_num) hk_real
  have hs : ContinuousOn (fun E : ℝ ↦ Real.sqrt (2 * E)) (Ioi 0) :=
    ((continuous_const.mul continuous_id).sqrt).continuousOn
  have hcomp : ContinuousOn (signChangingPeriodMap k) (Ioi 0) := by
    rw [signChangingPeriodMap_def]
    exact hT.comp hs fun E hE ↦ Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hE])
  exact (hcomp B hB).continuousAt (isOpen_Ioi.mem_nhds hB)

/-- Linearized Hill equation, periodicity, initial vanishing, and negative initial acceleration
for `deriv (signChangingPeriodicProfile k B)` (`k : ℕ`, `1 < k`, `Odd k`, `0 < B`). -/
theorem isHillSol_deriv_signChangingPeriodicProfile {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    IsHillSol (fun x ↦ 1 - (k : ℝ) * signChangingPeriodicProfile k B x ^ (k - 1))
        (deriv (signChangingPeriodicProfile k B)) ∧
      Function.Periodic (deriv (signChangingPeriodicProfile k B)) (signChangingPeriodMap k B) ∧
      deriv (signChangingPeriodicProfile k B) ≠ 0 ∧
      deriv (signChangingPeriodicProfile k B) 0 = 0 ∧
      deriv (deriv (signChangingPeriodicProfile k B)) 0 < 0 := by
  set φ := signChangingPeriodicProfile k B
  have hsol := isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB
  have hdd_eq : deriv (deriv φ) = fun x ↦ φ x - φ x ^ k := funext fun x ↦ by
    have h2 := hsol.ode x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      Real.rpow_natCast] at h2
    linarith
  have hdd_c1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    rw [hdd_eq]
    have hφ1 : ContDiff ℝ 1 φ := hsol.contDiff.of_le (by norm_num)
    exact hφ1.sub (hφ1.pow k)
  have hp_c2 : ContDiff ℝ 2 (deriv φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨contDiff_two_differentiable_deriv hsol.contDiff, by simp, hdd_c1⟩
  have hφ_diff : Differentiable ℝ φ := contDiff_two_differentiable hsol.contDiff
  have hdd_deriv : ∀ x : ℝ,
      HasDerivAt (deriv (deriv φ)) ((1 - (k : ℝ) * φ x ^ (k - 1)) * deriv φ x) x := fun x ↦ by
    have hrhs : HasDerivAt (fun t ↦ φ t - φ t ^ k)
        ((1 - (k : ℝ) * φ x ^ (k - 1)) * deriv φ x) x := by
      have h1 := (hφ_diff x).hasDerivAt
      have h2 := h1.pow k
      exact (h1.sub h2).congr_deriv (by ring)
    rwa [← hdd_eq] at hrhs
  have hp_sol : IsHillSol (fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1)) (deriv φ) := by
    rw [isHillSol_iff]
    refine ⟨hp_c2, fun x ↦ ?_⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hdd_deriv x).deriv]
    ring
  have hper : Function.Periodic (deriv φ) (signChangingPeriodMap k B) := fun x ↦ by
    have hp := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic
    rw [← deriv_comp_add_const φ (signChangingPeriodMap k B) x,
      show (fun t ↦ φ (t + signChangingPeriodMap k B)) = φ from funext hp]
  have hd0 : deriv φ 0 = 0 := by
    have hmem : (0 : ℝ) ∈ ({0, signChangingPeriodMap k B / 2} : Set ℝ) := Or.inl rfl
    rw [← (deriv_signChangingPeriodicProfile_eq_zero_iff hk1 hB).1] at hmem
    exact hmem.2
  have hdd0 : deriv (deriv φ) 0 < 0 := by
    have hcs := signChangingPeriodicProfile_changes_sign hk1 hB
    have h1lt : 1 < φ 0 := by
      change 1 < signChangingPeriodicProfile k B 0
      rw [hcs.1]
      exact hcs.2.1
    have hpow : φ 0 < φ 0 ^ k := lt_self_pow₀ h1lt hk1
    rw [hdd_eq]
    change φ 0 - φ 0 ^ k < 0
    linarith
  have hp_ne : deriv φ ≠ 0 := fun h ↦ by
    have : deriv (deriv φ) 0 = 0 := by simp [h]
    linarith
  exact ⟨hp_sol, hper, hp_ne, hd0, hdd0⟩

/-- Derivative formula for the sign-changing period map:
`HasDerivAt (signChangingPeriodMap k) (-θ) B`, where `θ` is the Floquet monodromy shift of the
normalized companion solution. -/
theorem hasDerivAt_signChangingPeriodMap {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let Q := fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1)
    let L := signChangingPeriodMap k B
    let hL : 0 < L := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos
    let hspec := isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hB
    let hQ : Continuous Q :=
      continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))
    let hperQ : Function.Periodic Q L := fun x ↦ by
      dsimp only [Q, φ, L]
      rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
    let θ := floquetShift hL hQ hperQ hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    HasDerivAt (signChangingPeriodMap k) (-θ) B := by
  intro φ Q L hL hspec hQ hperQ θ
  set b := signChangingAmplitude k
  set b' : ℝ → ℝ := fun E ↦ -(b E - b E ^ (k : ℝ))⁻¹
  have hb_deriv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt b (b' E) E :=
    fun E hE ↦ hasDerivAt_signChangingAmplitude hk1 hE
  have hb_cont : ContinuousOn b (Ioi 0) :=
    fun E hE ↦ (hb_deriv E hE).continuousAt.continuousWithinAt
  have hb_gt1 : ∀ E ∈ Ioi (0 : ℝ), 1 < b E :=
    fun E hE ↦ (signChangingPeriodicProfile_changes_sign hk1 hE).2.1
  have hb_diff_neg : ∀ E ∈ Ioi (0 : ℝ), b E - b E ^ (k : ℝ) < 0 := fun E hE ↦ by
    rw [Real.rpow_natCast]
    exact sub_neg.mpr (lt_self_pow₀ (hb_gt1 E hE) hk1)
  have hb'_cont : ContinuousOn b' (Ioi 0) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀
      (hb_cont.sub (hb_cont.rpow_const fun E hE ↦
        Or.inl (zero_lt_one.trans (hb_gt1 E hE)).ne'))
      fun E hE ↦ (hb_diff_neg E hE).ne)
  set b₂₀ := signChangingAmplitude k B
  let y_b := b₂₀ + 1
  let y_a := -y_b
  let y_min := -(b₂₀ + 4)
  let y_max := b₂₀ + 4
  let ξ_a := Real.sqrt (2 * (B + 1) + y_b ^ 2) + 1
  let ξ_max := ξ_a + 1
  have hy₁ : y_min < y_a := by dsimp [y_min, y_a, y_b]; linarith
  have hy₃ : y_b < y_max := by dsimp [y_b, y_max]; linarith
  have hξ₂ : ξ_a < ξ_max := by dsimp [ξ_a, ξ_max]; linarith
  have hF_smooth : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y - y ^ k) (Ioo y_min y_max) :=
    (contDiff_id.sub (contDiff_id.pow k)).contDiffOn
  have hF_deriv : ∀ y ∈ Ioo y_min y_max,
      HasDerivAt (fun t : ℝ ↦ t - t ^ k) (1 - (k : ℝ) * y ^ (k - 1)) y := fun y _ ↦
    ((hasDerivAt_id y).sub ((hasDerivAt_id y).pow k)).congr_deriv (by simp only [id_eq]; ring)
  have hU₀ : ∃ U₀ ∈ 𝓝 B, U₀ ⊆ Ioi 0 ∧ ∀ E ∈ U₀, ∀ x : ℝ,
      signChangingPeriodicProfile k E x ∈ Ioo y_a y_b ∧
        deriv (signChangingPeriodicProfile k E) x ∈ Ioo (-ξ_a) ξ_a := by
    have h1 : ∀ᶠ E in 𝓝 B, signChangingAmplitude k E < y_b :=
      (hb_deriv B hB).continuousAt.eventually (Iio_mem_nhds (lt_add_one b₂₀))
    have h2 : ∀ᶠ E in 𝓝 B, E < B + 1 := eventually_lt_nhds (lt_add_one B)
    have h3 : ∀ᶠ E in 𝓝 B, E ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds hB
    refine ⟨{E | E ∈ Ioi (0 : ℝ) ∧ signChangingAmplitude k E < y_b ∧ E < B + 1},
      h3.and (h1.and h2), fun _ h ↦ h.1, fun E hE x ↦ ?_⟩
    have hmem := signChangingPeriodicProfile_mem_Icc hk1 hkodd hE.1 x
    have hamp_lt : signChangingAmplitude k E < y_b := hE.2.1
    have hx_mem : signChangingPeriodicProfile k E x ∈ Ioo y_a y_b :=
      ⟨lt_of_lt_of_le (neg_lt_neg hamp_lt) hmem.1, lt_of_le_of_lt hmem.2 hamp_lt⟩
    have hEn := powerWaveEnergy_signChangingPeriodicProfile hk1 hkodd hE.1 x
    rw [powerWaveEnergy_apply] at hEn
    have hpow_nn : 0 ≤ signChangingPeriodicProfile k E x ^ ((k : ℝ) + 1) / ((k : ℝ) + 1) := by
      have hcast : signChangingPeriodicProfile k E x ^ ((k : ℝ) + 1) =
          signChangingPeriodicProfile k E x ^ (k + 1) := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hcast]
      exact div_nonneg (hkodd.add_one.pow_nonneg _) (by positivity)
    have hsq_le : deriv (signChangingPeriodicProfile k E) x ^ 2 ≤
        2 * (B + 1) + y_b ^ 2 := by
      have h1' : deriv (signChangingPeriodicProfile k E) x ^ 2 ≤
          2 * E + signChangingPeriodicProfile k E x ^ 2 := by linarith
      have h2' : signChangingPeriodicProfile k E x ^ 2 ≤ y_b ^ 2 :=
        sq_le_sq' hx_mem.1.le hx_mem.2.le
      linarith [hE.2.2]
    have habs_le : |deriv (signChangingPeriodicProfile k E) x| ≤
        Real.sqrt (2 * (B + 1) + y_b ^ 2) := by
      have h := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq_eq_abs] at h
    have hd_mem : deriv (signChangingPeriodicProfile k E) x ∈ Ioo (-ξ_a) ξ_a := by
      rw [mem_Ioo]; dsimp [ξ_a]
      constructor <;> [linarith [abs_le.mp habs_le]; linarith [abs_le.mp habs_le]]
    exact ⟨hx_mem, hd_mem⟩
  have hφ_ode : ∀ E ∈ Ioi (0 : ℝ), ∀ x : ℝ,
      deriv (deriv (signChangingPeriodicProfile k E)) x =
        signChangingPeriodicProfile k E x - signChangingPeriodicProfile k E x ^ k :=
    fun E hE x ↦ by
      have h2 := (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hE).ode x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        Real.rpow_natCast] at h2
      linarith
  have hφ_init : ∀ E ∈ Ioi (0 : ℝ),
      signChangingPeriodicProfile k E 0 = b E ∧
        deriv (signChangingPeriodicProfile k E) 0 = 0 := fun E hE ↦
    ⟨(signChangingPeriodicProfile_changes_sign hk1 hE).1,
      (isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hE).2.2.2.1⟩
  have hφ_L : ∀ E ∈ Ioi (0 : ℝ),
      deriv (signChangingPeriodicProfile k E) (signChangingPeriodMap k E) = 0 := fun E hE ↦ by
    have hp := (isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hE).2.1 0
    rw [zero_add] at hp
    exact hp.trans (isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hE).2.2.2.1
  have hφ_dd_per : deriv (deriv φ) L = deriv (deriv φ) 0 := by
    have hp_fn : (fun t ↦ deriv φ (t + L)) = deriv φ := funext hspec.2.1
    have hd := congrFun (congrArg deriv hp_fn) 0
    rwa [deriv_comp_add_const, zero_add] at hd
  let yBar := normalizedFloquetSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1
  have hyBar_sol : IsHillSol Q yBar :=
    normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1
  have hyBar_init := normalizedFloquetSol_init_eq hL hQ hperQ hspec.1 hspec.2.1
    hspec.2.2.1 hspec.2.2.2.1
  have hb'_init : b' B = -(deriv (deriv φ) 0)⁻¹ := by
    change -(signChangingAmplitude k B - signChangingAmplitude k B ^ (k : ℝ))⁻¹ =
      -(deriv (deriv φ) 0)⁻¹
    rw [hφ_ode B hB 0, (signChangingPeriodicProfile_changes_sign hk1 hB).1, Real.rpow_natCast]
  have hmain := hasDerivAt_periodMap_of_planar_family isOpen_Ioi hB hy₁ hy₃ hξ₂
    hF_smooth hF_deriv hb_deriv hb'_cont (continuousAt_signChangingPeriodMap hk1 hB)
    (fun E hE ↦ (isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hE).contDiff)
    hφ_ode hφ_init hφ_L hspec.2.2.2.2.ne hφ_dd_per hU₀
    (fun _ ↦ rfl) hQ hyBar_sol hyBar_init hb'_init
  have hθ : θ = deriv yBar L / deriv (deriv φ) 0 :=
    (normalizedFloquetSol_period_eq hL hQ hperQ hspec.1 hspec.2.1
      hspec.2.2.1 hspec.2.2.2.1).2
  rwa [← hθ] at hmain

/-- Pointwise derivative `deriv (signChangingPeriodMap k) B = -θ` (`k : ℕ`, `1 < k`, `Odd k`,
`0 < B`). -/
theorem deriv_signChangingPeriodMap_eq_neg_floquetShift {k : ℕ} (hk1 : 1 < k) (hkodd : Odd k)
    {B : ℝ} (hB : 0 < B) :
    let φ := signChangingPeriodicProfile k B
    let Q := fun x ↦ 1 - (k : ℝ) * φ x ^ (k - 1)
    let L := signChangingPeriodMap k B
    let hL : 0 < L := (isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).pos
    let hspec := isHillSol_deriv_signChangingPeriodicProfile hk1 hkodd hB
    let hQ : Continuous Q :=
      continuous_const.sub (continuous_const.mul
        ((isPowerWaveSol_signChangingPeriodicProfile hk1 hkodd hB).contDiff.continuous.pow (k - 1)))
    let hperQ : Function.Periodic Q L := fun x ↦ by
      dsimp only [Q, φ, L]
      rw [(isLeastPosPeriod_signChangingPeriodicProfile hk1 hB).periodic x]
    let θ := floquetShift hL hQ hperQ hspec.1 hspec.2.1 hspec.2.2.1
      (normalizedFloquetSol_isHillSol hQ hspec.1 hspec.2.2.1 hspec.2.2.2.1)
      (by rw [hillWronskian_normalizedFloquetSol]; exact one_ne_zero)
    deriv (signChangingPeriodMap k) B = -θ :=
  (hasDerivAt_signChangingPeriodMap hk1 hkodd hB).deriv

end Papers.arxiv_2212_07561
