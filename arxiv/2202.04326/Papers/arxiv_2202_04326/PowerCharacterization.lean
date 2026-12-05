module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, S. Esmaeili, A. Ebadian,
   "Essential norm of composition operators Harmonic Bloch spaces", arXiv:2202.04326,
   https://arxiv.org/abs/2202.04326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_04326.Defs

import PaperLib.Analysis.Complex.HarmonicBloch.CesaroApproximation
import PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Symmetric-Power Characterizations of Boundedness and Essential Norm on Harmonic Bloch Spaces

Symmetric-power characterizations of boundedness and the essential norm of composition operators
`C_φ` on `HarmonicBlochSpace α` (`HB(α)`), covering Theorem 2.9, Corollary 2.10,
and Theorem 2.11 of arXiv:2202.04326v1
(`main.tex`, lines 451–583), together with a genuine counterexample
for `0 < α < 1` and a non-degenerate involutive disc automorphism witness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_04326.symmPowFun`,
  `Papers.arxiv_2202_04326.harmonicOnNhd_symmPowFun`,
  `Papers.arxiv_2202_04326.planarWirtingerDeriv_symmPowFun`,
  `Papers.arxiv_2202_04326.planarWirtingerDerivBar_symmPowFun`,
  `Papers.arxiv_2202_04326.harmonicBlochWeight_symmPowFun`,
  `Papers.arxiv_2202_04326.compOpCLM_symmMonomial_apply_of_mem`,
  `Papers.arxiv_2202_04326.ofReal_norm_compOpCLM_symmMonomial_eq_enorm`,
  `Papers.arxiv_2202_04326.norm_compOpCLM_symmMonomial_eq_toReal_enorm`:
  symmetric power test functions `z ↦ φ z ^ n + star (φ z) ^ n`, harmonicity on the unit disc,
  Wirtinger derivatives, harmonic Bloch weight formula, and identification with
  `compOpCLM h (symmMonomial hα.le n)`.
* `Papers.arxiv_2202_04326.hasBoundedCompOp_iff_iSup_rpow_mul_enorm_lt_top`,
  `Papers.arxiv_2202_04326.hasBoundedCompOp_iff_bddAbove_rpow_mul_norm`:
  Theorem 2.9 (, `main.tex:451–490`).
* `Papers.arxiv_2202_04326.iSup_harmonicBlochENorm_symmPowFun_one_lt_top`,
  `Papers.arxiv_2202_04326.bddAbove_norm_symmPow_one`:
  Corollary 2.10 (`main.tex:492–495`).
* `Papers.arxiv_2202_04326.isBoundedUnder_rpow_mul_norm_compOpCLM_symmMonomial`,
  `Papers.arxiv_2202_04326.isCoboundedUnder_rpow_mul_norm_compOpCLM_symmMonomial`,
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPow`,
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPowFun`,
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow`:
  Theorem 2.11 (, `main.tex:496–583`).
* `Papers.arxiv_2202_04326.counterexampleSelfMap`,
  `Papers.arxiv_2202_04326.involutionHalfSelfMap`,
  `Papers.arxiv_2202_04326.involutionHalfSelfMap_joint_witness`,
  `Papers.arxiv_2202_04326.not_rpow_sign_ineq_involutionHalfSelfMap`:
  `0 < α < 1` counterexample at `α = 1 / 4`, joint non-vacuity witness for all `α > 0`, and
  counterexample to the reversed-sign multiplier in `main.tex:445–446` at `α = 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.04326v1`, lines 451–583):

* Theorem 2.9 (, `main.tex:451–490`):
  `Papers.arxiv_2202_04326.hasBoundedCompOp_iff_iSup_rpow_mul_enorm_lt_top`,
  `Papers.arxiv_2202_04326.hasBoundedCompOp_iff_bddAbove_rpow_mul_norm`.
* Corollary 2.10 (`main.tex:492–495`):
  `Papers.arxiv_2202_04326.iSup_harmonicBlochENorm_symmPowFun_one_lt_top`,
  `Papers.arxiv_2202_04326.bddAbove_norm_symmPow_one`.
* Theorem 2.11 (, `main.tex:496–583`):
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPow`,
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPowFun`,
  `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow`.

## Formalization Notes

In Theorem 2.11 (, `main.tex:496–499, 525–528`), the statement omits boundedness of
`C_φ` on `HB(α)` when `0 < α < 1`, claiming in the proof (`main.tex:525–528`) that finiteness of
`limsup_{n → ∞} n^{α - 1} ‖φ^n + φ̄^n‖_{HB(α)}` implies boundedness of `C_φ` and finiteness of
`‖φ + φ̄‖_{HB(α)}`. For `α = 1 / 4`, the analytic self-map
`counterexampleSelfMap z = (1 / 4) * (1 - z) ^ (1 / 2)` satisfies
`n ^ (1 / 4 - 1) * ‖φ^n + φ̄^n‖_{HB(1/4)} → 0` as `n → ∞` (with every `n ≥ 2` term finite), while
`‖φ + φ̄‖_{HB(1/4)} = ⊤` and `¬ HasBoundedCompOp (1 / 4) counterexampleSelfMap`. Accordingly,
`essentialNorm_compOpCLM_eq_limsup_symmPow` includes `(h : HasBoundedCompOp α φ)` for general
`0 < α`, while `essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow` states the unconditional
formula for `1 ≤ α`. Additionally, `not_rpow_sign_ineq_involutionHalfSelfMap` disproves the
reversed-sign multiplier `(1 + ((1 - |φ(0)|)^{-α + 1} - 1) / (-α + 1))` written in the proof
of Theorem 2.8 (`main.tex:445–446`) at `α = 3`, `φ = involutionHalfSelfMap`.
-/

public section

namespace Papers.arxiv_2202_04326

open Complex Complex.HarmonicBlochSpace InnerProductSpace Metric Set Filter Topology
open scoped ComplexConjugate ENNReal

/-! ### Section 1: Symmetric Power Functions `φ^n + φ̄^n` -/

section SymmPowFun

/-- Symmetric harmonic power function `z ↦ φ z ^ n + star (φ z) ^ n` associated with `φ`. -/
noncomputable def symmPowFun (φ : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  φ z ^ n + star (φ z) ^ n

/-- Function-level unfolding of `symmPowFun`. -/
lemma symmPowFun_def (φ : ℂ → ℂ) (n : ℕ) :
    symmPowFun φ n = fun z ↦ φ z ^ n + star (φ z) ^ n := by
  funext z; rw [symmPowFun]

/-- Pointwise evaluation of `symmPowFun`. -/
@[simp, grind =]
lemma symmPowFun_apply (φ : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    symmPowFun φ n z = φ z ^ n + star (φ z) ^ n := by
  rw [symmPowFun_def]

/-- Harmonicity of `symmPowFun φ n` on `Metric.ball (0 : ℂ) 1` for an analytic self-map `φ`. -/
theorem harmonicOnNhd_symmPowFun {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (n : ℕ) :
    HarmonicOnNhd (symmPowFun φ n) (ball (0 : ℂ) 1) := by
  have hd : DifferentiableOn ℂ (fun z ↦ φ z ^ n) (ball (0 : ℂ) 1) := hφ.differentiableOn.pow n
  have han : AnalyticOnNhd ℂ (fun z ↦ φ z ^ n) (ball (0 : ℂ) 1) := hd.analyticOnNhd isOpen_ball
  have heq : symmPowFun φ n = fun z ↦ φ z ^ n + conj (φ z ^ n) := by
    funext z; rw [symmPowFun_apply, Complex.star_def, map_pow]
  rw [heq]
  exact harmonicOnNhd_add_conj_of_analyticOnNhd han han

/-- Holomorphic Wirtinger derivative of `symmPowFun φ n` on `Metric.ball (0 : ℂ) 1` (`1 ≤ n`). -/
theorem planarWirtingerDeriv_symmPowFun {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (symmPowFun φ n) z = (n : ℂ) * φ z ^ (n - 1) * deriv φ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hd : HasDerivAt (fun w ↦ φ w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * φ z ^ k * deriv φ z) z :=
    ((hasDerivAt_pow (k + 1) (φ z)).comp z (hφ.differentiableAt hz).hasDerivAt).congr_deriv
      (by push_cast; ring)
  have heq : symmPowFun φ (k + 1) = fun w ↦ φ w ^ (k + 1) + conj (φ w ^ (k + 1)) := by
    funext w; rw [symmPowFun_apply, Complex.star_def, map_pow]
  rw [heq, planarWirtingerDeriv_add_conj hd.differentiableAt hd.differentiableAt, hd.deriv,
    Nat.add_sub_cancel]

/-- Antiholomorphic Wirtinger derivative of `symmPowFun φ n` on `Metric.ball (0 : ℂ) 1`
(`1 ≤ n`). -/
theorem planarWirtingerDerivBar_symmPowFun {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (symmPowFun φ n) z = star ((n : ℂ) * φ z ^ (n - 1) * deriv φ z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hd : HasDerivAt (fun w ↦ φ w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * φ z ^ k * deriv φ z) z :=
    ((hasDerivAt_pow (k + 1) (φ z)).comp z (hφ.differentiableAt hz).hasDerivAt).congr_deriv
      (by push_cast; ring)
  have heq : symmPowFun φ (k + 1) = fun w ↦ φ w ^ (k + 1) + conj (φ w ^ (k + 1)) := by
    funext w; rw [symmPowFun_apply, Complex.star_def, map_pow]
  rw [heq, planarWirtingerDerivBar_add_conj hd.differentiableAt hd.differentiableAt, hd.deriv,
    Complex.star_def, Nat.add_sub_cancel]

/-- Pointwise harmonic `α`-Bloch weight of `symmPowFun φ n` on `Metric.ball (0 : ℂ) 1`
(`1 ≤ n`). -/
theorem harmonicBlochWeight_symmPowFun (α : ℝ) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (symmPowFun φ n) z =
      2 * (n : ℝ) * ‖φ z‖ ^ (n - 1) * (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ := by
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_symmPowFun hφ hn hz,
    planarWirtingerDerivBar_symmPowFun hφ hn hz, norm_star, norm_mul, norm_mul,
    Complex.norm_natCast, norm_pow]
  ring

private lemma harmonicBlochENorm_congr_ball (α : ℝ) {f g : ℂ → ℂ}
    (heq : EqOn f g (ball (0 : ℂ) 1)) :
    harmonicBlochENorm α f = harmonicBlochENorm α g := by
  rw [harmonicBlochENorm_eq, harmonicBlochENorm_eq, heq (mem_ball_self one_pos)]
  congr 1
  exact iSup_congr fun z ↦ by rw [harmonicBlochWeight_congr α heq z.2]

private lemma harmonicBlochWeight_symmPowFun_eq_bloWeightRatio (α : ℝ) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (symmPowFun φ n) z =
      bloWeightRatio α φ z * (2 * (n : ℝ) * harmonicBlochRadialWeight n α ‖φ z‖) := by
  have h1 : 0 < 1 - ‖φ z‖ ^ 2 := by
    have hφz := hφ.apply_mem_ball hz
    rw [Metric.mem_ball, dist_zero_right] at hφz
    nlinarith [norm_nonneg (φ z)]
  have hne : (1 - ‖φ z‖ ^ 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1 α).ne'
  rw [harmonicBlochWeight_symmPowFun α hφ hn hz, bloWeightRatio_apply,
    harmonicBlochRadialWeight_apply]
  field_simp [hne]

private lemma harmonicBlochWeight_symmPowFun_le_toReal_enorm {α : ℝ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) {n : ℕ} (hsat : SatisfiesHarmonicBlochBound α (symmPowFun φ n))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (symmPowFun φ n) z ≤
      (harmonicBlochENorm α (symmPowFun φ n)).toReal := by
  let g := mkOfHarmonicOnNhd α (symmPowFun φ n) (harmonicOnNhd_symmPowFun hφ n) hsat
  have heq : EqOn (g : ℂ → ℂ) (symmPowFun φ n) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ mkOfHarmonicOnNhd_of_mem α _ _ _ hw
  rw [← harmonicBlochWeight_congr α heq hz, ← harmonicBlochENorm_congr_ball α heq,
    ← norm_eq_harmonicBlochENorm_toReal]
  exact g.harmonicBlochWeight_le_norm hz

private lemma ofReal_toReal_enorm_symmPowFun {α : ℝ} {φ : ℂ → ℂ} {n : ℕ}
    (hsat : SatisfiesHarmonicBlochBound α (symmPowFun φ n)) :
    ENNReal.ofReal (harmonicBlochENorm α (symmPowFun φ n)).toReal =
      harmonicBlochENorm α (symmPowFun φ n) := by
  have hlt : harmonicBlochENorm α (symmPowFun φ n) < ⊤ :=
    harmonicBlochENorm_lt_top_iff.mpr
      (satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top.mp hsat)
  exact ENNReal.ofReal_toReal hlt.ne

/-- Pointwise agreement of `compOpCLM h (symmMonomial hα.le n)` with `symmPowFun φ n` on the open
unit disc. -/
theorem compOpCLM_symmMonomial_apply_of_mem {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    compOpCLM h (symmMonomial hα.le n) z = symmPowFun φ n z := by
  rw [compOpCLM_apply_of_mem h _ hz, symmMonomial_apply_of_mem hα.le n (hφ.apply_mem_ball hz),
    symmPowFun_apply]

/-- Identification of `ENNReal.ofReal ‖compOpCLM h (symmMonomial hα.le n)‖` with
`harmonicBlochENorm α (symmPowFun φ n)`. -/
theorem ofReal_norm_compOpCLM_symmMonomial_eq_enorm {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) (n : ℕ) :
    ENNReal.ofReal ‖compOpCLM h (symmMonomial hα.le n)‖ =
      harmonicBlochENorm α (symmPowFun φ n) := by
  rw [ofReal_norm_eq_harmonicBlochENorm]
  exact harmonicBlochENorm_congr_ball α fun _ hz ↦
    compOpCLM_symmMonomial_apply_of_mem hα hφ h n hz

/-- Identification of `‖compOpCLM h (symmMonomial hα.le n)‖` with
`(harmonicBlochENorm α (symmPowFun φ n)).toReal`, guarded by finiteness of the extended norm. -/
theorem norm_compOpCLM_symmMonomial_eq_toReal_enorm {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) (n : ℕ) :
    harmonicBlochENorm α (symmPowFun φ n) < ⊤ ∧
      ‖compOpCLM h (symmMonomial hα.le n)‖ =
        (harmonicBlochENorm α (symmPowFun φ n)).toReal := by
  rw [← ofReal_norm_compOpCLM_symmMonomial_eq_enorm hα hφ h n]
  exact ⟨ENNReal.ofReal_lt_top, (ENNReal.toReal_ofReal (norm_nonneg _)).symm⟩

end SymmPowFun

/-! ### Section 2: Theorem 2.9 — Symmetric-Power Characterization of Boundedness -/

section BoundednessCharacterization

private lemma tendsto_harmonicBlochRadialPeak {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ harmonicBlochRadialPeak n α) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun n : ℕ ↦ 2 * α / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * α / ((n : ℝ) - 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at h1
  have hquot : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 2 * α / ((n : ℝ) - 1))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
    h1.inv₀ one_ne_zero
  rw [inv_one] at hquot
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hquot
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hden : 0 < (n : ℝ) - 1 + 2 * α := by linarith
  rw [harmonicBlochRadialPeak_of_two_le hn α]
  dsimp only [Function.comp_apply]
  congr 1
  field_simp [hn1.ne', hden.ne']

private lemma exists_mem_radialPeak_Icc {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ n : ℕ, 1 ≤ n ∧
      harmonicBlochRadialPeak n α ≤ x ∧ x ≤ harmonicBlochRadialPeak (n + 1) α := by
  classical
  have hlim : Tendsto (fun n : ℕ ↦ harmonicBlochRadialPeak (n + 1) α) atTop (𝓝 1) :=
    (tendsto_harmonicBlochRadialPeak hα).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim).1 x hx.2).exists
  have hex : ∃ n : ℕ, 1 ≤ n ∧ x ≤ harmonicBlochRadialPeak (n + 1) α :=
    ⟨max 1 m, le_max_left 1 m,
      hm.le.trans (monotone_harmonicBlochRadialPeak hα (Nat.add_le_add_right (le_max_right 1 m) 1))⟩
  let n := Nat.find hex
  obtain ⟨hn1, hhi⟩ := Nat.find_spec hex
  refine ⟨n, hn1, ?_, hhi⟩
  rcases eq_or_lt_of_le hn1 with heq | hn2
  · dsimp only [n]
    rw [← heq, harmonicBlochRadialPeak_one]
    exact hx.1
  · have hmin := Nat.find_min hex (show n - 1 < n by omega)
    have hnot : ¬ x ≤ harmonicBlochRadialPeak n α := fun hle ↦
      hmin ⟨by omega, by rwa [Nat.sub_add_cancel hn1]⟩
    exact le_of_not_ge hnot

private lemma exists_pos_le_two_mul_rpow_radialWeight_succ {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      δ ≤ 2 * (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) := by
  let u : ℕ → ℝ :=
    fun n ↦ 2 * (n : ℝ) ^ α * harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)
  let L : ℝ := 2 * (2 * α / Real.exp 1) ^ α
  have hL : 0 < L := by positivity
  have hlim : Tendsto u atTop (𝓝 L) := by
    simpa [u, L, mul_assoc] using
      (tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ hα).const_mul 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (L / 2) (half_lt_self hL))
  let S : Finset ℕ := Finset.Icc 1 (max 1 N)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 N⟩⟩
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S u hS_ne
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmS).1
  have hum_pos : 0 < u m :=
    mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) α))
      (harmonicBlochRadialWeight_peak_succ_pos hm1 hα)
  refine ⟨min (L / 2) (u m), lt_min (half_pos hL) hum_pos, fun n hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · exact (min_le_left _ _).trans (hN n hnN).le
  · exact (min_le_right _ _).trans
      (hm_min n (Finset.mem_Icc.mpr ⟨hn, le_trans (by omega) (le_max_right 1 N)⟩))

private lemma two_mul_rpow_radialWeight_succ_mul_bloWeightRatio_le {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hlo : harmonicBlochRadialPeak n α ≤ ‖φ z‖)
    (hhi : ‖φ z‖ ≤ harmonicBlochRadialPeak (n + 1) α) :
    (2 * (n : ℝ) ^ α *
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)) *
      bloWeightRatio α φ z ≤
      (n : ℝ) ^ (α - 1) * harmonicBlochWeight α (symmPowFun φ n) z := by
  have hmin : harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) ≤
      harmonicBlochRadialWeight n α ‖φ z‖ :=
    isMinOn_harmonicBlochRadialWeight_peak_succ hn hα ⟨hlo, hhi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow : (n : ℝ) ^ α = (n : ℝ) ^ (α - 1) * (n : ℝ) := by
    rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  have hblo_nn : 0 ≤ bloWeightRatio α φ z := bloWeightRatio_nonneg α hφ.mapsTo hz
  rw [harmonicBlochWeight_symmPowFun_eq_bloWeightRatio α hφ hn hz, hrpow]
  calc
    (2 * ((n : ℝ) ^ (α - 1) * (n : ℝ)) *
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)) *
      bloWeightRatio α φ z
      = (2 * (n : ℝ) ^ (α - 1) * (n : ℝ) * bloWeightRatio α φ z) *
          harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) := by ring
    _ ≤ (2 * (n : ℝ) ^ (α - 1) * (n : ℝ) * bloWeightRatio α φ z) *
          harmonicBlochRadialWeight n α ‖φ z‖ :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = (n : ℝ) ^ (α - 1) *
          (bloWeightRatio α φ z * (2 * (n : ℝ) * harmonicBlochRadialWeight n α ‖φ z‖)) := by ring

/-- Theorem 2.9 (, real `BddAbove` form): for `0 < α` and an analytic self-map `φ`,
`C_φ` is bounded on `HarmonicBlochSpace α` if and only if every `symmPowFun φ n` (`1 ≤ n`) belongs
to `HarmonicBlochSpace α` and `n ^ (α - 1) * ‖φ^n + φ̄^n‖_{HB(α)}` is bounded above for `1 ≤ n`. -/
theorem hasBoundedCompOp_iff_bddAbove_rpow_mul_norm {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ ↔
      (∀ n : ℕ, 1 ≤ n → SatisfiesHarmonicBlochBound α (symmPowFun φ n)) ∧
        BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
          ((n : ℕ) : ℝ) ^ (α - 1) * (harmonicBlochENorm α (symmPowFun φ n)).toReal) := by
  constructor
  · intro h
    have hsat : ∀ n : ℕ, 1 ≤ n → SatisfiesHarmonicBlochBound α (symmPowFun φ n) := fun n _ ↦
      (compOpCLM h (symmMonomial hα.le n)).satisfiesBound.congr
        (fun _ hz ↦ compOpCLM_symmMonomial_apply_of_mem hα hφ h n hz)
    obtain ⟨K, hK⟩ := (tendsto_rpow_mul_norm_symmMonomial hα).bddAbove_range
    refine ⟨hsat, ⟨K * ‖compOpCLM h‖, ?_⟩⟩
    rintro _ ⟨⟨n, hn⟩, rfl⟩
    dsimp only
    rw [← (norm_compOpCLM_symmMonomial_eq_toReal_enorm hα hφ h n).2]
    have hn_pos : 0 < ‖symmMonomial hα.le n‖ := norm_symmMonomial_pos hα hn
    have hop : ‖compOpCLM h (normSymmMonomial hα n)‖ ≤ ‖compOpCLM h‖ := by
      calc
        ‖compOpCLM h (normSymmMonomial hα n)‖
          ≤ ‖compOpCLM h‖ * ‖normSymmMonomial hα n‖ := (compOpCLM h).le_opNorm _
        _ = ‖compOpCLM h‖ := by rw [norm_normSymmMonomial_of_one_le hα hn, mul_one]
    have hsmul : ‖compOpCLM h (normSymmMonomial hα n)‖ =
        ‖symmMonomial hα.le n‖⁻¹ * ‖compOpCLM h (symmMonomial hα.le n)‖ := by
      rw [normSymmMonomial_def, map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn_pos.le]
    have hle1 : ‖compOpCLM h (symmMonomial hα.le n)‖ ≤
        ‖symmMonomial hα.le n‖ * ‖compOpCLM h‖ := by
      rw [hsmul] at hop
      calc
        ‖compOpCLM h (symmMonomial hα.le n)‖
          = ‖symmMonomial hα.le n‖ * (‖symmMonomial hα.le n‖⁻¹ *
              ‖compOpCLM h (symmMonomial hα.le n)‖) := by field_simp [hn_pos.ne']
        _ ≤ ‖symmMonomial hα.le n‖ * ‖compOpCLM h‖ :=
            mul_le_mul_of_nonneg_left hop hn_pos.le
    calc
      (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖
        ≤ (n : ℝ) ^ (α - 1) * (‖symmMonomial hα.le n‖ * ‖compOpCLM h‖) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ((n : ℝ) ^ (α - 1) * ‖symmMonomial hα.le n‖) * ‖compOpCLM h‖ := by ring
      _ ≤ K * ‖compOpCLM h‖ :=
          mul_le_mul_of_nonneg_right (hK ⟨n, rfl⟩) (norm_nonneg _)
  · rintro ⟨hsat, ⟨M, hM⟩⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_two_mul_rpow_radialWeight_succ hα
    refine (hasBoundedCompOp_iff_bloWeightRatio_bdd hα hφ).mpr ⟨M / δ, fun z hz ↦ ?_⟩
    have hφz : ‖φ z‖ ∈ Ico (0 : ℝ) 1 :=
      ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_zero_right] using hφ.apply_mem_ball hz⟩
    obtain ⟨n, hn1, hlo, hhi⟩ := exists_mem_radialPeak_Icc hα hφz
    have hblo_nn : 0 ≤ bloWeightRatio α φ z := bloWeightRatio_nonneg α hφ.mapsTo hz
    have hstep : δ * bloWeightRatio α φ z ≤ M := calc
      δ * bloWeightRatio α φ z
        ≤ (2 * (n : ℝ) ^ α *
            harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α)) *
            bloWeightRatio α φ z :=
          mul_le_mul_of_nonneg_right (hδ n hn1) hblo_nn
      _ ≤ (n : ℝ) ^ (α - 1) * harmonicBlochWeight α (symmPowFun φ n) z :=
          two_mul_rpow_radialWeight_succ_mul_bloWeightRatio_le hα hφ hn1 hz hlo hhi
      _ ≤ (n : ℝ) ^ (α - 1) * (harmonicBlochENorm α (symmPowFun φ n)).toReal :=
          mul_le_mul_of_nonneg_left
            (harmonicBlochWeight_symmPowFun_le_toReal_enorm hφ (hsat n hn1) hz) (by positivity)
      _ ≤ M := hM ⟨⟨n, hn1⟩, rfl⟩
    rwa [le_div_iff₀' hδ_pos]

/-- Theorem 2.9 (, extended-norm `ℝ≥0∞` form): for `0 < α` and an analytic self-map
`φ`, `C_φ` is bounded on `HarmonicBlochSpace α` if and only if
`⨆ n ≥ 1, n ^ (α - 1) * harmonicBlochENorm α (symmPowFun φ n) < ⊤`. -/
theorem hasBoundedCompOp_iff_iSup_rpow_mul_enorm_lt_top {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ ↔
      (⨆ n : {n : ℕ // 1 ≤ n},
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ (α - 1)) *
          harmonicBlochENorm α (symmPowFun φ n)) < ⊤ := by
  rw [hasBoundedCompOp_iff_bddAbove_rpow_mul_norm hα hφ]
  constructor
  · rintro ⟨hsat, ⟨M, hM⟩⟩
    have hle : (⨆ n : {n : ℕ // 1 ≤ n},
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ (α - 1)) *
          harmonicBlochENorm α (symmPowFun φ n)) ≤ ENNReal.ofReal (max M 0) := by
      refine iSup_le fun n ↦ ?_
      have hn_nn : 0 ≤ ((n : ℕ) : ℝ) ^ (α - 1) := by positivity
      rw [← ofReal_toReal_enorm_symmPowFun (hsat n.1 n.2), ← ENNReal.ofReal_mul hn_nn]
      exact ENNReal.ofReal_le_ofReal ((hM ⟨n, rfl⟩).trans (le_max_left M 0))
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  · intro hlt
    let F : {n : ℕ // 1 ≤ n} → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (((k : ℕ) : ℝ) ^ (α - 1)) * harmonicBlochENorm α (symmPowFun φ k)
    let S : ℝ≥0∞ := ⨆ k : {n : ℕ // 1 ≤ n}, F k
    have hfin : ∀ n : {n : ℕ // 1 ≤ n},
        harmonicBlochENorm α (symmPowFun φ n) < ⊤ := fun n ↦ by
      have hle_S : F n < ⊤ := lt_of_le_of_lt (le_iSup F n) hlt
      have hc_pos : 0 < ((n : ℕ) : ℝ) ^ (α - 1) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one n.2)) _
      have hc_ne : ENNReal.ofReal (((n : ℕ) : ℝ) ^ (α - 1)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hc_pos).ne'
      by_contra htop
      rw [not_lt_top_iff] at htop
      dsimp only [F] at hle_S
      rw [htop, ENNReal.mul_top hc_ne] at hle_S
      exact lt_irrefl ⊤ hle_S
    have hsat : ∀ n : ℕ, 1 ≤ n → SatisfiesHarmonicBlochBound α (symmPowFun φ n) := fun n hn ↦
      satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top.mpr
        (harmonicBlochENorm_lt_top_iff.mp (hfin ⟨n, hn⟩))
    refine ⟨hsat, ⟨S.toReal, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    have hn_nn : 0 ≤ ((n : ℕ) : ℝ) ^ (α - 1) := by positivity
    have hle_S : ENNReal.ofReal
        (((n : ℕ) : ℝ) ^ (α - 1) * (harmonicBlochENorm α (symmPowFun φ n)).toReal) ≤ S := by
      rw [ENNReal.ofReal_mul hn_nn, ofReal_toReal_enorm_symmPowFun (hsat n.1 n.2)]
      exact le_iSup F n
    have hprod_nn : 0 ≤
        ((n : ℕ) : ℝ) ^ (α - 1) * (harmonicBlochENorm α (symmPowFun φ n)).toReal :=
      mul_nonneg hn_nn ENNReal.toReal_nonneg
    simpa [ENNReal.toReal_ofReal hprod_nn] using ENNReal.toReal_mono hlt.ne hle_S

end BoundednessCharacterization

/-! ### Section 3: Corollary 2.10 — Uniform Boundedness at `α = 1` -/

section AlphaOneCorollary

/-- Corollary 2.10 (`main.tex:492–495`, extended-norm form): for every analytic self-map `φ` of
the unit disc, `⨆ n ≥ 1, harmonicBlochENorm 1 (symmPowFun φ n) < ⊤`. -/
theorem iSup_harmonicBlochENorm_symmPowFun_one_lt_top {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    (⨆ n : {n : ℕ // 1 ≤ n}, harmonicBlochENorm 1 (symmPowFun φ n)) < ⊤ := by
  have h := (hasBoundedCompOp_iff_iSup_rpow_mul_enorm_lt_top zero_lt_one hφ).mp
    (hasBoundedCompOp_of_one_le le_rfl hφ)
  simpa [sub_self, Real.rpow_zero] using h

/-- Corollary 2.10 (`main.tex:492–495`, operator-norm form): for every analytic self-map `φ` of
the unit disc, `‖compOpCLM _ (symmMonomial _ n)‖` is bounded above over `1 ≤ n` on
`HarmonicBlochSpace 1`. -/
theorem bddAbove_norm_symmPow_one {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦
      ‖compOpCLM (hasBoundedCompOp_of_one_le le_rfl hφ) (symmMonomial zero_le_one n)‖) := by
  have hbd := hasBoundedCompOp_of_one_le (α := 1) le_rfl hφ
  obtain ⟨_, hM⟩ := (hasBoundedCompOp_iff_bddAbove_rpow_mul_norm zero_lt_one hφ).mp hbd
  refine hM.mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n, ?_⟩
  simp [sub_self, Real.rpow_zero,
    (norm_compOpCLM_symmMonomial_eq_toReal_enorm zero_lt_one hφ hbd n).2]

end AlphaOneCorollary

/-! ### Section 4: Theorem 2.11 — Symmetric-Power Essential Norm Formula -/

section EssentialNormCharacterization

private lemma inv_two_mul_rpow_two_mul_div_exp {α : ℝ} (hα : 0 < α) :
    (2 * (2 * α / Real.exp 1) ^ α)⁻¹ = (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α := by
  rw [mul_inv, ← one_div, ← Real.inv_rpow (by positivity : 0 ≤ 2 * α / Real.exp 1), inv_div]

/-- `n ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖` is bounded above along `atTop`. -/
theorem isBoundedUnder_rpow_mul_norm_compOpCLM_symmMonomial {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖) := by
  obtain ⟨_, M, hM⟩ := (hasBoundedCompOp_iff_bddAbove_rpow_mul_norm hα hφ).mp h
  refine ⟨M, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  dsimp only
  rw [(norm_compOpCLM_symmMonomial_eq_toReal_enorm hα hφ h n).2]
  exact hM ⟨⟨n, hn⟩, rfl⟩

/-- `n ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖` is cobounded above (bounded below by `0`)
along `atTop`. -/
theorem isCoboundedUnder_rpow_mul_norm_compOpCLM_symmMonomial {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (h : HasBoundedCompOp α φ) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖) :=
  Filter.isCoboundedUnder_le_of_eventually_le atTop <| Eventually.of_forall fun n ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (norm_nonneg (compOpCLM h (symmMonomial hα.le n)))

private lemma essentialNorm_compOpCLM_ge_limsup_symmPow {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (h : HasBoundedCompOp α φ) :
    (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α *
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖) atTop ≤
      (compOpCLM h).essentialNorm := by
  let A : ℝ := (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α
  let B : ℝ := 2 * (2 * α / Real.exp 1) ^ α
  have hB_pos : 0 < B := by positivity
  have hAB : B⁻¹ = A := inv_two_mul_rpow_two_mul_div_exp hα
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖
  have hcobdd := isCoboundedUnder_rpow_mul_norm_compOpCLM_symmMonomial hα h
  refine ContinuousLinearMap.le_essentialNorm_iff.mpr fun K hK ↦ ?_
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (α - 1) * ‖symmMonomial hα.le n‖
  have hlim : Tendsto (fun n : ℕ ↦ c n * (‖compOpCLM h - K‖ + ‖K (normSymmMonomial hα n)‖))
      atTop (𝓝 (B * ‖compOpCLM h - K‖)) := by
    simpa [B] using (tendsto_rpow_mul_norm_symmMonomial hα).mul
      (tendsto_const_nhds.add (tendsto_compact_normSymmMonomial_zero hα hK))
  have hS_le : Filter.limsup a atTop ≤ B * ‖compOpCLM h - K‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_upper : ∀ᶠ n : ℕ in atTop,
        c n * (‖compOpCLM h - K‖ + ‖K (normSymmMonomial hα n)‖) <
          B * ‖compOpCLM h - K‖ + ε :=
      (tendsto_order.mp hlim).2 _ (by linarith)
    refine Filter.limsup_le_of_le hcobdd ?_
    filter_upwards [eventually_ge_atTop 1, hev_upper] with n hn hlt
    have hn_pos : 0 < ‖symmMonomial hα.le n‖ := norm_symmMonomial_pos hα hn
    have hfn : ‖compOpCLM h (normSymmMonomial hα n)‖ ≤
        ‖compOpCLM h - K‖ + ‖K (normSymmMonomial hα n)‖ := by
      have hop : ‖(compOpCLM h - K) (normSymmMonomial hα n)‖ ≤ ‖compOpCLM h - K‖ := by
        simpa [norm_normSymmMonomial_of_one_le hα hn] using
          (compOpCLM h - K).le_opNorm (normSymmMonomial hα n)
      have htri : ‖compOpCLM h (normSymmMonomial hα n)‖ - ‖K (normSymmMonomial hα n)‖ ≤
          ‖(compOpCLM h - K) (normSymmMonomial hα n)‖ :=
        norm_sub_norm_le _ _
      linarith
    have ha_eq : a n = c n * ‖compOpCLM h (normSymmMonomial hα n)‖ := by
      dsimp only [a, c]
      rw [normSymmMonomial_def, map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn_pos.le]
      field_simp [hn_pos.ne']
    have hc_nn : 0 ≤ c n := mul_nonneg (by positivity) hn_pos.le
    exact (ha_eq ▸ mul_le_mul_of_nonneg_left hfn hc_nn).trans hlt.le
  calc
    A * Filter.limsup a atTop = B⁻¹ * Filter.limsup a atTop := by rw [hAB]
    _ ≤ B⁻¹ * (B * ‖compOpCLM h - K‖) := mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hB_pos.le)
    _ = ‖compOpCLM h - K‖ := inv_mul_cancel_left₀ hB_pos.ne' _

private lemma essentialNorm_compOpCLM_le_limsup_symmPow {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm ≤
      (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α *
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖) atTop := by
  let A : ℝ := (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α
  have hA_pos : 0 < A := by positivity
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖
  let S : ℝ := Filter.limsup a atTop
  have hbdd := isBoundedUnder_rpow_mul_norm_compOpCLM_symmMonomial hα hφ h
  have hS_nn : 0 ≤ S := by
    refine Filter.le_limsup_of_frequently_le ?_ hbdd
    exact Eventually.frequently (Eventually.of_forall fun n ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_nonneg _))
  obtain ⟨r, hr, _, hwirt, hval, _, hnorm_limsup, _⟩ := exists_cesaroRadialDilation_approx hα
  let hr' : ∀ k, r k ∈ Ico (0 : ℝ) 1 := fun k ↦ ⟨(hr k).1.le, (hr k).2⟩
  let L : ℕ → HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    fun n ↦ cesaroRadialDilationCLM hα.le r hr' n
  let u : ℕ → ℝ :=
    fun k ↦ 2 * (k : ℝ) ^ α * harmonicBlochRadialWeight k α (harmonicBlochRadialPeak (k + 1) α)
  have hu_inv_lim : Tendsto (fun k : ℕ ↦ (u k)⁻¹) atTop (𝓝 A) := by
    have hB : 2 * (2 * α / Real.exp 1) ^ α ≠ 0 := by positivity
    dsimp only [A]
    rw [← inv_two_mul_rpow_two_mul_div_exp hα]
    exact ((tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ hα).const_mul 2
      |>.congr fun k ↦ by dsimp [u]; ring).inv₀ hB
  let M₁ : ℝ := ‖compOpCLM h (symmMonomial hα.le 1)‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hderiv_bd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ M₁ := fun z hz ↦ by
    have hw := (compOpCLM h (symmMonomial hα.le 1)).harmonicBlochWeight_le_norm hz
    rw [harmonicBlochWeight_congr α (fun _ hw' ↦
      compOpCLM_symmMonomial_apply_of_mem hα hφ h 1 hw') hz,
      harmonicBlochWeight_symmPowFun α hφ le_rfl hz] at hw
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ :=
      mul_nonneg (Real.rpow_nonneg (by
        rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [norm_nonneg z]) α) (norm_nonneg _)
    dsimp [M₁]
    linarith
  have hmain : ∀ ε : ℝ, 0 < ε → (compOpCLM h).essentialNorm ≤ (A + ε) * (S + ε) := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu_inv_lim).2 (A + ε) (by linarith))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (by linarith : S < S + ε) hbdd)
    let N : ℕ := max 2 (max N₁ N₂)
    have hN₁_le : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_max_right 2 _)
    have hN₂_le : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_max_right 2 _)
    let rN : ℝ := harmonicBlochRadialPeak N α
    have hrN : rN ∈ Ico (0 : ℝ) 1 :=
      ⟨harmonicBlochRadialPeak_nonneg N α, harmonicBlochRadialPeak_lt_one N hα⟩
    have ht₀ : ‖φ 0‖ ∈ Ico (0 : ℝ) 1 :=
      ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_zero_right] using hφ.zero_mem_ball⟩
    have htail_bd : ∀ z ∈ ball (0 : ℂ) 1, rN < ‖φ z‖ →
        bloWeightRatio α φ z ≤ (A + ε) * (S + ε) := by
      intro z hz hrN_lt
      have hφz : ‖φ z‖ ∈ Ico (0 : ℝ) 1 :=
        ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_zero_right] using hφ.apply_mem_ball hz⟩
      obtain ⟨k, hk1, hlo, hhi⟩ := exists_mem_radialPeak_Icc hα hφz
      have hNk : N ≤ k := by
        by_contra hlt
        have hkN : k + 1 ≤ N := by omega
        have hle := monotone_harmonicBlochRadialPeak hα hkN
        linarith
      have huk_pos : 0 < u k :=
        mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) α))
          (harmonicBlochRadialWeight_peak_succ_pos hk1 hα)
      have hstep : u k * bloWeightRatio α φ z ≤ a k := by
        calc
          u k * bloWeightRatio α φ z
            ≤ (k : ℝ) ^ (α - 1) * harmonicBlochWeight α (symmPowFun φ k) z :=
              two_mul_rpow_radialWeight_succ_mul_bloWeightRatio_le hα hφ hk1 hz hlo hhi
          _ = (k : ℝ) ^ (α - 1) *
                harmonicBlochWeight α (compOpCLM h (symmMonomial hα.le k)) z := by
              rw [harmonicBlochWeight_congr α (fun _ hw ↦
                compOpCLM_symmMonomial_apply_of_mem hα hφ h k hw) hz]
          _ ≤ a k := mul_le_mul_of_nonneg_left
              ((compOpCLM h (symmMonomial hα.le k)).harmonicBlochWeight_le_norm hz) (by positivity)
      calc
        bloWeightRatio α φ z = (u k)⁻¹ * (u k * bloWeightRatio α φ z) := by
          field_simp [huk_pos.ne']
        _ ≤ (u k)⁻¹ * a k := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr huk_pos.le)
        _ ≤ (A + ε) * (S + ε) := mul_le_mul (hN₁ k (hN₁_le.trans hNk)).le
            (hN₂ k (hN₂_le.trans hNk)).le
            (mul_nonneg (by positivity) (norm_nonneg _)) (by positivity)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let η : ℝ := δ / (2 + (A + ε) * (S + ε) + 1)
    have hη_pos : 0 < η := div_pos hδ (by positivity)
    obtain ⟨n₁, hn₁⟩ := hval ‖φ 0‖ ht₀ η hη_pos
    obtain ⟨n₂, hn₂⟩ := hwirt rN hrN (η / M₁) (div_pos hη_pos hM₁_pos)
    have hnorm_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun m : ℕ ↦ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L m‖) :=
      ⟨(2 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun m ↦ by
        calc
          ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L m‖
            ≤ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α)‖ + ‖L m‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le
              (norm_cesaroRadialDilationCLM_le_one hα.le r hr' m)
          _ = 2 := by norm_num)⟩
    obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hnorm_limsup (by linarith : 1 < 1 + η))
        hnorm_bdd)
    let n : ℕ := max n₁ (max n₂ n₃)
    have hL_cpt : IsCompactOperator ((compOpCLM h).comp (L n)) :=
      (isCompactOperator_cesaroRadialDilationCLM hα r hr' n).clm_comp (compOpCLM h)
    have hess_le : (compOpCLM h).essentialNorm ≤ ‖compOpCLM h - (compOpCLM h).comp (L n)‖ :=
      ContinuousLinearMap.essentialNorm_le_norm_sub _ hL_cpt
    have hop_le : ‖compOpCLM h - (compOpCLM h).comp (L n)‖ ≤
        2 * η + (A + ε) * (S + ε) * (1 + η) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
      by_cases hf0 : ‖f‖ = 0
      · rw [norm_eq_zero.mp hf0, map_zero, norm_zero, mul_zero]
      have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      let c : ℂ := (‖f‖ : ℂ)
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hf_pos.ne'
      let f₁ : HarmonicBlochSpace α := c⁻¹ • f
      have hf₁_norm : ‖f₁‖ ≤ 1 := by
        dsimp only [f₁, c]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
          inv_mul_cancel₀ hf_pos.ne']
      let g : HarmonicBlochSpace α := f₁ - L n f₁
      have hg_eq : (compOpCLM h - (compOpCLM h).comp (L n)) f₁ = compOpCLM h g :=
        (map_sub (compOpCLM h) f₁ (L n f₁)).symm
      have hg0 : ‖compOpCLM h g 0‖ ≤ η := by
        rw [compOpCLM_apply_of_mem h g (mem_ball_self one_pos)]
        exact (hn₁ n (le_max_left _ _) f₁ hf₁_norm (φ 0)
          (by rw [mem_closedBall_zero_iff])).le
      have hg_sem : (compOpCLM h g).seminorm ≤ η + (A + ε) * (S + ε) * (1 + η) := by
        refine ((compOpCLM h g).seminorm_le_iff).mpr fun z hz ↦ ?_
        by_cases hcase : ‖φ z‖ ≤ rN
        · have hw : harmonicBlochWeight α (compOpCLM h g) z =
              (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ *
                (‖planarWirtingerDeriv g (φ z)‖ + ‖planarWirtingerDerivBar g (φ z)‖) := by
            rw [harmonicBlochWeight_congr α (fun _ hw' ↦ compOpCLM_apply_of_mem h g hw') hz]
            exact harmonicBlochWeight_comp_of_differentiableAt α
              (g.differentiableAt_real (hφ.apply_mem_ball hz)) (hφ.differentiableAt hz)
          have hwirt_lt : ‖planarWirtingerDeriv g (φ z)‖ + ‖planarWirtingerDerivBar g (φ z)‖ ≤
              η / M₁ :=
            (hn₂ n (le_trans (le_max_left n₂ n₃) (le_max_right n₁ _)) f₁ hf₁_norm (φ z)
              (mem_closedBall_zero_iff.mpr hcase)).le
          have h1 : harmonicBlochWeight α (compOpCLM h g) z ≤ M₁ * (η / M₁) := by
            rw [hw]
            exact mul_le_mul (hderiv_bd z hz) hwirt_lt (by positivity) hM₁_pos.le
          rw [mul_div_cancel₀ _ hM₁_pos.ne'] at h1
          exact h1.trans (le_add_of_nonneg_right (by positivity))
        · push Not at hcase
          rw [harmonicBlochWeight_compOpCLM_eq hφ h g hz]
          have hg_norm : ‖g‖ ≤ 1 + η := by
            calc
              ‖g‖ ≤ ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n‖ * ‖f₁‖ :=
                (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - L n).le_opNorm f₁
              _ ≤ (1 + η) * 1 := mul_le_mul
                  (hn₃ n (le_trans (le_max_right n₂ n₃) (le_max_right n₁ _))).le hf₁_norm
                  (norm_nonneg _) (by positivity)
              _ = 1 + η := mul_one _
          have hgw : harmonicBlochWeight α g (φ z) ≤ 1 + η :=
            (g.harmonicBlochWeight_le_norm (hφ.apply_mem_ball hz)).trans hg_norm
          have h2 : bloWeightRatio α φ z * harmonicBlochWeight α g (φ z) ≤
              (A + ε) * (S + ε) * (1 + η) :=
            mul_le_mul (htail_bd z hz hcase) hgw
              (harmonicBlochWeight_nonneg α g (hφ.apply_mem_ball hz)) (by positivity)
          exact h2.trans (le_add_of_nonneg_left hη_pos.le)
      have hf₁_bd : ‖(compOpCLM h - (compOpCLM h).comp (L n)) f₁‖ ≤
          2 * η + (A + ε) * (S + ε) * (1 + η) := by
        rw [hg_eq, norm_eq_norm_zero_add_seminorm]
        linarith
      have hf_eq : f = c • f₁ := by
        dsimp only [f₁]
        rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      calc
        ‖(compOpCLM h - (compOpCLM h).comp (L n)) f‖
          = ‖f‖ * ‖(compOpCLM h - (compOpCLM h).comp (L n)) f₁‖ := by
            conv_lhs => rw [hf_eq]
            rw [map_smul, norm_smul]
            dsimp only [c]
            rw [Complex.norm_real, Real.norm_of_nonneg hf_pos.le]
        _ ≤ ‖f‖ * (2 * η + (A + ε) * (S + ε) * (1 + η)) :=
            mul_le_mul_of_nonneg_left hf₁_bd hf_pos.le
        _ = (2 * η + (A + ε) * (S + ε) * (1 + η)) * ‖f‖ := mul_comm _ _
    have hη_bound : (2 + (A + ε) * (S + ε)) * η ≤ δ := by
      dsimp [η]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    calc
      (compOpCLM h).essentialNorm ≤ 2 * η + (A + ε) * (S + ε) * (1 + η) := hess_le.trans hop_le
      _ = (A + ε) * (S + ε) + (2 + (A + ε) * (S + ε)) * η := by ring
      _ ≤ (A + ε) * (S + ε) + δ := by linarith
  have hlim_ε : Tendsto (fun ε : ℝ ↦ (A + ε) * (S + ε)) (𝓝[>] 0) (𝓝 (A * S)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (A + ε) * (S + ε)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim_ε (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hmain))

/-- Theorem 2.11 (, `symmMonomial` form): for `0 < α`, an analytic self-map `φ`, and
a bounded composition operator `C_φ` on `HarmonicBlochSpace α`, the essential norm of `C_φ` equals
`(1 / 2) * (e / (2 * α)) ^ α * limsup_{n → ∞} n ^ (α - 1) * ‖C_φ (z^n + z̄^n)‖_{HB(α)}`. -/
theorem essentialNorm_compOpCLM_eq_limsup_symmPow {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm =
      (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α *
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * ‖compOpCLM h (symmMonomial hα.le n)‖) atTop :=
  le_antisymm (essentialNorm_compOpCLM_le_limsup_symmPow hα hφ h)
    (essentialNorm_compOpCLM_ge_limsup_symmPow hα h)

/-- Theorem 2.11 (, `symmPowFun` form): equivalent essential-norm formula expressed
directly via `(harmonicBlochENorm α (symmPowFun φ n)).toReal`. -/
theorem essentialNorm_compOpCLM_eq_limsup_symmPowFun {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm =
      (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α *
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) * (harmonicBlochENorm α (symmPowFun φ n)).toReal)
          atTop := by
  rw [essentialNorm_compOpCLM_eq_limsup_symmPow hα hφ h]
  congr 1
  exact Filter.limsup_congr (Eventually.of_forall fun n ↦ by
    rw [(norm_compOpCLM_symmMonomial_eq_toReal_enorm hα hφ h n).2])

/-- Theorem 2.11 (, unconditional `1 ≤ α` form): for `1 ≤ α` and any analytic
self-map `φ` of the unit disc, the essential norm of `C_φ` on `HarmonicBlochSpace α` equals
`(1 / 2) * (e / (2 * α)) ^ α * limsup_{n → ∞} n ^ (α - 1) * ‖C_φ (z^n + z̄^n)‖_{HB(α)}`. -/
theorem essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) :
    (compOpCLM (hasBoundedCompOp_of_one_le hα hφ)).essentialNorm =
      (1 / 2 : ℝ) * (Real.exp 1 / (2 * α)) ^ α *
        Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ (α - 1) *
            ‖compOpCLM (hasBoundedCompOp_of_one_le hα hφ)
              (symmMonomial (zero_le_one.trans hα) n)‖) atTop :=
  essentialNorm_compOpCLM_eq_limsup_symmPow (zero_lt_one.trans_le hα) hφ
    (hasBoundedCompOp_of_one_le hα hφ)

end EssentialNormCharacterization

/-! ### Section 5: `0 < α < 1` Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Analytic self-map `z ↦ (1 / 4) * (1 - z) ^ (1 / 2)` demonstrating that for `α = 1 / 4`,
finiteness (and vanishing) of `limsup_{n → ∞} n ^ (α - 1) * ‖φ^n + φ̄^n‖_{HB(α)}` does not imply
boundedness of `C_φ` on `HarmonicBlochSpace α`. -/
noncomputable def counterexampleSelfMap (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (1 - z) ^ (1 / 2 : ℂ)

/-- Function-level unfolding of `counterexampleSelfMap`. -/
lemma counterexampleSelfMap_def :
    counterexampleSelfMap = fun z ↦ (1 / 4 : ℂ) * (1 - z) ^ (1 / 2 : ℂ) := by
  funext z; rw [counterexampleSelfMap]

/-- Pointwise evaluation of `counterexampleSelfMap`. -/
@[simp, grind =]
lemma counterexampleSelfMap_apply (z : ℂ) :
    counterexampleSelfMap z = (1 / 4 : ℂ) * (1 - z) ^ (1 / 2 : ℂ) := by
  rw [counterexampleSelfMap_def]

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [sub_re, one_re]
  linarith

private lemma hasDerivAt_counterexampleSelfMap {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt counterexampleSelfMap (-(1 / 8 : ℂ) * (1 - z) ^ (-(1 / 2 : ℂ))) z := by
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hcpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (1 - z) ^ ((1 / 2 : ℂ) - 1) * (-1 : ℂ)) z :=
    hsub.cpow_const (one_sub_mem_slitPlane_of_mem_ball hz)
  have hmul : HasDerivAt counterexampleSelfMap
      ((1 / 4 : ℂ) * ((1 / 2 : ℂ) * (1 - z) ^ ((1 / 2 : ℂ) - 1) * (-1 : ℂ))) z := by
    rw [counterexampleSelfMap_def]
    exact hcpow.const_mul (1 / 4 : ℂ)
  refine hmul.congr_deriv ?_
  have hexp : ((1 / 2 : ℂ) - 1) = -(1 / 2 : ℂ) := by ring
  rw [hexp]
  ring

private lemma norm_counterexampleSelfMap_le_half {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖counterexampleSelfMap z‖ ≤ 1 / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1z : ‖1 - z‖ ≤ 4 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ ≤ 1 + 1 := by simp [hz.le]
      _ ≤ 4 := by norm_num
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [counterexampleSelfMap_apply, norm_mul, hc, Complex.norm_cpow_real]
  have hrpow : ‖1 - z‖ ^ (1 / 2 : ℝ) ≤ 2 := by
    calc ‖1 - z‖ ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) h1z (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [hquarter]
  linarith

private lemma norm_deriv_counterexampleSelfMap {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv counterexampleSelfMap z‖ = (1 / 8 : ℝ) * ‖1 - z‖ ^ (-(1 / 2 : ℝ)) := by
  rw [(hasDerivAt_counterexampleSelfMap hz).deriv, norm_mul]
  have hc : (-(1 / 2 : ℂ)) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  have h8 : ‖-(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  rw [h8, hc, Complex.norm_cpow_real]
  ring_nf

/-- `counterexampleSelfMap` is an analytic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isAnalyticSelfMap_counterexampleSelfMap : IsAnalyticSelfMap counterexampleSelfMap := by
  refine (isAnalyticSelfMap_iff _).mpr
    ⟨fun z hz ↦ (hasDerivAt_counterexampleSelfMap hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_counterexampleSelfMap_le_half hz).trans_lt (by norm_num)

private lemma harmonicBlochWeight_counterexample_le {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight (1 / 4) (symmPowFun counterexampleSelfMap n) z ≤
      (n : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (one_sub_mem_slitPlane_of_mem_ball hz))
  have hprod : ‖counterexampleSelfMap z‖ * ‖deriv counterexampleSelfMap z‖ = 1 / 32 := by
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [counterexampleSelfMap_apply, norm_mul, h4, hc, Complex.norm_cpow_real,
      norm_deriv_counterexampleSelfMap hz]
    calc
      1 / 4 * ‖1 - z‖ ^ (1 / 2 : ℝ) * (1 / 8 * ‖1 - z‖ ^ (-(1 / 2 : ℝ)))
        = 1 / 32 * (‖1 - z‖ ^ (1 / 2 : ℝ) * ‖1 - z‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 / 32 * ‖1 - z‖ ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1z_pos]
      _ = 1 / 32 := by simp
  have hpow : ‖counterexampleSelfMap z‖ ^ (n - 1) =
      ‖counterexampleSelfMap z‖ * ‖counterexampleSelfMap z‖ ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hpow_le : ‖counterexampleSelfMap z‖ ^ (n - 2) ≤ (1 / 2 : ℝ) ^ (n - 2) :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_counterexampleSelfMap_le_half hz) (n - 2)
  have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [norm_nonneg z]
  have hw_nn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_nonneg h1z_nn _
  have hw_le : (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one h1z_nn (by nlinarith [sq_nonneg ‖z‖]) (by norm_num)
  rw [harmonicBlochWeight_symmPowFun (1 / 4) isAnalyticSelfMap_counterexampleSelfMap hn1 hz, hpow]
  have hstep : 2 * (n : ℝ) * (‖counterexampleSelfMap z‖ * ‖counterexampleSelfMap z‖ ^ (n - 2)) *
      (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * ‖deriv counterexampleSelfMap z‖ =
      2 * (n : ℝ) * (‖counterexampleSelfMap z‖ * ‖deriv counterexampleSelfMap z‖) *
        (‖counterexampleSelfMap z‖ ^ (n - 2) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ)) := by ring
  rw [hstep, hprod]
  have hmul : ‖counterexampleSelfMap z‖ ^ (n - 2) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) ≤
      (1 / 2 : ℝ) ^ (n - 2) := by
    calc ‖counterexampleSelfMap z‖ ^ (n - 2) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ)
        ≤ (1 / 2 : ℝ) ^ (n - 2) * 1 := mul_le_mul hpow_le hw_le hw_nn (by positivity)
      _ = (1 / 2 : ℝ) ^ (n - 2) := mul_one _
  have h2pow : (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  rw [h2pow]
  have h1 : 2 * (n : ℝ) * (1 / 32) *
      (‖counterexampleSelfMap z‖ ^ (n - 2) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ)) ≤
      2 * (n : ℝ) * (1 / 32) * (1 / 2 : ℝ) ^ (n - 2) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  linarith [show 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 2) by positivity]

/-- For every `n ≥ 2`, `symmPowFun counterexampleSelfMap n` satisfies the harmonic `(1 / 4)`-Bloch
bound. -/
theorem satisfiesHarmonicBlochBound_counterexampleSelfMap_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesHarmonicBlochBound (1 / 4) (symmPowFun counterexampleSelfMap n) :=
  satisfiesHarmonicBlochBound_iff.mpr ⟨(n : ℝ) * (1 / 2 : ℝ) ^ n, fun _ hz ↦
    harmonicBlochWeight_counterexample_le hn hz⟩

/-- For `α = 1 / 4`, the real weighted symmetric-power norms of `counterexampleSelfMap` converge to
`0` as `n → ∞` (hence their real `limsup` is `0`). -/
theorem tendsto_rpow_mul_toReal_enorm_counterexampleSelfMap :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 4 : ℝ) - 1) *
      (harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap n)).toReal)
      atTop (𝓝 0) := by
  have hdec : Tendsto (fun n : ℕ ↦ (3 : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).const_mul 3
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    rw [pow_one, one_div, inv_pow, div_eq_mul_inv]
  refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n _ ↦
    mul_nonneg (by positivity) ENNReal.toReal_nonneg) ?_ hdec
  filter_upwards [eventually_ge_atTop 2] with n hn
  let g := mkOfHarmonicOnNhd (1 / 4) (symmPowFun counterexampleSelfMap n)
    (harmonicOnNhd_symmPowFun isAnalyticSelfMap_counterexampleSelfMap n)
    (satisfiesHarmonicBlochBound_counterexampleSelfMap_of_two_le hn)
  have heq : EqOn (g : ℂ → ℂ) (symmPowFun counterexampleSelfMap n) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ mkOfHarmonicOnNhd_of_mem (1 / 4) _ _ _ hw
  have hg_enorm : (harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap n)).toReal =
      ‖g‖ := by
    rw [← harmonicBlochENorm_congr_ball (1 / 4) heq, ← norm_eq_harmonicBlochENorm_toReal]
  have hg0 : ‖g 0‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [heq (mem_ball_self one_pos), symmPowFun_apply]
    calc ‖counterexampleSelfMap 0 ^ n + star (counterexampleSelfMap 0) ^ n‖
        ≤ ‖counterexampleSelfMap 0 ^ n‖ + ‖star (counterexampleSelfMap 0) ^ n‖ := norm_add_le _ _
      _ = 2 * ‖counterexampleSelfMap 0‖ ^ n := by rw [norm_pow, norm_pow, norm_star]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_counterexampleSelfMap_le_half (mem_ball_self one_pos)) n) zero_le_two
  have hg_sem : g.seminorm ≤ (n : ℝ) * (1 / 2 : ℝ) ^ n :=
    (g.seminorm_le_iff).mpr fun z hz ↦ by
      rw [harmonicBlochWeight_congr (1 / 4) heq hz]
      exact harmonicBlochWeight_counterexample_le hn hz
  have hg_norm : ‖g‖ ≤ 3 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    rw [norm_eq_norm_zero_add_seminorm]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h2n : 2 * (1 / 2 : ℝ) ^ n ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
      nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
    linarith
  have hrpow_le : (n : ℝ) ^ ((1 / 4 : ℝ) - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  rw [hg_enorm]
  calc (n : ℝ) ^ ((1 / 4 : ℝ) - 1) * ‖g‖
      ≤ 1 * (3 * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) :=
        mul_le_mul hrpow_le hg_norm (norm_nonneg g) zero_le_one
    _ = 3 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := one_mul _

/-- For `α = 1 / 4`, the `ℝ≥0∞`-valued weighted symmetric-power extended norms of
`counterexampleSelfMap` converge to `0` as `n → ∞` (hence their `limsup` is `0 < ⊤`). -/
theorem tendsto_rpow_mul_enorm_counterexampleSelfMap :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 / 4 : ℝ) - 1)) *
      harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap n))
      atTop (𝓝 0) := by
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp
    tendsto_rpow_mul_toReal_enorm_counterexampleSelfMap
  rw [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_toReal_enorm_symmPowFun (satisfiesHarmonicBlochBound_counterexampleSelfMap_of_two_le hn)]

/-- Both the `ℝ≥0∞` and `ℝ` `limsup` quantities in Theorem 2.11 vanish for `counterexampleSelfMap`
at `α = 1 / 4`. -/
theorem limsup_rpow_mul_enorm_counterexampleSelfMap_eq_zero :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((1 / 4 : ℝ) - 1)) *
        harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap n)) atTop = 0 ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 4 : ℝ) - 1) *
        (harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap n)).toReal) atTop = 0 :=
  ⟨tendsto_rpow_mul_enorm_counterexampleSelfMap.limsup_eq,
    tendsto_rpow_mul_toReal_enorm_counterexampleSelfMap.limsup_eq⟩

/-- At `n = 1` and `α = 1 / 4`, `symmPowFun counterexampleSelfMap 1` fails the harmonic Bloch
bound (`harmonicBlochENorm = ⊤`). -/
theorem not_satisfiesHarmonicBlochBound_counterexampleSelfMap_one :
    ¬ SatisfiesHarmonicBlochBound (1 / 4) (symmPowFun counterexampleSelfMap 1) ∧
      harmonicBlochENorm (1 / 4) (symmPowFun counterexampleSelfMap 1) = ⊤ := by
  have hnot : ¬ SatisfiesHarmonicBlochBound (1 / 4) (symmPowFun counterexampleSelfMap 1) := by
    rw [satisfiesHarmonicBlochBound_iff]
    rintro ⟨C, hC⟩
    let M : ℝ := max 2 (4 * C + 1)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by linarith
    let t : ℝ := M ^ (-4 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos _
    have ht_lt_one : t < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    let z : ℂ := ((1 - t : ℝ) : ℂ)
    have hz_norm : ‖z‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hz_mem : z ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith
    have h1z : ‖1 - z‖ = t := by
      have heq : (1 : ℂ) - z = (t : ℂ) := by
        dsimp [z]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have h1_sub_sq : t ≤ 1 - ‖z‖ ^ 2 := by
      rw [hz_norm]; nlinarith
    have hrpow_ge : t ^ (1 / 4 : ℝ) ≤ (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow ht_pos.le h1_sub_sq (by norm_num)
    have hw_eq : harmonicBlochWeight (1 / 4) (symmPowFun counterexampleSelfMap 1) z =
        (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
      rw [harmonicBlochWeight_symmPowFun (1 / 4) isAnalyticSelfMap_counterexampleSelfMap
        le_rfl hz_mem, norm_deriv_counterexampleSelfMap hz_mem, h1z]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      ring
    have ht_eval : t ^ (-(1 / 4 : ℝ)) = M := by
      dsimp [t]
      rw [← Real.rpow_mul hM_pos.le]
      norm_num
    have hge : M / 4 ≤ harmonicBlochWeight (1 / 4) (symmPowFun counterexampleSelfMap 1) z := by
      rw [hw_eq]
      calc
        M / 4 = (1 / 4 : ℝ) * (t ^ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
          rw [← Real.rpow_add ht_pos, show (1 / 4 : ℝ) + -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num,
            ht_eval]
          ring
        _ ≤ (1 / 4 : ℝ) * ((1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_ge (by positivity)) (by norm_num)
        _ = (1 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (1 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by ring
    have hle := hC z hz_mem
    have hMC : 4 * C + 1 ≤ M := le_max_right _ _
    linarith
  refine ⟨hnot, ?_⟩
  rw [← not_lt_top_iff, harmonicBlochENorm_lt_top_iff,
    ← satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top]
  exact hnot

/-- `counterexampleSelfMap` does not induce a bounded composition operator on
`HarmonicBlochSpace (1 / 4)`. -/
theorem not_hasBoundedCompOp_counterexampleSelfMap :
    ¬ HasBoundedCompOp (1 / 4) counterexampleSelfMap := fun h ↦
  not_satisfiesHarmonicBlochBound_counterexampleSelfMap_one.1
    (((hasBoundedCompOp_iff_bddAbove_rpow_mul_norm (by norm_num)
      isAnalyticSelfMap_counterexampleSelfMap).mp h).1 1 le_rfl)

/-- Non-degenerate involutive disc automorphism `z ↦ ((1 / 2) - z) / (1 - (1 / 2) * z)` serving as
a joint intended-domain witness for all `α > 0`. -/
noncomputable def involutionHalfSelfMap (z : ℂ) : ℂ :=
  ((1 / 2 : ℂ) - z) / (1 - (1 / 2 : ℂ) * z)

/-- Function-level unfolding of `involutionHalfSelfMap`. -/
lemma involutionHalfSelfMap_def :
    involutionHalfSelfMap = fun z ↦ ((1 / 2 : ℂ) - z) / (1 - (1 / 2 : ℂ) * z) := by
  funext z; rw [involutionHalfSelfMap]

/-- Pointwise evaluation of `involutionHalfSelfMap`. -/
@[simp, grind =]
lemma involutionHalfSelfMap_apply (z : ℂ) :
    involutionHalfSelfMap z = ((1 / 2 : ℂ) - z) / (1 - (1 / 2 : ℂ) * z) := by
  rw [involutionHalfSelfMap_def]

private lemma norm_denom_involutionHalf_bounds {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / 2 < ‖1 - (1 / 2 : ℂ) * z‖ ∧ ‖1 - (1 / 2 : ℂ) * z‖ < 3 / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hmul : ‖(1 / 2 : ℂ) * z‖ < 1 / 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  refine ⟨?_, ?_⟩
  · have hrev := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * z)
    rw [norm_one] at hrev
    linarith
  · have htri := norm_sub_le (1 : ℂ) ((1 / 2 : ℂ) * z)
    rw [norm_one] at htri
    linarith

private lemma one_sub_norm_sq_involutionHalf {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖involutionHalfSelfMap z‖ ^ 2 =
      (3 / 4 : ℝ) * (1 - ‖z‖ ^ 2) / ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - (1 / 2 : ℂ) * z‖ :=
    lt_trans (by norm_num) (norm_denom_involutionHalf_bounds hz).1
  have hsq : ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 - ‖(1 / 2 : ℂ) - z‖ ^ 2 =
      (3 / 4 : ℝ) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im,
      one_re, one_im, div_ofNat_re, div_ofNat_im]
    ring
  rw [involutionHalfSelfMap_apply, norm_div, div_pow,
    one_sub_div (pow_ne_zero 2 hden_pos.ne'), hsq]

private lemma hasDerivAt_involutionHalfSelfMap {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt involutionHalfSelfMap (-(3 / 4 : ℂ) / (1 - (1 / 2 : ℂ) * z) ^ 2) z := by
  have hden_ne : 1 - (1 / 2 : ℂ) * z ≠ 0 := norm_ne_zero_iff.mp
    (lt_trans (by norm_num) (norm_denom_involutionHalf_bounds hz).1).ne'
  have hnum : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) - w) (-1 : ℂ) z :=
    ((hasDerivAt_const z (1 / 2 : ℂ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - (1 / 2 : ℂ) * w) (-(1 / 2 : ℂ)) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (1 / 2 : ℂ))).congr_deriv
      (by ring)
  rw [involutionHalfSelfMap_def]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  congr 1
  ring

/-- `involutionHalfSelfMap` is an analytic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem isAnalyticSelfMap_involutionHalfSelfMap : IsAnalyticSelfMap involutionHalfSelfMap := by
  refine (isAnalyticSelfMap_iff _).mpr
    ⟨fun z hz ↦ (hasDerivAt_involutionHalfSelfMap hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ ?_⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [norm_nonneg z]
  have hden : 0 < ‖1 - (1 / 2 : ℂ) * z‖ :=
    lt_trans (by norm_num) (norm_denom_involutionHalf_bounds hz).1
  have hpos : 0 < 1 - ‖involutionHalfSelfMap z‖ ^ 2 := by
    rw [one_sub_norm_sq_involutionHalf hz]; positivity
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (involutionHalfSelfMap z)]

private lemma involutionHalfSelfMap_involutive {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    involutionHalfSelfMap (involutionHalfSelfMap z) = z := by
  have hz_ne : 1 - (1 / 2 : ℂ) * z ≠ 0 := norm_ne_zero_iff.mp
    (lt_trans (by norm_num) (norm_denom_involutionHalf_bounds hz).1).ne'
  set d : ℂ := 1 - (1 / 2 : ℂ) * z
  have hnum : (1 / 2 : ℂ) - ((1 / 2 : ℂ) - z) / d = (3 / 4 : ℂ) * z / d := by
    rw [sub_div' hz_ne]; congr 1; dsimp [d]; ring
  have hden : 1 - (1 / 2 : ℂ) * (((1 / 2 : ℂ) - z) / d) = (3 / 4 : ℂ) / d := by
    rw [mul_div_assoc', one_sub_div hz_ne]; congr 1; dsimp [d]; ring
  rw [involutionHalfSelfMap_apply, involutionHalfSelfMap_apply]
  change ((1 / 2 : ℂ) - ((1 / 2 : ℂ) - z) / d) / (1 - (1 / 2 : ℂ) * (((1 / 2 : ℂ) - z) / d)) = z
  rw [hnum, hden, div_div_div_cancel_right₀ hz_ne, mul_div_cancel_left₀ z (by norm_num)]

private lemma bloWeightRatio_involutionHalf_le {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bloWeightRatio α involutionHalfSelfMap z ≤ 3 ^ α * 3 := by
  obtain ⟨hd_lo, hd_hi⟩ := norm_denom_involutionHalf_bounds hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [norm_nonneg z]
  have h1φ : 0 < 1 - ‖involutionHalfSelfMap z‖ ^ 2 := by
    rw [one_sub_norm_sq_involutionHalf hz]; positivity
  have hq : (1 - ‖z‖ ^ 2) / (1 - ‖involutionHalfSelfMap z‖ ^ 2) ≤ 3 := by
    rw [one_sub_norm_sq_involutionHalf hz]
    have hden_sq : ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 ≤ 9 / 4 := by nlinarith
    have hrewrite : (1 - ‖z‖ ^ 2) / ((3 / 4 : ℝ) * (1 - ‖z‖ ^ 2) / ‖1 - (1 / 2 : ℂ) * z‖ ^ 2) =
        (4 / 3 : ℝ) * ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 := by
      field_simp [h1z.ne']
    rw [hrewrite]
    linarith
  have hd_norm : ‖deriv involutionHalfSelfMap z‖ ≤ 3 := by
    rw [(hasDerivAt_involutionHalfSelfMap hz).deriv, norm_div, norm_pow,
      show ‖-(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    have hden_sq : (1 / 4 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [bloWeightRatio_apply, ← Real.div_rpow h1z.le h1φ.le]
  exact mul_le_mul (Real.rpow_le_rpow (div_nonneg h1z.le h1φ.le) hq hα.le) hd_norm
    (norm_nonneg _) (by positivity)

/-- `involutionHalfSelfMap` induces a bounded composition operator on `HarmonicBlochSpace α` for
every `α > 0`. -/
theorem hasBoundedCompOp_involutionHalfSelfMap {α : ℝ} (hα : 0 < α) :
    HasBoundedCompOp α involutionHalfSelfMap :=
  (hasBoundedCompOp_iff_bloWeightRatio_bdd hα isAnalyticSelfMap_involutionHalfSelfMap).mpr
    ⟨3 ^ α * 3, fun _ hz ↦ bloWeightRatio_involutionHalf_le hα hz⟩

/-- `involutionHalfSelfMap` induces a bounded composition operator on
`LittleHarmonicBlochSpace α` for every `α > 0`. -/
theorem hasBoundedLittleCompOp_involutionHalfSelfMap {α : ℝ} (hα : 0 < α) :
    HasBoundedLittleCompOp α involutionHalfSelfMap := by
  refine (hasBoundedLittleCompOp_iff_forall_mem isAnalyticSelfMap_involutionHalfSelfMap).mpr
    fun f ↦ satisfiesLittleHarmonicBlochBound_iff_forall_lt.mpr fun ε hε ↦ ?_
  let M : ℝ := 3 ^ α * 3
  have hM_pos : 0 < M := by positivity
  have hf_lit := (mem_littleHarmonicBlochSubmodule_iff).mp f.2
  obtain ⟨s, hs, hs_lt⟩ :=
    satisfiesLittleHarmonicBlochBound_iff_forall_lt.mp hf_lit (ε / M) (div_pos hε hM_pos)
  let r : ℝ := max (1 / 2) (1 - (1 - s ^ 2) / 6)
  have hr : r ∈ Ico (0 : ℝ) 1 := by
    refine ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
    have hs_sq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    linarith
  refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
  have h1z : 1 - ‖z‖ ^ 2 ≤ (1 - s ^ 2) / 3 := by
    have hzr : 1 - ‖z‖ ≤ (1 - s ^ 2) / 6 := by
      have : 1 - (1 - s ^ 2) / 6 ≤ ‖z‖ := le_trans (le_max_right _ _) hrz
      linarith
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [norm_nonneg z]
  have hs_le : s ≤ ‖involutionHalfSelfMap z‖ := by
    obtain ⟨hd_lo, _⟩ := norm_denom_involutionHalf_bounds hz
    have hden_sq : (1 / 4 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 := by nlinarith
    have h1z_pos : 0 ≤ 1 - ‖z‖ ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hz; nlinarith [norm_nonneg z]
    have h1φ : 1 - ‖involutionHalfSelfMap z‖ ^ 2 ≤ 3 * (1 - ‖z‖ ^ 2) := by
      rw [one_sub_norm_sq_involutionHalf hz, div_le_iff₀ (by positivity)]
      nlinarith
    have hsq : s ^ 2 ≤ ‖involutionHalfSelfMap z‖ ^ 2 := by linarith
    nlinarith [hs.1, norm_nonneg (involutionHalfSelfMap z)]
  rw [harmonicBlochWeight_comp_eq_bloWeightRatio_mul α isAnalyticSelfMap_involutionHalfSelfMap
    (f : HarmonicBlochSpace α) hz]
  calc
    bloWeightRatio α involutionHalfSelfMap z *
        harmonicBlochWeight α (f : HarmonicBlochSpace α) (involutionHalfSelfMap z)
      < M * (ε / M) := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (bloWeightRatio_involutionHalf_le hα hz)
        (hs_lt _ (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz) hs_le)
        (harmonicBlochWeight_nonneg α _ (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz))
        hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Joint intended-domain witness theorem: for every `α > 0`, `involutionHalfSelfMap` is a
non-rotation analytic self-map (`involutionHalfSelfMap 0 = 1 / 2`) inducing bounded, non-compact
composition operators on both `HarmonicBlochSpace α` and `LittleHarmonicBlochSpace α` that are
bounded below in both seminorm and norm. -/
theorem involutionHalfSelfMap_joint_witness {α : ℝ} (hα : 0 < α) :
    IsAnalyticSelfMap involutionHalfSelfMap ∧
      involutionHalfSelfMap 0 = 1 / 2 ∧
      HasBoundedCompOp α involutionHalfSelfMap ∧
      HasBoundedLittleCompOp α involutionHalfSelfMap ∧
      IsSeminormBoundedBelow α (compOpCLM (hasBoundedCompOp_involutionHalfSelfMap hα)) ∧
      IsNormBoundedBelow α (compOpCLM (hasBoundedCompOp_involutionHalfSelfMap hα)) ∧
      0 < (compOpCLM (hasBoundedCompOp_involutionHalfSelfMap hα)).essentialNorm ∧
      0 < (littleCompOpCLM (hasBoundedLittleCompOp_involutionHalfSelfMap hα)).essentialNorm := by
  let h := hasBoundedCompOp_involutionHalfSelfMap hα
  let h_lit := hasBoundedLittleCompOp_involutionHalfSelfMap hα
  let T := compOpCLM h
  let T_lit := littleCompOpCLM h_lit
  have hT_inv : ∀ f : HarmonicBlochSpace α, T (T f) = f := fun f ↦
    ext_on_ball fun z hz ↦ by
      rw [compOpCLM_apply_of_mem h _ hz,
        compOpCLM_apply_of_mem h f (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz),
        involutionHalfSelfMap_involutive hz]
  have hT_comp : T.comp T = ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) := by
    ext1 f; exact hT_inv f
  have hT_lit_comp : T_lit.comp T_lit = ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) := by
    ext1 f
    refine Subtype.ext (ext_on_ball fun z hz ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, coe_littleCompOpCLM_apply_of_mem h_lit _ hz,
      coe_littleCompOpCLM_apply_of_mem h_lit f
        (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz),
      involutionHalfSelfMap_involutive hz, ContinuousLinearMap.id_apply]
  let M : ℝ := 3 ^ α * 3
  have hM_pos : 0 < M := by positivity
  have hsem_le : ∀ g : HarmonicBlochSpace α, (T g).seminorm ≤ M * g.seminorm := fun g ↦
    ((T g).seminorm_le_iff).mpr fun z hz ↦ by
      rw [harmonicBlochWeight_compOpCLM_eq isAnalyticSelfMap_involutionHalfSelfMap h g hz]
      exact mul_le_mul (bloWeightRatio_involutionHalf_le hα hz)
        (g.harmonicBlochWeight_le_seminorm
          (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz))
        (harmonicBlochWeight_nonneg α g
          (isAnalyticSelfMap_involutionHalfSelfMap.apply_mem_ball hz)) hM_pos.le
  have hsem_below : IsSeminormBoundedBelow α T :=
    (isSeminormBoundedBelow_iff _ _).mpr ⟨M⁻¹, inv_pos.mpr hM_pos, fun f ↦ by
      have h1 : f.seminorm ≤ M * (T f).seminorm := by
        simpa [hT_inv f] using hsem_le (T f)
      calc M⁻¹ * f.seminorm ≤ M⁻¹ * (M * (T f).seminorm) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
        _ = (T f).seminorm := inv_mul_cancel_left₀ hM_pos.ne' _⟩
  have hT_norm_pos : 0 < ‖T‖ := by
    have hc := compOpCLM_const isAnalyticSelfMap_involutionHalfSelfMap.mapsTo h 1
    have hle := T.le_opNorm (const α 1)
    rw [hc, norm_const, norm_one, mul_one] at hle
    linarith
  have hnorm_below : IsNormBoundedBelow α T :=
    (isNormBoundedBelow_iff _ _).mpr ⟨‖T‖⁻¹, inv_pos.mpr hT_norm_pos, fun f ↦ by
      have h1 : ‖f‖ ≤ ‖T‖ * ‖T f‖ := by
        simpa [hT_inv f] using T.le_opNorm (T f)
      calc ‖T‖⁻¹ * ‖f‖ ≤ ‖T‖⁻¹ * (‖T‖ * ‖T f‖) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_norm_pos.le)
        _ = ‖T f‖ := inv_mul_cancel_left₀ hT_norm_pos.ne' _⟩
  have hess_pos : 0 < T.essentialNorm := by
    refine lt_of_le_of_ne T.essentialNorm_nonneg fun heq ↦ ?_
    have hcpt : IsCompactOperator T :=
      ContinuousLinearMap.essentialNorm_eq_zero_iff.mp heq.symm
    have hid_cpt : IsCompactOperator (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α)) := by
      rw [← hT_comp]; exact hcpt.clm_comp T
    have hlim : Tendsto (fun k : ℕ ↦ ‖normSymmMonomial hα (k + 1)‖) atTop (𝓝 0) :=
      (tendsto_compact_normSymmMonomial_zero hα hid_cpt).comp (tendsto_add_atTop_nat 1)
    have hconst : Tendsto (fun k : ℕ ↦ ‖normSymmMonomial hα (k + 1)‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦
        (norm_normSymmMonomial_of_one_le hα (Nat.le_add_left 1 k)).symm
    linarith [tendsto_nhds_unique hlim hconst]
  have hess_lit_pos : 0 < T_lit.essentialNorm := by
    refine lt_of_le_of_ne T_lit.essentialNorm_nonneg fun heq ↦ ?_
    have hcpt : IsCompactOperator T_lit :=
      ContinuousLinearMap.essentialNorm_eq_zero_iff.mp heq.symm
    have hid_cpt : IsCompactOperator (ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α)) := by
      rw [← hT_lit_comp]; exact hcpt.clm_comp T_lit
    have hlim : Tendsto (fun k : ℕ ↦ ‖littleNormSymmMonomial hα (k + 1)‖) atTop (𝓝 0) :=
      (tendsto_compact_littleNormSymmMonomial_zero hα hid_cpt).comp (tendsto_add_atTop_nat 1)
    have hconst : Tendsto (fun k : ℕ ↦ ‖littleNormSymmMonomial hα (k + 1)‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun k ↦
        (norm_littleNormSymmMonomial_of_one_le hα (Nat.le_add_left 1 k)).symm
    linarith [tendsto_nhds_unique hlim hconst]
  exact ⟨isAnalyticSelfMap_involutionHalfSelfMap, by simp, h, h_lit, hsem_below, hnorm_below,
    hess_pos, hess_lit_pos⟩

/-- Counterexample to the reversed-sign quantitative inequality written in the proof of
Theorem 2.8 (`main.tex:445–446`): for `α = 3`, `φ = involutionHalfSelfMap`, and
`f = monomial (by norm_num : (0 : ℝ) ≤ 3) 1`, `C_φ` is seminorm bounded below on `HB(3)` and
`‖f‖ = 1`, while `1 + ((1 - ‖φ 0‖)^{-α + 1} - 1) / (-α + 1) = -(1 / 2) < 0`, falsifying the
claimed upper bound for every seminorm lower-bound constant `δ > 0`. -/
theorem not_rpow_sign_ineq_involutionHalfSelfMap :
    let h := hasBoundedCompOp_involutionHalfSelfMap (by norm_num : (0 : ℝ) < 3)
    let f : HarmonicBlochSpace 3 := monomial (by norm_num : (0 : ℝ) ≤ 3) 1
    IsSeminormBoundedBelow 3 (compOpCLM h) ∧
      1 + ((1 - ‖involutionHalfSelfMap 0‖) ^ (-(3 : ℝ) + 1) - 1) / (-(3 : ℝ) + 1) =
        -(1 / 2) ∧
      ∀ δ : ℝ, 0 < δ →
        ¬ (‖f‖ ≤ (‖compOpCLM h f‖ / δ) *
          (1 + ((1 - ‖involutionHalfSelfMap 0‖) ^ (-(3 : ℝ) + 1) - 1) / (-(3 : ℝ) + 1))) := by
  have hsem : IsSeminormBoundedBelow 3
      (compOpCLM (hasBoundedCompOp_involutionHalfSelfMap (by norm_num : (0 : ℝ) < 3))) :=
    (involutionHalfSelfMap_joint_witness (by norm_num : (0 : ℝ) < 3)).2.2.2.2.1
  have hval0 : involutionHalfSelfMap 0 = (1 / 2 : ℂ) := by simp
  have hnorm0 : ‖involutionHalfSelfMap 0‖ = (1 / 2 : ℝ) := by
    rw [hval0]; norm_num
  have hmult : 1 + ((1 - ‖involutionHalfSelfMap 0‖) ^ (-(3 : ℝ) + 1) - 1) /
      (-(3 : ℝ) + 1) = -(1 / 2) := by
    rw [hnorm0, show (-(3 : ℝ) + 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  refine ⟨hsem, hmult, fun δ hδ hle ↦ ?_⟩
  rw [hmult] at hle
  have hf_norm : ‖monomial (by norm_num : (0 : ℝ) ≤ 3) 1‖ = 1 :=
    norm_monomial_one (by norm_num : (0 : ℝ) ≤ 3)
  have hnonpos : (‖compOpCLM (hasBoundedCompOp_involutionHalfSelfMap (by norm_num : (0 : ℝ) < 3))
      (monomial (by norm_num : (0 : ℝ) ≤ 3) 1)‖ / δ) * -(1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (norm_nonneg _) hδ.le) (by norm_num)
  linarith

end CounterexampleAndWitness

end Papers.arxiv_2202_04326

end
