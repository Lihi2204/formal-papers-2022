module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.FellerBoundary
public import Papers.arxiv_2204_09354.ExampleB.Resolvent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation

/-!
# Example B Exit Laws, Excessive Functions, and Regular Feller Boundaries

Formalizes the exit-law decompositions, small-`λ` excessive limits, ODE/boundary uniqueness,
exact generator-kernel characterization, and regular Feller boundary classification for
Section 6.2 (`\eqref{exa2:5a}`–`\eqref{exa2:7}`, , `konkusarchiv.tex`,
ll. 955–977, 1034–1055) of Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws,
and limit theorems on graphs*, `arXiv:2204.09354`:

* Exit laws `exaBEll1` (`ℓ_λ^1`) and `exaBEll2` (`ℓ_λ^2`), resolvent decompositions
  `exaBResolvent_eq_general`, `exaBResolvent_eq_ell`, and `exaBConcatResolvent_eq_ell`.
* Excessive limit functions `exaBPhi1` (`ϕ^1`) and `exaBPhi2` (`ϕ^2`), mass denominator
  `exaBMassDenom`, small-`λ` convergence `tendsto_exaBEll_nhdsGT_zero`, ODE/boundary uniqueness
  `eq_of_intervalDeriv2_eq_of_exaBF`, `IsExcessive`, and `IsExitLaw`.
* Exact trivial-kernel characterization `ker_exaBGenerator_eq_bot_iff`, regular Feller boundaries
  for two exits (`hasRegularFellerBoundary_exaBResolvent_two`) and one exit
  (`hasRegularFellerBoundary_exaBResolvent_one_left`,
  `hasRegularFellerBoundary_exaBResolvent_one_right`), and boundary failure when
  `exaBMassDenom = 0` (`not_hasRegularFellerBoundary_of_massDenom_zero`).
-/

@[expose] public section

noncomputable section

open Filter Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators Topology

namespace Papers.arxiv_2204_09354

section ExitLawsAndBoundaries

/-- First exit law `ℓ_λ^1(x) = (c / Δ) (a_{2,2} exp(√(2λ) x) - a_{2,1} exp(-√(2λ) x))`. -/
def exaBEll1 (r : ℝ) (_hr : 0 < r) (p c q d lam : ℝ) : C(IntervalI r, ℝ) :=
  (c / exaDet p c q d r lam) • exaDet1C r lam q d

/-- Second exit law `ℓ_λ^2(x) = (d / Δ) (a_{1,1} exp(-√(2λ) x) - a_{1,2} exp(√(2λ) x))`. -/
def exaBEll2 (r : ℝ) (_hr : 0 < r) (p c q d lam : ℝ) : C(IntervalI r, ℝ) :=
  (d / exaDet p c q d r lam) • exaDet2C r lam p c

@[simp] theorem exaBEll1_apply (r : ℝ) (hr : 0 < r) (p c q d lam : ℝ) (x : IntervalI r) :
    exaBEll1 r hr p c q d lam x =
      (c / exaDet p c q d r lam) * exaDet1 q d r lam (x : ℝ) := rfl

@[simp] theorem exaBEll2_apply (r : ℝ) (hr : 0 < r) (p c q d lam : ℝ) (x : IntervalI r) :
    exaBEll2 r hr p c q d lam x =
      (d / exaDet p c q d r lam) * exaDet2 p c lam (x : ℝ) := rfl

/-- General resolvent decomposition
`R_λ g = (-F_1 h_λ / Δ) • Δ_1 + (-F_2 h_λ / Δ) • Δ_2 + h_λ`. -/
theorem exaBResolvent_eq_general {r : ℝ} (hr : 0 < r) (p c q d : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) :
    exaBResolvent r hr p c q d lam g =
      ((-exaBF1 r hr p c (exaBH r hr lam g)) / exaDet p c q d r lam) • exaDet1C r lam q d +
        ((-exaBF2 r hr q d (exaBH r hr lam g)) / exaDet p c q d r lam) • exaDet2C r lam p c +
        exaBH r hr lam g := by
  ext x; have hneg := exaB_eq_neg_exaBF hr p c q d hlam g
  rw [exaBResolvent_of_pos r hr p c q d hlam, exaBResolventOp_apply, hneg.1, hneg.2]; rfl

/-- Exit-law decomposition `R_λ g = (b_1 / c) • ℓ_λ^1 + (b_2 / d) • ℓ_λ^2 + h_λ` when
`c ≠ 0` and `d ≠ 0`. -/
theorem exaBResolvent_eq_ell (r : ℝ) (hr : 0 < r) (p : ℝ) {c : ℝ} (hc : c ≠ 0) (q : ℝ)
    {d : ℝ} (hd : d ≠ 0) {lam : ℝ} (hlam : 0 < lam) (g : C(IntervalI r, ℝ)) :
    exaBResolvent r hr p c q d lam g =
      (exaB1CLM r hr p c lam g / c) • exaBEll1 r hr p c q d lam +
        (exaB2CLM r hr q d lam g / d) • exaBEll2 r hr p c q d lam + exaBH r hr lam g := by
  ext x; rw [exaBResolvent_of_pos r hr p c q d hlam, exaBResolventOp_apply]
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, exaBEll1_apply,
    exaBEll2_apply]; field_simp [hc, hd]

/-- Concatenated resolvent decomposition on `IntervalI r` when `c ≠ 0` and `d ≠ 0`. -/
theorem exaBConcatResolvent_eq_ell (r : ℝ) (hr : 0 < r) (p : ℝ) {c : ℝ} (hc : c ≠ 0) (c' q : ℝ)
    {d : ℝ} (hd : d ≠ 0) (d' : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(IntervalI r ⊕ Fin 2, ℝ)) (x : IntervalI r) :
    exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inl x) =
      exaBResolvent r hr p c q d lam (exaBInlRestrict r g) x +
        (c' / c) * exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inr 0) *
          exaBEll1 r hr p c q d lam x +
        (d' / d) * exaBConcatResolvent r hr p c c' q d d' lam g (Sum.inr 1) *
          exaBEll2 r hr p c q d lam x := by
  rw [exaBConcatResolvent_of_pos r hr p c c' q d d' hlam, exaBConcatResolventOp_apply_inl,
    exaBResolvent_of_pos r hr p c q d hlam, exaBConcatResolventOp_apply_inr,
    exaBConcatResolventOp_apply_inr, exaBEll1_apply, exaBEll2_apply]
  field_simp [hc, hd]

/-- Common denominator `c d r + (1 - q) c + (1 - p) d` of the excessive limit functions. -/
def exaBMassDenom (p c q d r : ℝ) : ℝ := c * d * r + (1 - q) * c + (1 - p) * d

theorem exaBMassDenom_def (p c q d r : ℝ) :
    exaBMassDenom p c q d r = c * d * r + (1 - q) * c + (1 - p) * d := rfl

lemma exaBMassDenom_pos_iff {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 < exaBMassDenom p c q d r ↔ (0 < c ∧ 0 < d) ∨ (0 < c ∧ q < 1) ∨ (0 < d ∧ p < 1) := by
  rw [exaBMassDenom_def]; constructor
  · intro h; by_contra hnot; push Not at hnot; rcases hnot with ⟨hcd, hcq, hdp⟩
    have h1 : c * d * r = 0 := hc.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hc0 ↦
      by simp [le_antisymm (hcd hc0) hd]
    have h2 : (1 - q) * c = 0 := hc.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hc0 ↦
      by simp [le_antisymm hq.2 (hcq hc0)]
    have h3 : (1 - p) * d = 0 := hd.eq_or_lt.elim (fun h0 ↦ by simp [← h0]) fun hd0 ↦
      by simp [le_antisymm hp.2 (hdp hd0)]
    linarith
  · rintro (⟨hc0, hd0⟩ | ⟨hc0, hq1⟩ | ⟨hd0, hp1⟩)
    · have h1 : 0 < c * d * r := mul_pos (mul_pos hc0 hd0) hr
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) hc, mul_nonneg (sub_nonneg.mpr hp.2) hd]
    · nlinarith [mul_nonneg (mul_nonneg hc hd) hr.le, mul_nonneg (sub_nonneg.mpr hp.2) hd,
        mul_pos (sub_pos.mpr hq1) hc0]
    · nlinarith [mul_nonneg (mul_nonneg hc hd) hr.le, mul_nonneg (sub_nonneg.mpr hq.2) hc,
        mul_pos (sub_pos.mpr hp1) hd0]

/-- First excessive limit function `ϕ^1(x) = c (d(r - x) + 1 - q) / exaBMassDenom`. -/
def exaBPhi1 (r : ℝ) (_hr : 0 < r) (p c q d : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ c * (d * (r - (x : ℝ)) + (1 - q)) / exaBMassDenom p c q d r, by fun_prop⟩

/-- Second excessive limit function `ϕ^2(x) = d (c x + 1 - p) / exaBMassDenom`. -/
def exaBPhi2 (r : ℝ) (_hr : 0 < r) (p c q d : ℝ) : C(IntervalI r, ℝ) :=
  ⟨fun x ↦ d * (c * (x : ℝ) + (1 - p)) / exaBMassDenom p c q d r, by fun_prop⟩

@[simp] theorem exaBPhi1_apply (r : ℝ) (hr : 0 < r) (p c q d : ℝ) (x : IntervalI r) :
    exaBPhi1 r hr p c q d x =
      c * (d * (r - (x : ℝ)) + (1 - q)) / exaBMassDenom p c q d r := rfl

@[simp] theorem exaBPhi2_apply (r : ℝ) (hr : 0 < r) (p c q d : ℝ) (x : IntervalI r) :
    exaBPhi2 r hr p c q d x =
      d * (c * (x : ℝ) + (1 - p)) / exaBMassDenom p c q d r := rfl

theorem exaBPhi1_add_exaBPhi2 {r : ℝ} (_hr : 0 < r) {p c q d : ℝ}
    (hM : exaBMassDenom p c q d r ≠ 0) :
    exaBPhi1 r _hr p c q d + exaBPhi2 r _hr p c q d = 1 := by
  ext x; simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, exaBPhi1_apply,
    exaBPhi2_apply]
  rw [exaBMassDenom_def] at hM ⊢
  rw [← add_div, div_eq_one_iff_eq hM]; ring

theorem exaBPhi_bounds {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hM : 0 < exaBMassDenom p c q d r) :
    0 ≤ exaBPhi1 r hr p c q d ∧ exaBPhi1 r hr p c q d ≤ 1 ∧
      0 ≤ exaBPhi2 r hr p c q d ∧ exaBPhi2 r hr p c q d ≤ 1 := by
  have h1 : 0 ≤ exaBPhi1 r hr p c q d := ContinuousMap.zero_le_iff.mpr fun x ↦ by
    rw [exaBPhi1_apply]
    exact div_nonneg (mul_nonneg hc (add_nonneg (mul_nonneg hd (sub_nonneg.mpr x.2.2))
      (sub_nonneg.mpr hq.2))) hM.le
  have h2 : 0 ≤ exaBPhi2 r hr p c q d := ContinuousMap.zero_le_iff.mpr fun x ↦ by
    rw [exaBPhi2_apply]
    exact div_nonneg (mul_nonneg hd (add_nonneg (mul_nonneg hc x.2.1)
      (sub_nonneg.mpr hp.2))) hM.le
  have hsum := exaBPhi1_add_exaBPhi2 hr hM.ne'
  refine ⟨h1, ContinuousMap.le_one_iff.mpr fun x ↦ ?_,
    h2, ContinuousMap.le_one_iff.mpr fun x ↦ ?_⟩
  · have := congrArg (fun g : C(IntervalI r, ℝ) ↦ g x) hsum
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply] at this
    linarith [ContinuousMap.zero_le_iff.mp h2 x]
  · have := congrArg (fun g : C(IntervalI r, ℝ) ↦ g x) hsum
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply] at this
    linarith [ContinuousMap.zero_le_iff.mp h1 x]

theorem exaBEll_nonneg {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ exaBEll1 r hr p c q d lam ∧ 0 ≤ exaBEll2 r hr p c q d lam := by
  have hΔ := exaDet_lt_zero hp hq hc hd hr hlam
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨ContinuousMap.zero_le_iff.mpr fun x ↦ ?_, ContinuousMap.zero_le_iff.mpr fun x ↦ ?_⟩
  · rw [exaBEll1_apply, div_mul_eq_mul_div, div_nonneg_iff]
    refine Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hc ?_, hΔ.le⟩
    have h1 := half_exaDet1_eq q d r lam (x : ℝ)
    have h2 : 0 ≤ (2 * lam * q + d) * Real.sinh (√(2 * lam) * (r - (x : ℝ))) +
        √(2 * lam) * (1 - q) * Real.cosh (√(2 * lam) * (r - (x : ℝ))) :=
      add_nonneg (mul_nonneg (by nlinarith [hq.1])
          (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le (sub_nonneg.mpr x.2.2))))
        (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hq.2)) (Real.cosh_pos _).le)
    linarith
  · rw [exaBEll2_apply, div_mul_eq_mul_div, div_nonneg_iff]
    refine Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hd ?_, hΔ.le⟩
    have h1 := half_exaDet2_eq p c lam (x : ℝ)
    have h2 : 0 ≤ (2 * lam * p + c) * Real.sinh (√(2 * lam) * (x : ℝ)) +
        √(2 * lam) * (1 - p) * Real.cosh (√(2 * lam) * (x : ℝ)) :=
      add_nonneg (mul_nonneg (by nlinarith [hp.1])
          (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le x.2.1)))
        (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hp.2)) (Real.cosh_pos _).le)
    linarith

theorem exaBEll_endpoint_pos {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    (0 < c → 0 < exaBEll1 r hr p c q d lam (intervalZero r hr)) ∧
      (0 < d → 0 < exaBEll2 r hr p c q d lam (intervalRight r hr)) := by
  have hΔ := exaDet_lt_zero hp hq hc hd hr hlam
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun hc0 ↦ ?_, fun hd0 ↦ ?_⟩
  · rw [exaBEll1_apply, div_mul_eq_mul_div, div_pos_iff]
    refine Or.inr ⟨mul_neg_of_pos_of_neg hc0 ?_, hΔ⟩
    have h1 := half_exaDet1_eq q d r lam 0
    rw [sub_zero] at h1; rw [intervalZero_coe]
    rcases le_or_gt q (1 / 2) with hq1 | hq2
    · have ht := mul_pos (mul_pos hs (by linarith : 0 < 1 - q)) (Real.cosh_pos (√(2 * lam) * r))
      have ht0 : 0 ≤ (2 * lam * q + d) * Real.sinh (√(2 * lam) * r) :=
        mul_nonneg (by nlinarith [hq.1]) (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le))
      linarith
    · have ht :=
        mul_pos (by nlinarith : 0 < 2 * lam * q + d) (Real.sinh_pos_iff.mpr (mul_pos hs hr))
      have ht0 : 0 ≤ √(2 * lam) * (1 - q) * Real.cosh (√(2 * lam) * r) :=
        mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hq.2)) (Real.cosh_pos _).le
      linarith
  · rw [exaBEll2_apply, div_mul_eq_mul_div, div_pos_iff]
    refine Or.inr ⟨mul_neg_of_pos_of_neg hd0 ?_, hΔ⟩
    have h1 := half_exaDet2_eq p c lam r
    rw [intervalRight_coe]
    rcases le_or_gt p (1 / 2) with hp1 | hp2
    · have ht := mul_pos (mul_pos hs (by linarith : 0 < 1 - p)) (Real.cosh_pos (√(2 * lam) * r))
      have ht0 : 0 ≤ (2 * lam * p + c) * Real.sinh (√(2 * lam) * r) :=
        mul_nonneg (by nlinarith [hp.1]) (Real.sinh_nonneg_iff.mpr (mul_nonneg hs.le hr.le))
      linarith
    · have ht :=
        mul_pos (by nlinarith : 0 < 2 * lam * p + c) (Real.sinh_pos_iff.mpr (mul_pos hs hr))
      have ht0 : 0 ≤ √(2 * lam) * (1 - p) * Real.cosh (√(2 * lam) * r) :=
        mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hp.2)) (Real.cosh_pos _).le
      linarith

/-- Small-`λ` limits `ℓ_λ^j(x) → ϕ^j(x)` as `λ → 0⁺` when `exaBMassDenom ≠ 0`. -/
theorem tendsto_exaBEll_nhdsGT_zero {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hM : exaBMassDenom p c q d r ≠ 0) (x : IntervalI r) :
    Tendsto (fun lam : ℝ ↦ exaBEll1 r hr p c q d lam x) (𝓝[>] 0)
        (𝓝 (exaBPhi1 r hr p c q d x)) ∧
      Tendsto (fun lam : ℝ ↦ exaBEll2 r hr p c q d lam x) (𝓝[>] 0)
        (𝓝 (exaBPhi2 r hr p c q d x)) := by
  rw [exaBMassDenom_def] at hM
  have hden_ne : 2 * c * d * r + 2 * (1 - q) * c + 2 * (1 - p) * d ≠ 0 := by
    intro h0; apply hM; linarith
  have hden := tendsto_neg_exaDet_div_sqrt p c q d r
  refine ⟨?_, ?_⟩
  · have hdiv := (((tendsto_neg_exaDet1_div_sqrt q d r (x : ℝ)).const_mul c).div hden hden_ne)
    have hlim : c * (2 * d * (r - (x : ℝ)) + 2 * (1 - q)) /
          (2 * c * d * r + 2 * (1 - q) * c + 2 * (1 - p) * d) =
        exaBPhi1 r hr p c q d x := by
      rw [exaBPhi1_apply, exaBMassDenom_def, div_eq_div_iff hden_ne hM]; ring
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [Pi.div_apply]
    rw [exaBEll1_apply, ← mul_div_assoc, div_div_div_cancel_right₀ hs, mul_neg, neg_div_neg_eq]
    ring
  · have hdiv := (((tendsto_neg_exaDet2_div_sqrt p c (x : ℝ)).const_mul d).div hden hden_ne)
    have hlim : d * (2 * c * (x : ℝ) + 2 * (1 - p)) /
          (2 * c * d * r + 2 * (1 - q) * c + 2 * (1 - p) * d) =
        exaBPhi2 r hr p c q d x := by
      rw [exaBPhi2_apply, exaBMassDenom_def, div_eq_div_iff hden_ne hM]; ring
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [Pi.div_apply]
    rw [exaBEll2_apply, ← mul_div_assoc, div_div_div_cancel_right₀ hs, mul_neg, neg_div_neg_eq]
    ring

/-- Properties `(ℓ_λ^j)'' = 2 λ ℓ_λ^j`, `F_1(ℓ_λ^j) = δ_{1,j} c`, `F_2(ℓ_λ^j) = δ_{2,j} d`. -/
theorem exaBEll_ode_and_bcs {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    HasContinuousSecondDeriv r hr (exaBEll1 r hr p c q d lam) ∧
      HasContinuousSecondDeriv r hr (exaBEll2 r hr p c q d lam) ∧
      (∀ x : IntervalI r,
        intervalDeriv2 r hr (exaBEll1 r hr p c q d lam) x =
          2 * lam * exaBEll1 r hr p c q d lam x) ∧
      (∀ x : IntervalI r,
        intervalDeriv2 r hr (exaBEll2 r hr p c q d lam) x =
          2 * lam * exaBEll2 r hr p c q d lam x) ∧
      exaBF1 r hr p c (exaBEll1 r hr p c q d lam) = c ∧
      exaBF1 r hr p c (exaBEll2 r hr p c q d lam) = 0 ∧
      exaBF2 r hr q d (exaBEll1 r hr p c q d lam) = 0 ∧
      exaBF2 r hr q d (exaBEll2 r hr p c q d lam) = d := by
  have h1 := cramer_exp_profile hr p c q d hp hq hc hd hlam c 0
  have h2 := cramer_exp_profile hr p c q d hp hq hc hd hlam 0 d
  dsimp only at h1 h2
  have he1 : (c / exaDet p c q d r lam) • exaDet1C r lam q d +
      ((0 : ℝ) / exaDet p c q d r lam) • exaDet2C r lam p c = exaBEll1 r hr p c q d lam := by
    rw [zero_div, zero_smul, add_zero]; rfl
  have he2 : ((0 : ℝ) / exaDet p c q d r lam) • exaDet1C r lam q d +
      (d / exaDet p c q d r lam) • exaDet2C r lam p c = exaBEll2 r hr p c q d lam := by
    rw [zero_div, zero_smul, zero_add]; rfl
  rw [he1] at h1; rw [he2] at h2
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2⟩

/-- Uniqueness of solutions to `u'' = 2 λ u`, `F_1 u = c_1`, `F_2 u = c_2`. -/
theorem eq_of_intervalDeriv2_eq_of_exaBF {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) {u v : C(IntervalI r, ℝ)}
    (hu : HasContinuousSecondDeriv r hr u) (hv : HasContinuousSecondDeriv r hr v)
    (hu'' : ∀ x : IntervalI r, intervalDeriv2 r hr u x = 2 * lam * u x)
    (hv'' : ∀ x : IntervalI r, intervalDeriv2 r hr v x = 2 * lam * v x)
    (h1 : exaBF1 r hr p c u = exaBF1 r hr p c v)
    (h2 : exaBF2 r hr q d u = exaBF2 r hr q d v) : u = v := by
  have hw_mem : u - v ∈ (exaBGenerator r hr p c q d).domain :=
    ⟨hasContinuousSecondDeriv_sub hu hv,
      by rw [exaBF1_sub p c hu hv, h1, sub_self],
      by rw [exaBF2_sub q d hu hv, h2, sub_self]⟩
  have hw_eq : lam • ((⟨u - v, hw_mem⟩ : (exaBGenerator r hr p c q d).domain) : _) -
      exaBGenerator r hr p c q d ⟨u - v, hw_mem⟩ = 0 := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      exaBGenerator_apply_apply, intervalDeriv2_sub hu hv x, hu'' x, hv'' x,
      ContinuousMap.zero_apply]
    ring
  exact sub_eq_zero.mp (eq_zero_of_smul_sub_eq_zero
    (positiveMaximumPrinciple_exaBGenerator hr hp hq hc hd) hlam hw_eq)

theorem eq_exaBEll_of_char {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) {u : C(IntervalI r, ℝ)} (hu : HasContinuousSecondDeriv r hr u)
    (hu'' : ∀ x : IntervalI r, intervalDeriv2 r hr u x = 2 * lam * u x) :
    (exaBF1 r hr p c u = c → exaBF2 r hr q d u = 0 → u = exaBEll1 r hr p c q d lam) ∧
      (exaBF1 r hr p c u = 0 → exaBF2 r hr q d u = d → u = exaBEll2 r hr p c q d lam) := by
  have h := exaBEll_ode_and_bcs hr hp hq hc hd hlam
  exact ⟨fun h1 h2 ↦ eq_of_intervalDeriv2_eq_of_exaBF hr hp hq hc hd hlam hu h.1 hu'' h.2.2.1
      (h1.trans h.2.2.2.2.1.symm) (h2.trans h.2.2.2.2.2.2.1.symm),
    fun h1 h2 ↦ eq_of_intervalDeriv2_eq_of_exaBF hr hp hq hc hd hlam hu h.2.1 hu'' h.2.2.2.1
      (h1.trans h.2.2.2.2.2.1.symm) (h2.trans h.2.2.2.2.2.2.2.symm)⟩

lemma exaBResolvent_affine_exit {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) (A₀ B₀ : ℝ) :
    let φ : C(IntervalI r, ℝ) := ⟨fun x ↦ A₀ + B₀ * (x : ℝ), by fun_prop⟩
    excessiveExitLaw (exaBResolvent r hr p c q d) φ lam =
      (exaBF1 r hr p c φ / exaDet p c q d r lam) • exaDet1C r lam q d +
        (exaBF2 r hr q d φ / exaDet p c q d r lam) • exaDet2C r lam p c := by
  intro φ
  have hφ := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun x : ℝ ↦ A₀ + B₀ * x) (F' := fun _ ↦ B₀) (F'' := fun _ ↦ 0)
    (fun x ↦ ((hasDerivAt_const x A₀).add ((hasDerivAt_id x).const_mul B₀)).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x B₀) continuous_const
  have hφ_eq : (⟨fun x : IntervalI r ↦ A₀ + B₀ * (x : ℝ),
      (Differentiable.continuous fun x ↦ (((hasDerivAt_const x A₀).add
        ((hasDerivAt_id x).const_mul B₀)).congr_deriv (by ring)).differentiableAt).comp
        continuous_subtype_val⟩ : C(IntervalI r, ℝ)) = φ := by ext x; rfl
  rw [hφ_eq] at hφ
  have hcram := cramer_exp_profile hr p c q d hp hq hc hd hlam
    (exaBF1 r hr p c φ) (exaBF2 r hr q d φ)
  dsimp only at hcram
  let ℓ_rhs := (exaBF1 r hr p c φ / exaDet p c q d r lam) • exaDet1C r lam q d +
    (exaBF2 r hr q d φ / exaDet p c q d r lam) • exaDet2C r lam p c
  let w : C(IntervalI r, ℝ) := φ - ℓ_rhs
  have hw_mem : w ∈ (exaBGenerator r hr p c q d).domain :=
    ⟨hasContinuousSecondDeriv_sub hφ.1 hcram.1,
      by rw [exaBF1_sub p c hφ.1 hcram.1, hcram.2.2.1, sub_self],
      by rw [exaBF2_sub q d hφ.1 hcram.1, hcram.2.2.2, sub_self]⟩
  have hsmul : lam • ((⟨w, hw_mem⟩ : (exaBGenerator r hr p c q d).domain) : _) -
      exaBGenerator r hr p c q d ⟨w, hw_mem⟩ = lam • φ := by
    ext x; change lam * (φ x - ℓ_rhs x) - (1 / 2 : ℝ) * intervalDeriv2 r hr (φ - ℓ_rhs) x =
      lam * φ x
    rw [intervalDeriv2_sub hφ.1 hcram.1 x, hφ.2.2 x, hcram.2.1 x]; ring
  have hleft := (isResolventAt_exaBGenerator hr hp hq hc hd hlam).apply_smul_sub ⟨w, hw_mem⟩
  rw [hsmul, map_smul, ← exaBResolvent_of_pos r hr p c q d hlam] at hleft
  rw [excessiveExitLaw_def, hleft]
  ext x; simp [w, ℓ_rhs]

/-- Lifetime exit law identity `lifetimeExitLaw R λ = ℓ_λ^1 + ℓ_λ^2`. -/
theorem lifetimeExitLaw_exaBResolvent {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {lam : ℝ} (hlam : 0 < lam) :
    lifetimeExitLaw (exaBResolvent r hr p c q d) lam =
      exaBEll1 r hr p c q d lam + exaBEll2 r hr p c q d lam := by
  have h1 := exaBResolvent_affine_exit hr hp hq hc hd hlam 1 0
  dsimp only at h1
  have hφ1 : (⟨fun x : IntervalI r ↦ (1 : ℝ) + 0 * (x : ℝ), by fun_prop⟩ : C(IntervalI r, ℝ)) =
      1 := by ext x; simp
  have hφ_build := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun _ : ℝ ↦ (1 : ℝ)) (F' := fun _ ↦ (0 : ℝ)) (F'' := fun _ ↦ (0 : ℝ))
    (fun x ↦ hasDerivAt_const x 1) (fun x ↦ hasDerivAt_const x 0) continuous_const
  have hc1 : exaBF1 r hr p c 1 = c := by
    rw [exaBF1_def, show (1 : C(IntervalI r, ℝ)) = ⟨fun _ ↦ 1, _⟩ from rfl,
      hφ_build.2.2, hφ_build.2.1]; simp
  have hc2 : exaBF2 r hr q d 1 = d := by
    rw [exaBF2_def, show (1 : C(IntervalI r, ℝ)) = ⟨fun _ ↦ 1, _⟩ from rfl,
      hφ_build.2.2, hφ_build.2.1]; simp
  rw [hφ1, hc1, hc2] at h1
  rw [lifetimeExitLaw_def, ← excessiveExitLaw_def, h1]
  ext x; simp [exaBEll1_apply, exaBEll2_apply]

/-- Identity `excessiveExitLaw R ϕ^j = ℓ^j` whenever `exaBMassDenom ≠ 0`. -/
theorem excessiveExitLaw_exaBPhi {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hM : exaBMassDenom p c q d r ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi1 r hr p c q d) lam =
        exaBEll1 r hr p c q d lam ∧
      excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi2 r hr p c q d) lam =
        exaBEll2 r hr p c q d lam := by
  let M := exaBMassDenom p c q d r
  have h1_aff :=
    exaBResolvent_affine_exit hr hp hq hc hd hlam (c * (d * r + (1 - q)) / M) (-(c * d) / M)
  dsimp only at h1_aff
  have hφ1 : (⟨fun x : IntervalI r ↦ c * (d * r + (1 - q)) / M + (-(c * d) / M) * (x : ℝ),
      by fun_prop⟩ : C(IntervalI r, ℝ)) = exaBPhi1 r hr p c q d := by
    ext x; rw [ContinuousMap.coe_mk, exaBPhi1_apply, show exaBMassDenom p c q d r = M from rfl]
    ring
  have hb1 := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun x : ℝ ↦ c * (d * r + (1 - q)) / M + (-(c * d) / M) * x)
    (F' := fun _ ↦ -(c * d) / M) (F'' := fun _ ↦ 0)
    (fun x ↦ ((hasDerivAt_const x _).add ((hasDerivAt_id x).const_mul _)).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x _) continuous_const
  have hb1_eq : (⟨fun x : IntervalI r ↦ c * (d * r + (1 - q)) / M + (-(c * d) / M) * (x : ℝ),
      _⟩ : C(IntervalI r, ℝ)) = exaBPhi1 r hr p c q d := hφ1
  rw [hb1_eq] at hb1
  have hM' : M ≠ 0 := hM
  have hF11 : exaBF1 r hr p c (exaBPhi1 r hr p c q d) = c := by
    rw [exaBF1_def, hb1.2.2, hb1.2.1, exaBPhi1_apply, intervalZero_coe,
      show exaBMassDenom p c q d r = M from rfl]
    field_simp [hM']; rw [show M = exaBMassDenom p c q d r from rfl, exaBMassDenom_def]; ring
  have hF21 : exaBF2 r hr q d (exaBPhi1 r hr p c q d) = 0 := by
    rw [exaBF2_def, hb1.2.2, hb1.2.1, exaBPhi1_apply, intervalRight_coe,
      show exaBMassDenom p c q d r = M from rfl]
    field_simp [hM']; rw [show M = exaBMassDenom p c q d r from rfl, exaBMassDenom_def]; ring
  rw [hφ1, hF11, hF21] at h1_aff
  have h2_aff := exaBResolvent_affine_exit hr hp hq hc hd hlam (d * (1 - p) / M) (d * c / M)
  dsimp only at h2_aff
  have hφ2 : (⟨fun x : IntervalI r ↦ d * (1 - p) / M + (d * c / M) * (x : ℝ),
      by fun_prop⟩ : C(IntervalI r, ℝ)) = exaBPhi2 r hr p c q d := by
    ext x; rw [ContinuousMap.coe_mk, exaBPhi2_apply, show exaBMassDenom p c q d r = M from rfl]
    ring
  have hb2 := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun x : ℝ ↦ d * (1 - p) / M + (d * c / M) * x)
    (F' := fun _ ↦ d * c / M) (F'' := fun _ ↦ 0)
    (fun x ↦ ((hasDerivAt_const x _).add ((hasDerivAt_id x).const_mul _)).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x _) continuous_const
  have hb2_eq : (⟨fun x : IntervalI r ↦ d * (1 - p) / M + (d * c / M) * (x : ℝ),
      _⟩ : C(IntervalI r, ℝ)) = exaBPhi2 r hr p c q d := hφ2
  rw [hb2_eq] at hb2
  have hF12 : exaBF1 r hr p c (exaBPhi2 r hr p c q d) = 0 := by
    rw [exaBF1_def, hb2.2.2, hb2.2.1, exaBPhi2_apply, intervalZero_coe,
      show exaBMassDenom p c q d r = M from rfl]
    field_simp [hM']; rw [show M = exaBMassDenom p c q d r from rfl, exaBMassDenom_def]; ring
  have hF22 : exaBF2 r hr q d (exaBPhi2 r hr p c q d) = d := by
    rw [exaBF2_def, hb2.2.2, hb2.2.1, exaBPhi2_apply, intervalRight_coe,
      show exaBMassDenom p c q d r = M from rfl]
    field_simp [hM']; rw [show M = exaBMassDenom p c q d r from rfl, exaBMassDenom_def]; ring
  rw [hφ2, hF12, hF22] at h2_aff
  exact ⟨by ext x; simp [h1_aff, exaBEll1_apply], by ext x; simp [h2_aff, exaBEll2_apply]⟩

/-- Excessive property of `exaBPhi1` and `exaBPhi2` whenever `0 < exaBMassDenom`. -/
theorem isExcessive_exaBPhi {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hM : 0 < exaBMassDenom p c q d r) :
    IsExcessive (exaBResolvent r hr p c q d) (exaBPhi1 r hr p c q d) ∧
      IsExcessive (exaBResolvent r hr p c q d) (exaBPhi2 r hr p c q d) := by
  obtain ⟨h1_0, h1_1, h2_0, h2_1⟩ := exaBPhi_bounds hr hp hq hc hd hM
  refine ⟨⟨h1_0, h1_1, fun lam hlam ↦ ?_⟩, ⟨h2_0, h2_1, fun lam hlam ↦ ?_⟩⟩
  · have hnn := (exaBEll_nonneg hr hp hq hc hd hlam).1
    rw [← (excessiveExitLaw_exaBPhi hr hp hq hc hd hM.ne' hlam).1, excessiveExitLaw_def] at hnn
    exact sub_nonneg.mp hnn
  · have hnn := (exaBEll_nonneg hr hp hq hc hd hlam).2
    rw [← (excessiveExitLaw_exaBPhi hr hp hq hc hd hM.ne' hlam).2, excessiveExitLaw_def] at hnn
    exact sub_nonneg.mp hnn

/-- `exaBEll1` is an exit law for `exaBResolvent` whenever `0 < c`. -/
theorem isExitLaw_exaBEll1 {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) (hd : 0 ≤ d) :
    IsExitLaw (exaBResolvent r hr p c q d) (exaBEll1 r hr p c q d) := by
  have hR := (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc.le hd).1
  by_cases hM : 0 < exaBMassDenom p c q d r
  · have hex := (isExcessive_exaBPhi hr hp hq hc.le hd hM).1
    have hnt : ∃ lam : ℝ, 0 < lam ∧
        lam • exaBResolvent r hr p c q d lam (exaBPhi1 r hr p c q d) ≠
          exaBPhi1 r hr p c q d := ⟨1, one_pos, fun heq ↦ by
      have h0 :
          excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi1 r hr p c q d) 1 = 0 := by
        rw [excessiveExitLaw_def, heq, sub_self]
      rw [(excessiveExitLaw_exaBPhi hr hp hq hc.le hd hM.ne' one_pos).1] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq hc.le hd one_pos).1 hc
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
    exact IsExitLaw.congr (IsExcessive.isExitLaw_excessiveExitLaw hex hR hnt)
      (fun _ _ ↦ rfl) fun lam hlam ↦
        (excessiveExitLaw_exaBPhi hr hp hq hc.le hd hM.ne' hlam).1.symm
  · have hd0 : d = 0 := by
      have hnot := mt (exaBMassDenom_pos_iff hr hp hq hc.le hd).mpr hM
      push Not at hnot; exact le_antisymm (hnot.1 hc) hd
    have hlife : ∀ lam : ℝ, 0 < lam →
        exaBEll1 r hr p c q d lam = lifetimeExitLaw (exaBResolvent r hr p c q d) lam := by
      intro lam hlam
      have h := lifetimeExitLaw_exaBResolvent hr hp hq hc.le hd hlam
      have h2 : exaBEll2 r hr p c q d lam = 0 := by ext x; simp [exaBEll2_apply, hd0]
      rw [h2, add_zero] at h; exact h.symm
    have hnc : ¬ IsFellerResolvent.isConservative (exaBResolvent r hr p c q d) := fun hcons ↦ by
      have h0 : lifetimeExitLaw (exaBResolvent r hr p c q d) 1 = 0 := by
        rw [lifetimeExitLaw_def, hcons 1 one_pos, sub_self]
      rw [← hlife 1 one_pos] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq hc.le hd one_pos).1 hc
      rw [h0] at hpos; exact lt_irrefl 0 hpos
    exact IsExitLaw.congr (IsFellerResolvent.isExitLaw_lifetimeExitLaw hR hnc)
      (fun _ _ ↦ rfl) fun lam hlam ↦ hlife lam hlam

/-- `exaBEll2` is an exit law for `exaBResolvent` whenever `0 < d`. -/
theorem isExitLaw_exaBEll2 {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 < d) :
    IsExitLaw (exaBResolvent r hr p c q d) (exaBEll2 r hr p c q d) := by
  have hR := (existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd.le).1
  by_cases hM : 0 < exaBMassDenom p c q d r
  · have hex := (isExcessive_exaBPhi hr hp hq hc hd.le hM).2
    have hnt : ∃ lam : ℝ, 0 < lam ∧
        lam • exaBResolvent r hr p c q d lam (exaBPhi2 r hr p c q d) ≠
          exaBPhi2 r hr p c q d := ⟨1, one_pos, fun heq ↦ by
      have h0 :
          excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi2 r hr p c q d) 1 = 0 := by
        rw [excessiveExitLaw_def, heq, sub_self]
      rw [(excessiveExitLaw_exaBPhi hr hp hq hc hd.le hM.ne' one_pos).2] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq hc hd.le one_pos).2 hd
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
    exact IsExitLaw.congr (IsExcessive.isExitLaw_excessiveExitLaw hex hR hnt)
      (fun _ _ ↦ rfl) fun lam hlam ↦
        (excessiveExitLaw_exaBPhi hr hp hq hc hd.le hM.ne' hlam).2.symm
  · have hc0 : c = 0 := by
      by_contra hcne
      have hnot := mt (exaBMassDenom_pos_iff hr hp hq hc hd.le).mpr hM
      push Not at hnot
      exact absurd hd (not_lt.mpr (hnot.1 (lt_of_le_of_ne hc (Ne.symm hcne))))
    have hlife : ∀ lam : ℝ, 0 < lam →
        exaBEll2 r hr p c q d lam = lifetimeExitLaw (exaBResolvent r hr p c q d) lam := by
      intro lam hlam
      have h := lifetimeExitLaw_exaBResolvent hr hp hq hc hd.le hlam
      have h1 : exaBEll1 r hr p c q d lam = 0 := by ext x; simp [exaBEll1_apply, hc0]
      rw [h1, zero_add] at h; exact h.symm
    have hnc : ¬ IsFellerResolvent.isConservative (exaBResolvent r hr p c q d) := fun hcons ↦ by
      have h0 : lifetimeExitLaw (exaBResolvent r hr p c q d) 1 = 0 := by
        rw [lifetimeExitLaw_def, hcons 1 one_pos, sub_self]
      rw [← hlife 1 one_pos] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq hc hd.le one_pos).2 hd
      rw [h0] at hpos; exact lt_irrefl 0 hpos
    exact IsExitLaw.congr (IsFellerResolvent.isExitLaw_lifetimeExitLaw hR hnc)
      (fun _ _ ↦ rfl) fun lam hlam ↦ hlife lam hlam

lemma exaBGenerator_ker_witness {r : ℝ} (hr : 0 < r) (p c q d : ℝ) (A₀ B₀ : ℝ)
    (h1 : c * A₀ - (1 - p) * B₀ = 0) (h2 : d * (A₀ + B₀ * r) + (1 - q) * B₀ = 0)
    (hne : A₀ ≠ 0 ∨ B₀ ≠ 0) :
    (exaBGenerator r hr p c q d).ker ≠ ⊥ := by
  let f : C(IntervalI r, ℝ) := ⟨fun x ↦ A₀ + B₀ * (x : ℝ), by fun_prop⟩
  have hf_build := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
    (F := fun x : ℝ ↦ A₀ + B₀ * x) (F' := fun _ ↦ B₀) (F'' := fun _ ↦ 0)
    (fun x ↦ ((hasDerivAt_const x A₀).add ((hasDerivAt_id x).const_mul B₀)).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x B₀) continuous_const
  have hf_eq : (⟨fun x : IntervalI r ↦ A₀ + B₀ * (x : ℝ),
      (Differentiable.continuous fun x ↦ (((hasDerivAt_const x A₀).add
        ((hasDerivAt_id x).const_mul B₀)).congr_deriv (by ring)).differentiableAt).comp
        continuous_subtype_val⟩ : C(IntervalI r, ℝ)) = f := by ext x; rfl
  rw [hf_eq] at hf_build
  have hf_mem : f ∈ (exaBGenerator r hr p c q d).domain := by
    refine ⟨hf_build.1, ?_, ?_⟩
    · rw [exaBF1_def, hf_build.2.2, hf_build.2.1]
      change p * 0 - (1 - p) * B₀ + c * (A₀ + B₀ * 0) = 0; linarith
    · rw [exaBF2_def, hf_build.2.2, hf_build.2.1]
      change q * 0 + (1 - q) * B₀ + d * (A₀ + B₀ * r) = 0; linarith
  have hf_ker : f ∈ (exaBGenerator r hr p c q d).ker := LinearPMap.mem_ker_iff.mpr
    ⟨⟨f, hf_mem⟩, rfl, ContinuousMap.ext fun x ↦ by
      rw [exaBGenerator_apply_apply, show (⟨f, hf_mem⟩ : (exaBGenerator r hr p c q d).domain).1 = f
        from rfl, hf_build.2.2 x, mul_zero, ContinuousMap.zero_apply]⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hz := congrArg (fun g : C(IntervalI r, ℝ) ↦ g (intervalZero r hr)) h0
    have hrr := congrArg (fun g : C(IntervalI r, ℝ) ↦ g (intervalRight r hr)) h0
    dsimp [f] at hz hrr
    simp only [mul_zero, add_zero] at hz
    rcases hne with hA | hB
    · exact hA hz
    · rw [hz, zero_add] at hrr; exact hB ((mul_eq_zero.mp hrr).resolve_right hr.ne')
  intro hbot; rw [hbot] at hf_ker; exact hf_ne ((Submodule.mem_bot ℝ).mp hf_ker)

/-- Exact characterization of trivial generator kernel `ker A = ⊥`. -/
theorem ker_exaBGenerator_eq_bot_iff {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (exaBGenerator r hr p c q d).ker = ⊥ ↔
      (0 < c ∧ 0 < d) ∨ (0 < c ∧ q < 1) ∨ (0 < d ∧ p < 1) := by
  rw [← exaBMassDenom_pos_iff hr hp hq hc hd]
  constructor
  · intro hbot
    by_contra hnot; push Not at hnot
    have hM0 : exaBMassDenom p c q d r = 0 := by
      rw [exaBMassDenom_def] at hnot ⊢
      exact le_antisymm hnot (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hc hd) hr.le)
        (mul_nonneg (sub_nonneg.mpr hq.2) hc)) (mul_nonneg (sub_nonneg.mpr hp.2) hd))
    rw [exaBMassDenom_def] at hM0
    have h1_nn : 0 ≤ c * d * r := mul_nonneg (mul_nonneg hc hd) hr.le
    have h2_nn : 0 ≤ (1 - q) * c := mul_nonneg (sub_nonneg.mpr hq.2) hc
    have h3_nn : 0 ≤ (1 - p) * d := mul_nonneg (sub_nonneg.mpr hp.2) hd
    have hcdr : c * d * r = 0 := by linarith
    have hqc : (1 - q) * c = 0 := by linarith
    have hpd : (1 - p) * d = 0 := by linarith
    rcases mul_eq_zero.mp (mul_eq_zero.mp hcdr |>.resolve_right hr.ne') with rfl | rfl
    · rcases eq_or_ne d 0 with rfl | hd_ne
      · exact exaBGenerator_ker_witness hr p 0 q 0 1 0
          (by ring) (by ring) (Or.inl one_ne_zero) hbot
      · have hp1 : p = 1 := by linarith [(mul_eq_zero.mp hpd).resolve_right hd_ne]
        subst hp1
        exact exaBGenerator_ker_witness hr 1 0 q d (1 - q + d * r) (-d)
          (by ring) (by ring) (Or.inr (neg_ne_zero.mpr hd_ne)) hbot
    · rcases eq_or_ne c 0 with rfl | hc_ne
      · exact exaBGenerator_ker_witness hr p 0 q 0 1 0
          (by ring) (by ring) (Or.inl one_ne_zero) hbot
      · have hq1 : q = 1 := by linarith [(mul_eq_zero.mp hqc).resolve_right hc_ne]
        subst hq1
        exact exaBGenerator_ker_witness hr p c 1 0 (1 - p) c
          (by ring) (by ring) (Or.inr hc_ne) hbot
  · intro hM
    rw [LinearPMap.ker_eq_bot']
    rintro ⟨f, hf_c2, hf1, hf2⟩ hAf
    have hf'' : ∀ x : IntervalI r, intervalDeriv2 r hr f x = 0 := fun x ↦ by
      have hx := congrArg (fun g : C(IntervalI r, ℝ) ↦ g x) hAf
      simp only [exaBGenerator_apply_apply, ContinuousMap.zero_apply] at hx; linarith
    have haff := eq_affine_of_intervalDeriv2_eq_zero hf_c2 hf''
    have hfr : f (intervalRight r hr) =
        f (intervalZero r hr) + intervalDeriv r hr f (intervalZero r hr) * r := haff _
    have hd_aff : ∀ x : ℝ, HasDerivAt
        (fun y ↦ f (intervalZero r hr) + intervalDeriv r hr f (intervalZero r hr) * y)
        (intervalDeriv r hr f (intervalZero r hr)) x := fun x ↦
      ((hasDerivAt_const x (f (intervalZero r hr))).add
        ((hasDerivAt_id x).const_mul (intervalDeriv r hr f (intervalZero r hr)))).congr_deriv
        (by ring)
    have hf_eq : ⟨fun x : IntervalI r ↦
        f (intervalZero r hr) + intervalDeriv r hr f (intervalZero r hr) * (x : ℝ),
        by fun_prop⟩ = f := by ext x; exact (haff x).symm
    have hbuild := hasContinuousSecondDeriv_of_hasDerivAt (hr := hr)
      hd_aff (fun x ↦ hasDerivAt_const x _) continuous_const
    rw [hf_eq] at hbuild
    have hf'r : intervalDeriv r hr f (intervalRight r hr) =
        intervalDeriv r hr f (intervalZero r hr) := hbuild.2.1 (intervalRight r hr)
    rw [exaBF1_def, hf'' (intervalZero r hr)] at hf1
    rw [exaBF2_def, hf'' (intervalRight r hr), hf'r, hfr] at hf2
    have hsys1 : exaBMassDenom p c q d r * f (intervalZero r hr) = 0 := by
      rw [exaBMassDenom_def]; linear_combination (1 - q + d * r) * hf1 + (1 - p) * hf2
    have hsys2 : exaBMassDenom p c q d r * intervalDeriv r hr f (intervalZero r hr) = 0 := by
      rw [exaBMassDenom_def]; linear_combination -d * hf1 + c * hf2
    have h0 := (mul_eq_zero.mp hsys1).resolve_left hM.ne'
    have hB := (mul_eq_zero.mp hsys2).resolve_left hM.ne'
    ext x; simp [haff x, h0, hB]

/-- Regular Feller boundary with `2` exit points when `0 < c` and `0 < d`. -/
theorem hasRegularFellerBoundary_exaBResolvent_two {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) (hd : 0 < d) :
    IsFellerBoundaryFamily (exaBResolvent r hr p c q d)
        ![exaBPhi1 r hr p c q d, exaBPhi2 r hr p c q d] ∧
      HasRegularFellerBoundary (exaBResolvent r hr p c q d) 2 := by
  have hM : 0 < exaBMassDenom p c q d r :=
    (exaBMassDenom_pos_iff hr hp hq hc.le hd.le).mpr (Or.inl ⟨hc, hd⟩)
  obtain ⟨_, T, ⟨_, hTgen, hTres⟩, _⟩ :=
    existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc.le hd.le
  have hker_bot : (exaBGenerator r hr p c q d).ker = ⊥ :=
    (ker_exaBGenerator_eq_bot_iff hr hp hq hc.le hd.le).mpr (Or.inl ⟨hc, hd⟩)
  have hker : ∀ f : C(IntervalI r, ℝ),
      (∃ lam : ℝ, 0 < lam ∧ lam • exaBResolvent r hr p c q d lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (by rw [hTres]; exact fun _ _ ↦ rfl)).mpr
      (hTgen.symm ▸ hker_bot)
  have hex := isExcessive_exaBPhi hr hp hq hc.le hd.le hM
  have hnt1 : ∃ lam : ℝ, 0 < lam ∧
      lam • exaBResolvent r hr p c q d lam (exaBPhi1 r hr p c q d) ≠
        exaBPhi1 r hr p c q d := ⟨1, one_pos, fun heq ↦ by
    have h0 : excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi1 r hr p c q d) 1 = 0 := by
      rw [excessiveExitLaw_def, heq, sub_self]
    rw [(excessiveExitLaw_exaBPhi hr hp hq hc.le hd.le hM.ne' one_pos).1] at h0
    have hpos := (exaBEll_endpoint_pos hr hp hq hc.le hd.le one_pos).1 hc
    rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hnt2 : ∃ lam : ℝ, 0 < lam ∧
      lam • exaBResolvent r hr p c q d lam (exaBPhi2 r hr p c q d) ≠
        exaBPhi2 r hr p c q d := ⟨1, one_pos, fun heq ↦ by
    have h0 : excessiveExitLaw (exaBResolvent r hr p c q d) (exaBPhi2 r hr p c q d) 1 = 0 := by
      rw [excessiveExitLaw_def, heq, sub_self]
    rw [(excessiveExitLaw_exaBPhi hr hp hq hc.le hd.le hM.ne' one_pos).2] at h0
    have hpos := (exaBEll_endpoint_pos hr hp hq hc.le hd.le one_pos).2 hd
    rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hfam : IsFellerBoundaryFamily (exaBResolvent r hr p c q d)
      ![exaBPhi1 r hr p c q d, exaBPhi2 r hr p c q d] :=
    ⟨hker, Fin.forall_fin_two.mpr ⟨hex.1, hex.2⟩, Fin.forall_fin_two.mpr ⟨hnt1, hnt2⟩,
      by simp [Fin.sum_univ_two, exaBPhi1_add_exaBPhi2 hr hM.ne']⟩
  exact ⟨hfam, ⟨_, hfam⟩⟩

/-- Regular Feller boundary with `1` exit point when `0 < c`, `d = 0`, `q < 1`. -/
theorem hasRegularFellerBoundary_exaBResolvent_one_left {r : ℝ} (hr : 0 < r) {p c q : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 < c) (hq1 : q < 1) :
    IsFellerBoundaryFamily (exaBResolvent r hr p c q 0) (fun _ : Fin 1 ↦ 1) ∧
      HasRegularFellerBoundary (exaBResolvent r hr p c q 0) 1 := by
  obtain ⟨hR, T, ⟨_, hTgen, hTres⟩, _⟩ :=
    existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc.le le_rfl
  have hker_bot : (exaBGenerator r hr p c q 0).ker = ⊥ :=
    (ker_exaBGenerator_eq_bot_iff hr hp hq hc.le le_rfl).mpr (Or.inr (Or.inl ⟨hc, hq1⟩))
  have hker : ∀ f : C(IntervalI r, ℝ),
      (∃ lam : ℝ, 0 < lam ∧ lam • exaBResolvent r hr p c q 0 lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (by rw [hTres]; exact fun _ _ ↦ rfl)).mpr
      (hTgen.symm ▸ hker_bot)
  have hnt : ∃ lam : ℝ, 0 < lam ∧ lam • exaBResolvent r hr p c q 0 lam 1 ≠ 1 :=
    ⟨1, one_pos, fun heq ↦ by
      have h0 : lifetimeExitLaw (exaBResolvent r hr p c q 0) 1 = 0 := by
        rw [lifetimeExitLaw_def, heq, sub_self]
      have hlife := lifetimeExitLaw_exaBResolvent hr hp hq hc.le le_rfl one_pos
      have h2 : exaBEll2 r hr p c q 0 1 = 0 := by ext x; simp [exaBEll2_apply]
      rw [hlife, h2, add_zero] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq hc.le le_rfl one_pos).1 hc
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hfam : IsFellerBoundaryFamily (exaBResolvent r hr p c q 0) (fun _ : Fin 1 ↦ 1) :=
    ⟨hker, fun _ ↦ IsFellerResolvent.isExcessive_one hR, fun _ ↦ hnt, by simp⟩
  exact ⟨hfam, ⟨_, hfam⟩⟩

/-- Regular Feller boundary with `1` exit point when `c = 0`, `0 < d`, `p < 1`. -/
theorem hasRegularFellerBoundary_exaBResolvent_one_right {r : ℝ} (hr : 0 < r) {p q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hd : 0 < d) (hp1 : p < 1) :
    IsFellerBoundaryFamily (exaBResolvent r hr p 0 q d) (fun _ : Fin 1 ↦ 1) ∧
      HasRegularFellerBoundary (exaBResolvent r hr p 0 q d) 1 := by
  obtain ⟨hR, T, ⟨_, hTgen, hTres⟩, _⟩ :=
    existsUnique_fellerSemigroupC_exaBGenerator hr hp hq le_rfl hd.le
  have hker_bot : (exaBGenerator r hr p 0 q d).ker = ⊥ :=
    (ker_exaBGenerator_eq_bot_iff hr hp hq le_rfl hd.le).mpr (Or.inr (Or.inr ⟨hd, hp1⟩))
  have hker : ∀ f : C(IntervalI r, ℝ),
      (∃ lam : ℝ, 0 < lam ∧ lam • exaBResolvent r hr p 0 q d lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (by rw [hTres]; exact fun _ _ ↦ rfl)).mpr
      (hTgen.symm ▸ hker_bot)
  have hnt : ∃ lam : ℝ, 0 < lam ∧ lam • exaBResolvent r hr p 0 q d lam 1 ≠ 1 :=
    ⟨1, one_pos, fun heq ↦ by
      have h0 : lifetimeExitLaw (exaBResolvent r hr p 0 q d) 1 = 0 := by
        rw [lifetimeExitLaw_def, heq, sub_self]
      have hlife := lifetimeExitLaw_exaBResolvent hr hp hq le_rfl hd.le one_pos
      have h1 : exaBEll1 r hr p 0 q d 1 = 0 := by ext x; simp [exaBEll1_apply]
      rw [hlife, h1, zero_add] at h0
      have hpos := (exaBEll_endpoint_pos hr hp hq le_rfl hd.le one_pos).2 hd
      rw [h0] at hpos; exact lt_irrefl 0 hpos⟩
  have hfam : IsFellerBoundaryFamily (exaBResolvent r hr p 0 q d) (fun _ : Fin 1 ↦ 1) :=
    ⟨hker, fun _ ↦ IsFellerResolvent.isExcessive_one hR, fun _ ↦ hnt, by simp⟩
  exact ⟨hfam, ⟨_, hfam⟩⟩

/-- Failure of regular Feller boundary whenever `exaBMassDenom = 0` (covering `d = 0, q = 1`
and `c = 0, p = 1`). -/
theorem not_hasRegularFellerBoundary_of_massDenom_zero {r : ℝ} (hr : 0 < r) {p c q d : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hM : exaBMassDenom p c q d r = 0) (κ : ℕ) :
    ¬ HasRegularFellerBoundary (exaBResolvent r hr p c q d) κ := by
  obtain ⟨_, T, ⟨_, hTgen, hTres⟩, _⟩ :=
    existsUnique_fellerSemigroupC_exaBGenerator hr hp hq hc hd
  intro hreg
  have hker_bot : (exaBGenerator r hr p c q d).ker = ⊥ := by
    rw [← hTgen]
    exact (IsFellerBoundaryFamily.exists_isFellerBoundaryFamily_iff_ker_generator
      (by rw [hTres]; exact fun _ _ ↦ rfl) κ).mp hreg |>.1
  have hpos := (ker_exaBGenerator_eq_bot_iff hr hp hq hc hd).mp hker_bot
  have hMpos := (exaBMassDenom_pos_iff hr hp hq hc hd).mpr hpos
  linarith

end ExitLawsAndBoundaries

end Papers.arxiv_2204_09354

end
