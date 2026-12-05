module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06619.MetricsAndProximal
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Truncated AGM (ST-AGM): Differentiability, Lipschitz Gradient, and Proximal Operator

Formalization of the Smooth Truncated Amplitude-based Gaussian Metric (ST-AGM) from Section 2.2 of
Chang, Yang, and Marchesini (`arXiv:2211.06619v1`): global real Fréchet differentiability
(including at `x = 0` and the junction circle `‖x‖ = ε √b`), exact global Lipschitz constant
`max 1 ((1 - ε) / ε)` of the gradient via firm nonexpansiveness of the ball projection, global
minimizer preservation `stAgmObj ε f x = 0 ↔ ∀ t, ‖x t‖ = √(f t)`, and the repaired closed-form
proximal mapping with a counterexample to the unparenthesized threshold in `\label{eq:Prox_sol}`.

## Main declarations

- **ST-AGM objective & gradient**: `Papers.arxiv_2211_06619.stAgmScalar`,
  `Papers.arxiv_2211_06619.stAgmScalar_nonneg`,
  `Papers.arxiv_2211_06619.stAgmScalar_eq_zero_iff`,
  `Papers.arxiv_2211_06619.stAgmScalar_le_agmScalar`, `Papers.arxiv_2211_06619.stAgmObj`,
  `Papers.arxiv_2211_06619.stAgmObj_nonneg`, `Papers.arxiv_2211_06619.stAgmObj_eq_zero_iff`,
  `Papers.arxiv_2211_06619.stAgmObj_le_agmObj`, `Papers.arxiv_2211_06619.stAgmGradScalar`,
  `Papers.arxiv_2211_06619.hasFDerivAt_stAgmScalar`,
  `Papers.arxiv_2211_06619.lipschitzWith_stAgmGradScalar`, `Papers.arxiv_2211_06619.stAgmGrad`,
  `Papers.arxiv_2211_06619.hasFDerivAt_stAgmObj`,
  `Papers.arxiv_2211_06619.lipschitzWith_stAgmGrad`,
  `Papers.arxiv_2211_06619.stAgmGrad_eq_zero_iff`.
- **ST-AGM proximal mapping & erratum counterexample**:
  `Papers.arxiv_2211_06619.stAgmProxRadius`, `Papers.arxiv_2211_06619.stAgmProxRadius_nonneg`,
  `Papers.arxiv_2211_06619.stAgmProxRadius_isMinOn`, `Papers.arxiv_2211_06619.proxSTAGM`,
  `Papers.arxiv_2211_06619.proxSTAGM_mem_complexProxSet`,
  `Papers.arxiv_2211_06619.stAgmProxRadiusPaper`, `Papers.arxiv_2211_06619.proxSTAGMPaper`,
  `Papers.arxiv_2211_06619.erratum3_stagm_prox_counterexample`,
  `Papers.arxiv_2211_06619.stagm_witness`.

## Source correspondence

Formalizes lines 305–333 of `main_arxiv.tex` (`arXiv:2211.06619v1`):
- `\label{eq:STAGM}`, `\label{eq:obj-1}`: `stAgmScalar`, `stAgmScalar_le_agmScalar`, `stAgmObj`,
  `stAgmScalar_eq_zero_iff`, `stAgmObj_eq_zero_iff`, `stAgmObj_le_agmObj`, `stAgmGradScalar`,
  `hasFDerivAt_stAgmScalar`, `lipschitzWith_stAgmGradScalar`, `stAgmGrad`, `hasFDerivAt_stAgmObj`,
  `lipschitzWith_stAgmGrad`, `stAgmGrad_eq_zero_iff`.
- `\label{eq:Prox_sol}`: `stAgmProxRadius`, `stAgmProxRadius_isMinOn`, `proxSTAGM`,
  `proxSTAGM_mem_complexProxSet`, `stAgmProxRadiusPaper`, `proxSTAGMPaper`,
  `erratum3_stagm_prox_counterexample`, `stagm_witness`.

## Formalization Notes

* `\label{eq:Prox_sol}` (`main_arxiv.tex`, line 326) prints the branch condition as
  `|y(j)| < \epsilon - \frac{1-\epsilon}{\beta}\sqrt{f(j)}` without parentheses around
  `\epsilon - \frac{1-\epsilon}{\beta}`. At `\epsilon = 1/2`, `\beta = 2`, `f(0) = 1/16`, and
  `y(0) = 1/8`, the literal formula yields `1/4` (proximal objective `1/64 > 1/192`), failing to
  minimize the proximal subproblem (`erratum3_stagm_prox_counterexample`). The repaired condition
  `|y(j)| < (\epsilon - \frac{1-\epsilon}{\beta})\sqrt{f(j)}` gives the true global minimizer for
  all `\epsilon ∈ (0, 1)` and `\beta > 0`
  (`stAgmProxRadius_isMinOn`, `proxSTAGM_mem_complexProxSet`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06619

open scoped RealInnerProductSpace

section STAGM

variable {ι : Type*}

/-- Scalar Smooth Truncated AGM (ST-AGM) loss `M_ε(x, b)`. -/
def stAgmScalar (ε : ℝ) (x : ℂ) (b : ℝ) : ℝ :=
  if ‖x‖ < ε * Real.sqrt b then (1 - ε) / 2 * (b - (1 / ε) * ‖x‖ ^ 2)
  else (1 / 2 : ℝ) * (‖x‖ - Real.sqrt b) ^ 2

/-- Defining formula for `stAgmScalar`. -/
theorem stAgmScalar_def (ε : ℝ) (x : ℂ) (b : ℝ) :
    stAgmScalar ε x b =
      if ‖x‖ < ε * Real.sqrt b then (1 - ε) / 2 * (b - (1 / ε) * ‖x‖ ^ 2)
      else (1 / 2 : ℝ) * (‖x‖ - Real.sqrt b) ^ 2 := (rfl)

private theorem stAgm_cap_pos {ε b : ℝ} {x : ℂ} (hε : ε ∈ Set.Ioo 0 1) (hb : 0 ≤ b)
    (hlt : ‖x‖ < ε * Real.sqrt b) : 0 < (1 - ε) / 2 * (b - (1 / ε) * ‖x‖ ^ 2) := by
  have hε0 := hε.1
  have hsq : ‖x‖ ^ 2 < ε ^ 2 * b := by
    calc ‖x‖ ^ 2 < (ε * Real.sqrt b) ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg x) two_ne_zero
      _ = ε ^ 2 * b := by rw [mul_pow, Real.sq_sqrt hb]
  have hdiv : (1 / ε) * ‖x‖ ^ 2 < ε * b := by rw [one_div, inv_mul_lt_iff₀ hε0]; nlinarith
  exact mul_pos (by linarith [hε.2]) (by nlinarith [hε.2, hb])

/-- For `ε ∈ (0, 1)` and `b ≥ 0`, `stAgmScalar ε x b ≥ 0`. -/
theorem stAgmScalar_nonneg {ε b : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hb : 0 ≤ b) (x : ℂ) :
    0 ≤ stAgmScalar ε x b := by
  rw [stAgmScalar_def]; split_ifs with hlt
  · exact (stAgm_cap_pos hε hb hlt).le
  · positivity

/-- Global minimizer preservation for `stAgmScalar`: for `ε ∈ (0, 1)` and `b ≥ 0`,
`stAgmScalar ε x b = 0` if and only if `‖x‖ = √b`. -/
theorem stAgmScalar_eq_zero_iff {ε b : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hb : 0 ≤ b) (x : ℂ) :
    stAgmScalar ε x b = 0 ↔ ‖x‖ = Real.sqrt b := by
  rw [stAgmScalar_def]; split_ifs with hlt
  · have hb_pos : 0 < b := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle hb, Real.sqrt_zero, mul_zero] at hlt; linarith [norm_nonneg x]
    have hne : ‖x‖ ≠ Real.sqrt b := by
      have : ε * Real.sqrt b < Real.sqrt b := by nlinarith [hε.2, Real.sqrt_pos.mpr hb_pos]
      linarith
    exact iff_of_false (stAgm_cap_pos hε hb hlt).ne' hne
  · rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), sq_eq_zero_iff, sub_eq_zero]

/-- Smooth lower truncation inequality for `stAgmScalar`: for `ε ∈ (0, 1)`, `b ≥ 0`, and `x : ℂ`,
`stAgmScalar ε x b ≤ (1 / 2) * (‖x‖ - √b) ^ 2`. -/
theorem stAgmScalar_le_agmScalar {ε b : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hb : 0 ≤ b) (x : ℂ) :
    stAgmScalar ε x b ≤ (1 / 2 : ℝ) * (‖x‖ - Real.sqrt b) ^ 2 := by
  rw [stAgmScalar_def]
  split_ifs with hlt
  · have hε0 : 0 < ε := hε.1
    set s := Real.sqrt b
    have hs_sq : s ^ 2 = b := Real.sq_sqrt hb
    have hdiff : (1 / 2 : ℝ) * (‖x‖ - s) ^ 2 -
        (1 - ε) / 2 * (b - (1 / ε) * ‖x‖ ^ 2) =
        (‖x‖ - ε * s) ^ 2 / (2 * ε) := by
      rw [← hs_sq]; field_simp [hε0.ne']; ring
    have hnonneg : 0 ≤ (‖x‖ - ε * s) ^ 2 / (2 * ε) := by positivity
    linarith
  · exact le_rfl

/-- Smooth Truncated AGM objective `∑ t, stAgmScalar ε (x t) (f t)` on `EuclideanSpace ℂ ι`. -/
def stAgmObj [Fintype ι] (ε : ℝ) (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : ℝ :=
  ∑ t, stAgmScalar ε (x t) (f t)

/-- Defining formula for `stAgmObj`. -/
theorem stAgmObj_def [Fintype ι] (ε : ℝ) (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    stAgmObj ε f x = ∑ t, stAgmScalar ε (x t) (f t) := (rfl)

/-- For `ε ∈ (0, 1)` and nonnegative `f`, `stAgmObj ε f x ≥ 0`. -/
theorem stAgmObj_nonneg [Fintype ι] {ε : ℝ} {f : ι → ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hf : ∀ t, 0 ≤ f t) (x : EuclideanSpace ℂ ι) : 0 ≤ stAgmObj ε f x :=
  Finset.sum_nonneg fun t _ ↦ stAgmScalar_nonneg hε (hf t) (x t)

/-- Global minimizer preservation for `stAgmObj`: for `ε ∈ (0, 1)` and nonnegative `f`,
`stAgmObj ε f x = 0` iff `‖x t‖ = √(f t)` for every `t`. -/
theorem stAgmObj_eq_zero_iff [Fintype ι] {ε : ℝ} {f : ι → ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hf : ∀ t, 0 ≤ f t) (x : EuclideanSpace ℂ ι) :
    stAgmObj ε f x = 0 ↔ ∀ t, ‖x t‖ = Real.sqrt (f t) := by
  rw [stAgmObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ stAgmScalar_nonneg hε (hf t) (x t))]
  simp only [Finset.mem_univ, forall_const, stAgmScalar_eq_zero_iff hε (hf _)]

/-- Global lower truncation at the objective level: for `ε ∈ (0, 1)` and nonnegative `f`,
`stAgmObj ε f x ≤ agmObj f x` for all `x : EuclideanSpace ℂ ι`. -/
theorem stAgmObj_le_agmObj [Fintype ι] {ε : ℝ} {f : ι → ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hf : ∀ t, 0 ≤ f t) (x : EuclideanSpace ℂ ι) :
    stAgmObj ε f x ≤ agmObj f x := by
  rw [stAgmObj_def, agmObj_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ by
    simpa only [mul_comm (1 / 2 : ℝ)] using stAgmScalar_le_agmScalar hε (hf t) (x t)

/-- Real gradient vector of `x ↦ stAgmScalar ε x b` in `ℂ`. -/
def stAgmGradScalar (ε b : ℝ) (x : ℂ) : ℂ :=
  if ‖x‖ < ε * Real.sqrt b then (-((1 - ε) / ε) : ℝ) • x else (1 - Real.sqrt b / ‖x‖) • x

/-- Defining formula for `stAgmGradScalar`. -/
theorem stAgmGradScalar_def (ε b : ℝ) (x : ℂ) :
    stAgmGradScalar ε b x =
      if ‖x‖ < ε * Real.sqrt b then (-((1 - ε) / ε) : ℝ) • x
      else (1 - Real.sqrt b / ‖x‖) • x := (rfl)

private theorem hasFDerivAt_piecewise_of_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g f₁ f₂ : E → F} {L : E →L[ℝ] F} {x : E}
    (hf₁ : HasFDerivAt f₁ L x) (hf₂ : HasFDerivAt f₂ L x)
    (hval₁ : g x = f₁ x) (hval₂ : g x = f₂ x) (hmem : ∀ y, g y = f₁ y ∨ g y = f₂ y) :
    HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO] at hf₁ hf₂ ⊢
  rw [Asymptotics.isLittleO_iff] at hf₁ hf₂ ⊢
  intro c hc
  filter_upwards [hf₁ hc, hf₂ hc] with y hy₁ hy₂
  rcases hmem y with h | h <;> [rwa [h, hval₁]; rwa [h, hval₂]]

private theorem hasFDerivAt_stAgm_branch1 (ε b : ℝ) (x : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ (1 - ε) / 2 * (b - (1 / ε) * ‖z‖ ^ 2))
      (innerSL ℝ ((-((1 - ε) / ε) : ℝ) • x)) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (fun z : ℂ ↦ b - (1 / ε) * ‖z‖ ^ 2) (-(1 / ε) • (2 • innerSL ℝ x)) x := by
    convert (hasFDerivAt_const b x).sub (hsq.const_mul (1 / ε)) using 1; ext v; simp
  convert h1.const_mul ((1 - ε) / 2) using 1
  ext v; simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left]; ring

private theorem hasFDerivAt_stAgm_branch2 {b : ℝ} {x : ℂ} (hx : x ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ (1 / 2 : ℝ) * (‖z‖ - Real.sqrt b) ^ 2)
      (innerSL ℝ ((1 - Real.sqrt b / ‖x‖) • x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnorm : HasFDerivAt (fun z : ℂ ↦ ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx.ne')).comp_hasFDerivAt x hsq
    rw [show (Real.sqrt ∘ fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ ‖z‖ from
      funext fun z ↦ Real.sqrt_sq (norm_nonneg z)] at hcomp
    convert hcomp using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Real.sqrt_sq (norm_nonneg x)]
    field_simp [hnx.ne']
  have hsub : HasFDerivAt (fun z : ℂ ↦ ‖z‖ - Real.sqrt b) (‖x‖⁻¹ • innerSL ℝ x) x := by
    convert hnorm.sub (hasFDerivAt_const (Real.sqrt b) x) using 1; ext v; simp
  convert (hsub.pow 2).const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [innerSL_apply_apply, smul_apply, smul_eq_mul, real_inner_smul_left, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hnx.ne']

/-- Global Fréchet differentiability of `stAgmScalar`: for `ε ∈ (0, 1)` and `b ≥ 0`,
`x ↦ stAgmScalar ε x b` has real Fréchet derivative `innerSL ℝ (stAgmGradScalar ε b x)` at every
`x : ℂ` (including `x = 0` and the junction `‖x‖ = ε * √b`). -/
theorem hasFDerivAt_stAgmScalar {ε b : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hb : 0 ≤ b) (x : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ stAgmScalar ε z b) (innerSL ℝ (stAgmGradScalar ε b x)) x := by
  have hε0 : 0 < ε := hε.1
  rcases hb.eq_or_lt with rfl | hbpos
  · have hfn : (fun z : ℂ ↦ stAgmScalar ε z 0) = fun z : ℂ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
      funext fun z ↦ by
        rw [stAgmScalar_def, Real.sqrt_zero, mul_zero, ite_eq_right (not_lt.mpr (norm_nonneg z)),
          sub_zero]
    have hgrad : stAgmGradScalar ε 0 x = x := by
      rw [stAgmGradScalar_def, Real.sqrt_zero, mul_zero, ite_eq_right (not_lt.mpr (norm_nonneg x)),
        zero_div, sub_zero, one_smul]
    rw [hfn, hgrad]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [innerSL_apply_apply, smul_apply, smul_eq_mul]; ring
  · rcases lt_trichotomy ‖x‖ (ε * Real.sqrt b) with hlt | heq | hgt
    · rw [stAgmGradScalar_def, ite_eq_left hlt]
      refine (hasFDerivAt_stAgm_branch1 ε b x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
      exact ite_eq_left hz
    · have hx : x ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at heq; linarith [mul_pos hε0 (Real.sqrt_pos.mpr hbpos)]
      have hgrad_eq : (-((1 - ε) / ε) : ℝ) • x = (1 - Real.sqrt b / ‖x‖) • x := by
        congr 1; rw [heq]; have hs := (Real.sqrt_pos.mpr hbpos).ne'; field_simp [hε0.ne', hs]; ring
      have hval_eq : (1 - ε) / 2 * (b - (1 / ε) * ‖x‖ ^ 2) =
          (1 / 2 : ℝ) * (‖x‖ - Real.sqrt b) ^ 2 := by
        rw [heq, mul_pow, Real.sq_sqrt hbpos.le]
        have hsq := Real.sq_sqrt hbpos.le; field_simp [hε0.ne']; nlinarith [hsq]
      rw [stAgmGradScalar_def, ite_eq_right (not_lt.mpr heq.ge)]
      refine hasFDerivAt_piecewise_of_eq
        (f₁ := fun z : ℂ ↦ (1 - ε) / 2 * (b - (1 / ε) * ‖z‖ ^ 2))
        (f₂ := fun z : ℂ ↦ (1 / 2 : ℝ) * (‖z‖ - Real.sqrt b) ^ 2)
        (by rw [← hgrad_eq]; exact hasFDerivAt_stAgm_branch1 ε b x)
        (hasFDerivAt_stAgm_branch2 hx)
        (by rw [stAgmScalar_def, ite_eq_right (not_lt.mpr heq.ge), hval_eq])
        (by rw [stAgmScalar_def, ite_eq_right (not_lt.mpr heq.ge)])
        (fun y ↦ by rw [stAgmScalar_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
    · have hx : x ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hgt; linarith [mul_pos hε0 (Real.sqrt_pos.mpr hbpos)]
      rw [stAgmGradScalar_def, ite_eq_right (not_lt.mpr hgt.le)]
      refine (hasFDerivAt_stAgm_branch2 hx).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
      exact ite_eq_right (not_lt.mpr hz.le)

private def ballProj (R : ℝ) (x : ℂ) : ℂ := if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private theorem norm_ballProj_le {R : ℝ} (hR : 0 ≤ R) (x : ℂ) : ‖ballProj R x‖ ≤ R := by
  unfold ballProj
  split_ifs with hle
  · exact hle
  · push Not at hle; have hnx := lt_of_le_of_lt hR hle
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hnx.le), div_mul_cancel₀ R hnx.ne']

private theorem inner_ballProj_sub_nonneg {R : ℝ} (hR : 0 ≤ R) {x z : ℂ} (hz : ‖z‖ ≤ R) :
    0 ≤ inner ℝ (ballProj R x - z) (x - ballProj R x) := by
  unfold ballProj
  split_ifs with hle
  · simp
  · push Not at hle; have hnx := lt_of_le_of_lt hR hle
    have hfac : 0 < 1 - R / ‖x‖ := sub_pos.mpr ((div_lt_one hnx).mpr hle)
    rw [show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul, one_smul],
      real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcs : inner ℝ z x ≤ R * ‖x‖ :=
      (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg x))
    have hterm : R / ‖x‖ * ‖x‖ ^ 2 = R * ‖x‖ := by field_simp [hnx.ne']
    exact mul_nonneg hfac.le (by linarith)

private theorem ballProj_firmly_nonexpansive {R : ℝ} (hR : 0 ≤ R) (x y : ℂ) :
    ‖ballProj R x - ballProj R y‖ ^ 2 ≤ inner ℝ (ballProj R x - ballProj R y) (x - y) := by
  have h1 := inner_ballProj_sub_nonneg hR (x := x) (z := ballProj R y) (norm_ballProj_le hR y)
  have h2 := inner_ballProj_sub_nonneg hR (x := y) (z := ballProj R x) (norm_ballProj_le hR x)
  have hsum : 0 ≤ inner ℝ (ballProj R x - ballProj R y)
      ((x - ballProj R x) - (y - ballProj R y)) := by
    rw [inner_sub_right]
    have hneg : inner ℝ (ballProj R x - ballProj R y) (y - ballProj R y) =
        -inner ℝ (ballProj R y - ballProj R x) (y - ballProj R y) := by
      rw [← inner_neg_left, neg_sub]
    linarith
  rw [show (x - ballProj R x) - (y - ballProj R y) =
      (x - y) - (ballProj R x - ballProj R y) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq] at hsum
  linarith

private theorem stAgmGradScalar_eq_sub_ballProj {ε b : ℝ} (hε : 0 < ε) (x : ℂ) :
    stAgmGradScalar ε b x = x - ε⁻¹ • ballProj (ε * Real.sqrt b) x := by
  rw [stAgmGradScalar_def]; unfold ballProj
  rcases lt_trichotomy ‖x‖ (ε * Real.sqrt b) with hlt | heq | hgt
  · rw [ite_eq_left hlt, ite_eq_left hlt.le,
      show (-((1 - ε) / ε) : ℝ) = 1 - ε⁻¹ by field_simp [hε.ne']; ring, sub_smul, one_smul]
  · rw [ite_eq_right (not_lt.mpr heq.ge), ite_eq_left heq.le]
    by_cases hs : Real.sqrt b = 0
    · rw [hs, mul_zero] at heq; simp [norm_eq_zero.mp heq]
    · rw [show (1 - Real.sqrt b / ‖x‖ : ℝ) = 1 - ε⁻¹ by rw [heq]; field_simp [hε.ne', hs],
        sub_smul, one_smul]
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (not_le.mpr hgt), smul_smul,
      show ε⁻¹ * (ε * Real.sqrt b / ‖x‖) = Real.sqrt b / ‖x‖ by field_simp [hε.ne'],
      sub_smul, one_smul]

/-- Global Lipschitz continuity of `stAgmGradScalar ε b` with constant `max 1 ((1 - ε) / ε)` for
every `ε ∈ (0, 1)` and `b : ℝ`. -/
theorem lipschitzWith_stAgmGradScalar {ε b : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    LipschitzWith (⟨max 1 ((1 - ε) / ε), le_trans zero_le_one (le_max_left _ _)⟩ : NNReal)
      (stAgmGradScalar ε b) := by
  have hε0 : 0 < ε := hε.1
  have hR : 0 ≤ ε * Real.sqrt b := mul_nonneg hε0.le (Real.sqrt_nonneg b)
  let K : NNReal := ⟨max 1 ((1 - ε) / ε), le_trans zero_le_one (le_max_left _ _)⟩
  change LipschitzWith K (stAgmGradScalar ε b)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  change ‖stAgmGradScalar ε b x - stAgmGradScalar ε b y‖ ≤ max 1 ((1 - ε) / ε) * ‖x - y‖
  set L : ℝ := max 1 ((1 - ε) / ε)
  have hL_nn : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  suffices hsq : ‖stAgmGradScalar ε b x - stAgmGradScalar ε b y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 from
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mp hsq
  set u : ℂ := x - y
  set w : ℂ := ballProj (ε * Real.sqrt b) x - ballProj (ε * Real.sqrt b) y
  have hgdiff : stAgmGradScalar ε b x - stAgmGradScalar ε b y = u - ε⁻¹ • w := by
    rw [stAgmGradScalar_eq_sub_ballProj hε0 x, stAgmGradScalar_eq_sub_ballProj hε0 y]
    simp only [u, w, smul_sub]; abel
  have hfirm : ‖w‖ ^ 2 ≤ inner ℝ w u := ballProj_firmly_nonexpansive hR x y
  have hwsq : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have h1 := hfirm.trans (real_inner_le_norm w u)
      have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      exact pow_le_pow_left₀ (norm_nonneg w) (by nlinarith) 2
  have hexp : ‖u - ε⁻¹ • w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ε⁻¹ * inner ℝ u w + (ε⁻¹) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le),
      real_inner_smul_right, mul_pow]; ring
  have hbound : ‖u - ε⁻¹ • w‖ ^ 2 ≤ ‖u‖ ^ 2 + ((ε⁻¹) ^ 2 - 2 * ε⁻¹) * ‖w‖ ^ 2 := by
    rw [hexp, real_inner_comm]
    linarith [mul_le_mul_of_nonneg_left hfirm (by positivity : 0 ≤ 2 * ε⁻¹)]
  rw [hgdiff, mul_pow]
  by_cases hhalf : (1 / 2 : ℝ) ≤ ε
  · have hinv : ε⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hε0]; linarith
    have hcoef_le : (ε⁻¹) ^ 2 - 2 * ε⁻¹ ≤ 0 := by nlinarith [inv_pos.mpr hε0]
    have hstep : ‖u - ε⁻¹ • w‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [hbound, hcoef_le, sq_nonneg ‖w‖]
    have hL1 : 1 ≤ L ^ 2 := by have : (1 : ℝ) ≤ L := le_max_left _ _; nlinarith
    nlinarith [sq_nonneg ‖u‖]
  · push Not at hhalf
    have hinv : 2 < ε⁻¹ := by
      have h1 : (2 : ℝ) * ε < 1 := by linarith
      have h2 : (2 : ℝ) * ε * ε⁻¹ < 1 * ε⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hε0)
      rw [mul_assoc, mul_inv_cancel₀ hε0.ne', mul_one, one_mul] at h2
      exact h2
    have hcoef_pos : 0 ≤ (ε⁻¹) ^ 2 - 2 * ε⁻¹ := by nlinarith [inv_pos.mpr hε0]
    have hid : 1 + ((ε⁻¹) ^ 2 - 2 * ε⁻¹) = ((1 - ε) / ε) ^ 2 := by field_simp [hε0.ne']; ring
    have hstep : ‖u - ε⁻¹ • w‖ ^ 2 ≤ ((1 - ε) / ε) ^ 2 * ‖u‖ ^ 2 := by
      calc ‖u - ε⁻¹ • w‖ ^ 2
          ≤ ‖u‖ ^ 2 + ((ε⁻¹) ^ 2 - 2 * ε⁻¹) * ‖w‖ ^ 2 := hbound
        _ ≤ ‖u‖ ^ 2 + ((ε⁻¹) ^ 2 - 2 * ε⁻¹) * ‖u‖ ^ 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hwsq hcoef_pos) _
        _ = ((1 - ε) / ε) ^ 2 * ‖u‖ ^ 2 := by rw [← hid]; ring
    have hL2 : ((1 - ε) / ε) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hε.2.le) hε0.le) (le_max_right _ _) 2
    nlinarith [sq_nonneg ‖u‖]

/-- Real gradient vector of the Smooth Truncated AGM objective `stAgmObj ε f` on
`EuclideanSpace ℂ ι`. -/
def stAgmGrad (ε : ℝ) (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ stAgmGradScalar ε (f t) (x t)

/-- Defining formula for `stAgmGrad`. -/
theorem stAgmGrad_def (ε : ℝ) (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    stAgmGrad ε f x = WithLp.toLp 2 fun t ↦ stAgmGradScalar ε (f t) (x t) := (rfl)

/-- Coordinatewise evaluation of `stAgmGrad`. -/
@[simp, grind =]
theorem stAgmGrad_apply (ε : ℝ) (f : ι → ℝ) (x : EuclideanSpace ℂ ι) (t : ι) :
    stAgmGrad ε f x t = stAgmGradScalar ε (f t) (x t) := (rfl)

/-- Global real Fréchet differentiability of `stAgmObj ε f` on `EuclideanSpace ℂ ι`:
for `ε ∈ (0, 1)` and nonnegative `f`, `stAgmObj ε f` has Fréchet derivative
`innerSL ℝ (stAgmGrad ε f x)` at every `x : EuclideanSpace ℂ ι`. -/
theorem hasFDerivAt_stAgmObj [Fintype ι] {ε : ℝ} {f : ι → ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hf : ∀ t, 0 ≤ f t) (x : EuclideanSpace ℂ ι) :
    HasFDerivAt (stAgmObj ε f) (innerSL ℝ (stAgmGrad ε f x)) x := by
  let proj : ι → EuclideanSpace ℂ ι →L[ℝ] ℂ := fun t ↦
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ ℂ) t).restrictScalars ℝ
  have hterm : ∀ t ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun z : EuclideanSpace ℂ ι ↦ stAgmScalar ε (z t) (f t))
        ((innerSL ℝ (stAgmGradScalar ε (f t) (x t))).comp (proj t)) x := fun t _ ↦ by
    change HasFDerivAt ((fun w : ℂ ↦ stAgmScalar ε w (f t)) ∘ proj t) _ x
    exact (hasFDerivAt_stAgmScalar hε (hf t) (x t)).comp x (proj t).hasFDerivAt
  have hsum : HasFDerivAt (stAgmObj ε f)
      (∑ t, (innerSL ℝ (stAgmGradScalar ε (f t) (x t))).comp (proj t)) x :=
    HasFDerivAt.fun_sum hterm
  have hlin : innerSL ℝ (stAgmGrad ε f x) =
      ∑ t, (innerSL ℝ (stAgmGradScalar ε (f t) (x t))).comp (proj t) := by
    ext v
    simp only [proj, innerSL_apply_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', PiLp.proj_apply, PiLp.inner_apply,
      stAgmGrad_apply]
  rwa [hlin]

/-- Global Lipschitz continuity of `stAgmGrad ε f` on `EuclideanSpace ℂ ι` with Lipschitz
constant `max 1 ((1 - ε) / ε)` for every `ε ∈ (0, 1)` and `f : ι → ℝ`. -/
theorem lipschitzWith_stAgmGrad [Fintype ι] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (f : ι → ℝ) :
    LipschitzWith (⟨max 1 ((1 - ε) / ε), le_trans zero_le_one (le_max_left _ _)⟩ : NNReal)
      (stAgmGrad ε f) := by
  let K : NNReal := ⟨max 1 ((1 - ε) / ε), le_trans zero_le_one (le_max_left _ _)⟩
  change LipschitzWith K (stAgmGrad ε f)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  change ‖stAgmGrad ε f x - stAgmGrad ε f y‖ ≤ max 1 ((1 - ε) / ε) * ‖x - y‖
  set L : ℝ := max 1 ((1 - ε) / ε)
  have hL_nn : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  suffices hsq : ‖stAgmGrad ε f x - stAgmGrad ε f y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 from
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mp hsq
  rw [EuclideanSpace.norm_sq_eq (stAgmGrad ε f x - stAgmGrad ε f y), mul_pow,
    EuclideanSpace.norm_sq_eq (x - y), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have ht : ‖stAgmGradScalar ε (f t) (x t) - stAgmGradScalar ε (f t) (y t)‖ ≤
      L * ‖x t - y t‖ :=
    (lipschitzWith_stAgmGradScalar hε (b := f t)).norm_sub_le (x t) (y t)
  have htsq :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mpr ht
  simpa only [PiLp.sub_apply, stAgmGrad_apply, mul_pow] using htsq

/-- Stationary-point characterization for `stAgmObj`: for `ε ∈ (0, 1)` and nonnegative `f`,
`stAgmGrad ε f x = 0` iff `x t = 0` or `‖x t‖ = √(f t)` at every coordinate `t`. -/
theorem stAgmGrad_eq_zero_iff {ε : ℝ} {f : ι → ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hf : ∀ t, 0 ≤ f t) (x : EuclideanSpace ℂ ι) :
    stAgmGrad ε f x = 0 ↔ ∀ t, x t = 0 ∨ ‖x t‖ = Real.sqrt (f t) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  rw [WithLp.ext_iff, funext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [PiLp.zero_apply, stAgmGrad_apply, stAgmGradScalar_def]
  split_ifs with hlt
  · have hcoef : (-((1 - ε) / ε) : ℝ) ≠ 0 := by
      have : 0 < (1 - ε) / ε := div_pos (sub_pos.mpr hε1) hε0
      linarith
    rw [smul_eq_zero, or_iff_right hcoef]
    refine ⟨fun h0 ↦ Or.inl h0, ?_⟩
    rintro (h0 | heq)
    · exact h0
    · exfalso
      have hspos : 0 < Real.sqrt (f t) := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (Real.sqrt_nonneg _), mul_zero] at hlt
        linarith [norm_nonneg (x t)]
      have : ε * Real.sqrt (f t) < Real.sqrt (f t) := by nlinarith
      linarith
  · push Not at hlt
    rcases (hf t).eq_or_lt with hft0 | hftpos
    · rw [← hft0, Real.sqrt_zero, zero_div, sub_zero, one_smul, norm_eq_zero]
      exact ⟨fun h0 ↦ Or.inl h0, fun h ↦ h.elim id id⟩
    · have hspos : 0 < Real.sqrt (f t) := Real.sqrt_pos.mpr hftpos
      have hnpos : 0 < ‖x t‖ := lt_of_lt_of_le (mul_pos hε0 hspos) hlt
      have hxne : x t ≠ 0 := norm_ne_zero_iff.mp hnpos.ne'
      rw [smul_eq_zero, or_iff_left hxne, sub_eq_zero, eq_div_iff hnpos.ne', one_mul]
      exact ⟨fun heq ↦ Or.inr heq, fun h ↦ h.resolve_left hxne⟩

/-- Repaired closed-form radial solution for the ST-AGM proximal operator, using the parenthesized
threshold `(ε - (1 - ε) / β) * √b`. -/
def stAgmProxRadius (ε β b a : ℝ) : ℝ :=
  if a < (ε - (1 - ε) / β) * Real.sqrt b then max 0 (β * a / (β - (1 - ε) / ε))
  else (Real.sqrt b + β * a) / (1 + β)

/-- Defining formula for `stAgmProxRadius`. -/
theorem stAgmProxRadius_def (ε β b a : ℝ) :
    stAgmProxRadius ε β b a =
      if a < (ε - (1 - ε) / β) * Real.sqrt b then max 0 (β * a / (β - (1 - ε) / ε))
      else (Real.sqrt b + β * a) / (1 + β) := (rfl)

/-- For `β > 0` and `a ≥ 0`, `stAgmProxRadius ε β b a ≥ 0`. -/
theorem stAgmProxRadius_nonneg {ε β b a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) :
    0 ≤ stAgmProxRadius ε β b a := by
  rw [stAgmProxRadius_def]; split_ifs <;> [exact le_max_left _ _; positivity]

private theorem stAgmScalar_ofReal {ε b r : ℝ} (hr : 0 ≤ r) :
    stAgmScalar ε (r : ℂ) b =
      if r < ε * Real.sqrt b then (1 - ε) / 2 * (b - (1 / ε) * r ^ 2)
      else (1 / 2 : ℝ) * (r - Real.sqrt b) ^ 2 := by
  rw [stAgmScalar_def, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem stAgm_radial_diff {β s a r : ℝ} (hβ : 0 < β) :
    let r₀ := (s + β * a) / (1 + β)
    ((1 / 2 : ℝ) * (r - s) ^ 2 + β / 2 * (r - a) ^ 2) -
      ((1 / 2 : ℝ) * (r₀ - s) ^ 2 + β / 2 * (r₀ - a) ^ 2) = (1 + β) / 2 * (r - r₀) ^ 2 := by
  have h1β : (1 + β : ℝ) ≠ 0 := by linarith
  dsimp only; field_simp [h1β]; ring

/-- Global optimality of the repaired ST-AGM proximal radius `stAgmProxRadius ε β b a` over
`r ≥ 0` for all `ε ∈ (0, 1)`, `β > 0`, `b ≥ 0`, and `a ≥ 0` (covering both `β > (1 - ε) / ε` and
`0 < β ≤ (1 - ε) / ε`). -/
theorem stAgmProxRadius_isMinOn {ε β b a : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hβ : 0 < β)
    (hb : 0 ≤ b) (ha : 0 ≤ a) :
    IsMinOn (fun r : ℝ ↦ stAgmScalar ε (r : ℂ) b + β / 2 * (r - a) ^ 2)
      (Set.Ici (0 : ℝ)) (stAgmProxRadius ε β b a) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  set s := Real.sqrt b
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg b
  have hs_sq : s ^ 2 = b := Real.sq_sqrt hb
  set γ := β - (1 - ε) / ε
  have hthresh : (ε - (1 - ε) / β) * s = (ε / β) * γ * s := by
    dsimp only [γ]; field_simp [hε0.ne', hβ.ne']
  have hjoin : (1 - ε) / 2 * (b - (1 / ε) * (ε * s) ^ 2) + β / 2 * (ε * s - a) ^ 2 =
      (1 / 2 : ℝ) * (ε * s - s) ^ 2 + β / 2 * (ε * s - a) ^ 2 := by
    rw [← hs_sq]; field_simp [hε0.ne']; ring
  intro r hr
  have hr_nn : 0 ≤ r := hr
  change stAgmScalar ε (stAgmProxRadius ε β b a : ℂ) b +
      β / 2 * (stAgmProxRadius ε β b a - a) ^ 2 ≤
    stAgmScalar ε (r : ℂ) b + β / 2 * (r - a) ^ 2
  rw [stAgmProxRadius_def]
  split_ifs with hlt
  · have hγ_pos : 0 < γ := by
      by_contra hle; push Not at hle
      have : (ε / β) * γ * s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hs_nn
      linarith [hthresh]
    set r₁ := β * a / γ
    have hr₁_nn : 0 ≤ r₁ := by positivity
    have hr₁_lt : r₁ < ε * s := by
      rw [show r₁ = β * a / γ from rfl, div_lt_iff₀ hγ_pos]
      have := mul_lt_mul_of_pos_left (by linarith [hthresh] : a < (ε / β) * γ * s) hβ
      have hsimp : β * ((ε / β) * γ * s) = ε * s * γ := by field_simp [hβ.ne']
      linarith
    rw [max_eq_right hr₁_nn, stAgmScalar_ofReal hr₁_nn, ite_eq_left hr₁_lt,
      stAgmScalar_ofReal hr_nn]
    have hΦ₁_diff : ∀ u : ℝ,
        ((1 - ε) / 2 * (b - (1 / ε) * u ^ 2) + β / 2 * (u - a) ^ 2) -
        ((1 - ε) / 2 * (b - (1 / ε) * r₁ ^ 2) + β / 2 * (r₁ - a) ^ 2) = γ / 2 * (u - r₁) ^ 2 :=
      fun u ↦ by
        have hcoef : (1 - ε) / ε = β - γ := by dsimp only [γ]; ring
        have hba : β * a = γ * r₁ := by dsimp only [r₁]; field_simp [hγ_pos.ne']
        have h1 : ((1 - ε) / 2 * (b - (1 / ε) * u ^ 2) + β / 2 * (u - a) ^ 2) -
            ((1 - ε) / 2 * (b - (1 / ε) * r₁ ^ 2) + β / 2 * (r₁ - a) ^ 2) =
            (β - (1 - ε) / ε) / 2 * (u ^ 2 - r₁ ^ 2) - (β * a) * (u - r₁) := by ring
        rw [h1, hcoef, hba]; ring
    split_ifs with hrlt
    · have hnn : 0 ≤ γ / 2 * (r - r₁) ^ 2 := by positivity
      linarith [hΦ₁_diff r]
    · push Not at hrlt
      have h1 : 0 ≤ γ / 2 * (ε * s - r₁) ^ 2 := by positivity
      have h2 : ((1 / 2 : ℝ) * (r - s) ^ 2 + β / 2 * (r - a) ^ 2) -
          ((1 / 2 : ℝ) * (ε * s - s) ^ 2 + β / 2 * (ε * s - a) ^ 2) =
          β * ((ε - (1 - ε) / β) * s - a) * (r - ε * s) + (1 + β) / 2 * (r - ε * s) ^ 2 := by
        field_simp [hβ.ne']; ring
      have hlin : 0 ≤ β * ((ε - (1 - ε) / β) * s - a) * (r - ε * s) :=
        mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
      have hquad : 0 ≤ (1 + β) / 2 * (r - ε * s) ^ 2 := by positivity
      linarith [hΦ₁_diff (ε * s), hjoin, h2]
  · push Not at hlt
    set r₂ := (s + β * a) / (1 + β)
    have hr₂_nn : 0 ≤ r₂ := by positivity
    have hr₂_ge : ε * s ≤ r₂ := by
      rw [show r₂ = (s + β * a) / (1 + β) from rfl, le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hlt hβ.le
      have hsimp : β * ((ε - (1 - ε) / β) * s) = (β * ε - (1 - ε)) * s := by field_simp [hβ.ne']
      linarith
    rw [stAgmScalar_ofReal hr₂_nn, ite_eq_right (not_lt.mpr hr₂_ge), stAgmScalar_ofReal hr_nn]
    have hΦ₂_diff : ∀ u : ℝ, ((1 / 2 : ℝ) * (u - s) ^ 2 + β / 2 * (u - a) ^ 2) -
        ((1 / 2 : ℝ) * (r₂ - s) ^ 2 + β / 2 * (r₂ - a) ^ 2) = (1 + β) / 2 * (u - r₂) ^ 2 :=
      fun u ↦ stAgm_radial_diff hβ
    split_ifs with hrlt
    · by_cases hγ : 0 ≤ γ
      · have hΦ₁_step : ((1 - ε) / 2 * (b - (1 / ε) * r ^ 2) + β / 2 * (r - a) ^ 2) -
            ((1 - ε) / 2 * (b - (1 / ε) * (ε * s) ^ 2) + β / 2 * (ε * s - a) ^ 2) =
            β * (a - (ε - (1 - ε) / β) * s) * (ε * s - r) + γ / 2 * (r - ε * s) ^ 2 := by
          dsimp only [γ]; field_simp [hε0.ne', hβ.ne']; ring
        have hlin : 0 ≤ β * (a - (ε - (1 - ε) / β) * s) * (ε * s - r) :=
          mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
        have hq1 : 0 ≤ γ / 2 * (r - ε * s) ^ 2 := by positivity
        have hq2 : 0 ≤ (1 + β) / 2 * (ε * s - r₂) ^ 2 := by positivity
        linarith [hΦ₁_step, hjoin, hΦ₂_diff (ε * s)]
      · push Not at hγ
        have hεs_pos : 0 < ε * s := lt_of_le_of_lt hr_nn hrlt
        have hs_pos : 0 < s := by
          by_contra hle; push Not at hle; rw [le_antisymm hle hs_nn, mul_zero] at hεs_pos; linarith
        set t : ℝ := r / (ε * s)
        have ht0 : 0 ≤ t := div_nonneg hr_nn hεs_pos.le
        have ht1 : t ≤ 1 := (div_le_one hεs_pos).mpr hrlt.le
        have hconc : ((1 - ε) / 2 * (b - (1 / ε) * r ^ 2) + β / 2 * (r - a) ^ 2) -
            ((1 - t) * ((1 - ε) / 2 * b + β / 2 * a ^ 2) +
              t * ((1 - ε) / 2 * (b - (1 / ε) * (ε * s) ^ 2) + β / 2 * (ε * s - a) ^ 2)) =
            -(γ / 2) * r * (ε * s - r) := by
          dsimp only [t, γ]; field_simp [hε0.ne', hs_pos.ne']; ring
        have hconc_nn : 0 ≤ -(γ / 2) * r * (ε * s - r) :=
          mul_nonneg (mul_nonneg (by linarith) hr_nn) (by linarith)
        have h0_ge : (1 / 2 : ℝ) * (r₂ - s) ^ 2 + β / 2 * (r₂ - a) ^ 2 ≤
            (1 - ε) / 2 * b + β / 2 * a ^ 2 := by
          have h1β : (1 + β : ℝ) ≠ 0 := by linarith
          have hdiff0 : ((1 - ε) / 2 * b + β / 2 * a ^ 2) -
              ((1 / 2 : ℝ) * (r₂ - s) ^ 2 + β / 2 * (r₂ - a) ^ 2) =
              ((-(ε * γ)) * s ^ 2 + 2 * β * s * a + β ^ 2 * a ^ 2) / (2 * (1 + β)) := by
            rw [← hs_sq]; dsimp only [r₂, γ]; field_simp [hε0.ne', h1β]; ring
          have hnum : 0 ≤ (-(ε * γ)) * s ^ 2 + 2 * β * s * a + β ^ 2 * a ^ 2 := by
            have h1 : 0 ≤ (-(ε * γ)) * s ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg s)
            have h2 : 0 ≤ 2 * β * s * a + β ^ 2 * a ^ 2 := by positivity
            linarith
          linarith [div_nonneg hnum (show 0 ≤ 2 * (1 + β) by linarith)]
        have hεs_ge : (1 / 2 : ℝ) * (r₂ - s) ^ 2 + β / 2 * (r₂ - a) ^ 2 ≤
            (1 - ε) / 2 * (b - (1 / ε) * (ε * s) ^ 2) + β / 2 * (ε * s - a) ^ 2 := by
          have hq : 0 ≤ (1 + β) / 2 * (ε * s - r₂) ^ 2 := by positivity
          linarith [hjoin, hΦ₂_diff (ε * s)]
        nlinarith
    · have hq : 0 ≤ (1 + β) / 2 * (r - r₂) ^ 2 := by positivity
      linarith [hΦ₂_diff r]

/-- Repaired closed-form proximal mapping for the Smooth Truncated AGM objective `stAgmObj ε f`.
-/
def proxSTAGM (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (stAgmProxRadius ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t)

/-- Defining formula for `proxSTAGM`. -/
theorem proxSTAGM_def (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) :
    proxSTAGM ε f β c y =
      WithLp.toLp 2 fun t ↦ (stAgmProxRadius ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t) := (rfl)

/-- Coordinatewise evaluation of `proxSTAGM`. -/
@[simp, grind =]
theorem proxSTAGM_apply (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) (t : ι) :
    proxSTAGM ε f β c y t = (stAgmProxRadius ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t) := (rfl)

/-- For `ε ∈ (0, 1)`, `β > 0`, nonnegative `f`, and `‖c‖ = 1`, `proxSTAGM ε f β c y` is a global
minimizer of the ST-AGM proximal problem. -/
theorem proxSTAGM_mem_complexProxSet [Fintype ι] {ε : ℝ} {f : ι → ℝ} {β : ℝ} {c : ℂ}
    (hε : ε ∈ Set.Ioo 0 1) (hβ : 0 < β) (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1)
    (y : EuclideanSpace ℂ ι) :
    proxSTAGM ε f β c y ∈ complexProxSet (fun x ↦ (stAgmObj ε f x : EReal)) β y := by
  have hobj : (fun x : EuclideanSpace ℂ ι ↦ (stAgmObj ε f x : EReal)) =
      fun x ↦ ((∑ t, stAgmScalar ε (‖x t‖ : ℂ) (f t) : ℝ) : EReal) := by
    ext x; rw [stAgmObj_def]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [stAgmScalar_def, stAgmScalar_ofReal (norm_nonneg _)]
  rw [hobj, proxSTAGM_def]
  exact mem_complexProxSet_of_radial_min
    (φ := fun t s ↦ stAgmScalar ε (s : ℂ) (f t))
    (r := fun t ↦ stAgmProxRadius ε β (f t) ‖y t‖) hβ.le hc
    (fun t ↦ stAgmProxRadius_nonneg hβ (norm_nonneg _))
    (fun t s hs ↦ stAgmProxRadius_isMinOn hε hβ (hf t) (norm_nonneg _) hs)

/-- Literal paper formula for the ST-AGM proximal radius, with unparenthesized threshold
`a < ε - (1 - ε) / β * √b`. -/
def stAgmProxRadiusPaper (ε β b a : ℝ) : ℝ :=
  if a < ε - (1 - ε) / β * Real.sqrt b then max 0 (β * a / (β - (1 - ε) / ε))
  else (Real.sqrt b + β * a) / (1 + β)

/-- Defining formula for `stAgmProxRadiusPaper`. -/
theorem stAgmProxRadiusPaper_def (ε β b a : ℝ) :
    stAgmProxRadiusPaper ε β b a =
      if a < ε - (1 - ε) / β * Real.sqrt b then max 0 (β * a / (β - (1 - ε) / ε))
      else (Real.sqrt b + β * a) / (1 + β) := (rfl)

/-- Literal paper ST-AGM proximal candidate constructed from `stAgmProxRadiusPaper`. -/
def proxSTAGMPaper (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (stAgmProxRadiusPaper ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t)

/-- Defining formula for `proxSTAGMPaper`. -/
theorem proxSTAGMPaper_def (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) :
    proxSTAGMPaper ε f β c y =
      WithLp.toLp 2 fun t ↦ (stAgmProxRadiusPaper ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t) := (rfl)

/-- Coordinatewise evaluation of `proxSTAGMPaper`. -/
@[simp, grind =]
theorem proxSTAGMPaper_apply (ε : ℝ) (f : ι → ℝ) (β : ℝ) (c : ℂ) (y : EuclideanSpace ℂ ι) (t : ι) :
    proxSTAGMPaper ε f β c y t = (stAgmProxRadiusPaper ε β (f t) ‖y t‖ : ℂ) * unitPhase c (y t) :=
  (rfl)

/-- Counterexample showing that the literal paper threshold `a < ε - (1 - ε) / β * √b` in
`stAgmProxRadiusPaper` fails to minimize the ST-AGM proximal objective: at `ε = 1/2`, `β = 2`,
`b = 1/16`, `y = 1/8`, `stAgmProxRadiusPaper` returns `1/4` with objective `1/64 > 1/192` at
`x = 1/6`. -/
theorem erratum3_stagm_prox_counterexample :
    let f : Fin 1 → ℝ := fun _ ↦ 1 / 16
    let y : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ ((1 / 8 : ℝ) : ℂ)
    let xOpt : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ ((1 / 6 : ℝ) : ℂ)
    stAgmProxRadiusPaper (1 / 2) 2 (1 / 16) (1 / 8) = 1 / 4 ∧
      stAgmObj (1 / 2) f xOpt + 2 / 2 * ‖xOpt - y‖ ^ 2 = 1 / 192 ∧
      stAgmObj (1 / 2) f (proxSTAGMPaper (1 / 2) f 2 1 y) +
        2 / 2 * ‖proxSTAGMPaper (1 / 2) f 2 1 y - y‖ ^ 2 = 1 / 64 ∧
      proxSTAGMPaper (1 / 2) f 2 1 y ∉
        complexProxSet (fun x ↦ (stAgmObj (1 / 2) f x : EReal)) 2 y := by
  intro f y xOpt
  have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : stAgmProxRadiusPaper (1 / 2) 2 (1 / 16) (1 / 8) = 1 / 4 := by
    rw [stAgmProxRadiusPaper_def, hsqrt16, ite_eq_left (by norm_num)]; norm_num
  have hny : ‖((1 / 8 : ℝ) : ℂ)‖ = 1 / 8 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hprox_coord : ∀ t : Fin 1, proxSTAGMPaper (1 / 2) f 2 1 y t = ((1 / 4 : ℝ) : ℂ) := fun t ↦ by
    have hne : ((1 / 8 : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [proxSTAGMPaper_apply, show y t = ((1 / 8 : ℝ) : ℂ) from rfl, hny]
    change (stAgmProxRadiusPaper (1 / 2) 2 (1 / 16) (1 / 8) : ℂ) *
      unitPhase 1 ((1 / 8 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ)
    rw [hrad, unitPhase_of_ne_zero 1 hne, hny, div_self hne, mul_one]
  have hobj_opt : stAgmObj (1 / 2) f xOpt + 2 / 2 * ‖xOpt - y‖ ^ 2 = 1 / 192 := by
    rw [stAgmObj_def, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, show xOpt 0 = ((1 / 6 : ℝ) : ℂ) from rfl,
      show y 0 = ((1 / 8 : ℝ) : ℂ) from rfl, show f 0 = 1 / 16 from rfl]
    rw [stAgmScalar_ofReal (by norm_num), hsqrt16, ite_eq_right (by norm_num),
      show ((1 / 6 : ℝ) : ℂ) - ((1 / 8 : ℝ) : ℂ) = (((1 / 6 - 1 / 8 : ℝ)) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hobj_p : stAgmObj (1 / 2) f (proxSTAGMPaper (1 / 2) f 2 1 y) +
      2 / 2 * ‖proxSTAGMPaper (1 / 2) f 2 1 y - y‖ ^ 2 = 1 / 64 := by
    rw [stAgmObj_def, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, hprox_coord, show y 0 = ((1 / 8 : ℝ) : ℂ) from rfl,
      show f 0 = 1 / 16 from rfl]
    rw [stAgmScalar_ofReal (by norm_num), hsqrt16, ite_eq_right (by norm_num),
      show ((1 / 4 : ℝ) : ℂ) - ((1 / 8 : ℝ) : ℂ) = (((1 / 4 - 1 / 8 : ℝ)) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨hrad, hobj_opt, hobj_p, fun hmem ↦ ?_⟩
  have hle := (mem_complexProxSet_iff.mp hmem) xOpt
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- Non-degenerate `Fin 2` complex witness exercising both ST-AGM branches (`‖x 0‖ < ε * √(f 0)`
and `ε * √(f 1) ≤ ‖x 1‖`), vector Fréchet differentiability `hasFDerivAt_stAgmObj`, gradient
Lipschitz continuity `lipschitzWith_stAgmGrad`, proximal optimality `proxSTAGM_mem_complexProxSet`,
and the AGM lower-truncation bound `stAgmObj_le_agmObj`. -/
theorem stagm_witness :
    let ε : ℝ := 1 / 2
    let β : ℝ := 2
    let c : ℂ := 1
    let f : Fin 2 → ℝ := ![1, 4]
    let x : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((1 / 4 : ℝ) : ℂ), (3 : ℂ) + 4 * Complex.I]
    ε ∈ Set.Ioo 0 1 ∧
      (∀ t, 0 ≤ f t) ∧
      ‖x 0‖ < ε * Real.sqrt (f 0) ∧
      ε * Real.sqrt (f 1) ≤ ‖x 1‖ ∧
      HasFDerivAt (stAgmObj ε f) (innerSL ℝ (stAgmGrad ε f x)) x ∧
      LipschitzWith (⟨max 1 ((1 - ε) / ε), le_trans zero_le_one (le_max_left _ _)⟩ : NNReal)
        (stAgmGrad ε f) ∧
      proxSTAGM ε f β c x ∈ complexProxSet (fun z ↦ (stAgmObj ε f z : EReal)) β x ∧
      stAgmObj ε f x ≤ agmObj f x := by
  intro ε β c f x
  have hε : ε ∈ Set.Ioo 0 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hβ : 0 < β := by norm_num [β]
  have hc : ‖c‖ = 1 := norm_one
  have hf : ∀ t, 0 ≤ f t := fun t ↦ by fin_cases t <;> norm_num [f]
  have hsqrt0 : Real.sqrt (f 0) = 1 := by simp [f]
  have hsqrt1 : Real.sqrt (f 1) = 2 := by
    rw [show f 1 = (2 : ℝ) ^ 2 by norm_num [f], Real.sqrt_sq (by norm_num)]
  have hbranch0 : ‖x 0‖ < ε * Real.sqrt (f 0) := by
    rw [hsqrt0, show x 0 = ((1 / 4 : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num [ε]
  have hbranch1 : ε * Real.sqrt (f 1) ≤ ‖x 1‖ := by
    have hnorm1 : ‖x 1‖ = 5 := by
      have hsq : ‖x 1‖ ^ 2 = 25 := by
        rw [← Complex.normSq_eq_norm_sq, show x 1 = (3 : ℂ) + 4 * Complex.I from rfl,
          Complex.normSq_apply]
        norm_num
      nlinarith [norm_nonneg (x 1)]
    rw [hsqrt1, hnorm1]
    norm_num [ε]
  exact ⟨hε, hf, hbranch0, hbranch1, hasFDerivAt_stAgmObj hε hf x,
    lipschitzWith_stAgmGrad hε f, proxSTAGM_mem_complexProxSet hε hβ hf hc x,
    stAgmObj_le_agmObj hε hf x⟩

end STAGM

end Papers.arxiv_2211_06619

end
