module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Univalency of
   certain transform of univalent functions", arXiv:2209.12688,
   https://arxiv.org/abs/2209.12688. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Core Operators, Disc-Radius Classes, and Class $\mathcal{S}^+$ (`arXiv:2209.12688`)

This module sets up the core definitions and structural API for M. Obradović and N. Tuneski,
*"Univalency of certain transform of univalent functions"* (`arXiv:2209.12688`, proved under
standard Lean axioms), reusing the canonical `PaperLib` classes:
`Complex.IsNormalizedAnalytic` ($\mathcal{A}$), `Complex.IsSchlicht` ($\mathcal{S}$),
`Complex.IsStarlikeUnivalent` ($\mathcal{S}^\star$), `Complex.IsAksentievClassU` ($\mathcal{U}$),
and `Complex.taylorCoeffZero` ($a_n = f^{(n)}(0) / n!$).

## Main declarations

* `uOperator`: the Aksentiev–Ozaki–Nunokawa operator
  $\mathrm{U}_f(z) = f'(z) / (\Delta_0 f(z))^2 - 1$ (agreeing with $(z / f(z))^2 f'(z) - 1$ on
  $\mathbb{D} \setminus \{0\}$).
* `invRatio`: the analytic extension $(\Delta_0 f(z))^{-1}$ of $z / f(z)$ on $\mathbb{D}$.
* `obradovicTuneskiTransform`: the transform $g(z) = ((z / f(z)) - 1) / (-a_2)$ of the paper.
* `IsAksentievClassUOnBall`, `IsStarlikeOnBall`, `IsBoundedTurningOnBall`: disc-radius
  membership predicates on $|z| < r$ ($0 < r \le 1$) together with punctured-disc characterizations,
  injectivity (`Set.InjOn`), and monotonicity in `r`.
* `IsClassSPlus`: the class $\mathcal{S}^+$ of univalent functions with $z / f(z) = 1 +
  \sum_{n=1}^\infty b_n z^n$, $b_n \ge 0$, together with concrete members (`id`,
  $z / (1 + z)^2$) and non-members (`Complex.koebeFun`).

## Source correspondence

In `main.tex`:

* `\label{eq 1}`, `\label{eq 5}`: `uOperator`, `isAksentievClassU_iff_uOperator`.
* `\label{eq 2}`: `invRatio`, `obradovicTuneskiTransform`,
  `isNormalizedAnalytic_obradovicTuneskiTransform`.
* `\label{eq 8}`: `IsClassSPlus`, `IsClassSPlus.hasSum_invRatio`,
  `isClassSPlus_koebeNeg`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set PaperLib
open scoped Topology

namespace Papers.arxiv_2209_12688

/-! ### Helper lemmas on scaling and `dslope` -/

section ScalingHelpers

/-- If `f` belongs to `Complex.IsSchlicht`, then `dslope f 0 z ≠ 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  intro hdz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, hf.deriv_zero] at hdz
    exact one_ne_zero hdz
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, div_eq_zero_iff] at hdz
    rcases hdz with hfz | rfl
    · exact hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))
    · exact hz0 rfl

/-- Rescaling `(fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w))` preserves `Complex.IsNormalizedAnalytic`
when `0 < r` and `r ≤ 1`. -/
theorem isNormalizedAnalytic_rescale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    Complex.IsNormalizedAnalytic (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg w]
  refine Complex.isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩
  · exact (hf.differentiableOn.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)
      hmaps).const_mul (r : ℂ)⁻¹
  · simp [hf.map_zero]
  · have hdf0 : HasDerivAt f (deriv f 0) ((r : ℂ) * 0) := by
      rw [mul_zero]
      exact (hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have hcomp : HasDerivAt (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w))
        ((r : ℂ)⁻¹ * (deriv f 0 * (r : ℂ))) 0 :=
      (hdf0.comp (0 : ℂ) hmul).const_mul (r : ℂ)⁻¹
    rw [hcomp.deriv, hf.deriv_zero, one_mul, inv_mul_cancel₀ hrC]

/-- Derivative of the rescaled map `w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)` when `f` is complex
differentiable on `Metric.ball 0 1`, `0 < r ≤ 1`, and `w ∈ Metric.ball 0 1`. -/
theorem deriv_rescale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun u : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * u)) w = deriv f ((r : ℂ) * w) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg w]
  have hdf := (hf.differentiableAt (isOpen_ball.mem_nhds hrw)).hasDerivAt
  have hmul : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (r : ℂ)
  have hcomp : HasDerivAt (fun u : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * u))
      ((r : ℂ)⁻¹ * (deriv f ((r : ℂ) * w) * (r : ℂ))) w :=
    (hdf.comp w hmul).const_mul (r : ℂ)⁻¹
  rw [hcomp.deriv]
  field_simp [hrC]

/-- Difference quotient `dslope _ 0` of the rescaled map `w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)` equals
`dslope f 0 ((r : ℂ) * w)` when `0 < r ≤ 1` and `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem dslope_rescale {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope (fun u : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * u)) 0 w = dslope f 0 ((r : ℂ) * w) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [mul_zero, dslope_same, dslope_same, deriv_rescale hr0 hr1 hf.differentiableOn hw, mul_zero]
  · have hrw0 : (r : ℂ) * w ≠ 0 := mul_ne_zero hrC hw0
    rw [dslope_of_ne _ hw0, slope_def_field, mul_zero, hf.map_zero, mul_zero, sub_zero, sub_zero,
      hf.dslope_eq_div hrw0]
    field_simp [hrC, hw0]

/-- Taylor coefficients of `w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)` for `n ≥ 1` equal
`Complex.taylorCoeffZero f (n + 1) * (r : ℂ) ^ n` when `0 < r ≤ 1`. -/
theorem taylorCoeffZero_rescale_succ {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (n : ℕ) :
    Complex.taylorCoeffZero (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) (n + 1) =
      Complex.taylorCoeffZero f (n + 1) * (r : ℂ) ^ n := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  let a : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else Complex.taylorCoeffZero f k * (r : ℂ) ^ (k - 1)
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * w ^ k) ((r : ℂ)⁻¹ * f ((r : ℂ) * w)) := by
    intro w hw
    have hrw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg w]
    have h0 := (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hrw).mul_left (r : ℂ)⁻¹
    refine h0.congr_fun fun k ↦ ?_
    rcases k with _ | m
    · simp [a, Complex.taylorCoeffZero_zero, hf.map_zero]
    · simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, mul_pow]
      rw [pow_succ (r : ℂ) m]
      field_simp [hrC]
  have hcoeff := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)
  simpa [a] using hcoeff

end ScalingHelpers

/-! ### Aksentiev–Ozaki–Nunokawa operator `uOperator` and reciprocal `invRatio` -/

section CoreOperators

/-- The Aksentiev–Ozaki–Nunokawa operator $\mathrm{U}_f(z) = f'(z) / (\Delta_0 f(z))^2 - 1$,
extending $(z / f(z))^2 f'(z) - 1$ holomorphically across $z = 0$. -/
@[expose] noncomputable def uOperator (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z / (dslope f 0 z) ^ 2 - 1

/-- Definitional formula for `uOperator`. -/
theorem uOperator_def (f : ℂ → ℂ) :
    uOperator f = fun z ↦ deriv f z / (dslope f 0 z) ^ 2 - 1 := by
  rfl

/-- Pointwise evaluation formula for `uOperator`. -/
@[simp, grind =]
theorem uOperator_apply (f : ℂ → ℂ) (z : ℂ) :
    uOperator f z = deriv f z / (dslope f 0 z) ^ 2 - 1 := by
  rfl

/-- At `z = 0`, `uOperator f 0 = 0` whenever `deriv f 0 = 1`. -/
theorem uOperator_zero_of_deriv_zero_eq_one {f : ℂ → ℂ} (hd : deriv f 0 = 1) :
    uOperator f 0 = 0 := by
  simp [uOperator_apply, hd]

/-- On `z ≠ 0` when `f 0 = 0`, `uOperator f z` equals `(z / f z) ^ 2 * deriv f z - 1`. -/
theorem uOperator_eq_punctured {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    uOperator f z = (z / f z) ^ 2 * deriv f z - 1 := by
  rw [uOperator_apply, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]
  by_cases hfz : f z = 0
  · simp [hfz]
  · field_simp [hz, hfz]

/-- Characterization of `Complex.IsAksentievClassU` in terms of `uOperator`. -/
theorem isAksentievClassU_iff_uOperator {f : ℂ → ℂ} :
    Complex.IsAksentievClassU f ↔
      Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖uOperator f z‖ < 1 := by
  simp only [Complex.isAksentievClassU_iff, uOperator_apply]

/-- The analytic extension `invRatio f z := (dslope f 0 z)⁻¹` of `z / f z` across `z = 0`. -/
@[expose] noncomputable def invRatio (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (dslope f 0 z)⁻¹

/-- Definitional formula for `invRatio`. -/
theorem invRatio_def (f : ℂ → ℂ) : invRatio f = fun z ↦ (dslope f 0 z)⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `invRatio`. -/
@[simp, grind =]
theorem invRatio_apply (f : ℂ → ℂ) (z : ℂ) : invRatio f z = (dslope f 0 z)⁻¹ := by
  rfl

/-- At `z = 0`, `invRatio f 0 = 1` whenever `deriv f 0 = 1`. -/
theorem invRatio_zero_of_deriv_zero_eq_one {f : ℂ → ℂ} (hd : deriv f 0 = 1) :
    invRatio f 0 = 1 := by
  simp [invRatio_apply, hd]

/-- For `f ∈ Complex.IsNormalizedAnalytic` and `z ≠ 0`, `invRatio f z = z / f z`. -/
theorem invRatio_eq_div {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ≠ 0) :
    invRatio f z = z / f z := by
  rw [invRatio_apply, hf.dslope_eq_div hz, inv_div]

/-- When `f ∈ Complex.IsNormalizedAnalytic` and `dslope f 0 z ≠ 0` on `Metric.ball 0 1`,
`invRatio f` is complex differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_invRatio {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    DifferentiableOn ℂ (invRatio f) (Metric.ball 0 1) :=
  hf.differentiableOn_dslope.inv hne

/-- The zeroth Taylor coefficient of `invRatio f` at `0` equals `1` when
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem taylorCoeffZero_invRatio_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (invRatio f) 0 = 1 := by
  rw [Complex.taylorCoeffZero_zero, invRatio_zero_of_deriv_zero_eq_one hf.deriv_zero]

/-- The first Taylor coefficient of `invRatio f` at `0` equals `-Complex.taylorCoeffZero f 2`
when `f ∈ Complex.IsNormalizedAnalytic`. -/
theorem taylorCoeffZero_invRatio_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (invRatio f) 1 = -Complex.taylorCoeffZero f 2 := by
  rw [Complex.taylorCoeffZero_one]
  have hp : DifferentiableAt ℂ (dslope f 0) 0 :=
    hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hinv : HasDerivAt (invRatio f) (-deriv (dslope f 0) 0 / (dslope f 0 0) ^ 2) 0 :=
    hp.hasDerivAt.inv (by rw [hf.dslope_zero]; exact one_ne_zero)
  rw [hinv.deriv, hf.dslope_zero, one_pow, div_one, ← Complex.taylorCoeffZero_one,
    hf.taylorCoeffZero_dslope 1]

/-- The Obradović–Tuneski transform `g(z) = ((z / f(z)) - 1) / (-a₂)`, extended holomorphically
to `z = 0` via `invRatio f`. -/
@[expose] noncomputable def obradovicTuneskiTransform (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (invRatio f z - 1) / (-Complex.taylorCoeffZero f 2)

/-- Definitional formula for `obradovicTuneskiTransform`. -/
theorem obradovicTuneskiTransform_def (f : ℂ → ℂ) :
    obradovicTuneskiTransform f = fun z ↦ (invRatio f z - 1) / (-Complex.taylorCoeffZero f 2) := by
  rfl

/-- Pointwise evaluation formula for `obradovicTuneskiTransform`. -/
@[simp, grind =]
theorem obradovicTuneskiTransform_apply (f : ℂ → ℂ) (z : ℂ) :
    obradovicTuneskiTransform f z = (invRatio f z - 1) / (-Complex.taylorCoeffZero f 2) := by
  rfl

/-- At `z = 0`, `obradovicTuneskiTransform f 0 = 0` whenever `deriv f 0 = 1`. -/
theorem obradovicTuneskiTransform_zero {f : ℂ → ℂ} (hd : deriv f 0 = 1) :
    obradovicTuneskiTransform f 0 = 0 := by
  rw [obradovicTuneskiTransform_apply, invRatio_zero_of_deriv_zero_eq_one hd]
  simp

/-- On `z ≠ 0` for `f ∈ Complex.IsNormalizedAnalytic`, `obradovicTuneskiTransform f z` equals
`(z / f z - 1) / (-Complex.taylorCoeffZero f 2)`. -/
theorem obradovicTuneskiTransform_eq_punctured {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ≠ 0) :
    obradovicTuneskiTransform f z = (z / f z - 1) / (-Complex.taylorCoeffZero f 2) := by
  rw [obradovicTuneskiTransform_apply, invRatio_eq_div hf hz]

/-- Under `f ∈ Complex.IsNormalizedAnalytic`, nonvanishing `dslope f 0`, and `a₂ ≠ 0`,
`obradovicTuneskiTransform f` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_obradovicTuneskiTransform {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    Complex.IsNormalizedAnalytic (obradovicTuneskiTransform f) := by
  refine Complex.isNormalizedAnalytic_iff.mpr ⟨?_, obradovicTuneskiTransform_zero hf.deriv_zero, ?_⟩
  · exact ((differentiableOn_invRatio hf hne).sub (differentiableOn_const 1)).div_const
      (-Complex.taylorCoeffZero f 2)
  · have hq : DifferentiableAt ℂ (invRatio f) 0 :=
      (differentiableOn_invRatio hf hne).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd : HasDerivAt (obradovicTuneskiTransform f)
        (deriv (invRatio f) 0 / (-Complex.taylorCoeffZero f 2)) 0 :=
      (hq.hasDerivAt.sub_const 1).div_const (-Complex.taylorCoeffZero f 2)
    rw [hd.deriv, ← Complex.taylorCoeffZero_one, taylorCoeffZero_invRatio_one hf,
      div_self (neg_ne_zero.mpr ha₂)]

/-- For `n ≥ 2` (written `n + 2`), the `(n + 2)`-th Taylor coefficient of
`obradovicTuneskiTransform f` is `Complex.taylorCoeffZero (invRatio f) (n + 2) /
(-Complex.taylorCoeffZero f 2)`. -/
theorem taylorCoeffZero_obradovicTuneskiTransform_add_two {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) (n : ℕ) :
    Complex.taylorCoeffZero (obradovicTuneskiTransform f) (n + 2) =
      Complex.taylorCoeffZero (invRatio f) (n + 2) / (-Complex.taylorCoeffZero f 2) := by
  let g := obradovicTuneskiTransform f
  let a₂ := Complex.taylorCoeffZero f 2
  have hdiff_q := differentiableOn_invRatio hf hne
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else Complex.taylorCoeffZero (invRatio f) k / (-a₂)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (g z) := by
    intro z hz
    have hq := Complex.hasSum_taylorCoeffZero_mul_pow hdiff_q hz
    have hq_sub :
        HasSum (fun k : ℕ ↦ (if k = 0 then 0 else Complex.taylorCoeffZero (invRatio f) k) * z ^ k)
          (invRatio f z - 1) := by
      refine (hq.sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).congr_fun fun k ↦ ?_
      rcases k with _ | m
      · simp [taylorCoeffZero_invRatio_zero hf]
      · simp
    refine (hq_sub.div_const (-a₂)).congr_fun fun k ↦ ?_
    rcases k with _ | m
    · simp [c]
    · simp [c]; ring
  have hcoeff := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 2)
  simpa [g, c, a₂] using hcoeff

end CoreOperators

/-! ### Disc-radius membership classes (`|z| < r`) -/

section DiscRadiusClasses

/-- Membership of `f` in `Complex.IsAksentievClassU` on the disc `|z| < r` (`0 < r ≤ 1`),
defined via the rescaling `w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w) ∈ Complex.IsAksentievClassU`. -/
def IsAksentievClassUOnBall (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
    Complex.IsAksentievClassU (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w))

/-- Definitional characterization of `IsAksentievClassUOnBall`. -/
theorem isAksentievClassUOnBall_def (r : ℝ) (f : ℂ → ℂ) :
    IsAksentievClassUOnBall r f ↔
      0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        Complex.IsAksentievClassU (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) := Iff.rfl

/-- Definitional characterization of `IsAksentievClassUOnBall`. -/
@[simp, grind =]
theorem isAksentievClassUOnBall_iff (r : ℝ) (f : ℂ → ℂ) :
    IsAksentievClassUOnBall r f ↔
      0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        Complex.IsAksentievClassU (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) := Iff.rfl

/-- At radius `r = 1`, `IsAksentievClassUOnBall 1 f` is equivalent to `Complex.IsAksentievClassU f`.
-/
theorem isAksentievClassUOnBall_one_iff {f : ℂ → ℂ} :
    IsAksentievClassUOnBall 1 f ↔ Complex.IsAksentievClassU f := by
  rw [isAksentievClassUOnBall_iff]
  simp only [zero_lt_one, le_refl, true_and, Complex.ofReal_one, inv_one, one_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isNormalizedAnalytic, h⟩⟩

/-- Pointwise characterization of `IsAksentievClassUOnBall r f` in terms of `uOperator` on
`Metric.ball (0 : ℂ) r`. -/
theorem isAksentievClassUOnBall_iff_uOperator {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    IsAksentievClassUOnBall r f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0 ∧ ‖uOperator f z‖ < 1 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [isAksentievClassUOnBall_iff, isAksentievClassU_iff_uOperator]
  constructor
  · rintro ⟨_, _, _, _, hne, hu⟩ z hz
    let w : ℂ := (r : ℂ)⁻¹ * z
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        inv_mul_lt_one₀ hr0]
      exact hz
    have hzw : (r : ℂ) * w = z := by dsimp [w]; field_simp [hrC]
    have hne' := hne w hw
    have hu' := hu w hw
    rw [dslope_rescale hr0 hr1 hf hw, hzw] at hne'
    rw [uOperator_apply, deriv_rescale hr0 hr1 hf.differentiableOn hw,
      dslope_rescale hr0 hr1 hf hw, hzw, ← uOperator_apply] at hu'
    exact ⟨hne', hu'⟩
  · intro h
    refine ⟨hr0, hr1, hf, isNormalizedAnalytic_rescale hr0 hr1 hf, ?_, ?_⟩
    · intro w hw
      have hzw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_lt_of_lt_one_right hr0 hw
      rw [dslope_rescale hr0 hr1 hf hw]
      exact (h _ hzw).1
    · intro w hw
      have hzw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_lt_of_lt_one_right hr0 hw
      rw [uOperator_apply, deriv_rescale hr0 hr1 hf.differentiableOn hw,
        dslope_rescale hr0 hr1 hf hw, ← uOperator_apply]
      exact (h _ hzw).2

/-- Punctured-disc characterization of `IsAksentievClassUOnBall r f`: `f z ≠ 0` and
`‖(z / f z) ^ 2 * deriv f z - 1‖ < 1` for all `0 < ‖z‖ < r`. -/
theorem isAksentievClassUOnBall_iff_punctured {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    IsAksentievClassUOnBall r f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → f z ≠ 0 ∧ ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 := by
  rw [isAksentievClassUOnBall_iff_uOperator hr0 hr1 hf]
  constructor
  · intro h z hz hz0
    obtain ⟨hdne, hult⟩ := h z hz
    rw [hf.dslope_eq_div hz0, div_eq_mul_inv] at hdne
    refine ⟨left_ne_zero_of_mul hdne, ?_⟩
    rwa [← uOperator_eq_punctured hf.map_zero hz0]
  · intro h z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hf.dslope_zero, uOperator_zero_of_deriv_zero_eq_one hf.deriv_zero, norm_zero]
      exact ⟨one_ne_zero, zero_lt_one⟩
    · obtain ⟨hfz, hlt⟩ := h z hz hz0
      refine ⟨?_, ?_⟩
      · rw [hf.dslope_eq_div hz0]; exact div_ne_zero hfz hz0
      · rwa [uOperator_eq_punctured hf.map_zero hz0]

private lemma injOn_ball_of_injOn_rescale {r : ℝ} (hr0 : 0 < r) {f : ℂ → ℂ}
    (hinj : Set.InjOn (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) (Metric.ball 0 1)) :
    Set.InjOn f (Metric.ball 0 r) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  intro z₁ hz₁ z₂ hz₂ heq
  have hw₁ : (r : ℂ)⁻¹ * z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz₁ ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_one₀ hr0]
    exact hz₁
  have hw₂ : (r : ℂ)⁻¹ * z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz₂ ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_one₀ hr0]
    exact hz₂
  have hres : (r : ℂ)⁻¹ * f ((r : ℂ) * ((r : ℂ)⁻¹ * z₁)) =
      (r : ℂ)⁻¹ * f ((r : ℂ) * ((r : ℂ)⁻¹ * z₂)) := by
    rw [mul_inv_cancel_left₀ hrC, mul_inv_cancel_left₀ hrC, heq]
  exact mul_left_cancel₀ (inv_ne_zero hrC) (hinj hw₁ hw₂ hres)

/-- Every function in `IsAksentievClassUOnBall r f` is injective (univalent) on
`Metric.ball (0 : ℂ) r`. -/
theorem IsAksentievClassUOnBall.injOn {r : ℝ} {f : ℂ → ℂ} (hf : IsAksentievClassUOnBall r f) :
    Set.InjOn f (Metric.ball 0 r) :=
  injOn_ball_of_injOn_rescale hf.1 hf.2.2.2.isSchlicht.injOn

/-- Monotonicity of `IsAksentievClassUOnBall` with respect to smaller positive radii. -/
theorem IsAksentievClassUOnBall.mono {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsAksentievClassUOnBall r₂ f) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    IsAksentievClassUOnBall r₁ f := by
  have ⟨hr₂0, hr₂1, hfA, _⟩ := hf
  have h1 := (isAksentievClassUOnBall_iff_uOperator hr₂0 hr₂1 hfA).mp hf
  exact (isAksentievClassUOnBall_iff_uOperator hr₁ (h12.trans hr₂1) hfA).mpr
    fun z hz ↦ h1 z (Metric.ball_subset_ball h12 hz)

/-- Membership of `f` in `Complex.IsStarlikeUnivalent` ($\mathcal{S}^\star$) on the disc
`|z| < r` (`0 < r ≤ 1`). -/
def IsStarlikeOnBall (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
    Complex.IsStarlikeUnivalent (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w))

/-- Definitional characterization of `IsStarlikeOnBall`. -/
@[simp, grind =]
theorem isStarlikeOnBall_iff (r : ℝ) (f : ℂ → ℂ) :
    IsStarlikeOnBall r f ↔
      0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        Complex.IsStarlikeUnivalent (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) := Iff.rfl

/-- Sufficient logarithmic-derivative disc criterion for `IsStarlikeOnBall`: if `0 < r ≤ 1`,
`f ∈ Complex.IsNormalizedAnalytic`, `f z ≠ 0` on `0 < ‖z‖ < r`, and
`‖z * deriv f z / f z - 1‖ < 1` on `0 < ‖z‖ < r`, then `IsStarlikeOnBall r f`. -/
theorem isStarlikeOnBall_of_norm_logDeriv_sub_one_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → f z ≠ 0 ∧ ‖z * deriv f z / f z - 1‖ < 1) :
    IsStarlikeOnBall r f := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  refine ⟨hr0, hr1, hf, Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos.mpr
    ⟨isNormalizedAnalytic_rescale hr0 hr1 hf, fun w hw hw0 ↦ ?_⟩⟩
  have hzw0 : (r : ℂ) * w ≠ 0 := mul_ne_zero hrC hw0
  have hzw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_lt_of_lt_one_right hr0 hw
  obtain ⟨hfzw, hlt⟩ := hbd ((r : ℂ) * w) hzw hzw0
  have hmul_ne : (r : ℂ)⁻¹ * f ((r : ℂ) * w) ≠ 0 := mul_ne_zero (inv_ne_zero hrC) hfzw
  refine ⟨hmul_ne, ?_⟩
  have hid : w * deriv (fun u : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * u)) w /
      ((r : ℂ)⁻¹ * f ((r : ℂ) * w)) = ((r : ℂ) * w) * deriv f ((r : ℂ) * w) / f ((r : ℂ) * w) := by
    rw [deriv_rescale hr0 hr1 hf.differentiableOn hw]
    field_simp [hrC, hfzw]
  rw [hid]
  have hre : 1 - (((r : ℂ) * w) * deriv f ((r : ℂ) * w) / f ((r : ℂ) * w)).re < 1 := by
    have h1 := Complex.re_le_norm (1 - ((r : ℂ) * w) * deriv f ((r : ℂ) * w) / f ((r : ℂ) * w))
    rw [Complex.sub_re, Complex.one_re] at h1
    have hnorm : ‖1 - ((r : ℂ) * w) * deriv f ((r : ℂ) * w) / f ((r : ℂ) * w)‖ =
        ‖((r : ℂ) * w) * deriv f ((r : ℂ) * w) / f ((r : ℂ) * w) - 1‖ := by
      rw [← norm_neg, neg_sub]
    linarith [hnorm ▸ hlt]
  linarith

/-- Every function in `IsStarlikeOnBall r f` is injective on `Metric.ball (0 : ℂ) r`. -/
theorem IsStarlikeOnBall.injOn {r : ℝ} {f : ℂ → ℂ} (hf : IsStarlikeOnBall r f) :
    Set.InjOn f (Metric.ball 0 r) :=
  injOn_ball_of_injOn_rescale hf.1 hf.2.2.2.isSchlicht.injOn

/-- Bounded turning (`|f'(z) - 1| < 1`) on the disc `|z| < r` (`0 < r ≤ 1`). -/
def IsBoundedTurningOnBall (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, ‖deriv f z - 1‖ < 1

/-- Definitional characterization of `IsBoundedTurningOnBall`. -/
@[simp, grind =]
theorem isBoundedTurningOnBall_iff (r : ℝ) (f : ℂ → ℂ) :
    IsBoundedTurningOnBall r f ↔
      0 < r ∧ r ≤ 1 ∧ Complex.IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, ‖deriv f z - 1‖ < 1 := Iff.rfl

/-- Every function in `IsBoundedTurningOnBall r f` is injective on `Metric.ball (0 : ℂ) r`. -/
theorem IsBoundedTurningOnBall.injOn {r : ℝ} {f : ℂ → ℂ} (hf : IsBoundedTurningOnBall r f) :
    Set.InjOn f (Metric.ball 0 r) := by
  obtain ⟨hr0, hr1, hfA, hbd⟩ := hf
  let h : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)
  have hNW : Complex.IsNoshiroWarschawski h := by
    refine Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
      ⟨isNormalizedAnalytic_rescale hr0 hr1 hfA, fun w hw ↦ ?_⟩
    have hzw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 hw
    have hlt := hbd ((r : ℂ) * w) hzw
    rw [← deriv_rescale hr0 hr1 hfA.differentiableOn hw] at hlt
    have hre : 1 - (deriv h w).re < 1 := by
      have h1 := Complex.re_le_norm (1 - deriv h w)
      rw [Complex.sub_re, Complex.one_re, ← norm_neg, neg_sub] at h1
      linarith
    linarith
  exact injOn_ball_of_injOn_rescale hr0 hNW.isSchlicht.injOn

end DiscRadiusClasses

/-! ### The class $\mathcal{S}^+$ -/

section ClassSPlus

/-- The class $\mathcal{S}^+$ of functions $f \in \mathcal{S}$ (`Complex.IsSchlicht f`) whose
reciprocal `invRatio f z = z / f z` has Taylor expansion $1 + \sum_{n=1}^\infty b_n z^n$ with
nonnegative real coefficients $b_n \ge 0$ for all $n \ge 1$. -/
def IsClassSPlus (f : ℂ → ℂ) : Prop :=
  Complex.IsSchlicht f ∧
    ∀ n : ℕ, 1 ≤ n →
      (Complex.taylorCoeffZero (invRatio f) n).im = 0 ∧
        0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re

/-- Definitional formula for `IsClassSPlus`. -/
theorem isClassSPlus_def {f : ℂ → ℂ} :
    IsClassSPlus f ↔
      Complex.IsSchlicht f ∧
        ∀ n : ℕ, 1 ≤ n →
          (Complex.taylorCoeffZero (invRatio f) n).im = 0 ∧
            0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re := Iff.rfl

/-- Definitional characterization of `IsClassSPlus`. -/
@[simp, grind =]
theorem isClassSPlus_iff {f : ℂ → ℂ} :
    IsClassSPlus f ↔
      Complex.IsSchlicht f ∧
        ∀ n : ℕ, 1 ≤ n →
          (Complex.taylorCoeffZero (invRatio f) n).im = 0 ∧
            0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re := Iff.rfl

/-- Every function in `IsClassSPlus` belongs to `Complex.IsSchlicht`. -/
theorem IsClassSPlus.isSchlicht {f : ℂ → ℂ} (hf : IsClassSPlus f) : Complex.IsSchlicht f := hf.1

/-- Every function in `IsClassSPlus` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsClassSPlus.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsClassSPlus f) :
    Complex.IsNormalizedAnalytic f := hf.isSchlicht.isNormalizedAnalytic

/-- For `f ∈ IsClassSPlus` and `n ≥ 1`, the `n`-th Taylor coefficient of `invRatio f` has zero
imaginary part. -/
theorem IsClassSPlus.coeff_im_eq_zero {f : ℂ → ℂ} (hf : IsClassSPlus f) {n : ℕ} (hn : 1 ≤ n) :
    (Complex.taylorCoeffZero (invRatio f) n).im = 0 := (hf.2 n hn).1

/-- For `f ∈ IsClassSPlus` and `n ≥ 1`, the `n`-th Taylor coefficient of `invRatio f` has
nonnegative real part. -/
theorem IsClassSPlus.coeff_re_nonneg {f : ℂ → ℂ} (hf : IsClassSPlus f) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re := (hf.2 n hn).2

/-- For `f ∈ IsClassSPlus` and `n ≥ 1`, `Complex.taylorCoeffZero (invRatio f) n` equals the cast
of its real part. -/
theorem IsClassSPlus.coeff_eq_ofReal {f : ℂ → ℂ} (hf : IsClassSPlus f) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero (invRatio f) n =
      ((Complex.taylorCoeffZero (invRatio f) n).re : ℂ) :=
  Complex.ext rfl (hf.coeff_im_eq_zero hn)

/-- For `f ∈ IsClassSPlus`, the norm of `a₂ = f''(0)/2` equals
`b₁ = (taylorCoeffZero (invRatio f) 1).re`, and `a₂ = -(b₁ : ℂ)`. -/
theorem IsClassSPlus.norm_a2_eq_coeff_one {f : ℂ → ℂ} (hf : IsClassSPlus f) :
    ‖Complex.taylorCoeffZero f 2‖ = (Complex.taylorCoeffZero (invRatio f) 1).re := by
  have h1 := taylorCoeffZero_invRatio_one hf.isNormalizedAnalytic
  have hof : Complex.taylorCoeffZero (invRatio f) 1 =
      ((Complex.taylorCoeffZero (invRatio f) 1).re : ℂ) := hf.coeff_eq_ofReal le_rfl
  have ha2 : Complex.taylorCoeffZero f 2 =
      -(((Complex.taylorCoeffZero (invRatio f) 1).re : ℝ) : ℂ) := by
    rw [← hof]
    linear_combination h1
  rw [ha2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hf.coeff_re_nonneg le_rfl)]

/-- For `f ∈ IsClassSPlus`, `invRatio f z - 1` has the convergent power series
`∑' n, (b (n + 1) : ℂ) * z ^ (n + 1)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsClassSPlus.hasSum_invRatio {f : ℂ → ℂ} (hf : IsClassSPlus f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((Complex.taylorCoeffZero (invRatio f) (n + 1)).re : ℂ) * z ^ (n + 1))
      (invRatio f z - 1) := by
  have hdiff : DifferentiableOn ℂ (invRatio f) (Metric.ball 0 1) :=
    differentiableOn_invRatio hf.isNormalizedAnalytic
      fun w hw ↦ dslope_ne_zero_of_isSchlicht hf.isSchlicht hw
  have h0 := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hdiff hz)
  simp only [Finset.sum_range_one, pow_zero, mul_one,
    taylorCoeffZero_invRatio_zero hf.isNormalizedAnalytic] at h0
  refine h0.congr_fun fun n ↦ ?_
  rw [← hf.coeff_eq_ofReal (Nat.succ_le_succ (Nat.zero_le n))]

/-- The identity map `id` belongs to `IsClassSPlus`. -/
theorem isClassSPlus_id : IsClassSPlus id := by
  refine ⟨Complex.isSchlicht_id, fun n hn ↦ ?_⟩
  have hinv : Set.EqOn (invRatio id) (fun _ ↦ 1) (Metric.ball 0 1) := fun z _ ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [invRatio_apply]
    · simp [invRatio_apply, dslope_of_ne _ hz0, slope_def_field, hz0]
  have hev : invRatio id =ᶠ[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
    hinv.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [Complex.taylorCoeffZero_congr_nhds hev n]
  have hd0 : iteratedDeriv n (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
    rcases n with _ | m
    · omega
    · simp [iteratedDeriv_succ']
  simp [Complex.taylorCoeffZero_def, hd0]

/-- The negative-axis Koebe function `z ↦ z / (1 + z) ^ 2` belongs to `IsClassSPlus`
(line 336 of `main.tex`). -/
theorem isClassSPlus_koebeNeg : IsClassSPlus (fun z : ℂ ↦ z / (1 + z) ^ 2) := by
  let k : ℂ → ℂ := fun z ↦ z / (1 + z) ^ 2
  have hk_sch : Complex.IsSchlicht k := by
    have hk_rot : Set.EqOn k (Complex.rotatedKoebeFun Real.pi) (Metric.ball 0 1) := fun z _ ↦ by
      rw [Complex.rotatedKoebeFun_apply, Complex.exp_pi_mul_I]
      simp [k]
    exact (Complex.isSchlicht_rotatedKoebeFun Real.pi).congr hk_rot.symm
  refine ⟨hk_sch, fun n hn ↦ ?_⟩
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h0 ↦ by
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mem_ball_zero_iff, hz1, norm_neg, norm_one] at hz
    exact lt_irrefl 1 hz
  have hinv : Set.EqOn (invRatio k) (fun z : ℂ ↦ 1 + 2 * z + z ^ 2) (Metric.ball 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [invRatio_zero_of_deriv_zero_eq_one hk_sch.deriv_zero]
      ring
    · rw [invRatio_eq_div hk_sch.isNormalizedAnalytic hz0]
      have hne := h1z z hz
      dsimp [k]
      field_simp [hz0, hne]
      ring
  have hev : invRatio k =ᶠ[𝓝 0] (fun z : ℂ ↦ 1 + 2 * z + z ^ 2) :=
    hinv.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [Complex.taylorCoeffZero_congr_nhds hev n]
  let p : ℕ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 then 2 else if m = 2 then 1 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ p m * z ^ m) (1 + 2 * z + z ^ 2) := fun z _ ↦ by
    have hfsum : HasSum (fun m : ℕ ↦ p m * z ^ m) (∑ m ∈ Finset.range 3, p m * z ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        have hm3 : 3 ≤ m := not_lt.mp (Finset.mem_range.not.mp hm)
        simp [p, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
    have hval : ∑ m ∈ Finset.range 3, p m * z ^ m = 1 + 2 * z + z ^ 2 := by
      simp [Finset.sum_range_succ, p]
    rwa [hval] at hfsum
  have hcoeff := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n
  rw [hcoeff]
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hgt
  · omega
  · simp [p]
  · rcases eq_or_ne n 2 with rfl | hn2
    · simp [p]
    · simp [p, show n ≠ 0 by omega, show n ≠ 1 by omega, hn2]

/-- Negative witness: the standard Koebe function `Complex.koebeFun` (`z / (1 - z) ^ 2`) does
not belong to `IsClassSPlus` because its first inverse coefficient is `b₁ = -2 < 0`. -/
theorem not_isClassSPlus_koebeFun : ¬ IsClassSPlus Complex.koebeFun := fun hk ↦ by
  have hre := hk.coeff_re_nonneg (n := 1) le_rfl
  rw [taylorCoeffZero_invRatio_one hk.isNormalizedAnalytic, Complex.taylorCoeffZero_def,
    show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat] at hre
  have ha2 : iteratedDeriv 2 Complex.koebeFun 0 / 2 = 2 := by
    have h0 := Complex.iteratedDeriv_two_rotatedKoebeFun_zero 0
    have hfun : Complex.rotatedKoebeFun 0 = Complex.koebeFun :=
      funext Complex.rotatedKoebeFun_zero
    rw [hfun, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    exact h0
  rw [ha2] at hre
  norm_num at hre

/-- Positive non-vacuity witness for `IsClassSPlus`: `z ↦ z / (1 + z) ^ 2` belongs to
`IsClassSPlus` with nontrivial coefficient `a₂ = -2 ≠ 0`. -/
theorem exists_isClassSPlus :
    ∃ f : ℂ → ℂ, IsClassSPlus f ∧ Complex.taylorCoeffZero f 2 ≠ 0 := by
  refine ⟨fun z : ℂ ↦ z / (1 + z) ^ 2, isClassSPlus_koebeNeg, ?_⟩
  have h1 : Complex.taylorCoeffZero (invRatio (fun z : ℂ ↦ z / (1 + z) ^ 2)) 1 = 2 := by
    have hinv : invRatio (fun z : ℂ ↦ z / (1 + z) ^ 2) =ᶠ[𝓝 0]
        (fun z : ℂ ↦ 1 + 2 * z + z ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [invRatio_zero_of_deriv_zero_eq_one isClassSPlus_koebeNeg.isSchlicht.deriv_zero]
        ring
      · have h1z : 1 + z ≠ 0 := fun h0 ↦ by
          have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
          rw [mem_ball_zero_iff, hz1, norm_neg, norm_one] at hz
          exact lt_irrefl 1 hz
        rw [invRatio_eq_div isClassSPlus_koebeNeg.isNormalizedAnalytic hz0]
        field_simp [hz0, h1z]; ring
    rw [Complex.taylorCoeffZero_congr_nhds hinv 1, Complex.taylorCoeffZero_one]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 + 2 * z + z ^ 2)
        (0 + 2 * 1 + ((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1) * 1) 0 :=
      (((hasDerivAt_const (0 : ℂ) 1).add ((hasDerivAt_id (0 : ℂ)).const_mul 2)).add
        ((hasDerivAt_id (0 : ℂ)).pow 2))
    rw [hd.deriv]; ring
  rw [taylorCoeffZero_invRatio_one isClassSPlus_koebeNeg.isNormalizedAnalytic] at h1
  intro h0
  rw [h0, neg_zero] at h1
  norm_num at h1

/-- Negative witness for `IsClassSPlus`. -/
theorem exists_not_isClassSPlus : ∃ f : ℂ → ℂ, ¬ IsClassSPlus f :=
  ⟨Complex.koebeFun, not_isClassSPlus_koebeFun⟩

/-- Positive non-vacuity witness for `IsAksentievClassUOnBall`. -/
theorem exists_isAksentievClassUOnBall :
    ∃ r : ℝ, ∃ f : ℂ → ℂ, IsAksentievClassUOnBall r f := by
  refine ⟨1, Complex.koebeFun, isAksentievClassUOnBall_one_iff.mpr ?_⟩
  have hfun : Complex.koebeFun = fun z : ℂ ↦ z / (1 - z) ^ 2 := funext Complex.koebeFun_apply
  rw [hfun]
  exact Complex.isAksentievClassU_koebe

/-- Negative witness for `IsAksentievClassUOnBall`. -/
theorem exists_not_isAksentievClassUOnBall :
    ∃ r : ℝ, ∃ f : ℂ → ℂ, ¬ IsAksentievClassUOnBall r f :=
  ⟨1, fun z : ℂ ↦ z + 2 * z ^ 2, fun h ↦
    Complex.not_isAksentievClassU_add_two_mul_sq (isAksentievClassUOnBall_one_iff.mp h)⟩

end ClassSPlus

end Papers.arxiv_2209_12688
