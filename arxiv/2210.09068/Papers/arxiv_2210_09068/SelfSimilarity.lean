module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_09068.ImpurityModel
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Papers.arxiv_2210_09068.ModuliMetric
import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Self-Similarity Near the Moduli Space Boundary (Section 4)

Formalization of Section 4 (Eqs. (22)–(24), lines 269–291) of C. Adam, K. Oles,
T. Romanczukiewicz, and A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`),
covering:

1. **Asymptotic peakon profile `phiInfty` (Eq. (22))**: scaling form, evenness, range
   `[2π + 2/a, 2π)`, global minimum and derivative jump (spike) at `x = 0`, continuity,
   monotonicity on `[0, ∞)` and `(-∞, 0]`, and `±∞` limits.
2. **Convergence of `phiAKK` to `phiInfty` as `a → -∞`**: uniform `O(|a|^(-2))` bound,
   `L²` membership and `O((-a)^(-3/2))` convergence rate (`∫ (phiAKK - phiInfty)^2 ≤ 6 / (-a)^3`),
   and relative `L²` convergence `O(|a|^(-2)) → 0` against `∫ (phiAKK - 2π)^2`.
3. **Time-dependent generalized self-similarity (Eqs. (23)–(24))**: evaluation along the
   collapse trajectory `a(t) = -(v_b t)^(-2)`, generalized scaling symmetry
   `δΦ_∞(x, t) = λ^(-2) δΦ_∞(λ^(-2) x, λ t)`, exact `L²` norm `8 (v_b t)^2`, and absence of
   `L^∞`/`L²` blow-up at `t = 0`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09068

/-! ### 1. Asymptotic Peakon Profile `phiInfty` (Eq. (22)) -/

/-- Asymptotic peakon approximation `Φ_∞(x; a) = 2π - 2 / (|x| - a)` to `phiAKK x a` as
`a → -∞` (Eq. (22)). -/
noncomputable def phiInfty (x a : ℝ) : ℝ :=
  2 * Real.pi - 2 / (|x| - a)

/-- Definitional equality for `phiInfty`. -/
theorem phiInfty_def : phiInfty = fun x a ↦ 2 * Real.pi - 2 / (|x| - a) := by rfl

/-- Evaluation of `phiInfty`. -/
@[simp]
theorem phiInfty_apply (x a : ℝ) : phiInfty x a = 2 * Real.pi - 2 / (|x| - a) := by rfl

/-- Algebraic scaling identity (Eq. (22)): for `a < 0`,
`phiInfty x a = 2 * π + 2 * a⁻¹ / (|x / a| + 1)`. -/
theorem phiInfty_eq_scaled {a : ℝ} (ha : a < 0) (x : ℝ) :
    phiInfty x a = 2 * Real.pi + 2 * a⁻¹ / (|x / a| + 1) := by
  have hane : a ≠ 0 := ha.ne
  have hden1 : |x| - a ≠ 0 := by linarith [abs_nonneg x]
  have habs : |x / a| = |x| / (-a) := by rw [abs_div, abs_of_neg ha]
  have hsub : |x| / (-a) + 1 = (|x| - a) / (-a) := by
    field_simp [hane]
    ring
  rw [phiInfty_apply, habs, hsub]
  field_simp [hane, hden1]
  ring

/-- Spatial evenness of `phiInfty`. -/
theorem phiInfty_neg_left (x a : ℝ) : phiInfty (-x) a = phiInfty x a := by
  simp [phiInfty_apply, abs_neg]

/-- Value of `phiInfty` at the spike `x = 0`. -/
theorem phiInfty_zero_left (a : ℝ) : phiInfty 0 a = 2 * Real.pi + 2 / a := by
  rw [phiInfty_apply, abs_zero, zero_sub]
  ring

/-- For `a < 0`, `phiInfty x a` lies in `[2π + 2/a, 2π)`. -/
theorem phiInfty_mem_Ico {a : ℝ} (ha : a < 0) (x : ℝ) :
    phiInfty x a ∈ Ico (2 * Real.pi + 2 / a) (2 * Real.pi) := by
  have hpos : 0 < |x| - a := by linarith [abs_nonneg x]
  have hle : -a ≤ |x| - a := by linarith [abs_nonneg x]
  have hneg_pos : 0 < -a := neg_pos.mpr ha
  have hdiv_le : 2 / (|x| - a) ≤ 2 / (-a) :=
    div_le_div_of_nonneg_left (by norm_num) hneg_pos hle
  have hdiv_pos : 0 < 2 / (|x| - a) := div_pos (by norm_num) hpos
  rw [phiInfty_apply]
  refine ⟨?_, by linarith⟩
  have heq : 2 / (-a) = -(2 / a) := by ring
  linarith

/-- Strict upper bound `phiInfty x a < 2π` for `a < 0`. -/
theorem phiInfty_lt_two_pi {a : ℝ} (ha : a < 0) (x : ℝ) : phiInfty x a < 2 * Real.pi :=
  (phiInfty_mem_Ico ha x).2

/-- Global minimum of `phiInfty · a` at `x = 0` for `a < 0`. -/
theorem phiInfty_zero_le {a : ℝ} (ha : a < 0) (x : ℝ) : phiInfty 0 a ≤ phiInfty x a := by
  rw [phiInfty_zero_left]
  exact (phiInfty_mem_Ico ha x).1

/-- Strict monotonicity of `x ↦ phiInfty x a` on `[0, ∞)` for `a < 0`. -/
theorem strictMonoOn_phiInfty_Ici {a : ℝ} (ha : a < 0) :
    StrictMonoOn (fun x ↦ phiInfty x a) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [phiInfty_apply, phiInfty_apply, abs_of_nonneg hx, abs_of_nonneg hy]
  have hxpos : 0 < x - a := by linarith [show (0 : ℝ) ≤ x from hx]
  have hlt : 2 / (y - a) < 2 / (x - a) :=
    div_lt_div_of_pos_left (by norm_num) hxpos (by linarith)
  linarith

/-- Strict antimonotonicity of `x ↦ phiInfty x a` on `(-∞, 0]` for `a < 0`. -/
theorem strictAntiOn_phiInfty_Iic {a : ℝ} (ha : a < 0) :
    StrictAntiOn (fun x ↦ phiInfty x a) (Iic 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [← phiInfty_neg_left x a, ← phiInfty_neg_left y a]
  exact strictMonoOn_phiInfty_Ici ha (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)

/-- Strict antimonotonicity of `a ↦ phiInfty x a` on `(-∞, 0)`. -/
theorem strictAntiOn_phiInfty_right_Iio (x : ℝ) :
    StrictAntiOn (fun a ↦ phiInfty x a) (Iio 0) := by
  intro a ha b hb hab
  dsimp only
  rw [phiInfty_apply, phiInfty_apply]
  have hbpos : 0 < |x| - b := by linarith [abs_nonneg x, show b < 0 from hb]
  have hlt : 2 / (|x| - a) < 2 / (|x| - b) :=
    div_lt_div_of_pos_left (by norm_num) hbpos (by linarith)
  linarith

/-- Limit of `phiInfty x a` as `x → +∞`. -/
theorem tendsto_phiInfty_atTop (a : ℝ) :
    Tendsto (fun x ↦ phiInfty x a) atTop (𝓝 (2 * Real.pi)) := by
  have hden : Tendsto (fun x : ℝ ↦ |x| - a) atTop atTop :=
    tendsto_abs_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun x : ℝ ↦ 2 / (|x| - a)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden
  have hlim : Tendsto (fun x : ℝ ↦ 2 * Real.pi - 2 / (|x| - a)) atTop (𝓝 (2 * Real.pi - 0)) :=
    tendsto_const_nhds.sub hinv
  simpa only [phiInfty_def, sub_zero] using hlim

/-- Limit of `phiInfty x a` as `x → -∞`. -/
theorem tendsto_phiInfty_atBot (a : ℝ) :
    Tendsto (fun x ↦ phiInfty x a) atBot (𝓝 (2 * Real.pi)) := by
  have heq : (fun x ↦ phiInfty x a) = fun x ↦ phiInfty (-x) a := by
    funext x
    rw [phiInfty_neg_left]
  rw [heq]
  exact (tendsto_phiInfty_atTop a).comp tendsto_neg_atBot_atTop

/-- Continuity of `x ↦ phiInfty x a` for `a < 0`. -/
theorem continuous_phiInfty_left {a : ℝ} (ha : a < 0) :
    Continuous (fun x ↦ phiInfty x a) := by
  rw [phiInfty_def]
  refine continuous_const.sub (continuous_const.div (continuous_abs.sub continuous_const) ?_)
  intro x
  linarith [abs_nonneg x]

/-- Spatial derivative of `phiInfty · a` on `(0, ∞)` for `a < 0`. -/
theorem hasDerivAt_phiInfty_pos {a x : ℝ} (ha : a < 0) (hx : 0 < x) :
    HasDerivAt (fun y ↦ phiInfty y a) (2 / (x - a) ^ 2) x := by
  have hne : x - a ≠ 0 := by linarith
  have hden : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  have hinv := (hden.inv hne).const_mul (2 : ℝ)
  have hbase : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi - 2 / (y - a)) (2 / (x - a) ^ 2) x := by
    convert (hasDerivAt_const x (2 * Real.pi)).sub hinv using 1
    · ext y
      simp [div_eq_mul_inv]
    · ring
  have hcongr : (fun y ↦ phiInfty y a) =ᶠ[𝓝 x] fun y ↦ 2 * Real.pi - 2 / (y - a) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [phiInfty_apply, abs_of_pos hy]
  exact hbase.congr_of_eventuallyEq hcongr

/-- Spatial derivative of `phiInfty · a` on `(-∞, 0)` for `a < 0`. -/
theorem hasDerivAt_phiInfty_neg {a x : ℝ} (ha : a < 0) (hx : x < 0) :
    HasDerivAt (fun y ↦ phiInfty y a) (-2 / (-x - a) ^ 2) x := by
  have hne : -x - a ≠ 0 := by linarith
  have hden : HasDerivAt (fun y : ℝ ↦ -y - a) (-1) x := (hasDerivAt_neg x).sub_const a
  have hinv := (hden.inv hne).const_mul (2 : ℝ)
  have hbase : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi - 2 / (-y - a))
      (-2 / (-x - a) ^ 2) x := by
    convert (hasDerivAt_const x (2 * Real.pi)).sub hinv using 1
    · ext y
      simp [div_eq_mul_inv]
    · ring
  have hcongr : (fun y ↦ phiInfty y a) =ᶠ[𝓝 x] fun y ↦ 2 * Real.pi - 2 / (-y - a) := by
    filter_upwards [eventually_lt_nhds hx] with y hy
    rw [phiInfty_apply, abs_of_neg hy]
  exact hbase.congr_of_eventuallyEq hcongr

/-- Explicit spatial derivative of `phiInfty · a` on `(0, ∞)` for `a < 0`. -/
theorem deriv_phiInfty_pos {a x : ℝ} (ha : a < 0) (hx : 0 < x) :
    deriv (fun y ↦ phiInfty y a) x = 2 / (x - a) ^ 2 :=
  (hasDerivAt_phiInfty_pos ha hx).deriv

/-- Explicit spatial derivative of `phiInfty · a` on `(-∞, 0)` for `a < 0`. -/
theorem deriv_phiInfty_neg {a x : ℝ} (ha : a < 0) (hx : x < 0) :
    deriv (fun y ↦ phiInfty y a) x = -2 / (-x - a) ^ 2 :=
  (hasDerivAt_phiInfty_neg ha hx).deriv

/-- Differentiability of `phiInfty · a` everywhere away from the origin `x = 0` for `a < 0`. -/
theorem differentiableAt_phiInfty {a x : ℝ} (ha : a < 0) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ phiInfty y a) x := by
  rcases hx.lt_or_gt with hlt | hgt
  · exact (hasDerivAt_phiInfty_neg ha hlt).differentiableAt
  · exact (hasDerivAt_phiInfty_pos ha hgt).differentiableAt

/-- Right derivative of `phiInfty · a` at `0` equals `2 / a ^ 2` for `a < 0`. -/
theorem hasDerivWithinAt_phiInfty_Ici_zero {a : ℝ} (ha : a < 0) :
    HasDerivWithinAt (fun y ↦ phiInfty y a) (2 / a ^ 2) (Ici 0) 0 := by
  have hne : 0 - a ≠ 0 := by linarith
  have hden : HasDerivAt (fun y : ℝ ↦ y - a) 1 0 := (hasDerivAt_id (0 : ℝ)).sub_const a
  have hbase : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi - 2 / (y - a)) (2 / a ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (2 * Real.pi)).sub ((hden.inv hne).const_mul (2 : ℝ))
      using 1
    · ext y
      simp [div_eq_mul_inv]
    · ring
  refine hbase.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
  · rw [phiInfty_apply, abs_of_nonneg hy]
  · rw [phiInfty_apply, abs_zero]

/-- Left derivative of `phiInfty · a` at `0` equals `-2 / a ^ 2` for `a < 0`. -/
theorem hasDerivWithinAt_phiInfty_Iic_zero {a : ℝ} (ha : a < 0) :
    HasDerivWithinAt (fun y ↦ phiInfty y a) (-2 / a ^ 2) (Iic 0) 0 := by
  have hne : -0 - a ≠ 0 := by linarith
  have hden : HasDerivAt (fun y : ℝ ↦ -y - a) (-1) 0 := (hasDerivAt_neg (0 : ℝ)).sub_const a
  have hbase : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi - 2 / (-y - a)) (-2 / a ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (2 * Real.pi)).sub ((hden.inv hne).const_mul (2 : ℝ))
      using 1
    · ext y
      simp [div_eq_mul_inv]
    · ring
  refine hbase.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
  · rw [phiInfty_apply, abs_of_nonpos hy]
  · rw [phiInfty_apply, abs_zero, neg_zero]

/-- Peakon spike at the origin: `phiInfty · a` is not differentiable at `0` for `a < 0`
(contrasting with the `C^∞` smoothness of `phiAKK`). -/
theorem not_differentiableAt_phiInfty_zero {a : ℝ} (ha : a < 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ phiInfty y a) 0 := by
  intro hdiff
  have hdR := (hasDerivWithinAt_phiInfty_Ici_zero ha).derivWithin
    (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hdR' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hdL := (hasDerivWithinAt_phiInfty_Iic_zero ha).derivWithin
    (uniqueDiffWithinAt_Iic (0 : ℝ))
  have hdL' := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
  have hlt : (-2 : ℝ) / a ^ 2 < 2 / a ^ 2 :=
    div_lt_div_of_pos_right (by norm_num) ha2
  linarith

/-! ### 2. Pointwise, Uniform, and `L²` Convergence of `phiAKK` to `phiInfty` -/

private theorem log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (Real.one_le_cosh x)

private theorem log_cosh_le_abs (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  have hcosh : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  have hlog := Real.log_le_log (Real.cosh_pos x) hcosh
  rwa [Real.log_exp] at hlog

private theorem abs_sub_log_cosh_le_log_two (x : ℝ) :
    |x| - Real.log (Real.cosh x) ≤ Real.log 2 := by
  linarith [Real.abs_sub_log_two_le_log_cosh x]

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at h

private theorem sub_arctan_le_cube_div_three {t : ℝ} (ht : 0 ≤ t) :
    t - Real.arctan t ≤ t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun s ↦ s - Real.arctan s - s ^ 3 / 3
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (-s ^ 4 / (1 + s ^ 2)) s := by
    intro s
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) ((3 * s ^ 2) / 3) s := by
      simpa using (hasDerivAt_pow 3 s).div_const 3
    have h := ((hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)).sub hpow
    convert h using 1
    · ext y
      simp [g, div_eq_mul_inv]
    · have hden : 1 + s ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hg_deriv s).deriv]
    have h4 : 0 ≤ s ^ 4 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h4) (by positivity)
  have hle : g t ≤ g 0 := hg_anti ht
  dsimp [g] at hle
  simp only [Real.arctan_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private theorem mul_le_arctan_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / 3 : ℝ) * t ≤ Real.arctan t := by
  have hsub := sub_arctan_le_cube_div_three ht0
  have hpow : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
  linarith

/-- Rewriting `phiAKK x a` via `arctan (1 / (log (cosh x) - a))` for `a < 0`. -/
theorem phiAKK_eq_two_pi_sub_two_mul_arctan_inv {a : ℝ} (ha : a < 0) (x : ℝ) :
    phiAKK x a = 2 * Real.pi - 2 * Real.arctan (1 / (Real.log (Real.cosh x) - a)) := by
  have hpos : 0 < Real.log (Real.cosh x) - a := by linarith [log_cosh_nonneg x]
  have harc := Real.arctan_inv_of_pos hpos
  rw [phiAKK_apply, one_div]
  linarith

/-- Pointwise `O((|x| - a)^(-2))` approximation bound for `a ≤ -2`. -/
theorem abs_phiAKK_sub_phiInfty_le {a : ℝ} (ha : a ≤ -2) (x : ℝ) :
    |phiAKK x a - phiInfty x a| ≤ 3 / (|x| - a) ^ 2 := by
  have ha0 : a < 0 := by linarith
  set u : ℝ := Real.log (Real.cosh x)
  have hu0 : 0 ≤ u := log_cosh_nonneg x
  have hux : u ≤ |x| := log_cosh_le_abs x
  have hdiff_le : |x| - u ≤ 1 := (abs_sub_log_cosh_le_log_two x).trans log_two_lt_one.le
  have hdiff_nonneg : 0 ≤ |x| - u := sub_nonneg.mpr hux
  have hu_ge : 2 ≤ u - a := by linarith
  have hx_ge : 2 ≤ |x| - a := by linarith [abs_nonneg x]
  have hu_pos : 0 < u - a := by linarith
  have hx_pos : 0 < |x| - a := by linarith
  have hux_le : u - a ≤ |x| - a := by linarith
  have hx_le_half : |x| - a ≤ (3 / 2 : ℝ) * (u - a) := by linarith
  have hinv_u : 1 / (u - a) ≤ (3 / 2 : ℝ) / (|x| - a) := by
    rw [div_le_div_iff₀ hu_pos hx_pos]
    nlinarith
  have hrew : phiAKK x a - phiInfty x a =
      2 * (1 / (u - a) - Real.arctan (1 / (u - a))) - 2 * (1 / (u - a) - 1 / (|x| - a)) := by
    rw [phiAKK_eq_two_pi_sub_two_mul_arctan_inv ha0 x, phiInfty_apply]
    ring
  set B : ℝ := 2 * (1 / (u - a) - Real.arctan (1 / (u - a)))
  set A : ℝ := 2 * (1 / (u - a) - 1 / (|x| - a))
  have hA0 : 0 ≤ A := by
    dsimp [A]
    have : 1 / (|x| - a) ≤ 1 / (u - a) := one_div_le_one_div_of_le hu_pos hux_le
    linarith
  have hA_le : A ≤ 3 / (|x| - a) ^ 2 := by
    have hAid : A = 2 * (|x| - u) * (1 / (u - a)) * (1 / (|x| - a)) := by
      dsimp [A]
      field_simp [hu_pos.ne', hx_pos.ne']
      ring
    rw [hAid]
    calc
      2 * (|x| - u) * (1 / (u - a)) * (1 / (|x| - a))
          ≤ 2 * 1 * ((3 / 2 : ℝ) / (|x| - a)) * (1 / (|x| - a)) := by
        gcongr
      _ = 3 / (|x| - a) ^ 2 := by
        field_simp [hx_pos.ne']
  have ht0 : 0 ≤ 1 / (u - a) := by positivity
  have ht_half : 1 / (u - a) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hu_ge
  have hB0 : 0 ≤ B := by
    dsimp [B]
    linarith [Real.arctan_le_self ht0]
  have hB_le : B ≤ 3 / (|x| - a) ^ 2 := by
    have hcub := sub_arctan_le_cube_div_three ht0
    have hB_cub : B ≤ (2 / 3 : ℝ) * (1 / (u - a)) * (1 / (u - a)) ^ 2 := by
      dsimp [B]
      linarith [show (2 / 3 : ℝ) * (1 / (u - a)) ^ 3 =
        (2 / 3 : ℝ) * (1 / (u - a)) * (1 / (u - a)) ^ 2 by ring]
    have hsq : (1 / (u - a)) ^ 2 ≤ ((3 / 2 : ℝ) / (|x| - a)) ^ 2 :=
      pow_le_pow_left₀ ht0 hinv_u 2
    calc
      B ≤ (2 / 3 : ℝ) * (1 / (u - a)) * (1 / (u - a)) ^ 2 := hB_cub
      _ ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) * ((3 / 2 : ℝ) / (|x| - a)) ^ 2 := by gcongr
      _ = (3 / 4 : ℝ) / (|x| - a) ^ 2 := by
        field_simp [hx_pos.ne']
        ring
      _ ≤ 3 / (|x| - a) ^ 2 := by gcongr; norm_num
  rw [hrew, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise approximation bound in `(2 * log 2 + 2) / (|x| - a) ^ 2` form for `a ≤ -2`. -/
theorem abs_phiAKK_sub_phiInfty_le_log {a : ℝ} (ha : a ≤ -2) (x : ℝ) :
    |phiAKK x a - phiInfty x a| ≤ (2 * Real.log 2 + 2) / (|x| - a) ^ 2 := by
  have hlog4 : (1 : ℝ) < 2 * Real.log 2 := by
    have hexp : Real.exp 1 < 4 := Real.exp_one_lt_four
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlt
    simpa using hlt
  have hle : (3 : ℝ) ≤ 2 * Real.log 2 + 2 := by linarith
  exact (abs_phiAKK_sub_phiInfty_le ha x).trans (by gcongr)

/-- Uniform `O(a^(-2))` error bound between `phiAKK · a` and `phiInfty · a` for `a ≤ -2`. -/
theorem abs_phiAKK_sub_phiInfty_le_div_sq {a : ℝ} (ha : a ≤ -2) (x : ℝ) :
    |phiAKK x a - phiInfty x a| ≤ 3 / a ^ 2 := by
  have hpos : 0 < -a := by linarith
  have hsq : a ^ 2 ≤ (|x| - a) ^ 2 := by
    have h1 : -a ≤ |x| - a := by linarith [abs_nonneg x]
    have h2 : (-a) ^ 2 ≤ (|x| - a) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
    simpa [neg_sq] using h2
  exact (abs_phiAKK_sub_phiInfty_le ha x).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_ne_zero (by linarith)) hsq)

/-- Supremum `L^∞` error bound `⨆ x, |phiAKK x a - phiInfty x a| ≤ 3 / a ^ 2` for `a ≤ -2`. -/
theorem iSup_abs_phiAKK_sub_phiInfty_le {a : ℝ} (ha : a ≤ -2) :
    ⨆ x : ℝ, |phiAKK x a - phiInfty x a| ≤ 3 / a ^ 2 :=
  ciSup_le fun x ↦ abs_phiAKK_sub_phiInfty_le_div_sq ha x

/-- Uniform convergence of `phiAKK · a` to `phiInfty · a` in `L^∞(ℝ)` as `a → -∞`. -/
theorem tendsto_iSup_abs_phiAKK_sub_phiInfty_atBot :
    Tendsto (fun a : ℝ ↦ ⨆ x : ℝ, |phiAKK x a - phiInfty x a|) atBot (𝓝 0) := by
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) atBot atTop := by
    have heq : (fun a : ℝ ↦ a ^ 2) = fun a ↦ (-a) ^ 2 := by
      funext a
      ring
    rw [heq]
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
  have hlim : Tendsto (fun a : ℝ ↦ 3 / a ^ 2) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hsq
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
    have hbdd : BddAbove (range fun x : ℝ ↦ |phiAKK x a - phiInfty x a|) :=
      ⟨3 / a ^ 2, by rintro _ ⟨x, rfl⟩; exact abs_phiAKK_sub_phiInfty_le_div_sq ha x⟩
    exact (abs_nonneg _).trans (le_ciSup hbdd 0)
  · filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
    exact iSup_abs_phiAKK_sub_phiInfty_le ha

private theorem integrable_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIoi : IntegrableOn f (Ioi 0) volume) : Integrable f volume := by
  have hIio : IntegrableOn f (Iio 0) volume := by
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Ioi (0 : ℝ)) volume :=
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hfeven : f ∘ Neg.neg = f := funext heven
    rwa [hpre, hfeven] at hcomp
  have hIic : IntegrableOn f (Iic 0) volume := hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Ioi_union_Iic (a := (0 : ℝ))]
  exact hIoi.union hIic

private theorem integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hf : Integrable f volume) : ∫ x : ℝ, f x = 2 * ∫ x in Ioi 0, f x := by
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := Set.compl_Ioi
  have hIic_eq : ∫ x in Iic (0 : ℝ), f x = ∫ x in Iio (0 : ℝ), f x :=
    setIntegral_congr_set Iio_ae_eq_Iic.symm
  have hneg : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi 0)
    have hfeven : (fun x ↦ f (-x)) = f := funext heven
    rw [hpre] at hmp
    simpa [hfeven] using hmp
  rw [hcompl, hIic_eq, hneg] at hsplit
  linarith

private theorem integrableOn_Ioi_inv_sub_pow {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ 1 / (x + r) ^ n) (Ioi 0) volume := by
  let k : ℕ := n - 1
  have hk1 : 1 ≤ k := Nat.le_sub_of_add_le' hn
  have hkn : k + 1 = n := Nat.sub_add_cancel (by omega)
  let F : ℝ → ℝ := fun x ↦ -(1 / ((k : ℝ) * (x + r) ^ k))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (1 / (x + r) ^ n) x := by
    intro x hx
    have hxr : 0 < x + r := by linarith [show (0 : ℝ) ≤ x from hx]
    have hpow : HasDerivAt (fun y : ℝ ↦ (y + r) ^ k) ((k : ℝ) * (x + r) ^ (k - 1)) x := by
      have h := ((hasDerivAt_id x).add_const r).fun_pow k
      simpa using h
    have hden : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * (y + r) ^ k)
        ((k : ℝ) * ((k : ℝ) * (x + r) ^ (k - 1))) x := hpow.const_mul (k : ℝ)
    have hinv := (hden.inv (mul_ne_zero hk_pos.ne' (pow_ne_zero k hxr.ne'))).neg
    convert hinv using 1
    · funext y
      dsimp [F]
      ring
    · have hpow_eq : (x + r) ^ (k + 1) = (x + r) ^ n := by rw [hkn]
      have hpow_mul : ((x + r) ^ k) ^ 2 = (x + r) ^ (k + 1) * (x + r) ^ (k - 1) := by
        rw [sq, ← pow_add, ← pow_add, show k + k = k + 1 + (k - 1) by omega]
      rw [← hpow_eq]
      field_simp [hk_pos.ne', hxr.ne']
      rw [hpow_mul]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ (x + r) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun x : ℝ ↦ (k : ℝ) * (x + r) ^ k) atTop atTop :=
      hbase.const_mul_atTop hk_pos
    simpa [F] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx ↦ by
    have hxr : 0 < x + r := by linarith [le_of_lt hx]
    positivity) htend

private theorem integral_Ioi_inv_sub_pow {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in Ioi (0 : ℝ), 1 / (x + r) ^ n = 1 / (((n - 1 : ℕ) : ℝ) * r ^ (n - 1)) := by
  let k : ℕ := n - 1
  have hk1 : 1 ≤ k := Nat.le_sub_of_add_le' hn
  have hkn : k + 1 = n := Nat.sub_add_cancel (by omega)
  let F : ℝ → ℝ := fun x ↦ -(1 / ((k : ℝ) * (x + r) ^ k))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (1 / (x + r) ^ n) x := by
    intro x hx
    have hxr : 0 < x + r := by linarith [show (0 : ℝ) ≤ x from hx]
    have hpow : HasDerivAt (fun y : ℝ ↦ (y + r) ^ k) ((k : ℝ) * (x + r) ^ (k - 1)) x := by
      have h := ((hasDerivAt_id x).add_const r).fun_pow k
      simpa using h
    have hden := (hpow.const_mul (k : ℝ)).inv (mul_ne_zero hk_pos.ne' (pow_ne_zero k hxr.ne'))
    convert hden.neg using 1
    · funext y
      dsimp [F]
      ring
    · have hpow_eq : (x + r) ^ (k + 1) = (x + r) ^ n := by rw [hkn]
      have hpow_mul : ((x + r) ^ k) ^ 2 = (x + r) ^ (k + 1) * (x + r) ^ (k - 1) := by
        rw [sq, ← pow_add, ← pow_add, show k + k = k + 1 + (k - 1) by omega]
      rw [← hpow_eq]
      field_simp [hk_pos.ne', hxr.ne']
      rw [hpow_mul]
  have htend : Tendsto F atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ (x + r) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun x : ℝ ↦ (k : ℝ) * (x + r) ^ k) atTop atTop :=
      hbase.const_mul_atTop hk_pos
    simpa [F] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_inv_sub_pow hr hn) htend]
  simp only [F, zero_add, sub_neg_eq_add, zero_add]
  rfl

/-- Integrability of `1 / (|x| - a) ^ 2` on `ℝ` for `a < 0`. -/
theorem integrable_inv_abs_sub_sq {a : ℝ} (ha : a < 0) :
    Integrable (fun x : ℝ ↦ 1 / (|x| - a) ^ 2) := by
  refine integrable_of_even_Ioi (fun x ↦ by simp [abs_neg]) ?_
  have hcongr : EqOn (fun x : ℝ ↦ 1 / (x + (-a)) ^ 2) (fun x : ℝ ↦ 1 / (|x| - a) ^ 2)
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
    ring
  exact (integrableOn_Ioi_inv_sub_pow (neg_pos.mpr ha) (n := 2) le_rfl).congr_fun hcongr
    measurableSet_Ioi

/-- Exact integral `∫ x, 1 / (|x| - a) ^ 2 = 2 / (-a)` for `a < 0`. -/
theorem integral_inv_abs_sub_sq {a : ℝ} (ha : a < 0) :
    ∫ x : ℝ, 1 / (|x| - a) ^ 2 = 2 / (-a) := by
  rw [integral_even_eq_two_mul_Ioi (fun x ↦ by simp [abs_neg]) (integrable_inv_abs_sub_sq ha)]
  have hcongr : EqOn (fun x : ℝ ↦ 1 / (|x| - a) ^ 2) (fun x : ℝ ↦ 1 / (x + (-a)) ^ 2)
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_inv_sub_pow (neg_pos.mpr ha) (n := 2) le_rfl]
  norm_num
  ring

/-- Integrability of `1 / (|x| - a) ^ 4` on `ℝ` for `a < 0`. -/
theorem integrable_inv_abs_sub_pow_four {a : ℝ} (ha : a < 0) :
    Integrable (fun x : ℝ ↦ 1 / (|x| - a) ^ 4) := by
  refine integrable_of_even_Ioi (fun x ↦ by simp [abs_neg]) ?_
  have hcongr : EqOn (fun x : ℝ ↦ 1 / (x + (-a)) ^ 4) (fun x : ℝ ↦ 1 / (|x| - a) ^ 4)
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
    ring
  exact (integrableOn_Ioi_inv_sub_pow (neg_pos.mpr ha) (n := 4) (by norm_num)).congr_fun hcongr
    measurableSet_Ioi

/-- Exact integral `∫ x, 1 / (|x| - a) ^ 4 = 2 / (3 * (-a) ^ 3)` for `a < 0`. -/
theorem integral_inv_abs_sub_pow_four {a : ℝ} (ha : a < 0) :
    ∫ x : ℝ, 1 / (|x| - a) ^ 4 = 2 / (3 * (-a) ^ 3) := by
  rw [integral_even_eq_two_mul_Ioi (fun x ↦ by simp [abs_neg])
    (integrable_inv_abs_sub_pow_four ha)]
  have hcongr : EqOn (fun x : ℝ ↦ 1 / (|x| - a) ^ 4) (fun x : ℝ ↦ 1 / (x + (-a)) ^ 4)
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_inv_sub_pow (neg_pos.mpr ha) (n := 4) (by norm_num)]
  norm_num
  ring

private theorem continuous_phiAKK_left (a : ℝ) : Continuous (fun x ↦ phiAKK x a) :=
  (contDiff_phiAKK.continuous).comp (continuous_id.prodMk continuous_const)

private theorem abs_phiAKK_sub_phiInfty_le_any {a : ℝ} (ha : a < 0) (x : ℝ) :
    |phiAKK x a - phiInfty x a| ≤ (2 + 2 * (1 + Real.log 2 / (-a))) / (|x| - a) := by
  set u : ℝ := Real.log (Real.cosh x)
  have hu0 : 0 ≤ u := log_cosh_nonneg x
  have hux : u ≤ |x| := log_cosh_le_abs x
  have ha_pos : 0 < -a := neg_pos.mpr ha
  have hu_ge : -a ≤ u - a := by linarith
  have hu_pos : 0 < u - a := by linarith
  have hx_pos : 0 < |x| - a := by linarith [abs_nonneg x]
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hx_le : |x| - a ≤ (1 + Real.log 2 / (-a)) * (u - a) := by
    have hlog := abs_sub_log_cosh_le_log_two x
    have h1 : Real.log 2 ≤ (Real.log 2 / (-a)) * (u - a) := by
      have := mul_le_mul_of_nonneg_left hu_ge (div_nonneg hlog2_nn ha_pos.le)
      rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    linarith
  have hinv_u : 1 / (u - a) ≤ (1 + Real.log 2 / (-a)) / (|x| - a) := by
    rw [div_le_div_iff₀ hu_pos hx_pos]
    nlinarith
  have hrew : phiAKK x a - phiInfty x a =
      2 / (|x| - a) - 2 * Real.arctan (1 / (u - a)) := by
    rw [phiAKK_eq_two_pi_sub_two_mul_arctan_inv ha x, phiInfty_apply]
    ring
  have harc_nonneg : 0 ≤ Real.arctan (1 / (u - a)) :=
    Real.arctan_nonneg.mpr (by positivity)
  have harc_le : Real.arctan (1 / (u - a)) ≤ 1 / (u - a) :=
    Real.arctan_le_self (by positivity)
  rw [hrew]
  calc
    |2 / (|x| - a) - 2 * Real.arctan (1 / (u - a))|
        ≤ |2 / (|x| - a)| + |2 * Real.arctan (1 / (u - a))| := abs_sub _ _
    _ = 2 / (|x| - a) + 2 * Real.arctan (1 / (u - a)) := by
      rw [abs_of_pos (div_pos (by norm_num) hx_pos),
        abs_of_nonneg (mul_nonneg (by norm_num) harc_nonneg)]
    _ ≤ 2 / (|x| - a) + 2 * (1 / (u - a)) := by linarith
    _ ≤ 2 / (|x| - a) + 2 * ((1 + Real.log 2 / (-a)) / (|x| - a)) := by linarith
    _ = (2 + 2 * (1 + Real.log 2 / (-a))) / (|x| - a) := by ring

/-- Square-integrability (`L²(ℝ)`) of the peakon error `phiAKK · a - phiInfty · a` for
all `a < 0`. -/
theorem memLp_phiAKK_sub_phiInfty {a : ℝ} (ha : a < 0) :
    MemLp (fun x ↦ phiAKK x a - phiInfty x a) 2 volume := by
  have hcont : Continuous (fun x ↦ phiAKK x a - phiInfty x a) :=
    (continuous_phiAKK_left a).sub (continuous_phiInfty_left ha)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  let K : ℝ := 2 + 2 * (1 + Real.log 2 / (-a))
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log 2 / (-a) :=
      div_nonneg (Real.log_pos one_lt_two).le (neg_pos.mpr ha).le
    dsimp [K]
    linarith
  refine ((integrable_inv_abs_sub_sq ha).const_mul (K ^ 2)).mono'
    (hcont.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have hb := abs_phiAKK_sub_phiInfty_le_any ha x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : |phiAKK x a - phiInfty x a| ^ 2 ≤ (K / (|x| - a)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  have hx_pos : 0 < |x| - a := by linarith [abs_nonneg x]
  exact hsq.trans_eq (by field_simp [hx_pos.ne'])

/-- Integrability of `(phiAKK x a - phiInfty x a) ^ 2` for `a < 0`. -/
theorem integrable_phiAKK_sub_phiInfty_sq {a : ℝ} (ha : a < 0) :
    Integrable (fun x : ℝ ↦ (phiAKK x a - phiInfty x a) ^ 2) := by
  have hcont : Continuous (fun x ↦ phiAKK x a - phiInfty x a) :=
    (continuous_phiAKK_left a).sub (continuous_phiInfty_left ha)
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mp
    (memLp_phiAKK_sub_phiInfty ha)

/-- Quantitative `L²` error bound `∫ (phiAKK - phiInfty)^2 ≤ 6 / (-a) ^ 3` for `a ≤ -2`. -/
theorem integral_phiAKK_sub_phiInfty_sq_le {a : ℝ} (ha : a ≤ -2) :
    ∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2 ≤ 6 / (-a) ^ 3 := by
  have ha0 : a < 0 := by linarith
  have hmono : ∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2 ≤
      ∫ x : ℝ, 9 * (1 / (|x| - a) ^ 4) := by
    refine integral_mono (integrable_phiAKK_sub_phiInfty_sq ha0)
      ((integrable_inv_abs_sub_pow_four ha0).const_mul 9) (fun x ↦ ?_)
    have hx_pos : 0 < |x| - a := by linarith [abs_nonneg x]
    have hb := abs_phiAKK_sub_phiInfty_le ha x
    have hsq : |phiAKK x a - phiInfty x a| ^ 2 ≤ (3 / (|x| - a) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    calc
      (phiAKK x a - phiInfty x a) ^ 2 ≤ (3 / (|x| - a) ^ 2) ^ 2 := hsq
      _ = 9 * (1 / (|x| - a) ^ 4) := by
        field_simp [hx_pos.ne']
        ring
  rw [integral_const_mul, integral_inv_abs_sub_pow_four ha0] at hmono
  have ha_ne : -a ≠ 0 := by linarith
  have heq : (9 : ℝ) * (2 / (3 * (-a) ^ 3)) = 6 / (-a) ^ 3 := by
    field_simp [ha_ne]
    ring
  exact hmono.trans_eq heq

/-- Explicit `O((-a)^(-3/2))` `L²`-norm error bound for `a ≤ -2`. -/
theorem sqrt_integral_phiAKK_sub_phiInfty_sq_le {a : ℝ} (ha : a ≤ -2) :
    Real.sqrt (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2) ≤
      Real.sqrt 6 * (-a) ^ (-(3 / 2 : ℝ)) := by
  have ha_pos : 0 < -a := by linarith
  have hle := Real.sqrt_le_sqrt (integral_phiAKK_sub_phiInfty_sq_le ha)
  have hpow : (6 / (-a) ^ 3 : ℝ) = 6 * ((-a) ^ (-(3 / 2 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast ((-a) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul ha_pos.le,
      show (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ha_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  have hrhs : Real.sqrt (6 / (-a) ^ 3) = Real.sqrt 6 * (-a) ^ (-(3 / 2 : ℝ)) := by
    rw [hpow, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (Real.rpow_nonneg ha_pos.le _)]
  exact hle.trans_eq hrhs

/-- `eLpNorm` `O((-a)^(-3/2))` bound for `a ≤ -2`. -/
theorem eLpNorm_phiAKK_sub_phiInfty_le {a : ℝ} (ha : a ≤ -2) :
    eLpNorm (fun x ↦ phiAKK x a - phiInfty x a) 2 volume ≤
      ENNReal.ofReal (Real.sqrt 6 * (-a) ^ (-(3 / 2 : ℝ))) := by
  have ha0 : a < 0 := by linarith
  have hmem := memLp_phiAKK_sub_phiInfty ha0
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow,
    one_div]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [Real.sqrt_eq_rpow, one_div] using sqrt_integral_phiAKK_sub_phiInfty_sq_le ha)

/-- Convergence `∫ (phiAKK · a - phiInfty · a)^2 → 0` as `a → -∞`. -/
theorem tendsto_integral_phiAKK_sub_phiInfty_sq_atBot :
    Tendsto (fun a : ℝ ↦ ∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2) atBot (𝓝 0) := by
  have hpow : Tendsto (fun a : ℝ ↦ (-a) ^ 3) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
  have hlim : Tendsto (fun a : ℝ ↦ 6 / (-a) ^ 3) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (6 : ℝ))).div_atTop hpow
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun a ↦ integral_nonneg fun x ↦ sq_nonneg _
  · filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
    exact integral_phiAKK_sub_phiInfty_sq_le ha

/-- Convergence of the `L²(ℝ)` seminorm `eLpNorm (phiAKK · a - phiInfty · a) 2 volume → 0`
as `a → -∞`. -/
theorem tendsto_eLpNorm_phiAKK_sub_phiInfty_atBot :
    Tendsto (fun a : ℝ ↦ eLpNorm (fun x ↦ phiAKK x a - phiInfty x a) 2 volume) atBot (𝓝 0) := by
  have hlim_real :
      Tendsto (fun a : ℝ ↦ Real.sqrt (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2)) atBot (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp tendsto_integral_phiAKK_sub_phiInfty_sq_atBot
    rw [Real.sqrt_zero] at hc
    exact hc
  have hlim :
      Tendsto (fun a : ℝ ↦ ENNReal.ofReal (Real.sqrt (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2)))
        atBot (𝓝 0) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
    rw [ENNReal.ofReal_zero] at hc
    exact hc
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
  have hmem := memLp_phiAKK_sub_phiInfty ha
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow]

/-- Lower bound `2 / (-a) ≤ ∫ (phiAKK · a - 2π) ^ 2` for `a ≤ -2`. -/
theorem lower_bound_integral_phiAKK_sub_two_pi_sq {a : ℝ} (ha : a ≤ -2) :
    2 / (-a) ≤ ∫ x : ℝ, (phiAKK x a - 2 * Real.pi) ^ 2 := by
  have ha0 : a < 0 := by linarith
  rw [← integral_inv_abs_sub_sq ha0]
  refine integral_mono (integrable_inv_abs_sub_sq ha0) (integrable_phiAKK_sub_two_pi_sq a)
    (fun x ↦ ?_)
  set u : ℝ := Real.log (Real.cosh x)
  have hu0 : 0 ≤ u := log_cosh_nonneg x
  have hux : u ≤ |x| := log_cosh_le_abs x
  have hu_pos : 0 < u - a := by linarith
  have hx_pos : 0 < |x| - a := by linarith [abs_nonneg x]
  have hux_le : u - a ≤ |x| - a := by linarith
  have hinv_le : 1 / (|x| - a) ≤ 1 / (u - a) := one_div_le_one_div_of_le hu_pos hux_le
  have ht0 : 0 ≤ 1 / (|x| - a) := by positivity
  have ht1 : 1 / (|x| - a) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [abs_nonneg x]) hx_pos.le
  have harc_lb : 1 / (|x| - a) ≤ 2 * Real.arctan (1 / (|x| - a)) := by
    linarith [mul_le_arctan_of_mem_Icc ht0 ht1]
  have harc_mono : Real.arctan (1 / (|x| - a)) ≤ Real.arctan (1 / (u - a)) :=
    Real.arctan_mono hinv_le
  have hdiff : 1 / (|x| - a) ≤ 2 * Real.pi - phiAKK x a := by
    rw [phiAKK_eq_two_pi_sub_two_mul_arctan_inv ha0 x]
    linarith
  have hsq := pow_le_pow_left₀ ht0 hdiff 2
  calc
    1 / (|x| - a) ^ 2 = (1 / (|x| - a)) ^ 2 := by
      field_simp [hx_pos.ne']
    _ ≤ (2 * Real.pi - phiAKK x a) ^ 2 := hsq
    _ = (phiAKK x a - 2 * Real.pi) ^ 2 := by ring

/-- Relative `L²` approximation improvement:
`∫ (phiAKK - phiInfty)^2 / ∫ (phiAKK - 2π)^2 ≤ 3 / a ^ 2` for `a ≤ -2`. -/
theorem relative_l2_error_phiInfty_le {a : ℝ} (ha : a ≤ -2) :
    (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2) /
        (∫ x : ℝ, (phiAKK x a - 2 * Real.pi) ^ 2) ≤ 3 / a ^ 2 := by
  have ha_pos : 0 < -a := by linarith
  have hnum : ∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2 ≤ 6 / (-a) ^ 3 :=
    integral_phiAKK_sub_phiInfty_sq_le ha
  have hden_le : 2 / (-a) ≤ ∫ x : ℝ, (phiAKK x a - 2 * Real.pi) ^ 2 :=
    lower_bound_integral_phiAKK_sub_two_pi_sq ha
  have hden_pos : 0 < 2 / (-a) := by positivity
  calc
    (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2) /
        (∫ x : ℝ, (phiAKK x a - 2 * Real.pi) ^ 2)
        ≤ (6 / (-a) ^ 3) / (2 / (-a)) :=
      div_le_div₀ (by positivity) hnum hden_pos hden_le
    _ = 3 / a ^ 2 := by
      field_simp [ha_pos.ne', (show a ≠ 0 by linarith)]
      ring

/-- Relative `L²` error converges to `0` as `a → -∞`, proving asymptotic faithfulness of
`phiInfty` relative to the vacuum distance `2π`. -/
theorem tendsto_relative_l2_error_phiInfty_atBot :
    Tendsto (fun a : ℝ ↦ (∫ x : ℝ, (phiAKK x a - phiInfty x a) ^ 2) /
      (∫ x : ℝ, (phiAKK x a - 2 * Real.pi) ^ 2)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun a : ℝ ↦ a ^ 2) atBot atTop := by
    have heq : (fun a : ℝ ↦ a ^ 2) = fun a ↦ (-a) ^ 2 := by
      funext a
      ring
    rw [heq]
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
  have hlim : Tendsto (fun a : ℝ ↦ 3 / a ^ 2) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hsq
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun a ↦
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  · filter_upwards [eventually_le_atBot (-2 : ℝ)] with a ha
    exact relative_l2_error_phiInfty_le ha

/-! ### 3. Time-Dependent Generalized Self-Similarity (Eqs. (23)–(24)) -/

/-- Time-dependent self-similar deviation profile
`δΦ_∞(x, t) = 2 t ^ 2 / (|t ^ 2 * x| + v_b ^ (-2))` (Eq. (23)). -/
noncomputable def deltaPhiInfty (vb x t : ℝ) : ℝ :=
  2 * t ^ 2 / (|t ^ 2 * x| + vb ^ (-2 : ℤ))

/-- Definitional equality for `deltaPhiInfty`. -/
theorem deltaPhiInfty_def :
    deltaPhiInfty = fun vb x t ↦ 2 * t ^ 2 / (|t ^ 2 * x| + vb ^ (-2 : ℤ)) := by rfl

/-- Evaluation of `deltaPhiInfty`. -/
@[simp]
theorem deltaPhiInfty_apply (vb x t : ℝ) :
    deltaPhiInfty vb x t = 2 * t ^ 2 / (|t ^ 2 * x| + vb ^ (-2 : ℤ)) := by rfl

/-- Equation (23): substituting the asymptotic geodesic collapse trajectory `a(t) = -(v_b t)^(-2)`
gives `Φ_∞(x; a(t)) = 2π - δΦ_∞(x, t)` for `v_b ≠ 0` and `t ≠ 0`. -/
theorem phiInfty_moduli_trajectory_eq {vb t : ℝ} (hvb : vb ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    phiInfty x (-((vb * t) ^ (-2 : ℤ))) = 2 * Real.pi - deltaPhiInfty vb x t := by
  rw [phiInfty_apply, deltaPhiInfty_apply, sub_neg_eq_add]
  have habs : |t ^ 2 * x| = t ^ 2 * |x| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  have hpow1 : (vb * t) ^ (-2 : ℤ) = 1 / (vb ^ 2 * t ^ 2) := by
    rw [zpow_neg, zpow_ofNat, one_div, mul_pow]
  have hpow2 : vb ^ (-2 : ℤ) = 1 / vb ^ 2 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [habs, hpow1, hpow2]
  have hden1 : |x| + 1 / (vb ^ 2 * t ^ 2) ≠ 0 := by positivity
  have hden2 : t ^ 2 * |x| + 1 / vb ^ 2 ≠ 0 := by positivity
  have hfrac : 2 / (|x| + 1 / (vb ^ 2 * t ^ 2)) = 2 * t ^ 2 / (t ^ 2 * |x| + 1 / vb ^ 2) := by
    rw [div_eq_div_iff hden1 hden2]
    field_simp [hvb, ht]
  rw [hfrac]

/-- Equation (24) (generalized self-similarity): for all `v_b ≠ 0`, `λ ≠ 0`, `x`, and `t`,
`δΦ_∞(x, t) = λ^(-2) δΦ_∞(λ^(-2) x, λ t)`. -/
theorem deltaPhiInfty_scaling {vb lam : ℝ} (hvb : vb ≠ 0) (hlam : lam ≠ 0) (x t : ℝ) :
    deltaPhiInfty vb x t =
      lam ^ (-2 : ℤ) * deltaPhiInfty vb (lam ^ (-2 : ℤ) * x) (lam * t) := by
  rw [deltaPhiInfty_apply, deltaPhiInfty_apply]
  have hlam2 : lam ^ (-2 : ℤ) = (lam ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have harg : (lam * t) ^ 2 * (lam ^ (-2 : ℤ) * x) = t ^ 2 * x := by
    rw [hlam2]
    field_simp [hlam]
  rw [harg, hlam2]
  have hden : |t ^ 2 * x| + vb ^ (-2 : ℤ) ≠ 0 := by positivity
  field_simp [hlam, hden]

/-- Nonnegativity of `deltaPhiInfty`. -/
theorem deltaPhiInfty_nonneg (vb x t : ℝ) : 0 ≤ deltaPhiInfty vb x t := by
  rw [deltaPhiInfty_apply]
  positivity

/-- At the collapse/creation time `t = 0`, `deltaPhiInfty` vanishes identically. -/
theorem deltaPhiInfty_zero_time (vb x : ℝ) : deltaPhiInfty vb x 0 = 0 := by
  simp [deltaPhiInfty_apply]

/-- Uniform spatial upper bound `deltaPhiInfty vb x t ≤ 2 * (v_b * t) ^ 2` (for `v_b ≠ 0`),
showing absence of blow-up as `t → 0`. -/
theorem deltaPhiInfty_le {vb : ℝ} (hvb : vb ≠ 0) (x t : ℝ) :
    deltaPhiInfty vb x t ≤ 2 * (vb * t) ^ 2 := by
  rw [deltaPhiInfty_apply]
  have hvb2 : 0 < vb ^ (-2 : ℤ) := by positivity
  have hle : vb ^ (-2 : ℤ) ≤ |t ^ 2 * x| + vb ^ (-2 : ℤ) := le_add_of_nonneg_left (abs_nonneg _)
  calc
    2 * t ^ 2 / (|t ^ 2 * x| + vb ^ (-2 : ℤ))
        ≤ 2 * t ^ 2 / vb ^ (-2 : ℤ) :=
      div_le_div_of_nonneg_left (by positivity) hvb2 hle
    _ = 2 * (vb * t) ^ 2 := by
      rw [zpow_neg, zpow_ofNat, div_inv_eq_mul]
      ring

/-- Absence of `L^∞` singularity at `t = 0`: `⨆ x, deltaPhiInfty vb x t → 0` as `t → 0`. -/
theorem tendsto_iSup_deltaPhiInfty_zero {vb : ℝ} (hvb : vb ≠ 0) :
    Tendsto (fun t : ℝ ↦ ⨆ x : ℝ, deltaPhiInfty vb x t) (𝓝 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (vb * t) ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ 2 * (vb * t) ^ 2) := by fun_prop
    simpa using hcont.tendsto 0
  refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ciSup_le fun x ↦ deltaPhiInfty_le hvb x t) hlim
  have hbdd : BddAbove (range fun x : ℝ ↦ deltaPhiInfty vb x t) :=
    ⟨2 * (vb * t) ^ 2, by rintro _ ⟨x, rfl⟩; exact deltaPhiInfty_le hvb x t⟩
  exact (deltaPhiInfty_nonneg vb 0 t).trans (le_ciSup hbdd 0)

/-- Square-integrability (`L²(ℝ)`) of `deltaPhiInfty vb · t` for all `v_b ≠ 0` and `t : ℝ`. -/
theorem memLp_deltaPhiInfty {vb : ℝ} (hvb : vb ≠ 0) (t : ℝ) :
    MemLp (fun x ↦ deltaPhiInfty vb x t) 2 volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (fun x : ℝ ↦ deltaPhiInfty vb x 0) = 0 :=
      funext fun x ↦ deltaPhiInfty_zero_time vb x
    rw [h0]
    exact MemLp.zero
  · have heq : ∀ x : ℝ, deltaPhiInfty vb x t = 2 / (|x| - (-((vb * t) ^ (-2 : ℤ)))) := by
      intro x
      have h := phiInfty_moduli_trajectory_eq hvb ht x
      rw [phiInfty_apply] at h
      linarith
    have hcont : Continuous (fun x ↦ deltaPhiInfty vb x t) := by
      rw [deltaPhiInfty_def]
      refine continuous_const.div
        ((continuous_const.mul continuous_id).abs.add continuous_const) ?_
      intro x
      positivity
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have ha : -((vb * t) ^ (-2 : ℤ)) < 0 := by
      rw [zpow_neg, zpow_ofNat]
      exact neg_neg_iff_pos.mpr (by positivity)
    have hsq : (fun x : ℝ ↦ deltaPhiInfty vb x t ^ 2) =
        fun x ↦ 4 * (1 / (|x| - (-((vb * t) ^ (-2 : ℤ)))) ^ 2) := by
      funext x
      have hden : |x| - (-((vb * t) ^ (-2 : ℤ))) ≠ 0 := by
        rw [sub_neg_eq_add, zpow_neg, zpow_ofNat]
        positivity
      rw [heq x]
      field_simp [hden]
      ring
    rw [hsq]
    exact (integrable_inv_abs_sub_sq ha).const_mul 4

/-- Exact `L²` norm squared `∫ x, deltaPhiInfty vb x t ^ 2 = 8 * (v_b * t) ^ 2` for `v_b ≠ 0`
and all `t : ℝ`, showing finite norm and continuity at `t = 0`. -/
theorem integral_deltaPhiInfty_sq {vb : ℝ} (hvb : vb ≠ 0) (t : ℝ) :
    ∫ x : ℝ, deltaPhiInfty vb x t ^ 2 = 8 * (vb * t) ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hsq : (fun x : ℝ ↦ deltaPhiInfty vb x t ^ 2) =
        fun x ↦ 4 * (1 / (|x| - (-((vb * t) ^ (-2 : ℤ)))) ^ 2) := by
      funext x
      have h := phiInfty_moduli_trajectory_eq hvb ht x
      rw [phiInfty_apply] at h
      have hd : deltaPhiInfty vb x t = 2 / (|x| - (-((vb * t) ^ (-2 : ℤ)))) := by linarith
      have hden : |x| - (-((vb * t) ^ (-2 : ℤ))) ≠ 0 := by
        rw [sub_neg_eq_add, zpow_neg, zpow_ofNat]
        positivity
      rw [hd]
      field_simp [hden]
      ring
    have ha : -((vb * t) ^ (-2 : ℤ)) < 0 := by
      rw [zpow_neg, zpow_ofNat]
      exact neg_neg_iff_pos.mpr (by positivity)
    rw [hsq, integral_const_mul, integral_inv_abs_sub_sq ha, neg_neg, zpow_neg, zpow_ofNat,
      mul_pow]
    field_simp [hvb, ht]
    ring

/-- Absence of `L²` blow-up at `t = 0`: `∫ deltaPhiInfty vb · t ^ 2 → 0` as `t → 0`. -/
theorem tendsto_integral_deltaPhiInfty_sq_zero {vb : ℝ} (hvb : vb ≠ 0) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, deltaPhiInfty vb x t ^ 2) (𝓝 0) (𝓝 0) := by
  simp_rw [integral_deltaPhiInfty_sq hvb]
  have hcont : Continuous (fun t : ℝ ↦ 8 * (vb * t) ^ 2) := by fun_prop
  simpa using hcont.tendsto 0

/-- Uniform `O((v_b t)^4)` closeness of the exact `phiAKK` trajectory to the self-similar
profile `2π - δΦ_∞(x, t)` whenever `0 < (v_b t)^2 ≤ 1/2`. -/
theorem abs_phiAKK_trajectory_sub_le {vb t : ℝ} (hvb : vb ≠ 0) (ht0 : t ≠ 0)
    (ht : 2 * (vb * t) ^ 2 ≤ 1) (x : ℝ) :
    |phiAKK x (-((vb * t) ^ (-2 : ℤ))) - (2 * Real.pi - deltaPhiInfty vb x t)| ≤
      3 * (vb * t) ^ 4 := by
  have ha : -((vb * t) ^ (-2 : ℤ)) ≤ -2 := by
    rw [zpow_neg, zpow_ofNat]
    have hpos : 0 < (vb * t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hvb ht0)
    have hinv : 2 ≤ ((vb * t) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos]
      exact ht
    linarith
  rw [← phiInfty_moduli_trajectory_eq hvb ht0 x]
  have hb := abs_phiAKK_sub_phiInfty_le_div_sq ha x
  have heq : 3 / (-((vb * t) ^ (-2 : ℤ))) ^ 2 = 3 * (vb * t) ^ 4 := by
    rw [neg_sq, zpow_neg, zpow_ofNat, inv_pow, div_inv_eq_mul]
    ring
  exact hb.trans_eq heq

/-- `L²` `O((v_b t)^6)` closeness of the exact `phiAKK` trajectory to `2π - δΦ_∞(x, t)`
whenever `0 < (v_b t)^2 ≤ 1/2`. -/
theorem integral_phiAKK_trajectory_sub_sq_le {vb t : ℝ} (hvb : vb ≠ 0) (ht0 : t ≠ 0)
    (ht : 2 * (vb * t) ^ 2 ≤ 1) :
    ∫ x : ℝ, (phiAKK x (-((vb * t) ^ (-2 : ℤ))) - (2 * Real.pi - deltaPhiInfty vb x t)) ^ 2 ≤
      6 * (vb * t) ^ 6 := by
  have ha : -((vb * t) ^ (-2 : ℤ)) ≤ -2 := by
    rw [zpow_neg, zpow_ofNat]
    have hpos : 0 < (vb * t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hvb ht0)
    have hinv : 2 ≤ ((vb * t) ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos]
      exact ht
    linarith
  have hfun : (fun x : ℝ ↦
      (phiAKK x (-((vb * t) ^ (-2 : ℤ))) - (2 * Real.pi - deltaPhiInfty vb x t)) ^ 2) =
      fun x : ℝ ↦ (phiAKK x (-((vb * t) ^ (-2 : ℤ))) -
        phiInfty x (-((vb * t) ^ (-2 : ℤ)))) ^ 2 := by
    funext x
    rw [phiInfty_moduli_trajectory_eq hvb ht0 x]
  rw [hfun]
  have hb := integral_phiAKK_sub_phiInfty_sq_le ha
  have heq : 6 / (-(-((vb * t) ^ (-2 : ℤ)))) ^ 3 = 6 * (vb * t) ^ 6 := by
    rw [neg_neg, zpow_neg, zpow_ofNat, inv_pow, div_inv_eq_mul]
    ring
  exact hb.trans_eq heq

end Papers.arxiv_2210_09068
