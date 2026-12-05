module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Log-Convexity Chord Scaffolding and Admissible Mixing-Rate Functions

This module formalizes, under standard Lean axioms, the analytic hypotheses on mixing-rate
functions, the Section 3 log-convexity chord-approximation scaffolding, and the
stretched-exponential-logarithmic admissible rate family from Bradley (`arXiv:2210.00355`).

## Main declarations

* `Papers.arxiv_2210_00355.IsAdmissibleRateFun`: rate-function hypotheses on `[0, ∞)`
  (values in `(0, 1 / 2]`, continuity, strict decrease, limit `0`, `u ^ x = o(f x)` for
  `u ∈ (0, 1)`, and log-convexity).
* `Papers.arxiv_2210_00355.scaffG`: base-2 log-rate function `x ↦ log₂(r ^ x * f x)`.
* `Papers.arxiv_2210_00355.chordSlope`, `Papers.arxiv_2210_00355.chordLine`,
  `Papers.arxiv_2210_00355.chordGap`: secant slope, affine chord line, and maximal vertical gap
  on `[v, y]`.
* `Papers.arxiv_2210_00355.scaffY`: unbounded strictly increasing partition `0 = y₀ < y₁ < ...`
  with unit chord gaps.
* `Papers.arxiv_2210_00355.scaffS`, `Papers.arxiv_2210_00355.scaffL`,
  `Papers.arxiv_2210_00355.scaffA`, `Papers.arxiv_2210_00355.scaffW`: chord slopes, lines,
  intercepts, and peak witnesses with convergent upper series `≤ 6 * r ^ x * f x` and slope limit
  `log₂ r`.
* `Papers.arxiv_2210_00355.kestenOBrienEta`, `Papers.arxiv_2210_00355.kestenOBrienLogEta`:
  Kesten–O'Brien rate family `exp(-q * x ^ a) * x ^ b * (log x) ^ c` and shifted admissibility.

## Source correspondence

* Theorem 1.3 hypotheses on `f` (, lines 548–555): `IsAdmissibleRateFun`,
  `isAdmissibleRateFun_def`, `isAdmissibleRateFun_iff`.
* Remark 1.4 (, lines 576–634): `kestenOBrienEta`, `kestenOBrienLogEta`,
  `tendsto_kestenOBrienEta_atTop`, `tendsto_kestenOBrienEta_add_div`,
  `tendsto_deriv_kestenOBrienLogEta_atTop`, `eventually_deriv_kestenOBrienLogEta_neg_pos`,
  `exists_admissible_kestenOBrienEta`.
* Section 3 Step A (`eq3A1`), Claim B, Step C (lines 946–1010): `scaffG`, `scaffG_eq_add`,
  `scaffG_le_neg_one`, `continuousOn_scaffG`, `strictAntiOn_scaffG`, `convexOn_scaffG`,
  `tendsto_logb_mul_sub_scaffG`, `tendsto_scaffG_sub_mul`, `two_rpow_scaffG`.
* Step D (`eq3D1`–`eq3D4`) and Claim E (lines 1012–1084): `chordSlope`, `chordLine`, `chordGap`,
  `monotoneOn_chordGap`, `continuousOn_chordGap`, `tendsto_chordGap_nhdsGT`,
  `exists_two_le_chordGap`, `exists_chordGap_eq_one`.
* Recursion F (`eq3F1`), Claim G (lines 1087–1113): `scaffY`, `tendsto_scaffY_atTop`.
* Steps H–I (`eq3H1`–`eq3I7`), Remarks J–M (`eq3L1`–`eq3M1`), Claim N (`eq3N1`),
  Step O (`eq3O1`–`eq3O3`), Step P(1) (`eq3P1`) (lines 1115–1375): `scaffS`, `scaffL`,
  `scaffA`, `scaffW`, `scaffA_le_neg`, `scaffA_pred_le_neg`, `scaffL_le_scaffG_add_one_sub_abs`,
  `tsum_two_rpow_scaff_le`, `iSup_scaffS_eq_logb`, `iSup_two_rpow_scaffS_pow_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_00355

open Asymptotics Filter Set
open scoped Topology

section AdmissibleRateFun

/-- Admissibility predicate for a mixing-rate function `f : ℝ → ℝ` on `[0, ∞)`: `f` maps `[0, ∞)`
into `(0, 1 / 2]`, is continuous and strictly decreasing on `[0, ∞)`, tends to `0` at `+∞`,
dominates every exponential tail `u ^ x` for `u ∈ (0, 1)` as `x → +∞`, and has a convex
logarithm on `[0, ∞)`. -/
@[expose] def IsAdmissibleRateFun (f : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → f x ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
    ContinuousOn f (Set.Ici 0) ∧ StrictAntiOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, (fun x : ℝ ↦ u ^ x) =o[atTop] f) ∧
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.log (f x))

/-- Definitional unfolding equality for `IsAdmissibleRateFun`. -/
theorem isAdmissibleRateFun_def (f : ℝ → ℝ) :
    IsAdmissibleRateFun f =
      ((∀ x : ℝ, 0 ≤ x → f x ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
        ContinuousOn f (Set.Ici 0) ∧ StrictAntiOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, (fun x : ℝ ↦ u ^ x) =o[atTop] f) ∧
        ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.log (f x))) := rfl

/-- Characterization of `IsAdmissibleRateFun` by its six component conditions. -/
@[simp, grind =]
theorem isAdmissibleRateFun_iff (f : ℝ → ℝ) :
    IsAdmissibleRateFun f ↔
      ((∀ x : ℝ, 0 ≤ x → f x ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
        ContinuousOn f (Set.Ici 0) ∧ StrictAntiOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, (fun x : ℝ ↦ u ^ x) =o[atTop] f) ∧
        ConvexOn ℝ (Set.Ici 0) (fun x ↦ Real.log (f x))) := Iff.rfl

namespace IsAdmissibleRateFun
variable {f : ℝ → ℝ}
/-- Membership in `(0, 1 / 2]` on `[0, ∞)` for an admissible rate function. -/
theorem mem_Ioc (hf : IsAdmissibleRateFun f) {x : ℝ} (hx : 0 ≤ x) :
    f x ∈ Set.Ioc (0 : ℝ) (1 / 2) := hf.1 x hx
/-- Positivity on `[0, ∞)` for an admissible rate function. -/
theorem pos (hf : IsAdmissibleRateFun f) {x : ℝ} (hx : 0 ≤ x) : 0 < f x := (hf.1 x hx).1
/-- Upper bound `f x ≤ 1 / 2` on `[0, ∞)` for an admissible rate function. -/
theorem le_half (hf : IsAdmissibleRateFun f) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 1 / 2 := (hf.1 x hx).2
/-- Continuity on `[0, ∞)` for an admissible rate function. -/
theorem continuousOn (hf : IsAdmissibleRateFun f) : ContinuousOn f (Set.Ici 0) := hf.2.1
/-- Strict decrease on `[0, ∞)` for an admissible rate function. -/
theorem strictAntiOn (hf : IsAdmissibleRateFun f) : StrictAntiOn f (Set.Ici 0) := hf.2.2.1
/-- Convergence to `0` at `+∞` for an admissible rate function. -/
theorem tendsto_zero (hf : IsAdmissibleRateFun f) : Tendsto f atTop (𝓝 0) := hf.2.2.2.1
/-- Sub-exponential decay condition `u ^ x = o(f x)` as `x → +∞` for `u ∈ (0, 1)`. -/
theorem isLittleO_rpow (hf : IsAdmissibleRateFun f) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (fun x : ℝ ↦ u ^ x) =o[atTop] f := hf.2.2.2.2.1 u hu
/-- Convexity of `x ↦ log (f x)` on `[0, ∞)` for an admissible rate function. -/
theorem convexOn_log (hf : IsAdmissibleRateFun f) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.log (f x)) := hf.2.2.2.2.2
end IsAdmissibleRateFun

end AdmissibleRateFun

section LogRateFunction

variable {r : ℝ} {f : ℝ → ℝ}

/-- The base-2 logarithm of `r ^ x * f x`. -/
@[expose] noncomputable def scaffG (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.logb 2 (r ^ x * f x)

/-- Definitional unfolding of `scaffG`. -/
theorem scaffG_def (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : scaffG r f x = Real.logb 2 (r ^ x * f x) := rfl

/-- Additive expansion `scaffG r f x = x * log₂ r + log₂ (f x)` for `0 < r` and `0 < f x`. -/
theorem scaffG_eq_add (hr0 : 0 < r) {x : ℝ} (hfx : 0 < f x) :
    scaffG r f x = x * Real.logb 2 r + Real.logb 2 (f x) := by
  rw [scaffG, Real.logb_mul (Real.rpow_pos_of_pos hr0 x).ne' hfx.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hr0]

/-- Exponential recovery `2 ^ (scaffG r f x) = r ^ x * f x` for `x ≥ 0`. -/
theorem two_rpow_scaffG (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) ^ (scaffG r f x) = r ^ x * f x :=
  Real.rpow_logb zero_lt_two (by norm_num) (mul_pos (Real.rpow_pos_of_pos hr0 x) (hf.pos hx))

/-- Upper bound `scaffG r f x ≤ -1` for all `x ≥ 0` when `0 < r ≤ 1` and `f` is admissible. -/
theorem scaffG_le_neg_one (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {x : ℝ} (hx : 0 ≤ x) : scaffG r f x ≤ -1 := by
  have hpos : 0 < r ^ x * f x := mul_pos (Real.rpow_pos_of_pos hr0 x) (hf.pos hx)
  have hle : r ^ x * f x ≤ (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_one, ← one_div]
    linarith [mul_le_mul (Real.rpow_le_one hr0.le hr1 hx) (hf.le_half hx)
      (hf.pos hx).le zero_le_one]
  calc scaffG r f x = Real.logb 2 (r ^ x * f x) := rfl
    _ ≤ Real.logb 2 ((2 : ℝ) ^ (-1 : ℝ)) := Real.logb_le_logb_of_le one_lt_two hpos hle
    _ = -1 := Real.logb_rpow zero_lt_two (by norm_num)

/-- Strict negativity `scaffG r f x < 0` on `[0, ∞)`. -/
theorem scaffG_neg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {x : ℝ} (hx : 0 ≤ x) : scaffG r f x < 0 :=
  (scaffG_le_neg_one hr0 hr1 hf hx).trans_lt (by norm_num)

/-- Continuity of `scaffG r f` on `[0, ∞)`. -/
theorem continuousOn_scaffG (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) :
    ContinuousOn (scaffG r f) (Set.Ici 0) := by
  have hprod : ContinuousOn (fun x : ℝ ↦ r ^ x * f x) (Set.Ici 0) :=
    (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl hr0.ne').mul hf.continuousOn
  have hne : ∀ x ∈ Set.Ici (0 : ℝ), r ^ x * f x ≠ 0 := fun x hx ↦
    (mul_pos (Real.rpow_pos_of_pos hr0 x) (hf.pos hx)).ne'
  change ContinuousOn (fun x ↦ Real.log (r ^ x * f x) / Real.log 2) (Set.Ici 0)
  exact (hprod.log hne).div_const (Real.log 2)

/-- Strict decrease of `scaffG r f` on `[0, ∞)`. -/
theorem strictAntiOn_scaffG (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    StrictAntiOn (scaffG r f) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hlt : r ^ y * f y < r ^ x * f x :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (hf.strictAntiOn hx hy hxy) (Real.rpow_pos_of_pos hr0 y))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hxy.le) (hf.pos hx).le)
  exact Real.logb_lt_logb one_lt_two (mul_pos (Real.rpow_pos_of_pos hr0 y) (hf.pos hy)) hlt

/-- Convexity of `scaffG r f` on `[0, ∞)`. -/
theorem convexOn_scaffG (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) :
    ConvexOn ℝ (Set.Ici 0) (scaffG r f) := by
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x * Real.logb 2 r) :=
    ((LinearMap.mul ℝ ℝ (Real.logb 2 r)).convexOn (convex_Ici 0)).congr fun _ _ ↦ by
      simp [mul_comm]
  have hlog : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.logb 2 (f x)) := by
    refine (hf.convexOn_log.smul (inv_pos.2 (Real.log_pos one_lt_two)).le).congr fun x _ ↦ ?_
    simp only [smul_eq_mul, Real.logb, div_eq_inv_mul]
  exact (hlin.add hlog).congr fun x hx ↦ (scaffG_eq_add hr0 (hf.pos hx)).symm

/-- Asymptotic divergence `x * log₂ r - scaffG r f x → +∞` as `x → +∞`. -/
theorem tendsto_logb_mul_sub_scaffG (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) :
    Tendsto (fun x : ℝ ↦ Real.logb 2 r * x - scaffG r f x) atTop atTop := by
  have hf_gt : Tendsto f atTop (𝓝[>] 0) := tendsto_inf.2 ⟨hf.tendsto_zero, tendsto_principal.2 <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ hf.pos hx⟩
  have hlog : Tendsto (fun x : ℝ ↦ -(Real.log (f x) / Real.log 2)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp hf_gt).atBot_div_const (Real.log_pos one_lt_two))
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [scaffG_eq_add hr0 (hf.pos hx)]
  simp_rw [Real.logb, div_eq_mul_inv]; ring

/-- Asymptotic divergence `scaffG r f x - t * x → +∞` as `x → +∞` for every `t < log₂ r`. -/
theorem tendsto_scaffG_sub_mul (hr0 : 0 < r) (hf : IsAdmissibleRateFun f)
    {t : ℝ} (ht : t < Real.logb 2 r) :
    Tendsto (fun x : ℝ ↦ scaffG r f x - t * x) atTop atTop := by
  let u : ℝ := (2 : ℝ) ^ t / r
  have hu0 : 0 < u := div_pos (Real.rpow_pos_of_pos zero_lt_two t) hr0
  have hu1 : u < 1 := (div_lt_one hr0).2 ((Real.lt_logb_iff_rpow_lt one_lt_two hr0).1 ht)
  have hgt : Tendsto (fun x : ℝ ↦ u ^ x / f x) atTop (𝓝[>] 0) := by
    refine tendsto_inf.2 ⟨(hf.isLittleO_rpow ⟨hu0, hu1⟩).tendsto_div_nhds_zero,
      tendsto_principal.2 ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_pos (Real.rpow_pos_of_pos hu0 x) (hf.pos hx)
  have hinv : Tendsto (fun x : ℝ ↦ f x / u ^ x) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hgt).congr fun x ↦ inv_div _ _
  refine ((Real.tendsto_logb_atTop one_lt_two).comp hinv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hux : u ^ x = (2 : ℝ) ^ (t * x) / r ^ x := by
    dsimp [u]
    rw [Real.div_rpow (Real.rpow_pos_of_pos zero_lt_two t).le hr0.le, Real.rpow_mul zero_le_two]
  have hmul_eq : f x / u ^ x = (r ^ x * f x) / (2 : ℝ) ^ (t * x) := by
    rw [hux, div_div_eq_mul_div, mul_comm (f x)]
  rw [Function.comp_apply, hmul_eq, Real.logb_div
    (mul_pos (Real.rpow_pos_of_pos hr0 x) (hf.pos hx)).ne'
    (Real.rpow_pos_of_pos zero_lt_two (t * x)).ne', Real.logb_rpow zero_lt_two (by norm_num)]
  rfl

end LogRateFunction

section ChordsAndGap

/-- Slope of the secant chord of `scaffG r f` between `v` and `y`. -/
@[expose] noncomputable def chordSlope (r : ℝ) (f : ℝ → ℝ) (v y : ℝ) : ℝ :=
  (scaffG r f y - scaffG r f v) / (y - v)

/-- Affine chord line of `scaffG r f` through `(v, scaffG r f v)` and `(y, scaffG r f y)`. -/
@[expose] noncomputable def chordLine (r : ℝ) (f : ℝ → ℝ) (v y x : ℝ) : ℝ :=
  scaffG r f v + chordSlope r f v y * (x - v)

/-- Maximum vertical gap between the chord line `chordLine r f v y` and `scaffG r f` on `[v, y]`. -/
@[expose] noncomputable def chordGap (r : ℝ) (f : ℝ → ℝ) (v y : ℝ) : ℝ :=
  sSup ((fun x ↦ chordLine r f v y x - scaffG r f x) '' Set.Icc v y)

/-- Definitional unfolding of `chordSlope`. -/
theorem chordSlope_def (r : ℝ) (f : ℝ → ℝ) (v y : ℝ) :
    chordSlope r f v y = (scaffG r f y - scaffG r f v) / (y - v) := rfl
/-- Definitional unfolding of `chordLine`. -/
theorem chordLine_def (r : ℝ) (f : ℝ → ℝ) (v y x : ℝ) :
    chordLine r f v y x = scaffG r f v + chordSlope r f v y * (x - v) := rfl
/-- Definitional unfolding of `chordGap`. -/
theorem chordGap_def (r : ℝ) (f : ℝ → ℝ) (v y : ℝ) :
    chordGap r f v y = sSup ((fun x ↦ chordLine r f v y x - scaffG r f x) '' Set.Icc v y) := rfl

variable {r : ℝ} {f : ℝ → ℝ}

/-- Strict negativity of the chord slope `chordSlope r f v y` for `0 ≤ v < y`. -/
theorem chordSlope_neg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v y : ℝ} (hv : 0 ≤ v) (hvy : v < y) : chordSlope r f v y < 0 :=
  div_neg_of_neg_of_pos (sub_neg.2 (strictAntiOn_scaffG hr0 hr1 hf hv (hv.trans hvy.le) hvy))
    (sub_pos.2 hvy)
/-- Value of the chord line at the left endpoint `v`. -/
theorem chordLine_left (r : ℝ) (f : ℝ → ℝ) (v y : ℝ) :
    chordLine r f v y v = scaffG r f v := by simp [chordLine]
/-- Value of the chord line at the right endpoint `y` when `v ≠ y`. -/
theorem chordLine_right (r : ℝ) (f : ℝ → ℝ) {v y : ℝ} (hvy : v ≠ y) :
    chordLine r f v y y = scaffG r f y := by
  simp [chordLine, chordSlope, div_mul_cancel₀ _ (sub_ne_zero.2 hvy.symm)]
/-- Slope-intercept form of `chordLine`. -/
theorem chordLine_eq_add (r : ℝ) (f : ℝ → ℝ) (v y x : ℝ) :
    chordLine r f v y x = chordLine r f v y 0 + chordSlope r f v y * x := by
  simp only [chordLine]; ring

/-- On `[v, y]` (`0 ≤ v < y`), `scaffG r f y ≤ scaffG r f x ≤ chordLine r f v y x ≤ scaffG r f v`.
-/
theorem scaffG_le_chordLine (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v y x : ℝ} (hv : 0 ≤ v) (hvy : v < y) (hx : x ∈ Set.Icc v y) :
    scaffG r f y ≤ scaffG r f x ∧ scaffG r f x ≤ chordLine r f v y x ∧
      chordLine r f v y x ≤ scaffG r f v := by
  have hy : 0 ≤ y := hv.trans hvy.le
  refine ⟨(strictAntiOn_scaffG hr0 hr1 hf).antitoneOn (hv.trans hx.1) hy hx.2, ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hvx
    · simp [chordLine_left]
    rcases eq_or_lt_of_le hx.2 with rfl | hxy
    · simp [chordLine_right r f hvy.ne]
    have hmul := (div_le_iff₀ (sub_pos.2 hvx)).1
      ((convexOn_scaffG hr0 hf).secant_mono_aux2 hv hy hvx hxy)
    dsimp [chordLine, chordSlope]; linarith
  · have hmul := mul_nonpos_of_nonpos_of_nonneg (chordSlope_neg hr0 hr1 hf hv hvy).le
      (sub_nonneg.2 hx.1)
    dsimp [chordLine]; linarith

private lemma chordGap_image_nonempty {v y : ℝ} (hvy : v ≤ y) :
    ((fun x ↦ chordLine r f v y x - scaffG r f x) '' Set.Icc v y).Nonempty :=
  ⟨chordLine r f v y v - scaffG r f v, v, left_mem_Icc.2 hvy, rfl⟩
private lemma continuousOn_chordDiff (hr0 : 0 < r) (hf : IsAdmissibleRateFun f)
    {v y : ℝ} (hv : 0 ≤ v) :
    ContinuousOn (fun x ↦ chordLine r f v y x - scaffG r f x) (Set.Icc v y) :=
  ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    ).sub ((continuousOn_scaffG hr0 hf).mono fun _ hx ↦ hv.trans hx.1)
private lemma chordGap_image_bddAbove (hr0 : 0 < r) (hf : IsAdmissibleRateFun f)
    {v y : ℝ} (hv : 0 ≤ v) :
    BddAbove ((fun x ↦ chordLine r f v y x - scaffG r f x) '' Set.Icc v y) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_chordDiff hr0 hf hv)).bddAbove
/-- Nonnegativity of `chordGap r f v y` for `0 ≤ v ≤ y`. -/
theorem chordGap_nonneg (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {v y : ℝ}
    (hv : 0 ≤ v) (hvy : v ≤ y) : 0 ≤ chordGap r f v y := by
  have hle : chordLine r f v y v - scaffG r f v ≤ chordGap r f v y :=
    le_csSup (chordGap_image_bddAbove hr0 hf hv) ⟨v, left_mem_Icc.2 hvy, rfl⟩
  simpa [chordLine_left] using hle
/-- Pointwise domination by `chordGap` on `[v, y]`. -/
theorem sub_le_chordGap (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {v y x : ℝ}
    (hv : 0 ≤ v) (hx : x ∈ Set.Icc v y) :
    chordLine r f v y x - scaffG r f x ≤ chordGap r f v y :=
  le_csSup (chordGap_image_bddAbove hr0 hf hv) ⟨x, hx, rfl⟩
/-- Upper bound `chordGap r f v y ≤ scaffG r f v - scaffG r f y` for `0 ≤ v < y`. -/
theorem chordGap_le_sub (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v y : ℝ} (hv : 0 ≤ v) (hvy : v < y) :
    chordGap r f v y ≤ scaffG r f v - scaffG r f y :=
  csSup_le (chordGap_image_nonempty hvy.le) fun _ ⟨x, hx, hx'⟩ ↦ by
    subst hx'; linarith [scaffG_le_chordLine hr0 hr1 hf hv hvy hx]

/-- Attainment of `chordGap r f v y` at a point `w ∈ [v, y]`. -/
theorem exists_mem_Icc_chordGap_eq (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {v y : ℝ}
    (hv : 0 ≤ v) (hvy : v ≤ y) :
    ∃ w ∈ Set.Icc v y, chordLine r f v y w - scaffG r f w = chordGap r f v y := by
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨v, left_mem_Icc.2 hvy⟩
    (continuousOn_chordDiff hr0 hf hv)
  refine ⟨w, hw, le_antisymm (sub_le_chordGap hr0 hf hv hw)
    (csSup_le (chordGap_image_nonempty hvy) fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ hmax hx)⟩

/-- Monotonicity of `u ↦ chordGap r f v u` on `(v, ∞)`. -/
theorem monotoneOn_chordGap (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {v : ℝ}
    (hv : 0 ≤ v) : MonotoneOn (chordGap r f v) (Set.Ioi v) := by
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  rcases eq_or_lt_of_le hu₁₂ with rfl | hlt
  · exact le_rfl
  have hslope : chordSlope r f v u₁ ≤ chordSlope r f v u₂ :=
    (convexOn_scaffG hr0 hf).secant_mono_aux2 hv (hv.trans hu₂.le) hu₁ hlt
  refine csSup_le (chordGap_image_nonempty hu₁.le) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hline : chordLine r f v u₁ x ≤ chordLine r f v u₂ x := by
    dsimp [chordLine]; gcongr; exact sub_nonneg.2 hx.1
  exact (sub_le_sub_right hline _).trans (sub_le_chordGap hr0 hf hv ⟨hx.1, hx.2.trans hlt.le⟩)

private lemma abs_chordGap_sub_le (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v b u₁ u₂ : ℝ} (hv : 0 ≤ v) (hu₁ : u₁ ∈ Set.Ioc v b) (hu₂ : u₂ ∈ Set.Ioc v b) :
    |chordGap r f v u₂ - chordGap r f v u₁| ≤
      |chordSlope r f v u₂ - chordSlope r f v u₁| * (b - v) + |scaffG r f u₁ - scaffG r f u₂| := by
  have helper {p q : ℝ} (hp : p ∈ Set.Ioc v b) (hq : q ∈ Set.Ioc v b) (hpq : p ≤ q) :
      chordGap r f v q - chordGap r f v p ≤
        |chordSlope r f v q - chordSlope r f v p| * (b - v) + |scaffG r f p - scaffG r f q| := by
    let d := chordSlope r f v q - chordSlope r f v p
    suffices hbd : chordGap r f v q ≤
        chordGap r f v p + |d| * (b - v) + |scaffG r f p - scaffG r f q| by linarith
    refine csSup_le (chordGap_image_nonempty hq.1.le) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x p with hxp | hpx
    · have hx_gap := sub_le_chordGap hr0 hf hv ⟨hx.1, hxp⟩
      have hdiff : chordLine r f v q x - chordLine r f v p x = d * (x - v) := by
        simp only [d, chordLine]; ring
      have hmul : d * (x - v) ≤ |d| * (b - v) :=
        (mul_le_mul_of_nonneg_right (le_abs_self d) (sub_nonneg.2 hx.1)).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.2.trans hq.2) v) (abs_nonneg d))
      linarith [abs_nonneg (scaffG r f p - scaffG r f q)]
    · have hline_dec : chordLine r f v q x ≤ chordLine r f v q p := by
        dsimp [chordLine]; nlinarith [chordSlope_neg hr0 hr1 hf hv hq.1, hpx]
      have hg_dec := (strictAntiOn_scaffG hr0 hr1 hf).antitoneOn
        (hv.trans hx.1) (hv.trans hq.1.le) hx.2
      have hdiff_p : chordLine r f v q p - scaffG r f p = d * (p - v) := by
        rw [← chordLine_right r f hp.1.ne]; simp only [d, chordLine]; ring
      have hmul : d * (p - v) ≤ |d| * (b - v) :=
        (mul_le_mul_of_nonneg_right (le_abs_self d) (sub_nonneg.2 hp.1.le)).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2 v) (abs_nonneg d))
      linarith [chordGap_nonneg hr0 hf hv hp.1.le, le_abs_self (scaffG r f p - scaffG r f q)]
  rcases le_total u₁ u₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.2 (monotoneOn_chordGap hr0 hf hv hu₁.1 hu₂.1 h12))]
    exact helper hu₁ hu₂ h12
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (monotoneOn_chordGap hr0 hf hv hu₂.1 hu₁.1 h21))]
    simpa only [abs_sub_comm] using helper hu₂ hu₁ h21

/-- Continuity of `u ↦ chordGap r f v u` on `(v, ∞)`. -/
theorem continuousOn_chordGap (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v : ℝ} (hv : 0 ≤ v) : ContinuousOn (chordGap r f v) (Set.Ioi v) := by
  intro u₀ hu₀
  have hu₀_pos : 0 < u₀ := hv.trans_lt hu₀
  have hg_contAt : ContinuousAt (scaffG r f) u₀ :=
    (continuousOn_scaffG hr0 hf u₀ hu₀_pos.le).continuousAt (Ici_mem_nhds hu₀_pos)
  have hslope_contAt : ContinuousAt (chordSlope r f v) u₀ :=
    (hg_contAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 hu₀.ne')
  have hbound : Tendsto (fun u ↦ |chordSlope r f v u - chordSlope r f v u₀| * (u₀ + 1 - v) +
      |scaffG r f u₀ - scaffG r f u|) (𝓝 u₀) (𝓝 0) := by
    have h1 := (hslope_contAt.sub (continuousAt_const (y := chordSlope r f v u₀))).abs.tendsto
    have h2 := ((continuousAt_const (y := scaffG r f u₀)).sub hg_contAt).abs.tendsto
    simpa using (h1.mul_const (u₀ + 1 - v)).add h2
  have hle : ∀ᶠ u in 𝓝 u₀, |chordGap r f v u - chordGap r f v u₀| ≤
      |chordSlope r f v u - chordSlope r f v u₀| * (u₀ + 1 - v) +
        |scaffG r f u₀ - scaffG r f u| :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu₀ (lt_add_one u₀)) fun _ hu ↦
      abs_chordGap_sub_le hr0 hr1 hf hv ⟨hu₀, (lt_add_one u₀).le⟩ ⟨hu.1, hu.2.le⟩
  exact ContinuousAt.continuousWithinAt (tendsto_iff_norm_sub_tendsto_zero.2 (by
    simpa only [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hbound (Eventually.of_forall fun _ ↦ abs_nonneg _) hle))

/-- Right-endpoint limit `chordGap r f v u → 0` as `u → v⁺`. -/
theorem tendsto_chordGap_nhdsGT (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v : ℝ} (hv : 0 ≤ v) : Tendsto (chordGap r f v) (𝓝[>] v) (𝓝 0) := by
  have hg_right : Tendsto (fun u ↦ scaffG r f v - scaffG r f u) (𝓝[>] v) (𝓝 0) := by
    have hsub := (continuousOn_scaffG hr0 hf).continuousWithinAt hv
    simpa using (tendsto_const_nhds (x := scaffG r f v)).sub
      (hsub.mono_left (nhdsWithin_mono v (Ioi_subset_Ici hv)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_right
    (eventually_nhdsWithin_of_forall fun _ hu ↦ chordGap_nonneg hr0 hf hv hu.le)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ chordGap_le_sub hr0 hr1 hf hv hu)

/-- For every `v ≥ 0`, there exists `y > v` with `2 ≤ chordGap r f v y`. -/
theorem exists_two_le_chordGap (hr0 : 0 < r) (hf : IsAdmissibleRateFun f) {v : ℝ}
    (hv : 0 ≤ v) : ∃ y > v, 2 ≤ chordGap r f v y := by
  have h1 : Tendsto (fun x : ℝ ↦ scaffG r f v + Real.logb 2 r * (x - v) - scaffG r f x)
      atTop atTop := (tendsto_atTop_add_const_right _ (scaffG r f v - Real.logb 2 r * v)
    (tendsto_logb_mul_sub_scaffG hr0 hf)).congr fun _ ↦ by ring
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (tendsto_atTop.1 h1 3)
  let z : ℝ := max (v + 1) M₁
  have hzv : v < z := lt_of_lt_of_le (lt_add_one v) (le_max_left _ _)
  have hz3 : 3 ≤ scaffG r f v + Real.logb 2 r * (z - v) - scaffG r f z := hM₁ z (le_max_right _ _)
  let t : ℝ := Real.logb 2 r - (z - v)⁻¹
  have htz2 : 2 ≤ scaffG r f v + t * (z - v) - scaffG r f z := by
    have hmul : t * (z - v) = Real.logb 2 r * (z - v) - 1 := by
      dsimp [t]; rw [sub_mul, inv_mul_cancel₀ (sub_pos.2 hzv).ne']
    linarith
  let φ : ℝ → ℝ := fun x ↦ scaffG r f v + t * (x - v) - scaffG r f x
  have hφ_bot : Tendsto φ atTop atBot :=
    (tendsto_atBot_add_const_left _ (scaffG r f v - t * v) (tendsto_neg_atTop_atBot.comp
      (tendsto_scaffG_sub_mul hr0 hf (sub_lt_self _ (inv_pos.2 (sub_pos.2 hzv)))))).congr
      fun _ ↦ by dsimp [φ]; ring
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (tendsto_atBot.1 hφ_bot 0)
  let y₀ : ℝ := max (z + 1) M₂
  have hy₀_gt : z < y₀ := lt_of_lt_of_le (lt_add_one z) (le_max_left _ _)
  have hφ_cont : ContinuousOn φ (Set.Icc z y₀) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      ((continuousOn_scaffG hr0 hf).mono fun _ hx ↦ (hv.trans hzv.le).trans hx.1)
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hy₀_gt.le hφ_cont
    ⟨hM₂ y₀ (le_max_right _ _), by linarith⟩
  have hvy : v < y := hzv.trans_le hy_mem.1
  have hslope : chordSlope r f v y = t := by
    have hsub : scaffG r f y - scaffG r f v = t * (y - v) := by dsimp [φ] at hy_eq; linarith
    rw [chordSlope, hsub, mul_div_cancel_right₀ _ (sub_pos.2 hvy).ne']
  have hgap_z : 2 ≤ chordLine r f v y z - scaffG r f z := by
    dsimp [chordLine]; rw [hslope]; exact htz2
  exact ⟨y, hvy, hgap_z.trans (sub_le_chordGap hr0 hf hv ⟨hzv.le, hy_mem.1⟩)⟩

/-- For every `v ≥ 0`, there exists `w > v` such that `chordGap r f v w = 1`. -/
theorem exists_chordGap_eq_one (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {v : ℝ} (hv : 0 ≤ v) : ∃ w > v, chordGap r f v w = 1 := by
  obtain ⟨y, hvy, hy2⟩ := exists_two_le_chordGap hr0 hf hv
  have hev : ∀ᶠ u in 𝓝[>] v, chordGap r f v u < 1 ∧ u < y :=
    ((tendsto_chordGap_nhdsGT hr0 hr1 hf hv).eventually (gt_mem_nhds one_pos)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hvy))
  obtain ⟨u, ⟨hu1, huy⟩, hvu⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc huy.le
    ((continuousOn_chordGap hr0 hr1 hf hv).mono fun _ hx ↦ hvu.trans_le hx.1)
    ⟨hu1.le, by linarith⟩
  exact ⟨w, hvu.trans_le hw_mem.1, hw_eq⟩

end ChordsAndGap

section PartitionAndLines

variable {r : ℝ} {f : ℝ → ℝ}

/-- Recursively constructed sequence `0 = y₀ < y₁ < y₂ < ...` on `[0, ∞)` such that the chord
gap of `scaffG r f` on `[y_k, y_{k+1}]` equals `1` for every `k : ℕ`. -/
noncomputable def scaffY (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if hy : 0 ≤ scaffY hr0 hr1 hf n then (exists_chordGap_eq_one hr0 hr1 hf hy).choose else 0

/-- Initial point `scaffY hr0 hr1 hf 0 = 0`. -/
@[simp] theorem scaffY_zero (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    scaffY hr0 hr1 hf 0 = 0 := by rw [scaffY]

/-- Nonnegativity of `scaffY` at every index `n : ℕ`. -/
theorem scaffY_nonneg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (n : ℕ) :
    0 ≤ scaffY hr0 hr1 hf n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaffY, dite_eq_left_of_eq_true (eq_true ih)]
    exact ih.trans (exists_chordGap_eq_one hr0 hr1 hf ih).choose_spec.1.le

/-- Strict step growth `scaffY ... n < scaffY ... (n + 1)`. -/
theorem scaffY_lt_succ (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (n : ℕ) :
    scaffY hr0 hr1 hf n < scaffY hr0 hr1 hf (n + 1) := by
  have hn := scaffY_nonneg hr0 hr1 hf n; rw [scaffY, dite_eq_left_of_eq_true (eq_true hn)]
  exact (exists_chordGap_eq_one hr0 hr1 hf hn).choose_spec.1

/-- Strict monotonicity of the partition sequence `scaffY`. -/
theorem scaffY_strictMono (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    StrictMono (scaffY hr0 hr1 hf) := strictMono_nat_of_lt_succ (scaffY_lt_succ hr0 hr1 hf)

/-- Unit chord gap `chordGap r f (scaffY ... n) (scaffY ... (n + 1)) = 1`. -/
theorem chordGap_scaffY_eq_one (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (n : ℕ) : chordGap r f (scaffY hr0 hr1 hf n) (scaffY hr0 hr1 hf (n + 1)) = 1 := by
  have hn := scaffY_nonneg hr0 hr1 hf n
  conv_lhs => rhs; rw [scaffY, dite_eq_left_of_eq_true (eq_true hn)]
  exact (exists_chordGap_eq_one hr0 hr1 hf hn).choose_spec.2

/-- Unbounded divergence `scaffY ... n → +∞` as `n → ∞`. -/
theorem tendsto_scaffY_atTop (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    Tendsto (scaffY hr0 hr1 hf) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (scaffY_strictMono hr0 hr1 hf).monotone ?_
  by_contra hnot; push Not at hnot; obtain ⟨B, hB⟩ := hnot
  have hbdd : BddAbove (Set.range (scaffY hr0 hr1 hf)) := ⟨B, fun _ ⟨n, hn⟩ ↦ hn ▸ (hB n).le⟩
  have hz0 : 0 ≤ ⨆ n : ℕ, scaffY hr0 hr1 hf n :=
    (scaffY_nonneg hr0 hr1 hf 0).trans (le_ciSup hbdd 0)
  have hg_lim : Tendsto (fun n : ℕ ↦ scaffG r f (scaffY hr0 hr1 hf n)) atTop
      (𝓝 (scaffG r f (⨆ n : ℕ, scaffY hr0 hr1 hf n))) :=
    ((continuousOn_scaffG hr0 hf).continuousWithinAt hz0).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_atTop_ciSup (scaffY_strictMono hr0 hr1 hf).monotone hbdd,
        Eventually.of_forall fun n ↦ scaffY_nonneg hr0 hr1 hf n⟩)
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      scaffG r f (scaffY hr0 hr1 hf n) - scaffG r f (scaffY hr0 hr1 hf (n + 1))) atTop (𝓝 0) := by
    simpa using hg_lim.sub ((tendsto_add_atTop_iff_nat 1).2 hg_lim)
  have hge1 : ∀ n : ℕ,
      1 ≤ scaffG r f (scaffY hr0 hr1 hf n) - scaffG r f (scaffY hr0 hr1 hf (n + 1)) := fun n ↦ by
    rw [← chordGap_scaffY_eq_one hr0 hr1 hf n]
    exact chordGap_le_sub hr0 hr1 hf (scaffY_nonneg hr0 hr1 hf n) (scaffY_lt_succ hr0 hr1 hf n)
  linarith [ge_of_tendsto hdiff_lim (Eventually.of_forall hge1)]

/-- Every `x ≥ 0` lies in `[scaffY ... k, scaffY ... (k + 1)]` for some `k : ℕ`. -/
theorem exists_mem_Icc_scaffY (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, x ∈ Set.Icc (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1)) := by
  classical
  have hex : ∃ n : ℕ, x < scaffY hr0 hr1 hf n := (tendsto_atTop.1
    (tendsto_scaffY_atTop hr0 hr1 hf) (x + 1)).exists.imp fun _ h ↦ lt_of_lt_of_le (lt_add_one x) h
  set n₀ := Nat.find hex
  have hn₀_pos : 0 < n₀ := by
    by_contra hn₀; have hlt : x < scaffY hr0 hr1 hf n₀ := Nat.find_spec hex
    rw [Nat.eq_zero_of_not_pos hn₀, scaffY_zero] at hlt; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
  refine ⟨k, by by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt, ?_⟩
  have hlt : x < scaffY hr0 hr1 hf n₀ := Nat.find_spec hex; rw [hk] at hlt; exact hlt.le

/-- Slope `s_{k+1}` of the `k`-th chord `[y_k, y_{k+1}]`. -/
@[expose] noncomputable def scaffS (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) : ℝ :=
  chordSlope r f (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))

/-- Extended affine line `L_{k+1}` through `(y_k, g(y_k))` and `(y_{k+1}, g(y_{k+1}))`. -/
@[expose] noncomputable def scaffL (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) (x : ℝ) : ℝ :=
  chordLine r f (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1)) x

/-- Vertical intercept `a_{k+1} = L_{k+1}(0)` of the `k`-th chord line. -/
@[expose] noncomputable def scaffA (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) : ℝ := scaffL hr0 hr1 hf k 0

/-- Strict negativity `scaffS hr0 hr1 hf k < 0` for every `k : ℕ`. -/
theorem scaffS_neg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffS hr0 hr1 hf k < 0 :=
  chordSlope_neg hr0 hr1 hf (scaffY_nonneg hr0 hr1 hf k) (scaffY_lt_succ hr0 hr1 hf k)

/-- Affine representation `scaffL ... k x = scaffA ... k + scaffS ... k * x`. -/
theorem scaffL_eq_add (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) (x : ℝ) : scaffL hr0 hr1 hf k x = scaffA hr0 hr1 hf k + scaffS hr0 hr1 hf k * x :=
  chordLine_eq_add r f (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1)) x

/-- Left endpoint identity `scaffL ... k (scaffY ... k) = scaffG r f (scaffY ... k)`. -/
theorem scaffL_left (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffL hr0 hr1 hf k (scaffY hr0 hr1 hf k) = scaffG r f (scaffY hr0 hr1 hf k) :=
  chordLine_left r f (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))

/-- Right endpoint identity `scaffL ... k (scaffY ... (k + 1)) = scaffG r f (scaffY ... (k + 1))`.
-/
theorem scaffL_right (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffL hr0 hr1 hf k (scaffY hr0 hr1 hf (k + 1)) = scaffG r f (scaffY hr0 hr1 hf (k + 1)) :=
  chordLine_right r f (scaffY_lt_succ hr0 hr1 hf k).ne

/-- Existence of an interior maximizer `w ∈ (y_k, y_{k+1})` where `L_{k+1}(w) - g(w) = 1`. -/
theorem exists_scaffW (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    ∃ w ∈ Set.Ioo (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1)),
      scaffL hr0 hr1 hf k w - scaffG r f w = 1 := by
  obtain ⟨w, hw_mem, hw_eq⟩ := exists_mem_Icc_chordGap_eq hr0 hf
    (scaffY_nonneg hr0 hr1 hf k) (scaffY_lt_succ hr0 hr1 hf k).le
  rw [chordGap_scaffY_eq_one] at hw_eq
  refine ⟨w, ⟨lt_of_le_of_ne hw_mem.1 ?_, lt_of_le_of_ne hw_mem.2 ?_⟩, hw_eq⟩
  · rintro rfl; rw [chordLine_left] at hw_eq; linarith
  · rintro rfl; rw [chordLine_right r f (scaffY_lt_succ hr0 hr1 hf k).ne] at hw_eq; linarith

/-- Chosen interior witness `w_{k+1} ∈ (y_k, y_{k+1})` attaining unit chord gap. -/
noncomputable def scaffW (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) : ℝ :=
  (exists_scaffW hr0 hr1 hf k).choose
/-- Lower bound `scaffY ... k < scaffW ... k`. -/
theorem scaffY_lt_scaffW (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffY hr0 hr1 hf k < scaffW hr0 hr1 hf k := (exists_scaffW hr0 hr1 hf k).choose_spec.1.1
/-- Upper bound `scaffW ... k < scaffY ... (k + 1)`. -/
theorem scaffW_lt_scaffY_succ (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) : scaffW hr0 hr1 hf k < scaffY hr0 hr1 hf (k + 1) :=
  (exists_scaffW hr0 hr1 hf k).choose_spec.1.2
/-- Nonnegativity `0 ≤ scaffW ... k`. -/
theorem scaffW_nonneg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    0 ≤ scaffW hr0 hr1 hf k := (scaffY_nonneg hr0 hr1 hf k).trans (scaffY_lt_scaffW hr0 hr1 hf k).le
/-- Unit-gap identity `scaffL ... k (scaffW ... k) = scaffG r f (scaffW ... k) + 1`. -/
theorem scaffL_scaffW (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf k) = scaffG r f (scaffW hr0 hr1 hf k) + 1 := by
  have h : scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf k) - scaffG r f (scaffW hr0 hr1 hf k) = 1 :=
    (exists_scaffW hr0 hr1 hf k).choose_spec.2
  linarith

/-- Envelope bounds `scaffG r f x ≤ scaffL ... k x ≤ scaffG r f x + 1` on `[y_k, y_{k+1}]`. -/
theorem scaffG_le_scaffL_on_Icc (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))) :
    scaffG r f x ≤ scaffL hr0 hr1 hf k x ∧ scaffL hr0 hr1 hf k x ≤ scaffG r f x + 1 := by
  refine ⟨(scaffG_le_chordLine hr0 hr1 hf (scaffY_nonneg hr0 hr1 hf k)
    (scaffY_lt_succ hr0 hr1 hf k) hx).2.1, ?_⟩
  have hgap := sub_le_chordGap hr0 hf (scaffY_nonneg hr0 hr1 hf k) hx
  rw [chordGap_scaffY_eq_one hr0 hr1 hf k] at hgap
  linarith [show scaffL hr0 hr1 hf k x - scaffG r f x ≤ 1 from hgap]

private lemma scaffL_sub_eq_slope_mul (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) (x y : ℝ) :
    scaffL hr0 hr1 hf k y - scaffL hr0 hr1 hf k x = scaffS hr0 hr1 hf k * (y - x) := by
  rw [scaffL_eq_add hr0 hr1 hf k y, scaffL_eq_add hr0 hr1 hf k x]; ring

/-- Strict chord bound `scaffG r f x < scaffL ... k x` on the open interval `(y_k, y_{k+1})`. -/
theorem scaffG_lt_scaffL_on_Ioo (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))) :
    scaffG r f x < scaffL hr0 hr1 hf k x := by
  set yk := scaffY hr0 hr1 hf k; set yk1 := scaffY hr0 hr1 hf (k + 1)
  set wk := scaffW hr0 hr1 hf k; have hconv := convexOn_scaffG hr0 hf
  have hyk0 : 0 ≤ yk := scaffY_nonneg hr0 hr1 hf k; have hwk0 : 0 ≤ wk := scaffW_nonneg hr0 hr1 hf k
  rcases lt_trichotomy x wk with hxw | rfl | hwx
  · by_contra hle; push Not at hle
    have h1 := hconv.slope_mono_adjacent hyk0 hwk0 hx.1 hxw
    have hs_le : scaffS hr0 hr1 hf k ≤ (scaffG r f x - scaffG r f yk) / (x - yk) :=
      (le_div_iff₀ (sub_pos.2 hx.1)).2
        (by linarith [scaffL_left hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k yk x])
    have hs_gt : (scaffG r f wk - scaffG r f x) / (wk - x) < scaffS hr0 hr1 hf k :=
      (div_lt_iff₀ (sub_pos.2 hxw)).2
        (by linarith [scaffL_scaffW hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k x wk])
    linarith
  · rw [scaffL_scaffW hr0 hr1 hf k]; linarith
  · by_contra hle; push Not at hle
    have h1 := hconv.slope_mono_adjacent hwk0 (hyk0.trans (scaffY_lt_succ hr0 hr1 hf k).le) hwx hx.2
    have hs_lt : scaffS hr0 hr1 hf k < (scaffG r f x - scaffG r f wk) / (x - wk) :=
      (lt_div_iff₀ (sub_pos.2 hwx)).2
        (by linarith [scaffL_scaffW hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k wk x])
    have hs_ge : (scaffG r f yk1 - scaffG r f x) / (yk1 - x) ≤ scaffS hr0 hr1 hf k :=
      (div_le_iff₀ (sub_pos.2 hx.2)).2
        (by linarith [scaffL_right hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k x yk1])
    linarith

/-- Strict exterior bound `scaffL ... k x < scaffG r f x` for all `x ∈ [0, ∞) \ [y_k, y_{k+1}]`.
-/
theorem scaffL_lt_scaffG_of_notMem_Icc (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx_not : x ∉ Set.Icc (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))) :
    scaffL hr0 hr1 hf k x < scaffG r f x := by
  set yk := scaffY hr0 hr1 hf k; set yk1 := scaffY hr0 hr1 hf (k + 1)
  set wk := scaffW hr0 hr1 hf k; have hconv := convexOn_scaffG hr0 hf
  have hwk0 : 0 ≤ wk := scaffW_nonneg hr0 hr1 hf k
  have hwk_gt : yk < wk := scaffY_lt_scaffW hr0 hr1 hf k
  have hwk_lt : wk < yk1 := scaffW_lt_scaffY_succ hr0 hr1 hf k
  simp only [Set.mem_Icc, not_and_or, not_le] at hx_not
  rcases hx_not with hxyk | hyk1x
  · have hright : (scaffG r f wk - scaffG r f yk) / (wk - yk) < scaffS hr0 hr1 hf k := by
      rw [div_lt_iff₀ (sub_pos.2 hwk_gt)]
      linarith [scaffL_scaffW hr0 hr1 hf k, scaffL_left hr0 hr1 hf k,
        scaffL_sub_eq_slope_mul hr0 hr1 hf k yk wk]
    have hleft := (div_lt_iff₀ (sub_pos.2 hxyk)).1
      ((hconv.slope_mono_adjacent hx0 hwk0 hxyk hwk_gt).trans_lt hright)
    linarith [scaffL_left hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k x yk]
  · have hleft : scaffS hr0 hr1 hf k < (scaffG r f yk1 - scaffG r f wk) / (yk1 - wk) := by
      rw [lt_div_iff₀ (sub_pos.2 hwk_lt)]
      linarith [scaffL_scaffW hr0 hr1 hf k, scaffL_right hr0 hr1 hf k,
        scaffL_sub_eq_slope_mul hr0 hr1 hf k wk yk1]
    have hright := (lt_div_iff₀ (sub_pos.2 hyk1x)).1
      (hleft.trans_le (hconv.slope_mono_adjacent hwk0 hx0 hwk_lt hyk1x))
    linarith [scaffL_right hr0 hr1 hf k, scaffL_sub_eq_slope_mul hr0 hr1 hf k yk1 x]

end PartitionAndLines

section RemarksAndClaimN

variable {r : ℝ} {f : ℝ → ℝ}

/-- Adjacent chord lines intersect at the shared knot `scaffY hr0 hr1 hf (k + 1)`. -/
theorem scaffL_succ_sub_scaffL_scaffY_succ (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffL hr0 hr1 hf (k + 1) (scaffY hr0 hr1 hf (k + 1)) -
      scaffL hr0 hr1 hf k (scaffY hr0 hr1 hf (k + 1)) = 0 := by
  rw [scaffL_left, scaffL_right, sub_self]

/-- Difference identity between consecutive chord lines `L_{k+2}(x) - L_{k+1}(x)`. -/
theorem scaffL_succ_sub_scaffL_eq (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) (x : ℝ) :
    scaffL hr0 hr1 hf (k + 1) x - scaffL hr0 hr1 hf k x =
      (scaffS hr0 hr1 hf (k + 1) - scaffS hr0 hr1 hf k) * (x - scaffY hr0 hr1 hf (k + 1)) := by
  have h0 := scaffL_succ_sub_scaffL_scaffY_succ hr0 hr1 hf k
  have h1 := scaffL_sub_eq_slope_mul hr0 hr1 hf (k + 1) (scaffY hr0 hr1 hf (k + 1)) x
  have h2 := scaffL_sub_eq_slope_mul hr0 hr1 hf k (scaffY hr0 hr1 hf (k + 1)) x; linarith

/-- At the peak `scaffW ... k`, `L_{k+2}(w_{k+1}) - L_{k+1}(w_{k+1}) < -1`. -/
theorem scaffL_succ_sub_scaffL_scaffW_lt (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffL hr0 hr1 hf (k + 1) (scaffW hr0 hr1 hf k) -
      scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf k) < -1 := by
  have hlt := scaffL_lt_scaffG_of_notMem_Icc hr0 hr1 hf (k + 1) (scaffW_nonneg hr0 hr1 hf k) (by
    simp only [Set.mem_Icc, not_and_or, not_le]; exact Or.inl (scaffW_lt_scaffY_succ hr0 hr1 hf k))
  rw [scaffL_scaffW hr0 hr1 hf k]; linarith

/-- Strict slope growth `scaffS hr0 hr1 hf k < scaffS hr0 hr1 hf (k + 1)`. -/
theorem scaffS_lt_succ (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffS hr0 hr1 hf k < scaffS hr0 hr1 hf (k + 1) := by
  have hlt := scaffL_succ_sub_scaffL_scaffW_lt hr0 hr1 hf k; rw [scaffL_succ_sub_scaffL_eq] at hlt
  have hneg : scaffW hr0 hr1 hf k - scaffY hr0 hr1 hf (k + 1) < 0 :=
    sub_neg.2 (scaffW_lt_scaffY_succ hr0 hr1 hf k)
  rcases mul_neg_iff.1 (lt_trans hlt (by norm_num)) with ⟨hpos, _⟩ | ⟨_, hpos⟩ <;> linarith

/-- Strict monotonicity of the chord slopes `scaffS hr0 hr1 hf`. -/
theorem scaffS_strictMono (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    StrictMono (scaffS hr0 hr1 hf) := strictMono_nat_of_lt_succ (scaffS_lt_succ hr0 hr1 hf)

/-- Left-tail separation `L_{k+2}(x) - L_{k+1}(x) < -1` for all `x ≤ scaffW ... k`. -/
theorem scaffL_succ_sub_scaffL_lt_neg_one (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) {x : ℝ} (hx : x ≤ scaffW hr0 hr1 hf k) :
    scaffL hr0 hr1 hf (k + 1) x - scaffL hr0 hr1 hf k x < -1 := by
  have hs : 0 < scaffS hr0 hr1 hf (k + 1) - scaffS hr0 hr1 hf k :=
    sub_pos.2 (scaffS_lt_succ hr0 hr1 hf k)
  have hle : scaffL hr0 hr1 hf (k + 1) x - scaffL hr0 hr1 hf k x ≤
      scaffL hr0 hr1 hf (k + 1) (scaffW hr0 hr1 hf k) -
        scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf k) := by
    rw [scaffL_succ_sub_scaffL_eq, scaffL_succ_sub_scaffL_eq]; gcongr
  exact hle.trans_lt (scaffL_succ_sub_scaffL_scaffW_lt hr0 hr1 hf k)

/-- At the next peak `scaffW ... (k + 1)`, `1 < L_{k+2}(w_{k+2}) - L_{k+1}(w_{k+2})`. -/
theorem one_lt_scaffL_succ_sub_scaffL_scaffW (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (k : ℕ) :
    1 < scaffL hr0 hr1 hf (k + 1) (scaffW hr0 hr1 hf (k + 1)) -
      scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf (k + 1)) := by
  have hlt := scaffL_lt_scaffG_of_notMem_Icc hr0 hr1 hf k (scaffW_nonneg hr0 hr1 hf (k + 1)) (by
    simp only [Set.mem_Icc, not_and_or, not_le]
    exact Or.inr (scaffY_lt_scaffW hr0 hr1 hf (k + 1)))
  rw [scaffL_scaffW hr0 hr1 hf (k + 1)]; linarith

/-- Right-tail separation `1 < L_{k+2}(x) - L_{k+1}(x)` for all `scaffW ... (k + 1) ≤ x`. -/
theorem one_lt_scaffL_succ_sub_scaffL (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) {x : ℝ} (hx : scaffW hr0 hr1 hf (k + 1) ≤ x) :
    1 < scaffL hr0 hr1 hf (k + 1) x - scaffL hr0 hr1 hf k x := by
  have hs : 0 < scaffS hr0 hr1 hf (k + 1) - scaffS hr0 hr1 hf k :=
    sub_pos.2 (scaffS_lt_succ hr0 hr1 hf k)
  have hle : scaffL hr0 hr1 hf (k + 1) (scaffW hr0 hr1 hf (k + 1)) -
      scaffL hr0 hr1 hf k (scaffW hr0 hr1 hf (k + 1)) ≤
      scaffL hr0 hr1 hf (k + 1) x - scaffL hr0 hr1 hf k x := by
    rw [scaffL_succ_sub_scaffL_eq, scaffL_succ_sub_scaffL_eq]; gcongr
  exact (one_lt_scaffL_succ_sub_scaffL_scaffW hr0 hr1 hf k).trans_le hle

private lemma scaffL_sub_eq_sum_Ico (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {h j : ℕ} (hhj : h ≤ j) (x : ℝ) :
    scaffL hr0 hr1 hf j x - scaffL hr0 hr1 hf h x =
      ∑ i ∈ Finset.Ico h j, (scaffL hr0 hr1 hf (i + 1) x - scaffL hr0 hr1 hf i x) := by
  induction j with
  | zero => obtain rfl : h = 0 := Nat.le_zero.1 hhj; simp
  | succ j ih =>
    rcases eq_or_lt_of_le hhj with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.1 hlt), ← ih (Nat.lt_succ_iff.1 hlt)]; ring

/-- Multi-step right-tail separation `((j - h : ℕ) : ℝ) < scaffL ... j x - scaffL ... h x` for
`h < j` and `scaffY ... (j + 1) ≤ x`. -/
theorem scaffL_sub_scaffL_gt_of_ge (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {h j : ℕ} (hhj : h < j) {x : ℝ} (hx : scaffY hr0 hr1 hf (j + 1) ≤ x) :
    ((j - h : ℕ) : ℝ) < scaffL hr0 hr1 hf j x - scaffL hr0 hr1 hf h x := by
  rw [scaffL_sub_eq_sum_Ico hr0 hr1 hf hhj.le x]
  simpa using Finset.sum_lt_sum_of_nonempty ⟨h, Finset.mem_Ico.2 ⟨le_rfl, hhj⟩⟩ fun i hi ↦
    one_lt_scaffL_succ_sub_scaffL hr0 hr1 hf i ((scaffW_lt_scaffY_succ hr0 hr1 hf (i + 1)).le.trans
      (((scaffY_strictMono hr0 hr1 hf).monotone
        (Nat.add_le_add_right (Finset.mem_Ico.1 hi).2 1)).trans hx))

/-- Multi-step left-tail separation `scaffL ... j x - scaffL ... h x < -((j - h : ℕ) : ℝ)` for
`h < j` and `x ≤ scaffY ... h`. -/
theorem scaffL_sub_scaffL_lt_of_le (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {h j : ℕ} (hhj : h < j) {x : ℝ} (hx : x ≤ scaffY hr0 hr1 hf h) :
    scaffL hr0 hr1 hf j x - scaffL hr0 hr1 hf h x < -((j - h : ℕ) : ℝ) := by
  rw [scaffL_sub_eq_sum_Ico hr0 hr1 hf hhj.le x]
  simpa [Nat.card_Ico] using Finset.sum_lt_sum_of_nonempty ⟨h, Finset.mem_Ico.2 ⟨le_rfl, hhj⟩⟩
    fun i hi ↦ scaffL_succ_sub_scaffL_lt_neg_one hr0 hr1 hf i (hx.trans
      (((scaffY_strictMono hr0 hr1 hf).monotone (Finset.mem_Ico.1 hi).1).trans
        (scaffY_lt_scaffW hr0 hr1 hf i).le))

/-- Intercept upper bound `scaffA ... k ≤ -((k + 1 : ℕ) : ℝ)` for all `k : ℕ`. -/
theorem scaffA_le_neg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffA hr0 hr1 hf k ≤ -((k + 1 : ℕ) : ℝ) := by
  have ha0 : scaffA hr0 hr1 hf 0 ≤ -1 := by
    change scaffL hr0 hr1 hf 0 0 ≤ -1; rw [← scaffY_zero hr0 hr1 hf, scaffL_left]
    exact scaffG_le_neg_one hr0 hr1 hf le_rfl
  cases k with
  | zero => simpa using ha0
  | succ m =>
    have hlt := scaffL_sub_scaffL_lt_of_le hr0 hr1 hf (Nat.zero_lt_succ m)
      (x := 0) (by rw [scaffY_zero])
    change scaffA hr0 hr1 hf (m + 1) - scaffA hr0 hr1 hf 0 < -(((m + 1 : ℕ) : ℝ)) at hlt
    push_cast at hlt ⊢; linarith

/-- One-based intercept bound `scaffA ... (n - 1) ≤ -(n : ℝ)` for `1 ≤ n`. -/
theorem scaffA_pred_le_neg (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {n : ℕ} (hn : 1 ≤ n) : scaffA hr0 hr1 hf (n - 1) ≤ -(n : ℝ) := by
  have h := scaffA_le_neg hr0 hr1 hf (n - 1); rwa [Nat.sub_add_cancel hn] at h

/-- Uniform line bound on `[y_k, y_{k+1}]`: for all `j : ℕ`,
`scaffA ... j + scaffS ... j * x ≤ scaffG r f x + 1 - |(k : ℝ) - (j : ℝ)|`. -/
theorem scaffL_le_scaffG_add_one_sub_abs (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) {k j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))) :
    scaffA hr0 hr1 hf j + scaffS hr0 hr1 hf j * x ≤ scaffG r f x + 1 - |(k : ℝ) - (j : ℝ)| := by
  rw [← scaffL_eq_add]; have hx0 : 0 ≤ x := (scaffY_nonneg hr0 hr1 hf k).trans hx.1
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); subst hm
    have hLm : scaffL hr0 hr1 hf m x ≤ scaffG r f x := by
      rcases eq_or_lt_of_le hx.1 with hxm | hxm
      · rw [← hxm, scaffL_right]
      · exact (scaffL_lt_scaffG_of_notMem_Icc hr0 hr1 hf m hx0 (by
          simp only [Set.mem_Icc, not_and_or, not_le]; exact Or.inr hxm)).le
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hjk) with rfl | hlt
    · have habs : |((j.succ : ℕ) : ℝ) - (j : ℝ)| = 1 := by
        rw [Nat.cast_succ, abs_of_nonneg (by linarith)]; ring
      linarith
    · have hsep := scaffL_sub_scaffL_gt_of_ge hr0 hr1 hf hlt hx.1
      have hcast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hlt.le
      have habs : |((m.succ : ℕ) : ℝ) - (j : ℝ)| = (m : ℝ) + 1 - (j : ℝ) := by
        rw [Nat.cast_succ, abs_of_nonneg (by linarith [show (j : ℝ) ≤ m from Nat.cast_le.2 hlt.le])]
      linarith
  · simpa using (scaffG_le_scaffL_on_Icc hr0 hr1 hf j hx).2
  · have hLk1 : scaffL hr0 hr1 hf (k + 1) x ≤ scaffG r f x := by
      rcases eq_or_lt_of_le hx.2 with hxk1 | hxk1
      · rw [hxk1, scaffL_left]
      · exact (scaffL_lt_scaffG_of_notMem_Icc hr0 hr1 hf (k + 1) hx0 (by
          simp only [Set.mem_Icc, not_and_or, not_le]; exact Or.inl hxk1)).le
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
    · have habs : |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| = 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
      linarith
    · have hsep := scaffL_sub_scaffL_lt_of_le hr0 hr1 hf hlt hx.2
      have hcast : ((j - (k + 1) : ℕ) : ℝ) = (j : ℝ) - ((k : ℝ) + 1) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      have habs : |(k : ℝ) - (j : ℝ)| = (j : ℝ) - (k : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkj.le))]
      linarith

private lemma summable_half_pow_abs_sub (k : ℕ) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-|(k : ℝ) - (j : ℝ)|)) ∧
      ∑' j : ℕ, (2 : ℝ) ^ (-|(k : ℝ) - (j : ℝ)|) ≤ 3 := by
  let g : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (-|(k : ℝ) - (j : ℝ)|)
  have hg_tail : ∀ m : ℕ, g (m + (k + 1)) = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    dsimp [g]
    have habs : -|(k : ℝ) - ((m + (k + 1) : ℕ) : ℝ)| = -((m + 1 : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
    rw [habs, ← Real.rpow_natCast (1 / 2 : ℝ) (m + 1), one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two]
  have hsum_tail : Summable (fun m : ℕ ↦ g (m + (k + 1))) := by
    simp_rw [hg_tail, pow_succ']; exact summable_geometric_two.mul_left (1 / 2)
  have hsum_g : Summable g := (summable_nat_add_iff (k + 1)).1 hsum_tail
  have hsplit := hsum_g.sum_add_tsum_nat_add (k + 1)
  have hfin : ∑ j ∈ Finset.range (k + 1), g j ≤ 2 := by
    have hterm : ∀ j ∈ Finset.range (k + 1), g j = (1 / 2 : ℝ) ^ (k - j) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj); dsimp [g]
      have habs : -|(k : ℝ) - (j : ℝ)| = -((k - j : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hjk)), Nat.cast_sub hjk]
      rw [habs, ← Real.rpow_natCast (1 / 2 : ℝ) (k - j), one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
    rw [Finset.sum_congr rfl hterm, show ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (k - j) =
      ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i by
      simpa using Finset.sum_range_reflect (fun i ↦ (1 / 2 : ℝ) ^ i) (k + 1)]
    exact sum_geometric_two_le (k + 1)
  have htsum_tail : ∑' m : ℕ, g (m + (k + 1)) = 1 := by
    simp_rw [hg_tail, pow_succ']; rw [tsum_mul_left, tsum_geometric_two]; norm_num
  exact ⟨hsum_g, by linarith⟩

private lemma two_rpow_scaff_term_eq (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) (j : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ x =
      (2 : ℝ) ^ (scaffA hr0 hr1 hf j + scaffS hr0 hr1 hf j * x) := by
  rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]

private lemma two_rpow_scaff_term_le (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {k : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hxk : x ∈ Set.Icc (scaffY hr0 hr1 hf k) (scaffY hr0 hr1 hf (k + 1))) (j : ℕ) :
    (2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ x ≤
      2 * (r ^ x * f x) * (2 : ℝ) ^ (-|(k : ℝ) - (j : ℝ)|) := by
  rw [two_rpow_scaff_term_eq]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two
    (scaffL_le_scaffG_add_one_sub_abs hr0 hr1 hf (j := j) hxk)).trans_eq ?_
  have heq : scaffG r f x + 1 - |(k : ℝ) - (j : ℝ)| =
      1 + scaffG r f x + (-|(k : ℝ) - (j : ℝ)|) := by ring
  rw [heq, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_one,
    two_rpow_scaffG hr0 hf hx]

/-- Summability of the exponential chord series `∑' j, 2 ^ a_j * (2 ^ s_j) ^ x` for `x ≥ 0`. -/
theorem summable_two_rpow_scaff (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦
      (2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ x) := by
  obtain ⟨k, hxk⟩ := exists_mem_Icc_scaffY hr0 hr1 hf hx
  exact Summable.of_nonneg_of_le (fun j ↦ by positivity)
    (two_rpow_scaff_term_le hr0 hr1 hf hx hxk)
    ((summable_half_pow_abs_sub k).1.mul_left (2 * (r ^ x * f x)))

/-- Upper bound `∑' j, 2 ^ a_j * (2 ^ s_j) ^ x ≤ 6 * (r ^ x * f x)` for every `x ≥ 0`. -/
theorem tsum_two_rpow_scaff_le (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑' j : ℕ, (2 : ℝ) ^ (scaffA hr0 hr1 hf j) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf j)) ^ x ≤
      6 * (r ^ x * f x) := by
  obtain ⟨k, hxk⟩ := exists_mem_Icc_scaffY hr0 hr1 hf hx
  obtain ⟨hsum, hsum_le⟩ := summable_half_pow_abs_sub k
  have htsum := (summable_two_rpow_scaff hr0 hr1 hf hx).tsum_le_tsum
    (two_rpow_scaff_term_le hr0 hr1 hf hx hxk) (hsum.mul_left (2 * (r ^ x * f x)))
  rw [tsum_mul_left] at htsum
  have hpos : 0 ≤ 2 * (r ^ x * f x) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg hr0.le x) (hf.pos hx).le)
  linarith [mul_le_mul_of_nonneg_left hsum_le hpos]

/-- Lower-bound witness: for every `x ≥ 0`, there exists `k : ℕ` such that
`r ^ x * f x ≤ 2 ^ (scaffA ... k) * (2 ^ (scaffS ... k)) ^ x`. -/
theorem exists_rpow_mul_le_two_rpow_scaff (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf : IsAdmissibleRateFun f) {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, r ^ x * f x ≤
      (2 : ℝ) ^ (scaffA hr0 hr1 hf k) * ((2 : ℝ) ^ (scaffS hr0 hr1 hf k)) ^ x := by
  obtain ⟨k, hxk⟩ := exists_mem_Icc_scaffY hr0 hr1 hf hx
  have hle := (scaffG_le_scaffL_on_Icc hr0 hr1 hf k hxk).1
  rw [scaffL_eq_add] at hle; rw [← two_rpow_scaffG hr0 hf hx]
  exact ⟨k, (Real.rpow_le_rpow_of_exponent_le one_le_two hle).trans_eq
    (two_rpow_scaff_term_eq hr0 hr1 hf k x).symm⟩

end RemarksAndClaimN

section SlopesAndParameters
variable {r : ℝ} {f : ℝ → ℝ}
/-- Every chord slope is strictly bounded above by `log₂ r`: `scaffS ... k < Real.logb 2 r`. -/
theorem scaffS_lt_logb (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) (k : ℕ) :
    scaffS hr0 hr1 hf k < Real.logb 2 r := by
  by_contra hle; push Not at hle
  obtain ⟨x, hx_gap, hx_gt, hx0⟩ := (((tendsto_logb_mul_sub_scaffG hr0 hf).eventually_gt_atTop
    (-scaffA hr0 hr1 hf k)).and ((eventually_gt_atTop (scaffY hr0 hr1 hf (k + 1))).and
      (eventually_ge_atTop 0))).exists
  have hlt := scaffL_lt_scaffG_of_notMem_Icc hr0 hr1 hf k hx0 (by
    simp only [Set.mem_Icc, not_and_or, not_le]; exact Or.inr hx_gt)
  rw [scaffL_eq_add] at hlt; linarith [mul_le_mul_of_nonneg_right hle hx0]

/-- Supremum of the chord slopes equals `log₂ r`: `⨆ k : ℕ, scaffS ... k = Real.logb 2 r`. -/
theorem iSup_scaffS_eq_logb (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    ⨆ k : ℕ, scaffS hr0 hr1 hf k = Real.logb 2 r := by
  have hbdd : BddAbove (Set.range (scaffS hr0 hr1 hf)) :=
    ⟨Real.logb 2 r, fun _ ⟨k, hk⟩ ↦ hk ▸ (scaffS_lt_logb hr0 hr1 hf k).le⟩
  refine le_antisymm (ciSup_le fun k ↦ (scaffS_lt_logb hr0 hr1 hf k).le) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨x, hx_pos, hx0⟩ :=
    (((tendsto_scaffG_sub_mul hr0 hf hlt).eventually_gt_atTop 0).and (eventually_ge_atTop 0)).exists
  obtain ⟨k, hxk⟩ := exists_mem_Icc_scaffY hr0 hr1 hf hx0
  have hle_L := (scaffG_le_scaffL_on_Icc hr0 hr1 hf k hxk).1; rw [scaffL_eq_add] at hle_L
  have hAk : scaffA hr0 hr1 hf k < 0 := (scaffA_le_neg hr0 hr1 hf k).trans_lt
    (by linarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity])
  linarith [mul_le_mul_of_nonneg_right (le_ciSup hbdd k) hx0]

/-- Set-supremum form `sSup (Set.range (scaffS ...)) = Real.logb 2 r`. -/
theorem sSup_range_scaffS_eq_logb (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    sSup (Set.range (scaffS hr0 hr1 hf)) = Real.logb 2 r := by
  simpa [iSup] using iSup_scaffS_eq_logb hr0 hr1 hf

/-- Convergence `scaffS ... k → Real.logb 2 r` as `k → ∞`. -/
theorem tendsto_scaffS_atTop (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    Tendsto (scaffS hr0 hr1 hf) atTop (𝓝 (Real.logb 2 r)) := by
  have hbdd : BddAbove (Set.range (scaffS hr0 hr1 hf)) :=
    ⟨Real.logb 2 r, fun _ ⟨k, hk⟩ ↦ hk ▸ (scaffS_lt_logb hr0 hr1 hf k).le⟩
  rw [← iSup_scaffS_eq_logb hr0 hr1 hf]
  exact tendsto_atTop_ciSup (scaffS_strictMono hr0 hr1 hf).monotone hbdd

/-- Exponential supremum `⨆ k : ℕ, ((2 : ℝ) ^ (scaffS ... k)) ^ m = r ^ m` for every `m ≥ 1`. -/
theorem iSup_two_rpow_scaffS_pow_eq (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    {m : ℕ} (hm : 1 ≤ m) : ⨆ k : ℕ, ((2 : ℝ) ^ (scaffS hr0 hr1 hf k)) ^ m = r ^ m := by
  have hle : ∀ k : ℕ, ((2 : ℝ) ^ (scaffS hr0 hr1 hf k)) ^ m ≤ r ^ m := fun k ↦
    pow_le_pow_left₀ (Real.rpow_pos_of_pos zero_lt_two _).le (((Real.rpow_lt_rpow_left_iff
      one_lt_two).2 (scaffS_lt_logb hr0 hr1 hf k)).trans_eq
      (Real.rpow_logb zero_lt_two (by norm_num) hr0)).le m
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ((2 : ℝ) ^ (scaffS hr0 hr1 hf k)) ^ m) :=
    ⟨r ^ m, fun _ ⟨k, hk⟩ ↦ hk ▸ hle k⟩
  refine le_antisymm (ciSup_le hle) ?_
  have hcont : Continuous (fun s : ℝ ↦ ((2 : ℝ) ^ s) ^ m) :=
    ((continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).pow m)
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (scaffS hr0 hr1 hf k)) ^ m) atTop (𝓝 (r ^ m)) := by
    have hlim := (hcont.tendsto (Real.logb 2 r)).comp (tendsto_scaffS_atTop hr0 hr1 hf)
    rw [Function.comp_def, Real.rpow_logb zero_lt_two (by norm_num) hr0] at hlim; exact hlim
  have _ := hm; exact le_of_tendsto htend (Eventually.of_forall fun k ↦ le_ciSup hbdd k)

/-- Strict positivity `0 < (2 : ℝ) ^ (scaffA ... k)`. -/
theorem two_rpow_scaffA_pos (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) : 0 < (2 : ℝ) ^ (scaffA hr0 hr1 hf k) := Real.rpow_pos_of_pos zero_lt_two _
/-- Geometric upper bound `(2 : ℝ) ^ (scaffA ... k) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))`. -/
theorem two_rpow_scaffA_le_rpow (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) : (2 : ℝ) ^ (scaffA hr0 hr1 hf k) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (scaffA_le_neg hr0 hr1 hf k)
/-- Bound `(2 : ℝ) ^ (scaffA ... k) ≤ 1 / 2`. -/
theorem two_rpow_scaffA_le_half (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) : (2 : ℝ) ^ (scaffA hr0 hr1 hf k) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [show (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k])
  have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_one, ← one_div]
  exact ((two_rpow_scaffA_le_rpow hr0 hr1 hf k).trans h2).trans_eq h3
/-- Summability of `(fun k : ℕ ↦ (2 : ℝ) ^ (scaffA ... k))`. -/
theorem summable_two_rpow_scaffA (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (scaffA hr0 hr1 hf k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ (two_rpow_scaffA_pos hr0 hr1 hf k).le)
    (fun k ↦ (two_rpow_scaffA_le_rpow hr0 hr1 hf k).trans_eq ?_)
    (summable_geometric_two.mul_left (1 / 2))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ← one_div, pow_succ']

/-- Unit-interval membership `(2 : ℝ) ^ (scaffS ... k) ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem two_rpow_scaffS_mem_Ioo (hr0 : 0 < r) (hr1 : r ≤ 1) (hf : IsAdmissibleRateFun f)
    (k : ℕ) : (2 : ℝ) ^ (scaffS hr0 hr1 hf k) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hneg : scaffS hr0 hr1 hf k < 0 :=
    (scaffS_lt_logb hr0 hr1 hf k).trans_le (Real.logb_nonpos one_lt_two hr0.le hr1)
  exact ⟨Real.rpow_pos_of_pos zero_lt_two _,
    by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hneg⟩

end SlopesAndParameters

section KestenOBrienFamily

/-- Stretched-exponential-logarithmic function `x ↦ exp(-q * x ^ a) * x ^ b * (log x) ^ c`. -/
@[expose] noncomputable def kestenOBrienEta (a q b c x : ℝ) : ℝ :=
  Real.exp (-q * x ^ a) * x ^ b * (Real.log x) ^ c
/-- Logarithmic profile `x ↦ -q * x ^ a + b * log x + c * log (log x)`. -/
@[expose] noncomputable def kestenOBrienLogEta (a q b c x : ℝ) : ℝ :=
  -q * x ^ a + b * Real.log x + c * Real.log (Real.log x)

/-- Positivity of `kestenOBrienEta a q b c x` for `x > 1`. -/
theorem kestenOBrienEta_pos (a q b c : ℝ) {x : ℝ} (hx : 1 < x) :
    0 < kestenOBrienEta a q b c x :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) b))
    (Real.rpow_pos_of_pos (Real.log_pos hx) c)

/-- Logarithmic identity `log (kestenOBrienEta a q b c x) = kestenOBrienLogEta a q b c x`
for `x > 1`. -/
theorem log_kestenOBrienEta (a q b c : ℝ) {x : ℝ} (hx : 1 < x) :
    Real.log (kestenOBrienEta a q b c x) = kestenOBrienLogEta a q b c x := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have hlog : 0 < Real.log x := Real.log_pos hx
  rw [kestenOBrienEta, Real.log_mul (mul_pos (Real.exp_pos _)
    (Real.rpow_pos_of_pos hx0 b)).ne' (Real.rpow_pos_of_pos hlog c).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx0 b).ne',
    Real.log_exp, Real.log_rpow hx0, Real.log_rpow hlog]; rfl

private lemma tendsto_log_div_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) atTop (𝓝 0) := by
  have hconst := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_rpow_atTop ha)).const_mul a⁻¹
  simp only [mul_zero] at hconst
  refine hconst.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply, id_eq, Real.log_rpow hx]; field_simp [ha.ne']

private lemma tendsto_log_log_div_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / x ^ a) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_log_div_rpow_atTop ha)
    (eventually_gt_atTop (Real.exp 1) |>.mono fun x hx ↦ by
      have hlog1 : 1 < Real.log x := by simpa using Real.log_lt_log (Real.exp_pos 1) hx
      exact div_nonneg (Real.log_nonneg hlog1.le)
        (Real.rpow_nonneg ((Real.exp_pos 1).le.trans hx.le) a))
    (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦
      div_le_div_of_nonneg_right (Real.log_le_self (Real.log_pos hx).le)
        (Real.rpow_nonneg (zero_lt_one.trans hx).le a))

/-- Convergence `kestenOBrienEta a q b c x → 0` as `x → +∞` for `a > 0`, `q > 0`. -/
theorem tendsto_kestenOBrienEta_atTop {a q : ℝ} (ha0 : 0 < a) (hq : 0 < q) (b c : ℝ) :
    Tendsto (kestenOBrienEta a q b c) atTop (𝓝 0) := by
  have hfac : Tendsto (fun x : ℝ ↦
      -q + b * (Real.log x / x ^ a) + c * (Real.log (Real.log x) / x ^ a)) atTop (𝓝 (-q)) := by
    simpa using (((tendsto_log_div_rpow_atTop ha0).const_mul b).const_add (-q)).add
      ((tendsto_log_log_div_rpow_atTop ha0).const_mul c)
  have hlog_bot : Tendsto (kestenOBrienLogEta a q b c) atTop atBot :=
    ((tendsto_rpow_atTop ha0).atTop_mul_neg (neg_neg_iff_pos.2 hq) hfac).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
        dsimp [kestenOBrienLogEta]; field_simp [(Real.rpow_pos_of_pos hx a).ne'])
  refine (Real.tendsto_exp_atBot.comp hlog_bot).congr'
    (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
  simp only [Function.comp_apply, ← log_kestenOBrienEta a q b c hx]
  exact Real.exp_log (kestenOBrienEta_pos a q b c hx)

/-- Ratio limit `kestenOBrienEta a q b c (t + x) / kestenOBrienEta a q b c x → 1` as
`x → +∞` for `0 < a < 1` and `t > 0`. -/
theorem tendsto_kestenOBrienEta_add_div {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (b c : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ kestenOBrienEta a q b c (t + x) / kestenOBrienEta a q b c x)
      atTop (𝓝 1) := by
  have hrpow_diff : Tendsto (fun x : ℝ ↦ (t + x) ^ a - x ^ a) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦ t * a * x ^ (a - 1)) atTop (𝓝 0) := by
      rw [show a - 1 = -(1 - a) by ring]
      simpa using (tendsto_rpow_neg_atTop (sub_pos.2 ha1)).const_mul (t * a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
        sub_nonneg.2 (Real.rpow_le_rpow hx.le (by linarith) ha0.le)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ a)
      (fun u : ℝ ↦ a * u ^ (a - 1)) (a := x) (b := t + x) (by linarith)
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hx.trans_le hu.1).ne')
      fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans hu.1).ne')
    rw [show (t + x) ^ a - x ^ a = t * (a * ξ ^ (a - 1)) by
      rw [hslope, show t + x - x = t by ring, mul_div_cancel₀ _ ht.ne']]
    have hξ_le := Real.rpow_le_rpow_of_nonpos hx hξ.1.le (sub_nonpos.2 ha1.le)
    nlinarith [mul_nonneg ht.le ha0.le]
  have hlog_diff : Tendsto (fun x : ℝ ↦ Real.log (t + x) - Real.log x) atTop (𝓝 0) := by
    simpa [add_comm t] using Real.tendsto_log_comp_add_sub_log t
  have hloglog_diff :
      Tendsto (fun x : ℝ ↦ Real.log (Real.log (t + x)) - Real.log (Real.log x)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun x : ℝ ↦ Real.log (t + x) / Real.log x) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun x : ℝ ↦ 1 + (Real.log (t + x) - Real.log x) / Real.log x)
          atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hlog_diff.div_atTop Real.tendsto_log_atTop)
      exact hdiv.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦ by
        field_simp [(Real.log_pos hx).ne']; ring)
    have hlog_ratio := hratio.log one_ne_zero; rw [Real.log_one] at hlog_ratio
    exact hlog_ratio.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦
      Real.log_div (Real.log_pos (by linarith : 1 < t + x)).ne' (Real.log_pos hx).ne')
  have hlog_eta_diff : Tendsto
      (fun x : ℝ ↦ kestenOBrienLogEta a q b c (t + x) - kestenOBrienLogEta a q b c x)
      atTop (𝓝 0) := by
    have h := ((hrpow_diff.const_mul (-q)).add (hlog_diff.const_mul b)).add
      (hloglog_diff.const_mul c)
    simp only [mul_zero, add_zero] at h
    exact h.congr fun x ↦ by dsimp [kestenOBrienLogEta]; ring
  have hexp_lim := hlog_eta_diff.rexp; rw [Real.exp_zero] at hexp_lim
  refine hexp_lim.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
  have htx : 1 < t + x := by linarith
  dsimp only
  rw [← Real.exp_log (kestenOBrienEta_pos a q b c htx),
    ← Real.exp_log (kestenOBrienEta_pos a q b c hx),
    log_kestenOBrienEta a q b c htx, log_kestenOBrienEta a q b c hx, ← Real.exp_sub]

private noncomputable def kestenOBrienDeriv1 (a q b c x : ℝ) : ℝ :=
  -q * a * x ^ (a - 1) + b * x⁻¹ + c * (x * Real.log x)⁻¹
private noncomputable def kestenOBrienDeriv2 (a q b c x : ℝ) : ℝ :=
  q * a * (1 - a) * x ^ (a - 2) - b / x ^ 2 - c * (Real.log x + 1) / (x * Real.log x) ^ 2

private lemma hasDerivAt_kestenOBrienLogEta (a q b c : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (kestenOBrienLogEta a q b c) (kestenOBrienDeriv1 a q b c x) x := by
  have hx0 := (zero_lt_one.trans hx).ne'; have hlog0 := (Real.log_pos hx).ne'
  refine ((((Real.hasDerivAt_rpow_const (Or.inl hx0) (p := a)).const_mul (-q)).add
    ((Real.hasDerivAt_log hx0).const_mul b)).add
    (((Real.hasDerivAt_log hx0).log hlog0).const_mul c)).congr_deriv ?_
  unfold kestenOBrienDeriv1; field_simp [hx0, hlog0]

private lemma hasDerivAt_kestenOBrienDeriv1 (a q b c : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (kestenOBrienDeriv1 a q b c) (kestenOBrienDeriv2 a q b c x) x := by
  have hx0 := (zero_lt_one.trans hx).ne'; have hlog0 := (Real.log_pos hx).ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
  refine ((((Real.hasDerivAt_rpow_const (Or.inl hx0) (p := a - 1)).const_mul (-q * a)).add
    ((hasDerivAt_inv hx0).const_mul b)).add ((hmul.inv (mul_ne_zero hx0 hlog0)).const_mul c)
    ).congr_deriv ?_
  unfold kestenOBrienDeriv2; rw [show a - 1 - 1 = a - 2 by ring]; field_simp [hx0, hlog0]; ring

private lemma deriv_kestenOBrienLogEta_eq {a q b c x : ℝ} (hx : 1 < x) :
    deriv (kestenOBrienLogEta a q b c) x = kestenOBrienDeriv1 a q b c x :=
  (hasDerivAt_kestenOBrienLogEta a q b c hx).deriv
private lemma deriv2_kestenOBrienLogEta_eq {a q b c x : ℝ} (hx : 1 < x) :
    deriv (deriv (kestenOBrienLogEta a q b c)) x = kestenOBrienDeriv2 a q b c x := by
  have heq : deriv (kestenOBrienLogEta a q b c) =ᶠ[𝓝 x] kestenOBrienDeriv1 a q b c :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ deriv_kestenOBrienLogEta_eq hy
  rw [heq.deriv_eq, (hasDerivAt_kestenOBrienDeriv1 a q b c hx).deriv]

/-- Convergence of the logarithmic derivative `deriv (kestenOBrienLogEta a q b c) x → 0` as
`x → +∞` for `a < 1`. -/
theorem tendsto_deriv_kestenOBrienLogEta_atTop {a : ℝ} (ha1 : a < 1) (q b c : ℝ) :
    Tendsto (deriv (kestenOBrienLogEta a q b c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ -q * a * x ^ (a - 1)) atTop (𝓝 0) := by
    rw [show a - 1 = -(1 - a) by ring]
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 ha1)).const_mul (-q * a)
  have h2 : Tendsto (fun x : ℝ ↦ b * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul b
  have h3 : Tendsto (fun x : ℝ ↦ c * (x * Real.log x)⁻¹) atTop (𝓝 0) := by
    have hp := tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
    simpa using hp.const_mul c
  have hsum := (h1.add h2).add h3; simp only [add_zero] at hsum
  exact hsum.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦
    (deriv_kestenOBrienLogEta_eq hx).symm)

/-- Eventual negativity of the first derivative and positivity of the second derivative of
`kestenOBrienLogEta a q b c` for `0 < a < 1` and `q > 0`. -/
theorem eventually_deriv_kestenOBrienLogEta_neg_pos {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq : 0 < q) (b c : ℝ) :
    ∀ᶠ x in atTop, deriv (kestenOBrienLogEta a q b c) x < 0 ∧
        0 < deriv (deriv (kestenOBrienLogEta a q b c)) x := by
  have hpow_neg : Tendsto (fun x : ℝ ↦ x ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop ha0
  have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h1_scaled : Tendsto (fun x : ℝ ↦
      -q * a + b * x ^ (-a) + c * (x ^ (-a) * (Real.log x)⁻¹)) atTop (𝓝 (-q * a)) := by
    simpa using (((hpow_neg.const_mul b).const_add (-q * a)).add
      ((hpow_neg.mul hlog_inv).const_mul c))
  have hev1 : ∀ᶠ x in atTop, deriv (kestenOBrienLogEta a q b c) x < 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      h1_scaled.eventually (Iio_mem_nhds (by nlinarith : -q * a < 0))] with x hx hlt
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h0 : x ^ (1 - a) * x ^ (a - 1) = 1 := by rw [← Real.rpow_add hx0]; simp
    have hinv : x ^ (1 - a) * x⁻¹ = x ^ (-a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; congr 1; ring
    have hscaled : x ^ (1 - a) * deriv (kestenOBrienLogEta a q b c) x =
        -q * a + b * x ^ (-a) + c * (x ^ (-a) * (Real.log x)⁻¹) := by
      rw [deriv_kestenOBrienLogEta_eq hx]; unfold kestenOBrienDeriv1
      rw [mul_comm x (Real.log x), mul_inv]
      linear_combination -q * a * h0 + (b + c * (Real.log x)⁻¹) * hinv
    nlinarith [Real.rpow_pos_of_pos hx0 (1 - a)]
  have h2_scaled : Tendsto (fun x : ℝ ↦ q * a * (1 - a) - b * x ^ (-a) -
      c * (x ^ (-a) * ((Real.log x)⁻¹ + ((Real.log x)⁻¹) ^ 2))) atTop (𝓝 (q * a * (1 - a))) := by
    simpa using (((tendsto_const_nhds (x := q * a * (1 - a))).sub (hpow_neg.const_mul b)).sub
      ((hpow_neg.mul (hlog_inv.add (hlog_inv.pow 2))).const_mul c))
  have hev2 : ∀ᶠ x in atTop, 0 < deriv (deriv (kestenOBrienLogEta a q b c)) x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      h2_scaled.eventually (Ioi_mem_nhds (mul_pos (mul_pos hq ha0) (sub_pos.2 ha1)))] with x hx hgt
    have hx0 : 0 < x := zero_lt_one.trans hx; have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have h0 : x ^ (2 - a) * x ^ (a - 2) = 1 := by rw [← Real.rpow_add hx0]; simp
    have h2inv : x ^ (2 - a) / x ^ 2 = x ^ (-a) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    have h3inv : x ^ (2 - a) * (Real.log x + 1) / (x * Real.log x) ^ 2 =
        x ^ (-a) * ((Real.log x)⁻¹ + ((Real.log x)⁻¹) ^ 2) := by
      rw [show (x * Real.log x) ^ 2 = x ^ 2 * (Real.log x) ^ 2 by ring, ← div_mul_div_comm, h2inv]
      congr 1; field_simp [hlog0]
    have hscaled : x ^ (2 - a) * deriv (deriv (kestenOBrienLogEta a q b c)) x =
        q * a * (1 - a) - b * x ^ (-a) -
          c * (x ^ (-a) * ((Real.log x)⁻¹ + ((Real.log x)⁻¹) ^ 2)) := by
      rw [deriv2_kestenOBrienLogEta_eq hx]; unfold kestenOBrienDeriv2
      linear_combination q * a * (1 - a) * h0 - b * h2inv - c * h3inv
    nlinarith [Real.rpow_pos_of_pos hx0 (2 - a)]
  exact hev1.and hev2

private lemma continuousOn_kestenOBrienLogEta_Ioi (a q b c : ℝ) :
    ContinuousOn (kestenOBrienLogEta a q b c) (Set.Ioi 1) := fun y (hy : 1 < y) ↦ by
  have hy0 : y ≠ 0 := (zero_lt_one.trans hy).ne'
  exact (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy0))).add
    (continuousAt_const.mul (Real.continuousAt_log hy0))).add
    (continuousAt_const.mul ((Real.continuousAt_log hy0).log (Real.log_pos hy).ne'))
    ).continuousWithinAt

private lemma isLittleO_rpow_kestenOBrienEta {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (b c T : ℝ) (hT : 1 < T) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (fun x : ℝ ↦ u ^ x) =o[atTop] (fun x : ℝ ↦ kestenOBrienEta a q b c (T + x)) := by
  have hadd_top : Tendsto (fun x : ℝ ↦ T + x) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have hratio_1 : Tendsto (fun x : ℝ ↦ (T + x) / x) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ T / x + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ))).add tendsto_const_nhds
    exact hdiv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by field_simp [hx.ne'])
  have h1 : Tendsto (fun x : ℝ ↦ (T + x) ^ a / x) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ (T + x) ^ (a - 1)) atTop (𝓝 0) := by
      rw [show a - 1 = -(1 - a) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.2 ha1)).comp hadd_top
    have hprod : Tendsto (fun x : ℝ ↦ (T + x) ^ (a - 1) * ((T + x) / x)) atTop (𝓝 0) := by
      simpa using hrpow.mul hratio_1
    refine hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
    have hexp : (T + x) ^ (a - 1) * (T + x) = (T + x) ^ a := by
      nth_rw 2 [← Real.rpow_one (T + x)]; rw [← Real.rpow_add (by linarith)]; simp
    rw [← mul_div_assoc, hexp]
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (T + x) / x) atTop (𝓝 0) := by
    have hprod : Tendsto (fun x : ℝ ↦ Real.log (T + x) / (T + x) * ((T + x) / x)) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hadd_top).mul hratio_1
    exact hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      field_simp [hx.ne', show T + x ≠ 0 by linarith])
  have h3 : Tendsto (fun x : ℝ ↦ Real.log (Real.log (T + x)) / x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (eventually_gt_atTop (Real.exp 1) |>.mono fun x hx ↦ by
        have hlog1 : 1 < Real.log (T + x) := by
          simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith)
        exact div_nonneg (Real.log_nonneg hlog1.le) (by linarith [Real.exp_pos 1]))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
        div_le_div_of_nonneg_right (Real.log_le_self (Real.log_pos (by linarith)).le) hx.le)
  have hquo : Tendsto (fun x : ℝ ↦
      Real.log u - kestenOBrienLogEta a q b c (T + x) / x) atTop (𝓝 (Real.log u)) := by
    have hsum0 : Tendsto (fun x : ℝ ↦ -q * ((T + x) ^ a / x) + b * (Real.log (T + x) / x) +
        c * (Real.log (Real.log (T + x)) / x)) atTop (𝓝 0) := by
      simpa using ((h1.const_mul (-q)).add (h2.const_mul b)).add (h3.const_mul c)
    have hsum : Tendsto (fun x : ℝ ↦ kestenOBrienLogEta a q b c (T + x) / x) atTop (𝓝 0) :=
      hsum0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ _ ↦ by
        dsimp [kestenOBrienLogEta]; ring)
    simpa using tendsto_const_nhds.sub hsum
  have hbot : Tendsto (fun x : ℝ ↦ x * Real.log u - kestenOBrienLogEta a q b c (T + x))
      atTop atBot :=
    (tendsto_id.atTop_mul_neg (Real.log_neg hu.1 hu.2) hquo).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by simp only [id_eq]; field_simp [hx.ne'])
  refine isLittleO_of_tendsto' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx h0 ↦
    absurd h0 (kestenOBrienEta_pos a q b c (by linarith)).ne') ?_
  refine (Real.tendsto_exp_atBot.comp hbot).congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
  have hTx : 1 < T + x := by linarith
  simp only [Function.comp_apply, Real.rpow_def_of_pos hu.1, Real.exp_sub,
    ← log_kestenOBrienEta a q b c hTx, Real.exp_log (kestenOBrienEta_pos a q b c hTx),
    mul_comm (Real.log u) x]

/-- Existence of a shift `T > exp 1` making `x ↦ kestenOBrienEta a q b c (T + x)` an admissible
rate function that is asymptotically Big-O equivalent to `n ↦ kestenOBrienEta a q b c n`. -/
theorem exists_admissible_kestenOBrienEta {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq : 0 < q) (b c : ℝ) :
    ∃ T : ℝ, Real.exp 1 < T ∧
      IsAdmissibleRateFun (fun x : ℝ ↦ kestenOBrienEta a q b c (T + x)) ∧
      (fun n : ℕ ↦ kestenOBrienEta a q b c (T + n)) =O[atTop]
        (fun n : ℕ ↦ kestenOBrienEta a q b c n) ∧
      (fun n : ℕ ↦ kestenOBrienEta a q b c n) =O[atTop]
        (fun n : ℕ ↦ kestenOBrienEta a q b c (T + n)) := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((tendsto_kestenOBrienEta_atTop ha0 hq b c).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1
    (eventually_deriv_kestenOBrienLogEta_neg_pos ha0 ha1 hq b c)
  let T : ℝ := max (Real.exp 1 + 1) (max M₁ M₂)
  have hT_exp : Real.exp 1 < T := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hT_one : 1 < T := (Real.one_lt_exp_iff.2 zero_lt_one).trans hT_exp
  have hT_M₁ : M₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_M₂ : M₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  let f : ℝ → ℝ := fun x ↦ kestenOBrienEta a q b c (T + x)
  have h_cont_h : ContinuousOn (kestenOBrienLogEta a q b c) (Set.Ici T) :=
    (continuousOn_kestenOBrienLogEta_Ioi a q b c).mono fun _ hy ↦ hT_one.trans_le hy
  have h_anti_h : StrictAntiOn (kestenOBrienLogEta a q b c) (Set.Ici T) :=
    strictAntiOn_of_deriv_neg (convex_Ici T) h_cont_h fun y hy ↦
      (hM₂ y (hT_M₂.trans (by simpa [interior_Ici] using hy : T < y).le)).1
  have h_conv_h : ConvexOn ℝ (Set.Ici T) (kestenOBrienLogEta a q b c) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici T) h_cont_h ?_ ?_ fun y hy ↦
      (hM₂ y (hT_M₂.trans (by simpa [interior_Ici] using hy : T < y).le)).2.le
    · intro y hy; have hyT : T < y := by simpa [interior_Ici] using hy
      exact (hasDerivAt_kestenOBrienLogEta a q b c
        (hT_one.trans hyT)).differentiableAt.differentiableWithinAt
    · intro y hy; have hyT : T < y := by simpa [interior_Ici] using hy
      have heq : deriv (kestenOBrienLogEta a q b c) =ᶠ[𝓝 y] kestenOBrienDeriv1 a q b c :=
        Filter.eventually_of_mem (Ioi_mem_nhds (hT_one.trans hyT)) fun _ hz ↦
          deriv_kestenOBrienLogEta_eq hz
      exact ((hasDerivAt_kestenOBrienDeriv1 a q b c
        (hT_one.trans hyT)).differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt
  have hmemT : ∀ {x : ℝ}, x ∈ Set.Ici (0 : ℝ) → T + x ∈ Set.Ici T := fun {x} hx ↦
    Set.mem_Ici.2 (by have : 0 ≤ x := hx; linarith)
  have hTx1 : ∀ {x : ℝ}, x ∈ Set.Ici (0 : ℝ) → 1 < T + x := fun {x} hx ↦ by
    have : 0 ≤ x := hx; linarith
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (h_cont_h.rexp.comp (continuousOn_const.add continuousOn_id :
      ContinuousOn (fun x : ℝ ↦ T + x) (Set.Ici 0)) fun _ hx ↦ hmemT hx).congr fun x hx ↦ by
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [← log_kestenOBrienEta a q b c (hTx1 hx),
        Real.exp_log (kestenOBrienEta_pos a q b c (hTx1 hx))]
  have hf_anti : StrictAntiOn f (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp [f]
    rw [← Real.exp_log (kestenOBrienEta_pos a q b c (hTx1 hx)),
      ← Real.exp_log (kestenOBrienEta_pos a q b c (hTx1 hy)),
      log_kestenOBrienEta a q b c (hTx1 hx), log_kestenOBrienEta a q b c (hTx1 hy)]
    exact Real.exp_lt_exp.2 (h_anti_h (hmemT hx) (hmemT hy) (by linarith))
  have hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.log (f x)) :=
    ⟨convex_Ici 0, fun x hx y hy α β hα hβ hsum ↦ by
      have hc := h_conv_h.2 (hmemT hx) (hmemT hy) hα hβ hsum
      have hlin : α * (T + x) + β * (T + y) = T + (α * x + β * y) := by linear_combination T * hsum
      have hxy0 : α * x + β * y ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.2 (add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy))
      simp only [smul_eq_mul] at hc ⊢; dsimp [f]
      rw [log_kestenOBrienEta a q b c (hTx1 hx), log_kestenOBrienEta a q b c (hTx1 hy),
        log_kestenOBrienEta a q b c (hTx1 hxy0), ← hlin]; exact hc⟩
  have hf_adm : IsAdmissibleRateFun f :=
    ⟨fun x hx ↦ ⟨kestenOBrienEta_pos a q b c (hTx1 (Set.mem_Ici.2 hx)),
        hM₁ (T + x) (by linarith)⟩, hf_cont, hf_anti,
      (tendsto_kestenOBrienEta_atTop ha0 hq b c).comp (tendsto_const_nhds.add_atTop tendsto_id),
      fun u hu ↦ isLittleO_rpow_kestenOBrienEta ha0 ha1 b c T hT_one hu, hf_conv⟩
  have hequiv := isEquivalent_of_tendsto_one
    (tendsto_kestenOBrienEta_add_div (q := q) ha0 ha1 b c (zero_lt_one.trans hT_one))
  exact ⟨T, hT_exp, hf_adm, hequiv.isBigO.comp_tendsto tendsto_natCast_atTop_atTop,
    hequiv.symm.isBigO.comp_tendsto tendsto_natCast_atTop_atTop⟩

end KestenOBrienFamily

end Papers.arxiv_2210_00355
