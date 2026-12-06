module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v1), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
public import PaperLib.NumericalAnalysis.Quadrature.ProductGaussLaguerre
public import Papers.arxiv_2204_05825.ErgodicRates

import PaperLib.NumericalAnalysis.Quadrature.LaguerreUspensky
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ergodic Rate Analysis of Cognitive-Radio-Inspired SIC

Formalizes Section III-B (, , ,
–) of Yue, Tegos, Diamantoulakis, Ma, and
Karagiannidis (`arXiv:2204.05825v1`):

* The quadratic switching boundary curves `τ(x) = (θP - 1 + √((θP + 1)² + 4 θP x)) / 2` (`sicTau`)
  and `Θ(y) = (1 + y)(y / θP - 1)` (`sicTheta`), their order bounds, inverse relationship on
  `[0, ∞) × [θP, ∞)`, and the exact `J₂` slice identity
  `{y | θP ≤ y < θP(1 + x) ∧ x / (1 + y) ≤ y / θP - 1} = [τ(x), θP(1 + x))`.
* Closed-form inner `y`-integration `Ξ(x)` (`xiExact` and `xiPaper`) via `Real.expIntegralE1` and
  `Real.cauchyExpIntegral`, exact reduction `crSicJ2 = ∫_(0, ∞) xiExact`, and convergence of both
  unscaled (`0 < rS`) and rate-scaled (`0 < rS`) 1D Gauss–Laguerre quadrature (valid for all
  `0 < rS` and `0 < rP` via `LaguerreUspensky`).
* Shifted integral representation of `crSicJ3` via `(u, v) = (x - Θ(y), y - θP)` against `sicPsi`,
  Fubini interchange on `(0, ∞)²`, and convergence of both unscaled (`0 < rS`) and rate-scaled
  (`0 < r₁ < rS`, `0 < r₂ ≤ rP`) 2D product Gauss–Laguerre quadrature (valid for all `0 < rS` and
  `0 < rP` via `LaguerreUspensky`).
* Exact closed-form evaluation of `crSicJ4` (`= crRsmaJ3`) in terms of `Real.expIntegralE1` and
  `Real.cauchyExpIntegral`, together with the combined quadrature convergence for `ergodicRateSIC`.

## Main declarations

* `Papers.arxiv_2204_05825.sicTau`, `Papers.arxiv_2204_05825.sicTheta`,
  `Papers.arxiv_2204_05825.sicTheta_sicTau`, `Papers.arxiv_2204_05825.div_le_iff_sicTau_le`,
  `Papers.arxiv_2204_05825.sicJ2Slice_eq_Ico`.
* `Papers.arxiv_2204_05825.xiExact`, `Papers.arxiv_2204_05825.xiPaper`,
  `Papers.arxiv_2204_05825.mul_xiPaper_eq_xiExact`,
  `Papers.arxiv_2204_05825.integral_sicJ2Slice_eq_xiExact`,
  `Papers.arxiv_2204_05825.crSicJ2_eq_integral_xiExact`,
  `Papers.arxiv_2204_05825.crSicJ2Quad`, `Papers.arxiv_2204_05825.crSicJ2ScaledQuad`,
  `Papers.arxiv_2204_05825.tendsto_crSicJ2Quad`,
  `Papers.arxiv_2204_05825.tendsto_crSicJ2ScaledQuad`.
* `Papers.arxiv_2204_05825.sicPsi`, `Papers.arxiv_2204_05825.crSicJ3_eq_shifted_Ioi`,
  `Papers.arxiv_2204_05825.crSicJ3Quad`, `Papers.arxiv_2204_05825.crSicJ3ScaledQuad`,
  `Papers.arxiv_2204_05825.tendsto_crSicJ3Quad`,
  `Papers.arxiv_2204_05825.tendsto_crSicJ3ScaledQuad`.
* `Papers.arxiv_2204_05825.crSicJ4_eq_exact`,
  `Papers.arxiv_2204_05825.crSicJ4_eq_cauchyExpIntegral`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateSIC_quad`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateSIC_scaledQuad`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v1`):
  -  / : `sicTau`, `sicTheta`, `xiExact`, `xiPaper`,
    `mul_xiPaper_eq_xiExact`, `sicPsi`.
  -  / : `sicJ2Slice_eq_Ico`,
    `integral_sicJ2Slice_eq_xiExact`, `crSicJ2_eq_integral_xiExact`, `crSicJ2Quad`,
    `crSicJ2ScaledQuad`, `tendsto_crSicJ2Quad`, `tendsto_crSicJ2ScaledQuad`.
  -  / : `crSicJ3_eq_iterated_Ioi`,
    `crSicJ3_eq_shifted_Ioi`, `crSicJ3Quad`, `crSicJ3ScaledQuad`, `tendsto_crSicJ3Quad`,
    `tendsto_crSicJ3ScaledQuad`.
  - : `crSicJ4_eq_exact`, `crSicJ4_eq_cauchyExpIntegral`,
    `ergodicRateSIC_eq_cauchyExpIntegral`, `tendsto_ergodicRateSIC_quad`,
    `tendsto_ergodicRateSIC_scaledQuad`.

## Formalization notes

* In  (`eq. (22)`), the printed formula for `Ξ(x)` omits the bandwidth factor `B`
  present in  (`eq. (23)`). Both `xiPaper` (verbatim without `B`) and `xiExact`
  (retaining `B`) are formalized, with `B * xiPaper θP rS rP x = xiExact B θP rS rP x`
  (`mul_xiPaper_eq_xiExact`) and `xiPaper θP rS rP x ≠ xiExact B θP rS rP x` whenever `B ≠ 1` and
  `0 < x` (`xiPaper_ne_xiExact_of_ne_one`). Unlike , the `J₄` closed form in
   (`eq. (21)`) carries `+` in `exp(rS + rP θP)` and holds without modification.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_nonneg _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  linarith [Real.exp_nonneg (-u)]

private lemma mul_exp_neg_mul_le {δ x : ℝ} (hδ : 0 < δ) :
    x * Real.exp (-(δ * x)) ≤ 1 / δ := by
  have h : (δ * x) * Real.exp (-(δ * x)) ≤ 1 := mul_exp_neg_le_one (δ * x)
  calc x * Real.exp (-(δ * x))
      = (1 / δ) * ((δ * x) * Real.exp (-(δ * x))) := by field_simp [hδ.ne']
    _ ≤ (1 / δ) * 1 := mul_le_mul_of_nonneg_left h (one_div_pos.mpr hδ).le
    _ = 1 / δ := mul_one _

private lemma setIntegral_Ioi_eq_shift (a : ℝ) (g : ℝ → ℝ) :
    ∫ x in Set.Ioi a, g x = ∫ u in Set.Ioi (0 : ℝ), g (u + a) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_add_right_eq_self (fun x ↦ (Set.Ioi a).indicator g x) a]
  congr 1; ext u
  by_cases hu : 0 < u
  · have hua : a < u + a := by linarith
    rw [Set.indicator_of_mem hua, Set.indicator_of_mem hu]
  · have hua : u + a ∉ Set.Ioi a := by
      simp only [Set.mem_Ioi, not_lt]
      linarith [not_lt.mp hu]
    rw [Set.indicator_of_notMem hua, Set.indicator_of_notMem hu]

private lemma tendsto_prod_shift_one {α : Type*} [TopologicalSpace α] {Q : ℕ → ℕ → α} {a : α}
    (h : Filter.Tendsto (fun p : ℕ × ℕ ↦ Q (p.1 + 1) (p.2 + 1))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 a)) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ Q p.1 p.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 a) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hcomp := h.comp ((hsub.comp tendsto_fst).prodMk (hsub.comp tendsto_snd))
  refine hcomp.congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with p hp
  rcases p with ⟨n, m⟩
  dsimp only [Function.comp_apply]
  rw [Nat.sub_add_cancel hp.1, Nat.sub_add_cancel hp.2]

section BoundaryCurves

/-- Lower `y`-boundary curve `τ(x) = (θP - 1 + √((θP + 1)² + 4 θP x)) / 2` separating the two
decoding-order regimes of `CR-SIC` above the PU SNR threshold `θP`. -/
@[nolint defsWithUnderscore]
def sicTau (θP x : ℝ) : ℝ :=
  (θP - 1 + √((θP + 1) ^ 2 + 4 * θP * x)) / 2

/-- Definitional unfolding lemma for `sicTau`. -/
lemma sicTau_def (θP x : ℝ) :
    sicTau θP x = (θP - 1 + √((θP + 1) ^ 2 + 4 * θP * x)) / 2 :=
  sicTau.eq_1 θP x

/-- Inverse boundary curve `Θ(y) = (1 + y) * (y / θP - 1)` expressing the minimum SU SNR `x` at
which decoding SU first outperforms decoding PU first for a given PU SNR `y > θP`. -/
@[nolint defsWithUnderscore]
def sicTheta (θP y : ℝ) : ℝ :=
  (1 + y) * (y / θP - 1)

/-- Definitional unfolding lemma for `sicTheta`. -/
lemma sicTheta_def (θP y : ℝ) :
    sicTheta θP y = (1 + y) * (y / θP - 1) :=
  sicTheta.eq_1 θP y

/-- Evaluation of `sicTau` at `x = 0` for `0 < θP`: `sicTau θP 0 = θP`. -/
@[simp]
lemma sicTau_zero {θP : ℝ} (hθP : 0 < θP) : sicTau θP 0 = θP := by
  rw [sicTau_def, mul_zero, add_zero, Real.sqrt_sq (by linarith)]
  ring

/-- Lower bound `θP ≤ sicTau θP x` for `0 < θP` and `0 ≤ x`. -/
lemma θP_le_sicTau {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) :
    θP ≤ sicTau θP x := by
  rw [sicTau_def]
  have hsq : (θP + 1) ^ 2 ≤ (θP + 1) ^ 2 + 4 * θP * x :=
    le_add_of_nonneg_right (by positivity)
  have hsqrt : θP + 1 ≤ √((θP + 1) ^ 2 + 4 * θP * x) := by
    calc θP + 1 = √((θP + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √((θP + 1) ^ 2 + 4 * θP * x) := Real.sqrt_le_sqrt hsq
  linarith

/-- Strict lower bound `θP < sicTau θP x` for `0 < θP` and `0 < x`. -/
lemma θP_lt_sicTau {θP x : ℝ} (hθP : 0 < θP) (hx : 0 < x) :
    θP < sicTau θP x := by
  rw [sicTau_def]
  have hsq : (θP + 1) ^ 2 < (θP + 1) ^ 2 + 4 * θP * x :=
    lt_add_of_pos_right _ (by positivity)
  have hsqrt : θP + 1 < √((θP + 1) ^ 2 + 4 * θP * x) := by
    calc θP + 1 = √((θP + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < √((θP + 1) ^ 2 + 4 * θP * x) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- Strict positivity `0 < sicTau θP x` for `0 < θP` and `0 ≤ x`. -/
lemma sicTau_pos {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) : 0 < sicTau θP x :=
  hθP.trans_le (θP_le_sicTau hθP hx)

/-- Square-root growth lower bound `√(θP * x) + (θP - 1) / 2 ≤ sicTau θP x` for `0 < θP` and
`0 ≤ x`. -/
lemma sqrt_add_le_sicTau {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) :
    √(θP * x) + (θP - 1) / 2 ≤ sicTau θP x := by
  rw [sicTau_def]
  have h0 : 0 ≤ θP * x := mul_nonneg hθP.le hx
  have hsq : (2 * √(θP * x)) ^ 2 ≤ (θP + 1) ^ 2 + 4 * θP * x := by
    calc (2 * √(θP * x)) ^ 2 = 4 * (√(θP * x)) ^ 2 := by ring
      _ = 4 * (θP * x) := by rw [Real.sq_sqrt h0]
      _ ≤ (θP + 1) ^ 2 + 4 * θP * x := by linarith [sq_nonneg (θP + 1)]
  have hsqrt : 2 * √(θP * x) ≤ √((θP + 1) ^ 2 + 4 * θP * x) := by
    calc 2 * √(θP * x) = √((2 * √(θP * x)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √((θP + 1) ^ 2 + 4 * θP * x) := Real.sqrt_le_sqrt hsq
  linarith

/-- Upper bound `sicTau θP x ≤ θP * (1 + x)` for `0 < θP` and `0 ≤ x`. -/
lemma sicTau_le_mul_one_add {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) :
    sicTau θP x ≤ θP * (1 + x) := by
  rw [sicTau_def]
  have hrhs : 0 ≤ θP + 1 + 2 * θP * x := by positivity
  have hsq : (θP + 1) ^ 2 + 4 * θP * x ≤ (θP + 1 + 2 * θP * x) ^ 2 := by
    have hdiff : (θP + 1 + 2 * θP * x) ^ 2 - ((θP + 1) ^ 2 + 4 * θP * x) =
        4 * θP ^ 2 * x * (1 + x) := by ring
    linarith [show 0 ≤ 4 * θP ^ 2 * x * (1 + x) by positivity]
  have hsqrt : √((θP + 1) ^ 2 + 4 * θP * x) ≤ θP + 1 + 2 * θP * x :=
    (Real.sqrt_le_iff.mpr ⟨hrhs, hsq⟩)
  linarith

/-- Strict upper bound `sicTau θP x < θP * (1 + x)` for `0 < θP` and `0 < x`. -/
lemma sicTau_lt_mul_one_add {θP x : ℝ} (hθP : 0 < θP) (hx : 0 < x) :
    sicTau θP x < θP * (1 + x) := by
  rw [sicTau_def]
  have hdisc : 0 ≤ (θP + 1) ^ 2 + 4 * θP * x := by positivity
  have hsq : (θP + 1) ^ 2 + 4 * θP * x < (θP + 1 + 2 * θP * x) ^ 2 := by
    have hdiff : (θP + 1 + 2 * θP * x) ^ 2 - ((θP + 1) ^ 2 + 4 * θP * x) =
        4 * θP ^ 2 * x * (1 + x) := by ring
    linarith [show 0 < 4 * θP ^ 2 * x * (1 + x) by positivity]
  have hsqrt : √((θP + 1) ^ 2 + 4 * θP * x) < θP + 1 + 2 * θP * x := by
    calc √((θP + 1) ^ 2 + 4 * θP * x)
        < √((θP + 1 + 2 * θP * x) ^ 2) := Real.sqrt_lt_sqrt hdisc hsq
      _ = θP + 1 + 2 * θP * x := Real.sqrt_sq (by positivity)
  linarith

/-- Quadratic root identity `sicTheta θP (sicTau θP x) = x` for `0 < θP` and `0 ≤ x`. -/
theorem sicTheta_sicTau {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) :
    sicTheta θP (sicTau θP x) = x := by
  rw [sicTheta_def, sicTau_def]
  set s := √((θP + 1) ^ 2 + 4 * θP * x)
  have hs2 : s ^ 2 = (θP + 1) ^ 2 + 4 * θP * x := Real.sq_sqrt (by positivity)
  have hmul : (1 + (θP - 1 + s) / 2) * ((θP - 1 + s) / 2 - θP) = θP * x := by
    linear_combination hs2 / 4
  calc (1 + (θP - 1 + s) / 2) * (((θP - 1 + s) / 2) / θP - 1)
      = (1 + (θP - 1 + s) / 2) * ((θP - 1 + s) / 2 - θP) / θP := by
          field_simp [hθP.ne']
    _ = θP * x / θP := by rw [hmul]
    _ = x := mul_div_cancel_left₀ x hθP.ne'

/-- Left-inverse identity `sicTau θP (sicTheta θP y) = y` for `0 < θP` and `θP ≤ y`. -/
theorem sicTau_sicTheta {θP y : ℝ} (hθP : 0 < θP) (hy : θP ≤ y) :
    sicTau θP (sicTheta θP y) = y := by
  rw [sicTau_def, sicTheta_def]
  have hdisc : (θP + 1) ^ 2 + 4 * θP * ((1 + y) * (y / θP - 1)) = (2 * y + 1 - θP) ^ 2 := by
    field_simp [hθP.ne']
    ring
  rw [hdisc, Real.sqrt_sq (by linarith)]
  ring

/-- Inverse characterization of the `CR-SIC` decoding-order boundary for `0 < θP`, `0 ≤ x`, and
`0 ≤ y`: `x / (1 + y) ≤ y / θP - 1 ↔ sicTau θP x ≤ y`. -/
theorem div_le_iff_sicTau_le {θP x y : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (1 + y) ≤ y / θP - 1 ↔ sicTau θP x ≤ y := by
  have hy1 : 0 < 1 + y := by linarith
  have hdisc_eq : (θP + 1) ^ 2 + 4 * (1 + y) * (y - θP) = (2 * y + 1 - θP) ^ 2 := by ring
  constructor
  · intro hle
    have h0 : 0 ≤ y / θP - 1 := (div_nonneg hx hy1.le).trans hle
    have hθy : θP ≤ y := (one_le_div hθP).mp (by linarith)
    have hmul1 : x ≤ (1 + y) * (y / θP - 1) := (div_le_iff₀' hy1).mp hle
    have hmul2 : θP * x ≤ (1 + y) * (y - θP) := by
      have h := mul_le_mul_of_nonneg_left hmul1 hθP.le
      have heq : θP * ((1 + y) * (y / θP - 1)) = (1 + y) * (y - θP) := by
        field_simp [hθP.ne']
      linarith
    have hsq : (θP + 1) ^ 2 + 4 * θP * x ≤ (2 * y + 1 - θP) ^ 2 := by linarith
    have hsqrt : √((θP + 1) ^ 2 + 4 * θP * x) ≤ 2 * y + 1 - θP :=
      Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
    rw [sicTau_def]
    linarith
  · intro hle
    have hθy : θP ≤ y := (θP_le_sicTau hθP hx).trans hle
    rw [sicTau_def] at hle
    have hsqrt : √((θP + 1) ^ 2 + 4 * θP * x) ≤ 2 * y + 1 - θP := by linarith
    have hsq : (θP + 1) ^ 2 + 4 * θP * x ≤ (2 * y + 1 - θP) ^ 2 := by
      calc (θP + 1) ^ 2 + 4 * θP * x
          = (√((θP + 1) ^ 2 + 4 * θP * x)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (2 * y + 1 - θP) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    have hmul2 : θP * x ≤ (1 + y) * (y - θP) := by linarith
    rw [div_le_iff₀ hy1]
    have hdiv : θP * x / θP ≤ (1 + y) * (y - θP) / θP :=
      div_le_div_of_nonneg_right hmul2 hθP.le
    rw [mul_div_cancel_left₀ x hθP.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hθP.ne']

/-- Strict inverse characterization of the `CR-SIC` decoding-order boundary for `0 < θP`, `0 ≤ x`,
and `0 ≤ y`: `y / θP - 1 < x / (1 + y) ↔ y < sicTau θP x`. -/
theorem lt_div_iff_lt_sicTau {θP x y : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y / θP - 1 < x / (1 + y) ↔ y < sicTau θP x := by
  rw [← not_le, div_le_iff_sicTau_le hθP hx hy, not_le]

/-- Exact slice identity for the `J₂` event of `CR-SIC`: for `0 < θP` and `0 ≤ x`, the vertical
slice `{y | θP ≤ y ∧ y < θP * (1 + x) ∧ x / (1 + y) ≤ y / θP - 1}` equals
`Set.Ico (sicTau θP x) (θP * (1 + x))`. -/
theorem sicJ2Slice_eq_Ico {θP x : ℝ} (hθP : 0 < θP) (hx : 0 ≤ x) :
    {y : ℝ | θP ≤ y ∧ y < θP * (1 + x) ∧ x / (1 + y) ≤ y / θP - 1} =
      Set.Ico (sicTau θP x) (θP * (1 + x)) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(div_le_iff_sicTau_le hθP hx (hθP.le.trans h1)).mp h3, h2⟩
  · rintro ⟨h1, h2⟩
    have hθy : θP ≤ y := (θP_le_sicTau hθP hx).trans h1
    exact ⟨hθy, h2, (div_le_iff_sicTau_le hθP hx (hθP.le.trans hθy)).mpr h1⟩

end BoundaryCurves

section SicJ2Analysis

/-- Exact closed-form inner `y`-integral `Ξ(x)` of `crSicJ2` over `[τ(x), θP(1 + x))`, retaining
the bandwidth factor `B` and written in terms of `Real.expIntegralE1`. -/
@[nolint defsWithUnderscore]
def xiExact (B θP rS rP x : ℝ) : ℝ :=
  -(B * rS * Real.exp (-(rS * x)) / Real.log 2) *
    (Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
      Real.log (θP / sicTau θP x) * Real.exp (-(rP * sicTau θP x)) -
      Real.expIntegralE1 (rP * sicTau θP x) +
      Real.expIntegralE1 (rP * θP * (x + 1)))

/-- Definitional unfolding lemma for `xiExact`. -/
lemma xiExact_def (B θP rS rP x : ℝ) :
    xiExact B θP rS rP x =
      -(B * rS * Real.exp (-(rS * x)) / Real.log 2) *
        (Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
          Real.log (θP / sicTau θP x) * Real.exp (-(rP * sicTau θP x)) -
          Real.expIntegralE1 (rP * sicTau θP x) +
          Real.expIntegralE1 (rP * θP * (x + 1))) :=
  xiExact.eq_1 B θP rS rP x

/-- Verbatim inner expression `Ξ(x)` printed in the source display (omitting the bandwidth factor
`B` and written in terms of `Real.cauchyExpIntegral`). -/
@[nolint defsWithUnderscore]
def xiPaper (θP rS rP x : ℝ) : ℝ :=
  -(rS * Real.exp (-(rS * x)) / Real.log 2) *
    (Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
      Real.log (θP / sicTau θP x) * Real.exp (-(rP * sicTau θP x)) +
      Real.cauchyExpIntegral (-(rP * sicTau θP x)) -
      Real.cauchyExpIntegral (-(rP * θP * (x + 1))))

/-- Definitional unfolding lemma for `xiPaper`. -/
lemma xiPaper_def (θP rS rP x : ℝ) :
    xiPaper θP rS rP x =
      -(rS * Real.exp (-(rS * x)) / Real.log 2) *
        (Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
          Real.log (θP / sicTau θP x) * Real.exp (-(rP * sicTau θP x)) +
          Real.cauchyExpIntegral (-(rP * sicTau θP x)) -
          Real.cauchyExpIntegral (-(rP * θP * (x + 1)))) :=
  xiPaper.eq_1 θP rS rP x

/-- Restoring the bandwidth factor `B` identifies `B * xiPaper θP rS rP x` with
`xiExact B θP rS rP x` for all `0 < θP`, `0 < rP`, and `0 ≤ x`. -/
theorem mul_xiPaper_eq_xiExact (B : ℝ) {θP : ℝ} (hθP : 0 < θP) (rS : ℝ) {rP x : ℝ}
    (hrP : 0 < rP) (hx : 0 ≤ x) :
    B * xiPaper θP rS rP x = xiExact B θP rS rP x := by
  have hτ : 0 < rP * sicTau θP x := mul_pos hrP (sicTau_pos hθP hx)
  have hb : 0 < rP * θP * (x + 1) := mul_pos (mul_pos hrP hθP) (by linarith)
  rw [xiPaper_def, xiExact_def, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hτ,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hb]
  ring

/-- Exact evaluation of the inner `J₂` slice integral over `[sicTau θP x, θP * (1 + x))` to
`xiExact B θP rS rP x` for `0 < θP`, `0 < rP`, and `0 ≤ x`. -/
theorem integral_sicJ2Slice_eq_xiExact (B : ℝ) {θP : ℝ} (hθP : 0 < θP) (rS : ℝ) {rP x : ℝ}
    (hrP : 0 < rP) (hx : 0 ≤ x) :
    (∫ y in Set.Ico (sicTau θP x) (θP * (1 + x)),
        B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y) =
      xiExact B θP rS rP x := by
  set a := sicTau θP x
  set b := θP * (1 + x)
  have hab : a ≤ b := sicTau_le_mul_one_add hθP hx
  have ha_pos : 0 < a := sicTau_pos hθP hx
  let c : ℝ := -(B * rS * Real.exp (-(rS * x)) / Real.log 2)
  let G : ℝ → ℝ := fun y ↦
    c * (Real.log (y / θP) * Real.exp (-(rP * y)) + Real.expIntegralE1 (rP * y))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt G (B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y) y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy_pos : 0 < y := ha_pos.trans_le hy.1
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (u / θP)) ((1 / θP) / (y / θP)) y :=
      ((hasDerivAt_id y).div_const θP).log (div_pos hy_pos hθP).ne'
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(rP * u)))
        (Real.exp (-(rP * y)) * -(rP * 1)) y :=
      (((hasDerivAt_id y).const_mul rP).neg).exp
    have hd_e1 : HasDerivAt (fun u : ℝ ↦ Real.expIntegralE1 (rP * u))
        ((-Real.exp (-(rP * y)) / (rP * y)) * (rP * 1)) y :=
      (Real.hasDerivAt_expIntegralE1 (mul_pos hrP hy_pos)).comp y
        ((hasDerivAt_id y).const_mul rP)
    refine (((hd_log.mul hd_exp).add hd_e1).const_mul c).congr_deriv ?_
    rw [Real.logb, jointSnrDensity_def]
    dsimp only [c]
    field_simp [hy_pos.ne', hθP.ne', hrP.ne', hlog2]
    ring
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hcont_log : ContinuousOn (fun y : ℝ ↦ Real.log (y / θP)) (Set.Icc a b) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const θP) fun y hy ↦
        (div_pos (ha_pos.trans_le hy.1) hθP).ne'
    have hcont_dens : ContinuousOn (fun y : ℝ ↦ jointSnrDensity rS rP x y) (Set.Icc a b) := by
      simp_rw [jointSnrDensity_def]
      fun_prop
    have hrew : (fun y : ℝ ↦ B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y) =
        fun y : ℝ ↦ B * (Real.log (y / θP) / Real.log 2) * jointSnrDensity rS rP x y := by
      ext y; rw [Real.logb]
    rw [hrew]
    exact (continuousOn_const.mul (hcont_log.div_const _)).mul hcont_dens
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hb_div : b / θP = x + 1 := by
    dsimp only [b]
    rw [mul_div_cancel_left₀ _ hθP.ne', add_comm]
  have ha_log : Real.log (a / θP) = -Real.log (θP / a) := by
    rw [← Real.log_inv, inv_div]
  have hb_arg : rP * b = rP * θP * (x + 1) := by dsimp only [b]; ring
  dsimp only [G, c]
  rw [xiExact_def, hb_div, ha_log, hb_arg]
  ring

/-- Nonnegativity `0 ≤ xiExact B θP rS rP x` for `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`, and
`0 ≤ x`. -/
lemma xiExact_nonneg {B θP rS rP x : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) (hx : 0 ≤ x) :
    0 ≤ xiExact B θP rS rP x := by
  rw [← integral_sicJ2Slice_eq_xiExact B hθP rS hrP hx]
  refine setIntegral_nonneg measurableSet_Ico fun y hy ↦ ?_
  have hθy : θP ≤ y := (θP_le_sicTau hθP hx).trans hy.1
  exact mul_nonneg
    (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) ((one_le_div hθP).mpr hθy)))
    (jointSnrDensity_nonneg hrS hrP x y)

/-- Strict positivity `0 < xiExact B θP rS rP x` whenever `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`,
and `0 < x`. -/
lemma xiExact_pos {B θP rS rP x : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) (hx : 0 < x) :
    0 < xiExact B θP rS rP x := by
  rw [← integral_sicJ2Slice_eq_xiExact B hθP rS hrP hx.le]
  set a := sicTau θP x
  set b := θP * (1 + x)
  have hθa : θP < a := θP_lt_sicTau hθP hx
  have hab : a < b := sicTau_lt_mul_one_add hθP hx
  have ha_pos : 0 < a := hθP.trans hθa
  set c := B * Real.logb 2 (a / θP) * jointSnrDensity rS rP x b
  have hc_pos : 0 < c := by
    refine mul_pos (mul_pos hB ?_) (jointSnrDensity_pos hrS hrP x b)
    exact Real.logb_pos (by norm_num) ((one_lt_div hθP).mpr hθa)
  have hint : IntegrableOn
      (fun y : ℝ ↦ B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y) (Set.Ico a b) := by
    have hcont : ContinuousOn
        (fun y : ℝ ↦ B * (Real.log (y / θP) / Real.log 2) * jointSnrDensity rS rP x y)
        (Set.Icc a b) := by
      have h1 : ContinuousOn (fun y : ℝ ↦ Real.log (y / θP)) (Set.Icc a b) :=
        Real.continuousOn_log.comp (continuousOn_id.div_const θP) fun y hy ↦
          (div_pos (ha_pos.trans_le hy.1) hθP).ne'
      have h2 : ContinuousOn (fun y : ℝ ↦ jointSnrDensity rS rP x y) (Set.Icc a b) := by
        simp_rw [jointSnrDensity_def]; fun_prop
      exact (continuousOn_const.mul (h1.div_const _)).mul h2
    have hIcc : IntegrableOn
        (fun y : ℝ ↦ B * (Real.log (y / θP) / Real.log 2) * jointSnrDensity rS rP x y)
        (Set.Ico a b) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    exact hIcc.congr_fun (fun y _ ↦ by dsimp only; rw [Real.logb]) measurableSet_Ico
  have hmono : ∫ _ in Set.Ico a b, c ≤
      ∫ y in Set.Ico a b, B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne)) hint
      measurableSet_Ico fun y hy ↦ ?_
    have hlog_le : Real.logb 2 (a / θP) ≤ Real.logb 2 (y / θP) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos ha_pos hθP)
        (div_le_div_of_nonneg_right hy.1 hθP.le)
    have hdens_le : jointSnrDensity rS rP x b ≤ jointSnrDensity rS rP x y := by
      rw [jointSnrDensity_def, jointSnrDensity_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith [hy.2])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hB.le) hdens_le
      (jointSnrDensity_nonneg hrS hrP x b)
      (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) ((one_le_div hθP).mpr (hθa.le.trans hy.1))))
  have hconst : ∫ _ in Set.Ico a b, c = (b - a) * c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  linarith [mul_pos (sub_pos.mpr hab) hc_pos]

/-- Whenever `B ≠ 1` and `0 < x`, the unscaled printed expression `xiPaper θP rS rP x` differs
strictly from the exact inner integral `xiExact B θP rS rP x`. -/
theorem xiPaper_ne_xiExact_of_ne_one {B θP rS rP x : ℝ} (hB : 0 < B) (hB1 : B ≠ 1)
    (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) (hx : 0 < x) :
    xiPaper θP rS rP x ≠ xiExact B θP rS rP x := by
  intro heq
  have hmul := mul_xiPaper_eq_xiExact B hθP rS hrP hx.le
  rw [heq] at hmul
  have hpos := xiExact_pos hB hθP hrS hrP hx
  have hsub : (B - 1) * xiExact B θP rS rP x = 0 := by linarith
  exact (sub_ne_zero.mpr hB1) ((mul_eq_zero.mp hsub).resolve_right hpos.ne')

/-- Reduction of `crSicJ2` to the 1D semi-infinite integral of `xiExact` over `(0, ∞)`. -/
theorem crSicJ2_eq_integral_xiExact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ2 B θP rS rP = ∫ x in Set.Ioi (0 : ℝ), xiExact B θP rS rP x := by
  rw [crSicJ2_eq_Ioi hB hθP hrS hrP]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [sicJ2Slice_eq_Ico hθP hx.le, integral_sicJ2Slice_eq_xiExact B hθP rS hrP hx.le]

/-- Continuity of `x ↦ xiExact B θP rS rP x` on `[0, ∞)` for `0 < θP` and `0 < rP`. -/
lemma continuousOn_xiExact (B : ℝ) {θP : ℝ} (hθP : 0 < θP) (rS : ℝ) {rP : ℝ} (hrP : 0 < rP) :
    ContinuousOn (xiExact B θP rS rP) (Set.Ici 0) := by
  have hcont_τ : Continuous (fun x : ℝ ↦ sicTau θP x) := by
    simp_rw [sicTau_def]; fun_prop
  have hcont_e1 : ContinuousOn Real.expIntegralE1 (Set.Ioi 0) :=
    fun u (hu : 0 < u) ↦ (Real.hasDerivAt_expIntegralE1 hu).continuousAt.continuousWithinAt
  have hcont_log1 : ContinuousOn (fun x : ℝ ↦ Real.log (x + 1)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      have hx0 : 0 ≤ x := hx
      exact (by linarith : x + 1 ≠ 0)
  have hcont_log2 : ContinuousOn (fun x : ℝ ↦ Real.log (θP / sicTau θP x)) (Set.Ici 0) :=
    Real.continuousOn_log.comp
      (continuousOn_const.div hcont_τ.continuousOn fun x (hx : 0 ≤ x) ↦
        (sicTau_pos hθP hx).ne')
      fun x (hx : 0 ≤ x) ↦ (div_pos hθP (sicTau_pos hθP hx)).ne'
  have hcont_e1_τ : ContinuousOn (fun x : ℝ ↦ Real.expIntegralE1 (rP * sicTau θP x))
      (Set.Ici 0) :=
    hcont_e1.comp (continuousOn_const.mul hcont_τ.continuousOn) fun x (hx : 0 ≤ x) ↦
      mul_pos hrP (sicTau_pos hθP hx)
  have hcont_e1_b : ContinuousOn (fun x : ℝ ↦ Real.expIntegralE1 (rP * θP * (x + 1)))
      (Set.Ici 0) :=
    hcont_e1.comp (continuousOn_const.mul (continuousOn_id.add continuousOn_const))
      fun x (hx : 0 ≤ x) ↦ mul_pos (mul_pos hrP hθP) (by linarith)
  change ContinuousOn (fun x : ℝ ↦ xiExact B θP rS rP x) (Set.Ici 0)
  simp_rw [xiExact_def]
  have hpref : ContinuousOn (fun x : ℝ ↦ -(B * rS * Real.exp (-(rS * x)) / Real.log 2))
      (Set.Ici 0) := by fun_prop
  have hexp1 : ContinuousOn (fun x : ℝ ↦ Real.exp (-(rP * θP * (x + 1)))) (Set.Ici 0) := by
    fun_prop
  have hexp2 : ContinuousOn (fun x : ℝ ↦ Real.exp (-(rP * sicTau θP x))) (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul hcont_τ))).continuousOn
  exact hpref.mul ((((hcont_log1.mul hexp1).add (hcont_log2.mul hexp2)).sub hcont_e1_τ).add
    hcont_e1_b)

/-- Uniform bound on `|exp (rS * x) * xiExact B θP rS rP x|` over `x ∈ [0, ∞)` for `0 < B`,
`0 < θP`, `0 < rS`, and `0 < rP`. -/
lemma exp_mul_xiExact_le {B θP rS rP x : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) (hx : 0 ≤ x) :
    |Real.exp (rS * x) * xiExact B θP rS rP x| ≤
      (B * rS / Real.log 2) * (2 / (rP * θP)) := by
  have hnonneg : 0 ≤ Real.exp (rS * x) * xiExact B θP rS rP x :=
    mul_nonneg (Real.exp_nonneg _) (xiExact_nonneg hB hθP hrS hrP hx)
  rw [abs_of_nonneg hnonneg, xiExact_def]
  set t := sicTau θP x
  have hθt : θP ≤ t := θP_le_sicTau hθP hx
  have ht_pos : 0 < t := hθP.trans_le hθt
  have hpref : Real.exp (rS * x) * (-(B * rS * Real.exp (-(rS * x)) / Real.log 2)) =
      -(B * rS / Real.log 2) := by
    calc Real.exp (rS * x) * (-(B * rS * Real.exp (-(rS * x)) / Real.log 2))
        = -(B * rS / Real.log 2) * (Real.exp (rS * x) * Real.exp (-(rS * x))) := by ring
      _ = -(B * rS / Real.log 2) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrew : Real.exp (rS * x) * (-(B * rS * Real.exp (-(rS * x)) / Real.log 2) *
      (Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
        Real.log (θP / t) * Real.exp (-(rP * t)) -
        Real.expIntegralE1 (rP * t) + Real.expIntegralE1 (rP * θP * (x + 1)))) =
      (B * rS / Real.log 2) * (-Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) +
        Real.log (t / θP) * Real.exp (-(rP * t)) +
        Real.expIntegralE1 (rP * t) - Real.expIntegralE1 (rP * θP * (x + 1))) := by
    have hlog_inv : Real.log (θP / t) = -Real.log (t / θP) := by
      rw [← Real.log_inv, inv_div]
    rw [← mul_assoc, hpref, hlog_inv]
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_pos hB hrS).le (Real.log_pos (by norm_num)).le)
  have ht1 : -Real.log (x + 1) * Real.exp (-(rP * θP * (x + 1))) ≤ 0 := by
    have hlog_nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    nlinarith [Real.exp_nonneg (-(rP * θP * (x + 1)))]
  have ht2 : Real.log (t / θP) * Real.exp (-(rP * t)) ≤ 1 / (rP * θP) := by
    have hlog_le : Real.log (t / θP) ≤ t / θP := by
      linarith [Real.log_le_sub_one_of_pos (div_pos ht_pos hθP)]
    calc Real.log (t / θP) * Real.exp (-(rP * t))
        ≤ (t / θP) * Real.exp (-(rP * t)) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.exp_nonneg _)
      _ = (1 / θP) * (t * Real.exp (-(rP * t))) := by ring
      _ ≤ (1 / θP) * (1 / rP) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_mul_le hrP) (one_div_pos.mpr hθP).le
      _ = 1 / (rP * θP) := by rw [one_div_mul_one_div, mul_comm]
  have ht3 : Real.expIntegralE1 (rP * t) ≤ 1 / (rP * θP) := by
    calc Real.expIntegralE1 (rP * t)
        ≤ Real.exp (-(rP * t)) / (rP * t) :=
          Real.expIntegralE1_le_exp_neg_div (mul_pos hrP ht_pos)
      _ ≤ 1 / (rP * t) := div_le_div_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith)) (mul_pos hrP ht_pos).le
      _ ≤ 1 / (rP * θP) := one_div_le_one_div_of_le (mul_pos hrP hθP)
          (mul_le_mul_of_nonneg_left hθt hrP.le)
  have ht4 : 0 ≤ Real.expIntegralE1 (rP * θP * (x + 1)) :=
    (Real.expIntegralE1_pos (mul_pos (mul_pos hrP hθP) (by linarith))).le
  have htwo : 1 / (rP * θP) + 1 / (rP * θP) = 2 / (rP * θP) := by ring
  linarith

/-- Unscaled `n`-point Gauss–Laguerre quadrature approximation `∑ i, ℬ_i * Ξ(μ_i)` for `crSicJ2`. -/
@[nolint defsWithUnderscore]
def crSicJ2Quad (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n (xiExact B θP rS rP)

/-- Definitional unfolding lemma for `crSicJ2Quad`. -/
lemma crSicJ2Quad_def (n : ℕ) (B θP rS rP : ℝ) :
    crSicJ2Quad n B θP rS rP =
      Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n (xiExact B θP rS rP) :=
  crSicJ2Quad.eq_1 n B θP rS rP

/-- Rate-scaled `n`-point Gauss–Laguerre quadrature approximation for `crSicJ2` (substituting
`x = u / rS`), valid for every `0 < rS`. -/
@[nolint defsWithUnderscore]
def crSicJ2ScaledQuad (n : ℕ) (B θP rS rP : ℝ) : ℝ :=
  Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
    (fun u ↦ (1 / rS) * xiExact B θP rS rP (u / rS))

/-- Definitional unfolding lemma for `crSicJ2ScaledQuad`. -/
lemma crSicJ2ScaledQuad_def (n : ℕ) (B θP rS rP : ℝ) :
    crSicJ2ScaledQuad n B θP rS rP =
      Quadrature.gaussLaguerreExpQuad 0 (neg_lt_zero.mpr one_pos) n
        (fun u ↦ (1 / rS) * xiExact B θP rS rP (u / rS)) :=
  crSicJ2ScaledQuad.eq_1 n B θP rS rP

/-- **Convergence of unscaled 1D Gauss–Laguerre quadrature for `crSicJ2`**: when `0 < B`, `0 < θP`,
`0 < rS`, and `0 < rP`, `crSicJ2Quad n B θP rS rP → crSicJ2 B θP rS rP` as `n → ∞`. -/
theorem tendsto_crSicJ2Quad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Filter.Tendsto (fun n : ℕ ↦ crSicJ2Quad n B θP rS rP) Filter.atTop
      (𝓝 (crSicJ2 B θP rS rP)) := by
  rw [crSicJ2_eq_integral_xiExact hB hθP hrS hrP]
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  have ht := Quadrature.tendsto_gaussLaguerreExpQuad_of_continuousOn_of_exp_mul_le hrS
    (continuousOn_xiExact B hθP rS hrP)
    ⟨(B * rS / Real.log 2) * (2 / (rP * θP)),
      fun x hx ↦ exp_mul_xiExact_le hB hθP hrS hrP hx⟩
  exact ht.congr fun n ↦ (crSicJ2Quad_def (n + 1) B θP rS rP).symm

/-- **Convergence of rate-scaled 1D Gauss–Laguerre quadrature for `crSicJ2`**: for all `0 < B`,
`0 < θP`, `0 < rS`, and `0 < rP`, `crSicJ2ScaledQuad n B θP rS rP → crSicJ2 B θP rS rP` as
`n → ∞`. -/
theorem tendsto_crSicJ2ScaledQuad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Filter.Tendsto (fun n : ℕ ↦ crSicJ2ScaledQuad n B θP rS rP) Filter.atTop
      (𝓝 (crSicJ2 B θP rS rP)) := by
  rw [crSicJ2_eq_integral_xiExact hB hθP hrS hrP]
  refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
  have ht := Quadrature.tendsto_gaussLaguerreExpQuad_scaled_of_continuousOn hrS
    (continuousOn_xiExact B hθP rS hrP)
    ⟨(B * rS / Real.log 2) * (2 / (rP * θP)),
      fun x hx ↦ exp_mul_xiExact_le hB hθP hrS hrP hx⟩
  exact ht.congr fun n ↦ (crSicJ2ScaledQuad_def (n + 1) B θP rS rP).symm

end SicJ2Analysis

section SicJ3Analysis

/-- Two-variable integrand `Ψ(x, y) = B * log₂(1 + x / (1 + y)) * g(x, y)` of the third `CR-SIC`
event integral `crSicJ3`. -/
@[nolint defsWithUnderscore]
def sicPsi (B rS rP x y : ℝ) : ℝ :=
  B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y

/-- Definitional unfolding lemma for `sicPsi`. -/
lemma sicPsi_def (B rS rP x y : ℝ) :
    sicPsi B rS rP x y = B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y :=
  sicPsi.eq_1 B rS rP x y

/-- Iterated integral representation of `crSicJ3` over `y ∈ (θP, ∞)` and `x ∈ (sicTheta θP y, ∞)`
against `sicPsi`. -/
theorem crSicJ3_eq_iterated_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ3 B θP rS rP =
      ∫ y in Set.Ioi θP, ∫ x in Set.Ioi (sicTheta θP y), sicPsi B rS rP x y := by
  rw [crSicJ3_eq_Ioi_yx hB hθP hrS hrP]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [← sicTheta_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (sicPsi_def B rS rP x y).symm

/-- Shifted `(v, u)` double integral representation of `crSicJ3` on `(0, ∞)²` under the translation
`y = v + θP`, `x = u + Θ(v + θP)`. -/
theorem crSicJ3_eq_shifted_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ3 B θP rS rP =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
        sicPsi B rS rP (u + sicTheta θP (v + θP)) (v + θP) := by
  rw [crSicJ3_eq_iterated_Ioi hB hθP hrS hrP, setIntegral_Ioi_eq_shift θP]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  exact setIntegral_Ioi_eq_shift (sicTheta θP (v + θP))
    (fun x ↦ sicPsi B rS rP x (v + θP))

private lemma continuousOn_shifted_sicPsi (B : ℝ) {θP : ℝ} (hθP : 0 < θP) (rS rP : ℝ) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ sicPsi B rS rP (p.1 + sicTheta θP (p.2 + θP)) (p.2 + θP))
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have hθ_cont : Continuous (fun v : ℝ ↦ sicTheta θP (v + θP)) := by
    simp_rw [sicTheta_def]; fun_prop
  have hx_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 + sicTheta θP (p.2 + θP)) :=
    continuous_fst.add (hθ_cont.comp continuous_snd)
  have hy_cont : Continuous (fun p : ℝ × ℝ ↦ p.2 + θP) :=
    continuous_snd.add continuous_const
  have harg_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ 1 + (p.1 + sicTheta θP (p.2 + θP)) / (1 + (p.2 + θP)))
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    continuousOn_const.add
      (hx_cont.continuousOn.div (continuousOn_const.add hy_cont.continuousOn) fun p hp ↦ by
        have hp2 : 0 ≤ p.2 := hp.2
        exact (by linarith : 1 + (p.2 + θP) ≠ 0))
  have hlog_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.log (1 + (p.1 + sicTheta θP (p.2 + θP)) / (1 + (p.2 + θP))))
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    Real.continuousOn_log.comp harg_cont fun p hp ↦ by
      have hp1 : 0 ≤ p.1 := hp.1
      have hp2 : 0 ≤ p.2 := hp.2
      have hθv : 0 ≤ sicTheta θP (p.2 + θP) := by
        rw [sicTheta_def]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr ((one_le_div hθP).mpr (by linarith)))
      have hdiv_nn : 0 ≤ (p.1 + sicTheta θP (p.2 + θP)) / (1 + (p.2 + θP)) :=
        div_nonneg (add_nonneg hp1 hθv) (by linarith)
      exact (by linarith : 1 + (p.1 + sicTheta θP (p.2 + θP)) / (1 + (p.2 + θP)) ≠ 0)
  have hdens_cont : Continuous
      (fun p : ℝ × ℝ ↦ jointSnrDensity rS rP (p.1 + sicTheta θP (p.2 + θP)) (p.2 + θP)) := by
    simp_rw [jointSnrDensity_def]
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_const.mul hx_cont)))).mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul hy_cont)))
  have hrew : (fun p : ℝ × ℝ ↦ sicPsi B rS rP (p.1 + sicTheta θP (p.2 + θP)) (p.2 + θP)) =
      fun p : ℝ × ℝ ↦ B * (Real.log
        (1 + (p.1 + sicTheta θP (p.2 + θP)) / (1 + (p.2 + θP))) / Real.log 2) *
        jointSnrDensity rS rP (p.1 + sicTheta θP (p.2 + θP)) (p.2 + θP) := by
    ext p; rw [sicPsi_def, Real.logb]
  rw [hrew]
  exact (continuousOn_const.mul (hlog_cont.div_const _)).mul hdens_cont.continuousOn

private lemma exp_mul_shifted_sicPsi_le {B θP rS rP r₁ r₂ u v : ℝ}
    (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP)
    (hr₁ : r₁ < rS) (hr₂ : r₂ < rP + rS * (1 + θP) / θP)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (r₁ * u + r₂ * v) *
        sicPsi B rS rP (u + sicTheta θP (v + θP)) (v + θP)| ≤
      (B / Real.log 2) * rS * rP *
        (1 / (rS - r₁) + 1 / (θP * (rP + rS * (1 + θP) / θP - r₂))) := by
  set x := u + sicTheta θP (v + θP)
  set y := v + θP
  have hθ_eq : sicTheta θP (v + θP) = (1 + v + θP) * (v / θP) := by
    rw [sicTheta_def]
    have hdiv : (v + θP) / θP - 1 = v / θP := by field_simp [hθP.ne']; ring
    rw [hdiv]
    ring
  have hθ_ge : (1 + θP) / θP * v ≤ sicTheta θP (v + θP) := by
    rw [hθ_eq]
    have hdiff : (1 + v + θP) * (v / θP) - (1 + θP) / θP * v = v ^ 2 / θP := by ring
    linarith [div_nonneg (sq_nonneg v) hθP.le]
  have hx_nn : 0 ≤ x := by
    have h0 : 0 ≤ (1 + θP) / θP * v :=
      mul_nonneg (div_nonneg (by linarith) hθP.le) hv
    dsimp only [x]
    linarith [hθ_ge]
  have hy1 : 1 ≤ 1 + y := by dsimp only [y]; linarith
  have hdiv_nn : 0 ≤ x / (1 + y) := div_nonneg hx_nn (by linarith)
  have hdiv_le : x / (1 + y) ≤ u + v / θP := by
    have hrew : x / (1 + y) = u / (1 + v + θP) + v / θP := by
      dsimp only [x, y]
      rw [hθ_eq, show 1 + (v + θP) = 1 + v + θP by ring]
      field_simp [(by linarith : (0 : ℝ) < 1 + v + θP).ne']
    rw [hrew]
    linarith [div_le_self hu (show 1 ≤ 1 + v + θP by linarith)]
  have hpsi_nn : 0 ≤ sicPsi B rS rP x y := by
    rw [sicPsi_def]
    exact mul_nonneg
      (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith)))
      (jointSnrDensity_nonneg hrS hrP x y)
  have hpsi_le : B * Real.logb 2 (1 + x / (1 + y)) ≤ (B / Real.log 2) * (u + v / θP) :=
    (mul_logb_one_add_le hB.le hdiv_nn).trans
      (mul_le_mul_of_nonneg_left hdiv_le (div_nonneg hB.le (Real.log_pos (by norm_num)).le))
  set δ₁ := rS - r₁
  set δ₂ := rP + rS * (1 + θP) / θP - r₂
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hr₁
  have hδ₂ : 0 < δ₂ := sub_pos.mpr hr₂
  have hexp_le : Real.exp (r₁ * u + r₂ * v) *
        (Real.exp (-(rS * x)) * Real.exp (-(rP * y))) ≤
      Real.exp (-(δ₁ * u)) * Real.exp (-(δ₂ * v)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hrx : rS * ((1 + θP) / θP * v) ≤ rS * sicTheta θP (v + θP) :=
      mul_le_mul_of_nonneg_left hθ_ge hrS.le
    have hrx' : rS * (1 + θP) / θP * v = rS * ((1 + θP) / θP * v) := by ring
    have hry : 0 ≤ rP * θP := mul_nonneg hrP.le hθP.le
    dsimp only [x, y, δ₁, δ₂]
    linarith
  rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hpsi_nn), sicPsi_def, jointSnrDensity_def]
  calc Real.exp (r₁ * u + r₂ * v) *
        (B * Real.logb 2 (1 + x / (1 + y)) *
          (rS * rP * Real.exp (-(rS * x)) * Real.exp (-(rP * y))))
      = B * Real.logb 2 (1 + x / (1 + y)) * (rS * rP) *
          (Real.exp (r₁ * u + r₂ * v) * (Real.exp (-(rS * x)) * Real.exp (-(rP * y)))) := by
        ring
    _ ≤ ((B / Real.log 2) * (u + v / θP)) * (rS * rP) *
          (Real.exp (-(δ₁ * u)) * Real.exp (-(δ₂ * v))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpsi_le (by positivity)) hexp_le
          (by positivity) ?_
        exact mul_nonneg (mul_nonneg (div_nonneg hB.le (Real.log_pos (by norm_num)).le)
          (add_nonneg hu (div_nonneg hv hθP.le))) (by positivity)
    _ = (B / Real.log 2) * rS * rP *
          ((u * Real.exp (-(δ₁ * u))) * Real.exp (-(δ₂ * v)) +
            (1 / θP) * (v * Real.exp (-(δ₂ * v))) * Real.exp (-(δ₁ * u))) := by ring
    _ ≤ (B / Real.log 2) * rS * rP * (1 / δ₁ + 1 / (θP * δ₂)) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (div_nonneg hB.le (Real.log_pos (by norm_num)).le) hrS.le)
            hrP.le)
        have h1 : (u * Real.exp (-(δ₁ * u))) * Real.exp (-(δ₂ * v)) ≤ 1 / δ₁ := by
          calc (u * Real.exp (-(δ₁ * u))) * Real.exp (-(δ₂ * v))
              ≤ (1 / δ₁) * 1 := mul_le_mul (mul_exp_neg_mul_le hδ₁)
                (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_nonneg _)
                (one_div_pos.mpr hδ₁).le
            _ = 1 / δ₁ := mul_one _
        have h2 : (1 / θP) * (v * Real.exp (-(δ₂ * v))) * Real.exp (-(δ₁ * u)) ≤
            1 / (θP * δ₂) := by
          calc (1 / θP) * (v * Real.exp (-(δ₂ * v))) * Real.exp (-(δ₁ * u))
              ≤ (1 / θP) * (1 / δ₂) * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left (mul_exp_neg_mul_le hδ₂) (one_div_pos.mpr hθP).le)
                (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_nonneg _)
                (mul_pos (one_div_pos.mpr hθP) (one_div_pos.mpr hδ₂)).le
            _ = 1 / (θP * δ₂) := by rw [mul_one, one_div_mul_one_div]
        linarith

/-- Fubini interchange for `crSicJ3` on `(0, ∞)²`, matching the `(u, v)` integration order of
2D product Gauss–Laguerre quadrature. -/
theorem crSicJ3_eq_shifted_Ioi_uv {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ3 B θP rS rP =
      ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
        sicPsi B rS rP (u + sicTheta θP (v + θP)) (v + θP) := by
  rw [crSicJ3_eq_shifted_Ioi hB hθP hrS hrP]
  let F : ℝ → ℝ → ℝ := fun u v ↦ sicPsi B rS rP (u + sicTheta θP (v + θP)) (v + θP)
  set r₁ := rS / 2
  set r₂ := rP
  have hr₁ : 0 < r₁ := half_pos hrS
  have hr₁S : r₁ < rS := half_lt_self hrS
  have hr₂_lt : r₂ < rP + rS * (1 + θP) / θP :=
    lt_add_of_pos_right rP (div_pos (mul_pos hrS (by linarith)) hθP)
  set C := (B / Real.log 2) * rS * rP *
    (1 / (rS - r₁) + 1 / (θP * (rP + rS * (1 + θP) / θP - r₂)))
  let μIoi : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_u : Integrable (fun u : ℝ ↦ C * Real.exp (-r₁ * u)) μIoi :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr₁) 0).const_mul C
  have hint_v : Integrable (fun v : ℝ ↦ Real.exp (-r₂ * v)) μIoi :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrP) 0
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (C * Real.exp (-r₁ * p.1)) * Real.exp (-r₂ * p.2))
      (μIoi.prod μIoi) :=
    hint_u.mul_prod hint_v
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2) (μIoi.prod μIoi) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_shifted_sicPsi B hθP rS rP).mono
      (Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioi_subset_Ici_self)).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2) (μIoi.prod μIoi) := by
    refine hdom.mono' hF_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hbd := exp_mul_shifted_sicPsi_le hB hθP hrS hrP hr₁S hr₂_lt hp1.le hp2.le
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hbd
    rw [Real.norm_eq_abs]
    calc |F p.1 p.2|
        = (Real.exp (r₁ * p.1 + r₂ * p.2) * |F p.1 p.2|) *
            Real.exp (-(r₁ * p.1 + r₂ * p.2)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ C * Real.exp (-(r₁ * p.1 + r₂ * p.2)) :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_nonneg _)
      _ = C * Real.exp (-r₁ * p.1) * Real.exp (-r₂ * p.2) := by
          rw [show -(r₁ * p.1 + r₂ * p.2) = -r₁ * p.1 + -r₂ * p.2 by ring, Real.exp_add]
          ring
  exact (MeasureTheory.integral_integral_swap hF_int).symm

/-- Unscaled `n × m` product Gauss–Laguerre quadrature approximation
`∑ i, ∑ j, 𝒞_i 𝒟_j Ψ(μ_i + Θ(μ_j + θP), μ_j + θP)` for `crSicJ3`. -/
@[nolint defsWithUnderscore]
def crSicJ3Quad (n m : ℕ) (B θP rS rP : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
      Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) m j *
      sicPsi B rS rP
        (Quadrature.gaussLaguerreNode 0 n i +
          sicTheta θP (Quadrature.gaussLaguerreNode 0 m j + θP))
        (Quadrature.gaussLaguerreNode 0 m j + θP)

/-- Definitional unfolding lemma for `crSicJ3Quad`. -/
lemma crSicJ3Quad_def (n m : ℕ) (B θP rS rP : ℝ) :
    crSicJ3Quad n m B θP rS rP =
      ∑ i : Fin n, ∑ j : Fin m,
        Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) m j *
          sicPsi B rS rP
            (Quadrature.gaussLaguerreNode 0 n i +
              sicTheta θP (Quadrature.gaussLaguerreNode 0 m j + θP))
            (Quadrature.gaussLaguerreNode 0 m j + θP) :=
  crSicJ3Quad.eq_1 n m B θP rS rP

/-- Rate-scaled `n × m` product Gauss–Laguerre quadrature approximation for `crSicJ3` with scaling
rates `r₁, r₂ > 0`. -/
@[nolint defsWithUnderscore]
def crSicJ3ScaledQuad (r₁ r₂ : ℝ) (n m : ℕ) (B θP rS rP : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
      Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) m j *
      ((1 / r₁) * (1 / r₂) *
        sicPsi B rS rP
          (Quadrature.gaussLaguerreNode 0 n i / r₁ +
            sicTheta θP (Quadrature.gaussLaguerreNode 0 m j / r₂ + θP))
          (Quadrature.gaussLaguerreNode 0 m j / r₂ + θP))

/-- Definitional unfolding lemma for `crSicJ3ScaledQuad`. -/
lemma crSicJ3ScaledQuad_def (r₁ r₂ : ℝ) (n m : ℕ) (B θP rS rP : ℝ) :
    crSicJ3ScaledQuad r₁ r₂ n m B θP rS rP =
      ∑ i : Fin n, ∑ j : Fin m,
        Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) n i *
          Quadrature.gaussLaguerreExpWeight 0 (neg_lt_zero.mpr one_pos) m j *
          ((1 / r₁) * (1 / r₂) *
            sicPsi B rS rP
              (Quadrature.gaussLaguerreNode 0 n i / r₁ +
                sicTheta θP (Quadrature.gaussLaguerreNode 0 m j / r₂ + θP))
              (Quadrature.gaussLaguerreNode 0 m j / r₂ + θP)) :=
  crSicJ3ScaledQuad.eq_1 r₁ r₂ n m B θP rS rP

/-- **Convergence of unscaled 2D product Gauss–Laguerre quadrature for `crSicJ3`**: when `0 < B`,
`0 < θP`, `0 < rS`, and `0 < rP` (quadratic growth of `Θ(v + θP)` ensures super-exponential decay
in `v` for all `0 < rP`), `crSicJ3Quad n m B θP rS rP → crSicJ3 B θP rS rP` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_crSicJ3Quad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ3Quad p.1 p.2 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ3 B θP rS rP)) := by
  rw [crSicJ3_eq_shifted_Ioi_uv hB hθP hrS hrP]
  refine tendsto_prod_shift_one (Q := fun n m ↦ crSicJ3Quad n m B θP rS rP) ?_
  have ht := Quadrature.tendsto_gaussLaguerreExpQuad_prod_of_continuousOn_of_exp_mul_le
    (half_pos hrS) hrP (continuousOn_shifted_sicPsi B hθP rS rP)
    ⟨(B / Real.log 2) * rS * rP *
        (1 / (rS - rS / 2) + 1 / (θP * (rP + rS * (1 + θP) / θP - rP))),
      fun u hu v hv ↦ exp_mul_shifted_sicPsi_le hB hθP hrS hrP (half_lt_self hrS)
        (lt_add_of_pos_right rP (div_pos (mul_pos hrS (by linarith)) hθP)) hu hv⟩
  exact ht.congr fun p ↦ (crSicJ3Quad_def (p.1 + 1) (p.2 + 1) B θP rS rP).symm

/-- **Convergence of rate-scaled 2D product Gauss–Laguerre quadrature for `crSicJ3`**: for every
`0 < B`, `0 < θP`, `0 < r₁ < rS`, and `0 < r₂ ≤ rP` (hence valid for all `0 < rS` and `0 < rP`,
e.g. `r₁ = rS / 2`, `r₂ = rP`), `crSicJ3ScaledQuad r₁ r₂ n m B θP rS rP → crSicJ3 B θP rS rP`
along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_crSicJ3ScaledQuad {B θP rS rP r₁ r₂ : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hr₁ : 0 < r₁) (hr₁S : r₁ < rS) (hr₂ : 0 < r₂) (hr₂P : r₂ ≤ rP) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ3ScaledQuad r₁ r₂ p.1 p.2 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ3 B θP rS rP)) := by
  have hrS : 0 < rS := hr₁.trans hr₁S
  have hrP : 0 < rP := hr₂.trans_le hr₂P
  have hr₂_lt : r₂ < rP + rS * (1 + θP) / θP :=
    lt_of_le_of_lt hr₂P (lt_add_of_pos_right rP (div_pos (mul_pos hrS (by linarith)) hθP))
  rw [crSicJ3_eq_shifted_Ioi_uv hB hθP hrS hrP]
  refine tendsto_prod_shift_one (Q := fun n m ↦ crSicJ3ScaledQuad r₁ r₂ n m B θP rS rP) ?_
  have ht := Quadrature.tendsto_gaussLaguerreExpQuad_prod_scaled_of_continuousOn hr₁ hr₂
    (continuousOn_shifted_sicPsi B hθP rS rP)
    ⟨(B / Real.log 2) * rS * rP *
        (1 / (rS - r₁) + 1 / (θP * (rP + rS * (1 + θP) / θP - r₂))),
      fun u hu v hv ↦ exp_mul_shifted_sicPsi_le hB hθP hrS hrP hr₁S hr₂_lt hu hv⟩
  exact ht.congr fun p ↦ (crSicJ3ScaledQuad_def r₁ r₂ (p.1 + 1) (p.2 + 1) B θP rS rP).symm

end SicJ3Analysis

section SicJ4AndFullConvergence

private lemma integral_log_one_add_mul_exp_neg_Ioi {μ : ℝ} (hμ : 0 < μ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + x) * Real.exp (-(μ * x))) =
      (Real.exp μ / μ) * Real.expIntegralE1 μ := by
  let G : ℝ → ℝ := fun x ↦
    -(1 / μ) * Real.log (1 + x) * Real.exp (-(μ * x)) -
      (Real.exp μ / μ) * Real.expIntegralE1 (μ * (1 + x))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (Real.log (1 + x) * Real.exp (-(μ * x))) x := by
    intro x (hx : 0 ≤ x)
    have hx1 : 0 < 1 + x := by linarith
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1.ne'
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(μ * u)))
        (Real.exp (-(μ * x)) * -(μ * 1)) x :=
      (((hasDerivAt_id x).const_mul μ).neg).exp
    have hd_e1 := (Real.hasDerivAt_expIntegralE1 (mul_pos hμ hx1)).comp x
      (((hasDerivAt_id' x).const_add 1).const_mul μ)
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(1 / μ) * (Real.log (1 + u) * Real.exp (-(μ * u))))
        (-(1 / μ) * ((1 / (1 + x)) * Real.exp (-(μ * x)) +
          Real.log (1 + x) * (Real.exp (-(μ * x)) * -(μ * 1)))) x :=
      (hd_log.mul hd_exp).const_mul (-(1 / μ))
    have hd2 : HasDerivAt (fun u : ℝ ↦ (Real.exp μ / μ) * Real.expIntegralE1 (μ * (1 + u)))
        ((Real.exp μ / μ) * ((-Real.exp (-(μ * (1 + x))) / (μ * (1 + x))) * (μ * 1))) x :=
      hd_e1.const_mul (Real.exp μ / μ)
    refine ((hd1.sub hd2).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp [G]; ring)).congr_deriv ?_
    have hexp_split : Real.exp (-(μ * (1 + x))) = Real.exp (-μ) * Real.exp (-(μ * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_mul : Real.exp μ * Real.exp (-μ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_split]
    field_simp [hμ.ne', hx1.ne']
    rw [hexp_mul]
    ring
  have hdom_bd : ∀ x : ℝ, 0 ≤ x →
      Real.log (1 + x) * Real.exp (-(μ * x)) ≤ (2 / μ) * Real.exp (-(μ / 2) * x) := by
    intro x hx
    have hlog : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    calc Real.log (1 + x) * Real.exp (-(μ * x))
        ≤ x * Real.exp (-(μ * x)) := mul_le_mul_of_nonneg_right hlog (Real.exp_nonneg _)
      _ = (x * Real.exp (-((μ / 2) * x))) * Real.exp (-(μ / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / (μ / 2)) * Real.exp (-(μ / 2) * x) :=
          mul_le_mul_of_nonneg_right (mul_exp_neg_mul_le (half_pos hμ)) (Real.exp_nonneg _)
      _ = (2 / μ) * Real.exp (-(μ / 2) * x) := by field_simp [hμ.ne']
  have hint : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-(μ * x))) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hμ)) 0).const_mul
      (2 / μ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_nonneg _))]
    exact hdom_bd x hx.le
  have htend : Filter.Tendsto G Filter.atTop (𝓝 0) := by
    have hexp_half : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(μ / 2) * x)) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ (μ / 2) * x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (half_pos hμ) tendsto_id
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun x ↦ by
        dsimp only [Function.comp_apply]; ring_nf
    have htend1 : Filter.Tendsto
        (fun x : ℝ ↦ -(1 / μ) * Real.log (1 + x) * Real.exp (-(μ * x))) Filter.atTop (𝓝 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-(μ * x)))
          Filter.atTop (𝓝 0) := by
        refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
          mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_nonneg _))
          (eventually_ge_atTop (0 : ℝ) |>.mono hdom_bd) ?_
        simpa using hexp_half.const_mul (2 / μ)
      simpa [mul_assoc] using hsq.const_mul (-(1 / μ))
    have htend2 : Filter.Tendsto
        (fun x : ℝ ↦ (Real.exp μ / μ) * Real.expIntegralE1 (μ * (1 + x))) Filter.atTop (𝓝 0) := by
      have he1 : Filter.Tendsto (fun x : ℝ ↦ Real.expIntegralE1 (μ * (1 + x)))
          Filter.atTop (𝓝 0) := by
        refine squeeze_zero'
          (g := fun x : ℝ ↦ (Real.exp (-μ) / μ) * Real.exp (-(μ / 2) * x))
          (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
            (Real.expIntegralE1_pos (mul_pos hμ (by linarith))).le)
          (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_) ?_
        · calc Real.expIntegralE1 (μ * (1 + x))
              ≤ Real.exp (-(μ * (1 + x))) / (μ * (1 + x)) :=
                Real.expIntegralE1_le_exp_neg_div (mul_pos hμ (by linarith))
            _ ≤ Real.exp (-(μ * (1 + x))) / μ :=
                div_le_div_of_nonneg_left (Real.exp_nonneg _) hμ (by nlinarith)
            _ ≤ (Real.exp (-μ) / μ) * Real.exp (-(μ / 2) * x) := by
                have hle : -(μ * (1 + x)) ≤ -μ + -(μ / 2) * x := by nlinarith
                calc Real.exp (-(μ * (1 + x))) / μ
                    ≤ Real.exp (-μ + -(μ / 2) * x) / μ :=
                      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hle) hμ.le
                  _ = (Real.exp (-μ) / μ) * Real.exp (-(μ / 2) * x) := by
                      rw [Real.exp_add]; ring
        · simpa using hexp_half.const_mul (Real.exp (-μ) / μ)
      simpa using he1.const_mul (Real.exp μ / μ)
    simpa [G] using htend1.sub htend2
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hG0 : G 0 = -(Real.exp μ / μ) * Real.expIntegralE1 μ := by
    simp [G]
  rw [hres, hG0]
  ring

/-- **Exact closed-form evaluation of `crSicJ4`** in terms of `Real.expIntegralE1`:
`crSicJ4 B θP rS rP = (B / log 2) * (rS * exp (-rP θP) / (rS + rP θP)) * exp (rS + rP θP) *
  E₁(rS + rP θP)`. -/
theorem crSicJ4_eq_exact {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ4 B θP rS rP =
      (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
        Real.exp (rS + rP * θP) * Real.expIntegralE1 (rS + rP * θP) := by
  rw [crSicJ4_eq_crRsmaJ3, crRsmaJ3_eq_Ioi hB hθP hrS hrP]
  set μ := rS + rP * θP
  have hμ : 0 < μ := by positivity
  have hinner : ∀ x ∈ Set.Ioi (0 : ℝ),
      (∫ y in Set.Ioi (θP * (1 + x)),
          B * Real.logb 2 (1 + x) * jointSnrDensity rS rP x y) =
        (B * rS * Real.exp (-(rP * θP)) / Real.log 2) *
          (Real.log (1 + x) * Real.exp (-(μ * x))) := by
    intro x _
    have hrew : (fun y : ℝ ↦ B * Real.logb 2 (1 + x) * jointSnrDensity rS rP x y) =
        fun y : ℝ ↦ (B * (Real.log (1 + x) / Real.log 2) * rS * rP * Real.exp (-(rS * x))) *
          Real.exp (-rP * y) := by
      ext y
      rw [Real.logb, jointSnrDensity_def]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ congrFun hrew y),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hrP)]
    have hexp : Real.exp (-(rS * x)) * Real.exp (-rP * (θP * (1 + x))) =
        Real.exp (-(rP * θP)) * Real.exp (-(μ * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [μ]; ring
    calc B * (Real.log (1 + x) / Real.log 2) * rS * rP * Real.exp (-(rS * x)) *
            (-Real.exp (-rP * (θP * (1 + x))) / -rP)
        = (B * rS / Real.log 2) * Real.log (1 + x) *
            (Real.exp (-(rS * x)) * Real.exp (-rP * (θP * (1 + x)))) := by
          field_simp [hrP.ne']
      _ = (B * rS * Real.exp (-(rP * θP)) / Real.log 2) *
            (Real.log (1 + x) * Real.exp (-(μ * x))) := by
          rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_log_one_add_mul_exp_neg_Ioi hμ]
  dsimp only [μ]
  ring

/-- Verbatim `Real.cauchyExpIntegral` closed form of `crSicJ4` matching the fourth term of the
source theorem display (`- (B / ln 2) * ... * Ei(-(rS + rP θP))`). -/
theorem crSicJ4_eq_cauchyExpIntegral {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ4 B θP rS rP =
      -(B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
        Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)) := by
  have hμ : 0 < rS + rP * θP := by positivity
  rw [crSicJ4_eq_exact hB hθP hrS hrP, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hμ]
  ring

/-- Exact representation of `ergodicRateSIC` combining `crSicJ1`, the 1D `xiExact` integral, the
2D shifted `sicPsi` integral, and the closed-form `Real.cauchyExpIntegral` expression for
`crSicJ4`. -/
theorem ergodicRateSIC_eq_cauchyExpIntegral {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP +
        (∫ x in Set.Ioi (0 : ℝ), xiExact B θP rS rP x) +
        (∫ v in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
          sicPsi B rS rP (u + sicTheta θP (v + θP)) (v + θP)) -
        (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
          Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)) := by
  rw [ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ2_eq_integral_xiExact hB hθP hrS hrP,
    crSicJ3_eq_shifted_Ioi hB hθP hrS hrP, crSicJ4_eq_cauchyExpIntegral hB hθP hrS hrP]
  ring

/-- **Combined unscaled Gauss–Laguerre convergence for `ergodicRateSIC`**: for `0 < B`, `0 < θP`,
`0 < rS`, and `0 < rP`, the sum of `crSicJ1`, `crSicJ2Quad`, `crSicJ3Quad`, and the closed-form
`crSicJ4` expression converges to `ergodicRateSIC B θP rS rP` along `Filter.atTop ×ˢ Filter.atTop`.
-/
theorem tendsto_ergodicRateSIC_quad {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        crSicJ1 B θP rS rP + crSicJ2Quad p.1 B θP rS rP + crSicJ3Quad p.1 p.2 B θP rS rP -
          (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
            Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (ergodicRateSIC B θP rS rP)) := by
  set c4 := (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
    Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))
  have heq : ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP - c4 := by
    rw [ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ4_eq_cauchyExpIntegral hB hθP hrS hrP]
    dsimp only [c4]; ring
  rw [heq]
  have h2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2Quad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rS rP)) :=
    (tendsto_crSicJ2Quad hB hθP hrS hrP).comp tendsto_fst
  have h3 := tendsto_crSicJ3Quad hB hθP hrS hrP
  exact (((tendsto_const_nhds (x := crSicJ1 B θP rS rP)).add h2).add h3).sub
    (tendsto_const_nhds (x := c4))

/-- **Combined rate-scaled Gauss–Laguerre convergence for `ergodicRateSIC`**: for every `0 < B`,
`0 < θP`, `0 < r₁ < rS`, and `0 < r₂ ≤ rP` (hence valid for all `0 < rS` and `0 < rP`), the
rate-scaled quadrature approximation converges to `ergodicRateSIC B θP rS rP` along
`Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_ergodicRateSIC_scaledQuad {B θP rS rP r₁ r₂ : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hr₁ : 0 < r₁) (hr₁S : r₁ < rS) (hr₂ : 0 < r₂) (hr₂P : r₂ ≤ rP) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        crSicJ1 B θP rS rP + crSicJ2ScaledQuad p.1 B θP rS rP +
          crSicJ3ScaledQuad r₁ r₂ p.1 p.2 B θP rS rP -
          (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
            Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)))
      (Filter.atTop ×ˢ Filter.atTop)
      (𝓝 (ergodicRateSIC B θP rS rP)) := by
  have hrS : 0 < rS := hr₁.trans hr₁S
  have hrP : 0 < rP := hr₂.trans_le hr₂P
  set c4 := (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
    Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))
  have heq : ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP - c4 := by
    rw [ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ4_eq_cauchyExpIntegral hB hθP hrS hrP]
    dsimp only [c4]; ring
  rw [heq]
  have h2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2ScaledQuad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rS rP)) :=
    (tendsto_crSicJ2ScaledQuad hB hθP hrS hrP).comp tendsto_fst
  have h3 := tendsto_crSicJ3ScaledQuad hB hθP hr₁ hr₁S hr₂ hr₂P
  exact (((tendsto_const_nhds (x := crSicJ1 B θP rS rP)).add h2).add h3).sub
    (tendsto_const_nhds (x := c4))

end SicJ4AndFullConvergence

end Papers.arxiv_2204_05825
