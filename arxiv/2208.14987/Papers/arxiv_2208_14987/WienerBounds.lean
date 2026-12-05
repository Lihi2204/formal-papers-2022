module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Papers.arxiv_2208_14987.GaussianIsonormal
public import Papers.arxiv_2208_14987.HaarBasis
public import Papers.arxiv_2208_14987.HaarPaths
public import Papers.arxiv_2208_14987.HaarWiener

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Heat Kernel Bounds and Exponential Moment Estimates on `GoodHaarDomain`

Establishes Gaussian tail and exponential-weight integrability bounds for the whole-line heat
kernel `lineHeatKernel 1 t (x - y)`, together with Chernoff exponential-moment estimates for
minimal wavelet and scaling growth constants `cwMin`, `csMin`, and `cTot` on `GoodHaarDomain`.

## Main declarations

* `continuous_lineHeatKernel_sub`, `integrable_exp_abs_mul_lineHeatKernel`,
  `integral_exp_abs_mul_lineHeatKernel_le`, `lineHeatKernel_le_double_time`: continuity,
  exponential-weight integrability, explicit moment upper bounds, and local uniform domination for
  the whole-line heat kernel.
* `Pgood`, `measurePreserving_coe_Pgood`, `isProbabilityMeasure_Pgood`: canonical restriction of
  `piGaussianMeasure` to `GoodHaarDomain`.
* `cwMin`, `csMin`, `cTot`, `abs_piTwoSidedWiener_le_cTot`, `measurable_cTot`,
  `integrable_exp_four_cTot`, `memLp_two_exp_two_cTot`, `memLp_two_cTot`: measurable linear
  growth constant `cTot` on `GoodHaarDomain` satisfying `|piTwoSidedWiener g.1 y| ≤ cTot g +
  43 * |y|` and exponential integrability `exp (4 * cTot) ∈ L¹(Pgood)`.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Sections `1–2`: quantitative heat-kernel and path-growth estimates supporting the explicit
    non-vacuity witness `exists_isSheGreenKernel_nontrivial` in `WienerNonVacuity.lean`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Heat Kernel Exponential Integrability and Uniform Bounds -/

section HeatKernelBounds

/-- Continuity of `y ↦ lineHeatKernel 1 t (x - y)` for `0 < t`. -/
lemma continuous_lineHeatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Continuous (fun y : ℝ ↦ lineHeatKernel 1 t (x - y)) := by
  have heq : (fun y : ℝ ↦ lineHeatKernel 1 t (x - y)) = fun y : ℝ ↦
      (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((x - y) ^ 2) / (2 * 1 * t)) :=
    funext fun y ↦ lineHeatKernel_of_pos zero_lt_one ht (x - y)
  rw [heq]
  fun_prop

private lemma exp_mul_lineHeatKernel_eq {t : ℝ} (ht : 0 < t) (c x y : ℝ) :
    Real.exp (c * y) * lineHeatKernel 1 t (x - y) =
      Real.exp (c * x + c ^ 2 * t / 2) * lineHeatKernel 1 t (y - (x + c * t)) := by
  rw [lineHeatKernel_of_pos zero_lt_one ht, lineHeatKernel_of_pos zero_lt_one ht]
  have h2t : (2 * 1 * t : ℝ) ≠ 0 := by positivity
  have hsq : c * y + -(x - y) ^ 2 / (2 * 1 * t) =
      (c * x + c ^ 2 * t / 2) + -(y - (x + c * t)) ^ 2 / (2 * 1 * t) := by
    field_simp [h2t]
    ring
  rw [mul_left_comm, ← Real.exp_add, hsq, Real.exp_add]
  ring

private lemma integrable_exp_mul_lineHeatKernel {t : ℝ} (ht : 0 < t) (c x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (c * y) * lineHeatKernel 1 t (x - y)) volume := by
  have heq : (fun y : ℝ ↦ Real.exp (c * y) * lineHeatKernel 1 t (x - y)) =
      fun y : ℝ ↦ Real.exp (c * x + c ^ 2 * t / 2) * lineHeatKernel 1 t (y - (x + c * t)) :=
    funext (exp_mul_lineHeatKernel_eq ht c x)
  rw [heq]
  exact ((integrable_lineHeatKernel zero_lt_one ht).comp_sub_right (x + c * t)).const_mul _

private lemma integral_exp_mul_lineHeatKernel {t : ℝ} (ht : 0 < t) (c x : ℝ) :
    (∫ y : ℝ, Real.exp (c * y) * lineHeatKernel 1 t (x - y)) =
      Real.exp (c * x + c ^ 2 * t / 2) := by
  simp_rw [exp_mul_lineHeatKernel_eq ht c x]
  rw [integral_const_mul, integral_sub_right_eq_self (lineHeatKernel 1 t) (x + c * t),
    integral_lineHeatKernel zero_lt_one ht, mul_one]

private lemma exp_abs_le_exp_add_exp_neg (M y : ℝ) :
    Real.exp (M * |y|) ≤ Real.exp (|M| * y) + Real.exp (-|M| * y) := by
  have h1 : M * |y| ≤ |M| * |y| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg y)
  rcases le_total 0 y with hy | hy
  · have h2 : M * |y| ≤ |M| * y := h1.trans_eq (by rw [abs_of_nonneg hy])
    exact (Real.exp_le_exp.mpr h2).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have h2 : M * |y| ≤ -|M| * y := h1.trans_eq (by rw [abs_of_nonpos hy]; ring)
    exact (Real.exp_le_exp.mpr h2).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Lebesgue integrability of `y ↦ exp (M * |y|) * lineHeatKernel 1 t (x - y)` for `0 < t`. -/
lemma integrable_exp_abs_mul_lineHeatKernel {t : ℝ} (ht : 0 < t) (M x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)) volume := by
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (|M| * y) * lineHeatKernel 1 t (x - y) +
      Real.exp (-|M| * y) * lineHeatKernel 1 t (x - y)) volume :=
    (integrable_exp_mul_lineHeatKernel ht |M| x).add
      (integrable_exp_mul_lineHeatKernel ht (-|M|) x)
  have hm : Continuous (fun y : ℝ ↦ Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (continuous_lineHeatKernel_sub ht x)
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hk := lineHeatKernel_nonneg 1 t (x - y)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hk)]
  calc Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)
      ≤ (Real.exp (|M| * y) + Real.exp (-|M| * y)) * lineHeatKernel 1 t (x - y) :=
        mul_le_mul_of_nonneg_right (exp_abs_le_exp_add_exp_neg M y) hk
    _ = Real.exp (|M| * y) * lineHeatKernel 1 t (x - y) +
        Real.exp (-|M| * y) * lineHeatKernel 1 t (x - y) := by ring

/-- Upper bound `2 * exp (|M| * |x| + M ^ 2 * t / 2)` for the exponential heat-kernel moment. -/
lemma integral_exp_abs_mul_lineHeatKernel_le {t : ℝ} (ht : 0 < t) (M x : ℝ) :
    (∫ y : ℝ, Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)) ≤
      2 * Real.exp (|M| * |x| + M ^ 2 * t / 2) := by
  have hint := integrable_exp_abs_mul_lineHeatKernel ht M x
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (|M| * y) * lineHeatKernel 1 t (x - y) +
      Real.exp (-|M| * y) * lineHeatKernel 1 t (x - y)) volume :=
    (integrable_exp_mul_lineHeatKernel ht |M| x).add
      (integrable_exp_mul_lineHeatKernel ht (-|M|) x)
  have hle : (∫ y : ℝ, Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)) ≤
      ∫ y : ℝ, (Real.exp (|M| * y) * lineHeatKernel 1 t (x - y) +
        Real.exp (-|M| * y) * lineHeatKernel 1 t (x - y)) := by
    refine integral_mono hint hdom fun y ↦ ?_
    have hk := lineHeatKernel_nonneg 1 t (x - y)
    calc Real.exp (M * |y|) * lineHeatKernel 1 t (x - y)
        ≤ (Real.exp (|M| * y) + Real.exp (-|M| * y)) * lineHeatKernel 1 t (x - y) :=
          mul_le_mul_of_nonneg_right (exp_abs_le_exp_add_exp_neg M y) hk
      _ = Real.exp (|M| * y) * lineHeatKernel 1 t (x - y) +
          Real.exp (-|M| * y) * lineHeatKernel 1 t (x - y) := by ring
  rw [integral_add (integrable_exp_mul_lineHeatKernel ht |M| x)
      (integrable_exp_mul_lineHeatKernel ht (-|M|) x),
    integral_exp_mul_lineHeatKernel ht |M| x,
    integral_exp_mul_lineHeatKernel ht (-|M|) x] at hle
  have h1 : Real.exp (|M| * x + |M| ^ 2 * t / 2) ≤ Real.exp (|M| * |x| + M ^ 2 * t / 2) := by
    rw [sq_abs]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self x) (abs_nonneg M)])
  have h2 : Real.exp (-|M| * x + (-|M|) ^ 2 * t / 2) ≤ Real.exp (|M| * |x| + M ^ 2 * t / 2) := by
    rw [neg_sq, sq_abs]
    have hx : -|M| * x ≤ |M| * |x| := by
      have := neg_le_abs x
      nlinarith [abs_nonneg M]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Uniform pointwise domination of `lineHeatKernel 1 t (z - y)` for `|z - z₀| ≤ R` by a fixed
multiple of `lineHeatKernel 1 (2 * t) (z₀ - y)`. -/
lemma lineHeatKernel_le_double_time {t R : ℝ} (ht : 0 < t) {z z₀ : ℝ}
    (hz : |z - z₀| ≤ R) (y : ℝ) :
    lineHeatKernel 1 t (z - y) ≤
      Real.sqrt 2 * Real.exp (R ^ 2 / (2 * t)) * lineHeatKernel 1 (2 * t) (z₀ - y) := by
  have h2t : 0 < 2 * t := by linarith
  rw [lineHeatKernel_of_pos zero_lt_one ht, lineHeatKernel_of_pos zero_lt_one h2t]
  have hsq : (z₀ - y) ^ 2 ≤ 2 * (z - z₀) ^ 2 + 2 * (z - y) ^ 2 := by
    have h0 : 0 ≤ (2 * z - z₀ - y) ^ 2 := sq_nonneg _
    linarith
  have hR : (z - z₀) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (z - z₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hexp_le : Real.exp (-(z - y) ^ 2 / (2 * 1 * t)) ≤
      Real.exp (R ^ 2 / (2 * t)) * Real.exp (-(z₀ - y) ^ 2 / (2 * 1 * (2 * t))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← sub_nonneg]
    have hnum : (4 * t) * (R ^ 2 / (2 * t) + -(z₀ - y) ^ 2 / (2 * 1 * (2 * t)) -
        -(z - y) ^ 2 / (2 * 1 * t)) = 2 * R ^ 2 + 2 * (z - y) ^ 2 - (z₀ - y) ^ 2 := by
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [ht0]
      ring
    have hnn : 0 ≤ 2 * R ^ 2 + 2 * (z - y) ^ 2 - (z₀ - y) ^ 2 := by linarith
    exact nonneg_of_mul_nonneg_right (hnum ▸ hnn) (by positivity)
  have hpref : (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 2 * (2 * Real.pi * 1 * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
    have h1 : 2 * Real.pi * 1 * (2 * t) = 2 * (2 * Real.pi * 1 * t) := by ring
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hptpos : 0 < 2 * Real.pi * 1 * t := by positivity
    rw [h1, Real.mul_rpow h2pos.le hptpos.le, Real.rpow_neg h2pos.le, ← Real.sqrt_eq_rpow]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  rw [hpref]
  calc Real.sqrt 2 * (2 * Real.pi * 1 * (2 * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(z - y) ^ 2 / (2 * 1 * t))
      ≤ Real.sqrt 2 * (2 * Real.pi * 1 * (2 * t)) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (R ^ 2 / (2 * t)) * Real.exp (-(z₀ - y) ^ 2 / (2 * 1 * (2 * t)))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = Real.sqrt 2 * Real.exp (R ^ 2 / (2 * t)) *
          ((2 * Real.pi * 1 * (2 * t)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(z₀ - y) ^ 2 / (2 * 1 * (2 * t)))) := by ring

end HeatKernelBounds

/-! ### 2. Exponential Integrability of Minimal Growth Constants on `GoodHaarDomain` -/

section ExponentialMoments

/-- Canonical restriction of `piGaussianMeasure` to the full-measure subspace
`GoodHaarDomain`. -/
noncomputable def Pgood : Measure GoodHaarDomain :=
  piGaussianMeasure.comap Subtype.val

/-- Definitional expansion of `Pgood`. -/
lemma Pgood_def : Pgood = piGaussianMeasure.comap Subtype.val := by unfold Pgood; rfl

/-- The canonical inclusion `GoodHaarDomain → (ℕ → ℝ)` preserves measure between `Pgood` and
`piGaussianMeasure`. -/
lemma measurePreserving_coe_Pgood :
    MeasurePreserving (Subtype.val : GoodHaarDomain → (ℕ → ℝ)) Pgood piGaussianMeasure := by
  have mp := measurePreserving_subtype_coe (μa := piGaussianMeasure) measurableSet_goodHaarPath
  rw [Measure.restrict_eq_self_of_ae_mem goodHaarPath_ae] at mp
  exact mp

/-- `Pgood` is a probability measure on `GoodHaarDomain`. -/
lemma isProbabilityMeasure_Pgood : IsProbabilityMeasure Pgood := by
  refine ⟨?_⟩
  have hpre : (Subtype.val : GoodHaarDomain → (ℕ → ℝ)) ⁻¹' Set.univ = Set.univ := rfl
  rw [← hpre, measurePreserving_coe_Pgood.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    measure_univ]

private def WaveletBound (C : ℕ) (ω : ℕ → ℝ) : Prop :=
  ∀ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
    |ω (haarEquiv.symm (.wavelet k j m))| ≤
      (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)

private def Scaling21Bound (C : ℕ) (ω : ℕ → ℝ) : Prop :=
  ∀ n : ℕ,
    |scalingPrefixSum ω n| ≤ (C : ℝ) + 21 * (n : ℝ) ∧
    |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + 21 * (n : ℝ) ∧
    |negScalingPrefixSum ω n| ≤ (C : ℝ) + 21 * (n : ℝ) ∧
    |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤ (C : ℝ) + 21 * (n : ℝ)

private lemma goodHaarPath_exists_scaling21Bound {ω : ℕ → ℝ} (hω : GoodHaarPath ω) :
    ∃ C : ℕ, Scaling21Bound C ω := by
  obtain ⟨C, q, hC⟩ := goodHaarPath_scaling hω
  refine ⟨C, fun n ↦ ?_⟩
  have hq : haarSlope q ≤ 21 := (haarSlope_lt_one_third q).le.trans (by norm_num)
  have hn : haarSlope q * (n : ℝ) ≤ 21 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n)
  exact ⟨(hC n).1.trans (by linarith), (hC n).2.1.trans (by linarith),
    (hC n).2.2.1.trans (by linarith), (hC n).2.2.2.trans (by linarith)⟩

private noncomputable def cwMin (g : GoodHaarDomain) : ℕ := by
  classical
  exact Nat.find (goodHaarPath_wavelet g.2)

private lemma cwMin_spec (g : GoodHaarDomain) : WaveletBound (cwMin g) g.1 := by
  classical
  exact Nat.find_spec (goodHaarPath_wavelet g.2)

private noncomputable def csMin (g : GoodHaarDomain) : ℕ := by
  classical
  exact Nat.find (goodHaarPath_exists_scaling21Bound g.2)

private lemma csMin_spec (g : GoodHaarDomain) : Scaling21Bound (csMin g) g.1 := by
  classical
  exact Nat.find_spec (goodHaarPath_exists_scaling21Bound g.2)

/-- Combined minimal linear-growth constant for `piTwoSidedWiener` on `GoodHaarDomain`. -/
noncomputable def cTot (g : GoodHaarDomain) : ℝ :=
  2 * (csMin g : ℝ) + 2 * (cwMin g : ℝ) + haarWaveletOffset

private lemma cTot_def (g : GoodHaarDomain) :
    cTot g = 2 * (csMin g : ℝ) + 2 * (cwMin g : ℝ) + haarWaveletOffset := by
  unfold cTot; rfl

/-- Nonnegativity of `cTot g`. -/
lemma cTot_nonneg (g : GoodHaarDomain) : 0 ≤ cTot g := by
  rw [cTot_def]
  have hoff := haarWaveletOffset_nonneg
  positivity

/-- Uniform linear growth bound `|piTwoSidedWiener g.1 y| ≤ cTot g + 43 * |y|` on
`GoodHaarDomain`. -/
lemma abs_piTwoSidedWiener_le_cTot (g : GoodHaarDomain) (y : ℝ) :
    |piTwoSidedWiener g.1 y| ≤ cTot g + 43 * |y| := by
  have h := abs_piTwoSidedWiener_le_of_bounds g.2 (Nat.cast_nonneg (cwMin g))
    (by norm_num : (0 : ℝ) ≤ 21) (cwMin_spec g) (csMin_spec g) y
  have hy : (2 * (21 : ℝ) + 1 / 4) * |y| ≤ 43 * |y| := by
    nlinarith [abs_nonneg y]
  rw [cTot_def]
  linarith

private lemma measurable_of_nat_le_pred {f : GoodHaarDomain → ℕ}
    (hf : ∀ C : ℕ, MeasurableSet {g : GoodHaarDomain | f g ≤ C}) :
    Measurable f := by
  have heq : ∀ n : ℕ, MeasurableSet {g : GoodHaarDomain | f g = n} := fun n ↦ by
    cases n with
    | zero =>
      have hs : {g : GoodHaarDomain | f g = 0} = {g : GoodHaarDomain | f g ≤ 0} := by
        ext g; simp
      rw [hs]; exact hf 0
    | succ m =>
      have hs : {g : GoodHaarDomain | f g = m + 1} =
          {g : GoodHaarDomain | f g ≤ m + 1} \ {g : GoodHaarDomain | f g ≤ m} := by
        ext g; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
      rw [hs]; exact (hf (m + 1)).diff (hf m)
  refine fun s _ ↦ ?_
  have hpre : f ⁻¹' s = ⋃ n ∈ s, {g : GoodHaarDomain | f g = n} := by
    ext g; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ heq n

private lemma measurable_cwMin : Measurable cwMin := by
  refine measurable_of_nat_le_pred fun C ↦ ?_
  have hiff : ∀ g : GoodHaarDomain, cwMin g ≤ C ↔ WaveletBound C g.1 := fun g ↦ by
    refine ⟨fun hle k j m ↦ ?_, fun hC ↦ by
      classical
      exact Nat.find_le (p := fun N ↦ ∀ k j m,
        |g.1 (haarEquiv.symm (.wavelet k j m))| ≤
          (N : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)) hC⟩
    have h1 := cwMin_spec g k j m
    have hle' : (cwMin g : ℝ) ≤ (C : ℝ) := by exact_mod_cast hle
    linarith
  have hset : {g : GoodHaarDomain | cwMin g ≤ C} =
      Subtype.val ⁻¹' (⋂ (k : ℤ) (j : ℕ) (m : Fin (2 ^ j)),
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.wavelet k j m))| ≤
          (C : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)}) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, hiff g, WaveletBound]
  rw [hset]
  refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun m ↦
      measurableSet_le (measurable_pi_apply _).norm measurable_const).preimage
    measurable_subtype_coe

private lemma measurable_csMin : Measurable csMin := by
  refine measurable_of_nat_le_pred fun C ↦ ?_
  have hiff : ∀ g : GoodHaarDomain, csMin g ≤ C ↔ Scaling21Bound C g.1 := fun g ↦ by
    refine ⟨fun hle n ↦ ?_, fun hC ↦ by
      classical
      exact Nat.find_le (p := fun N ↦ Scaling21Bound N g.1) hC⟩
    have h1 := csMin_spec g n
    have hle' : (csMin g : ℝ) ≤ (C : ℝ) := by exact_mod_cast hle
    exact ⟨h1.1.trans (by linarith), h1.2.1.trans (by linarith),
      h1.2.2.1.trans (by linarith), h1.2.2.2.trans (by linarith)⟩
  have hset : {g : GoodHaarDomain | csMin g ≤ C} =
      Subtype.val ⁻¹' (⋂ n : ℕ,
        {ω : ℕ → ℝ | |scalingPrefixSum ω n| ≤ (C : ℝ) + 21 * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.scaling n))| ≤ (C : ℝ) + 21 * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |negScalingPrefixSum ω n| ≤ (C : ℝ) + 21 * (n : ℝ)} ∩
        {ω : ℕ → ℝ | |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))| ≤
          (C : ℝ) + 21 * (n : ℝ)}) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Set.mem_inter_iff, hiff g,
      Scaling21Bound]
    refine forall_congr' fun n ↦ ?_
    tauto
  rw [hset]
  refine (MeasurableSet.iInter fun n ↦ ?_).preimage measurable_subtype_coe
  exact (((measurableSet_le (measurable_scalingPrefixSum n).norm measurable_const).inter
    (measurableSet_le (measurable_pi_apply _).norm measurable_const)).inter
    (measurableSet_le (measurable_negScalingPrefixSum n).norm measurable_const)).inter
    (measurableSet_le (measurable_pi_apply _).norm measurable_const)

/-- Measurability of `cTot` on `GoodHaarDomain`. -/
lemma measurable_cTot : Measurable cTot := by
  have heq : cTot = fun g : GoodHaarDomain ↦
      2 * (csMin g : ℝ) + 2 * (cwMin g : ℝ) + haarWaveletOffset :=
    funext cTot_def
  rw [heq]
  have hm1 : Measurable (fun g : GoodHaarDomain ↦ (csMin g : ℝ)) :=
    measurable_from_top.comp measurable_csMin
  have hm2 : Measurable (fun g : GoodHaarDomain ↦ (cwMin g : ℝ)) :=
    measurable_from_top.comp measurable_cwMin
  exact ((measurable_const.mul hm1).add (measurable_const.mul hm2)).add measurable_const

private lemma summable_exp_neg_step {c : ℝ} (hc : c < 0) (A : ℝ) :
    Summable (fun n : ℕ ↦ A * (Real.exp c) ^ n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hc)).mul_left A

private lemma integrable_exp_16_of_tail {f : GoodHaarDomain → ℕ} (hf_meas : Measurable f)
    (K : ℝ) (hK : 0 ≤ K)
    (hbad : ∀ m : ℕ, Pgood {g : GoodHaarDomain | m + 1 ≤ f g} ≤
      ENNReal.ofReal (K * Real.exp (-20 * (m : ℝ)))) :
    Integrable (fun g : GoodHaarDomain ↦ Real.exp (16 * (f g : ℝ))) Pgood := by
  have := isProbabilityMeasure_Pgood
  let A₀ : Set GoodHaarDomain := {g : GoodHaarDomain | f g = 0}
  let A : ℕ → Set GoodHaarDomain := fun m ↦ {g : GoodHaarDomain | f g = m + 1}
  have hA₀_meas : MeasurableSet A₀ := hf_meas (measurableSet_singleton 0)
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦ hf_meas (measurableSet_singleton (m + 1))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro g hga hgb
    have ha : f g = a + 1 := hga
    have hb : f g = b + 1 := hgb
    omega
  have hdisj₀ : Disjoint A₀ (⋃ m : ℕ, A m) := by
    rw [Set.disjoint_left]
    intro g hg₀ hgU
    rw [Set.mem_iUnion] at hgU
    obtain ⟨m, hm⟩ := hgU
    have h0 : f g = 0 := hg₀
    have h1 : f g = m + 1 := hm
    omega
  have hunion : A₀ ∪ (⋃ m : ℕ, A m) = Set.univ := by
    ext g
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true, A₀, A, Set.mem_ofPred_eq]
    cases h : f g with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, rfl⟩
  have h0_le : ∫⁻ g in A₀, ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood ≤ 1 := by
    have hconst : ∫⁻ g in A₀, ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood =
        ∫⁻ _ in A₀, (1 : ℝ≥0∞) ∂Pgood :=
      setLIntegral_congr_fun hA₀_meas fun g (hg : f g = 0) ↦ by simp [hg]
    rw [hconst, setLIntegral_const, one_mul]
    exact (measure_mono (Set.subset_univ A₀)).trans_eq measure_univ
  have hsplit : ∀ m : ℕ, ∫⁻ g in A m,
      ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood ≤
      ENNReal.ofReal (Real.exp 16 * K * (Real.exp (-4)) ^ m) := by
    intro m
    have hconst : ∫⁻ g in A m, ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood =
        ENNReal.ofReal (Real.exp (16 * ((m + 1 : ℕ) : ℝ))) * Pgood (A m) := by
      rw [setLIntegral_congr_fun (hA_meas m) (fun g (hg : f g = m + 1) ↦ by rw [hg]),
        setLIntegral_const]
    rw [hconst]
    have hsub : A m ⊆ {g : GoodHaarDomain | m + 1 ≤ f g} := fun g (hg : f g = m + 1) ↦ hg.ge
    refine (mul_le_mul' le_rfl ((measure_mono hsub).trans (hbad m))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show (16 * ((m + 1 : ℕ) : ℝ)) = 16 + 16 * (m : ℝ) by push_cast; ring, Real.exp_add,
      mul_assoc, mul_left_comm (Real.exp (16 * (m : ℝ))) K,
      ← Real.exp_add (16 * (m : ℝ)) (-20 * (m : ℝ)),
      show 16 * (m : ℝ) + -20 * (m : ℝ) = (m : ℝ) * (-4) by ring, Real.exp_nat_mul]
    ring
  have hsum_top : (∑' m : ℕ, ENNReal.ofReal (Real.exp 16 * K * (Real.exp (-4)) ^ m)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      (summable_exp_neg_step (by norm_num : (-4 : ℝ) < 0) (Real.exp 16 * K))]
    exact ENNReal.ofReal_lt_top
  have hpos_le : ∫⁻ g in (⋃ m : ℕ, A m),
      ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood < ⊤ := by
    rw [lintegral_iUnion hA_meas hA_disj]
    exact (tsum_le_tsum hsplit).trans_lt hsum_top
  have hlint : ∫⁻ g : GoodHaarDomain,
      ENNReal.ofReal (Real.exp (16 * (f g : ℝ))) ∂Pgood < ⊤ := by
    rw [← setLIntegral_univ, ← hunion,
      lintegral_union (MeasurableSet.iUnion hA_meas) hdisj₀]
    exact ENNReal.add_lt_top.mpr ⟨h0_le.trans_lt ENNReal.one_lt_top, hpos_le⟩
  refine ⟨(Real.measurable_exp.comp (measurable_const.mul
    (measurable_from_top.comp hf_meas))).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hlint

private lemma integrable_exp_16_cwMin :
    Integrable (fun g : GoodHaarDomain ↦ Real.exp (16 * (cwMin g : ℝ))) Pgood := by
  have := isProbabilityMeasure_Pgood
  let WIdx := (Σ p : ℤ × ℕ, Fin (2 ^ p.2))
  let _ : Countable WIdx := inferInstance
  let _ : Encodable WIdx := Encodable.ofCountable WIdx
  let eW : ℕ ≃ WIdx := Nonempty.some (Function.Embedding.antisymm
    ⟨fun n : ℕ ↦ ⟨((n : ℤ), 0), ⟨0, by norm_num⟩⟩, fun a b h ↦ by
      injection h with h1
      injection h1 with h2
      exact Int.ofNat.inj h2⟩
    (Encodable.encode' WIdx))
  let wTerm : WIdx → ℝ := fun p ↦
    2 * Real.exp 200 * ((Real.exp (-40)) ^ p.1.2 * (((p.1.1.natAbs : ℝ) + 1) ^ 40)⁻¹)
  have hwTerm_sum : Summable wTerm := by
    have hgeom : Summable (fun j : ℕ ↦ (2 : ℝ) ^ j * (Real.exp (-40)) ^ j) := by
      have hr : (2 : ℝ) * Real.exp (-40) < 1 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have h3 : (Real.exp 40)⁻¹ ≤ (Real.exp 2)⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by norm_num)
        rw [Real.exp_neg]
        calc (2 : ℝ) * (Real.exp 40)⁻¹ ≤ 2 * (Real.exp 2)⁻¹ := by gcongr
          _ ≤ 2 * (4 : ℝ)⁻¹ := by gcongr
          _ < 1 := by norm_num
      have h0 : 0 ≤ (2 : ℝ) * Real.exp (-40) := by positivity
      simpa [mul_pow] using summable_geometric_of_lt_one h0 hr
    have hk_sum : Summable (fun k : ℤ ↦ (((k.natAbs : ℝ) + 1) ^ 40)⁻¹) := by
      let eZ : ℤ ≃ ℕ ⊕ ℕ :=
        { toFun := fun k ↦ match k with
            | Int.ofNat n => Sum.inl n
            | Int.negSucc n => Sum.inr n
          invFun := fun s ↦ match s with
            | Sum.inl n => Int.ofNat n
            | Sum.inr n => Int.negSucc n
          left_inv := fun k ↦ by cases k <;> rfl
          right_inv := fun s ↦ by rcases s with n | n <;> rfl }
      have hnat0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      have hnat1 : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) :=
        ((summable_nat_add_iff 1).mpr hnat0).congr fun n ↦ by push_cast; rfl
      have hnat2 : Summable (fun n : ℕ ↦ (((n : ℝ) + 2) ^ 2)⁻¹) :=
        ((summable_nat_add_iff 1).mpr hnat1).congr fun n ↦ by push_cast; ring_nf
      have hk2 : Summable (fun k : ℤ ↦ (((k.natAbs : ℝ) + 1) ^ 2)⁻¹) := by
        rw [← Equiv.summable_iff eZ.symm]
        refine Summable.sum _ ?_ ?_
        · exact hnat1.congr fun n ↦ rfl
        · refine hnat2.congr fun n ↦ ?_
          change (((n : ℝ) + 2) ^ 2)⁻¹ = ((((Int.negSucc n).natAbs : ℝ) + 1) ^ 2)⁻¹
          have hnatabs : (Int.negSucc n).natAbs = n + 1 := rfl
          rw [hnatabs]; push_cast; ring_nf
      refine hk2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 1 := by
        have hk0 : (0 : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_nonneg _
        linarith
      have hpow : ((k.natAbs : ℝ) + 1) ^ 2 ≤ ((k.natAbs : ℝ) + 1) ^ 40 :=
        pow_le_pow_right₀ h1 (by norm_num)
      exact inv_anti₀ (by positivity) hpow
    have hprod : Summable (fun p : ℤ × ℕ ↦ (2 : ℝ) ^ p.2 * (Real.exp (-40)) ^ p.2 *
        (((p.1.natAbs : ℝ) + 1) ^ 40)⁻¹) :=
      (hk_sum.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr
        fun p ↦ by ring
    refine Summable.mul_left _ ?_
    refine (summable_sigma_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ HasSum.summable (hasSum_fintype _), ?_⟩
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hwTerm_nat : Summable (fun i : ℕ ↦ wTerm (eW i)) := (Equiv.summable_iff eW).mpr hwTerm_sum
  let Kw : ℝ := ∑' i : ℕ, wTerm (eW i)
  refine integrable_exp_16_of_tail measurable_cwMin Kw
    (tsum_nonneg fun i ↦ by dsimp [wTerm]; positivity) fun m ↦ ?_
  let s : ℕ → Set (ℕ → ℝ) := fun i ↦
    let p := eW i
    {ω : ℕ → ℝ | (m : ℝ) + 2 * (p.1.2 : ℝ) + 2 * Real.log ((p.1.1.natAbs : ℝ) + 1) ≤
      |ω (haarEquiv.symm (.wavelet p.1.1 p.1.2 p.2))|}
  have hs_meas : MeasurableSet (⋃ i : ℕ, s i) := MeasurableSet.iUnion fun i ↦
    measurableSet_le measurable_const (measurable_pi_apply _).norm
  have hsub : {g : GoodHaarDomain | m + 1 ≤ cwMin g} ⊆
      (Subtype.val : GoodHaarDomain → (ℕ → ℝ)) ⁻¹' (⋃ i : ℕ, s i) := by
    intro g hg
    have hnot : ¬ WaveletBound m g.1 := fun hm ↦ by
      have hle : cwMin g ≤ m := by
        classical
        exact Nat.find_le (p := fun N ↦ ∀ k j m',
          |g.1 (haarEquiv.symm (.wavelet k j m'))| ≤
            (N : ℝ) + 2 * (j : ℝ) + 2 * Real.log ((k.natAbs : ℝ) + 1)) hm
      dsimp only [Set.mem_ofPred_eq] at hg
      omega
    dsimp only [WaveletBound] at hnot
    push Not at hnot
    obtain ⟨k, j, m', hm'⟩ := hnot
    refine Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨eW.symm ⟨(k, j), m'⟩, ?_⟩)
    dsimp only [s]
    rw [Equiv.apply_symm_apply]
    exact hm'.le
  have hP_le : Pgood {g : GoodHaarDomain | m + 1 ≤ cwMin g} ≤
      piGaussianMeasure (⋃ i : ℕ, s i) :=
    (measure_mono hsub).trans_eq
      (measurePreserving_coe_Pgood.measure_preimage hs_meas.nullMeasurableSet)
  have hterm_le : ∀ i : ℕ, piGaussianMeasure (s i) ≤
      ENNReal.ofReal (Real.exp (-20 * (m : ℝ)) * wTerm (eW i)) := fun i ↦ by
    let p := eW i
    have hlaw := hasLaw_coord_piGaussianMeasure (haarEquiv.symm (.wavelet p.1.1 p.1.2 p.2))
    refine (measure_abs_ge_le_of_hasLaw_gaussianReal hlaw 20
      ((m : ℝ) + 2 * (p.1.2 : ℝ) + 2 * Real.log ((p.1.1.natAbs : ℝ) + 1))
      (by norm_num)).trans_eq ?_
    congr 1
    have hpos : (0 : ℝ) < (p.1.1.natAbs : ℝ) + 1 := by positivity
    dsimp only [wTerm, p]
    simp only [NNReal.coe_one]
    have hexp_eq :
        1 * (20 : ℝ) ^ 2 / 2 -
          20 * ((m : ℝ) + 2 * ((eW i).1.2 : ℝ) + 2 * Real.log (((eW i).1.1.natAbs : ℝ) + 1)) =
          200 + (-20 * (m : ℝ)) + ((eW i).1.2 : ℝ) * (-40) +
            -(((40 : ℕ) : ℝ) * Real.log (((eW i).1.1.natAbs : ℝ) + 1)) := by
      push_cast; ring
    have hlog40 :
        Real.exp (-(((40 : ℕ) : ℝ) * Real.log (((eW i).1.1.natAbs : ℝ) + 1))) =
          ((((eW i).1.1.natAbs : ℝ) + 1) ^ 40)⁻¹ := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]
    rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, hlog40]
    ring
  refine hP_le.trans ((measure_iUnion_le s).trans ?_)
  have hsum_eq : ∑' i : ℕ, Real.exp (-20 * (m : ℝ)) * wTerm (eW i) =
      Kw * Real.exp (-20 * (m : ℝ)) := by
    rw [tsum_mul_left, mul_comm]
  rw [← hsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by dsimp [wTerm]; positivity)
    (hwTerm_nat.mul_left _)]
  exact tsum_le_tsum hterm_le

private lemma integrable_exp_16_csMin :
    Integrable (fun g : GoodHaarDomain ↦ Real.exp (16 * (csMin g : ℝ))) Pgood := by
  have := isProbabilityMeasure_Pgood
  let sTerm : ℕ → ℝ := fun n ↦
    4 * (Real.exp (-220)) ^ n + 4 * Real.exp 200 * (Real.exp (-420)) ^ n
  have hsTerm_sum : Summable sTerm :=
    (summable_exp_neg_step (by norm_num : (-220 : ℝ) < 0) 4).add
      (summable_exp_neg_step (by norm_num : (-420 : ℝ) < 0) (4 * Real.exp 200))
  let Ks : ℝ := ∑' n : ℕ, sTerm n
  refine integrable_exp_16_of_tail measurable_csMin Ks
    (tsum_nonneg fun n ↦ by dsimp [sTerm]; positivity) fun m ↦ ?_
  let u₁ : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | (m : ℝ) + 21 * (n : ℝ) ≤ |scalingPrefixSum ω n|}
  let u₂ : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | (m : ℝ) + 21 * (n : ℝ) ≤ |ω (haarEquiv.symm (.scaling n))|}
  let u₃ : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | (m : ℝ) + 21 * (n : ℝ) ≤ |negScalingPrefixSum ω n|}
  let u₄ : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | (m : ℝ) + 21 * (n : ℝ) ≤ |ω (haarEquiv.symm (.scaling (-((n : ℤ) + 1))))|}
  let s : ℕ → Set (ℕ → ℝ) := fun n ↦ u₁ n ∪ u₂ n ∪ u₃ n ∪ u₄ n
  have hs_meas : MeasurableSet (⋃ n : ℕ, s n) := MeasurableSet.iUnion fun n ↦
    (((measurableSet_le measurable_const (measurable_scalingPrefixSum n).norm).union
      (measurableSet_le measurable_const (measurable_pi_apply _).norm)).union
      (measurableSet_le measurable_const (measurable_negScalingPrefixSum n).norm)).union
      (measurableSet_le measurable_const (measurable_pi_apply _).norm)
  have hsub : {g : GoodHaarDomain | m + 1 ≤ csMin g} ⊆
      (Subtype.val : GoodHaarDomain → (ℕ → ℝ)) ⁻¹' (⋃ n : ℕ, s n) := by
    intro g hg
    have hnot : ¬ Scaling21Bound m g.1 := fun hm ↦ by
      have hle : csMin g ≤ m := by
        classical
        exact Nat.find_le (p := fun N ↦ Scaling21Bound N g.1) hm
      dsimp only [Set.mem_ofPred_eq] at hg
      omega
    dsimp only [Scaling21Bound] at hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    refine Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨n, ?_⟩)
    dsimp only [s, u₁, u₂, u₃, u₄]
    by_cases h1 : (m : ℝ) + 21 * (n : ℝ) ≤ |scalingPrefixSum g.1 n|
    · exact Or.inl (Or.inl (Or.inl h1))
    · have h234 := hn (not_le.mp h1).le
      by_cases h2 : (m : ℝ) + 21 * (n : ℝ) ≤ |g.1 (haarEquiv.symm (.scaling n))|
      · exact Or.inl (Or.inl (Or.inr h2))
      · have h34 := h234 (not_le.mp h2).le
        by_cases h3 : (m : ℝ) + 21 * (n : ℝ) ≤ |negScalingPrefixSum g.1 n|
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (h34 (not_le.mp h3).le).le
  have hP_le : Pgood {g : GoodHaarDomain | m + 1 ≤ csMin g} ≤
      piGaussianMeasure (⋃ n : ℕ, s n) :=
    (measure_mono hsub).trans_eq
      (measurePreserving_coe_Pgood.measure_preimage hs_meas.nullMeasurableSet)
  have hterm_le : ∀ n : ℕ, piGaussianMeasure (s n) ≤
      ENNReal.ofReal (Real.exp (-20 * (m : ℝ)) * sTerm n) := fun n ↦ by
    have hu₁ : piGaussianMeasure (u₁ n) ≤
        ENNReal.ofReal (2 * Real.exp (-20 * (m : ℝ)) * (Real.exp (-220)) ^ n) := by
      refine (measure_abs_ge_le_of_hasLaw_gaussianReal (hasLaw_scalingPrefixSum n)
        20 ((m : ℝ) + 21 * (n : ℝ)) (by norm_num)).trans_eq ?_
      congr 1
      simp only [NNReal.coe_natCast]
      rw [show (n : ℝ) * 20 ^ 2 / 2 - 20 * ((m : ℝ) + 21 * (n : ℝ)) =
          (-20 * (m : ℝ)) + (n : ℝ) * (-220) by ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    have hu₂ : piGaussianMeasure (u₂ n) ≤
        ENNReal.ofReal (2 * Real.exp 200 * Real.exp (-20 * (m : ℝ)) * (Real.exp (-420)) ^ n) := by
      refine (measure_abs_ge_le_of_hasLaw_gaussianReal
        (hasLaw_coord_piGaussianMeasure (haarEquiv.symm (.scaling n)))
        20 ((m : ℝ) + 21 * (n : ℝ)) (by norm_num)).trans_eq ?_
      congr 1
      simp only [NNReal.coe_one]
      rw [show 1 * (20 : ℝ) ^ 2 / 2 - 20 * ((m : ℝ) + 21 * (n : ℝ)) =
          200 + (-20 * (m : ℝ)) + (n : ℝ) * (-420) by ring,
        Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      ring
    have hu₃ : piGaussianMeasure (u₃ n) ≤
        ENNReal.ofReal (2 * Real.exp (-20 * (m : ℝ)) * (Real.exp (-220)) ^ n) := by
      refine (measure_abs_ge_le_of_hasLaw_gaussianReal (hasLaw_negScalingPrefixSum n)
        20 ((m : ℝ) + 21 * (n : ℝ)) (by norm_num)).trans_eq ?_
      congr 1
      simp only [NNReal.coe_natCast]
      rw [show (n : ℝ) * 20 ^ 2 / 2 - 20 * ((m : ℝ) + 21 * (n : ℝ)) =
          (-20 * (m : ℝ)) + (n : ℝ) * (-220) by ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    have hu₄ : piGaussianMeasure (u₄ n) ≤
        ENNReal.ofReal (2 * Real.exp 200 * Real.exp (-20 * (m : ℝ)) * (Real.exp (-420)) ^ n) := by
      refine (measure_abs_ge_le_of_hasLaw_gaussianReal
        (hasLaw_coord_piGaussianMeasure (haarEquiv.symm (.scaling (-((n : ℤ) + 1)))))
        20 ((m : ℝ) + 21 * (n : ℝ)) (by norm_num)).trans_eq ?_
      congr 1
      simp only [NNReal.coe_one]
      rw [show 1 * (20 : ℝ) ^ 2 / 2 - 20 * ((m : ℝ) + 21 * (n : ℝ)) =
          200 + (-20 * (m : ℝ)) + (n : ℝ) * (-420) by ring,
        Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      ring
    have huni : piGaussianMeasure (s n) ≤ piGaussianMeasure (u₁ n) + piGaussianMeasure (u₂ n) +
        piGaussianMeasure (u₃ n) + piGaussianMeasure (u₄ n) := by
      have h123 : piGaussianMeasure (u₁ n ∪ u₂ n ∪ u₃ n) ≤
          piGaussianMeasure (u₁ n) + piGaussianMeasure (u₂ n) + piGaussianMeasure (u₃ n) :=
        (measure_union_le (u₁ n ∪ u₂ n) (u₃ n)).trans
          (add_le_add (measure_union_le (u₁ n) (u₂ n)) le_rfl)
      exact (measure_union_le (u₁ n ∪ u₂ n ∪ u₃ n) (u₄ n)).trans (add_le_add h123 le_rfl)
    refine huni.trans ((add_le_add (add_le_add (add_le_add hu₁ hu₂) hu₃) hu₄).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [sTerm]
    ring
  refine hP_le.trans ((measure_iUnion_le s).trans ?_)
  have hsum_eq : ∑' n : ℕ, Real.exp (-20 * (m : ℝ)) * sTerm n =
      Ks * Real.exp (-20 * (m : ℝ)) := by
    rw [tsum_mul_left, mul_comm]
  rw [← hsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [sTerm]; positivity)
    (hsTerm_sum.mul_left _)]
  exact tsum_le_tsum hterm_le

/-- Exponential integrability `exp (4 * cTot) ∈ L¹(Pgood)`. -/
lemma integrable_exp_four_cTot :
    Integrable (fun g : GoodHaarDomain ↦ Real.exp (4 * cTot g)) Pgood := by
  have hdom : Integrable (fun g : GoodHaarDomain ↦
      Real.exp (4 * haarWaveletOffset) *
        ((Real.exp (16 * (csMin g : ℝ)) + Real.exp (16 * (cwMin g : ℝ))) / 2)) Pgood :=
    ((integrable_exp_16_csMin.add integrable_exp_16_cwMin).div_const 2).const_mul _
  refine hdom.mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_cTot)).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpow : 4 * cTot g = 4 * haarWaveletOffset +
      (8 * (csMin g : ℝ) + 8 * (cwMin g : ℝ)) := by
    rw [cTot_def]; ring
  rw [hpow, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set a := Real.exp (8 * (csMin g : ℝ))
  set b := Real.exp (8 * (cwMin g : ℝ))
  have ha2 : a ^ 2 = Real.exp (16 * (csMin g : ℝ)) := by
    dsimp [a]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hb2 : b ^ 2 = Real.exp (16 * (cwMin g : ℝ)) := by
    dsimp [b]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← ha2, ← hb2]
  nlinarith [sq_nonneg (a - b)]

/-- Square-integrability `exp (2 * cTot) ∈ L²(Pgood)`. -/
lemma memLp_two_exp_two_cTot :
    MemLp (fun g : GoodHaarDomain ↦ Real.exp (2 * cTot g)) 2 Pgood := by
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_cTot)).aestronglyMeasurable).mpr ?_
  refine integrable_exp_four_cTot.congr (Eventually.of_forall fun g ↦ ?_)
  dsimp only [Function.comp_def, Pi.mul_apply]
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Square-integrability `cTot ∈ L²(Pgood)`. -/
lemma memLp_two_cTot : MemLp cTot 2 Pgood := by
  rw [memLp_two_iff_integrable_sq measurable_cTot.aestronglyMeasurable]
  refine integrable_exp_four_cTot.mono' (measurable_cTot.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hc := cTot_nonneg g
  have h1 : cTot g ≤ Real.exp (cTot g) := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp (cTot g))
  have h2 : (cTot g) ^ 2 ≤ (Real.exp (cTot g)) ^ 2 := by nlinarith
  have h3 : (Real.exp (cTot g)) ^ 2 = Real.exp (2 * cTot g) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  exact h2.trans (h3 ▸ Real.exp_le_exp.mpr (by linarith))

end ExponentialMoments

end Papers.arxiv_2208_14987
