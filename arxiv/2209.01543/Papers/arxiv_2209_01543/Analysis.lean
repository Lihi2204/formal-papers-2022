module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_01543.Algorithm
public import Papers.arxiv_2209_01543.Defs
public import Papers.arxiv_2209_01543.Geometry

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area Integrals, Speed-Up Formulas, and Source-Discrepancy Counterexamples

This module formalizes the analytical derivations in Sections 2 and 4 of Vaclav Skala,
*Algorithm for Finding an Exact Maximum Distance in E² with O_exp(N) Complexity: Analysis and
Experimental Results* (`arXiv:2209.01543`):

1. Corner-triangle area `P` and theoretical brute-force speed-up `v = (a b / (4 P))²`, including
   the limit `v → +∞` as `d → √2⁻` in the square case `k = 1` (Section 2, lines 76–87).
2. Exact 1D interval integrals and 2D Lebesgue measure of the square pruning region `Ω₀(a)`:
   - `∫ x in (a / 2)..(a * √3 / 2), √(a² - x²) = (π / 12) * a²`,
   - `4 * ∫ x in (a / 2)..(a * √3 / 2), (√(a² - x²) - a / 2) = a² * (π / 3 - √3 + 1)`,
   - `volume.real ((AABB.centeredRect a a ha ha).omega0 a) = a² * (π / 3 - √3 + 1)`,
   - surviving point fraction `q = √3 - π / 3 ∈ (0.684, 0.685)` and initial speed-up
     `1 / q² ∈ (2.13, 2.14)` (Section 4, lines 142–153).
3. Compiling counterexamples under standard Lean axioms documenting five local formula/pseudocode
   discrepancies in `paper.md` (recorded in `README.md` under `## Formalization Notes`):
   - `counterexample_line144_integral_formula` (missing factor `4` and `- a / 2` term),
   - `counterexample_line148_sign_q` (reversed sign `π / 3 - √3 < 0`),
   - `counterexample_line157_dd_ineq` and `counterexample_line157_unsymmetrized_dd_misses_diam`
     (reversed condition `a ≤ b` and a 7-point set with `a < b` where unsymmetrized `dd` misses
     the diameter),
   - `counterexample_table1_half_factor` (Table 1 `1/2` vs sharp `1/4` factor),
   - `counterexample_alg2_step3_corner_overwrite` (4-point cross where literal Step 3 `d_M := d`
     inflates `d_M` strictly above the diameter).
-/

namespace Papers.arxiv_2209_01543

public section

/-! ### Corner-Region Area `P` and Theoretical Speed-Up `v` (Section 2, lines 76–87) -/

/-- Corner triangle area `P = (1 / 2) * L²` where `L = a - √(d² - b²)`
(`paper.md`, Section 2, lines 76–82). -/
public noncomputable def cornerTriangleArea (a b d : ℝ) : ℝ :=
  (1 / 2) * (a - Real.sqrt (d ^ 2 - b ^ 2)) ^ 2

/-- Theoretical speed-up `v = (a b / (4 P))²` over brute force for uniformly distributed points
(`paper.md`, Section 2, line 85). -/
public noncomputable def theoreticalSpeedup (a b d : ℝ) : ℝ :=
  (a * b / (4 * cornerTriangleArea a b d)) ^ 2

/-- Exact algebraic expansion of the corner area `P` for `a = k * b`, `b > 0`, `d ≥ b`
(`paper.md`, Section 2, lines 78–82, with the typo `√(d² - b)` corrected to `√(d² - b²)`). -/
public theorem cornerTriangleArea_eq {a b d k : ℝ} (hb : 0 < b) (hab : a = k * b) (hd : b ≤ d) :
    cornerTriangleArea a b d =
      (1 / 2) * (a ^ 2 + d ^ 2 - b ^ 2 - 2 * a * Real.sqrt (d ^ 2 - b ^ 2)) ∧
    cornerTriangleArea a b d =
      (1 / 2) * b ^ 2 *
        (k ^ 2 - 1 + (d / b) ^ 2 - 2 * k * Real.sqrt ((d / b) ^ 2 - 1)) := by
  have hd_sq : b ^ 2 ≤ d ^ 2 := sq_le_sq₀ (le_of_lt hb) (le_trans (le_of_lt hb) hd) |>.mpr hd
  have hsq : Real.sqrt (d ^ 2 - b ^ 2) ^ 2 = d ^ 2 - b ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hd_sq)
  have h1 :
      cornerTriangleArea a b d =
        (1 / 2) * (a ^ 2 + d ^ 2 - b ^ 2 - 2 * a * Real.sqrt (d ^ 2 - b ^ 2)) := by
    unfold cornerTriangleArea
    have hexp :
        (a - Real.sqrt (d ^ 2 - b ^ 2)) ^ 2 =
          a ^ 2 + Real.sqrt (d ^ 2 - b ^ 2) ^ 2 - 2 * a * Real.sqrt (d ^ 2 - b ^ 2) := by ring
    rw [hexp, hsq]
    ring
  have hsqrt_scale : Real.sqrt (d ^ 2 - b ^ 2) = b * Real.sqrt ((d / b) ^ 2 - 1) := by
    have hrew : d ^ 2 - b ^ 2 = b ^ 2 * ((d / b) ^ 2 - 1) := by
      have hb0 : b ≠ 0 := ne_of_gt hb
      field_simp [hb0]
    rw [hrew, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq (le_of_lt hb)]
  refine ⟨h1, ?_⟩
  rw [h1, hab, hsqrt_scale]
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp [hb0]
  ring

/-- Normalized speed-up formula (`paper.md`, Section 2, line 85): with `a = k * b`, `b > 0`,
`b ≤ d < √(a² + b²)`, and normalized distance `d̃ = d / b`,
`v = k² / (4 * (k² - 1 + d̃² - 2 k √(d̃² - 1))²)`. -/
public theorem theoreticalSpeedup_eq {a b d k : ℝ} (hb : 0 < b) (hab : a = k * b) (hd : b ≤ d) :
    theoreticalSpeedup a b d =
      k ^ 2 / (4 * (k ^ 2 - 1 + (d / b) ^ 2 - 2 * k * Real.sqrt ((d / b) ^ 2 - 1)) ^ 2) := by
  unfold theoreticalSpeedup
  rw [(cornerTriangleArea_eq hb hab hd).2, hab]
  have hb0 : b ≠ 0 := ne_of_gt hb
  set D := k ^ 2 - 1 + (d / b) ^ 2 - 2 * k * Real.sqrt ((d / b) ^ 2 - 1)
  have hnum : k * b * b / (4 * (1 / 2 * b ^ 2 * D)) = k / (2 * D) := by
    by_cases hD : D = 0
    · simp [hD]
    · field_simp [hb0, hD]
      ring
  change (k * b * b / (4 * (1 / 2 * b ^ 2 * D))) ^ 2 = k ^ 2 / (4 * D ^ 2)
  rw [hnum, div_pow, mul_pow]
  norm_num

/-- **Divergence of Speed-Up as `d → √2⁻` in the Square Case (`k = 1`, `b = 1`)**
(`paper.md`, Section 2, line 87): `theoreticalSpeedup 1 1 d → +∞` as `d → (√2)⁻`. -/
public theorem theoreticalSpeedup_tendsto_atTop_sqrt_two :
    Filter.Tendsto (fun d : ℝ ↦ theoreticalSpeedup 1 1 d)
      (nhdsWithin (Real.sqrt 2) (Set.Iio (Real.sqrt 2))) Filter.atTop := by
  have hL_tendsto :
      Filter.Tendsto (fun d : ℝ ↦ 1 - Real.sqrt (d ^ 2 - 1))
        (nhdsWithin (Real.sqrt 2) (Set.Iio (Real.sqrt 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun d : ℝ ↦ 1 - Real.sqrt (d ^ 2 - 1)) := by fun_prop
      have hval : 1 - Real.sqrt (Real.sqrt 2 ^ 2 - 1) = 0 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have ht := (hcont.continuousAt (x := Real.sqrt 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (Real.sqrt 2)))
      rwa [hval] at ht
    · have hmem : Set.Ioo (1 : ℝ) (Real.sqrt 2) ∈
          nhdsWithin (Real.sqrt 2) (Set.Iio (Real.sqrt 2)) := by
        have h1lt : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact Ioo_mem_nhdsLT h1lt
      filter_upwards [hmem] with d hd
      simp only [Set.mem_Ioi]
      have hlt : d ^ 2 - 1 < 1 := by
        have hd2 : d ^ 2 < 2 := by
          have : d ^ 2 < Real.sqrt 2 ^ 2 :=
            sq_lt_sq' (by linarith [hd.1, Real.sqrt_nonneg 2]) hd.2
          rwa [Real.sq_sqrt (by norm_num)] at this
        linarith
      have hsq : Real.sqrt (d ^ 2 - 1) < 1 := by
        calc
          Real.sqrt (d ^ 2 - 1) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith [hd.1]) hlt
          _ = 1 := Real.sqrt_one
      linarith
  have hpow4 :
      Filter.Tendsto (fun d : ℝ ↦ 4 * (1 - Real.sqrt (d ^ 2 - 1)) ^ 4)
        (nhdsWithin (Real.sqrt 2) (Set.Iio (Real.sqrt 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun x : ℝ ↦ 4 * x ^ 4) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun x : ℝ ↦ 4 * x ^ 4) := by fun_prop
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
        simpa using ht
      exact h0.comp (hL_tendsto.mono_right nhdsWithin_le_nhds)
    · filter_upwards [tendsto_nhdsWithin_iff.mp hL_tendsto |>.2] with d hd
      simp only [Set.mem_Ioi] at hd ⊢
      positivity
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hpow4
  refine hinv.congr fun d ↦ ?_
  dsimp only [Pi.inv_apply, theoreticalSpeedup, cornerTriangleArea]
  rw [one_mul, div_pow, one_pow, inv_eq_one_div]
  ring_nf

/-! ### Exact Integral and 2D Lebesgue Measure of `Ω₀(a)` (Section 4, lines 142–153) -/

private lemma hasDerivAt_antideriv_sqrt {a x : ℝ} (ha : 0 < a) (hx1 : -a < x) (hx2 : x < a) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t * Real.sqrt (a ^ 2 - t ^ 2) + a ^ 2 * Real.arcsin (t / a)))
      (Real.sqrt (a ^ 2 - x ^ 2)) x := by
  have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith
  have hne0 : a ^ 2 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hdiv_ne_neg1 : x / a ≠ -1 := by
    intro h
    have : x = -a := by
      have := (div_eq_iff ha0).mp h
      linarith
    linarith
  have hdiv_ne_one : x / a ≠ 1 := by
    intro h
    have : x = a := by
      have := (div_eq_iff ha0).mp h
      linarith
    linarith
  have hd_inner : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (-2 * x) x := by
    have h1 := (hasDerivAt_const x (a ^ 2)).sub (hasDerivAt_pow 2 x)
    convert h1 using 1
    ring
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (a ^ 2 - x ^ 2))) x :=
    hd_inner.sqrt hne0
  have hd_mul : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (a ^ 2 - t ^ 2))
      (1 * Real.sqrt (a ^ 2 - x ^ 2) + x * ((-2 * x) / (2 * Real.sqrt (a ^ 2 - x ^ 2)))) x :=
    (hasDerivAt_id x).mul hd_sqrt
  have hd_div : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) x :=
    (hasDerivAt_id x).div_const a
  have hd_asin : HasDerivAt (fun t : ℝ ↦ Real.arcsin (t / a))
      (1 / Real.sqrt (1 - (x / a) ^ 2) * (1 / a)) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arcsin hdiv_ne_neg1 hdiv_ne_one).comp x hd_div
  have hd_sum := hd_mul.add (hd_asin.const_mul (a ^ 2))
  have hd_all := hd_sum.const_mul (1 / 2)
  have hsqrt_ratio : a * Real.sqrt (1 - (x / a) ^ 2) = Real.sqrt (a ^ 2 - x ^ 2) := by
    have hrew : a ^ 2 - x ^ 2 = a ^ 2 * (1 - (x / a) ^ 2) := by
      field_simp [ha0]
    rw [hrew, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
  have hs_ne : Real.sqrt (a ^ 2 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hs_ratio_ne : Real.sqrt (1 - (x / a) ^ 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsqrt_ratio
    exact hs_ne hsqrt_ratio.symm
  convert hd_all using 1
  have hsq_s : Real.sqrt (a ^ 2 - x ^ 2) ^ 2 = a ^ 2 - x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have h1_ratio : Real.sqrt (1 - (x / a) ^ 2) = Real.sqrt (a ^ 2 - x ^ 2) / a := by
    rw [eq_div_iff ha0, mul_comm, hsqrt_ratio]
  rw [h1_ratio]
  field_simp [ha0, hs_ne]
  nlinarith [hsq_s]

/-- **Exact 1D Circular-Arc Integral** (`paper.md`, Section 4, line 144 LHS):
for every `a ≥ 0`, `∫ x in (a / 2)..(a * √3 / 2), √(a² - x²) = (π / 12) * a²`. -/
public theorem integral_sqrt_sq_sub_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (a / 2)..(a * Real.sqrt 3 / 2), Real.sqrt (a ^ 2 - x ^ 2) =
      Real.pi / 12 * a ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3_lt2 : Real.sqrt 3 < 2 := by
      calc
        Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hle : a / 2 ≤ a * Real.sqrt 3 / 2 := by nlinarith
    have hderiv : ∀ x ∈ Set.uIcc (a / 2) (a * Real.sqrt 3 / 2),
        HasDerivAt
          (fun t : ℝ ↦ (1 / 2) * (t * Real.sqrt (a ^ 2 - t ^ 2) + a ^ 2 * Real.arcsin (t / a)))
          (Real.sqrt (a ^ 2 - x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      exact hasDerivAt_antideriv_sqrt ha_pos (by nlinarith [hx.1]) (by nlinarith [hx.2])
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (a ^ 2 - x ^ 2))
        MeasureTheory.volume (a / 2) (a * Real.sqrt 3 / 2) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have ha0 : a ≠ 0 := ne_of_gt ha_pos
    have hdiv_hi : a * Real.sqrt 3 / 2 / a = Real.sqrt 3 / 2 := by field_simp [ha0]
    have hdiv_lo : a / 2 / a = 1 / 2 := by field_simp [ha0]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_hi : Real.sqrt (a ^ 2 - (a * Real.sqrt 3 / 2) ^ 2) = a / 2 := by
      have hrew : a ^ 2 - (a * Real.sqrt 3 / 2) ^ 2 = (a / 2) ^ 2 := by
        calc
          a ^ 2 - (a * Real.sqrt 3 / 2) ^ 2 = a ^ 2 * (1 - Real.sqrt 3 ^ 2 / 4) := by ring
          _ = a ^ 2 * (1 - 3 / 4) := by rw [hsq3]
          _ = (a / 2) ^ 2 := by ring
      rw [hrew, Real.sqrt_sq (by linarith)]
    have hsqrt_lo : Real.sqrt (a ^ 2 - (a / 2) ^ 2) = a * Real.sqrt 3 / 2 := by
      have hrew : a ^ 2 - (a / 2) ^ 2 = (a * Real.sqrt 3 / 2) ^ 2 := by
        calc
          a ^ 2 - (a / 2) ^ 2 = a ^ 2 * (3 / 4) := by ring
          _ = a ^ 2 * (Real.sqrt 3 ^ 2 / 4) := by rw [hsq3]
          _ = (a * Real.sqrt 3 / 2) ^ 2 := by ring
      rw [hrew, Real.sqrt_sq (by positivity)]
    have hasin_hi : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
      rw [← Real.sin_pi_div_three, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    have hasin_lo : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    rw [hdiv_hi, hdiv_lo, hsqrt_hi, hsqrt_lo, hasin_hi, hasin_lo]
    ring

/-- **Exact Area Integral for `S_{Ω₀}`** (repaired version of `paper.md`, Section 4, line 144):
`4 * ∫ x in (a / 2)..(a * √3 / 2), (√(a² - x²) - a / 2) = a² * (π / 3 - √3 + 1)`. -/
public theorem omega0_square_area_integral {a : ℝ} (ha : 0 ≤ a) :
    4 * ∫ x in (a / 2)..(a * Real.sqrt 3 / 2), (Real.sqrt (a ^ 2 - x ^ 2) - a / 2) =
      a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1) := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (a ^ 2 - x ^ 2))
      MeasureTheory.volume (a / 2) (a * Real.sqrt 3 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ a / 2)
      MeasureTheory.volume (a / 2) (a * Real.sqrt 3 / 2) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, integral_sqrt_sq_sub_sq ha,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Exact 2D Lebesgue Measure of `Ω₀(a)` in the Centered Square `[-a/2, a/2]²`**
(`paper.md`, Section 4, line 144):
`volume.real ((AABB.centeredRect a a ha ha).omega0 a) = a² * (π / 3 - √3 + 1)`. -/
public theorem volume_omega0_centeredSquare {a : ℝ} (ha : 0 ≤ a) :
    MeasureTheory.volume.real ((AABB.centeredRect a a ha ha).omega0 a) =
      a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1) := by
  set B := AABB.centeredRect a a ha ha
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hempty : B.omega0 0 = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hlt := (AABB.mem_omega0_iff.mp hp).2 (fun _ ↦ false)
      linarith [dist_nonneg (x := p) (y := B.corner (fun _ ↦ false))]
    rw [hempty]
    simp
  · let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    let c : ℝ := (Real.sqrt 3 - 1) * a / 2
    let h : ℝ → ℝ := fun x ↦ Real.sqrt (a ^ 2 - (|x| + a / 2) ^ 2) - a / 2
    have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3_lt2 : Real.sqrt 3 < 2 := by
      calc
        Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hc_pos : 0 < c := by dsimp only [c]; nlinarith
    have hc_lt : c < a / 2 := by dsimp only [c]; nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpre : B.omega0 a = e ⁻¹' regionBetween (fun x ↦ -h x) h (Set.Ioo (-c) c) := by
      ext p
      have he0 : (e p).1 = p 0 := rfl
      have he1 : (e p).2 = p 1 := rfl
      have hcorner_max : ∀ s : Fin 2 → Bool,
          distSq p (B.corner s) ≤ (|p 0| + a / 2) ^ 2 + (|p 1| + a / 2) ^ 2 := by
        intro s
        rw [distSq_fin2, AABB.corner_apply, AABB.corner_apply,
          show B = AABB.centeredRect a a ha ha from rfl,
          AABB.centeredRect_lo_zero, AABB.centeredRect_hi_zero,
          AABB.centeredRect_lo_one, AABB.centeredRect_hi_one]
        have h0 : (p 0 - if s 0 then a / 2 else -a / 2) ^ 2 ≤ (|p 0| + a / 2) ^ 2 := by
          cases s 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · have := neg_abs_le (p 0); have := le_abs_self (p 0); nlinarith
          · have := neg_abs_le (p 0); have := le_abs_self (p 0); nlinarith
        have h1 : (p 1 - if s 1 then a / 2 else -a / 2) ^ 2 ≤ (|p 1| + a / 2) ^ 2 := by
          cases s 1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · have := neg_abs_le (p 1); have := le_abs_self (p 1); nlinarith
          · have := neg_abs_le (p 1); have := le_abs_self (p 1); nlinarith
        linarith
      have hexists_corner : ∃ s : Fin 2 → Bool,
          distSq p (B.corner s) = (|p 0| + a / 2) ^ 2 + (|p 1| + a / 2) ^ 2 := by
        refine ⟨fun i ↦ decide (p i < 0), ?_⟩
        rw [distSq_fin2, AABB.corner_apply, AABB.corner_apply,
          show B = AABB.centeredRect a a ha ha from rfl,
          AABB.centeredRect_lo_zero, AABB.centeredRect_hi_zero,
          AABB.centeredRect_lo_one, AABB.centeredRect_hi_one]
        have h0 : (p 0 - if decide (p 0 < 0) then a / 2 else -a / 2) ^ 2 = (|p 0| + a / 2) ^ 2 := by
          by_cases hp0 : p 0 < 0
          · simp only [decide_eq_true hp0, ↓reduceIte, abs_of_neg hp0]; ring
          · simp only [decide_eq_false hp0, Bool.false_eq_true, ↓reduceIte,
              abs_of_nonneg (not_lt.mp hp0)]
            ring
        have h1 : (p 1 - if decide (p 1 < 0) then a / 2 else -a / 2) ^ 2 = (|p 1| + a / 2) ^ 2 := by
          by_cases hp1 : p 1 < 0
          · simp only [decide_eq_true hp1, ↓reduceIte, abs_of_neg hp1]; ring
          · simp only [decide_eq_false hp1, Bool.false_eq_true, ↓reduceIte,
              abs_of_nonneg (not_lt.mp hp1)]
            ring
        rw [h0, h1]
      simp only [Set.mem_preimage, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo, he0, he1]
      constructor
      · intro hp
        rw [AABB.mem_omega0_iff] at hp
        obtain ⟨s, hs⟩ := hexists_corner
        have hlt_a : dist p (B.corner s) < a := hp.2 s
        have hsq_lt : (|p 0| + a / 2) ^ 2 + (|p 1| + a / 2) ^ 2 < a ^ 2 := by
          rw [← hs, distSq_eq_dist_sq]
          exact sq_lt_sq' (by linarith [dist_nonneg (x := p) (y := B.corner s)]) hlt_a
        have hp0_sq : (|p 0| + a / 2) ^ 2 < (a * Real.sqrt 3 / 2) ^ 2 := by
          have hrhs : (a * Real.sqrt 3 / 2) ^ 2 = 3 / 4 * a ^ 2 := by
            calc
              (a * Real.sqrt 3 / 2) ^ 2 = a ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
              _ = 3 / 4 * a ^ 2 := by rw [hsq3]; ring
          rw [hrhs]
          have : (a / 2) ^ 2 ≤ (|p 1| + a / 2) ^ 2 := by nlinarith [abs_nonneg (p 1)]
          linarith
        have hp0_lt : |p 0| + a / 2 < a * Real.sqrt 3 / 2 := by
          by_contra hge
          push Not at hge
          have := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hge
          linarith
        have hpc : |p 0| < c := by dsimp only [c]; linarith
        have hy_lt : |p 1| + a / 2 < Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) := by
          have hsub : (|p 1| + a / 2) ^ 2 < a ^ 2 - (|p 0| + a / 2) ^ 2 := by linarith
          calc
            |p 1| + a / 2 = Real.sqrt ((|p 1| + a / 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
            _ < Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg _) hsub
        have habs_y : |p 1| < h (p 0) := by dsimp only [h]; linarith
        exact ⟨abs_lt.mp hpc, abs_lt.mp habs_y⟩
      · rintro ⟨hx, hy⟩
        have hpc : |p 0| < c := abs_lt.mpr hx
        have habs_y : |p 1| < h (p 0) := abs_lt.mpr hy
        have hx_le : |p 0| ≤ a / 2 := by linarith
        have hpos_rad : 0 ≤ a ^ 2 - (|p 0| + a / 2) ^ 2 := by
          have h1 : |p 0| + a / 2 < a * Real.sqrt 3 / 2 := by dsimp only [c] at hpc; linarith
          have h2 : (|p 0| + a / 2) ^ 2 ≤ (a * Real.sqrt 3 / 2) ^ 2 :=
            sq_le_sq₀ (by positivity) (by positivity) |>.mpr (le_of_lt h1)
          have hrhs : (a * Real.sqrt 3 / 2) ^ 2 = 3 / 4 * a ^ 2 := by
            calc
              (a * Real.sqrt 3 / 2) ^ 2 = a ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
              _ = 3 / 4 * a ^ 2 := by rw [hsq3]; ring
          nlinarith
        have hsqrt_le : Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) ≤ a := by
          calc
            Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) ≤ Real.sqrt (a ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|p 0| + a / 2)])
            _ = a := Real.sqrt_sq (le_of_lt ha_pos)
        have hy_le : |p 1| ≤ a / 2 := by dsimp only [h] at habs_y; linarith
        have hsq_lt : (|p 0| + a / 2) ^ 2 + (|p 1| + a / 2) ^ 2 < a ^ 2 := by
          have h1 : |p 1| + a / 2 < Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) := by
            dsimp only [h] at habs_y; linarith
          have h2 : (|p 1| + a / 2) ^ 2 < Real.sqrt (a ^ 2 - (|p 0| + a / 2) ^ 2) ^ 2 :=
            sq_lt_sq'
              (by linarith [abs_nonneg (p 1), Real.sqrt_nonneg (a ^ 2 - (|p 0| + a / 2) ^ 2)]) h1
          rw [Real.sq_sqrt hpos_rad] at h2
          linarith
        rw [AABB.mem_omega0_iff]
        refine ⟨?_, fun s ↦ ?_⟩
        · rw [AABB.mem_box_iff, Fin.forall_fin_two,
            show B = AABB.centeredRect a a ha ha from rfl,
            AABB.centeredRect_lo_zero, AABB.centeredRect_hi_zero,
            AABB.centeredRect_lo_one, AABB.centeredRect_hi_one]
          have hx' := abs_le.mp hx_le
          have hy' := abs_le.mp hy_le
          exact ⟨⟨by linarith, hx'.2⟩, ⟨by linarith, hy'.2⟩⟩
        · have hdsq : distSq p (B.corner s) < a ^ 2 := lt_of_le_of_lt (hcorner_max s) hsq_lt
          by_contra hge
          push Not at hge
          have := (le_distSq_iff_sqrt_le (le_of_lt ha_pos)).mpr hge
          linarith
    have hcont_h : Continuous h := by dsimp only [h]; fun_prop
    have hf_int : MeasureTheory.IntegrableOn (fun x ↦ -h x) (Set.Ioo (-c) c) MeasureTheory.volume :=
      (hcont_h.neg.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hg_int : MeasureTheory.IntegrableOn h (Set.Ioo (-c) c) MeasureTheory.volume :=
      (hcont_h.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hle_fg : ∀ x ∈ Set.Ioo (-c) c, -h x ≤ h x := by
      intro x hx
      have hxc : |x| < c := abs_lt.mpr hx
      have h1 : |x| + a / 2 < a * Real.sqrt 3 / 2 := by dsimp only [c] at hxc; linarith
      have h2 : (|x| + a / 2) ^ 2 ≤ 3 / 4 * a ^ 2 := by
        have hsq := sq_le_sq₀ (by positivity) (by positivity) |>.mpr (le_of_lt h1)
        have hrhs : (a * Real.sqrt 3 / 2) ^ 2 = 3 / 4 * a ^ 2 := by
          calc
            (a * Real.sqrt 3 / 2) ^ 2 = a ^ 2 * Real.sqrt 3 ^ 2 / 4 := by ring
            _ = 3 / 4 * a ^ 2 := by rw [hsq3]; ring
        linarith
      have hnn : 0 ≤ h x := by
        dsimp only [h]
        have h3 : (a / 2) ^ 2 ≤ a ^ 2 - (|x| + a / 2) ^ 2 := by linarith
        have h4 : a / 2 ≤ Real.sqrt (a ^ 2 - (|x| + a / 2) ^ 2) := by
          calc
            a / 2 = Real.sqrt ((a / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (a ^ 2 - (|x| + a / 2) ^ 2) := Real.sqrt_le_sqrt h3
        linarith
      linarith
    have hmeas_reg : MeasurableSet (regionBetween (fun x ↦ -h x) h (Set.Ioo (-c) c)) :=
      measurableSet_regionBetween hcont_h.neg.measurable hcont_h.measurable measurableSet_Ioo
    have hvol :
        MeasureTheory.volume (B.omega0 a) =
          ENNReal.ofReal (∫ x in Set.Ioo (-c) c, (h - fun y ↦ -h y) x) := by
      rw [hpre, hmp.measure_preimage hmeas_reg.nullMeasurableSet]
      exact volume_regionBetween_eq_integral hf_int hg_int measurableSet_Ioo hle_fg
    have hint_eq :
        (∫ x in Set.Ioo (-c) c, (h - fun y ↦ -h y) x) =
          a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1) := by
      have hsub_eq : (fun x ↦ (h - fun y ↦ -h y) x) = fun x ↦ 2 * h x := by
        ext x; simp only [Pi.sub_apply]; ring
      rw [hsub_eq,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -c ≤ c),
        intervalIntegral.integral_const_mul]
      have hsplit :
          ∫ x in (-c)..c, h x = (∫ x in (-c)..0, h x) + ∫ x in (0 : ℝ)..c, h x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_h.intervalIntegrable _ _) (hcont_h.intervalIntegrable _ _)).symm
      have heven : ∫ x in (-c)..0, h x = ∫ x in (0 : ℝ)..c, h x := by
        have hneg := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := c)
        simp only [neg_zero] at hneg
        have hcongr : ∫ x in (0 : ℝ)..c, h (-x) = ∫ x in (0 : ℝ)..c, h x := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [h, abs_neg]
        linarith
      have hpos_int :
          ∫ x in (0 : ℝ)..c, h x =
            ∫ u in (a / 2)..(a * Real.sqrt 3 / 2), (Real.sqrt (a ^ 2 - u ^ 2) - a / 2) := by
        have hcongr :
            ∫ x in (0 : ℝ)..c, h x =
              ∫ x in (0 : ℝ)..c, (Real.sqrt (a ^ 2 - (x + a / 2) ^ 2) - a / 2) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le (le_of_lt hc_pos)] at hx
          simp only [h, abs_of_nonneg hx.1]
        rw [hcongr, intervalIntegral.integral_comp_add_right
          (f := fun u : ℝ ↦ Real.sqrt (a ^ 2 - u ^ 2) - a / 2) (a / 2)]
        have hlo : (0 : ℝ) + a / 2 = a / 2 := by ring
        have hhi : c + a / 2 = a * Real.sqrt 3 / 2 := by dsimp only [c]; ring
        rw [hlo, hhi]
      rw [hsplit, heven, hpos_int]
      have := omega0_square_area_integral ha
      linarith
    rw [MeasureTheory.measureReal_def, hvol, hint_eq, ENNReal.toReal_ofReal]
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have h3 : Real.sqrt 3 < 1.733 := by
      have hsq : (3 : ℝ) < 1.733 ^ 2 := by norm_num
      calc
        Real.sqrt 3 < Real.sqrt (1.733 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
        _ = 1.733 := Real.sqrt_sq (by norm_num)
    have hfac : 0 ≤ Real.pi / 3 - Real.sqrt 3 + 1 := by linarith
    exact mul_nonneg (sq_nonneg a) hfac

/-- **Exact Surviving Fraction `q` and Initial Brute-Force Speed-Up `1 / q²`**
(repaired version of `paper.md`, Section 4, lines 146–153):
`(a² - a² (π / 3 - √3 + 1)) / a² = √3 - π / 3 ∈ (0.684, 0.685)` and
`1 / (√3 - π / 3)² ∈ (2.13, 2.14)`. -/
public theorem surviving_fraction_eq_and_bounds {a : ℝ} (ha : 0 < a) :
    (a ^ 2 - a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1)) / a ^ 2 = Real.sqrt 3 - Real.pi / 3 ∧
      (0.684 < Real.sqrt 3 - Real.pi / 3 ∧ Real.sqrt 3 - Real.pi / 3 < 0.685) ∧
      (2.13 < 1 / (Real.sqrt 3 - Real.pi / 3) ^ 2 ∧
        1 / (Real.sqrt 3 - Real.pi / 3) ^ 2 < 2.14) := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have h3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
    have hsq : (1.732 : ℝ) ^ 2 < 3 := by norm_num
    calc
      (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) hsq
  have h3_lt : Real.sqrt 3 < (1.7321 : ℝ) := by
    have hsq : (3 : ℝ) < 1.7321 ^ 2 := by norm_num
    calc
      Real.sqrt 3 < Real.sqrt (1.7321 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
      _ = 1.7321 := Real.sqrt_sq (by norm_num)
  have hq_lo : 0.684 < Real.sqrt 3 - Real.pi / 3 := by linarith
  have hq_hi : Real.sqrt 3 - Real.pi / 3 < 0.685 := by linarith
  have hq_pos : 0 < Real.sqrt 3 - Real.pi / 3 := by linarith
  refine ⟨?_, ⟨hq_lo, hq_hi⟩, ?_, ?_⟩
  · have ha2 : a ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha)
    field_simp [ha2]
    ring
  · rw [lt_div_iff₀ (sq_pos_of_pos hq_pos)]
    nlinarith
  · rw [div_lt_iff₀ (sq_pos_of_pos hq_pos)]
    nlinarith

/-! ### Compiling Counterexamples for `README.md` (`## Formalization Notes`) -/

/-- **Counterexample to `paper.md`, Section 4, line 144**:
the printed integral `∫_{a/2}^{a√3/2} √(a² - x²) dx` equals `(π/12) a²`, which is strictly less
than `a² (π/3 - √3 + 1)` for every `a > 0` (the factor `4` and `- a / 2` term were omitted). -/
public theorem counterexample_line144_integral_formula {a : ℝ} (ha : 0 < a) :
    ∫ x in (a / 2)..(a * Real.sqrt 3 / 2), Real.sqrt (a ^ 2 - x ^ 2) ≠
      a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1) := by
  rw [integral_sqrt_sq_sub_sq (le_of_lt ha)]
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have h3 : Real.sqrt 3 < 1.733 := by
    calc
      Real.sqrt 3 < Real.sqrt (1.733 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.733 := Real.sqrt_sq (by norm_num)
  have hlt : Real.pi / 12 < Real.pi / 3 - Real.sqrt 3 + 1 := by linarith
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hmul : Real.pi / 12 * a ^ 2 < a ^ 2 * (Real.pi / 3 - Real.sqrt 3 + 1) := by nlinarith
  exact ne_of_lt hmul

/-- **Counterexample to `paper.md`, Section 4, line 148**:
the printed expression `π / 3 - √3` is strictly negative (approx. `-0.685`), whereas the
surviving fraction is `√3 - π / 3 ≈ 0.685`. -/
public theorem counterexample_line148_sign_q :
    Real.pi / 3 - Real.sqrt 3 < 0 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h3 : (1.732 : ℝ) < Real.sqrt 3 := by
    calc
      (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Counterexample to `paper.md`, Section 4, line 157 (inequality direction)**:
for every `0 < a < b`, `√(a² + (b / 2)²) > (√5 / 2) * a`, refuting the printed bound
`dd = √(a² + (b / 2)²) ≤ (√5 / 2) * a for a ≤ b` (the condition should be `b ≤ a`). -/
public theorem counterexample_line157_dd_ineq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.sqrt 5 / 2 * a < Real.sqrt (a ^ 2 + (b / 2) ^ 2) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 5 / 2 * a) ^ 2 < a ^ 2 + (b / 2) ^ 2 := by
    have hlhs : (Real.sqrt 5 / 2 * a) ^ 2 = 5 / 4 * a ^ 2 := by
      calc
        (Real.sqrt 5 / 2 * a) ^ 2 = Real.sqrt 5 ^ 2 / 4 * a ^ 2 := by ring
        _ = 5 / 4 * a ^ 2 := by rw [h5]
    rw [hlhs]
    nlinarith
  calc
    Real.sqrt 5 / 2 * a = Real.sqrt ((Real.sqrt 5 / 2 * a) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ < Real.sqrt (a ^ 2 + (b / 2) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Variant of Algorithm 2 using the paper's unsymmetrized threshold
`paperNeighborThreshold² = a² + (b / 2)²` in Step 6 (`paper.md`, line 157). -/
public noncomputable def unsymmetrizedFastMaxDistSqPts {N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if hN : 0 < N then
    let B := AABB.ofPts hN pts
    let st := runStep5 hN pts
    let d₃ := st.distSqAfter24
    if d₃ ≤ B.paperNeighborThreshold ^ 2 then
      let r1 := reduceRegion pts B .q1 d₃ st.omega1
      let r2 := reduceRegion pts B .q2 d₃ st.omega2
      let r3 := reduceRegion pts B .q3 d₃ st.omega3
      let r4 := reduceRegion pts B .q4 d₃ st.omega4
      max d₃ (max (max (sDistSqPts pts r1 r2) (sDistSqPts pts r2 r3))
                  (max (sDistSqPts pts r3 r4) (sDistSqPts pts r4 r1)))
    else
      d₃
  else
    0

/-- **Counterexample to Unsymmetrized Step 6 Threshold (`paper.md`, Section 4, line 157)**:
on a concrete 7-point configuration inside `[-1, 1] × [-5, 5]` (`a = 2 < b = 10`), the true
squared diameter is `100.2404` (attained in vertically adjacent quadrants `Ω₁, Ω₄`), which the
repaired `fastMaxDistPts` finds exactly, whereas skipping Step 6 via `d > √(a² + (b / 2)²) = √29`
returns `100.111225 < diam²`. -/
public theorem counterexample_line157_unsymmetrized_dd_misses_diam :
    let pts : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
      ![mkE2 (-1) 0, mkE2 1 0, mkE2 (1 / 2) 5, mkE2 (1 / 2) (-5),
        mkE2 (1 / 10) (499 / 100), mkE2 (9 / 10) (-499 / 100), mkE2 1 (-4975 / 1000)]
    unsymmetrizedFastMaxDistSqPts pts < Metric.diam (Set.range pts) ^ 2 ∧
      fastMaxDistPts pts = Metric.diam (Set.range pts) := by
  intro pts
  have hN : (0 : ℕ) < 7 := by decide
  set B := AABB.ofPts hN pts
  have hlo0 : B.lo 0 = -1 := by
    apply le_antisymm
    · have h := AABB.ofPts_lo_le hN pts 0 0
      change B.lo 0 ≤ pts 0 0 at h
      have hp : pts 0 0 = -1 := by simp [pts]
      linarith
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts] <;> norm_num
  have hhi0 : B.hi 0 = 1 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts] <;> norm_num
    · have h := AABB.le_ofPts_hi hN pts 1 0
      change pts 1 0 ≤ B.hi 0 at h
      have hp : pts 1 0 = 1 := by simp [pts]
      linarith
  have hlo1 : B.lo 1 = -5 := by
    apply le_antisymm
    · have h := AABB.ofPts_lo_le hN pts 3 1
      change B.lo 1 ≤ pts 3 1 at h
      have hp : pts 3 1 = -5 := by simp [pts]
      linarith
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts] <;> norm_num
  have hhi1 : B.hi 1 = 5 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts] <;> norm_num
    · have h := AABB.le_ofPts_hi hN pts 2 1
      change pts 2 1 ≤ B.hi 1 at h
      have hp : pts 2 1 = 5 := by simp [pts]
      linarith
  have hc0 : B.center 0 = 0 := by rw [AABB.center_apply, hlo0, hhi0]; ring
  have hc1 : B.center 1 = 0 := by rw [AABB.center_apply, hlo1, hhi1]; ring
  have hside0 : B.side 0 = 2 := by rw [AABB.side_eq_sub, hlo0, hhi0]; ring
  have hside1 : B.side 1 = 10 := by rw [AABB.side_eq_sub, hlo1, hhi1]; ring
  have hpaperSq : B.paperNeighborThreshold ^ 2 = 29 := by
    rw [AABB.paperNeighborThreshold_eq, hside0, hside1, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdiam_ge : (1002404 / 10000 : ℝ) ≤ Metric.diam (Set.range pts) ^ 2 := by
    have h45 : distSq (pts 4) (pts 5) = 1002404 / 10000 := by
      rw [distSq_fin2]
      simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one]
      norm_num
    rw [← h45, distSq_eq_dist_sq]
    exact sq_le_sq₀ dist_nonneg Metric.diam_nonneg |>.mpr
      (Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨4, rfl⟩ ⟨5, rfl⟩)
  have hq0 : B.quadrantOf (pts 0) = .q2 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]
  have hq1 : B.quadrantOf (pts 1) = .q1 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]
  have hq2 : B.quadrantOf (pts 2) = .q1 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]
  have hq3 : B.quadrantOf (pts 3) = .q4 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]
  have hq4 : B.quadrantOf (pts 4) = .q1 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]; norm_num
  have hq5 : B.quadrantOf (pts 5) = .q4 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]; norm_num
  have hq6 : B.quadrantOf (pts 6) = .q4 := by
    rw [AABB.quadrantOf_eq_iff, hc0, hc1]; simp [pts]; norm_num
  have hnot5_ext : (5 : Fin 7) ∉ extremeIndices hN pts := by
    rw [mem_extremeIndices_iff]
    push Not
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hle := argminFin_le hN (fun i ↦ pts i 0) 0
      rw [← h] at hle
      simp [pts] at hle; norm_num at hle
    · intro h
      have hle := le_argmaxFin hN (fun i ↦ pts i 0) 1
      rw [← h] at hle
      simp [pts] at hle; norm_num at hle
    · intro h
      have hle := argminFin_le hN (fun i ↦ pts i 1) 3
      rw [← h] at hle
      simp [pts] at hle; norm_num at hle
    · intro h
      have hle := le_argmaxFin hN (fun i ↦ pts i 1) 2
      rw [← h] at hle
      simp [pts] at hle; norm_num at hle
    · intro q h
      cases q
      · have hle := le_argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q1)) 3
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q1_zero, Quadrant.toSign_q1_one, ↓reduceIte, hhi0, hhi1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := le_argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q2)) 6
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q2_zero, Quadrant.toSign_q2_one, Bool.false_eq_true, ↓reduceIte,
          hlo0, hhi1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := le_argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q3)) 2
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q3_zero, Quadrant.toSign_q3_one, Bool.false_eq_true, ↓reduceIte,
          hlo0, hlo1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := le_argmaxFin hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q4)) 4
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q4_zero, Quadrant.toSign_q4_one, Bool.false_eq_true, ↓reduceIte,
          hhi0, hlo1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
    · intro q h
      cases q
      · have hle := argminFin_le hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q1)) 2
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q1_zero, Quadrant.toSign_q1_one, ↓reduceIte, hhi0, hhi1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := argminFin_le hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q2)) 4
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q2_zero, Quadrant.toSign_q2_one, Bool.false_eq_true, ↓reduceIte,
          hlo0, hhi1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := argminFin_le hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q3)) 3
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q3_zero, Quadrant.toSign_q3_one, Bool.false_eq_true, ↓reduceIte,
          hlo0, hlo1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
      · have hle := argminFin_le hN (fun i ↦ distSq (pts i) (B.quadrantCorner .q4)) 6
        rw [← h] at hle
        rw [distSq_fin2, distSq_fin2, AABB.quadrantCorner_eq_corner,
          AABB.corner_apply, AABB.corner_apply] at hle
        simp only [Quadrant.toSign_q4_zero, Quadrant.toSign_q4_one, Bool.false_eq_true, ↓reduceIte,
          hhi0, hlo1] at hle
        simp only [pts, Fin.isValue, Matrix.cons_val, mkE2_apply_zero, mkE2_apply_one] at hle
        norm_num at hle
  have hnot5_pair : ∀ i j : Fin 7, i ≠ 5 → j ≠ 5 →
      distSq (pts i) (pts j) ≤ 1002 / 10 := by
    intro i j hi hj
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hi rfl)
      | exact False.elim (hj rfl)
      | (rw [distSq_fin2]; simp [pts]; norm_num)
  have hd0_le : initialDistSq hN pts ≤ 1002 / 10 := by
    rw [initialDistSq_eq, sDistSqPts_le_iff (by norm_num)]
    intro i hi j hj
    exact hnot5_pair i j (fun h ↦ hnot5_ext (h ▸ hi)) (fun h ↦ hnot5_ext (h ▸ hj))
  have h6_mem_reg4 : (6 : Fin 7) ∈ initialRegion hN pts .q4 := by
    rw [mem_initialRegion_iff]
    refine ⟨hq6, le_trans hd0_le ?_⟩
    rw [distSq_fin2, AABB.quadrantOppositeCorner_eq_oppositeCorner,
      AABB.oppositeCorner_apply, AABB.oppositeCorner_apply]
    simp only [Quadrant.toSign_q4_zero, Quadrant.toSign_q4_one, Bool.false_eq_true, ↓reduceIte]
    change (1002 / 10 : ℝ) ≤ (pts 6 0 - B.lo 0) ^ 2 + (pts 6 1 - B.hi 1) ^ 2
    rw [hlo0, hhi1]
    have hp60 : pts 6 0 = 1 := by simp [pts]
    have hp61 : pts 6 1 = -4975 / 1000 := by simp [pts]
    rw [hp60, hp61]
    norm_num
  have hnot5_XX : (5 : Fin 7) ∉ regionExtremes hN pts := by
    rw [mem_regionExtremes_iff]
    rintro ⟨q, hq⟩
    have hmem := argmaxIn_mem hq
    rw [mem_initialRegion_iff] at hmem
    have hq_eq : q = .q4 := hmem.1.symm.trans hq5
    subst hq_eq
    have hspec := (argmaxIn_eq_some_iff.mp hq).2.1 6 h6_mem_reg4
    rw [distSq_fin2, distSq_fin2, AABB.quadrantOppositeCorner_eq_oppositeCorner,
      AABB.oppositeCorner_apply, AABB.oppositeCorner_apply] at hspec
    simp only [Quadrant.toSign_q4_zero, Quadrant.toSign_q4_one, Bool.false_eq_true,
      ↓reduceIte] at hspec
    change (pts 6 0 - B.lo 0) ^ 2 + (pts 6 1 - B.hi 1) ^ 2 ≤
      (pts 5 0 - B.lo 0) ^ 2 + (pts 5 1 - B.hi 1) ^ 2 at hspec
    rw [hlo0, hhi1] at hspec
    have hp50 : pts 5 0 = 9 / 10 := by simp [pts]
    have hp51 : pts 5 1 = -499 / 100 := by simp [pts]
    have hp60 : pts 6 0 = 1 := by simp [pts]
    have hp61 : pts 6 1 = -4975 / 1000 := by simp [pts]
    rw [hp50, hp51, hp60, hp61] at hspec
    norm_num at hspec
  have hd1_le : afterStep4DistSq hN pts ≤ 1002 / 10 := by
    rw [afterStep4DistSq_eq]
    refine max_le hd0_le ?_
    rw [sDistSqPts_le_iff (by norm_num)]
    intro i hi j hj
    exact hnot5_pair i j (fun h ↦ hnot5_XX (h ▸ hi)) (fun h ↦ hnot5_XX (h ▸ hj))
  have hreg3_empty : initialRegion hN pts .q3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_initialRegion_iff] at hi
    have hqi : B.quadrantOf (pts i) = .q3 := hi.1
    fin_cases i
    · change B.quadrantOf (pts 0) = .q3 at hqi; rw [hq0] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 1) = .q3 at hqi; rw [hq1] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 2) = .q3 at hqi; rw [hq2] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 3) = .q3 at hqi; rw [hq3] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 4) = .q3 at hqi; rw [hq4] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 5) = .q3 at hqi; rw [hq5] at hqi; exact Quadrant.noConfusion hqi
    · change B.quadrantOf (pts 6) = .q3 at hqi; rw [hq6] at hqi; exact Quadrant.noConfusion hqi
  have hd2_le : (runStep5 hN pts).distSqAfter13 ≤ 1002 / 10 := by
    rw [runStep5_distSqAfter13_eq]
    refine max_le hd1_le ?_
    rw [sDistSqPts_le_iff (by norm_num)]
    intro _ _ j hj
    have hj3 : j ∈ initialRegion hN pts .q3 := by
      rw [runStep5_omega3_eq] at hj
      exact reduceRegion_subset hj
    rw [hreg3_empty] at hj3
    exact False.elim (Finset.notMem_empty j hj3)
  have hd3_le : (runStep5 hN pts).distSqAfter24 ≤ 1002 / 10 := by
    rw [runStep5_distSqAfter24_eq]
    refine max_le hd2_le ?_
    rw [sDistSqPts_le_iff (by norm_num)]
    intro i hi j _
    have hi2 : i ∈ initialRegion hN pts .q2 := by
      rw [runStep5_omega2_eq] at hi
      exact reduceRegion_subset hi
    rw [mem_initialRegion_iff] at hi2
    have hqi : B.quadrantOf (pts i) = .q2 := hi2.1
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · change B.quadrantOf (pts 1) = .q2 at hqi; rw [hq1] at hqi; exact Quadrant.noConfusion hqi
      · change B.quadrantOf (pts 2) = .q2 at hqi; rw [hq2] at hqi; exact Quadrant.noConfusion hqi
      · change B.quadrantOf (pts 3) = .q2 at hqi; rw [hq3] at hqi; exact Quadrant.noConfusion hqi
      · change B.quadrantOf (pts 4) = .q2 at hqi; rw [hq4] at hqi; exact Quadrant.noConfusion hqi
      · change B.quadrantOf (pts 5) = .q2 at hqi; rw [hq5] at hqi; exact Quadrant.noConfusion hqi
      · change B.quadrantOf (pts 6) = .q2 at hqi; rw [hq6] at hqi; exact Quadrant.noConfusion hqi
    subst hi0
    fin_cases j <;>
      (rw [distSq_fin2]; simp only [pts, Fin.isValue, Matrix.cons_val,
        mkE2_apply_zero, mkE2_apply_one]; norm_num)
  have hd3_ge100 : (100 : ℝ) ≤ (runStep5 hN pts).distSqAfter24 := by
    have hside : (100 : ℝ) ≤ initialDistSq hN pts := by
      have hms := initialDistSq_ge_max_side_sq hN pts
      rw [show AABB.ofPts hN pts = B from rfl, hside0, hside1] at hms
      have : max (2 : ℝ) 10 = 10 := by norm_num
      rw [this] at hms
      linarith
    have h1 : initialDistSq hN pts ≤ afterStep4DistSq hN pts := by
      rw [afterStep4DistSq_eq]; exact le_max_left _ _
    have h2 : afterStep4DistSq hN pts ≤ (runStep5 hN pts).distSqAfter13 := by
      rw [runStep5_distSqAfter13_eq]; exact le_max_left _ _
    have h3 : (runStep5 hN pts).distSqAfter13 ≤ (runStep5 hN pts).distSqAfter24 := by
      rw [runStep5_distSqAfter24_eq]; exact le_max_left _ _
    linarith
  have hunsym : unsymmetrizedFastMaxDistSqPts pts = (runStep5 hN pts).distSqAfter24 := by
    simp only [unsymmetrizedFastMaxDistSqPts, hN, ↓reduceDIte]
    have hnot : ¬ (runStep5 hN pts).distSqAfter24 ≤ B.paperNeighborThreshold ^ 2 := by
      rw [hpaperSq]; linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
  refine ⟨?_, fastMaxDistPts_eq_diam pts⟩
  rw [hunsym]
  linarith

/-- **Counterexample to `paper.md`, Section 2, Table 1 (`1 / 2` vs `1 / 4` factor)**:
for any positive AABB sides `a, b > 0`, the sharp adjacent-quadrant squared bound
`max(a, b)² + (min(a, b) / 2)²` is strictly smaller than the Table 1 expression
`max(a, b)² + (1 / 2) * min(a, b)²`. -/
public theorem counterexample_table1_half_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max a b ^ 2 + (min a b / 2) ^ 2 < max a b ^ 2 + (1 / 2) * min a b ^ 2 := by
  have hm : 0 < min a b := lt_min ha hb
  nlinarith

/-- **Counterexample to Literal Step 3 (`d_M := d`) in `paper.md`, Algorithm 2, line 203**:
on the 4-point cross `{(-1, 0), (1, 0), (0, -1), (0, 1)}` with tight AABB `[-1, 1]²` and true
diameter `2` (`diam² = 4`), the squared distance from `(1, 0)` to its opposite AABB corner
`(-1, -1)` is `5 > 4 = diam²`, so overwriting the global lower bound `d_M` with opposite-corner
distance yields a value strictly exceeding `diam²`. -/
public theorem counterexample_alg2_step3_corner_overwrite :
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![mkE2 (-1) 0, mkE2 1 0, mkE2 0 (-1), mkE2 0 1]
    let B := AABB.ofPts (by decide : 0 < 4) pts
    Metric.diam (Set.range pts) = 2 ∧
      distSq (pts 1) (B.oppositeCorner (B.orthantSign (pts 1))) = 5 ∧
      Metric.diam (Set.range pts) ^ 2 <
        distSq (pts 1) (B.oppositeCorner (B.orthantSign (pts 1))) := by
  intro pts B
  have hN : (0 : ℕ) < 4 := by decide
  have hdiam : Metric.diam (Set.range pts) = 2 := by
    apply le_antisymm
    · refine diam_range_le pts (by norm_num) fun i j ↦ ?_
      rw [← distSq_le_iff_le_sqrt (by norm_num)]
      fin_cases i <;> fin_cases j <;>
        (rw [distSq_fin2]; dsimp only [pts]; norm_num [mkE2_apply_zero, mkE2_apply_one])
    · have h01 : dist (pts 0) (pts 1) = 2 := by
        rw [← sqrt_distSq, distSq_fin2]
        have hsq : ((pts 0) 0 - (pts 1) 0) ^ 2 + ((pts 0) 1 - (pts 1) 1) ^ 2 = 2 ^ 2 := by
          simp only [pts, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            mkE2_apply_zero, mkE2_apply_one]
          norm_num
        rw [hsq, Real.sqrt_sq (by norm_num)]
      rw [← h01]
      exact Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨0, rfl⟩ ⟨1, rfl⟩
  have hlo0 : B.lo 0 = -1 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le hN pts 0 0
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi0 : B.hi 0 = 1 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
    · simpa [pts] using AABB.le_ofPts_hi hN pts 1 0
  have hlo1 : B.lo 1 = -1 := by
    apply le_antisymm
    · simpa [pts] using AABB.ofPts_lo_le hN pts 2 1
    · rw [AABB.ofPts_lo_eq_inf']
      exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
  have hhi1 : B.hi 1 = 1 := by
    apply le_antisymm
    · rw [AABB.ofPts_hi_eq_sup']
      exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [pts]
    · simpa [pts] using AABB.le_ofPts_hi hN pts 3 1
  have hc0 : B.center 0 = 0 := by rw [AABB.center_apply, hlo0, hhi0]; ring
  have hc1 : B.center 1 = 0 := by rw [AABB.center_apply, hlo1, hhi1]; ring
  have hs0 : B.orthantSign (pts 1) 0 = true := by
    rw [B.orthantSign_eq_true_iff, hc0]; simp [pts]
  have hs1 : B.orthantSign (pts 1) 1 = true := by
    rw [B.orthantSign_eq_true_iff, hc1]; simp [pts]
  have h5 : distSq (pts 1) (B.oppositeCorner (B.orthantSign (pts 1))) = 5 := by
    rw [distSq_fin2, AABB.oppositeCorner_apply, AABB.oppositeCorner_apply, hs0, hs1]
    simp only [↓reduceIte, hlo0, hlo1]
    simp only [pts, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mkE2_apply_zero, mkE2_apply_one]
    norm_num
  refine ⟨hdiam, h5, ?_⟩
  rw [hdiam, h5]
  norm_num

/-- **Counterexample to `paper.md`, Section 2, Table 1 (`E³` entry, line 101)**:
Table 1 prints `d₁² = max{a, b, c}² + (1 / 2) * min{a, b, c}²` for `E³`. On the box
`[0, 10] × [0, 10] × [0, 2]`, the points `p = (0, 0, 0)` and `q = (10, 4, 0)` lie in
face-adjacent octants (sharing both `y < 5` and `z < 1`), yet their squared distance is
`116 > 102 = max{10, 10, 2}² + (1 / 2) * min{10, 10, 2}²` (and `116 > 101` for factor `1 / 4`). -/
public theorem counterexample_table1_E3_d1 :
    let B : AABB 3 := ⟨![0, 0, 0], ![10, 10, 2], fun i ↦ by fin_cases i <;> norm_num⟩
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 4, 0]
    p ∈ B.box ∧ q ∈ B.box ∧
      B.orthantSign p 1 = B.orthantSign q 1 ∧
      B.orthantSign p 2 = B.orthantSign q 2 ∧
      max (B.side 0) (max (B.side 1) (B.side 2)) ^ 2 +
        (1 / 2) * min (B.side 0) (min (B.side 1) (B.side 2)) ^ 2 < distSq p q := by
  intro B p q
  have hp : p ∈ B.box := by
    rw [AABB.mem_box_iff]
    intro i; fin_cases i <;> simp [B, p]
  have hq : q ∈ B.box := by
    rw [AABB.mem_box_iff]
    intro i; (fin_cases i <;> simp [B, q]); norm_num
  have h1 : B.orthantSign p 1 = B.orthantSign q 1 := by
    have hp1 : B.orthantSign p 1 = false := by
      rw [B.orthantSign_eq_false_iff, AABB.center_apply]; simp [B, p]
    have hq1 : B.orthantSign q 1 = false := by
      rw [B.orthantSign_eq_false_iff, AABB.center_apply]; simp [B, q]; norm_num
    rw [hp1, hq1]
  have h2 : B.orthantSign p 2 = B.orthantSign q 2 := by
    have hp2 : B.orthantSign p 2 = false := by
      rw [B.orthantSign_eq_false_iff, AABB.center_apply]; simp [B, p]
    have hq2 : B.orthantSign q 2 = false := by
      rw [B.orthantSign_eq_false_iff, AABB.center_apply]; simp [B, q]
    rw [hp2, hq2]
  refine ⟨hp, hq, h1, h2, ?_⟩
  have hs0 : B.side 0 = 10 := by rw [AABB.side_eq_sub]; simp [B]
  have hs1 : B.side 1 = 10 := by rw [AABB.side_eq_sub]; simp [B]
  have hs2 : B.side 2 = 2 := by rw [AABB.side_eq_sub]; simp [B]
  have hdist : distSq p q = 116 := by
    rw [distSq_fin3]
    dsimp only [p, q]
    norm_num
  rw [hs0, hs1, hs2, hdist]
  norm_num

end

end Papers.arxiv_2209_01543
