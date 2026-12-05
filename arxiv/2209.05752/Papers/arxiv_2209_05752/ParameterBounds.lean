module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luobin Lin, Fuquan Chen, Xianhai Huang, "On
   solution of conformal mapping for a lower half plane containing a symmetrical noncircular
   cavity", arXiv:2209.05752, https://arxiv.org/abs/2209.05752v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2209_05752.CavityGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Bounds, Linear Schedules, and Inscribed-Circle Analysis

Formalizes the cavity midpoint depth, inscribed-circle radius, conformal-mapping coefficient box
bounds, velocity box bounds, linear iteration schedules, and Particle Swarm Optimization (PSO)
hyperparameters from Lin, Chen, and Huang (`arXiv:2209.05752v1`), together with the sign-error
counterexamples and repaired theorems for the inscribed-circle radius.

## Main declarations

* `midDepth`, `inscribedRadius`, `literalEq16Radius`: Cavity midpoint depth `H_mid`, repaired
  inscribed-circle radius centered at `(0, -H_mid)`, and literal printed radius centered at
  `(0, +H_mid)`.
* `literalEq16Radius_circle_gt_midDepth`, `literalEq16Radius_benchmark_gt_midDepth`,
  `symEllipseSample_literalEq16Radius_gt_midDepth`,
  `symEllipseSample_benchmark_literalEq16Radius_gt_midDepth`: Counterexamples showing that on
  circular cavities (`0 < R < H`) and on the benchmark elliptical cavity (`A = 3, B = 2, H = 5,
  m = 90`, under both literal and symmetric sampling), the literal printed formula satisfies
  `H_mid < R_min` and makes `H_mid^2 - R_min^2 < 0`.
* `inscribedRadius_circle_eq`, `inscribedRadius_benchmark_lt_midDepth`,
  `inscribedRadius_benchmark_cMinAlpha_mem_Ioo`, `inscribedRadius_benchmark_box_nonempty`,
  `verruijtSample_inscribedRadius_eq`, `verruijtSample_literalEq16Radius_gt_midDepth`,
  `symEllipseSample_midDepth_eq`, `symEllipseSample_inscribedRadius_eq`,
  `symEllipseSample_benchmark_midDepth_eq_five`,
  `symEllipseSample_benchmark_inscribedRadius_eq_two`: Repaired theorems proving
  `inscribedRadius = R` on circular cavities (including explicit Verruijt circular cavity
  samples), `midDepth = H` and `inscribedRadius = B` on endpoint-aligned symmetric elliptical
  samples (recovering the Figure 3 values `H_mid = 5`, `R_min = 2` on the benchmark), and
  `0 < inscribedRadius < midDepth` (hence `cMinAlpha ∈ (0, 1)` and `cMin ≤ cMax`) on the
  benchmark elliptical cavity.
* `cMinAlpha`, `cMin`, `cMax`, `cMinAlpha_mem_Ioc`, `cMinAlpha_mem_Ioo`, `cMin_c0_nonpos`,
  `cMin_c0_neg`, `cMin_le_cMax`, `cMinAlpha_gt_one_of_lt`, `cMax_lt_cMin_of_lt`,
  `midpoint_c0_eq_verruijt`, `midpoint_laurent_eq_zero`: Conformal-mapping coefficient search
  bounds, ordering, box-inversion consequences when `H_mid < R_min`, and Verruijt midpoint
  identities.
* `linSched`, `inertiaSched`, `cogSched`, `socSched`, `cVelMinSched`, `cVelMaxSched`,
  `thetaVelMinSched`, `thetaVelMaxSched`, `toHorizonCoeffs`, `toHorizonCoeffs_admissible`,
  `swarmSize_benchmark`, `benchmarkCoeffs_admissible`: Linearly scheduled PSO weights and velocity
  bounds together with admissibility for `ParticleSwarm.HasAdmissibleCoeffs`.

## Source correspondence

* Section 4.1, Algorithm 4: `linSched`, `inertiaSched`, `cogSched`, `socSched`,
  `cVelMinSched`, `cVelMaxSched`, `thetaVelMinSched`, `thetaVelMaxSched`, `linSched_zero`,
  `linSched_end`, `linSched_mem_Icc_of_le`, `linSched_mem_Icc_of_ge`, `toHorizonCoeffs`,
  `toHorizonCoeffs_admissible`.
* Section 4.2, `\label{eq.14}`–`\label{eq.15}`: `cMinAlpha`, `cMin`, `cMax`, `cMinAlpha_mem_Ioc`,
  `cMinAlpha_mem_Ioo`, `cMin_c0_nonpos`, `cMin_c0_neg`, `cMin_le_cMax`,
  `cMinAlpha_gt_one_of_lt`, `cMax_lt_cMin_of_lt`, `midpoint_c0_eq_verruijt`,
  `midpoint_laurent_eq_zero`.
* Section 4.2, `\label{eq.16}` and Figure 1: `midDepth`, `inscribedRadius`,
  `literalEq16Radius`, `literalEq16Radius_circle_gt_midDepth`,
  `literalEq16Radius_benchmark_gt_midDepth`, `inscribedRadius_circle_eq`,
  `inscribedRadius_benchmark_lt_midDepth`, `verruijtSample_inscribedRadius_eq`,
  `verruijtSample_literalEq16Radius_gt_midDepth`, `symEllipseSample_midDepth_eq`,
  `symEllipseSample_inscribedRadius_eq`, `symEllipseSample_literalEq16Radius_gt_midDepth`,
  `symEllipseSample_benchmark_literalEq16Radius_gt_midDepth`.
* Section 4.2, `\label{eq.17}`–`\label{eq.20}` and Figure 3:
  `cVelMinInit`, `cVelMinEnd`, `cVelMaxInit`, `cVelMaxEnd`, `thetaVelMinInit`, `thetaVelMinEnd`,
  `thetaVelMaxInit`, `thetaVelMaxEnd`, `wInit`, `wEnd`, `d1Init`, `d1End`, `d2Init`, `d2End`,
  `defaultVTR`, `defaultNmax`, `swarmSize`, `defaultBeta`, `swarmSize_benchmark`,
  `benchmarkCoeffs_admissible`, `symEllipseSample_benchmark_midDepth_eq_five`,
  `symEllipseSample_benchmark_inscribedRadius_eq_two`.

## Source formalization notes

* In `arXiv:2209.05752v1`, Section 4.2 defines the inscribed-circle radius as
  `R_min = min sqrt((x_i^0)^2 + (y_i^0 - H_mid)^2)` with `- H_mid` instead of `+ H_mid`. Because
  the cavity lies in the lower half-plane (`y_i^0 < 0`) around `(0, -H_mid)` with `H_mid > 0`,
  subtracting `+H_mid` measures distance to `(0, +H_mid)` in the upper half-plane, yielding
  `R_min > H_mid`, a strictly negative radicand `H_mid^2 - R_min^2 < 0` in `\label{eq.14}`, and
  inverted search-box bounds `C_max[1] < C_min[1]` and `C_max[2] < C_min[2]`. Formalized in
  `literalEq16Radius_circle_gt_midDepth`, `literalEq16Radius_benchmark_gt_midDepth`,
  `symEllipseSample_literalEq16Radius_gt_midDepth`,
  `symEllipseSample_benchmark_literalEq16Radius_gt_midDepth`, and `cMax_lt_cMin_of_lt`, and repaired
  via `inscribedRadius` in `inscribedRadius_circle_eq`, `inscribedRadius_benchmark_lt_midDepth`,
  `symEllipseSample_inscribedRadius_eq`, `symEllipseSample_benchmark_midDepth_eq_five`,
  `symEllipseSample_benchmark_inscribedRadius_eq_two`, and `inscribedRadius_benchmark_box_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

open PaperLib

/-! ### 1. Midpoint Depth and Inscribed-Circle Radius -/

section InscribedCircle

/-- Midpoint depth `H_mid = |y_1^0 + y_m^0| / 2` of the discretized cavity boundary. -/
noncomputable def midDepth {m : ℕ} (hm : 0 < m) (y₀ : Fin m → ℝ) : ℝ :=
  |y₀ ⟨0, hm⟩ + y₀ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩| / 2

lemma midDepth_def {m : ℕ} (hm : 0 < m) (y₀ : Fin m → ℝ) :
    midDepth hm y₀ =
      |y₀ ⟨0, hm⟩ + y₀ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩| / 2 :=
  rfl

/-- Cavity midpoint depth is always nonnegative. -/
theorem midDepth_nonneg {m : ℕ} (hm : 0 < m) (y₀ : Fin m → ℝ) :
    0 ≤ midDepth hm y₀ := by
  rw [midDepth_def]
  positivity

/-- Inscribed-circle radius `R_min` measured from the lower-half-plane cavity center `(0, -H_mid)`
to the discrete boundary sample points `(x_i^0, y_i^0)`. -/
noncomputable def inscribedRadius {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) : ℝ :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦
    √((x₀ i) ^ 2 + (y₀ i + midDepth hm y₀) ^ 2)

lemma inscribedRadius_def {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) :
    inscribedRadius hm x₀ y₀ =
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦
        √((x₀ i) ^ 2 + (y₀ i + midDepth hm y₀) ^ 2) :=
  rfl

/-- Repaired inscribed-circle radius is always nonnegative. -/
theorem inscribedRadius_nonneg {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) :
    0 ≤ inscribedRadius hm x₀ y₀ := by
  rw [inscribedRadius_def]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  positivity

/-- Every boundary sample point lies at distance at least `inscribedRadius` from `(0, -H_mid)`. -/
theorem inscribedRadius_le {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) (i : Fin m) :
    inscribedRadius hm x₀ y₀ ≤ √((x₀ i) ^ 2 + (y₀ i + midDepth hm y₀) ^ 2) := by
  rw [inscribedRadius_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower-bound characterization of `inscribedRadius`. -/
theorem le_inscribedRadius_iff {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) (r : ℝ) :
    r ≤ inscribedRadius hm x₀ y₀ ↔
      ∀ i : Fin m, r ≤ √((x₀ i) ^ 2 + (y₀ i + midDepth hm y₀) ^ 2) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [inscribedRadius_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Literal printed radius formula using `- midDepth` instead of `+ midDepth`, corresponding to
distance from `(0, +H_mid)` in the upper half-plane. -/
noncomputable def literalEq16Radius {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) : ℝ :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦
    √((x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2)

lemma literalEq16Radius_def {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) :
    literalEq16Radius hm x₀ y₀ =
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦
        √((x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2) :=
  rfl

/-- Literal printed radius is always nonnegative. -/
theorem literalEq16Radius_nonneg {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) :
    0 ≤ literalEq16Radius hm x₀ y₀ := by
  rw [literalEq16Radius_def]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  positivity

/-- Every sample point's distance to `(0, +H_mid)` bounds `literalEq16Radius` from above. -/
theorem literalEq16Radius_le {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) (i : Fin m) :
    literalEq16Radius hm x₀ y₀ ≤ √((x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2) := by
  rw [literalEq16Radius_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower-bound characterization of `literalEq16Radius`. -/
theorem le_literalEq16Radius_iff {m : ℕ} (hm : 0 < m) (x₀ y₀ : Fin m → ℝ) (r : ℝ) :
    r ≤ literalEq16Radius hm x₀ y₀ ↔
      ∀ i : Fin m, r ≤ √((x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [literalEq16Radius_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left]

end InscribedCircle

/-! ### 2. Erratum Counterexamples and Repaired Inscribed-Circle Theorems -/

section ErratumAnalysis

private lemma benchA_eq : benchA = 3 := rfl
private lemma benchB_eq : benchB = 2 := rfl
private lemma benchH_eq : benchH = 5 := rfl
private lemma benchN_eq : benchN = 10 := rfl
private lemma benchM_eq : benchM = 90 := rfl

private lemma midDepth_eq_of_sum {m : ℕ} (hm : 0 < m) (y₀ : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hend : y₀ ⟨0, hm⟩ + y₀ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = -(2 * H)) :
    midDepth hm y₀ = H := by
  rw [midDepth_def, hend, abs_neg, abs_of_nonneg (by linarith)]
  ring

/-- Counterexample on circular cavities: for any sample points on `x^2 + (y + H)^2 = R^2` with
`0 < R < H` and symmetric endpoint sum `y_0^0 + y_{m-1}^0 = -2 H`, the literal printed radius
exceeds `H_mid` and makes `H_mid^2 - R_min^2 < 0`. -/
theorem literalEq16Radius_circle_gt_midDepth {m : ℕ} (hm : 0 < m)
    (x₀ y₀ : Fin m → ℝ) {R H : ℝ} (hR : 0 < R) (hRH : R < H)
    (hcirc : ∀ i : Fin m, (x₀ i) ^ 2 + (y₀ i + H) ^ 2 = R ^ 2)
    (hend : y₀ ⟨0, hm⟩ + y₀ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = -(2 * H)) :
    midDepth hm y₀ = H ∧ midDepth hm y₀ < literalEq16Radius hm x₀ y₀ ∧
      (midDepth hm y₀) ^ 2 - (literalEq16Radius hm x₀ y₀) ^ 2 < 0 := by
  have hHpos : 0 < H := hR.trans hRH
  have hmid : midDepth hm y₀ = H := midDepth_eq_of_sum hm y₀ hHpos.le hend
  have hbound : 2 * H - R ≤ literalEq16Radius hm x₀ y₀ := by
    rw [le_literalEq16Radius_iff, hmid]
    intro i
    have hi := hcirc i
    have hy_sq : (y₀ i + H) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x₀ i)]
    have hy_le : y₀ i + H ≤ R := by nlinarith
    have hsq_le : (2 * H - R) ^ 2 ≤ (x₀ i) ^ 2 + (y₀ i - H) ^ 2 := by
      have hid : (x₀ i) ^ 2 + (y₀ i - H) ^ 2 =
          (x₀ i) ^ 2 + (y₀ i + H) ^ 2 + 4 * H * (H - (y₀ i + H)) := by
        ring
      rw [hid, hi]
      nlinarith
    have h2HR : 0 ≤ 2 * H - R := by linarith
    calc
      2 * H - R = √((2 * H - R) ^ 2) := (Real.sqrt_sq h2HR).symm
      _ ≤ √((x₀ i) ^ 2 + (y₀ i - H) ^ 2) := Real.sqrt_le_sqrt hsq_le
  have hlt : midDepth hm y₀ < literalEq16Radius hm x₀ y₀ := by
    rw [hmid]
    linarith
  refine ⟨hmid, hlt, ?_⟩
  nlinarith [hmid.symm ▸ hHpos]

/-- Repaired theorem on circular cavities: for any sample points on `x^2 + (y + H)^2 = R^2` with
`0 ≤ R`, `0 ≤ H`, and symmetric endpoint sum `y_0^0 + y_{m-1}^0 = -2 H`, the midpoint depth equals
`H` and the repaired inscribed-circle radius equals `R`. -/
theorem inscribedRadius_circle_eq {m : ℕ} (hm : 0 < m)
    (x₀ y₀ : Fin m → ℝ) {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hcirc : ∀ i : Fin m, (x₀ i) ^ 2 + (y₀ i + H) ^ 2 = R ^ 2)
    (hend : y₀ ⟨0, hm⟩ + y₀ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = -(2 * H)) :
    midDepth hm y₀ = H ∧ inscribedRadius hm x₀ y₀ = R := by
  have hmid : midDepth hm y₀ = H := midDepth_eq_of_sum hm y₀ hH hend
  refine ⟨hmid, ?_⟩
  rw [inscribedRadius_def, hmid]
  have hterm : (fun i : Fin m ↦ √((x₀ i) ^ 2 + (y₀ i + H) ^ 2)) = fun _ : Fin m ↦ R := by
    ext i
    rw [hcirc i, Real.sqrt_sq hR]
  rw [hterm]
  exact Finset.inf'_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩ R

private lemma benchmark_sampleY_le (i : Fin benchM) :
    ellipseSampleY benchB benchH benchM i ≤ -3 := by
  have hB : 0 ≤ benchB := by rw [benchB_eq]; norm_num
  have hi := (ellipseSampleY_mem_Icc hB benchH benchM i).2
  have hsub : benchB - benchH = -3 := by rw [benchB_eq, benchH_eq]; norm_num
  linarith

private lemma benchmark_midDepth_ge_three (hm : 0 < benchM) :
    3 ≤ midDepth hm (ellipseSampleY benchB benchH benchM) := by
  have h0 := benchmark_sampleY_le ⟨0, hm⟩
  have h1 := benchmark_sampleY_le ⟨benchM - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hsum : ellipseSampleY benchB benchH benchM ⟨0, hm⟩ +
      ellipseSampleY benchB benchH benchM ⟨benchM - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ -6 := by
    linarith
  rw [midDepth_def, abs_of_nonpos (by linarith)]
  linarith

/-- Benchmark elliptical cavity counterexample: on `A = 3, B = 2, H = 5, m = 90`, the literal
printed formula satisfies `H_mid < R_min` and makes `H_mid^2 - R_min^2 < 0`. -/
theorem literalEq16Radius_benchmark_gt_midDepth :
    midDepth (by decide) (ellipseSampleY benchB benchH benchM) <
      literalEq16Radius (by decide) (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM) ∧
    (midDepth (by decide) (ellipseSampleY benchB benchH benchM)) ^ 2 -
      (literalEq16Radius (by decide) (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM)) ^ 2 < 0 := by
  have hm : 0 < benchM := by decide
  let x₀ := ellipseSampleX benchA benchM
  let y₀ := ellipseSampleY benchB benchH benchM
  have hmid3 : 3 ≤ midDepth hm y₀ := benchmark_midDepth_ge_three hm
  have hbound : midDepth hm y₀ + 3 ≤ literalEq16Radius hm x₀ y₀ := by
    rw [le_literalEq16Radius_iff]
    intro i
    have hy_le : y₀ i ≤ -3 := benchmark_sampleY_le i
    have hsq_le : (midDepth hm y₀ + 3) ^ 2 ≤ (x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2 := by
      nlinarith [sq_nonneg (x₀ i)]
    calc
      midDepth hm y₀ + 3 = √((midDepth hm y₀ + 3) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √((x₀ i) ^ 2 + (y₀ i - midDepth hm y₀) ^ 2) := Real.sqrt_le_sqrt hsq_le
  have hlt : midDepth hm y₀ < literalEq16Radius hm x₀ y₀ := by linarith
  refine ⟨hlt, ?_⟩
  nlinarith

/-- Repaired benchmark elliptical cavity theorem: on `A = 3, B = 2, H = 5, m = 90`, the repaired
inscribed-circle radius satisfies `0 < R_min < H_mid`. -/
theorem inscribedRadius_benchmark_lt_midDepth :
    0 < inscribedRadius (by decide) (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM) ∧
    inscribedRadius (by decide) (ellipseSampleX benchA benchM)
        (ellipseSampleY benchB benchH benchM) <
      midDepth (by decide) (ellipseSampleY benchB benchH benchM) := by
  have hm : 0 < benchM := by decide
  let _ : Nonempty (Fin benchM) := ⟨⟨0, hm⟩⟩
  let x₀ := ellipseSampleX benchA benchM
  let y₀ := ellipseSampleY benchB benchH benchM
  have hmid3 : 3 ≤ midDepth hm y₀ := benchmark_midDepth_ge_three hm
  have hm90 : (benchM : ℝ) = 90 := by rw [benchM_eq]; norm_num
  let iTop : Fin benchM := ⟨89, by decide⟩
  have hiTop89 : ((iTop : ℕ) : ℝ) = 89 := by simp [iTop]
  have hAngTop : ellipseSampleAngle benchM iTop = Real.pi / 2 := by
    rw [ellipseSampleAngle_def, hiTop89, hm90]
    ring
  have hxTop : x₀ iTop = 0 := by
    simp only [x₀, ellipseSampleX_def, hAngTop, Real.cos_pi_div_two, mul_zero]
  have hyTop : y₀ iTop = -3 := by
    simp only [y₀, ellipseSampleY_def, hAngTop, Real.sin_pi_div_two, mul_one]
    rw [benchB_eq, benchH_eq]
    norm_num
  have hpos : 0 < inscribedRadius hm x₀ y₀ := by
    rw [inscribedRadius_def, Finset.lt_inf'_iff]
    intro i _
    rw [Real.sqrt_pos]
    have hi_lt : (i : ℕ) < 90 := by simpa [benchM_eq] using i.isLt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hi89 | hi89
    · have hAng_mem :
          ellipseSampleAngle benchM i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [ellipseSampleAngle_def, hm90]
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have hi89r : (i : ℝ) ≤ 88 := by exact_mod_cast Nat.lt_succ_iff.mp hi89
        have hpi : 0 < Real.pi := Real.pi_pos
        constructor <;> nlinarith
      have hcos : 0 < Real.cos (ellipseSampleAngle benchM i) :=
        Real.cos_pos_of_mem_Ioo hAng_mem
      have hxpos : 0 < x₀ i := by
        dsimp only [x₀]
        rw [ellipseSampleX_def, benchA_eq]
        exact mul_pos (by norm_num) hcos
      nlinarith [sq_nonneg (y₀ i + midDepth hm y₀)]
    · have hii : i = iTop := Fin.ext hi89
      rw [hii, hyTop]
      have hAng0 : ellipseSampleAngle benchM ⟨0, hm⟩ = Real.pi / 90 - Real.pi / 2 := by
        rw [ellipseSampleAngle_def, hm90]
        simp
      have hcos0 : 0 < Real.cos (Real.pi / 90) := by
        apply Real.cos_pos_of_mem_Ioo
        have hpi : 0 < Real.pi := Real.pi_pos
        constructor <;> linarith
      have hy0_lt : y₀ ⟨0, hm⟩ < -5 := by
        dsimp only [y₀]
        rw [ellipseSampleY_def, hAng0, Real.sin_sub_pi_div_two, benchB_eq, benchH_eq]
        linarith
      have hend_eq : y₀ ⟨benchM - 1, Nat.sub_lt hm Nat.one_pos⟩ = -3 := by
        have hidx : (⟨benchM - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin benchM) = iTop := by
          ext
          simp [benchM_eq, iTop]
        rw [hidx, hyTop]
      have hmid4 : 4 < midDepth hm y₀ := by
        rw [midDepth_def, hend_eq, abs_of_neg (by linarith)]
        linarith
      nlinarith [sq_nonneg (x₀ iTop)]
  have hlt : inscribedRadius hm x₀ y₀ < midDepth hm y₀ := by
    have hle := inscribedRadius_le hm x₀ y₀ iTop
    rw [hxTop, hyTop, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq (by linarith)] at hle
    linarith
  exact ⟨hpos, hlt⟩

/-- Mapping-plane polar angle `θ_i = π * i / (m - 1)` for `m ≥ 2` sample points on the Verruijt
circular cavity. -/
noncomputable def verruijtSampleAngle (m : ℕ) (i : Fin m) : ℝ :=
  Real.pi * (i : ℝ) / ((m : ℝ) - 1)

lemma verruijtSampleAngle_def (m : ℕ) (i : Fin m) :
    verruijtSampleAngle m i = Real.pi * (i : ℝ) / ((m : ℝ) - 1) :=
  rfl

/-- Horizontal coordinates of `m` sample points on the Verruijt circular cavity of net height `D`
and center depth `H`. -/
noncomputable def verruijtSampleX (D H : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  innerX (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtAlpha D H) (verruijtSampleAngle m i)

lemma verruijtSampleX_def (D H : ℝ) (m : ℕ) (i : Fin m) :
    verruijtSampleX D H m i =
      innerX (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtAlpha D H) (verruijtSampleAngle m i) :=
  rfl

/-- Vertical coordinates of `m` sample points on the Verruijt circular cavity of net height `D`
and center depth `H`. -/
noncomputable def verruijtSampleY (D H : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  innerY (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtAlpha D H) (verruijtSampleAngle m i)

lemma verruijtSampleY_def (D H : ℝ) (m : ℕ) (i : Fin m) :
    verruijtSampleY D H m i =
      innerY (verruijtC0 D H) (0 : Fin 0 → ℝ) (verruijtAlpha D H) (verruijtSampleAngle m i) :=
  rfl

private lemma verruijtSample_end_sum {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {m : ℕ} (hm2 : 2 ≤ m) :
    let hm : 0 < m := by omega
    verruijtSampleY D H m ⟨0, hm⟩ + verruijtSampleY D H m ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      -(2 * H) := by
  intro hm
  have hang0 : verruijtSampleAngle m ⟨0, hm⟩ = 0 := by
    rw [verruijtSampleAngle_def]
    simp
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have hm2r : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
    linarith
  have hang1 : verruijtSampleAngle m ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = Real.pi := by
    rw [verruijtSampleAngle_def]
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hsub]
    rw [mul_div_cancel_right₀ _ hm_ne]
  rw [verruijtSampleY_def, verruijtSampleY_def, hang0, hang1,
    (verruijt_pole_zero hD hH).2, (verruijt_pole_pi hD hH).2]
  ring

/-- Non-vacuity witness for circular cavities: on `m ≥ 2` sample points of the Verruijt circular
cavity (`0 < D / 2 < H`), `midDepth = H` and `inscribedRadius = D / 2`. -/
theorem verruijtSample_inscribedRadius_eq {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {m : ℕ} (hm2 : 2 ≤ m) :
    let hm : 0 < m := by omega
    midDepth hm (verruijtSampleY D H m) = H ∧
      inscribedRadius hm (verruijtSampleX D H m) (verruijtSampleY D H m) = D / 2 := by
  intro hm
  exact inscribedRadius_circle_eq hm (verruijtSampleX D H m) (verruijtSampleY D H m)
    hD.le (hD.trans hH).le (fun i ↦ verruijt_circle_eq hD hH (verruijtSampleAngle m i))
    (verruijtSample_end_sum hD hH hm2)

/-- Non-vacuity counterexample on the Verruijt circular cavity (`m ≥ 2`, `0 < D / 2 < H`): the
literal printed formula satisfies `H < literalEq16Radius` and `H^2 - literalEq16Radius^2 < 0`. -/
theorem verruijtSample_literalEq16Radius_gt_midDepth {D H : ℝ} (hD : 0 < D / 2) (hH : D / 2 < H)
    {m : ℕ} (hm2 : 2 ≤ m) :
    let hm : 0 < m := by omega
    midDepth hm (verruijtSampleY D H m) = H ∧
      midDepth hm (verruijtSampleY D H m) <
        literalEq16Radius hm (verruijtSampleX D H m) (verruijtSampleY D H m) ∧
      (midDepth hm (verruijtSampleY D H m)) ^ 2 -
        (literalEq16Radius hm (verruijtSampleX D H m) (verruijtSampleY D H m)) ^ 2 < 0 := by
  intro hm
  exact literalEq16Radius_circle_gt_midDepth hm (verruijtSampleX D H m) (verruijtSampleY D H m)
    hD hH (fun i ↦ verruijt_circle_eq hD hH (verruijtSampleAngle m i))
    (verruijtSample_end_sum hD hH hm2)

/-- For any `H ≥ 0` and `m ≥ 2`, the endpoint-aligned symmetric elliptical sample has exact
midpoint depth `H_mid = H`. -/
theorem symEllipseSample_midDepth_eq {B H : ℝ} (hH : 0 ≤ H) {m : ℕ} (hm2 : 2 ≤ m) :
    midDepth (by omega : 0 < m) (symEllipseSampleY B H m) = H := by
  have hm : 0 < m := by omega
  obtain ⟨hy0, hy1⟩ := symEllipseSampleY_endpoints B H hm2
  refine midDepth_eq_of_sum hm (symEllipseSampleY B H m) hH ?_
  have h0 : symEllipseSampleY B H m ⟨0, hm⟩ = -B - H := hy0
  have h1 : symEllipseSampleY B H m ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = B - H := hy1
  rw [h0, h1]
  ring

/-- For any `0 ≤ B ≤ A`, `0 ≤ H`, and `m ≥ 2`, the endpoint-aligned symmetric elliptical sample
has exact inscribed-circle radius `R_min = B`. -/
theorem symEllipseSample_inscribedRadius_eq {A B H : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hH : 0 ≤ H)
    {m : ℕ} (hm2 : 2 ≤ m) :
    inscribedRadius (by omega : 0 < m) (symEllipseSampleX A m) (symEllipseSampleY B H m) = B := by
  have hm : 0 < m := by omega
  have hmid : midDepth hm (symEllipseSampleY B H m) = H := symEllipseSample_midDepth_eq hH hm2
  refine le_antisymm ?_ ?_
  · have hle := inscribedRadius_le hm (symEllipseSampleX A m) (symEllipseSampleY B H m) ⟨0, hm⟩
    have hx0 : symEllipseSampleX A m ⟨0, hm⟩ = 0 := (symEllipseSampleX_endpoints A hm2).1
    have hy0 : symEllipseSampleY B H m ⟨0, hm⟩ = -B - H :=
      (symEllipseSampleY_endpoints B H hm2).1
    rw [hmid, hx0, hy0] at hle
    have hrad : (0 : ℝ) ^ 2 + (-B - H + H) ^ 2 = B ^ 2 := by ring
    rwa [hrad, Real.sqrt_sq hB] at hle
  · rw [le_inscribedRadius_iff, hmid]
    intro i
    rw [symEllipseSampleX_def, symEllipseSampleY_def]
    set φ : ℝ := symEllipseSampleAngle m i
    have hid : (A * Real.cos φ) ^ 2 + (B * Real.sin φ - H + H) ^ 2 =
        B ^ 2 + (A ^ 2 - B ^ 2) * (Real.cos φ) ^ 2 := by
      calc
        (A * Real.cos φ) ^ 2 + (B * Real.sin φ - H + H) ^ 2
          = A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (Real.sin φ) ^ 2 := by ring
        _ = A ^ 2 * (Real.cos φ) ^ 2 + B ^ 2 * (1 - (Real.cos φ) ^ 2) := by rw [Real.sin_sq]
        _ = B ^ 2 + (A ^ 2 - B ^ 2) * (Real.cos φ) ^ 2 := by ring
    have hABsq : 0 ≤ A ^ 2 - B ^ 2 := by nlinarith
    have hsq : B ^ 2 ≤ (A * Real.cos φ) ^ 2 + (B * Real.sin φ - H + H) ^ 2 := by
      rw [hid]
      linarith [mul_nonneg hABsq (sq_nonneg (Real.cos φ))]
    calc
      B = √(B ^ 2) := (Real.sqrt_sq hB).symm
      _ ≤ √((A * Real.cos φ) ^ 2 + (B * Real.sin φ - H + H) ^ 2) := Real.sqrt_le_sqrt hsq

/-- On the benchmark elliptical cavity (`A = 3, B = 2, H = 5, m = 90`), the endpoint-aligned
symmetric sampling gives the exact Figure 3 midpoint depth `H_mid = 5`. -/
theorem symEllipseSample_benchmark_midDepth_eq_five :
    midDepth (by decide) (symEllipseSampleY benchB benchH benchM) = 5 := by
  have h : midDepth (by decide) (symEllipseSampleY benchB benchH benchM) = benchH :=
    symEllipseSample_midDepth_eq (by rw [benchH_eq]; norm_num) (by rw [benchM_eq]; decide)
  exact h.trans benchH_eq

/-- On the benchmark elliptical cavity (`A = 3, B = 2, H = 5, m = 90`), the endpoint-aligned
symmetric sampling gives the exact Figure 3 inscribed-circle radius `R_min = 2`. -/
theorem symEllipseSample_benchmark_inscribedRadius_eq_two :
    inscribedRadius (by decide) (symEllipseSampleX benchA benchM)
      (symEllipseSampleY benchB benchH benchM) = 2 := by
  have h : inscribedRadius (by decide) (symEllipseSampleX benchA benchM)
      (symEllipseSampleY benchB benchH benchM) = benchB :=
    symEllipseSample_inscribedRadius_eq (by rw [benchB_eq]; norm_num)
      (by rw [benchB_eq, benchA_eq]; norm_num) (by rw [benchH_eq]; norm_num)
      (by rw [benchM_eq]; decide)
  exact h.trans benchB_eq

/-- Counterexample on endpoint-aligned symmetric elliptical cavities (`0 < B < H`, `m ≥ 2`):
`midDepth = H`, the literal printed Eq. (16) formula satisfies `H_mid < R_min`, and
`H_mid^2 - R_min^2 < 0`. -/
theorem symEllipseSample_literalEq16Radius_gt_midDepth (A : ℝ) {B H : ℝ} (hB : 0 < B)
    (hBH : B < H) {m : ℕ} (hm2 : 2 ≤ m) :
    let hm : 0 < m := by omega
    midDepth hm (symEllipseSampleY B H m) = H ∧
      midDepth hm (symEllipseSampleY B H m) <
        literalEq16Radius hm (symEllipseSampleX A m) (symEllipseSampleY B H m) ∧
      (midDepth hm (symEllipseSampleY B H m)) ^ 2 -
        (literalEq16Radius hm (symEllipseSampleX A m) (symEllipseSampleY B H m)) ^ 2 < 0 := by
  intro hm
  have hHpos : 0 < H := hB.trans hBH
  have hmid : midDepth hm (symEllipseSampleY B H m) = H :=
    symEllipseSample_midDepth_eq hHpos.le hm2
  have hbound : 2 * H - B ≤
      literalEq16Radius hm (symEllipseSampleX A m) (symEllipseSampleY B H m) := by
    rw [le_literalEq16Radius_iff, hmid]
    intro i
    have hy_le : symEllipseSampleY B H m i ≤ B - H :=
      (symEllipseSampleY_mem_Icc hB.le H m i).2
    have h2HB : 0 ≤ 2 * H - B := by linarith
    have hy_neg : 0 ≤ B - H - symEllipseSampleY B H m i := by linarith
    have hid : (symEllipseSampleX A m i) ^ 2 + (symEllipseSampleY B H m i - H) ^ 2 =
        (2 * H - B) ^ 2 + (symEllipseSampleX A m i) ^ 2 +
          2 * (2 * H - B) * (B - H - symEllipseSampleY B H m i) +
          (B - H - symEllipseSampleY B H m i) ^ 2 := by
      ring
    have hsq_le : (2 * H - B) ^ 2 ≤
        (symEllipseSampleX A m i) ^ 2 + (symEllipseSampleY B H m i - H) ^ 2 := by
      rw [hid]
      linarith [sq_nonneg (symEllipseSampleX A m i), mul_nonneg h2HB hy_neg,
        sq_nonneg (B - H - symEllipseSampleY B H m i)]
    calc
      2 * H - B = √((2 * H - B) ^ 2) := (Real.sqrt_sq h2HB).symm
      _ ≤ √((symEllipseSampleX A m i) ^ 2 + (symEllipseSampleY B H m i - H) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
  have hlt : midDepth hm (symEllipseSampleY B H m) <
      literalEq16Radius hm (symEllipseSampleX A m) (symEllipseSampleY B H m) := by
    rw [hmid]
    linarith
  refine ⟨hmid, hlt, ?_⟩
  nlinarith [hmid.symm ▸ hHpos]

/-- Benchmark counterexample for the endpoint-aligned symmetric elliptical cavity
(`A = 3, B = 2, H = 5, m = 90`): `midDepth = benchH`, the literal Eq. (16) formula yields
`H_mid < R_min`, and `H_mid^2 - R_min^2 < 0`. -/
theorem symEllipseSample_benchmark_literalEq16Radius_gt_midDepth :
    midDepth (by decide) (symEllipseSampleY benchB benchH benchM) = benchH ∧
      midDepth (by decide) (symEllipseSampleY benchB benchH benchM) <
        literalEq16Radius (by decide) (symEllipseSampleX benchA benchM)
          (symEllipseSampleY benchB benchH benchM) ∧
      (midDepth (by decide) (symEllipseSampleY benchB benchH benchM)) ^ 2 -
        (literalEq16Radius (by decide) (symEllipseSampleX benchA benchM)
          (symEllipseSampleY benchB benchH benchM)) ^ 2 < 0 := by
  have hB : 0 < benchB := by rw [benchB_eq]; norm_num
  have hBH : benchB < benchH := by rw [benchB_eq, benchH_eq]; norm_num
  have hm2 : 2 ≤ benchM := by rw [benchM_eq]; decide
  exact symEllipseSample_literalEq16Radius_gt_midDepth benchA hB hBH hm2

end ErratumAnalysis

/-! ### 3. Coefficient Box Bounds and Verruijt Midpoint Identities -/

section CoefficientBounds

/-- Lower bound `C_min[1]` on the inner mapping radius `α`, given by
`R_min / (H_mid + sqrt(H_mid^2 - R_min^2))`. -/
noncomputable def cMinAlpha (Rmin Hmid : ℝ) : ℝ :=
  Rmin / (Hmid + √(Hmid ^ 2 - Rmin ^ 2))

lemma cMinAlpha_def (Rmin Hmid : ℝ) :
    cMinAlpha Rmin Hmid = Rmin / (Hmid + √(Hmid ^ 2 - Rmin ^ 2)) :=
  rfl

/-- `cMinAlpha (D / 2) H` agrees definitionally with `verruijtAlpha D H`. -/
theorem cMinAlpha_eq_verruijtAlpha (D H : ℝ) :
    cMinAlpha (D / 2) H = verruijtAlpha D H := by
  rw [cMinAlpha_def, verruijtAlpha_def]

/-- Lower coefficient bound vector `C_min : Fin (n + 2) → ℝ` on `(α, c_0, c_1, ..., c_n)`. -/
noncomputable def cMin (n : ℕ) (Rmin Hmid : ℝ) : Fin (n + 2) → ℝ
  | ⟨0, _⟩ => cMinAlpha Rmin Hmid
  | ⟨1, _⟩ =>
      -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2)
  | ⟨k + 2, _⟩ => -Real.exp (-((k : ℕ) + 1 : ℝ))

lemma cMin_def (n : ℕ) (Rmin Hmid : ℝ) (i : Fin (n + 2)) :
    cMin n Rmin Hmid i =
      match i with
      | ⟨0, _⟩ => cMinAlpha Rmin Hmid
      | ⟨1, _⟩ =>
          -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2)
      | ⟨k + 2, _⟩ => -Real.exp (-((k : ℕ) + 1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem cMin_zero (n : ℕ) (Rmin Hmid : ℝ) :
    cMin n Rmin Hmid 0 = cMinAlpha Rmin Hmid :=
  rfl

@[simp, grind =]
theorem cMin_one (n : ℕ) (Rmin Hmid : ℝ) :
    cMin n Rmin Hmid 1 =
      -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2) :=
  rfl

@[simp, grind =]
theorem cMin_add_two (n : ℕ) (Rmin Hmid : ℝ) (k : ℕ) (hk : k + 2 < n + 2) :
    cMin n Rmin Hmid ⟨k + 2, hk⟩ = -Real.exp (-((k : ℕ) + 1 : ℝ)) :=
  rfl

/-- Upper coefficient bound vector `C_max : Fin (n + 2) → ℝ` on `(α, c_0, c_1, ..., c_n)`. -/
noncomputable def cMax (n : ℕ) : Fin (n + 2) → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨k + 2, _⟩ => Real.exp (-((k : ℕ) + 1 : ℝ))

lemma cMax_def (n : ℕ) (i : Fin (n + 2)) :
    cMax n i =
      match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 0
      | ⟨k + 2, _⟩ => Real.exp (-((k : ℕ) + 1 : ℝ)) :=
  rfl

@[simp, grind =]
theorem cMax_zero (n : ℕ) : cMax n 0 = 1 :=
  rfl

@[simp, grind =]
theorem cMax_one (n : ℕ) : cMax n 1 = 0 :=
  rfl

@[simp, grind =]
theorem cMax_add_two (n : ℕ) (k : ℕ) (hk : k + 2 < n + 2) :
    cMax n ⟨k + 2, hk⟩ = Real.exp (-((k : ℕ) + 1 : ℝ)) :=
  rfl

/-- For `0 < R_min ≤ H_mid`, the lower radius bound `cMinAlpha Rmin Hmid` lies in `(0, 1]`. -/
theorem cMinAlpha_mem_Ioc {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin ≤ Hmid) :
    cMinAlpha Rmin Hmid ∈ Set.Ioc 0 1 := by
  have hs : 0 ≤ √(Hmid ^ 2 - Rmin ^ 2) := Real.sqrt_nonneg _
  have hden : 0 < Hmid + √(Hmid ^ 2 - Rmin ^ 2) := by linarith
  refine ⟨?_, ?_⟩
  · rw [cMinAlpha_def]
    exact div_pos hR hden
  · rw [cMinAlpha_def, div_le_one hden]
    linarith

/-- For `0 < R_min < H_mid`, the lower radius bound `cMinAlpha Rmin Hmid` lies in `(0, 1)`. -/
theorem cMinAlpha_mem_Ioo {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin < Hmid) :
    cMinAlpha Rmin Hmid ∈ Set.Ioo 0 1 := by
  have hs : 0 ≤ √(Hmid ^ 2 - Rmin ^ 2) := Real.sqrt_nonneg _
  have hden : 0 < Hmid + √(Hmid ^ 2 - Rmin ^ 2) := by linarith
  refine ⟨(cMinAlpha_mem_Ioc hR hRH.le).1, ?_⟩
  rw [cMinAlpha_def, div_lt_one hden]
  linarith

/-- For `0 < R_min ≤ H_mid`, the lower `c_0` bound `cMin n Rmin Hmid 1` is nonpositive. -/
theorem cMin_c0_nonpos (n : ℕ) {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin ≤ Hmid) :
    cMin n Rmin Hmid 1 ≤ 0 := by
  obtain ⟨ha0, ha1⟩ := cMinAlpha_mem_Ioc hR hRH
  have hH : 0 < Hmid := hR.trans_le hRH
  have h1a : 0 ≤ 1 - (cMinAlpha Rmin Hmid) ^ 2 := by nlinarith
  have hnum : 0 ≤ 2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) :=
    mul_nonneg (by linarith) h1a
  have hden : 0 < 1 + (cMinAlpha Rmin Hmid) ^ 2 := by positivity
  have hdiv : 0 ≤ 2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) /
      (1 + (cMinAlpha Rmin Hmid) ^ 2) := div_nonneg hnum hden.le
  rw [cMin_one]
  have hneg : -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2) =
      -(2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2)) := by
    ring
  linarith

/-- For `0 < R_min < H_mid`, the lower `c_0` bound `cMin n Rmin Hmid 1` is strictly negative. -/
theorem cMin_c0_neg (n : ℕ) {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin < Hmid) :
    cMin n Rmin Hmid 1 < 0 := by
  obtain ⟨ha0, ha1⟩ := cMinAlpha_mem_Ioo hR hRH
  have hH : 0 < Hmid := hR.trans hRH
  have h1a : 0 < 1 - (cMinAlpha Rmin Hmid) ^ 2 := by nlinarith
  have hnum : 0 < 2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) :=
    mul_pos (by linarith) h1a
  have hden : 0 < 1 + (cMinAlpha Rmin Hmid) ^ 2 := by positivity
  have hdiv : 0 < 2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) /
      (1 + (cMinAlpha Rmin Hmid) ^ 2) := div_pos hnum hden
  rw [cMin_one]
  have hneg : -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2) =
      -(2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2)) := by
    ring
  linarith

/-- For `0 < R_min ≤ H_mid`, the lower coefficient box `cMin` is everywhere at most `cMax`. -/
theorem cMin_le_cMax (n : ℕ) {Rmin Hmid : ℝ} (hR : 0 < Rmin) (hRH : Rmin ≤ Hmid)
    (i : Fin (n + 2)) :
    cMin n Rmin Hmid i ≤ cMax n i := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact (cMinAlpha_mem_Ioc hR hRH).2
  · exact cMin_c0_nonpos n hR hRH
  · rw [cMin_add_two, cMax_add_two]
    linarith [Real.exp_pos (-((k : ℕ) + 1 : ℝ))]

/-- On the benchmark elliptical cavity (`A = 3, B = 2, H = 5, m = 90`), the repaired inscribed
radius and midpoint depth yield a valid lower inner-radius bound `cMinAlpha ∈ (0, 1)`. -/
theorem inscribedRadius_benchmark_cMinAlpha_mem_Ioo :
    cMinAlpha
        (inscribedRadius (by decide) (ellipseSampleX benchA benchM)
          (ellipseSampleY benchB benchH benchM))
        (midDepth (by decide) (ellipseSampleY benchB benchH benchM)) ∈
      Set.Ioo 0 1 :=
  cMinAlpha_mem_Ioo
    inscribedRadius_benchmark_lt_midDepth.1
    inscribedRadius_benchmark_lt_midDepth.2

/-- On the benchmark elliptical cavity (`A = 3, B = 2, H = 5, m = 90`), the repaired inscribed
radius and midpoint depth yield a nonempty coefficient search box `cMin i ≤ cMax i`. -/
theorem inscribedRadius_benchmark_box_nonempty (n : ℕ) (i : Fin (n + 2)) :
    cMin n
        (inscribedRadius (by decide) (ellipseSampleX benchA benchM)
          (ellipseSampleY benchB benchH benchM))
        (midDepth (by decide) (ellipseSampleY benchB benchH benchM)) i ≤
      cMax n i :=
  cMin_le_cMax n
    inscribedRadius_benchmark_lt_midDepth.1
    inscribedRadius_benchmark_lt_midDepth.2.le i

/-- When `0 < H_mid < R_min`, the radicand `H_mid^2 - R_min^2` is strictly negative and
`cMinAlpha R_min H_mid` exceeds `1`. -/
theorem cMinAlpha_gt_one_of_lt {Rmin Hmid : ℝ} (hH : 0 < Hmid) (hHR : Hmid < Rmin) :
    Hmid ^ 2 - Rmin ^ 2 < 0 ∧ 1 < cMinAlpha Rmin Hmid := by
  have hrad : Hmid ^ 2 - Rmin ^ 2 < 0 := by nlinarith
  have hsqrt : √(Hmid ^ 2 - Rmin ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos hrad.le
  refine ⟨hrad, ?_⟩
  rw [cMinAlpha_def, hsqrt, add_zero, one_lt_div hH]
  exact hHR

/-- When `0 < H_mid < R_min`, both leading box bounds invert: `cMax n 0 < cMin n R_min H_mid 0`
and `cMax n 1 < cMin n R_min H_mid 1`. -/
theorem cMax_lt_cMin_of_lt (n : ℕ) {Rmin Hmid : ℝ} (hH : 0 < Hmid) (hHR : Hmid < Rmin) :
    cMax n 0 < cMin n Rmin Hmid 0 ∧ cMax n 1 < cMin n Rmin Hmid 1 := by
  have ha : 1 < cMinAlpha Rmin Hmid := (cMinAlpha_gt_one_of_lt hH hHR).2
  refine ⟨?_, ?_⟩
  · rw [cMax_zero, cMin_zero]
    exact ha
  · rw [cMax_one, cMin_one]
    have h1a : 0 < (cMinAlpha Rmin Hmid) ^ 2 - 1 := by nlinarith
    have hnum : 0 < 2 * Hmid * ((cMinAlpha Rmin Hmid) ^ 2 - 1) := mul_pos (by linarith) h1a
    have hden : 0 < 1 + (cMinAlpha Rmin Hmid) ^ 2 := by positivity
    have hpos : 0 < 2 * Hmid * ((cMinAlpha Rmin Hmid) ^ 2 - 1) /
        (1 + (cMinAlpha Rmin Hmid) ^ 2) := div_pos hnum hden
    have heq : -2 * Hmid * (1 - (cMinAlpha Rmin Hmid) ^ 2) / (1 + (cMinAlpha Rmin Hmid) ^ 2) =
        2 * Hmid * ((cMinAlpha Rmin Hmid) ^ 2 - 1) / (1 + (cMinAlpha Rmin Hmid) ^ 2) := by
      ring
    linarith

/-- The midpoint of `cMin` and `cMax` at the leading coefficient `c_0` equals `verruijtC0 D H`
when `R_min = D / 2` and `H_mid = H`. -/
theorem midpoint_c0_eq_verruijt (n : ℕ) (D H : ℝ) :
    (cMin n (D / 2) H 1 + cMax n 1) / 2 = verruijtC0 D H := by
  rw [cMin_one, cMax_one, verruijtC0_def, cMinAlpha_eq_verruijtAlpha]
  ring

/-- The midpoint of `cMin` and `cMax` vanishes at every higher Laurent index `k + 2`. -/
theorem midpoint_laurent_eq_zero (n : ℕ) (Rmin Hmid : ℝ) (k : ℕ) (hk : k + 2 < n + 2) :
    (cMin n Rmin Hmid ⟨k + 2, hk⟩ + cMax n ⟨k + 2, hk⟩) / 2 = 0 := by
  rw [cMin_add_two, cMax_add_two]
  ring

end CoefficientBounds

/-! ### 4. Linear Parameter Schedules, Velocity Bounds, and PSO Hyperparameters -/

section SchedulesAndPSO

/-- Linear iteration schedule `v_init + (v_end - v_init) * (N / N_max)`. -/
noncomputable def linSched (vInit vEnd : ℝ) (N Nmax : ℕ) : ℝ :=
  vInit + (vEnd - vInit) * ((N : ℝ) / (Nmax : ℝ))

lemma linSched_def (vInit vEnd : ℝ) (N Nmax : ℕ) :
    linSched vInit vEnd N Nmax = vInit + (vEnd - vInit) * ((N : ℝ) / (Nmax : ℝ)) :=
  rfl

/-- At iteration `N = 0`, `linSched` evaluates to `vInit`. -/
@[simp, grind =]
theorem linSched_zero (vInit vEnd : ℝ) (Nmax : ℕ) :
    linSched vInit vEnd 0 Nmax = vInit := by
  rw [linSched_def]
  simp

/-- At `N = Nmax` with `0 < Nmax`, `linSched` evaluates to `vEnd`. -/
theorem linSched_end (vInit vEnd : ℝ) {Nmax : ℕ} (hNmax : 0 < Nmax) :
    linSched vInit vEnd Nmax Nmax = vEnd := by
  have hne : (Nmax : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNmax.ne'
  rw [linSched_def, div_self hne]
  ring

private lemma nat_div_mem_Icc {N Nmax : ℕ} (hN : N ≤ Nmax) :
    (N : ℝ) / (Nmax : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos Nmax with rfl | hpos
  · have hN0 : N = 0 := Nat.eq_zero_of_le_zero hN
    subst hN0
    simp
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr hN

/-- Monotone increasing linear schedule stays inside `[vInit, vEnd]` for `N ≤ Nmax`. -/
theorem linSched_mem_Icc_of_le {vInit vEnd : ℝ} (hv : vInit ≤ vEnd)
    {N Nmax : ℕ} (hN : N ≤ Nmax) :
    linSched vInit vEnd N Nmax ∈ Set.Icc vInit vEnd := by
  obtain ⟨ht0, ht1⟩ := nat_div_mem_Icc hN
  rw [linSched_def]
  have hdiff : 0 ≤ vEnd - vInit := sub_nonneg.mpr hv
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Monotone decreasing linear schedule stays inside `[vEnd, vInit]` for `N ≤ Nmax`. -/
theorem linSched_mem_Icc_of_ge {vInit vEnd : ℝ} (hv : vEnd ≤ vInit)
    {N Nmax : ℕ} (hN : N ≤ Nmax) :
    linSched vInit vEnd N Nmax ∈ Set.Icc vEnd vInit := by
  obtain ⟨ht0, ht1⟩ := nat_div_mem_Icc hN
  rw [linSched_def]
  have hdiff : vEnd - vInit ≤ 0 := sub_nonpos.mpr hv
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Initial lower velocity limit `-0.02` for coefficient vector `C`. -/
def cVelMinInit : ℝ := -0.02

/-- Ending lower velocity limit `-0.01` for coefficient vector `C`. -/
def cVelMinEnd : ℝ := -0.01

/-- Initial upper velocity limit `0.02` for coefficient vector `C`. -/
def cVelMaxInit : ℝ := 0.02

/-- Ending upper velocity limit `0.01` for coefficient vector `C`. -/
def cVelMaxEnd : ℝ := 0.01

/-- Initial lower velocity limit `-0.01` for angle vector `θ`. -/
def thetaVelMinInit : ℝ := -0.01

/-- Ending lower velocity limit `-0.005` for angle vector `θ`. -/
def thetaVelMinEnd : ℝ := -0.005

/-- Initial upper velocity limit `0.01` for angle vector `θ`. -/
def thetaVelMaxInit : ℝ := 0.01

/-- Ending upper velocity limit `0.005` for angle vector `θ`. -/
def thetaVelMaxEnd : ℝ := 0.005

/-- Initial PSO inertia weight `w_init = 0.7`. -/
def wInit : ℝ := 0.7

/-- Ending PSO inertia weight `w_end = 0.4`. -/
def wEnd : ℝ := 0.4

/-- Initial PSO cognitive weight `d_{1,init} = 2.5`. -/
def d1Init : ℝ := 2.5

/-- Ending PSO cognitive weight `d_{1,end} = 0.5`. -/
def d1End : ℝ := 0.5

/-- Initial PSO social weight `d_{2,init} = 0.9`. -/
def d2Init : ℝ := 0.9

/-- Ending PSO social weight `d_{2,end} = 2.25`. -/
def d2End : ℝ := 2.25

/-- Default stopping tolerance `VTR = 10^{-6}`. -/
noncomputable def defaultVTR : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Default maximum iteration count `N_max = 3000`. -/
def defaultNmax : ℕ := 3000

/-- Swarm population size `S = 10 * (n + 2 + m)`. -/
def swarmSize (n m : ℕ) : ℕ := 10 * (n + 2 + m)

lemma swarmSize_def (n m : ℕ) : swarmSize n m = 10 * (n + 2 + m) :=
  rfl

/-- Default angle perturbation factor `β = 10^{-2}`. -/
noncomputable def defaultBeta : ℝ := (10 : ℝ) ^ (-2 : ℤ)

/-- Linearly decreasing PSO inertia schedule `w(N)`. -/
noncomputable def inertiaSched (N Nmax : ℕ) : ℝ := linSched wInit wEnd N Nmax

lemma inertiaSched_def (N Nmax : ℕ) :
    inertiaSched N Nmax = linSched wInit wEnd N Nmax :=
  rfl

/-- Linearly decreasing PSO cognitive weight schedule `d_1(N)`. -/
noncomputable def cogSched (N Nmax : ℕ) : ℝ := linSched d1Init d1End N Nmax

lemma cogSched_def (N Nmax : ℕ) :
    cogSched N Nmax = linSched d1Init d1End N Nmax :=
  rfl

/-- Linearly increasing PSO social weight schedule `d_2(N)`. -/
noncomputable def socSched (N Nmax : ℕ) : ℝ := linSched d2Init d2End N Nmax

lemma socSched_def (N Nmax : ℕ) :
    socSched N Nmax = linSched d2Init d2End N Nmax :=
  rfl

/-- Linearly contracting lower velocity bound schedule `C_{v,min}(N)`. -/
noncomputable def cVelMinSched (N Nmax : ℕ) : ℝ := linSched cVelMinInit cVelMinEnd N Nmax

lemma cVelMinSched_def (N Nmax : ℕ) :
    cVelMinSched N Nmax = linSched cVelMinInit cVelMinEnd N Nmax :=
  rfl

/-- Linearly contracting upper velocity bound schedule `C_{v,max}(N)`. -/
noncomputable def cVelMaxSched (N Nmax : ℕ) : ℝ := linSched cVelMaxInit cVelMaxEnd N Nmax

lemma cVelMaxSched_def (N Nmax : ℕ) :
    cVelMaxSched N Nmax = linSched cVelMaxInit cVelMaxEnd N Nmax :=
  rfl

/-- Linearly contracting lower velocity bound schedule `θ_{v,min}(N)`. -/
noncomputable def thetaVelMinSched (N Nmax : ℕ) : ℝ :=
  linSched thetaVelMinInit thetaVelMinEnd N Nmax

lemma thetaVelMinSched_def (N Nmax : ℕ) :
    thetaVelMinSched N Nmax = linSched thetaVelMinInit thetaVelMinEnd N Nmax :=
  rfl

/-- Linearly contracting upper velocity bound schedule `θ_{v,max}(N)`. -/
noncomputable def thetaVelMaxSched (N Nmax : ℕ) : ℝ :=
  linSched thetaVelMaxInit thetaVelMaxEnd N Nmax

lemma thetaVelMaxSched_def (N Nmax : ℕ) :
    thetaVelMaxSched N Nmax = linSched thetaVelMaxInit thetaVelMaxEnd N Nmax :=
  rfl

/-- For `N ≤ Nmax`, `inertiaSched N Nmax` lies in `[wEnd, wInit] = [0.4, 0.7]`. -/
theorem inertiaSched_mem_Icc {N Nmax : ℕ} (hN : N ≤ Nmax) :
    inertiaSched N Nmax ∈ Set.Icc wEnd wInit := by
  rw [inertiaSched_def]
  have hle : wEnd ≤ wInit := by norm_num [wEnd, wInit]
  exact linSched_mem_Icc_of_ge hle hN

/-- For `N ≤ Nmax` and `0 < Nmax`, `inertiaSched N Nmax` lies in `(0, 1)`. -/
theorem inertiaSched_mem_Ioo {N Nmax : ℕ} (hN : N ≤ Nmax) (_hNmax : 0 < Nmax) :
    inertiaSched N Nmax ∈ Set.Ioo 0 1 := by
  obtain ⟨hlo, hhi⟩ := inertiaSched_mem_Icc hN
  have hwEnd : (0 : ℝ) < wEnd := by norm_num [wEnd]
  have hwInit : wInit < 1 := by norm_num [wInit]
  exact ⟨hwEnd.trans_le hlo, hhi.trans_lt hwInit⟩

/-- For `N ≤ Nmax`, `cogSched N Nmax` lies in `[d1End, d1Init] = [0.5, 2.5]`. -/
theorem cogSched_mem_Icc {N Nmax : ℕ} (hN : N ≤ Nmax) :
    cogSched N Nmax ∈ Set.Icc d1End d1Init := by
  rw [cogSched_def]
  have hle : d1End ≤ d1Init := by norm_num [d1End, d1Init]
  exact linSched_mem_Icc_of_ge hle hN

/-- For `N ≤ Nmax`, `cogSched N Nmax` is strictly positive. -/
theorem cogSched_pos {N Nmax : ℕ} (hN : N ≤ Nmax) :
    0 < cogSched N Nmax := by
  have hd : (0 : ℝ) < d1End := by norm_num [d1End]
  exact hd.trans_le (cogSched_mem_Icc hN).1

/-- For `N ≤ Nmax`, `socSched N Nmax` lies in `[d2Init, d2End] = [0.9, 2.25]`. -/
theorem socSched_mem_Icc {N Nmax : ℕ} (hN : N ≤ Nmax) :
    socSched N Nmax ∈ Set.Icc d2Init d2End := by
  rw [socSched_def]
  have hle : d2Init ≤ d2End := by norm_num [d2Init, d2End]
  exact linSched_mem_Icc_of_le hle hN

/-- For `N ≤ Nmax`, `socSched N Nmax` is strictly positive. -/
theorem socSched_pos {N Nmax : ℕ} (hN : N ≤ Nmax) :
    0 < socSched N Nmax := by
  have hd : (0 : ℝ) < d2Init := by norm_num [d2Init]
  exact hd.trans_le (socSched_mem_Icc hN).1

/-- For `N ≤ Nmax`, `cVelMinSched N Nmax` is strictly negative. -/
theorem cVelMinSched_neg {N Nmax : ℕ} (hN : N ≤ Nmax) :
    cVelMinSched N Nmax < 0 := by
  rw [cVelMinSched_def]
  have hle : cVelMinInit ≤ cVelMinEnd := by norm_num [cVelMinInit, cVelMinEnd]
  have hmem := linSched_mem_Icc_of_le hle hN
  have hend : cVelMinEnd < 0 := by norm_num [cVelMinEnd]
  exact hmem.2.trans_lt hend

/-- For `N ≤ Nmax`, `cVelMaxSched N Nmax` is strictly positive. -/
theorem cVelMaxSched_pos {N Nmax : ℕ} (hN : N ≤ Nmax) :
    0 < cVelMaxSched N Nmax := by
  rw [cVelMaxSched_def]
  have hle : cVelMaxEnd ≤ cVelMaxInit := by norm_num [cVelMaxInit, cVelMaxEnd]
  have hmem := linSched_mem_Icc_of_ge hle hN
  have hend : (0 : ℝ) < cVelMaxEnd := by norm_num [cVelMaxEnd]
  exact hend.trans_le hmem.1

/-- For `N ≤ Nmax`, `cVelMinSched N Nmax ≤ cVelMaxSched N Nmax`. -/
theorem cVelMinSched_le_cVelMaxSched {N Nmax : ℕ} (hN : N ≤ Nmax) :
    cVelMinSched N Nmax ≤ cVelMaxSched N Nmax :=
  (cVelMinSched_neg hN).le.trans (cVelMaxSched_pos hN).le

/-- For `N ≤ Nmax`, `thetaVelMinSched N Nmax` is strictly negative. -/
theorem thetaVelMinSched_neg {N Nmax : ℕ} (hN : N ≤ Nmax) :
    thetaVelMinSched N Nmax < 0 := by
  rw [thetaVelMinSched_def]
  have hle : thetaVelMinInit ≤ thetaVelMinEnd := by
    norm_num [thetaVelMinInit, thetaVelMinEnd]
  have hmem := linSched_mem_Icc_of_le hle hN
  have hend : thetaVelMinEnd < 0 := by norm_num [thetaVelMinEnd]
  exact hmem.2.trans_lt hend

/-- For `N ≤ Nmax`, `thetaVelMaxSched N Nmax` is strictly positive. -/
theorem thetaVelMaxSched_pos {N Nmax : ℕ} (hN : N ≤ Nmax) :
    0 < thetaVelMaxSched N Nmax := by
  rw [thetaVelMaxSched_def]
  have hle : thetaVelMaxEnd ≤ thetaVelMaxInit := by
    norm_num [thetaVelMaxInit, thetaVelMaxEnd]
  have hmem := linSched_mem_Icc_of_ge hle hN
  have hend : (0 : ℝ) < thetaVelMaxEnd := by norm_num [thetaVelMaxEnd]
  exact hend.trans_le hmem.1

/-- For `N ≤ Nmax`, `thetaVelMinSched N Nmax ≤ thetaVelMaxSched N Nmax`. -/
theorem thetaVelMinSched_le_thetaVelMaxSched {N Nmax : ℕ} (hN : N ≤ Nmax) :
    thetaVelMinSched N Nmax ≤ thetaVelMaxSched N Nmax :=
  (thetaVelMinSched_neg hN).le.trans (thetaVelMaxSched_pos hN).le

/-- Instantiation of `ParticleSwarm.SwarmCoeffs (Fin S)` using the horizon-clamped linear
inertia schedule `inertiaSched (min k Nmax) Nmax`, positive acceleration constants `d1Init`,
`d2Init`, and random sequences `r₁`, `r₂`. -/
noncomputable def toHorizonCoeffs (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) :
    ParticleSwarm.SwarmCoeffs (Fin S) where
  inertia k := inertiaSched (min k Nmax) Nmax
  cognitive := d1Init
  social := d2Init
  cogRand := r₁
  socRand := r₂

@[simp, grind =]
theorem toHorizonCoeffs_inertia (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) (k : ℕ) :
    (toHorizonCoeffs S Nmax r₁ r₂).inertia k = inertiaSched (min k Nmax) Nmax :=
  rfl

@[simp, grind =]
theorem toHorizonCoeffs_cognitive (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) :
    (toHorizonCoeffs S Nmax r₁ r₂).cognitive = d1Init :=
  rfl

@[simp, grind =]
theorem toHorizonCoeffs_social (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) :
    (toHorizonCoeffs S Nmax r₁ r₂).social = d2Init :=
  rfl

@[simp, grind =]
theorem toHorizonCoeffs_cogRand (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) :
    (toHorizonCoeffs S Nmax r₁ r₂).cogRand = r₁ :=
  rfl

@[simp, grind =]
theorem toHorizonCoeffs_socRand (S Nmax : ℕ) (r₁ r₂ : ℕ → Fin S → ℝ) :
    (toHorizonCoeffs S Nmax r₁ r₂).socRand = r₂ :=
  rfl

/-- Whenever `0 < Nmax` and `r₁, r₂` take values in `[0, 1]`, `toHorizonCoeffs S Nmax r₁ r₂`
satisfies `ParticleSwarm.HasAdmissibleCoeffs`. -/
theorem toHorizonCoeffs_admissible {S Nmax : ℕ} (hNmax : 0 < Nmax)
    {r₁ r₂ : ℕ → Fin S → ℝ}
    (hr₁ : ∀ k j, r₁ k j ∈ Set.Icc 0 1) (hr₂ : ∀ k j, r₂ k j ∈ Set.Icc 0 1) :
    ParticleSwarm.HasAdmissibleCoeffs (toHorizonCoeffs S Nmax r₁ r₂) := by
  rw [ParticleSwarm.hasAdmissibleCoeffs_def]
  refine ⟨fun k ↦ inertiaSched_mem_Ioo (Nat.min_le_right k Nmax) hNmax, ?_, ?_, hr₁, hr₂⟩
  · change 0 < d1Init
    norm_num [d1Init]
  · change 0 < d2Init
    norm_num [d2Init]

/-- On the benchmark configuration `n = 10` and `m = 90`, the swarm population size equals
`1020`. -/
theorem swarmSize_benchmark : swarmSize benchN benchM = 1020 := by
  rw [swarmSize_def, benchN_eq, benchM_eq]

/-- Benchmark PSO coefficient schedule with `S = 1020`, `N_max = 3000`, and midpoint random
multipliers satisfies `ParticleSwarm.HasAdmissibleCoeffs`. -/
theorem benchmarkCoeffs_admissible :
    ParticleSwarm.HasAdmissibleCoeffs
      (toHorizonCoeffs (swarmSize benchN benchM) defaultNmax
        (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)) := by
  have hN : 0 < defaultNmax := by
    change 0 < 3000
    norm_num
  exact toHorizonCoeffs_admissible hN
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

end SchedulesAndPSO

end Papers.arxiv_2209_05752
