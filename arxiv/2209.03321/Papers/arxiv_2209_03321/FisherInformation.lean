module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Callison, Dan E. Browne, "Improved
   maximum-likelihood quantum amplitude estimation", arXiv:2209.03321,
   https://arxiv.org/abs/2209.03321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2209_03321.GroverQAE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MLQAE Likelihood Functions and Exact Fisher Information

Formalizes Section 2.5 (`main.tex:295-374`) and Appendix A (`main.tex:798-870`,
`secapp:fisherinfoproof`) of Callison and Browne, *Improved maximum-likelihood quantum amplitude
estimation* (`arXiv:2209.03321`).

## Main definitions

* `Papers.arxiv_2209_03321.singleDepthLikelihood`, `recordLikelihood`: angle-parameterized
  single-depth and combined likelihood functions (`main.tex:298, 306`, `eq:singledepth_lf`,
  `eq:lf`).
* `Papers.arxiv_2209_03321.singleShotLikelihoodAmp`, `singleDepthLikelihoodAmp`,
  `weightedRecordLikelihoodAmp`: amplitude-parameterized likelihood functions (`main.tex:816`).
* `Papers.arxiv_2209_03321.scheduleSum1`, `scheduleSum2`, `mlqaeFisherInfo`, `mlqaeCalls`:
  schedule sums `S_D^{(1)}`, `S_D^{(2)}`, Fisher information `I(a)`, and total oracle calls
  `N_calls = N_shot S_D^{(1)}` (`main.tex:332-366`).
* `Papers.arxiv_2209_03321.binomialRecordMeasure`: product binomial distribution
  `⨂_j Bin(N_j, p_{d_j}(a))` over measurement records `h : Fin q → ℕ` using Mathlib's
  `ProbabilityTheory.binomial` and `MeasureTheory.Measure.pi`.

## Main results

* `Papers.arxiv_2209_03321.hasDerivAt_goodProbAmp`: exact derivative
  `(d/da) p_d(a) = ((2d + 1) / √(a (1 - a))) sin((2d + 1) θ_a) cos((2d + 1) θ_a)`
  (`main.tex:835-837`), together with `deriv_goodProbAmp_sign_counterexample` noting the missing
  sign factor in the intermediate square-root rewrite at `main.tex:838, 845`.
* `Papers.arxiv_2209_03321.singleShot_fisherInfo_eq`: single-shot Fisher information
  `I^{(single shot)}(a) = (2d + 1)² / (a (1 - a))` (`main.tex:858-861`).
* `Papers.arxiv_2209_03321.singleDepth_fisherInfo_eq`: `N_shot`-shot binomial Fisher
  information at depth `d`.
* `Papers.arxiv_2209_03321.weightedRecord_fisherInfo_eq` and `record_fisherInfo_eq`: additivity
  over independent depths giving `I(a) = (N_shot / (a (1 - a))) (S_D^{(2)})²`
  (`main.tex:332-333, 804, 866`).
-/

public section

namespace Papers.arxiv_2209_03321

open MeasureTheory ProbabilityTheory Finset Real
open scoped unitInterval ProbabilityTheory

/-! ### Likelihood functions and schedule summaries -/

/-- The depth-`d` good-state probability `p_d(a)` packaged in `unitInterval = [0, 1]`. -/
noncomputable def goodProbAmpUnit (d : ℕ) (a : ℝ) : I :=
  ⟨goodProbAmp d a, goodProbAmp_nonneg d a, goodProbAmp_le_one d a⟩

/-- Coercion of `goodProbAmpUnit` back to `ℝ`. -/
@[simp]
theorem coe_goodProbAmpUnit (d : ℕ) (a : ℝ) : (goodProbAmpUnit d a : ℝ) = goodProbAmp d a := by
  rfl

/-- Single-depth likelihood `L_d(θ; h, N_shot) = p_d(θ)^h (1 - p_d(θ))^{N_shot - h}`
(`main.tex:298`, `eq:singledepth_lf`). -/
noncomputable def singleDepthLikelihood (d N h : ℕ) (θ : ℝ) : ℝ :=
  goodProb d θ ^ h * (1 - goodProb d θ) ^ (N - h)

/-- Formula for `singleDepthLikelihood`. -/
theorem singleDepthLikelihood_eq (d N h : ℕ) (θ : ℝ) :
    singleDepthLikelihood d N h θ = goodProb d θ ^ h * (1 - goodProb d θ) ^ (N - h) := by
  rfl

/-- Combined likelihood `L(θ; h) = ∏_j L_{d_j}(θ; h_j, N_shot)` (`main.tex:306`, `eq:lf`). -/
noncomputable def recordLikelihood {q : ℕ} (D : Fin q → ℕ) (N : ℕ) (h : Fin q → ℕ) (θ : ℝ) : ℝ :=
  ∏ j : Fin q, singleDepthLikelihood (D j) N (h j) θ

/-- Formula for `recordLikelihood`. -/
theorem recordLikelihood_eq {q : ℕ} (D : Fin q → ℕ) (N : ℕ) (h : Fin q → ℕ) (θ : ℝ) :
    recordLikelihood D N h θ = ∏ j : Fin q, singleDepthLikelihood (D j) N (h j) θ := by
  rfl

/-- Amplitude-parameterized single-shot likelihood `p_d(a)^m (1 - p_d(a))^{1 - m}`
(`main.tex:816`). -/
noncomputable def singleShotLikelihoodAmp (d : ℕ) (m : ℕ) (a : ℝ) : ℝ :=
  goodProbAmp d a ^ m * (1 - goodProbAmp d a) ^ (1 - m)

/-- Amplitude-parameterized single-depth likelihood `L_d(a; h, N)`. -/
noncomputable def singleDepthLikelihoodAmp (d N h : ℕ) (a : ℝ) : ℝ :=
  singleDepthLikelihood d N h (amplitudeAngle a)

/-- Formula expressing `singleDepthLikelihoodAmp` in terms of `goodProbAmp`. -/
theorem singleDepthLikelihoodAmp_eq (d N h : ℕ) (a : ℝ) :
    singleDepthLikelihoodAmp d N h a =
      goodProbAmp d a ^ h * (1 - goodProbAmp d a) ^ (N - h) := by
  rw [singleDepthLikelihoodAmp, singleDepthLikelihood_eq, goodProbAmp_eq]

/-- Amplitude-parameterized combined likelihood with per-depth shot counts `N : Fin q → ℕ`. -/
noncomputable def weightedRecordLikelihoodAmp {q : ℕ} (D N : Fin q → ℕ) (h : Fin q → ℕ)
    (a : ℝ) : ℝ :=
  ∏ j : Fin q, singleDepthLikelihoodAmp (D j) (N j) (h j) a

/-- Schedule linear sum `S_D^{(1)} = ∑_{d ∈ D} (2d + 1)` (`main.tex:364`, `eq:SD1`). -/
def scheduleSum1 (D : List ℕ) : ℝ :=
  (D.map fun (d : ℕ) => (2 * (d : ℝ) + 1)).sum

/-- Formula for `scheduleSum1` as the sum of mapped odd weights `2d + 1`. -/
theorem scheduleSum1_eq_sum (D : List ℕ) :
    scheduleSum1 D = (D.map fun (d : ℕ) => (2 * (d : ℝ) + 1)).sum := by
  rfl

/-- Schedule root-mean-square sum `S_D^{(2)} = √(∑_{d ∈ D} (2d + 1)²)`
(`main.tex:339`, `eq:SD2`). -/
noncomputable def scheduleSum2 (D : List ℕ) : ℝ :=
  Real.sqrt (D.map fun (d : ℕ) => (2 * (d : ℝ) + 1) ^ 2).sum

/-- Total number of calls to `Â` for schedule `D` and `N_shot` shots per depth:
`N_calls = N_shot S_D^{(1)}` (`main.tex:356-357`, `eq:Ncalls_from_Nshot`). -/
def mlqaeCalls (D : List ℕ) (N_shot : ℕ) : ℝ :=
  (N_shot : ℝ) * scheduleSum1 D

/-- Formula for `mlqaeCalls`. -/
theorem mlqaeCalls_eq (D : List ℕ) (N_shot : ℕ) :
    mlqaeCalls D N_shot = (N_shot : ℝ) * scheduleSum1 D := by
  rfl

/-- Fisher information `I(a) = (N_shot / (a (1 - a))) (S_D^{(2)})²` (`main.tex:332-333`,
`eq:fisher_info`). -/
noncomputable def mlqaeFisherInfo (D : List ℕ) (N_shot : ℕ) (a : ℝ) : ℝ :=
  (N_shot : ℝ) / (a * (1 - a)) * (scheduleSum2 D) ^ 2

/-- Formula for `mlqaeFisherInfo`. -/
theorem mlqaeFisherInfo_eq (D : List ℕ) (N_shot : ℕ) (a : ℝ) :
    mlqaeFisherInfo D N_shot a = (N_shot : ℝ) / (a * (1 - a)) * (scheduleSum2 D) ^ 2 := by
  rfl

/-- Product binomial probability measure `⨂_j Bin(N_j, p_{d_j}(a))` over measurement records
`h : Fin q → ℕ` (`main.tex:516, 863`). -/
noncomputable def binomialRecordMeasure {q : ℕ} (D N : Fin q → ℕ) (a : ℝ) :
    Measure (Fin q → ℕ) :=
  Measure.pi fun j => Bin(N j, goodProbAmpUnit (D j) a)

/-- Empty-list value of `scheduleSum1`. -/
@[simp]
theorem scheduleSum1_nil : scheduleSum1 [] = 0 := by
  simp [scheduleSum1]

/-- Cons equation for `scheduleSum1`. -/
@[simp]
theorem scheduleSum1_cons (d : ℕ) (D : List ℕ) :
    scheduleSum1 (d :: D) = (2 * (d : ℝ) + 1) + scheduleSum1 D := by
  simp [scheduleSum1]

/-- Append equation for `scheduleSum1`. -/
@[simp]
theorem scheduleSum1_append (D₁ D₂ : List ℕ) :
    scheduleSum1 (D₁ ++ D₂) = scheduleSum1 D₁ + scheduleSum1 D₂ := by
  simp [scheduleSum1]

/-- Nonnegativity of `S_D^{(1)}`. -/
theorem scheduleSum1_nonneg (D : List ℕ) : 0 ≤ scheduleSum1 D := by
  unfold scheduleSum1
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    positivity

/-- Positivity of `S_D^{(1)}` for any nonempty schedule. -/
theorem scheduleSum1_pos {D : List ℕ} (hD : D ≠ []) : 0 < scheduleSum1 D := by
  cases D with
  | nil => exact absurd rfl hD
  | cons d tl =>
    rw [scheduleSum1_cons]
    have htl : 0 ≤ scheduleSum1 tl := scheduleSum1_nonneg tl
    positivity

/-- Exact squared form `(S_D^{(2)})² = ∑_{d ∈ D} (2d + 1)²`. -/
theorem scheduleSum2_sq (D : List ℕ) :
    (scheduleSum2 D) ^ 2 = (D.map fun (d : ℕ) => (2 * (d : ℝ) + 1) ^ 2).sum := by
  unfold scheduleSum2
  exact Real.sq_sqrt (List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    positivity)

/-- Formula for `scheduleSum2` as the square root of the sum of squares. -/
theorem scheduleSum2_eq_sqrt (D : List ℕ) :
    scheduleSum2 D = Real.sqrt (D.map fun (d : ℕ) => (2 * (d : ℝ) + 1) ^ 2).sum := by
  rfl

/-- Append equation for `(S_D^{(2)})²`. -/
theorem scheduleSum2_sq_append (D₁ D₂ : List ℕ) :
    (scheduleSum2 (D₁ ++ D₂)) ^ 2 = (scheduleSum2 D₁) ^ 2 + (scheduleSum2 D₂) ^ 2 := by
  rw [scheduleSum2_sq, scheduleSum2_sq, scheduleSum2_sq, List.map_append, List.sum_append]

/-- Nonnegativity of `S_D^{(2)}`. -/
theorem scheduleSum2_nonneg (D : List ℕ) : 0 ≤ scheduleSum2 D := by
  unfold scheduleSum2
  exact Real.sqrt_nonneg _

/-- Positivity of `S_D^{(2)}` for any nonempty schedule. -/
theorem scheduleSum2_pos {D : List ℕ} (hD : D ≠ []) : 0 < scheduleSum2 D := by
  cases D with
  | nil => exact absurd rfl hD
  | cons d tl =>
    unfold scheduleSum2
    apply Real.sqrt_pos.mpr
    simp only [List.map_cons, List.sum_cons]
    have htl : 0 ≤ (tl.map fun (y : ℕ) => (2 * (y : ℝ) + 1) ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        positivity
    positivity

/-- Equivalence between `List.ofFn D` sum and `Finset.univ` sum for `(S_D^{(2)})²`. -/
theorem scheduleSum2_sq_ofFn {q : ℕ} (D : Fin q → ℕ) :
    (scheduleSum2 (List.ofFn D)) ^ 2 = ∑ j : Fin q, (2 * (D j : ℝ) + 1) ^ 2 := by
  rw [scheduleSum2_sq, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Equivalence between `List.ofFn D` sum and `Finset.univ` sum for `S_D^{(1)}`. -/
theorem scheduleSum1_ofFn {q : ℕ} (D : Fin q → ℕ) :
    scheduleSum1 (List.ofFn D) = ∑ j : Fin q, (2 * (D j : ℝ) + 1) := by
  rw [scheduleSum1, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Equivalent expanded form of `mlqaeFisherInfo` matching `eq:fisher_info_predef`
(`main.tex:332`). -/
theorem mlqaeFisherInfo_ofFn {q : ℕ} (D : Fin q → ℕ) (N_shot : ℕ) (a : ℝ) :
    mlqaeFisherInfo (List.ofFn D) N_shot a =
      (N_shot : ℝ) / (a * (1 - a)) * ∑ j : Fin q, (2 * (D j : ℝ) + 1) ^ 2 := by
  rw [mlqaeFisherInfo, scheduleSum2_sq_ofFn]

/-- Positivity of `mlqaeFisherInfo` for nonempty schedule, `N_shot > 0`, and `a ∈ (0, 1)`. -/
theorem mlqaeFisherInfo_pos {D : List ℕ} {N_shot : ℕ} {a : ℝ}
    (hD : D ≠ []) (hN : 0 < N_shot) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < mlqaeFisherInfo D N_shot a := by
  rw [mlqaeFisherInfo]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hS : 0 < scheduleSum2 D := scheduleSum2_pos hD
  positivity

/-- Single-shot likelihood coincides with single-depth likelihood at `N = 1`. -/
theorem singleShotLikelihoodAmp_eq_singleDepth (d m : ℕ) (a : ℝ) :
    singleShotLikelihoodAmp d m a = singleDepthLikelihoodAmp d 1 m a := by
  rw [singleShotLikelihoodAmp, singleDepthLikelihoodAmp_eq]

/-! ### Derivatives of `amplitudeAngle`, `goodProbAmp`, and log-likelihoods (Appendix A) -/

/-- Derivative of `θ_a = arcsin √a` on `(0, 1)`: `(d/da) arcsin √a = 1 / (2 √(a (1 - a)))`
(`main.tex:837`). -/
theorem hasDerivAt_amplitudeAngle {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt amplitudeAngle (1 / (2 * Real.sqrt (a * (1 - a)))) a := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a :=
    Real.hasDerivAt_sqrt ha0.ne'
  have hs_ne_neg1 : Real.sqrt a ≠ -1 := by linarith [Real.sqrt_nonneg a]
  have hs_ne_1 : Real.sqrt a ≠ 1 := by
    intro h
    have hsq : Real.sqrt a ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt ha0.le, one_pow] at hsq
    linarith
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.sqrt a ^ 2)) (Real.sqrt a) :=
    Real.hasDerivAt_arcsin hs_ne_neg1 hs_ne_1
  have hcomp := harcsin.comp a hsqrt
  have hfun : amplitudeAngle = Real.arcsin ∘ Real.sqrt := funext amplitudeAngle_eq
  rw [hfun]
  convert hcomp using 1
  rw [Real.sq_sqrt ha0.le, Real.sqrt_mul ha0.le]
  ring

/-- Exact derivative of `p_d(a) = sin²((2d + 1) arcsin √a)` on `(0, 1)` (`main.tex:835-837`):
`(d/da) p_d(a) = ((2d + 1) / √(a (1 - a))) sin((2d + 1) θ_a) cos((2d + 1) θ_a)`. -/
theorem hasDerivAt_goodProbAmp (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (goodProbAmp d)
      ((2 * (d : ℝ) + 1) / Real.sqrt (a * (1 - a)) *
        Real.sin ((2 * (d : ℝ) + 1) * amplitudeAngle a) *
        Real.cos ((2 * (d : ℝ) + 1) * amplitudeAngle a)) a := by
  set c : ℝ := 2 * (d : ℝ) + 1
  have hθ : HasDerivAt (fun x => c * amplitudeAngle x)
      (c * (1 / (2 * Real.sqrt (a * (1 - a))))) a :=
    (hasDerivAt_amplitudeAngle ha0 ha1).const_mul c
  have hsin : HasDerivAt (fun x => Real.sin (c * amplitudeAngle x))
      (Real.cos (c * amplitudeAngle a) * (c * (1 / (2 * Real.sqrt (a * (1 - a)))))) a :=
    hθ.sin
  have hsq : HasDerivAt (fun x => Real.sin (c * amplitudeAngle x) ^ 2)
      (2 * Real.sin (c * amplitudeAngle a) ^ 1 *
        (Real.cos (c * amplitudeAngle a) * (c * (1 / (2 * Real.sqrt (a * (1 - a))))))) a :=
    hsin.pow 2
  have hfun : goodProbAmp d = fun x => Real.sin (c * amplitudeAngle x) ^ 2 := by
    funext x
    rw [goodProbAmp_eq, goodProb_eq]
  rw [hfun]
  convert hsq using 1
  ring

/-- Exact squared derivative identity
`((d/da) p_d(a))² = (2d + 1)² p_d(a) (1 - p_d(a)) / (a (1 - a))`
on `(0, 1)`, showing why the sign omission in `main.tex:838, 845` cancels upon squaring at
`main.tex:854`. -/
theorem deriv_goodProbAmp_sq (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (deriv (goodProbAmp d) a) ^ 2 =
      (2 * (d : ℝ) + 1) ^ 2 / (a * (1 - a)) * (goodProbAmp d a * (1 - goodProbAmp d a)) := by
  rw [(hasDerivAt_goodProbAmp d ha0 ha1).deriv]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hsq : Real.sqrt (a * (1 - a)) ^ 2 = a * (1 - a) := Real.sq_sqrt (by positivity)
  rw [goodProbAmp_eq, one_sub_goodProb, goodProb_eq]
  rw [mul_pow, mul_pow, div_pow, hsq]
  ring

/-- Formalization note counterexample (`main.tex:838, 845`): the intermediate rewrite replacing
`sin((2d + 1) θ_a) cos((2d + 1) θ_a)` by `+√(p_d(a) (1 - p_d(a)))` drops the sign whenever
`sin((2d + 1) θ_a) cos((2d + 1) θ_a) < 0`. At `d = 1`, `a = 1/2` (`θ_a = π/4`), the true
derivative is `-3` whereas the printed positive square-root expression equals `+3`. -/
theorem deriv_goodProbAmp_sign_counterexample :
    deriv (goodProbAmp 1) (1 / 2) = -3 ∧
      (2 * (1 : ℝ) + 1) / Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) *
        Real.sqrt (goodProbAmp 1 (1 / 2) * (1 - goodProbAmp 1 (1 / 2))) = 3 := by
  have hθ : amplitudeAngle (1 / 2) = π / 4 := by
    rw [amplitudeAngle_eq]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hne]
      linarith
    rw [hsqrt, ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harg : (2 * ((1 : ℕ) : ℝ) + 1) * amplitudeAngle (1 / 2) = 3 * π / 4 := by
    rw [hθ]; norm_num; ring
  have hsin : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt4 : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_goodProbAmp 1 (by norm_num) (by norm_num)).deriv, harg, hsin, hcos, hsqrt4]
    push_cast
    nlinarith [hsq2]
  · have hp : goodProbAmp 1 (1 / 2) = 1 / 2 := by
      rw [goodProbAmp_eq, goodProb_eq, harg, hsin]
      nlinarith [hsq2]
    rw [hp, hsqrt4]
    norm_num

/-- Score function derivative for a single-depth likelihood (`main.tex:826-851`): when `a ∈ (0, 1)`,
`0 < p_d(a) < 1`, and `h ≤ N`,
`(d/da) log L_d(a; h, N) = (p_d'(a) / (p_d(a) (1 - p_d(a)))) * (h - N p_d(a))`. -/
theorem hasDerivAt_log_singleDepthLikelihoodAmp (d N h : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < goodProbAmp d a) (hp1 : goodProbAmp d a < 1) (hh : h ≤ N) :
    HasDerivAt (fun x => Real.log (singleDepthLikelihoodAmp d N h x))
      (deriv (goodProbAmp d) a / (goodProbAmp d a * (1 - goodProbAmp d a)) *
        ((h : ℝ) - (N : ℝ) * goodProbAmp d a)) a := by
  have hp_deriv : HasDerivAt (goodProbAmp d) (deriv (goodProbAmp d) a) a := by
    have hd := hasDerivAt_goodProbAmp d ha0 ha1
    rwa [← hd.deriv] at hd
  have h1p0 : 0 < 1 - goodProbAmp d a := sub_pos.mpr hp1
  have hq_deriv : HasDerivAt (fun x => 1 - goodProbAmp d x) (-deriv (goodProbAmp d) a) a :=
    hp_deriv.const_sub 1
  have hpow1 : HasDerivAt (fun x => goodProbAmp d x ^ h)
      ((h : ℝ) * goodProbAmp d a ^ (h - 1) * deriv (goodProbAmp d) a) a :=
    hp_deriv.pow h
  have hpow2 : HasDerivAt (fun x => (1 - goodProbAmp d x) ^ (N - h))
      (((N - h : ℕ) : ℝ) * (1 - goodProbAmp d a) ^ ((N - h) - 1) * (-deriv (goodProbAmp d) a)) a :=
    hq_deriv.pow (N - h)
  have hfun : singleDepthLikelihoodAmp d N h =
      fun x => goodProbAmp d x ^ h * (1 - goodProbAmp d x) ^ (N - h) :=
    funext (singleDepthLikelihoodAmp_eq d N h)
  have hL : HasDerivAt (singleDepthLikelihoodAmp d N h)
      (((h : ℝ) * goodProbAmp d a ^ (h - 1) * deriv (goodProbAmp d) a) *
          (1 - goodProbAmp d a) ^ (N - h) +
        goodProbAmp d a ^ h *
          (((N - h : ℕ) : ℝ) * (1 - goodProbAmp d a) ^ ((N - h) - 1) *
            (-deriv (goodProbAmp d) a))) a := by
    rw [hfun]
    exact hpow1.mul hpow2
  have hL_pos : 0 < singleDepthLikelihoodAmp d N h a := by
    rw [singleDepthLikelihoodAmp_eq]
    positivity
  have hlog := hL.log hL_pos.ne'
  convert hlog using 1
  rw [singleDepthLikelihoodAmp_eq]
  have hsub_cast : ((N - h : ℕ) : ℝ) = (N : ℝ) - (h : ℝ) := Nat.cast_sub hh
  have hterm1 : (h : ℝ) * goodProbAmp d a ^ (h - 1) * goodProbAmp d a =
      (h : ℝ) * goodProbAmp d a ^ h := by
    cases h with
    | zero => simp
    | succ h' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hterm2 : ((N - h : ℕ) : ℝ) * (1 - goodProbAmp d a) ^ ((N - h) - 1) *
      (1 - goodProbAmp d a) = ((N - h : ℕ) : ℝ) * (1 - goodProbAmp d a) ^ (N - h) := by
    rcases Nat.eq_zero_or_pos (N - h) with h0 | hpos
    · simp [h0]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, Nat.succ_sub_one, pow_succ]
      ring
  have hp_ne : goodProbAmp d a ≠ 0 := hp0.ne'
  have h1p_ne : 1 - goodProbAmp d a ≠ 0 := h1p0.ne'
  have hpow1_ne : goodProbAmp d a ^ h ≠ 0 := pow_ne_zero h hp_ne
  have hpow2_ne : (1 - goodProbAmp d a) ^ (N - h) ≠ 0 := pow_ne_zero (N - h) h1p_ne
  rw [eq_div_iff (mul_ne_zero hpow1_ne hpow2_ne)]
  have hmul : deriv (goodProbAmp d) a / (goodProbAmp d a * (1 - goodProbAmp d a)) *
      ((h : ℝ) - (N : ℝ) * goodProbAmp d a) *
      (goodProbAmp d a ^ h * (1 - goodProbAmp d a) ^ (N - h)) =
      deriv (goodProbAmp d) a *
        ((h : ℝ) * goodProbAmp d a ^ h * (1 - goodProbAmp d a) ^ (N - h) / goodProbAmp d a -
          goodProbAmp d a ^ h * (((N - h : ℕ) : ℝ) * (1 - goodProbAmp d a) ^ (N - h)) /
            (1 - goodProbAmp d a)) := by
    rw [hsub_cast]
    field_simp [hp_ne, h1p_ne]
    ring
  rw [hmul, ← hterm1, ← hterm2]
  field_simp [hp_ne, h1p_ne]
  ring

/-- Score function derivative for a combined measurement record (`main.tex:306, 863`). -/
theorem hasDerivAt_log_weightedRecordLikelihoodAmp {q : ℕ} (D N : Fin q → ℕ) (h : Fin q → ℕ)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : ∀ j, 0 < goodProbAmp (D j) a) (hp1 : ∀ j, goodProbAmp (D j) a < 1)
    (hh : ∀ j, h j ≤ N j) :
    HasDerivAt (fun x => Real.log (weightedRecordLikelihoodAmp D N h x))
      (∑ j : Fin q,
        deriv (goodProbAmp (D j)) a / (goodProbAmp (D j) a * (1 - goodProbAmp (D j) a)) *
          ((h j : ℝ) - (N j : ℝ) * goodProbAmp (D j) a)) a := by
  have hpos_j : ∀ j : Fin q, 0 < singleDepthLikelihoodAmp (D j) (N j) (h j) a := fun j => by
    rw [singleDepthLikelihoodAmp_eq]
    have h1 : 0 < 1 - goodProbAmp (D j) a := sub_pos.mpr (hp1 j)
    have h0 : 0 < goodProbAmp (D j) a := hp0 j
    positivity
  have hcont_j : ∀ j : Fin q, ContinuousAt (singleDepthLikelihoodAmp (D j) (N j) (h j)) a := by
    intro j
    have hd := (hasDerivAt_log_singleDepthLikelihoodAmp (D j) (N j) (h j) ha0 ha1 (hp0 j) (hp1 j)
      (hh j)).continuousAt
    have hexp := Real.continuous_exp.continuousAt.comp hd
    refine hexp.congr ?_
    have hne : ∀ᶠ x in nhds a, 0 < singleDepthLikelihoodAmp (D j) (N j) (h j) x := by
      have hpcont : ContinuousAt (goodProbAmp (D j)) a :=
        (hasDerivAt_goodProbAmp (D j) ha0 ha1).continuousAt
      have h1 : ∀ᶠ x in nhds a, 0 < goodProbAmp (D j) x :=
        hpcont.eventually (lt_mem_nhds (hp0 j))
      have h2 : ∀ᶠ x in nhds a, goodProbAmp (D j) x < 1 :=
        hpcont.eventually (gt_mem_nhds (hp1 j))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [singleDepthLikelihoodAmp_eq]
      have hsub : 0 < 1 - goodProbAmp (D j) x := sub_pos.mpr hx2
      positivity
    filter_upwards [hne] with x hx
    exact Real.exp_log hx
  have hev : (fun x => Real.log (weightedRecordLikelihoodAmp D N h x)) =ᶠ[nhds a]
      fun x => ∑ j : Fin q, Real.log (singleDepthLikelihoodAmp (D j) (N j) (h j) x) := by
    have hall : ∀ᶠ x in nhds a, ∀ j : Fin q, 0 < singleDepthLikelihoodAmp (D j) (N j) (h j) x := by
      rw [Filter.eventually_all]
      intro j
      exact (hcont_j j).eventually (lt_mem_nhds (hpos_j j))
    filter_upwards [hall] with x hx
    rw [weightedRecordLikelihoodAmp, Real.log_prod fun j _ => (hx j).ne']
  have hsum : HasDerivAt
      (fun x => ∑ j : Fin q, Real.log (singleDepthLikelihoodAmp (D j) (N j) (h j) x))
      (∑ j : Fin q,
        deriv (goodProbAmp (D j)) a / (goodProbAmp (D j) a * (1 - goodProbAmp (D j) a)) *
          ((h j : ℝ) - (N j : ℝ) * goodProbAmp (D j) a)) a := by
    simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      hasDerivAt_log_singleDepthLikelihoodAmp (D j) (N j) (h j) ha0 ha1 (hp0 j) (hp1 j) (hh j)
  exact hsum.congr_of_eventuallyEq hev

/-! ### Exact moments of `ProbabilityTheory.binomial` and Fisher information theorems -/

private theorem binomial_mean (N : ℕ) (p : I) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(N, p) = (N : ℝ) * (p : ℝ) := by
  have hlaw : HasLaw (fun k : ℕ => (k : ℝ)) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨(Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).aemeasurable, rfl⟩
  have h := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  linarith

private theorem binomial_second_factorial_moment (N : ℕ) (p : I) :
    ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂Bin(N, p) = (N : ℝ) * ((N : ℝ) - 1) * (p : ℝ) ^ 2 := by
  rw [ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul]
  cases N with
  | zero => simp
  | succ N' =>
    cases N' with
    | zero =>
      rw [show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide]
      simp
    | succ m =>
      rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hterm1 : (((m + 1 + 1).choose (0 + 1) : ℝ) * (p : ℝ) ^ (0 + 1) *
          (1 - (p : ℝ)) ^ (m + 1 + 1 - (0 + 1)) *
          (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1))) = 0 := by
        norm_num
      rw [hterm1, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((m + 2).choose (j + 2) : ℝ) * (p : ℝ) ^ (j + 2) * (1 - (p : ℝ)) ^ (m + 2 - (j + 2)) *
            (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
          ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (p : ℝ) ^ 2 *
            ((m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j)) := by
        intro j _
        have hch : (m + 2).choose (j + 2) * ((j + 2) * (j + 1)) =
            (m + 2) * (m + 1) * m.choose j := by
          have h1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
          have h2 := Nat.add_one_mul_choose_eq m j
          nlinarith
        have hchR : ((m + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          exact_mod_cast hch
        have hsub : m + 2 - (j + 2) = m - j := by omega
        rw [hsub]
        have hj1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hj1, hm1, pow_add (p : ℝ) j 2]
        linear_combination (p : ℝ) ^ j * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (m - j) * hchR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbinom : ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j) = 1 := by
        have hadd := add_pow (p : ℝ) (1 - (p : ℝ)) m
        rw [add_sub_cancel, one_pow] at hadd
        calc ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j)
            = ∑ j ∈ Finset.range (m + 1),
              (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j) * (m.choose j : ℝ) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = 1 := hadd.symm
      rw [hbinom, mul_one]

/-- Exact variance of `ProbabilityTheory.binomial`: `∫ (k - N p)² dBin(N, p) = N p (1 - p)`. -/
theorem binomial_variance (N : ℕ) (p : I) :
    ∫ k : ℕ, ((k : ℝ) - (N : ℝ) * (p : ℝ)) ^ 2 ∂Bin(N, p) =
      (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hexpand : (fun k : ℕ => ((k : ℝ) - (N : ℝ) * (p : ℝ)) ^ 2) =
      fun k : ℕ => ((k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (N : ℝ) * (p : ℝ)) * (k : ℝ)) +
        ((N : ℝ) * (p : ℝ)) ^ 2 := by
    funext k; ring
  have hint12 : Integrable
      (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) + (1 - 2 * (N : ℝ) * (p : ℝ)) * (k : ℝ)) Bin(N, p) :=
    ProbabilityTheory.integrable_binomial _
  have hint1 : Integrable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1)) Bin(N, p) :=
    ProbabilityTheory.integrable_binomial _
  have hint2 : Integrable (fun k : ℕ => (1 - 2 * (N : ℝ) * (p : ℝ)) * (k : ℝ)) Bin(N, p) :=
    ProbabilityTheory.integrable_binomial _
  have hint3 : Integrable (fun _ : ℕ => ((N : ℝ) * (p : ℝ)) ^ 2) Bin(N, p) :=
    ProbabilityTheory.integrable_binomial _
  rw [hexpand, integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const, probReal_univ, one_smul,
    binomial_second_factorial_moment, binomial_mean]
  ring

private theorem binomial_ae_le (N : ℕ) (p : I) :
    ∀ᵐ k : ℕ ∂Bin(N, p), k ≤ N :=
  ProbabilityTheory.ae_le_of_hasLaw_binomial (X := id) (P := Bin(N, p))
    ⟨aemeasurable_id, Measure.map_id⟩

/-- **Single-shot Fisher information** (`main.tex:858-861`, Appendix A):
when `a ∈ (0, 1)` and `0 < p_d(a) < 1`,
`E_{m ~ Bin(1, p_d(a))}[((d/da) log L_d^{(single shot)}(a; m))²] = (2d + 1)² / (a (1 - a))`. -/
theorem singleShot_fisherInfo_eq (d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < goodProbAmp d a) (hp1 : goodProbAmp d a < 1) :
    ∫ m : ℕ, (deriv (fun x => Real.log (singleShotLikelihoodAmp d m x)) a) ^ 2
        ∂Bin(1, goodProbAmpUnit d a) =
      (2 * (d : ℝ) + 1) ^ 2 / (a * (1 - a)) := by
  have hae : (fun m : ℕ => (deriv (fun x => Real.log (singleShotLikelihoodAmp d m x)) a) ^ 2)
      =ᵐ[Bin(1, goodProbAmpUnit d a)]
      fun m : ℕ => (deriv (goodProbAmp d) a / (goodProbAmp d a * (1 - goodProbAmp d a))) ^ 2 *
        ((m : ℝ) - (1 : ℕ) * (goodProbAmpUnit d a : ℝ)) ^ 2 := by
    filter_upwards [binomial_ae_le 1 (goodProbAmpUnit d a)] with m hm
    have hfun : (fun x => Real.log (singleShotLikelihoodAmp d m x)) =
        fun x => Real.log (singleDepthLikelihoodAmp d 1 m x) := by
      funext x
      rw [singleShotLikelihoodAmp_eq_singleDepth]
    rw [hfun, (hasDerivAt_log_singleDepthLikelihoodAmp d 1 m ha0 ha1 hp0 hp1 hm).deriv,
      coe_goodProbAmpUnit, mul_pow]
  rw [integral_congr_ae hae, integral_const_mul, binomial_variance 1 (goodProbAmpUnit d a),
    coe_goodProbAmpUnit, div_pow, deriv_goodProbAmp_sq d ha0 ha1, Nat.cast_one]
  have hp_ne : goodProbAmp d a ≠ 0 := hp0.ne'
  have h1p_ne : 1 - goodProbAmp d a ≠ 0 := (sub_pos.mpr hp1).ne'
  have ha_ne : a ≠ 0 := ha0.ne'
  have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  field_simp [hp_ne, h1p_ne, ha_ne, h1a_ne]

/-- **Single-depth `N`-shot Fisher information** (`main.tex:863`):
for `h ~ Bin(N, p_d(a))`,
`E[((d/da) log L_d(a; h, N))²] = N (2d + 1)² / (a (1 - a))`. -/
theorem singleDepth_fisherInfo_eq (d N : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < goodProbAmp d a) (hp1 : goodProbAmp d a < 1) :
    ∫ h : ℕ, (deriv (fun x => Real.log (singleDepthLikelihoodAmp d N h x)) a) ^ 2
        ∂Bin(N, goodProbAmpUnit d a) =
      (N : ℝ) * (2 * (d : ℝ) + 1) ^ 2 / (a * (1 - a)) := by
  have hae : (fun h : ℕ => (deriv (fun x => Real.log (singleDepthLikelihoodAmp d N h x)) a) ^ 2)
      =ᵐ[Bin(N, goodProbAmpUnit d a)]
      fun h : ℕ => (deriv (goodProbAmp d) a / (goodProbAmp d a * (1 - goodProbAmp d a))) ^ 2 *
        ((h : ℝ) - (N : ℝ) * (goodProbAmpUnit d a : ℝ)) ^ 2 := by
    filter_upwards [binomial_ae_le N (goodProbAmpUnit d a)] with h hh
    rw [(hasDerivAt_log_singleDepthLikelihoodAmp d N h ha0 ha1 hp0 hp1 hh).deriv,
      coe_goodProbAmpUnit, mul_pow]
  rw [integral_congr_ae hae, integral_const_mul, binomial_variance N (goodProbAmpUnit d a),
    coe_goodProbAmpUnit, div_pow, deriv_goodProbAmp_sq d ha0 ha1]
  have hp_ne : goodProbAmp d a ≠ 0 := hp0.ne'
  have h1p_ne : 1 - goodProbAmp d a ≠ 0 := (sub_pos.mpr hp1).ne'
  have ha_ne : a ≠ 0 := ha0.ne'
  have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  field_simp [hp_ne, h1p_ne, ha_ne, h1a_ne]

private theorem integrable_of_ae_mem_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] (S : Finset α)
    (f : α → ℝ) (hS : ∀ᵐ x ∂μ, x ∈ S) :
    Integrable f μ := by
  have hfin : IntegrableOn f (S : Set α) μ := by
    clear hS
    induction S using Finset.cons_induction with
    | empty => simp
    | cons x s _ ih =>
      rw [Finset.coe_cons, Set.insert_eq]
      exact (MeasureTheory.integrableOn_singleton (f := f) (x := x) (μ := μ)).union ih
  have hind : Integrable (Set.indicator (S : Set α) f) μ :=
    hfin.integrable_indicator S.measurableSet
  refine hind.congr ?_
  filter_upwards [hS] with x hx
  exact Set.indicator_of_mem hx f

/-- **Full measurement-record Fisher information with arbitrary per-depth shot counts**
(`main.tex:332-333, 714, 863-867`): under the independent product binomial law
`h ~ ⨂_j Bin(N_j, p_{d_j}(a))`, the Fisher information is additive across depths and equals
`(1 / (a (1 - a))) ∑_j N_j (2 d_j + 1)²`. -/
theorem weightedRecord_fisherInfo_eq {q : ℕ} (D N : Fin q → ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : ∀ j, 0 < goodProbAmp (D j) a) (hp1 : ∀ j, goodProbAmp (D j) a < 1) :
    ∫ h : Fin q → ℕ, (deriv (fun x => Real.log (weightedRecordLikelihoodAmp D N h x)) a) ^ 2
        ∂(binomialRecordMeasure D N a) =
      (∑ j : Fin q, (N j : ℝ) * (2 * (D j : ℝ) + 1) ^ 2) / (a * (1 - a)) := by
  let μ : Fin q → Measure ℕ := fun j => Bin(N j, goodProbAmpUnit (D j) a)
  have hpi : binomialRecordMeasure D N a = Measure.pi μ := rfl
  rw [hpi]
  let scoreCoeff : Fin q → ℝ := fun j =>
    deriv (goodProbAmp (D j)) a / (goodProbAmp (D j) a * (1 - goodProbAmp (D j) a))
  let s : Fin q → ℕ → ℝ := fun j k => scoreCoeff j * ((k : ℝ) - (N j : ℝ) * goodProbAmp (D j) a)
  have hae_box : ∀ᵐ h : Fin q → ℕ ∂Measure.pi μ, ∀ j : Fin q, h j ≤ N j := by
    rw [ae_all_iff]
    intro j
    have hmp := MeasureTheory.measurePreserving_eval μ j
    exact hmp.quasiMeasurePreserving.ae (binomial_ae_le (N j) (goodProbAmpUnit (D j) a))
  let box : Finset (Fin q → ℕ) := Fintype.piFinset fun j => Finset.Iic (N j)
  have hae_mem_box : ∀ᵐ h : Fin q → ℕ ∂Measure.pi μ, h ∈ box := by
    filter_upwards [hae_box] with h hh
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Iic.mpr (hh j)
  have hae_score :
      (fun h : Fin q → ℕ =>
        (deriv (fun x => Real.log (weightedRecordLikelihoodAmp D N h x)) a) ^ 2)
      =ᵐ[Measure.pi μ]
      fun h : Fin q → ℕ => ∑ j : Fin q, ∑ k : Fin q, s j (h j) * s k (h k) := by
    filter_upwards [hae_box] with h hh
    rw [(hasDerivAt_log_weightedRecordLikelihoodAmp D N h ha0 ha1 hp0 hp1 hh).deriv,
      sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [integral_congr_ae hae_score]
  have hint_prod : ∀ j k : Fin q,
      Integrable (fun h : Fin q → ℕ => s j (h j) * s k (h k)) (Measure.pi μ) := fun j k =>
    integrable_of_ae_mem_finset box _ hae_mem_box
  rw [MeasureTheory.integral_finsetSum _ fun j _ =>
      integrable_of_ae_mem_finset box _ hae_mem_box]
  have hinner_sum : ∀ j : Fin q,
      ∫ h : Fin q → ℕ, (∑ k : Fin q, s j (h j) * s k (h k)) ∂Measure.pi μ =
      (N j : ℝ) * (2 * (D j : ℝ) + 1) ^ 2 / (a * (1 - a)) := by
    intro j
    rw [MeasureTheory.integral_finsetSum _ fun k _ => hint_prod j k]
    have hmean : ∀ i : Fin q, ∫ x : ℕ, s i x ∂(μ i) = 0 := fun i => by
      dsimp only [s, μ]
      rw [integral_const_mul,
        integral_sub (ProbabilityTheory.integrable_binomial _)
          (ProbabilityTheory.integrable_binomial _),
        binomial_mean, coe_goodProbAmpUnit, integral_const, probReal_univ, one_smul]
      ring
    have hindep_all : iIndepFun (fun i (h : Fin q → ℕ) => s i (h i)) (Measure.pi μ) :=
      ProbabilityTheory.iIndepFun_pi fun i => (Measurable.of_discrete (f := s i)).aemeasurable
    rw [Finset.sum_eq_single j]
    · have hmp := MeasureTheory.measurePreserving_eval μ j
      have heq : (∫ h : Fin q → ℕ, s j (h j) * s j (h j) ∂Measure.pi μ) =
          ∫ x : ℕ, s j x * s j x ∂(μ j) := by
        rw [← hmp.map_eq, integral_map (Measurable.of_discrete.aemeasurable)
          (Measurable.of_discrete.aestronglyMeasurable)]
      rw [heq]
      have hsq : (fun x : ℕ => s j x * s j x) =
          fun x : ℕ => scoreCoeff j ^ 2 *
            ((x : ℝ) - (N j : ℝ) * (goodProbAmpUnit (D j) a : ℝ)) ^ 2 := by
        funext x; dsimp only [s]; rw [coe_goodProbAmpUnit]; ring
      rw [hsq, integral_const_mul, binomial_variance (N j) (goodProbAmpUnit (D j) a),
        coe_goodProbAmpUnit]
      dsimp only [scoreCoeff]
      rw [div_pow, deriv_goodProbAmp_sq (D j) ha0 ha1]
      have hp_ne : goodProbAmp (D j) a ≠ 0 := (hp0 j).ne'
      have h1p_ne : 1 - goodProbAmp (D j) a ≠ 0 := (sub_pos.mpr (hp1 j)).ne'
      have ha_ne : a ≠ 0 := ha0.ne'
      have h1a_ne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
      field_simp [hp_ne, h1p_ne, ha_ne, h1a_ne]
    · intro k _ hkj
      have hind := hindep_all.indepFun hkj.symm
      have hmul := hind.integral_mul_eq_mul_integral
        ((Measurable.of_discrete (f := fun h : Fin q → ℕ => s j (h j))).aestronglyMeasurable)
        ((Measurable.of_discrete (f := fun h : Fin q → ℕ => s k (h k))).aestronglyMeasurable)
      change (∫ h : Fin q → ℕ, s j (h j) * s k (h k) ∂Measure.pi μ) = 0
      rw [show (fun h : Fin q → ℕ => s j (h j) * s k (h k)) =
          (fun h : Fin q → ℕ => s j (h j)) * (fun h : Fin q → ℕ => s k (h k)) from rfl, hmul]
      have hmj : ∫ h : Fin q → ℕ, s j (h j) ∂Measure.pi μ = ∫ x : ℕ, s j x ∂(μ j) := by
        have hmp := MeasureTheory.measurePreserving_eval μ j
        rw [← hmp.map_eq, integral_map (Measurable.of_discrete.aemeasurable)
          (Measurable.of_discrete.aestronglyMeasurable)]
      rw [hmj, hmean j, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Finset.sum_congr rfl fun j _ => hinner_sum j, Finset.sum_div]

/-- **Main Fisher information theorem of MLQAE** (`main.tex:332-333, 804, 866`, Appendix A):
with `N_shot` shots at each Grover depth `d_j` in schedule `D`,
`I(a) = (N_shot / (a (1 - a))) (S_D^{(2)})²`. -/
theorem record_fisherInfo_eq {q : ℕ} (D : Fin q → ℕ) (N_shot : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : ∀ j, 0 < goodProbAmp (D j) a) (hp1 : ∀ j, goodProbAmp (D j) a < 1) :
    ∫ h : Fin q → ℕ,
        (deriv (fun x => Real.log (weightedRecordLikelihoodAmp D (fun _ => N_shot) h x)) a) ^ 2
        ∂(binomialRecordMeasure D (fun _ => N_shot) a) =
      mlqaeFisherInfo (List.ofFn D) N_shot a := by
  rw [weightedRecord_fisherInfo_eq D (fun _ => N_shot) ha0 ha1 hp0 hp1,
    mlqaeFisherInfo_ofFn, ← Finset.mul_sum, div_mul_eq_mul_div]

end Papers.arxiv_2209_03321
