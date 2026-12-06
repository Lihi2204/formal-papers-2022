module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2205_14390.NoisyStability

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Explicit Squared-Exponential Gaussian Process Witness (`arXiv:2205.14390v1`)

This module constructs an explicit stationary centered Gaussian process with squared-exponential
covariance kernel $\Gamma(s, t) = \sigma^2 \exp(-(s - t)^2 / (2 l^2))$ via its analytic
Taylor/Hermite series expansion on an infinite i.i.d. standard Gaussian sequence, and establishes
simultaneous non-vacuity of the repaired Gaussian correctness bound
`prob_noisyDiagramGcd_eq_nat_of_gaussianCov` under standard Lean axioms:

- **I.I.D. Gaussian coordinate space**: `gpMeasure`, `gpCoord`, `iIndepFun_gpCoord`,
  `hasLaw_gpCoord`, `hasGaussianLaw_gpCoord`, `memLp_two_gpCoord`, `integral_gpCoord`,
  `integral_sq_gpCoord`, and `integral_mul_gpCoord_ne`.
- **Almost-sure linear growth**: Borel–Cantelli proof that `gpGrowthGoodSet`
  (`∃ N₀, ∀ n ≥ N₀, |ω n| ≤ n + 1`) is measurable and has full `gpMeasure`-measure.
- **Process construction, sample-path continuity, and measurability**: `gpHermiteCoeff`,
  `gpProcess`, `continuous_gpProcess`, `continuousOn_gpProcess`, and `measurable_gpProcess`.
- **`L²` domination, covariance, and Gaussianity**: `gpPartialSum`, `gpDom`, `memLp_two_gpDom`,
  `integral_gpProcess`, `integral_mul_gpProcess`, `isGaussianProcess_gpProcess`.
- **Simultaneous non-vacuity (`prop_gaussian_correctness_nonvacuity`)**: concrete instantiation of
  `prob_noisyDiagramGcd_eq_nat_of_gaussianCov` on `f x = cos (2π x)`, `γ t = 2 t`, `N = 2`,
  `δ = 1`, `σ = 1 / 10`, `l = 1`, `τ = 1 / 3`.
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology MeasureTheory ProbabilityTheory

/-! ### 1. Infinite i.i.d. standard Gaussian sequence space -/

/-- Infinite product measure of i.i.d. standard normal distributions on `ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def gpMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional formula for `gpMeasure`. -/
lemma gpMeasure_def : gpMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

scoped instance instIsProbabilityMeasureGpMeasure : IsProbabilityMeasure gpMeasure := by
  rw [gpMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω n` on the Gaussian sequence space `ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def gpCoord (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

/-- Unapplied definitional formula for `gpCoord`. -/
lemma gpCoord_def (n : ℕ) : gpCoord n = fun ω : ℕ → ℝ ↦ ω n := by rfl

/-- Pointwise evaluation of `gpCoord`. -/
@[simp]
lemma gpCoord_apply (n : ℕ) (ω : ℕ → ℝ) : gpCoord n ω = ω n := by rfl

/-- Measurability of each coordinate map `gpCoord n`. -/
@[fun_prop]
lemma measurable_gpCoord (n : ℕ) : Measurable (gpCoord n) := measurable_pi_apply n

/-- The coordinate maps `gpCoord n` are mutually independent under `gpMeasure`. -/
theorem iIndepFun_gpCoord : iIndepFun gpCoord gpMeasure := by
  rw [gpMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Each coordinate `gpCoord n` has law `gaussianReal 0 1` under `gpMeasure`. -/
theorem hasLaw_gpCoord (n : ℕ) : HasLaw (gpCoord n) (gaussianReal 0 1) gpMeasure where
  aemeasurable := (measurable_gpCoord n).aemeasurable
  map_eq := gpMeasure_def ▸ Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n

/-- Each coordinate `gpCoord n` has a Gaussian law under `gpMeasure`. -/
theorem hasGaussianLaw_gpCoord (n : ℕ) : HasGaussianLaw (gpCoord n) gpMeasure :=
  (hasLaw_gpCoord n).hasGaussianLaw

/-- Each coordinate `gpCoord n` belongs to `L²(gpMeasure)`. -/
theorem memLp_two_gpCoord (n : ℕ) : MemLp (gpCoord n) 2 gpMeasure :=
  (hasGaussianLaw_gpCoord n).memLp_two

/-- Each coordinate `gpCoord n` has expectation `0` under `gpMeasure`. -/
theorem integral_gpCoord (n : ℕ) : ∫ ω, gpCoord n ω ∂gpMeasure = 0 := by
  rw [(hasLaw_gpCoord n).integral_eq, integral_id_gaussianReal]

/-- Each coordinate `gpCoord n` has second moment `1` under `gpMeasure`. -/
theorem integral_sq_gpCoord (n : ℕ) : ∫ ω, gpCoord n ω ^ 2 ∂gpMeasure = 1 := by
  rw [← variance_of_integral_eq_zero (measurable_gpCoord n).aemeasurable (integral_gpCoord n),
    ← variance_id_map (measurable_gpCoord n).aemeasurable, (hasLaw_gpCoord n).map_eq,
    variance_id_gaussianReal]; norm_num

/-- Distinct coordinates `gpCoord m` and `gpCoord n` have product expectation `0`. -/
theorem integral_mul_gpCoord_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ ω, gpCoord m ω * gpCoord n ω ∂gpMeasure = 0 := by
  have hind := iIndepFun_gpCoord.indepFun hmn
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_gpCoord m).aestronglyMeasurable
    (measurable_gpCoord n).aestronglyMeasurable, integral_gpCoord m, integral_gpCoord n,
    mul_zero]

/-! ### 2. Almost-sure linear growth event `gpGrowthGoodSet` -/

/-- Event of sequences `ω : ℕ → ℝ` satisfying `|ω n| ≤ n + 1` eventually as `n → ∞`. -/
@[nolint defsWithUnderscore]
def gpGrowthGoodSet : Set (ℕ → ℝ) :=
  {ω : ℕ → ℝ | ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |ω n| ≤ (n : ℝ) + 1}

/-- Membership characterization for `gpGrowthGoodSet`. -/
lemma mem_gpGrowthGoodSet_iff (ω : ℕ → ℝ) :
    ω ∈ gpGrowthGoodSet ↔ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |ω n| ≤ (n : ℝ) + 1 := by rfl

/-- `gpGrowthGoodSet` is measurable in the product σ-algebra on `ℕ → ℝ`. -/
lemma measurableSet_gpGrowthGoodSet : MeasurableSet gpGrowthGoodSet := by
  have heq : gpGrowthGoodSet =
      ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n), {ω : ℕ → ℝ | |ω n| ≤ (n : ℝ) + 1} := by
    ext ω; simp [mem_gpGrowthGoodSet_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (continuous_abs.measurable.comp (measurable_gpCoord n)) measurable_const

/-- By Chebyshev's inequality and Borel–Cantelli, the complement of `gpGrowthGoodSet` has
`gpMeasure`-measure zero. -/
theorem gpMeasure_compl_gpGrowthGoodSet : gpMeasure gpGrowthGoodSetᶜ = 0 := by
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ | (n : ℝ) + 1 < |ω n|}
  have hcompl : gpGrowthGoodSetᶜ = Filter.limsup E Filter.atTop := by
    ext ω
    simp only [Set.mem_compl_iff, mem_gpGrowthGoodSet_iff, not_exists, not_forall, not_le,
      Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, exists_prop,
      Set.mem_ofPred_eq, E]
  have hbound : ∀ n : ℕ, gpMeasure.real (E n) ≤ 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have hsub : E n ⊆ {ω : ℕ → ℝ | (n : ℝ) + 1 ≤ |gpCoord n ω - gpMeasure[gpCoord n]|} :=
      fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, integral_gpCoord n, sub_zero, gpCoord_apply]; exact hω.le
    have hcheb := (measure_mono hsub).trans
      (meas_ge_le_variance_div_sq (memLp_two_gpCoord n) (by positivity))
    have hvar : Var[gpCoord n; gpMeasure] = 1 := by
      rw [variance_of_integral_eq_zero (measurable_gpCoord n).aemeasurable (integral_gpCoord n),
        integral_sq_gpCoord n]
    rw [hvar] at hcheb; rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsum_inv : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  rw [hcompl]
  exact measure_limsup_eq_zero_of_summable_measureReal
    (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound hsum_inv)

/-- Almost every sequence `ω : ℕ → ℝ` under `gpMeasure` lies in `gpGrowthGoodSet`. -/
theorem ae_mem_gpGrowthGoodSet : ∀ᵐ ω ∂gpMeasure, ω ∈ gpGrowthGoodSet :=
  ae_iff.mpr gpMeasure_compl_gpGrowthGoodSet

/-! ### 3. Analytic Hermite coefficients, process construction, continuity, and measurability -/

/-- `n`-th Hermite / Taylor coefficient
`φ_n(s) = σ * exp(-s^2 / (2 l^2)) * (s / l)^n / √(n!)` for the squared-exponential kernel. -/
@[nolint defsWithUnderscore]
noncomputable def gpHermiteCoeff (σ l : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  σ * Real.exp (-(s ^ 2) / (2 * l ^ 2)) * (s / l) ^ n / Real.sqrt (n.factorial : ℝ)

/-- Unapplied definitional formula for `gpHermiteCoeff`. -/
lemma gpHermiteCoeff_def (σ l : ℝ) (n : ℕ) :
    gpHermiteCoeff σ l n = fun s ↦ σ * Real.exp (-(s ^ 2) / (2 * l ^ 2)) * (s / l) ^ n /
      Real.sqrt (n.factorial : ℝ) := by rfl

/-- Pointwise evaluation of `gpHermiteCoeff`. -/
@[simp]
lemma gpHermiteCoeff_apply (σ l : ℝ) (n : ℕ) (s : ℝ) :
    gpHermiteCoeff σ l n s = σ * Real.exp (-(s ^ 2) / (2 * l ^ 2)) * (s / l) ^ n /
      Real.sqrt (n.factorial : ℝ) := by rfl

/-- Continuity of `s ↦ gpHermiteCoeff σ l n s`. -/
@[fun_prop]
lemma continuous_gpHermiteCoeff (σ l : ℝ) (n : ℕ) : Continuous (gpHermiteCoeff σ l n) := by
  rw [gpHermiteCoeff_def]; fun_prop

/-- Explicit stationary squared-exponential Gaussian process `gpProcess σ l t ω` on `ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def gpProcess (σ l t : ℝ) (ω : ℕ → ℝ) : ℝ := by classical
  exact if ω ∈ gpGrowthGoodSet then ∑' n : ℕ, gpHermiteCoeff σ l n t * ω n else 0

/-- Evaluation of `gpProcess` for sequences in `gpGrowthGoodSet`. -/
lemma gpProcess_of_mem {σ l t : ℝ} {ω : ℕ → ℝ} (hω : ω ∈ gpGrowthGoodSet) :
    gpProcess σ l t ω = ∑' n : ℕ, gpHermiteCoeff σ l n t * ω n := by classical
  change (if ω ∈ gpGrowthGoodSet then ∑' n : ℕ, gpHermiteCoeff σ l n t * ω n else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hω h

/-- Evaluation of `gpProcess` outside `gpGrowthGoodSet`. -/
lemma gpProcess_of_notMem {σ l t : ℝ} {ω : ℕ → ℝ} (hω : ω ∉ gpGrowthGoodSet) :
    gpProcess σ l t ω = 0 := by classical
  change (if ω ∈ gpGrowthGoodSet then ∑' n : ℕ, gpHermiteCoeff σ l n t * ω n else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hω

/-- Summability of `n ↦ ((n : ℝ) + 1) * c ^ n / √(n!)` for all `0 ≤ c` via an explicit
eventual `1 / 2`-geometric decay bound. -/
theorem summable_gpHermiteCoeff_mul_add_one {c : ℝ} (hc : 0 ≤ c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * c ^ n / Real.sqrt (n.factorial : ℝ)) := by
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * c ^ n / Real.sqrt (n.factorial : ℝ)
  let N₁ : ℕ := Nat.ceil (16 * c ^ 2)
  have hstep : ∀ n : ℕ, N₁ ≤ n → a (n + 1) ≤ (1 / 2) * a n := fun n hn ↦ by
    have h16c : (4 * c) ^ 2 ≤ (n : ℝ) + 1 := by
      have hN₁ : 16 * c ^ 2 ≤ (N₁ : ℝ) := Nat.le_ceil _
      have hn_real : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hc_le : c ≤ (1 / 4) * Real.sqrt ((n : ℝ) + 1) := by
      have := (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h16c); linarith
    have hsqrt_n1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_fac : 0 < Real.sqrt (n.factorial : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hfac_eq : Real.sqrt ((n + 1).factorial : ℝ) =
        Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; rfl
    have hnum_le : (((n + 1 : ℕ) : ℝ) + 1) * c ^ (n + 1) ≤
        (2 * ((n : ℝ) + 1)) * (c ^ n * ((1 / 4) * Real.sqrt ((n : ℝ) + 1))) := by
      rw [pow_succ]
      exact mul_le_mul (by push_cast; linarith)
        (mul_le_mul_of_nonneg_left hc_le (pow_nonneg hc n)) (by positivity) (by positivity)
    calc
      a (n + 1) = (((n + 1 : ℕ) : ℝ) + 1) * c ^ (n + 1) /
          (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ)) := by dsimp [a]; rw [hfac_eq]
      _ ≤ (2 * ((n : ℝ) + 1)) * (c ^ n * ((1 / 4) * Real.sqrt ((n : ℝ) + 1))) /
          (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (1 / 2) * (((n : ℝ) + 1) * c ^ n / Real.sqrt (n.factorial : ℝ)) := by
        field_simp [hsqrt_n1.ne', hsqrt_fac.ne']; ring
  have hgeom : ∀ k : ℕ, a (k + N₁) ≤ a N₁ * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a (k + 1 + N₁) = a ((k + N₁) + 1) := by ring_nf
        _ ≤ (1 / 2) * a (k + N₁) := hstep (k + N₁) (Nat.le_add_left N₁ k)
        _ ≤ (1 / 2) * (a N₁ * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = a N₁ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  exact (summable_nat_add_iff N₁).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hgeom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))

private lemma abs_gpHermiteCoeff_le {σ l R t : ℝ} (hR : |t / l| ≤ R) (n : ℕ) :
    |gpHermiteCoeff σ l n t| ≤ |σ| * R ^ n / Real.sqrt (n.factorial : ℝ) := by
  have hexp_le : Real.exp (-(t ^ 2) / (2 * l ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity))
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hR
  rw [gpHermiteCoeff_apply, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    |σ| * Real.exp (-(t ^ 2) / (2 * l ^ 2)) * |t / l| ^ n ≤ (|σ| * 1) * R ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg σ))
        (pow_le_pow_left₀ (abs_nonneg _) hR n) (by positivity) (by positivity)
    _ = |σ| * R ^ n := by ring

private lemma summable_gpHermiteCoeff_mul_of_le {σ l R t : ℝ} (hR : |t / l| ≤ R)
    {ω : ℕ → ℝ} (hω : ω ∈ gpGrowthGoodSet) :
    Summable (fun n : ℕ ↦ gpHermiteCoeff σ l n t * ω n) := by
  obtain ⟨N₀, hN₀⟩ := (mem_gpGrowthGoodSet_iff ω).mp hω
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hR
  have hsum_major : Summable
      (fun n : ℕ ↦ |σ| * (((n : ℝ) + 1) * R ^ n / Real.sqrt (n.factorial : ℝ))) :=
    (summable_gpHermiteCoeff_mul_add_one hR_nn).mul_left |σ|
  refine ((summable_nat_add_iff N₀).mp (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ ?_) ((summable_nat_add_iff N₀).mpr hsum_major))).of_abs
  rw [abs_mul]
  calc
    |gpHermiteCoeff σ l (k + N₀) t| * |ω (k + N₀)| ≤
        (|σ| * R ^ (k + N₀) / Real.sqrt ((k + N₀).factorial : ℝ)) *
          (((k + N₀ : ℕ) : ℝ) + 1) :=
      mul_le_mul (abs_gpHermiteCoeff_le hR (k + N₀))
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k)) (abs_nonneg _) (by positivity)
    _ = |σ| * ((((k + N₀ : ℕ) : ℝ) + 1) * R ^ (k + N₀) /
        Real.sqrt ((k + N₀).factorial : ℝ)) := by ring

/-- Absolute summability of `n ↦ gpHermiteCoeff σ l n t * ω n` on `gpGrowthGoodSet`. -/
theorem summable_gpHermiteCoeff_mul {σ l : ℝ} (hl : 0 < l) {t : ℝ} {ω : ℕ → ℝ}
    (hω : ω ∈ gpGrowthGoodSet) :
    Summable (fun n : ℕ ↦ gpHermiteCoeff σ l n t * ω n) :=
  summable_gpHermiteCoeff_mul_of_le (by rw [abs_div, abs_of_pos hl]) hω

private lemma continuousOn_gpProcess_Icc {σ l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) (ω : ℕ → ℝ) :
    ContinuousOn (fun t ↦ gpProcess σ l t ω) (Set.Icc (-R) R) := by
  classical
  by_cases hω : ω ∈ gpGrowthGoodSet
  · obtain ⟨N₀, hN₀⟩ := (mem_gpGrowthGoodSet_iff ω).mp hω
    rw [show (fun t ↦ gpProcess σ l t ω) = fun t ↦ ∑' n : ℕ, gpHermiteCoeff σ l n t * ω n from
      funext fun _ ↦ gpProcess_of_mem hω]
    let u : ℕ → ℝ := fun n ↦ if n < N₀ then
      |σ| * (R / l) ^ n / Real.sqrt (n.factorial : ℝ) * |ω n|
    else |σ| * (((n : ℝ) + 1) * (R / l) ^ n / Real.sqrt (n.factorial : ℝ))
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff N₀, show (fun k : ℕ ↦ u (k + N₀)) = fun k : ℕ ↦
          |σ| * ((((k + N₀ : ℕ) : ℝ) + 1) * (R / l) ^ (k + N₀) /
            Real.sqrt ((k + N₀).factorial : ℝ)) from
        funext fun k ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact (summable_nat_add_iff N₀).mpr
        ((summable_gpHermiteCoeff_mul_add_one (div_nonneg hR hl.le)).mul_left |σ|)
    refine continuousOn_tsum
      (fun n ↦ ((continuous_gpHermiteCoeff σ l n).mul continuous_const).continuousOn)
      hu_sum fun n t ht ↦ ?_
    have ht_div : |t / l| ≤ R / l := by
      rw [abs_div, abs_of_pos hl]; exact div_le_div_of_nonneg_right (abs_le.mpr ht) hl.le
    rw [Real.norm_eq_abs, abs_mul]; dsimp [u]
    split_ifs with hn
    · exact mul_le_mul_of_nonneg_right (abs_gpHermiteCoeff_le ht_div n) (abs_nonneg _)
    · calc
        |gpHermiteCoeff σ l n t| * |ω n| ≤
            (|σ| * (R / l) ^ n / Real.sqrt (n.factorial : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul (abs_gpHermiteCoeff_le ht_div n) (hN₀ n (Nat.le_of_not_lt hn))
            (abs_nonneg _) (by positivity)
        _ = |σ| * (((n : ℝ) + 1) * (R / l) ^ n / Real.sqrt (n.factorial : ℝ)) := by ring
  · rw [show (fun t ↦ gpProcess σ l t ω) = fun _ ↦ 0 from funext fun _ ↦ gpProcess_of_notMem hω]
    exact continuousOn_const

/-- Sample-path continuity of `t ↦ gpProcess σ l t ω` on `[0, 1]` for every `ω` when `0 < l`. -/
theorem continuousOn_gpProcess {σ l : ℝ} (hl : 0 < l) (ω : ℕ → ℝ) :
    ContinuousOn (fun t ↦ gpProcess σ l t ω) (Set.Icc 0 1) :=
  (continuousOn_gpProcess_Icc hl zero_le_one ω).mono
    (Set.Icc_subset_Icc (by norm_num) le_rfl)

/-- Global sample-path continuity of `t ↦ gpProcess σ l t ω` on `ℝ` for every `ω` when `0 < l`. -/
theorem continuous_gpProcess {σ l : ℝ} (hl : 0 < l) (ω : ℕ → ℝ) :
    Continuous (fun t ↦ gpProcess σ l t ω) := by
  rw [continuous_iff_continuousAt]; intro t
  exact (continuousOn_gpProcess_Icc (R := |t| + 1) hl (by positivity) ω).continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

/-- `K`-th partial sum approximation of `gpProcess σ l t ω`. -/
@[nolint defsWithUnderscore]
noncomputable def gpPartialSum (σ l : ℝ) (K : ℕ) (t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range K, gpHermiteCoeff σ l n t * ω n

/-- Pointwise evaluation of `gpPartialSum`. -/
@[simp]
lemma gpPartialSum_apply (σ l : ℝ) (K : ℕ) (t : ℝ) (ω : ℕ → ℝ) :
    gpPartialSum σ l K t ω = ∑ n ∈ Finset.range K, gpHermiteCoeff σ l n t * ω n := by rfl

/-- Measurability of `ω ↦ gpPartialSum σ l K t ω`. -/
@[fun_prop]
lemma measurable_gpPartialSum (σ l : ℝ) (K : ℕ) (t : ℝ) : Measurable (gpPartialSum σ l K t) :=
  Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (measurable_gpCoord n)

/-- Measurability of `ω ↦ gpProcess σ l t ω` on `ℕ → ℝ`. -/
@[fun_prop]
lemma measurable_gpProcess (σ l t : ℝ) : Measurable (gpProcess σ l t) := by
  classical
  let f : ℕ → (ℕ → ℝ) → ℝ := fun K ↦ gpGrowthGoodSet.piecewise (gpPartialSum σ l K t) (fun _ ↦ 0)
  have hf_meas : ∀ K : ℕ, Measurable (f K) := fun K ↦
    (measurable_gpPartialSum σ l K t).piecewise measurableSet_gpGrowthGoodSet measurable_const
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds (gpProcess σ l t)) := by
    rw [tendsto_pi_nhds]; intro ω
    by_cases hω : ω ∈ gpGrowthGoodSet
    · simp only [f, Set.piecewise_eq_of_mem _ _ _ hω, gpProcess_of_mem hω]
      exact (summable_gpHermiteCoeff_mul_of_le le_rfl hω).hasSum.tendsto_sum_nat
    · simp only [f, Set.piecewise_eq_of_notMem _ _ _ hω, gpProcess_of_notMem hω]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hf_meas hf_lim

/-! ### 4. `L²` domination, mean zero, covariance kernel, and `IsGaussianProcess` -/

/-- Absolute-series envelope `gpDom σ l t ω = ∑' n, |gpHermiteCoeff σ l n t| * |ω n|`. -/
@[nolint defsWithUnderscore]
noncomputable def gpDom (σ l t : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, |gpHermiteCoeff σ l n t| * |ω n|

/-- Pointwise evaluation of `gpDom`. -/
lemma gpDom_apply (σ l t : ℝ) (ω : ℕ → ℝ) :
    gpDom σ l t ω = ∑' n : ℕ, |gpHermiteCoeff σ l n t| * |ω n| := by rfl

private lemma gpDom_nonneg (σ l t : ℝ) (ω : ℕ → ℝ) : 0 ≤ gpDom σ l t ω := by
  rw [gpDom_apply]; exact tsum_nonneg fun _ ↦ by positivity

private lemma summable_abs_gpHermiteCoeff (σ l t : ℝ) :
    Summable (fun n : ℕ ↦ |gpHermiteCoeff σ l n t|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_gpHermiteCoeff_mul_add_one (abs_nonneg (t / l))).mul_left |σ|)
  calc
    |gpHermiteCoeff σ l n t| ≤ |σ| * |t / l| ^ n / Real.sqrt (n.factorial : ℝ) :=
      abs_gpHermiteCoeff_le le_rfl n
    _ ≤ (|σ| * |t / l| ^ n / Real.sqrt (n.factorial : ℝ)) * ((n : ℝ) + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = |σ| * (((n : ℝ) + 1) * |t / l| ^ n / Real.sqrt (n.factorial : ℝ)) := by ring

private lemma summable_abs_gpHermiteCoeff_mul_abs_of_mem {σ l t : ℝ} {ω : ℕ → ℝ}
    (hω : ω ∈ gpGrowthGoodSet) : Summable (fun n : ℕ ↦ |gpHermiteCoeff σ l n t| * |ω n|) := by
  simpa only [abs_mul] using
    (summable_gpHermiteCoeff_mul_of_le (σ := σ) (l := l) (t := t) le_rfl hω).abs

private lemma abs_gpPartialSum_le_gpDom_of_mem {σ l : ℝ} (K : ℕ) {t : ℝ} {ω : ℕ → ℝ}
    (hω : ω ∈ gpGrowthGoodSet) : |gpPartialSum σ l K t ω| ≤ gpDom σ l t ω := by
  rw [gpDom_apply]
  calc
    |gpPartialSum σ l K t ω| ≤ ∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t * ω n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t| * |ω n| := by simp_rw [abs_mul]
    _ ≤ ∑' n : ℕ, |gpHermiteCoeff σ l n t| * |ω n| :=
      (summable_abs_gpHermiteCoeff_mul_abs_of_mem hω).sum_le_tsum (Finset.range K)
        (fun _ _ ↦ by positivity)

private lemma abs_gpProcess_le_gpDom_of_mem {σ l t : ℝ} {ω : ℕ → ℝ}
    (hω : ω ∈ gpGrowthGoodSet) : |gpProcess σ l t ω| ≤ gpDom σ l t ω := by
  have hlim : Filter.Tendsto (fun K ↦ |gpPartialSum σ l K t ω|) Filter.atTop
      (nhds |gpProcess σ l t ω|) := by
    rw [gpProcess_of_mem hω]
    exact (summable_gpHermiteCoeff_mul_of_le le_rfl hω).hasSum.tendsto_sum_nat.abs
  exact le_of_tendsto hlim
    (Filter.Eventually.of_forall fun K ↦ abs_gpPartialSum_le_gpDom_of_mem K hω)

private lemma integral_sq_abs_partialSum_le (σ l : ℝ) (K : ℕ) (t : ℝ) :
    ∫ ω, (∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t| * |ω n|) ^ 2 ∂gpMeasure ≤
      (∑' n : ℕ, |gpHermiteCoeff σ l n t|) ^ 2 := by
  have hint_sq : ∀ n : ℕ, Integrable (fun ω : ℕ → ℝ ↦ (ω n) ^ 2) gpMeasure := fun n ↦
    (memLp_two_gpCoord n).integrable_sq
  have hint_prod : ∀ m n : ℕ, Integrable (fun ω : ℕ → ℝ ↦ |ω m| * |ω n|) gpMeasure :=
    fun m n ↦ ((memLp_two_gpCoord m).abs).integrable_mul ((memLp_two_gpCoord n).abs)
  have hprod_le : ∀ m n : ℕ, ∫ ω, |ω m| * |ω n| ∂gpMeasure ≤ 1 := fun m n ↦ by
    calc
      ∫ ω, |ω m| * |ω n| ∂gpMeasure ≤ ∫ ω, ((ω m) ^ 2 + (ω n) ^ 2) / 2 ∂gpMeasure :=
        integral_mono (hint_prod m n) (((hint_sq m).add (hint_sq n)).div_const 2) fun ω ↦ by
          nlinarith [sq_nonneg (|ω m| - |ω n|), sq_abs (ω m), sq_abs (ω n)]
      _ = ((∫ ω, gpCoord m ω ^ 2 ∂gpMeasure) + (∫ ω, gpCoord n ω ^ 2 ∂gpMeasure)) / 2 := by
        rw [integral_div, integral_add (hint_sq m) (hint_sq n)]; rfl
      _ = 1 := by rw [integral_sq_gpCoord m, integral_sq_gpCoord n]; norm_num
  have hsum_expand : ∀ ω : ℕ → ℝ,
      (∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t| * |ω n|) ^ 2 =
        ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
          (|gpHermiteCoeff σ l m t| * |gpHermiteCoeff σ l n t|) * (|ω m| * |ω n|) := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hsum_expand]
  rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ MeasureTheory.integrable_finsetSum _
    fun n _ ↦ (hint_prod m n).const_mul _]
  calc
    ∑ m ∈ Finset.range K, ∫ ω, ∑ n ∈ Finset.range K,
        (|gpHermiteCoeff σ l m t| * |gpHermiteCoeff σ l n t|) * (|ω m| * |ω n|) ∂gpMeasure =
        ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K, (|gpHermiteCoeff σ l m t| *
          |gpHermiteCoeff σ l n t|) * ∫ ω, |ω m| * |ω n| ∂gpMeasure :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (hint_prod m n).const_mul _]
        exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
    _ ≤ ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
        (|gpHermiteCoeff σ l m t| * |gpHermiteCoeff σ l n t|) * 1 :=
      Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (hprod_le m n) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t|) ^ 2 := by
      simp_rw [mul_one]; rw [← Finset.sum_mul_sum, ← sq]
    _ ≤ (∑' n : ℕ, |gpHermiteCoeff σ l n t|) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        ((summable_abs_gpHermiteCoeff σ l t).sum_le_tsum (Finset.range K)
          (fun _ _ ↦ abs_nonneg _)) 2

private lemma aestronglyMeasurable_gpDom (σ l t : ℝ) :
    AEStronglyMeasurable (gpDom σ l t) gpMeasure := by
  let S : ℕ → (ℕ → ℝ) → ℝ := fun K ω ↦ ∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t| * |ω n|
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun K ↦ (Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
      (continuous_abs.measurable.comp (measurable_gpCoord n))).aestronglyMeasurable)
    (ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ (summable_abs_gpHermiteCoeff_mul_abs_of_mem
      (σ := σ) (l := l) (t := t) hω).hasSum.tendsto_sum_nat)

/-- `L²(gpMeasure)` membership of the dominating envelope `gpDom σ l t`. -/
theorem memLp_two_gpDom (σ l t : ℝ) : MemLp (gpDom σ l t) 2 gpMeasure := by
  let S : ℕ → (ℕ → ℝ) → ℝ := fun K ω ↦ ∑ n ∈ Finset.range K, |gpHermiteCoeff σ l n t| * |ω n|
  have hS_meas : ∀ K : ℕ, Measurable (S K) := fun K ↦ Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (continuous_abs.measurable.comp (measurable_gpCoord n))
  have hS_int : ∀ K : ℕ, Integrable (fun ω ↦ (S K ω) ^ 2) gpMeasure := fun K ↦
    (MeasureTheory.memLp_finsetSum (Finset.range K)
      fun n _ ↦ ((memLp_two_gpCoord n).abs).const_mul _).integrable_sq
  have htend := lintegral_tendsto_of_tendsto_of_monotone
    (fun K ↦ ((hS_meas K).pow_const 2).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall fun ω K₁ K₂ hK ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
          fun _ _ _ ↦ by positivity) 2))
    (ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((summable_abs_gpHermiteCoeff_mul_abs_of_mem hω).hasSum.tendsto_sum_nat).pow 2))
  have hle_const : ∀ K : ℕ, ∫⁻ ω, ENNReal.ofReal ((S K ω) ^ 2) ∂gpMeasure ≤
      ENNReal.ofReal ((∑' n : ℕ, |gpHermiteCoeff σ l n t|) ^ 2) := fun K ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_int K)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_abs_partialSum_le σ l K t)
  have hsq_int : Integrable (fun ω ↦ (gpDom σ l t ω) ^ 2) gpMeasure := by
    refine ⟨(aestronglyMeasurable_gpDom σ l t).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)]
    exact (le_of_tendsto htend
      (Filter.Eventually.of_forall hle_const)).trans_lt ENNReal.ofReal_lt_top
  exact (memLp_two_iff_integrable_sq (aestronglyMeasurable_gpDom σ l t)).mpr hsq_int

/-- `L¹(gpMeasure)` integrability of `gpDom σ l t`. -/
theorem integrable_gpDom (σ l t : ℝ) : Integrable (gpDom σ l t) gpMeasure :=
  (memLp_two_gpDom σ l t).integrable one_le_two

/-- `L¹(gpMeasure)` integrability of `(gpDom σ l t) ^ 2`. -/
theorem integrable_sq_gpDom (σ l t : ℝ) :
    Integrable (fun ω ↦ (gpDom σ l t ω) ^ 2) gpMeasure :=
  (memLp_two_gpDom σ l t).integrable_sq

private lemma ae_tendsto_gpPartialSum (σ l t : ℝ) :
    ∀ᵐ ω ∂gpMeasure,
      Filter.Tendsto (fun K ↦ gpPartialSum σ l K t ω) Filter.atTop (nhds (gpProcess σ l t ω)) :=
  ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
    rw [gpProcess_of_mem hω]
    exact (summable_gpHermiteCoeff_mul_of_le le_rfl hω).hasSum.tendsto_sum_nat

/-- `L²(gpMeasure)` membership of `gpProcess σ l t`. -/
theorem memLp_two_gpProcess (σ l t : ℝ) : MemLp (gpProcess σ l t) 2 gpMeasure := by
  refine (memLp_two_gpDom σ l t).mono' (measurable_gpProcess σ l t).aestronglyMeasurable ?_
  filter_upwards [ae_mem_gpGrowthGoodSet] with ω hω
  simpa [Real.norm_eq_abs] using abs_gpProcess_le_gpDom_of_mem hω

/-- `L¹(gpMeasure)` integrability of `gpProcess σ l t`. -/
theorem integrable_gpProcess (σ l t : ℝ) : Integrable (gpProcess σ l t) gpMeasure :=
  (memLp_two_gpProcess σ l t).integrable one_le_two

/-- Centeredness of the process: `∫ ω, gpProcess σ l t ω ∂gpMeasure = 0` for `0 < l`. -/
theorem integral_gpProcess (σ l : ℝ) (_hl : 0 < l) (t : ℝ) :
    ∫ ω, gpProcess σ l t ω ∂gpMeasure = 0 := by
  have htend := tendsto_integral_of_dominated_convergence (gpDom σ l t)
    (fun K ↦ (measurable_gpPartialSum σ l K t).aestronglyMeasurable) (integrable_gpDom σ l t)
    (fun K ↦ ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
      simpa [Real.norm_eq_abs] using abs_gpPartialSum_le_gpDom_of_mem K hω)
    (ae_tendsto_gpPartialSum σ l t)
  have hzero : ∀ K : ℕ, ∫ ω, gpPartialSum σ l K t ω ∂gpMeasure = 0 := fun K ↦ by
    have heq : gpPartialSum σ l K t =
        fun ω ↦ ∑ n ∈ Finset.range K, gpHermiteCoeff σ l n t * gpCoord n ω := rfl
    rw [heq, MeasureTheory.integral_finsetSum _ fun n _ ↦
      ((memLp_two_gpCoord n).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [integral_const_mul, integral_gpCoord n, mul_zero]
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Exact squared-exponential covariance identity for `gpProcess`:
`∫ ω, gpProcess σ l s ω * gpProcess σ l t ω ∂gpMeasure =`
`σ ^ 2 * exp (-((s - t) ^ 2) / (2 * l ^ 2))`. -/
theorem integral_mul_gpProcess (σ l : ℝ) (hl : 0 < l) (s t : ℝ) :
    ∫ ω, gpProcess σ l s ω * gpProcess σ l t ω ∂gpMeasure =
      σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)) := by
  let F : ℕ → (ℕ → ℝ) → ℝ := fun K ω ↦ gpPartialSum σ l K s ω * gpPartialSum σ l K t ω
  have hF_meas : ∀ K : ℕ, AEStronglyMeasurable (F K) gpMeasure := fun K ↦
    ((measurable_gpPartialSum σ l K s).mul
      (measurable_gpPartialSum σ l K t)).aestronglyMeasurable
  have htend_int := tendsto_integral_of_dominated_convergence
    (fun ω ↦ gpDom σ l s ω * gpDom σ l t ω) hF_meas
    ((memLp_two_gpDom σ l s).integrable_mul (memLp_two_gpDom σ l t))
    (fun K ↦ ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_gpPartialSum_le_gpDom_of_mem K hω)
        (abs_gpPartialSum_le_gpDom_of_mem K hω) (abs_nonneg _) (gpDom_nonneg σ l s ω))
    ((ae_tendsto_gpPartialSum σ l s).mp
      ((ae_tendsto_gpPartialSum σ l t).mono fun _ ht hs ↦ hs.mul ht))
  have hF_int : ∀ K : ℕ, ∫ ω, F K ω ∂gpMeasure =
      σ ^ 2 * Real.exp (-(s ^ 2 + t ^ 2) / (2 * l ^ 2)) *
        ∑ n ∈ Finset.range K, (s * t / l ^ 2) ^ n / (n.factorial : ℝ) := fun K ↦ by
    classical
    have hcoord_int : ∀ m n : ℕ, Integrable (fun ω : ℕ → ℝ ↦ ω m * ω n) gpMeasure := fun m n ↦
      (memLp_two_gpCoord m).integrable_mul (memLp_two_gpCoord n)
    have hF_expand : ∀ ω : ℕ → ℝ, F K ω = ∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
        (gpHermiteCoeff σ l m s * gpHermiteCoeff σ l n t) * (ω m * ω n) := fun ω ↦ by
      dsimp [F]; rw [gpPartialSum_apply, gpPartialSum_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hF_expand]
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ MeasureTheory.integrable_finsetSum _
      fun n _ ↦ (hcoord_int m n).const_mul _]
    have hinner : ∀ m ∈ Finset.range K,
        (∫ ω, ∑ n ∈ Finset.range K,
            (gpHermiteCoeff σ l m s * gpHermiteCoeff σ l n t) * (ω m * ω n) ∂gpMeasure) =
          gpHermiteCoeff σ l m s * gpHermiteCoeff σ l m t := fun m hm ↦ by
      rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (hcoord_int m n).const_mul _]
      have hterm : ∀ n ∈ Finset.range K,
          (∫ ω, (gpHermiteCoeff σ l m s * gpHermiteCoeff σ l n t) * (ω m * ω n) ∂gpMeasure) =
            if n = m then gpHermiteCoeff σ l m s * gpHermiteCoeff σ l m t else 0 := fun n _ ↦ by
        rw [integral_const_mul]
        split_ifs with hnm
        · rw [hnm, show (fun ω : ℕ → ℝ ↦ ω m * ω m) = fun ω ↦ gpCoord m ω ^ 2 from
              funext fun ω ↦ (sq (ω m)).symm, integral_sq_gpCoord m, mul_one]
        · rw [show (fun ω : ℕ → ℝ ↦ ω m * ω n) = fun ω ↦ gpCoord m ω * gpCoord n ω from rfl,
            integral_mul_gpCoord_ne (Ne.symm hnm), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp_mul : Real.exp (-(s ^ 2) / (2 * l ^ 2)) * Real.exp (-(t ^ 2) / (2 * l ^ 2)) =
        Real.exp (-(s ^ 2 + t ^ 2) / (2 * l ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow_mul : (s / l) ^ n * (t / l) ^ n = (s * t / l ^ 2) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [gpHermiteCoeff_apply, gpHermiteCoeff_apply, div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _),
      show (σ * Real.exp (-(s ^ 2) / (2 * l ^ 2)) * (s / l) ^ n *
          (σ * Real.exp (-(t ^ 2) / (2 * l ^ 2)) * (t / l) ^ n)) / (n.factorial : ℝ) =
          σ ^ 2 * (Real.exp (-(s ^ 2) / (2 * l ^ 2)) * Real.exp (-(t ^ 2) / (2 * l ^ 2))) *
            (((s / l) ^ n * (t / l) ^ n) / (n.factorial : ℝ)) by ring,
      hexp_mul, hpow_mul]
  have hsum_exp : Filter.Tendsto
      (fun K ↦ σ ^ 2 * Real.exp (-(s ^ 2 + t ^ 2) / (2 * l ^ 2)) *
        ∑ n ∈ Finset.range K, (s * t / l ^ 2) ^ n / (n.factorial : ℝ)) Filter.atTop
      (nhds (σ ^ 2 * Real.exp (-(s ^ 2 + t ^ 2) / (2 * l ^ 2)) * Real.exp (s * t / l ^ 2))) := by
    have htsum := (Real.summable_pow_div_factorial (s * t / l ^ 2)).hasSum.tendsto_sum_nat
    rw [show (∑' n : ℕ, (s * t / l ^ 2) ^ n / (n.factorial : ℝ)) = Real.exp (s * t / l ^ 2) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at htsum
    exact htsum.const_mul _
  simp_rw [hF_int] at htend_int
  rw [tendsto_nhds_unique htend_int hsum_exp, mul_assoc, ← Real.exp_add]
  congr 2; field_simp [hl.ne']; ring

private lemma hasGaussianLaw_of_tendsto_ae_dom {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} {X_K : ℕ → Ω → E} {B : Ω → ℝ}
    (hX_meas : Measurable X) (hXK_meas : ∀ K : ℕ, Measurable (X_K K))
    (hXK_gauss : ∀ K : ℕ, HasGaussianLaw (X_K K) P) (hB_memLp : MemLp B 2 P)
    (hX_bound : ∀ᵐ ω ∂P, ‖X ω‖ ≤ B ω) (hXK_bound : ∀ K : ℕ, ∀ᵐ ω ∂P, ‖X_K K ω‖ ≤ B ω)
    (hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun K ↦ X_K K ω) Filter.atTop (nhds (X ω))) :
    HasGaussianLaw X P := by
  rw [hasGaussianLaw_iff_charFunDual_map_eq hX_meas.aemeasurable]; intro L
  let B_L : Ω → ℝ := fun ω ↦ ‖L‖ * B ω
  have hBL_memLp : MemLp B_L 2 P := hB_memLp.const_mul ‖L‖
  have hLX_bound : ∀ᵐ ω ∂P, |L (X ω)| ≤ B_L ω := hX_bound.mono fun _ hω ↦
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hLXK_bound : ∀ K : ℕ, ∀ᵐ ω ∂P, |L (X_K K ω)| ≤ B_L ω := fun K ↦
    (hXK_bound K).mono fun _ hω ↦
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hLX_memLp : MemLp (L ∘ X) 2 P := hBL_memLp.mono'
    (L.continuous.measurable.comp hX_meas).aestronglyMeasurable
    (hLX_bound.mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hLX_lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun K ↦ L (X_K K ω)) Filter.atTop (nhds (L (X ω))) :=
    hlim.mono fun _ hω ↦ L.continuous.continuousAt.tendsto.comp hω
  have hcf_lhs : Filter.Tendsto (fun K ↦ charFunDual (P.map (X_K K)) L)
      Filter.atTop (nhds (charFunDual (P.map X) L)) := by
    have hcont_exp : Continuous (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have heq_map : ∀ K : ℕ, charFunDual (P.map (X_K K)) L =
        ∫ ω, Complex.exp ((L (X_K K ω) : ℂ) * Complex.I) ∂P := fun K ↦ by
      rw [charFunDual_apply]
      exact integral_map (hXK_meas K).aemeasurable
        (hcont_exp.comp L.continuous).aestronglyMeasurable
    have heq_map_X : charFunDual (P.map X) L =
        ∫ ω, Complex.exp ((L (X ω) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply]
      exact integral_map hX_meas.aemeasurable
        (hcont_exp.comp L.continuous).aestronglyMeasurable
    simp_rw [heq_map]; rw [heq_map_X]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun K ↦ (hcont_exp.measurable.comp (L.continuous.measurable.comp
        (hXK_meas K))).aestronglyMeasurable) (integrable_const _)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (hLX_lim.mono fun _ hω ↦ hcont_exp.continuousAt.tendsto.comp hω)
  have hmean_lim : Filter.Tendsto (fun K ↦ P[L ∘ X_K K]) Filter.atTop (nhds (P[L ∘ X])) :=
    tendsto_integral_of_dominated_convergence B_L
      (fun K ↦ (L.continuous.measurable.comp (hXK_meas K)).aestronglyMeasurable)
      (hBL_memLp.integrable one_le_two)
      (fun K ↦ (hLXK_bound K).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω) hLX_lim
  have hsq_lim : Filter.Tendsto (fun K ↦ ∫ ω, (L (X_K K ω)) ^ 2 ∂P)
      Filter.atTop (nhds (∫ ω, (L (X ω)) ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ B_L ω ^ 2)
      (fun K ↦ ((L.continuous.measurable.comp (hXK_meas K)).pow_const 2).aestronglyMeasurable)
      hBL_memLp.integrable_sq
      (fun K ↦ (hLXK_bound K).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      (hLX_lim.mono fun _ hω ↦ hω.pow 2)
  have hvar_lim : Filter.Tendsto (fun K ↦ Var[L ∘ X_K K; P])
      Filter.atTop (nhds (Var[L ∘ X; P])) := by
    rw [variance_eq_sub hLX_memLp]
    exact (hsq_lim.sub (hmean_lim.pow 2)).congr
      (fun K ↦ (variance_eq_sub ((hXK_gauss K).map L).memLp_two).symm)
  have hcf_rhs : Filter.Tendsto
      (fun K ↦ Complex.exp ((P[L ∘ X_K K] : ℝ) * Complex.I - Var[L ∘ X_K K; P] / 2))
      Filter.atTop (nhds (Complex.exp ((P[L ∘ X] : ℝ) * Complex.I - Var[L ∘ X; P] / 2))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hmean_lim).mul
        tendsto_const_nhds).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_lim).div_const 2))
  exact tendsto_nhds_unique (hcf_lhs.congr'
    (Filter.Eventually.of_forall fun K ↦ (hXK_gauss K).charFunDual_map_eq L)) hcf_rhs

/-- `gpProcess σ l` is a genuine Gaussian process on `(ℕ → ℝ, gpMeasure)` for `0 < l`. -/
theorem isGaussianProcess_gpProcess {σ l : ℝ} (_hl : 0 < l) :
    IsGaussianProcess (gpProcess σ l) gpMeasure where
  hasGaussianLaw I := by
    let X : (ℕ → ℝ) → (I → ℝ) := fun ω ↦ I.restrict fun t ↦ gpProcess σ l t ω
    let X_K : ℕ → (ℕ → ℝ) → (I → ℝ) := fun K ω ↦ I.restrict fun t ↦ gpPartialSum σ l K t ω
    let B : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ t : I, gpDom σ l t.1 ω
    have hXK_gauss : ∀ K : ℕ, HasGaussianLaw (X_K K) gpMeasure := fun K ↦ by
      let Z_K : (ℕ → ℝ) → (Fin K → ℝ) := fun ω k ↦ gpCoord k.1 ω
      have hZK_gauss : HasGaussianLaw Z_K gpMeasure :=
        iIndepFun.hasGaussianLaw (fun k ↦ hasGaussianLaw_gpCoord k.1)
          (iIndepFun_gpCoord.precomp Fin.val_injective)
      let A_K : (Fin K → ℝ) →L[ℝ] (I → ℝ) :=
        { toFun := fun x t ↦ ∑ k : Fin K, gpHermiteCoeff σ l k.1 t.1 * x k
          map_add' := fun x y ↦ by ext t; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            ext t
            simp only [Finset.mul_sum, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring }
      have hcomp : X_K K = A_K ∘ Z_K := by
        ext ω t
        change gpPartialSum σ l K t.1 ω = ∑ k : Fin K, gpHermiteCoeff σ l k.1 t.1 * gpCoord k.1 ω
        rw [gpPartialSum_apply, ← Fin.sum_univ_eq_sum_range]; rfl
      rw [hcomp]
      exact hZK_gauss.map A_K
    refine hasGaussianLaw_of_tendsto_ae_dom (X := X) (X_K := X_K) (B := B)
      (measurable_pi_iff.mpr fun t ↦ measurable_gpProcess σ l t.1)
      (fun K ↦ measurable_pi_iff.mpr fun t ↦ measurable_gpPartialSum σ l K t.1)
      hXK_gauss
      (MeasureTheory.memLp_finsetSum (Finset.univ : Finset I)
        fun t _ ↦ memLp_two_gpDom σ l t.1)
      (ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
        dsimp only [B]
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun t _ ↦ gpDom_nonneg σ l t.1 ω)]
        intro t; rw [Real.norm_eq_abs]
        exact (abs_gpProcess_le_gpDom_of_mem hω).trans
          (Finset.single_le_sum (fun s _ ↦ gpDom_nonneg σ l s.1 ω) (Finset.mem_univ t)))
      (fun K ↦ ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
        dsimp only [B]
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun t _ ↦ gpDom_nonneg σ l t.1 ω)]
        intro t; rw [Real.norm_eq_abs]
        exact (abs_gpPartialSum_le_gpDom_of_mem K hω).trans
          (Finset.single_le_sum (fun s _ ↦ gpDom_nonneg σ l s.1 ω) (Finset.mem_univ t)))
      (ae_mem_gpGrowthGoodSet.mono fun ω hω ↦ by
        rw [tendsto_pi_nhds]; intro t
        change Filter.Tendsto (fun K ↦ gpPartialSum σ l K t.1 ω) Filter.atTop
          (nhds (gpProcess σ l t.1 ω))
        rw [gpProcess_of_mem hω]
        exact (summable_gpHermiteCoeff_mul_of_le le_rfl hω).hasSum.tendsto_sum_nat)

/-! ### 5. Simultaneous non-vacuity for `prob_noisyDiagramGcd_eq_nat_of_gaussianCov` -/

/-- Exact computation `circleSublevelDiagram (fun x ↦ cos (2π x)) = single (-1, 1)`. -/
theorem circleSublevelDiagram_cos_two_pi :
    circleSublevelDiagram (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) =
      LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
  let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]; rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hf_cont : Continuous f := by fun_prop
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ f 0 := fun x _ ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont h0]
  let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hz_mono : Monotone z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢; norm_num
  have hf_seg : ∀ j : Fin 2,
      MonotoneOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        AntitoneOn f (Set.Icc (z j.castSucc) (z j.succ)) := fun j ↦ by
    fin_cases j
    · right; intro x hx y hy hxy
      change x ∈ Set.Icc (0 : ℝ) (1 / 2) at hx; change y ∈ Set.Icc (0 : ℝ) (1 / 2) at hy
      change Real.cos (2 * Real.pi * y) ≤ Real.cos (2 * Real.pi * x)
      exact Real.antitoneOn_cos
        ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
        ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
        (mul_le_mul_of_nonneg_left hxy (by positivity))
    · left; intro x hx y hy hxy
      change x ∈ Set.Icc (1 / 2 : ℝ) 1 at hx; change y ∈ Set.Icc (1 / 2 : ℝ) 1 at hy
      change Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * y)
      have hsym : ∀ u : ℝ, Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * (1 - u)) :=
        fun u ↦ by rw [show 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u by ring,
          Real.cos_two_pi_sub]
      rw [hsym x, hsym y]
      exact Real.antitoneOn_cos
        ⟨by nlinarith [hy.2, Real.pi_pos], by nlinarith [hy.1, Real.pi_pos]⟩
        ⟨by nlinarith [hx.2, Real.pi_pos], by nlinarith [hx.1, Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos])
  rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one hf_cont.continuousOn
    (rfl : z 0 = 0) (rfl : z (Fin.last 2) = 1) hz_mono hf_seg]
  let v : Fin 3 → ℝ := fun j ↦ f (z j)
  have hv0 : v 0 = 1 := by change Real.cos (2 * Real.pi * 0) = 1; simp
  have hv1 : v 1 = -1 := by
    change Real.cos (2 * Real.pi * (1 / 2)) = -1
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hv2 : v 2 = 1 := by change Real.cos (2 * Real.pi * 1) = 1; simp
  apply eq_of_rectCount_eq; intro r s hrs
  rw [rectCount_gridDiagram_alternating (K := 0) (pts := fun _ ↦ (-1, 1)) (v := v)
    (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k ↦ by fin_cases k; exact hv0) (fun k ↦ by fin_cases k; exact hv1) hv2 hrs,
    LocallyFiniteDiagram.rectCount_single _ hrs]
  split_ifs with hcond
  · exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ Subtype.ext (Fin.ext (by omega))⟩, ⟨⟨0, hcond⟩⟩⟩
  · have : IsEmpty {k : Fin 1 // (-1 : ℝ) ≤ r ∧ s < 1} := ⟨fun ⟨_, hk⟩ ↦ hcond hk⟩
    exact Nat.card_of_isEmpty

/-- Exact separation constant
`diagramSeparation (circleSublevelDiagram (fun x ↦ cos (2π x))) = 1`. -/
theorem diagramSeparation_circleSublevelDiagram_cos_two_pi :
    diagramSeparation (circleSublevelDiagram (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))) = 1 := by
  rw [circleSublevelDiagram_cos_two_pi]
  let D := LocallyFiniteDiagram.single ((-1 : ℝ), (1 : ℝ)) (by norm_num)
  have hp_supp : ((-1 : ℝ), (1 : ℝ)) ∈ D.supp := by simp [D]
  have hdiag : dist ((-1 : ℝ), (1 : ℝ)) (diagonalProj (-1, 1)) = 1 := by
    rw [dist_diagonalProj]; norm_num
  refine le_antisymm ((le_dist_diagonalProj_of_mem_supp hp_supp).trans_eq hdiag) ?_
  rw [le_diagramSeparation_iff ⟨(-1, 1), hp_supp⟩]
  refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [D, LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hp hq
    subst hp hq; exact absurd rfl hpq
  · simp only [D, LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hp
    subst hp; exact hdiag.ge

/-- **Simultaneous non-vacuity witness for `prob_noisyDiagramGcd_eq_nat_of_gaussianCov`**: for
`f x = cos (2π x)`, `γ t = 2 t`, `N = 2`, `δ = 1`, `σ = 1 / 10`, `l = 1`, `τ = 1 / 3`, and
`(gpProcess (1 / 10) 1, gpMeasure)`, every hypothesis of
`prob_noisyDiagramGcd_eq_nat_of_gaussianCov` holds, the Rice probability lower bound is strictly
positive, and the recovery probability lies in `(0, 1]`. -/
theorem prop_gaussian_correctness_nonvacuity :
    let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let δ : ℝ := 1
    let σ : ℝ := 1 / 10
    let l : ℝ := 1
    let τ : ℝ := 1 / 3
    let lhs : ℝ :=
      1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ))))
    let rhs : ℝ :=
      gpMeasure.real {ω | noisyDiagramGcd
        (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ gpProcess σ l t ω))) τ = 2}
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      diagramGcd (circleSublevelDiagram f) = 1 ∧ IsReparametrization γ 2 ∧
      δ ≤ diagramSeparation (circleSublevelDiagram f) ∧ 0 < σ ∧ 0 < l ∧ 0 < τ ∧
      τ ≤ δ / 3 ∧ IsGaussianProcess (gpProcess σ l) gpMeasure ∧
      (∀ t, ∫ ω, gpProcess σ l t ω ∂gpMeasure = 0) ∧
      (∀ s t, ∫ ω, gpProcess σ l s ω * gpProcess σ l t ω ∂gpMeasure =
        σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2))) ∧
      (∀ ω, ContinuousOn (gpProcess σ l · ω) (Set.Icc 0 1)) ∧
      0 < lhs ∧ lhs ≤ rhs ∧ rhs ≤ 1 ∧ 0 < rhs := by
  intro f γ δ σ l τ lhs rhs
  have hf_per : Function.Periodic f 1 := fun x ↦ by simp [f, mul_add, Real.cos_add_two_pi]
  have hf_cont : Continuous f := by fun_prop
  have h0 : ∀ x, f x ≤ f 0 := fun x ↦ by simp [f, Real.cos_le_one]
  have hnondeg : diagramGcd (circleSublevelDiagram f) = 1 := by
    rw [show circleSublevelDiagram f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) from
      circleSublevelDiagram_cos_two_pi, diagramGcd_def,
      show (LocallyFiniteDiagram.single ((-1 : ℝ), (1 : ℝ)) (by norm_num)).mult ''
          (LocallyFiniteDiagram.single ((-1 : ℝ), (1 : ℝ)) (by norm_num)).supp = {1} by
        ext m; simp [LocallyFiniteDiagram.supp_single, LocallyFiniteDiagram.single_mult],
      natSetGcd_singleton]
  have hγ : IsReparametrization γ 2 := by
    rw [isReparametrization_iff]
    refine ⟨by norm_num, fun x _ y _ hxy ↦ by dsimp [γ]; linarith,
      by fun_prop, by norm_num [γ], by norm_num [γ]⟩
  have hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f) :=
    diagramSeparation_circleSublevelDiagram_cos_two_pi.symm.le
  have hσ : 0 < σ := by norm_num [σ]
  have hl : 0 < l := by norm_num [l]
  have hτ_pos : 0 < τ := by norm_num [τ]
  have hτδ : τ ≤ δ / 3 := by norm_num [τ, δ]
  have hle := prob_noisyDiagramGcd_eq_nat_of_gaussianCov hf_per hf_cont h0 hnondeg hγ hδ_le
    hσ hl hτ_pos hτδ (isGaussianProcess_gpProcess hl) (integral_gpProcess σ l hl)
    (integral_mul_gpProcess σ l hl) (continuousOn_gpProcess hl)
  have hlhs_pos : 0 < lhs := by
    have hκ : τ / (2 * σ) = 5 / 3 := by norm_num [τ, σ]
    have hexp_le : Real.exp (-(25 / 18 : ℝ)) ≤ 18 / 43 := by
      have := Real.add_one_le_exp (25 / 18 : ℝ); rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hpi_gt : 3 < l * Real.pi := by simpa [l] using Real.pi_gt_three
    have hterm1 : Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) ≤ 6 / 43 := by
      rw [hκ, show -((5 / 3 : ℝ) ^ 2) / 2 = -(25 / 18 : ℝ) by norm_num]
      exact (div_le_div₀ (by norm_num) hexp_le (by norm_num) hpi_gt.le).trans_eq (by norm_num)
    have hcdf_le : cdf (gaussianReal 0 1) (-(τ / (2 * σ))) ≤ 9 / 25 := by
      rw [hκ, cdf_eq_real]
      have hsub : Set.Iic (-(5 / 3 : ℝ)) ⊆
          {x : ℝ | 5 / 3 ≤ |id x - (gaussianReal 0 1)[id]|} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, id_eq, integral_id_gaussianReal, sub_zero]
        exact (by linarith [Set.mem_Iic.mp hx] : (5 / 3 : ℝ) ≤ -x).trans (neg_le_abs x)
      have hcheb := (measure_mono hsub).trans
        (meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2) (by norm_num))
      rw [variance_id_gaussianReal, NNReal.coe_one,
        show (1 : ℝ) / (5 / 3 : ℝ) ^ 2 = 9 / 25 by norm_num] at hcheb
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    dsimp [lhs]; linarith
  exact ⟨hf_per, hf_cont, h0, hnondeg, hγ, hδ_le, hσ, hl, hτ_pos, hτδ,
    isGaussianProcess_gpProcess hl, integral_gpProcess σ l hl, integral_mul_gpProcess σ l hl,
    continuousOn_gpProcess hl, hlhs_pos, hle, measureReal_le_one, hlhs_pos.trans_le hle⟩

end Papers.arxiv_2205_14390
