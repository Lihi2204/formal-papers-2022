module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Azoulay, Nico Carballal, "Lithium-Ion
   Battery Charging Schedule Optimization to Balance Battery Usage and Degradation",
   arXiv:2205.15440 (v1), https://arxiv.org/abs/2205.15440. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Gaussian Process Price Forecasting and Consumer Models
This module formalizes the Gaussian process (GP) energy-usage forecasting model, locally periodic
covariance kernel, supply-and-demand price scaling, polynomial curve fitting, and average versus
risk-averse consumer models from Jacob Azoulay and Nico Carballal, *Lithium-Ion Battery Charging
Schedule Optimization to Balance Battery Usage and Degradation* (`arXiv:2205.15440v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Historical prior mean**: `sameHourOfDay`, `hourlyPriorMean`, `periodicHourlyPriorMean`, and
   `periodicRealPriorMean` (zero-count guard, `[min, max]` bounds, constancy, `24`-hour period).
2. **Locally periodic kernel**: `LocallyPeriodicParams`, `IsPhysicalKernelParams`,
   `paperKernelParams`, `sqExpKernel`, `periodicKernelFactor`, `locallyPeriodicKernel`, and
   `kernelGramMatrix` (symmetry, stationarity, `C^∞` smoothness, period-shift envelope decay, and
   unconditional `Matrix.PosSemidef` via `Matrix.PosSemidef.hadamard`, trigonometric rank-two
   expansion, and `TauCeti.posSemidef_cexp_neg_mul_sq_norm`).
3. **GP posterior and uncertainty**: `covMat`, `gpPosteriorMean`, `gpPosteriorCov`, and
   `gpPosteriorLaw` (Schur-complement PSD via `Matrix.PosDef.fromBlocks₁₁`, `IsGaussian` law,
   exact interpolation, monotonicity on `[0, ρ/2]` and across daily cycles, far-field limit
   `σ^2`, and `24`-hour shift invariance).
4. **Price scaling, curve fitting, and consumer models**: `energyToPrice`, `gpPricePosteriorLaw`,
   `polyVandermonde`, `evalPolyCoeffs`, `polyLeastSquaresResidual`, `avgConsumerObjective`,
   `riskAverseObjective`, `worstCaseSampleIdx`, and `exists_nontrivial_gpForecast_witness`.
## Main declarations
* `Papers.arxiv_2205_15440.sameHourOfDay`, `Papers.arxiv_2205_15440.hourlyPriorMean`,
  `Papers.arxiv_2205_15440.periodicHourlyPriorMean`,
  `Papers.arxiv_2205_15440.periodicRealPriorMean`,
  `Papers.arxiv_2205_15440.LocallyPeriodicParams`,
  `Papers.arxiv_2205_15440.IsPhysicalKernelParams`, `Papers.arxiv_2205_15440.paperKernelParams`,
  `Papers.arxiv_2205_15440.sqExpKernel`, `Papers.arxiv_2205_15440.periodicKernelFactor`,
  `Papers.arxiv_2205_15440.locallyPeriodicKernel`,
  `Papers.arxiv_2205_15440.kernelGramMatrix`.
* `Papers.arxiv_2205_15440.covMat`, `Papers.arxiv_2205_15440.gpPosteriorMean`,
  `Papers.arxiv_2205_15440.gpPosteriorCov`, `Papers.arxiv_2205_15440.gpPosteriorLaw`,
  `Papers.arxiv_2205_15440.energyToPrice`, `Papers.arxiv_2205_15440.gpPricePosteriorMean`,
  `Papers.arxiv_2205_15440.gpPricePosteriorCov`, `Papers.arxiv_2205_15440.gpPricePosteriorLaw`.
* `Papers.arxiv_2205_15440.polyVandermonde`, `Papers.arxiv_2205_15440.evalPolyCoeffs`,
  `Papers.arxiv_2205_15440.coeffsToPolynomial`,
  `Papers.arxiv_2205_15440.polyLeastSquaresResidual`,
  `Papers.arxiv_2205_15440.avgConsumerObjective`, `Papers.arxiv_2205_15440.selectedSampleObjective`,
  `Papers.arxiv_2205_15440.riskAverseObjective`, `Papers.arxiv_2205_15440.worstCaseSampleIdx`,
  `Papers.arxiv_2205_15440.exists_nontrivial_gpForecast_witness`.
## Source correspondence
* `Write_Up.tex`, Subsections "Cost Model Prediction", "Curve
  Sampling", and "Consumer Modelling".
## Formalization Notes
* `Write_Up.tex` (line 255) states that the risk-averse consumer takes `n_s` samples and
  optimizes over the worst case; lines 259, 344, 349, and 400 clarify that the experiments
  pre-select one worst-case sample trajectory (`selectedSampleObjective`), whereas
  `riskAverseObjective` formalizes the joint minimax objective over all `n_s` samples.
-/

public section

namespace Papers.arxiv_2205_15440

open scoped ComplexOrder Matrix RealInnerProductSpace Topology

/-! ### 1. Historical Prior Mean Function -/

section PriorMean

/-- Two integer hour timestamps fall in the same hour of a 24-hour day. -/
def sameHourOfDay (t₁ t₂ : ℤ) : Prop := t₁ % 24 = t₂ % 24
lemma sameHourOfDay_def (t₁ t₂ : ℤ) : sameHourOfDay t₁ t₂ ↔ t₁ % 24 = t₂ % 24 := Iff.rfl
lemma sameHourOfDay_refl (t : ℤ) : sameHourOfDay t t := by rw [sameHourOfDay_def]
lemma sameHourOfDay_symm {t₁ t₂ : ℤ} (h : sameHourOfDay t₁ t₂) : sameHourOfDay t₂ t₁ := h.symm
lemma sameHourOfDay_trans {t₁ t₂ t₃ : ℤ} (h₁ : sameHourOfDay t₁ t₂) (h₂ : sameHourOfDay t₂ t₃) :
    sameHourOfDay t₁ t₃ := h₁.trans h₂
/-- Adding `24` hours on the left preserves `sameHourOfDay`. -/
@[simp, grind =] theorem sameHourOfDay_add_left_twentyFour (t₁ t₂ : ℤ) :
    sameHourOfDay (t₁ + 24) t₂ ↔ sameHourOfDay t₁ t₂ := by simp [sameHourOfDay_def]
/-- Adding `24` hours on the right preserves `sameHourOfDay`. -/
@[simp, grind =] theorem sameHourOfDay_add_right_twentyFour (t₁ t₂ : ℤ) :
    sameHourOfDay t₁ (t₂ + 24) ↔ sameHourOfDay t₁ t₂ := by simp [sameHourOfDay_def]
/-- Adding an integer multiple of `24` hours on the left preserves `sameHourOfDay`. -/
@[simp, grind =] theorem sameHourOfDay_add_int_mul_twentyFour (k t₁ t₂ : ℤ) :
    sameHourOfDay (t₁ + 24 * k) t₂ ↔ sameHourOfDay t₁ t₂ := by simp [sameHourOfDay_def]
/-- Finset of historical observation indices whose hour label matches `h`. -/
def matchingHourIndices {m : ℕ} (histHours : Fin m → ℕ) (h : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ histHours j = h)
lemma matchingHourIndices_def {m : ℕ} (histHours : Fin m → ℕ) (h : ℕ) :
    matchingHourIndices histHours h = Finset.univ.filter (fun j ↦ histHours j = h) := by rfl
@[simp, grind =] lemma mem_matchingHourIndices {m : ℕ} (histHours : Fin m → ℕ) (h : ℕ)
    (j : Fin m) : j ∈ matchingHourIndices histHours h ↔ histHours j = h := by
  simp [matchingHourIndices_def]
/-- Empirical conditional hour-matched prior mean, returning `0` when no match exists. -/
noncomputable def hourlyPriorMean {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ)
    (h : ℕ) : ℝ :=
  ((Finset.univ.filter (fun j ↦ histHours j = h)).sum histEnergy) /
    ((Finset.univ.filter (fun j ↦ histHours j = h)).card : ℝ)
lemma hourlyPriorMean_def {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ) (h : ℕ) :
    hourlyPriorMean histHours histEnergy h =
      ((Finset.univ.filter (fun j ↦ histHours j = h)).sum histEnergy) /
        ((Finset.univ.filter (fun j ↦ histHours j = h)).card : ℝ) := by rfl
/-- When at least one observation matches `h`, the matching-index count is positive. -/
theorem hourlyPriorMean_nonempty_card_pos {m : ℕ} {histHours : Fin m → ℕ} {h : ℕ}
    (hex : ∃ j : Fin m, histHours j = h) : 0 < (matchingHourIndices histHours h).card := by
  obtain ⟨j, hj⟩ := hex
  exact Finset.card_pos.mpr ⟨j, (mem_matchingHourIndices histHours h j).mpr hj⟩
/-- When no historical observation matches `h`, `hourlyPriorMean` evaluates to `0`. -/
theorem hourlyPriorMean_eq_zero_of_not_exists {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) {h : ℕ} (hno : ¬ ∃ j : Fin m, histHours j = h) :
    hourlyPriorMean histHours histEnergy h = 0 := by
  have hempty : Finset.univ.filter (fun j : Fin m ↦ histHours j = h) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact fun j _ hj ↦ hno ⟨j, hj⟩
  simp [hourlyPriorMean_def, hempty]
/-- Lower bound on `hourlyPriorMean` when matching observations are bounded below by `c`. -/
theorem le_hourlyPriorMean_of_forall_le {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ)
    {h : ℕ} {c : ℝ} (hex : ∃ j : Fin m, histHours j = h)
    (hlo : ∀ j : Fin m, histHours j = h → c ≤ histEnergy j) :
    c ≤ hourlyPriorMean histHours histEnergy h := by
  change c ≤ (matchingHourIndices histHours h).sum histEnergy /
    ((matchingHourIndices histHours h).card : ℝ)
  have hcard : (0 : ℝ) < (matchingHourIndices histHours h).card :=
    Nat.cast_pos.mpr (hourlyPriorMean_nonempty_card_pos hex)
  rw [le_div_iff₀ hcard]
  calc c * ((matchingHourIndices histHours h).card : ℝ)
      = (matchingHourIndices histHours h).sum (fun _ ↦ c) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (matchingHourIndices histHours h).sum histEnergy :=
        Finset.sum_le_sum fun j hj ↦ hlo j ((mem_matchingHourIndices histHours h j).mp hj)
/-- Upper bound on `hourlyPriorMean` when matching observations are bounded above by `C`. -/
theorem hourlyPriorMean_le_of_forall_le {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ)
    {h : ℕ} {C : ℝ} (hex : ∃ j : Fin m, histHours j = h)
    (hhi : ∀ j : Fin m, histHours j = h → histEnergy j ≤ C) :
    hourlyPriorMean histHours histEnergy h ≤ C := by
  change (matchingHourIndices histHours h).sum histEnergy /
    ((matchingHourIndices histHours h).card : ℝ) ≤ C
  have hcard : (0 : ℝ) < (matchingHourIndices histHours h).card :=
    Nat.cast_pos.mpr (hourlyPriorMean_nonempty_card_pos hex)
  rw [div_le_iff₀ hcard]
  calc (matchingHourIndices histHours h).sum histEnergy
      ≤ (matchingHourIndices histHours h).sum (fun _ ↦ C) :=
        Finset.sum_le_sum fun j hj ↦ hhi j ((mem_matchingHourIndices histHours h j).mp hj)
    _ = C * ((matchingHourIndices histHours h).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- When a match exists, `hourlyPriorMean` lies in `[min, max]` of the matching energies. -/
theorem hourlyPriorMean_mem_Icc {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ)
    {h : ℕ} (hex : ∃ j : Fin m, histHours j = h) :
    let S := matchingHourIndices histHours h
    have hS : S.Nonempty :=
      ⟨hex.choose, (mem_matchingHourIndices histHours h _).mpr hex.choose_spec⟩
    hourlyPriorMean histHours histEnergy h ∈
      Set.Icc (S.inf' hS histEnergy) (S.sup' hS histEnergy) :=
  ⟨le_hourlyPriorMean_of_forall_le histHours histEnergy hex fun j hj ↦
      Finset.inf'_le histEnergy ((mem_matchingHourIndices histHours h j).mpr hj),
   hourlyPriorMean_le_of_forall_le histHours histEnergy hex fun j hj ↦
      Finset.le_sup' histEnergy ((mem_matchingHourIndices histHours h j).mpr hj)⟩
/-- If all matching observations equal `c` (with at least one match), `hourlyPriorMean` is `c`. -/
theorem hourlyPriorMean_eq_const {m : ℕ} (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ)
    {h : ℕ} {c : ℝ} (hex : ∃ j : Fin m, histHours j = h)
    (hconst : ∀ j : Fin m, histHours j = h → histEnergy j = c) :
    hourlyPriorMean histHours histEnergy h = c :=
  le_antisymm
    (hourlyPriorMean_le_of_forall_le histHours histEnergy hex fun j hj ↦ (hconst j hj).le)
    (le_hourlyPriorMean_of_forall_le histHours histEnergy hex fun j hj ↦ (hconst j hj).ge)
/-- `24`-hour periodic extension of `hourlyPriorMean` for natural-number hours `t : ℕ`. -/
noncomputable def periodicHourlyPriorMean {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (t : ℕ) : ℝ :=
  hourlyPriorMean (fun j ↦ histHours j % 24) histEnergy (t % 24)
lemma periodicHourlyPriorMean_def {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (t : ℕ) :
    periodicHourlyPriorMean histHours histEnergy t =
      hourlyPriorMean (fun j ↦ histHours j % 24) histEnergy (t % 24) := by rfl
/-- When `histHours` stores classes `< 24`, `periodicHourlyPriorMean` agrees with
`hourlyPriorMean` at `t % 24`. -/
theorem periodicHourlyPriorMean_eq_of_lt {m : ℕ} {histHours : Fin m → ℕ}
    (hlt : ∀ j : Fin m, histHours j < 24) (histEnergy : Fin m → ℝ) (t : ℕ) :
    periodicHourlyPriorMean histHours histEnergy t =
      hourlyPriorMean histHours histEnergy (t % 24) := by
  have hfn : (fun j ↦ histHours j % 24) = histHours := funext fun j ↦ Nat.mod_eq_of_lt (hlt j)
  rw [periodicHourlyPriorMean_def, hfn]
/-- Exact `24`-hour periodicity of `periodicHourlyPriorMean`. -/
@[simp, grind =] theorem periodicHourlyPriorMean_add_twentyFour {m : ℕ}
    (histHours : Fin m → ℕ) (histEnergy : Fin m → ℝ) (t : ℕ) :
    periodicHourlyPriorMean histHours histEnergy (t + 24) =
      periodicHourlyPriorMean histHours histEnergy t := by
  simp [periodicHourlyPriorMean_def, Nat.add_mod_right]
/-- Exact invariance of `periodicHourlyPriorMean` under adding `24 * k` hours. -/
theorem periodicHourlyPriorMean_add_mul_twentyFour {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (t k : ℕ) :
    periodicHourlyPriorMean histHours histEnergy (t + 24 * k) =
      periodicHourlyPriorMean histHours histEnergy t := by
  simp [periodicHourlyPriorMean_def, Nat.add_mul_mod_self_left]
/-- Real-time `24`-hour periodic extension of the historical prior mean via `⌊x⌋ mod 24`. -/
noncomputable def periodicRealPriorMean {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (x : ℝ) : ℝ :=
  periodicHourlyPriorMean histHours histEnergy (Int.floor x % 24).toNat
lemma periodicRealPriorMean_def {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (x : ℝ) :
    periodicRealPriorMean histHours histEnergy x =
      periodicHourlyPriorMean histHours histEnergy (Int.floor x % 24).toNat := by rfl
/-- At natural-number timestamps `(t : ℝ)`, `periodicRealPriorMean` equals
`periodicHourlyPriorMean`. -/
@[simp, grind =] theorem periodicRealPriorMean_natCast {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (t : ℕ) :
    periodicRealPriorMean histHours histEnergy (t : ℝ) =
      periodicHourlyPriorMean histHours histEnergy t := by
  rw [periodicRealPriorMean_def, Int.floor_natCast, periodicHourlyPriorMean_def,
    periodicHourlyPriorMean_def]
  have hmod : ((t : ℤ) % 24).toNat % 24 = t % 24 := by omega
  rw [hmod]
/-- Exact `24`-hour periodicity of `periodicRealPriorMean` on all real timestamps. -/
@[simp, grind =] theorem periodicRealPriorMean_add_twentyFour {m : ℕ} (histHours : Fin m → ℕ)
    (histEnergy : Fin m → ℝ) (x : ℝ) :
    periodicRealPriorMean histHours histEnergy (x + 24) =
      periodicRealPriorMean histHours histEnergy x := by
  rw [periodicRealPriorMean_def, periodicRealPriorMean_def]
  have hfl : Int.floor (x + (24 : ℝ)) = Int.floor x + 24 := by simp
  rw [hfl, Int.add_emod_right]

end PriorMean

/-! ### 2. Locally Periodic Covariance Kernel and Positive Semidefiniteness -/

section LocallyPeriodicKernel

/-- Hyperparameter bundle for the locally periodic Gaussian process kernel. -/
@[ext] structure LocallyPeriodicParams where
  /-- Squared-exponential envelope length scale `l_exp`. -/
  lExp : ℝ
  /-- Periodic factor length scale `l_per`. -/
  lPer : ℝ
  /-- Fundamental cycle period `ρ` (in hours). -/
  period : ℝ
  /-- Prior standard deviation amplitude `σ`. -/
  sigma : ℝ
/-- Physical positivity predicate requiring strictly positive length scales, period, and `σ`. -/
def IsPhysicalKernelParams (kp : LocallyPeriodicParams) : Prop :=
  0 < kp.lExp ∧ 0 < kp.lPer ∧ 0 < kp.period ∧ 0 < kp.sigma
lemma isPhysicalKernelParams_def (kp : LocallyPeriodicParams) :
    IsPhysicalKernelParams kp ↔ 0 < kp.lExp ∧ 0 < kp.lPer ∧ 0 < kp.period ∧ 0 < kp.sigma := by rfl
@[grind =] lemma isPhysicalKernelParams_iff (kp : LocallyPeriodicParams) :
    IsPhysicalKernelParams kp ↔ 0 < kp.lExp ∧ 0 < kp.lPer ∧ 0 < kp.period ∧ 0 < kp.sigma := by rfl
/-- Paper hyperparameters: `l_exp = 24`, `l_per = 3/7`, `ρ = 24`, `σ = 1000`. -/
noncomputable def paperKernelParams : LocallyPeriodicParams := ⟨24, 3 / 7, 24, 1000⟩
@[simp, grind =] lemma paperKernelParams_lExp : paperKernelParams.lExp = 24 := by rfl
@[simp, grind =] lemma paperKernelParams_lPer : paperKernelParams.lPer = 3 / 7 := by rfl
@[simp, grind =] lemma paperKernelParams_period : paperKernelParams.period = 24 := by rfl
@[simp, grind =] lemma paperKernelParams_sigma : paperKernelParams.sigma = 1000 := by rfl
/-- The paper's concrete hyperparameters satisfy `IsPhysicalKernelParams`. -/
theorem isPhysicalKernelParams_paperKernelParams : IsPhysicalKernelParams paperKernelParams := by
  simp only [isPhysicalKernelParams_def, paperKernelParams_lExp, paperKernelParams_lPer,
    paperKernelParams_period, paperKernelParams_sigma]; norm_num
/-- Squared-exponential kernel factor $\exp(-(x - x')^2 / (2 l_{\mathrm{exp}}^2))$. -/
noncomputable def sqExpKernel (lExp x x' : ℝ) : ℝ := Real.exp (-((x - x') ^ 2 / (2 * lExp ^ 2)))
lemma sqExpKernel_def (lExp x x' : ℝ) :
    sqExpKernel lExp x x' = Real.exp (-((x - x') ^ 2 / (2 * lExp ^ 2))) := by rfl
/-- Symmetry of `sqExpKernel`. -/
theorem sqExpKernel_symm (lExp x x' : ℝ) : sqExpKernel lExp x x' = sqExpKernel lExp x' x := by
  simp [sqExpKernel_def, sub_sq_comm]
/-- Diagonal normalization `sqExpKernel lExp x x = 1`. -/
@[simp, grind =] theorem sqExpKernel_self (lExp x : ℝ) : sqExpKernel lExp x x = 1 := by
  simp [sqExpKernel_def]
/-- Strict positivity of `sqExpKernel`. -/
theorem sqExpKernel_pos (lExp x x' : ℝ) : 0 < sqExpKernel lExp x x' := Real.exp_pos _
/-- Upper bound `sqExpKernel lExp x x' ≤ 1`. -/
theorem sqExpKernel_le_one (lExp x x' : ℝ) : sqExpKernel lExp x x' ≤ 1 := by
  rw [sqExpKernel_def, Real.exp_le_one_iff, neg_nonpos]; positivity
/-- Strict upper bound `sqExpKernel lExp x x' < 1` at distinct inputs when `lExp ≠ 0`. -/
theorem sqExpKernel_lt_one_of_ne {lExp x x' : ℝ} (hl : lExp ≠ 0) (hne : x ≠ x') :
    sqExpKernel lExp x x' < 1 := by
  rw [sqExpKernel_def, Real.exp_lt_one_iff, neg_lt_zero]
  have hsub : x - x' ≠ 0 := sub_ne_zero.mpr hne; positivity
/-- Translation invariance (stationarity) of `sqExpKernel`. -/
@[simp, grind =] theorem sqExpKernel_stationary (lExp x x' c : ℝ) :
    sqExpKernel lExp (x + c) (x' + c) = sqExpKernel lExp x x' := by simp [sqExpKernel_def]
/-- `sqExpKernel` is infinitely differentiable on `ℝ × ℝ`. -/
theorem sqExpKernel_contDiff (lExp : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ sqExpKernel lExp p.1 p.2) := by
  simp only [sqExpKernel_def]; fun_prop
/-- Periodic MacKay kernel factor $\exp(-2 \sin^2(\pi |x - x'| / \rho) / l_{\mathrm{per}}^2)$. -/
noncomputable def periodicKernelFactor (lPer period x x' : ℝ) : ℝ :=
  Real.exp (-2 * Real.sin (Real.pi * |x - x'| / period) ^ 2 / lPer ^ 2)
lemma periodicKernelFactor_def (lPer period x x' : ℝ) :
    periodicKernelFactor lPer period x x' =
      Real.exp (-2 * Real.sin (Real.pi * |x - x'| / period) ^ 2 / lPer ^ 2) := by rfl
/-- Smooth expression for `periodicKernelFactor` without `|x - x'|`. -/
theorem periodicKernelFactor_eq_noAbs (lPer period x x' : ℝ) :
    periodicKernelFactor lPer period x x' =
      Real.exp (-2 * Real.sin (Real.pi * (x - x') / period) ^ 2 / lPer ^ 2) := by
  rw [periodicKernelFactor_def]
  rcases le_total 0 (x - x') with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg, neg_sq]
/-- Symmetry of `periodicKernelFactor`. -/
theorem periodicKernelFactor_symm (lPer period x x' : ℝ) :
    periodicKernelFactor lPer period x x' = periodicKernelFactor lPer period x' x := by
  simp [periodicKernelFactor_def, abs_sub_comm]
/-- Diagonal normalization `periodicKernelFactor lPer period x x = 1`. -/
@[simp, grind =] theorem periodicKernelFactor_self (lPer period x : ℝ) :
    periodicKernelFactor lPer period x x = 1 := by simp [periodicKernelFactor_def]
/-- Strict positivity of `periodicKernelFactor`. -/
theorem periodicKernelFactor_pos (lPer period x x' : ℝ) :
    0 < periodicKernelFactor lPer period x x' := Real.exp_pos _
/-- Upper bound `periodicKernelFactor lPer period x x' ≤ 1`. -/
theorem periodicKernelFactor_le_one (lPer period x x' : ℝ) :
    periodicKernelFactor lPer period x x' ≤ 1 := by
  rw [periodicKernelFactor_def, Real.exp_le_one_iff]
  have hnum : 0 ≤ 2 * Real.sin (Real.pi * |x - x'| / period) ^ 2 / lPer ^ 2 := by positivity
  linarith [show -2 * Real.sin (Real.pi * |x - x'| / period) ^ 2 / lPer ^ 2 =
    -(2 * Real.sin (Real.pi * |x - x'| / period) ^ 2 / lPer ^ 2) by ring]
/-- Translation invariance (stationarity) of `periodicKernelFactor`. -/
@[simp, grind =] theorem periodicKernelFactor_stationary (lPer period x x' c : ℝ) :
    periodicKernelFactor lPer period (x + c) (x' + c) =
      periodicKernelFactor lPer period x x' := by simp [periodicKernelFactor_def]
/-- Exact periodicity of `periodicKernelFactor` under shifts by `period`. -/
theorem periodicKernelFactor_periodic_left (lPer : ℝ) {period : ℝ} (hp : period ≠ 0)
    (x x' : ℝ) :
    periodicKernelFactor lPer period (x + period) x' = periodicKernelFactor lPer period x x' := by
  rw [periodicKernelFactor_eq_noAbs, periodicKernelFactor_eq_noAbs]
  have harg : Real.pi * (x + period - x') / period = Real.pi * (x - x') / period + Real.pi := by
    field_simp; ring
  rw [harg, Real.sin_add_pi, neg_sq]
/-- Exact periodicity of `periodicKernelFactor` under integer-multiple period shifts. -/
theorem periodicKernelFactor_periodic_int_mul_left (lPer : ℝ) {period : ℝ} (hp : period ≠ 0)
    (k : ℤ) (x x' : ℝ) :
    periodicKernelFactor lPer period (x + k * period) x' =
      periodicKernelFactor lPer period x x' := by
  rw [periodicKernelFactor_eq_noAbs, periodicKernelFactor_eq_noAbs]
  have harg : Real.pi * (x + k * period - x') / period =
      Real.pi * (x - x') / period + k * Real.pi := by field_simp; ring
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [harg, Real.sin_add_int_mul_pi, mul_pow, hsq, one_mul]
/-- `periodicKernelFactor` is infinitely differentiable on `ℝ × ℝ`. -/
theorem periodicKernelFactor_contDiff (lPer period : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ periodicKernelFactor lPer period p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ periodicKernelFactor lPer period p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.exp (-2 * Real.sin (Real.pi * (p.1 - p.2) / period) ^ 2 / lPer ^ 2) :=
    funext fun p ↦ periodicKernelFactor_eq_noAbs lPer period p.1 p.2
  rw [heq]; fun_prop
/-- Locally periodic covariance kernel $K(x, x') = \sigma^2 \, \mathrm{per}(x, x') \,
\mathrm{SQ}_{\mathrm{exp}}(x, x')$. -/
noncomputable def locallyPeriodicKernel (kp : LocallyPeriodicParams) (x x' : ℝ) : ℝ :=
  kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' * sqExpKernel kp.lExp x x'
lemma locallyPeriodicKernel_def (kp : LocallyPeriodicParams) (x x' : ℝ) :
    locallyPeriodicKernel kp x x' =
      kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' *
        sqExpKernel kp.lExp x x' := by rfl
/-- Symmetry of `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_symm (kp : LocallyPeriodicParams) (x x' : ℝ) :
    locallyPeriodicKernel kp x x' = locallyPeriodicKernel kp x' x := by
  rw [locallyPeriodicKernel_def, periodicKernelFactor_symm, sqExpKernel_symm,
    locallyPeriodicKernel_def]
/-- Diagonal value `locallyPeriodicKernel kp x x = kp.sigma ^ 2`. -/
@[simp, grind =] theorem locallyPeriodicKernel_self (kp : LocallyPeriodicParams) (x : ℝ) :
    locallyPeriodicKernel kp x x = kp.sigma ^ 2 := by simp [locallyPeriodicKernel_def]
/-- Nonnegativity of `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_nonneg (kp : LocallyPeriodicParams) (x x' : ℝ) :
    0 ≤ locallyPeriodicKernel kp x x' := by
  rw [locallyPeriodicKernel_def]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (periodicKernelFactor_pos _ _ _ _).le)
    (sqExpKernel_pos _ _ _).le
/-- Strict positivity of `locallyPeriodicKernel` when `kp.sigma ≠ 0`. -/
theorem locallyPeriodicKernel_pos {kp : LocallyPeriodicParams} (hσ : kp.sigma ≠ 0) (x x' : ℝ) :
    0 < locallyPeriodicKernel kp x x' := by
  rw [locallyPeriodicKernel_def]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hσ) (periodicKernelFactor_pos _ _ _ _))
    (sqExpKernel_pos _ _ _)
/-- Uniform upper bound `locallyPeriodicKernel kp x x' ≤ kp.sigma ^ 2`. -/
theorem locallyPeriodicKernel_le_sigma_sq (kp : LocallyPeriodicParams) (x x' : ℝ) :
    locallyPeriodicKernel kp x x' ≤ kp.sigma ^ 2 := by
  rw [locallyPeriodicKernel_def]
  calc kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' * sqExpKernel kp.lExp x x'
      ≤ (kp.sigma ^ 2 * 1) * sqExpKernel kp.lExp x x' :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (periodicKernelFactor_le_one _ _ _ _) (sq_nonneg _))
          (sqExpKernel_pos _ _ _).le
    _ ≤ kp.sigma ^ 2 * 1 := by
        rw [mul_one]; exact mul_le_of_le_one_right (sq_nonneg _) (sqExpKernel_le_one _ _ _)
    _ = kp.sigma ^ 2 := mul_one _
/-- Strict upper bound `locallyPeriodicKernel kp x x' < kp.sigma ^ 2` at distinct points. -/
theorem locallyPeriodicKernel_lt_sigma_sq_of_ne {kp : LocallyPeriodicParams}
    (hσ : kp.sigma ≠ 0) (hl : kp.lExp ≠ 0) {x x' : ℝ} (hne : x ≠ x') :
    locallyPeriodicKernel kp x x' < kp.sigma ^ 2 := by
  rw [locallyPeriodicKernel_def]
  have hσ2 : 0 < kp.sigma ^ 2 := sq_pos_of_ne_zero hσ
  have hmul1 : kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' ≤ kp.sigma ^ 2 :=
    mul_le_of_le_one_right hσ2.le (periodicKernelFactor_le_one _ _ _ _)
  have hmul2 : kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' *
      sqExpKernel kp.lExp x x' <
      kp.sigma ^ 2 * periodicKernelFactor kp.lPer kp.period x x' * 1 :=
    mul_lt_mul_of_pos_left (sqExpKernel_lt_one_of_ne hl hne)
      (mul_pos hσ2 (periodicKernelFactor_pos _ _ _ _))
  linarith
/-- Translation invariance (stationarity) of `locallyPeriodicKernel`. -/
@[simp, grind =] theorem locallyPeriodicKernel_stationary (kp : LocallyPeriodicParams)
    (x x' c : ℝ) :
    locallyPeriodicKernel kp (x + c) (x' + c) = locallyPeriodicKernel kp x x' := by
  simp [locallyPeriodicKernel_def]
/-- `locallyPeriodicKernel` is infinitely differentiable on `ℝ × ℝ`. -/
theorem locallyPeriodicKernel_contDiff (kp : LocallyPeriodicParams) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ locallyPeriodicKernel kp p.1 p.2) :=
  ((contDiff_const.mul (periodicKernelFactor_contDiff kp.lPer kp.period)).mul
    (sqExpKernel_contDiff kp.lExp))
/-- At integer multiples of `kp.period` from `x'`, the kernel equals the squared-exponential
envelope `kp.sigma ^ 2 * sqExpKernel`. -/
theorem locallyPeriodicKernel_periodic_int_mul_envelope {kp : LocallyPeriodicParams}
    (hp : kp.period ≠ 0) (k : ℤ) (x' : ℝ) :
    locallyPeriodicKernel kp (x' + k * kp.period) x' =
      kp.sigma ^ 2 * sqExpKernel kp.lExp (x' + k * kp.period) x' := by
  rw [locallyPeriodicKernel_def, periodicKernelFactor_periodic_int_mul_left kp.lPer hp k x' x',
    periodicKernelFactor_self, mul_one]
/-- Exact envelope-modulated period-shift law for `locallyPeriodicKernel`. -/
theorem locallyPeriodicKernel_shift_period_left {kp : LocallyPeriodicParams} (hp : kp.period ≠ 0)
    (x x' : ℝ) :
    locallyPeriodicKernel kp (x + kp.period) x' =
      Real.exp (-(kp.period * (2 * (x - x') + kp.period) / (2 * kp.lExp ^ 2))) *
        locallyPeriodicKernel kp x x' := by
  rw [locallyPeriodicKernel_def, locallyPeriodicKernel_def,
    periodicKernelFactor_periodic_left kp.lPer hp x x', sqExpKernel_def, sqExpKernel_def]
  have hexp : -((x + kp.period - x') ^ 2 / (2 * kp.lExp ^ 2)) =
      -(kp.period * (2 * (x - x') + kp.period) / (2 * kp.lExp ^ 2)) +
        -((x - x') ^ 2 / (2 * kp.lExp ^ 2)) := by ring
  rw [hexp, Real.exp_add]; ring
/-- Gram matrix of `locallyPeriodicKernel` evaluated on a family of points `pts`. -/
noncomputable def kernelGramMatrix (kp : LocallyPeriodicParams) {ι : Type*} (pts : ι → ℝ) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦ locallyPeriodicKernel kp (pts i) (pts j)
lemma kernelGramMatrix_def (kp : LocallyPeriodicParams) {ι : Type*} (pts : ι → ℝ) :
    kernelGramMatrix kp pts = Matrix.of fun i j ↦ locallyPeriodicKernel kp (pts i) (pts j) := by rfl
@[simp, grind =] lemma kernelGramMatrix_apply (kp : LocallyPeriodicParams) {ι : Type*}
    (pts : ι → ℝ) (i j : ι) :
    kernelGramMatrix kp pts i j = locallyPeriodicKernel kp (pts i) (pts j) := by rfl
/-- Symmetry of `kernelGramMatrix`. -/
theorem isSymm_kernelGramMatrix (kp : LocallyPeriodicParams) {ι : Type*} (pts : ι → ℝ) :
    (kernelGramMatrix kp pts).IsSymm := by ext i j; simp [locallyPeriodicKernel_symm kp]
private theorem posSemidef_entrywise_exp {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : (Matrix.of fun i j ↦ Real.exp (A i j)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; simpa using (hA.isHermitian.apply j i).symm
  · have hquad : star v ⬝ᵥ (Matrix.of fun i j ↦ Real.exp (A i j)) *ᵥ v =
        ∑ i : ι, ∑ j : ι, v i * Real.exp (A i j) * v j := by
      simp [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hquad]
    have hterm_hasSum (i j : ι) :
        HasSum (fun k : ℕ ↦ v i * (A i j ^ k / (k.factorial : ℝ)) * v j)
          (v i * Real.exp (A i j) * v j) := by
      have hexp : HasSum (fun k : ℕ ↦ A i j ^ k / (k.factorial : ℝ)) (Real.exp (A i j)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (A i j)
      simpa [mul_assoc] using (hexp.mul_left (v i)).mul_right (v j)
    have hsum :
        HasSum (fun k : ℕ ↦ ∑ i : ι, ∑ j : ι, v i * (A i j ^ k / (k.factorial : ℝ)) * v j)
          (∑ i : ι, ∑ j : ι, v i * Real.exp (A i j) * v j) :=
      hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hterm_hasSum i j
    rw [← hsum.tsum_eq]
    refine tsum_nonneg fun k ↦ ?_
    have hpow_nn : 0 ≤ ∑ i : ι, ∑ j : ι, v i * (A i j ^ k) * v j := by
      simpa [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
        (hA.hadamard_pow k).dotProduct_mulVec_nonneg v
    have hfac : ∑ i : ι, ∑ j : ι, v i * (A i j ^ k / (k.factorial : ℝ)) * v j =
        (k.factorial : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, v i * (A i j ^ k) * v j := by
      simp only [Finset.mul_sum, div_eq_mul_inv]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac]; exact mul_nonneg (by positivity) hpow_nn
private theorem periodicKernelFactor_eq_exp_rankTwo (lPer period x y : ℝ) :
    periodicKernelFactor lPer period x y =
      Real.exp (-1 / lPer ^ 2) *
        Real.exp ((1 / lPer ^ 2) *
          (Real.cos (2 * (Real.pi * x / period)) * Real.cos (2 * (Real.pi * y / period)) +
           Real.sin (2 * (Real.pi * x / period)) * Real.sin (2 * (Real.pi * y / period)))) := by
  rw [periodicKernelFactor_eq_noAbs]
  have harg : Real.pi * (x - y) / period = Real.pi * x / period - Real.pi * y / period := by ring
  rw [harg]
  have hsin : 2 * Real.sin (Real.pi * x / period - Real.pi * y / period) ^ 2 =
      1 - Real.cos (2 * (Real.pi * x / period) - 2 * (Real.pi * y / period)) := by
    have hcos := Real.cos_two_mul (Real.pi * x / period - Real.pi * y / period)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / period - Real.pi * y / period)
    have htwo : 2 * (Real.pi * x / period - Real.pi * y / period) =
        2 * (Real.pi * x / period) - 2 * (Real.pi * y / period) := by ring
    rw [← htwo]; linarith
  rw [Real.cos_sub] at hsin
  have hexp :
      -2 * Real.sin (Real.pi * x / period - Real.pi * y / period) ^ 2 / lPer ^ 2 =
        -1 / lPer ^ 2 + (1 / lPer ^ 2) *
          (Real.cos (2 * (Real.pi * x / period)) * Real.cos (2 * (Real.pi * y / period)) +
           Real.sin (2 * (Real.pi * x / period)) * Real.sin (2 * (Real.pi * y / period))) := by
    have hneg : -2 * Real.sin (Real.pi * x / period - Real.pi * y / period) ^ 2 =
        -(2 * Real.sin (Real.pi * x / period - Real.pi * y / period) ^ 2) := by ring
    rw [hneg, hsin]; ring
  rw [hexp, Real.exp_add]
/-- Every Gram matrix of `periodicKernelFactor` is positive semidefinite. -/
theorem posSemidef_periodicKernelFactor {ι : Type*} (lPer period : ℝ) (pts : ι → ℝ) :
    (Matrix.of fun i j ↦ periodicKernelFactor lPer period (pts i) (pts j)).PosSemidef := by
  refine TauCeti.posSemidef_of_support_posSemidef
    (fun i j ↦ periodicKernelFactor lPer period (pts i) (pts j))
    (by ext i j; simp [periodicKernelFactor_symm]) fun supp ↦ ?_
  let u : supp.support → ℝ := fun i ↦ Real.cos (2 * (Real.pi * pts i / period))
  let w : supp.support → ℝ := fun i ↦ Real.sin (2 * (Real.pi * pts i / period))
  let A : Matrix supp.support supp.support ℝ :=
    (1 / lPer ^ 2) • (Matrix.vecMulVec u u + Matrix.vecMulVec w w)
  have hu : (Matrix.vecMulVec u u).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star u
  have hw : (Matrix.vecMulVec w w).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star w
  have hsmul : (Real.exp (-1 / lPer ^ 2) • Matrix.of fun i j ↦ Real.exp (A i j)).PosSemidef :=
    (posSemidef_entrywise_exp ((hu.add hw).smul (by positivity))).smul (Real.exp_pos _).le
  convert hsmul using 1; ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, A, Matrix.add_apply,
    Matrix.vecMulVec_apply]
  exact periodicKernelFactor_eq_exp_rankTwo lPer period (pts i) (pts j)
/-- Every Gram matrix of `sqExpKernel` is positive semidefinite via `TauCeti`. -/
theorem posSemidef_sqExpKernel {ι : Type*} (lExp : ℝ) (pts : ι → ℝ) :
    (Matrix.of fun i j ↦ sqExpKernel lExp (pts i) (pts j)).PosSemidef := by
  refine TauCeti.posSemidef_of_support_posSemidef
    (fun i j ↦ sqExpKernel lExp (pts i) (pts j))
    (by ext i j; exact sqExpKernel_symm lExp (pts j) (pts i)) fun supp ↦ ?_
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; exact sqExpKernel_symm lExp (pts j) (pts i)) fun v ↦ ?_
  let c : ℝ := 1 / (2 * lExp ^ 2)
  have hc : 0 ≤ c := div_nonneg zero_le_one (mul_nonneg zero_le_two (sq_nonneg lExp))
  let subPts : supp.support → ℝ := fun i ↦ pts i
  have hC := (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := ℝ) hc).submatrix subPts
  have hCquad := hC.dotProduct_mulVec_nonneg (fun i ↦ (v i : ℂ))
  have heq : (star (fun i ↦ (v i : ℂ)) ⬝ᵥ
      ((Matrix.of fun x y : ℝ ↦ Complex.exp (-(c * ‖x - y‖ ^ 2 : ℝ))).submatrix
        subPts subPts) *ᵥ (fun i ↦ (v i : ℂ))) =
      ((star v ⬝ᵥ (Matrix.of fun i j : supp.support ↦
        sqExpKernel lExp (subPts i) (subPts j)) *ᵥ v : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal, star_trivial, subPts, sqExpKernel_def,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : (-(c * ‖pts i - pts j‖ ^ 2) : ℝ) = -((pts i - pts j) ^ 2 / (2 * lExp ^ 2)) := by
      rw [Real.norm_eq_abs, sq_abs]; simp only [c]; ring
    have hexp : Complex.exp (-((c : ℂ) * (‖pts i - pts j‖ ^ 2 : ℝ))) =
        Complex.exp ((-((pts i - pts j) ^ 2 / (2 * lExp ^ 2)) : ℝ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, harg]
    rw [hexp]
  change 0 ≤ star (fun i ↦ (v i : ℂ)) ⬝ᵥ
    ((Matrix.of fun x y : ℝ ↦ Complex.exp (-(c * ‖x - y‖ ^ 2 : ℝ))).submatrix
      subPts subPts) *ᵥ (fun i ↦ (v i : ℂ)) at hCquad
  rw [heq] at hCquad; exact RCLike.ofReal_nonneg.mp hCquad
/-- Every Gram matrix of `locallyPeriodicKernel` is positive semidefinite via Schur products. -/
theorem posSemidef_kernelGramMatrix (kp : LocallyPeriodicParams) {ι : Type*} (pts : ι → ℝ) :
    (kernelGramMatrix kp pts).PosSemidef := by
  have hhad :=
    ((posSemidef_periodicKernelFactor kp.lPer kp.period pts).hadamard
      (posSemidef_sqExpKernel kp.lExp pts)).smul (sq_nonneg kp.sigma)
  convert hhad using 1; ext i j
  simp [kernelGramMatrix_apply, locallyPeriodicKernel_def, mul_assoc]

end LocallyPeriodicKernel

/-! ### 3. Gaussian Process Posterior Distribution and Forecasting Properties -/

section GPPosterior

/-- Cross- or auto-covariance matrix $K(x, y)$ for an arbitrary scalar kernel $K$. -/
noncomputable def covMat (K : ℝ → ℝ → ℝ) {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ) :
    Matrix ι κ ℝ := Matrix.of fun i j ↦ K (x i) (y j)
lemma covMat_def (K : ℝ → ℝ → ℝ) {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ) :
    covMat K x y = Matrix.of fun i j ↦ K (x i) (y j) := by rfl
@[simp, grind =] lemma covMat_apply (K : ℝ → ℝ → ℝ) {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ)
    (i : ι) (j : κ) : covMat K x y i j = K (x i) (y j) := by rfl
/-- Transposing `covMat K x y` swaps `x` and `y` when `K` is symmetric. -/
theorem covMat_transpose_of_symm {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a)
    {ι κ : Type*} (x : ι → ℝ) (y : κ → ℝ) : (covMat K x y)ᵀ = covMat K y x := by
  ext i j; simp [hK]
/-- For a symmetric kernel, `covMat K x x` is symmetric. -/
theorem isSymm_covMat_of_symm {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a)
    {ι : Type*} (x : ι → ℝ) : (covMat K x x).IsSymm := covMat_transpose_of_symm hK x x
@[simp, grind =] lemma covMat_locallyPeriodicKernel_eq (kp : LocallyPeriodicParams) {ι : Type*}
    (pts : ι → ℝ) : covMat (locallyPeriodicKernel kp) pts pts = kernelGramMatrix kp pts := by rfl
/-- Gaussian process posterior mean vector
$\mu = m(H^*) + K(H^*, H) K(H, H)^{-1} (E - m(H))$. -/
noncomputable def gpPosteriorMean (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) : Fin n → ℝ :=
  (fun i ↦ priorMean (hTest i)) +
    covMat K hTest hTrain *ᵥ ((covMat K hTrain hTrain)⁻¹ *ᵥ (eObs - fun j ↦ priorMean (hTrain j)))
lemma gpPosteriorMean_def (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    gpPosteriorMean priorMean K hTrain hTest eObs =
      (fun i ↦ priorMean (hTest i)) +
        covMat K hTest hTrain *ᵥ
          ((covMat K hTrain hTrain)⁻¹ *ᵥ (eObs - fun j ↦ priorMean (hTrain j))) := by rfl
@[grind =] lemma gpPosteriorMean_apply (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) (i : Fin n) :
    gpPosteriorMean priorMean K hTrain hTest eObs i =
      priorMean (hTest i) +
        (covMat K hTest hTrain *ᵥ
          ((covMat K hTrain hTrain)⁻¹ *ᵥ (eObs - fun j ↦ priorMean (hTrain j)))) i := by rfl
/-- Gaussian process posterior covariance matrix
$\Sigma = K(H^*, H^*) - K(H^*, H) K(H, H)^{-1} K(H, H^*)$. -/
noncomputable def gpPosteriorCov (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  covMat K hTest hTest -
    covMat K hTest hTrain * (covMat K hTrain hTrain)⁻¹ * covMat K hTrain hTest
lemma gpPosteriorCov_def (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) :
    gpPosteriorCov K hTrain hTest =
      covMat K hTest hTest -
        covMat K hTest hTrain * (covMat K hTrain hTrain)⁻¹ * covMat K hTrain hTest := by rfl
@[grind =] lemma gpPosteriorCov_apply (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (i j : Fin n) :
    gpPosteriorCov K hTrain hTest i j =
      (covMat K hTest hTest -
        covMat K hTest hTrain * (covMat K hTrain hTrain)⁻¹ * covMat K hTrain hTest) i j := by rfl
/-- Symmetry of `gpPosteriorCov` for any symmetric kernel `K`. -/
theorem isSymm_gpPosteriorCov {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) : (gpPosteriorCov K hTrain hTest).IsSymm := by
  rw [gpPosteriorCov_def]
  have h1 := isSymm_covMat_of_symm hK hTest
  have hhh := (isSymm_covMat_of_symm hK hTrain).inv
  have h2 :
      (covMat K hTest hTrain * (covMat K hTrain hTrain)⁻¹ * covMat K hTrain hTest).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hhh.eq,
      covMat_transpose_of_symm hK hTest hTrain, covMat_transpose_of_symm hK hTrain hTest,
      Matrix.mul_assoc]
  exact h1.sub h2
/-- Positive semidefiniteness of `gpPosteriorCov` via `Matrix.PosDef.fromBlocks₁₁`. -/
theorem posSemidef_gpPosteriorCov {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a) {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hTrainPos : (covMat K hTrain hTrain).PosDef)
    (hJoint : (covMat K (Sum.elim hTrain hTest) (Sum.elim hTrain hTest)).PosSemidef) :
    (gpPosteriorCov K hTrain hTest).PosSemidef := by
  let _ : Invertible (covMat K hTrain hTrain) := hTrainPos.isUnit.invertible
  have hconj : (covMat K hTrain hTest)ᴴ = covMat K hTest hTrain := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      covMat_transpose_of_symm hK hTrain hTest
  have hblocks :
      covMat K (Sum.elim hTrain hTest) (Sum.elim hTrain hTest) =
        Matrix.fromBlocks (covMat K hTrain hTrain) (covMat K hTrain hTest)
          (covMat K hTrain hTest)ᴴ (covMat K hTest hTest) := by
    ext i j; cases i <;> cases j <;> simp [hK]
  rw [hblocks] at hJoint
  have hschur := (Matrix.PosDef.fromBlocks₁₁ (covMat K hTrain hTest)
    (covMat K hTest hTest) hTrainPos).mp hJoint
  rw [hconj] at hschur; simpa [gpPosteriorCov_def] using hschur
/-- For `locallyPeriodicKernel`, positive definiteness of `kernelGramMatrix kp hTrain` gives
positive semidefiniteness of `gpPosteriorCov`. -/
theorem posSemidef_gpPosteriorCov_locallyPeriodic (kp : LocallyPeriodicParams) {m n : ℕ}
    {hTrain : Fin m → ℝ} (hTrainPos : (kernelGramMatrix kp hTrain).PosDef)
    (hTest : Fin n → ℝ) :
    (gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest).PosSemidef := by
  refine posSemidef_gpPosteriorCov (locallyPeriodicKernel_symm kp) hTrainPos ?_
  rw [covMat_locallyPeriodicKernel_eq]; exact posSemidef_kernelGramMatrix kp (Sum.elim hTrain hTest)
/-- Exact training-site interpolation of `gpPosteriorMean`. -/
theorem gpPosteriorMean_eq_obs_of_mem_train (priorMean : ℝ → ℝ) {K : ℝ → ℝ → ℝ}
    {m n : ℕ} {hTrain : Fin m → ℝ}
    (hTrainPos : (covMat K hTrain hTrain).PosDef) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ)
    {i : Fin n} {j : Fin m} (hij : hTest i = hTrain j) :
    gpPosteriorMean priorMean K hTrain hTest eObs i = eObs j := by
  let KHH := covMat K hTrain hTrain
  let r : Fin m → ℝ := eObs - fun k ↦ priorMean (hTrain k)
  have hrow : (covMat K hTest hTrain) i = KHH j := by ext k; simp [KHH, hij]
  have hmul : (covMat K hTest hTrain *ᵥ (KHH⁻¹ *ᵥ r)) i = r j := by
    calc (covMat K hTest hTrain *ᵥ (KHH⁻¹ *ᵥ r)) i
        = (covMat K hTest hTrain) i ⬝ᵥ (KHH⁻¹ *ᵥ r) := by rfl
      _ = KHH j ⬝ᵥ (KHH⁻¹ *ᵥ r) := by rw [hrow]
      _ = (KHH *ᵥ (KHH⁻¹ *ᵥ r)) j := rfl
      _ = r j := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTrainPos.det_pos.ne'.isUnit,
            Matrix.one_mulVec]
  rw [gpPosteriorMean_apply, hmul, hij]; simp [r]
/-- Exact vanishing of the posterior covariance row at any training timestamp. -/
theorem gpPosteriorCov_eq_zero_of_mem_train {K : ℝ → ℝ → ℝ}
    {m n : ℕ} {hTrain : Fin m → ℝ}
    (hTrainPos : (covMat K hTrain hTrain).PosDef) (hTest : Fin n → ℝ)
    {i₁ i₂ : Fin n} {j : Fin m} (hij : hTest i₁ = hTrain j) :
    gpPosteriorCov K hTrain hTest i₁ i₂ = 0 := by
  let KHH := covMat K hTrain hTrain
  have hrow : (covMat K hTest hTrain) i₁ = KHH j := by ext k; simp [KHH, hij]
  have hterm : (covMat K hTest hTrain * KHH⁻¹ * covMat K hTrain hTest) i₁ i₂ =
      covMat K hTest hTest i₁ i₂ := by
    calc (covMat K hTest hTrain * KHH⁻¹ * covMat K hTrain hTest) i₁ i₂
        = (covMat K hTest hTrain) i₁ ⬝ᵥ (KHH⁻¹ *ᵥ (covMat K hTrain hTest).col i₂) := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            simp [Matrix.col_apply, mul_assoc]
      _ = KHH j ⬝ᵥ (KHH⁻¹ *ᵥ (covMat K hTrain hTest).col i₂) := by rw [hrow]
      _ = (KHH *ᵥ (KHH⁻¹ *ᵥ (covMat K hTrain hTest).col i₂)) j := rfl
      _ = (covMat K hTrain hTest).col i₂ j := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTrainPos.det_pos.ne'.isUnit,
            Matrix.one_mulVec]
      _ = covMat K hTest hTest i₁ i₂ := by simp [hij]
  rw [gpPosteriorCov_apply, Matrix.sub_apply, hterm, sub_self]
/-- Gaussian process posterior distribution $\hat{E} \mid E \sim \mathcal{N}(\mu, \Sigma)$
on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gpPosteriorLaw (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (gpPosteriorMean priorMean K hTrain hTest eObs))
    (gpPosteriorCov K hTrain hTest)
lemma gpPosteriorLaw_def (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    gpPosteriorLaw priorMean K hTrain hTest eObs =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (gpPosteriorMean priorMean K hTrain hTest eObs))
        (gpPosteriorCov K hTrain hTest) := by rfl
/-- `gpPosteriorLaw` is a multivariate Gaussian probability measure. -/
instance isGaussian_gpPosteriorLaw (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    ProbabilityTheory.IsGaussian (gpPosteriorLaw priorMean K hTrain hTest eObs) := by
  rw [gpPosteriorLaw_def]; infer_instance
/-- `gpPosteriorLaw` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_gpPosteriorLaw (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    MeasureTheory.IsProbabilityMeasure (gpPosteriorLaw priorMean K hTrain hTest eObs) := by
  rw [gpPosteriorLaw_def]; infer_instance
/-- The mean of `gpPosteriorLaw` equals `gpPosteriorMean`. -/
theorem integral_id_gpPosteriorLaw (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    ∫ x, x ∂(gpPosteriorLaw priorMean K hTrain hTest eObs) =
      WithLp.toLp 2 (gpPosteriorMean priorMean K hTrain hTest eObs) :=
  ProbabilityTheory.integral_id_multivariateGaussian
/-- Coordinate covariance under `gpPosteriorLaw` equals `gpPosteriorCov`. -/
theorem covariance_eval_gpPosteriorLaw (priorMean : ℝ → ℝ) {K : ℝ → ℝ → ℝ} {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hCov : (gpPosteriorCov K hTrain hTest).PosSemidef) (eObs : Fin m → ℝ) (i j : Fin n) :
    ProbabilityTheory.covariance (fun x ↦ x i) (fun x ↦ x j)
        (gpPosteriorLaw priorMean K hTrain hTest eObs) =
      gpPosteriorCov K hTrain hTest i j :=
  ProbabilityTheory.covariance_eval_multivariateGaussian hCov i j
/-- Coordinate variance under `gpPosteriorLaw` equals `gpPosteriorCov ... i i`. -/
theorem variance_eval_gpPosteriorLaw (priorMean : ℝ → ℝ) {K : ℝ → ℝ → ℝ} {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hCov : (gpPosteriorCov K hTrain hTest).PosSemidef) (eObs : Fin m → ℝ) (i : Fin n) :
    ProbabilityTheory.variance (fun x ↦ x i) (gpPosteriorLaw priorMean K hTrain hTest eObs) =
      gpPosteriorCov K hTrain hTest i i :=
  ProbabilityTheory.variance_eval_multivariateGaussian hCov i
/-- Marginal distribution of coordinate `i` under `gpPosteriorLaw` is a 1D Gaussian. -/
theorem measurePreserving_eval_gpPosteriorLaw (priorMean : ℝ → ℝ) {K : ℝ → ℝ → ℝ} {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hCov : (gpPosteriorCov K hTrain hTest).PosSemidef) (eObs : Fin m → ℝ) (i : Fin n) :
    MeasureTheory.MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (gpPosteriorLaw priorMean K hTrain hTest eObs)
      (ProbabilityTheory.gaussianReal (gpPosteriorMean priorMean K hTrain hTest eObs i)
        (gpPosteriorCov K hTrain hTest i i).toNNReal) :=
  ProbabilityTheory.measurePreserving_eval_multivariateGaussian hCov
/-- Diagonal predictive variance depends only on the single test coordinate `hTest i`. -/
theorem gpPosteriorCov_diag_eq_single (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (i : Fin n) :
    gpPosteriorCov K hTrain hTest i i = gpPosteriorCov K hTrain ![hTest i] 0 0 := by
  simp only [gpPosteriorCov_apply, Matrix.sub_apply, covMat_apply, Matrix.cons_val_fin_one,
    Matrix.mul_apply]
/-- Conditioning never increases marginal predictive variance. -/
theorem gpPosteriorCov_diag_le_prior {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a) {m n : ℕ}
    {hTrain : Fin m → ℝ} (hTrainPos : (covMat K hTrain hTrain).PosDef)
    (hTest : Fin n → ℝ) (i : Fin n) :
    gpPosteriorCov K hTrain hTest i i ≤ K (hTest i) (hTest i) := by
  let v : Fin m → ℝ := fun j ↦ K (hTrain j) (hTest i)
  have hquad_nn : 0 ≤ v ⬝ᵥ ((covMat K hTrain hTrain)⁻¹ *ᵥ v) := by
    simpa using hTrainPos.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hprod : (covMat K hTest hTrain * (covMat K hTrain hTrain)⁻¹ * covMat K hTrain hTest) i i =
      v ⬝ᵥ ((covMat K hTrain hTrain)⁻¹ *ᵥ v) := by
    simp only [Matrix.mul_apply, covMat_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum, v]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hK (hTest i) (hTrain j)]; ring
  rw [gpPosteriorCov_apply, Matrix.sub_apply, covMat_apply, hprod]; linarith
/-- Every posterior marginal variance of `locallyPeriodicKernel` lies in `[0, σ^2]`. -/
theorem gpPosteriorCov_locallyPeriodic_mem_Icc (kp : LocallyPeriodicParams) {m n : ℕ}
    {hTrain : Fin m → ℝ} (hTrainPos : (kernelGramMatrix kp hTrain).PosDef)
    (hTest : Fin n → ℝ) (i : Fin n) :
    gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest i i ∈ Set.Icc 0 (kp.sigma ^ 2) :=
  ⟨(posSemidef_gpPosteriorCov_locallyPeriodic kp hTrainPos hTest).diag_nonneg,
   by simpa [locallyPeriodicKernel_self] using
      gpPosteriorCov_diag_le_prior (locallyPeriodicKernel_symm kp) hTrainPos hTest i⟩
/-- Closed-form single-anchor predictive variance for `m = 1` when `K h0 h0 ≠ 0`. -/
theorem gpPosteriorCov_singleTrain_eq {K : ℝ → ℝ → ℝ} (hK : ∀ a b, K a b = K b a)
    {h0 hStar : ℝ} (hdiag : K h0 h0 ≠ 0) :
    gpPosteriorCov K ![h0] ![hStar] 0 0 = K hStar hStar - K hStar h0 ^ 2 / K h0 h0 := by
  have hunit : IsUnit (covMat K ![h0] ![h0]).det := by
    simpa [Matrix.det_fin_one] using hdiag.isUnit
  have hmul := congrFun₂ (Matrix.mul_nonsing_inv (covMat K ![h0] ![h0]) hunit) 0 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    covMat_apply, Matrix.cons_val_fin_one, Matrix.one_apply_eq] at hmul
  have hinv : (covMat K ![h0] ![h0])⁻¹ 0 0 = (K h0 h0)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  simp only [gpPosteriorCov_apply, Matrix.sub_apply, covMat_apply, Matrix.cons_val_fin_one,
    Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hinv]
  rw [hK h0 hStar]; ring
/-- Closed-form single-anchor predictive variance for `locallyPeriodicKernel`. -/
theorem gpPosteriorCov_singleTrain_locallyPeriodic {kp : LocallyPeriodicParams}
    (hσ : kp.sigma ≠ 0) (h0 hStar : ℝ) :
    gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![hStar] 0 0 =
      kp.sigma ^ 2 - locallyPeriodicKernel kp hStar h0 ^ 2 / kp.sigma ^ 2 := by
  have hdiag : locallyPeriodicKernel kp h0 h0 ≠ 0 := by
    rw [locallyPeriodicKernel_self]; exact pow_ne_zero 2 hσ
  simpa [locallyPeriodicKernel_self] using
    gpPosteriorCov_singleTrain_eq (locallyPeriodicKernel_symm kp) hdiag (hStar := hStar)
/-- Single-anchor predictive variance vanishes uniquely at `hStar = h0`. -/
theorem gpPosteriorCov_singleTrain_min_at_anchor {kp : LocallyPeriodicParams}
    (hkp : IsPhysicalKernelParams kp) (h0 hStar : ℝ) :
    0 ≤ gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![hStar] 0 0 ∧
      gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![h0] 0 0 = 0 ∧
      (hStar ≠ h0 → 0 < gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![hStar] 0 0) := by
  have hσ2 : 0 < kp.sigma ^ 2 := sq_pos_of_ne_zero hkp.2.2.2.ne'
  rw [gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 hStar,
    gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 h0, locallyPeriodicKernel_self]
  have hKpos := locallyPeriodicKernel_pos hkp.2.2.2.ne' hStar h0
  have hKle := locallyPeriodicKernel_le_sigma_sq kp hStar h0
  refine ⟨by rw [sub_nonneg, div_le_iff₀ hσ2]; nlinarith, by field_simp; ring, fun hne ↦ ?_⟩
  have hKlt := locallyPeriodicKernel_lt_sigma_sq_of_ne hkp.2.2.2.ne' hkp.1.ne' hne
  rw [sub_pos, div_lt_iff₀ hσ2]; nlinarith
/-- Within `[0, period / 2]` from anchor `h0`, single-anchor predictive variance is strictly
increasing with distance. -/
theorem gpPosteriorCov_singleTrain_strictMono_halfPeriod {kp : LocallyPeriodicParams}
    (hkp : IsPhysicalKernelParams kp) (h0 : ℝ) {u₁ u₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂) (hu₂ : u₂ ≤ kp.period / 2) :
    gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![h0 + u₁] 0 0 <
      gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![h0 + u₂] 0 0 := by
  have hσ2 : 0 < kp.sigma ^ 2 := sq_pos_of_ne_zero hkp.2.2.2.ne'
  rw [gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 (h0 + u₁),
    gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 (h0 + u₂)]
  have hpi1_nn : 0 ≤ Real.pi * u₁ / kp.period :=
    div_nonneg (mul_nonneg Real.pi_pos.le hu₁) hkp.2.2.1.le
  have hpi2_nn : 0 ≤ Real.pi * u₂ / kp.period :=
    div_nonneg (mul_nonneg Real.pi_pos.le (hu₁.trans h12.le)) hkp.2.2.1.le
  have hpi1_le : Real.pi * u₁ / kp.period ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hkp.2.2.1 zero_lt_two]; nlinarith [Real.pi_pos]
  have hpi2_le : Real.pi * u₂ / kp.period ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hkp.2.2.1 zero_lt_two]; nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi * u₁ / kp.period) < Real.sin (Real.pi * u₂ / kp.period) :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hpi1_nn], hpi1_le⟩
      ⟨by linarith [Real.pi_pos, hpi2_nn], hpi2_le⟩
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 Real.pi_pos) hkp.2.2.1)
  have hsin1_nn : 0 ≤ Real.sin (Real.pi * u₁ / kp.period) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi1_nn (by linarith [Real.pi_pos])
  have hsin_sq_lt : Real.sin (Real.pi * u₁ / kp.period) ^ 2 <
      Real.sin (Real.pi * u₂ / kp.period) ^ 2 := sq_lt_sq' (by linarith) hsin_lt
  have hper_lt : periodicKernelFactor kp.lPer kp.period (h0 + u₂) h0 <
      periodicKernelFactor kp.lPer kp.period (h0 + u₁) h0 := by
    rw [periodicKernelFactor_eq_noAbs, periodicKernelFactor_eq_noAbs]
    simp only [add_sub_cancel_left, Real.exp_lt_exp]
    have hdiv : 2 * Real.sin (Real.pi * u₁ / kp.period) ^ 2 / kp.lPer ^ 2 <
        2 * Real.sin (Real.pi * u₂ / kp.period) ^ 2 / kp.lPer ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsin_sq_lt zero_lt_two)
        (sq_pos_of_ne_zero hkp.2.1.ne')
    linarith [show -2 * Real.sin (Real.pi * u₁ / kp.period) ^ 2 / kp.lPer ^ 2 =
        -(2 * Real.sin (Real.pi * u₁ / kp.period) ^ 2 / kp.lPer ^ 2) by ring,
      show -2 * Real.sin (Real.pi * u₂ / kp.period) ^ 2 / kp.lPer ^ 2 =
        -(2 * Real.sin (Real.pi * u₂ / kp.period) ^ 2 / kp.lPer ^ 2) by ring]
  have hsq_lt : sqExpKernel kp.lExp (h0 + u₂) h0 < sqExpKernel kp.lExp (h0 + u₁) h0 := by
    rw [sqExpKernel_def, sqExpKernel_def, Real.exp_lt_exp]; simp only [add_sub_cancel_left]
    have hdiv : u₁ ^ 2 / (2 * kp.lExp ^ 2) < u₂ ^ 2 / (2 * kp.lExp ^ 2) :=
      div_lt_div_of_pos_right (sq_lt_sq' (by linarith) h12)
        (mul_pos zero_lt_two (sq_pos_of_ne_zero hkp.1.ne'))
    linarith
  have hK_lt : locallyPeriodicKernel kp (h0 + u₂) h0 <
      locallyPeriodicKernel kp (h0 + u₁) h0 :=
    mul_lt_mul (mul_lt_mul_of_pos_left hper_lt hσ2) hsq_lt.le (sqExpKernel_pos _ _ _)
      (mul_pos hσ2 (periodicKernelFactor_pos _ _ _ _)).le
  have hK2_nn : 0 ≤ locallyPeriodicKernel kp (h0 + u₂) h0 := locallyPeriodicKernel_nonneg kp _ _
  have hKsq : locallyPeriodicKernel kp (h0 + u₂) h0 ^ 2 <
      locallyPeriodicKernel kp (h0 + u₁) h0 ^ 2 := sq_lt_sq' (by linarith) hK_lt
  linarith [div_lt_div_of_pos_right hKsq hσ2]
/-- Along any fixed phase `r ≥ 0` across daily cycles `h0 + r + d * kp.period`, single-anchor
predictive variance is strictly increasing in `d : ℕ`. -/
theorem gpPosteriorCov_singleTrain_strictMono_periodic_cycles {kp : LocallyPeriodicParams}
    (hkp : IsPhysicalKernelParams kp) (h0 : ℝ) {r : ℝ} (hr : 0 ≤ r) {d₁ d₂ : ℕ} (hd : d₁ < d₂) :
    gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![h0 + r + d₁ * kp.period] 0 0 <
      gpPosteriorCov (locallyPeriodicKernel kp) ![h0] ![h0 + r + d₂ * kp.period] 0 0 := by
  have hσ2 : 0 < kp.sigma ^ 2 := sq_pos_of_ne_zero hkp.2.2.2.ne'
  rw [gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 (h0 + r + d₁ * kp.period),
    gpPosteriorCov_singleTrain_locallyPeriodic hkp.2.2.2.ne' h0 (h0 + r + d₂ * kp.period)]
  have hper_eq :
      periodicKernelFactor kp.lPer kp.period (h0 + r + d₂ * kp.period) h0 =
        periodicKernelFactor kp.lPer kp.period (h0 + r + d₁ * kp.period) h0 := by
    have h1 : h0 + r + d₁ * kp.period = (h0 + r) + (d₁ : ℤ) * kp.period := by norm_cast
    have h2 : h0 + r + d₂ * kp.period = (h0 + r) + (d₂ : ℤ) * kp.period := by norm_cast
    rw [h1, h2, periodicKernelFactor_periodic_int_mul_left kp.lPer hkp.2.2.1.ne' d₁,
      periodicKernelFactor_periodic_int_mul_left kp.lPer hkp.2.2.1.ne' d₂]
  have hsq_lt : sqExpKernel kp.lExp (h0 + r + d₂ * kp.period) h0 <
      sqExpKernel kp.lExp (h0 + r + d₁ * kp.period) h0 := by
    rw [sqExpKernel_def, sqExpKernel_def, Real.exp_lt_exp]
    have hd_real : (d₁ : ℝ) < (d₂ : ℝ) := Nat.cast_lt.mpr hd
    have hsq : (r + (d₁ : ℝ) * kp.period) ^ 2 < (r + (d₂ : ℝ) * kp.period) ^ 2 :=
      sq_lt_sq' (by nlinarith [hkp.2.2.1]) (by nlinarith [hkp.2.2.1])
    rw [show h0 + r + d₁ * kp.period - h0 = r + d₁ * kp.period by ring,
      show h0 + r + d₂ * kp.period - h0 = r + d₂ * kp.period by ring]
    linarith [div_lt_div_of_pos_right hsq (mul_pos zero_lt_two (sq_pos_of_ne_zero hkp.1.ne'))]
  have hK_lt : locallyPeriodicKernel kp (h0 + r + d₂ * kp.period) h0 <
      locallyPeriodicKernel kp (h0 + r + d₁ * kp.period) h0 := by
    rw [locallyPeriodicKernel_def, locallyPeriodicKernel_def, hper_eq]
    exact mul_lt_mul_of_pos_left hsq_lt (mul_pos hσ2 (periodicKernelFactor_pos _ _ _ _))
  have hK2_nn : 0 ≤ locallyPeriodicKernel kp (h0 + r + d₂ * kp.period) h0 :=
    locallyPeriodicKernel_nonneg kp _ _
  have hKsq : locallyPeriodicKernel kp (h0 + r + d₂ * kp.period) h0 ^ 2 <
      locallyPeriodicKernel kp (h0 + r + d₁ * kp.period) h0 ^ 2 := sq_lt_sq' (by linarith) hK_lt
  linarith [div_lt_div_of_pos_right hKsq hσ2]
/-- As `hStar → +∞`, the predictive variance converges to the prior variance `kp.sigma ^ 2`. -/
theorem tendsto_gpPosteriorCov_atTop {kp : LocallyPeriodicParams} (hkp : IsPhysicalKernelParams kp)
    {m : ℕ} (hTrain : Fin m → ℝ) :
    Filter.Tendsto
      (fun hStar : ℝ ↦ gpPosteriorCov (locallyPeriodicKernel kp) hTrain ![hStar] 0 0)
      Filter.atTop (nhds (kp.sigma ^ 2)) := by
  have hsq_zero (j : Fin m) :
      Filter.Tendsto (fun hStar : ℝ ↦ sqExpKernel kp.lExp hStar (hTrain j))
        Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun hStar : ℝ ↦ hStar - hTrain j) Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right Filter.atTop (-hTrain j) Filter.tendsto_id
    have hsq := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
    have hdiv := Filter.Tendsto.atTop_div_const
      (mul_pos zero_lt_two (sq_pos_of_ne_zero hkp.1.ne')) hsq
    exact (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)).congr
      fun _ ↦ rfl
  have hK_zero (j : Fin m) :
      Filter.Tendsto (fun hStar : ℝ ↦ locallyPeriodicKernel kp hStar (hTrain j))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := kp.sigma ^ 2)).mul (hsq_zero j))
      (fun hStar ↦ locallyPeriodicKernel_nonneg kp hStar (hTrain j)) fun hStar ↦ ?_
    rw [locallyPeriodicKernel_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _)
        (periodicKernelFactor_le_one kp.lPer kp.period hStar (hTrain j)))
      (sqExpKernel_pos _ _ _).le
  have hquad_zero :
      Filter.Tendsto
        (fun hStar : ℝ ↦ ∑ k : Fin m, ∑ j : Fin m,
          locallyPeriodicKernel kp hStar (hTrain j) *
            (covMat (locallyPeriodicKernel kp) hTrain hTrain)⁻¹ j k *
            locallyPeriodicKernel kp (hTrain k) hStar)
        Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k : Fin m, ∑ _j : Fin m, (0 : ℝ) by simp]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hK_zero_symm : Filter.Tendsto (fun hStar : ℝ ↦ locallyPeriodicKernel kp (hTrain k) hStar)
        Filter.atTop (nhds 0) := by
      simpa only [locallyPeriodicKernel_symm kp (hTrain k)] using hK_zero k
    simpa using ((hK_zero j).mul tendsto_const_nhds).mul hK_zero_symm
  have hcov_eq (hStar : ℝ) :
      gpPosteriorCov (locallyPeriodicKernel kp) hTrain ![hStar] 0 0 =
        kp.sigma ^ 2 - ∑ k : Fin m, ∑ j : Fin m,
          locallyPeriodicKernel kp hStar (hTrain j) *
            (covMat (locallyPeriodicKernel kp) hTrain hTrain)⁻¹ j k *
            locallyPeriodicKernel kp (hTrain k) hStar := by
    simp only [gpPosteriorCov_apply, Matrix.sub_apply, covMat_apply, Matrix.cons_val_fin_one,
      locallyPeriodicKernel_self, Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hcov_eq]
  simpa using (tendsto_const_nhds (x := kp.sigma ^ 2)).sub hquad_zero
/-- Joint `24`-hour shift invariance of `gpPosteriorMean`. -/
theorem gpPosteriorMean_shift_twentyFour {priorMean : ℝ → ℝ}
    (hPrior : ∀ x, priorMean (x + 24) = priorMean x) {K : ℝ → ℝ → ℝ}
    (hStat : ∀ x y, K (x + 24) (y + 24) = K x y) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    gpPosteriorMean priorMean K (fun j ↦ hTrain j + 24) (fun i ↦ hTest i + 24) eObs =
      gpPosteriorMean priorMean K hTrain hTest eObs := by
  have hTT : covMat K (fun j ↦ hTrain j + 24) (fun j ↦ hTrain j + 24) = covMat K hTrain hTrain :=
    by ext j₁ j₂; simp [hStat]
  have hTS : covMat K (fun i ↦ hTest i + 24) (fun j ↦ hTrain j + 24) = covMat K hTest hTrain :=
    by ext i j; simp [hStat]
  rw [gpPosteriorMean_def, hTT, hTS, show (fun i ↦ priorMean (hTest i + 24)) =
      fun i ↦ priorMean (hTest i) from funext fun i ↦ hPrior _,
    show (fun j ↦ priorMean (hTrain j + 24)) = fun j ↦ priorMean (hTrain j) from
      funext fun j ↦ hPrior _, ← gpPosteriorMean_def]
/-- Joint `24`-hour shift invariance of `gpPosteriorCov`. -/
theorem gpPosteriorCov_shift_twentyFour {K : ℝ → ℝ → ℝ}
    (hStat : ∀ x y, K (x + 24) (y + 24) = K x y) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) :
    gpPosteriorCov K (fun j ↦ hTrain j + 24) (fun i ↦ hTest i + 24) =
      gpPosteriorCov K hTrain hTest := by
  have hSS : covMat K (fun i ↦ hTest i + 24) (fun i ↦ hTest i + 24) = covMat K hTest hTest :=
    by ext i₁ i₂; simp [hStat]
  have hTT : covMat K (fun j ↦ hTrain j + 24) (fun j ↦ hTrain j + 24) = covMat K hTrain hTrain :=
    by ext j₁ j₂; simp [hStat]
  have hST : covMat K (fun i ↦ hTest i + 24) (fun j ↦ hTrain j + 24) = covMat K hTest hTrain :=
    by ext i j; simp [hStat]
  have hTS : covMat K (fun j ↦ hTrain j + 24) (fun i ↦ hTest i + 24) = covMat K hTrain hTest :=
    by ext j i; simp [hStat]
  rw [gpPosteriorCov_def, hSS, hTT, hST, hTS, ← gpPosteriorCov_def]
/-- Joint `24`-hour shift invariance of `gpPosteriorLaw` for `periodicRealPriorMean` and
`locallyPeriodicKernel`. -/
theorem gpPosteriorLaw_shift_twentyFour {mHist m n : ℕ}
    (histHours : Fin mHist → ℕ) (histEnergy : Fin mHist → ℝ)
    (kp : LocallyPeriodicParams) (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ)
    (eObs : Fin m → ℝ) :
    gpPosteriorLaw (periodicRealPriorMean histHours histEnergy) (locallyPeriodicKernel kp)
        (fun j ↦ hTrain j + 24) (fun i ↦ hTest i + 24) eObs =
      gpPosteriorLaw (periodicRealPriorMean histHours histEnergy) (locallyPeriodicKernel kp)
        hTrain hTest eObs := by
  rw [gpPosteriorLaw_def, gpPosteriorLaw_def,
    gpPosteriorMean_shift_twentyFour (periodicRealPriorMean_add_twentyFour histHours histEnergy)
      (fun x y ↦ locallyPeriodicKernel_stationary kp x y 24),
    gpPosteriorCov_shift_twentyFour (fun x y ↦ locallyPeriodicKernel_stationary kp x y 24)]

end GPPosterior

/-! ### 4. Price Proportionality, Polynomial Curve Fitting, and Consumer Models -/

section PriceAndCurveFitting

/-- Supply-and-demand scaling converting energy usage $E$ (MW) to price $p = E / 80000$. -/
noncomputable def energyToPrice (e : ℝ) : ℝ := e / 80000
lemma energyToPrice_def (e : ℝ) : energyToPrice e = e / 80000 := by rfl
@[simp, grind =] lemma energyToPrice_add (e₁ e₂ : ℝ) :
    energyToPrice (e₁ + e₂) = energyToPrice e₁ + energyToPrice e₂ := by
  simp [energyToPrice_def, add_div]
@[simp, grind =] lemma energyToPrice_smul (c e : ℝ) :
    energyToPrice (c * e) = c * energyToPrice e := by simp [energyToPrice_def, mul_div_assoc]
@[simp, grind =] lemma energyToPrice_zero : energyToPrice 0 = 0 := by simp [energyToPrice_def]
/-- Strict monotonicity of `energyToPrice`. -/
theorem energyToPrice_strictMono : StrictMono energyToPrice :=
  fun _ _ h ↦ div_lt_div_of_pos_right h (by norm_num)
/-- Vector-valued price posterior mean `gpPricePosteriorMean = energyToPrice ∘ μ`. -/
noncomputable def gpPricePosteriorMean (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ energyToPrice (gpPosteriorMean priorMean K hTrain hTest eObs i)
lemma gpPricePosteriorMean_def (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    gpPricePosteriorMean priorMean K hTrain hTest eObs =
      fun i ↦ energyToPrice (gpPosteriorMean priorMean K hTrain hTest eObs i) := by rfl
@[simp, grind =] lemma gpPricePosteriorMean_apply (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {m n : ℕ} (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) (i : Fin n) :
    gpPricePosteriorMean priorMean K hTrain hTest eObs i =
      energyToPrice (gpPosteriorMean priorMean K hTrain hTest eObs i) := by rfl
/-- Scaled price posterior covariance matrix `(1 / 80000)^2 • Σ`. -/
noncomputable def gpPricePosteriorCov (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 80000 : ℝ) ^ 2 • gpPosteriorCov K hTrain hTest
lemma gpPricePosteriorCov_def (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) :
    gpPricePosteriorCov K hTrain hTest =
      (1 / 80000 : ℝ) ^ 2 • gpPosteriorCov K hTrain hTest := by rfl
@[simp, grind =] lemma gpPricePosteriorCov_apply (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (i j : Fin n) :
    gpPricePosteriorCov K hTrain hTest i j =
      (1 / 80000 : ℝ) ^ 2 * gpPosteriorCov K hTrain hTest i j := by rfl
/-- Scaling preserves positive semidefiniteness of `gpPricePosteriorCov`. -/
theorem posSemidef_gpPricePosteriorCov {K : ℝ → ℝ → ℝ} {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hCov : (gpPosteriorCov K hTrain hTest).PosSemidef) :
    (gpPricePosteriorCov K hTrain hTest).PosSemidef := hCov.smul (by positivity)
/-- Multivariate Gaussian price posterior law `gpPricePosteriorLaw`. -/
noncomputable def gpPricePosteriorLaw (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (gpPricePosteriorMean priorMean K hTrain hTest eObs))
    (gpPricePosteriorCov K hTrain hTest)
lemma gpPricePosteriorLaw_def (priorMean : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {m n : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin n → ℝ) (eObs : Fin m → ℝ) :
    gpPricePosteriorLaw priorMean K hTrain hTest eObs =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (gpPricePosteriorMean priorMean K hTrain hTest eObs))
        (gpPricePosteriorCov K hTrain hTest) := by rfl
/-- Pushing forward the energy GP posterior law by `x ↦ (1 / 80000) • x` yields
`gpPricePosteriorLaw`. -/
theorem map_energyToPrice_gpPosteriorLaw (priorMean : ℝ → ℝ) {K : ℝ → ℝ → ℝ} {m n : ℕ}
    {hTrain : Fin m → ℝ} {hTest : Fin n → ℝ}
    (hCov : (gpPosteriorCov K hTrain hTest).PosSemidef) (eObs : Fin m → ℝ) :
    (gpPosteriorLaw priorMean K hTrain hTest eObs).map
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 80000 : ℝ) • x) =
      gpPricePosteriorLaw priorMean K hTrain hTest eObs := by
  let c : ℝ := 1 / 80000
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  change (gpPosteriorLaw priorMean K hTrain hTest eObs).map L =
    gpPricePosteriorLaw priorMean K hTrain hTest eObs
  have _ : ProbabilityTheory.IsGaussian
      ((gpPosteriorLaw priorMean K hTrain hTest eObs).map L) := ProbabilityTheory.isGaussian_map L
  have _ : ProbabilityTheory.IsGaussian
      (gpPricePosteriorLaw priorMean K hTrain hTest eObs) := by
    rw [gpPricePosteriorLaw_def]; infer_instance
  refine ProbabilityTheory.IsGaussian.ext ?_ ?_
  · change ∫ x, x ∂((gpPosteriorLaw priorMean K hTrain hTest eObs).map L) =
      ∫ x, x ∂(gpPricePosteriorLaw priorMean K hTrain hTest eObs)
    rw [L.integral_id_map ProbabilityTheory.IsGaussian.integrable_id,
      integral_id_gpPosteriorLaw, gpPricePosteriorLaw_def,
      ProbabilityTheory.integral_id_multivariateGaussian]
    ext i; simp [L, c, energyToPrice_def, div_eq_mul_inv, mul_comm]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ProbabilityTheory.covarianceBilin_apply_eq_cov,
      ProbabilityTheory.covariance_map, gpPricePosteriorLaw_def,
      ProbabilityTheory.covarianceBilin_multivariateGaussian (posSemidef_gpPricePosteriorCov hCov)]
    · have hcoord (k : Fin n) :
          (fun u : EuclideanSpace ℝ (Fin n) ↦
              ⟪((EuclideanSpace.basisFun (Fin n) ℝ).toBasis k), u⟫) ∘ L =
            fun u : EuclideanSpace ℝ (Fin n) ↦ c * u k := by
        ext u; simp [L, PiLp.inner_apply]
      simp only [hcoord, ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right,
        covariance_eval_gpPosteriorLaw priorMean hCov eObs i j]
      simp [c, dotProduct, Matrix.mulVec]; ring
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact ProbabilityTheory.IsGaussian.memLp_two_id
/-- Rectangular Vandermonde design matrix of degree `deg` at points `hTest : Fin n → ℝ`. -/
noncomputable def polyVandermonde {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ) :
    Matrix (Fin n) (Fin (deg + 1)) ℝ := Matrix.of fun i k ↦ (hTest i) ^ k.val
lemma polyVandermonde_def {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ) :
    polyVandermonde deg hTest = Matrix.of fun i k ↦ (hTest i) ^ k.val := by rfl
@[simp, grind =] lemma polyVandermonde_apply {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (i : Fin n) (k : Fin (deg + 1)) :
    polyVandermonde deg hTest i k = (hTest i) ^ k.val := by rfl
/-- When `n = deg + 1`, `polyVandermonde` coincides with `Matrix.vandermonde`. -/
theorem polyVandermonde_square_eq_vandermonde (deg : ℕ) (hTest : Fin (deg + 1) → ℝ) :
    polyVandermonde deg hTest = Matrix.vandermonde hTest := by ext i k; simp
/-- Evaluates a coefficient vector `coeffs : Fin (deg + 1) → ℝ` as a polynomial at `x : ℝ`. -/
noncomputable def evalPolyCoeffs {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (deg + 1), coeffs k * x ^ k.val
lemma evalPolyCoeffs_def {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ) (x : ℝ) :
    evalPolyCoeffs coeffs x = ∑ k : Fin (deg + 1), coeffs k * x ^ k.val := by rfl
/-- Embeds a coefficient vector `coeffs : Fin (deg + 1) → ℝ` as a Mathlib `Polynomial ℝ`. -/
noncomputable def coeffsToPolynomial {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (deg + 1), Polynomial.C (coeffs k) * Polynomial.X ^ k.val
lemma coeffsToPolynomial_def {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ) :
    coeffsToPolynomial coeffs =
      ∑ k : Fin (deg + 1), Polynomial.C (coeffs k) * Polynomial.X ^ k.val := by rfl
/-- Evaluating `coeffsToPolynomial coeffs` agrees with `evalPolyCoeffs coeffs`. -/
@[simp, grind =] theorem eval_coeffsToPolynomial {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ)
    (x : ℝ) : (coeffsToPolynomial coeffs).eval x = evalPolyCoeffs coeffs x := by
  simp [coeffsToPolynomial_def, evalPolyCoeffs_def, Polynomial.eval_finsetSum]
/-- Degree bound `(coeffsToPolynomial coeffs).natDegree ≤ deg`. -/
theorem natDegree_coeffsToPolynomial_le {deg : ℕ} (coeffs : Fin (deg + 1) → ℝ) :
    (coeffsToPolynomial coeffs).natDegree ≤ deg := by
  rw [coeffsToPolynomial_def]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le k.val).trans (Nat.lt_succ_iff.mp k.isLt))
/-- `polyVandermonde deg hTest *ᵥ coeffs` evaluates the polynomial at each `hTest i`. -/
@[simp, grind =] theorem polyVandermonde_mulVec {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (coeffs : Fin (deg + 1) → ℝ) (i : Fin n) :
    (polyVandermonde deg hTest *ᵥ coeffs) i = evalPolyCoeffs coeffs (hTest i) := by
  simp only [Matrix.mulVec, dotProduct, polyVandermonde_apply, evalPolyCoeffs_def]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
/-- Squared Euclidean residual `‖V *ᵥ coeffs - y‖^2` for polynomial least-squares fitting. -/
noncomputable def polyLeastSquaresResidual {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (y : Fin n → ℝ) (coeffs : Fin (deg + 1) → ℝ) : ℝ :=
  (polyVandermonde deg hTest *ᵥ coeffs - y) ⬝ᵥ (polyVandermonde deg hTest *ᵥ coeffs - y)
lemma polyLeastSquaresResidual_def {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (y : Fin n → ℝ) (coeffs : Fin (deg + 1) → ℝ) :
    polyLeastSquaresResidual deg hTest y coeffs =
      (polyVandermonde deg hTest *ᵥ coeffs - y) ⬝ᵥ (polyVandermonde deg hTest *ᵥ coeffs - y) :=by
  rfl
/-- Nonnegativity of `polyLeastSquaresResidual`. -/
theorem polyLeastSquaresResidual_nonneg {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (y : Fin n → ℝ) (coeffs : Fin (deg + 1) → ℝ) :
    0 ≤ polyLeastSquaresResidual deg hTest y coeffs := dotProduct_self_star_nonneg _
/-- Pythagorean decomposition of the least-squares residual at any normal-equation solution. -/
theorem polyLeastSquaresResidual_eq_add_of_normal {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ)
    (y : Fin n → ℝ) {cHat : Fin (deg + 1) → ℝ}
    (hnorm : ((polyVandermonde deg hTest)ᵀ * polyVandermonde deg hTest) *ᵥ cHat =
      (polyVandermonde deg hTest)ᵀ *ᵥ y)
    (coeffs : Fin (deg + 1) → ℝ) :
    polyLeastSquaresResidual deg hTest y coeffs =
      polyLeastSquaresResidual deg hTest y cHat +
        (polyVandermonde deg hTest *ᵥ (coeffs - cHat)) ⬝ᵥ
          (polyVandermonde deg hTest *ᵥ (coeffs - cHat)) := by
  let V := polyVandermonde deg hTest
  let r := V *ᵥ cHat - y
  let δ := coeffs - cHat
  have hsplit : V *ᵥ coeffs - y = r + V *ᵥ δ := by simp only [r, δ, Matrix.mulVec_sub]; abel
  have horth : (V *ᵥ δ) ⬝ᵥ r = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    have hVr : Vᵀ *ᵥ r = 0 := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
    simp [hVr]
  have horth' : r ⬝ᵥ (V *ᵥ δ) = 0 := by rw [dotProduct_comm, horth]
  rw [polyLeastSquaresResidual_def, hsplit, dotProduct_add, add_dotProduct, add_dotProduct,
    horth, horth', ← polyLeastSquaresResidual_def]; ring
/-- Global optimality characterization (`iff`) of the normal equations `(Vᵀ V) cHat = Vᵀ y`. -/
theorem polyLeastSquares_normal_iff {n : ℕ} (deg : ℕ) (hTest : Fin n → ℝ) (y : Fin n → ℝ)
    (cHat : Fin (deg + 1) → ℝ) :
    ((polyVandermonde deg hTest)ᵀ * polyVandermonde deg hTest) *ᵥ cHat =
        (polyVandermonde deg hTest)ᵀ *ᵥ y ↔
      ∀ coeffs : Fin (deg + 1) → ℝ,
        polyLeastSquaresResidual deg hTest y cHat ≤
          polyLeastSquaresResidual deg hTest y coeffs := by
  let V := polyVandermonde deg hTest
  refine ⟨fun hnorm coeffs ↦ ?_, fun hmin ↦ ?_⟩
  · rw [polyLeastSquaresResidual_eq_add_of_normal deg hTest y hnorm coeffs]
    have hnn : 0 ≤ (polyVandermonde deg hTest *ᵥ (coeffs - cHat)) ⬝ᵥ
        (polyVandermonde deg hTest *ᵥ (coeffs - cHat)) := by
      simpa using dotProduct_self_star_nonneg (polyVandermonde deg hTest *ᵥ (coeffs - cHat))
    linarith
  · let g : Fin (deg + 1) → ℝ := Vᵀ *ᵥ (V *ᵥ cHat - y)
    have hquad (t : ℝ) : 0 ≤ 2 * t * (g ⬝ᵥ g) + t ^ 2 * ((V *ᵥ g) ⬝ᵥ (V *ᵥ g)) := by
      have hle := hmin (cHat + t • g)
      have hstep : V *ᵥ (cHat + t • g) - y = (V *ᵥ cHat - y) + t • (V *ᵥ g) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel
      have hdot : (V *ᵥ g) ⬝ᵥ (V *ᵥ cHat - y) = g ⬝ᵥ g := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      have hexp : polyLeastSquaresResidual deg hTest y (cHat + t • g) -
          polyLeastSquaresResidual deg hTest y cHat =
          2 * t * (g ⬝ᵥ g) + t ^ 2 * ((V *ᵥ g) ⬝ᵥ (V *ᵥ g)) := by
        rw [polyLeastSquaresResidual_def, polyLeastSquaresResidual_def, hstep,
          dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, dotProduct_comm (V *ᵥ cHat - y) (V *ᵥ g), hdot]
        simp only [smul_eq_mul]; ring
      linarith
    have hg0 : g ⬝ᵥ g = 0 := by
      by_contra hne
      have hpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne (dotProduct_self_star_nonneg g) (Ne.symm hne)
      let a : ℝ := (V *ᵥ g) ⬝ᵥ (V *ᵥ g)
      have ha : 0 ≤ a := dotProduct_self_star_nonneg _
      have hq := hquad (-(g ⬝ᵥ g) / (a + 1))
      have hneg : 2 * (-(g ⬝ᵥ g) / (a + 1)) * (g ⬝ᵥ g) +
          (-(g ⬝ᵥ g) / (a + 1)) ^ 2 * a < 0 := by
        have hexp : 2 * (-(g ⬝ᵥ g) / (a + 1)) * (g ⬝ᵥ g) +
            (-(g ⬝ᵥ g) / (a + 1)) ^ 2 * a = -(g ⬝ᵥ g) ^ 2 * (a + 2) / (a + 1) ^ 2 := by
          field_simp; ring
        rw [hexp, div_neg_iff]; right
        exact ⟨by nlinarith [sq_pos_of_ne_zero hpos.ne'], sq_pos_of_ne_zero (by linarith)⟩
      linarith
    have hg_vec : g = 0 := by simpa using dotProduct_self_eq_zero.mp hg0
    exact sub_eq_zero.mp (by simpa [g, Matrix.mulVec_sub, Matrix.mulVec_mulVec] using hg_vec)
/-- When `polyVandermonde deg hTest` has injective column action, `Vᵀ * V` is positive definite. -/
theorem posDef_vandermonde_gram {n : ℕ} (deg : ℕ) {hTest : Fin n → ℝ}
    (hV : Function.Injective (polyVandermonde deg hTest).mulVec) :
    ((polyVandermonde deg hTest)ᵀ * polyVandermonde deg hTest).PosDef := by
  simpa using Matrix.PosDef.conjTranspose_mul_self (polyVandermonde deg hTest) hV
/-- Exact degree-`deg` polynomial interpolation when `n = deg + 1` and `hTest` is injective. -/
theorem exists_unique_poly_interp (deg : ℕ) {hTest : Fin (deg + 1) → ℝ}
    (hinj : Function.Injective hTest) (y : Fin (deg + 1) → ℝ) :
    ∃! coeffs : Fin (deg + 1) → ℝ, ∀ i : Fin (deg + 1), evalPolyCoeffs coeffs (hTest i) = y i := by
  have hdet : (Matrix.vandermonde hTest).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  refine ⟨(Matrix.vandermonde hTest)⁻¹ *ᵥ y, ?_, ?_⟩
  · intro i
    have hmul : Matrix.vandermonde hTest *ᵥ ((Matrix.vandermonde hTest)⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]
    have hrow := congrFun hmul i
    rwa [← polyVandermonde_square_eq_vandermonde, polyVandermonde_mulVec] at hrow
  · intro coeffs hc
    have hmul : Matrix.vandermonde hTest *ᵥ coeffs = y := by
      ext i; rw [← polyVandermonde_square_eq_vandermonde, polyVandermonde_mulVec, hc i]
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet.isUnit] using
      congrArg ((Matrix.vandermonde hTest)⁻¹ *ᵥ ·) hmul
end PriceAndCurveFitting
/-! ### 5. Consumer Models and Non-Vacuity Witness -/
section ConsumerModels
/-- Average consumer objective: evaluates `J` at the GP predicted mean price forecast `μPrice`. -/
def avgConsumerObjective {T : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (μPrice P : Fin T → ℝ) : ℝ := J μPrice P
lemma avgConsumerObjective_def {T : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (μPrice P : Fin T → ℝ) : avgConsumerObjective J μPrice P = J μPrice P := by rfl
/-- Pre-selected worst-case sample objective: evaluates `J` at a chosen forecast `samples sStar`. -/
def selectedSampleObjective {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (sStar : Fin (ns + 1)) (P : Fin T → ℝ) : ℝ :=
  J (samples sStar) P
lemma selectedSampleObjective_def {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (sStar : Fin (ns + 1)) (P : Fin T → ℝ) :
    selectedSampleObjective J samples sStar P = J (samples sStar) P := by rfl
/-- Risk-averse minimax consumer objective over `ns + 1` sampled price forecasts. -/
noncomputable def riskAverseObjective {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ J (samples s) P)
lemma riskAverseObjective_def {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseObjective J samples P =
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ J (samples s) P) := by rfl
/-- Every sampled scenario objective is bounded above by `riskAverseObjective`. -/
theorem le_riskAverseObjective {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) (s : Fin (ns + 1)) :
    J (samples s) P ≤ riskAverseObjective J samples P :=
  Finset.le_sup' (fun s ↦ J (samples s) P) (Finset.mem_univ s)
/-- Pre-selected single-sample objective is bounded above by minimax `riskAverseObjective`. -/
theorem selectedSampleObjective_le_riskAverseObjective {T ns : ℕ}
    (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ) (samples : Fin (ns + 1) → Fin T → ℝ)
    (sStar : Fin (ns + 1)) (P : Fin T → ℝ) :
    selectedSampleObjective J samples sStar P ≤ riskAverseObjective J samples P :=
  le_riskAverseObjective J samples P sStar
/-- Existence of a sample index realizing the worst-case risk-averse objective. -/
theorem exists_riskAverseObjective_eq {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    ∃ s : Fin (ns + 1), riskAverseObjective J samples P = J (samples s) P :=
  let ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ J (samples s) P)
  ⟨s, hs⟩
/-- Canonical smallest sample index achieving `riskAverseObjective`. -/
noncomputable def worstCaseSampleIdx {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) : Fin (ns + 1) :=
  let S : Finset (Fin (ns + 1)) :=
    Finset.univ.filter (fun s ↦ J (samples s) P = riskAverseObjective J samples P)
  have hS : S.Nonempty := let ⟨s, hs⟩ := exists_riskAverseObjective_eq J samples P
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
  S.min' hS
/-- The canonical `worstCaseSampleIdx` achieves `riskAverseObjective`. -/
theorem worstCaseSampleIdx_spec {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseObjective J samples P = J (samples (worstCaseSampleIdx J samples P)) P := by
  symm
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (by
    obtain ⟨s, hs⟩ := exists_riskAverseObjective_eq J samples P
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩))).2
/-- `worstCaseSampleIdx` is the least index achieving the worst-case objective. -/
theorem worstCaseSampleIdx_le {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) {s : Fin (ns + 1)}
    (hs : J (samples s) P = riskAverseObjective J samples P) :
    worstCaseSampleIdx J samples P ≤ s :=
  Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
/-- Risk-averse worst-case objective preserves convexity on `S`. -/
theorem convexOn_riskAverseObjective {T ns : ℕ} {J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ}
    {samples : Fin (ns + 1) → Fin T → ℝ} {S : Set (Fin T → ℝ)} (hS : Convex ℝ S)
    (hJ : ∀ s : Fin (ns + 1), ConvexOn ℝ S (fun P ↦ J (samples s) P)) :
    ConvexOn ℝ S (fun P ↦ riskAverseObjective J samples P) := by
  refine ⟨hS, fun P₁ hP₁ P₂ hP₂ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [riskAverseObjective_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  calc J (samples s) (a • P₁ + b • P₂)
      ≤ a • J (samples s) P₁ + b • J (samples s) P₂ := (hJ s).2 hP₁ hP₂ ha hb hab
    _ ≤ a • riskAverseObjective J samples P₁ + b • riskAverseObjective J samples P₂ := by
        gcongr <;> exact le_riskAverseObjective J samples _ s
/-- Enlarging the sample ensemble cannot decrease the worst-case risk-averse objective. -/
theorem riskAverseObjective_le_of_map {T ns₁ ns₂ : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples₁ : Fin (ns₁ + 1) → Fin T → ℝ) (samples₂ : Fin (ns₂ + 1) → Fin T → ℝ)
    (ι : Fin (ns₁ + 1) → Fin (ns₂ + 1)) (hmap : ∀ s, samples₂ (ι s) = samples₁ s)
    (P : Fin T → ℝ) :
    riskAverseObjective J samples₁ P ≤ riskAverseObjective J samples₂ P := by
  rw [riskAverseObjective_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  rw [← hmap s]; exact le_riskAverseObjective J samples₂ P (ι s)
/-- Appending an additional forecast sample cannot decrease `riskAverseObjective`. -/
theorem riskAverseObjective_le_snoc {T ns : ℕ} (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (extra : Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseObjective J samples P ≤ riskAverseObjective J (Fin.snoc samples extra) P :=
  riskAverseObjective_le_of_map J samples (Fin.snoc samples extra) Fin.castSucc
    (fun s ↦ by simp) P
/-- When `μPrice` appears in `samples`, `avgConsumerObjective ≤ riskAverseObjective`. -/
theorem avgConsumerObjective_le_riskAverseObjective {T ns : ℕ}
    (J : (Fin T → ℝ) → (Fin T → ℝ) → ℝ) (μPrice : Fin T → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ) (hmem : ∃ s, samples s = μPrice) (P : Fin T → ℝ) :
    avgConsumerObjective J μPrice P ≤ riskAverseObjective J samples P := by
  obtain ⟨s, hs⟩ := hmem; rw [avgConsumerObjective_def, ← hs]
  exact le_riskAverseObjective J samples P s

end ConsumerModels

section NonVacuityWitness

/-- For valid hyperparameters, the `2 × 2` Gram matrix at distinct points is positive definite. -/
theorem posDef_kernelGramMatrix_two_of_ne {kp : LocallyPeriodicParams}
    (hkp : IsPhysicalKernelParams kp) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁) :
    (kernelGramMatrix kp ![h₀, h₁]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_kernelGramMatrix kp ![h₀, h₁])) fun v hv ↦ ?_
  let a : ℝ := kp.sigma ^ 2; let b : ℝ := locallyPeriodicKernel kp h₀ h₁
  have hb_pos : 0 < b := locallyPeriodicKernel_pos hkp.2.2.2.ne' h₀ h₁
  have hb_lt : b < a := locallyPeriodicKernel_lt_sigma_sq_of_ne hkp.2.2.2.ne' hkp.1.ne' hne
  have hba : locallyPeriodicKernel kp h₁ h₀ = b := locallyPeriodicKernel_symm kp h₁ h₀
  have hquad : star v ⬝ᵥ (kernelGramMatrix kp ![h₀, h₁]) *ᵥ v =
      (a + b) / 2 * (v 0 + v 1) ^ 2 + (a - b) / 2 * (v 0 - v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, kernelGramMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, locallyPeriodicKernel_self, hba]
    change v 0 * (a * v 0 + b * v 1) + v 1 * (b * v 0 + a * v 1) =
      (a + b) / 2 * (v 0 + v 1) ^ 2 + (a - b) / 2 * (v 0 - v 1) ^ 2; ring
  rw [hquad]
  have h1 : 0 ≤ (a + b) / 2 * (v 0 + v 1) ^ 2 := by positivity
  have h2 : 0 ≤ (a - b) / 2 * (v 0 - v 1) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) zero_le_two) (sq_nonneg _)
  have hne01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hv; ext i; fin_cases i <;> simp [hboth.1, hboth.2]
  rcases eq_or_ne (v 0 + v 1) 0 with hsum | hsum
  · have hdiff : v 0 - v 1 ≠ 0 := by
      intro hd; rcases hne01 with h0 | h1' <;> [exact h0 (by linarith); exact h1' (by linarith)]
    have h2pos : 0 < (a - b) / 2 * (v 0 - v 1) ^ 2 :=
      mul_pos (div_pos (by linarith) zero_lt_two) (sq_pos_of_ne_zero hdiff)
    linarith
  · have h1pos : 0 < (a + b) / 2 * (v 0 + v 1) ^ 2 :=
      mul_pos (div_pos (by linarith) zero_lt_two) (sq_pos_of_ne_zero hsum)
    linarith
/-- Positive definiteness of the paper's locally periodic kernel Gram matrix on `![0, 24]`. -/
theorem posDef_kernelGramMatrix_paperKernelParams_zero_twentyFour :
    (kernelGramMatrix paperKernelParams ![0, 24]).PosDef :=
  posDef_kernelGramMatrix_two_of_ne isPhysicalKernelParams_paperKernelParams (by norm_num)
/-- Joint intended-domain non-vacuity witness instantiating `paperKernelParams`. -/
theorem exists_nontrivial_gpForecast_witness :
    ∃ (kp : LocallyPeriodicParams) (hTrain hTest : Fin 2 → ℝ) (eObs : Fin 2 → ℝ),
      IsPhysicalKernelParams kp ∧ (kernelGramMatrix kp hTrain).PosDef ∧
      (gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest).PosSemidef ∧
      gpPosteriorMean (periodicRealPriorMean ![0, 24] eObs) (locallyPeriodicKernel kp)
        hTrain ![0, 24] eObs 0 = eObs 0 ∧
      gpPosteriorCov (locallyPeriodicKernel kp) hTrain ![0, 24] 0 0 = 0 ∧
      0 < gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest 1 1 ∧
      energyToPrice (eObs 1) > energyToPrice (eObs 0) ∧
      (∃ coeffs : Fin 2 → ℝ, ∀ i : Fin 2, evalPolyCoeffs coeffs (hTest i) = eObs i) := by
  let hTrain : Fin 2 → ℝ := ![0, 24]; let hTest : Fin 2 → ℝ := ![0, 12]
  let eObs : Fin 2 → ℝ := ![40000, 60000]
  have hTrainPos : (kernelGramMatrix paperKernelParams hTrain).PosDef :=
    posDef_kernelGramMatrix_paperKernelParams_zero_twentyFour
  have hCovPSD := posSemidef_gpPosteriorCov_locallyPeriodic paperKernelParams hTrainPos hTest
  have hInterp := gpPosteriorMean_eq_obs_of_mem_train (periodicRealPriorMean ![0, 24] eObs)
    hTrainPos ![0, 24] eObs (i := 0) (j := 0) rfl
  have hZeroVar := gpPosteriorCov_eq_zero_of_mem_train hTrainPos ![0, 24] (i₁ := 0) (i₂ := 0)
    (j := 0) rfl
  have hVar12 :
      0 < gpPosteriorCov (locallyPeriodicKernel paperKernelParams) hTrain hTest 1 1 := by
    let K := locallyPeriodicKernel paperKernelParams; let KHH := covMat K hTrain hTrain
    let a : ℝ := 1000000; let b : ℝ := K 0 24; let b12 : ℝ := K 0 12
    have ha : K 0 0 = a := by simp [K, a, locallyPeriodicKernel_self]; norm_num
    have ha24 : K 24 24 = a := by simp [K, a, locallyPeriodicKernel_self]; norm_num
    have hb_pos : 0 < b := locallyPeriodicKernel_pos (by norm_num) 0 24
    have hK240 : K 24 0 = b := locallyPeriodicKernel_symm _ 24 0
    have hK2412 : K 24 12 = b12 := by
      simp only [K, b12, locallyPeriodicKernel_def, periodicKernelFactor_def, sqExpKernel_def]
      rw [show |(24 : ℝ) - 12| = |(0 : ℝ) - 12| by norm_num,
        show ((24 : ℝ) - 12) ^ 2 = ((0 : ℝ) - 12) ^ 2 by norm_num]
    have hK12_lt : b12 < 100 := by
      have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        norm_num [Nat.factorial] at hsum; exact hsum
      have hexp10 : (18000 : ℝ) < Real.exp (98 / 9) := by
        have hpow : (8 / 3 : ℝ) ^ 10 ≤ Real.exp 10 := by
          simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) hexp1 10
        linarith [show (18000 : ℝ) < (8 / 3 : ℝ) ^ 10 by norm_num,
          Real.exp_le_exp.mpr (show (10 : ℝ) ≤ 98 / 9 by norm_num)]
      have hsin : Real.sin (Real.pi * (0 - 12) / 24) ^ 2 = 1 := by
        rw [show Real.pi * ((0 : ℝ) - 12) / 24 = -(Real.pi / 2) by ring, Real.sin_neg,
          Real.sin_pi_div_two]; norm_num
      have hper : periodicKernelFactor (3 / 7) 24 0 12 = Real.exp (-98 / 9) := by
        rw [periodicKernelFactor_eq_noAbs, hsin]; congr 1; norm_num
      have hb12_le : b12 ≤ 1000000 * Real.exp (-98 / 9) := by
        rw [show b12 = 1000 ^ 2 * periodicKernelFactor (3 / 7) 24 0 12 * sqExpKernel 24 0 12
          from rfl, hper]
        calc 1000 ^ 2 * Real.exp (-98 / 9) * sqExpKernel 24 0 12
            ≤ 1000 ^ 2 * Real.exp (-98 / 9) * 1 :=
              mul_le_mul_of_nonneg_left (sqExpKernel_le_one _ _ _) (by positivity)
          _ = 1000000 * Real.exp (-98 / 9) := by norm_num
      have hinv_exp : Real.exp (-98 / 9) < 1 / 18000 := by
        rw [show (-98 / 9 : ℝ) = -(98 / 9) by ring, Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) hexp10
      nlinarith
    have hb12_nn : 0 ≤ b12 := locallyPeriodicKernel_nonneg _ 0 12; let ones : Fin 2 → ℝ := fun _ ↦ 1
    have hKHH_ones : KHH *ᵥ ones = (a + b) • ones := by
      ext j; fin_cases j
      · simp [KHH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ones, hTrain, ha, b]
      · simp [KHH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ones, hTrain, ha24, hK240, add_comm]
    have hKHH_inv_ones : KHH⁻¹ *ᵥ ones = (a + b)⁻¹ • ones := by
      have hab_ne : a + b ≠ 0 := by linarith [show (0 : ℝ) < a by norm_num]
      calc KHH⁻¹ *ᵥ ones = KHH⁻¹ *ᵥ ((a + b)⁻¹ • ((a + b) • ones)) := by
            rw [smul_smul, inv_mul_cancel₀ hab_ne, one_smul]
        _ = (a + b)⁻¹ • (KHH⁻¹ *ᵥ (KHH *ᵥ ones)) := by rw [← hKHH_ones, Matrix.mulVec_smul]
        _ = (a + b)⁻¹ • ones := by
            change (a + b)⁻¹ • ((kernelGramMatrix paperKernelParams hTrain)⁻¹ *ᵥ
              (kernelGramMatrix paperKernelParams hTrain *ᵥ ones)) = _
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hTrainPos.det_pos.ne'.isUnit, Matrix.one_mulVec]
    have hcol : (covMat K hTrain hTest).col 1 = b12 • ones := by
      ext j; fin_cases j <;> simp [hTrain, hTest, ones, b12, hK2412]
    have hrow : (covMat K hTest hTrain) 1 = b12 • ones := by
      ext j; fin_cases j
      · change K 12 0 = b12 * 1
        rw [mul_one, show K 12 0 = K 0 12 from locallyPeriodicKernel_symm paperKernelParams 12 0]
      · change K 12 24 = b12 * 1
        rw [mul_one, show K 12 24 = K 24 12 from locallyPeriodicKernel_symm paperKernelParams 12 24,
          hK2412]
    have hprod : (covMat K hTest hTrain * KHH⁻¹ * covMat K hTrain hTest) 1 1 =
        2 * b12 ^ 2 / (a + b) := by
      calc (covMat K hTest hTrain * KHH⁻¹ * covMat K hTrain hTest) 1 1
          = (covMat K hTest hTrain) 1 ⬝ᵥ (KHH⁻¹ *ᵥ (covMat K hTrain hTest).col 1) := by
            simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.col_apply]; ring
        _ = (b12 • ones) ⬝ᵥ (KHH⁻¹ *ᵥ (b12 • ones)) := by rw [hrow, hcol]
        _ = b12 * b12 * (ones ⬝ᵥ (KHH⁻¹ *ᵥ ones)) := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; simp [smul_eq_mul]; ring
        _ = 2 * b12 ^ 2 / (a + b) := by
            rw [hKHH_inv_ones, dotProduct_smul, show ones ⬝ᵥ ones = 2 by simp [dotProduct, ones]]
            simp only [smul_eq_mul, div_eq_mul_inv]; ring
    have hdiag12 : covMat K hTest hTest 1 1 = a := by
      simp [K, a, locallyPeriodicKernel_self]; norm_num
    rw [gpPosteriorCov_apply, Matrix.sub_apply, hdiag12, hprod, sub_pos]
    exact (div_lt_iff₀ (by linarith [show (0 : ℝ) < a by norm_num])).mpr
      (by nlinarith [show (a : ℝ) = 1000000 from rfl])
  refine ⟨paperKernelParams, hTrain, hTest, eObs, isPhysicalKernelParams_paperKernelParams,
    hTrainPos, hCovPSD, hInterp, hZeroVar, hVar12, by simp [eObs, energyToPrice_def]; norm_num, ?_⟩
  obtain ⟨coeffs, hcoeffs, _⟩ := exists_unique_poly_interp 1 (show Function.Injective hTest by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [hTest] at hab ⊢) eObs
  exact ⟨coeffs, hcoeffs⟩
end NonVacuityWitness
end Papers.arxiv_2205_15440
