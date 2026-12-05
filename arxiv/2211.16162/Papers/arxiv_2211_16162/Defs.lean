module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Core Definitions for Hierarchical Over-the-Air Federated Learning

Core spatial, algorithmic, normalization, power-control, and latency definitions for the
`MultiAirFed` hierarchical federated learning framework over clustered wireless networks.

## Main declarations

* `Papers.«arxiv-2211.16162».annulus2D`, `annulusUniformMeasure`, `annularRadialPDF`,
  `annularRadialMomentFormula`: planar Matérn cluster process with holes (MCP-H) ring domain,
  uniform probability measure on `EuclideanSpace ℝ (Fin 2)`, radial density, and closed-form
  radial power moment.
* `Papers.«arxiv-2211.16162».localLoss`, `totalDatasetSize`, `globalLoss`,
  `globalLoss_eq_sum_sample_loss`: device-level and global distributed empirical risk functions.
* `Papers.«arxiv-2211.16162».intraClusterGradAvg`, `intraClusterStep`, `localDescentIter`,
  `edgeModelAvg`, `totalActiveDevices`, `coreModelAvg`, `coreModelAvg_eq_all_active_avg`:
  two-level `MultiAirFed` learning operators and weighted dataset-size extensions.
* `Papers.«arxiv-2211.16162».onesVec`, `vecEntryMean`, `vecEntryVar`, `vecEntryStd`,
  `normalizeVec`: zero-mean unit-variance entrywise parameter normalization on
  `EuclideanSpace ℝ (Fin d)` and exact affine reconstruction.
* `Papers.«arxiv-2211.16162».uplinkPowerAlloc`, `optimalPowerParam`, `downlinkBeta`,
  `intraOptimalTheta`, `interOptimalTheta`, `computeLatency`, `broadcastLatency`,
  `totalLatency`: truncated channel-inversion power allocation, MMSE receive normalizing
  factors, and end-to-end training latency.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section II.A (eq. 1), Section III
  (`\label{localloss}`, `\label{lossfunction}`, `\label{globalopt}`, `\label{intragrad}`,
  `\label{localcomp}`, `\label{final_local00}`, `\label{final_local01}`, `\label{intergrad}`,
  `\label{globalgrad}`, Algorithm 1), and Section IV (`\label{poweralloc}`,
  `\label{intra_dowlik_norm}`, `\label{beta_def}`, `\label{inter_error_dowlink}`,
  `\label{delay}`). See `README.md#formalization-notes` for downstream stochastic-geometry,
  combinatorial-conditioning, and step-size notes.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory BigOperators Set

/-! ### Planar Annular Cluster Geometry -/

/-- Closed planar ring `{y ∈ ℝ² | r₀ ≤ ‖y‖ ≤ R}` around a cluster center with inner guard-zone
radius `r₀` and outer cluster radius `R`. -/
def annulus2D (r₀ R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R}

theorem annulus2D_def (r₀ R : ℝ) :
    annulus2D r₀ R = {y : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by rfl

@[simp]
theorem mem_annulus2D_iff {r₀ R : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ annulus2D r₀ R ↔ r₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R := by rfl

/-- Measurability of the closed planar ring `annulus2D r₀ R`. -/
theorem measurableSet_annulus2D (r₀ R : ℝ) : MeasurableSet (annulus2D r₀ R) := by
  have hclosed : IsClosed (annulus2D r₀ R) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact hclosed.measurableSet

/-- Normalized Lebesgue measure on the planar ring `annulus2D r₀ R`. -/
noncomputable def annulusUniformMeasure (r₀ R : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (annulus2D r₀ R))⁻¹ • volume.restrict (annulus2D r₀ R)

theorem annulusUniformMeasure_def (r₀ R : ℝ) :
    annulusUniformMeasure r₀ R =
      (volume (annulus2D r₀ R))⁻¹ • volume.restrict (annulus2D r₀ R) := by rfl

@[simp]
theorem annulusUniformMeasure_apply (r₀ R : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    annulusUniformMeasure r₀ R s =
      (volume (annulus2D r₀ R))⁻¹ * volume (s ∩ annulus2D r₀ R) := by
  rw [annulusUniformMeasure_def, smul_apply, Measure.restrict_apply'
    (measurableSet_annulus2D r₀ R), smul_eq_mul]

/-- Radial probability density `2 y / (R² - r₀²)` supported on `[r₀, R]` for an offspring point
uniformly distributed on `annulus2D r₀ R`. -/
noncomputable def annularRadialPDF (r₀ R y : ℝ) : ℝ :=
  if y ∈ Icc r₀ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0

theorem annularRadialPDF_def (r₀ R : ℝ) :
    annularRadialPDF r₀ R = fun y ↦ if y ∈ Icc r₀ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0 := by
  rfl

@[simp]
theorem annularRadialPDF_apply (r₀ R y : ℝ) :
    annularRadialPDF r₀ R y = if y ∈ Icc r₀ R then 2 * y / (R ^ 2 - r₀ ^ 2) else 0 := by rfl

theorem annularRadialPDF_of_mem {r₀ R y : ℝ} (hy : y ∈ Icc r₀ R) :
    annularRadialPDF r₀ R y = 2 * y / (R ^ 2 - r₀ ^ 2) := by
  rw [annularRadialPDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

theorem annularRadialPDF_of_not_mem {r₀ R y : ℝ} (hy : y ∉ Icc r₀ R) :
    annularRadialPDF r₀ R y = 0 := by
  rw [annularRadialPDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

/-- Nonnegativity of `annularRadialPDF r₀ R` when `0 ≤ r₀ ≤ R`. -/
theorem annularRadialPDF_nonneg {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) (y : ℝ) :
    0 ≤ annularRadialPDF r₀ R y := by
  rw [annularRadialPDF_apply]
  split_ifs with hy
  · have hy0 : 0 ≤ y := le_trans hr₀ hy.1
    have hdiff : 0 ≤ R ^ 2 - r₀ ^ 2 := by nlinarith
    exact div_nonneg (by linarith) hdiff
  · exact le_rfl

/-- Closed-form `α`-th radial moment `(2 / (2 + α)) * (R^(α+2) - r₀^(α+2)) / (R² - r₀²)` of an
offspring distance in `annulus2D r₀ R`. -/
noncomputable def annularRadialMomentFormula (r₀ R α : ℝ) : ℝ :=
  2 / (2 + α) * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2))

theorem annularRadialMomentFormula_def (r₀ R : ℝ) :
    annularRadialMomentFormula r₀ R =
      fun α ↦ 2 / (2 + α) * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by rfl

@[simp]
theorem annularRadialMomentFormula_apply (r₀ R α : ℝ) :
    annularRadialMomentFormula r₀ R α =
      2 / (2 + α) * ((R ^ (α + 2) - r₀ ^ (α + 2)) / (R ^ 2 - r₀ ^ 2)) := by rfl

/-- Strict positivity of `annularRadialMomentFormula r₀ R α` when `0 ≤ r₀ < R` and `-2 < α`. -/
theorem annularRadialMomentFormula_pos {r₀ R α : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R)
    (hα : -2 < α) : 0 < annularRadialMomentFormula r₀ R α := by
  rw [annularRadialMomentFormula_apply]
  have h1 : 0 < 2 / (2 + α) := div_pos zero_lt_two (by linarith)
  have h2 : r₀ ^ (α + 2) < R ^ (α + 2) := Real.rpow_lt_rpow hr₀ hrR (by linarith)
  have h3 : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
  exact mul_pos h1 (div_pos (sub_pos.mpr h2) h3)

/-! ### Distributed Empirical Risk and `MultiAirFed` Operators -/

/-- Local empirical loss `(1 / |D|) ∑_{ξ ∈ D} ℓ(w, ξ)` of parameter vector `w` over a finite
device dataset `D`. -/
noncomputable def localLoss {d : ℕ} {Sample : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ) (D : Finset Sample)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (D.card : ℝ)⁻¹ * ∑ ξ ∈ D, ℓ w ξ

theorem localLoss_def {d : ℕ} {Sample : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ) (D : Finset Sample) :
    localLoss ℓ D = fun w ↦ (D.card : ℝ)⁻¹ * ∑ ξ ∈ D, ℓ w ξ := by rfl

@[simp]
theorem localLoss_apply {d : ℕ} {Sample : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ) (D : Finset Sample)
    (w : EuclideanSpace ℝ (Fin d)) :
    localLoss ℓ D w = (D.card : ℝ)⁻¹ * ∑ ξ ∈ D, ℓ w ξ := by rfl

/-- Total sample count `∑_{x ∈ C} ∑_{y ∈ N x} |D_{x,y}|` across collaborating clusters `C`. -/
def totalDatasetSize {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ N x, (D x y).card

@[simp]
theorem totalDatasetSize_apply {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample) :
    totalDatasetSize C N D = ∑ x ∈ C, ∑ y ∈ N x, (D x y).card := by rfl

/-- Global distributed empirical loss weighting each device loss `localLoss ℓ (D x y) w` by its
dataset cardinality `|D_{x,y}|`. -/
noncomputable def globalLoss {d : ℕ} {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample)
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (totalDatasetSize C N D : ℝ)⁻¹ *
    ∑ x ∈ C, ∑ y ∈ N x, ((D x y).card : ℝ) * localLoss ℓ (D x y) w

theorem globalLoss_def {d : ℕ} {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample)
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ) :
    globalLoss C N D ℓ = fun w ↦
      (totalDatasetSize C N D : ℝ)⁻¹ *
        ∑ x ∈ C, ∑ y ∈ N x, ((D x y).card : ℝ) * localLoss ℓ (D x y) w := by rfl

@[simp]
theorem globalLoss_apply {d : ℕ} {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample)
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss C N D ℓ w =
      (totalDatasetSize C N D : ℝ)⁻¹ *
        ∑ x ∈ C, ∑ y ∈ N x, ((D x y).card : ℝ) * localLoss ℓ (D x y) w := by rfl

/-- The dataset-size-weighted global loss equals the normalized sum of sample-wise losses across
all collaborating clusters and devices. -/
theorem globalLoss_eq_sum_sample_loss {d : ℕ} {Cluster Device Sample : Type*}
    (C : Finset Cluster) (N : Cluster → Finset Device)
    (D : Cluster → Device → Finset Sample)
    (ℓ : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss C N D ℓ w =
      (totalDatasetSize C N D : ℝ)⁻¹ *
        ∑ x ∈ C, ∑ y ∈ N x, ∑ ξ ∈ D x y, ℓ w ξ := by
  rw [globalLoss_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [localLoss_apply]
  by_cases hD : (D x y).card = 0
  · simp [Finset.card_eq_zero.mp hD]
  · have hD' : ((D x y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    rw [← mul_assoc, mul_inv_cancel₀ hD', one_mul]

/-- Intra-cluster gradient average `(1 / |A|) ∑_{y ∈ A} g y` over active devices `A`. -/
noncomputable def intraClusterGradAvg {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (g : Device → E) : E :=
  (A.card : ℝ)⁻¹ • ∑ y ∈ A, g y

@[simp]
theorem intraClusterGradAvg_apply {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (g : Device → E) :
    intraClusterGradAvg A g = (A.card : ℝ)⁻¹ • ∑ y ∈ A, g y := by rfl

/-- One gradient descent step `w - μ • g` with step size `μ`. -/
def intraClusterStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (w g : E) : E :=
  w - μ • g

@[simp]
theorem intraClusterStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (w g : E) :
    intraClusterStep μ w g = w - μ • g := by rfl

/-- Multi-step local stochastic gradient descent starting at `w₀` for `j` steps using step-indexed
local gradient evaluations `gLoc : ℕ → E → E`. -/
def localDescentIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (gLoc : ℕ → E → E) (w₀ : E) : ℕ → E
  | 0 => w₀
  | j + 1 => localDescentIter μ gLoc w₀ j - μ • gLoc j (localDescentIter μ gLoc w₀ j)

@[simp]
theorem localDescentIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (gLoc : ℕ → E → E) (w₀ : E) :
    localDescentIter μ gLoc w₀ 0 = w₀ := by rfl

@[simp]
theorem localDescentIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (gLoc : ℕ → E → E) (w₀ : E) (j : ℕ) :
    localDescentIter μ gLoc w₀ (j + 1) =
      localDescentIter μ gLoc w₀ j - μ • gLoc j (localDescentIter μ gLoc w₀ j) := by rfl

/-- Telescoping expansion of `localDescentIter` into `w₀ - μ • ∑_{k < j} gLoc k (w_k)`. -/
theorem localDescentIter_eq_sub_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ : ℝ) (gLoc : ℕ → E → E) (w₀ : E) (j : ℕ) :
    localDescentIter μ gLoc w₀ j =
      w₀ - μ • ∑ k ∈ Finset.range j, gLoc k (localDescentIter μ gLoc w₀ k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [localDescentIter_succ]
    nth_rw 1 [ih]
    rw [Finset.sum_range_succ, smul_add, sub_sub]

/-- Intra-cluster edge model parameter average `(1 / |A|) ∑_{y ∈ A} w y` at an edge server. -/
noncomputable def edgeModelAvg {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (w : Device → E) : E :=
  (A.card : ℝ)⁻¹ • ∑ y ∈ A, w y

@[simp]
theorem edgeModelAvg_apply {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (w : Device → E) :
    edgeModelAvg A w = (A.card : ℝ)⁻¹ • ∑ y ∈ A, w y := by rfl

/-- Total count `∑_{x ∈ C} |A x|` of active devices across collaborating clusters `C`. -/
def totalActiveDevices {Cluster Device : Type*}
    (C : Finset Cluster) (A : Cluster → Finset Device) : ℕ :=
  ∑ x ∈ C, (A x).card

@[simp]
theorem totalActiveDevices_apply {Cluster Device : Type*}
    (C : Finset Cluster) (A : Cluster → Finset Device) :
    totalActiveDevices C A = ∑ x ∈ C, (A x).card := by rfl

/-- Inter-cluster core server model aggregation `(1 / |A|) ∑_{x ∈ C} |A x| • wEdge x`. -/
noncomputable def coreModelAvg {E Cluster Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Finset Cluster) (A : Cluster → Finset Device) (wEdge : Cluster → E) : E :=
  (totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ((A x).card : ℝ) • wEdge x

@[simp]
theorem coreModelAvg_apply {E Cluster Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Finset Cluster) (A : Cluster → Finset Device) (wEdge : Cluster → E) :
    coreModelAvg C A wEdge =
      (totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ((A x).card : ℝ) • wEdge x := by rfl

/-- Core server aggregation of `edgeModelAvg (A x) (w x)` equals the uniform average over all
active devices across collaborating clusters `C`. -/
theorem coreModelAvg_eq_all_active_avg {E Cluster Device : Type*}
    [AddCommMonoid E] [Module ℝ E]
    (C : Finset Cluster) (A : Cluster → Finset Device) (w : Cluster → Device → E) :
    coreModelAvg C A (fun x ↦ edgeModelAvg (A x) (w x)) =
      (totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ∑ y ∈ A x, w x y := by
  rw [coreModelAvg_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [edgeModelAvg_apply]
  by_cases hA : (A x).card = 0
  · simp [Finset.card_eq_zero.mp hA]
  · have hA' : ((A x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
    rw [smul_smul, mul_inv_cancel₀ hA', one_smul]

/-- Dataset-size-weighted intra-cluster aggregation `(∑_{y ∈ A} D y)⁻¹ • ∑_{y ∈ A} D y • v y`. -/
noncomputable def weightedClusterAvg {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (D : Device → ℕ) (v : Device → E) : E :=
  (∑ y ∈ A, (D y : ℝ))⁻¹ • ∑ y ∈ A, (D y : ℝ) • v y

@[simp]
theorem weightedClusterAvg_apply {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) (D : Device → ℕ) (v : Device → E) :
    weightedClusterAvg A D v = (∑ y ∈ A, (D y : ℝ))⁻¹ • ∑ y ∈ A, (D y : ℝ) • v y := by rfl

/-- Under equal nonzero dataset sizes `D y = D₀` across active devices, `weightedClusterAvg`
reduces to `intraClusterGradAvg`. -/
theorem weightedClusterAvg_const {E Device : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset Device) {D₀ : ℕ} (hD₀ : D₀ ≠ 0) (v : Device → E) :
    weightedClusterAvg A (fun _ ↦ D₀) v = intraClusterGradAvg A v := by
  rw [weightedClusterAvg_apply, intraClusterGradAvg_apply, Finset.sum_const, nsmul_eq_mul,
    ← Finset.smul_sum, smul_smul]
  have hD₀' : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀
  have hscalar : ((A.card : ℝ) * (D₀ : ℝ))⁻¹ * (D₀ : ℝ) = (A.card : ℝ)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hD₀', mul_one]
  rw [hscalar]

/-! ### Entrywise Parameter Normalization on `EuclideanSpace ℝ (Fin d)` -/

/-- All-ones vector `(1, ..., 1)` in `EuclideanSpace ℝ (Fin d)`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)

theorem onesVec_def (d : ℕ) :
    onesVec d = WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) := by rfl

@[simp]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- Squared Euclidean norm `‖onesVec d‖ ^ 2 = d`. -/
@[simp]
theorem norm_onesVec_sq (d : ℕ) : ‖onesVec d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Arithmetic mean `(1 / d) ∑_{i=1}^d v(i)` of the entries of `v : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecEntryMean {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, v i

theorem vecEntryMean_def {d : ℕ} :
    vecEntryMean (d := d) = fun v ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, v i := by rfl

theorem vecEntryMean_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecEntryMean v = (d : ℝ)⁻¹ * ∑ i : Fin d, v i := by rfl

/-- Empirical entrywise variance `(1 / d) ∑_{i=1}^d (v(i) - μ(v))²` of `v`. -/
noncomputable def vecEntryVar {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, (v i - vecEntryMean v) ^ 2

theorem vecEntryVar_def {d : ℕ} :
    vecEntryVar (d := d) = fun v ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, (v i - vecEntryMean v) ^ 2 := by rfl

theorem vecEntryVar_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecEntryVar v = (d : ℝ)⁻¹ * ∑ i : Fin d, (v i - vecEntryMean v) ^ 2 := by rfl

/-- Nonnegativity of `vecEntryVar v`. -/
theorem vecEntryVar_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecEntryVar v := by
  rw [vecEntryVar_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical entrywise standard deviation `√(vecEntryVar v)`. -/
noncomputable def vecEntryStd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (vecEntryVar v)

theorem vecEntryStd_def {d : ℕ} :
    vecEntryStd (d := d) = fun v ↦ Real.sqrt (vecEntryVar v) := by rfl

theorem vecEntryStd_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecEntryStd v = Real.sqrt (vecEntryVar v) := by rfl

/-- Nonnegativity of `vecEntryStd v`. -/
theorem vecEntryStd_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecEntryStd v :=
  Real.sqrt_nonneg _

/-- Squaring `vecEntryStd v` recovers `vecEntryVar v`. -/
@[simp]
theorem vecEntryStd_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecEntryStd v ^ 2 = vecEntryVar v :=
  Real.sq_sqrt (vecEntryVar_nonneg v)

/-- Normalized vector `(v - μ(v) • 1) / σ(v)` transmitted over the analog multiple-access
channel. -/
noncomputable def normalizeVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (vecEntryStd v)⁻¹ • (v - vecEntryMean v • onesVec d)

theorem normalizeVec_def {d : ℕ} :
    normalizeVec (d := d) = fun v ↦ (vecEntryStd v)⁻¹ • (v - vecEntryMean v • onesVec d) := by
  rfl

@[simp]
theorem normalizeVec_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    normalizeVec v i = (vecEntryStd v)⁻¹ * (v i - vecEntryMean v) := by
  simp [normalizeVec]

/-- Squared Euclidean norm of the centered vector `v - μ(v) • 1` equals `d * vecEntryVar v`. -/
theorem norm_sub_vecEntryMean_sq {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖v - vecEntryMean v • onesVec d‖ ^ 2 = (d : ℝ) * vecEntryVar v := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [EuclideanSpace.norm_sq_eq, vecEntryVar_apply, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Every normalized vector `normalizeVec v` has zero entrywise empirical mean. -/
@[simp]
theorem vecEntryMean_normalizeVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecEntryMean (normalizeVec v) = 0 := by
  by_cases hd : d = 0
  · subst hd; simp [vecEntryMean]
  · have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [vecEntryMean_apply]
    have hsum : (∑ i : Fin d, normalizeVec v i) =
        (vecEntryStd v)⁻¹ * ∑ i : Fin d, (v i - vecEntryMean v) := by
      simp_rw [normalizeVec_apply, ← Finset.mul_sum]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, vecEntryMean_apply]
    have hcancel : (d : ℝ) * ((d : ℝ)⁻¹ * ∑ i : Fin d, v i) = ∑ i : Fin d, v i := by
      rw [← mul_assoc, mul_inv_cancel₀ hd', one_mul]
    rw [hcancel, sub_self, mul_zero, mul_zero]

/-- When `0 < d` and `vecEntryStd v ≠ 0`, `normalizeVec v` has squared Euclidean norm `d` (unit
average power per entry). -/
theorem norm_normalizeVec_sq {d : ℕ} (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)}
    (hσ : vecEntryStd v ≠ 0) :
    ‖normalizeVec v‖ ^ 2 = (d : ℝ) := by
  rw [normalizeVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    norm_sub_vecEntryMean_sq hd, vecEntryStd_sq]
  have hvar : vecEntryVar v ≠ 0 := by
    intro h0
    apply hσ
    rw [vecEntryStd_apply, h0, Real.sqrt_zero]
  field_simp

/-- When `0 < d` and `vecEntryStd v ≠ 0`, `normalizeVec v` has unit entrywise empirical
variance. -/
theorem vecEntryVar_normalizeVec {d : ℕ} (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)}
    (hσ : vecEntryStd v ≠ 0) :
    vecEntryVar (normalizeVec v) = 1 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 := norm_sub_vecEntryMean_sq hd (normalizeVec v)
  rw [vecEntryMean_normalizeVec, zero_smul, sub_zero, norm_normalizeVec_sq hd hσ] at h1
  exact mul_left_cancel₀ hd' (by linarith)

/-- Exact affine reconstruction `v - μ(v) • 1 = σ(v) • normalizeVec v`, valid unconditionally
for all `v : EuclideanSpace ℝ (Fin d)` (including constant vectors with `σ(v) = 0`). -/
theorem sub_vecEntryMean_smul_onesVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v - vecEntryMean v • onesVec d = vecEntryStd v • normalizeVec v := by
  by_cases hσ : vecEntryStd v = 0
  · have hvar : vecEntryVar v = 0 := by
      have hsq := vecEntryStd_sq v
      rw [hσ, sq, zero_mul] at hsq
      exact hsq.symm
    ext i
    rw [hσ, zero_smul]
    by_cases hd : d = 0
    · exact Fin.elim0 (hd ▸ i)
    · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      rw [vecEntryVar_apply] at hvar
      have hsum : ∑ j : Fin d, (v j - vecEntryMean v) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hvar with hinv | hs
        · exact absurd hinv (inv_ne_zero hdpos.ne')
        · exact hs
      have hterm : (v i - vecEntryMean v) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j - vecEntryMean v))
            (Finset.mem_univ i)).trans hsum.le)
          (sq_nonneg _)
      have hvi : v i - vecEntryMean v = 0 := sq_eq_zero_iff.mp hterm
      simpa using hvi
  · rw [normalizeVec, smul_smul, mul_inv_cancel₀ hσ, one_smul]

/-! ### Truncated Power Allocation, Wireless Constants, and Latency Model -/

/-- Truncated channel-inversion uplink pre-equalizer `√ρ / (‖y‖^(-α/2) * f)` when `th₁ ≤ ‖f‖²`,
and `0` under deep fades `‖f‖² < th₁`. -/
noncomputable def uplinkPowerAlloc (ρ α th₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (f : ℂ) : ℂ :=
  if th₁ ≤ ‖f‖ ^ 2 then (Real.sqrt ρ : ℂ) / (((‖y‖ ^ (-α / 2) : ℝ) : ℂ) * f) else 0

theorem uplinkPowerAlloc_def (ρ α th₁ : ℝ) :
    uplinkPowerAlloc ρ α th₁ = fun y f ↦
      if th₁ ≤ ‖f‖ ^ 2 then (Real.sqrt ρ : ℂ) / (((‖y‖ ^ (-α / 2) : ℝ) : ℂ) * f) else 0 := by
  rfl

@[simp]
theorem uplinkPowerAlloc_apply (ρ α th₁ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (f : ℂ) :
    uplinkPowerAlloc ρ α th₁ y f =
      if th₁ ≤ ‖f‖ ^ 2 then (Real.sqrt ρ : ℂ) / (((‖y‖ ^ (-α / 2) : ℝ) : ℂ) * f) else 0 := by
  rfl

/-- Power-allocation scaling parameter `ρ` selected to saturate maximum average device transmit
power `Pu` under the MCP-H spatial model and truncation threshold `th₁`. -/
noncomputable def optimalPowerParam (r₀ R α th₁ Pu : ℝ) : ℝ :=
  (2 + α) * (R ^ 2 - r₀ ^ 2) /
    (2 * Real.expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2))) * Pu

theorem optimalPowerParam_def (r₀ R α th₁ Pu : ℝ) :
    optimalPowerParam r₀ R α th₁ Pu =
      (2 + α) * (R ^ 2 - r₀ ^ 2) /
        (2 * Real.expIntegralE1 th₁ * (R ^ (α + 2) - r₀ ^ (α + 2))) * Pu := by rfl

/-- Downlink interference-plus-noise constant
`β = 2π lamP σd² / ((α - 2) r₀^(α - 2)) + σn² / Pd`. -/
noncomputable def downlinkBeta (lamP σd α r₀ σn Pd : ℝ) : ℝ :=
  2 * Real.pi * lamP * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2)) + σn ^ 2 / Pd

theorem downlinkBeta_def (lamP σd α r₀ σn Pd : ℝ) :
    downlinkBeta lamP σd α r₀ σn Pd =
      2 * Real.pi * lamP * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2)) + σn ^ 2 / Pd := by rfl

@[simp]
theorem downlinkBeta_apply (lamP σd α r₀ σn Pd : ℝ) :
    downlinkBeta lamP σd α r₀ σn Pd =
      2 * Real.pi * lamP * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2)) + σn ^ 2 / Pd := by rfl

/-- MMSE-optimal intra-cluster receive normalizing factor `ϑ_{d,y₀}^o` at a reference device. -/
noncomputable def intraOptimalTheta {Device : Type*} (A : Finset Device) (σg : Device → ℝ)
    (β fGainSq pathGain ρ Ψ : ℝ) : ℝ :=
  (∑ y ∈ A, σg y) / ((1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ))

theorem intraOptimalTheta_def {Device : Type*} (A : Finset Device) (σg : Device → ℝ)
    (β fGainSq pathGain ρ Ψ : ℝ) :
    intraOptimalTheta A σg β fGainSq pathGain ρ Ψ =
      (∑ y ∈ A, σg y) / ((1 + β / (fGainSq * pathGain)) * ((A.card : ℝ) + Ψ / ρ)) := by rfl

/-- MMSE-optimal inter-cluster receive normalizing factor `ϑ_{d,y₀}` at a reference device. -/
noncomputable def interOptimalTheta {Cluster Device : Type*}
    (C : Finset Cluster) (A : Cluster → Finset Device) (σw : Cluster → Device → ℝ)
    (β fGainSq pathGain ρ Ψ : ℝ) : ℝ :=
  (∑ x ∈ C, ∑ y ∈ A x, σw x y) /
    ((1 + β / (fGainSq * pathGain)) *
      ((totalActiveDevices C A : ℝ) + (C.card : ℝ) * Ψ / ρ))

theorem interOptimalTheta_def {Cluster Device : Type*}
    (C : Finset Cluster) (A : Cluster → Finset Device) (σw : Cluster → Device → ℝ)
    (β fGainSq pathGain ρ Ψ : ℝ) :
    interOptimalTheta C A σw β fGainSq pathGain ρ Ψ =
      (∑ x ∈ C, ∑ y ∈ A x, σw x y) /
        ((1 + β / (fGainSq * pathGain)) *
          ((totalActiveDevices C A : ℝ) + (C.card : ℝ) * Ψ / ρ)) := by rfl

/-- Local per-step device computation latency `t_CM = c * Nb / f`. -/
noncomputable def computeLatency (c Nb f : ℝ) : ℝ :=
  c * Nb / f

@[simp]
theorem computeLatency_apply (c Nb f : ℝ) : computeLatency c Nb f = c * Nb / f := by rfl

/-- Analog broadcast or over-the-air uplink slot duration `t_BC = d / W` for `d` parameters over
bandwidth `W`. -/
noncomputable def broadcastLatency (d : ℕ) (W : ℝ) : ℝ :=
  (d : ℝ) / W

@[simp]
theorem broadcastLatency_apply (d : ℕ) (W : ℝ) : broadcastLatency d W = (d : ℝ) / W := by rfl

/-- Total latency `T * (tBH + 2 tBC + γ tCM + τ (tCM + 2 tBC))` to complete `T` global rounds of
`MultiAirFed`. -/
def totalLatency (T τ γ : ℕ) (tBH tBC tCM : ℝ) : ℝ :=
  (T : ℝ) * (tBH + 2 * tBC + (γ : ℝ) * tCM + (τ : ℝ) * (tCM + 2 * tBC))

theorem totalLatency_def (T τ γ : ℕ) (tBH tBC tCM : ℝ) :
    totalLatency T τ γ tBH tBC tCM =
      (T : ℝ) * (tBH + 2 * tBC + (γ : ℝ) * tCM + (τ : ℝ) * (tCM + 2 * tBC)) := by rfl

@[simp]
theorem totalLatency_apply (T τ γ : ℕ) (tBH tBC tCM : ℝ) :
    totalLatency T τ γ tBH tBC tCM =
      (T : ℝ) * (tBH + 2 * tBC + (γ : ℝ) * tCM + (τ : ℝ) * (tCM + 2 * tBC)) := by rfl

/-- Total latency scales additively across global round counts `T₁ + T₂` and depends neither on
the number of clusters `C` nor on the per-cluster device count `M`. -/
theorem totalLatency_add_rounds (T₁ T₂ τ γ : ℕ) (tBH tBC tCM : ℝ) :
    totalLatency (T₁ + T₂) τ γ tBH tBC tCM =
      totalLatency T₁ τ γ tBH tBC tCM + totalLatency T₂ τ γ tBH tBC tCM := by
  simp [Nat.cast_add, add_mul]

/-- Monotonicity of `totalLatency` in the intra-cluster iteration count `τ` under nonnegative
computation and broadcast latencies. -/
theorem totalLatency_mono_tau (T : ℕ) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) (γ : ℕ)
    {tBH tBC tCM : ℝ} (htBC : 0 ≤ tBC) (htCM : 0 ≤ tCM) :
    totalLatency T τ₁ γ tBH tBC tCM ≤ totalLatency T τ₂ γ tBH tBC tCM := by
  rw [totalLatency_apply, totalLatency_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
  have hcast : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := Nat.cast_le.mpr hτ
  have hstep : 0 ≤ tCM + 2 * tBC := by linarith
  nlinarith

end Papers.arxiv_2211_16162
