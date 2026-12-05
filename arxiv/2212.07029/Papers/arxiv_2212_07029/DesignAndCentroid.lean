module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v1), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2212_07029.GeneralModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power Synchronisation Feedback, Bayesian–NOLH Stratification, and Circular Phase Centroids

This module formalizes the power-law synchronisation modulation $p(x) = x^n$, the normalized
Bayesian–NOLH uniform-stratification objective $f_m(\mathbf{y})$, and the circular phase winding
number, nearest-$2\pi$ sequential unwrapping, running circular centroid recurrence, and circular
centroid algorithm step under standard Lean axioms.

## Main declarations

* **Power synchronisation feedback and Bayesian–NOLH stratification**:
  `powerFeedback`, `powerFeedback_def`, `powerFeedback_two_lt_one`, `powerFeedback_anti_on_Icc`,
  `powerFeedback_subsetOrderParam_mem_Icc`, `stratificationFitness`, `maxStratificationFitness`,
  `bayesianStratificationObj`, `maxStratificationFitness_pos`, `bayesianStratificationObj_mem_Icc`,
  `exists_bayesianStratificationObj_eq_one`, and `bayesianStratificationObj_uniform_gt_iff`.
* **Circular phase winding number and sequential running centroid**:
  `cyclicPhaseStep`, `sum_cyclicPhaseStep`, `wrappedPhaseStep`, `principalPhaseStep`,
  `principalPhaseStep_mem_Ico`, `phaseWindingNumber`, `principalWindingNumber`,
  `phaseWindingNumber_eq_intCast`, `principalWindingNumber_eq_intCast`,
  `phaseWindingNumber_eq_neg_principalWindingNumber`, `phaseWindingNumber_eq_zero_of_abs_lt_pi`,
  `nearestTwoPiShift`, `add_nearestTwoPiShift_eq_principalPhaseStep`,
  `abs_add_nearestTwoPiShift_le_pi`, `abs_add_nearestTwoPiShift_le`, `runningCircularCentroid`,
  `sequentialUnwrap`, `abs_sequentialUnwrap_last_sub_le_pi`, `sequentialUnwrap_congr_two_pi`,
  `subsetOrderParam_sequentialUnwrap`, `runningCircularCentroid_eq_finsetPhaseCentroid`,
  `algCentroidUnwrap`, `algCentroidUnwrap_eq_nearestTwoPiShift`, and
  `boundary_straddling_centroid_witness`.

## Source correspondence

* `main.tex` (arXiv:2212.07029v1):
  * Section 6 (power feedback $p(x) = x^n$) and Section 6.1, `\eqref{eq:objectivefunction}` and
    display `(6.2)` (`\label{alg:hybrid}`): `powerFeedback`, `stratificationFitness`,
    `maxStratificationFitness`, `bayesianStratificationObj`.
* `supplement.tex` (arXiv:2212.07029v1):
  * Section 2.2 (`\label{app:centroids}`), `\eqref{eq:winding}`, running centroid recurrence, and
    Algorithm `\label{alg:centroid}`: `cyclicPhaseStep`, `wrappedPhaseStep`, `principalPhaseStep`,
    `phaseWindingNumber`, `principalWindingNumber`, `nearestTwoPiShift`, `sequentialUnwrap`,
    `runningCircularCentroid`, `algCentroidUnwrap`, `algCentroidUnwrap_eq_nearestTwoPiShift`,
    `boundary_straddling_centroid_witness`.

## Formalization notes

None. (In `supplement.tex` `\eqref{eq:winding}`, subtracting $2\pi$ for $\Delta\theta_i < -\pi$ and
adding $2\pi$ for $\Delta\theta_i > \pi$ yields the opposite sign convention to the principal-value
winding number, proven explicitly in `phaseWindingNumber_eq_neg_principalWindingNumber`.)
-/

public section

namespace Papers.arxiv_2212_07029

/-! ### 1. Power Synchronisation Feedback and Bayesian–NOLH Stratification Objective -/

/-- Power-law synchronisation feedback $p_n(x) = x^n$ modulating logistic recruitment and
tactical initiative via $\mathcal{O}_{S_i}^n$ and $\mathcal{O}_{T_i}^n$. -/
def powerFeedback (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n

/-- Definitional unfolding of `powerFeedback`. -/
theorem powerFeedback_def (n : ℕ) (x : ℝ) :
    powerFeedback n x = x ^ n := by rfl

@[simp, grind =]
theorem powerFeedback_one (x : ℝ) :
    powerFeedback 1 x = x :=
  pow_one x

@[simp]
theorem powerFeedback_zero_right {n : ℕ} (hn : 1 ≤ n) :
    powerFeedback n 0 = 0 :=
  zero_pow (Nat.pos_iff_ne_zero.mp hn)

@[simp, grind =]
theorem powerFeedback_one_right (n : ℕ) :
    powerFeedback n 1 = 1 :=
  one_pow n

/-- Quadratic synchronisation feedback $p_2(x) = x^2$ remains strictly positive and strictly below
linear feedback $p_1(x) = x$ across all partially synchronised states $x \in (0, 1)$. -/
theorem powerFeedback_two_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < powerFeedback 2 x ∧ powerFeedback 2 x < powerFeedback 1 x := by
  rcases hx with ⟨hx0, hx1⟩
  unfold powerFeedback
  exact ⟨sq_pos_of_pos hx0, by nlinarith⟩

/-- Power feedback $p_n(x) = x^n$ is antitone in the exponent $n$ for every $x \in [0, 1]$. -/
theorem powerFeedback_anti_on_Icc {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    powerFeedback n x ≤ powerFeedback m x :=
  pow_le_pow_of_le_one hx.1 hx.2 hmn

/-- Applying power feedback $p_n$ to any sub-population Kuramoto order parameter preserves bounds
in $[0, 1]$. -/
theorem powerFeedback_subsetOrderParam_mem_Icc {V : Type*} (n : ℕ)
    (S : Finset V) (θ : V → ℝ) :
    powerFeedback n (subsetOrderParam S θ) ∈ Set.Icc 0 1 := by
  have hO := subsetOrderParam_mem_Icc S θ
  exact ⟨pow_nonneg hO.1 n, pow_le_one₀ hO.1 hO.2⟩

/-- Unnormalized Bayesian–NOLH stratification fitness $F(y) = d(y)^2 / \hat{g}_h(y)$ comparing
desired basin-value density $d$ against kernel density estimate $\hat{g}_h$. -/
noncomputable def stratificationFitness (d gHat : ℝ → ℝ) (y : ℝ) : ℝ :=
  (d y) ^ 2 / gHat y

/-- Maximum stratification fitness $\max_{k \in \iota} F(y_k)$ across a nonempty finite sample
$\mathbf{y} : \iota \to \mathbb{R}$. -/
noncomputable def maxStratificationFitness {ι : Type*} [Fintype ι] [Nonempty ι]
    (d gHat : ℝ → ℝ) (y : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ stratificationFitness d gHat (y k))

/-- Normalized Bayesian–NOLH acquisition objective
$f_m(\mathbf{y}) = F(y_m) / \max_{k \in \iota} F(y_k)$. -/
noncomputable def bayesianStratificationObj {ι : Type*} [Fintype ι] [Nonempty ι]
    (d gHat : ℝ → ℝ) (y : ι → ℝ) (m : ι) : ℝ :=
  stratificationFitness d gHat (y m) / maxStratificationFitness d gHat y

/-- Definitional unfolding of `stratificationFitness`. -/
theorem stratificationFitness_def (d gHat : ℝ → ℝ) (y : ℝ) :
    stratificationFitness d gHat y = (d y) ^ 2 / gHat y := by rfl

/-- Definitional unfolding of `maxStratificationFitness`. -/
theorem maxStratificationFitness_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (d gHat : ℝ → ℝ) (y : ι → ℝ) :
    maxStratificationFitness d gHat y =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ stratificationFitness d gHat (y k)) := by rfl

/-- Definitional unfolding of `bayesianStratificationObj`. -/
theorem bayesianStratificationObj_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (d gHat : ℝ → ℝ) (y : ι → ℝ) (m : ι) :
    bayesianStratificationObj d gHat y m =
      stratificationFitness d gHat (y m) / maxStratificationFitness d gHat y := by rfl

/-- When the kernel density estimate is strictly positive on all samples and the target density is
nonzero on at least one sample, `maxStratificationFitness` is strictly positive. -/
theorem maxStratificationFitness_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {d gHat : ℝ → ℝ} {y : ι → ℝ}
    (hg : ∀ k : ι, 0 < gHat (y k)) (hd : ∃ k : ι, d (y k) ≠ 0) :
    0 < maxStratificationFitness d gHat y := by
  rcases hd with ⟨k₀, hk₀⟩
  have hpos : 0 < stratificationFitness d gHat (y k₀) :=
    div_pos (sq_pos_of_ne_zero hk₀) (hg k₀)
  exact lt_of_lt_of_le hpos (Finset.le_sup' (fun k ↦ stratificationFitness d gHat (y k))
    (Finset.mem_univ k₀))

/-- Every normalized Bayesian–NOLH stratification objective value lies in $[0, 1]$ when
$\hat{g}_h(y_k) > 0$ for all $k$ and $d(y_k) \neq 0$ for at least one $k$. -/
theorem bayesianStratificationObj_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    {d gHat : ℝ → ℝ} {y : ι → ℝ}
    (hg : ∀ k : ι, 0 < gHat (y k)) (hd : ∃ k : ι, d (y k) ≠ 0) (m : ι) :
    bayesianStratificationObj d gHat y m ∈ Set.Icc 0 1 := by
  have hmax : 0 < maxStratificationFitness d gHat y := maxStratificationFitness_pos hg hd
  have hnonneg : 0 ≤ stratificationFitness d gHat (y m) :=
    div_nonneg (sq_nonneg _) (hg m).le
  have hle : stratificationFitness d gHat (y m) ≤ maxStratificationFitness d gHat y :=
    Finset.le_sup' (fun k ↦ stratificationFitness d gHat (y k)) (Finset.mem_univ m)
  exact ⟨div_nonneg hnonneg hmax.le, (div_le_one hmax).mpr hle⟩

/-- At least one sample point attains the normalized maximum objective value
$f_m(\mathbf{y}) = 1$. -/
theorem exists_bayesianStratificationObj_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {d gHat : ℝ → ℝ} {y : ι → ℝ}
    (hg : ∀ k : ι, 0 < gHat (y k)) (hd : ∃ k : ι, d (y k) ≠ 0) :
    ∃ m : ι, bayesianStratificationObj d gHat y m = 1 := by
  have hmax : 0 < maxStratificationFitness d gHat y := maxStratificationFitness_pos hg hd
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ stratificationFitness d gHat (y k))
  refine ⟨m, ?_⟩
  rw [bayesianStratificationObj_def, maxStratificationFitness_def, ← hm]
  exact div_self (by simpa [maxStratificationFitness_def] using hmax.ne')

/-- Under uniform target density $d \equiv 1$ and positive kernel density values, the Bayesian–NOLH
objective strictly prioritizes under-sampled basin regions where $\hat{g}_h$ is smaller. -/
theorem bayesianStratificationObj_uniform_gt_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {gHat : ℝ → ℝ} {y : ι → ℝ} (hg : ∀ k : ι, 0 < gHat (y k)) (a b : ι) :
    bayesianStratificationObj (fun _ ↦ 1) gHat y a >
        bayesianStratificationObj (fun _ ↦ 1) gHat y b ↔
      gHat (y a) < gHat (y b) := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hmax : 0 < maxStratificationFitness (fun _ ↦ 1) gHat y :=
    maxStratificationFitness_pos hg ⟨k₀, one_ne_zero⟩
  unfold bayesianStratificationObj stratificationFitness
  simp only [one_pow]
  rw [gt_iff_lt, div_lt_div_iff_of_pos_right hmax, one_div_lt_one_div (hg b) (hg a)]

/-! ### 2. Circular Phase Winding Number and Sequential Running Centroid -/

/-- Cyclic phase difference $\Delta\theta_i = \theta_{i+1} - \theta_i$ along an ordered ring of
$N + 1$ phase oscillators, where addition in `Fin (N + 1)` wraps index $N$ back to $0$. -/
def cyclicPhaseStep {N : ℕ} (θ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  θ (i + 1) - θ i

/-- Definitional unfolding of `cyclicPhaseStep`. -/
theorem cyclicPhaseStep_def {N : ℕ} (θ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    cyclicPhaseStep θ i = θ (i + 1) - θ i := by rfl

/-- Cyclic phase differences telescope to $0$ around the full ring of $N + 1$ oscillators. -/
@[simp]
theorem sum_cyclicPhaseStep {N : ℕ} (θ : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), cyclicPhaseStep θ i = 0 := by
  unfold cyclicPhaseStep
  rw [Finset.sum_sub_distrib]
  have hshift :
      (∑ i : Fin (N + 1), θ (i + 1)) = ∑ i : Fin (N + 1), θ i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) θ
  rw [hshift, sub_self]

/-- Three-branch wrapped phase difference shifting steps below $-\pi$ by $-2\pi$ and steps above
$\pi$ by $+2\pi$. -/
noncomputable def wrappedPhaseStep (δ : ℝ) : ℝ :=
  if |δ| < Real.pi then δ
  else if δ < -Real.pi then δ - 2 * Real.pi
  else if Real.pi < δ then δ + 2 * Real.pi
  else δ

/-- Definitional unfolding of `wrappedPhaseStep`. -/
theorem wrappedPhaseStep_def (δ : ℝ) :
    wrappedPhaseStep δ =
      if |δ| < Real.pi then δ
      else if δ < -Real.pi then δ - 2 * Real.pi
      else if Real.pi < δ then δ + 2 * Real.pi
      else δ := by rfl

/-- When $|\delta| < \pi$, `wrappedPhaseStep δ = δ`. -/
theorem wrappedPhaseStep_of_abs_lt_pi {δ : ℝ} (h : |δ| < Real.pi) :
    wrappedPhaseStep δ = δ := by
  simp [wrappedPhaseStep, h]

/-- When $\delta < -\pi$, `wrappedPhaseStep δ = δ - 2 * Real.pi`. -/
theorem wrappedPhaseStep_of_lt_neg_pi {δ : ℝ} (h : δ < -Real.pi) :
    wrappedPhaseStep δ = δ - 2 * Real.pi := by
  have habs : ¬ |δ| < Real.pi := by
    rw [abs_lt]
    intro h'
    linarith [h'.1]
  simp [wrappedPhaseStep, habs, h]

/-- When $\pi < \delta$, `wrappedPhaseStep δ = δ + 2 * Real.pi`. -/
theorem wrappedPhaseStep_of_pi_lt {δ : ℝ} (h : Real.pi < δ) :
    wrappedPhaseStep δ = δ + 2 * Real.pi := by
  have habs : ¬ |δ| < Real.pi := by
    rw [abs_lt]
    intro h'
    linarith [h'.2]
  have hnotneg : ¬ δ < -Real.pi := by linarith [Real.pi_pos]
  simp [wrappedPhaseStep, habs, hnotneg, h]

/-- Whenever $|\delta| \neq \pi$, `wrappedPhaseStep` falls into one of the three strict branches
$|\delta| < \pi$, $\delta < -\pi$, or $\delta > \pi$. -/
theorem wrappedPhaseStep_trichotomy_of_abs_ne_pi {δ : ℝ} (h : |δ| ≠ Real.pi) :
    (|δ| < Real.pi ∧ wrappedPhaseStep δ = δ) ∨
      (δ < -Real.pi ∧ wrappedPhaseStep δ = δ - 2 * Real.pi) ∨
      (Real.pi < δ ∧ wrappedPhaseStep δ = δ + 2 * Real.pi) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inl ⟨hlt, wrappedPhaseStep_of_abs_lt_pi hlt⟩
  · rw [lt_abs] at hgt
    rcases hgt with hpos | hneg
    · exact Or.inr (Or.inr ⟨hpos, wrappedPhaseStep_of_pi_lt hpos⟩)
    · have hlt_neg : δ < -Real.pi := by linarith
      exact Or.inr (Or.inl ⟨hlt_neg, wrappedPhaseStep_of_lt_neg_pi hlt_neg⟩)

/-- Canonical principal-value phase difference reducing $\delta \in \mathbb{R}$ modulo $2\pi$ into
$[-\pi, \pi)$. -/
noncomputable def principalPhaseStep (δ : ℝ) : ℝ :=
  δ - 2 * Real.pi * (Int.floor ((δ + Real.pi) / (2 * Real.pi)) : ℝ)

/-- Definitional unfolding of `principalPhaseStep`. -/
theorem principalPhaseStep_def (δ : ℝ) :
    principalPhaseStep δ =
      δ - 2 * Real.pi * (Int.floor ((δ + Real.pi) / (2 * Real.pi)) : ℝ) := by rfl

/-- Every principal phase step lies in $[-\pi, \pi)$. -/
theorem principalPhaseStep_mem_Ico (δ : ℝ) :
    principalPhaseStep δ ∈ Set.Ico (-Real.pi) Real.pi := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hle :
      (Int.floor ((δ + Real.pi) / (2 * Real.pi)) : ℝ) ≤ (δ + Real.pi) / (2 * Real.pi) :=
    Int.floor_le _
  have hlt :
      (δ + Real.pi) / (2 * Real.pi) < (Int.floor ((δ + Real.pi) / (2 * Real.pi)) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hle' := (le_div_iff₀ h2pi).mp hle
  have hlt' := (div_lt_iff₀ h2pi).mp hlt
  unfold principalPhaseStep
  constructor <;> linarith

/-- Phase winding number $(2\pi)^{-1} \sum_i \Delta_i$ formed from `wrappedPhaseStep` along a cyclic
list of $N + 1$ oscillators. -/
noncomputable def phaseWindingNumber {N : ℕ} (θ : Fin (N + 1) → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ i : Fin (N + 1), wrappedPhaseStep (cyclicPhaseStep θ i)

/-- Principal-value topological winding number formed from `principalPhaseStep` along a cyclic list
of $N + 1$ oscillators. -/
noncomputable def principalWindingNumber {N : ℕ} (θ : Fin (N + 1) → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ i : Fin (N + 1), principalPhaseStep (cyclicPhaseStep θ i)

/-- Definitional unfolding of `phaseWindingNumber`. -/
theorem phaseWindingNumber_def {N : ℕ} (θ : Fin (N + 1) → ℝ) :
    phaseWindingNumber θ =
      (2 * Real.pi)⁻¹ * ∑ i : Fin (N + 1), wrappedPhaseStep (cyclicPhaseStep θ i) := by rfl

/-- Definitional unfolding of `principalWindingNumber`. -/
theorem principalWindingNumber_def {N : ℕ} (θ : Fin (N + 1) → ℝ) :
    principalWindingNumber θ =
      (2 * Real.pi)⁻¹ * ∑ i : Fin (N + 1), principalPhaseStep (cyclicPhaseStep θ i) := by rfl

private noncomputable def wrappedShiftInt (δ : ℝ) : ℤ :=
  if |δ| < Real.pi then 0
  else if δ < -Real.pi then -1
  else if Real.pi < δ then 1
  else 0

private theorem wrappedPhaseStep_eq_add_int (δ : ℝ) :
    wrappedPhaseStep δ = δ + 2 * Real.pi * (wrappedShiftInt δ : ℝ) := by
  unfold wrappedPhaseStep wrappedShiftInt
  split_ifs <;> push_cast <;> ring

/-- Integrality of `phaseWindingNumber`: for every cyclic oscillator configuration $\theta$,
`phaseWindingNumber θ` is an integer. -/
theorem phaseWindingNumber_eq_intCast {N : ℕ} (θ : Fin (N + 1) → ℝ) :
    ∃ q : ℤ, phaseWindingNumber θ = (q : ℝ) := by
  refine ⟨∑ i : Fin (N + 1), wrappedShiftInt (cyclicPhaseStep θ i), ?_⟩
  have hsum :
      ∑ i : Fin (N + 1), wrappedPhaseStep (cyclicPhaseStep θ i) =
        (∑ i : Fin (N + 1), cyclicPhaseStep θ i) +
          2 * Real.pi *
            ((∑ i : Fin (N + 1), wrappedShiftInt (cyclicPhaseStep θ i) : ℤ) : ℝ) := by
    simp only [wrappedPhaseStep_eq_add_int, Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum]
  rw [phaseWindingNumber, hsum, sum_cyclicPhaseStep, zero_add, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Unconditional integrality of `principalWindingNumber` for every cyclic oscillator configuration
$\theta$. -/
theorem principalWindingNumber_eq_intCast {N : ℕ} (θ : Fin (N + 1) → ℝ) :
    ∃ q : ℤ, principalWindingNumber θ = (q : ℝ) := by
  refine ⟨-∑ i : Fin (N + 1), Int.floor ((cyclicPhaseStep θ i + Real.pi) / (2 * Real.pi)), ?_⟩
  have hsum :
      ∑ i : Fin (N + 1), principalPhaseStep (cyclicPhaseStep θ i) =
        (∑ i : Fin (N + 1), cyclicPhaseStep θ i) -
          2 * Real.pi *
            ∑ i : Fin (N + 1),
              (Int.floor ((cyclicPhaseStep θ i + Real.pi) / (2 * Real.pi)) : ℝ) := by
    simp only [principalPhaseStep, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [principalWindingNumber, hsum, sum_cyclicPhaseStep, zero_sub, Int.cast_neg, Int.cast_sum]
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [h2pi]

/-- When every cyclic phase difference lies in $(-2\pi, 2\pi) \setminus \{\pm\pi\}$,
`phaseWindingNumber` equals the negation of `principalWindingNumber`. -/
theorem phaseWindingNumber_eq_neg_principalWindingNumber {N : ℕ} {θ : Fin (N + 1) → ℝ}
    (hbound : ∀ i : Fin (N + 1), |cyclicPhaseStep θ i| < 2 * Real.pi)
    (hne : ∀ i : Fin (N + 1), |cyclicPhaseStep θ i| ≠ Real.pi) :
    phaseWindingNumber θ = -principalWindingNumber θ := by
  have hstep :
      ∀ i : Fin (N + 1),
        wrappedPhaseStep (cyclicPhaseStep θ i) + principalPhaseStep (cyclicPhaseStep θ i) =
          2 * cyclicPhaseStep θ i := by
    intro i
    set δ := cyclicPhaseStep θ i
    have hb := abs_lt.mp (hbound i)
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    rcases wrappedPhaseStep_trichotomy_of_abs_ne_pi (hne i) with
      ⟨hlt, hw⟩ | ⟨hneg, hw⟩ | ⟨hpos, hw⟩
    · have hlt' := abs_lt.mp hlt
      have hfl : Int.floor ((δ + Real.pi) / (2 * Real.pi)) = 0 := by
        refine Int.floor_eq_iff.mpr ?_
        push_cast
        exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩
      rw [hw, principalPhaseStep, hfl]
      push_cast
      ring
    · have hfl : Int.floor ((δ + Real.pi) / (2 * Real.pi)) = -1 := by
        refine Int.floor_eq_iff.mpr ?_
        push_cast
        exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩
      rw [hw, principalPhaseStep, hfl]
      push_cast
      ring
    · have hfl : Int.floor ((δ + Real.pi) / (2 * Real.pi)) = 1 := by
        refine Int.floor_eq_iff.mpr ?_
        push_cast
        exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩
      rw [hw, principalPhaseStep, hfl]
      push_cast
      ring
  have hsum :
      (∑ i : Fin (N + 1), wrappedPhaseStep (cyclicPhaseStep θ i)) +
          ∑ i : Fin (N + 1), principalPhaseStep (cyclicPhaseStep θ i) = 0 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hstep i, ← Finset.mul_sum,
      sum_cyclicPhaseStep, mul_zero]
  unfold phaseWindingNumber principalWindingNumber
  linarith [congrArg ((2 * Real.pi)⁻¹ * ·) hsum]

/-- Zero winding for clustered oscillators: if every cyclic phase step satisfies
$|\Delta\theta_i| < \pi$, then `phaseWindingNumber θ = 0`. -/
theorem phaseWindingNumber_eq_zero_of_abs_lt_pi {N : ℕ} {θ : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin (N + 1), |cyclicPhaseStep θ i| < Real.pi) :
    phaseWindingNumber θ = 0 := by
  have hsum :
      ∑ i : Fin (N + 1), wrappedPhaseStep (cyclicPhaseStep θ i) =
        ∑ i : Fin (N + 1), cyclicPhaseStep θ i :=
    Finset.sum_congr rfl fun i _ ↦ wrappedPhaseStep_of_abs_lt_pi (h i)
  rw [phaseWindingNumber, hsum, sum_cyclicPhaseStep, mul_zero]

/-- Optimal integer shift $k^*(\delta) = -\lfloor (\delta + \pi) / (2\pi) \rfloor$ minimizing
$|\delta + 2\pi k|$ over $k \in \mathbb{Z}$. -/
noncomputable def nearestTwoPiShift (δ : ℝ) : ℤ :=
  -Int.floor ((δ + Real.pi) / (2 * Real.pi))

/-- Definitional unfolding of `nearestTwoPiShift`. -/
theorem nearestTwoPiShift_def (δ : ℝ) :
    nearestTwoPiShift δ = -Int.floor ((δ + Real.pi) / (2 * Real.pi)) := by rfl

/-- Shifting $\delta$ by $2\pi \cdot \mathrm{nearestTwoPiShift}(\delta)$ recovers
`principalPhaseStep δ`. -/
theorem add_nearestTwoPiShift_eq_principalPhaseStep (δ : ℝ) :
    δ + 2 * Real.pi * (nearestTwoPiShift δ : ℝ) = principalPhaseStep δ := by
  unfold nearestTwoPiShift principalPhaseStep
  push_cast
  ring

/-- Shifting $\delta$ by $2\pi \cdot \mathrm{nearestTwoPiShift}(\delta)$ brings it within $\pi$ of
$0$. -/
theorem abs_add_nearestTwoPiShift_le_pi (δ : ℝ) :
    |δ + 2 * Real.pi * (nearestTwoPiShift δ : ℝ)| ≤ Real.pi := by
  rw [add_nearestTwoPiShift_eq_principalPhaseStep]
  have hmem := principalPhaseStep_mem_Ico δ
  exact abs_le.mpr ⟨hmem.1, hmem.2.le⟩

/-- Optimality of `nearestTwoPiShift`: for every $\delta \in \mathbb{R}$ and
$k \in \mathbb{Z}$, $|\delta + 2\pi \cdot \mathrm{nearestTwoPiShift}(\delta)| \le
|\delta + 2\pi k|$. -/
theorem abs_add_nearestTwoPiShift_le (δ : ℝ) (k : ℤ) :
    |δ + 2 * Real.pi * (nearestTwoPiShift δ : ℝ)| ≤ |δ + 2 * Real.pi * (k : ℝ)| := by
  set k₀ := nearestTwoPiShift δ
  set r := δ + 2 * Real.pi * (k₀ : ℝ)
  have hr_mem : r ∈ Set.Ico (-Real.pi) Real.pi := by
    simpa [r, k₀, add_nearestTwoPiShift_eq_principalPhaseStep] using principalPhaseStep_mem_Ico δ
  have hr_abs : |r| ≤ Real.pi := abs_le.mpr ⟨hr_mem.1, hr_mem.2.le⟩
  have hdecomp : δ + 2 * Real.pi * (k : ℝ) = r + 2 * Real.pi * ((k - k₀ : ℤ) : ℝ) := by
    dsimp [r]
    push_cast
    ring
  rw [hdecomp]
  rcases lt_trichotomy (k - k₀) 0 with hneg | hzero | hpos
  · have hm : ((k - k₀ : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt hneg
    have hlt : r + 2 * Real.pi * ((k - k₀ : ℤ) : ℝ) < -Real.pi := by
      nlinarith [hr_mem.2, Real.pi_pos]
    have habs_rhs' : Real.pi ≤ |r + 2 * Real.pi * ((k - k₀ : ℤ) : ℝ)| := by
      rw [abs_of_neg (by linarith [Real.pi_pos])]
      linarith
    exact hr_abs.trans habs_rhs'
  · rw [hzero]
    simp
  · have hm : (1 : ℝ) ≤ ((k - k₀ : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hpos
    have hge : Real.pi ≤ r + 2 * Real.pi * ((k - k₀ : ℤ) : ℝ) := by
      nlinarith [hr_mem.1, Real.pi_pos]
    have habs_rhs' : Real.pi ≤ |r + 2 * Real.pi * ((k - k₀ : ℤ) : ℝ)| := by
      rw [abs_of_nonneg (by linarith [Real.pi_pos])]
      exact hge
    exact hr_abs.trans habs_rhs'

/-- Running circular phase centroid recurrence on $n + 1$ oscillators, shifting each incoming phase
$\theta_{n+1}$ by the nearest integer multiple of $2\pi$ to the previous running centroid before
updating the sample mean. -/
noncomputable def runningCircularCentroid : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, θ => θ 0
  | n + 1, θ =>
    let prev := runningCircularCentroid n (θ ∘ Fin.castSucc)
    let δ := θ (Fin.last (n + 1)) - prev
    prev + ((n + 2 : ℕ) : ℝ)⁻¹ * (δ + 2 * Real.pi * (nearestTwoPiShift δ : ℝ))

/-- Sequentially unwrapped phase tuple $(\tilde{\theta}_0, \dots, \tilde{\theta}_n)$ produced
alongside `runningCircularCentroid`. -/
noncomputable def sequentialUnwrap : (n : ℕ) → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  | 0, θ => θ
  | n + 1, θ =>
    let prev := runningCircularCentroid n (θ ∘ Fin.castSucc)
    let δ := θ (Fin.last (n + 1)) - prev
    Fin.snoc (sequentialUnwrap n (θ ∘ Fin.castSucc))
      (θ (Fin.last (n + 1)) + 2 * Real.pi * (nearestTwoPiShift δ : ℝ))

@[simp, grind =]
theorem runningCircularCentroid_zero (θ : Fin 1 → ℝ) :
    runningCircularCentroid 0 θ = θ 0 := by rfl

/-- Recursive step unfolding for `runningCircularCentroid`. -/
theorem runningCircularCentroid_succ (n : ℕ) (θ : Fin (n + 2) → ℝ) :
    runningCircularCentroid (n + 1) θ =
      let prev := runningCircularCentroid n (θ ∘ Fin.castSucc)
      let δ := θ (Fin.last (n + 1)) - prev
      prev + ((n + 2 : ℕ) : ℝ)⁻¹ * (δ + 2 * Real.pi * (nearestTwoPiShift δ : ℝ)) := by rfl

@[simp, grind =]
theorem sequentialUnwrap_zero (θ : Fin 1 → ℝ) :
    sequentialUnwrap 0 θ = θ := by rfl

@[simp]
theorem sequentialUnwrap_castSucc (n : ℕ) (θ : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    sequentialUnwrap (n + 1) θ (Fin.castSucc i) = sequentialUnwrap n (θ ∘ Fin.castSucc) i := by
  simp [sequentialUnwrap]

@[simp]
theorem sequentialUnwrap_last (n : ℕ) (θ : Fin (n + 2) → ℝ) :
    sequentialUnwrap (n + 1) θ (Fin.last (n + 1)) =
      let prev := runningCircularCentroid n (θ ∘ Fin.castSucc)
      let δ := θ (Fin.last (n + 1)) - prev
      θ (Fin.last (n + 1)) + 2 * Real.pi * (nearestTwoPiShift δ : ℝ) := by
  simp [sequentialUnwrap]

/-- At each step $n + 1$, the newly unwrapped phase $\tilde{\theta}_{n+1}$ lies within $\pi$ of the
preceding running centroid $\bar{\theta}_n$. -/
theorem abs_sequentialUnwrap_last_sub_le_pi (n : ℕ) (θ : Fin (n + 2) → ℝ) :
    |sequentialUnwrap (n + 1) θ (Fin.last (n + 1)) -
        runningCircularCentroid n (θ ∘ Fin.castSucc)| ≤ Real.pi := by
  rw [sequentialUnwrap_last]
  dsimp only
  have hrewrite :
      θ (Fin.last (n + 1)) +
          2 * Real.pi *
            (nearestTwoPiShift
              (θ (Fin.last (n + 1)) - runningCircularCentroid n (θ ∘ Fin.castSucc)) : ℝ) -
        runningCircularCentroid n (θ ∘ Fin.castSucc) =
      (θ (Fin.last (n + 1)) - runningCircularCentroid n (θ ∘ Fin.castSucc)) +
        2 * Real.pi *
          (nearestTwoPiShift
            (θ (Fin.last (n + 1)) - runningCircularCentroid n (θ ∘ Fin.castSucc)) : ℝ) := by
    ring
  rw [hrewrite]
  exact abs_add_nearestTwoPiShift_le_pi _

/-- Every sequentially unwrapped phase $\tilde{\theta}_i$ differs from $\theta_i$ by an integer
multiple of $2\pi$. -/
theorem sequentialUnwrap_congr_two_pi :
    ∀ (n : ℕ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      ∃ k : ℤ, sequentialUnwrap n θ i = θ i + 2 * Real.pi * (k : ℝ)
  | 0, θ, i => ⟨0, by simp⟩
  | n + 1, θ, i => by
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨nearestTwoPiShift
        (θ (Fin.last (n + 1)) - runningCircularCentroid n (θ ∘ Fin.castSucc)), ?_⟩
      simp
    · intro j
      rw [sequentialUnwrap_castSucc]
      exact sequentialUnwrap_congr_two_pi n (θ ∘ Fin.castSucc) j

/-- Sequential phase unwrapping preserves every sub-population Kuramoto order parameter identically,
since each oscillator is shifted by an integer multiple of $2\pi$. -/
theorem subsetOrderParam_sequentialUnwrap (n : ℕ) (S : Finset (Fin (n + 1)))
    (θ : Fin (n + 1) → ℝ) :
    subsetOrderParam S (sequentialUnwrap n θ) = subsetOrderParam S θ := by
  have hmean : subsetMeanField S (sequentialUnwrap n θ) = subsetMeanField S θ := by
    rw [subsetMeanField_def, subsetMeanField_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := sequentialUnwrap_congr_two_pi n θ i
    rw [hk, Complex.ofReal_add, mul_add, Complex.exp_add]
    have hexp :
        Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
      have harg :
          Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, mul_one]
  rw [subsetOrderParam_def, subsetOrderParam_def, hmean]

/-- `runningCircularCentroid n θ` equals the exact arithmetic phase centroid of the sequentially
unwrapped phases `sequentialUnwrap n θ`. -/
theorem runningCircularCentroid_eq_finsetPhaseCentroid :
    ∀ (n : ℕ) (θ : Fin (n + 1) → ℝ),
      runningCircularCentroid n θ = finsetPhaseCentroid Finset.univ (sequentialUnwrap n θ)
  | 0, θ => by
    rw [runningCircularCentroid_zero, finsetPhaseCentroid_def, Finset.card_univ, Fintype.card_fin]
    simp
  | n + 1, θ => by
    have ih := runningCircularCentroid_eq_finsetPhaseCentroid n (θ ∘ Fin.castSucc)
    set prev := runningCircularCentroid n (θ ∘ Fin.castSucc)
    set δ := θ (Fin.last (n + 1)) - prev
    have hsum_prev :
        ∑ i : Fin (n + 1), sequentialUnwrap n (θ ∘ Fin.castSucc) i =
          ((n + 1 : ℕ) : ℝ) * prev := by
      have hcard : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [ih, finsetPhaseCentroid_def, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    rw [runningCircularCentroid_succ, finsetPhaseCentroid_def, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_castSucc]
    simp only [sequentialUnwrap_castSucc, sequentialUnwrap_last]
    rw [hsum_prev]
    have hcard2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hcard2]
    push_cast
    dsimp [δ, prev]
    ring

/-- Single-step sign-based phase unwrapping rule used in the circular centroid algorithm: when
$|\tilde{\theta}_n - \theta_C| > \pi$, shift $\tilde{\theta}_n$ by
$\mathrm{sgn}(\theta_C - \pi) \cdot 2\pi$. -/
noncomputable def algCentroidUnwrap (θC θn : ℝ) : ℝ :=
  if Real.pi < |θn - θC| then θn + (if Real.pi < θC then 2 * Real.pi else -2 * Real.pi)
  else θn

/-- Exact equivalence of the circular centroid algorithm's sign-based shift with
`nearestTwoPiShift` whenever both the running centroid $\theta_C$ and the reduced phase
$\tilde{\theta}_n$ lie in $[0, 2\pi)$ and $|\tilde{\theta}_n - \theta_C| \neq \pi$. -/
theorem algCentroidUnwrap_eq_nearestTwoPiShift {θC θn : ℝ}
    (hC : θC ∈ Set.Ico 0 (2 * Real.pi)) (hn : θn ∈ Set.Ico 0 (2 * Real.pi))
    (hne : |θn - θC| ≠ Real.pi) :
    algCentroidUnwrap θC θn = θn + 2 * Real.pi * (nearestTwoPiShift (θn - θC) : ℝ) := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  unfold algCentroidUnwrap nearestTwoPiShift
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ Real.pi < |θn - θC| := not_lt.mpr hlt.le
    have hlt' := abs_lt.mp hlt
    have hfl : Int.floor ((θn - θC + Real.pi) / (2 * Real.pi)) = 0 := by
      refine Int.floor_eq_iff.mpr ?_
      push_cast
      exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩
    simp [hnot, hfl]
  · simp only [hgt, ↓reduceIte]
    rcases lt_abs.mp hgt with hpos | hneg
    · have hClt : ¬ Real.pi < θC := by linarith [hn.2]
      have hfl : Int.floor ((θn - θC + Real.pi) / (2 * Real.pi)) = 1 := by
        refine Int.floor_eq_iff.mpr ?_
        push_cast
        exact ⟨(le_div_iff₀ h2pi).mpr (by linarith),
          (div_lt_iff₀ h2pi).mpr (by linarith [hC.1, hn.2])⟩
      simp only [hClt, ↓reduceIte, hfl]
      push_cast
      ring
    · have hCgt : Real.pi < θC := by linarith [hn.1]
      have hfl : Int.floor ((θn - θC + Real.pi) / (2 * Real.pi)) = -1 := by
        refine Int.floor_eq_iff.mpr ?_
        push_cast
        exact ⟨(le_div_iff₀ h2pi).mpr (by linarith [hC.2, hn.1]),
          (div_lt_iff₀ h2pi).mpr (by linarith)⟩
      simp only [hCgt, ↓reduceIte, hfl]
      push_cast
      ring

/-- Boundary-straddling two-oscillator witness ($\theta_0 = 1/10$, $\theta_1 = 2\pi - 1/10$): the
naive arithmetic centroid yields the antipodal angle $\pi$, whereas `runningCircularCentroid`
unwraps $\theta_1$ across $2\pi$ to $-1/10$ and recovers the true circular centroid $0$. -/
theorem boundary_straddling_centroid_witness :
    let θ : Fin 2 → ℝ := ![1 / 10, 2 * Real.pi - 1 / 10]
    finsetPhaseCentroid Finset.univ θ = Real.pi ∧
      runningCircularCentroid 1 θ = 0 := by
  dsimp only
  constructor
  · rw [finsetPhaseCentroid_def, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [runningCircularCentroid_succ, runningCircularCentroid_zero]
    have hlast : (![1 / 10, 2 * Real.pi - 1 / 10] : Fin 2 → ℝ) (Fin.last 1) =
        2 * Real.pi - 1 / 10 := rfl
    have hzero : (![1 / 10, 2 * Real.pi - 1 / 10] : Fin 2 → ℝ) (Fin.castSucc 0) = 1 / 10 := rfl
    simp only [Function.comp_apply, hlast, hzero]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hfloor :
        Int.floor ((2 * Real.pi - 1 / 10 - 1 / 10 + Real.pi) / (2 * Real.pi)) = 1 := by
      refine Int.floor_eq_iff.mpr ?_
      push_cast
      exact ⟨(le_div_iff₀ h2pi).mpr (by linarith), (div_lt_iff₀ h2pi).mpr (by linarith)⟩
    unfold nearestTwoPiShift
    rw [hfloor]
    push_cast
    ring

end Papers.arxiv_2212_07029
