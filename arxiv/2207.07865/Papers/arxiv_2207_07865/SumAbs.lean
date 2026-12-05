module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases

/-!
# Section 3.4.1: Sums of Absolute Values and Dominance

This module formalizes Section 3.4.1 (Lemma `\label{sumabslemma}` and coordinate dominance) of
*A new perspective on taxicab conic sections* (`arXiv:2207.07865`).

## Main declarations

* `Dominates`, `TransitionallyDominates`: strict and transitional
  dominance among real parameters.
* `sumAbsFn`: `t ↦ ∑ i, |b i - m i * t|`.
* `CriticalPoint`: points of non-differentiability or zero derivative.
* `middleOfThree`: the median of three real numbers.
* `sumAbsFn_criticalPoint_iff_of_ne`,
  `sumAbsFn_criticalPoint_iff_of_eq`, `sumAbsFn_convexOn`,
  `sumAbsFn_isMinOn_of_crossing`, `sumAbsFn_isMinOn_of_dominates`,
  `sumAbsFn_fin3_isMinOn_middle`: all six parts of Lemma `\label{sumabslemma}`.

## Source correspondence

* Section 3.4.1 (dominance): `Dominates`, `TransitionallyDominates`.
* Section 3.4.1, Lemma `\label{sumabslemma}`: `sumAbsFn_criticalPoint_iff_of_ne`,
  `sumAbsFn_criticalPoint_iff_of_eq`, `sumAbsFn_convexOn`, `sumAbsFn_not_isStrictLocalMax`,
  `sumAbsFn_isLocalMin_iff_isMinOn`, `sumAbsFn_argmin_eq_singleton_or_Icc`,
  `sumAbsFn_isMinOn_of_crossing`, `sumAbsFn_isMinOn_of_dominates`,
  `sumAbsFn_fin3_isMinOn_middle`, `sumAbsFn_fin3_isMinOn_transitional`.

## Formalization notes

None (for flat-bottom intervals where an interval slope vanishes, weak local maxima coincide with
global minima; the function has no strict local maxima anywhere).
-/

@[expose] public section

namespace Papers.arxiv_2207_07865

open Filter Set
open scoped Topology

section Dominance

/-- `a j` dominates the other coordinates if `|a j| > ∑ i ≠ j, |a i|`. -/
def Dominates {N : ℕ} (a : Fin N → ℝ) (j : Fin N) : Prop :=
  ∑ i ∈ Finset.univ.erase j, |a i| < |a j|

theorem dominates_def {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    Dominates a j ↔ ∑ i ∈ Finset.univ.erase j, |a i| < |a j| := Iff.rfl

theorem dominates_iff {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    Dominates a j ↔ ∑ i ∈ Finset.univ.erase j, |a i| < |a j| := Iff.rfl

/-- `a j` transitionally dominates the other coordinates if `|a j| = ∑ i ≠ j, |a i|`. -/
def TransitionallyDominates {N : ℕ} (a : Fin N → ℝ) (j : Fin N) : Prop :=
  |a j| = ∑ i ∈ Finset.univ.erase j, |a i|

theorem transitionallyDominates_def {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    TransitionallyDominates a j ↔ |a j| = ∑ i ∈ Finset.univ.erase j, |a i| := Iff.rfl

theorem transitionallyDominates_iff {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    TransitionallyDominates a j ↔ |a j| = ∑ i ∈ Finset.univ.erase j, |a i| := Iff.rfl

theorem ne_zero_of_dominates {N : ℕ} {a : Fin N → ℝ} {j : Fin N} (h : Dominates a j) :
    a j ≠ 0 := by
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, |a i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact abs_pos.mp (hnonneg.trans_lt h)

theorem ne_zero_of_transitionallyDominates {N : ℕ} {a : Fin N → ℝ} {j : Fin N}
    (ha : a ≠ 0) (h : TransitionallyDominates a j) : a j ≠ 0 := by
  intro hj
  rw [transitionallyDominates_def, hj, abs_zero] at h
  have hzero : ∀ i ∈ Finset.univ.erase j, |a i| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).mp h.symm
  apply ha
  ext i
  by_cases hij : i = j
  · subst hij; exact hj
  · exact abs_eq_zero.mp (hzero i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))

theorem not_dominates_of_dominates_ne {N : ℕ} {a : Fin N → ℝ} {j k : Fin N}
    (hj : Dominates a j) (hjk : k ≠ j) : ¬ Dominates a k := by
  intro hk
  have h1 : |a k| ≤ ∑ i ∈ Finset.univ.erase j, |a i| :=
    Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩)
  have h2 : |a j| ≤ ∑ i ∈ Finset.univ.erase k, |a i| :=
    Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ j⟩)
  rw [dominates_def] at hj hk
  linarith

theorem not_transitionallyDominates_of_dominates {N : ℕ} {a : Fin N → ℝ} {j k : Fin N}
    (hj : Dominates a j) : ¬ TransitionallyDominates a k := by
  intro hk
  by_cases hjk : k = j
  · subst hjk
    rw [transitionallyDominates_def] at hk
    rw [dominates_def] at hj
    linarith
  · have h1 : |a k| ≤ ∑ i ∈ Finset.univ.erase j, |a i| :=
      Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ k⟩)
    have h2 : |a j| ≤ ∑ i ∈ Finset.univ.erase k, |a i| :=
      Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ j⟩)
    rw [transitionallyDominates_def] at hk
    rw [dominates_def] at hj
    linarith

private lemma erase_fin3_sum (a : Fin 3 → ℝ) (j : Fin 3) :
    |a j| + ∑ k ∈ Finset.univ.erase j, |a k| = |a 0| + |a 1| + |a 2| := by
  have h := Finset.add_sum_erase Finset.univ (fun k ↦ |a k|) (Finset.mem_univ j)
  rw [Fin.sum_univ_three] at h
  exact h

/-- If no coordinate of `a : Fin 3 → ℝ` dominates or transitionally dominates the others, then all
three coordinates are nonzero. -/
theorem all_ne_zero_of_no_dom_fin3 {a : Fin 3 → ℝ}
    (hnd : ∀ j : Fin 3, ¬ Dominates a j) (hntd : ∀ j : Fin 3, ¬ TransitionallyDominates a j)
    (i : Fin 3) : a i ≠ 0 := by
  have hlt : ∀ j : Fin 3, |a j| < ∑ k ∈ Finset.univ.erase j, |a k| := fun j ↦
    lt_of_le_of_ne (not_lt.mp (hnd j)) (fun heq ↦ hntd j heq)
  have h0 := hlt 0
  have h1 := hlt 1
  have h2 := hlt 2
  have hs0 := erase_fin3_sum a 0
  have hs1 := erase_fin3_sum a 1
  have hs2 := erase_fin3_sum a 2
  fin_cases i
  · intro hz; change a 0 = 0 at hz; rw [hz, abs_zero] at hs0 hs1 hs2; linarith
  · intro hz; change a 1 = 0 at hz; rw [hz, abs_zero] at hs0 hs1 hs2; linarith
  · intro hz; change a 2 = 0 at hz; rw [hz, abs_zero] at hs0 hs1 hs2; linarith

end Dominance

section SumAbsLemma

/-- The piecewise-linear sum of absolute values `f(t) = ∑ i, |b i - m i * t|`. -/
def sumAbsFn {N : ℕ} (b m : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, |b i - m i * t|

theorem sumAbsFn_def {N : ℕ} (b m : Fin N → ℝ) (t : ℝ) :
    sumAbsFn b m t = ∑ i : Fin N, |b i - m i * t| := rfl

@[simp]
theorem sumAbsFn_apply {N : ℕ} (b m : Fin N → ℝ) (t : ℝ) :
    sumAbsFn b m t = ∑ i : Fin N, |b i - m i * t| := rfl

/-- A critical point of a piecewise-linear function `f : ℝ → ℝ` is a point where `f` is either
non-differentiable or has derivative `0`. -/
def CriticalPoint (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ¬ DifferentiableAt ℝ f t ∨ deriv f t = 0

theorem criticalPoint_def (f : ℝ → ℝ) (t : ℝ) :
    CriticalPoint f t ↔ ¬ DifferentiableAt ℝ f t ∨ deriv f t = 0 := Iff.rfl

/-- A strict local maximum of `f : ℝ → ℝ` at `t`: `f x < f t` for all `x ≠ t` in a neighborhood
of `t`. -/
def IsStrictLocalMax (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ x in 𝓝[≠] t, f x < f t

theorem isStrictLocalMax_def (f : ℝ → ℝ) (t : ℝ) :
    IsStrictLocalMax f t ↔ ∀ᶠ x in 𝓝[≠] t, f x < f t := Iff.rfl

/-- Median of three real numbers. -/
def middleOfThree (u v w : ℝ) : ℝ :=
  max (min u v) (min (max u v) w)

theorem middleOfThree_def (u v w : ℝ) :
    middleOfThree u v w = max (min u v) (min (max u v) w) := rfl

theorem middleOfThree_eq_of_le {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    middleOfThree u v w = v := by
  rw [middleOfThree_def, min_eq_left huv, max_eq_right huv, min_eq_left hvw, max_eq_right huv]

theorem middleOfThree_comm₁₂ (u v w : ℝ) :
    middleOfThree u v w = middleOfThree v u w := by
  simp only [middleOfThree_def, min_comm u v, max_comm u v]

theorem middleOfThree_comm₂₃ (u v w : ℝ) :
    middleOfThree u v w = middleOfThree u w v := by
  dsimp [middleOfThree]
  rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv <;>
    rcases le_total u w with huw | hwu <;> simp_all <;> grind

private lemma term_eq_mul_abs {b m t : ℝ} (hm : m ≠ 0) :
    |b - m * t| = |m| * |t - b / m| := by
  have h : b - m * t = -m * (t - b / m) := by
    field_simp [hm]
    ring
  rw [h, abs_mul, abs_neg]

private lemma sumAbsFn_eq_weighted {N : ℕ} (b m : Fin N → ℝ) (hm : ∀ i, m i ≠ 0) (t : ℝ) :
    sumAbsFn b m t = ∑ i : Fin N, |m i| * |t - b i / m i| := by
  rw [sumAbsFn_def]
  refine Finset.sum_congr rfl fun i _ ↦ term_eq_mul_abs (hm i)

/-- Bullet 3 (convexity): `sumAbsFn b m` is convex on `ℝ`. -/
theorem sumAbsFn_convexOn {N : ℕ} (b m : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (sumAbsFn b m) := by
  refine ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  simp only [sumAbsFn_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hid : b i - m i * (a₁ * x + a₂ * y) =
      a₁ * (b i - m i * x) + a₂ * (b i - m i * y) := by
    calc b i - m i * (a₁ * x + a₂ * y)
      _ = (a₁ + a₂) * b i - m i * (a₁ * x + a₂ * y) := by rw [hab, one_mul]
      _ = a₁ * (b i - m i * x) + a₂ * (b i - m i * y) := by ring
  rw [hid]
  calc |a₁ * (b i - m i * x) + a₂ * (b i - m i * y)|
    _ ≤ |a₁ * (b i - m i * x)| + |a₂ * (b i - m i * y)| := abs_add_le _ _
    _ = a₁ * |b i - m i * x| + a₂ * |b i - m i * y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]

/-- Bullet 3: `sumAbsFn b m` has no strict local maxima anywhere on `ℝ`. -/
theorem sumAbsFn_not_isStrictLocalMax {N : ℕ} (b m : Fin N → ℝ) (t : ℝ) :
    ¬ IsStrictLocalMax (sumAbsFn b m) t := by
  intro hmax
  rw [isStrictLocalMax_def, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hεpos, hlt⟩ := hmax
  let δ := ε / 2
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < ε := by dsimp [δ]; linarith
  have hp : sumAbsFn b m (t + δ) < sumAbsFn b m t :=
    hlt (by simp [abs_of_pos hδpos, hδlt]) (by dsimp [δ]; simp [hεpos.ne'])
  have hm : sumAbsFn b m (t - δ) < sumAbsFn b m t :=
    hlt (by simp [abs_of_pos hδpos, hδlt]) (by dsimp [δ]; simp [hεpos.ne'])
  have hconv := (sumAbsFn_convexOn b m).2 (mem_univ (t + δ)) (mem_univ (t - δ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (t + δ) + (1 / 2 : ℝ) • (t - δ) = t := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

private lemma sumAbsFn_strict_near_of_lt {N : ℕ} (b m : Fin N → ℝ) {t y : ℝ}
    (hy : sumAbsFn b m y < sumAbsFn b m t) {ε : ℝ} (hεpos : 0 < ε) :
    ∃ z : ℝ, dist z t < ε ∧ sumAbsFn b m z < sumAbsFn b m t := by
  have hyt : y ≠ t := by rintro rfl; exact lt_irrefl _ hy
  have hdist_pos : 0 < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hyt)
  let θ := min (1 / 2 : ℝ) (ε / (2 * |y - t|))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_one : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z := (1 - θ) * t + θ * y
  refine ⟨z, ?_, ?_⟩
  · rw [Real.dist_eq]
    have hz : z - t = θ * (y - t) := by dsimp [z]; ring
    rw [hz, abs_mul, abs_of_pos hθ_pos]
    calc θ * |y - t|
      _ ≤ (ε / (2 * |y - t|)) * |y - t| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = ε / 2 := by field_simp [hdist_pos.ne']
      _ < ε := by linarith
  · have hconv := (sumAbsFn_convexOn b m).2 (mem_univ t) (mem_univ y)
      (sub_nonneg.mpr hθ_le_one) hθ_pos.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul] at hconv
    calc sumAbsFn b m z
      _ ≤ (1 - θ) * sumAbsFn b m t + θ * sumAbsFn b m y := hconv
      _ < (1 - θ) * sumAbsFn b m t + θ * sumAbsFn b m t := by
          linarith [mul_lt_mul_of_pos_left hy hθ_pos]
      _ = sumAbsFn b m t := by ring

private lemma sumAbsFn_gt_near_of_lt {N : ℕ} (b m : Fin N → ℝ) {t y : ℝ}
    (hy : sumAbsFn b m y < sumAbsFn b m t) {ε : ℝ} (hεpos : 0 < ε) :
    ∃ z : ℝ, dist z t < ε ∧ sumAbsFn b m t < sumAbsFn b m z := by
  have hyt : y ≠ t := by rintro rfl; exact lt_irrefl _ hy
  have hdist_pos : 0 < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hyt)
  let δ := min (1 / 2 : ℝ) (ε / (2 * |y - t|))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let z := t + δ * (t - y)
  have h1δ_pos : 0 < 1 + δ := by linarith
  refine ⟨z, ?_, ?_⟩
  · rw [Real.dist_eq]
    have hz : z - t = -δ * (y - t) := by dsimp [z]; ring
    rw [hz, abs_mul, abs_neg, abs_of_pos hδ_pos]
    calc δ * |y - t|
      _ ≤ (ε / (2 * |y - t|)) * |y - t| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = ε / 2 := by field_simp [hdist_pos.ne']
      _ < ε := by linarith
  · have hcomb : (1 / (1 + δ)) • z + (δ / (1 + δ)) • y = t := by
      simp only [smul_eq_mul, z]
      field_simp [h1δ_pos.ne']
      ring
    have hsum : 1 / (1 + δ) + δ / (1 + δ) = 1 := by
      field_simp [h1δ_pos.ne']
    have hconv := (sumAbsFn_convexOn b m).2 (mem_univ z) (mem_univ y)
      (by positivity) (by positivity) hsum
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hmul : (1 + δ) * sumAbsFn b m t ≤ sumAbsFn b m z + δ * sumAbsFn b m y := by
      have h1 := mul_le_mul_of_nonneg_left hconv h1δ_pos.le
      have h2 : (1 + δ) * (1 / (1 + δ) * sumAbsFn b m z + δ / (1 + δ) * sumAbsFn b m y) =
          sumAbsFn b m z + δ * sumAbsFn b m y := by
        field_simp [h1δ_pos.ne']
      linarith
    have hstrict : δ * sumAbsFn b m y < δ * sumAbsFn b m t :=
      mul_lt_mul_of_pos_left hy hδ_pos
    linarith

/-- Bullet 3: Every local maximum of `sumAbsFn b m` is actually a global minimum (in case of a flat
bottom interval). -/
theorem sumAbsFn_isLocalMax_imp_isMinOn {N : ℕ} (b m : Fin N → ℝ) {t : ℝ}
    (hmax : IsLocalMax (sumAbsFn b m) t) : IsMinOn (sumAbsFn b m) Set.univ t := by
  rw [isMinOn_univ_iff]
  intro y
  by_contra hy
  push Not at hy
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hεpos, hle⟩ := hmax
  obtain ⟨z, hz_dist, hstrict⟩ := sumAbsFn_gt_near_of_lt b m hy hεpos
  exact (not_lt_of_ge (hle hz_dist)) hstrict

/-- Bullet 3: Local minima coincide with global minima for `sumAbsFn b m`. -/
theorem sumAbsFn_isLocalMin_iff_isMinOn {N : ℕ} (b m : Fin N → ℝ) (t : ℝ) :
    IsLocalMin (sumAbsFn b m) t ↔ IsMinOn (sumAbsFn b m) Set.univ t := by
  constructor
  · intro hmin
    rw [isMinOn_univ_iff]
    intro y
    by_contra hy
    push Not at hy
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
    obtain ⟨ε, hεpos, hle⟩ := hmin
    obtain ⟨z, hz_dist, hstrict⟩ := sumAbsFn_strict_near_of_lt b m hy hεpos
    exact (not_lt_of_ge (hle hz_dist)) hstrict
  · intro hglob
    rw [isMinOn_univ_iff] at hglob
    exact Filter.Eventually.of_forall hglob

private lemma sum_abs_diff_lower {N : ℕ} (s : Finset (Fin N)) (b m : Fin N → ℝ) (t u : ℝ) :
    -(∑ i ∈ s, |m i|) * |t - u| ≤ ∑ i ∈ s, (|b i - m i * t| - |b i - m i * u|) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : |b i - m i * u| - |b i - m i * t| ≤ |m i| * |t - u| := by
    calc |b i - m i * u| - |b i - m i * t|
      _ ≤ |(b i - m i * u) - (b i - m i * t)| := abs_sub_abs_le_abs_sub _ _
      _ = |m i * (t - u)| := by congr 1; ring
      _ = |m i| * |t - u| := abs_mul _ _
  linarith

private lemma sum_weighted_diff_lower {N : ℕ} (s : Finset (Fin N)) (m c : Fin N → ℝ)
    (t u : ℝ) :
    -(∑ i ∈ s, |m i|) * |t - u| ≤ ∑ i ∈ s, (|m i| * |t - c i| - |m i| * |u - c i|) := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : |u - c i| - |t - c i| ≤ |t - u| := by
    calc |u - c i| - |t - c i|
      _ ≤ |(u - c i) - (t - c i)| := abs_sub_abs_le_abs_sub _ _
      _ = |t - u| := by rw [abs_sub_comm]; congr 1; ring
  have hmul : |m i| * |u - c i| - |m i| * |t - c i| ≤ |m i| * |t - u| := by
    nlinarith [abs_nonneg (m i)]
  linarith

/-- Bullet 5 (unrestricted node ordering): if `m j` dominates all other slopes (`m j ≠ 0`), then
`b j / m j` is the unique global minimizer of `sumAbsFn b m`. -/
theorem sumAbsFn_isMinOn_of_dominates {N : ℕ} (b m : Fin N → ℝ) {j : Fin N}
    (hdom : Dominates m j) :
    IsMinOn (sumAbsFn b m) Set.univ (b j / m j) ∧
      ∀ t, sumAbsFn b m t = sumAbsFn b m (b j / m j) → t = b j / m j := by
  have hmj : m j ≠ 0 := ne_zero_of_dominates hdom
  let c₀ := b j / m j
  have hdiff_ge : ∀ t : ℝ,
      (|m j| - ∑ i ∈ Finset.univ.erase j, |m i|) * |t - c₀| ≤
        sumAbsFn b m t - sumAbsFn b m c₀ := by
    intro t
    have hid : sumAbsFn b m t - sumAbsFn b m c₀ =
        (|b j - m j * t| - |b j - m j * c₀|) +
          ∑ i ∈ Finset.univ.erase j, (|b i - m i * t| - |b i - m i * c₀|) := by
      rw [sumAbsFn_def, sumAbsFn_def, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hmain : |b j - m j * t| - |b j - m j * c₀| = |m j| * |t - c₀| := by
      rw [term_eq_mul_abs hmj]
      have h0 : b j - m j * c₀ = 0 := by dsimp [c₀]; field_simp [hmj]; ring
      rw [h0, abs_zero, sub_zero]
    have hrest := sum_abs_diff_lower (Finset.univ.erase j) b m t c₀
    linarith
  have hgap : 0 < |m j| - ∑ i ∈ Finset.univ.erase j, |m i| := sub_pos.mpr hdom
  constructor
  · rw [isMinOn_univ_iff]
    intro t
    have h1 := hdiff_ge t
    have h2 : 0 ≤ (|m j| - ∑ i ∈ Finset.univ.erase j, |m i|) * |t - c₀| :=
      mul_nonneg hgap.le (abs_nonneg _)
    linarith
  · intro t heq
    have h1 := hdiff_ge t
    rw [heq, sub_self] at h1
    have hge0 : 0 ≤ (|m j| - ∑ i ∈ Finset.univ.erase j, |m i|) * |t - c₀| :=
      mul_nonneg hgap.le (abs_nonneg _)
    have hmul0 : (|m j| - ∑ i ∈ Finset.univ.erase j, |m i|) * |t - c₀| = 0 :=
      le_antisymm h1 hge0
    rcases mul_eq_zero.mp hmul0 with hbad | habs
    · linarith
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Transitional dominance also always yields a global minimizer at `b j / m j` (without requiring
distinct nodes). -/
theorem sumAbsFn_isMinOn_of_transitionallyDominates {N : ℕ} (b m : Fin N → ℝ) {j : Fin N}
    (hmj : m j ≠ 0) (htd : TransitionallyDominates m j) :
    IsMinOn (sumAbsFn b m) Set.univ (b j / m j) := by
  rw [isMinOn_univ_iff]
  intro t
  let c₀ := b j / m j
  have hid : sumAbsFn b m t - sumAbsFn b m c₀ =
      (|b j - m j * t| - |b j - m j * c₀|) +
        ∑ i ∈ Finset.univ.erase j, (|b i - m i * t| - |b i - m i * c₀|) := by
    rw [sumAbsFn_def, sumAbsFn_def, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hmain : |b j - m j * t| - |b j - m j * c₀| = |m j| * |t - c₀| := by
    rw [term_eq_mul_abs hmj]
    have h0 : b j - m j * c₀ = 0 := by dsimp [c₀]; field_simp [hmj]; ring
    rw [h0, abs_zero, sub_zero]
  have hrest := sum_abs_diff_lower (Finset.univ.erase j) b m t c₀
  rw [transitionallyDominates_def] at htd
  have hmul_eq : |m j| * |t - c₀| = (∑ i ∈ Finset.univ.erase j, |m i|) * |t - c₀| := by
    rw [htd]
  linarith

/-- Bullet 6 (`N = 3`, unrestricted node ordering): when no slope dominates (`∀ j, ¬ Dominates m j`)
and all `m i ≠ 0`, `sumAbsFn b m` achieves its global minimum at the middle value of
`b 0 / m 0`, `b 1 / m 1`, `b 2 / m 2`. -/
theorem sumAbsFn_fin3_isMinOn_middle (b m : Fin 3 → ℝ) (hm : ∀ i, m i ≠ 0)
    (hnd : ∀ j : Fin 3, ¬ Dominates m j) :
    IsMinOn (sumAbsFn b m) Set.univ
      (middleOfThree (b 0 / m 0) (b 1 / m 1) (b 2 / m 2)) := by
  let c : Fin 3 → ℝ := fun i ↦ b i / m i
  have hle_sum : ∀ j : Fin 3, |m j| ≤ ∑ i ∈ Finset.univ.erase j, |m i| :=
    fun j ↦ not_lt.mp (hnd j)
  have hperm_proof : ∀ (i₀ i₁ i₂ : Fin 3), i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      c i₀ ≤ c i₁ → c i₁ ≤ c i₂ → IsMinOn (sumAbsFn b m) Set.univ (c i₁) := by
    intro i₀ i₁ i₂ h01 h02 h12 hle01 hle12
    have huniv : Finset.univ = ({i₀, i₁, i₂} : Finset (Fin 3)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases x <;> simp_all
    have hsplit_sum : ∀ g : Fin 3 → ℝ, ∑ i : Fin 3, g i = g i₀ + g i₁ + g i₂ := by
      intro g
      rw [huniv, Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      ring
    have hdom₀ : |m i₀| ≤ |m i₁| + |m i₂| := by
      have h := hle_sum i₀
      have ht := hsplit_sum (fun i ↦ |m i|)
      have he' := Finset.add_sum_erase Finset.univ (fun i ↦ |m i|) (Finset.mem_univ i₀)
      linarith
    have hdom₂ : |m i₂| ≤ |m i₀| + |m i₁| := by
      have h := hle_sum i₂
      have ht := hsplit_sum (fun i ↦ |m i|)
      have he' := Finset.add_sum_erase Finset.univ (fun i ↦ |m i|) (Finset.mem_univ i₂)
      linarith
    rw [isMinOn_univ_iff]
    intro t
    rw [sumAbsFn_eq_weighted b m hm t, sumAbsFn_eq_weighted b m hm (c i₁)]
    rw [hsplit_sum, hsplit_sum]
    rcases le_total t (c i₁) with ht | ht
    · have ha : |t - c i₂| - |c i₁ - c i₂| = c i₁ - t := by
        rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hle12)),
          abs_of_nonpos (sub_nonpos.mpr hle12)]
        ring
      have hb : |t - c i₁| - |c i₁ - c i₁| = c i₁ - t := by
        rw [sub_self, abs_zero, sub_zero, abs_of_nonpos (sub_nonpos.mpr ht)]
        ring
      have ha_mul : |m i₂| * |t - c i₂| - |m i₂| * |c i₁ - c i₂| = |m i₂| * (c i₁ - t) := by
        rw [← mul_sub, ha]
      have hb_mul : |m i₁| * |t - c i₁| - |m i₁| * |c i₁ - c i₁| = |m i₁| * (c i₁ - t) := by
        rw [← mul_sub, hb]
      have hc : |t - c i₀| - |c i₁ - c i₀| ≥ -(c i₁ - t) := by
        have htri : |c i₁ - c i₀| - |t - c i₀| ≤ |t - c i₁| := by
          calc |c i₁ - c i₀| - |t - c i₀|
            _ ≤ |(c i₁ - c i₀) - (t - c i₀)| := abs_sub_abs_le_abs_sub _ _
            _ = |t - c i₁| := by rw [abs_sub_comm]; congr 1; ring
        rw [abs_of_nonpos (sub_nonpos.mpr ht)] at htri
        linarith
      have hc_mul : |m i₀| * |t - c i₀| - |m i₀| * |c i₁ - c i₀| ≥ -|m i₀| * (c i₁ - t) := by
        nlinarith [abs_nonneg (m i₀)]
      have hdiff_nonneg : 0 ≤ (|m i₁| + |m i₂| - |m i₀|) * (c i₁ - t) :=
        mul_nonneg (sub_nonneg.mpr hdom₀) (sub_nonneg.mpr ht)
      linarith
    · have ha : |t - c i₀| - |c i₁ - c i₀| = t - c i₁ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hle01.trans ht)),
          abs_of_nonneg (sub_nonneg.mpr hle01)]
        ring
      have hb : |t - c i₁| - |c i₁ - c i₁| = t - c i₁ := by
        rw [sub_self, abs_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht)]
      have ha_mul : |m i₀| * |t - c i₀| - |m i₀| * |c i₁ - c i₀| = |m i₀| * (t - c i₁) := by
        rw [← mul_sub, ha]
      have hb_mul : |m i₁| * |t - c i₁| - |m i₁| * |c i₁ - c i₁| = |m i₁| * (t - c i₁) := by
        rw [← mul_sub, hb]
      have hc : |t - c i₂| - |c i₁ - c i₂| ≥ -(t - c i₁) := by
        have htri : |c i₁ - c i₂| - |t - c i₂| ≤ |t - c i₁| := by
          calc |c i₁ - c i₂| - |t - c i₂|
            _ ≤ |(c i₁ - c i₂) - (t - c i₂)| := abs_sub_abs_le_abs_sub _ _
            _ = |t - c i₁| := by rw [abs_sub_comm]; congr 1; ring
        rw [abs_of_nonneg (sub_nonneg.mpr ht)] at htri
        linarith
      have hc_mul : |m i₂| * |t - c i₂| - |m i₂| * |c i₁ - c i₂| ≥ -|m i₂| * (t - c i₁) := by
        nlinarith [abs_nonneg (m i₂)]
      have hdiff_nonneg : 0 ≤ (|m i₀| + |m i₁| - |m i₂|) * (t - c i₁) :=
        mul_nonneg (sub_nonneg.mpr hdom₂) (sub_nonneg.mpr ht)
      linarith
  rcases le_total (c 0) (c 1) with h01 | h10 <;>
    rcases le_total (c 1) (c 2) with h12 | h21 <;>
    rcases le_total (c 0) (c 2) with h02 | h20
  · rw [middleOfThree_eq_of_le h01 h12]
    exact hperm_proof 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · rw [middleOfThree_eq_of_le h01 h12]
    exact hperm_proof 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · rw [middleOfThree_comm₂₃, middleOfThree_eq_of_le h02 h21]
    exact hperm_proof 0 2 1 (by decide) (by decide) (by decide) h02 h21
  · rw [middleOfThree_comm₂₃, middleOfThree_comm₁₂, middleOfThree_eq_of_le h20 h01]
    exact hperm_proof 2 0 1 (by decide) (by decide) (by decide) h20 h01
  · rw [middleOfThree_comm₁₂, middleOfThree_eq_of_le h10 h02]
    exact hperm_proof 1 0 2 (by decide) (by decide) (by decide) h10 h02
  · have h20' : c 2 ≤ c 0 := by linarith
    rw [middleOfThree_comm₁₂, middleOfThree_comm₂₃, middleOfThree_eq_of_le h12 h20']
    exact hperm_proof 1 2 0 (by decide) (by decide) (by decide) h12 h20'
  · rw [middleOfThree_comm₂₃, middleOfThree_comm₁₂, middleOfThree_comm₂₃,
      middleOfThree_eq_of_le h21 h10]
    exact hperm_proof 2 1 0 (by decide) (by decide) (by decide) h21 h10
  · rw [middleOfThree_comm₂₃, middleOfThree_comm₁₂, middleOfThree_comm₂₃,
      middleOfThree_eq_of_le h21 h10]
    exact hperm_proof 2 1 0 (by decide) (by decide) (by decide) h21 h10

/-- Left cumulative slope sum `∑_{i ≤ k} |m i|`. -/
def sumLe {N : ℕ} (m : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ k), |m i|

/-- Right suffix slope sum `∑_{i > k} |m i|`. -/
def sumGt {N : ℕ} (m : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ)), |m i|

/-- Slope on the `j`-th open interval `(c j, c (j + 1))`. -/
def intervalSlope {N : ℕ} (m : Fin N → ℝ) (j : ℕ) : ℝ :=
  sumLe m j - sumGt m j

theorem intervalSlope_def {N : ℕ} (m : Fin N → ℝ) (j : ℕ) :
    intervalSlope m j = sumLe m j - sumGt m j := rfl

private lemma intervalSlope_step {N : ℕ} (m : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    intervalSlope m (k + 1) = intervalSlope m k + 2 * |m ⟨k + 1, hk⟩| := by
  let k1 : Fin N := ⟨k + 1, hk⟩
  have hsplitL : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ k + 1) =
      insert k1 (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, k1]
    omega
  have hk1_notL : k1 ∉ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ k) := by simp [k1]
  have hsplitR : Finset.univ.filter (fun i : Fin N ↦ k < (i : ℕ)) =
      insert k1 (Finset.univ.filter (fun i : Fin N ↦ k + 1 < (i : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, k1]
    omega
  have hk1_notR : k1 ∉ Finset.univ.filter (fun i : Fin N ↦ k + 1 < (i : ℕ)) := by simp [k1]
  rw [intervalSlope_def, intervalSlope_def, sumLe, sumLe, sumGt, sumGt,
    hsplitL, hsplitR, Finset.sum_insert hk1_notL, Finset.sum_insert hk1_notR]
  ring

private lemma intervalSlope_strictMono {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0)
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ < N) :
    intervalSlope m j₁ < intervalSlope m j₂ := by
  have hstep : ∀ k (hk : k + 1 < N), intervalSlope m k < intervalSlope m (k + 1) := by
    intro k hk
    rw [intervalSlope_step m hk]
    linarith [abs_pos.mpr (hm ⟨k + 1, hk⟩)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
  induction d with
  | zero => exact hstep j₁ hj₂
  | succ d ih =>
    have hd1 : j₁ < j₁ + d + 1 := by omega
    have hd2 : j₁ + d + 1 < N := by omega
    have hprev := ih hd1 hd2
    have hlast := hstep (j₁ + d + 1) (by omega : (j₁ + d + 1) + 1 < N)
    have heq : j₁ + d + 1 + 1 = j₁ + (d + 1) + 1 := by omega
    rw [heq] at hlast
    exact hprev.trans hlast

private lemma sumAbsFn_on_Icc {N : ℕ} {b m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0)
    (hc : StrictMono fun i ↦ b i / m i) {j : ℕ} (hj : j + 1 < N) {t : ℝ}
    (ht₁ : b ⟨j, by omega⟩ / m ⟨j, by omega⟩ ≤ t)
    (ht₂ : t ≤ b ⟨j + 1, hj⟩ / m ⟨j + 1, hj⟩) :
    sumAbsFn b m t =
      sumAbsFn b m (b ⟨j, by omega⟩ / m ⟨j, by omega⟩) +
        intervalSlope m j * (t - b ⟨j, by omega⟩ / m ⟨j, by omega⟩) := by
  let c : Fin N → ℝ := fun i ↦ b i / m i
  let j₀ : Fin N := ⟨j, by omega⟩
  rw [sumAbsFn_eq_weighted b m hm t, sumAbsFn_eq_weighted b m hm (c j₀)]
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ j) ∪
      Finset.univ.filter (fun i : Fin N ↦ j < (i : ℕ)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact le_or_gt (i : ℕ) j
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ j))
      (Finset.univ.filter (fun i : Fin N ↦ j < (i : ℕ))) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ j),
      (|m i| * |t - c i| - |m i| * |c j₀ - c i|) =
      sumLe m j * (t - c j₀) := by
    rw [sumLe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hci : c i ≤ c j₀ := hc.monotone (by change (i : ℕ) ≤ j; exact hi)
    rw [abs_of_nonneg (sub_nonneg.mpr (hci.trans ht₁)), abs_of_nonneg (sub_nonneg.mpr hci)]
    ring
  have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j < (i : ℕ)),
      (|m i| * |t - c i| - |m i| * |c j₀ - c i|) =
      -sumGt m j * (t - c j₀) := by
    rw [sumGt, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_ge : (⟨j + 1, hj⟩ : Fin N) ≤ i := by change j + 1 ≤ (i : ℕ); omega
    have hci : t ≤ c i := ht₂.trans (hc.monotone hi_ge)
    have hcj : c j₀ ≤ c i := hc.monotone (by change j ≤ (i : ℕ); omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hci), abs_of_nonpos (sub_nonpos.mpr hcj)]
    ring
  rw [hL, hR, intervalSlope_def]
  ring

private lemma hasDerivAt_sumAbsFn_of_not_node {N : ℕ} (b m : Fin N → ℝ) (hm : ∀ i, m i ≠ 0)
    (t : ℝ) (ht : ∀ i : Fin N, t ≠ b i / m i) :
    HasDerivAt (sumAbsFn b m)
      ((∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ b i / m i < t), |m i|) -
       (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ t < b i / m i), |m i|)) t := by
  have heq : sumAbsFn b m = fun u ↦ ∑ i : Fin N, |m i| * |u - b i / m i| := by
    ext u; exact sumAbsFn_eq_weighted b m hm u
  rw [heq]
  have hterm : ∀ i : Fin N, HasDerivAt (fun u ↦ |m i| * |u - b i / m i|)
      (if b i / m i < t then |m i| else -|m i|) t := by
    intro i
    have hsub : HasDerivAt (fun u ↦ u - b i / m i) 1 t := (hasDerivAt_id t).sub_const _
    rcases lt_or_gt_of_ne (ht i) with hlt | hgt
    · simp only [not_lt.mpr hlt.le, ↓reduceIte]
      have habs := (hasDerivAt_abs_neg (sub_neg.mpr hlt)).comp t hsub
      simpa using habs.const_mul |m i|
    · simp only [hgt, ↓reduceIte]
      have habs := (hasDerivAt_abs_pos (sub_pos.mpr hgt)).comp t hsub
      simpa using habs.const_mul |m i|
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦ hterm i
  convert hsum using 1
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N ↦ b i / m i < t) ∪
      Finset.univ.filter (fun i : Fin N ↦ t < b i / m i) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_gt_of_ne (ht i).symm
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin N ↦ b i / m i < t))
      (Finset.univ.filter (fun i : Fin N ↦ t < b i / m i)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  nth_rw 3 [hpart]
  rw [Finset.sum_union hdisj]
  have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ b i / m i < t),
      (if b i / m i < t then |m i| else -|m i|) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ b i / m i < t), |m i| := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hi, ↓reduceIte]
  have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ t < b i / m i),
      (if b i / m i < t then |m i| else -|m i|) =
      - ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ t < b i / m i), |m i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [not_lt.mpr hi.le, ↓reduceIte]
  rw [hL, hR, sub_eq_add_neg]

private lemma not_differentiableAt_sumAbsFn_node {N : ℕ} (b m : Fin N → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : StrictMono fun i ↦ b i / m i) (i₀ : Fin N) :
    ¬ DifferentiableAt ℝ (sumAbsFn b m) (b i₀ / m i₀) := by
  intro hdiff
  let t₀ := b i₀ / m i₀
  have hrest : DifferentiableAt ℝ
      (fun u ↦ ∑ i ∈ Finset.univ.erase i₀, |m i| * |u - b i / m i|) t₀ := by
    refine DifferentiableAt.fun_sum fun i hi ↦ ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hne_val : t₀ ≠ b i / m i := fun heq ↦ hne (hc.injective heq.symm)
    have hsub : DifferentiableAt ℝ (fun u ↦ u - b i / m i) t₀ :=
      (differentiableAt_id).sub_const _
    exact ((differentiableAt_abs (sub_ne_zero.mpr hne_val)).comp t₀ hsub).const_mul |m i|
  have heq : (fun u ↦ |m i₀| * |u - t₀|) =
      fun u ↦ sumAbsFn b m u - ∑ i ∈ Finset.univ.erase i₀, |m i| * |u - b i / m i| := by
    ext u
    rw [sumAbsFn_eq_weighted b m hm u, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    ring
  have hsingle : DifferentiableAt ℝ (fun u ↦ |m i₀| * |u - t₀|) t₀ := by
    rw [heq]
    exact hdiff.sub hrest
  have hmul : DifferentiableAt ℝ (fun u ↦ |u - t₀|) t₀ := by
    have hinv : (fun u ↦ |u - t₀|) = fun u ↦ |m i₀|⁻¹ * (|m i₀| * |u - t₀|) := by
      ext u
      field_simp [abs_ne_zero.mpr (hm i₀)]
    rw [hinv]
    exact hsingle.const_mul _
  have habs0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hcomp : (abs : ℝ → ℝ) = (fun u ↦ |u - t₀|) ∘ (fun y ↦ y + t₀) := by
      ext y; simp
    rw [hcomp]
    have hmul0 : DifferentiableAt ℝ (fun u ↦ |u - t₀|) (0 + t₀) := by
      rw [zero_add]
      exact hmul
    exact hmul0.comp 0 ((differentiableAt_id).add_const t₀)
  exact not_differentiableAt_abs_zero habs0

/-- Bullet 1 of Lemma `\label{sumabslemma}`: when all interior interval slopes are nonzero, the
critical points of `sumAbsFn b m` are exactly the nodes `b i / m i`. -/
theorem sumAbsFn_criticalPoint_iff_of_ne {N : ℕ} (hN : 0 < N) (b m : Fin N → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : StrictMono fun i ↦ b i / m i)
    (hne : ∀ j : Fin (N - 1), intervalSlope m j ≠ 0) (t : ℝ) :
    CriticalPoint (sumAbsFn b m) t ↔ ∃ i : Fin N, t = b i / m i := by
  constructor
  · intro hcrit
    by_contra hnot
    push Not at hnot
    have hder := hasDerivAt_sumAbsFn_of_not_node b m hm t hnot
    have hdiff : DifferentiableAt ℝ (sumAbsFn b m) t := hder.differentiableAt
    rcases hcrit with hndiff | hdz
    · exact hndiff hdiff
    · rw [hder.deriv] at hdz
      let c : Fin N → ℝ := fun i ↦ b i / m i
      by_cases hlt0 : t < c ⟨0, hN⟩
      · have hL : Finset.univ.filter (fun i : Fin N ↦ c i < t) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact not_lt.mpr (hlt0.le.trans (hc.monotone (Nat.zero_le _)))
        have hR : Finset.univ.filter (fun i : Fin N ↦ t < c i) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hlt0.trans_le (hc.monotone (Nat.zero_le _))
        rw [hL, hR, Finset.sum_empty, zero_sub, neg_eq_zero] at hdz
        have hpos : 0 < ∑ i : Fin N, |m i| :=
          Finset.sum_pos (fun i _ ↦ abs_pos.mpr (hm i)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        linarith
      · by_cases hgtN : c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < t
        · have hL : Finset.univ.filter (fun i : Fin N ↦ c i < t) = Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (hc.monotone (Nat.le_pred_of_lt i.2)).trans_lt hgtN
          have hR : Finset.univ.filter (fun i : Fin N ↦ t < c i) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            exact not_lt.mpr ((hc.monotone (Nat.le_pred_of_lt i.2)).trans hgtN.le)
          rw [hL, hR, Finset.sum_empty, sub_zero] at hdz
          have hpos : 0 < ∑ i : Fin N, |m i| :=
            Finset.sum_pos (fun i _ ↦ abs_pos.mpr (hm i)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          linarith
        · push Not at hlt0 hgtN
          let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ c i < t)
          have hSne : S.Nonempty := ⟨⟨0, hN⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact lt_of_le_of_ne hlt0 (hnot ⟨0, hN⟩).symm⟩
          let jFin := S.max' hSne
          have hj_lt : (jFin : ℕ) < N - 1 := by
            by_contra hjge
            have hjeq : (jFin : ℕ) = N - 1 := by omega
            have hmem : jFin ∈ S := Finset.max'_mem S hSne
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            have : jFin = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Fin.ext hjeq
            rw [this] at hmem
            linarith
          let j : Fin (N - 1) := ⟨jFin, hj_lt⟩
          have hL_eq : Finset.univ.filter (fun i : Fin N ↦ c i < t) =
              Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi
              exact Finset.le_max' S i (by simpa [S])
            · intro hi
              have hjmem : jFin ∈ S := Finset.max'_mem S hSne
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
              exact (hc.monotone hi).trans_lt hjmem
          have hR_eq : Finset.univ.filter (fun i : Fin N ↦ t < c i) =
              Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hi
              by_contra hle
              push Not at hle
              have hjmem : jFin ∈ S := Finset.max'_mem S hSne
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
              have : c i ≤ c jFin := hc.monotone hle
              linarith
            · intro hi
              by_contra hle
              push Not at hle
              have hlt : c i < t := lt_of_le_of_ne hle (hnot i).symm
              have hle_j : i ≤ jFin := Finset.le_max' S i (by simpa [S])
              exact (not_le_of_gt hi) hle_j
          rw [hL_eq, hR_eq] at hdz
          exact hne j (by simpa [intervalSlope_def, sumLe, sumGt] using hdz)
  · rintro ⟨i, rfl⟩
    exact Or.inl (not_differentiableAt_sumAbsFn_node b m hm hc i)

/-- Bullet 2 of Lemma `\label{sumabslemma}`: if some interior interval slope vanishes, that index
is unique and the critical points are the nodes together with `[c j, c (j + 1)]`. -/
theorem sumAbsFn_criticalPoint_iff_of_eq {N : ℕ} (hN : 0 < N) (b m : Fin N → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : StrictMono fun i ↦ b i / m i)
    (hex : ∃ j : Fin (N - 1), intervalSlope m j = 0) :
    (∃! j : Fin (N - 1), intervalSlope m j = 0) ∧
      ∀ j : Fin (N - 1), intervalSlope m j = 0 →
        ∀ t : ℝ, CriticalPoint (sumAbsFn b m) t ↔
          (∃ i : Fin N, t = b i / m i) ∨
            t ∈ Set.Icc (b ⟨j, by omega⟩ / m ⟨j, by omega⟩)
              (b ⟨j + 1, by omega⟩ / m ⟨j + 1, by omega⟩) := by
  obtain ⟨j₀, hj₀⟩ := hex
  have huniq : ∃! j : Fin (N - 1), intervalSlope m j = 0 := by
    refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := intervalSlope_strictMono hm hlt (by omega : (j₀ : ℕ) < N)
      linarith
    · have := intervalSlope_strictMono hm hgt (by omega : (j : ℕ) < N)
      linarith
  refine ⟨huniq, fun j hj t ↦ ?_⟩
  have heq_j : j = j₀ := huniq.unique hj hj₀
  subst heq_j
  let c : Fin N → ℝ := fun i ↦ b i / m i
  constructor
  · intro hcrit
    by_cases hnode : ∃ i : Fin N, t = c i
    · exact Or.inl hnode
    · push Not at hnode
      right
      have hder := hasDerivAt_sumAbsFn_of_not_node b m hm t hnode
      have hdiff : DifferentiableAt ℝ (sumAbsFn b m) t := hder.differentiableAt
      rcases hcrit with hndiff | hdz
      · exact absurd hdiff hndiff
      · rw [hder.deriv] at hdz
        have hlt_left : c ⟨j, by omega⟩ < t := by
          by_contra hle
          push Not at hle
          have hL : Finset.univ.filter (fun i : Fin N ↦ c i < t) ⊆
              Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hgt
            push Not at hgt
            have : c ⟨j, by omega⟩ ≤ c i := hc.monotone (by change (j : ℕ) ≤ i; omega)
            linarith
          have hR : Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) ⊆
              Finset.univ.filter (fun i : Fin N ↦ t < c i) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have : c ⟨j, by omega⟩ < c i := hc (by change (j : ℕ) < i; exact hi)
            linarith
          have hsR := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ |m i|) hR
            fun _ _ _ ↦ abs_nonneg _
          have hj_not : (⟨j, by omega⟩ : Fin N) ∉
              Finset.univ.filter (fun i : Fin N ↦ c i < t) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
          have hj_in : (⟨j, by omega⟩ : Fin N) ∈
              Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) := by simp
          have hsL_strict :
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ c i < t), |m i| <
                ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)), |m i| :=
            Finset.sum_lt_sum_of_subset hL hj_in hj_not
              (abs_pos.mpr (hm ⟨j, by omega⟩)) (fun _ _ _ ↦ abs_nonneg _)
          rw [intervalSlope_def, sumLe, sumGt] at hj
          linarith
        have hlt_right : t < c ⟨j + 1, by omega⟩ := by
          by_contra hge
          push Not at hge
          have hL : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) ⊆
              Finset.univ.filter (fun i : Fin N ↦ c i < t) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have : c i < c ⟨j + 1, by omega⟩ := hc (by change (i : ℕ) < j + 1; omega)
            linarith
          have hR : Finset.univ.filter (fun i : Fin N ↦ t < c i) ⊆
              Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hle
            push Not at hle
            have : c i ≤ c ⟨j + 1, by omega⟩ := hc.monotone (by change (i : ℕ) ≤ j + 1; omega)
            linarith
          have hj1_not : (⟨j + 1, by omega⟩ : Fin N) ∉
              Finset.univ.filter (fun i : Fin N ↦ t < c i) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
          have hj1_in : (⟨j + 1, by omega⟩ : Fin N) ∈
              Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) := by simp
          have hsL := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ |m i|) hL
            fun _ _ _ ↦ abs_nonneg _
          have hsR_strict :
              ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ t < c i), |m i| <
                ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)), |m i| :=
            Finset.sum_lt_sum_of_subset hR hj1_in hj1_not
              (abs_pos.mpr (hm ⟨j + 1, by omega⟩)) (fun _ _ _ ↦ abs_nonneg _)
          rw [intervalSlope_def, sumLe, sumGt] at hj
          linarith
        exact ⟨hlt_left.le, hlt_right.le⟩
  · rintro (⟨i, rfl⟩ | ⟨ht₁, ht₂⟩)
    · exact Or.inl (not_differentiableAt_sumAbsFn_node b m hm hc i)
    · by_cases hnode : t = c ⟨j, by omega⟩ ∨ t = c ⟨j + 1, by omega⟩
      · rcases hnode with rfl | rfl
        · exact Or.inl (not_differentiableAt_sumAbsFn_node b m hm hc ⟨j, by omega⟩)
        · exact Or.inl (not_differentiableAt_sumAbsFn_node b m hm hc ⟨j + 1, by omega⟩)
      · push Not at hnode
        right
        have hlt1 : c ⟨j, by omega⟩ < t := lt_of_le_of_ne ht₁ hnode.1.symm
        have hlt2 : t < c ⟨j + 1, by omega⟩ := lt_of_le_of_ne ht₂ hnode.2
        have hno : ∀ i : Fin N, t ≠ c i := by
          intro i
          by_cases hi : (i : ℕ) ≤ j
          · exact ((hc.monotone hi).trans_lt hlt1).ne'
          · have hi' : j + 1 ≤ (i : ℕ) := by omega
            exact (hlt2.trans_le (hc.monotone hi')).ne
        rw [(hasDerivAt_sumAbsFn_of_not_node b m hm t hno).deriv]
        have hL_eq : Finset.univ.filter (fun i : Fin N ↦ c i < t) =
            Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            by_contra hgt
            have : t < c i := hlt2.trans_le (hc.monotone (by change j + 1 ≤ (i : ℕ); omega))
            linarith
          · intro hi
            exact (hc.monotone hi).trans_lt hlt1
        have hR_eq : Finset.univ.filter (fun i : Fin N ↦ t < c i) =
            Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            by_contra hle
            have : c i < t := (hc.monotone (by change (i : ℕ) ≤ j; omega)).trans_lt hlt1
            linarith
          · intro hi
            exact hlt2.trans_le (hc.monotone (by change j + 1 ≤ (i : ℕ); omega))
        rw [hL_eq, hR_eq]
        simpa [intervalSlope_def, sumLe, sumGt] using hj

private lemma sumAbsFn_left_bound {N : ℕ} (b m : Fin N → ℝ) (hm : ∀ i, m i ≠ 0)
    (hc : StrictMono fun i ↦ b i / m i) (k : Fin N) {t : ℝ} (ht : t ≤ b k / m k) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k ≤ i), |m i| -
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < k), |m i|) * (b k / m k - t) ≤
      sumAbsFn b m t - sumAbsFn b m (b k / m k) := by
  let c : Fin N → ℝ := fun i ↦ b i / m i
  rw [sumAbsFn_eq_weighted b m hm t, sumAbsFn_eq_weighted b m hm (c k), ← Finset.sum_sub_distrib]
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N ↦ i < k) ∪
      Finset.univ.filter (fun i : Fin N ↦ k ≤ i) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge i k
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin N ↦ i < k))
      (Finset.univ.filter (fun i : Fin N ↦ k ≤ i)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact not_le_of_gt h1 h2
  conv_rhs => rw [hpart, Finset.sum_union hdisj]
  have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k ≤ i),
      (|m i| * |t - c i| - |m i| * |c k - c i|) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k ≤ i), |m i|) * (c k - t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hci : c k ≤ c i := hc.monotone hi
    rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hci)), abs_of_nonpos (sub_nonpos.mpr hci)]
    ring
  have hL := sum_weighted_diff_lower (Finset.univ.filter (fun i : Fin N ↦ i < k)) m c t (c k)
  rw [abs_of_nonpos (sub_nonpos.mpr ht), show -(t - c k) = c k - t by ring] at hL
  change (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k ≤ i), |m i| -
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < k), |m i|) * (c k - t) ≤ _
  linarith

private lemma sumAbsFn_right_bound {N : ℕ} (b m : Fin N → ℝ) (hm : ∀ i, m i ≠ 0)
    (hc : StrictMono fun i ↦ b i / m i) (k : Fin N) {t : ℝ} (ht : b k / m k ≤ t) :
    intervalSlope m k * (t - b k / m k) ≤ sumAbsFn b m t - sumAbsFn b m (b k / m k) := by
  let c : Fin N → ℝ := fun i ↦ b i / m i
  rw [sumAbsFn_eq_weighted b m hm t, sumAbsFn_eq_weighted b m hm (c k), ← Finset.sum_sub_distrib]
  have hpart : (Finset.univ : Finset (Fin N)) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (k : ℕ)) ∪
      Finset.univ.filter (fun i : Fin N ↦ (k : ℕ) < (i : ℕ)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact le_or_gt (i : ℕ) (k : ℕ)
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (k : ℕ)))
      (Finset.univ.filter (fun i : Fin N ↦ (k : ℕ) < (i : ℕ))) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  conv_rhs => rw [hpart, Finset.sum_union hdisj]
  have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (k : ℕ)),
      (|m i| * |t - c i| - |m i| * |c k - c i|) =
      sumLe m k * (t - c k) := by
    rw [sumLe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hci : c i ≤ c k := hc.monotone hi
    rw [abs_of_nonneg (sub_nonneg.mpr (hci.trans ht)), abs_of_nonneg (sub_nonneg.mpr hci)]
    ring
  have hR := sum_weighted_diff_lower
    (Finset.univ.filter (fun i : Fin N ↦ (k : ℕ) < (i : ℕ))) m c t (c k)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hR
  change -(sumGt m k) * (t - c k) ≤ _ at hR
  rw [intervalSlope_def]
  linarith

/-- Bullet 4 of Lemma `\label{sumabslemma}`: crossing index `j` gives the global minimum at
`b j / m j`, or along `[b j / m j, b (j + 1) / m (j + 1)]` when equality holds. -/
theorem sumAbsFn_isMinOn_of_crossing {N : ℕ} (b m : Fin N → ℝ) (hm : ∀ i, m i ≠ 0)
    (hc : StrictMono fun i ↦ b i / m i) {j : Fin N}
    (hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), |m i| <
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j ≤ i), |m i|)
    (hge : 0 ≤ intervalSlope m j) :
    (0 < intervalSlope m j → {t | IsMinOn (sumAbsFn b m) Set.univ t} = {b j / m j}) ∧
    (intervalSlope m j = 0 →
      ∃ (hj : (j : ℕ) + 1 < N),
        {t | IsMinOn (sumAbsFn b m) Set.univ t} =
          Set.Icc (b j / m j) (b ⟨(j : ℕ) + 1, hj⟩ / m ⟨(j : ℕ) + 1, hj⟩)) := by
  let c : Fin N → ℝ := fun i ↦ b i / m i
  have hmin_cj : IsMinOn (sumAbsFn b m) Set.univ (c j) := by
    rw [isMinOn_univ_iff]
    intro t
    rcases le_total t (c j) with ht | ht
    · have hb := sumAbsFn_left_bound b m hm hc j ht
      have hpos : 0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j ≤ i), |m i| -
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), |m i|) * (c j - t) :=
        mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr ht)
      linarith
    · have hb := sumAbsFn_right_bound b m hm hc j ht
      have hpos : 0 ≤ intervalSlope m j * (t - c j) := mul_nonneg hge (sub_nonneg.mpr ht)
      linarith
  constructor
  · intro hstrict
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro ht
      have heq : sumAbsFn b m t = sumAbsFn b m (c j) :=
        le_antisymm ((isMinOn_univ_iff.mp ht) (c j)) ((isMinOn_univ_iff.mp hmin_cj) t)
      rcases lt_trichotomy t (c j) with hlt' | rfl | hgt'
      · have hb := sumAbsFn_left_bound b m hm hc j hlt'.le
        rw [heq, sub_self] at hb
        have hpos : 0 < (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j ≤ i), |m i| -
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), |m i|) * (c j - t) :=
          mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt')
        linarith
      · rfl
      · have hb := sumAbsFn_right_bound b m hm hc j hgt'.le
        rw [heq, sub_self] at hb
        have hpos : 0 < intervalSlope m j * (t - c j) := mul_pos hstrict (sub_pos.mpr hgt')
        linarith
    · rintro rfl
      exact hmin_cj
  · intro his0
    have hj_lt : (j : ℕ) + 1 < N := by
      by_contra hbad
      have hnot : Finset.univ.filter (fun i : Fin N ↦ (j : ℕ) < (i : ℕ)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hsum0 : sumGt m j = 0 := by rw [sumGt, hnot, Finset.sum_empty]
      have hj_in : j ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (j : ℕ)) := by simp
      have hpos : 0 < sumLe m j :=
        Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j, hj_in, abs_pos.mpr (hm j)⟩
      rw [intervalSlope_def, hsum0, sub_zero] at his0
      linarith
    refine ⟨hj_lt, ?_⟩
    let j₁ : Fin N := ⟨(j : ℕ) + 1, hj_lt⟩
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · intro ht
      have heq_t : sumAbsFn b m t = sumAbsFn b m (c j) :=
        le_antisymm ((isMinOn_univ_iff.mp ht) (c j)) ((isMinOn_univ_iff.mp hmin_cj) t)
      constructor
      · by_contra hlt_cj
        push Not at hlt_cj
        have hb := sumAbsFn_left_bound b m hm hc j hlt_cj.le
        rw [heq_t, sub_self] at hb
        have hpos : 0 < (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j ≤ i), |m i| -
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), |m i|) * (c j - t) :=
          mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt_cj)
        linarith
      · by_contra hgt_cj1
        push Not at hgt_cj1
        have hslope1 : 0 < intervalSlope m j₁ := by
          have := intervalSlope_strictMono hm (by change (j : ℕ) < j₁; exact Nat.lt_succ_self _)
            hj_lt
          rw [his0] at this
          exact this
        have hfj1 : sumAbsFn b m (c j₁) = sumAbsFn b m (c j) := by
          have hs := sumAbsFn_on_Icc hm hc hj_lt
            (hc (by change (j : ℕ) < (j : ℕ) + 1; exact Nat.lt_succ_self _)).le (le_refl _)
          simp only [Fin.eta] at hs
          change sumAbsFn b m (c j₁) = sumAbsFn b m (c j) + intervalSlope m j * (c j₁ - c j) at hs
          rw [his0, zero_mul, add_zero] at hs
          exact hs
        have hb := sumAbsFn_right_bound b m hm hc j₁ hgt_cj1.le
        change intervalSlope m j₁ * (t - c j₁) ≤ sumAbsFn b m t - sumAbsFn b m (c j₁) at hb
        rw [hfj1, heq_t, sub_self] at hb
        have hpos : 0 < intervalSlope m j₁ * (t - c j₁) := mul_pos hslope1 (sub_pos.mpr hgt_cj1)
        linarith
    · rintro ⟨ht₁, ht₂⟩
      have hval : sumAbsFn b m t = sumAbsFn b m (c j) := by
        have hs := sumAbsFn_on_Icc hm hc hj_lt ht₁ ht₂
        rw [his0, zero_mul, add_zero] at hs
        exact hs
      rw [isMinOn_univ_iff]
      intro u
      rw [hval]
      exact (isMinOn_univ_iff.mp hmin_cj) u

/-- Bullet 3 (global minimizer set shape) and Bullet 4 existence of crossing index when `N > 0`
and nodes are strictly increasing. -/
theorem sumAbsFn_argmin_eq_singleton_or_Icc {N : ℕ} (hN : 0 < N) (b m : Fin N → ℝ)
    (hm : ∀ i, m i ≠ 0) (hc : StrictMono fun i ↦ b i / m i) :
    (∃ j : Fin N, {t | IsMinOn (sumAbsFn b m) Set.univ t} = {b j / m j}) ∨
    (∃ (j : Fin N) (hj : (j : ℕ) + 1 < N),
      {t | IsMinOn (sumAbsFn b m) Set.univ t} =
        Set.Icc (b j / m j) (b ⟨(j : ℕ) + 1, hj⟩ / m ⟨(j : ℕ) + 1, hj⟩)) := by
  let P : Fin N → Prop := fun k ↦ 0 ≤ intervalSlope m k
  have hlast : P ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
    dsimp [P]
    rw [intervalSlope_def, sumGt, sumLe]
    have hempty : Finset.univ.filter (fun i : Fin N ↦ N - 1 < (i : ℕ)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  classical
  let S : Finset (Fin N) := Finset.univ.filter P
  have hSne : S.Nonempty := ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, by simp [S, hlast]⟩
  let j := S.min' hSne
  have hjP : P j := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hjlt : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j), |m i| <
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j ≤ i), |m i| := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · have hempty : Finset.univ.filter (fun i : Fin N ↦ i < j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hi
        have : (i : ℕ) < (j : ℕ) := hi
        omega
      rw [hempty, Finset.sum_empty]
      exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j, by simp, abs_pos.mpr (hm j)⟩
    · let jprev : Fin N := ⟨(j : ℕ) - 1, by omega⟩
      have hjprev_lt : jprev < j := Nat.sub_lt hjpos zero_lt_one
      have hnotP : ¬ P jprev := by
        intro hP
        have hle := Finset.min'_le S jprev (by simp [S, hP])
        exact (not_le_of_gt hjprev_lt) hle
      dsimp [P] at hnotP
      push Not at hnotP
      rw [intervalSlope_def, sumLe, sumGt] at hnotP
      have hL_eq : Finset.univ.filter (fun i : Fin N ↦ i < j) =
          Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ (jprev : ℕ)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (i : ℕ) < (j : ℕ) ↔ (i : ℕ) ≤ (j : ℕ) - 1
        omega
      have hR_eq : Finset.univ.filter (fun i : Fin N ↦ j ≤ i) =
          Finset.univ.filter (fun i : Fin N ↦ (jprev : ℕ) < (i : ℕ)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (j : ℕ) ≤ (i : ℕ) ↔ (j : ℕ) - 1 < (i : ℕ)
        omega
      rw [hL_eq, hR_eq]
      linarith
  obtain ⟨hstrict, heq⟩ := sumAbsFn_isMinOn_of_crossing b m hm hc hjlt hjP
  rcases lt_or_eq_of_le hjP with hlt_s | heq_s
  · exact Or.inl ⟨j, hstrict hlt_s⟩
  · obtain ⟨hj_next, hIcc⟩ := heq heq_s.symm
    exact Or.inr ⟨j, hj_next, hIcc⟩

/-- Bullet 6 (`N = 3`, strict increasing nodes, transitional slope): if `TransitionallyDominates`
holds at `j` and `b j / m j` is not the middle node (`j ≠ 1`), then `sumAbsFn b m` achieves its
global minimum along the entire closed interval between `b j / m j` and the middle node `b 1 / m 1`.
-/
theorem sumAbsFn_fin3_isMinOn_transitional (b m : Fin 3 → ℝ) (hm : ∀ i, m i ≠ 0)
    (hc : StrictMono fun i ↦ b i / m i) {j : Fin 3} (htd : TransitionallyDominates m j) :
    IsMinOn (sumAbsFn b m) Set.univ (b j / m j) ∧
      (j = 0 → ∀ t ∈ Set.Icc (b 0 / m 0) (b 1 / m 1), IsMinOn (sumAbsFn b m) Set.univ t) ∧
      (j = 2 → ∀ t ∈ Set.Icc (b 1 / m 1) (b 2 / m 2), IsMinOn (sumAbsFn b m) Set.univ t) := by
  refine ⟨sumAbsFn_isMinOn_of_transitionallyDominates b m (hm j) htd, ?_, ?_⟩
  · rintro rfl t ⟨ht₁, ht₂⟩
    have h0 : intervalSlope m 0 = 0 := by
      rw [intervalSlope_def, sumLe, sumGt]
      have hfL : Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) ≤ 0) = {0} := by
        ext i; fin_cases i <;> simp
      have hfR : Finset.univ.filter (fun i : Fin 3 ↦ 0 < (i : ℕ)) = {1, 2} := by
        ext i; fin_cases i <;> simp
      rw [hfL, hfR, Finset.sum_singleton, Finset.sum_pair (by decide)]
      rw [transitionallyDominates_def] at htd
      have hfE : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
      rw [hfE, Finset.sum_pair (by decide)] at htd
      linarith
    have hmin0 := sumAbsFn_isMinOn_of_transitionallyDominates b m (hm 0) htd
    have hval := sumAbsFn_on_Icc hm hc (by decide : 0 + 1 < 3) ht₁ ht₂
    rw [h0, zero_mul, add_zero] at hval
    rw [isMinOn_univ_iff] at hmin0 ⊢
    intro u
    rw [hval]
    exact hmin0 u
  · rintro rfl t ⟨ht₁, ht₂⟩
    have h1 : intervalSlope m 1 = 0 := by
      rw [intervalSlope_def, sumLe, sumGt]
      have hfL : Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) ≤ 1) = {0, 1} := by
        ext i; fin_cases i <;> simp
      have hfR : Finset.univ.filter (fun i : Fin 3 ↦ 1 < (i : ℕ)) = {2} := by
        ext i; fin_cases i <;> simp
      rw [hfL, hfR, Finset.sum_pair (by decide), Finset.sum_singleton]
      rw [transitionallyDominates_def] at htd
      have hfE : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
      rw [hfE, Finset.sum_pair (by decide)] at htd
      linarith
    have hmin2 := sumAbsFn_isMinOn_of_transitionallyDominates b m (hm 2) htd
    have hval1 : sumAbsFn b m (b 1 / m 1) = sumAbsFn b m (b 2 / m 2) := by
      have hs := sumAbsFn_on_Icc hm hc (by decide : 1 + 1 < 3)
        (hc (by decide : (1 : Fin 3) < 2)).le (le_refl _)
      change sumAbsFn b m (b 2 / m 2) =
        sumAbsFn b m (b 1 / m 1) + intervalSlope m 1 * (b 2 / m 2 - b 1 / m 1) at hs
      rw [h1, zero_mul, add_zero] at hs
      exact hs.symm
    have hval := sumAbsFn_on_Icc hm hc (by decide : 1 + 1 < 3) ht₁ ht₂
    change sumAbsFn b m t =
      sumAbsFn b m (b 1 / m 1) + intervalSlope m 1 * (t - b 1 / m 1) at hval
    rw [h1, zero_mul, add_zero, hval1] at hval
    rw [isMinOn_univ_iff] at hmin2 ⊢
    intro u
    rw [hval]
    exact hmin2 u

/-- Term-merging lemma: if two nonzero slopes `m₁, m₂` share the
same critical node `b₁ / m₁ = b₂ / m₂`, the sum `|b₁ - m₁ * t| + |b₂ - m₂ * t|` merges
into a single absolute-value term with slope `|m₁| + |m₂|`. -/
theorem abs_sub_mul_add_of_div_eq {b₁ m₁ b₂ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (heq : b₁ / m₁ = b₂ / m₂) (t : ℝ) :
    |b₁ - m₁ * t| + |b₂ - m₂ * t| =
      |(|m₁| + |m₂|) * (b₁ / m₁) - (|m₁| + |m₂|) * t| := by
  rw [term_eq_mul_abs hm₁, term_eq_mul_abs hm₂, ← heq]
  have hrhs : |(|m₁| + |m₂|) * (b₁ / m₁) - (|m₁| + |m₂|) * t| =
      (|m₁| + |m₂|) * |t - b₁ / m₁| := by
    have hsub : (|m₁| + |m₂|) * (b₁ / m₁) - (|m₁| + |m₂|) * t =
        -(|m₁| + |m₂|) * (t - b₁ / m₁) := by ring
    rw [hsub, abs_mul, abs_neg, abs_of_nonneg (add_nonneg (abs_nonneg m₁) (abs_nonneg m₂))]
  linarith

private lemma convexOn_isMinOn_Icc {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {u v : ℝ} (hu : IsMinOn f Set.univ u) (hv : IsMinOn f Set.univ v)
    {t : ℝ} (ht : t ∈ Set.Icc u v) : IsMinOn f Set.univ t := by
  rw [isMinOn_univ_iff] at hu hv ⊢
  rcases eq_or_lt_of_le ht.1 with rfl | hut
  · exact hu
  · rcases eq_or_lt_of_le ht.2 with rfl | htv
    · exact hv
    · have huv : 0 < v - u := by linarith
      let θ := (t - u) / (v - u)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) huv.le
      have hθ1 : 0 ≤ 1 - θ := by
        have : 1 - θ = (v - t) / (v - u) := by dsimp [θ]; field_simp [huv.ne']; ring
        rw [this]
        exact div_nonneg (by linarith) huv.le
      have hcomb : (1 - θ) • u + θ • v = t := by
        simp only [smul_eq_mul, θ]; field_simp [huv.ne']; ring
      have hconv := hf.2 (mem_univ u) (mem_univ v) hθ1 hθ0 (sub_add_cancel 1 θ)
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      have hfvu : f v = f u := le_antisymm (hv u) (hu v)
      rw [hfvu] at hconv
      intro y
      have huy := hu y
      linarith [show (1 - θ) * f u + θ * f u = f u by ring]

/-- General `N = 3` transitional-dominance interval minimum without strict node ordering:
if `TransitionallyDominates m j` holds (with `∀ i, m i ≠ 0`), then `sumAbsFn b m` achieves its
global minimum on the entire unordered closed interval between `b j / m j` and the median node. -/
theorem sumAbsFn_fin3_isMinOn_transitional_uIcc (b m : Fin 3 → ℝ) (hm : ∀ i, m i ≠ 0)
    {j : Fin 3} (htd : TransitionallyDominates m j) :
    ∀ t ∈ Set.uIcc (b j / m j) (middleOfThree (b 0 / m 0) (b 1 / m 1) (b 2 / m 2)),
      IsMinOn (sumAbsFn b m) Set.univ t := by
  have hu : IsMinOn (sumAbsFn b m) Set.univ (b j / m j) :=
    sumAbsFn_isMinOn_of_transitionallyDominates b m (hm j) htd
  have hnd : ∀ k : Fin 3, ¬ Dominates m k :=
    fun k hk ↦ not_transitionallyDominates_of_dominates hk htd
  have hv : IsMinOn (sumAbsFn b m) Set.univ
      (middleOfThree (b 0 / m 0) (b 1 / m 1) (b 2 / m 2)) :=
    sumAbsFn_fin3_isMinOn_middle b m hm hnd
  intro t ht
  rcases le_total (b j / m j) (middleOfThree (b 0 / m 0) (b 1 / m 1) (b 2 / m 2)) with
    huv | hvu
  · rw [Set.uIcc_of_le huv] at ht
    exact convexOn_isMinOn_Icc (sumAbsFn_convexOn b m) hu hv ht
  · rw [Set.uIcc_of_ge hvu] at ht
    exact convexOn_isMinOn_Icc (sumAbsFn_convexOn b m) hv hu ht

/-- Non-vacuity witness instantiating the three cases of Figure 5:
(a) dominant slope `m = ![0.8, 0.2, 0.4]` with unique global minimizer `-2`;
(b) transitional slope `m = ![0.6, 0.2, 0.4]` with global minimizing interval `[-2, 0]`;
(c) intermediate slopes `m = ![0.4, 0.2, 0.4]` with global minimizer at the middle node `0`. -/
theorem sumabslemma_fig5_witness :
    let mA : Fin 3 → ℝ := ![0.8, 0.2, 0.4]
    let bA : Fin 3 → ℝ := ![-1.6, 0, 0.6]
    let mB : Fin 3 → ℝ := ![0.6, 0.2, 0.4]
    let bB : Fin 3 → ℝ := ![-1.2, 0, 0.6]
    let mC : Fin 3 → ℝ := ![0.4, 0.2, 0.4]
    let bC : Fin 3 → ℝ := ![-0.8, 0, 0.6]
    (Dominates mA 0 ∧ IsMinOn (sumAbsFn bA mA) Set.univ (-2) ∧
      ∀ t, sumAbsFn bA mA t = sumAbsFn bA mA (-2) → t = -2) ∧
    (TransitionallyDominates mB 0 ∧
      ∀ t ∈ Set.Icc (-2 : ℝ) 0, IsMinOn (sumAbsFn bB mB) Set.univ t) ∧
    ((∀ j : Fin 3, ¬ Dominates mC j) ∧ (∀ j : Fin 3, ¬ TransitionallyDominates mC j) ∧
      IsMinOn (sumAbsFn bC mC) Set.univ 0) := by
  intro mA bA mB bB mC bC
  have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hdomA : Dominates mA 0 := by
    rw [dominates_def, he0, Finset.sum_pair (by decide)]
    norm_num [mA]
  obtain ⟨hminA, huniqA⟩ := sumAbsFn_isMinOn_of_dominates bA mA hdomA
  have hdivA : bA 0 / mA 0 = -2 := by norm_num [bA, mA]
  rw [hdivA] at hminA huniqA
  have htdB : TransitionallyDominates mB 0 := by
    rw [transitionallyDominates_def, he0, Finset.sum_pair (by decide)]
    norm_num [mB]
  have hmB : ∀ i : Fin 3, mB i ≠ 0 := by intro i; fin_cases i <;> norm_num [mB]
  have hminB := sumAbsFn_fin3_isMinOn_transitional_uIcc bB mB hmB htdB
  have hdivB : bB 0 / mB 0 = -2 := by norm_num [bB, mB]
  have hmidB : middleOfThree (bB 0 / mB 0) (bB 1 / mB 1) (bB 2 / mB 2) = 0 := by
    norm_num [bB, mB, middleOfThree_def]
  rw [hmidB, hdivB, Set.uIcc_of_le (by norm_num)] at hminB
  have hndC : ∀ j : Fin 3, ¬ Dominates mC j := by
    intro j
    fin_cases j
    · change ¬ Dominates mC 0; rw [dominates_def, he0, Finset.sum_pair (by decide)]; norm_num [mC]
    · change ¬ Dominates mC 1; rw [dominates_def, he1, Finset.sum_pair (by decide)]; norm_num [mC]
    · change ¬ Dominates mC 2; rw [dominates_def, he2, Finset.sum_pair (by decide)]; norm_num [mC]
  have hntdC : ∀ j : Fin 3, ¬ TransitionallyDominates mC j := by
    intro j
    fin_cases j
    · change ¬ TransitionallyDominates mC 0
      rw [transitionallyDominates_def, he0, Finset.sum_pair (by decide)]; norm_num [mC]
    · change ¬ TransitionallyDominates mC 1
      rw [transitionallyDominates_def, he1, Finset.sum_pair (by decide)]; norm_num [mC]
    · change ¬ TransitionallyDominates mC 2
      rw [transitionallyDominates_def, he2, Finset.sum_pair (by decide)]; norm_num [mC]
  have hmC : ∀ i : Fin 3, mC i ≠ 0 := by intro i; fin_cases i <;> norm_num [mC]
  have hminC := sumAbsFn_fin3_isMinOn_middle bC mC hmC hndC
  have hmidC : middleOfThree (bC 0 / mC 0) (bC 1 / mC 1) (bC 2 / mC 2) = 0 := by
    norm_num [bC, mC, middleOfThree_def]
  rw [hmidC] at hminC
  exact ⟨⟨hdomA, hminA, huniqA⟩, ⟨htdB, hminB⟩, ⟨hndC, hntdC, hminC⟩⟩

end SumAbsLemma

end Papers.arxiv_2207_07865
