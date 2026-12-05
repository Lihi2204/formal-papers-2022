module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco de Angelis, "Exact bounds on the
   amplitude and phase of the interval discrete Fourier transform in polynomial time",
   arXiv:2205.13978 (v1), https://arxiv.org/abs/2205.13978v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2205_13978.Defs

import Mathlib.Tactic

/-!
# Rectangular Complex Intervals, Amplitude, Phase, and Arithmetic (`arXiv:2205.13978`)

This module formalizes Section 2.4 of Marco de Angelis, *"Exact bounds on the amplitude and phase
of the interval discrete Fourier transform in polynomial time"* (`arXiv:2205.13978`) in Lean under
standard Lean axioms, including:

* **Minkowski finite sums of complex intervals**: `coe_finset_sum_complexInterval`.
* **Interval amplitude and Discrepancy Note 2**: `paperFlawedAmplitudeInterval`,
  `erratum2_amplitude_branch_ambiguity`, `erratum2_amplitude_off_origin_counterexample`,
  `erratum2_repaired_amplitude`, `repaired_amplitudeInterval_eq_vertex_cases`.
* **Scalar and interval argument/phase and Discrepancy Note 3**: `complex_arg_neg_real`,
  `complex_arg_eq_two_arctan`, `erratum3_argument_branchCut_counterexample`,
  `erratum3_repaired_argument_iff`, `erratum3_repaired_argument_branchCut`,
  `erratum3_branchCut_of_not_slit`, `complexInterval_arg_surj_of_zero_mem_interior`.
* **Vertex and diagonal characterizations of complex interval `+` and `-`**:
  `coe_complexInterval_eq_convexHull_vertices`, `complexInterval_add_eq_convexHull_vertices`,
  `complexInterval_sub_eq_convexHull_vertices`, `complexInterval_add_vertices`,
  `complexInterval_sub_vertices`, `complexInterval_add_eq_intervalRange_diag`,
  `complexInterval_sub_eq_intervalRange_diag`, `complexInterval_add_eq_intervalRange_pairs`,
  `complexInterval_sub_eq_intervalRange_pairs`.
* **Real-interval times complex scalar multiplication and Discrepancy Note 4**:
  `paperFlawedComplexMul`, `paperFlawedComplexMul_def`, `erratum4_complexMul_counterexample`,
  `erratum4_repaired_complexSmulReal_mem`, `complexSmulReal_eq_intervalRange`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Papers.arxiv_2205_13978

namespace Papers.arxiv_2205_13978

/-! ### Section 2.4: Rectangular complex intervals, amplitude, phase, and Discrepancy Notes 2--4 -/

private lemma coe_zero_complexInterval :
    ((0 : ComplexInterval) : Set ℂ) = (0 : Set ℂ) := by
  ext z
  rw [SetLike.mem_coe, ComplexInterval.mem_zero_iff]
  rfl

@[simp, norm_cast]
theorem coe_finset_sum_complexInterval {ι : Type*} (s : Finset ι) (f : ι → ComplexInterval) :
    ((∑ i ∈ s, f i : ComplexInterval) : Set ℂ) = ∑ i ∈ s, (f i : Set ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero_complexInterval]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ComplexInterval.coe_add, ih]

private lemma vertices_zero_eq (I : ComplexInterval) :
    I.vertices 0 = ⟨I.re.fst, I.im.fst⟩ := rfl

private lemma vertices_one_eq (I : ComplexInterval) :
    I.vertices 1 = ⟨I.re.snd, I.im.fst⟩ := rfl

private lemma vertices_two_eq (I : ComplexInterval) :
    I.vertices 2 = ⟨I.re.snd, I.im.snd⟩ := rfl

private lemma vertices_three_eq (I : ComplexInterval) :
    I.vertices 3 = ⟨I.re.fst, I.im.snd⟩ := rfl

/-- Piecewise interval amplitude formula with overlapping sequential branches (`0 ∉ I`, `0 ∈ I`,
`0 ∈ I.re`, `0 ∈ I.im`), formalized to exhibit its ambiguity and off-axis failure. -/
noncomputable def paperFlawedAmplitudeInterval (I : ComplexInterval) : RealInterval := by
  classical
  let minA := min (min ‖I.vertices 0‖ ‖I.vertices 1‖) (min ‖I.vertices 2‖ ‖I.vertices 3‖)
  let maxA := max (max ‖I.vertices 0‖ ‖I.vertices 1‖) (max ‖I.vertices 2‖ ‖I.vertices 3‖)
  let minA₁ := min ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖
  let minA₂ := min ‖(⟨I.re.fst, 0⟩ : ℂ)‖ ‖(⟨I.re.snd, 0⟩ : ℂ)‖
  have h1 : minA ≤ maxA := le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have h2 : 0 ≤ maxA := le_trans (norm_nonneg _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h3 : minA₁ ≤ maxA := by
    refine le_trans (min_le_left _ _) ?_
    have hle : ‖(⟨0, I.im.fst⟩ : ℂ)‖ ≤ ‖I.vertices 0‖ := by
      have him : |(I.vertices 0).im| ≤ ‖I.vertices 0‖ := Complex.abs_im_le_norm (I.vertices 0)
      have h0im : (I.vertices 0).im = I.im.fst := rfl
      have h0 : ‖(⟨0, I.im.fst⟩ : ℂ)‖ = |(I.vertices 0).im| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h0im]
        simp [Real.sqrt_sq_eq_abs]
      exact h0.le.trans him
    exact le_trans hle (le_trans (le_max_left _ _) (le_max_left _ _))
  have h4 : minA₂ ≤ maxA := by
    refine le_trans (min_le_left _ _) ?_
    have hle : ‖(⟨I.re.fst, 0⟩ : ℂ)‖ ≤ ‖I.vertices 0‖ := by
      have hre : |(I.vertices 0).re| ≤ ‖I.vertices 0‖ := Complex.abs_re_le_norm (I.vertices 0)
      have h0re : (I.vertices 0).re = I.re.fst := rfl
      have h0 : ‖(⟨I.re.fst, 0⟩ : ℂ)‖ = |(I.vertices 0).re| := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h0re]
        simp [Real.sqrt_sq_eq_abs]
      exact h0.le.trans hre
    exact le_trans hle (le_trans (le_max_left _ _) (le_max_left _ _))
  exact if _ : (0 : ℂ) ∉ I then ⟨(minA, maxA), h1⟩
    else if _ : (0 : ℂ) ∈ I then ⟨(0, maxA), h2⟩
    else if _ : (0 : ℝ) ∈ I.re then ⟨(minA₁, maxA), h3⟩
    else ⟨(minA₂, maxA), h4⟩

/-- Branch-ambiguity counterexample for the piecewise amplitude formula:
on `I = [-1, 1] + i[-1, 1]`, both `0 ∈ I` and `0 ∈ I.re` hold simultaneously, while the
`0 ∈ I.re` branch yields `[1, √2] ≠ I.amplitudeSet`. -/
theorem erratum2_amplitude_branch_ambiguity :
    let I : ComplexInterval := ⟨⟨(-1, 1), by norm_num⟩, ⟨(-1, 1), by norm_num⟩⟩
    (0 : ℂ) ∈ I ∧ (0 : ℝ) ∈ I.re ∧
      let minA₁ := min ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖
      let maxA := max (max ‖I.vertices 0‖ ‖I.vertices 1‖)
        (max ‖I.vertices 2‖ ‖I.vertices 3‖)
      minA₁ = 1 ∧ maxA = √2 ∧ Set.Icc minA₁ maxA ≠ I.amplitudeSet := by
  intro I
  have h0I : (0 : ℂ) ∈ I :=
    ⟨⟨by norm_num [I], by norm_num [I]⟩, ⟨by norm_num [I], by norm_num [I]⟩⟩
  have h0re : (0 : ℝ) ∈ I.re := ⟨by norm_num [I], by norm_num [I]⟩
  have hn0 : ‖I.vertices 0‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_zero_eq]
    norm_num [I]
  have hn1 : ‖I.vertices 1‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_one_eq]
    norm_num [I]
  have hn2 : ‖I.vertices 2‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_two_eq]
    norm_num [I]
  have hn3 : ‖I.vertices 3‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_three_eq]
    norm_num [I]
  have hmin1 : min ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num [I]
  have hmax : max (max ‖I.vertices 0‖ ‖I.vertices 1‖)
      (max ‖I.vertices 2‖ ‖I.vertices 3‖) = √2 := by
    rw [hn0, hn1, hn2, hn3]
    simp
  refine ⟨h0I, h0re, hmin1, hmax, ?_⟩
  intro heq
  have h0amp : (0 : ℝ) ∈ I.amplitudeSet := ⟨0, h0I, norm_zero⟩
  rw [← heq, hmin1] at h0amp
  norm_num at h0amp

/-- Off-origin counterexample for the piecewise amplitude formula: on `I = [-1, 1] + i[2, 3]`,
`0 ∉ I` holds, yet `2 = ‖2 * i‖ ∈ I.amplitudeSet` is strictly smaller than the minimum vertex
amplitude `√5` returned by `paperFlawedAmplitudeInterval I`. -/
theorem erratum2_amplitude_off_origin_counterexample :
    let I : ComplexInterval := ⟨⟨(-1, 1), by norm_num⟩, ⟨(2, 3), by norm_num⟩⟩
    (0 : ℂ) ∉ I ∧
      ‖2 * Complex.I‖ = 2 ∧
      (2 : ℝ) ∈ I.amplitudeSet ∧
      (paperFlawedAmplitudeInterval I).fst = √5 ∧
      (2 : ℝ) < (paperFlawedAmplitudeInterval I).fst ∧
      (2 : ℝ) ∉ paperFlawedAmplitudeInterval I ∧
      (paperFlawedAmplitudeInterval I : Set ℝ) ≠ I.amplitudeSet := by
  intro I
  have h0 : (0 : ℂ) ∉ I := by
    rintro ⟨_, him⟩
    norm_num [I] at him
  have hnorm2I : ‖2 * Complex.I‖ = 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hmem2I : 2 * Complex.I ∈ I := by
    refine ⟨⟨by norm_num [I], by norm_num [I]⟩, ⟨by norm_num [I], by norm_num [I]⟩⟩
  have h2amp : (2 : ℝ) ∈ I.amplitudeSet := ⟨2 * Complex.I, hmem2I, hnorm2I⟩
  have hn0 : ‖I.vertices 0‖ = √5 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_zero_eq]
    norm_num [I]
  have hn1 : ‖I.vertices 1‖ = √5 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_one_eq]
    norm_num [I]
  have hn2 : ‖I.vertices 2‖ = √10 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_two_eq]
    norm_num [I]
  have hn3 : ‖I.vertices 3‖ = √10 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, vertices_three_eq]
    norm_num [I]
  have hfst : (paperFlawedAmplitudeInterval I).fst = √5 := by
    dsimp only [paperFlawedAmplitudeInterval]
    rw [dite_eq_left h0]
    change min (min ‖I.vertices 0‖ ‖I.vertices 1‖) (min ‖I.vertices 2‖ ‖I.vertices 3‖) = √5
    rw [hn0, hn1, hn2, hn3, min_self, min_self, min_eq_left]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2lt : (2 : ℝ) < (paperFlawedAmplitudeInterval I).fst := by
    rw [hfst, show (2 : ℝ) = √4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnotmem : (2 : ℝ) ∉ paperFlawedAmplitudeInterval I := by
    intro hm
    exact h2lt.not_ge hm.1
  refine ⟨h0, hnorm2I, h2amp, hfst, h2lt, hnotmem, ?_⟩
  intro heq
  apply hnotmem
  rw [← SetLike.mem_coe, heq]
  exact h2amp

/-- Repaired exact amplitude characterization: `ComplexInterval.amplitudeInterval` equals
`I.amplitudeSet = {‖z‖ | z ∈ I}` for every rectangular complex interval `I`. -/
theorem erratum2_repaired_amplitude (I : ComplexInterval) :
    (I.amplitudeInterval : Set ℝ) = I.amplitudeSet :=
  I.coe_amplitudeInterval

private lemma max_sq_eq_max_abs_sq (a b : ℝ) :
    max (a ^ 2) (b ^ 2) = (max |a| |b|) ^ 2 := by
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h, sq_abs, max_eq_right]
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  · rw [max_eq_left h, sq_abs, max_eq_left]
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]

private lemma min_sq_eq_min_abs_sq (a b : ℝ) :
    min (a ^ 2) (b ^ 2) = (min |a| |b|) ^ 2 := by
  rcases le_total |a| |b| with h | h
  · rw [min_eq_left h, sq_abs, min_eq_left]
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  · rw [min_eq_right h, sq_abs, min_eq_right]
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]

private lemma max_vertex_norm_eq (I : ComplexInterval) :
    max (max ‖I.vertices 0‖ ‖I.vertices 1‖) (max ‖I.vertices 2‖ ‖I.vertices 3‖) =
      √((max |I.re.fst| |I.re.snd|) ^ 2 + (max |I.im.fst| |I.im.snd|) ^ 2) := by
  rw [vertices_zero_eq, vertices_one_eq, vertices_two_eq, vertices_three_eq,
    Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
    Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [← Monotone.map_max Real.sqrt_monotone]
  congr 1
  rw [← max_add, ← max_add, max_comm (I.re.snd ^ 2) (I.re.fst ^ 2), ← add_max,
    max_sq_eq_max_abs_sq, max_sq_eq_max_abs_sq]

private lemma min_vertex_norm_eq (I : ComplexInterval) :
    min (min ‖I.vertices 0‖ ‖I.vertices 1‖) (min ‖I.vertices 2‖ ‖I.vertices 3‖) =
      √((min |I.re.fst| |I.re.snd|) ^ 2 + (min |I.im.fst| |I.im.snd|) ^ 2) := by
  rw [vertices_zero_eq, vertices_one_eq, vertices_two_eq, vertices_three_eq,
    Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
    Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [← Monotone.map_min Real.sqrt_monotone]
  congr 1
  rw [← min_add, ← min_add, min_comm (I.re.snd ^ 2) (I.re.fst ^ 2), ← add_min,
    min_sq_eq_min_abs_sq, min_sq_eq_min_abs_sq]

private lemma eq_Icc_of_coe_eq {J : RealInterval} {m M : ℝ}
    (hm : m ∈ (J : Set ℝ)) (hM : M ∈ (J : Set ℝ))
    (hbound : ∀ x ∈ (J : Set ℝ), m ≤ x ∧ x ≤ M) :
    (J : Set ℝ) = Set.Icc m M := by
  have h1 : m = J.fst := le_antisymm (hbound J.fst ⟨le_rfl, J.fst_le_snd⟩).1 hm.1
  have h2 : M = J.snd := le_antisymm hM.2 (hbound J.snd ⟨J.fst_le_snd, le_rfl⟩).2
  rw [NonemptyInterval.coe_def, h1, h2]

private lemma abs_le_max_abs_of_mem {x : RealInterval} {u : ℝ} (hu : u ∈ x) :
    |u| ≤ max |x.fst| |x.snd| := by
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg (le_max_left |x.fst| |x.snd|))
      (le_trans (neg_abs_le x.fst) hu.1)
  · exact le_trans hu.2 (le_trans (le_abs_self x.snd) (le_max_right |x.fst| |x.snd|))

private lemma min_abs_le_abs_of_not_zero_mem {x : RealInterval} (h0 : (0 : ℝ) ∉ x)
    {u : ℝ} (hu : u ∈ x) : min |x.fst| |x.snd| ≤ |u| := by
  have hdisj : 0 < x.fst ∨ x.snd < 0 := by
    by_contra h
    push Not at h
    exact h0 ⟨h.1, h.2⟩
  rcases hdisj with hpos | hneg
  · have hu_pos : 0 < u := lt_of_lt_of_le hpos hu.1
    calc
      min |x.fst| |x.snd| ≤ |x.fst| := min_le_left _ _
      _ = x.fst := abs_of_pos hpos
      _ ≤ u := hu.1
      _ = |u| := (abs_of_pos hu_pos).symm
  · have hu_neg : u < 0 := lt_of_le_of_lt hu.2 hneg
    calc
      min |x.fst| |x.snd| ≤ |x.snd| := min_le_right _ _
      _ = -x.snd := abs_of_neg hneg
      _ ≤ -u := neg_le_neg hu.2
      _ = |u| := (abs_of_neg hu_neg).symm

/-- Explicit four-case vertex and axis-endpoint characterization of `I.amplitudeInterval` across
the four mutually disjoint sign regimes for `(0 : ℝ) ∈ I.re` and `(0 : ℝ) ∈ I.im`. -/
theorem repaired_amplitudeInterval_eq_vertex_cases (I : ComplexInterval) :
    let minA := min (min ‖I.vertices 0‖ ‖I.vertices 1‖) (min ‖I.vertices 2‖ ‖I.vertices 3‖)
    let maxA := max (max ‖I.vertices 0‖ ‖I.vertices 1‖) (max ‖I.vertices 2‖ ‖I.vertices 3‖)
    let minA₁ := min ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖
    let minA₂ := min ‖(⟨I.re.fst, 0⟩ : ℂ)‖ ‖(⟨I.re.snd, 0⟩ : ℂ)‖
    (((0 : ℝ) ∉ I.re ∧ (0 : ℝ) ∉ I.im) → (I.amplitudeInterval : Set ℝ) = Set.Icc minA maxA) ∧
    (((0 : ℝ) ∈ I.re ∧ (0 : ℝ) ∈ I.im) → (I.amplitudeInterval : Set ℝ) = Set.Icc 0 maxA) ∧
    (((0 : ℝ) ∈ I.re ∧ (0 : ℝ) ∉ I.im) → (I.amplitudeInterval : Set ℝ) = Set.Icc minA₁ maxA) ∧
    (((0 : ℝ) ∉ I.re ∧ (0 : ℝ) ∈ I.im) → (I.amplitudeInterval : Set ℝ) = Set.Icc minA₂ maxA) := by
  intro minA maxA minA₁ minA₂
  have hmax : maxA = √((max |I.re.fst| |I.re.snd|) ^ 2 + (max |I.im.fst| |I.im.snd|) ^ 2) :=
    max_vertex_norm_eq I
  have hmin : minA = √((min |I.re.fst| |I.re.snd|) ^ 2 + (min |I.im.fst| |I.im.snd|) ^ 2) :=
    min_vertex_norm_eq I
  have hmin1 : minA₁ = min |I.im.fst| |I.im.snd| := by
    change min ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖ = min |I.im.fst| |I.im.snd|
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Real.sqrt_sq_eq_abs]
  have hmin2 : minA₂ = min |I.re.fst| |I.re.snd| := by
    change min ‖(⟨I.re.fst, 0⟩ : ℂ)‖ ‖(⟨I.re.snd, 0⟩ : ℂ)‖ = min |I.re.fst| |I.re.snd|
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Real.sqrt_sq_eq_abs]
  have hmax_mem : maxA ∈ (I.amplitudeInterval : Set ℝ) := by
    rw [I.coe_amplitudeInterval]
    rcases max_choice (max ‖I.vertices 0‖ ‖I.vertices 1‖)
        (max ‖I.vertices 2‖ ‖I.vertices 3‖) with h1 | h1
    · rcases max_choice ‖I.vertices 0‖ ‖I.vertices 1‖ with h2 | h2
      · exact ⟨I.vertices 0, I.vertex_mem 0, (h1.trans h2).symm⟩
      · exact ⟨I.vertices 1, I.vertex_mem 1, (h1.trans h2).symm⟩
    · rcases max_choice ‖I.vertices 2‖ ‖I.vertices 3‖ with h2 | h2
      · exact ⟨I.vertices 2, I.vertex_mem 2, (h1.trans h2).symm⟩
      · exact ⟨I.vertices 3, I.vertex_mem 3, (h1.trans h2).symm⟩
  have hle_max : ∀ z ∈ I, ‖z‖ ≤ maxA := by
    intro z hz
    rw [hmax, Complex.norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_le_sqrt
    have hre := abs_le_max_abs_of_mem hz.1
    have him := abs_le_max_abs_of_mem hz.2
    nlinarith [abs_nonneg z.re, abs_nonneg z.im, sq_abs z.re, sq_abs z.im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hre, him⟩
    have hmin_mem : minA ∈ (I.amplitudeInterval : Set ℝ) := by
      rw [I.coe_amplitudeInterval]
      rcases min_choice (min ‖I.vertices 0‖ ‖I.vertices 1‖)
          (min ‖I.vertices 2‖ ‖I.vertices 3‖) with h1 | h1
      · rcases min_choice ‖I.vertices 0‖ ‖I.vertices 1‖ with h2 | h2
        · exact ⟨I.vertices 0, I.vertex_mem 0, (h1.trans h2).symm⟩
        · exact ⟨I.vertices 1, I.vertex_mem 1, (h1.trans h2).symm⟩
      · rcases min_choice ‖I.vertices 2‖ ‖I.vertices 3‖ with h2 | h2
        · exact ⟨I.vertices 2, I.vertex_mem 2, (h1.trans h2).symm⟩
        · exact ⟨I.vertices 3, I.vertex_mem 3, (h1.trans h2).symm⟩
    refine eq_Icc_of_coe_eq hmin_mem hmax_mem ?_
    intro x hx
    rw [I.coe_amplitudeInterval] at hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨?_, hle_max z hz⟩
    rw [hmin, Complex.norm_eq_sqrt_sq_add_sq]
    apply Real.sqrt_le_sqrt
    have hre' := min_abs_le_abs_of_not_zero_mem hre hz.1
    have him' := min_abs_le_abs_of_not_zero_mem him hz.2
    have hre_nn : 0 ≤ min |I.re.fst| |I.re.snd| := le_min (abs_nonneg _) (abs_nonneg _)
    have him_nn : 0 ≤ min |I.im.fst| |I.im.snd| := le_min (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs z.re, sq_abs z.im]
  · rintro ⟨hre, him⟩
    have h0_mem : (0 : ℝ) ∈ (I.amplitudeInterval : Set ℝ) := by
      rw [I.coe_amplitudeInterval]
      exact ⟨0, ⟨hre, him⟩, norm_zero⟩
    refine eq_Icc_of_coe_eq h0_mem hmax_mem ?_
    intro x hx
    rw [I.coe_amplitudeInterval] at hx
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨norm_nonneg z, hle_max z hz⟩
  · rintro ⟨hre, him⟩
    have hmin1_mem : minA₁ ∈ (I.amplitudeInterval : Set ℝ) := by
      rw [I.coe_amplitudeInterval]
      rcases min_choice ‖(⟨0, I.im.fst⟩ : ℂ)‖ ‖(⟨0, I.im.snd⟩ : ℂ)‖ with h1 | h1
      · exact ⟨⟨0, I.im.fst⟩, ⟨hre, ⟨le_rfl, I.im.fst_le_snd⟩⟩, h1.symm⟩
      · exact ⟨⟨0, I.im.snd⟩, ⟨hre, ⟨I.im.fst_le_snd, le_rfl⟩⟩, h1.symm⟩
    refine eq_Icc_of_coe_eq hmin1_mem hmax_mem ?_
    intro x hx
    rw [I.coe_amplitudeInterval] at hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨?_, hle_max z hz⟩
    rw [hmin1]
    exact (min_abs_le_abs_of_not_zero_mem him hz.2).trans (Complex.abs_im_le_norm z)
  · rintro ⟨hre, him⟩
    have hmin2_mem : minA₂ ∈ (I.amplitudeInterval : Set ℝ) := by
      rw [I.coe_amplitudeInterval]
      rcases min_choice ‖(⟨I.re.fst, 0⟩ : ℂ)‖ ‖(⟨I.re.snd, 0⟩ : ℂ)‖ with h1 | h1
      · exact ⟨⟨I.re.fst, 0⟩, ⟨⟨le_rfl, I.re.fst_le_snd⟩, him⟩, h1.symm⟩
      · exact ⟨⟨I.re.snd, 0⟩, ⟨⟨I.re.fst_le_snd, le_rfl⟩, him⟩, h1.symm⟩
    refine eq_Icc_of_coe_eq hmin2_mem hmax_mem ?_
    intro x hx
    rw [I.coe_amplitudeInterval] at hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨?_, hle_max z hz⟩
    rw [hmin2]
    exact (min_abs_le_abs_of_not_zero_mem hre hz.1).trans (Complex.abs_re_le_norm z)

/-- Principal argument of a negative real number `⟨u, 0⟩` (`u < 0`) is `π`. -/
theorem complex_arg_neg_real {u : ℝ} (hu : u < 0) :
    Complex.arg ⟨u, 0⟩ = Real.pi :=
  Complex.arg_eq_pi_iff.mpr ⟨hu, rfl⟩

/-- Half-angle arctangent formula for the principal argument away from the non-positive real
ray: for `z` with `0 < z.re` or `z.im ≠ 0`, `arg z = 2 * arctan (z.im / (‖z‖ + z.re))`. -/
theorem complex_arg_eq_two_arctan {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) :
    Complex.arg z = 2 * Real.arctan (z.im / (‖z‖ + z.re)) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden : ‖z‖ + z.re ≠ 0 := by
    intro h0
    have hre_eq : z.re = -‖z‖ := by linarith
    have him0 : z.im = 0 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z
      nlinarith
    rcases hz with hpos | hne
    · linarith
    · exact hne him0
  have harg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (hz.imp_left le_of_lt)
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hθ1 : -(Real.pi / 2) < z.arg / 2 := by linarith
  have hθ2 : z.arg / 2 < Real.pi / 2 := by linarith
  set θ : ℝ := z.arg / 2
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  have htan : Real.tan θ = z.im / (‖z‖ + z.re) := by
    have hsin_eq : Real.sin z.arg = 2 * Real.sin θ * Real.cos θ := by
      simpa [θ, two_mul, add_halves] using Real.sin_two_mul θ
    have hcos_eq : 1 + Real.cos z.arg = 2 * Real.cos θ ^ 2 := by
      have h2' : Real.cos z.arg = 2 * Real.cos θ ^ 2 - 1 := by
        simpa [θ, two_mul, add_halves] using Real.cos_two_mul θ
      linarith
    have htan_div : Real.tan θ = Real.sin z.arg / (1 + Real.cos z.arg) := by
      rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
      field_simp [hcos_pos.ne']
    rw [htan_div, Complex.sin_arg, Complex.cos_arg hz0]
    field_simp [hnorm_pos.ne', hden]
  calc
    z.arg = 2 * θ := by ring
    _ = 2 * Real.arctan (Real.tan θ) := by rw [Real.arctan_tan hθ1 hθ2]
    _ = 2 * Real.arctan (z.im / (‖z‖ + z.re)) := by rw [htan]

/-- Branch-cut counterexample for the vertex argument interval: `I = [-2, -1] + i[-1, 1]`
satisfies `0 ∉ I`, yet `I.argSet = (-π, -3π/4] ∪ [3π/4, π] ≠ [minVertexArg I, maxVertexArg I]`. -/
theorem erratum3_argument_branchCut_counterexample :
    let I : ComplexInterval := ⟨⟨(-2, -1), by norm_num⟩, ⟨(-1, 1), by norm_num⟩⟩
    (0 : ℂ) ∉ I ∧
      I.argSet = Set.Ioc (-Real.pi) (-(3 * Real.pi / 4)) ∪ Set.Icc (3 * Real.pi / 4) Real.pi ∧
      I.argSet ≠ Set.Icc (ComplexInterval.minVertexArg I) (ComplexInterval.maxVertexArg I) := by
  intro I
  have h0 : (0 : ℂ) ∉ I := by
    rintro ⟨hre, _⟩
    norm_num [I] at hre
  have hbranch := ComplexInterval.argSet_branchCut_eq I
    (by norm_num [I]) (by norm_num [I]) (by norm_num [I])
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have harg_neg : Complex.arg ⟨I.re.snd, I.im.fst⟩ = -(3 * Real.pi / 4) := by
    have hcos : Real.cos (-(3 * Real.pi / 4)) = -√2 / 2 := by
      rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    have hsin : Real.sin (-(3 * Real.pi / 4)) = -√2 / 2 := by
      rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
      ring
    have hrep : (√2 : ℂ) * (Complex.cos ↑(-(3 * Real.pi / 4)) +
        Complex.sin ↑(-(3 * Real.pi / 4)) * Complex.I) = ⟨I.re.snd, I.im.fst⟩ := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        calc
          √2 * (-√2 / 2 + (-√2 / 2 * 0 - 0 * 1)) - 0 * (0 + (-√2 / 2 * 1 + 0 * 0))
            = -(√2 * √2) / 2 := by ring
          _ = -2 / 2 := by rw [hsq2]
          _ = I.re.snd := by norm_num [I]
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        calc
          √2 * (0 + (-√2 / 2 * 1 + 0 * 0)) + 0 * (-√2 / 2 + (-√2 / 2 * 0 - 0 * 1))
            = -(√2 * √2) / 2 := by ring
          _ = -2 / 2 := by rw [hsq2]
          _ = I.im.fst := by norm_num [I]
    rw [← hrep]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num))
      (θ := -(3 * Real.pi / 4)) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_pos : Complex.arg ⟨I.re.snd, I.im.snd⟩ = 3 * Real.pi / 4 := by
    have hcos : Real.cos (3 * Real.pi / 4) = -√2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    have hsin : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
    have hrep : (√2 : ℂ) * (Complex.cos ↑(3 * Real.pi / 4) +
        Complex.sin ↑(3 * Real.pi / 4) * Complex.I) = ⟨I.re.snd, I.im.snd⟩ := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        calc
          √2 * (-√2 / 2 + (√2 / 2 * 0 - 0 * 1)) - 0 * (0 + (√2 / 2 * 1 + 0 * 0))
            = -(√2 * √2) / 2 := by ring
          _ = -2 / 2 := by rw [hsq2]
          _ = I.re.snd := by norm_num [I]
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        calc
          √2 * (0 + (√2 / 2 * 1 + 0 * 0)) + 0 * (-√2 / 2 + (√2 / 2 * 0 - 0 * 1))
            = (√2 * √2) / 2 := by ring
          _ = 2 / 2 := by rw [hsq2]
          _ = I.im.snd := by norm_num [I]
    rw [← hrep]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num))
      (θ := 3 * Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨h0, harg_neg ▸ harg_pos ▸ hbranch, ?_⟩
  rw [ne_eq, ComplexInterval.argSet_eq_Icc_vertices_iff I h0]
  rintro (h | h | h)
  · change (0 : ℝ) < -2 at h
    linarith
  · change (0 : ℝ) ≤ -1 at h
    linarith
  · change (1 : ℝ) < 0 at h
    linarith

/-- Repaired vertex-argument characterization: for `0 ∉ I`, `I.argSet` equals
`[minVertexArg I, maxVertexArg I]` if and only if `I` avoids the negative real branch cut
(`0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0`). -/
theorem erratum3_repaired_argument_iff (I : ComplexInterval) (h0 : (0 : ℂ) ∉ I) :
    I.argSet = Set.Icc (ComplexInterval.minVertexArg I) (ComplexInterval.maxVertexArg I) ↔
      0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0 :=
  I.argSet_eq_Icc_vertices_iff h0

/-- Repaired branch-cut argument decomposition: when `I.re.snd < 0` and `I.im.fst < 0 ≤ I.im.snd`,
`I.argSet = (-π, arg ⟨I.re.snd, I.im.fst⟩] ∪ [arg ⟨I.re.snd, I.im.snd⟩, π]`. -/
theorem erratum3_repaired_argument_branchCut (I : ComplexInterval) (hu : I.re.snd < 0)
    (hv1 : I.im.fst < 0) (hv2 : 0 ≤ I.im.snd) :
    I.argSet = Set.Ioc (-Real.pi) (Complex.arg ⟨I.re.snd, I.im.fst⟩) ∪
      Set.Icc (Complex.arg ⟨I.re.snd, I.im.snd⟩) Real.pi :=
  I.argSet_branchCut_eq hu hv1 hv2

/-- Exhaustive partition of `(0 : ℂ) ∉ I`: failure of the slit-plane condition
`0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0` is equivalent to the branch-cut crossing condition
`I.re.snd < 0 ∧ I.im.fst < 0 ∧ 0 ≤ I.im.snd`. -/
theorem erratum3_branchCut_of_not_slit (I : ComplexInterval) (h0 : (0 : ℂ) ∉ I) :
    ¬ (0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0) ↔
      I.re.snd < 0 ∧ I.im.fst < 0 ∧ 0 ≤ I.im.snd := by
  constructor
  · intro h
    push Not at h
    rcases h with ⟨hre1, him1, him2⟩
    refine ⟨?_, him1, him2⟩
    by_contra hre2
    push Not at hre2
    exact h0 ⟨⟨hre1, hre2⟩, ⟨him1.le, him2⟩⟩
  · rintro ⟨hre2, him1, him2⟩ (h | h | h)
    · linarith [I.re.fst_le_snd]
    · linarith
    · linarith

/-- When `0` lies in the topological interior of `I`, every principal argument
`θ ∈ (-π, π]` is attained by some nonzero `z ∈ I`. -/
theorem complexInterval_arg_surj_of_zero_mem_interior (I : ComplexInterval)
    (h0 : (0 : ℂ) ∈ interior (I : Set ℂ)) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ z ∈ I, z ≠ 0 ∧ Complex.arg z = θ := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0) with ⟨ε, hε, hball⟩
  have hr : 0 < ε / 2 := half_pos hε
  set u : ℂ := Complex.cos ↑θ + Complex.sin ↑θ * Complex.I
  set z : ℂ := ((ε / 2 : ℝ) : ℂ) * u
  have hu_norm : ‖u‖ = 1 := by
    have hu_eq : u = ⟨Real.cos θ, Real.sin θ⟩ := by
      dsimp only [u]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [hu_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Real.cos_sq_add_sin_sq]
  have hz_norm : ‖z‖ = ε / 2 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hu_norm, mul_one]
  have hz_mem : z ∈ I := by
    have hdist : dist z 0 < ε := by
      rw [dist_zero_right, hz_norm]
      linarith
    exact hball hdist
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hz_norm
    linarith
  have hz_arg : Complex.arg z = θ := by
    simpa [z, u] using Complex.arg_mul_cos_add_sin_mul_I hr hθ
  exact ⟨z, hz_mem, hz_ne, hz_arg⟩

private lemma convex_coe_complexInterval (I : ComplexInterval) : Convex ℝ (I : Set ℂ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨NonemptyInterval.mem_def.mpr ?_, NonemptyInterval.mem_def.mpr ?_⟩
  · simpa [Complex.add_re, Complex.real_smul] using
      convex_Icc I.re.fst I.re.snd hz₁.1 hz₂.1 ha hb hab
  · simpa [Complex.add_im, Complex.real_smul] using
      convex_Icc I.im.fst I.im.snd hz₁.2 hz₂.2 ha hb hab

private lemma exists_convex_weights_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ = 1 ∧ t₁ * a + t₂ * b = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [hxa]⟩
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    refine ⟨(b - x) / (b - a), (x - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hx.2) hpos.le,
      div_nonneg (sub_nonneg.mpr hx.1) hpos.le, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring

/-- Every rectangular complex interval `I` equals the real convex hull of its four corner
vertices `Set.range I.vertices`. -/
theorem coe_complexInterval_eq_convexHull_vertices (I : ComplexInterval) :
    (I : Set ℂ) = convexHull ℝ (Set.range I.vertices) := by
  apply Subset.antisymm
  · intro z hz
    rcases exists_convex_weights_of_mem_Icc hz.1 with ⟨t₁, t₂, ht₁, ht₂, ht12, htre⟩
    rcases exists_convex_weights_of_mem_Icc hz.2 with ⟨s₁, s₂, hs₁, hs₂, hs12, hsim⟩
    have hc : Convex ℝ (convexHull ℝ (Set.range I.vertices)) := convex_convexHull ℝ _
    have hv0 : I.vertices 0 ∈ convexHull ℝ (Set.range I.vertices) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have hv1 : I.vertices 1 ∈ convexHull ℝ (Set.range I.vertices) :=
      subset_convexHull ℝ _ ⟨1, rfl⟩
    have hv2 : I.vertices 2 ∈ convexHull ℝ (Set.range I.vertices) :=
      subset_convexHull ℝ _ ⟨2, rfl⟩
    have hv3 : I.vertices 3 ∈ convexHull ℝ (Set.range I.vertices) :=
      subset_convexHull ℝ _ ⟨3, rfl⟩
    have hbot : t₁ • I.vertices 0 + t₂ • I.vertices 1 ∈ convexHull ℝ (Set.range I.vertices) :=
      hc hv0 hv1 ht₁ ht₂ ht12
    have htop : t₁ • I.vertices 3 + t₂ • I.vertices 2 ∈ convexHull ℝ (Set.range I.vertices) :=
      hc hv3 hv2 ht₁ ht₂ ht12
    have hcomb : s₁ • (t₁ • I.vertices 0 + t₂ • I.vertices 1) +
        s₂ • (t₁ • I.vertices 3 + t₂ • I.vertices 2) ∈ convexHull ℝ (Set.range I.vertices) :=
      hc hbot htop hs₁ hs₂ hs12
    have hz_eq : s₁ • (t₁ • I.vertices 0 + t₂ • I.vertices 1) +
        s₂ • (t₁ • I.vertices 3 + t₂ • I.vertices 2) = z := by
      rw [vertices_zero_eq, vertices_one_eq, vertices_two_eq, vertices_three_eq]
      apply Complex.ext
      · calc
          (s₁ • (t₁ • (⟨I.re.fst, I.im.fst⟩ : ℂ) + t₂ • ⟨I.re.snd, I.im.fst⟩) +
              s₂ • (t₁ • ⟨I.re.fst, I.im.snd⟩ + t₂ • ⟨I.re.snd, I.im.snd⟩)).re
            = (s₁ + s₂) * (t₁ * I.re.fst + t₂ * I.re.snd) := by
                simp; ring
          _ = 1 * z.re := by rw [hs12, htre]
          _ = z.re := one_mul _
      · calc
          (s₁ • (t₁ • (⟨I.re.fst, I.im.fst⟩ : ℂ) + t₂ • ⟨I.re.snd, I.im.fst⟩) +
              s₂ • (t₁ • ⟨I.re.fst, I.im.snd⟩ + t₂ • ⟨I.re.snd, I.im.snd⟩)).im
            = (t₁ + t₂) * (s₁ * I.im.fst + s₂ * I.im.snd) := by
                simp; ring
          _ = 1 * z.im := by rw [ht12, hsim]
          _ = z.im := one_mul _
    exact hz_eq ▸ hcomb
  · exact convexHull_min (Set.range_subset_iff.mpr I.vertex_mem) (convex_coe_complexInterval I)

/-- Complex interval addition equals the real convex hull of the 16 pairwise vertex sums
`{I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)}`. -/
theorem complexInterval_add_eq_convexHull_vertices (I J : ComplexInterval) :
    ((I + J : ComplexInterval) : Set ℂ) =
      convexHull ℝ {I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)} := by
  rw [ComplexInterval.coe_add, coe_complexInterval_eq_convexHull_vertices I,
    coe_complexInterval_eq_convexHull_vertices J, ← convexHull_add]
  congr 1
  ext z
  simp only [Set.mem_add, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨j, k, rfl⟩
  · rintro ⟨j, k, rfl⟩
    exact ⟨I.vertices j, ⟨j, rfl⟩, J.vertices k, ⟨k, rfl⟩, rfl⟩

/-- Complex interval subtraction equals the real convex hull of the 16 pairwise vertex
differences `{I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)}`. -/
theorem complexInterval_sub_eq_convexHull_vertices (I J : ComplexInterval) :
    ((I - J : ComplexInterval) : Set ℂ) =
      convexHull ℝ {I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)} := by
  rw [ComplexInterval.coe_sub, coe_complexInterval_eq_convexHull_vertices I,
    coe_complexInterval_eq_convexHull_vertices J, ← convexHull_sub]
  congr 1
  ext z
  simp only [Set.mem_sub, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨j, k, rfl⟩
  · rintro ⟨j, k, rfl⟩
    exact ⟨I.vertices j, ⟨j, rfl⟩, J.vertices k, ⟨k, rfl⟩, rfl⟩

/-- Corner vertices of `I + J` are sums of corresponding vertices of `I` and `J`. -/
theorem complexInterval_add_vertices (I J : ComplexInterval) (k : Fin 4) :
    (I + J).vertices k = I.vertices k + J.vertices k := by
  fin_cases k
  · change (⟨(I + J).re.fst, (I + J).im.fst⟩ : ℂ) =
      ⟨I.re.fst, I.im.fst⟩ + ⟨J.re.fst, J.im.fst⟩
    apply Complex.ext <;> simp
  · change (⟨(I + J).re.snd, (I + J).im.fst⟩ : ℂ) =
      ⟨I.re.snd, I.im.fst⟩ + ⟨J.re.snd, J.im.fst⟩
    apply Complex.ext <;> simp
  · change (⟨(I + J).re.snd, (I + J).im.snd⟩ : ℂ) =
      ⟨I.re.snd, I.im.snd⟩ + ⟨J.re.snd, J.im.snd⟩
    apply Complex.ext <;> simp
  · change (⟨(I + J).re.fst, (I + J).im.snd⟩ : ℂ) =
      ⟨I.re.fst, I.im.snd⟩ + ⟨J.re.fst, J.im.snd⟩
    apply Complex.ext <;> simp

/-- Corner vertices of `I - J` are differences of diagonally opposite vertices of `I` and `J`:
`0` with `2`, `1` with `3`, `2` with `0`, and `3` with `1`. -/
theorem complexInterval_sub_vertices (I J : ComplexInterval) :
    (I - J).vertices 0 = I.vertices 0 - J.vertices 2 ∧
      (I - J).vertices 1 = I.vertices 1 - J.vertices 3 ∧
      (I - J).vertices 2 = I.vertices 2 - J.vertices 0 ∧
      (I - J).vertices 3 = I.vertices 3 - J.vertices 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vertices_zero_eq, vertices_zero_eq, vertices_two_eq]
    apply Complex.ext <;> simp
  · rw [vertices_one_eq, vertices_one_eq, vertices_three_eq]
    apply Complex.ext <;> simp
  · rw [vertices_two_eq, vertices_two_eq, vertices_zero_eq]
    apply Complex.ext <;> simp
  · rw [vertices_three_eq, vertices_three_eq, vertices_one_eq]
    apply Complex.ext <;> simp

/-- Diagonally opposite vertex characterization of complex interval addition: `I + J` is the
`ComplexInterval.intervalRange` of the two diagonally opposite corner sums
`{I.vertices 0 + J.vertices 0, I.vertices 2 + J.vertices 2}`. -/
theorem complexInterval_add_eq_intervalRange_diag (I J : ComplexInterval)
    (hne : ({I.vertices 0 + J.vertices 0, I.vertices 2 + J.vertices 2} : Set ℂ).Nonempty)
    (hbdd : Bornology.IsBounded
      ({I.vertices 0 + J.vertices 0, I.vertices 2 + J.vertices 2} : Set ℂ)) :
    I + J = ComplexInterval.intervalRange
      {I.vertices 0 + J.vertices 0, I.vertices 2 + J.vertices 2} hne hbdd := by
  set S : Set ℂ := {I.vertices 0 + J.vertices 0, I.vertices 2 + J.vertices 2}
  refine le_antisymm ?_ (ComplexInterval.intervalRange_min S hne hbdd (I + J) ?_)
  · have hsub : S ⊆ (ComplexInterval.intervalRange S hne hbdd : Set ℂ) :=
      ComplexInterval.subset_intervalRange S hne hbdd
    have h0 : I.vertices 0 + J.vertices 0 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub (Set.mem_insert _ _)
    have h2 : I.vertices 2 + J.vertices 2 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨⟨h0.1.1, h2.1.2⟩, ⟨h0.2.1, h2.2.2⟩⟩
  · rintro _ (rfl | rfl)
    · exact ComplexInterval.coe_add I J ▸
        Set.add_mem_add (I.vertex_mem 0) (J.vertex_mem 0)
    · exact ComplexInterval.coe_add I J ▸
        Set.add_mem_add (I.vertex_mem 2) (J.vertex_mem 2)

/-- Diagonally opposite vertex characterization of complex interval subtraction: `I - J` is the
`ComplexInterval.intervalRange` of the two diagonally opposite corner differences
`{I.vertices 0 - J.vertices 2, I.vertices 2 - J.vertices 0}`. -/
theorem complexInterval_sub_eq_intervalRange_diag (I J : ComplexInterval)
    (hne : ({I.vertices 0 - J.vertices 2, I.vertices 2 - J.vertices 0} : Set ℂ).Nonempty)
    (hbdd : Bornology.IsBounded
      ({I.vertices 0 - J.vertices 2, I.vertices 2 - J.vertices 0} : Set ℂ)) :
    I - J = ComplexInterval.intervalRange
      {I.vertices 0 - J.vertices 2, I.vertices 2 - J.vertices 0} hne hbdd := by
  set S : Set ℂ := {I.vertices 0 - J.vertices 2, I.vertices 2 - J.vertices 0}
  refine le_antisymm ?_ (ComplexInterval.intervalRange_min S hne hbdd (I - J) ?_)
  · have hsub : S ⊆ (ComplexInterval.intervalRange S hne hbdd : Set ℂ) :=
      ComplexInterval.subset_intervalRange S hne hbdd
    have h0 : I.vertices 0 - J.vertices 2 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub (Set.mem_insert _ _)
    have h2 : I.vertices 2 - J.vertices 0 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨⟨h0.1.1, h2.1.2⟩, ⟨h0.2.1, h2.2.2⟩⟩
  · rintro _ (rfl | rfl)
    · exact ComplexInterval.coe_sub I J ▸
        Set.sub_mem_sub (I.vertex_mem 0) (J.vertex_mem 2)
    · exact ComplexInterval.coe_sub I J ▸
        Set.sub_mem_sub (I.vertex_mem 2) (J.vertex_mem 0)

/-- All-pairs vertex characterization of complex interval addition: `I + J` is the
`ComplexInterval.intervalRange` of the 16 pairwise vertex sums
`{I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)}`. -/
theorem complexInterval_add_eq_intervalRange_pairs (I J : ComplexInterval)
    (hne : ({I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)} : Set ℂ).Nonempty)
    (hbdd : Bornology.IsBounded
      ({I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)} : Set ℂ)) :
    I + J = ComplexInterval.intervalRange
      {I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)} hne hbdd := by
  set S : Set ℂ := {I.vertices j + J.vertices k | (j : Fin 4) (k : Fin 4)}
  refine le_antisymm ?_ (ComplexInterval.intervalRange_min S hne hbdd (I + J) ?_)
  · have hsub : S ⊆ (ComplexInterval.intervalRange S hne hbdd : Set ℂ) :=
      ComplexInterval.subset_intervalRange S hne hbdd
    have h0 : I.vertices 0 + J.vertices 0 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub ⟨0, 0, rfl⟩
    have h2 : I.vertices 2 + J.vertices 2 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub ⟨2, 2, rfl⟩
    exact ⟨⟨h0.1.1, h2.1.2⟩, ⟨h0.2.1, h2.2.2⟩⟩
  · rintro _ ⟨j, k, rfl⟩
    exact ComplexInterval.coe_add I J ▸ Set.add_mem_add (I.vertex_mem j) (J.vertex_mem k)

/-- All-pairs vertex characterization of complex interval subtraction: `I - J` is the
`ComplexInterval.intervalRange` of the 16 pairwise vertex differences
`{I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)}`. -/
theorem complexInterval_sub_eq_intervalRange_pairs (I J : ComplexInterval)
    (hne : ({I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)} : Set ℂ).Nonempty)
    (hbdd : Bornology.IsBounded
      ({I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)} : Set ℂ)) :
    I - J = ComplexInterval.intervalRange
      {I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)} hne hbdd := by
  set S : Set ℂ := {I.vertices j - J.vertices k | (j : Fin 4) (k : Fin 4)}
  refine le_antisymm ?_ (ComplexInterval.intervalRange_min S hne hbdd (I - J) ?_)
  · have hsub : S ⊆ (ComplexInterval.intervalRange S hne hbdd : Set ℂ) :=
      ComplexInterval.subset_intervalRange S hne hbdd
    have h0 : I.vertices 0 - J.vertices 2 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub ⟨0, 2, rfl⟩
    have h2 : I.vertices 2 - J.vertices 0 ∈ ComplexInterval.intervalRange S hne hbdd :=
      hsub ⟨2, 0, rfl⟩
    exact ⟨⟨h0.1.1, h2.1.2⟩, ⟨h0.2.1, h2.2.2⟩⟩
  · rintro _ ⟨j, k, rfl⟩
    exact ComplexInterval.coe_sub I J ▸ Set.sub_mem_sub (I.vertex_mem j) (J.vertex_mem k)

/-- The paper's definition of multiplication between a real interval `x` and a complex number `z`,
which leaves the imaginary part unscaled at `NonemptyInterval.pure z.im`. -/
def paperFlawedComplexMul (x : RealInterval) (z : ℂ) : ComplexInterval :=
  ⟨z.re • x, NonemptyInterval.pure z.im⟩

/-- Definitional characterization of `paperFlawedComplexMul`. -/
theorem paperFlawedComplexMul_def (x : RealInterval) (z : ℂ) :
    paperFlawedComplexMul x z = ⟨z.re • x, NonemptyInterval.pure z.im⟩ := rfl

/-- Counterexample: for `x = [1, 2]` and `z = 1 + i`, `2 ∈ x` yet `(2 : ℂ) * z` does not lie
in `paperFlawedComplexMul x z` because its imaginary part `2` differs from `1`. -/
theorem erratum4_complexMul_counterexample :
    let x : RealInterval := ⟨(1, 2), by norm_num⟩
    let z : ℂ := 1 + Complex.I
    (2 : ℝ) ∈ x ∧ (2 : ℂ) * z ∉ paperFlawedComplexMul x z := by
  intro x z
  refine ⟨⟨by norm_num [x], by norm_num [x]⟩, ?_⟩
  rintro ⟨_, him⟩
  have him_eq : ((2 : ℂ) * z).im = z.im := NonemptyInterval.mem_pure.mp him
  norm_num [z] at him_eq

/-- Repaired inclusion theorem: for every `r ∈ x` and `z : ℂ`,
`(r : ℂ) * z ∈ complexSmulReal x z`. -/
theorem erratum4_repaired_complexSmulReal_mem {x : RealInterval} {r : ℝ} (hr : r ∈ x) (z : ℂ) :
    (r : ℂ) * z ∈ complexSmulReal x z :=
  ComplexInterval.mem_smulReal_of_mem hr z

/-- Exact interval-range characterization of `complexSmulReal`: `complexSmulReal x z` equals
`ComplexInterval.intervalRange {(r : ℂ) * z | r ∈ x} hne hbdd`. -/
theorem complexSmulReal_eq_intervalRange (x : RealInterval) (z : ℂ)
    (hne : ({(r : ℂ) * z | r ∈ x} : Set ℂ).Nonempty)
    (hbdd : Bornology.IsBounded ({(r : ℂ) * z | r ∈ x} : Set ℂ)) :
    complexSmulReal x z = ComplexInterval.intervalRange {(r : ℂ) * z | r ∈ x} hne hbdd := by
  set S : Set ℂ := {(r : ℂ) * z | r ∈ x}
  refine le_antisymm ?_ (ComplexInterval.intervalRange_min S hne hbdd (complexSmulReal x z)
    fun _ ⟨r, hr, h⟩ ↦ h ▸ erratum4_repaired_complexSmulReal_mem hr z)
  have hre_img : Complex.re '' S = ((z.re • x : RealInterval) : Set ℝ) := by
    rw [NonemptyInterval.coe_smul]
    ext u
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp [mul_comm]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(r : ℂ) * z, ⟨r, hr, rfl⟩, by simp [mul_comm]⟩
  have him_img : Complex.im '' S = ((z.im • x : RealInterval) : Set ℝ) := by
    rw [NonemptyInterval.coe_smul]
    ext v
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp [mul_comm]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(r : ℂ) * z, ⟨r, hr, rfl⟩, by simp [mul_comm]⟩
  have hsub := ComplexInterval.subset_intervalRange S hne hbdd
  refine ⟨?_, ?_⟩
  · change z.re • x ≤ (ComplexInterval.intervalRange S hne hbdd).re
    rw [← NonemptyInterval.coe_subset_coe, ← hre_img]
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).1
  · change z.im • x ≤ (ComplexInterval.intervalRange S hne hbdd).im
    rw [← NonemptyInterval.coe_subset_coe, ← him_img]
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).2

end Papers.arxiv_2205_13978
