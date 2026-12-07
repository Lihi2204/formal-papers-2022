module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.Basic
public import Papers.arxiv_2207_14152.OverlapMeasure
public import Papers.arxiv_2207_14152.IntervalQuantization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.Quantization.VoronoiCVT
import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
import Papers.arxiv_2207_14152.VoronoiConditions
import TauCeti.Probability.Density

/-!
# Symmetry, Remark 3.1, and Optimal 2-Means and 3-Means for `p = 1/2`

This module formalizes Section 3 (Remark 3.1 and Propositions 3.2–3.3) of
`arXiv:2207.14152v2` for the symmetric overlap uniform mixture `overlapUniformMeasure (1 / 2)`:
reflection-symmetric codebooks, optimal symmetric quantizers, the parity and counterexample
analysis of Remark 3.1, and unconditional optimality and uniqueness of the optimal $2$-means
(`{7 / 16, 17 / 16}`) and $3$-means (`{1 / 4, 3 / 4, 5 / 4}`).

## Main declarations

- `IsSymmetricCodebook`, `isSymmetricCodebook_iff`, `IsOptimalSymmetricQuantizer`: reflection
  symmetry about $3 / 4$ and optimal symmetric $n$-means.
- `distortionError_reflect_overlapUniform`, `distortionError_overlapUniformHalf_eq_half_left`:
  reflection invariance and left-half reduction of quadratic distortion for $p = 1 / 2$.
- `isSymmetricCodebook_left_right_card`, `isSymmetricCodebook_card_odd_iff`,
  `exists_isOptimalSymmetricQuantizer_overlapUniform`, `remark31_symmetry_counterexample`:
  structure and existence of symmetric quantizers, plus the explicit $6$-point asymmetric
  counterexample to Remark 3.1.
- `prop1_two_means`: unconditional optimality and uniqueness of `{7 / 16, 17 / 16}` with
  $V_2 = 37 / 768$.
- `prop2_three_means`: unconditional optimality and uniqueness of `{1 / 4, 3 / 4, 5 / 4}` with
  $V_3 = 1 / 48$.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Remark 3.1 (lines 451–453): `isSymmetricCodebook_left_right_card`,
    `isSymmetricCodebook_card_odd_iff`, `exists_isOptimalSymmetricQuantizer_overlapUniform`,
    `remark31_symmetry_counterexample`.
  - Proposition 3.2 (lines 464–466): `prop1_two_means`.
  - Proposition 3.3 (lines 477–479): `prop2_three_means`.

## Formalization Notes

- Remark 3.1 asserts without loss of generality that an optimal $n$-means for
  $p = 1 / 2$ is symmetric about $3 / 4$. While symmetry holds unconditionally for $n = 1, 2, 3$
  (proved here without assuming symmetry), it fails for $n = 6$: the asymmetric codebook
  `{3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8}` achieves distortion
  `7961 / 1536000 < 1 / 192` (`remark31_symmetry_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Reflection Symmetry and Half-Domain Distortion Formula -/

/-- A finite codebook $\alpha \subset \mathbb{R}$ is symmetric about $3 / 4$ when it is invariant
under the reflection $x \mapsto 3 / 2 - x$. -/
@[expose] def IsSymmetricCodebook (α : Finset ℝ) : Prop :=
  α.image (fun x : ℝ ↦ 3 / 2 - x) = α

/-- Definitional characterization of `IsSymmetricCodebook`. -/
@[simp]
theorem isSymmetricCodebook_iff (α : Finset ℝ) :
    IsSymmetricCodebook α ↔ α.image (fun x : ℝ ↦ 3 / 2 - x) = α :=
  Iff.rfl

/-- Predicate asserting that $\alpha$ minimizes `distortionError P` among all symmetric codebooks
of cardinality between $1$ and $n$. -/
@[expose] def IsOptimalSymmetricQuantizer (P : Measure ℝ) (n : ℕ) (α : Finset ℝ) : Prop :=
  IsSymmetricCodebook α ∧ 1 ≤ α.card ∧ α.card ≤ n ∧
    ∀ β : Finset ℝ, IsSymmetricCodebook β → 1 ≤ β.card → β.card ≤ n →
      distortionError P α ≤ distortionError P β

private lemma isSymmetricCodebook_mem_iff {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) (a : ℝ) :
    3 / 2 - a ∈ α ↔ a ∈ α := by
  have hmem : ∀ x ∈ α, 3 / 2 - x ∈ α := fun x hx ↦ by
    rw [← (isSymmetricCodebook_iff α).mp hsymm]
    exact Finset.mem_image_of_mem _ hx
  refine ⟨fun h ↦ ?_, hmem a⟩
  have h' := hmem (3 / 2 - a) h
  rwa [show (3 / 2 : ℝ) - (3 / 2 - a) = a by ring] at h'

private lemma isSymmetricCodebook_of_forall_reflect {α : Finset ℝ}
    (h : ∀ a ∈ α, 3 / 2 - a ∈ α) : IsSymmetricCodebook α := by
  ext y
  simp only [Finset.mem_image]
  exact ⟨fun ⟨a, ha, hya⟩ ↦ hya ▸ h a ha, fun hy ↦ ⟨3 / 2 - y, h y hy, by ring⟩⟩

private lemma minSqDist_reflect (α : Finset ℝ) (x : ℝ) :
    minSqDist (α.image fun a : ℝ ↦ 3 / 2 - a) (3 / 2 - x) = minSqDist α x := by
  by_cases hα : α.Nonempty
  · rw [minSqDist_of_nonempty (hα.image _), minSqDist_of_nonempty hα]
    have heq : (α.image fun a : ℝ ↦ 3 / 2 - a).image (fun b : ℝ ↦ ‖(3 / 2 - x) - b‖ ^ 2) =
        α.image (fun a : ℝ ↦ ‖x - a‖ ^ 2) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun a _ ↦ ?_
      simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [heq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hα, Finset.image_empty, minSqDist_empty,
      minSqDist_empty]

/-- Reflecting a codebook about $3 / 4$ preserves its distortion error under
`overlapUniformMeasure (1 / 2)`. -/
theorem distortionError_reflect_overlapUniform (α : Finset ℝ) :
    distortionError (overlapUniformMeasure (1 / 2)) (α.image fun x : ℝ ↦ 3 / 2 - x) =
      distortionError (overlapUniformMeasure (1 / 2)) α := by
  rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist]
  conv_lhs => rw [← overlapUniformMeasure_map_reflect]
  have hrefl : Measurable (fun x : ℝ ↦ 3 / 2 - x) := measurable_const.sub measurable_id
  rw [integral_map hrefl.aemeasurable (continuous_minSqDist _).aestronglyMeasurable]
  simp_rw [minSqDist_reflect]

/-- For any codebook $\alpha$ symmetric about $3 / 4$, the quadratic distortion error under
`overlapUniformMeasure (1 / 2)` equals twice the left-half contribution on $[0, 3 / 4]$. -/
theorem distortionError_overlapUniformHalf_eq_half_left (α : Finset ℝ)
    (hsymm : IsSymmetricCodebook α) :
    distortionError (overlapUniformMeasure (1 / 2)) α =
      2 * ((1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), minSqDist α x) +
        ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x) := by
  rw [distortionError_eq_integral_minSqDist,
    integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α)]
  have hmin_symm : ∀ x : ℝ, minSqDist α (3 / 2 - x) = minSqDist α x := fun x ↦ by
    have h := minSqDist_reflect α x
    rwa [(isSymmetricCodebook_iff α).mp hsymm] at h
  have hright1 : ∫ x in (1 : ℝ)..(3 / 2), minSqDist α x =
      ∫ x in (0 : ℝ)..(1 / 2), minSqDist α x := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ minSqDist α t) (3 / 2)
      (a := (1 : ℝ)) (b := 3 / 2)
    rw [show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      at hcomp
    simpa [hmin_symm] using hcomp
  have hmid_split : ∫ x in (1 / 2 : ℝ)..1, minSqDist α x =
      (∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x) + ∫ x in (3 / 4 : ℝ)..1, minSqDist α x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist α).intervalIntegrable _ _)
      ((continuous_minSqDist α).intervalIntegrable _ _)).symm
  have hmid_right : ∫ x in (3 / 4 : ℝ)..1, minSqDist α x =
      ∫ x in (1 / 2 : ℝ)..(3 / 4), minSqDist α x := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ minSqDist α t) (3 / 2)
      (a := (3 / 4 : ℝ)) (b := 1)
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) - 3 / 4 = 3 / 4 by norm_num]
      at hcomp
    simpa [hmin_symm] using hcomp
  rw [hright1, hmid_split, hmid_right]
  ring

/-! ### Remark 3.1: Structure, Existence, and Counterexample -/

/-- A codebook symmetric about $3 / 4$ contains the same number of points strictly to the left
and strictly to the right of $3 / 4$. -/
theorem isSymmetricCodebook_left_right_card {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) :
    (α.filter (· < (3 / 4 : ℝ))).card = (α.filter ((3 / 4 : ℝ) < ·)).card := by
  refine Finset.card_bij (fun x _ ↦ 3 / 2 - x) ?_ (fun _ _ _ _ h ↦ by linarith) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨(isSymmetricCodebook_mem_iff hsymm x).mpr hx.1, by linarith [hx.2]⟩
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact ⟨3 / 2 - y, Finset.mem_filter.mpr
      ⟨(isSymmetricCodebook_mem_iff hsymm y).mpr hy.1, by linarith [hy.2]⟩, by ring⟩

private lemma card_filter_eq_three_fourths (α : Finset ℝ) :
    (α.filter (· = (3 / 4 : ℝ))).card = if (3 / 4 : ℝ) ∈ α then 1 else 0 := by
  by_cases h34 : (3 / 4 : ℝ) ∈ α
  · have hf : α.filter (· = (3 / 4 : ℝ)) = {3 / 4} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h34, h⟩⟩
    simp [hf, h34]
  · have hf : α.filter (· = (3 / 4 : ℝ)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hx hxeq ↦ h34 (hxeq ▸ hx)
    simp [hf, h34]

private lemma card_eq_center_add_two_mul_left {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) :
    α.card = (if (3 / 4 : ℝ) ∈ α then 1 else 0) + 2 * (α.filter (· < (3 / 4 : ℝ))).card := by
  have hunion : α = α.filter (· = (3 / 4 : ℝ)) ∪
      (α.filter (· < (3 / 4 : ℝ)) ∪ α.filter ((3 / 4 : ℝ) < ·)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x (3 / 4 : ℝ) with h | h | h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hd1 : Disjoint (α.filter (· = (3 / 4 : ℝ)))
      (α.filter (· < (3 / 4 : ℝ)) ∪ α.filter ((3 / 4 : ℝ) < ·)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne' h1⟩
  have hd2 : Disjoint (α.filter (· < (3 / 4 : ℝ))) (α.filter ((3 / 4 : ℝ) < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1.le h2
  nth_rw 1 [hunion]
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    card_filter_eq_three_fourths, ← isSymmetricCodebook_left_right_card hsymm, two_mul]

/-- A symmetric codebook has odd cardinality if and only if it contains the center $3 / 4$. -/
theorem isSymmetricCodebook_card_odd_iff {α : Finset ℝ} (hsymm : IsSymmetricCodebook α) :
    Odd α.card ↔ (3 / 4 : ℝ) ∈ α := by
  rw [card_eq_center_add_two_mul_left hsymm]
  by_cases h34 : (3 / 4 : ℝ) ∈ α
  · simp only [h34, ↓reduceIte, iff_true]
    exact ⟨(α.filter (· < (3 / 4 : ℝ))).card, by omega⟩
  · simp only [h34, ↓reduceIte, zero_add, iff_false]
    rintro ⟨k, hk⟩
    omega

private lemma integrable_minSqDist_half (α : Finset ℝ) :
    Integrable (fun x : ℝ ↦ minSqDist α x) (overlapUniformMeasure (1 / 2)) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  by_cases hα : α.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hα
    have hdom : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * a₀ * x + a₀ ^ 2)
        (overlapUniformMeasure (1 / 2)) :=
      (hP2.integrable_sq.sub ((hP2.integrable one_le_two).const_mul (2 * a₀))).add
        (integrable_const _)
    refine hdom.mono' (continuous_minSqDist α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (minSqDist_nonneg α x)]
    have hle := minSqDist_le ha₀ x
    rw [Real.norm_eq_abs, sq_abs] at hle
    linarith [show (x - a₀) ^ 2 = x ^ 2 - 2 * a₀ * x + a₀ ^ 2 by ring]
  · have heq : (fun x : ℝ ↦ minSqDist α x) = fun _ ↦ 0 := by
      ext x; rw [Finset.not_nonempty_iff_eq_empty.mp hα, minSqDist_empty]
    rw [heq]
    exact integrable_zero _ _ _

/-- Existence of an optimal symmetric $n$-means contained in $[0, 3 / 2]$ for
`overlapUniformMeasure (1 / 2)` ($n \ge 1$). -/
theorem exists_isOptimalSymmetricQuantizer_overlapUniform {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalSymmetricQuantizer (overlapUniformMeasure (1 / 2)) n α ∧
      ∀ a ∈ α, a ∈ Set.Icc (0 : ℝ) (3 / 2) := by
  classical
  let P := overlapUniformMeasure (1 / 2)
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_overlapUniformMeasure (by norm_num) (by norm_num)
  have hsupp : P (Icc (0 : ℝ) (3 / 2))ᶜ = 0 := overlapUniformMeasure_compl_Icc_eq_zero (1 / 2)
  let m := n / 2
  let F : (Fin m → ℝ) → Fin n → ℝ := fun f j ↦
    if h1 : j.1 < m then f ⟨j.1, h1⟩
    else if h2 : j.1 < 2 * m then 3 / 2 - f ⟨j.1 - m, by omega⟩
    else 3 / 4
  let K : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (3 / 4)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hn0 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hF_mem : ∀ f ∈ K, ∀ j : Fin n, F f j ∈ Icc (0 : ℝ) (3 / 2) := by
    intro f hf j
    dsimp only [F]
    split_ifs with h1 h2
    · have hi := hf ⟨j.1, h1⟩ (Set.mem_univ _); exact ⟨hi.1, by linarith [hi.2]⟩
    · have hi := hf ⟨j.1 - m, by omega⟩ (Set.mem_univ _)
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · norm_num
  have hF_lip : ∀ (f g : Fin m → ℝ) (j : Fin n), |F g j - F f j| ≤ dist g f := by
    intro f g j
    dsimp only [F]
    split_ifs with h1 h2
    · simpa [Real.dist_eq] using dist_le_pi_dist g f ⟨j.1, h1⟩
    · have h := dist_le_pi_dist g f ⟨j.1 - m, by omega⟩
      rw [Real.dist_eq] at h
      rw [show 3 / 2 - g ⟨j.1 - m, by omega⟩ - (3 / 2 - f ⟨j.1 - m, by omega⟩) =
        -(g ⟨j.1 - m, by omega⟩ - f ⟨j.1 - m, by omega⟩) by ring, abs_neg]
      exact h
    · simp [dist_nonneg]
  let Φ : (Fin m → ℝ) → ℝ := fun f ↦ distortionError P (Finset.univ.image (F f))
  have hΦ_cont : ContinuousOn Φ K := by
    rw [Metric.continuousOn_iff]
    intro f hf ε hε
    refine ⟨ε / 4, by positivity, fun g hg hdist ↦ ?_⟩
    have hsub : ∀ {u v : Fin m → ℝ}, u ∈ K → v ∈ K → ∀ x ∈ Icc (0 : ℝ) (3 / 2),
        minSqDist (Finset.univ.image (F v)) x - minSqDist (Finset.univ.image (F u)) x ≤
          3 * dist v u := by
      intro u v hu hv x hx
      obtain ⟨y, hy, hmin⟩ := exists_mem_minSqDist_eq (hn0.image (F u)) x
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      rw [hmin, Real.norm_eq_abs, sq_abs]
      have hle := minSqDist_le (Finset.mem_image_of_mem (F v) (Finset.mem_univ j)) x
      rw [Real.norm_eq_abs, sq_abs] at hle
      have h1 : |2 * x - F v j - F u j| ≤ 3 := abs_le.mpr
        ⟨by linarith [hx.1, (hF_mem v hv j).2, (hF_mem u hu j).2],
          by linarith [hx.2, (hF_mem v hv j).1, (hF_mem u hu j).1]⟩
      have hbd : |(x - F v j) ^ 2 - (x - F u j) ^ 2| ≤ 3 * dist v u := by
        rw [show (x - F v j) ^ 2 - (x - F u j) ^ 2 = (2 * x - F v j - F u j) * (F u j - F v j)
          by ring, abs_mul, abs_sub_comm (F u j)]
        exact mul_le_mul h1 (hF_lip u v j) (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp hbd).2]
    have hae_bd : ∀ᵐ x ∂P,
        ‖minSqDist (Finset.univ.image (F g)) x - minSqDist (Finset.univ.image (F f)) x‖ ≤
          3 * dist g f := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have h2 := hsub hg hf x hx
      rw [dist_comm] at h2
      exact ⟨by linarith, hsub hf hg x hx⟩
    have hdiff := (integrable_minSqDist_half (Finset.univ.image (F g))).sub
      (integrable_minSqDist_half (Finset.univ.image (F f)))
    calc
      dist (Φ g) (Φ f) = |∫ x, (minSqDist (Finset.univ.image (F g)) x -
            minSqDist (Finset.univ.image (F f)) x) ∂P| := by
          rw [Real.dist_eq]
          dsimp only [Φ, P]
          rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist,
            ← integral_sub (integrable_minSqDist_half _) (integrable_minSqDist_half _)]
      _ ≤ ∫ x, ‖minSqDist (Finset.univ.image (F g)) x -
            minSqDist (Finset.univ.image (F f)) x‖ ∂P := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, 3 * dist g f ∂P := integral_mono_ae hdiff.norm (integrable_const _) hae_bd
      _ = 3 * dist g f := by simp [Measure.real]
      _ < ε := by linarith
  obtain ⟨f₀, hf₀K, hf₀_min⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont
  let α₀ := Finset.univ.image (F f₀)
  have hα₀_symm : IsSymmetricCodebook α₀ := by
    refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    dsimp only [F]
    split_ifs with h1 h2
    · refine Finset.mem_image.mpr ⟨⟨j.1 + m, by omega⟩, Finset.mem_univ _, ?_⟩
      have hn1 : ¬ j.1 + m < m := by omega
      have h2' : j.1 + m < 2 * m := by omega
      simp only [F, hn1, ↓reduceDIte, h2', Nat.add_sub_cancel]
    · refine Finset.mem_image.mpr ⟨⟨j.1 - m, by omega⟩, Finset.mem_univ _, ?_⟩
      have h1' : j.1 - m < m := by omega
      simp only [F, h1', ↓reduceDIte]; ring
    · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
      simp only [F, h1, h2, ↓reduceDIte]; norm_num
  have hα₀_sub : ∀ a ∈ α₀, a ∈ Icc (0 : ℝ) (3 / 2) := fun a ha ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha; exact hF_mem f₀ hf₀K j
  refine ⟨α₀, ⟨hα₀_symm, Finset.one_le_card.mpr (hn0.image (F f₀)),
    Finset.card_image_le.trans (by simp), ?_⟩, hα₀_sub⟩
  intro β hβ_symm hβ1 hβn
  let clamp : ℝ → ℝ := fun a ↦ max 0 (min (3 / 2) a)
  let β' := β.image clamp
  have hclamp_refl : ∀ a : ℝ, clamp (3 / 2 - a) = 3 / 2 - clamp a := fun a ↦ by
    simp only [clamp, min_def, max_def]; split_ifs <;> linarith
  have hβ'_symm : IsSymmetricCodebook β' := by
    refine isSymmetricCodebook_of_forall_reflect fun b hb ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [← hclamp_refl a]
    exact Finset.mem_image_of_mem clamp ((isSymmetricCodebook_mem_iff hβ_symm a).mpr ha)
  have hβ'_sub : ∀ b ∈ β', b ∈ Icc (0 : ℝ) (3 / 2) := fun b hb ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hβ'_card1 : 1 ≤ β'.card := Finset.one_le_card.mpr ((Finset.card_pos.mp hβ1).image clamp)
  have hβ'_cardn : β'.card ≤ n := Finset.card_image_le.trans hβn
  have hle_clamp : distortionError P β' ≤ distortionError P β := by
    rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist]
    refine integral_mono_ae (integrable_minSqDist_half β') (integrable_minSqDist_half β) ?_
    filter_upwards [ae_iff.mpr hsupp] with x hx
    obtain ⟨a, haβ, hmin⟩ := exists_mem_minSqDist_eq (Finset.card_pos.mp hβ1) x
    rw [hmin]
    have hdist_c : |x - clamp a| ≤ |x - a| := by
      simp only [clamp, min_def, max_def, abs_le]
      split_ifs <;> exact ⟨by linarith [neg_abs_le (x - a), le_abs_self (x - a), hx.1, hx.2],
        by linarith [neg_abs_le (x - a), le_abs_self (x - a), hx.1, hx.2]⟩
    calc
      minSqDist β' x ≤ ‖x - clamp a‖ ^ 2 := minSqDist_le (Finset.mem_image_of_mem clamp haβ) x
      _ = |x - clamp a| ^ 2 := by rw [Real.norm_eq_abs]
      _ ≤ |x - a| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist_c 2
      _ = ‖x - a‖ ^ 2 := by rw [Real.norm_eq_abs]
  by_cases hpar : 2 * m = n
  · let L := β'.filter (· ≤ (3 / 4 : ℝ))
    have hL1 : 1 ≤ L.card := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hβ'_card1
      by_cases hb34 : b ≤ 3 / 4
      · exact Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb34⟩⟩
      · exact Finset.one_le_card.mpr ⟨3 / 2 - b, Finset.mem_filter.mpr
          ⟨(isSymmetricCodebook_mem_iff hβ'_symm b).mpr hb, by linarith⟩⟩
    have hL_le : L.card ≤ m := by
      have hcard := card_eq_center_add_two_mul_left hβ'_symm
      have hu : L = β'.filter (· = (3 / 4 : ℝ)) ∪ β'.filter (· < (3 / 4 : ℝ)) := by
        ext x; simp only [L, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hx, hle⟩ ↦ (eq_or_lt_of_le hle).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
          fun h ↦ h.elim (fun ⟨hx, he⟩ ↦ ⟨hx, he.le⟩) (fun ⟨hx, hl⟩ ↦ ⟨hx, hl.le⟩)⟩
      have hd : Disjoint (β'.filter (· = (3 / 4 : ℝ))) (β'.filter (· < (3 / 4 : ℝ))) :=
        Finset.disjoint_filter.mpr fun _ _ he hl ↦ hl.ne he
      have hL_split : L.card = (if (3 / 4 : ℝ) ∈ β' then 1 else 0) +
          (β'.filter (· < (3 / 4 : ℝ))).card := by
        rw [hu, Finset.card_union_of_disjoint hd, card_filter_eq_three_fourths]
      split_ifs at hcard hL_split <;> omega
    let e : ↥L ≃ Fin L.card := (Fintype.equivFin L).trans (finCongr (Fintype.card_coe L))
    let g : Fin m → ℝ := fun i ↦
      if hi : i.1 < L.card then (e.symm ⟨i.1, hi⟩).1 else (e.symm ⟨0, hL1⟩).1
    have hg_mem : ∀ i : Fin m, g i ∈ L := fun i ↦ by
      dsimp only [g]; split_ifs <;> exact Subtype.coe_prop _
    have hgK : g ∈ K := fun i _ ↦ by
      have hm := Finset.mem_filter.mp (hg_mem i); exact ⟨(hβ'_sub _ hm.1).1, hm.2⟩
    have himg : Finset.univ.image (F g) = β' := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; dsimp only [F]
        split_ifs with h1 h2
        · exact (Finset.mem_filter.mp (hg_mem ⟨j.1, h1⟩)).1
        · exact (isSymmetricCodebook_mem_iff hβ'_symm _).mpr
            (Finset.mem_filter.mp (hg_mem ⟨j.1 - m, by omega⟩)).1
        · omega
      · intro hy
        by_cases hy34 : y ≤ 3 / 4
        · let i := e ⟨y, Finset.mem_filter.mpr ⟨hy, hy34⟩⟩
          refine ⟨⟨i.1, by omega⟩, ?_⟩
          have hi1 : i.1 < m := by omega
          simp only [F, hi1, ↓reduceDIte, g, i.2]; simp [i]
        · let i := e ⟨3 / 2 - y, Finset.mem_filter.mpr
            ⟨(isSymmetricCodebook_mem_iff hβ'_symm y).mpr hy, by linarith⟩⟩
          refine ⟨⟨i.1 + m, by omega⟩, ?_⟩
          have hn1 : ¬ i.1 + m < m := by omega
          have h2 : i.1 + m < 2 * m := by omega
          simp only [F, hn1, h2, ↓reduceDIte, Nat.add_sub_cancel, g, i.2]
          rw [show (e.symm i).1 = 3 / 2 - y by simp [i]]; ring
    have hmin : Φ f₀ ≤ Φ g := hf₀_min hgK
    dsimp only [Φ] at hmin; rw [himg] at hmin
    exact hmin.trans hle_clamp
  · have hodd : 2 * m + 1 = n := by omega
    let L := β'.filter (· < (3 / 4 : ℝ))
    have hL_le : L.card ≤ m := by
      have hcard := card_eq_center_add_two_mul_left hβ'_symm
      dsimp only [L]; split_ifs at hcard <;> omega
    let e : ↥L ≃ Fin L.card := (Fintype.equivFin L).trans (finCongr (Fintype.card_coe L))
    let g : Fin m → ℝ := fun i ↦ if hi : i.1 < L.card then (e.symm ⟨i.1, hi⟩).1 else 3 / 4
    have hgK : g ∈ K := fun i _ ↦ by
      dsimp only [g]; split_ifs with hi
      · have hm := Finset.mem_filter.mp (e.symm ⟨i.1, hi⟩).2
        exact ⟨(hβ'_sub _ hm.1).1, hm.2.le⟩
      · norm_num
    have himg : Finset.univ.image (F g) = insert (3 / 4) β' := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩; dsimp only [F]
        split_ifs with h1 h2
        · dsimp only [g]; split_ifs with hi
          · exact Or.inr (Finset.mem_filter.mp (e.symm ⟨j.1, hi⟩).2).1
          · exact Or.inl rfl
        · dsimp only [g]; split_ifs with hi
          · exact Or.inr ((isSymmetricCodebook_mem_iff hβ'_symm _).mpr
              (Finset.mem_filter.mp (e.symm ⟨j.1 - m, hi⟩).2).1)
          · exact Or.inl (by norm_num)
        · exact Or.inl rfl
      · rintro (rfl | hy)
        · refine ⟨⟨2 * m, by omega⟩, ?_⟩
          have hn1 : ¬ 2 * m < m := by omega
          simp [F, hn1]
        · rcases lt_trichotomy y (3 / 4 : ℝ) with hlt | rfl | hgt
          · let i := e ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩⟩
            refine ⟨⟨i.1, by omega⟩, ?_⟩
            have hi1 : i.1 < m := by omega
            simp only [F, hi1, ↓reduceDIte, g, i.2]; simp [i]
          · refine ⟨⟨2 * m, by omega⟩, ?_⟩
            have hn1 : ¬ 2 * m < m := by omega
            simp [F, hn1]
          · let i := e ⟨3 / 2 - y, Finset.mem_filter.mpr
              ⟨(isSymmetricCodebook_mem_iff hβ'_symm y).mpr hy, by linarith⟩⟩
            refine ⟨⟨i.1 + m, by omega⟩, ?_⟩
            have hn1 : ¬ i.1 + m < m := by omega
            have h2 : i.1 + m < 2 * m := by omega
            simp only [F, hn1, h2, ↓reduceDIte, Nat.add_sub_cancel, g, i.2]
            rw [show (e.symm i).1 = 3 / 2 - y by simp [i]]; ring
    have hle_ins : distortionError P (insert (3 / 4) β') ≤ distortionError P β' := by
      rw [distortionError_eq_integral_minSqDist, distortionError_eq_integral_minSqDist]
      refine integral_mono (integrable_minSqDist_half _) (integrable_minSqDist_half _) fun x ↦ ?_
      obtain ⟨b, hb, hmin⟩ := exists_mem_minSqDist_eq (Finset.card_pos.mp hβ'_card1) x
      rw [hmin]
      exact minSqDist_le (Finset.mem_insert_of_mem hb) x
    have hmin : Φ f₀ ≤ Φ g := hf₀_min hgK
    dsimp only [Φ] at hmin; rw [himg] at hmin
    exact (hmin.trans hle_ins).trans hle_clamp

private lemma intervalIntegral_minSqDist_of_midpoints {α : Finset ℝ} {a u v : ℝ}
    (ha : a ∈ α) (huv : u ≤ v)
    (hmid : ∀ b ∈ α, (b < a → (a + b) / 2 ≤ u) ∧ (a < b → v ≤ (a + b) / 2)) :
    ∫ x in u..v, minSqDist α x = (v - u) ^ 3 / 12 + (v - u) * (a - (u + v) / 2) ^ 2 := by
  rw [intervalIntegral.integral_of_le huv, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : EqOn (minSqDist α) (fun x : ℝ ↦ (x - a) ^ 2) (Ioo u v) := by
    intro x hx
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs, sq_abs] using minSqDist_le ha x
    · rw [minSqDist_of_nonempty ⟨a, ha⟩, Finset.le_min'_iff]
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      rw [Real.norm_eq_abs, sq_abs]
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · have h1 := (hmid b hb).1 hlt; nlinarith [hx.1]
      · exact le_rfl
      · have h2 := (hmid b hb).2 hgt; nlinarith [hx.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← intervalIntegral.integral_of_le huv,
    intervalIntegral_sub_sq_eq]

private lemma intervalIntegral_split_minSqDist (α : Finset ℝ) (a b c : ℝ) :
    ∫ x in a..c, minSqDist α x =
      (∫ x in a..b, minSqDist α x) + ∫ x in b..c, minSqDist α x :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_minSqDist α).intervalIntegrable _ _)
    ((continuous_minSqDist α).intervalIntegrable _ _)).symm

/-- Explicit $6$-point asymmetric counterexample to Remark 3.1: the codebook
`{3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8}` is not symmetric about $3 / 4$ and achieves
distortion error `7961 / 1536000 < 1 / 192`. -/
theorem remark31_symmetry_counterexample :
    ¬ IsSymmetricCodebook ({3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8} : Finset ℝ) ∧
      distortionError (overlapUniformMeasure (1 / 2))
        ({3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8} : Finset ℝ) = 7961 / 1536000 ∧
      (7961 : ℝ) / 1536000 < 1 / 192 := by
  let α : Finset ℝ := {3 / 20, 9 / 20, 27 / 40, 9 / 10, 23 / 20, 11 / 8}
  have hnsymm : ¬ IsSymmetricCodebook α := by
    intro hsymm
    have hmem : 3 / 2 - (3 / 20 : ℝ) ∈ α :=
      (isSymmetricCodebook_mem_iff hsymm (3 / 20)).mpr (by simp [α])
    simp only [α, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h <;> norm_num at h
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) α = 7961 / 1536000 := by
    rw [distortionError_eq_integral_minSqDist,
      integral_overlapUniformMeasure (by norm_num) (by norm_num) (continuous_minSqDist α)]
    have hI1 : ∫ x in (0 : ℝ)..(1 / 2), minSqDist α x = 41 / 12000 := by
      rw [intervalIntegral_split_minSqDist α 0 (3 / 10) (1 / 2),
        intervalIntegral_minSqDist_of_midpoints (a := 3 / 20) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num),
        intervalIntegral_minSqDist_of_midpoints (a := 9 / 20) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num)]
      norm_num
    have hI2 : ∫ x in (1 / 2 : ℝ)..1, minSqDist α x = 3364 / 1536000 := by
      rw [intervalIntegral_split_minSqDist α (1 / 2) (9 / 16) 1,
        intervalIntegral_split_minSqDist α (9 / 16) (63 / 80) 1,
        intervalIntegral_minSqDist_of_midpoints (a := 9 / 20) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num),
        intervalIntegral_minSqDist_of_midpoints (a := 27 / 40) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num),
        intervalIntegral_minSqDist_of_midpoints (a := 9 / 10) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num)]
      norm_num
    have hI3 : ∫ x in (1 : ℝ)..(3 / 2), minSqDist α x = 3946 / 1536000 := by
      rw [intervalIntegral_split_minSqDist α 1 (41 / 40) (3 / 2),
        intervalIntegral_split_minSqDist α (41 / 40) (101 / 80) (3 / 2),
        intervalIntegral_minSqDist_of_midpoints (a := 9 / 10) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num),
        intervalIntegral_minSqDist_of_midpoints (a := 23 / 20) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num),
        intervalIntegral_minSqDist_of_midpoints (a := 11 / 8) (by simp [α]) (by norm_num)
          (by simp [α]; norm_num)]
      norm_num
    rw [hI1, hI2, hI3]; norm_num
  exact ⟨hnsymm, hdist, by norm_num⟩

/-! ### Cumulative Mass and First Moment for `overlapUniformMeasure (1 / 2)` -/

private noncomputable def cdfHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t / 2 else if t ≤ 1 then t - 1 / 4 else t / 2 + 1 / 4

private noncomputable def momHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t ^ 2 / 4 else if t ≤ 1 then t ^ 2 / 2 - 1 / 16 else t ^ 2 / 4 + 3 / 16

private lemma cdfHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : cdfHalf t = t / 2 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma cdfHalf_mid {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) : cdfHalf t = t - 1 / 4 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma cdfHalf_ge_one {t : ℝ} (h : 1 ≤ t) : cdfHalf t = t / 2 + 1 / 4 := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma momHalf_le_half {t : ℝ} (h : t ≤ 1 / 2) : momHalf t = t ^ 2 / 4 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma momHalf_mid {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) :
    momHalf t = t ^ 2 / 2 - 1 / 16 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma momHalf_ge_one {t : ℝ} (h : 1 ≤ t) : momHalf t = t ^ 2 / 4 + 3 / 16 := by
  unfold momHalf; split_ifs <;> nlinarith

private lemma cdfHalf_reflect (t : ℝ) : cdfHalf (3 / 2 - t) = 1 - cdfHalf t := by
  unfold cdfHalf; split_ifs <;> linarith

private lemma momHalf_reflect (t : ℝ) :
    momHalf (3 / 2 - t) = 3 / 4 - (3 / 2) * cdfHalf t + momHalf t := by
  unfold momHalf cdfHalf; split_ifs <;> nlinarith

private lemma setIntegral_Iic_overlapUniformHalf_continuous {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      if t ≤ 1 / 2 then (1 / 2) * ∫ x in (0 : ℝ)..t, g x
      else if t ≤ 1 then (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + ∫ x in (1 / 2 : ℝ)..t, g x
      else (1 / 2) * (∫ x in (0 : ℝ)..(1 / 2), g x) + (∫ x in (1 / 2 : ℝ)..1, g x) +
        (1 / 2) * ∫ x in (1 : ℝ)..t, g x := by
  have hwd : ∫ x in Iic t, g x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Iic t, overlapUniformDensity (1 / 2) x * g x := by
    rw [overlapUniformMeasure_def, ← integral_indicator measurableSet_Iic,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_overlapUniformDensity (1 / 2)).aemeasurable
        (Filter.Eventually.of_forall (overlapUniformDensity_nonneg (by norm_num) (by norm_num))),
      ← integral_indicator measurableSet_Iic]
    congr 1; ext x; by_cases hx : x ∈ Iic t <;> simp [hx, smul_eq_mul]
  rw [hwd]
  have hint_all : Integrable (fun x ↦ overlapUniformDensity (1 / 2) x * g x) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 3 / 2).exists_bound_of_continuousOn
      hg.continuousOn
    refine ((integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ M) (Icc 0 (3 / 2)) volume)
      |>.integrable_indicator measurableSet_Icc).mono'
      ((measurable_overlapUniformDensity (1 / 2)).mul hg.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (0 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      have hd : |overlapUniformDensity (1 / 2) x| ≤ 1 := by
        rw [abs_of_nonneg (overlapUniformDensity_nonneg (by norm_num) (by norm_num) x),
          overlapUniformDensity_def]
        split_ifs <;> norm_num
      exact (mul_le_mul hd (by simpa [Real.norm_eq_abs] using hM x hx) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M)
    · rw [Set.indicator_of_notMem hx, overlapUniformDensity_def]
      have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
      have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
      simp only [h1, h2, h3, ↓reduceIte, zero_mul, norm_zero, le_refl]
  have hIic0 : ∫ x in Iic (0 : ℝ), overlapUniformDensity (1 / 2) x * g x = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxlt : x < 0 := hx
    have h1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.1]
    have h2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have h3 : x ∉ Ioc (1 : ℝ) (3 / 2) := fun h ↦ by linarith [h.1]
    simp only [overlapUniformDensity_def, h1, h2, h3, ↓reduceIte, zero_mul]
  rw [← Iic_union_Ioc_eq_Iic ht0, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint_all.integrableOn hint_all.integrableOn, hIic0, zero_add]
  have hseg1 : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 →
      ∫ x in Ioc (0 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        (1 / 2) * ∫ x in (0 : ℝ)..u, g x := by
    intro u hu0 hu12
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) (fun x ↦ (1 / 2) * g x)
        (Ioc (0 : ℝ) u) := fun x hx ↦ by
      have hx1 : x ∈ Icc (0 : ℝ) (1 / 2) := ⟨hx.1.le, hx.2.trans hu12⟩
      simp only [overlapUniformDensity_def, hx1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu0]
  have hseg2 : ∀ {u : ℝ}, 1 / 2 ≤ u → u ≤ 1 →
      ∫ x in Ioc (1 / 2 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        ∫ x in (1 / 2 : ℝ)..u, g x := by
    intro u hu12 hu1
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) g (Ioc (1 / 2 : ℝ) u) :=
      fun x hx ↦ by
        have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr h.2 hx.1
        have hx2 : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.trans hu1⟩
        simp only [overlapUniformDensity_def, hx1, hx2, ↓reduceIte, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hu12]
  have hseg3 : ∀ {u : ℝ}, 1 ≤ u → u ≤ 3 / 2 →
      ∫ x in Ioc (1 : ℝ) u, overlapUniformDensity (1 / 2) x * g x =
        (1 / 2) * ∫ x in (1 : ℝ)..u, g x := by
    intro u hu1 hu32
    have hc : EqOn (fun x ↦ overlapUniformDensity (1 / 2) x * g x) (fun x ↦ (1 / 2) * g x)
        (Ioc (1 : ℝ) u) := fun x hx ↦ by
      have hx1 : x ∉ Icc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, hx.1]
      have hx2 : x ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 hx.1
      have hx3 : x ∈ Ioc (1 : ℝ) (3 / 2) := ⟨hx.1, hx.2.trans hu32⟩
      simp only [overlapUniformDensity_def, hx1, hx2, hx3, ↓reduceIte]; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc hc, integral_const_mul,
      ← intervalIntegral.integral_of_le hu1]
  split_ifs with h1 h2
  · exact hseg1 ht0 h1
  · have ht12 : (1 / 2 : ℝ) ≤ t := (not_le.mp h1).le
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) ht12,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      hseg1 (by norm_num) le_rfl, hseg2 ht12 h2]
  · have ht1 : (1 : ℝ) ≤ t := (not_le.mp h2).le
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1) ht1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn,
      hseg1 (by norm_num) le_rfl, hseg2 (by norm_num) le_rfl, hseg3 ht1 ht32]

private lemma overlapUniformHalf_real_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Iic t) = cdfHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := fun _ : ℝ ↦ (1 : ℝ))
    continuous_const ht0 ht32
  simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    sub_zero] at h
  rw [h]; unfold cdfHalf; split_ifs <;> ring

private lemma setIntegral_Iic_overlapUniformHalf {t : ℝ} (ht0 : 0 ≤ t) (ht32 : t ≤ 3 / 2) :
    ∫ x in Iic t, x ∂(overlapUniformMeasure (1 / 2)) = momHalf t := by
  have h := setIntegral_Iic_overlapUniformHalf_continuous (g := id) continuous_id' ht0 ht32
  have hint_id : ∀ a b : ℝ, ∫ x in a..b, (x : ℝ) = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hp := integral_pow (a := a) (b := b) (n := 1)
    simp only [pow_one, Nat.cast_one] at hp
    linarith
  simp only [id_eq] at h
  simp_rw [hint_id] at h
  rw [h]; unfold momHalf; split_ifs <;> ring

private lemma overlapUniformHalf_real_Icc {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv32 : v ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Icc u v) = cdfHalf v - cdfHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hcongr : (overlapUniformMeasure (1 / 2)).real (Icc u v) =
      (overlapUniformMeasure (1 / 2)).real (Ioc u v) :=
    measureReal_congr Ioc_ae_eq_Icc.symm
  have hadd : (overlapUniformMeasure (1 / 2)).real (Iic v) =
      (overlapUniformMeasure (1 / 2)).real (Iic u) +
        (overlapUniformMeasure (1 / 2)).real (Ioc u v) := by
    rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic huv]
  rw [overlapUniformHalf_real_Iic (hu0.trans huv) hv32,
    overlapUniformHalf_real_Iic hu0 (huv.trans hv32)] at hadd
  linarith

private lemma setIntegral_Icc_overlapUniformHalf {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv32 : v ≤ 3 / 2) :
    ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) = momHalf v - momHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hint : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hcongr : ∫ x in Icc u v, x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) :=
    setIntegral_congr_set Ioc_ae_eq_Icc.symm
  have hadd : ∫ x in Iic v, x ∂(overlapUniformMeasure (1 / 2)) =
      (∫ x in Iic u, x ∂(overlapUniformMeasure (1 / 2))) +
        ∫ x in Ioc u v, x ∂(overlapUniformMeasure (1 / 2)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic huv]
  rw [setIntegral_Iic_overlapUniformHalf (hu0.trans huv) hv32,
    setIntegral_Iic_overlapUniformHalf hu0 (huv.trans hv32)] at hadd
  linarith

private lemma overlapUniformHalf_real_Ici {u : ℝ} (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2) :
    (overlapUniformMeasure (1 / 2)).real (Ici u) = 1 - cdfHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hcongr : (overlapUniformMeasure (1 / 2)).real (Ici u) =
      (overlapUniformMeasure (1 / 2)).real (Ioi u) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have hadd : (overlapUniformMeasure (1 / 2)).real (Iic u) +
      (overlapUniformMeasure (1 / 2)).real (Ioi u) = 1 := by
    rw [← measureReal_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      Measure.real, measure_univ, ENNReal.toReal_one]
  rw [overlapUniformHalf_real_Iic hu0 hu32] at hadd
  linarith

private lemma setIntegral_Ici_overlapUniformHalf {u : ℝ} (hu0 : 0 ≤ u) (hu32 : u ≤ 3 / 2) :
    ∫ x in Ici u, x ∂(overlapUniformMeasure (1 / 2)) = 3 / 4 - momHalf u := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have := nullSingletonClass_overlapUniformMeasure (1 / 2)
  have hint : Integrable (fun x : ℝ ↦ x) (overlapUniformMeasure (1 / 2)) :=
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).integrable
      one_le_two
  have hcongr : ∫ x in Ici u, x ∂(overlapUniformMeasure (1 / 2)) =
      ∫ x in Ioi u, x ∂(overlapUniformMeasure (1 / 2)) :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have hadd : (∫ x in Iic u, x ∂(overlapUniformMeasure (1 / 2))) +
      (∫ x in Ioi u, x ∂(overlapUniformMeasure (1 / 2))) = 3 / 4 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ,
      overlapUniformMeasure_expectation (by norm_num) (by norm_num)]
    norm_num
  rw [setIntegral_Iic_overlapUniformHalf hu0 hu32] at hadd
  linarith

private lemma optimal_centroid_mul_eq {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) {a : ℝ} (ha : a ∈ α) :
    a * (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) =
      ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hP2 := memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  have hsupp := support_overlapUniformMeasure_infinite (1 / 2)
  have hcent := optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha
  have hpos : 0 < overlapUniformMeasure (1 / 2) (Metric.voronoiCell (α : Set ℝ) a) := by
    rw [← voronoiRegion_eq_voronoiCell]
    exact hopt.measure_voronoiRegion_pos hP2.norm.integrable_sq
      (by rw [hsupp.encard_eq]; exact le_top) ha
  have hm_pos : 0 < (overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hcent
  change a = ((overlapUniformMeasure (1 / 2)).real (Metric.voronoiCell (α : Set ℝ) a))⁻¹ *
    ∫ x in Metric.voronoiCell (α : Set ℝ) a, x ∂(overlapUniformMeasure (1 / 2)) at hcent
  nth_rw 1 [hcent]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

private lemma card_eq_of_isOptimalQuantizer_half {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (overlapUniformMeasure (1 / 2)) α) : α.card = n := by
  have := isProbabilityMeasure_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)
  exact hopt.card_eq_of_infinite_support
    (memLp_id_two_overlapUniformMeasure (p := 1 / 2) (by norm_num) (by norm_num)).norm.integrable_sq
    (support_overlapUniformMeasure_infinite (1 / 2))

private lemma abs_sub_le_iff_le_mid {a b x : ℝ} (hab : a < b) :
    |x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2 := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

private lemma abs_sub_le_iff_mid_le {a b x : ℝ} (hab : a < b) :
    |x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x := by
  rw [← sq_le_sq]; constructor <;> intro h <;> nlinarith

/-! ### Proposition 3.2: Optimal 2-Means -/

private lemma two_means_centroid_no_left {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h12 : a₁ < a₂)
    (hC1 : a₁ * cdfHalf ((a₁ + a₂) / 2) = momHalf ((a₁ + a₂) / 2))
    (hC2 : a₂ * (1 - cdfHalf ((a₁ + a₂) / 2)) = 3 / 4 - momHalf ((a₁ + a₂) / 2))
    (hm : (a₁ + a₂) / 2 ≤ 1 / 2) : False := by
  set m := (a₁ + a₂) / 2 with hm_def
  have hm_pos : 0 < m := by linarith
  rw [cdfHalf_le_half hm, momHalf_le_half hm] at hC1 hC2
  have ha1 : a₁ = m / 2 := by nlinarith
  have ha2 : a₂ = 3 * m / 2 := by linarith
  rw [ha2] at hC2
  have hpoly : 2 * m ^ 2 - 6 * m + 3 = 0 := by linarith
  have hpos : 0 < 2 * (m - 1 / 2) ^ 2 + 4 * (1 / 2 - m) + 1 / 2 := by nlinarith
  linarith [show 2 * m ^ 2 - 6 * m + 3 = 2 * (m - 1 / 2) ^ 2 + 4 * (1 / 2 - m) + 1 / 2 by ring]

private lemma eq_pair_of_isOptimalQuantizer_two {α : Finset ℝ}
    (hopt : IsOptimalNMeans 2 (overlapUniformMeasure (1 / 2)) α) :
    α = {7 / 16, 17 / 16} := by
  have hcard : α.card = 2 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  set a₁ := c 0
  set a₂ := c 1
  have ha1_mem : a₁ ∈ α := Finset.orderEmbOfFin_mem α hcard 0
  have ha2_mem : a₂ ∈ α := Finset.orderEmbOfFin_mem α hcard 1
  have h12 : a₁ < a₂ := c.strictMono (by decide : (0 : Fin 2) < 1)
  have hα_eq : α = {a₁, a₂} := by
    ext x
    rw [← Finset.image_orderEmbOfFin_univ α hcard, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
  have hIoo1 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha1_mem
  have hIoo2 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha2_mem
  set m := (a₁ + a₂) / 2 with hm_def
  have hm0 : 0 ≤ m := by linarith [hIoo1.1, hIoo2.1]
  have hm32 : m ≤ 3 / 2 := by linarith [hIoo1.2, hIoo2.2]
  have hV1 : Metric.voronoiCell (α : Set ℝ) a₁ = Iic m := by
    ext x
    simp only [Metric.mem_voronoiCell_iff, hα_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq, mem_Iic, hm_def]
    exact ⟨fun h ↦ (abs_sub_le_iff_le_mid h12).mp (h a₂ (Or.inr rfl)),
      fun hx b hb ↦ hb.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ (abs_sub_le_iff_le_mid h12).mpr hx)⟩
  have hV2 : Metric.voronoiCell (α : Set ℝ) a₂ = Ici m := by
    ext x
    simp only [Metric.mem_voronoiCell_iff, hα_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq, mem_Ici, hm_def]
    exact ⟨fun h ↦ (abs_sub_le_iff_mid_le h12).mp (h a₁ (Or.inl rfl)),
      fun hx b hb ↦ hb.elim (fun h ↦ h ▸ (abs_sub_le_iff_mid_le h12).mpr hx) (fun h ↦ h ▸ le_rfl)⟩
  have hC1 : a₁ * cdfHalf m = momHalf m := by
    have h := optimal_centroid_mul_eq hopt ha1_mem
    rwa [hV1, overlapUniformHalf_real_Iic hm0 hm32,
      setIntegral_Iic_overlapUniformHalf hm0 hm32] at h
  have hC2 : a₂ * (1 - cdfHalf m) = 3 / 4 - momHalf m := by
    have h := optimal_centroid_mul_eq hopt ha2_mem
    rwa [hV2, overlapUniformHalf_real_Ici hm0 hm32,
      setIntegral_Ici_overlapUniformHalf hm0 hm32] at h
  by_cases hm12 : m ≤ 1 / 2
  · exact (two_means_centroid_no_left hIoo1.1 h12 hC1 hC2 hm12).elim
  · by_cases hm1 : m < 1
    · have hm12' : 1 / 2 < m := not_le.mp hm12
      rw [cdfHalf_mid hm12'.le hm1.le, momHalf_mid hm12'.le hm1.le] at hC1 hC2
      have hcomb : (4 * m - 3) * (8 * m ^ 2 - 12 * m + 3) = 0 := by
        have ha2' : a₂ * (5 / 4 - m) = 13 / 16 - m ^ 2 / 2 := by linarith
        have h1 : (m ^ 2 / 2 - 1 / 16) * (5 / 4 - m) + (13 / 16 - m ^ 2 / 2) * (m - 1 / 4) =
            2 * m * (m - 1 / 4) * (5 / 4 - m) := by
          calc
            (m ^ 2 / 2 - 1 / 16) * (5 / 4 - m) + (13 / 16 - m ^ 2 / 2) * (m - 1 / 4)
              = a₁ * (m - 1 / 4) * (5 / 4 - m) + a₂ * (5 / 4 - m) * (m - 1 / 4) := by
                rw [hC1, ha2']
            _ = (a₁ + a₂) * (m - 1 / 4) * (5 / 4 - m) := by ring
            _ = 2 * m * (m - 1 / 4) * (5 / 4 - m) := by rw [show a₁ + a₂ = 2 * m by linarith]
        linarith
      have hquad : 8 * m ^ 2 - 12 * m + 3 < 0 := by
        have hid : 8 * m ^ 2 - 12 * m + 3 = 8 * (m - 1 / 2) * (m - 1) - 1 := by ring
        nlinarith
      have hm34 : m = 3 / 4 := by
        rcases mul_eq_zero.mp hcomb with hlin | hq <;> linarith
      have ha1_val : a₁ = 7 / 16 := by rw [hm34] at hC1; linarith
      have ha2_val : a₂ = 17 / 16 := by linarith
      rw [hα_eq, ha1_val, ha2_val]
    · have hm1' : 1 ≤ m := not_lt.mp hm1
      have hmid_refl : ((3 / 2 - a₂) + (3 / 2 - a₁)) / 2 = 3 / 2 - m := by linarith
      have hC1' : (3 / 2 - a₂) * cdfHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) =
          momHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) := by
        rw [hmid_refl, cdfHalf_reflect, momHalf_reflect]; linarith
      have hC2' : (3 / 2 - a₁) * (1 - cdfHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2)) =
          3 / 4 - momHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) := by
        rw [hmid_refl, cdfHalf_reflect, momHalf_reflect]; linarith
      exact (two_means_centroid_no_left (by linarith [hIoo2.2]) (by linarith) hC1' hC2'
        (by rw [hmid_refl]; linarith)).elim

/-- **Proposition 3.2**: For `overlapUniformMeasure (1 / 2)`,
`{7 / 16, 17 / 16}` is the unique optimal set of $2$-means, with exact $2$-nd quantization error
$V_2 = 37 / 768$. -/
theorem prop1_two_means :
    IsOptimalNMeans 2 (overlapUniformMeasure (1 / 2)) ({7 / 16, 17 / 16} : Finset ℝ) ∧
      quantizationError 2 (overlapUniformMeasure (1 / 2)) = 37 / 768 ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 2 (overlapUniformMeasure (1 / 2)) α →
        α = {7 / 16, 17 / 16} := by
  obtain ⟨α₀, hopt₀, -⟩ :=
    exists_isOptimalNMeans_overlapUniform (p := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 2)
  rw [eq_pair_of_isOptimalQuantizer_two hopt₀] at hopt₀
  have hsymm : IsSymmetricCodebook ({7 / 16, 17 / 16} : Finset ℝ) := by
    refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> [exact Or.inr (by norm_num); exact Or.inl (by norm_num)]
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) ({7 / 16, 17 / 16} : Finset ℝ) =
      37 / 768 := by
    rw [distortionError_overlapUniformHalf_eq_half_left _ hsymm,
      intervalIntegral_minSqDist_of_midpoints (a := 7 / 16) (by simp) (by norm_num)
        (by simp; norm_num),
      intervalIntegral_minSqDist_of_midpoints (a := 7 / 16) (by simp) (by norm_num)
        (by simp; norm_num)]
    norm_num
  exact ⟨hopt₀, hopt₀.distortionError_eq_quantizationError.symm.trans hdist,
    fun α hopt ↦ eq_pair_of_isOptimalQuantizer_two hopt⟩

/-! ### Proposition 3.3: Optimal 3-Means -/

private lemma three_means_centroid_no_left {a₁ a₂ a₃ : ℝ}
    (h0 : 0 < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hC1 : a₁ * cdfHalf ((a₁ + a₂) / 2) = momHalf ((a₁ + a₂) / 2))
    (hC2 : a₂ * (cdfHalf ((a₂ + a₃) / 2) - cdfHalf ((a₁ + a₂) / 2)) =
      momHalf ((a₂ + a₃) / 2) - momHalf ((a₁ + a₂) / 2))
    (hC3 : a₃ * (1 - cdfHalf ((a₂ + a₃) / 2)) = 3 / 4 - momHalf ((a₂ + a₃) / 2))
    (hy1 : (a₁ + a₂) / 2 < 1 / 2) (hy2 : (a₂ + a₃) / 2 ≤ 1) : False := by
  set y₁ := (a₁ + a₂) / 2 with hy1_def
  set y₂ := (a₂ + a₃) / 2 with hy2_def
  have hy1_pos : 0 < y₁ := by linarith
  have hy12 : y₁ < y₂ := by linarith
  rw [cdfHalf_le_half hy1.le, momHalf_le_half hy1.le] at hC1 hC2
  have ha1 : a₁ = y₁ / 2 := by nlinarith
  have ha2 : a₂ = 3 * y₁ / 2 := by linarith
  have ha3 : a₃ = 2 * y₂ - 3 * y₁ / 2 := by linarith
  by_cases hy2_lo : y₂ ≤ 1 / 2
  · rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha2] at hC2
    rw [cdfHalf_le_half hy2_lo, momHalf_le_half hy2_lo, ha3] at hC3
    have hy2_eq : y₂ = 2 * y₁ := by nlinarith
    have hpoly : 3 * y₂ ^ 2 - 10 * y₂ + 6 = 0 := by nlinarith
    have hpos : 0 < 3 * (y₂ - 1 / 2) ^ 2 + 7 * (1 / 2 - y₂) + 7 / 4 := by nlinarith
    linarith [show 3 * y₂ ^ 2 - 10 * y₂ + 6 =
      3 * (y₂ - 1 / 2) ^ 2 + 7 * (1 / 2 - y₂) + 7 / 4 by ring]
  · have hy2_gt : 1 / 2 < y₂ := not_le.mp hy2_lo
    rw [cdfHalf_mid hy2_gt.le hy2, momHalf_mid hy2_gt.le hy2, ha2] at hC2
    rw [cdfHalf_mid hy2_gt.le hy2, momHalf_mid hy2_gt.le hy2, ha3] at hC3
    have hE2 : 8 * y₂ ^ 2 - 24 * y₁ * y₂ + 8 * y₁ ^ 2 + 6 * y₁ - 1 = 0 := by linarith
    have hE3 : 6 * y₁ * (5 - 4 * y₂) = -24 * y₂ ^ 2 + 40 * y₂ - 13 := by linarith
    let P := -24 * y₂ ^ 2 + 40 * y₂ - 13
    let Q := 6 * (5 - 4 * y₂)
    have hQy1 : Q * y₁ = P := by dsimp only [P, Q]; linarith
    have hfac : 32 * (1 - y₂) * (144 * y₂ ^ 3 - 384 * y₂ ^ 2 + 302 * y₂ - 59) = 0 := by
      have hmul : Q ^ 2 * (8 * y₂ ^ 2 - 24 * y₁ * y₂ + 8 * y₁ ^ 2 + 6 * y₁ - 1) = 0 := by
        rw [hE2, mul_zero]
      have hexp : Q ^ 2 * (8 * y₂ ^ 2 - 24 * y₁ * y₂ + 8 * y₁ ^ 2 + 6 * y₁ - 1) =
          8 * y₂ ^ 2 * Q ^ 2 - 24 * y₂ * Q * (Q * y₁) + 8 * (Q * y₁) ^ 2 +
            6 * Q * (Q * y₁) - Q ^ 2 := by ring
      rw [hexp, hQy1] at hmul
      have hid : 8 * y₂ ^ 2 * Q ^ 2 - 24 * y₂ * Q * P + 8 * P ^ 2 + 6 * Q * P - Q ^ 2 =
          32 * (1 - y₂) * (144 * y₂ ^ 3 - 384 * y₂ ^ 2 + 302 * y₂ - 59) := by
        dsimp only [P, Q]; ring
      linarith
    have hcub_pos : 0 < 144 * y₂ ^ 3 - 384 * y₂ ^ 2 + 302 * y₂ - 59 := by
      have hid : 144 * y₂ ^ 3 - 384 * y₂ ^ 2 + 302 * y₂ - 59 =
          3 + (1 - y₂) * (22 + 144 * (1 - y₂) * (y₂ - 1 / 2) + 24 * (y₂ - 1 / 2)) := by ring
      have ht1 : 0 ≤ 1 - y₂ := sub_nonneg.mpr hy2
      have ht2 : 0 ≤ y₂ - 1 / 2 := sub_nonneg.mpr hy2_gt.le
      have hinner : 0 ≤ 22 + 144 * (1 - y₂) * (y₂ - 1 / 2) + 24 * (y₂ - 1 / 2) := by
        nlinarith [mul_nonneg ht1 ht2]
      linarith [mul_nonneg ht1 hinner]
    have hy2_one : y₂ = 1 := by
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    rw [hy2_one] at hE3
    linarith

private lemma eq_triple_of_isOptimalQuantizer_three {α : Finset ℝ}
    (hopt : IsOptimalNMeans 3 (overlapUniformMeasure (1 / 2)) α) :
    α = {1 / 4, 3 / 4, 5 / 4} := by
  have hcard : α.card = 3 := card_eq_of_isOptimalQuantizer_half hopt
  let c := α.orderEmbOfFin hcard
  set a₁ := c 0
  set a₂ := c 1
  set a₃ := c 2
  have ha1_mem : a₁ ∈ α := Finset.orderEmbOfFin_mem α hcard 0
  have ha2_mem : a₂ ∈ α := Finset.orderEmbOfFin_mem α hcard 1
  have ha3_mem : a₃ ∈ α := Finset.orderEmbOfFin_mem α hcard 2
  have h12 : a₁ < a₂ := c.strictMono (by decide : (0 : Fin 3) < 1)
  have h23 : a₂ < a₃ := c.strictMono (by decide : (1 : Fin 3) < 2)
  have h13 : a₁ < a₃ := h12.trans h23
  have hα_eq : α = {a₁, a₂, a₃} := by
    ext x
    rw [← Finset.image_orderEmbOfFin_univ α hcard, Finset.mem_image, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
  have hIoo1 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha1_mem
  have hIoo3 := optimal_quantizer_subset_Ioo (p := 1 / 2) (by norm_num) (by norm_num) hopt ha3_mem
  set y₁ := (a₁ + a₂) / 2 with hy1_def
  set y₂ := (a₂ + a₃) / 2 with hy2_def
  have hy1_0 : 0 ≤ y₁ := by linarith [hIoo1.1, h12]
  have hy12 : y₁ ≤ y₂ := by linarith
  have hy2_32 : y₂ ≤ 3 / 2 := by linarith [hIoo3.2, h23]
  have hV1 : Metric.voronoiCell (α : Set ℝ) a₁ = Iic y₁ := by
    ext x
    simp only [Metric.mem_voronoiCell_iff, hα_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq, mem_Iic, hy1_def]
    refine ⟨fun h ↦ (abs_sub_le_iff_le_mid h12).mp (h a₂ (Or.inr (Or.inl rfl))), ?_⟩
    rintro hx b (rfl | rfl | rfl)
    · exact le_rfl
    · exact (abs_sub_le_iff_le_mid h12).mpr hx
    · exact (abs_sub_le_iff_le_mid h13).mpr (by linarith)
  have hV2 : Metric.voronoiCell (α : Set ℝ) a₂ = Icc y₁ y₂ := by
    ext x
    simp only [Metric.mem_voronoiCell_iff, hα_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq, mem_Icc, hy1_def, hy2_def]
    refine ⟨fun h ↦ ⟨(abs_sub_le_iff_mid_le h12).mp (h a₁ (Or.inl rfl)),
      (abs_sub_le_iff_le_mid h23).mp (h a₃ (Or.inr (Or.inr rfl)))⟩, ?_⟩
    rintro ⟨hx1, hx2⟩ b (rfl | rfl | rfl)
    · exact (abs_sub_le_iff_mid_le h12).mpr hx1
    · exact le_rfl
    · exact (abs_sub_le_iff_le_mid h23).mpr hx2
  have hV3 : Metric.voronoiCell (α : Set ℝ) a₃ = Ici y₂ := by
    ext x
    simp only [Metric.mem_voronoiCell_iff, hα_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Real.dist_eq, mem_Ici, hy2_def]
    refine ⟨fun h ↦ (abs_sub_le_iff_mid_le h23).mp (h a₂ (Or.inr (Or.inl rfl))), ?_⟩
    rintro hx b (rfl | rfl | rfl)
    · exact (abs_sub_le_iff_mid_le h13).mpr (by linarith)
    · exact (abs_sub_le_iff_mid_le h23).mpr hx
    · exact le_rfl
  have hC1 : a₁ * cdfHalf y₁ = momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha1_mem
    rwa [hV1, overlapUniformHalf_real_Iic hy1_0 (hy12.trans hy2_32),
      setIntegral_Iic_overlapUniformHalf hy1_0 (hy12.trans hy2_32)] at h
  have hC2 : a₂ * (cdfHalf y₂ - cdfHalf y₁) = momHalf y₂ - momHalf y₁ := by
    have h := optimal_centroid_mul_eq hopt ha2_mem
    rwa [hV2, overlapUniformHalf_real_Icc hy1_0 hy12 hy2_32,
      setIntegral_Icc_overlapUniformHalf hy1_0 hy12 hy2_32] at h
  have hC3 : a₃ * (1 - cdfHalf y₂) = 3 / 4 - momHalf y₂ := by
    have h := optimal_centroid_mul_eq hopt ha3_mem
    rwa [hV3, overlapUniformHalf_real_Ici (hy1_0.trans hy12) hy2_32,
      setIntegral_Ici_overlapUniformHalf (hy1_0.trans hy12) hy2_32] at h
  by_cases hy1_lt : y₁ < 1 / 2
  · by_cases hy2_le : y₂ ≤ 1
    · exact (three_means_centroid_no_left hIoo1.1 h12 h23 hC1 hC2 hC3 hy1_lt hy2_le).elim
    · have hy2_gt : 1 < y₂ := not_le.mp hy2_le
      rw [cdfHalf_le_half hy1_lt.le, momHalf_le_half hy1_lt.le] at hC1
      rw [cdfHalf_ge_one hy2_gt.le, momHalf_ge_one hy2_gt.le] at hC3
      have ha1 : a₁ = y₁ / 2 := by nlinarith [show 0 < y₁ by linarith [hIoo1.1, h12]]
      have ha3 : a₃ = (3 / 2 + y₂) / 2 := by
        nlinarith [show 0 < 3 / 2 - y₂ by linarith [hIoo3.2, h23]]
      linarith
  · have hy1_ge : 1 / 2 ≤ y₁ := not_lt.mp hy1_lt
    by_cases hy2_le : y₂ ≤ 1
    · rw [cdfHalf_mid hy1_ge (hy12.trans hy2_le), momHalf_mid hy1_ge (hy12.trans hy2_le)]
        at hC1 hC2
      rw [cdfHalf_mid (hy1_ge.trans hy12) hy2_le, momHalf_mid (hy1_ge.trans hy12) hy2_le] at hC2
      have ha2 : a₂ = (y₁ + y₂) / 2 := by
        have hdiff : y₂ - y₁ ≠ 0 := by linarith only [h12, h23, hy1_def, hy2_def]
        exact mul_right_cancel₀ hdiff (by linear_combination hC2)
      have ha1 : a₁ = (3 * y₁ - y₂) / 2 := by linarith only [ha2, hy1_def]
      have ha3 : a₃ = (3 * y₂ - y₁) / 2 := by linarith only [ha2, hy2_def]
      rw [ha1] at hC1
      have hfac : 2 * (y₂ - 1) * (4 * y₁ - 1) = (2 * y₁ - 1) * (8 * y₁ - 3) := by
        linear_combination -16 * hC1
      have hle0 : 2 * (y₂ - 1) * (4 * y₁ - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hy2_le]) (by linarith only [hy1_ge])
      have hge0 : 0 ≤ (2 * y₁ - 1) * (8 * y₁ - 3) :=
        mul_nonneg (by linarith only [hy1_ge]) (by linarith only [hy1_ge])
      have hprod0 : (2 * y₁ - 1) * (8 * y₁ - 3) = 0 := by linarith only [hfac, hle0, hge0]
      have hy1_eq : y₁ = 1 / 2 := by
        rcases mul_eq_zero.mp hprod0 with h | h <;> linarith only [h, hy1_ge]
      have hy2_eq : y₂ = 1 := by rw [hy1_eq] at hfac; linarith only [hfac]
      rw [hα_eq, show a₁ = 1 / 4 by linarith only [ha1, hy1_eq, hy2_eq],
        show a₂ = 3 / 4 by linarith only [ha2, hy1_eq, hy2_eq],
        show a₃ = 5 / 4 by linarith only [ha3, hy1_eq, hy2_eq]]
    · have hy2_gt : 1 < y₂ := not_le.mp hy2_le
      have hm1 : ((3 / 2 - a₃) + (3 / 2 - a₂)) / 2 = 3 / 2 - y₂ := by linarith only [hy2_def]
      have hm2 : ((3 / 2 - a₂) + (3 / 2 - a₁)) / 2 = 3 / 2 - y₁ := by linarith only [hy1_def]
      have hC1' : (3 / 2 - a₃) * cdfHalf (((3 / 2 - a₃) + (3 / 2 - a₂)) / 2) =
          momHalf (((3 / 2 - a₃) + (3 / 2 - a₂)) / 2) := by
        rw [hm1, cdfHalf_reflect, momHalf_reflect]; linear_combination -hC3
      have hC2' : (3 / 2 - a₂) * (cdfHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) -
            cdfHalf (((3 / 2 - a₃) + (3 / 2 - a₂)) / 2)) =
          momHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) -
            momHalf (((3 / 2 - a₃) + (3 / 2 - a₂)) / 2) := by
        rw [hm1, hm2, cdfHalf_reflect, cdfHalf_reflect, momHalf_reflect, momHalf_reflect]
        linear_combination -hC2
      have hC3' : (3 / 2 - a₁) * (1 - cdfHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2)) =
          3 / 4 - momHalf (((3 / 2 - a₂) + (3 / 2 - a₁)) / 2) := by
        rw [hm2, cdfHalf_reflect, momHalf_reflect]; linear_combination -hC1
      exact (three_means_centroid_no_left (by linarith only [hIoo3.2]) (by linarith only [h23])
        (by linarith only [h12]) hC1' hC2' hC3' (by rw [hm1]; linarith only [hy2_gt])
        (by rw [hm2]; linarith only [hy1_ge])).elim

/-- **Proposition 3.3**: For `overlapUniformMeasure (1 / 2)`,
`{1 / 4, 3 / 4, 5 / 4}` is the unique optimal set of $3$-means, with exact $3$-rd quantization error
$V_3 = 1 / 48$. -/
theorem prop2_three_means :
    IsOptimalNMeans 3 (overlapUniformMeasure (1 / 2)) ({1 / 4, 3 / 4, 5 / 4} : Finset ℝ) ∧
      quantizationError 3 (overlapUniformMeasure (1 / 2)) = 1 / 48 ∧
      ∀ α : Finset ℝ, IsOptimalNMeans 3 (overlapUniformMeasure (1 / 2)) α →
        α = {1 / 4, 3 / 4, 5 / 4} := by
  obtain ⟨α₀, hopt₀, -⟩ :=
    exists_isOptimalNMeans_overlapUniform (p := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num : 1 ≤ 3)
  rw [eq_triple_of_isOptimalQuantizer_three hopt₀] at hopt₀
  have hsymm : IsSymmetricCodebook ({1 / 4, 3 / 4, 5 / 4} : Finset ℝ) := by
    refine isSymmetricCodebook_of_forall_reflect fun a ha ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inl (by norm_num)
  have hdist : distortionError (overlapUniformMeasure (1 / 2)) ({1 / 4, 3 / 4, 5 / 4} : Finset ℝ) =
      1 / 48 := by
    rw [distortionError_overlapUniformHalf_eq_half_left _ hsymm,
      intervalIntegral_minSqDist_of_midpoints (a := 1 / 4) (by simp) (by norm_num)
        (by simp; norm_num),
      intervalIntegral_minSqDist_of_midpoints (a := 3 / 4) (by simp) (by norm_num)
        (by simp; norm_num)]
    norm_num
  exact ⟨hopt₀, hopt₀.distortionError_eq_quantizationError.symm.trans hdist,
    fun α hopt ↦ eq_triple_of_isOptimalQuantizer_three hopt⟩

end Papers.arxiv_2207_14152
