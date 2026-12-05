module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05689.Defs

import Mathlib.Tactic

/-!
# Hybrid Discrete-Continuous Rectangular $b$-Metric Spaces (Examples 3.4 and 3.10)

This module formalizes the family of hybrid real spaces
$\mathrm{HybridSet34}(b) = \{0, 1/2, 1/3, 1/4\} \cup [1, b]$ equipped with the piecewise symmetric
distance `hybridDist34 b` underlying Examples 3.4 ($b = 2$) and 3.10 ($b = 5/2$) of Mohamed Rossafi
and Abdelkarim Kari, *New fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric
spaces* (`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Parametrized hybrid carrier and distance**: `Example34Fin`, `HybridSet34 b`, and
   `hybridDist34 b`, assigning `0.16`, `0.04`, and `0.25` to the six unordered pairs of distinct
   points in $\{0, 1/2, 1/3, 1/4\}$ and $|x - y|^2$ to all other pairs.
2. **Complete $b$-rectangular metric structure ($s = 7/2$)**:
   `isRectangularBMetric_hybridDist34`, `isComplete_hybridDist34`, together with failure of both the
   ordinary metric triangle inequality (`not_isBMetric_one_hybridDist34`) and the unscaled
   $1$-rectangular inequality (`not_isRectangularBMetric_one_hybridDist34`).
3. **Example 3.4 and Example 3.10 carriers**: `(Example34Set, example34Dist)` ($b = 2$) and
   `(Example310Set, example310Dist)` ($b = 5/2$).

## Main declarations

- `Papers.arxiv_2201_05689.Example34Fin`, `Papers.arxiv_2201_05689.HybridSet34`,
  `Papers.arxiv_2201_05689.hybridDist34`,
  `Papers.arxiv_2201_05689.isRectangularBMetric_hybridDist34`,
  `Papers.arxiv_2201_05689.isComplete_hybridDist34`,
  `Papers.arxiv_2201_05689.not_isBMetric_one_hybridDist34`,
  `Papers.arxiv_2201_05689.not_isRectangularBMetric_one_hybridDist34`.
- `Papers.arxiv_2201_05689.Example34Set`, `Papers.arxiv_2201_05689.example34Dist`,
  `Papers.arxiv_2201_05689.Example310Set`, `Papers.arxiv_2201_05689.example310Dist`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 3:
  - Example 3.4 (`lines 548–566`): `Papers.arxiv_2201_05689.Example34Set`,
    `Papers.arxiv_2201_05689.example34Dist`,
    `Papers.arxiv_2201_05689.isRectangularBMetric_example34Dist`,
    `Papers.arxiv_2201_05689.isComplete_example34Dist`.
  - Example 3.10 (`lines 917–935`): `Papers.arxiv_2201_05689.Example310Set`,
    `Papers.arxiv_2201_05689.example310Dist`,
    `Papers.arxiv_2201_05689.isRectangularBMetric_example310Dist`,
    `Papers.arxiv_2201_05689.isComplete_example310Dist`.

## Formalization Notes

See `README.md#formalization-notes` (`hybridDist34 b` requires quadrilateral constant
$s \ge 141/41 \approx 3.439$ rather than $s = 3$; $s = 7/2$ makes `(HybridSet34 b, hybridDist34 b)`
a complete $b$-rectangular metric space while preserving all contraction bounds of Examples 3.4 and
3.10).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter Function RectangularBMetric Set
open scoped Topology

section HybridSpace34

/-- Four-point discrete subset $\{0, 1/2, 1/3, 1/4\} \subseteq \mathbb{R}$. -/
noncomputable def Example34Fin : Set ℝ := {0, 1 / 2, 1 / 3, 1 / 4}

/-- Definitional unfolding of `Example34Fin`. -/
lemma example34Fin_def : Example34Fin = ({0, 1 / 2, 1 / 3, 1 / 4} : Set ℝ) := rfl

@[simp, grind =]
lemma mem_example34Fin {x : ℝ} :
    x ∈ Example34Fin ↔ x = 0 ∨ x = 1 / 2 ∨ x = 1 / 3 ∨ x = 1 / 4 := by
  simp [Example34Fin]

/-- Hybrid real subset `Example34Fin ∪ [1, b]` parametrized by $b \in \mathbb{R}$. -/
noncomputable def HybridSet34 (b : ℝ) : Set ℝ := Example34Fin ∪ Icc (1 : ℝ) b

/-- Definitional unfolding of `HybridSet34`. -/
lemma hybridSet34_def (b : ℝ) : HybridSet34 b = Example34Fin ∪ Icc (1 : ℝ) b := rfl

@[simp, grind =]
lemma mem_hybridSet34 {b x : ℝ} : x ∈ HybridSet34 b ↔ x ∈ Example34Fin ∨ x ∈ Icc (1 : ℝ) b :=
  Iff.rfl

/-- `HybridSet34 b` is always nonempty (witnessed by $0$). -/
instance instNonemptyHybridSet34 (b : ℝ) : Nonempty (HybridSet34 b) :=
  ⟨⟨0, Or.inl (by simp)⟩⟩

/-- Symmetric piecewise distance on `HybridSet34 b` assigning `0.16`, `0.04`, and `0.25` to the six
unordered pairs of distinct elements of `Example34Fin` and $|x - y|^2$ elsewhere. -/
noncomputable def hybridDist34 (b : ℝ) (x y : HybridSet34 b) : ℝ :=
  if (x.1 = 0 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 2 ∧ y.1 = 0) ∨
      (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2)
    then 0.16
  else if (x.1 = 0 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 0) ∨
      (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 3)
    then 0.04
  else if (x.1 = 0 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 0) ∨
      (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2)
    then 0.25
  else |x.1 - y.1| ^ 2

/-- Definitional unfolding of `hybridDist34`. -/
lemma hybridDist34_def (b : ℝ) (x y : HybridSet34 b) :
    hybridDist34 b x y =
      if (x.1 = 0 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 2 ∧ y.1 = 0) ∨
          (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2)
        then 0.16
      else if (x.1 = 0 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 0) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 3)
        then 0.04
      else if (x.1 = 0 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 0) ∨
          (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2)
        then 0.25
      else |x.1 - y.1| ^ 2 := rfl

@[simp, grind =]
lemma hybridDist34_apply (b : ℝ) (x y : HybridSet34 b) :
    hybridDist34 b x y =
      if (x.1 = 0 ∧ y.1 = 1 / 2) ∨ (x.1 = 1 / 2 ∧ y.1 = 0) ∨
          (x.1 = 1 / 2 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 1 / 2)
        then 0.16
      else if (x.1 = 0 ∧ y.1 = 1 / 3) ∨ (x.1 = 1 / 3 ∧ y.1 = 0) ∨
          (x.1 = 1 / 3 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 3)
        then 0.04
      else if (x.1 = 0 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 0) ∨
          (x.1 = 1 / 2 ∧ y.1 = 1 / 4) ∨ (x.1 = 1 / 4 ∧ y.1 = 1 / 2)
        then 0.25
      else |x.1 - y.1| ^ 2 := rfl

private lemma hybridDist34_nonneg {b : ℝ} (x y : HybridSet34 b) : 0 ≤ hybridDist34 b x y := by
  simp only [hybridDist34_apply]
  split_ifs <;> positivity

private lemma hybridDist34_symm {b : ℝ} (x y : HybridSet34 b) :
    hybridDist34 b x y = hybridDist34 b y x := by
  simp only [hybridDist34_apply, abs_sub_comm (x : ℝ) (y : ℝ)]
  refine if_congr (by tauto) rfl (if_congr (by tauto) rfl (if_congr (by tauto) rfl rfl))

private lemma hybridDist34_eq_zero_iff {b : ℝ} {x y : HybridSet34 b} :
    hybridDist34 b x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · simp only [hybridDist34_apply] at h
    split_ifs at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · have hsq : |x.1 - y.1| ^ 2 = 0 := h
      rwa [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hsq
  · subst h
    simp only [hybridDist34_apply]
    split_ifs with c1 c2 c3
    · rcases c1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    · rcases c2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    · rcases c3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    · simp

/-- Every point of `Example34Fin` lies in $[0, 1/2]$. -/
lemma example34Fin_bounds {a : ℝ} (ha : a ∈ Example34Fin) : 0 ≤ a ∧ a ≤ 1 / 2 := by
  rcases mem_example34Fin.mp ha with rfl | rfl | rfl | rfl <;> constructor <;> norm_num

private lemma hybridSet34_one_le_of_not_fin {b : ℝ} (x : HybridSet34 b)
    (hx : (x : ℝ) ∉ Example34Fin) : 1 ≤ (x : ℝ) :=
  ((mem_hybridSet34.mp x.2).resolve_left hx).1

/-- Whenever at least one of $x, y \in \mathrm{HybridSet34}(b)$ lies outside `Example34Fin`,
`hybridDist34 b x y` equals $(x - y)^2$. -/
lemma hybridDist34_eq_sq_of_not_fin {b : ℝ} {x y : HybridSet34 b}
    (hxy : ¬ ((x : ℝ) ∈ Example34Fin ∧ (y : ℝ) ∈ Example34Fin)) :
    hybridDist34 b x y = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have not_pair : ∀ p q : ℝ, p ∈ Example34Fin → q ∈ Example34Fin →
      ¬ ((x : ℝ) = p ∧ (y : ℝ) = q) := fun p q hp hq ⟨hx, hy⟩ ↦
    hxy ⟨hx ▸ hp, hy ▸ hq⟩
  simp only [hybridDist34_apply]
  split_ifs with c1 c2 c3
  · exfalso
    rcases c1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      exact not_pair _ _ (by simp) (by simp) ⟨hx, hy⟩
  · exfalso
    rcases c2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      exact not_pair _ _ (by simp) (by simp) ⟨hx, hy⟩
  · exfalso
    rcases c3 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      exact not_pair _ _ (by simp) (by simp) ⟨hx, hy⟩
  · exact sq_abs _

private lemma hybridDist34_fin_le {b : ℝ} {x y : HybridSet34 b}
    (hx : (x : ℝ) ∈ Example34Fin) (hy : (y : ℝ) ∈ Example34Fin) :
    hybridDist34 b x y ≤ 0.25 := by
  rcases mem_example34Fin.mp hx with hxv | hxv | hxv | hxv <;>
    rcases mem_example34Fin.mp hy with hyv | hyv | hyv | hyv <;>
    · simp only [hybridDist34_apply, hxv, hyv]; norm_num

private lemma hybridDist34_fin_ge {b : ℝ} {x y : HybridSet34 b}
    (hx : (x : ℝ) ∈ Example34Fin) (hy : (y : ℝ) ∈ Example34Fin) (hxy : x ≠ y) :
    0.04 ≤ hybridDist34 b x y := by
  rcases mem_example34Fin.mp hx with hxv | hxv | hxv | hxv <;>
    rcases mem_example34Fin.mp hy with hyv | hyv | hyv | hyv <;>
    first
    | exact absurd (Subtype.ext (hxv.trans hyv.symm)) hxy
    | (simp only [hybridDist34_apply, hxv, hyv]; norm_num)

private lemma sq_sub_le_seven_halves_mul_add_sq (x y u v : ℝ) :
    (x - y) ^ 2 ≤ (7 / 2 : ℝ) * ((x - u) ^ 2 + (u - v) ^ 2 + (v - y) ^ 2) := by
  have h3 : (x - y) ^ 2 ≤ 3 * ((x - u) ^ 2 + (u - v) ^ 2 + (v - y) ^ 2) := by
    nlinarith [sq_nonneg ((x - u) - (u - v)), sq_nonneg ((u - v) - (v - y)),
      sq_nonneg ((v - y) - (x - u))]
  have hnn : 0 ≤ (x - u) ^ 2 + (u - v) ^ 2 + (v - y) ^ 2 := by positivity
  linarith

private lemma hybridDist34_sq_case {b : ℝ} {x y u v : HybridSet34 b}
    (hx_not : (x : ℝ) ∉ Example34Fin) (hy_fin : (y : ℝ) ∈ Example34Fin)
    (hu_not : (u : ℝ) ∉ Example34Fin) (hv_fin : (v : ℝ) ∈ Example34Fin) :
    hybridDist34 b x y ≤
      (7 / 2 : ℝ) * (hybridDist34 b x u + hybridDist34 b u v + hybridDist34 b v y) := by
  rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hx_not h.1,
    hybridDist34_eq_sq_of_not_fin fun h ↦ hx_not h.1,
    hybridDist34_eq_sq_of_not_fin fun h ↦ hu_not h.1]
  have hx1 : 1 ≤ (x : ℝ) := hybridSet34_one_le_of_not_fin x hx_not
  have hu1 : 1 ≤ (u : ℝ) := hybridSet34_one_le_of_not_fin u hu_not
  by_cases hsq : ((v : ℝ) - (y : ℝ)) ^ 2 ≤ hybridDist34 b v y
  · linarith [sq_sub_le_seven_halves_mul_add_sq (x : ℝ) (y : ℝ) (u : ℝ) (v : ℝ)]
  · have hvy_cases : ((v : ℝ) = 0 ∧ ((y : ℝ) = 1 / 2 ∨ (y : ℝ) = 1 / 3)) ∨
        ((v : ℝ) = 1 / 2 ∧ (y : ℝ) = 0) ∨ ((v : ℝ) = 1 / 3 ∧ (y : ℝ) = 0) := by
      rcases mem_example34Fin.mp hv_fin with hvv | hvv | hvv | hvv <;>
        rcases mem_example34Fin.mp hy_fin with hyv | hyv | hyv | hyv
      all_goals
        first
        | (exfalso; apply hsq; simp only [hybridDist34_apply, hvv, hyv]; norm_num; done)
        | exact Or.inl ⟨hvv, Or.inl hyv⟩
        | exact Or.inl ⟨hvv, Or.inr hyv⟩
        | exact Or.inr (Or.inl ⟨hvv, hyv⟩)
        | exact Or.inr (Or.inr ⟨hvv, hyv⟩)
    rcases hvy_cases with ⟨hvv, _⟩ | ⟨hvv, hyv⟩ | ⟨hvv, hyv⟩
    · have hy_bounds := example34Fin_bounds hy_fin
      have hxy_le : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ ((x : ℝ) - (v : ℝ)) ^ 2 := by
        rw [hvv, sub_zero]
        have h1 : 0 ≤ (x : ℝ) - (y : ℝ) := by linarith
        have h2 : (x : ℝ) - (y : ℝ) ≤ (x : ℝ) := by linarith
        nlinarith
      have h2 : ((x : ℝ) - (v : ℝ)) ^ 2 ≤
          2 * (((x : ℝ) - (u : ℝ)) ^ 2 + ((u : ℝ) - (v : ℝ)) ^ 2) := by
        nlinarith [sq_nonneg (((x : ℝ) - (u : ℝ)) - ((u : ℝ) - (v : ℝ)))]
      have hvy_nn : 0 ≤ hybridDist34 b v y := hybridDist34_nonneg _ _
      have hsum_nn : 0 ≤ ((x : ℝ) - (u : ℝ)) ^ 2 + ((u : ℝ) - (v : ℝ)) ^ 2 := by positivity
      nlinarith
    · have hdv : hybridDist34 b v y = 0.16 := by simp [hybridDist34_apply, hvv, hyv]
      rw [hdv, hvv, hyv, sub_zero]
      rcases le_total (x : ℝ) (3 / 2) with hx_le | hx_ge
      · nlinarith [sq_nonneg ((x : ℝ) - 7 / 5), sq_nonneg ((u : ℝ) - 1),
          sq_nonneg (((x : ℝ) - (u : ℝ)) - ((x : ℝ) - 1) + ((u : ℝ) - 1))]
      · have hcomp : ((x : ℝ) - 1 / 2) ^ 2 / 2 ≤
            ((x : ℝ) - (u : ℝ)) ^ 2 + ((u : ℝ) - 1 / 2) ^ 2 := by
          nlinarith [sq_nonneg ((u : ℝ) - ((x : ℝ) + 1 / 2) / 2)]
        nlinarith [sq_nonneg ((x : ℝ) - 3 / 2)]
    · have hdv : hybridDist34 b v y = 0.04 := by simp [hybridDist34_apply, hvv, hyv]
      rw [hdv, hvv, hyv, sub_zero]
      rcases le_total (x : ℝ) (5 / 3) with hx_le | hx_ge
      · have hu_diff : (1 - 1 / 3 : ℝ) ^ 2 + ((x : ℝ) - 1) ^ 2 ≤
            ((u : ℝ) - 1 / 3) ^ 2 + ((x : ℝ) - (u : ℝ)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((x : ℝ) - 7 / 5)]
      · have hcomp : ((x : ℝ) - 1 / 3) ^ 2 / 2 ≤
            ((x : ℝ) - (u : ℝ)) ^ 2 + ((u : ℝ) - 1 / 3) ^ 2 := by
          nlinarith [sq_nonneg ((u : ℝ) - ((x : ℝ) + 1 / 3) / 2)]
        nlinarith [sq_nonneg ((x : ℝ) - 5 / 3)]

/-- `(HybridSet34 b, hybridDist34 b)` is a $b$-rectangular metric space with constant
$s = 7/2$. -/
theorem isRectangularBMetric_hybridDist34 (b : ℝ) :
    IsRectangularBMetric (7 / 2) (hybridDist34 b) := by
  rw [isRectangularBMetric_iff]
  refine ⟨by norm_num, hybridDist34_nonneg, fun _ _ ↦ hybridDist34_eq_zero_iff,
    hybridDist34_symm, fun x y u v hux _ _ hvy huv ↦ ?_⟩
  by_cases hx_fin : (x : ℝ) ∈ Example34Fin <;> by_cases hy_fin : (y : ℝ) ∈ Example34Fin
  · have hxy_le : hybridDist34 b x y ≤ 0.25 := hybridDist34_fin_le hx_fin hy_fin
    by_cases huv_fin : (u : ℝ) ∈ Example34Fin ∧ (v : ℝ) ∈ Example34Fin
    · linarith [hybridDist34_fin_ge hx_fin huv_fin.1 hux.symm,
        hybridDist34_fin_ge huv_fin.1 huv_fin.2 huv,
        hybridDist34_fin_ge huv_fin.2 hy_fin hvy]
    · have hxu_nn : 0 ≤ hybridDist34 b x u := hybridDist34_nonneg x u
      have huv_nn : 0 ≤ hybridDist34 b u v := hybridDist34_nonneg u v
      have hvy_nn : 0 ≤ hybridDist34 b v y := hybridDist34_nonneg v y
      by_cases hu_fin : (u : ℝ) ∈ Example34Fin
      · have hv_not : (v : ℝ) ∉ Example34Fin := fun hv ↦ huv_fin ⟨hu_fin, hv⟩
        have hv1 : 1 ≤ (v : ℝ) := hybridSet34_one_le_of_not_fin v hv_not
        have hy_le := (example34Fin_bounds hy_fin).2
        rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hv_not h.1] at *
        have hstep : (1 / 4 : ℝ) ≤ ((v : ℝ) - (y : ℝ)) ^ 2 := by nlinarith
        linarith
      · have hu1 : 1 ≤ (u : ℝ) := hybridSet34_one_le_of_not_fin u hu_fin
        have hx_le := (example34Fin_bounds hx_fin).2
        rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hu_fin h.2] at *
        have hstep : (1 / 4 : ℝ) ≤ ((x : ℝ) - (u : ℝ)) ^ 2 := by nlinarith
        linarith
  · by_cases hu_fin : (u : ℝ) ∈ Example34Fin
    · by_cases hv_fin : (v : ℝ) ∈ Example34Fin
      · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2,
          hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2]
        have hx_b := example34Fin_bounds hx_fin
        have hv_b := example34Fin_bounds hv_fin
        have hy1 : 1 ≤ (y : ℝ) := hybridSet34_one_le_of_not_fin y hy_fin
        have hxu_ge := hybridDist34_fin_ge hx_fin hu_fin hux.symm
        have huv_ge := hybridDist34_fin_ge hu_fin hv_fin huv
        have hxy_le : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ (y : ℝ) ^ 2 := by nlinarith
        have hvy_ge : ((y : ℝ) - 1 / 2) ^ 2 ≤ ((v : ℝ) - (y : ℝ)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((y : ℝ) - 1)]
      · rw [hybridDist34_symm x y, hybridDist34_symm x u, hybridDist34_symm u v,
          hybridDist34_symm v y]
        linarith [hybridDist34_sq_case hy_fin hx_fin hv_fin hu_fin]
    · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hu_fin h.2,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hu_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2]
      exact sq_sub_le_seven_halves_mul_add_sq (x : ℝ) (y : ℝ) (u : ℝ) (v : ℝ)
  · by_cases hv_fin : (v : ℝ) ∈ Example34Fin
    · by_cases hu_fin : (u : ℝ) ∈ Example34Fin
      · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
          hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1]
        have hu_b := example34Fin_bounds hu_fin
        have hy_b := example34Fin_bounds hy_fin
        have hx1 : 1 ≤ (x : ℝ) := hybridSet34_one_le_of_not_fin x hx_fin
        have huv_ge := hybridDist34_fin_ge hu_fin hv_fin huv
        have hvy_ge := hybridDist34_fin_ge hv_fin hy_fin hvy
        have hxy_le : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ (x : ℝ) ^ 2 := by nlinarith
        have hxu_ge : ((x : ℝ) - 1 / 2) ^ 2 ≤ ((x : ℝ) - (u : ℝ)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((x : ℝ) - 1)]
      · exact hybridDist34_sq_case hx_fin hy_fin hu_fin hv_fin
    · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hv_fin h.2,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hv_fin h.1]
      exact sq_sub_le_seven_halves_mul_add_sq (x : ℝ) (y : ℝ) (u : ℝ) (v : ℝ)
  · by_cases huv_fin : (u : ℝ) ∈ Example34Fin ∧ (v : ℝ) ∈ Example34Fin
    · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2]
      have hx1 : 1 ≤ (x : ℝ) := hybridSet34_one_le_of_not_fin x hx_fin
      have hy1 : 1 ≤ (y : ℝ) := hybridSet34_one_le_of_not_fin y hy_fin
      have hu_b := example34Fin_bounds huv_fin.1
      have hv_b := example34Fin_bounds huv_fin.2
      have hxy_le : ((x : ℝ) - (y : ℝ)) ^ 2 ≤
          ((x : ℝ) - 1 / 2) ^ 2 + ((v : ℝ) - (y : ℝ)) ^ 2 := by
        rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
        · have h1 : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr hxy
          have h2 : (y : ℝ) - (x : ℝ) ≤ (y : ℝ) - (v : ℝ) := by linarith
          have hsq : ((y : ℝ) - (x : ℝ)) ^ 2 ≤ ((v : ℝ) - (y : ℝ)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
        · have h1 : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr hyx
          have h2 : (x : ℝ) - (y : ℝ) ≤ (x : ℝ) - 1 / 2 := by linarith
          have hsq : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ ((x : ℝ) - 1 / 2) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((v : ℝ) - (y : ℝ))]
      have hxu_ge : ((x : ℝ) - 1 / 2) ^ 2 ≤ ((x : ℝ) - (u : ℝ)) ^ 2 := by nlinarith
      have hxu_nn : 0 ≤ ((x : ℝ) - (u : ℝ)) ^ 2 := sq_nonneg _
      have hvy_nn : 0 ≤ ((v : ℝ) - (y : ℝ)) ^ 2 := sq_nonneg _
      have huv_nn : 0 ≤ hybridDist34 b u v := hybridDist34_nonneg u v
      linarith
    · rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hx_fin h.1,
        hybridDist34_eq_sq_of_not_fin huv_fin,
        hybridDist34_eq_sq_of_not_fin fun h ↦ hy_fin h.2]
      exact sq_sub_le_seven_halves_mul_add_sq (x : ℝ) (y : ℝ) (u : ℝ) (v : ℝ)

/-- `(HybridSet34 b, hybridDist34 b)` is complete for every $b \in \mathbb{R}$. -/
theorem isComplete_hybridDist34 (b : ℝ) : BMetric.IsComplete (hybridDist34 b) := by
  rw [BMetric.isComplete_iff]
  intro z hz
  rw [BMetric.isCauchySeq_iff] at hz
  obtain ⟨N, hN⟩ := hz 0.04 (by norm_num)
  by_cases hN_fin : (z N : ℝ) ∈ Example34Fin
  · refine ⟨z N, ?_⟩
    rw [(isRectangularBMetric_hybridDist34 b).convergesTo_iff_eps]
    intro ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : hybridDist34 b (z N) (z n) < 0.04 := hN N le_rfl n hn
    have hn_fin : (z n : ℝ) ∈ Example34Fin := by
      by_contra hnot
      rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hnot h.2] at hlt
      have hn1 : 1 ≤ (z n : ℝ) := hybridSet34_one_le_of_not_fin (z n) hnot
      have hNb := example34Fin_bounds hN_fin
      nlinarith
    have heq : z n = z N := by
      by_contra hne
      linarith [hybridDist34_fin_ge hN_fin hn_fin (Ne.symm hne)]
    rw [heq, (isRectangularBMetric_hybridDist34 b).self]
    exact hε
  · have htail_not : ∀ n ≥ N, (z n : ℝ) ∉ Example34Fin := fun n hn hfin ↦ by
      have hlt : hybridDist34 b (z N) (z n) < 0.04 := hN N le_rfl n hn
      rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hN_fin h.1] at hlt
      have hN1 : 1 ≤ (z N : ℝ) := hybridSet34_one_le_of_not_fin (z N) hN_fin
      have hnb := example34Fin_bounds hfin
      nlinarith
    have hcauchy_real : CauchySeq (fun k ↦ (z (N + k) : ℝ)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := hz (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hlt := hM (N + m) (by omega) (N + n) (by omega)
      rw [hybridDist34_eq_sq_of_not_fin fun h ↦ htail_not (N + m) (by omega) h.1] at hlt
      rw [Real.dist_eq]
      by_contra! hge
      have hsq : ε ^ 2 ≤ ((z (N + m) : ℝ) - (z (N + n) : ℝ)) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hε.le hge 2
      linarith
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy_real
    have hl_mem : l ∈ Icc (1 : ℝ) b := isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun k ↦
      (mem_hybridSet34.mp (z (N + k)).2).resolve_left (htail_not (N + k) (by omega)))
    refine ⟨⟨l, Or.inr hl_mem⟩, ?_⟩
    rw [(isRectangularBMetric_hybridDist34 b).convergesTo_iff_eps]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N + M, fun n hn ↦ ?_⟩
    have hn_not : (z n : ℝ) ∉ Example34Fin := htail_not n (by omega)
    rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hn_not h.1]
    have hk : n = N + (n - N) := by omega
    have hlt := hM (n - N) (by omega)
    rw [← hk, Real.dist_eq] at hlt
    have hsq : ((z n : ℝ) - l) ^ 2 < Real.sqrt ε ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hlt (abs_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hε.le] at hsq

/-- `hybridDist34 b` fails the ordinary triangle inequality on `HybridSet34 b`
($d(0, 1/4) = 0.25 > 0.08 = d(0, 1/3) + d(1/3, 1/4)$). -/
theorem not_isBMetric_one_hybridDist34 (b : ℝ) : ¬ BMetric.IsBMetric 1 (hybridDist34 b) := by
  intro hd
  let p0 : HybridSet34 b := ⟨0, Or.inl (by simp)⟩
  let p3 : HybridSet34 b := ⟨1 / 3, Or.inl (by simp)⟩
  let p4 : HybridSet34 b := ⟨1 / 4, Or.inl (by simp)⟩
  have htri := hd.triangle p0 p4 p3
  norm_num [p0, p3, p4, hybridDist34_apply] at htri

/-- `hybridDist34 b` fails the unscaled $1$-rectangular inequality on `HybridSet34 b`
($d(1/2, 1/4) = 0.25 > 0.24 = d(1/2, 0) + d(0, 1/3) + d(1/3, 1/4)$). -/
theorem not_isRectangularBMetric_one_hybridDist34 (b : ℝ) :
    ¬ IsRectangularBMetric 1 (hybridDist34 b) := by
  intro hd
  let p0 : HybridSet34 b := ⟨0, Or.inl (by simp)⟩
  let p2 : HybridSet34 b := ⟨1 / 2, Or.inl (by simp)⟩
  let p3 : HybridSet34 b := ⟨1 / 3, Or.inl (by simp)⟩
  let p4 : HybridSet34 b := ⟨1 / 4, Or.inl (by simp)⟩
  have hquad := hd.quadrilateral (x := p2) (y := p4) (u := p0) (v := p3)
    (ne_of_apply_ne Subtype.val (by norm_num [p0, p2]))
    (ne_of_apply_ne Subtype.val (by norm_num [p0, p4]))
    (ne_of_apply_ne Subtype.val (by norm_num [p2, p3]))
    (ne_of_apply_ne Subtype.val (by norm_num [p3, p4]))
    (ne_of_apply_ne Subtype.val (by norm_num [p0, p3]))
  norm_num [p0, p2, p3, p4, hybridDist34_apply] at hquad

/-- Carrier $\{0, 1/2, 1/3, 1/4\} \cup [1, 2]$ of Example 3.4. -/
abbrev Example34Set : Type := HybridSet34 2

/-- Distance function of Example 3.4 on `Example34Set`. -/
noncomputable def example34Dist (x y : Example34Set) : ℝ := hybridDist34 2 x y

/-- Definitional unfolding of `example34Dist`. -/
lemma example34Dist_def (x y : Example34Set) : example34Dist x y = hybridDist34 2 x y := rfl

@[simp, grind =]
lemma example34Dist_apply (x y : Example34Set) : example34Dist x y = hybridDist34 2 x y := rfl

/-- `(Example34Set, example34Dist)` is a $b$-rectangular metric space with constant $s = 7/2$. -/
theorem isRectangularBMetric_example34Dist : IsRectangularBMetric (7 / 2) example34Dist :=
  isRectangularBMetric_hybridDist34 2

/-- `(Example34Set, example34Dist)` is complete. -/
theorem isComplete_example34Dist : BMetric.IsComplete example34Dist :=
  isComplete_hybridDist34 2

/-- `example34Dist` is not an ordinary metric on `Example34Set`. -/
theorem not_isBMetric_one_example34Dist : ¬ BMetric.IsBMetric 1 example34Dist :=
  not_isBMetric_one_hybridDist34 2

/-- `example34Dist` fails the unscaled $1$-rectangular inequality on `Example34Set`. -/
theorem not_isRectangularBMetric_one_example34Dist : ¬ IsRectangularBMetric 1 example34Dist :=
  not_isRectangularBMetric_one_hybridDist34 2

/-- Carrier $\{0, 1/2, 1/3, 1/4\} \cup [1, 5/2]$ of Example 3.10. -/
abbrev Example310Set : Type := HybridSet34 (5 / 2)

/-- Distance function of Example 3.10 on `Example310Set`. -/
noncomputable def example310Dist (x y : Example310Set) : ℝ := hybridDist34 (5 / 2) x y

/-- Definitional unfolding of `example310Dist`. -/
lemma example310Dist_def (x y : Example310Set) :
    example310Dist x y = hybridDist34 (5 / 2) x y := rfl

@[simp, grind =]
lemma example310Dist_apply (x y : Example310Set) :
    example310Dist x y = hybridDist34 (5 / 2) x y := rfl

/-- `(Example310Set, example310Dist)` is a $b$-rectangular metric space with constant
$s = 7/2$. -/
theorem isRectangularBMetric_example310Dist : IsRectangularBMetric (7 / 2) example310Dist :=
  isRectangularBMetric_hybridDist34 (5 / 2)

/-- `(Example310Set, example310Dist)` is complete. -/
theorem isComplete_example310Dist : BMetric.IsComplete example310Dist :=
  isComplete_hybridDist34 (5 / 2)

/-- `example310Dist` is not an ordinary metric on `Example310Set`. -/
theorem not_isBMetric_one_example310Dist : ¬ BMetric.IsBMetric 1 example310Dist :=
  not_isBMetric_one_hybridDist34 (5 / 2)

/-- `example310Dist` fails the unscaled $1$-rectangular inequality on `Example310Set`. -/
theorem not_isRectangularBMetric_one_example310Dist : ¬ IsRectangularBMetric 1 example310Dist :=
  not_isRectangularBMetric_one_hybridDist34 (5 / 2)

end HybridSpace34

end Papers.arxiv_2201_05689
