module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "Fixed
   point theorems in controlled rectangular metric spaces", arXiv:2201.05691,
   https://arxiv.org/abs/2201.05691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Controlled
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Basic

/-!
# Explicit Examples and Separation Witnesses for Controlled Rectangular Metric Spaces

Lean 4 formalization of all explicit finite and infinite metric-space examples in Mohamed Rossafi
and Abdelkarim Kari, *Fixed point theorems in controlled rectangular metric spaces*
(`arXiv:2201.05691`):

1. **Extended rectangular $b$-metric space on $\{1, 2, 3, 4, 5\}$** (`asimTheta`, `asimDist`,
   `isExtendedRectangularBMetric_asimDist`; Section 1, Example 1.4).
2. **Controlled rectangular metric space on $\{1, 2, 3, 4\}$ that is not an extended rectangular
   $b$-metric for $\theta = \alpha$** (`ex23Alpha`, `ex23Dist`,
   `isControlledRectangularMetric_ex23Dist`, `not_isExtendedRectangularBMetric_ex23Dist`;
   Section 2, Example 2.3).
3. **Modified extended rectangular $b$-metric space on $\{1, 2, 3, 4, 5\}$ that is not a controlled
   rectangular metric for $\alpha = \theta$** (`modifiedAsimDist`,
   `isExtendedRectangularBMetric_modifiedAsimDist`,
   `not_isControlledRectangularMetric_modifiedAsimDist`; Section 2, lines 154–159).
4. **Complete controlled rectangular metric space on $A \cup [1, 2]$ and square-root contraction**
   (`Ex211Space`, `ex211Dist`, `ex211Alpha`, `isControlledRectangularMetric_ex211Dist`,
   `isComplete_ex211Dist`, `not_triangle_ex211Dist`, `not_isRectangularMetric_ex211Dist`,
   `isControlledMetric_ex211Dist`, `ex211Map`, `ex211Map_contraction`,
   `existsUnique_fixedPt_ex211Map`; Section 2, Example 2.11).

## Main declarations

- `Papers.arxiv_2201_05691.asimTheta`, `Papers.arxiv_2201_05691.asimDist`,
  `Papers.arxiv_2201_05691.isExtendedRectangularBMetric_asimDist`
- `Papers.arxiv_2201_05691.ex23Alpha`, `Papers.arxiv_2201_05691.ex23Dist`,
  `Papers.arxiv_2201_05691.isControlledRectangularMetric_ex23Dist`,
  `Papers.arxiv_2201_05691.not_isExtendedRectangularBMetric_ex23Dist`
- `Papers.arxiv_2201_05691.modifiedAsimDist`,
  `Papers.arxiv_2201_05691.isExtendedRectangularBMetric_modifiedAsimDist`,
  `Papers.arxiv_2201_05691.not_isControlledRectangularMetric_modifiedAsimDist`
- `Papers.arxiv_2201_05691.Ex211Space`, `Papers.arxiv_2201_05691.ex211Dist`,
  `Papers.arxiv_2201_05691.ex211Alpha`,
  `Papers.arxiv_2201_05691.isControlledRectangularMetric_ex211Dist`,
  `Papers.arxiv_2201_05691.isComplete_ex211Dist`,
  `Papers.arxiv_2201_05691.isControlledMetric_ex211Dist`,
  `Papers.arxiv_2201_05691.ex211Map`, `Papers.arxiv_2201_05691.ex211Map_contraction`,
  `Papers.arxiv_2201_05691.existsUnique_fixedPt_ex211Map`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.05691`):
- Section 1, Example 1.4 (lines 89–105): `asimTheta`, `asimDist`,
  `isExtendedRectangularBMetric_asimDist`.
- Section 2, Example 2.3 (lines 123–153): `ex23Alpha`, `ex23Dist`,
  `isControlledRectangularMetric_ex23Dist`, `not_isExtendedRectangularBMetric_ex23Dist`.
- Section 2, lines 154–159: `modifiedAsimDist`, `isExtendedRectangularBMetric_modifiedAsimDist`,
  `not_isControlledRectangularMetric_modifiedAsimDist`.
- Section 2, Example 2.11 (lines 732–839): `Ex211Space`, `ex211Embed`, `ex211Dist`, `ex211Alpha`,
  `isControlledRectangularMetric_ex211Dist`, `isComplete_ex211Dist`, `not_triangle_ex211Dist`,
  `not_isRectangularMetric_ex211Dist`, `isControlledMetric_ex211Dist`, `ex211Map`,
  `ex211Map_contraction`, `ex211Map_iterate_inr`, `ex211Map_iterate_inl`,
  `existsUnique_fixedPt_ex211Map`.
-/

public section

open Filter Function PaperLib Set
open scoped Topology

namespace Papers.arxiv_2201_05691

/-! ### Section 1, Example 1.4: Extended Rectangular b-Metric Space on `{1, 2, 3, 4, 5}` -/

/-- Control function $\theta(x, y) = x + y + 1$ on $\{1, 2, 3, 4, 5\}$ (indexed by `i : Fin 5` via
$i \mapsto i + 1$, so $\theta(i, j) = i + j + 3$). -/
def asimTheta (i j : Fin 5) : ℝ :=
  (i.1 : ℝ) + (j.1 : ℝ) + 3

/-- Distance function of Example 1.4 (`main.tex`, lines 89–105) on $\{1, 2, 3, 4, 5\}$ indexed by
`Fin 5`. -/
def asimDist (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 70
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1000
  else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1200
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 60
  else 400

/-- Example 1.4 (`main.tex`, lines 89–105): `(Fin 5, asimTheta, asimDist)` is an extended
rectangular $b$-metric space. -/
theorem isExtendedRectangularBMetric_asimDist :
    RectangularMetric.IsExtendedRectangularBMetric asimTheta asimDist := by
  refine RectangularMetric.isExtendedRectangularBMetric_of_ne
    (fun i j ↦ by
      dsimp [asimTheta]
      linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) j.1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [asimDist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [asimDist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [asimDist])
    (fun x y w z hxy hwx hwy hzx hzy hwz ↦ ?_)
  fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases z <;>
    simp_all [asimTheta, asimDist] <;> norm_num

/-! ### Section 2, Example 2.3 and Comparison with Extended Rectangular b-Metrics -/

/-- Control function $\alpha(x, y) = \max\{x, y\}$ on $\{1, 2, 3, 4\}$ indexed by `Fin 4` via
$i \mapsto i + 1$. -/
def ex23Alpha (i j : Fin 4) : ℝ :=
  (max i.1 j.1 : ℝ) + 1

/-- Distance function of Example 2.3 (`main.tex`, lines 123–153) on $\{1, 2, 3, 4\}$ indexed by
`Fin 4`. -/
noncomputable def ex23Dist (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 9
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 / 16
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 12
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 / 36
  else 1 / 49

/-- Example 2.3 (`main.tex`, lines 123–147): `(Fin 4, ex23Alpha, ex23Dist)` is a controlled
rectangular metric space. -/
theorem isControlledRectangularMetric_ex23Dist :
    RectangularMetric.IsControlledRectangularMetric ex23Alpha ex23Dist := by
  refine RectangularMetric.isControlledRectangularMetric_of_ne
    (fun i j ↦ by
      dsimp [ex23Alpha]
      have hnn : (0 : ℝ) ≤ max (i.1 : ℝ) (j.1 : ℝ) := le_max_of_le_left (Nat.cast_nonneg _)
      linarith)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex23Dist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex23Dist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex23Dist])
    (fun x y w z hxy hwx hwy hzx hzy hwz ↦ ?_)
  fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases z <;>
    simp_all [ex23Alpha, ex23Dist] <;> norm_num

/-- Example 2.3 (`main.tex`, lines 148–152): `ex23Dist` is not an extended rectangular $b$-metric
for $\theta = \alpha$ (at $(1, 2)$ with intermediate points $3, 4$, $1/2 > 2 \cdot (1/9 + 1/49 +
1/36) = 281/882$). -/
theorem not_isExtendedRectangularBMetric_ex23Dist :
    ¬ RectangularMetric.IsExtendedRectangularBMetric ex23Alpha ex23Dist := by
  intro hex
  have h := hex.rect (x := (0 : Fin 4)) (y := 1) (w := 2) (z := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [ex23Alpha, ex23Dist] at h

/-- Modified distance on $\{1, 2, 3, 4, 5\}$ obtained from `asimDist` by replacing $d(3, 4) = 60$
with $d(3, 4) = 49$ (`main.tex`, lines 154–159). -/
def modifiedAsimDist (i j : Fin 5) : ℝ :=
  if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 49 else asimDist i j

/-- `modifiedAsimDist` remains an extended rectangular $b$-metric for $\theta = \mathrm{asimTheta}$
(`main.tex`, line 154). -/
theorem isExtendedRectangularBMetric_modifiedAsimDist :
    RectangularMetric.IsExtendedRectangularBMetric asimTheta modifiedAsimDist := by
  refine RectangularMetric.isExtendedRectangularBMetric_of_ne
    (fun i j ↦ by
      dsimp [asimTheta]
      linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) j.1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [modifiedAsimDist, asimDist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [modifiedAsimDist, asimDist])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [modifiedAsimDist, asimDist])
    (fun x y w z hxy hwx hwy hzx hzy hwz ↦ ?_)
  fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases z <;>
    simp_all [asimTheta, modifiedAsimDist, asimDist] <;> norm_num

/-- `modifiedAsimDist` is not a controlled rectangular metric for $\alpha = \mathrm{asimTheta}$
(`main.tex`, lines 155–159: $d(1, 4) = 1000 > 992 = 4 \cdot 60 + 6 \cdot 60 + 8 \cdot 49$). -/
theorem not_isControlledRectangularMetric_modifiedAsimDist :
    ¬ RectangularMetric.IsControlledRectangularMetric asimTheta modifiedAsimDist := by
  intro hc
  have h := hc.rect (x := (0 : Fin 5)) (y := 3) (w := 1) (z := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [asimTheta, modifiedAsimDist, asimDist] at h

/-! ### Section 2, Example 2.11: Complete Controlled Rectangular Metric on `A ∪ [1, 2]` -/

/-- Carrier $X = A \cup B$ of Example 2.11 (`main.tex`, line 733), where
$A = \{1/2, 1/3, 1/4, 1/5, 1/6\}$ is indexed by `Fin 5` via $i \mapsto 1 / (i + 2)$ and
$B = [1, 2]$. -/
abbrev Ex211Space : Type := Fin 5 ⊕ Set.Icc (1 : ℝ) 2

/-- Canonical real embedding of `Ex211Space` into $\mathbb{R}$ sending `Sum.inl i` to
$1 / (i + 2)$ and `Sum.inr y` to $y$. -/
noncomputable def ex211Embed : Ex211Space → ℝ
  | Sum.inl i => 1 / ((i.1 : ℝ) + 2)
  | Sum.inr y => y.1

/-- `ex211Embed` is injective on `Ex211Space`. -/
theorem ex211Embed_injective : Function.Injective ex211Embed := by
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [ex211Embed, one_div, inv_inj] at hxy
      have hij : i.1 = j.1 := by exact_mod_cast (add_right_cancel hxy)
      exact congrArg Sum.inl (Fin.ext hij)
    | inr b =>
      exfalso
      have hi : (1 : ℝ) / ((i.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) i.1]
      dsimp [ex211Embed] at hxy
      linarith [b.2.1]
  | inr a =>
    cases y with
    | inl j =>
      exfalso
      have hj : (1 : ℝ) / ((j.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) j.1]
      dsimp [ex211Embed] at hxy
      linarith [a.2.1]
    | inr b =>
      exact congrArg Sum.inr (Subtype.ext hxy)

/-- Distance function $d$ of Example 2.11 (`main.tex`, lines 734–752) on `Ex211Space`, assigning
special values on $A$ ($1 \mapsto 1/3$, $2 \mapsto 1/4$, $3 \mapsto 1/5$, $4 \mapsto 1/6$) and
$(x - y)^2$ otherwise. -/
noncomputable def ex211Dist : Ex211Space → Ex211Space → ℝ
  | Sum.inl i, Sum.inl j =>
    if i = j then 0
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 / 25
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 9 / 100
    else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 9 / 25
    else (ex211Embed (Sum.inl i) - ex211Embed (Sum.inl j)) ^ 2
  | x, y => (ex211Embed x - ex211Embed y) ^ 2

/-- Control function $\alpha$ of Example 2.11 (`main.tex`, lines 753–761) on `Ex211Space`:
$\max\{x, y\} + 2$ on $[1, 2] \times [1, 2]$ and $3$ otherwise. -/
def ex211Alpha : Ex211Space → Ex211Space → ℝ
  | Sum.inr a, Sum.inr b => max a.1 b.1 + 2
  | _, _ => 3

private lemma three_le_ex211Alpha (x y : Ex211Space) : 3 ≤ ex211Alpha x y := by
  cases x with
  | inl _ => simp [ex211Alpha]
  | inr a =>
    cases y with
    | inl _ => simp [ex211Alpha]
    | inr b =>
      simp only [ex211Alpha]
      linarith [le_trans a.2.1 (le_max_left a.1 b.1)]

private lemma ex211Dist_nonneg (x y : Ex211Space) : 0 ≤ ex211Dist x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> norm_num [ex211Dist, ex211Embed]
    | inr _ => dsimp [ex211Dist]; positivity
  | inr _ => dsimp [ex211Dist]; positivity

private lemma sq_embed_le_ex211Dist (x y : Ex211Space) :
    (ex211Embed x - ex211Embed y) ^ 2 ≤ ex211Dist x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> norm_num [ex211Dist, ex211Embed]
    | inr _ => simp [ex211Dist]
  | inr _ => simp [ex211Dist]

private lemma ex211Dist_symm (x y : Ex211Space) : ex211Dist x y = ex211Dist y x := by
  cases x with
  | inl i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> norm_num [ex211Dist, ex211Embed]
    | inr _ => simp [ex211Dist]; ring
  | inr _ =>
    cases y with
    | inl _ => simp [ex211Dist]; ring
    | inr _ => simp [ex211Dist]; ring

private lemma one_thirtySixth_le_ex211Dist_of_inl {x y : Ex211Space} (hxy : x ≠ y)
    (hx : x.isLeft ∨ y.isLeft) : 1 / 36 ≤ ex211Dist x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hij | norm_num [ex211Dist, ex211Embed]
    | inr b =>
      dsimp [ex211Dist, ex211Embed]
      have hi : (1 : ℝ) / ((i.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) i.1]
      nlinarith [b.2.1]
  | inr a =>
    cases y with
    | inl j =>
      dsimp [ex211Dist, ex211Embed]
      have hj : (1 : ℝ) / ((j.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) j.1]
      nlinarith [a.2.1]
    | inr _ => simp at hx

private lemma one_fourth_le_ex211Dist_cross {x y : Ex211Space} (hside : x.isLeft ≠ y.isLeft) :
    1 / 4 ≤ ex211Dist x y := by
  cases x with
  | inl i =>
    cases y with
    | inl _ => simp at hside
    | inr b =>
      dsimp [ex211Dist, ex211Embed]
      have hi : (1 : ℝ) / ((i.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) i.1]
      nlinarith [b.2.1]
  | inr a =>
    cases y with
    | inl j =>
      dsimp [ex211Dist, ex211Embed]
      have hj : (1 : ℝ) / ((j.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) j.1]
      nlinarith [a.2.1]
    | inr _ => simp at hside

/-- Example 2.11 (`main.tex`, line 762): `(Ex211Space, ex211Alpha, ex211Dist)` is a controlled
rectangular metric space. -/
theorem isControlledRectangularMetric_ex211Dist :
    RectangularMetric.IsControlledRectangularMetric ex211Alpha ex211Dist := by
  refine RectangularMetric.isControlledRectangularMetric_of_ne
    (fun x y ↦ by linarith [three_le_ex211Alpha x y]) ex211Dist_nonneg
    (fun x y ↦ ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; cases x <;> simp [ex211Dist]⟩)
    ex211Dist_symm (fun x y w z hxy hwx hwy hzx hzy hwz ↦ ?_)
  · cases x with
    | inl _ => linarith [one_thirtySixth_le_ex211Dist_of_inl hne (Or.inl rfl)]
    | inr a =>
      cases y with
      | inl _ => linarith [one_thirtySixth_le_ex211Dist_of_inl hne (Or.inr rfl)]
      | inr b =>
        have hab : a.1 ≠ b.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
        dsimp [ex211Dist, ex211Embed] at h0
        exact hab (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · have hα1 := three_le_ex211Alpha x w
    have hα2 := three_le_ex211Alpha w z
    have hα3 := three_le_ex211Alpha z y
    have hsum_le : 3 * (ex211Dist x w + ex211Dist w z + ex211Dist z y) ≤
        ex211Alpha x w * ex211Dist x w + ex211Alpha w z * ex211Dist w z +
          ex211Alpha z y * ex211Dist z y := by
      nlinarith [ex211Dist_nonneg x w, ex211Dist_nonneg w z, ex211Dist_nonneg z y]
    suffices h3 : ex211Dist x y ≤ 3 * (ex211Dist x w + ex211Dist w z + ex211Dist z y) from
      h3.trans hsum_le
    by_cases heq : ex211Dist x y = (ex211Embed x - ex211Embed y) ^ 2
    · rw [heq]
      have hcs : (ex211Embed x - ex211Embed y) ^ 2 ≤
          3 * ((ex211Embed x - ex211Embed w) ^ 2 + (ex211Embed w - ex211Embed z) ^ 2 +
            (ex211Embed z - ex211Embed y) ^ 2) := by
        have hdecomp : ex211Embed x - ex211Embed y =
            (ex211Embed x - ex211Embed w) + (ex211Embed w - ex211Embed z) +
              (ex211Embed z - ex211Embed y) := by ring
        rw [hdecomp]
        nlinarith [sq_nonneg ((ex211Embed x - ex211Embed w) - (ex211Embed w - ex211Embed z)),
          sq_nonneg ((ex211Embed w - ex211Embed z) - (ex211Embed z - ex211Embed y)),
          sq_nonneg ((ex211Embed x - ex211Embed w) - (ex211Embed z - ex211Embed y))]
      linarith [sq_embed_le_ex211Dist x w, sq_embed_le_ex211Dist w z, sq_embed_le_ex211Dist z y]
    · have hxy_inl : ∃ i j : Fin 5, x = Sum.inl i ∧ y = Sum.inl j := by
        cases x with
        | inl i =>
          cases y with
          | inl j => exact ⟨i, j, rfl, rfl⟩
          | inr _ => exact absurd rfl heq
        | inr _ => exact absurd rfl heq
      rcases hxy_inl with ⟨i, j, rfl, rfl⟩
      have hxy_le : ex211Dist (Sum.inl i) (Sum.inl j) ≤ 9 / 25 := by
        fin_cases i <;> fin_cases j <;> norm_num [ex211Dist, ex211Embed]
      by_cases hw_inr : w.isRight
      · have hcross := one_fourth_le_ex211Dist_cross (x := Sum.inl i) (y := w) (by simp [hw_inr])
        linarith [ex211Dist_nonneg w z, ex211Dist_nonneg z (Sum.inl j)]
      · by_cases hz_inr : z.isRight
        · have hcross := one_fourth_le_ex211Dist_cross (x := z) (y := Sum.inl j) (by simp [hz_inr])
          linarith [ex211Dist_nonneg (Sum.inl i) w, ex211Dist_nonneg w z]
        · cases w with
          | inr _ => simp at hw_inr
          | inl k =>
            cases z with
            | inr _ => simp at hz_inr
            | inl l =>
              have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
              have hki : k ≠ i := fun h ↦ hwx (congrArg Sum.inl h)
              have hkj : k ≠ j := fun h ↦ hwy (congrArg Sum.inl h)
              have hli : l ≠ i := fun h ↦ hzx (congrArg Sum.inl h)
              have hlj : l ≠ j := fun h ↦ hzy (congrArg Sum.inl h)
              have hkl : k ≠ l := fun h ↦ hwz (congrArg Sum.inl h)
              fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
                fin_cases k <;> (try exact absurd rfl hki) <;> (try exact absurd rfl hkj) <;>
                fin_cases l <;> (try exact absurd rfl hli) <;> (try exact absurd rfl hlj) <;>
                (try exact absurd rfl hkl) <;>
                dsimp [ex211Dist, ex211Embed] <;> norm_num

/-- Example 2.11: `(Ex211Space, ex211Dist)` is complete. -/
theorem isComplete_ex211Dist : RectangularMetric.IsComplete ex211Dist := by
  intro u hu
  rcases hu (1 / 36) (by norm_num) with ⟨N₀, hN₀⟩
  cases huN : u N₀ with
  | inl i =>
    refine ⟨Sum.inl i, isControlledRectangularMetric_ex211Dist.convergesTo_of_eventually_eq ?_⟩
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ by_contra fun hne ↦ ?_⟩
    have hlt := hN₀ n hn N₀ le_rfl
    rw [huN] at hlt
    linarith [one_thirtySixth_le_ex211Dist_of_inl hne (Or.inr rfl)]
  | inr y₀ =>
    have hall_inr : ∀ n ≥ N₀, ∃ y : Set.Icc (1 : ℝ) 2, u n = Sum.inr y := fun n hn ↦ by
      cases hun : u n with
      | inl j =>
        have hlt := hN₀ n hn N₀ le_rfl
        rw [hun, huN] at hlt
        linarith [one_thirtySixth_le_ex211Dist_of_inl (fun h ↦ nomatch h : Sum.inl j ≠ Sum.inr y₀)
          (Or.inl rfl)]
      | inr y => exact ⟨y, rfl⟩
    let v : ℕ → Set.Icc (1 : ℝ) 2 := fun n ↦
      if hn : N₀ ≤ n then (hall_inr n hn).choose else y₀
    have hv_eq : ∀ n ≥ N₀, u n = Sum.inr (v n) := fun n hn ↦ by
      dsimp [v]
      split_ifs with h
      · exact (hall_inr n hn).choose_spec
      · exact absurd hn h
    have hv_cauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu (ε ^ 2) (sq_pos_of_pos hε) with ⟨N₁, hN₁⟩
      refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
      have hdist2 := hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      rw [hv_eq m ((le_max_left _ _).trans hm), hv_eq n ((le_max_left _ _).trans hn)] at hdist2
      dsimp [ex211Dist, ex211Embed] at hdist2
      have hsq : dist (v m) (v n) ^ 2 < ε ^ 2 := by
        rwa [Subtype.dist_eq, Real.dist_eq, sq_abs]
      nlinarith [dist_nonneg (x := v m) (y := v n)]
    have hcomp : CompactSpace (Set.Icc (1 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
    rcases cauchySeq_tendsto_of_complete hv_cauchy with ⟨a, ha⟩
    refine ⟨Sum.inr a,
      isControlledRectangularMetric_ex211Dist.convergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at ha
    rcases ha (Real.sqrt ε) (Real.sqrt_pos.mpr hε) with ⟨N₂, hN₂⟩
    refine ⟨max N₀ N₂, fun n hn ↦ ?_⟩
    rw [hv_eq n ((le_max_left _ _).trans hn)]
    dsimp [ex211Dist, ex211Embed]
    have hlt := hN₂ n ((le_max_right _ _).trans hn)
    rw [Subtype.dist_eq, Real.dist_eq] at hlt
    calc ((v n).1 - a.1) ^ 2 = |(v n).1 - a.1| ^ 2 := (sq_abs _).symm
      _ < Real.sqrt ε ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _),
          abs_of_pos (Real.sqrt_pos.mpr hε)])
      _ = ε := Real.sq_sqrt hε.le

/-- Example 2.11, claim (1) (`main.tex`, line 764): `(Ex211Space, ex211Dist)` is not a metric
space ($d(1/3, 1/6) = 0.36 > 0.13 = d(1/3, 1/4) + d(1/4, 1/6)$). -/
theorem not_triangle_ex211Dist :
    ¬ ∀ x y z : Ex211Space, ex211Dist x y ≤ ex211Dist x z + ex211Dist z y := by
  intro htri
  have h := htri (Sum.inl 1) (Sum.inl 4) (Sum.inl 2)
  norm_num [ex211Dist] at h

/-- Example 2.11, claim (3) (`main.tex`, line 766): `(Ex211Space, ex211Dist)` is not a Branciari
rectangular metric space ($d(1/5, 1/6) = 0.36 > 0.22 = d(1/5, 1/3) + d(1/3, 1/4) + d(1/4, 1/6)$). -/
theorem not_isRectangularMetric_ex211Dist :
    ¬ RectangularMetric.IsRectangularMetric ex211Dist := by
  intro hrect
  have h := hrect.rect (x := Sum.inl (3 : Fin 5)) (y := Sum.inl 4) (w := Sum.inl 1)
    (z := Sum.inl 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [ex211Dist] at h

/-- Erratum disproof for Example 2.11, claim (2) (`main.tex`, line 765): contrary to the claim
that $(X, d)$ is not a controlled metric space for $\alpha$, `(Ex211Space, ex211Alpha, ex211Dist)`
satisfies the controlled triangle inequality $d(x, y) \le \alpha(x, z)\,d(x, z) +
\alpha(z, y)\,d(z, y)$ for all $x, y, z \in X$. -/
theorem isControlledMetric_ex211Dist :
    RectangularMetric.IsControlledMetric ex211Alpha ex211Dist := by
  refine ⟨fun x y ↦ by linarith [three_le_ex211Alpha x y], ex211Dist_nonneg,
    fun _ _ ↦ isControlledRectangularMetric_ex211Dist.eq_zero_iff, ex211Dist_symm, fun x y z ↦ ?_⟩
  have hsum_le : 3 * (ex211Dist x z + ex211Dist z y) ≤
      ex211Alpha x z * ex211Dist x z + ex211Alpha z y * ex211Dist z y := by
    nlinarith [three_le_ex211Alpha x z, three_le_ex211Alpha z y,
      ex211Dist_nonneg x z, ex211Dist_nonneg z y]
  suffices h3 : ex211Dist x y ≤ 3 * (ex211Dist x z + ex211Dist z y) from h3.trans hsum_le
  by_cases hxz_eq : x = z
  · subst hxz_eq; linarith [ex211Dist_nonneg x x, ex211Dist_nonneg x y]
  by_cases hzy_eq : z = y
  · subst hzy_eq; linarith [ex211Dist_nonneg x z, ex211Dist_nonneg z z]
  by_cases heq : ex211Dist x y = (ex211Embed x - ex211Embed y) ^ 2
  · rw [heq]
    have hcs : (ex211Embed x - ex211Embed y) ^ 2 ≤
        2 * ((ex211Embed x - ex211Embed z) ^ 2 + (ex211Embed z - ex211Embed y) ^ 2) := by
      have hdecomp : ex211Embed x - ex211Embed y =
          (ex211Embed x - ex211Embed z) + (ex211Embed z - ex211Embed y) := by ring
      rw [hdecomp]
      nlinarith [sq_nonneg ((ex211Embed x - ex211Embed z) - (ex211Embed z - ex211Embed y))]
    linarith [sq_embed_le_ex211Dist x z, sq_embed_le_ex211Dist z y,
      ex211Dist_nonneg x z, ex211Dist_nonneg z y]
  · have hxy_inl : ∃ i j : Fin 5, x = Sum.inl i ∧ y = Sum.inl j := by
      cases x with
      | inl i =>
        cases y with
        | inl j => exact ⟨i, j, rfl, rfl⟩
        | inr _ => exact absurd rfl heq
      | inr _ => exact absurd rfl heq
    rcases hxy_inl with ⟨i, j, rfl, rfl⟩
    cases z with
    | inr b =>
      have hxy_le : ex211Dist (Sum.inl i) (Sum.inl j) ≤ 9 / 25 := by
        fin_cases i <;> fin_cases j <;> norm_num [ex211Dist, ex211Embed]
      have hcross1 := one_fourth_le_ex211Dist_cross
        (x := Sum.inl i) (y := Sum.inr b) (fun h ↦ nomatch h)
      have hcross2 := one_fourth_le_ex211Dist_cross
        (x := Sum.inr b) (y := Sum.inl j) (fun h ↦ nomatch h)
      linarith
    | inl k =>
      have hki : k ≠ i := fun h ↦ hxz_eq (congrArg Sum.inl h.symm)
      have hkj : k ≠ j := fun h ↦ hzy_eq (congrArg Sum.inl h)
      fin_cases i <;> fin_cases j
      all_goals
        fin_cases k <;>
        first
        | exact absurd rfl hki
        | exact absurd rfl hkj
        | norm_num [ex211Dist, ex211Embed]

/-- Self-mapping $T : X \to X$ of Example 2.11 (`main.tex`, lines 768–776) sending
$x \in [1, 2]$ to $\sqrt{x}$ and $x \in A$ to $1$. -/
noncomputable def ex211Map : Ex211Space → Ex211Space
  | Sum.inr y => Sum.inr ⟨Real.sqrt y.1,
      ⟨by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt y.2.1,
        (Real.sqrt_le_sqrt y.2.2).trans (by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num)⟩⟩
  | Sum.inl _ => Sum.inr ⟨1, ⟨le_rfl, by norm_num⟩⟩

/-- Example 2.11 (`main.tex`, lines 777–820): `ex211Map` is a contraction with constant $k = 1 / 2$
on `(Ex211Space, ex211Dist)`. -/
theorem ex211Map_contraction (x y : Ex211Space) :
    ex211Dist (ex211Map y) (ex211Map x) ≤ (1 / 2) * ex211Dist x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hnn := ex211Dist_nonneg (Sum.inl i) (Sum.inl j)
      dsimp [ex211Map, ex211Dist, ex211Embed]
      rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) hnn
    | inr b =>
      dsimp [ex211Map, ex211Dist, ex211Embed]
      have hb1 : 1 ≤ b.1 := b.2.1
      have hb2 : b.1 ≤ 2 := b.2.2
      have hi : (1 : ℝ) / ((i.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) i.1]
      have hsqrt_ge : 1 ≤ Real.sqrt b.1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb1
      have hdiff : Real.sqrt b.1 - 1 ≤ (b.1 - 1) / 2 := by
        have hmul : (Real.sqrt b.1 - 1) * (Real.sqrt b.1 + 1) = b.1 - 1 := by
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ b.1)]
        nlinarith
      have hsq1 : (Real.sqrt b.1 - 1) ^ 2 ≤ ((b.1 - 1) / 2) ^ 2 := by nlinarith
      have hsq2 : ((b.1 - 1) / 2) ^ 2 ≤ (1 / 2) * (b.1 - 1 / 2) ^ 2 := by nlinarith
      have hsq3 : (b.1 - 1 / 2) ^ 2 ≤ (1 / ((i.1 : ℝ) + 2) - b.1) ^ 2 := by nlinarith
      linarith
  | inr a =>
    cases y with
    | inl j =>
      dsimp [ex211Map, ex211Dist, ex211Embed]
      have ha1 : 1 ≤ a.1 := a.2.1
      have ha2 : a.1 ≤ 2 := a.2.2
      have hj : (1 : ℝ) / ((j.1 : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) j.1]
      have hsqrt_ge : 1 ≤ Real.sqrt a.1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha1
      have hdiff : Real.sqrt a.1 - 1 ≤ (a.1 - 1) / 2 := by
        have hmul : (Real.sqrt a.1 - 1) * (Real.sqrt a.1 + 1) = a.1 - 1 := by
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ a.1)]
        nlinarith
      have hsq1 : (1 - Real.sqrt a.1) ^ 2 ≤ ((a.1 - 1) / 2) ^ 2 := by nlinarith
      have hsq2 : ((a.1 - 1) / 2) ^ 2 ≤ (1 / 2) * (a.1 - 1 / 2) ^ 2 := by nlinarith
      have hsq3 : (a.1 - 1 / 2) ^ 2 ≤ (a.1 - 1 / ((j.1 : ℝ) + 2)) ^ 2 := by nlinarith
      linarith
    | inr b =>
      dsimp [ex211Map, ex211Dist, ex211Embed]
      have ha0 : 0 ≤ a.1 := by linarith [a.2.1]
      have hb0 : 0 ≤ b.1 := by linarith [b.2.1]
      have ha1 : 1 ≤ Real.sqrt a.1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt a.2.1
      have hb1 : 1 ≤ Real.sqrt b.1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt b.2.1
      have hprod : (Real.sqrt b.1 - Real.sqrt a.1) * (Real.sqrt b.1 + Real.sqrt a.1) =
          b.1 - a.1 := by
        nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
      have hsum_ge : 2 ≤ Real.sqrt b.1 + Real.sqrt a.1 := by linarith
      have habs : |Real.sqrt b.1 - Real.sqrt a.1| ≤ |a.1 - b.1| / 2 := by
        have h1 : |Real.sqrt b.1 - Real.sqrt a.1| * (Real.sqrt b.1 + Real.sqrt a.1) =
            |a.1 - b.1| := by
          rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt b.1 + Real.sqrt a.1), ← abs_mul,
            hprod, abs_sub_comm]
        nlinarith [abs_nonneg (Real.sqrt b.1 - Real.sqrt a.1)]
      calc (Real.sqrt b.1 - Real.sqrt a.1) ^ 2
          = |Real.sqrt b.1 - Real.sqrt a.1| ^ 2 := (sq_abs _).symm
        _ ≤ (|a.1 - b.1| / 2) ^ 2 := by nlinarith [abs_nonneg (Real.sqrt b.1 - Real.sqrt a.1)]
        _ = (1 / 4) * (a.1 - b.1) ^ 2 := by rw [div_pow, sq_abs]; ring
        _ ≤ (1 / 2) * (a.1 - b.1) ^ 2 := by nlinarith [sq_nonneg (a.1 - b.1)]

/-- Closed-form iterate formula of Example 2.11 (`main.tex`, lines 822–829) on $[1, 2]$:
$T^n(y) = y^{1 / 2^n}$ for all $y \in [1, 2]$ and $n \in \mathbb{N}$. -/
theorem ex211Map_iterate_inr (y : Set.Icc (1 : ℝ) 2) (n : ℕ) :
    ((ex211Map^[n]) (Sum.inr y) : Ex211Space) =
      Sum.inr ⟨y.1 ^ ((1 / 2 : ℝ) ^ n),
        ⟨Real.one_le_rpow y.2.1 (by positivity),
          (Real.rpow_le_rpow (by linarith [y.2.1]) y.2.2 (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (pow_le_one₀ (by norm_num) (by norm_num))).trans_eq (Real.rpow_one 2))⟩⟩ := by
  induction n with
  | zero =>
    simp only [iterate_zero, id_eq]
    refine congrArg Sum.inr (Subtype.ext ?_)
    norm_num
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    dsimp only [ex211Map]
    refine congrArg Sum.inr (Subtype.ext ?_)
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [y.2.1] : (0 : ℝ) ≤ y.1), pow_succ]

/-- Closed-form iterate formula of Example 2.11 (`main.tex`, lines 822–829) on $A$:
$T^n(x) = 1$ for all $x \in A$ and $n \ge 1$. -/
theorem ex211Map_iterate_inl (i : Fin 5) {n : ℕ} (hn : 1 ≤ n) :
    (ex211Map^[n]) (Sum.inl i) = Sum.inr ⟨1, ⟨le_rfl, by norm_num⟩⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  rw [iterate_succ_apply]
  dsimp [ex211Map]
  rw [ex211Map_iterate_inr]
  refine congrArg Sum.inr (Subtype.ext ?_)
  exact Real.one_rpow _

/-- Example 2.11 (`main.tex`, line 838): `ex211Map` has unique fixed point $1 \in [1, 2]$. -/
theorem existsUnique_fixedPt_ex211Map :
    ∃! z : Ex211Space, IsFixedPt ex211Map z := by
  let z₁ : Ex211Space := Sum.inr ⟨1, ⟨le_rfl, by norm_num⟩⟩
  have hz₁ : ex211Map z₁ = z₁ := by
    dsimp [ex211Map, z₁]
    exact congrArg Sum.inr (Subtype.ext Real.sqrt_one)
  refine ⟨z₁, hz₁, fun w hw ↦ ?_⟩
  by_contra hne
  have hle := ex211Map_contraction w z₁
  rw [hz₁, hw.eq, isControlledRectangularMetric_ex211Dist.symm z₁ w] at hle
  nlinarith [isControlledRectangularMetric_ex211Dist.pos_of_ne hne]

end Papers.arxiv_2201_05691
