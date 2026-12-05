module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.CircleGeometry
public import Papers.arxiv_2204_10490.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Compact

/-!
# Lower Bound Construction for $C(k)$-Free Planar Convex Families

This module formalizes the geometric definitions and arc-overlap lemmas for the Section 2 lower
bound construction of Daniel McGinnis, "Piercing families of convex sets in the plane that avoid
a certain subfamily with lines" (`arXiv:2204.10490v1`), under standard Lean axioms:

- We define segment and singleton `ConvexBody` constructors (`segmentConvexBody`,
  `singletonConvexBody`) together with clockwise unit-circle and arc primitives (`cwPt`,
  `cwArc`, `line_inter_cwArc_of_inter_segment`).
- For each $k \ge 5$, we construct the $3k$ perturbed clockwise points
  $P = \{p_1^\ell, p_1^r, p_2^\ell, p_2^r, p_3^\ell, p_3^r, p_4, \dots, p_{3(k-1)}\}$ (`configPt`)
  and the three chord families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ whose union
  $\mathcal{F}$ (`lowerBoundFamily k`) consists of $3(k - 1)$ distinct closed line segments
  (`lowerBoundFamily_card`).
- We introduce cyclic numerator indexing (`segStart`, `segEnd`, `segBody`, `segSet`), prove that
  two chords in $\mathcal{F}$ intersect if and only if their closed clockwise arcs intersect
  (`not_disjoint_segSet_of_cwArc_inter`, `disjoint_segSet_of_disjoint_cwArc`), and define the
  overlap index set $I(A)$ (`arcIndexSet`, `arcIndexSet_F2_zero`,
  `arcIndexSet_inter_nonempty_of_not_disjoint`), which `LowerBound.lean` uses to establish
  $C(k)$-freeness and the line-piercing lower bound.

## Main declarations

- `Papers.arxiv_2204_10490.segmentConvexBody`, `Papers.arxiv_2204_10490.singletonConvexBody`
- `Papers.arxiv_2204_10490.cwPt`, `Papers.arxiv_2204_10490.cwArc`,
  `Papers.arxiv_2204_10490.line_inter_cwArc_of_inter_segment`
- `Papers.arxiv_2204_10490.baseAngle`, `Papers.arxiv_2204_10490.perturbEps`,
  `Papers.arxiv_2204_10490.pBase`, `Papers.arxiv_2204_10490.pLeft`,
  `Papers.arxiv_2204_10490.pRight`, `Papers.arxiv_2204_10490.configAngle`,
  `Papers.arxiv_2204_10490.configPt`, `Papers.arxiv_2204_10490.configPt_injective`
- `Papers.arxiv_2204_10490.F1Seg`, `Papers.arxiv_2204_10490.F2Seg`,
  `Papers.arxiv_2204_10490.F3Seg`, `Papers.arxiv_2204_10490.F1`,
  `Papers.arxiv_2204_10490.F2`, `Papers.arxiv_2204_10490.F3`,
  `Papers.arxiv_2204_10490.lowerBoundFamily`, `Papers.arxiv_2204_10490.lowerBoundFamilySets`,
  `Papers.arxiv_2204_10490.lowerBoundFamilyFinset`,
  `Papers.arxiv_2204_10490.lowerBoundFamily_card`
- `Papers.arxiv_2204_10490.segStart`, `Papers.arxiv_2204_10490.segEnd`,
  `Papers.arxiv_2204_10490.segBody`, `Papers.arxiv_2204_10490.segSet`,
  `Papers.arxiv_2204_10490.lowerBoundFamily_eq_range_segBody`,
  `Papers.arxiv_2204_10490.segSet_injective`,
  `Papers.arxiv_2204_10490.not_disjoint_segSet_of_cwArc_inter`,
  `Papers.arxiv_2204_10490.disjoint_segSet_of_disjoint_cwArc`
- `Papers.arxiv_2204_10490.arcIndexSet`, `Papers.arxiv_2204_10490.arcIndexSet_F2_zero`,
  `Papers.arxiv_2204_10490.arcIndexSet_inter_nonempty_of_not_disjoint`

## Source correspondence

- `main.tex:172-225` (`fig:example`): `baseAngle`, `perturbEps`, `pBase`, `pLeft`, `pRight`,
  `configAngle`, `configPt`, `configPt_injective`, `F1Seg`, `F2Seg`, `F3Seg`, `F1`, `F2`, `F3`,
  `lowerBoundFamily`, `lowerBoundFamilySets`, `lowerBoundFamily_card`, `segStart`, `segEnd`,
  `segBody`, `segSet`, `not_disjoint_segSet_of_cwArc_inter`,
  `disjoint_segSet_of_disjoint_cwArc`, `arcIndexSet`, `arcIndexSet_F2_zero`,
  `arcIndexSet_inter_nonempty_of_not_disjoint`.

## Formalization notes

- `main.tex:182` (`arXiv:2204.10490v1`): in the displayed list for $\mathcal{F}_3$, the
  illustrative third chord is printed as $[p_{10}, p_{12}]$ before the general term
  $[p_{3(k-1)-3}, p_{3(k-1)-1}]$, whereas the step-$3$ progression $[p_{3j+3}, p_{3j+5}]$
  ($1 \le j \le k - 3$) has $[p_6, p_8], [p_9, p_{11}], \dots, [p_{3(k-1)-3}, p_{3(k-1)-1}]$,
  matching the general term at $k = 5$ ($3(k - 1) - 3 = 9$) and Figure `fig:example`
  (`main.tex:200-203`). This module defines the step-$3$ progression `F3` / `lowerBoundFamily`;
  the literal `[p_{10}, p_{12}]` family at `k = 5` is formalized in `LowerBound.lean` as
  `literalLowerBoundFamilyFive` (`literalLowerBoundFamilyFive_isPiercedByLines_two`).
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped BigOperators

/-! ### 1. Planar convex bodies from segments and singletons, and clockwise circle geometry -/

/-- The closed Euclidean line segment `[a, b]` packaged as a `ConvexBody` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def segmentConvexBody (a b : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := segment ℝ a b
  convex' := convex_segment a b
  isCompact' := by
    rw [segment_eq_image]
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact isCompact_Icc.image hcont
  nonempty' := ⟨a, left_mem_segment ℝ a b⟩

@[simp, grind =]
lemma coe_segmentConvexBody (a b : EuclideanSpace ℝ (Fin 2)) :
    (segmentConvexBody a b : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ a b := by
  rfl

/-- A singleton `{p}` packaged as a `ConvexBody` in `EuclideanSpace ℝ (Fin 2)`. -/
def singletonConvexBody (p : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p}
  convex' := convex_singleton p
  isCompact' := isCompact_singleton
  nonempty' := singleton_nonempty p

@[simp, grind =]
lemma coe_singletonConvexBody (p : EuclideanSpace ℝ (Fin 2)) :
    (singletonConvexBody p : Set (EuclideanSpace ℝ (Fin 2))) = {p} := by
  rfl

/-- Clockwise unit-circle parametrization `θ ↦ circlePt (-θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cwPt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePt (-θ)

lemma cwPt_def (θ : ℝ) : cwPt θ = circlePt (-θ) := by
  rfl

/-- Every `cwPt θ` lies on `Metric.sphere 0 1`. -/
lemma cwPt_mem_sphere (θ : ℝ) :
    cwPt θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  circlePt_mem_sphere (-θ)

@[simp, grind =]
lemma cwPt_add_one (θ : ℝ) : cwPt (θ + 1) = cwPt θ := by
  rw [cwPt_def, cwPt_def]
  have h : -θ = -(θ + 1) + (1 : ℤ) := by push_cast; ring
  rw [h, circlePt_add_int]

/-- `cwPt` is `1`-periodic under integer shifts. -/
lemma cwPt_add_int (θ : ℝ) (n : ℤ) : cwPt (θ + n) = cwPt θ := by
  rw [cwPt_def, cwPt_def, show -(θ + (n : ℝ)) = -θ + ((-n : ℤ) : ℝ) by push_cast; ring,
    circlePt_add_int]

/-- Two clockwise unit-circle points `cwPt α` and `cwPt β` coincide iff `β - α` is an integer. -/
lemma cwPt_eq_iff {α β : ℝ} : cwPt α = cwPt β ↔ ∃ n : ℤ, β - α = n := by
  rw [cwPt_def, cwPt_def, circlePt_eq_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨-n, ?_⟩ <;> push_cast <;> linarith

/-- `cwPt` is injective on any half-open unit interval `Ico a (a + 1)`. -/
lemma cwPt_injOn_Ico (a : ℝ) : InjOn cwPt (Ico a (a + 1)) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := cwPt_eq_iff.mp hxy
  have h1 : (n : ℝ) < 1 := by linarith [hx.1, hy.2, hn]
  have h2 : (-1 : ℝ) < n := by linarith [hx.2, hy.1, hn]
  have hn0 : n = 0 := by
    have hlt : n < 1 := by exact_mod_cast h1
    have hgt : -1 < n := by exact_mod_cast h2
    omega
  subst hn0
  simp only [Int.cast_zero] at hn
  linarith

/-- Every point on `Metric.sphere 0 1` has a clockwise angle representative in `Ico a (a + 1)`. -/
lemma exists_cwPt_mem_Ico_of_mem_sphere (a : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ θ ∈ Ico a (a + 1), cwPt θ = z := by
  obtain ⟨t, -, rfl⟩ := exists_circlePt_of_mem_sphere hz
  let n : ℤ := ⌊(-t) - a⌋
  refine ⟨(-t) - n, ⟨by linarith [Int.floor_le ((-t) - a)],
    by linarith [Int.lt_floor_add_one ((-t) - a)]⟩, ?_⟩
  rw [show (-t) - (n : ℝ) = (-t) + ((-n : ℤ) : ℝ) by push_cast; ring, cwPt_add_int, cwPt_def,
    neg_neg]

/-- The closed clockwise arc on the unit circle from `cwPt α` to `cwPt β`. -/
noncomputable def cwArc (α β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  cwPt '' Icc α β

lemma cwArc_def (α β : ℝ) : cwArc α β = cwPt '' Icc α β := by
  rfl

lemma left_mem_cwArc {α β : ℝ} (hαβ : α ≤ β) : cwPt α ∈ cwArc α β :=
  ⟨α, ⟨le_rfl, hαβ⟩, rfl⟩

lemma right_mem_cwArc {α β : ℝ} (hαβ : α ≤ β) : cwPt β ∈ cwArc α β :=
  ⟨β, ⟨hαβ, le_rfl⟩, rfl⟩

/-- If a line `L` intersects the chord `segment ℝ (cwPt α) (cwPt β)` (`α ≤ β`), then `L` meets
`cwArc α β`. -/
lemma line_inter_cwArc_of_inter_segment {α β : ℝ} (hαβ : α ≤ β)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L)
    (hinter : (segment ℝ (cwPt α) (cwPt β) ∩
      (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ θ ∈ Icc α β, cwPt θ ∈ L := by
  have hinter' : (segment ℝ (circlePt (-β)) (circlePt (-α)) ∩
      (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    rwa [segment_symm, ← cwPt_def, ← cwPt_def]
  obtain ⟨φ, hφ, hφL⟩ := line_inter_circleArc_of_inter_segment (neg_le_neg hαβ) hL hinter'
  exact ⟨-φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, by simpa [cwPt_def] using hφL⟩

private lemma exists_mem_openSegment_cwPt_inter_of_cyclic {α₁ α₂ β₁ β₂ : ℝ}
    (h1 : α₁ < α₂) (h2 : α₂ < β₁) (h3 : β₁ < β₂) (h4 : β₂ < α₁ + 1) :
    (segment ℝ (cwPt α₁) (cwPt β₁) ∩ segment ℝ (cwPt α₂) (cwPt β₂)).Nonempty := by
  obtain ⟨O, ⟨hO1, hO2⟩, -⟩ := exists_mem_openSegment_inter_of_cyclic
    (α₁ := -β₂) (α₂ := -β₁) (β₁ := -α₂) (β₂ := -α₁)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨O, ?_, ?_⟩
  · rw [cwPt_def, cwPt_def, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hO2
  · rw [cwPt_def, cwPt_def, segment_symm]
    exact openSegment_subset_segment ℝ _ _ hO1

private lemma segment_inter_sphere_eq_pair {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    segment ℝ a b ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = {a, b} := by
  ext p
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨r, s, hr, hs, hrs, rfl⟩, hpSph⟩
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · right
      have hs1 : s = 1 := by linarith
      simp [hs1]
    · rcases eq_or_lt_of_le hs with rfl | hspos
      · left
        have hr1 : r = 1 := by linarith
        simp [hr1]
      · exfalso
        have hpOpen : r • a + s • b ∈ openSegment ℝ a b := ⟨r, s, hrpos, hspos, hrs, rfl⟩
        rw [← lineThrough_inter_ball_eq_openSegment ha hb hab] at hpOpen
        have h1 : ‖r • a + s • b‖ < 1 := mem_ball_zero_iff.mp hpOpen.2
        have h2 : ‖r • a + s • b‖ = 1 := mem_sphere_zero_iff_norm.mp hpSph
        linarith
  · rintro (rfl | rfl)
    · exact ⟨left_mem_segment ℝ _ _, ha⟩
    · exact ⟨right_mem_segment ℝ _ _, hb⟩

/-! ### 2. Clockwise configuration $P$ and families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ -/

/-- Clockwise angle `(i - 1) / (3 (k - 1))` of the `i`-th equidistant circle point `p_i`. -/
noncomputable def baseAngle (k i : ℕ) : ℝ :=
  ((i - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ)

lemma baseAngle_def (k i : ℕ) :
    baseAngle k i = ((i - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) := by
  rfl

/-- Angular perturbation `ε = 1 / (18 (k - 1))` splitting `p_1, p_2, p_3` into `p_i^ℓ, p_i^r`. -/
noncomputable def perturbEps (k : ℕ) : ℝ :=
  1 / (6 * (3 * (k - 1 : ℕ) : ℝ))

lemma perturbEps_def (k : ℕ) :
    perturbEps k = 1 / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
  rfl

/-- The `i`-th equidistant clockwise point `p_i` on the unit circle. -/
noncomputable def pBase (k i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  cwPt (baseAngle k i)

lemma pBase_def (k i : ℕ) : pBase k i = cwPt (baseAngle k i) := by
  rfl

/-- The point `p_i^ℓ` slightly counterclockwise to `p_i` on the unit circle. -/
noncomputable def pLeft (k i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  cwPt (baseAngle k i - perturbEps k)

lemma pLeft_def (k i : ℕ) : pLeft k i = cwPt (baseAngle k i - perturbEps k) := by
  rfl

/-- The point `p_i^r` slightly clockwise to `p_i` on the unit circle. -/
noncomputable def pRight (k i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  cwPt (baseAngle k i + perturbEps k)

lemma pRight_def (k i : ℕ) : pRight k i = cwPt (baseAngle k i + perturbEps k) := by
  rfl

/-- Clockwise angles of the `3k` configuration points
`p_1^ℓ, p_1^r, p_2^ℓ, p_2^r, p_3^ℓ, p_3^r, p_4, ..., p_{3(k-1)}`. -/
noncomputable def configAngle (k : ℕ) (t : Fin (3 * k)) : ℝ :=
  if t.1 = 0 then baseAngle k 1 - perturbEps k
  else if t.1 = 1 then baseAngle k 1 + perturbEps k
  else if t.1 = 2 then baseAngle k 2 - perturbEps k
  else if t.1 = 3 then baseAngle k 2 + perturbEps k
  else if t.1 = 4 then baseAngle k 3 - perturbEps k
  else if t.1 = 5 then baseAngle k 3 + perturbEps k
  else baseAngle k (t.1 - 2)

/-- The `t`-th point in the `3k`-point clockwise configuration `P` on the unit circle. -/
noncomputable def configPt (k : ℕ) (t : Fin (3 * k)) : EuclideanSpace ℝ (Fin 2) :=
  cwPt (configAngle k t)

lemma configPt_def (k : ℕ) (t : Fin (3 * k)) : configPt k t = cwPt (configAngle k t) := by
  rfl

/-- Internal helper `configNum` for the lower-bound circular chord family. -/
def configNum (t : ℕ) : ℤ :=
  if t = 0 then -1
  else if t = 1 then 1
  else if t = 2 then 5
  else if t = 3 then 7
  else if t = 4 then 11
  else if t = 5 then 13
  else 6 * ((t : ℤ) - 3)

lemma configNum_def (t : ℕ) :
    configNum t =
      if t = 0 then -1
      else if t = 1 then 1
      else if t = 2 then 5
      else if t = 3 then 7
      else if t = 4 then 11
      else if t = 5 then 13
      else 6 * ((t : ℤ) - 3) := by
  rfl

/-- Helper lemma `six_mul_denom_pos` for the lower-bound circular chord family. -/
lemma six_mul_denom_pos {k : ℕ} (hk : 5 ≤ k) :
    (0 : ℝ) < 6 * (3 * (k - 1 : ℕ) : ℝ) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hcast : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast hk1
  linarith

/-- Helper lemma `configAngle_eq_div` for the lower-bound circular chord family. -/
lemma configAngle_eq_div {k : ℕ} (hk : 5 ≤ k) (t : Fin (3 * k)) :
    configAngle k t = (configNum t.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by
    have := six_mul_denom_pos hk
    linarith
  dsimp [configAngle, configNum, baseAngle, perturbEps]
  split_ifs with h0 h1 h2 h3 h4 h5
  · norm_num; ring
  · norm_num
  · norm_num; field_simp [hden]; ring
  · norm_num; field_simp [hden]; ring
  · norm_num; field_simp [hden]; ring
  · norm_num; field_simp [hden]; ring
  · have ht6 : 6 ≤ t.1 := by omega
    have hsub : ((t.1 - 2 - 1 : ℕ) : ℝ) = (t.1 : ℝ) - 3 := by
      rw [show t.1 - 2 - 1 = t.1 - 3 by omega, Nat.cast_sub (by omega)]
      norm_num
    rw [hsub]
    field_simp [hden]
    push_cast
    ring

/-- Helper lemma `configNum` for the lower-bound circular chord family. -/
lemma configNum_strictMono : StrictMono configNum := by
  intro a b hab
  dsimp [configNum]
  split_ifs <;> omega

/-- For `5 ≤ k`, `configAngle k` is strictly increasing on `Fin (3 * k)`. -/
lemma configAngle_strictMono {k : ℕ} (hk : 5 ≤ k) : StrictMono (configAngle k) := by
  intro a b hab
  rw [configAngle_eq_div hk a, configAngle_eq_div hk b]
  apply div_lt_div_of_pos_right _ (six_mul_denom_pos hk)
  exact_mod_cast configNum_strictMono hab

/-- For `5 ≤ k`, the `3k` angles of `P` span strictly less than one full clockwise turn. -/
lemma configAngle_last_lt_first_add_one {k : ℕ} (hk : 5 ≤ k) :
    configAngle k ⟨3 * k - 1, by omega⟩ < configAngle k ⟨0, by omega⟩ + 1 := by
  have hpos := six_mul_denom_pos hk
  rw [configAngle_eq_div hk, configAngle_eq_div hk]
  rw [div_add_one hpos.ne', div_lt_div_iff_of_pos_right hpos]
  have hlast : configNum (3 * k - 1) = 6 * ((3 * k - 1 : ℕ) : ℤ) - 18 := by
    have hge : ¬ (3 * k - 1 = 0 ∨ 3 * k - 1 = 1 ∨ 3 * k - 1 = 2 ∨ 3 * k - 1 = 3 ∨
        3 * k - 1 = 4 ∨ 3 * k - 1 = 5) := by omega
    dsimp [configNum]
    split_ifs <;> omega
  have hfirst : configNum 0 = -1 := rfl
  rw [hlast, hfirst]
  have hcast : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcast2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  push_cast
  linarith

/-- For `5 ≤ k`, all `3k` points of `P` on the unit circle are distinct. -/
lemma configPt_injective {k : ℕ} (hk : 5 ≤ k) : Function.Injective (configPt k) := by
  intro a b hab
  have ha0 : configAngle k ⟨0, by omega⟩ ≤ configAngle k a := by
    rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
    · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
      rw [haeq]
    · exact (configAngle_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
  have hb0 : configAngle k ⟨0, by omega⟩ ≤ configAngle k b := by
    rcases eq_or_lt_of_le (Nat.zero_le b.1) with h0 | hpos
    · have hbeq : b = ⟨0, by omega⟩ := Fin.ext h0.symm
      rw [hbeq]
    · exact (configAngle_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
  have ha1 : configAngle k a ≤ configAngle k ⟨3 * k - 1, by omega⟩ := by
    rcases eq_or_lt_of_le (by omega : a.1 ≤ 3 * k - 1) with heq | hlt
    · have haeq : a = ⟨3 * k - 1, by omega⟩ := Fin.ext heq
      rw [haeq]
    · exact (configAngle_strictMono hk (Fin.mk_lt_mk.mpr hlt)).le
  have hb1 : configAngle k b ≤ configAngle k ⟨3 * k - 1, by omega⟩ := by
    rcases eq_or_lt_of_le (by omega : b.1 ≤ 3 * k - 1) with heq | hlt
    · have hbeq : b = ⟨3 * k - 1, by omega⟩ := Fin.ext heq
      rw [hbeq]
    · exact (configAngle_strictMono hk (Fin.mk_lt_mk.mpr hlt)).le
  have hlast := configAngle_last_lt_first_add_one hk
  have heq : configAngle k a = configAngle k b :=
    cwPt_injOn_Ico (configAngle k ⟨0, by omega⟩)
      ⟨ha0, lt_of_le_of_lt ha1 hlast⟩ ⟨hb0, lt_of_le_of_lt hb1 hlast⟩ hab
  exact (configAngle_strictMono hk).injective heq

/-- The `j`-th segment of the first chord family $\mathcal{F}_1$. -/
noncomputable def F1Seg (k : ℕ) (j : Fin (k - 1)) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  if j.1 = 0 then segmentConvexBody (pRight k 1) (pLeft k 3)
  else segmentConvexBody (pBase k (3 * j.1 + 1)) (pBase k (3 * j.1 + 3))

/-- Definitional unfolding of `F1Seg`. -/
lemma F1Seg_def (k : ℕ) (j : Fin (k - 1)) :
    F1Seg k j =
      if j.1 = 0 then segmentConvexBody (pRight k 1) (pLeft k 3)
      else segmentConvexBody (pBase k (3 * j.1 + 1)) (pBase k (3 * j.1 + 3)) := by
  rfl

/-- The `j`-th segment of the second chord family $\mathcal{F}_2$. -/
noncomputable def F2Seg (k : ℕ) (j : Fin (k - 1)) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  if j.1 = 0 then segmentConvexBody (pRight k 2) (pBase k 4)
  else if j.1 < k - 2 then segmentConvexBody (pBase k (3 * j.1 + 2)) (pBase k (3 * j.1 + 4))
  else segmentConvexBody (pBase k (3 * (k - 1) - 1)) (pLeft k 1)

/-- Definitional unfolding of `F2Seg`. -/
lemma F2Seg_def (k : ℕ) (j : Fin (k - 1)) :
    F2Seg k j =
      if j.1 = 0 then segmentConvexBody (pRight k 2) (pBase k 4)
      else if j.1 < k - 2 then segmentConvexBody (pBase k (3 * j.1 + 2)) (pBase k (3 * j.1 + 4))
      else segmentConvexBody (pBase k (3 * (k - 1) - 1)) (pLeft k 1) := by
  rfl

/-- The `j`-th segment of the third chord family $\mathcal{F}_3$. -/
noncomputable def F3Seg (k : ℕ) (j : Fin (k - 1)) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  if j.1 = 0 then segmentConvexBody (pRight k 3) (pBase k 5)
  else if j.1 < k - 2 then segmentConvexBody (pBase k (3 * j.1 + 3)) (pBase k (3 * j.1 + 5))
  else segmentConvexBody (pBase k (3 * (k - 1))) (pLeft k 2)

/-- Definitional unfolding of `F3Seg`. -/
lemma F3Seg_def (k : ℕ) (j : Fin (k - 1)) :
    F3Seg k j =
      if j.1 = 0 then segmentConvexBody (pRight k 3) (pBase k 5)
      else if j.1 < k - 2 then segmentConvexBody (pBase k (3 * j.1 + 3)) (pBase k (3 * j.1 + 5))
      else segmentConvexBody (pBase k (3 * (k - 1))) (pLeft k 2) := by
  rfl

/-- The first chord family $\mathcal{F}_1$ of `k - 1` line segments. -/
noncomputable def F1 (k : ℕ) : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (F1Seg k)

/-- Definitional unfolding of `F1`. -/
lemma F1_def (k : ℕ) : F1 k = Set.range (F1Seg k) := by
  rfl

/-- The second chord family $\mathcal{F}_2$ of `k - 1` line segments. -/
noncomputable def F2 (k : ℕ) : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (F2Seg k)

/-- Definitional unfolding of `F2`. -/
lemma F2_def (k : ℕ) : F2 k = Set.range (F2Seg k) := by
  rfl

/-- The third chord family $\mathcal{F}_3$ of `k - 1` line segments. -/
noncomputable def F3 (k : ℕ) : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  Set.range (F3Seg k)

/-- Definitional unfolding of `F3`. -/
lemma F3_def (k : ℕ) : F3 k = Set.range (F3Seg k) := by
  rfl

/-- The combined lower-bound family $\mathcal{F} = \mathcal{F}_1 \cup \mathcal{F}_2 \cup
\mathcal{F}_3$ of `ConvexBody` line segments in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lowerBoundFamily (k : ℕ) : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))) :=
  F1 k ∪ F2 k ∪ F3 k

lemma lowerBoundFamily_def (k : ℕ) : lowerBoundFamily k = F1 k ∪ F2 k ∪ F3 k := by
  rfl

/-- Carrier sets of the segments in `lowerBoundFamily k`. -/
noncomputable def lowerBoundFamilySets (k : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  (↑) '' lowerBoundFamily k

lemma lowerBoundFamilySets_def (k : ℕ) :
    lowerBoundFamilySets k = (↑) '' lowerBoundFamily k := by
  rfl

/-- Finite-set version of `lowerBoundFamily k`. -/
noncomputable def lowerBoundFamilyFinset (k : ℕ) :
    Finset (ConvexBody (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Finset.univ.image (F1Seg k) ∪ Finset.univ.image (F2Seg k) ∪ Finset.univ.image (F3Seg k)

@[simp]
lemma coe_lowerBoundFamilyFinset (k : ℕ) :
    (lowerBoundFamilyFinset k : Set (ConvexBody (EuclideanSpace ℝ (Fin 2)))) =
      lowerBoundFamily k := by
  classical
  ext K
  simp [lowerBoundFamilyFinset, lowerBoundFamily, F1, F2, F3, or_assoc]

/-- `lowerBoundFamily k` is finite for every `k`. -/
lemma lowerBoundFamily_finite (k : ℕ) : (lowerBoundFamily k).Finite := by
  rw [← coe_lowerBoundFamilyFinset]
  exact Finset.finite_toSet _

/-! ### 3. Cyclic numerator indexing of the `3(k - 1)` segments -/

/-- Internal helper `segStartNum` for the lower-bound circular chord family. -/
def segStartNum (s : ℕ) : ℕ :=
  if s = 0 then 1
  else if s = 1 then 7
  else if s = 2 then 13
  else 6 * s

lemma segStartNum_def (s : ℕ) :
    segStartNum s =
      if s = 0 then 1
      else if s = 1 then 7
      else if s = 2 then 13
      else 6 * s := by
  rfl

/-- Internal helper `segEndNum` for the lower-bound circular chord family. -/
def segEndNum (k s : ℕ) : ℕ :=
  if s = 0 then 11
  else if s = 3 * (k - 1) - 2 then 6 * (3 * (k - 1)) - 1
  else if s = 3 * (k - 1) - 1 then 6 * (3 * (k - 1)) + 5
  else 6 * s + 12

lemma segEndNum_def (k s : ℕ) :
    segEndNum k s =
      if s = 0 then 11
      else if s = 3 * (k - 1) - 2 then 6 * (3 * (k - 1)) - 1
      else if s = 3 * (k - 1) - 1 then 6 * (3 * (k - 1)) + 5
      else 6 * s + 12 := by
  rfl

/-- Internal helper `segStart` for the lower-bound circular chord family. -/
noncomputable def segStart (k : ℕ) (s : Fin (3 * (k - 1))) : ℝ :=
  (segStartNum s.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))

lemma segStart_def (k : ℕ) (s : Fin (3 * (k - 1))) :
    segStart k s = (segStartNum s.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
  rfl

/-- Internal helper `segEnd` for the lower-bound circular chord family. -/
noncomputable def segEnd (k : ℕ) (s : Fin (3 * (k - 1))) : ℝ :=
  (segEndNum k s.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))

lemma segEnd_def (k : ℕ) (s : Fin (3 * (k - 1))) :
    segEnd k s = (segEndNum k s.1 : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
  rfl

/-- Internal helper `segBody` for the lower-bound circular chord family. -/
noncomputable def segBody (k : ℕ) (s : Fin (3 * (k - 1))) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  segmentConvexBody (cwPt (segStart k s)) (cwPt (segEnd k s))

/-- Internal helper `segSet` for the lower-bound circular chord family. -/
noncomputable def segSet (k : ℕ) (s : Fin (3 * (k - 1))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (cwPt (segStart k s)) (cwPt (segEnd k s))

lemma segSet_def (k : ℕ) (s : Fin (3 * (k - 1))) :
    segSet k s = segment ℝ (cwPt (segStart k s)) (cwPt (segEnd k s)) := by
  rfl

/-- Helper lemma `coe_segBody` for the lower-bound circular chord family. -/
lemma coe_segBody (k : ℕ) (s : Fin (3 * (k - 1))) :
    (segBody k s : Set (EuclideanSpace ℝ (Fin 2))) = segSet k s := by
  rfl

/-- Helper lemma `segStartNum` for the lower-bound circular chord family. -/
lemma segStartNum_bounds {k : ℕ} (s : Fin (3 * (k - 1))) :
    1 ≤ segStartNum s.1 ∧ 6 * s.1 ≤ segStartNum s.1 ∧ segStartNum s.1 ≤ 6 * s.1 + 1 := by
  dsimp [segStartNum]
  split_ifs <;> omega

/-- Helper lemma `segEndNum` for the lower-bound circular chord family. -/
lemma segEndNum_bounds {k : ℕ} (s : Fin (3 * (k - 1))) :
    segStartNum s.1 + 10 ≤ segEndNum k s.1 ∧
      segEndNum k s.1 ≤ segStartNum s.1 + 12 ∧
      segEndNum k s.1 ≤ 6 * s.1 + 12 ∧
      segEndNum k s.1 ≤ 6 * (3 * (k - 1)) + 5 := by
  have hs : s.1 < 3 * (k - 1) := s.isLt
  dsimp [segStartNum, segEndNum]
  split_ifs <;> omega

/-- Helper lemma `segStartNum` for the lower-bound circular chord family. -/
lemma segStartNum_strictMono : StrictMono segStartNum := by
  intro a b hab
  dsimp [segStartNum]
  split_ifs <;> omega

/-- Helper lemma `segEndNum` for the lower-bound circular chord family. -/
lemma segEndNum_strictMono {k : ℕ} :
    StrictMono (fun s : Fin (3 * (k - 1)) ↦ segEndNum k s.1) := by
  intro a b hab
  have ha : a.1 < 3 * (k - 1) := a.isLt
  have hb : b.1 < 3 * (k - 1) := b.isLt
  have hlt : a.1 < b.1 := hab
  dsimp [segEndNum]
  split_ifs <;> omega

/-- Helper lemma `segStart` for the lower-bound circular chord family. -/
lemma segStart_strictMono {k : ℕ} (hk : 5 ≤ k) : StrictMono (segStart k) := by
  intro a b hab
  dsimp [segStart]
  apply div_lt_div_of_pos_right _ (six_mul_denom_pos hk)
  exact_mod_cast segStartNum_strictMono hab

/-- Helper lemma `segEnd` for the lower-bound circular chord family. -/
lemma segEnd_strictMono {k : ℕ} (hk : 5 ≤ k) : StrictMono (segEnd k) := by
  intro a b hab
  dsimp [segEnd]
  apply div_lt_div_of_pos_right _ (six_mul_denom_pos hk)
  exact_mod_cast segEndNum_strictMono hab

/-- Helper lemma `segStart` for the lower-bound circular chord family. -/
lemma segStart_lt_segEnd {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1))) :
    segStart k s < segEnd k s := by
  dsimp [segStart, segEnd]
  apply div_lt_div_of_pos_right _ (six_mul_denom_pos hk)
  have := (segEndNum_bounds s).1
  exact_mod_cast (by omega : segStartNum s.1 < segEndNum k s.1)

/-- Helper lemma `segEnd` for the lower-bound circular chord family. -/
lemma segEnd_sub_segStart_le {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1))) :
    segEnd k s - segStart k s ≤ 2 / (3 * (k - 1 : ℕ) : ℝ) := by
  have hpos := six_mul_denom_pos hk
  have hden : (0 : ℝ) < (3 * (k - 1 : ℕ) : ℝ) := by linarith
  dsimp [segStart, segEnd]
  rw [← sub_div, div_le_div_iff₀ hpos hden]
  have hle : (segEndNum k s.1 : ℝ) - (segStartNum s.1 : ℝ) ≤ 12 := by
    have := (segEndNum_bounds s).2.1
    exact_mod_cast (by omega : (segEndNum k s.1 : ℤ) - (segStartNum s.1 : ℤ) ≤ 12)
  nlinarith

/-- Helper lemma `segEnd` for the lower-bound circular chord family. -/
lemma segEnd_sub_segStart_lt_half {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1))) :
    segEnd k s - segStart k s < 1 / 2 := by
  have hle := segEnd_sub_segStart_le hk s
  have hk1 : (4 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
  have hlt : 2 / (3 * (k - 1 : ℕ) : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Helper lemma `segStart` for the lower-bound circular chord family. -/
lemma segStart_lt_zero_add_one {k : ℕ} (hk : 5 ≤ k) (s : Fin (3 * (k - 1))) :
    segStart k s < segStart k ⟨0, by omega⟩ + 1 := by
  have hpos := six_mul_denom_pos hk
  dsimp [segStart]
  rw [div_add_one hpos.ne', div_lt_div_iff_of_pos_right hpos]
  have hs : s.1 < 3 * (k - 1) := s.isLt
  have h1 := (segStartNum_bounds s).2.2
  have h0 : segStartNum 0 = 1 := rfl
  rw [h0]
  have hnat : segStartNum s.1 < 1 + 6 * (3 * (k - 1)) := by omega
  exact_mod_cast hnat

/-- Helper lemma `cwPt_div_eq_pBase` for the lower-bound circular chord family. -/
lemma cwPt_div_eq_pBase {k : ℕ} (hk : 5 ≤ k) {i : ℕ} :
    cwPt (((6 * (i - 1) : ℕ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) = pBase k i := by
  rw [pBase_def, baseAngle_def]
  congr 1
  have hpos := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp [hden]

private lemma F1Seg_eq_segBody {k : ℕ} (hk : 5 ≤ k) (j : Fin (k - 1)) :
    F1Seg k j = segBody k ⟨3 * j.1, by omega⟩ := by
  have hpos := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  dsimp [F1Seg, segBody, segStart, segEnd]
  split_ifs with hj0
  · have hs : segStartNum (3 * j.1) = 1 := by rw [hj0]; rfl
    have he : segEndNum k (3 * j.1) = 11 := by rw [hj0]; rfl
    rw [hs, he]
    congr 1
    · rw [pRight_def, baseAngle_def, perturbEps_def]
      congr 1; norm_num
    · rw [pLeft_def, baseAngle_def, perturbEps_def]
      congr 1; norm_num; field_simp [hden]; ring
  · have hj_ge : 1 ≤ j.1 := by omega
    have hj_lt : j.1 < k - 1 := j.isLt
    have hs : segStartNum (3 * j.1) = 6 * (3 * j.1) := by
      dsimp [segStartNum]; split_ifs <;> omega
    have he : segEndNum k (3 * j.1) = 6 * (3 * j.1) + 12 := by
      dsimp [segEndNum]; split_ifs <;> omega
    rw [hs, he]
    congr 1
    · simpa [show 3 * j.1 + 1 - 1 = 3 * j.1 by omega] using
        (cwPt_div_eq_pBase hk (i := 3 * j.1 + 1)).symm
    · have h1 := (cwPt_div_eq_pBase hk (i := 3 * j.1 + 3)).symm
      rw [show 6 * (3 * j.1 + 3 - 1) = 6 * (3 * j.1) + 12 by omega] at h1
      simpa using h1

private lemma F2Seg_eq_segBody {k : ℕ} (hk : 5 ≤ k) (j : Fin (k - 1)) :
    F2Seg k j = segBody k ⟨3 * j.1 + 1, by omega⟩ := by
  have hpos := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hk1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_lt : j.1 < k - 1 := j.isLt
  dsimp [F2Seg, segBody, segStart, segEnd]
  split_ifs with hj0 hj_mid
  · have hs : segStartNum (3 * j.1 + 1) = 7 := by rw [hj0]; rfl
    have he : segEndNum k (3 * j.1 + 1) = 18 := by
      rw [hj0]; dsimp [segEndNum]; split_ifs <;> omega
    rw [hs, he]
    congr 1
    · rw [pRight_def, baseAngle_def, perturbEps_def]
      congr 1; norm_num; field_simp [hden]; ring
    · simpa using (cwPt_div_eq_pBase hk (i := 4)).symm
  · have hs : segStartNum (3 * j.1 + 1) = 6 * (3 * j.1 + 1) := by
      dsimp [segStartNum]; split_ifs <;> omega
    have he : segEndNum k (3 * j.1 + 1) = 6 * (3 * j.1 + 1) + 12 := by
      dsimp [segEndNum]; split_ifs <;> omega
    rw [hs, he]
    congr 1
    · simpa [show 3 * j.1 + 2 - 1 = 3 * j.1 + 1 by omega] using
        (cwPt_div_eq_pBase hk (i := 3 * j.1 + 2)).symm
    · have h1 := (cwPt_div_eq_pBase hk (i := 3 * j.1 + 4)).symm
      rw [show 6 * (3 * j.1 + 4 - 1) = 6 * (3 * j.1 + 1) + 12 by omega] at h1
      simpa using h1
  · have hjeq : j.1 = k - 2 := by omega
    have hseq : 3 * j.1 + 1 = 3 * (k - 1) - 2 := by omega
    have hs : segStartNum (3 * (k - 1) - 2) = 6 * (3 * (k - 1) - 2) := by
      dsimp [segStartNum]; split_ifs <;> omega
    have he : segEndNum k (3 * (k - 1) - 2) = 6 * (3 * (k - 1)) - 1 := by
      dsimp [segEndNum]; split_ifs <;> omega
    rw [hseq, hs, he]
    congr 1
    · simpa [show 3 * (k - 1) - 1 - 1 = 3 * (k - 1) - 2 by omega] using
        (cwPt_div_eq_pBase hk (i := 3 * (k - 1) - 1)).symm
    · rw [pLeft_def, baseAngle_def, perturbEps_def]
      have hangle : ((6 * (3 * (k - 1)) - 1 : ℕ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) =
          (((1 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) -
            1 / (6 * (3 * (k - 1 : ℕ) : ℝ))) + 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        field_simp [hpos.ne', hden, hk1ne]
        ring
      rw [hangle, cwPt_add_one]

private lemma F3Seg_eq_segBody {k : ℕ} (hk : 5 ≤ k) (j : Fin (k - 1)) :
    F3Seg k j = segBody k ⟨3 * j.1 + 2, by omega⟩ := by
  have hpos := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hk1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_lt : j.1 < k - 1 := j.isLt
  dsimp [F3Seg, segBody, segStart, segEnd]
  split_ifs with hj0 hj_mid
  · have hs : segStartNum (3 * j.1 + 2) = 13 := by rw [hj0]; rfl
    have he : segEndNum k (3 * j.1 + 2) = 24 := by
      rw [hj0]; dsimp [segEndNum]; split_ifs <;> omega
    rw [hs, he]
    congr 1
    · rw [pRight_def, baseAngle_def, perturbEps_def]
      congr 1; norm_num; field_simp [hden]; ring
    · simpa using (cwPt_div_eq_pBase hk (i := 5)).symm
  · have hs : segStartNum (3 * j.1 + 2) = 6 * (3 * j.1 + 2) := by
      dsimp [segStartNum]; split_ifs <;> omega
    have he : segEndNum k (3 * j.1 + 2) = 6 * (3 * j.1 + 2) + 12 := by
      dsimp [segEndNum]; split_ifs <;> omega
    rw [hs, he]
    congr 1
    · simpa [show 3 * j.1 + 3 - 1 = 3 * j.1 + 2 by omega] using
        (cwPt_div_eq_pBase hk (i := 3 * j.1 + 3)).symm
    · have h1 := (cwPt_div_eq_pBase hk (i := 3 * j.1 + 5)).symm
      rw [show 6 * (3 * j.1 + 5 - 1) = 6 * (3 * j.1 + 2) + 12 by omega] at h1
      simpa using h1
  · have hjeq : j.1 = k - 2 := by omega
    have hseq : 3 * j.1 + 2 = 3 * (k - 1) - 1 := by omega
    have hs : segStartNum (3 * (k - 1) - 1) = 6 * (3 * (k - 1) - 1) := by
      dsimp [segStartNum]; split_ifs <;> omega
    have he : segEndNum k (3 * (k - 1) - 1) = 6 * (3 * (k - 1)) + 5 := by
      dsimp [segEndNum]; split_ifs <;> omega
    rw [hseq, hs, he]
    congr 1
    · simpa using (cwPt_div_eq_pBase hk (i := 3 * (k - 1))).symm
    · rw [pLeft_def, baseAngle_def, perturbEps_def]
      have hangle : ((6 * (3 * (k - 1)) + 5 : ℕ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) =
          (((2 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) -
            1 / (6 * (3 * (k - 1 : ℕ) : ℝ))) + 1 := by
        push_cast
        field_simp [hpos.ne', hden, hk1ne]
        ring
      rw [hangle, cwPt_add_one]

/-- `lowerBoundFamily k` equals `Set.range (segBody k)` for `5 ≤ k`. -/
lemma lowerBoundFamily_eq_range_segBody {k : ℕ} (hk : 5 ≤ k) :
    lowerBoundFamily k = Set.range (segBody k) := by
  ext K
  simp only [lowerBoundFamily_def, mem_union, F1, F2, F3, mem_range]
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨⟨3 * j.1, by omega⟩, (F1Seg_eq_segBody hk j).symm⟩
    · exact ⟨⟨3 * j.1 + 1, by omega⟩, (F2Seg_eq_segBody hk j).symm⟩
    · exact ⟨⟨3 * j.1 + 2, by omega⟩, (F3Seg_eq_segBody hk j).symm⟩
  · rintro ⟨s, rfl⟩
    let j : Fin (k - 1) := ⟨s.1 / 3, by omega⟩
    have hrem : s.1 % 3 = 0 ∨ s.1 % 3 = 1 ∨ s.1 % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · left; left
      refine ⟨j, (F1Seg_eq_segBody hk j).trans ?_⟩
      congr 1; apply Fin.ext; dsimp only [j]; omega
    · left; right
      refine ⟨j, (F2Seg_eq_segBody hk j).trans ?_⟩
      congr 1; apply Fin.ext; dsimp only [j]; omega
    · right
      refine ⟨j, (F3Seg_eq_segBody hk j).trans ?_⟩
      congr 1; apply Fin.ext; dsimp only [j]; omega

/-- `lowerBoundFamilySets k` equals `Set.range (segSet k)` for `5 ≤ k`. -/
lemma lowerBoundFamilySets_eq_range_segSet {k : ℕ} (hk : 5 ≤ k) :
    lowerBoundFamilySets k = Set.range (segSet k) := by
  rw [lowerBoundFamilySets_def, lowerBoundFamily_eq_range_segBody hk]
  ext S
  simp [coe_segBody]

/-- Helper lemma `segSet` for the lower-bound circular chord family. -/
lemma segSet_injective {k : ℕ} (hk : 5 ≤ k) : Function.Injective (segSet k) := by
  intro s₁ s₂ hseg
  have hne1 : cwPt (segStart k s₁) ≠ cwPt (segEnd k s₁) := by
    intro heq
    have hlt1 := segStart_lt_segEnd hk s₁
    have hlt2 := segEnd_sub_segStart_lt_half hk s₁
    have := cwPt_injOn_Ico (segStart k s₁) ⟨le_rfl, by linarith⟩ ⟨hlt1.le, by linarith⟩ heq
    linarith
  have hne2 : cwPt (segStart k s₂) ≠ cwPt (segEnd k s₂) := by
    intro heq
    have hlt1 := segStart_lt_segEnd hk s₂
    have hlt2 := segEnd_sub_segStart_lt_half hk s₂
    have := cwPt_injOn_Ico (segStart k s₂) ⟨le_rfl, by linarith⟩ ⟨hlt1.le, by linarith⟩ heq
    linarith
  have hpair : ({cwPt (segStart k s₁), cwPt (segEnd k s₁)} :
      Set (EuclideanSpace ℝ (Fin 2))) =
      {cwPt (segStart k s₂), cwPt (segEnd k s₂)} := by
    rw [← segment_inter_sphere_eq_pair (cwPt_mem_sphere _) (cwPt_mem_sphere _) hne1,
      ← segment_inter_sphere_eq_pair (cwPt_mem_sphere _) (cwPt_mem_sphere _) hne2]
    exact congrArg (fun S ↦ S ∩ Metric.sphere 0 1) hseg
  have hmem : cwPt (segStart k s₁) ∈
      ({cwPt (segStart k s₂), cwPt (segEnd k s₂)} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hpair]
    simp
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with hstart | hswap
  · have h0 : ∀ s : Fin (3 * (k - 1)),
        segStart k s ∈ Ico (segStart k ⟨0, by omega⟩) (segStart k ⟨0, by omega⟩ + 1) := fun s ↦ by
      refine ⟨?_, segStart_lt_zero_add_one hk s⟩
      rcases eq_or_lt_of_le (Nat.zero_le s.1) with h0 | hpos
      · have hs : s = ⟨0, by omega⟩ := Fin.ext h0.symm
        rw [hs]
      · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
    have heq := cwPt_injOn_Ico _ (h0 s₁) (h0 s₂) hstart
    exact (segStart_strictMono hk).injective heq
  · exfalso
    have hmem2 : cwPt (segEnd k s₁) ∈
        ({cwPt (segStart k s₂), cwPt (segEnd k s₂)} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hpair]
      simp
    simp only [mem_insert_iff, mem_singleton_iff] at hmem2
    rcases hmem2 with hswap2 | hend2
    · obtain ⟨n₁, hn₁⟩ := cwPt_eq_iff.mp hswap
      obtain ⟨n₂, hn₂⟩ := cwPt_eq_iff.mp hswap2
      have hpos1 := sub_pos.mpr (segStart_lt_segEnd hk s₁)
      have hpos2 := sub_pos.mpr (segStart_lt_segEnd hk s₂)
      have hlt1 := segEnd_sub_segStart_lt_half hk s₁
      have hlt2 := segEnd_sub_segStart_lt_half hk s₂
      have hsum_pos : (0 : ℝ) < (n₁ - n₂ : ℤ) := by push_cast; linarith
      have hsum_lt : ((n₁ - n₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have h1 : 0 < n₁ - n₂ := by exact_mod_cast hsum_pos
      have h2 : n₁ - n₂ < 1 := by exact_mod_cast hsum_lt
      omega
    · rw [← hswap] at hend2
      exact hne1 hend2.symm

/-- Helper lemma `segBody` for the lower-bound circular chord family. -/
lemma segBody_injective {k : ℕ} (hk : 5 ≤ k) : Function.Injective (segBody k) := by
  intro s₁ s₂ h
  have hset : (segBody k s₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      (segBody k s₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    congrArg SetLike.coe h
  rw [coe_segBody, coe_segBody] at hset
  exact segSet_injective hk hset

/-- For `5 ≤ k`, `lowerBoundFamily k` consists of `3 * (k - 1)` distinct line segments. -/
theorem lowerBoundFamily_card (k : ℕ) (hk : 5 ≤ k) :
    (lowerBoundFamilyFinset k).card = 3 * (k - 1) := by
  classical
  have heq : lowerBoundFamilyFinset k = Finset.univ.image (segBody k) := by
    apply Finset.coe_injective
    rw [coe_lowerBoundFamilyFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      lowerBoundFamily_eq_range_segBody hk]
  rw [heq, Finset.card_image_of_injective _ (segBody_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-! ### 4. Clockwise arc overlap and the index set $I([p, q])$ -/

/-- If two segments in `lowerBoundFamilySets k` are disjoint, their closed clockwise arcs on the
unit circle are disjoint. -/
lemma not_disjoint_segSet_of_cwArc_inter {k : ℕ} (hk : 5 ≤ k)
    {s₁ s₂ : Fin (3 * (k - 1))}
    (hinter : (cwArc (segStart k s₁) (segEnd k s₁) ∩
      cwArc (segStart k s₂) (segEnd k s₂)).Nonempty) :
    ¬ Disjoint (segSet k s₁) (segSet k s₂) := by
  suffices hlt : ∀ {a b : Fin (3 * (k - 1))}, a < b →
      (cwArc (segStart k a) (segEnd k a) ∩ cwArc (segStart k b) (segEnd k b)).Nonempty →
      (segSet k a ∩ segSet k b).Nonempty by
    rw [Set.not_disjoint_iff_nonempty_inter]
    rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
    · exact hlt h12 hinter
    · exact ⟨cwPt (segStart k s₁), left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    · rw [Set.inter_comm]
      rw [Set.inter_comm] at hinter
      exact hlt h21 hinter
  intro a b hab ⟨z, ⟨θ₁, hθ₁, hz₁⟩, ⟨θ₂, hθ₂, hz₂⟩⟩
  have hθeq : cwPt θ₁ = cwPt θ₂ := hz₁.trans hz₂.symm
  obtain ⟨n, hn⟩ := cwPt_eq_iff.mp hθeq
  have ha_lt_b : segStart k a < segStart k b := segStart_strictMono hk hab
  have hea_lt_eb : segEnd k a < segEnd k b := segEnd_strictMono hk hab
  have hda := segEnd_sub_segStart_le hk a
  have hdb := segEnd_sub_segStart_le hk b
  have hk4 : (4 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k - 1)
  have h2m_le : 2 / (3 * (k - 1 : ℕ) : ℝ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hn_gt : (-1 : ℝ) < n := by linarith [hθ₁.2, hθ₂.1]
  have hn_lt : (n : ℝ) < 2 := by
    have hb1 := segStart_lt_zero_add_one hk b
    have ha0 : segStart k ⟨0, by omega⟩ ≤ segStart k a := by
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
      · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
        rw [haeq]
      · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
    linarith [hθ₁.1, hθ₂.2]
  have hn01 : n = 0 ∨ n = 1 := by
    have h1 : -1 < n := by exact_mod_cast hn_gt
    have h2 : n < 2 := by exact_mod_cast hn_lt
    omega
  rcases hn01 with rfl | rfl
  · simp only [Int.cast_zero] at hn
    have hle : segStart k b ≤ segEnd k a := by linarith [hθ₁.2, hθ₂.1]
    rcases eq_or_lt_of_le hle with heq | hstrict
    · refine ⟨cwPt (segEnd k a), right_mem_segment ℝ _ _, ?_⟩
      rw [← heq]
      exact left_mem_segment ℝ _ _
    · exact exists_mem_openSegment_cwPt_inter_of_cyclic ha_lt_b hstrict hea_lt_eb (by linarith)
  · simp only [Int.cast_one] at hn
    have hle : segStart k a + 1 ≤ segEnd k b := by linarith [hθ₁.1, hθ₂.2]
    have hb_lt_a1 : segStart k b < segStart k a + 1 := by
      have hb1 := segStart_lt_zero_add_one hk b
      have ha0 : segStart k ⟨0, by omega⟩ ≤ segStart k a := by
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
        · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
          rw [haeq]
        · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
      linarith
    have heb_lt_ea1 : segEnd k b < segEnd k a + 1 := by
      have hpos := six_mul_denom_pos hk
      dsimp [segEnd]
      rw [div_add_one hpos.ne', div_lt_div_iff_of_pos_right hpos]
      have hb_end := (segEndNum_bounds b).2.2.2
      have ha_st := (segStartNum_bounds a).1
      have ha_end := (segEndNum_bounds a).1
      have hnat : segEndNum k b.1 < segEndNum k a.1 + 6 * (3 * (k - 1)) := by omega
      exact_mod_cast hnat
    rcases eq_or_lt_of_le hle with heq | hstrict
    · refine ⟨cwPt (segStart k a), left_mem_segment ℝ _ _, ?_⟩
      have hpt : cwPt (segStart k a) = cwPt (segEnd k b) := by
        rw [← heq, cwPt_add_one]
      rw [hpt]
      exact right_mem_segment ℝ _ _
    · have hinter' := exists_mem_openSegment_cwPt_inter_of_cyclic
        hb_lt_a1 hstrict heb_lt_ea1 (by linarith)
      rw [cwPt_add_one, cwPt_add_one, Set.inter_comm] at hinter'
      exact hinter'

/-- Converse arc disjointness: if two clockwise arcs of `lowerBoundFamilySets k` are disjoint, then
their chords are disjoint. -/
lemma disjoint_segSet_of_disjoint_cwArc {k : ℕ} (hk : 5 ≤ k)
    {s₁ s₂ : Fin (3 * (k - 1))}
    (hdisj : Disjoint (cwArc (segStart k s₁) (segEnd k s₁))
      (cwArc (segStart k s₂) (segEnd k s₂))) :
    Disjoint (segSet k s₁) (segSet k s₂) := by
  have hs1_ne : s₁ ≠ s₂ := fun h ↦ by
    subst h
    exact Set.disjoint_left.mp hdisj
      (left_mem_cwArc (segStart_lt_segEnd hk s₁).le)
      (left_mem_cwArc (segStart_lt_segEnd hk s₁).le)
  suffices hlt : ∀ {a b : Fin (3 * (k - 1))}, a < b →
      Disjoint (cwArc (segStart k a) (segEnd k a)) (cwArc (segStart k b) (segEnd k b)) →
      Disjoint (segSet k a) (segSet k b) by
    rcases lt_or_gt_of_ne hs1_ne with h12 | h21
    · exact hlt h12 hdisj
    · exact (hlt h21 hdisj.symm).symm
  intro a b hab hdisj'
  have h1 : segEnd k a < segStart k b := by
    by_contra hge
    push Not at hge
    have hmem : cwPt (segStart k b) ∈ cwArc (segStart k a) (segEnd k a) :=
      ⟨segStart k b, ⟨(segStart_strictMono hk hab).le, hge⟩, rfl⟩
    exact Set.disjoint_left.mp hdisj' hmem (left_mem_cwArc (segStart_lt_segEnd hk b).le)
  have h2 : segEnd k b < segStart k a + 1 := by
    by_contra hge
    push Not at hge
    have ha0 : segStart k ⟨0, by omega⟩ ≤ segStart k a := by
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
      · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
        rw [haeq]
      · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
    have hb1 := segStart_lt_zero_add_one hk b
    have hmem_b : cwPt (segStart k a + 1) ∈ cwArc (segStart k b) (segEnd k b) :=
      ⟨segStart k a + 1, ⟨by linarith, hge⟩, rfl⟩
    rw [cwPt_add_one] at hmem_b
    exact Set.disjoint_left.mp hdisj' (left_mem_cwArc (segStart_lt_segEnd hk a).le) hmem_b
  have hcyc := disjoint_segment_of_cyclic
    (α₁ := -segEnd k b) (β₁ := -segStart k b) (α₂ := -segEnd k a) (β₂ := -segStart k a)
    (by linarith [segStart_lt_segEnd hk b]) (by linarith)
    (by linarith [segStart_lt_segEnd hk a]) (by linarith)
  simpa [segSet, cwPt_def, segment_symm] using hcyc.symm

/-- The index set `I(A)` of indices `1 ≤ i ≤ 3(k - 1)` for which `p_i ∈ A`, or (`i ≤ 3` and
`p_i^ℓ ∈ A` or `p_i^r ∈ A`). -/
noncomputable def arcIndexSet (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin 2))) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (3 * (k - 1))).filter fun i ↦
    pBase k i ∈ A ∨ (i ≤ 3 ∧ (pLeft k i ∈ A ∨ pRight k i ∈ A))

/-- Concrete evaluation `I(arc[p_2^r, p_4]) = {2, 3, 4}` for `5 ≤ k`. -/
lemma arcIndexSet_F2_zero {k : ℕ} (hk : 5 ≤ k) :
    arcIndexSet k (cwArc (baseAngle k 2 + perturbEps k) (baseAngle k 4)) = {2, 3, 4} := by
  classical
  have hpos := six_mul_denom_pos hk
  have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hk1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem_iff : ∀ num : ℤ,
      cwPt ((num : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) ∈
        cwArc (baseAngle k 2 + perturbEps k) (baseAngle k 4) ↔
      ∃ n : ℤ, 7 ≤ num + 6 * (3 * (k - 1 : ℕ)) * n ∧ num + 6 * (3 * (k - 1 : ℕ)) * n ≤ 18 := by
    intro num
    have ha : baseAngle k 2 + perturbEps k = 7 / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
      rw [baseAngle_def, perturbEps_def]; norm_num; field_simp [hden]; ring
    have hb : baseAngle k 4 = 18 / (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
      rw [baseAngle_def]; norm_num; field_simp [hden]; ring
    rw [ha, hb, cwArc_def]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, hθ⟩
      obtain ⟨n, hn⟩ := cwPt_eq_iff.mp hθ.symm
      have hθeq : θ = ((num + 6 * (3 * (k - 1 : ℕ)) * n : ℤ) : ℝ) /
          (6 * (3 * (k - 1 : ℕ) : ℝ)) := by
        have hθ' : θ = (num : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) + (n : ℝ) := by linarith
        rw [hθ']
        push_cast
        field_simp [hpos.ne', hk1ne]
      refine ⟨n, ?_, ?_⟩
      · rw [hθeq, div_le_div_iff_of_pos_right hpos] at h1
        exact_mod_cast h1
      · rw [hθeq, div_le_div_iff_of_pos_right hpos] at h2
        exact_mod_cast h2
    · rintro ⟨n, h1, h2⟩
      refine ⟨((num + 6 * (3 * (k - 1 : ℕ)) * n : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)),
        ⟨?_, ?_⟩, ?_⟩
      · rw [div_le_div_iff_of_pos_right hpos]; exact_mod_cast h1
      · rw [div_le_div_iff_of_pos_right hpos]; exact_mod_cast h2
      · rw [show ((num + 6 * (3 * (k - 1 : ℕ)) * n : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) =
            (num : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ)) + n by
              push_cast; field_simp [hpos.ne', hk1ne],
          cwPt_add_int]
  have hno_int : ∀ num : ℤ, -1 ≤ num → num ≤ 6 * (3 * (k - 1 : ℕ)) - 6 →
      ((∃ n : ℤ, 7 ≤ num + 6 * (3 * (k - 1 : ℕ)) * n ∧
        num + 6 * (3 * (k - 1 : ℕ)) * n ≤ 18) ↔ 7 ≤ num ∧ num ≤ 18) := by
    intro num hlo hhi
    have hM : (72 : ℤ) ≤ 6 * (3 * (k - 1 : ℕ)) := by omega
    constructor
    · rintro ⟨n, h1, h2⟩
      have hn0 : n = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hn0; omega
    · exact fun ⟨h1, h2⟩ ↦ ⟨0, by omega, by omega⟩
  ext i
  simp only [arcIndexSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hi1, him⟩, hmem⟩
    have hbase : pBase k i =
        cwPt (((6 * ((i : ℤ) - 1) : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) := by
      rw [pBase_def, baseAngle_def]
      congr 1
      rw [Nat.cast_sub hi1]
      push_cast; field_simp [hden]
    rcases hmem with hb | ⟨hi3, hl | hr⟩
    · rw [hbase, hmem_iff, hno_int _ (by omega) (by omega)] at hb
      omega
    · have hleft : pLeft k i =
          cwPt (((6 * ((i : ℤ) - 1) - 1 : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) := by
        rw [pLeft_def, baseAngle_def, perturbEps_def]
        congr 1
        rw [Nat.cast_sub hi1]
        push_cast; field_simp [hpos.ne', hden]
      rw [hleft, hmem_iff, hno_int _ (by omega) (by omega)] at hl
      omega
    · have hright : pRight k i =
          cwPt (((6 * ((i : ℤ) - 1) + 1 : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) := by
        rw [pRight_def, baseAngle_def, perturbEps_def]
        congr 1
        rw [Nat.cast_sub hi1]
        push_cast; field_simp [hpos.ne', hden]
      rw [hright, hmem_iff, hno_int _ (by omega) (by omega)] at hr
      omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, Or.inr ?_⟩⟩
      exact left_mem_cwArc (by
        rw [baseAngle_def, baseAngle_def, perturbEps_def]
        rw [show ((2 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) +
              1 / (6 * (3 * (k - 1 : ℕ) : ℝ)) = 7 / (6 * (3 * (k - 1 : ℕ) : ℝ)) by
              norm_num; field_simp [hden]; ring,
          show ((4 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) =
              18 / (6 * (3 * (k - 1 : ℕ) : ℝ)) by norm_num; field_simp [hden]; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le)
    · refine ⟨⟨by omega, by omega⟩, Or.inl ?_⟩
      have hbase3 : pBase k 3 =
          cwPt (((12 : ℤ) : ℝ) / (6 * (3 * (k - 1 : ℕ) : ℝ))) := by
        rw [pBase_def, baseAngle_def]; congr 1; norm_num; field_simp [hden]; ring
      rw [hbase3, hmem_iff]
      exact ⟨0, by omega, by omega⟩
    · refine ⟨⟨by omega, by omega⟩, Or.inl ?_⟩
      exact right_mem_cwArc (by
        rw [baseAngle_def, baseAngle_def, perturbEps_def]
        rw [show ((2 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) +
              1 / (6 * (3 * (k - 1 : ℕ) : ℝ)) = 7 / (6 * (3 * (k - 1 : ℕ) : ℝ)) by
              norm_num; field_simp [hden]; ring,
          show ((4 - 1 : ℕ) : ℝ) / (3 * (k - 1 : ℕ) : ℝ) =
              18 / (6 * (3 * (k - 1 : ℕ) : ℝ)) by norm_num; field_simp [hden]; ring]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le)

/-- If two segments `segSet k s₁` and `segSet k s₂` in `lowerBoundFamilySets k` intersect, then
their clockwise arc index sets `I(F₁)` and `I(F₂)` have nonempty intersection. -/
theorem arcIndexSet_inter_nonempty_of_not_disjoint {k : ℕ} (hk : 5 ≤ k)
    {s₁ s₂ : Fin (3 * (k - 1))} (hinter : ¬ Disjoint (segSet k s₁) (segSet k s₂)) :
    (arcIndexSet k (cwArc (segStart k s₁) (segEnd k s₁)) ∩
      arcIndexSet k (cwArc (segStart k s₂) (segEnd k s₂))).Nonempty := by
  classical
  have harc_inter : ¬ Disjoint (cwArc (segStart k s₁) (segEnd k s₁))
      (cwArc (segStart k s₂) (segEnd k s₂)) :=
    fun hd ↦ hinter (disjoint_segSet_of_disjoint_cwArc hk hd)
  have hstart_idx : ∀ s : Fin (3 * (k - 1)),
      ∃ i, ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
        cwPt (segStart k s) ∈ A → i ∈ arcIndexSet k A := by
    intro s
    have hpos := six_mul_denom_pos hk
    have hden : (3 * (k - 1 : ℕ) : ℝ) ≠ 0 := by linarith
    by_cases hs0 : s.1 = 0
    · refine ⟨1, fun A hA ↦ ?_⟩
      simp only [arcIndexSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, Or.inr ?_⟩⟩
      have hpt : pRight k 1 = cwPt (segStart k s) := by
        rw [pRight_def, baseAngle_def, perturbEps_def]
        dsimp [segStart, segStartNum]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
        congr 1; norm_num
      rwa [hpt]
    · by_cases hs1 : s.1 = 1
      · refine ⟨2, fun A hA ↦ ?_⟩
        simp only [arcIndexSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, Or.inr ?_⟩⟩
        have hpt : pRight k 2 = cwPt (segStart k s) := by
          rw [pRight_def, baseAngle_def, perturbEps_def]
          dsimp [segStart, segStartNum]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
            ite_eq_left_iff.mpr fun h ↦ absurd hs1 h]
          congr 1; norm_num; field_simp [hden]; ring
        rwa [hpt]
      · by_cases hs2 : s.1 = 2
        · refine ⟨3, fun A hA ↦ ?_⟩
          simp only [arcIndexSet, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, Or.inr ?_⟩⟩
          have hpt : pRight k 3 = cwPt (segStart k s) := by
            rw [pRight_def, baseAngle_def, perturbEps_def]
            dsimp [segStart, segStartNum]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hs1,
              ite_eq_left_iff.mpr fun h ↦ absurd hs2 h]
            congr 1; norm_num; field_simp [hden]; ring
          rwa [hpt]
        · refine ⟨s.1 + 1, fun A hA ↦ ?_⟩
          simp only [arcIndexSet, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, Or.inl ?_⟩
          have hpt : pBase k (s.1 + 1) = cwPt (segStart k s) := by
            have hsnum : segStartNum s.1 = 6 * s.1 := by
              dsimp [segStartNum]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0,
                ite_eq_right_iff.mpr fun h ↦ absurd h hs1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hs2]
            dsimp [segStart]
            rw [hsnum]
            exact (cwPt_div_eq_pBase hk (i := s.1 + 1)).symm
          rwa [hpt]
  suffices hend_mem : cwPt (segStart k s₁) ∈ cwArc (segStart k s₂) (segEnd k s₂) ∨
      cwPt (segStart k s₂) ∈ cwArc (segStart k s₁) (segEnd k s₁) by
    rcases hend_mem with h1 | h2
    · obtain ⟨i, hi⟩ := hstart_idx s₁
      exact ⟨i, Finset.mem_inter.mpr
        ⟨hi _ (left_mem_cwArc (segStart_lt_segEnd hk s₁).le), hi _ h1⟩⟩
    · obtain ⟨i, hi⟩ := hstart_idx s₂
      exact ⟨i, Finset.mem_inter.mpr
        ⟨hi _ h2, hi _ (left_mem_cwArc (segStart_lt_segEnd hk s₂).le)⟩⟩
  rw [Set.not_disjoint_iff] at harc_inter
  obtain ⟨z, ⟨θ₁, hθ₁, hz₁⟩, ⟨θ₂, hθ₂, hz₂⟩⟩ := harc_inter
  have hθeq : cwPt θ₁ = cwPt θ₂ := hz₁.trans hz₂.symm
  rcases eq_or_ne s₁ s₂ with rfl | hne
  · left; exact left_mem_cwArc (segStart_lt_segEnd hk s₁).le
  · suffices hord : ∀ {a b : Fin (3 * (k - 1))}, a < b →
        ∀ {φ₁ φ₂ : ℝ}, φ₁ ∈ Icc (segStart k a) (segEnd k a) →
          φ₂ ∈ Icc (segStart k b) (segEnd k b) → cwPt φ₁ = cwPt φ₂ →
          cwPt (segStart k a) ∈ cwArc (segStart k b) (segEnd k b) ∨
            cwPt (segStart k b) ∈ cwArc (segStart k a) (segEnd k a) by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · exact hord h12 hθ₁ hθ₂ hθeq
      · exact (hord h21 hθ₂ hθ₁ hθeq.symm).symm
    intro a b hab φ₁ φ₂ hφ₁ hφ₂ hφeq
    obtain ⟨n, hn⟩ := cwPt_eq_iff.mp hφeq
    have hda := segEnd_sub_segStart_lt_half hk a
    have hdb := segEnd_sub_segStart_lt_half hk b
    have hab_st := segStart_strictMono hk hab
    have hn_gt : (-1 : ℝ) < n := by linarith [hφ₁.2, hφ₂.1]
    have hn_lt : (n : ℝ) < 2 := by
      have hb1 := segStart_lt_zero_add_one hk b
      have ha0 : segStart k ⟨0, by omega⟩ ≤ segStart k a := by
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
        · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
          rw [haeq]
        · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
      linarith [hφ₁.1, hφ₂.2]
    have hn01 : n = 0 ∨ n = 1 := by
      have h1 : -1 < n := by exact_mod_cast hn_gt
      have h2 : n < 2 := by exact_mod_cast hn_lt
      omega
    rcases hn01 with rfl | rfl
    · right
      simp only [Int.cast_zero] at hn
      exact ⟨segStart k b, ⟨hab_st.le, by linarith [hφ₁.2, hφ₂.1]⟩, rfl⟩
    · left
      simp only [Int.cast_one] at hn
      have ha0 : segStart k ⟨0, by omega⟩ ≤ segStart k a := by
        rcases eq_or_lt_of_le (Nat.zero_le a.1) with h0 | hpos
        · have haeq : a = ⟨0, by omega⟩ := Fin.ext h0.symm
          rw [haeq]
        · exact (segStart_strictMono hk (Fin.mk_lt_mk.mpr hpos)).le
      have hb1 := segStart_lt_zero_add_one hk b
      exact ⟨segStart k a + 1, ⟨by linarith, by linarith [hφ₁.1, hφ₂.2]⟩, cwPt_add_one _⟩


end Papers.arxiv_2204_10490
