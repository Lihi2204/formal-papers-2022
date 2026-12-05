module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryant Rosado Silva, Rodney Josué Biezuner,
   "Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$",
   arXiv:2201.06369v1, https://arxiv.org/abs/2201.06369v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.Compacts

/-!
# Hyperspace of Nonempty Compact Subsets and the Hausdorff Metric

Lean 4 formalization of Section 1 of Bryant Rosado Silva and Rodney Josué Biezuner,
*Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$* (`arXiv:2201.06369v1`),
developing the point-to-set distance, directed Hausdorff distance, the Hausdorff metric on
`TopologicalSpace.NonemptyCompacts X`, and the planar Euclidean examples on segments and
rectangular curves.

## Main declarations

- `Papers.arxiv_2201_06369.pointSetDist`: distance $d(x, B) = \inf_{b \in B} d(x, b)$ from a
  point `x : X` to a nonempty compact set `B : NonemptyCompacts X`, together with
  `pointSetDist_def`, `pointSetDist_eq_infDist`, `pointSetDist_nonneg`, `pointSetDist_le_dist`,
  `le_pointSetDist`, and `exists_mem_pointSetDist_eq_dist`.
- `Papers.arxiv_2201_06369.directedHausdorffDist`: directed Hausdorff distance
  $\overline{d}(A, B) = \sup_{a \in A} d(a, B)$ between nonempty compact sets, together with
  `directedHausdorffDist_def`, `directedHausdorffDist_nonneg`, `directedHausdorffDist_le_iff`,
  `pointSetDist_le_directedHausdorffDist`, `exists_mem_directedHausdorffDist_eq_dist`, and
  `directedHausdorffDist_triangle`.
- `Papers.arxiv_2201_06369.hausdorffMetric`: Hausdorff metric
  $h(A, B) = \max\{\overline{d}(A, B), \overline{d}(B, A)\}$ on `NonemptyCompacts X`, together
  with `hausdorffMetric_def`, `hausdorffMetric_eq_hausdorffDist`, `hausdorffMetric_eq_dist`, and
  the metric axioms `hausdorffMetric_nonneg`, `hausdorffMetric_eq_zero_iff`,
  `hausdorffMetric_comm`, and `hausdorffMetric_triangle`.
- `Papers.arxiv_2201_06369.segmentExA`, `Papers.arxiv_2201_06369.segmentExB`: planar line
  segments $[0, 1] \times \{0\}$ and $[0, 2] \times \{1\}$ in `EuclideanSpace ℝ (Fin 2)` with
  exact directed distances `directedHausdorffDist_segmentExA_segmentExB`,
  `directedHausdorffDist_segmentExB_segmentExA`, and asymmetry witness
  `directedHausdorffDist_segmentEx_ne`.
- `Papers.arxiv_2201_06369.rectCurveExA`, `Papers.arxiv_2201_06369.rectCurveExB`: planar
  rectangular boundary curves $\partial([1, 4] \times [1, 3])$ and $\partial([0, 7] \times [0, 5])$
  in `EuclideanSpace ℝ (Fin 2)` with exact directed and Hausdorff distance evaluations
  `directedHausdorffDist_rectCurveExA_rectCurveExB`,
  `directedHausdorffDist_rectCurveExB_rectCurveExA`, and
  `hausdorffMetric_rectCurveExA_rectCurveExB`.

## Source correspondence

- `main.tex` Section 1 ($\mathcal{H}(X)$ and Hausdorff Metric, lines 74–322):
  - Definition 1.0.1 (lines 78–83): `pointSetDist` and its API (`pointSetDist_def`,
    `pointSetDist_eq_infDist`, `pointSetDist_nonneg`, `pointSetDist_le_dist`, `le_pointSetDist`,
    `exists_mem_pointSetDist_eq_dist`).
  - Definition 1.0.2 (lines 87–92): `directedHausdorffDist` and its API
    (`directedHausdorffDist_def`, `directedHausdorffDist_nonneg`, `directedHausdorffDist_le_iff`,
    `pointSetDist_le_directedHausdorffDist`, `exists_mem_directedHausdorffDist_eq_dist`,
    `directedHausdorffDist_triangle`).
  - Example 1.0.4 (lines 100–173): `segmentExA`, `segmentExB`,
    `directedHausdorffDist_segmentExA_segmentExB`, `directedHausdorffDist_segmentExB_segmentExA`,
    `directedHausdorffDist_segmentEx_ne`.
  - Proposition 1.0.5 (lines 177–216): `hausdorffMetric`, `hausdorffMetric_def`,
    `hausdorffMetric_eq_hausdorffDist`, `hausdorffMetric_eq_dist`, `hausdorffMetric_nonneg`,
    `hausdorffMetric_eq_zero_iff`, `hausdorffMetric_comm`, `hausdorffMetric_triangle`.
  - Example 1.0.6 (lines 222–317): `rectCurveExA`, `rectCurveExB`,
    `directedHausdorffDist_rectCurveExA_rectCurveExB`,
    `directedHausdorffDist_rectCurveExB_rectCurveExA`,
    `hausdorffMetric_rectCurveExA_rectCurveExB`.
-/

@[expose] public section

open Set TopologicalSpace

namespace Papers.arxiv_2201_06369

/-! ### Point-to-Set Distance -/

section PointSetDist

variable {X : Type*} [MetricSpace X]

/-- The distance from a point `x : X` to a nonempty compact subset `B : NonemptyCompacts X`,
defined as the infimum `sInf (dist x '' (B : Set X))`. -/
noncomputable def pointSetDist (x : X) (B : NonemptyCompacts X) : ℝ :=
  sInf (dist x '' (B : Set X))

/-- Unfolding identity for `pointSetDist`. -/
theorem pointSetDist_def (x : X) (B : NonemptyCompacts X) :
    pointSetDist x B = sInf (dist x '' (B : Set X)) :=
  rfl

/-- Compatibility between `pointSetDist` and Mathlib's `Metric.infDist`. -/
@[simp, grind =]
theorem pointSetDist_eq_infDist (x : X) (B : NonemptyCompacts X) :
    pointSetDist x B = Metric.infDist x (B : Set X) := by
  have hGLB := Metric.isGLB_infDist B.nonempty (x := x)
  rw [pointSetDist_def]
  exact hGLB.csInf_eq (B.nonempty.image _)

/-- The point-to-set distance `pointSetDist x B` is nonnegative. -/
theorem pointSetDist_nonneg (x : X) (B : NonemptyCompacts X) : 0 ≤ pointSetDist x B := by
  rw [pointSetDist_eq_infDist]
  exact Metric.infDist_nonneg

/-- For every `b ∈ B`, `pointSetDist x B ≤ dist x b`. -/
theorem pointSetDist_le_dist {x b : X} {B : NonemptyCompacts X} (hb : b ∈ B) :
    pointSetDist x B ≤ dist x b := by
  rw [pointSetDist_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hb

/-- Lower-bound characterization: `r ≤ pointSetDist x B` if and only if `r ≤ dist x b` for all
`b ∈ B`. -/
theorem le_pointSetDist {r : ℝ} {x : X} {B : NonemptyCompacts X} :
    r ≤ pointSetDist x B ↔ ∀ b ∈ B, r ≤ dist x b := by
  rw [pointSetDist_eq_infDist]
  exact Metric.le_infDist B.nonempty

/-- Compactness attainment for `pointSetDist`: there exists `b ∈ B` realizing
`pointSetDist x B = dist x b`. -/
theorem exists_mem_pointSetDist_eq_dist (x : X) (B : NonemptyCompacts X) :
    ∃ b ∈ B, pointSetDist x B = dist x b := by
  rw [pointSetDist_eq_infDist]
  exact B.isCompact.exists_infDist_eq_dist B.nonempty x

end PointSetDist

/-! ### Directed Hausdorff Distance -/

section DirectedHausdorffDist

variable {X : Type*} [MetricSpace X]

/-- The directed Hausdorff distance from `A` to `B` in `NonemptyCompacts X`, defined as
`sSup ((fun a ↦ pointSetDist a B) '' (A : Set X))`. -/
noncomputable def directedHausdorffDist (A B : NonemptyCompacts X) : ℝ :=
  sSup ((fun a ↦ pointSetDist a B) '' (A : Set X))

/-- Unfolding identity for `directedHausdorffDist`. -/
theorem directedHausdorffDist_def (A B : NonemptyCompacts X) :
    directedHausdorffDist A B = sSup ((fun a ↦ pointSetDist a B) '' (A : Set X)) :=
  rfl

private lemma continuous_pointSetDist (B : NonemptyCompacts X) :
    Continuous fun a : X ↦ pointSetDist a B := by
  have hfun : (fun a : X ↦ pointSetDist a B) = fun a : X ↦ Metric.infDist a (B : Set X) :=
    funext fun a ↦ pointSetDist_eq_infDist a B
  rw [hfun]
  exact Metric.continuous_infDist_pt (B : Set X)

private lemma bddAbove_image_pointSetDist (A B : NonemptyCompacts X) :
    BddAbove ((fun a ↦ pointSetDist a B) '' (A : Set X)) :=
  (A.isCompact.image (continuous_pointSetDist B)).bddAbove

/-- The directed Hausdorff distance `directedHausdorffDist A B` is nonnegative. -/
theorem directedHausdorffDist_nonneg (A B : NonemptyCompacts X) :
    0 ≤ directedHausdorffDist A B := by
  rw [directedHausdorffDist_def]
  exact Real.sSup_nonneg fun _ ⟨a, _, ha⟩ ↦ ha ▸ pointSetDist_nonneg a B

/-- For every `a ∈ A`, `pointSetDist a B ≤ directedHausdorffDist A B`. -/
theorem pointSetDist_le_directedHausdorffDist {a : X} {A B : NonemptyCompacts X} (ha : a ∈ A) :
    pointSetDist a B ≤ directedHausdorffDist A B :=
  le_csSup (bddAbove_image_pointSetDist A B) ⟨a, ha, rfl⟩

/-- Upper-bound characterization: `directedHausdorffDist A B ≤ r` if and only if
`pointSetDist a B ≤ r` for all `a ∈ A`. -/
theorem directedHausdorffDist_le_iff {A B : NonemptyCompacts X} {r : ℝ} :
    directedHausdorffDist A B ≤ r ↔ ∀ a ∈ A, pointSetDist a B ≤ r := by
  rw [directedHausdorffDist_def,
    csSup_le_iff (bddAbove_image_pointSetDist A B) (A.nonempty.image _)]
  simp only [mem_image, SetLike.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Joint compactness attainment: there exist `x ∈ A` and `y ∈ B` such that
`directedHausdorffDist A B = dist x y`. -/
theorem exists_mem_directedHausdorffDist_eq_dist (A B : NonemptyCompacts X) :
    ∃ x ∈ A, ∃ y ∈ B, directedHausdorffDist A B = dist x y := by
  obtain ⟨x, hxA, hmax⟩ :=
    A.isCompact.exists_isMaxOn A.nonempty (continuous_pointSetDist B).continuousOn
  have hdx : pointSetDist x B = directedHausdorffDist A B :=
    le_antisymm (pointSetDist_le_directedHausdorffDist hxA)
      (directedHausdorffDist_le_iff.mpr fun a ha ↦ hmax ha)
  obtain ⟨y, hyB, hxy⟩ := exists_mem_pointSetDist_eq_dist x B
  exact ⟨x, hxA, y, hyB, hdx.symm.trans hxy⟩

/-- Triangle inequality for `directedHausdorffDist` on `NonemptyCompacts X`. -/
theorem directedHausdorffDist_triangle (A B C : NonemptyCompacts X) :
    directedHausdorffDist A B ≤ directedHausdorffDist A C + directedHausdorffDist C B := by
  rw [directedHausdorffDist_le_iff]
  intro a ha
  obtain ⟨c, hcC, hac⟩ := exists_mem_pointSetDist_eq_dist a C
  obtain ⟨b, hbB, hcb⟩ := exists_mem_pointSetDist_eq_dist c B
  calc
    pointSetDist a B ≤ dist a b := pointSetDist_le_dist hbB
    _ ≤ dist a c + dist c b := dist_triangle a c b
    _ = pointSetDist a C + pointSetDist c B := by rw [hac, hcb]
    _ ≤ directedHausdorffDist A C + directedHausdorffDist C B :=
      add_le_add (pointSetDist_le_directedHausdorffDist ha)
        (pointSetDist_le_directedHausdorffDist hcC)

end DirectedHausdorffDist

/-! ### The Hausdorff Metric on `NonemptyCompacts X` -/

section HausdorffMetric

variable {X : Type*} [MetricSpace X]

/-- The Hausdorff metric `h(A, B) = max (directedHausdorffDist A B) (directedHausdorffDist B A)`
on the hyperspace `TopologicalSpace.NonemptyCompacts X`. -/
noncomputable def hausdorffMetric (A B : NonemptyCompacts X) : ℝ :=
  max (directedHausdorffDist A B) (directedHausdorffDist B A)

/-- Unfolding identity for `hausdorffMetric`. -/
theorem hausdorffMetric_def (A B : NonemptyCompacts X) :
    hausdorffMetric A B = max (directedHausdorffDist A B) (directedHausdorffDist B A) :=
  rfl

/-- `hausdorffMetric` coincides with Mathlib's `Metric.hausdorffDist` on the carrier sets. -/
theorem hausdorffMetric_eq_hausdorffDist (A B : NonemptyCompacts X) :
    hausdorffMetric A B = Metric.hausdorffDist (A : Set X) (B : Set X) := by
  have hfin : Metric.hausdorffEDist (A : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  have hfin' : Metric.hausdorffEDist (B : Set X) (A : Set X) ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  refine le_antisymm ?_ ?_
  · rw [hausdorffMetric_def]
    refine max_le ?_ ?_
    · rw [directedHausdorffDist_le_iff]
      intro a ha
      rw [pointSetDist_eq_infDist]
      exact Metric.infDist_le_hausdorffDist_of_mem ha hfin
    · rw [directedHausdorffDist_le_iff, Metric.hausdorffDist_comm]
      intro b hb
      rw [pointSetDist_eq_infDist]
      exact Metric.infDist_le_hausdorffDist_of_mem hb hfin'
  · refine Metric.hausdorffDist_le_of_infDist
      (le_max_of_le_left (directedHausdorffDist_nonneg A B)) ?_ ?_
    · intro a ha
      rw [← pointSetDist_eq_infDist]
      exact (pointSetDist_le_directedHausdorffDist ha).trans (le_max_left _ _)
    · intro b hb
      rw [← pointSetDist_eq_infDist]
      exact (pointSetDist_le_directedHausdorffDist hb).trans (le_max_right _ _)

/-- `hausdorffMetric` coincides with the canonical `dist` on `NonemptyCompacts X`. -/
@[simp, grind =]
theorem hausdorffMetric_eq_dist (A B : NonemptyCompacts X) :
    hausdorffMetric A B = dist A B := by
  rw [hausdorffMetric_eq_hausdorffDist, NonemptyCompacts.dist_eq]

/-- Nonnegativity of the Hausdorff metric. -/
theorem hausdorffMetric_nonneg (A B : NonemptyCompacts X) : 0 ≤ hausdorffMetric A B :=
  le_max_of_le_left (directedHausdorffDist_nonneg A B)

/-- Point separation for `hausdorffMetric`: `hausdorffMetric A B = 0` if and only if `A = B`. -/
theorem hausdorffMetric_eq_zero_iff (A B : NonemptyCompacts X) :
    hausdorffMetric A B = 0 ↔ A = B := by
  rw [hausdorffMetric_eq_dist, dist_eq_zero]

/-- Symmetry of the Hausdorff metric. -/
theorem hausdorffMetric_comm (A B : NonemptyCompacts X) :
    hausdorffMetric A B = hausdorffMetric B A :=
  max_comm _ _

/-- Triangle inequality for the Hausdorff metric. -/
theorem hausdorffMetric_triangle (A B C : NonemptyCompacts X) :
    hausdorffMetric A B ≤ hausdorffMetric A C + hausdorffMetric C B := by
  rw [hausdorffMetric_def, hausdorffMetric_def, hausdorffMetric_def]
  have h1 : directedHausdorffDist A B ≤
      max (directedHausdorffDist A C) (directedHausdorffDist C A) +
        max (directedHausdorffDist C B) (directedHausdorffDist B C) :=
    (directedHausdorffDist_triangle A B C).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  have h2 : directedHausdorffDist B A ≤
      max (directedHausdorffDist A C) (directedHausdorffDist C A) +
        max (directedHausdorffDist C B) (directedHausdorffDist B C) := by
    refine (directedHausdorffDist_triangle B A C).trans ?_
    rw [add_comm]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  exact max_le h1 h2

end HausdorffMetric

/-! ### Planar Segment Example and Rectangular Curve Example -/

section Examples

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x :=
  rfl

@[simp]
private lemma pt2_one (x y : ℝ) : pt2 x y 1 = y :=
  rfl

private lemma dist_sq_plane (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_plane (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← dist_sq_plane, Real.sqrt_sq dist_nonneg]

private lemma pt2_plane (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

private lemma continuous_pt2_pair : Continuous (fun z : ℝ × ℝ ↦ pt2 z.1 z.2) := by
  change Continuous (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2])
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private noncomputable def planeRect (x₁ x₂ y₁ y₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun z : ℝ × ℝ ↦ pt2 z.1 z.2) '' (Icc x₁ x₂ ×ˢ Icc y₁ y₂)

private lemma mem_planeRect_iff {x₁ x₂ y₁ y₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planeRect x₁ x₂ y₁ y₂ ↔ p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂ := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(p 0, p 1), ⟨hx, hy⟩, pt2_plane p⟩

private lemma isCompact_planeRect (x₁ x₂ y₁ y₂ : ℝ) : IsCompact (planeRect x₁ x₂ y₁ y₂) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_pt2_pair

/-- The horizontal segment $[0, 1] \times \{0\}$ in $\mathbb{R}^2$ as a `NonemptyCompacts`. -/
noncomputable def segmentExA : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  { carrier :=
      (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2]) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 0)
    isCompact' := by
      change IsCompact (planeRect 0 1 0 0)
      exact isCompact_planeRect 0 1 0 0
    nonempty' := by
      refine ⟨pt2 0 0, ?_⟩
      change pt2 0 0 ∈ planeRect 0 1 0 0
      exact mem_planeRect_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, le_rfl⟩⟩ }

/-- The horizontal segment $[0, 2] \times \{1\}$ in $\mathbb{R}^2$ as a `NonemptyCompacts`. -/
noncomputable def segmentExB : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  { carrier :=
      (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2]) '' (Icc (0 : ℝ) 2 ×ˢ Icc (1 : ℝ) 1)
    isCompact' := by
      change IsCompact (planeRect 0 2 1 1)
      exact isCompact_planeRect 0 2 1 1
    nonempty' := by
      refine ⟨pt2 0 1, ?_⟩
      change pt2 0 1 ∈ planeRect 0 2 1 1
      exact mem_planeRect_iff.mpr ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, le_rfl⟩⟩ }

private lemma mem_segmentExA_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ segmentExA ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 = 0 := by
  change p ∈ planeRect 0 1 0 0 ↔ _
  rw [mem_planeRect_iff, Icc_self, mem_singleton_iff]

private lemma mem_segmentExB_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ segmentExB ↔ p 0 ∈ Icc (0 : ℝ) 2 ∧ p 1 = 1 := by
  change p ∈ planeRect 0 2 1 1 ↔ _
  rw [mem_planeRect_iff, Icc_self, mem_singleton_iff]

/-- Exact directed Hausdorff distance from `[0, 1] × {0}` to `[0, 2] × {1}` in $\mathbb{R}^2$. -/
theorem directedHausdorffDist_segmentExA_segmentExB :
    directedHausdorffDist segmentExA segmentExB = 1 := by
  refine le_antisymm ?_ ?_
  · rw [directedHausdorffDist_le_iff]
    intro a ha
    rw [mem_segmentExA_iff] at ha
    have hb : pt2 (a 0) 1 ∈ segmentExB :=
      mem_segmentExB_iff.mpr ⟨⟨ha.1.1, ha.1.2.trans (by norm_num)⟩, rfl⟩
    refine (pointSetDist_le_dist hb).trans_eq ?_
    rw [dist_plane]
    simp [ha.2]
  · have ha0 : pt2 0 0 ∈ segmentExA :=
      mem_segmentExA_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have hge : (1 : ℝ) ≤ pointSetDist (pt2 0 0) segmentExB := by
      rw [le_pointSetDist]
      intro b hb
      rw [mem_segmentExB_iff] at hb
      rw [dist_plane, pt2_zero, pt2_one, hb.2]
      have hsq : (1 : ℝ) ≤ (0 - b 0) ^ 2 + (0 - 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (0 - b 0)]
      exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact hge.trans (pointSetDist_le_directedHausdorffDist ha0)

/-- Exact directed Hausdorff distance from `[0, 2] × {1}` to `[0, 1] × {0}` in $\mathbb{R}^2$. -/
theorem directedHausdorffDist_segmentExB_segmentExA :
    directedHausdorffDist segmentExB segmentExA = √2 := by
  refine le_antisymm ?_ ?_
  · rw [directedHausdorffDist_le_iff]
    intro b hb
    rw [mem_segmentExB_iff] at hb
    rcases le_or_gt (b 0) 1 with hb1 | hb1
    · have ha : pt2 (b 0) 0 ∈ segmentExA := mem_segmentExA_iff.mpr ⟨⟨hb.1.1, hb1⟩, rfl⟩
      refine (pointSetDist_le_dist ha).trans ?_
      rw [dist_plane]
      simp [hb.2]
    · have ha : pt2 1 0 ∈ segmentExA :=
        mem_segmentExA_iff.mpr ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
      refine (pointSetDist_le_dist ha).trans ?_
      rw [dist_plane, pt2_zero, pt2_one, hb.2]
      refine Real.sqrt_le_sqrt ?_
      have hsub : b 0 - 1 ≤ 1 := by linarith [hb.1.2]
      have hsub0 : 0 ≤ b 0 - 1 := by linarith
      nlinarith
  · have hb2 : pt2 2 1 ∈ segmentExB :=
      mem_segmentExB_iff.mpr ⟨⟨by norm_num, le_rfl⟩, rfl⟩
    have hge : √2 ≤ pointSetDist (pt2 2 1) segmentExA := by
      rw [le_pointSetDist]
      intro a ha
      rw [mem_segmentExA_iff] at ha
      rw [dist_plane, pt2_zero, pt2_one, ha.2]
      refine Real.sqrt_le_sqrt ?_
      have h2a : (1 : ℝ) ≤ 2 - a 0 := by linarith [ha.1.2]
      nlinarith
    exact hge.trans (pointSetDist_le_directedHausdorffDist hb2)

/-- Asymmetry of the directed Hausdorff distance on the segments `segmentExA` and `segmentExB`. -/
theorem directedHausdorffDist_segmentEx_ne :
    directedHausdorffDist segmentExA segmentExB ≠
      directedHausdorffDist segmentExB segmentExA := by
  rw [directedHausdorffDist_segmentExA_segmentExB, directedHausdorffDist_segmentExB_segmentExA]
  intro h
  have hsq := congrArg (· ^ 2) h
  norm_num at hsq

private noncomputable def rectBdrySet (x₁ x₂ y₁ y₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planeRect x₁ x₁ y₁ y₂ ∪ planeRect x₂ x₂ y₁ y₂ ∪
    planeRect x₁ x₂ y₁ y₁ ∪ planeRect x₁ x₂ y₂ y₂

private lemma isCompact_rectBdrySet (x₁ x₂ y₁ y₂ : ℝ) :
    IsCompact (rectBdrySet x₁ x₂ y₁ y₂) :=
  (((isCompact_planeRect x₁ x₁ y₁ y₂).union (isCompact_planeRect x₂ x₂ y₁ y₂)).union
    (isCompact_planeRect x₁ x₂ y₁ y₁)).union (isCompact_planeRect x₁ x₂ y₂ y₂)

private lemma mem_rectBdrySet_iff {x₁ x₂ y₁ y₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (hy₁₂ : y₁ ≤ y₂)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectBdrySet x₁ x₂ y₁ y₂ ↔
      p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂ ∧
        (p 0 = x₁ ∨ p 0 = x₂ ∨ p 1 = y₁ ∨ p 1 = y₂) := by
  simp only [rectBdrySet, mem_union, mem_planeRect_iff, Icc_self, mem_singleton_iff]
  constructor
  · rintro (((⟨rfl, hy⟩ | ⟨rfl, hy⟩) | ⟨hx, rfl⟩) | ⟨hx, rfl⟩)
    · exact ⟨⟨le_rfl, hx₁₂⟩, hy, Or.inl rfl⟩
    · exact ⟨⟨hx₁₂, le_rfl⟩, hy, Or.inr (Or.inl rfl)⟩
    · exact ⟨hx, ⟨le_rfl, hy₁₂⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨hx, ⟨hy₁₂, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro ⟨hx, hy, h | h | h | h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h, hy⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, hy⟩))
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩

/-- The rectangular curve $\partial([1, 4] \times [1, 3])$ in $\mathbb{R}^2$ as a
`NonemptyCompacts`. -/
noncomputable def rectCurveExA : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  { carrier :=
      let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
      f '' (Icc (1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 3) ∪ f '' (Icc (4 : ℝ) 4 ×ˢ Icc (1 : ℝ) 3) ∪
        f '' (Icc (1 : ℝ) 4 ×ˢ Icc (1 : ℝ) 1) ∪ f '' (Icc (1 : ℝ) 4 ×ˢ Icc (3 : ℝ) 3)
    isCompact' := by
      change IsCompact (rectBdrySet 1 4 1 3)
      exact isCompact_rectBdrySet 1 4 1 3
    nonempty' := by
      refine ⟨pt2 1 1, ?_⟩
      change pt2 1 1 ∈ rectBdrySet 1 4 1 3
      exact (mem_rectBdrySet_iff (by norm_num) (by norm_num)).mpr
        ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩ }

/-- The rectangular curve $\partial([0, 7] \times [0, 5])$ in $\mathbb{R}^2$ as a
`NonemptyCompacts`. -/
noncomputable def rectCurveExB : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  { carrier :=
      let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
      f '' (Icc (0 : ℝ) 0 ×ˢ Icc (0 : ℝ) 5) ∪ f '' (Icc (7 : ℝ) 7 ×ˢ Icc (0 : ℝ) 5) ∪
        f '' (Icc (0 : ℝ) 7 ×ˢ Icc (0 : ℝ) 0) ∪ f '' (Icc (0 : ℝ) 7 ×ˢ Icc (5 : ℝ) 5)
    isCompact' := by
      change IsCompact (rectBdrySet 0 7 0 5)
      exact isCompact_rectBdrySet 0 7 0 5
    nonempty' := by
      refine ⟨pt2 0 0, ?_⟩
      change pt2 0 0 ∈ rectBdrySet 0 7 0 5
      exact (mem_rectBdrySet_iff (by norm_num) (by norm_num)).mpr
        ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, Or.inl rfl⟩ }

private lemma mem_rectCurveExA_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectCurveExA ↔
      p 0 ∈ Icc (1 : ℝ) 4 ∧ p 1 ∈ Icc (1 : ℝ) 3 ∧
        (p 0 = 1 ∨ p 0 = 4 ∨ p 1 = 1 ∨ p 1 = 3) := by
  change p ∈ rectBdrySet 1 4 1 3 ↔ _
  exact mem_rectBdrySet_iff (by norm_num) (by norm_num)

private lemma mem_rectCurveExB_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectCurveExB ↔
      p 0 ∈ Icc (0 : ℝ) 7 ∧ p 1 ∈ Icc (0 : ℝ) 5 ∧
        (p 0 = 0 ∨ p 0 = 7 ∨ p 1 = 0 ∨ p 1 = 5) := by
  change p ∈ rectBdrySet 0 7 0 5 ↔ _
  exact mem_rectBdrySet_iff (by norm_num) (by norm_num)

private lemma dist_pt2_horiz_le {x x₀ y r : ℝ} {B : NonemptyCompacts (EuclideanSpace ℝ (Fin 2))}
    (hb : pt2 x₀ y ∈ B) (h : |x - x₀| ≤ r) : pointSetDist (pt2 x y) B ≤ r := by
  refine (pointSetDist_le_dist hb).trans ?_
  rw [dist_plane, pt2_zero, pt2_one, pt2_zero, pt2_one, sub_self, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq_eq_abs]
  exact h

private lemma dist_pt2_vert_le {x y y₀ r : ℝ} {B : NonemptyCompacts (EuclideanSpace ℝ (Fin 2))}
    (hb : pt2 x y₀ ∈ B) (h : |y - y₀| ≤ r) : pointSetDist (pt2 x y) B ≤ r := by
  refine (pointSetDist_le_dist hb).trans ?_
  rw [dist_plane, pt2_zero, pt2_one, pt2_zero, pt2_one, sub_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq_eq_abs]
  exact h

/-- Exact directed Hausdorff distance from $\partial([1, 4] \times [1, 3])$ to
$\partial([0, 7] \times [0, 5])$ in $\mathbb{R}^2$. -/
theorem directedHausdorffDist_rectCurveExA_rectCurveExB :
    directedHausdorffDist rectCurveExA rectCurveExB = 5 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [directedHausdorffDist_le_iff]
    intro a ha
    rw [mem_rectCurveExA_iff] at ha
    rcases ha with ⟨⟨hx1, hx4⟩, ⟨hy1, hy3⟩, h_edge⟩
    have ha_eq : a = pt2 (a 0) (a 1) := (pt2_plane a).symm
    have hwest : pt2 0 (a 1) ∈ rectCurveExB :=
      mem_rectCurveExB_iff.mpr
        ⟨⟨le_rfl, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩, Or.inl rfl⟩
    have heast : pt2 7 (a 1) ∈ rectCurveExB :=
      mem_rectCurveExB_iff.mpr
        ⟨⟨by norm_num, le_rfl⟩, ⟨by simp; linarith, by simp; linarith⟩, Or.inr (Or.inl rfl)⟩
    have hsouth : pt2 (a 0) 0 ∈ rectCurveExB :=
      mem_rectCurveExB_iff.mpr
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨le_rfl, by norm_num⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
    have hnorth : pt2 (a 0) 5 ∈ rectCurveExB :=
      mem_rectCurveExB_iff.mpr
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by norm_num, le_rfl⟩,
          Or.inr (Or.inr (Or.inr rfl))⟩
    rw [ha_eq]
    rcases h_edge with hx_eq1 | hx_eq4 | hy_eq1 | hy_eq3
    · refine dist_pt2_horiz_le hwest ?_
      rw [hx_eq1, sub_zero, abs_of_nonneg zero_le_one]
      norm_num
    · rcases le_or_gt (a 1) (5 / 2 : ℝ) with hy_half | hy_half
      · refine dist_pt2_vert_le hsouth ?_
        rw [sub_zero, abs_of_nonneg (by linarith)]
        exact hy_half
      · refine dist_pt2_vert_le hnorth ?_
        rw [abs_of_nonpos (by linarith)]
        linarith
    · refine dist_pt2_vert_le hsouth ?_
      rw [hy_eq1, sub_zero, abs_of_nonneg zero_le_one]
      norm_num
    · rcases le_or_gt (a 0) (5 / 2 : ℝ) with hx_half | hx_half
      · refine dist_pt2_horiz_le hwest ?_
        rw [sub_zero, abs_of_nonneg (by linarith)]
        exact hx_half
      · refine dist_pt2_vert_le hnorth ?_
        rw [hy_eq3, abs_of_nonpos (by norm_num)]
        norm_num
  · have ha_pt : pt2 4 (5 / 2) ∈ rectCurveExA :=
      mem_rectCurveExA_iff.mpr
        ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, Or.inr (Or.inl rfl)⟩
    have hge : (5 / 2 : ℝ) ≤ pointSetDist (pt2 4 (5 / 2)) rectCurveExB := by
      rw [le_pointSetDist]
      intro b hb
      rw [mem_rectCurveExB_iff] at hb
      rw [dist_plane, pt2_zero, pt2_one]
      have hsq : (5 / 2 : ℝ) ^ 2 ≤ (4 - b 0) ^ 2 + (5 / 2 - b 1) ^ 2 := by
        rcases hb with ⟨⟨hb0, hb7⟩, ⟨hb0y, hb5y⟩, h_edge⟩
        rcases h_edge with hxb0 | hxb7 | hyb0 | hyb5
        · rw [hxb0]
          nlinarith [sq_nonneg ((5 / 2 : ℝ) - b 1)]
        · rw [hxb7]
          nlinarith [sq_nonneg ((5 / 2 : ℝ) - b 1)]
        · rw [hyb0]
          nlinarith [sq_nonneg ((4 : ℝ) - b 0)]
        · rw [hyb5]
          nlinarith [sq_nonneg ((4 : ℝ) - b 0)]
      exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    exact hge.trans (pointSetDist_le_directedHausdorffDist ha_pt)

/-- Exact directed Hausdorff distance from $\partial([0, 7] \times [0, 5])$ to
$\partial([1, 4] \times [1, 3])$ in $\mathbb{R}^2$. -/
theorem directedHausdorffDist_rectCurveExB_rectCurveExA :
    directedHausdorffDist rectCurveExB rectCurveExA = √13 := by
  refine le_antisymm ?_ ?_
  · rw [directedHausdorffDist_le_iff]
    intro b hb
    rw [mem_rectCurveExB_iff] at hb
    rcases hb with ⟨⟨hb0, hb7⟩, ⟨hb0y, hb5y⟩, h_edge⟩
    let cx : ℝ := min 4 (max 1 (b 0))
    let cy : ℝ := min 3 (max 1 (b 1))
    have hc_mem : pt2 cx cy ∈ rectCurveExA := by
      refine mem_rectCurveExA_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · exact le_min (by norm_num) (le_max_left _ _)
      · exact min_le_left _ _
      · exact le_min (by norm_num) (le_max_left _ _)
      · exact min_le_left _ _
      · rcases h_edge with hxb0 | hxb7 | hyb0 | hyb5
        · left
          dsimp [cx]
          rw [hxb0]
          norm_num
        · right; left
          dsimp [cx]
          rw [hxb7]
          norm_num
        · right; right; left
          dsimp [cy]
          rw [hyb0]
          norm_num
        · right; right; right
          dsimp [cy]
          rw [hyb5]
          norm_num
    refine (pointSetDist_le_dist hc_mem).trans ?_
    rw [dist_plane, pt2_zero, pt2_one]
    refine Real.sqrt_le_sqrt ?_
    have hx_bound : (b 0 - cx) ^ 2 ≤ 9 := by
      have hlo : -1 ≤ b 0 - cx := by
        dsimp [cx]
        rcases le_total (b 0) 1 with h1 | h1
        · rw [max_eq_left h1, min_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
          linarith
        · rcases le_total (b 0) 4 with h4 | h4
          · rw [max_eq_right h1, min_eq_right h4]
            linarith
          · rw [max_eq_right h1, min_eq_left h4]
            linarith
      have hhi : b 0 - cx ≤ 3 := by
        dsimp [cx]
        rcases le_total (b 0) 1 with h1 | h1
        · rw [max_eq_left h1, min_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
          linarith
        · rcases le_total (b 0) 4 with h4 | h4
          · rw [max_eq_right h1, min_eq_right h4]
            linarith
          · rw [max_eq_right h1, min_eq_left h4]
            linarith
      nlinarith
    have hy_bound : (b 1 - cy) ^ 2 ≤ 4 := by
      have hlo : -1 ≤ b 1 - cy := by
        dsimp [cy]
        rcases le_total (b 1) 1 with h1 | h1
        · rw [max_eq_left h1, min_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
          linarith
        · rcases le_total (b 1) 3 with h3 | h3
          · rw [max_eq_right h1, min_eq_right h3]
            linarith
          · rw [max_eq_right h1, min_eq_left h3]
            linarith
      have hhi : b 1 - cy ≤ 2 := by
        dsimp [cy]
        rcases le_total (b 1) 1 with h1 | h1
        · rw [max_eq_left h1, min_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
          linarith
        · rcases le_total (b 1) 3 with h3 | h3
          · rw [max_eq_right h1, min_eq_right h3]
            linarith
          · rw [max_eq_right h1, min_eq_left h3]
            linarith
      nlinarith
    linarith
  · have hb_pt : pt2 7 5 ∈ rectCurveExB :=
      mem_rectCurveExB_iff.mpr
        ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, Or.inr (Or.inl rfl)⟩
    have hge : √13 ≤ pointSetDist (pt2 7 5) rectCurveExA := by
      rw [le_pointSetDist]
      intro a ha
      rw [mem_rectCurveExA_iff] at ha
      rw [dist_plane, pt2_zero, pt2_one]
      refine Real.sqrt_le_sqrt ?_
      have hax : (3 : ℝ) ≤ 7 - a 0 := by linarith [ha.1.2]
      have hay : (2 : ℝ) ≤ 5 - a 1 := by linarith [ha.2.1.2]
      nlinarith
    exact hge.trans (pointSetDist_le_directedHausdorffDist hb_pt)

/-- Exact Hausdorff distance between $\partial([1, 4] \times [1, 3])$ and
$\partial([0, 7] \times [0, 5])$ in $\mathbb{R}^2$. -/
theorem hausdorffMetric_rectCurveExA_rectCurveExB :
    hausdorffMetric rectCurveExA rectCurveExB = √13 := by
  rw [hausdorffMetric_def, directedHausdorffDist_rectCurveExA_rectCurveExB,
    directedHausdorffDist_rectCurveExB_rectCurveExA]
  refine max_eq_right ?_
  refine (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)).symm.trans_le ?_
  exact Real.sqrt_le_sqrt (by norm_num)

end Examples

end Papers.arxiv_2201_06369
