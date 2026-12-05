module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander O. Ivanov and Alexey A. Tuzhilin, "Calculating Gromov-Hausdorff Distance by means of
Borsuk Number", arXiv:2203.04030 (https://arxiv.org/abs/2203.04030, 2022). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Order.Setoid.Partition

/-!
# Hausdorff Distance Formulas, Gromov–Hausdorff Correspondences, and Irreducible Decompositions

Preliminary metric, Hausdorff, and Gromov–Hausdorff correspondence theory for Ivanov–Tuzhilin
(`arXiv:2203.04030`), culminating in the existence and canonical partition-product decomposition of
irreducible correspondences.

## Main declarations

- `Papers.arxiv_2203_04030.hausdorffEDist_eq_max_biSup_infEDist`,
  `Papers.arxiv_2203_04030.hausdorffEDist_eq_sInf_infEDist_le`,
  `Papers.arxiv_2203_04030.hausdorffEDist_eq_sInf_infEDist_lt`,
  `Papers.arxiv_2203_04030.hausdorffEDist_eq_iInf_cthickening`:
  minimax, closed-neighborhood, and open-neighborhood formulas for `Metric.hausdorffEDist`, plus
  `Metric.ClosedBoundeds` metric properties of `Metric.hausdorffDist`.
- `Papers.arxiv_2203_04030.ghDistReal`,
  `Papers.arxiv_2203_04030.realizationEGHDist_eq_half_iInf_edistortion`,
  `Papers.arxiv_2203_04030.ghDistReal_eq_half_sInf_distortion`,
  `Papers.arxiv_2203_04030.ghDistReal_eq_ghDist`: real-valued realization Gromov–Hausdorff
  distance, correspondence-distortion formula on bounded nonempty metric spaces, and agreement with
  `GromovHausdorff.ghDist` on nonempty compact metric spaces.
- `Papers.arxiv_2203_04030.relImage`, `Papers.arxiv_2203_04030.relPreimage`,
  `Papers.arxiv_2203_04030.relImageSet`, `Papers.arxiv_2203_04030.relPreimageSet`,
  `Papers.arxiv_2203_04030.IsIrreducibleCorrespondence`: relational fibers and minimal
  correspondences.
- `Papers.arxiv_2203_04030.isIrreducibleCorrespondence_iff_subsingleton_fiber`,
  `Papers.arxiv_2203_04030.isIrreducibleCorrespondence_iff_min_card_lift_eq_one`,
  `Papers.arxiv_2203_04030.isIrreducibleCorrespondence_iff_min_card_eq_one`: fiber-degree
  characterizations.
- `Papers.arxiv_2203_04030.exists_isIrreducibleCorrespondence_subset`,
  `Papers.arxiv_2203_04030.exists_isIrreducibleCorrespondence`,
  `Papers.arxiv_2203_04030.realizationEGHDist_eq_half_iInf_irreducible`,
  `Papers.arxiv_2203_04030.ghDistReal_eq_half_sInf_irreducible`: explicit three-piece
  construction of irreducible subcorrespondences and Gromov–Hausdorff infimum reduction to
  irreducible correspondences.
- `Papers.arxiv_2203_04030.irreducibleLeftBlocks`,
  `Papers.arxiv_2203_04030.irreducibleRightBlocks`,
  `Papers.arxiv_2203_04030.irreducibleBlockEquiv`,
  `Papers.arxiv_2203_04030.eq_iUnion_irreducibleLeftBlocks`,
  `Papers.arxiv_2203_04030.existsUnique_equiv_irreducibleLeftBlocks`,
  `Papers.arxiv_2203_04030.isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition`: canonical
  partition-product decomposition, uniqueness up to unique index equivalence, and converse
  criterion.

## Source correspondence

- : `hausdorffEDist_eq_max_biSup_infEDist`, `hausdorffEDist_eq_sInf_infEDist_le`,
  `cthickening_eq_ofPred_infDist`, `hausdorffEDist_eq_iInf_cthickening`,
  `top_mem_infEDist_lt_radii`, `hausdorffEDist_eq_sInf_infEDist_lt`,
  `thickening_eq_ofPred_infDist`, `hausdorffDist_triangle_of_nonempty_isBounded`,
  `hausdorffDist_eq_zero_iff_of_nonempty_isClosed_isBounded`,
  `isClosedBounded_hausdorffDist_eq_zero_iff`, `isClosedBounded_hausdorffDist_triangle`,
  `closedBoundeds_hausdorffDist_nonneg`, `closedBoundeds_hausdorffDist_comm`,
  `closedBoundeds_hausdorffDist_triangle`, `closedBoundeds_hausdorffDist_eq_zero_iff`,
  `realizationEGHDist_self`, `realizationEGHDist_comm`, `realizationEGHDist_triangle`,
  `realizationEGHDist_ne_top_of_boundedSpace`, `ghDistReal`, `ghDistReal_def`,
  `ghDistReal_nonneg`, `ghDistReal_self`, `ghDistReal_comm`, `ofReal_ghDistReal`,
  `ghDistReal_triangle`, `ghDistReal_eq_ghDist`, `relImage`, `relImage_def`,
  `mem_relImage_iff`, `relPreimage`, `relPreimage_def`, `mem_relPreimage_iff`, `relImageSet`,
  `relImageSet_def`, `mem_relImageSet_iff`, `relPreimageSet`, `relPreimageSet_def`,
  `mem_relPreimageSet_iff`, `isCorrespondence_iff_relImage_nonempty`,
  `isCorrespondence_iff_relImageSet_univ`, `IsIrreducibleCorrespondence`,
  `isIrreducibleCorrespondence_def`, `isIrreducibleCorrespondence_iff`,
  `IsIrreducibleCorrespondence.isCorrespondence`, `IsIrreducibleCorrespondence.eq_of_subset`
- : `realizationEGHDist_eq_half_iInf_edistortion`,
  `ghDistReal_eq_half_sInf_distortion`
- : `isIrreducibleCorrespondence_iff_subsingleton_fiber`,
  `IsIrreducibleCorrespondence.eq_singleton_or_eq_singleton`,
  `isIrreducibleCorrespondence_iff_min_card_lift_eq_one`,
  `isIrreducibleCorrespondence_iff_min_card_eq_one`
- : `exists_isIrreducibleCorrespondence_subset`,
  `exists_isIrreducibleCorrespondence`
- : `realizationEGHDist_eq_half_iInf_irreducible`,
  `ghDistReal_eq_half_sInf_irreducible`
- : `irreducibleLeftBlocks`, `irreducibleLeftBlocks_def`,
  `mem_irreducibleLeftBlocks_iff`, `irreducibleRightBlocks`, `irreducibleRightBlocks_def`,
  `mem_irreducibleRightBlocks_iff`, `card_lift_irreducibleRightBlocks_le`,
  `card_irreducibleRightBlocks_le`, `card_lift_irreducibleLeftBlocks_le`,
  `card_irreducibleLeftBlocks_le`, `IsIrreducibleCorrespondence.mem_of_chain`,
  `IsIrreducibleCorrespondence.relImage_eq_of_mem`,
  `IsIrreducibleCorrespondence.relPreimage_eq_of_mem`,
  `IsIrreducibleCorrespondence.prod_subset`, `isPartition_irreducibleLeftBlocks`,
  `isPartition_irreducibleRightBlocks`, `indexedPartitionIrreducibleLeftBlocks`,
  `indexedPartitionIrreducibleRightBlocks`, `irreducibleBlockEquiv`,
  `coe_irreducibleBlockEquiv_of_mem`, `coe_irreducibleBlockEquiv_symm_of_mem`,
  `indexedPartitionIrreducibleRightByLeft`, `eq_iUnion_irreducibleLeftBlocks`,
  `eq_biUnion_relPreimage_prod_relImage`, `range_irreducibleLeftBlocks_prod_eq_image`,
  `min_card_lift_irreducibleBlockEquiv_eq_one`, `min_card_irreducibleBlockEquiv_eq_one`,
  `relImage_eq_of_iUnion_prod`, `relPreimage_eq_of_iUnion_prod`,
  `range_eq_irreducibleLeftBlocks_of_iUnion_prod`,
  `range_eq_irreducibleRightBlocks_of_iUnion_prod`, `existsUnique_equiv_irreducibleLeftBlocks`,
  `isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition`,
  `isIrreducibleCorrespondence_iUnion_prod_of_min_card_eq_one`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal Function NNReal

universe u v w

namespace Papers.arxiv_2203_04030

open Metric

/-! ### Hausdorff Distance Equivalences and Metric Properties -/

section HausdorffEquivalences

variable {X : Type u} [PseudoMetricSpace X]

/-- Minimax formula for `Metric.hausdorffEDist` via directed suprema of `Metric.infEDist`. -/
theorem hausdorffEDist_eq_max_biSup_infEDist (A B : Set X) :
    hausdorffEDist A B = max (⨆ a ∈ A, infEDist a B) (⨆ b ∈ B, infEDist b A) :=
  hausdorffEDist_def A B

/-- Closed-neighborhood infimum formula for `Metric.hausdorffEDist` over $r \in [0, \infty]$. -/
theorem hausdorffEDist_eq_sInf_infEDist_le (A B : Set X) :
    hausdorffEDist A B =
      sInf {r : ℝ≥0∞ | A ⊆ {y | infEDist y B ≤ r} ∧ B ⊆ {y | infEDist y A ≤ r}} := by
  refine le_antisymm (le_sInf fun r hr ↦ hausdorffEDist_le_of_infEDist hr.1 hr.2) ?_
  exact sInf_le ⟨fun _ ha ↦ infEDist_le_hausdorffEDist_of_mem ha,
    fun _ hb ↦ hausdorffEDist_comm (s := A) (t := B) ▸ infEDist_le_hausdorffEDist_of_mem hb⟩

/-- For nonempty $A \subseteq X$ and $r \ge 0$, `cthickening r A = {y | infDist y A ≤ r}`. -/
theorem cthickening_eq_ofPred_infDist {A : Set X} (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r A = {y : X | infDist y A ≤ r} := by
  ext y
  rw [mem_cthickening_iff, Set.mem_ofPred_eq, infDist,
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hA) hr]

/-- Closed-thickening infimum formula for `Metric.hausdorffEDist` over finite radii $r \ge 0$. -/
theorem hausdorffEDist_eq_iInf_cthickening (A B : Set X) :
    hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : A ⊆ cthickening r B ∧ B ⊆ cthickening r A),
        ENNReal.ofReal r := by
  refine le_antisymm
    (le_iInf₂ fun r _ ↦ le_iInf fun hAB ↦ hausdorffEDist_le_of_infEDist hAB.1 hAB.2) ?_
  by_cases htop : hausdorffEDist A B = ⊤
  · rw [htop]; exact le_top
  · set d := (hausdorffEDist A B).toReal
    have hd_eq : ENNReal.ofReal d = hausdorffEDist A B := ENNReal.ofReal_toReal htop
    have hAB : A ⊆ cthickening d B ∧ B ⊆ cthickening d A :=
      ⟨fun _ ha ↦ mem_cthickening_iff.mpr (hd_eq ▸ infEDist_le_hausdorffEDist_of_mem ha),
       fun _ hb ↦ mem_cthickening_iff.mpr
         (hd_eq ▸ hausdorffEDist_comm (s := A) (t := B) ▸ infEDist_le_hausdorffEDist_of_mem hb)⟩
    exact (iInf₂_le_of_le d ENNReal.toReal_nonneg (iInf_le _ hAB)).trans_eq hd_eq

/-- For nonempty $A, B \subseteq X$, $r = \infty$ always belongs to the strict `infEDist`
neighborhood radius set, even when `hausdorffEDist A B = ⊤`. -/
theorem top_mem_infEDist_lt_radii {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    (⊤ : ℝ≥0∞) ∈ {r : ℝ≥0∞ | A ⊆ {y | infEDist y B < r} ∧ B ⊆ {y | infEDist y A < r}} :=
  ⟨fun _ _ ↦ (infEDist_ne_top hB).lt_top, fun _ _ ↦ (infEDist_ne_top hA).lt_top⟩

/-- Open-neighborhood infimum formula for `Metric.hausdorffEDist` over $r \in [0, \infty]$. -/
theorem hausdorffEDist_eq_sInf_infEDist_lt (A B : Set X) :
    hausdorffEDist A B =
      sInf {r : ℝ≥0∞ | A ⊆ {y | infEDist y B < r} ∧ B ⊆ {y | infEDist y A < r}} := by
  refine le_antisymm (le_sInf fun r hr ↦ hausdorffEDist_le_of_infEDist
    (fun _ ha ↦ (hr.1 ha).le) (fun _ hb ↦ (hr.2 hb).le)) ?_
  by_cases htop : hausdorffEDist A B = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ sInf_le ?_
  have hlt : hausdorffEDist A B < hausdorffEDist A B + ε :=
    ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.mpr hε.ne')
  exact ⟨fun _ ha ↦ (infEDist_le_hausdorffEDist_of_mem ha).trans_lt hlt,
    fun _ hb ↦ (hausdorffEDist_comm (s := A) (t := B) ▸
      infEDist_le_hausdorffEDist_of_mem hb).trans_lt hlt⟩

/-- For nonempty $A \subseteq X$ and real $r$, `thickening r A = {y | infDist y A < r}`. -/
theorem thickening_eq_ofPred_infDist {A : Set X} (hA : A.Nonempty) (r : ℝ) :
    thickening r A = {y : X | infDist y A < r} := Set.ext fun _ ↦ mem_thickening_iff_infDist_lt hA

/-- Triangle inequality for `Metric.hausdorffDist` when $A$ and $B$ are nonempty and bounded. -/
theorem hausdorffDist_triangle_of_nonempty_isBounded {A B : Set X} (C : Set X)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    hausdorffDist A C ≤ hausdorffDist A B + hausdorffDist B C :=
  hausdorffDist_triangle (hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAb hBb)
/-- Triangle inequality for `Metric.hausdorffDist` on `Metric.IsClosedBounded` subsets. -/
theorem isClosedBounded_hausdorffDist_triangle {A B : Set X} (C : Set X)
    (hA : IsClosedBounded A) (hB : IsClosedBounded B) :
    hausdorffDist A C ≤ hausdorffDist A B + hausdorffDist B C :=
  Metric.hausdorffDist_triangle (hA.hausdorffEDist_ne_top hB)

end HausdorffEquivalences

section HausdorffMetricProperties

variable {X : Type u} [MetricSpace X]

/-- On nonempty closed bounded subsets of a metric space, `hausdorffDist A B = 0 ↔ A = B`. -/
theorem hausdorffDist_eq_zero_iff_of_nonempty_isClosed_isBounded {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAc : IsClosed A) (hBc : IsClosed B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    hausdorffDist A B = 0 ↔ A = B :=
  hAc.hausdorffDist_zero_iff_eq hBc (hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAb hBb)
/-- On `Metric.IsClosedBounded` subsets of a metric space, `hausdorffDist A B = 0 ↔ A = B`. -/
theorem isClosedBounded_hausdorffDist_eq_zero_iff {A B : Set X}
    (hA : IsClosedBounded A) (hB : IsClosedBounded B) : hausdorffDist A B = 0 ↔ A = B :=
  hA.isClosed.hausdorffDist_zero_iff_eq hB.isClosed (hA.hausdorffEDist_ne_top hB)
/-- Nonnegativity of `Metric.hausdorffDist` on `Metric.ClosedBoundeds X`. -/
theorem closedBoundeds_hausdorffDist_nonneg (A B : ClosedBoundeds X) :
    0 ≤ hausdorffDist (A : Set X) B := Metric.hausdorffDist_nonneg
/-- Symmetry of `Metric.hausdorffDist` on `Metric.ClosedBoundeds X`. -/
theorem closedBoundeds_hausdorffDist_comm (A B : ClosedBoundeds X) :
    hausdorffDist (A : Set X) B = hausdorffDist (B : Set X) A := Metric.hausdorffDist_comm
/-- Triangle inequality for `Metric.hausdorffDist` on `Metric.ClosedBoundeds X`. -/
theorem closedBoundeds_hausdorffDist_triangle (A B C : ClosedBoundeds X) :
    hausdorffDist (A : Set X) C ≤ hausdorffDist (A : Set X) B + hausdorffDist (B : Set X) C :=
  dist_triangle A B C
/-- Non-degeneracy of `Metric.hausdorffDist` on `Metric.ClosedBoundeds X`. -/
theorem closedBoundeds_hausdorffDist_eq_zero_iff (A B : ClosedBoundeds X) :
    hausdorffDist (A : Set X) B = 0 ↔ A = B := by
  rw [← ClosedBoundeds.dist_eq]; exact dist_eq_zero

end HausdorffMetricProperties

/-! ### Real Gromov–Hausdorff Distance and Correspondence Formula -/

section RealGHDist

/-- Self-distance zero for `Metric.realizationEGHDist` on any metric space. -/
@[simp] theorem realizationEGHDist_self (X : Type u) [MetricSpace X] :
    realizationEGHDist X X = 0 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_self]
/-- Symmetry of `Metric.realizationEGHDist` across metric spaces in arbitrary universes. -/
theorem realizationEGHDist_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y = realizationEGHDist Y X := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    correspondenceEGHDist_comm]
/-- Triangle inequality for `Metric.realizationEGHDist` across metric spaces. -/
theorem realizationEGHDist_triangle (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    realizationEGHDist X Z ≤ realizationEGHDist X Y + realizationEGHDist Y Z := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    realizationEGHDist_eq_correspondenceEGHDist]
  exact correspondenceEGHDist_triangle X Y Z

/-- Between nonempty bounded metric spaces, `Metric.realizationEGHDist` is finite. -/
theorem realizationEGHDist_ne_top_of_boundedSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    realizationEGHDist X Y ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hUniv : IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_def]
  have hle : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 ≤
      edistortion (Set.univ : Set (X × Y)) / 2 := by gcongr; exact iInf₂_le Set.univ hUniv
  refine ne_top_of_le_ne_top ?_ hle
  rw [ENNReal.div_eq_inv_mul]
  exact ENNReal.mul_ne_top (by simp) (edistortion_ne_top_of_boundedSpace Set.univ)

/-- Real-valued realization Gromov–Hausdorff distance `(realizationEGHDist X Y).toReal`. -/
noncomputable def ghDistReal (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ :=
  (realizationEGHDist X Y).toReal
/-- Equational unfolding of `ghDistReal`. -/
theorem ghDistReal_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghDistReal X Y = (realizationEGHDist X Y).toReal := rfl
/-- `ghDistReal` is always nonnegative. -/
theorem ghDistReal_nonneg (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    0 ≤ ghDistReal X Y := ENNReal.toReal_nonneg
/-- Self-distance zero for `ghDistReal` on any metric space. -/
@[simp] theorem ghDistReal_self (X : Type u) [MetricSpace X] : ghDistReal X X = 0 := by
  rw [ghDistReal_def, realizationEGHDist_self, ENNReal.toReal_zero]
/-- Symmetry of `ghDistReal` across metric spaces in arbitrary universes. -/
theorem ghDistReal_comm (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ghDistReal X Y = ghDistReal Y X := by
  rw [ghDistReal_def, ghDistReal_def, realizationEGHDist_comm]
/-- Recovery of `realizationEGHDist X Y` from `ghDistReal X Y` when finite. -/
theorem ofReal_ghDistReal {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (h : realizationEGHDist X Y ≠ ⊤) :
    ENNReal.ofReal (ghDistReal X Y) = realizationEGHDist X Y := ENNReal.ofReal_toReal h

/-- Triangle inequality for `ghDistReal` when intermediate realization distances are
finite. -/
theorem ghDistReal_triangle {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (hXY : realizationEGHDist X Y ≠ ⊤) (hYZ : realizationEGHDist Y Z ≠ ⊤) :
    ghDistReal X Z ≤ ghDistReal X Y + ghDistReal Y Z := by
  rw [ghDistReal_def, ghDistReal_def, ghDistReal_def, ← ENNReal.toReal_add hXY hYZ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXY, hYZ⟩)
    (realizationEGHDist_triangle X Y Z)

/-- Agreement of `ghDistReal` with `GromovHausdorff.ghDist` on nonempty compact metric
spaces. -/
theorem ghDistReal_eq_ghDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDistReal X Y = GromovHausdorff.ghDist X Y := by
  rw [ghDistReal_def, realizationEGHDist_eq_correspondenceEGHDist,
    GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]

/-- Extended correspondence-distortion formula for `Metric.realizationEGHDist` on arbitrary metric
spaces. -/
theorem realizationEGHDist_eq_half_iInf_edistortion (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_def]

private lemma toReal_biInf_edistortion_eq_sInf_distortion {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {𝒮 : Set (Set (X × Y))} (h𝒮 : 𝒮.Nonempty) :
    (⨅ R ∈ 𝒮, edistortion R).toReal = sInf (distortion '' 𝒮) := by
  obtain ⟨R₀, hR₀⟩ := h𝒮
  have himg_ne : (distortion '' 𝒮).Nonempty := ⟨distortion R₀, R₀, hR₀, rfl⟩
  have hbdd : BddBelow (distortion '' 𝒮) := ⟨0, by rintro _ ⟨R, _, rfl⟩; exact distortion_nonneg R⟩
  have hfin : (⨅ R ∈ 𝒮, edistortion R) ≠ ⊤ :=
    ne_top_of_le_ne_top (edistortion_ne_top_of_boundedSpace R₀) (iInf₂_le R₀ hR₀)
  refine le_antisymm (le_csInf himg_ne fun _ ⟨R, hR, hd⟩ ↦ ?_) ?_
  · rw [← hd, distortion_def]
    exact ENNReal.toReal_mono (edistortion_ne_top_of_boundedSpace R) (iInf₂_le R hR)
  · rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
    refine le_iInf₂ fun R hR ↦ ?_
    rw [← ofReal_distortion (edistortion_ne_top_of_boundedSpace R)]
    exact ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨R, hR, rfl⟩)

/-- Real correspondence-distortion formula for `ghDistReal` between nonempty bounded metric
spaces. -/
theorem ghDistReal_eq_half_sInf_distortion (X : Type u) (Y : Type v)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    ghDistReal X Y = (1 / 2) * sInf (distortion '' {R : Set (X × Y) | IsCorrespondence R}) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h𝒮 : ({R : Set (X × Y) | IsCorrespondence R}).Nonempty :=
    ⟨Set.univ, ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩⟩
  rw [ghDistReal_def, realizationEGHDist_eq_half_iInf_edistortion, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, div_eq_inv_mul, one_div]
  congr 1; exact toReal_biInf_edistortion_eq_sInf_distortion h𝒮

end RealGHDist

/-! ### Relational Fibers and Irreducible Correspondences -/

section RelationalFibers

variable {X : Type u} {Y : Type v}

/-- Relational image (right fiber) $R(x) = \{y \in Y \mid (x, y) \in R\}$. -/
def relImage (R : Set (X × Y)) (x : X) : Set Y := {y : Y | (x, y) ∈ R}
/-- Equational unfolding of `relImage`. -/
theorem relImage_def (R : Set (X × Y)) (x : X) : relImage R x = {y : Y | (x, y) ∈ R} := rfl
/-- Membership characterization for `relImage`. -/
@[simp, grind =] theorem mem_relImage_iff {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ relImage R x ↔ (x, y) ∈ R := Iff.rfl

/-- Relational preimage (left fiber) $R^{-1}(y) = \{x \in X \mid (x, y) \in R\}$. -/
def relPreimage (R : Set (X × Y)) (y : Y) : Set X := {x : X | (x, y) ∈ R}
/-- Equational unfolding of `relPreimage`. -/
theorem relPreimage_def (R : Set (X × Y)) (y : Y) : relPreimage R y = {x : X | (x, y) ∈ R} := rfl
/-- Membership characterization for `relPreimage`. -/
@[simp, grind =] theorem mem_relPreimage_iff {R : Set (X × Y)} {x : X} {y : Y} :
    x ∈ relPreimage R y ↔ (x, y) ∈ R := Iff.rfl

/-- Set-level relational image $R(A) = \bigcup_{x \in A} R(x)$. -/
def relImageSet (R : Set (X × Y)) (A : Set X) : Set Y := ⋃ x ∈ A, relImage R x
/-- Equational unfolding of `relImageSet`. -/
theorem relImageSet_def (R : Set (X × Y)) (A : Set X) : relImageSet R A = ⋃ x ∈ A, relImage R x :=
  rfl
/-- Membership characterization for `relImageSet`. -/
@[simp, grind =] theorem mem_relImageSet_iff {R : Set (X × Y)} {A : Set X} {y : Y} :
    y ∈ relImageSet R A ↔ ∃ x ∈ A, (x, y) ∈ R := by simp [relImageSet_def]

/-- Set-level relational preimage $R^{-1}(B) = \bigcup_{y \in B} R^{-1}(y)$. -/
def relPreimageSet (R : Set (X × Y)) (B : Set Y) : Set X := ⋃ y ∈ B, relPreimage R y
/-- Equational unfolding of `relPreimageSet`. -/
theorem relPreimageSet_def (R : Set (X × Y)) (B : Set Y) :
    relPreimageSet R B = ⋃ y ∈ B, relPreimage R y := rfl
/-- Membership characterization for `relPreimageSet`. -/
@[simp, grind =] theorem mem_relPreimageSet_iff {R : Set (X × Y)} {B : Set Y} {x : X} :
    x ∈ relPreimageSet R B ↔ ∃ y ∈ B, (x, y) ∈ R := by simp [relPreimageSet_def]

/-- Characterization of `Metric.IsCorrespondence` by nonemptiness of all relational fibers. -/
theorem isCorrespondence_iff_relImage_nonempty {R : Set (X × Y)} :
    IsCorrespondence R ↔
      (∀ x : X, (relImage R x).Nonempty) ∧ (∀ y : Y, (relPreimage R y).Nonempty) := Iff.rfl
/-- Characterization of `Metric.IsCorrespondence` by $R(X) = Y$ and $R^{-1}(Y) = X$. -/
theorem isCorrespondence_iff_relImageSet_univ {R : Set (X × Y)} :
    IsCorrespondence R ↔
      relImageSet R Set.univ = Set.univ ∧ relPreimageSet R Set.univ = Set.univ := by
  simp only [isCorrespondence_iff, Set.eq_univ_iff_forall, mem_relImageSet_iff,
    mem_relPreimageSet_iff, Set.mem_univ, true_and]
  exact and_comm

end RelationalFibers

section IrreducibleCorrespondence

/-- A correspondence $R \subseteq X \times Y$ is *irreducible* if it is minimal among all
correspondences between $X$ and $Y$ with respect to inclusion. -/
def IsIrreducibleCorrespondence {X : Type u} {Y : Type v} (R : Set (X × Y)) : Prop :=
  Minimal IsCorrespondence R
/-- Equational unfolding of `IsIrreducibleCorrespondence`. -/
theorem isIrreducibleCorrespondence_def {X : Type u} {Y : Type v} (R : Set (X × Y)) :
    IsIrreducibleCorrespondence R = Minimal IsCorrespondence R := rfl
/-- Characterization of `IsIrreducibleCorrespondence` by correspondence and inclusion
minimality. -/
@[grind =] theorem isIrreducibleCorrespondence_iff {X : Type u} {Y : Type v} {R : Set (X × Y)} :
    IsIrreducibleCorrespondence R ↔
      IsCorrespondence R ∧ ∀ S : Set (X × Y), IsCorrespondence S → S ⊆ R → R ⊆ S :=
  ⟨fun h ↦ ⟨h.prop, fun _ hS hSR ↦ h.le_of_le hS hSR⟩,
   fun h ↦ ⟨h.1, fun _ hS hSR ↦ h.2 _ hS hSR⟩⟩
/-- Every irreducible correspondence is a correspondence. -/
theorem IsIrreducibleCorrespondence.isCorrespondence {X : Type u} {Y : Type v}
    {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) : IsCorrespondence R := hR.prop
/-- Any correspondence contained in an irreducible correspondence coincides with it. -/
theorem IsIrreducibleCorrespondence.eq_of_subset {X : Type u} {Y : Type v}
    {R S : Set (X × Y)} (hR : IsIrreducibleCorrespondence R)
    (hS : IsCorrespondence S) (hSR : S ⊆ R) : S = R := hR.eq_of_le hS hSR

/-- A correspondence $R \subseteq X \times Y$ is irreducible if and only if for every $(x, y) \in R$
either $R(x)$ or $R^{-1}(y)$ is a subsingleton. -/
theorem isIrreducibleCorrespondence_iff_subsingleton_fiber {X : Type u} {Y : Type v}
    {R : Set (X × Y)} (hR : IsCorrespondence R) :
    IsIrreducibleCorrespondence R ↔
      ∀ p ∈ R, (relImage R p.1).Subsingleton ∨ (relPreimage R p.2).Subsingleton := by
  classical
  rw [isIrreducibleCorrespondence_iff]
  refine ⟨fun ⟨_, hmin⟩ ⟨x, y⟩ hp ↦ ?_, fun hfib ↦ ⟨hR, fun S hS hSR ⟨x, y⟩ hp ↦ ?_⟩⟩
  · by_contra! hnot
    obtain ⟨y', hy'R, hy'ne⟩ := hnot.1.exists_ne y
    obtain ⟨x', hx'R, hx'ne⟩ := hnot.2.exists_ne x
    let S : Set (X × Y) := R \ {(x, y)}
    have hS : IsCorrespondence S := by
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · by_cases ha : a = x
        · exact ha ▸ ⟨y', hy'R, by simp [hy'ne]⟩
        · obtain ⟨b, hab⟩ := hR.1 a; exact ⟨b, hab, by simp [ha]⟩
      · by_cases hb : b = y
        · exact hb ▸ ⟨x', hx'R, by simp [hx'ne]⟩
        · obtain ⟨a, hab⟩ := hR.2 b; exact ⟨a, hab, by simp [hb]⟩
    exact (hmin S hS Set.sdiff_subset hp).2 rfl
  · rcases hfib (x, y) hp with hsubX | hsubY
    · obtain ⟨y', hy'⟩ := hS.1 x; exact (hsubX hp (hSR hy')) ▸ hy'
    · obtain ⟨x', hx'⟩ := hS.2 y; exact (hsubY hp (hSR hx')) ▸ hx'

/-- If $R$ is an irreducible correspondence and $(x, y) \in R$, then either $R(x) = \{y\}$ or
$R^{-1}(y) = \{x\}$. -/
theorem IsIrreducibleCorrespondence.eq_singleton_or_eq_singleton {X : Type u} {Y : Type v}
    {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) {x : X} {y : Y} (hxy : (x, y) ∈ R) :
    relImage R x = {y} ∨ relPreimage R y = {x} := by
  rcases (isIrreducibleCorrespondence_iff_subsingleton_fiber hR.isCorrespondence).mp hR
      (x, y) hxy with hsub | hsub
  · exact Or.inl (hsub.eq_singleton_of_mem hxy)
  · exact Or.inr (hsub.eq_singleton_of_mem hxy)

private lemma min_card_lift_eq_one_iff_subsingleton {A : Type u} {B : Type v}
    (hA : Nonempty A) (hB : Nonempty B) :
    min (Cardinal.lift.{v} #A) (Cardinal.lift.{u} #B) = 1 ↔
      Subsingleton A ∨ Subsingleton B := by
  have hA1 : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{v} #A :=
    Cardinal.one_le_iff_ne_zero.mpr (by simp [Cardinal.mk_ne_zero_iff.mpr hA])
  have hB1 : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{u} #B :=
    Cardinal.one_le_iff_ne_zero.mpr (by simp [Cardinal.mk_ne_zero_iff.mpr hB])
  have hA_le : Cardinal.lift.{v} #A ≤ 1 ↔ #A ≤ 1 := by
    conv_lhs => rw [← Cardinal.lift_one.{u, v}]
    exact Cardinal.lift_le
  have hB_le : Cardinal.lift.{u} #B ≤ 1 ↔ #B ≤ 1 := by
    conv_lhs => rw [← Cardinal.lift_one.{v, u}]
    exact Cardinal.lift_le
  calc
    min (Cardinal.lift.{v} #A) (Cardinal.lift.{u} #B) = 1
      ↔ min (Cardinal.lift.{v} #A) (Cardinal.lift.{u} #B) ≤ 1 :=
        ⟨le_of_eq, fun h ↦ le_antisymm h (le_min hA1 hB1)⟩
    _ ↔ Cardinal.lift.{v} #A ≤ 1 ∨ Cardinal.lift.{u} #B ≤ 1 := min_le_iff
    _ ↔ #A ≤ 1 ∨ #B ≤ 1 := by rw [hA_le, hB_le]
    _ ↔ Subsingleton A ∨ Subsingleton B := by
        rw [Cardinal.le_one_iff_subsingleton, Cardinal.le_one_iff_subsingleton]

/-- Universe-polymorphic fiber-cardinality characterization of irreducible correspondences:
$\min(\# R(x), \# R^{-1}(y)) = 1$ for every $(x, y) \in R$. -/
theorem isIrreducibleCorrespondence_iff_min_card_lift_eq_one {X : Type u} {Y : Type v}
    {R : Set (X × Y)} (hR : IsCorrespondence R) :
    IsIrreducibleCorrespondence R ↔
      ∀ p ∈ R,
        min (Cardinal.lift.{u} #(relImage R p.1))
            (Cardinal.lift.{v} #(relPreimage R p.2)) = 1 := by
  rw [isIrreducibleCorrespondence_iff_subsingleton_fiber hR]
  refine forall₂_congr fun p hp ↦ ?_
  rw [min_card_lift_eq_one_iff_subsingleton ⟨⟨p.2, hp⟩⟩ ⟨⟨p.1, hp⟩⟩,
    Set.subsingleton_coe, Set.subsingleton_coe]

/-- Same-universe fiber-cardinality characterization of irreducible correspondences:
$\min(\# R(x), \# R^{-1}(y)) = 1$ for every $(x, y) \in R$. -/
theorem isIrreducibleCorrespondence_iff_min_card_eq_one {X Y : Type u}
    {R : Set (X × Y)} (hR : IsCorrespondence R) :
    IsIrreducibleCorrespondence R ↔
      ∀ p ∈ R, min #(relImage R p.1) #(relPreimage R p.2) = 1 := by
  simpa only [Cardinal.lift_id] using isIrreducibleCorrespondence_iff_min_card_lift_eq_one hR

/-- Every correspondence $R \subseteq X \times Y$ between arbitrary types contains an irreducible
correspondence $R_0 \subseteq R$. -/
theorem exists_isIrreducibleCorrespondence_subset {X : Type u} {Y : Type v}
    {R : Set (X × Y)} (hR : IsCorrespondence R) :
    ∃ R₀ : Set (X × Y), IsIrreducibleCorrespondence R₀ ∧ R₀ ⊆ R := by
  classical
  let f : X → Y := fun x ↦ (hR.1 x).choose
  have hf : ∀ x : X, (x, f x) ∈ R := fun x ↦ (hR.1 x).choose_spec
  let Yc : Set Y := (Set.range f)ᶜ
  let g : Yc → X := fun y ↦ (hR.2 y.1).choose
  have hg : ∀ y : Yc, (g y, y.1) ∈ R := fun y ↦ (hR.2 y.1).choose_spec
  let Xg : Set X := Set.range g
  let Yneed : Set Y := Set.range f \ (f '' Xgᶜ)
  let h : Yneed → X := fun y ↦ y.2.1.choose
  have hh_eq : ∀ y : Yneed, f (h y) = y.1 := fun y ↦ y.2.1.choose_spec
  have hh_Xg : ∀ y : Yneed, h y ∈ Xg := fun y ↦ by
    by_contra hnot; exact y.2.2 ⟨h y, hnot, hh_eq y⟩
  let P₁ : Set (X × Y) := {p | p.1 ∉ Xg ∧ p.2 = f p.1}
  let P₂ : Set (X × Y) := {p | ∃ y : Yc, p = (g y, y.1)}
  let P₃ : Set (X × Y) := {p | ∃ y : Yneed, p = (h y, y.1)}
  let R₀ : Set (X × Y) := P₁ ∪ P₂ ∪ P₃
  have hsub : R₀ ⊆ R := by
    rintro ⟨x, y⟩ ((⟨_, hy⟩ | ⟨u, hu⟩) | ⟨v, hv⟩)
    · dsimp only at hy; rw [hy]; exact hf x
    · cases hu; exact hg u
    · cases hv; rw [← hh_eq v]; exact hf (h v)
  have hcorr : IsCorrespondence R₀ := by
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : x ∈ Xg
      · obtain ⟨u, rfl⟩ := hx; exact ⟨u.1, Or.inl (Or.inr ⟨u, rfl⟩)⟩
      · exact ⟨f x, Or.inl (Or.inl ⟨hx, rfl⟩)⟩
    · by_cases hy : y ∈ Set.range f
      · by_cases hy_im : y ∈ f '' Xgᶜ
        · obtain ⟨x, hx, rfl⟩ := hy_im; exact ⟨x, Or.inl (Or.inl ⟨hx, rfl⟩)⟩
        · exact ⟨h ⟨y, hy, hy_im⟩, Or.inr ⟨⟨y, hy, hy_im⟩, rfl⟩⟩
      · exact ⟨g ⟨y, hy⟩, Or.inl (Or.inr ⟨⟨y, hy⟩, rfl⟩)⟩
  have huniq_right : ∀ {x : X} {y : Y}, x ∉ Xg → (x, y) ∈ R₀ → y = f x := by
    rintro x y hx ((⟨_, hy⟩ | ⟨u, hu⟩) | ⟨v, hv⟩)
    · exact hy
    · cases hu; exact False.elim (hx ⟨u, rfl⟩)
    · cases hv; exact False.elim (hx (hh_Xg v))
  have huniq_P₂ : ∀ (u : Yc) {x : X}, (x, u.1) ∈ R₀ → x = g u := by
    rintro u x ((⟨_, hy⟩ | ⟨u', hu'⟩) | ⟨v, hv⟩)
    · exact False.elim (u.2 ⟨x, hy.symm⟩)
    · injection hu' with hx_eq hy_eq
      exact hx_eq.trans (congrArg g (Subtype.ext hy_eq.symm))
    · injection hv with _ hy_eq; exact False.elim (u.2 (hy_eq ▸ v.2.1))
  have huniq_P₃ : ∀ (v : Yneed) {x : X}, (x, v.1) ∈ R₀ → x = h v := by
    rintro v x ((⟨hx, hy⟩ | ⟨u, hu⟩) | ⟨v', hv'⟩)
    · exact False.elim (v.2.2 ⟨x, hx, hy.symm⟩)
    · injection hu with _ hy_eq; exact False.elim (u.2 (hy_eq ▸ v.2.1))
    · injection hv' with hx_eq hy_eq
      exact hx_eq.trans (congrArg h (Subtype.ext hy_eq.symm))
  refine ⟨R₀, (isIrreducibleCorrespondence_iff_subsingleton_fiber hcorr).mpr ?_, hsub⟩
  rintro ⟨x, y⟩ hp
  by_cases hx : x ∈ Xg
  · rcases hp with (⟨hx', _⟩ | ⟨u, hu⟩) | ⟨v, hv⟩
    · exact False.elim (hx' hx)
    · cases hu; exact Or.inr fun x₁ hx₁ x₂ hx₂ ↦ (huniq_P₂ u hx₁).trans (huniq_P₂ u hx₂).symm
    · cases hv; exact Or.inr fun x₁ hx₁ x₂ hx₂ ↦ (huniq_P₃ v hx₁).trans (huniq_P₃ v hx₂).symm
  · exact Or.inl fun y₁ hy₁ y₂ hy₂ ↦ (huniq_right hx hy₁).trans (huniq_right hx hy₂).symm

/-- Between any two nonempty types, there exists at least one irreducible correspondence. -/
theorem exists_isIrreducibleCorrespondence (X : Type u) (Y : Type v) [Nonempty X] [Nonempty Y] :
    ∃ R₀ : Set (X × Y), IsIrreducibleCorrespondence R₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨R₀, hR₀, -⟩ := exists_isIrreducibleCorrespondence_subset
    (R := Set.univ) ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩
  exact ⟨R₀, hR₀⟩

/-- Extended Gromov–Hausdorff distance formula restricted to irreducible correspondences. -/
theorem realizationEGHDist_eq_half_iInf_irreducible (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : IsIrreducibleCorrespondence R), edistortion R) / 2 := by
  rw [realizationEGHDist_eq_half_iInf_edistortion]; congr 1
  refine le_antisymm (le_iInf₂ fun R hR ↦ iInf₂_le R hR.isCorrespondence) (le_iInf₂ fun R hR ↦ ?_)
  obtain ⟨R₀, hR₀, hsub⟩ := exists_isIrreducibleCorrespondence_subset hR
  exact iInf₂_le_of_le R₀ hR₀ (edistortion_mono hsub)

/-- Real Gromov–Hausdorff distance formula restricted to irreducible correspondences between
nonempty bounded metric spaces. -/
theorem ghDistReal_eq_half_sInf_irreducible (X : Type u) (Y : Type v)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    ghDistReal X Y =
      (1 / 2) * sInf (distortion '' {R : Set (X × Y) | IsIrreducibleCorrespondence R}) := by
  have h𝒮 : ({R : Set (X × Y) | IsIrreducibleCorrespondence R}).Nonempty :=
    exists_isIrreducibleCorrespondence X Y
  rw [ghDistReal_def, realizationEGHDist_eq_half_iInf_irreducible, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, div_eq_inv_mul, one_div]
  congr 1; exact toReal_biInf_edistortion_eq_sInf_distortion h𝒮

end IrreducibleCorrespondence

/-! ### Partition-Product Decomposition of Irreducible Correspondences -/

section IrreducibleDecomposition

variable {X : Type u} {Y : Type v}

/-- Collection $R_X = \{R^{-1}(y) \mid y \in Y\}$ of left fiber blocks of $R \subseteq X \times Y$.
-/
def irreducibleLeftBlocks (R : Set (X × Y)) : Set (Set X) := Set.range (relPreimage R)
/-- Equational unfolding of `irreducibleLeftBlocks`. -/
theorem irreducibleLeftBlocks_def (R : Set (X × Y)) :
    irreducibleLeftBlocks R = Set.range (relPreimage R) := rfl
/-- Membership characterization for `irreducibleLeftBlocks`. -/
@[simp, grind =] theorem mem_irreducibleLeftBlocks_iff {R : Set (X × Y)} {A : Set X} :
    A ∈ irreducibleLeftBlocks R ↔ ∃ y : Y, relPreimage R y = A := Iff.rfl

/-- Collection $R_Y = \{R(x) \mid x \in X\}$ of right fiber blocks of $R \subseteq X \times Y$. -/
def irreducibleRightBlocks (R : Set (X × Y)) : Set (Set Y) := Set.range (relImage R)
/-- Equational unfolding of `irreducibleRightBlocks`. -/
theorem irreducibleRightBlocks_def (R : Set (X × Y)) :
    irreducibleRightBlocks R = Set.range (relImage R) := rfl
/-- Membership characterization for `irreducibleRightBlocks`. -/
@[simp, grind =] theorem mem_irreducibleRightBlocks_iff {R : Set (X × Y)} {B : Set Y} :
    B ∈ irreducibleRightBlocks R ↔ ∃ x : X, relImage R x = B := Iff.rfl

/-- Universe-lifted bound $\# R_Y \le \# X$ on `irreducibleRightBlocks`. -/
theorem card_lift_irreducibleRightBlocks_le (R : Set (X × Y)) :
    Cardinal.lift.{u} #(irreducibleRightBlocks R) ≤ Cardinal.lift.{v} #X :=
  Cardinal.mk_range_le_lift
/-- Universe-lifted bound $\# R_X \le \# Y$ on `irreducibleLeftBlocks`. -/
theorem card_lift_irreducibleLeftBlocks_le (R : Set (X × Y)) :
    Cardinal.lift.{v} #(irreducibleLeftBlocks R) ≤ Cardinal.lift.{u} #Y :=
  Cardinal.mk_range_le_lift

/-- Difunctionality (rectangularity) of an irreducible correspondence: if $(x_1, y_1)$,
$(x_1, y_2)$, and $(x_2, y_1)$ belong to $R$, then $(x_2, y_2) \in R$. -/
theorem IsIrreducibleCorrespondence.mem_of_chain {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {x₁ x₂ : X} {y₁ y₂ : Y}
    (h₁₁ : (x₁, y₁) ∈ R) (h₁₂ : (x₁, y₂) ∈ R) (h₂₁ : (x₂, y₁) ∈ R) : (x₂, y₂) ∈ R := by
  rcases hR.eq_singleton_or_eq_singleton h₁₁ with hsingleX | hsingleY
  · have hy : y₂ = y₁ := Set.mem_singleton_iff.mp (hsingleX ▸ (h₁₂ : y₂ ∈ relImage R x₁))
    exact hy ▸ h₂₁
  · have hx : x₂ = x₁ := Set.mem_singleton_iff.mp (hsingleY ▸ (h₂₁ : x₂ ∈ relPreimage R y₁))
    exact hx ▸ h₁₂
/-- Two points in the same left fiber of an irreducible correspondence share the same right
fiber. -/
theorem IsIrreducibleCorrespondence.relImage_eq_of_mem {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {x₁ x₂ : X} {y : Y}
    (h₁ : (x₁, y) ∈ R) (h₂ : (x₂, y) ∈ R) : relImage R x₁ = relImage R x₂ :=
  Set.ext fun _ ↦ ⟨fun hy' ↦ hR.mem_of_chain h₁ hy' h₂, fun hy' ↦ hR.mem_of_chain h₂ hy' h₁⟩
/-- Two points in the same right fiber of an irreducible correspondence share the same left
fiber. -/
theorem IsIrreducibleCorrespondence.relPreimage_eq_of_mem {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {x : X} {y₁ y₂ : Y}
    (h₁ : (x, y₁) ∈ R) (h₂ : (x, y₂) ∈ R) : relPreimage R y₁ = relPreimage R y₂ :=
  Set.ext fun _ ↦ ⟨fun hx' ↦ hR.mem_of_chain h₁ h₂ hx', fun hx' ↦ hR.mem_of_chain h₂ h₁ hx'⟩
/-- For every $(x, y) \in R$ in an irreducible correspondence, $R^{-1}(y) \times R(x) \subseteq R$.
-/
theorem IsIrreducibleCorrespondence.prod_subset {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {x : X} {y : Y} (hxy : (x, y) ∈ R) :
    relPreimage R y ×ˢ relImage R x ⊆ R :=
  fun ⟨_, _⟩ ⟨hx', hy'⟩ ↦ hR.mem_of_chain hxy hy' hx'

/-- For an irreducible correspondence $R \subseteq X \times Y$, `irreducibleLeftBlocks R` is a
partition of `X`. -/
theorem isPartition_irreducibleLeftBlocks {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) :
    Setoid.IsPartition (irreducibleLeftBlocks R) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hxy⟩ := hR.isCorrespondence.2 y; exact Set.notMem_empty x (hy ▸ hxy)
  · obtain ⟨y, hxy⟩ := hR.isCorrespondence.1 x
    refine ⟨relPreimage R y, ⟨⟨y, rfl⟩, hxy⟩, ?_⟩
    rintro A ⟨⟨y', rfl⟩, hxy'⟩; exact hR.relPreimage_eq_of_mem hxy' hxy

/-- For an irreducible correspondence $R \subseteq X \times Y$, `irreducibleRightBlocks R` is a
partition of `Y`. -/
theorem isPartition_irreducibleRightBlocks {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) :
    Setoid.IsPartition (irreducibleRightBlocks R) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨y, hxy⟩ := hR.isCorrespondence.1 x; exact Set.notMem_empty y (hx ▸ hxy)
  · obtain ⟨x, hxy⟩ := hR.isCorrespondence.2 y
    refine ⟨relImage R x, ⟨⟨x, rfl⟩, hxy⟩, ?_⟩
    rintro B ⟨⟨x', rfl⟩, hxy'⟩; exact hR.relImage_eq_of_mem hxy' hxy

/-- Canonical `IndexedPartition` of `X` indexed by `irreducibleLeftBlocks R`. -/
noncomputable def indexedPartitionIrreducibleLeftBlocks {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) :
    IndexedPartition (Subtype.val : irreducibleLeftBlocks R → Set X) :=
  IndexedPartition.mk' Subtype.val
    (fun A B hij ↦ (isPartition_irreducibleLeftBlocks hR).pairwiseDisjoint
      A.2 B.2 (Subtype.coe_ne_coe.mpr hij))
    (fun A ↦ Setoid.nonempty_of_mem_partition (isPartition_irreducibleLeftBlocks hR) A.2)
    (fun x ↦ let ⟨A, hA, _⟩ := (isPartition_irreducibleLeftBlocks hR).2 x; ⟨⟨A, hA.1⟩, hA.2⟩)
/-- Canonical `IndexedPartition` of `Y` indexed by `irreducibleRightBlocks R`. -/
noncomputable def indexedPartitionIrreducibleRightBlocks {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) :
    IndexedPartition (Subtype.val : irreducibleRightBlocks R → Set Y) :=
  IndexedPartition.mk' Subtype.val
    (fun A B hij ↦ (isPartition_irreducibleRightBlocks hR).pairwiseDisjoint
      A.2 B.2 (Subtype.coe_ne_coe.mpr hij))
    (fun B ↦ Setoid.nonempty_of_mem_partition (isPartition_irreducibleRightBlocks hR) B.2)
    (fun y ↦ let ⟨B, hB, _⟩ := (isPartition_irreducibleRightBlocks hR).2 y; ⟨⟨B, hB.1⟩, hB.2⟩)

/-- Canonical bijection between `irreducibleLeftBlocks R` and `irreducibleRightBlocks R` sending
each left fiber block $A \in R_X$ to $R(x)$ for any $x \in A$. -/
noncomputable def irreducibleBlockEquiv {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) :
    irreducibleLeftBlocks R ≃ irreducibleRightBlocks R where
  toFun A :=
    let x := (indexedPartitionIrreducibleLeftBlocks hR).some A
    ⟨relImage R x, ⟨x, rfl⟩⟩
  invFun B :=
    let y := (indexedPartitionIrreducibleRightBlocks hR).some B
    ⟨relPreimage R y, ⟨y, rfl⟩⟩
  left_inv A := by
    apply Subtype.ext
    set x := (indexedPartitionIrreducibleLeftBlocks hR).some A
    have hx : x ∈ (A : Set X) := (indexedPartitionIrreducibleLeftBlocks hR).some_mem A
    let B : irreducibleRightBlocks R := ⟨relImage R x, ⟨x, rfl⟩⟩
    have hy : (x, (indexedPartitionIrreducibleRightBlocks hR).some B) ∈ R :=
      (indexedPartitionIrreducibleRightBlocks hR).some_mem B
    obtain ⟨y₀, hy₀⟩ := A.2
    have hx₀ : (x, y₀) ∈ R := by rwa [← mem_relPreimage_iff, hy₀]
    exact (hR.relPreimage_eq_of_mem hy hx₀).trans hy₀
  right_inv B := by
    apply Subtype.ext
    set y := (indexedPartitionIrreducibleRightBlocks hR).some B
    have hy : y ∈ (B : Set Y) := (indexedPartitionIrreducibleRightBlocks hR).some_mem B
    let A : irreducibleLeftBlocks R := ⟨relPreimage R y, ⟨y, rfl⟩⟩
    have hx : ((indexedPartitionIrreducibleLeftBlocks hR).some A, y) ∈ R :=
      (indexedPartitionIrreducibleLeftBlocks hR).some_mem A
    obtain ⟨x₀, hx₀⟩ := B.2
    have hy₀ : (x₀, y) ∈ R := by rwa [← mem_relImage_iff, hx₀]
    exact (hR.relImage_eq_of_mem hx hy₀).trans hx₀

/-- For every left block $A \in R_X$ and $x \in A$, `(irreducibleBlockEquiv hR A : Set Y) = R(x)`.
-/
theorem coe_irreducibleBlockEquiv_of_mem {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R)
    {A : irreducibleLeftBlocks R} {x : X} (hx : x ∈ (A : Set X)) :
    (irreducibleBlockEquiv hR A : Set Y) = relImage R x := by
  have hx₀ : (indexedPartitionIrreducibleLeftBlocks hR).some A ∈ (A : Set X) :=
    (indexedPartitionIrreducibleLeftBlocks hR).some_mem A
  obtain ⟨y, hy⟩ := A.2
  have h₁ : ((indexedPartitionIrreducibleLeftBlocks hR).some A, y) ∈ R := by
    rwa [← mem_relPreimage_iff, hy]
  have h₂ : (x, y) ∈ R := by rwa [← mem_relPreimage_iff, hy]
  exact hR.relImage_eq_of_mem h₁ h₂

/-- For every right block $B \in R_Y$ and $y \in B$,
`((irreducibleBlockEquiv hR).symm B : Set X) = R⁻¹(y)`. -/
theorem coe_irreducibleBlockEquiv_symm_of_mem {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {B : irreducibleRightBlocks R} {y : Y}
    (hy : y ∈ (B : Set Y)) : ((irreducibleBlockEquiv hR).symm B : Set X) = relPreimage R y := by
  have hy₀ : (indexedPartitionIrreducibleRightBlocks hR).some B ∈ (B : Set Y) :=
    (indexedPartitionIrreducibleRightBlocks hR).some_mem B
  obtain ⟨x, hx⟩ := B.2
  have h₁ : (x, (indexedPartitionIrreducibleRightBlocks hR).some B) ∈ R := by
    rwa [← mem_relImage_iff, hx]
  have h₂ : (x, y) ∈ R := by rwa [← mem_relImage_iff, hx]
  exact hR.relPreimage_eq_of_mem h₁ h₂

/-- Canonical `IndexedPartition` of `Y` indexed by `irreducibleLeftBlocks R` via
`Subtype.val ∘ irreducibleBlockEquiv hR`. -/
noncomputable def indexedPartitionIrreducibleRightByLeft {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) :
    IndexedPartition
      (Subtype.val ∘ irreducibleBlockEquiv hR : irreducibleLeftBlocks R → Set Y) where
  eq_of_mem hxi hxj :=
    (irreducibleBlockEquiv hR).injective
      ((indexedPartitionIrreducibleRightBlocks hR).eq_of_mem hxi hxj)
  some i := (indexedPartitionIrreducibleRightBlocks hR).some (irreducibleBlockEquiv hR i)
  some_mem i := (indexedPartitionIrreducibleRightBlocks hR).some_mem (irreducibleBlockEquiv hR i)
  index y := (irreducibleBlockEquiv hR).symm ((indexedPartitionIrreducibleRightBlocks hR).index y)
  mem_index y := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact (indexedPartitionIrreducibleRightBlocks hR).mem_index y

/-- Indexed block-product decomposition of an irreducible correspondence along
`irreducibleBlockEquiv`. -/
theorem eq_iUnion_irreducibleLeftBlocks {R : Set (X × Y)} (hR : IsIrreducibleCorrespondence R) :
    R = ⋃ i : irreducibleLeftBlocks R, (i : Set X) ×ˢ (irreducibleBlockEquiv hR i : Set Y) := by
  ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_prod]
  refine ⟨fun hxy ↦ ?_, fun ⟨i, hx, hy⟩ ↦ ?_⟩
  · let i : irreducibleLeftBlocks R := ⟨relPreimage R y, ⟨y, rfl⟩⟩
    exact ⟨i, hxy, by rwa [coe_irreducibleBlockEquiv_of_mem hR (A := i) hxy]⟩
  · rwa [coe_irreducibleBlockEquiv_of_mem hR hx, mem_relImage_iff] at hy

/-- Fiber-product union decomposition $R = \bigcup_{(x, y) \in R} R^{-1}(y) \times R(x)$ of an
irreducible correspondence. -/
theorem eq_biUnion_relPreimage_prod_relImage {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) :
    R = ⋃ p ∈ R, relPreimage R p.2 ×ˢ relImage R p.1 :=
  le_antisymm (fun ⟨_, _⟩ hxy ↦ Set.mem_biUnion hxy ⟨hxy, hxy⟩)
    (Set.iUnion₂_subset fun _ hp ↦ hR.prod_subset hp)

/-- Equality of the indexed block-product family and
$\{R^{-1}(y) \times R(x) \mid (x, y) \in R\}$. -/
theorem range_irreducibleLeftBlocks_prod_eq_image {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) :
    Set.range (fun i : irreducibleLeftBlocks R ↦
        (i : Set X) ×ˢ (irreducibleBlockEquiv hR i : Set Y)) =
      (fun p : X × Y ↦ relPreimage R p.2 ×ˢ relImage R p.1) '' R := by
  ext S; simp only [Set.mem_range, Set.mem_image, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    set x := (indexedPartitionIrreducibleLeftBlocks hR).some i
    have hx : x ∈ (i : Set X) := (indexedPartitionIrreducibleLeftBlocks hR).some_mem i
    obtain ⟨y, hxy⟩ := hR.isCorrespondence.1 x
    obtain ⟨y₀, hy₀⟩ := i.2
    have hx₀ : (x, y₀) ∈ R := by rwa [← mem_relPreimage_iff, hy₀]
    have hi_eq : relPreimage R y = (i : Set X) := (hR.relPreimage_eq_of_mem hxy hx₀).trans hy₀
    exact ⟨x, y, hxy, by rw [hi_eq, coe_irreducibleBlockEquiv_of_mem hR hx]⟩
  · rintro ⟨x, y, hxy, rfl⟩
    let i : irreducibleLeftBlocks R := ⟨relPreimage R y, ⟨y, rfl⟩⟩
    exact ⟨i, by rw [coe_irreducibleBlockEquiv_of_mem hR (A := i) hxy]⟩

/-- Universe-lifted fiber-degree identity $\min(\# A, \# B) = 1$ on paired blocks of an irreducible
correspondence. -/
theorem min_card_lift_irreducibleBlockEquiv_eq_one {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) (i : irreducibleLeftBlocks R) :
    min (Cardinal.lift.{v} #(i : Set X))
        (Cardinal.lift.{u} #(irreducibleBlockEquiv hR i : Set Y)) = 1 := by
  set x := (indexedPartitionIrreducibleLeftBlocks hR).some i
  have hx : x ∈ (i : Set X) := (indexedPartitionIrreducibleLeftBlocks hR).some_mem i
  obtain ⟨y, hxy⟩ := hR.isCorrespondence.1 x
  obtain ⟨y₀, hy₀⟩ := i.2
  have hx₀ : (x, y₀) ∈ R := by rwa [← mem_relPreimage_iff, hy₀]
  have hi_eq : (i : Set X) = relPreimage R y := hy₀.symm.trans (hR.relPreimage_eq_of_mem hx₀ hxy)
  rw [hi_eq, coe_irreducibleBlockEquiv_of_mem hR hx, min_comm]
  exact (isIrreducibleCorrespondence_iff_min_card_lift_eq_one hR.isCorrespondence).mp hR (x, y) hxy

/-- Right fiber computation $R(x) = D_Y(j)$ for $x \in D_X(j)$ in an indexed block-product union. -/
theorem relImage_eq_of_iUnion_prod {J : Type w} {DX : J → Set X} (hDX : IndexedPartition DX)
    (DY : J → Set Y) {R : Set (X × Y)} (hR_eq : R = ⋃ j : J, DX j ×ˢ DY j) {j : J} {x : X}
    (hx : x ∈ DX j) : relImage R x = DY j := by
  ext y; rw [mem_relImage_iff, hR_eq, Set.mem_iUnion]
  exact ⟨fun ⟨_, hj'⟩ ↦ hDX.eq_of_mem hj'.1 hx ▸ hj'.2, fun hy ↦ ⟨j, hx, hy⟩⟩

/-- Left fiber computation $R^{-1}(y) = D_X(j)$ for $y \in D_Y(j)$ in an indexed block-product
union. -/
theorem relPreimage_eq_of_iUnion_prod {J : Type w} (DX : J → Set X) {DY : J → Set Y}
    (hDY : IndexedPartition DY) {R : Set (X × Y)} (hR_eq : R = ⋃ j : J, DX j ×ˢ DY j) {j : J}
    {y : Y} (hy : y ∈ DY j) : relPreimage R y = DX j := by
  ext x; rw [mem_relPreimage_iff, hR_eq, Set.mem_iUnion]
  exact ⟨fun ⟨_, hj'⟩ ↦ hDY.eq_of_mem hj'.2 hy ▸ hj'.1, fun hx ↦ ⟨j, hx, hy⟩⟩

/-- Uniqueness of the left block set `Set.range DX = irreducibleLeftBlocks R` in any block-product
decomposition $R = \bigcup_{j \in J} D_X(j) \times D_Y(j)$. -/
theorem range_eq_irreducibleLeftBlocks_of_iUnion_prod {J : Type w} (DX : J → Set X)
    {DY : J → Set Y} (hDY : IndexedPartition DY) {R : Set (X × Y)}
    (hR_eq : R = ⋃ j : J, DX j ×ˢ DY j) : Set.range DX = irreducibleLeftBlocks R := by
  ext A; simp only [Set.mem_range, mem_irreducibleLeftBlocks_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨hDY.some j, (relPreimage_eq_of_iUnion_prod DX hDY hR_eq
      (hDY.some_mem j)).trans hj⟩,
    fun ⟨y, hy⟩ ↦ ⟨hDY.index y, (relPreimage_eq_of_iUnion_prod DX hDY hR_eq
      (hDY.mem_index y)).symm.trans hy⟩⟩

/-- Uniqueness of the right block set `Set.range DY = irreducibleRightBlocks R` in any block-product
decomposition $R = \bigcup_{j \in J} D_X(j) \times D_Y(j)$. -/
theorem range_eq_irreducibleRightBlocks_of_iUnion_prod {J : Type w} {DX : J → Set X}
    (hDX : IndexedPartition DX) (DY : J → Set Y) {R : Set (X × Y)}
    (hR_eq : R = ⋃ j : J, DX j ×ˢ DY j) : Set.range DY = irreducibleRightBlocks R := by
  ext B; simp only [Set.mem_range, mem_irreducibleRightBlocks_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨hDX.some j, (relImage_eq_of_iUnion_prod hDX DY hR_eq
      (hDX.some_mem j)).trans hj⟩,
    fun ⟨x, hx⟩ ↦ ⟨hDX.index x, (relImage_eq_of_iUnion_prod hDX DY hR_eq
      (hDX.mem_index x)).symm.trans hx⟩⟩

/-- Canonical uniqueness of the indexed block-product decomposition of an irreducible
correspondence up to a unique equivalence `e : J ≃ irreducibleLeftBlocks R`. -/
theorem existsUnique_equiv_irreducibleLeftBlocks {J : Type w} {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) {DX : J → Set X} {DY : J → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) (hR_eq : R = ⋃ j : J, DX j ×ˢ DY j) :
    ∃! e : J ≃ irreducibleLeftBlocks R,
      (∀ j : J, DX j = (e j : Set X)) ∧
        (∀ j : J, DY j = (irreducibleBlockEquiv hR (e j) : Set Y)) := by
  classical
  let f : J → irreducibleLeftBlocks R := fun j ↦
    ⟨DX j, ⟨hDY.some j, relPreimage_eq_of_iUnion_prod DX hDY hR_eq (hDY.some_mem j)⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun j₁ j₂ h ↦ hDX.eq_of_mem (hDX.some_mem j₁) (Subtype.mk.inj h ▸ hDX.some_mem j₁),
     fun ⟨_, y, hy⟩ ↦ ⟨hDY.index y, Subtype.ext
       ((relPreimage_eq_of_iUnion_prod DX hDY hR_eq (hDY.mem_index y)).symm.trans hy)⟩⟩
  let e : J ≃ irreducibleLeftBlocks R := Equiv.ofBijective f hf_bij
  have heX : ∀ j : J, DX j = (e j : Set X) := fun j ↦ by simp [e, f]
  have heY : ∀ j : J, DY j = (irreducibleBlockEquiv hR (e j) : Set Y) := fun j ↦ by
    have hx : hDX.some j ∈ (e j : Set X) := by rw [← heX j]; exact hDX.some_mem j
    rw [coe_irreducibleBlockEquiv_of_mem hR hx,
      relImage_eq_of_iUnion_prod hDX DY hR_eq (hDX.some_mem j)]
  refine ⟨e, ⟨heX, heY⟩, fun e' ⟨he'X, _⟩ ↦ Equiv.ext fun j ↦ Subtype.ext ?_⟩
  rw [← he'X j, heX j]

/-- Converse block-product criterion (universe-polymorphic): if `DX : I → Set X` and
`DY : I → Set Y` are indexed partitions satisfying $\min(\# D_X(i), \# D_Y(i)) = 1$ for every
$i \in I$, then $\bigcup_{i \in I} D_X(i) \times D_Y(i)$ is an irreducible correspondence. -/
theorem isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition {I : Type w}
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY)
    (hcard : ∀ i : I, min (Cardinal.lift.{v} #(DX i)) (Cardinal.lift.{u} #(DY i)) = 1) :
    IsIrreducibleCorrespondence (⋃ i : I, DX i ×ˢ DY i) := by
  have hcorr : IsCorrespondence (⋃ i : I, DX i ×ˢ DY i) :=
    ⟨fun x ↦ ⟨hDY.some (hDX.index x),
        Set.mem_iUnion.mpr ⟨hDX.index x, hDX.mem_index x, hDY.some_mem _⟩⟩,
     fun y ↦ ⟨hDX.some (hDY.index y),
        Set.mem_iUnion.mpr ⟨hDY.index y, hDX.some_mem _, hDY.mem_index y⟩⟩⟩
  rw [isIrreducibleCorrespondence_iff_min_card_lift_eq_one hcorr]
  rintro ⟨x, y⟩ hxy
  obtain ⟨i, hx, hy⟩ := Set.mem_iUnion.mp hxy
  rw [relImage_eq_of_iUnion_prod hDX DY rfl hx,
    relPreimage_eq_of_iUnion_prod DX hDY rfl hy, min_comm]
  exact hcard i

end IrreducibleDecomposition

section IrreducibleDecompositionSameUniverse

variable {X Y : Type u}

/-- Same-universe bound $\# R_Y \le \# X$ on `irreducibleRightBlocks`. -/
theorem card_irreducibleRightBlocks_le (R : Set (X × Y)) :
    #(irreducibleRightBlocks R) ≤ #X := Cardinal.mk_range_le
/-- Same-universe bound $\# R_X \le \# Y$ on `irreducibleLeftBlocks`. -/
theorem card_irreducibleLeftBlocks_le (R : Set (X × Y)) :
    #(irreducibleLeftBlocks R) ≤ #Y := Cardinal.mk_range_le

/-- Same-universe fiber-degree identity $\min(\# A, \# B) = 1$ on paired blocks of an irreducible
correspondence. -/
theorem min_card_irreducibleBlockEquiv_eq_one {R : Set (X × Y)}
    (hR : IsIrreducibleCorrespondence R) (i : irreducibleLeftBlocks R) :
    min #(i : Set X) #(irreducibleBlockEquiv hR i : Set Y) = 1 := by
  simpa only [Cardinal.lift_id] using min_card_lift_irreducibleBlockEquiv_eq_one hR i

/-- Same-universe form of `isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition`. -/
theorem isIrreducibleCorrespondence_iUnion_prod_of_min_card_eq_one {I : Type w}
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY)
    (hcard : ∀ i : I, min #(DX i) #(DY i) = 1) :
    IsIrreducibleCorrespondence (⋃ i : I, DX i ×ˢ DY i) := by
  refine isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition hDX hDY fun i ↦ ?_
  simpa only [Cardinal.lift_id] using hcard i

end IrreducibleDecompositionSameUniverse

end Papers.arxiv_2203_04030
