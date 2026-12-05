module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.MetricSpace.Infsep

/-!
# Numerical Characteristics and Canonical Partitions of Generic Metric Spaces

This module formalizes the numerical invariants $s(X)$, $t(X)$, and $e(X)$ of metric spaces with
at least three points, the predicates of totally discrete, totally non-degenerate, totally
asymmetric, and generic metric spaces, and the canonical partition theory of correspondences near a
totally discrete (and totally asymmetric) metric space from Section 3 of Ivanov and Tuzhilin
(`arXiv:2203.02904v1`).

To prevent totalized-real (`ENNReal.toReal ⊤ = 0`) pathologies when non-identity bijections of an
unbounded infinite metric space all have infinite distortion, the primary invariants
`minESep`, `minETriangleSlack`, and `minEAsymm` take values in $[0, \infty]$
(`ℝ≥0∞`), accompanied by real-valued projections `minSep`, `minTriangleSlack`, and
`minAsymm` and explicit finiteness equivalences.

## Main declarations

- `three_le_mk_iff`: equivalence between $3 \le \#X$ and existence of three pairwise
  distinct points in $X$.
- `relImage`, `relPreimage`: relational fiber $R(i) \subseteq X$ and inverse fiber
  $R^{-1}(x) \subseteq M$ of a binary relation $R \subseteq M \times X$.
- `minESep`, `minSep`, `minETriangleSlack`, `minTriangleSlack`,
  `minEAsymm`, `minAsymm`: extended and real separation $s(X)$, triangle slack
  $t(X)$, and asymmetry $e(X)$ invariants, with scaling laws on `Metric.ScaledMetric` and
  invariance under `IsometryEquiv`.
- `IsTotallyDiscrete`, `IsTotallyNonDegenerate`, `IsTotallyAsymmetric`,
  `IsGenericMetricSpace`: predicates for totally discrete, totally non-degenerate, totally
  asymmetric, and generic spaces.
- `exists_correspondence_edistortion_lt`, `disjoint_relImage_of_edistortion_lt`,
  `isPartition_range_relImage_of_edistortion_lt`, `abs_dist_sub_lt_of_mem_relImage`,
  `diam_relImage_lt`, `range_relImage_eq_of_le_quarter`,
  `existsUnique_equiv_relImage_eq_of_le_quarter`,
  `eq_and_optimal_of_isTotallyAsymmetric`: existence, partition structure, distance and
  diameter bounds, partition uniqueness, and correspondence uniqueness/optimality near a totally
  discrete metric space.
- `canonicalCorrespondence`, `canonicalIndexedPartition`,
  `canonicalPartition`: canonical correspondence and canonical partition of $X$ with respect
  to a totally discrete metric space $M$.
- `exists_correspondence_and_decomp_of_isTotallyDiscrete`,
  `exists_correspondence_and_id_decomp_of_isTotallyAsymmetric`: block decomposition of
  low-distortion correspondences between two spaces close to $M$ along their canonical partitions
  up to a permutation $\sigma : M \simeq M$, and along the identity when $M$ is totally asymmetric.

## Source correspondence

- Section 1–3 definitions (lines 234, 375–386, 461–463 of `IsoEmbGHEng.tex`):
  `three_le_mk_iff`, `relImage`, `relPreimage`,
  `minESep`, `minSep`, `minETriangleSlack`, `minTriangleSlack`,
  `minEAsymm`, `minAsymm`, `IsTotallyDiscrete`,
  `IsTotallyNonDegenerate`, `IsTotallyAsymmetric`, `IsGenericMetricSpace`,
  `canonicalCorrespondence`, `canonicalIndexedPartition`, `canonicalPartition`
-  (–):
  `exists_correspondence_edistortion_lt`,
  `disjoint_relImage_of_edistortion_lt`,
  `relImageIndexedPartition`,
  `isPartition_range_relImage_of_edistortion_lt`,
  `abs_dist_sub_lt_of_mem_relImage`,
  `ediam_relImage_lt`,
  `diam_relImage_lt`,
  `existsUnique_equiv_relImage_eq_of_le_quarter`,
  `range_relImage_eq_of_le_quarter`,
  `eq_of_isTotallyAsymmetric_of_edistortion_lt`,
  `existsUnique_correspondence_edistortion_lt_of_isTotallyAsymmetric`,
  `eq_and_optimal_of_isTotallyAsymmetric`
- :
  `decomp_correspondence_of_relImage`,
  `exists_correspondence_and_decomp_of_isTotallyDiscrete`
- :
  `id_decomp_correspondence_of_relImage`,
  `exists_correspondence_and_id_decomp_of_isTotallyAsymmetric`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

@[expose] public section

open Metric GromovHausdorff
noncomputable section

open scoped Cardinal ENNReal NNReal Function


/-! ### Cardinality and Relational Fiber Helpers -/

section CardinalityAndFibers

/-- A type $X$ has cardinality at least $3$ if and only if it contains three pairwise distinct
elements. -/
theorem three_le_mk_iff {X : Type*} :
    (3 : Cardinal) ≤ #X ↔ ∃ x y z : X, x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  constructor
  · intro h
    have h2 : (2 : Cardinal) ≤ #X := le_trans (by norm_num) h
    obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.mp h2
    obtain ⟨z, hzx, hzy⟩ := Cardinal.exists_ne_ne_of_three_le h x y
    exact ⟨x, y, z, hxy, hzy.symm, hzx⟩
  · rintro ⟨x, y, z, hxy, hyz, hzx⟩
    let f : ULift (Fin 3) → X := fun i ↦ ![x, y, z] i.down
    have hf : Function.Injective f := by
      rintro ⟨i⟩ ⟨j⟩ hij
      fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
    simpa using Cardinal.mk_le_of_injective hf

/-- Relational image fiber $R(i) = \{x \in X \mid (i, x) \in R\}$ of $i \in M$ under
$R \subseteq M \times X$. -/
def relImage {M X : Type*} (R : Set (M × X)) (i : M) : Set X := {x : X | (i, x) ∈ R}

/-- Relational preimage fiber $R^{-1}(x) = \{i \in M \mid (i, x) \in R\}$ of $x \in X$ under
$R \subseteq M \times X$. -/
def relPreimage {M X : Type*} (R : Set (M × X)) (x : X) : Set M := {i : M | (i, x) ∈ R}

/-- Equational unfolding of `relImage`. -/
theorem relImage_def {M X : Type*} (R : Set (M × X)) (i : M) :
    relImage R i = {x : X | (i, x) ∈ R} := rfl

/-- Equational unfolding of `relPreimage`. -/
theorem relPreimage_def {M X : Type*} (R : Set (M × X)) (x : X) :
    relPreimage R x = {i : M | (i, x) ∈ R} := rfl

@[simp, grind =] theorem mem_relImage_iff {M X : Type*} {R : Set (M × X)} {i : M} {x : X} :
    x ∈ relImage R i ↔ (i, x) ∈ R := Iff.rfl

@[simp, grind =] theorem mem_relPreimage_iff {M X : Type*} {R : Set (M × X)} {x : X} {i : M} :
    i ∈ relPreimage R x ↔ (i, x) ∈ R := Iff.rfl

@[simp, grind =] theorem relImage_inv {M X : Type*} (R : Set (M × X)) (x : X) :
    relImage (SetRel.inv R) x = relPreimage R x := rfl

@[simp, grind =] theorem relPreimage_inv {M X : Type*} (R : Set (M × X)) (i : M) :
    relPreimage (SetRel.inv R) i = relImage R i := rfl

/-- A binary relation $R \subseteq M \times X$ is a correspondence if and only if every image fiber
$R(i)$ and every preimage fiber $R^{-1}(x)$ is nonempty. -/
theorem isCorrespondence_iff_relImage_relPreimage {M X : Type*} {R : Set (M × X)} :
    IsCorrespondence R ↔
      (∀ i : M, (relImage R i).Nonempty) ∧ (∀ x : X, (relPreimage R x).Nonempty) :=
  isCorrespondence_iff

/-- Every image fiber $R(i)$ of a correspondence $R \subseteq M \times X$ is nonempty. -/
theorem IsCorrespondence.nonempty_relImage {M X : Type*} {R : Set (M × X)}
    (hR : IsCorrespondence R) (i : M) : (relImage R i).Nonempty := hR.exists_right i

/-- Every preimage fiber $R^{-1}(x)$ of a correspondence $R \subseteq M \times X$ is nonempty. -/
theorem IsCorrespondence.nonempty_relPreimage {M X : Type*} {R : Set (M × X)}
    (hR : IsCorrespondence R) (x : X) : (relPreimage R x).Nonempty := hR.exists_left x

/-- The image fibers $R(i)$ of a correspondence $R \subseteq M \times X$ cover $X$. -/
theorem IsCorrespondence.iUnion_relImage {M X : Type*} {R : Set (M × X)}
    (hR : IsCorrespondence R) : ⋃ i : M, relImage R i = Set.univ := by
  ext x; simp [hR.exists_left x]

/-- Two relations $R, R' \subseteq M \times X$ agree if and only if all their image fibers agree. -/
theorem relImage_inj {M X : Type*} {R R' : Set (M × X)} : relImage R = relImage R' ↔ R = R' :=
  ⟨fun h ↦ Set.ext fun ⟨i, x⟩ ↦ Set.ext_iff.mp (congr_fun h i) x, fun h ↦ h ▸ rfl⟩

end CardinalityAndFibers

/-! ### Numerical Characteristics $s(X)$, $t(X)$, $e(X)$ and Generic Predicates -/

section Invariants

/-- Extended minimum separation $s(X) = \inf_{x \ne x'} \mathrm{edist}(x, x') \in [0, \infty]$ of a
pseudometric space $X$. -/
def minESep (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (x : X) (x' : X) (_ : x ≠ x'), edist x x'

/-- Real minimum separation $s(X) \in \mathbb{R}_{\ge 0}$ of a pseudometric space $X$. -/
def minSep (X : Type*) [PseudoMetricSpace X] : ℝ := (minESep X).toReal

/-- Extended minimum triangle slack
$t(X) = \inf_{x \ne x' \ne x'' \ne x} (\mathrm{dist}(x, x') + \mathrm{dist}(x', x'') -
\mathrm{dist}(x, x'')) \in [0, \infty]$ of a pseudometric space $X$. -/
def minETriangleSlack (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (x : X) (x' : X) (x'' : X) (_ : x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x),
    ENNReal.ofReal (dist x x' + dist x' x'' - dist x x'')

/-- Real minimum triangle slack $t(X) \in \mathbb{R}_{\ge 0}$ of a pseudometric space $X$. -/
def minTriangleSlack (X : Type*) [PseudoMetricSpace X] : ℝ := (minETriangleSlack X).toReal

/-- Extended minimum asymmetry
$e(X) = \inf_{f \in S(X), f \ne \mathrm{id}} \mathrm{edis}(f) \in [0, \infty]$ of a pseudometric
space $X$. -/
def minEAsymm (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (f : X ≃ X) (_ : f ≠ Equiv.refl X), mapEDistortion f

/-- Real minimum asymmetry $e(X) \in \mathbb{R}_{\ge 0}$ of a pseudometric space $X$. -/
def minAsymm (X : Type*) [PseudoMetricSpace X] : ℝ := (minEAsymm X).toReal

/-- Equational unfolding of `minESep`. -/
theorem minESep_def (X : Type*) [PseudoMetricSpace X] :
    minESep X = ⨅ (x : X) (x' : X) (_ : x ≠ x'), edist x x' := rfl

/-- Equational unfolding of `minSep`. -/
theorem minSep_def (X : Type*) [PseudoMetricSpace X] : minSep X = (minESep X).toReal := rfl

/-- Equational unfolding of `minETriangleSlack`. -/
theorem minETriangleSlack_def (X : Type*) [PseudoMetricSpace X] :
    minETriangleSlack X =
      ⨅ (x : X) (x' : X) (x'' : X) (_ : x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x),
        ENNReal.ofReal (dist x x' + dist x' x'' - dist x x'') := rfl

/-- Equational unfolding of `minTriangleSlack`. -/
theorem minTriangleSlack_def (X : Type*) [PseudoMetricSpace X] :
    minTriangleSlack X = (minETriangleSlack X).toReal := rfl

/-- Equational unfolding of `minEAsymm`. -/
theorem minEAsymm_def (X : Type*) [PseudoMetricSpace X] :
    minEAsymm X = ⨅ (f : X ≃ X) (_ : f ≠ Equiv.refl X), mapEDistortion f := rfl

/-- Equational unfolding of `minAsymm`. -/
theorem minAsymm_def (X : Type*) [PseudoMetricSpace X] : minAsymm X = (minEAsymm X).toReal := rfl

/-- `minESep X` coincides with `Set.einfsep` of `Set.univ : Set X`. -/
theorem minESep_eq_einfsep_univ (X : Type*) [PseudoMetricSpace X] :
    minESep X = (Set.univ : Set X).einfsep := by simp [minESep_def, Set.einfsep]

/-- `minSep X` coincides with `Set.infsep` of `Set.univ : Set X`. -/
theorem minSep_eq_infsep_univ (X : Type*) [PseudoMetricSpace X] :
    minSep X = (Set.univ : Set X).infsep := by rw [minSep_def, Set.infsep, minESep_eq_einfsep_univ]

/-- Nonnegativity of `minSep`. -/
theorem minSep_nonneg (X : Type*) [PseudoMetricSpace X] : 0 ≤ minSep X := ENNReal.toReal_nonneg

/-- Nonnegativity of `minTriangleSlack`. -/
theorem minTriangleSlack_nonneg (X : Type*) [PseudoMetricSpace X] : 0 ≤ minTriangleSlack X :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `minAsymm`. -/
theorem minAsymm_nonneg (X : Type*) [PseudoMetricSpace X] : 0 ≤ minAsymm X := ENNReal.toReal_nonneg

/-- Lower bound characterization for `minESep`. -/
theorem le_minESep_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0∞} :
    c ≤ minESep X ↔ ∀ x x' : X, x ≠ x' → c ≤ edist x x' := by simp [minESep_def]

/-- `minESep X` bounds the extended distance between any two distinct points of $X$. -/
theorem minESep_le_edist {X : Type*} [PseudoMetricSpace X] {x x' : X} (h : x ≠ x') :
    minESep X ≤ edist x x' := le_minESep_iff.mp le_rfl x x' h

/-- Lower bound characterization for `minETriangleSlack`. -/
theorem le_minETriangleSlack_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0∞} :
    c ≤ minETriangleSlack X ↔
      ∀ x x' x'' : X, x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x →
        c ≤ ENNReal.ofReal (dist x x' + dist x' x'' - dist x x'') := by
  simp [minETriangleSlack_def]

/-- `minETriangleSlack X` bounds the extended triangle slack of any three pairwise distinct
points of $X$. -/
theorem minETriangleSlack_le {X : Type*} [PseudoMetricSpace X] {x x' x'' : X}
    (h : x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x) :
    minETriangleSlack X ≤ ENNReal.ofReal (dist x x' + dist x' x'' - dist x x'') :=
  le_minETriangleSlack_iff.mp le_rfl x x' x'' h

/-- Lower bound characterization for `minEAsymm`. -/
theorem le_minEAsymm_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0∞} :
    c ≤ minEAsymm X ↔ ∀ f : X ≃ X, f ≠ Equiv.refl X → c ≤ mapEDistortion f := by
  simp [minEAsymm_def]

/-- `minEAsymm X` bounds the extended distortion of any non-identity bijection
$f : X \simeq X$. -/
theorem minEAsymm_le_mapEDistortion {X : Type*} [PseudoMetricSpace X] {f : X ≃ X}
    (hf : f ≠ Equiv.refl X) : minEAsymm X ≤ mapEDistortion f := le_minEAsymm_iff.mp le_rfl f hf

/-- On a pseudometric space $X$ with $2 \le \#X$, `minESep X` is strictly finite. -/
theorem minESep_lt_top {X : Type*} [PseudoMetricSpace X] (hX : (2 : Cardinal) ≤ #X) :
    minESep X < ⊤ := by
  obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.mp hX
  exact (minESep_le_edist hxy).trans_lt (edist_lt_top x y)

/-- On a pseudometric space $X$ with $2 \le \#X$, `ENNReal.ofReal (minSep X)` recovers
`minESep X`. -/
theorem ofReal_minSep {X : Type*} [PseudoMetricSpace X] (hX : (2 : Cardinal) ≤ #X) :
    ENNReal.ofReal (minSep X) = minESep X := ENNReal.ofReal_toReal (minESep_lt_top hX).ne

/-- `minSep X` bounds the distance between any two distinct points of $X$. -/
theorem minSep_le_dist {X : Type*} [PseudoMetricSpace X] {x x' : X} (h : x ≠ x') :
    minSep X ≤ dist x x' := by
  rw [minSep_eq_infsep_univ]; exact Set.infsep_le_dist_of_mem trivial trivial h

/-- Real lower bound characterization for `minSep` when $2 \le \#X$. -/
theorem le_minSep_iff {X : Type*} [PseudoMetricSpace X] (hX : (2 : Cardinal) ≤ #X) {c : ℝ} :
    c ≤ minSep X ↔ ∀ x x' : X, x ≠ x' → c ≤ dist x x' := by
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp hX
  have hnt : (Set.univ : Set X).Nontrivial := ⟨a, trivial, b, trivial, hab⟩
  simpa [minSep_eq_infsep_univ] using hnt.le_infsep_iff (d := c)

/-- On a pseudometric space $X$ with $3 \le \#X$, `minETriangleSlack X` is strictly less
than $\infty$. -/
theorem minETriangleSlack_lt_top {X : Type*} [PseudoMetricSpace X] (hX : (3 : Cardinal) ≤ #X) :
    minETriangleSlack X < ⊤ := by
  obtain ⟨x, y, z, h⟩ := three_le_mk_iff.mp hX
  exact (minETriangleSlack_le h).trans_lt ENNReal.ofReal_lt_top

/-- On a pseudometric space $X$ with $3 \le \#X$, `ENNReal.ofReal (minTriangleSlack X)` recovers
`minETriangleSlack X`. -/
theorem ofReal_minTriangleSlack {X : Type*} [PseudoMetricSpace X] (hX : (3 : Cardinal) ≤ #X) :
    ENNReal.ofReal (minTriangleSlack X) = minETriangleSlack X :=
  ENNReal.ofReal_toReal (minETriangleSlack_lt_top hX).ne

/-- `minTriangleSlack X` bounds the triangle slack of any three pairwise distinct points of
$X$. -/
theorem minTriangleSlack_le {X : Type*} [PseudoMetricSpace X] {x x' x'' : X}
    (h : x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x) :
    minTriangleSlack X ≤ dist x x' + dist x' x'' - dist x x'' := by
  have hnn : 0 ≤ dist x x' + dist x' x'' - dist x x'' := by linarith [dist_triangle x x' x'']
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (minETriangleSlack_le h)
  rwa [ENNReal.toReal_ofReal hnn, ← minTriangleSlack_def] at hle

/-- Real lower bound characterization for `minTriangleSlack` when $3 \le \#X$. -/
theorem le_minTriangleSlack_iff {X : Type*} [PseudoMetricSpace X] (hX : (3 : Cardinal) ≤ #X)
    {c : ℝ} :
    c ≤ minTriangleSlack X ↔
      ∀ x x' x'' : X, x ≠ x' ∧ x' ≠ x'' ∧ x'' ≠ x →
        c ≤ dist x x' + dist x' x'' - dist x x'' := by
  rw [minTriangleSlack_def, ← ENNReal.ofReal_le_iff_le_toReal (minETriangleSlack_lt_top hX).ne,
    le_minETriangleSlack_iff]
  exact forall_congr' fun x ↦ forall_congr' fun x' ↦ forall_congr' fun x'' ↦ imp_congr_right
    fun _ ↦ ENNReal.ofReal_le_ofReal_iff (by linarith [dist_triangle x x' x''])

/-- On a bounded pseudometric space $X$, every map $f : X \to X$ has finite extended distortion. -/
theorem mapEDistortion_lt_top_of_boundedSpace {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (f : X → X) : mapEDistortion f < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal (diam (Set.univ : Set X)))
    (mapEDistortion_le_iff.mpr fun x x' ↦ ?_) ENNReal.ofReal_lt_top
  have hx := dist_le_diam_of_mem (s := (Set.univ : Set X)) BoundedSpace.bounded_univ trivial trivial
    (x := x) (y := x')
  have hfx := dist_le_diam_of_mem (s := (Set.univ : Set X)) BoundedSpace.bounded_univ trivial
    trivial (x := f x) (y := f x')
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [dist_nonneg (x := x) (y := x')],
    by linarith [dist_nonneg (x := f x) (y := f x')]⟩)

/-- On a bounded pseudometric space $X$ with $2 \le \#X$, `minEAsymm X` is strictly less
than $\infty$. -/
theorem minEAsymm_lt_top_of_boundedSpace {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (hX : (2 : Cardinal) ≤ #X) : minEAsymm X < ⊤ := by
  classical
  obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.mp hX
  have hne : Equiv.swap x y ≠ Equiv.refl X := fun h ↦ hxy.symm (by simpa using Equiv.congr_fun h x)
  exact (minEAsymm_le_mapEDistortion hne).trans_lt
    (mapEDistortion_lt_top_of_boundedSpace (Equiv.swap x y))

/-- When `minEAsymm X ≠ ⊤`, `ENNReal.ofReal (minAsymm X)` recovers `minEAsymm X`. -/
theorem ofReal_minAsymm {X : Type*} [PseudoMetricSpace X] (h : minEAsymm X ≠ ⊤) :
    ENNReal.ofReal (minAsymm X) = minEAsymm X := ENNReal.ofReal_toReal h

/-- On a bounded pseudometric space $X$ with $2 \le \#X$, `ENNReal.ofReal (minAsymm X)` recovers
`minEAsymm X`. -/
theorem ofReal_minAsymm_of_boundedSpace {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (hX : (2 : Cardinal) ≤ #X) : ENNReal.ofReal (minAsymm X) = minEAsymm X :=
  ofReal_minAsymm (minEAsymm_lt_top_of_boundedSpace hX).ne

/-- If `ENNReal.ofReal c < minEAsymm X`, then every non-identity bijection $\sigma : X \simeq X$
admits points $i, j \in X$ with $|\mathrm{dist}(i, j) - \mathrm{dist}(\sigma(i), \sigma(j))| > c$.
-/
theorem exists_abs_dist_sub_gt_of_lt_minEAsymm {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    (hc : ENNReal.ofReal c < minEAsymm X) {σ : X ≃ X} (hσ : σ ≠ Equiv.refl X) :
    ∃ i j : X, c < |dist i j - dist (σ i) (σ j)| := by
  have hlt : ENNReal.ofReal c < mapEDistortion σ := hc.trans_le (minEAsymm_le_mapEDistortion hσ)
  rw [mapEDistortion_def, lt_iSup_iff] at hlt
  obtain ⟨i, hlt⟩ := hlt
  rw [lt_iSup_iff] at hlt
  obtain ⟨j, hij⟩ := hlt
  rw [edist_dist, Real.dist_eq] at hij
  exact ⟨i, j,
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt hij))).mp hij⟩

end Invariants

section GenericPredicates

/-- A pseudometric space $X$ is totally discrete if $3 \le \#X$ and $s(X) > 0$. -/
def IsTotallyDiscrete (X : Type*) [PseudoMetricSpace X] : Prop :=
  (3 : Cardinal) ≤ #X ∧ 0 < minESep X

/-- A pseudometric space $X$ is totally non-degenerate if $3 \le \#X$ and $t(X) > 0$. -/
def IsTotallyNonDegenerate (X : Type*) [PseudoMetricSpace X] : Prop :=
  (3 : Cardinal) ≤ #X ∧ 0 < minETriangleSlack X

/-- A pseudometric space $X$ is totally asymmetric if $3 \le \#X$ and $e(X) > 0$. -/
def IsTotallyAsymmetric (X : Type*) [PseudoMetricSpace X] : Prop :=
  (3 : Cardinal) ≤ #X ∧ 0 < minEAsymm X

/-- A pseudometric space $X$ is generic if $3 \le \#X$ and all three numerical characteristics
$s(X)$, $t(X)$, and $e(X)$ are strictly positive. -/
def IsGenericMetricSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  (3 : Cardinal) ≤ #X ∧ 0 < minESep X ∧ 0 < minETriangleSlack X ∧ 0 < minEAsymm X

/-- Equational unfolding of `IsTotallyDiscrete`. -/
theorem isTotallyDiscrete_def (X : Type*) [PseudoMetricSpace X] :
    IsTotallyDiscrete X = ((3 : Cardinal) ≤ #X ∧ 0 < minESep X) := rfl

/-- Equational unfolding of `IsTotallyNonDegenerate`. -/
theorem isTotallyNonDegenerate_def (X : Type*) [PseudoMetricSpace X] :
    IsTotallyNonDegenerate X = ((3 : Cardinal) ≤ #X ∧ 0 < minETriangleSlack X) := rfl

/-- Equational unfolding of `IsTotallyAsymmetric`. -/
theorem isTotallyAsymmetric_def (X : Type*) [PseudoMetricSpace X] :
    IsTotallyAsymmetric X = ((3 : Cardinal) ≤ #X ∧ 0 < minEAsymm X) := rfl

/-- Equational unfolding of `IsGenericMetricSpace`. -/
theorem isGenericMetricSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsGenericMetricSpace X =
      ((3 : Cardinal) ≤ #X ∧ 0 < minESep X ∧ 0 < minETriangleSlack X ∧ 0 < minEAsymm X) := rfl

/-- Characterization of `IsTotallyDiscrete` via real-valued `minSep`. -/
@[simp, grind =] theorem isTotallyDiscrete_iff_minSep {X : Type*} [PseudoMetricSpace X] :
    IsTotallyDiscrete X ↔ (3 : Cardinal) ≤ #X ∧ 0 < minSep X := by
  rw [isTotallyDiscrete_def, minSep_def]
  exact and_congr_right fun h3 ↦ by
    rw [ENNReal.toReal_pos_iff, and_iff_left (minESep_lt_top (le_trans (by norm_num) h3))]

/-- A totally discrete space has cardinality at least $3$. -/
theorem IsTotallyDiscrete.three_le_mk {X : Type*} [PseudoMetricSpace X] (h : IsTotallyDiscrete X) :
    (3 : Cardinal) ≤ #X := h.1

/-- A totally discrete space has cardinality at least $2$. -/
theorem IsTotallyDiscrete.two_le_mk {X : Type*} [PseudoMetricSpace X] (h : IsTotallyDiscrete X) :
    (2 : Cardinal) ≤ #X := le_trans (by norm_num) h.1

/-- A totally discrete space is nonempty. -/
theorem IsTotallyDiscrete.nonempty {X : Type*} [PseudoMetricSpace X] (h : IsTotallyDiscrete X) :
    Nonempty X := let ⟨x, _, _, _⟩ := three_le_mk_iff.mp h.1; ⟨x⟩

/-- A totally discrete space has strictly positive real minimum separation `0 < minSep X`. -/
theorem IsTotallyDiscrete.minSep_pos {X : Type*} [PseudoMetricSpace X] (h : IsTotallyDiscrete X) :
    0 < minSep X := (isTotallyDiscrete_iff_minSep.mp h).2

/-- Characterization of `IsTotallyNonDegenerate` via real-valued
`minTriangleSlack`. -/
@[simp, grind =] theorem isTotallyNonDegenerate_iff_minTriangleSlack {X : Type*}
    [PseudoMetricSpace X] :
    IsTotallyNonDegenerate X ↔ (3 : Cardinal) ≤ #X ∧ 0 < minTriangleSlack X := by
  rw [isTotallyNonDegenerate_def, minTriangleSlack_def]
  exact and_congr_right fun h3 ↦ by rw [ENNReal.toReal_pos_iff, and_iff_left
    (minETriangleSlack_lt_top h3)]

/-- A totally non-degenerate space has strictly positive real triangle slack
`0 < minTriangleSlack X`. -/
theorem IsTotallyNonDegenerate.minTriangleSlack_pos {X : Type*} [PseudoMetricSpace X]
    (h : IsTotallyNonDegenerate X) : 0 < minTriangleSlack X :=
  (isTotallyNonDegenerate_iff_minTriangleSlack.mp h).2

/-- On a bounded pseudometric space, `IsTotallyAsymmetric` is equivalent to $3 \le \#X$ and
`0 < minAsymm X`. -/
theorem isTotallyAsymmetric_iff_minAsymm {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    IsTotallyAsymmetric X ↔ (3 : Cardinal) ≤ #X ∧ 0 < minAsymm X := by
  rw [isTotallyAsymmetric_def, minAsymm_def]
  exact and_congr_right fun h3 ↦ by
    rw [ENNReal.toReal_pos_iff, and_iff_left (minEAsymm_lt_top_of_boundedSpace
      (le_trans (by norm_num) h3))]

/-- A space is generic if and only if it is simultaneously totally discrete, totally
non-degenerate, and totally asymmetric. -/
@[simp, grind =] theorem isGenericMetricSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsGenericMetricSpace X ↔
      IsTotallyDiscrete X ∧ IsTotallyNonDegenerate X ∧ IsTotallyAsymmetric X := by
  rw [isGenericMetricSpace_def, isTotallyDiscrete_def, isTotallyNonDegenerate_def,
    isTotallyAsymmetric_def]; tauto

/-- Every generic metric space is totally discrete. -/
theorem IsGenericMetricSpace.isTotallyDiscrete {X : Type*} [PseudoMetricSpace X]
    (h : IsGenericMetricSpace X) : IsTotallyDiscrete X := (isGenericMetricSpace_iff.mp h).1

/-- Every generic metric space is totally non-degenerate. -/
theorem IsGenericMetricSpace.isTotallyNonDegenerate {X : Type*} [PseudoMetricSpace X]
    (h : IsGenericMetricSpace X) : IsTotallyNonDegenerate X := (isGenericMetricSpace_iff.mp h).2.1

/-- Every generic metric space is totally asymmetric. -/
theorem IsGenericMetricSpace.isTotallyAsymmetric {X : Type*} [PseudoMetricSpace X]
    (h : IsGenericMetricSpace X) : IsTotallyAsymmetric X := (isGenericMetricSpace_iff.mp h).2.2

end GenericPredicates

/-! ### Isometric Invariance and Positive-Homogeneity Scaling Laws -/

section IsometryAndScaling

private lemma minESep_le_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minESep X ≤ minESep Y :=
  le_minESep_iff.mpr fun y y' hyy' ↦ by
    simpa [e.symm.edist_eq] using minESep_le_edist fun h ↦ hyy' (e.symm.injective h)

/-- Isometric equivalences preserve `minESep` across universes. -/
theorem IsometryEquiv.minESep_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minESep X = minESep Y :=
  le_antisymm (minESep_le_of_isometryEquiv e) (minESep_le_of_isometryEquiv e.symm)

/-- Isometric equivalences preserve `minSep` across universes. -/
theorem IsometryEquiv.minSep_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minSep X = minSep Y := by rw [minSep_def, minSep_def, IsometryEquiv.minESep_eq e]

private lemma minETriangleSlack_le_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : minETriangleSlack X ≤ minETriangleSlack Y :=
  le_minETriangleSlack_iff.mpr fun y y' y'' ⟨h₁, h₂, h₃⟩ ↦ by
    simpa [e.symm.dist_eq] using minETriangleSlack_le
      ⟨fun h ↦ h₁ (e.symm.injective h), fun h ↦ h₂ (e.symm.injective h),
        fun h ↦ h₃ (e.symm.injective h)⟩

/-- Isometric equivalences preserve `minETriangleSlack` across universes. -/
theorem IsometryEquiv.minETriangleSlack_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : minETriangleSlack X = minETriangleSlack Y :=
  le_antisymm (minETriangleSlack_le_of_isometryEquiv e)
    (minETriangleSlack_le_of_isometryEquiv e.symm)

/-- Isometric equivalences preserve `minTriangleSlack` across universes. -/
theorem IsometryEquiv.minTriangleSlack_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : minTriangleSlack X = minTriangleSlack Y := by
  rw [minTriangleSlack_def, minTriangleSlack_def, IsometryEquiv.minETriangleSlack_eq e]

private lemma minEAsymm_le_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : minEAsymm X ≤ minEAsymm Y := by
  refine le_minEAsymm_iff.mpr fun g hg ↦ ?_
  let f : X ≃ X := e.toEquiv.trans (g.trans e.toEquiv.symm)
  have hf : f ≠ Equiv.refl X := fun h ↦ hg <| Equiv.ext fun y ↦ by
    simpa [f] using congr_arg e (Equiv.congr_fun h (e.symm y))
  refine (minEAsymm_le_mapEDistortion hf).trans (mapEDistortion_le_iff.mpr fun x x' ↦ ?_)
  have hdist2 : dist (f x) (f x') = dist (g (e x)) (g (e x')) := by
    simpa [f] using e.symm.dist_eq (g (e x)) (g (e x'))
  rw [← e.dist_eq x x', hdist2]
  exact edist_dist_le_mapEDistortion g (e x) (e x')

/-- Isometric equivalences preserve `minEAsymm` across universes. -/
theorem IsometryEquiv.minEAsymm_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minEAsymm X = minEAsymm Y :=
  le_antisymm (minEAsymm_le_of_isometryEquiv e) (minEAsymm_le_of_isometryEquiv e.symm)

/-- Isometric equivalences preserve `minAsymm` across universes. -/
theorem IsometryEquiv.minAsymm_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : minAsymm X = minAsymm Y := by
  rw [minAsymm_def, minAsymm_def, IsometryEquiv.minEAsymm_eq e]

private lemma three_le_mk_iff_of_equiv {X Y : Type*} (e : X ≃ Y) :
    (3 : Cardinal) ≤ #X ↔ (3 : Cardinal) ≤ #Y := by
  simp only [three_le_mk_iff]
  exact ⟨fun ⟨x, y, z, h₁, h₂, h₃⟩ ↦ ⟨e x, e y, e z, e.injective.ne h₁, e.injective.ne h₂,
      e.injective.ne h₃⟩,
    fun ⟨x, y, z, h₁, h₂, h₃⟩ ↦ ⟨e.symm x, e.symm y, e.symm z, e.symm.injective.ne h₁,
      e.symm.injective.ne h₂, e.symm.injective.ne h₃⟩⟩

/-- Isometric equivalences preserve `IsTotallyDiscrete`. -/
theorem IsometryEquiv.isTotallyDiscrete_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsTotallyDiscrete X ↔ IsTotallyDiscrete Y := by
  rw [isTotallyDiscrete_def, isTotallyDiscrete_def, three_le_mk_iff_of_equiv e.toEquiv,
    IsometryEquiv.minESep_eq e]

/-- Isometric equivalences preserve `IsTotallyNonDegenerate`. -/
theorem IsometryEquiv.isTotallyNonDegenerate_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsTotallyNonDegenerate X ↔ IsTotallyNonDegenerate Y := by
  rw [isTotallyNonDegenerate_def, isTotallyNonDegenerate_def, three_le_mk_iff_of_equiv e.toEquiv,
    IsometryEquiv.minETriangleSlack_eq e]

/-- Isometric equivalences preserve `IsTotallyAsymmetric`. -/
theorem IsometryEquiv.isTotallyAsymmetric_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsTotallyAsymmetric X ↔ IsTotallyAsymmetric Y := by
  rw [isTotallyAsymmetric_def, isTotallyAsymmetric_def, three_le_mk_iff_of_equiv e.toEquiv,
    IsometryEquiv.minEAsymm_eq e]

/-- Isometric equivalences preserve `IsGenericMetricSpace`. -/
theorem IsometryEquiv.isGenericMetricSpace_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : IsGenericMetricSpace X ↔ IsGenericMetricSpace Y := by
  simp only [Papers.arxiv_2203_02904.isGenericMetricSpace_iff,
    IsometryEquiv.isTotallyDiscrete_iff e, IsometryEquiv.isTotallyNonDegenerate_iff e,
    IsometryEquiv.isTotallyAsymmetric_iff e]

private def scaledMetricInvMulIso {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    ScaledMetric r⁻¹ (ScaledMetric r X) ≃ᵢ X :=
  ⟨⟨fun z ↦ z.val.val, fun z ↦ ⟨⟨z⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Isometry.of_dist_eq fun x y ↦ by
      rw [ScaledMetric.dist_eq, ScaledMetric.dist_eq, ← mul_assoc, NNReal.coe_inv,
        inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hr), one_mul]⟩

private lemma mul_minESep_le_scaledMetric (r : ℝ≥0) (X : Type*) [PseudoMetricSpace X] :
    (r : ℝ≥0∞) * minESep X ≤ minESep (ScaledMetric r X) :=
  le_minESep_iff.mpr fun x x' hxx' ↦ by
    rw [ScaledMetric.edist_eq]
    exact mul_le_mul_of_nonneg_left (minESep_le_edist fun h ↦ hxx' (ScaledMetric.ext h)) bot_le

/-- Positive-homogeneity scaling of `minESep` on `Metric.ScaledMetric r X` for $r \ne 0$. -/
theorem minESep_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minESep (ScaledMetric r X) = (r : ℝ≥0∞) * minESep X := by
  refine le_antisymm ?_ (mul_minESep_le_scaledMetric r X)
  calc
    minESep (ScaledMetric r X)
      = (r : ℝ≥0∞) * ((r⁻¹ : ℝ≥0) * minESep (ScaledMetric r X)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hr, ENNReal.coe_one, one_mul]
    _ ≤ (r : ℝ≥0∞) * minESep (ScaledMetric r⁻¹ (ScaledMetric r X)) :=
          mul_le_mul_of_nonneg_left (mul_minESep_le_scaledMetric r⁻¹ (ScaledMetric r X)) bot_le
    _ = (r : ℝ≥0∞) * minESep X := by rw [IsometryEquiv.minESep_eq (scaledMetricInvMulIso hr X)]

/-- Positive-homogeneity scaling of `minSep` on `Metric.ScaledMetric r X` for $r \ne 0$. -/
theorem minSep_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minSep (ScaledMetric r X) = (r : ℝ) * minSep X := by
  rw [minSep_def, minSep_def, minESep_scaledMetric hr, ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma mul_minETriangleSlack_le_scaledMetric (r : ℝ≥0) (X : Type*) [PseudoMetricSpace X] :
    (r : ℝ≥0∞) * minETriangleSlack X ≤ minETriangleSlack (ScaledMetric r X) := by
  refine le_minETriangleSlack_iff.mpr fun x x' x'' ⟨h₁, h₂, h₃⟩ ↦ ?_
  have hne : x.val ≠ x'.val ∧ x'.val ≠ x''.val ∧ x''.val ≠ x.val :=
    ⟨fun h ↦ h₁ (ScaledMetric.ext h), fun h ↦ h₂ (ScaledMetric.ext h),
      fun h ↦ h₃ (ScaledMetric.ext h)⟩
  simp only [ScaledMetric.dist_eq]
  rw [show (r : ℝ) * dist x.val x'.val + (r : ℝ) * dist x'.val x''.val -
      (r : ℝ) * dist x.val x''.val =
      (r : ℝ) * (dist x.val x'.val + dist x'.val x''.val - dist x.val x''.val) by ring,
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_of_nonneg_left (minETriangleSlack_le hne) bot_le

/-- Positive-homogeneity scaling of `minETriangleSlack` on `Metric.ScaledMetric r X` for
$r \ne 0$. -/
theorem minETriangleSlack_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minETriangleSlack (ScaledMetric r X) = (r : ℝ≥0∞) * minETriangleSlack X := by
  refine le_antisymm ?_ (mul_minETriangleSlack_le_scaledMetric r X)
  calc
    minETriangleSlack (ScaledMetric r X)
      = (r : ℝ≥0∞) * ((r⁻¹ : ℝ≥0) * minETriangleSlack (ScaledMetric r X)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hr, ENNReal.coe_one, one_mul]
    _ ≤ (r : ℝ≥0∞) * minETriangleSlack (ScaledMetric r⁻¹ (ScaledMetric r X)) :=
          mul_le_mul_of_nonneg_left
            (mul_minETriangleSlack_le_scaledMetric r⁻¹ (ScaledMetric r X)) bot_le
    _ = (r : ℝ≥0∞) * minETriangleSlack X := by
          rw [IsometryEquiv.minETriangleSlack_eq (scaledMetricInvMulIso hr X)]

/-- Positive-homogeneity scaling of `minTriangleSlack` on `Metric.ScaledMetric r X` for
$r \ne 0$. -/
theorem minTriangleSlack_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minTriangleSlack (ScaledMetric r X) = (r : ℝ) * minTriangleSlack X := by
  rw [minTriangleSlack_def, minTriangleSlack_def, minETriangleSlack_scaledMetric hr,
    ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma mul_minEAsymm_le_scaledMetric (r : ℝ≥0) (X : Type*) [PseudoMetricSpace X] :
    (r : ℝ≥0∞) * minEAsymm X ≤ minEAsymm (ScaledMetric r X) := by
  refine le_minEAsymm_iff.mpr fun g hg ↦ ?_
  let f : X ≃ X := (ScaledMetric.equivVal r X).symm.trans (g.trans (ScaledMetric.equivVal r X))
  have hf : f ≠ Equiv.refl X := fun h ↦ hg <| Equiv.ext fun x ↦
    ScaledMetric.ext (Equiv.congr_fun h x.val)
  have hmap : (r : ℝ≥0∞) * mapEDistortion f ≤ mapEDistortion g := by
    rw [mapEDistortion_def, ENNReal.mul_iSup]
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x' ↦ ?_
    have hed : (r : ℝ≥0∞) * edist (dist x x') (dist (f x) (f x')) =
        edist (dist (ScaledMetric.ofVal r x) (ScaledMetric.ofVal r x'))
          (dist (g (ScaledMetric.ofVal r x)) (g (ScaledMetric.ofVal r x'))) := by
      simp only [edist_dist, Real.dist_eq, ScaledMetric.dist_eq, ScaledMetric.ofVal_val, f,
        Equiv.trans_apply, ScaledMetric.equivVal_symm_apply, ScaledMetric.equivVal_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_mul r.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
    rw [hed]
    exact edist_dist_le_mapEDistortion g (ScaledMetric.ofVal r x) (ScaledMetric.ofVal r x')
  exact (mul_le_mul_of_nonneg_left (minEAsymm_le_mapEDistortion hf) bot_le).trans hmap

/-- Positive-homogeneity scaling of `minEAsymm` on `Metric.ScaledMetric r X` for
$r \ne 0$. -/
theorem minEAsymm_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minEAsymm (ScaledMetric r X) = (r : ℝ≥0∞) * minEAsymm X := by
  refine le_antisymm ?_ (mul_minEAsymm_le_scaledMetric r X)
  calc
    minEAsymm (ScaledMetric r X)
      = (r : ℝ≥0∞) * ((r⁻¹ : ℝ≥0) * minEAsymm (ScaledMetric r X)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hr, ENNReal.coe_one, one_mul]
    _ ≤ (r : ℝ≥0∞) * minEAsymm (ScaledMetric r⁻¹ (ScaledMetric r X)) :=
          mul_le_mul_of_nonneg_left (mul_minEAsymm_le_scaledMetric r⁻¹ (ScaledMetric r X)) bot_le
    _ = (r : ℝ≥0∞) * minEAsymm X := by rw [IsometryEquiv.minEAsymm_eq (scaledMetricInvMulIso hr X)]

/-- Positive-homogeneity scaling of `minAsymm` on `Metric.ScaledMetric r X` for $r \ne 0$. -/
theorem minAsymm_scaledMetric {r : ℝ≥0} (hr : r ≠ 0) (X : Type*) [PseudoMetricSpace X] :
    minAsymm (ScaledMetric r X) = (r : ℝ) * minAsymm X := by
  rw [minAsymm_def, minAsymm_def, minEAsymm_scaledMetric hr, ENNReal.toReal_mul,
    ENNReal.coe_toReal]

/-- Positive rescaling preserves `IsTotallyDiscrete`. -/
theorem isTotallyDiscrete_scaledMetric_iff (r : ℝ≥0) [NeZero r] (X : Type*)
    [PseudoMetricSpace X] : IsTotallyDiscrete (ScaledMetric r X) ↔ IsTotallyDiscrete X := by
  have hr : r ≠ 0 := NeZero.ne r
  rw [isTotallyDiscrete_def, isTotallyDiscrete_def,
    three_le_mk_iff_of_equiv (ScaledMetric.equivVal r X), minESep_scaledMetric hr,
    ENNReal.mul_pos_iff, and_iff_right (ENNReal.coe_pos.mpr (pos_of_ne_zero hr))]

/-- Positive rescaling preserves `IsTotallyNonDegenerate`. -/
theorem isTotallyNonDegenerate_scaledMetric_iff (r : ℝ≥0) [NeZero r] (X : Type*)
    [PseudoMetricSpace X] :
    IsTotallyNonDegenerate (ScaledMetric r X) ↔ IsTotallyNonDegenerate X := by
  have hr : r ≠ 0 := NeZero.ne r
  rw [isTotallyNonDegenerate_def, isTotallyNonDegenerate_def,
    three_le_mk_iff_of_equiv (ScaledMetric.equivVal r X), minETriangleSlack_scaledMetric hr,
    ENNReal.mul_pos_iff, and_iff_right (ENNReal.coe_pos.mpr (pos_of_ne_zero hr))]

/-- Positive rescaling preserves `IsTotallyAsymmetric`. -/
@[simp] theorem isTotallyAsymmetric_scaledMetric_iff (r : ℝ≥0) [NeZero r] (X : Type*)
    [PseudoMetricSpace X] : IsTotallyAsymmetric (ScaledMetric r X) ↔ IsTotallyAsymmetric X := by
  have hr : r ≠ 0 := NeZero.ne r
  rw [isTotallyAsymmetric_def, isTotallyAsymmetric_def,
    three_le_mk_iff_of_equiv (ScaledMetric.equivVal r X), minEAsymm_scaledMetric hr,
    ENNReal.mul_pos_iff, and_iff_right (ENNReal.coe_pos.mpr (pos_of_ne_zero hr))]

/-- Positive rescaling preserves `IsGenericMetricSpace`. -/
theorem isGenericMetricSpace_scaledMetric_iff (r : ℝ≥0) [NeZero r] (X : Type*)
    [PseudoMetricSpace X] : IsGenericMetricSpace (ScaledMetric r X) ↔ IsGenericMetricSpace X := by
  rw [isGenericMetricSpace_iff, isGenericMetricSpace_iff, isTotallyDiscrete_scaledMetric_iff,
    isTotallyNonDegenerate_scaledMetric_iff, isTotallyAsymmetric_scaledMetric_iff]

end IsometryAndScaling

/-! ### Correspondences and Partitions Near a Totally Discrete Space -/

section TotallyDiscretePartitions

/-- If $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < \varepsilon$, there exists a
correspondence $R \subseteq M \times X$ with $\mathrm{edis}(R) < 2\varepsilon$ (and hence finite
real distortion $\mathrm{dis}(R) < 2\varepsilon$). -/
theorem exists_correspondence_edistortion_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε) :
    ∃ R : Set (M × X), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (2 * ε) ∧
      distortion R < 2 * ε ∧ edistortion R ≠ ⊤ := by
  have hε : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hMX)
  rw [correspondenceEGHDist_def,
    ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at hMX
  have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
    rw [mul_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2, iInf_lt_iff] at hMX
  obtain ⟨R, hlt⟩ := hMX
  rw [iInf_lt_iff] at hlt
  obtain ⟨hR, hed⟩ := hlt
  have hfin : edistortion R ≠ ⊤ := (hed.trans ENNReal.ofReal_lt_top).ne
  have hdis : distortion R < 2 * ε := by
    rw [distortion_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε)]
    exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hed
  exact ⟨R, hR, hed, hdis, hfin⟩

/-- If $\varepsilon \le s(M) / 2$ and $\mathrm{edis}(R) < 2\varepsilon$, distinct points $i \ne j$
in $M$ have disjoint relational fibers $R(i) \cap R(j) = \emptyset$. -/
theorem disjoint_relImage_of_edistortion_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε : ε ≤ minSep M / 2) {R : Set (M × X)}
    (hed : edistortion R < ENNReal.ofReal (2 * ε)) {i j : M} (hij : i ≠ j) :
    Disjoint (relImage R i) (relImage R j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hlt : edist (dist i j) (dist x x) < ENNReal.ofReal (2 * ε) :=
    (edist_dist_le_edistortion hxi hxj).trans_lt hed
  have h2ε : 0 < 2 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hed)
  rw [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  have hd : dist i j < 2 * ε := (ENNReal.ofReal_lt_ofReal_iff h2ε).mp hlt
  linarith [minSep_le_dist hij]

/-- If $\varepsilon \le s(M) / 2$ and $R \subseteq M \times X$ is a correspondence with
$\mathrm{edis}(R) < 2\varepsilon$, the family $i \mapsto R(i)$ forms an $M$-indexed partition of
$X$. -/
def relImageIndexedPartition {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε : ε ≤ minSep M / 2) {R : Set (M × X)}
    (hR : IsCorrespondence R) (hed : edistortion R < ENNReal.ofReal (2 * ε)) :
    IndexedPartition (relImage R) :=
  IndexedPartition.mk' (relImage R)
    (fun _ _ hij ↦ disjoint_relImage_of_edistortion_lt hε hed hij)
    (IsCorrespondence.nonempty_relImage hR)
    hR.exists_left

/-- If $\varepsilon \le s(M) / 2$ and $R \subseteq M \times X$ is a correspondence with
$\mathrm{edis}(R) < 2\varepsilon$, the family $D_R = \{R(i) \mid i \in M\}$ is a setoid partition of
$X$. -/
theorem isPartition_range_relImage_of_edistortion_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε : ε ≤ minSep M / 2) {R : Set (M × X)}
    (hR : IsCorrespondence R) (hed : edistortion R < ENNReal.ofReal (2 * ε)) :
    Setoid.IsPartition (Set.range (relImage R)) :=
  Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        exact disjoint_relImage_of_edistortion_lt hε hed fun h ↦ hij (congr_arg (relImage R) h))
    (fun x ↦ let ⟨i, hix⟩ := hR.exists_left x; ⟨relImage R i, ⟨i, rfl⟩, hix⟩)
    (by rintro ⟨i, hi⟩; exact (IsCorrespondence.nonempty_relImage hR i).ne_empty hi)

/-- If $\mathrm{edis}(R) < 2\varepsilon$, then for any $i, j \in M$ and $x_i \in R(i)$,
$x_j \in R(j)$, $|\mathrm{dist}(x_i, x_j) - \mathrm{dist}(i, j)| < 2\varepsilon$. -/
theorem abs_dist_sub_lt_of_mem_relImage {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    {ε : ℝ} {R : Set (M × X)} (hed : edistortion R < ENNReal.ofReal (2 * ε)) {i j : M}
    {x_i x_j : X} (hxi : x_i ∈ relImage R i) (hxj : x_j ∈ relImage R j) :
    |dist x_i x_j - dist i j| < 2 * ε := by
  have hlt : edist (dist i j) (dist x_i x_j) < ENNReal.ofReal (2 * ε) :=
    (edist_dist_le_edistortion hxi hxj).trans_lt hed
  rw [edist_dist, Real.dist_eq, abs_sub_comm] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (zero_le.trans_lt hed))).mp hlt

/-- For any relation $R \subseteq M \times X$ and $i \in M$, the extended diameter of $R(i)$ is at
most $\mathrm{edis}(R)$. -/
theorem ediam_relImage_le_edistortion {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (R : Set (M × X)) (i : M) : ediam (relImage R i) ≤ edistortion R :=
  ediam_le fun x hx y hy ↦ by
    rw [show edist x y = edist (dist i i) (dist x y) by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_self, zero_sub, abs_neg,
        abs_of_nonneg dist_nonneg]]
    exact edist_dist_le_edistortion hx hy

/-- If $\mathrm{edis}(R) < 2\varepsilon$, then $\mathrm{ediam}(R(i)) < 2\varepsilon$ for every
$i \in M$. -/
theorem ediam_relImage_lt {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X] {ε : ℝ}
    {R : Set (M × X)} (hed : edistortion R < ENNReal.ofReal (2 * ε)) (i : M) :
    ediam (relImage R i) < ENNReal.ofReal (2 * ε) :=
  (ediam_relImage_le_edistortion R i).trans_lt hed

/-- If $\mathrm{edis}(R) < 2\varepsilon$, then every fiber $R(i)$ is a bounded subset of $X$. -/
theorem isBounded_relImage_of_edistortion_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} {R : Set (M × X)}
    (hed : edistortion R < ENNReal.ofReal (2 * ε)) (i : M) :
    Bornology.IsBounded (relImage R i) :=
  isBounded_iff_ediam_ne_top.mpr ((ediam_relImage_lt hed i).trans ENNReal.ofReal_lt_top).ne

/-- If $\mathrm{edis}(R) < 2\varepsilon$, then $\mathrm{diam}(R(i)) < 2\varepsilon$ for every
$i \in M$. -/
theorem diam_relImage_lt {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X] {ε : ℝ}
    {R : Set (M × X)} (hed : edistortion R < ENNReal.ofReal (2 * ε)) (i : M) :
    diam (relImage R i) < 2 * ε := by
  rw [diam, ← ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (zero_le.trans_lt hed)).le]
  exact (ENNReal.toReal_lt_toReal
    (isBounded_iff_ediam_ne_top.mp (isBounded_relImage_of_edistortion_lt hed i))
    ENNReal.ofReal_ne_top).mpr (ediam_relImage_lt hed i)

private lemma subset_relImage_of_inter {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    {ε : ℝ} (hε : ε ≤ minSep M / 4) {R R' : Set (M × X)} (hR' : IsCorrespondence R')
    (hedR : edistortion R < ENNReal.ofReal (2 * ε))
    (hedR' : edistortion R' < ENNReal.ofReal (2 * ε)) {i j : M} {x : X}
    (hxi : x ∈ relImage R i) (hxj : x ∈ relImage R' j) : relImage R i ⊆ relImage R' j := by
  intro x' hx'i
  obtain ⟨k, hx'k⟩ := hR'.exists_left x'
  by_contra hkj
  have hd_xx' := (dist_le_diam_of_mem (isBounded_relImage_of_edistortion_lt hedR i) hxi hx'i
    ).trans_lt (diam_relImage_lt hedR i)
  have hd_jk := abs_dist_sub_lt_of_mem_relImage hedR' hxj hx'k
  linarith [abs_sub_lt_iff.mp hd_jk, minSep_le_dist (fun h : j = k ↦ hkj (h ▸ hx'k))]

/-- If $\varepsilon \le s(M) / 4$ and $R, R' \subseteq M \times X$ are correspondences with
$\mathrm{edis}(R) < 2\varepsilon$ and $\mathrm{edis}(R') < 2\varepsilon$, there exists a unique
bijection $\sigma : M \simeq M$ such that $R(i) = R'(\sigma(i))$ for every $i \in M$. -/
theorem existsUnique_equiv_relImage_eq_of_le_quarter {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε : ε ≤ minSep M / 4) {R R' : Set (M × X)}
    (hR : IsCorrespondence R) (hedR : edistortion R < ENNReal.ofReal (2 * ε))
    (hR' : IsCorrespondence R') (hedR' : edistortion R' < ENNReal.ofReal (2 * ε)) :
    ∃! σ : M ≃ M, ∀ i : M, relImage R i = relImage R' (σ i) := by
  have h2ε : 0 < 2 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hedR)
  have hε2 : ε ≤ minSep M / 2 := by linarith
  let P := relImageIndexedPartition hε2 hR hedR
  let P' := relImageIndexedPartition hε2 hR' hedR'
  have heq_of_inter : ∀ {i j : M} {x : X}, x ∈ relImage R i → x ∈ relImage R' j →
      relImage R i = relImage R' j := fun hxi hxj ↦
    Set.Subset.antisymm (subset_relImage_of_inter hε hR' hedR hedR' hxi hxj)
      (subset_relImage_of_inter hε hR hedR' hedR hxj hxi)
  let toF : M → M := fun i ↦ P'.index (P.some i)
  let invF : M → M := fun j ↦ P.index (P'.some j)
  have htoF (i : M) : relImage R i = relImage R' (toF i) :=
    heq_of_inter (P.some_mem i) (P'.mem_index (P.some i))
  have hinvF (j : M) : relImage R' j = relImage R (invF j) :=
    (heq_of_inter (P.mem_index (P'.some j)) (P'.some_mem j)).symm
  let σ : M ≃ M :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ P.eq_of_mem (by rw [← hinvF (toF i), ← htoF i]; exact P.some_mem i)
        (P.some_mem i)
      right_inv := fun j ↦ P'.eq_of_mem (by rw [← htoF (invF j), ← hinvF j]; exact P'.some_mem j)
        (P'.some_mem j) }
  refine ⟨σ, htoF, fun τ hτ ↦ Equiv.ext fun i ↦ P'.eq_of_mem ?_ (P'.some_mem (σ i))⟩
  rw [← hτ i, htoF i]; exact P'.some_mem (σ i)

/-- If $\varepsilon \le s(M) / 4$, any two correspondences $R, R' \subseteq M \times X$ with
$\mathrm{edis}(R) < 2\varepsilon$ and $\mathrm{edis}(R') < 2\varepsilon$ induce the same partition
$D_R = D_{R'}$ of $X$. -/
theorem range_relImage_eq_of_le_quarter {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    {ε : ℝ} (hε : ε ≤ minSep M / 4) {R R' : Set (M × X)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (2 * ε)) (hR' : IsCorrespondence R')
    (hedR' : edistortion R' < ENNReal.ofReal (2 * ε)) :
    Set.range (relImage R) = Set.range (relImage R') := by
  obtain ⟨σ, hσ, -⟩ := existsUnique_equiv_relImage_eq_of_le_quarter hε hR hedR hR' hedR'
  ext s; exact ⟨fun ⟨i, hs⟩ ↦ ⟨σ i, hs ▸ (hσ i).symm⟩, fun ⟨j, hs⟩ ↦ ⟨σ.symm j, by simp [← hs, hσ]⟩⟩

/-- If $\varepsilon \le s(M) / 4$ and $\varepsilon < e(M) / 4$ (in $[0, \infty]$), any two
correspondences $R, R' \subseteq M \times X$ with extended distortion strictly below $2\varepsilon$
are equal. -/
theorem eq_of_isTotallyAsymmetric_of_edistortion_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε_sep : ε ≤ minSep M / 4)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 4) {R R' : Set (M × X)}
    (hR : IsCorrespondence R) (hedR : edistortion R < ENNReal.ofReal (2 * ε))
    (hR' : IsCorrespondence R') (hedR' : edistortion R' < ENNReal.ofReal (2 * ε)) :
    R = R' := by
  obtain ⟨σ, hσ, -⟩ := existsUnique_equiv_relImage_eq_of_le_quarter hε_sep hR hedR hR' hedR'
  suffices hσ_id : σ = Equiv.refl M by rw [← relImage_inj]; ext i x; simp [hσ i, hσ_id]
  by_contra hσ_ne
  have h4 : ENNReal.ofReal (4 * ε) < minEAsymm M := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)] at hε_asym
    rwa [mul_comm, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at hε_asym
  obtain ⟨i, j, hij⟩ := exists_abs_dist_sub_gt_of_lt_minEAsymm h4 hσ_ne
  obtain ⟨xi, hxi⟩ := IsCorrespondence.nonempty_relImage hR i
  obtain ⟨xj, hxj⟩ := IsCorrespondence.nonempty_relImage hR j
  have hd1 := abs_dist_sub_lt_of_mem_relImage hedR hxi hxj
  have hd2 := abs_dist_sub_lt_of_mem_relImage hedR' (hσ i ▸ hxi) (hσ j ▸ hxj)
  rw [abs_sub_comm] at hd1
  have hlt4 : |dist i j - dist (σ i) (σ j)| < 4 * ε :=
    calc
      |dist i j - dist (σ i) (σ j)|
        = |(dist i j - dist xi xj) + (dist xi xj - dist (σ i) (σ j))| := by ring_nf
      _ ≤ |dist i j - dist xi xj| + |dist xi xj - dist (σ i) (σ j)| := abs_add_le _ _
      _ < 2 * ε + 2 * ε := add_lt_add hd1 hd2
      _ = 4 * ε := by ring
  linarith

/-- Under $\varepsilon \le s(M) / 4$, $\varepsilon < e(M) / 4$, and
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < \varepsilon$, there exists a unique
correspondence $R \subseteq M \times X$ with $\mathrm{edis}(R) < 2\varepsilon$. -/
theorem existsUnique_correspondence_edistortion_lt_of_isTotallyAsymmetric {M X : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace X] {ε : ℝ} (hε_sep : ε ≤ minSep M / 4)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 4)
    (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε) :
    ∃! R : Set (M × X), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (2 * ε) := by
  obtain ⟨R, hR, hedR, -, -⟩ := exists_correspondence_edistortion_lt hMX
  exact ⟨R, ⟨hR, hedR⟩, fun R' ⟨hR', hedR'⟩ ↦
    eq_of_isTotallyAsymmetric_of_edistortion_lt hε_sep hε_asym hR' hedR' hR hedR⟩

/-- Under $\varepsilon \le s(M) / 4$ and $\varepsilon < e(M) / 4$, any correspondence
$R \subseteq M \times X$ with $\mathrm{edis}(R) < 2\varepsilon$ is uniquely determined and optimal:
$\mathrm{edis}(R) = 2 \cdot \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X)$. -/
theorem eq_and_optimal_of_isTotallyAsymmetric {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε_sep : ε ≤ minSep M / 4)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 4) {R : Set (M × X)}
    (hR : IsCorrespondence R) (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    (∀ R' : Set (M × X), IsCorrespondence R' → edistortion R' < ENNReal.ofReal (2 * ε) → R' = R) ∧
      edistortion R = 2 * correspondenceEGHDist M X := by
  have huniq (R' : Set (M × X)) (hR' : IsCorrespondence R')
      (hedR' : edistortion R' < ENNReal.ofReal (2 * ε)) : R' = R :=
    eq_of_isTotallyAsymmetric_of_edistortion_lt hε_sep hε_asym hR' hedR' hR hedR
  refine ⟨huniq, le_antisymm ?_ ?_⟩
  · by_contra hnot
    have hlt : 2 * correspondenceEGHDist M X < edistortion R := lt_of_not_ge hnot
    rw [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, iInf_lt_iff] at hlt
    obtain ⟨R', hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨hR', hedR'⟩ := hlt
    exact ((huniq R' hR' (hedR'.trans hedR)) ▸ hedR').false
  · rw [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact iInf₂_le R hR

/-- Specialization of `eq_and_optimal_of_isTotallyAsymmetric` to bounded spaces $M$ with
$2 \le \#M$ using the real invariant `minAsymm M`. -/
theorem eq_and_optimal_of_isTotallyAsymmetric_of_boundedSpace {M X : Type*} [PseudoMetricSpace M]
    [BoundedSpace M] [PseudoMetricSpace X] (hM : (2 : Cardinal) ≤ #M) {ε : ℝ}
    (hε_sep : ε ≤ minSep M / 4) (hε_asym : ε < minAsymm M / 4) {R : Set (M × X)}
    (hR : IsCorrespondence R) (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    (∀ R' : Set (M × X), IsCorrespondence R' → edistortion R' < ENNReal.ofReal (2 * ε) → R' = R) ∧
      edistortion R = 2 * correspondenceEGHDist M X := by
  have h2ε : 0 < 2 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hedR)
  have hasym : ENNReal.ofReal ε < minEAsymm M / 4 := by
    rw [← ofReal_minAsymm_of_boundedSpace hM, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hε_asym
  exact eq_and_optimal_of_isTotallyAsymmetric hε_sep hasym hR hedR

end TotallyDiscretePartitions

/-! ### Canonical Partitions and Block Decompositions of Correspondences -/

section CanonicalPartitionAndDecomposition

/-- Canonical representative correspondence $R \subseteq M \times X$ when
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < s(M) / 4$, choosing an optimal correspondence
of distortion $< s(M) / 2$ whenever one exists. -/
def canonicalCorrespondence {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) : Set (M × X) := by
  classical
  exact if h : ∃ R : Set (M × X), IsCorrespondence R ∧
      edistortion R < ENNReal.ofReal (2 * (minSep M / 4)) ∧
      edistortion R = 2 * correspondenceEGHDist M X then h.choose
    else (exists_correspondence_edistortion_lt hX).choose

/-- Canonical $M$-indexed partition $i \mapsto X_i \subseteq X$ of $X$ with respect to $M$ when
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < s(M) / 4$. -/
def canonicalIndexedPartition {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) : M → Set X :=
  relImage (canonicalCorrespondence hX)

/-- Canonical unindexed partition $D = \{X_i \mid i \in M\} \subseteq \mathcal{P}(X)$ of $X$ with
respect to $M$ when $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < s(M) / 4$. -/
def canonicalPartition {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) : Set (Set X) :=
  Set.range (canonicalIndexedPartition hX)

/-- Equational unfolding of `canonicalIndexedPartition`. -/
theorem canonicalIndexedPartition_def {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    canonicalIndexedPartition hX = relImage (canonicalCorrespondence hX) := rfl

/-- Equational unfolding of `canonicalPartition`. -/
theorem canonicalPartition_def {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    canonicalPartition hX = Set.range (canonicalIndexedPartition hX) := rfl

/-- `canonicalCorrespondence hX` is a correspondence between $M$ and $X$. -/
theorem isCorrespondence_canonicalCorrespondence {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    IsCorrespondence (canonicalCorrespondence hX) := by
  unfold canonicalCorrespondence
  split_ifs with h
  · exact h.choose_spec.1
  · exact (exists_correspondence_edistortion_lt hX).choose_spec.1

/-- `canonicalCorrespondence hX` has extended distortion strictly below $2 (s(M) / 4)$. -/
theorem edistortion_canonicalCorrespondence_lt {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    edistortion (canonicalCorrespondence hX) < ENNReal.ofReal (2 * (minSep M / 4)) := by
  unfold canonicalCorrespondence
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact (exists_correspondence_edistortion_lt hX).choose_spec.2.1

/-- `canonicalIndexedPartition hX` forms an $M$-indexed partition of $X$. -/
def canonicalPartitionIndexed {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    IndexedPartition (canonicalIndexedPartition hX) := by
  have hpos : 0 < minSep M / 4 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hX)
  exact relImageIndexedPartition (by linarith)
    (isCorrespondence_canonicalCorrespondence hX) (edistortion_canonicalCorrespondence_lt hX)

/-- `canonicalPartition hX` is a setoid partition of $X$. -/
theorem isPartition_canonicalPartition {M X : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X]
    (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4)) :
    Setoid.IsPartition (canonicalPartition hX) := by
  have hpos : 0 < minSep M / 4 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hX)
  exact isPartition_range_relImage_of_edistortion_lt (by linarith)
    (isCorrespondence_canonicalCorrespondence hX) (edistortion_canonicalCorrespondence_lt hX)

/-- Uniqueness of `canonicalPartition`: for any $\varepsilon \le s(M) / 4$ and any
correspondence $R \subseteq M \times X$ with $\mathrm{edis}(R) < 2\varepsilon$, the partition
$D_R = \{R(i) \mid i \in M\}$ coincides with `canonicalPartition hX`, and $R$ agrees with
`canonicalIndexedPartition hX` up to a unique permutation of $M$. -/
theorem existsUnique_equiv_canonicalIndexedPartition {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4))
    {ε : ℝ} (hε : ε ≤ minSep M / 4) {R : Set (M × X)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    Set.range (relImage R) = canonicalPartition hX ∧
      ∃! σ : M ≃ M, ∀ i : M, relImage R i = canonicalIndexedPartition hX (σ i) := by
  have hedR4 : edistortion R < ENNReal.ofReal (2 * (minSep M / 4)) :=
    hedR.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact ⟨range_relImage_eq_of_le_quarter le_rfl hR hedR4
      (isCorrespondence_canonicalCorrespondence hX) (edistortion_canonicalCorrespondence_lt hX),
    existsUnique_equiv_relImage_eq_of_le_quarter le_rfl hR hedR4
      (isCorrespondence_canonicalCorrespondence hX) (edistortion_canonicalCorrespondence_lt hX)⟩

private lemma exists_optimal_quarter_of_lt_minEAsymm {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4))
    (hX_asym : correspondenceEGHDist M X < minEAsymm M / 4) :
    ∃ R : Set (M × X), IsCorrespondence R ∧
      edistortion R < ENNReal.ofReal (2 * (minSep M / 4)) ∧
      edistortion R = 2 * correspondenceEGHDist M X := by
  by_cases htop : minEAsymm M = ⊤
  · obtain ⟨R, hR, hedR, -, -⟩ := exists_correspondence_edistortion_lt hX
    have hasym : ENNReal.ofReal (minSep M / 4) < minEAsymm M / 4 := by
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]; exact ENNReal.ofReal_lt_top
    exact ⟨R, hR, hedR, (eq_and_optimal_of_isTotallyAsymmetric le_rfl hasym hR hedR).2⟩
  · have hq_pos : 0 < minSep M / 4 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hX)
    have hd_fin : correspondenceEGHDist M X ≠ ⊤ := (hX.trans ENNReal.ofReal_lt_top).ne
    have hasym_eq : minEAsymm M / 4 = ENNReal.ofReal (minAsymm M / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ofReal_minAsymm htop]
    have ha_pos : 0 < minAsymm M / 4 := by
      rw [hasym_eq] at hX_asym; exact ENNReal.ofReal_pos.mp (zero_le.trans_lt hX_asym)
    set d := (correspondenceEGHDist M X).toReal
    have hd_sep : d < minSep M / 4 := by
      have hlt := (ENNReal.toReal_lt_toReal hd_fin ENNReal.ofReal_ne_top).mpr hX
      rwa [ENNReal.toReal_ofReal hq_pos.le] at hlt
    have hd_asym : d < minAsymm M / 4 := by
      rw [hasym_eq] at hX_asym
      have hlt := (ENNReal.toReal_lt_toReal hd_fin ENNReal.ofReal_ne_top).mpr hX_asym
      rwa [ENNReal.toReal_ofReal ha_pos.le] at hlt
    set u := min (minSep M / 4) (minAsymm M / 4)
    have hdu : d < u := lt_min hd_sep hd_asym
    set δ : ℝ := (d + u) / 2 with hδ_def
    have hδ_gt : d < δ := by linarith
    have hδ_sep : δ ≤ minSep M / 4 := by linarith [min_le_left (minSep M / 4) (minAsymm M / 4)]
    have hδ_asym_real : δ < minAsymm M / 4 := by
      linarith [min_le_right (minSep M / 4) (minAsymm M / 4)]
    have hδ_pos : 0 < δ := by linarith [ENNReal.toReal_nonneg (a := correspondenceEGHDist M X)]
    have hMX_δ : correspondenceEGHDist M X < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal hd_fin]; exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hδ_gt
    have hδ_asym : ENNReal.ofReal δ < minEAsymm M / 4 := by
      rw [hasym_eq]; exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hδ_asym_real
    obtain ⟨R, hR, hedR, -, -⟩ := exists_correspondence_edistortion_lt hMX_δ
    exact ⟨R, hR, hedR.trans_le (ENNReal.ofReal_le_ofReal (by linarith)),
      (eq_and_optimal_of_isTotallyAsymmetric hδ_sep hδ_asym hR hedR).2⟩

/-- When $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < e(M) / 4$, `canonicalCorrespondence hX`
is optimal: $\mathrm{edis}(\text{canonicalCorrespondence}) = 2 \cdot
\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X)$. -/
theorem edistortion_canonicalCorrespondence_eq {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4))
    (hX_asym : correspondenceEGHDist M X < minEAsymm M / 4) :
    edistortion (canonicalCorrespondence hX) = 2 * correspondenceEGHDist M X := by
  have h := exists_optimal_quarter_of_lt_minEAsymm hX hX_asym
  unfold canonicalCorrespondence
  split_ifs with h'
  · exact h'.choose_spec.2.2
  · exact False.elim (h' h)

/-- Uniqueness of the indexed canonical partition when $M$ is totally asymmetric: for any
$\varepsilon \le s(M) / 4$ with $\varepsilon < e(M) / 4$ and any correspondence
$R \subseteq M \times X$ with $\mathrm{edis}(R) < 2\varepsilon$, $R$ equals
`canonicalCorrespondence hX` and `relImage R = canonicalIndexedPartition hX`. -/
theorem eq_canonicalIndexedPartition_of_lt_minEAsymm {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] (hX : correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4))
    {ε : ℝ} (hε_sep : ε ≤ minSep M / 4) (hε_asym : ENNReal.ofReal ε < minEAsymm M / 4)
    {R : Set (M × X)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (2 * ε)) :
    R = canonicalCorrespondence hX ∧ relImage R = canonicalIndexedPartition hX := by
  have hMX_ε : correspondenceEGHDist M X < ENNReal.ofReal ε := by
    have hle : correspondenceEGHDist M X ≤ edistortion R / 2 := by
      rw [correspondenceEGHDist_def]; gcongr; exact iInf₂_le R hR
    refine hle.trans_lt ?_
    rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact hedR
  have hed_can : edistortion (canonicalCorrespondence hX) < ENNReal.ofReal (2 * ε) := by
    rw [edistortion_canonicalCorrespondence_eq hX (hMX_ε.trans hε_asym),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hMX_ε
  have heq : R = canonicalCorrespondence hX :=
    eq_of_isTotallyAsymmetric_of_edistortion_lt hε_sep hε_asym hR hedR
      (isCorrespondence_canonicalCorrespondence hX) hed_can
  exact ⟨heq, congr_arg relImage heq⟩

private lemma same_relImage_of_edistortion_lt_four_mul {M X Y : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} (hε : ε ≤ minSep M / 8)
    {R_X : Set (M × X)} (hedX : edistortion R_X < ENNReal.ofReal (2 * ε))
    {R_Y : Set (M × Y)} (hedY : edistortion R_Y < ENNReal.ofReal (2 * ε))
    {R : Set (X × Y)} (hedR : edistortion R < ENNReal.ofReal (4 * ε))
    {i j k : M} {x x' : X} {y y' : Y}
    (hx : x ∈ relImage R_X i) (hx' : x' ∈ relImage R_X i)
    (hxy : (x, y) ∈ R) (hx'y' : (x', y') ∈ R)
    (hy : y ∈ relImage R_Y j) (hy' : y' ∈ relImage R_Y k) : j = k := by
  by_contra hjk
  have h4ε : 0 < 4 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hedR)
  have hd_xx' : dist x x' < 2 * ε :=
    (dist_le_diam_of_mem (isBounded_relImage_of_edistortion_lt hedX i) hx hx').trans_lt
      (diam_relImage_lt hedX i)
  have hd_yy' := abs_dist_sub_lt_of_mem_relImage hedY hy hy'
  have hed_xy : edist (dist x x') (dist y y') < ENNReal.ofReal (4 * ε) :=
    (edist_dist_le_edistortion hxy hx'y').trans_lt hedR
  rw [edist_dist, Real.dist_eq] at hed_xy
  have hd_xy := (ENNReal.ofReal_lt_ofReal_iff h4ε).mp hed_xy
  linarith [abs_sub_lt_iff.mp hd_yy', abs_sub_lt_iff.mp hd_xy, minSep_le_dist hjk]

/-- Block decomposition of any correspondence $R \subseteq X \times Y$ with
$\mathrm{edis}(R) < 4\varepsilon$ along partitions $R_X(i) \subseteq X$ and $R_Y(j) \subseteq Y$ of
distortion $< 2\varepsilon$ when $\varepsilon \le s(M) / 8$: there exist a bijection
$\sigma : M \simeq M$ and correspondences $R_i \subseteq R_X(i) \times R_Y(\sigma(i))$ whose
pairwise disjoint ambient images union to $R$. -/
theorem decomp_correspondence_of_relImage {M X Y : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} (hε : ε ≤ minSep M / 8)
    {R_X : Set (M × X)} (hRX : IsCorrespondence R_X)
    (hedX : edistortion R_X < ENNReal.ofReal (2 * ε))
    {R_Y : Set (M × Y)} (hRY : IsCorrespondence R_Y)
    (hedY : edistortion R_Y < ENNReal.ofReal (2 * ε))
    {R : Set (X × Y)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (4 * ε)) :
    ∃ (σ : M ≃ M) (R_sub : ∀ i : M, Set (relImage R_X i × relImage R_Y (σ i))),
      (∀ i : M, IsCorrespondence (R_sub i)) ∧
        Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i) ∧
        R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i := by
  have h2ε : 0 < 2 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hedX)
  have hε2 : ε ≤ minSep M / 2 := by linarith
  let PX := relImageIndexedPartition hε2 hRX hedX
  let PY := relImageIndexedPartition hε2 hRY hedY
  let y_wit : M → Y := fun i ↦ (hR.1 (PX.some i)).choose
  have hy_wit : ∀ i : M, (PX.some i, y_wit i) ∈ R := fun i ↦ (hR.1 (PX.some i)).choose_spec
  let x_wit : M → X := fun j ↦ (hR.2 (PY.some j)).choose
  have hx_wit : ∀ j : M, (x_wit j, PY.some j) ∈ R := fun j ↦ (hR.2 (PY.some j)).choose_spec
  let toF : M → M := fun i ↦ PY.index (y_wit i)
  let invF : M → M := fun j ↦ PX.index (x_wit j)
  have h_fwd : ∀ {i : M} {x : X} {y : Y}, x ∈ relImage R_X i → (x, y) ∈ R →
      y ∈ relImage R_Y (toF i) := fun {i x y} hxi hxy ↦ by
    have heq : PY.index y = toF i :=
      same_relImage_of_edistortion_lt_four_mul hε hedX hedY hedR
        hxi (PX.some_mem i) hxy (hy_wit i) (PY.mem_index y) (PY.mem_index (y_wit i))
    exact heq ▸ PY.mem_index y
  have hedR_inv : edistortion (SetRel.inv R) < ENNReal.ofReal (4 * ε) := by rwa [edistortion_inv]
  have h_bwd : ∀ {j : M} {x : X} {y : Y}, y ∈ relImage R_Y j → (x, y) ∈ R →
      x ∈ relImage R_X (invF j) := fun {j x y} hyj hxy ↦ by
    have heq : PX.index x = invF j :=
      same_relImage_of_edistortion_lt_four_mul hε hedY hedX hedR_inv
        hyj (PY.some_mem j) hxy (hx_wit j) (PX.mem_index x) (PX.mem_index (x_wit j))
    exact heq ▸ PX.mem_index x
  let σ : M ≃ M :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦
        PX.eq_of_mem (h_bwd (PY.mem_index (y_wit i)) (hy_wit i)) (PX.some_mem i)
      right_inv := fun j ↦
        PY.eq_of_mem (h_fwd (PX.mem_index (x_wit j)) (hx_wit j)) (PY.some_mem j) }
  let R_sub : ∀ i : M, Set (relImage R_X i × relImage R_Y (σ i)) :=
    fun _ ↦ {p | (p.1.1, p.2.1) ∈ R}
  refine ⟨σ, R_sub, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun ⟨x, hxi⟩ ↦ ?_, fun ⟨y, hyi⟩ ↦ ?_⟩
    · obtain ⟨y, hxy⟩ := hR.1 x
      exact ⟨⟨y, h_fwd hxi hxy⟩, hxy⟩
    · obtain ⟨x, hxy⟩ := hR.2 y
      have hxi : x ∈ relImage R_X i := by rw [← σ.left_inv i]; exact h_bwd hyi hxy
      exact ⟨⟨x, hxi⟩, hxy⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨⟨x₁, hx₁⟩, ⟨_, _⟩⟩, _, h1⟩ ⟨⟨⟨x₂, hx₂⟩, ⟨_, _⟩⟩, _, h2⟩
    have hx1 : x₁ = x := (Prod.ext_iff.mp h1).1
    have hx2 : x₂ = x := (Prod.ext_iff.mp h2).1
    exact hij (PX.eq_of_mem (hx1 ▸ hx₁) (hx2 ▸ hx₂))
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, Subtype.exists, Prod.map_apply,
      Prod.mk.injEq, R_sub]
    constructor
    · intro hxy
      exact ⟨PX.index x, x, PX.mem_index x, y, h_fwd (PX.mem_index x) hxy, hxy, rfl, rfl⟩
    · rintro ⟨_, _, _, _, _, hxy, rfl, rfl⟩
      exact hxy

private lemma transport_decomp_along_equiv {M X Y : Type*} {P_X Q_X : M → Set X}
    {P_Y Q_Y : M → Set Y} {R : Set (X × Y)} {σ : M ≃ M}
    (σ_X : M ≃ M) (hX : ∀ i : M, Q_X i = P_X (σ_X i))
    (σ_Y : M ≃ M) (hY : ∀ j : M, Q_Y j = P_Y (σ_Y j))
    (R_sub : ∀ i : M, Set (P_X i × P_Y (σ i)))
    (hcorr : ∀ i : M, IsCorrespondence (R_sub i))
    (hdisj : Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i))
    (hunion : R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i) :
    let τ : M ≃ M := σ_X.trans (σ.trans σ_Y.symm)
    ∃ R_sub' : ∀ i : M, Set (Q_X i × Q_Y (τ i)),
      (∀ i : M, IsCorrespondence (R_sub' i)) ∧
        Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub' i) ∧
        R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub' i := by
  intro τ
  have hYτ : ∀ i : M, Q_Y (τ i) = P_Y (σ (σ_X i)) := fun i ↦ by simp [τ, hY]
  let castPair : ∀ i : M, Q_X i × Q_Y (τ i) → P_X (σ_X i) × P_Y (σ (σ_X i)) :=
    fun i p ↦ (⟨p.1.1, hX i ▸ p.1.2⟩, ⟨p.2.1, hYτ i ▸ p.2.2⟩)
  let R_sub' : ∀ i : M, Set (Q_X i × Q_Y (τ i)) := fun i ↦ {p | castPair i p ∈ R_sub (σ_X i)}
  have himg : ∀ i : M, Prod.map Subtype.val Subtype.val '' R_sub' i =
      Prod.map Subtype.val Subtype.val '' R_sub (σ_X i) := fun i ↦ by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, Subtype.exists, Prod.map_apply, Prod.mk.injEq, R_sub',
      castPair]
    constructor
    · rintro ⟨x', hx', y', hy', hmem, rfl, rfl⟩
      exact ⟨x', hX i ▸ hx', y', hYτ i ▸ hy', hmem, rfl, rfl⟩
    · rintro ⟨x', hx', y', hy', hmem, rfl, rfl⟩
      exact ⟨x', (hX i).symm ▸ hx', y', (hYτ i).symm ▸ hy', hmem, rfl, rfl⟩
  refine ⟨R_sub', fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨⟨y, hy⟩, hmem⟩ := (hcorr (σ_X i)).1 ⟨x, hX i ▸ hx⟩
      exact ⟨⟨y, (hYτ i).symm ▸ hy⟩, hmem⟩
    · obtain ⟨⟨x, hx⟩, hmem⟩ := (hcorr (σ_X i)).2 ⟨y, hYτ i ▸ hy⟩
      exact ⟨⟨x, (hX i).symm ▸ hx⟩, hmem⟩
  · rw [Function.onFun, himg i, himg j]
    exact hdisj (σ_X.injective.ne hij)
  · rw [hunion]
    ext z
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨σ_X.symm k, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨σ_X i, himg i ▸ hi⟩⟩
    rw [himg (σ_X.symm k), Equiv.apply_symm_apply]
    exact hk

/-- If $\varepsilon \le s(M) / 8$ and $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) <
\varepsilon$, then $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < s(M) / 4$. -/
theorem correspondenceEGHDist_lt_quarter_of_le_eighth {M X : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] {ε : ℝ} (hε : ε ≤ minSep M / 8)
    (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε) :
    correspondenceEGHDist M X < ENNReal.ofReal (minSep M / 4) := by
  have hpos : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hMX)
  exact hMX.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- Canonical partition decomposition near a totally discrete metric space: if $\varepsilon \le
s(M) / 8$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < \varepsilon$, and
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, Y) < \varepsilon$, then:
(1) the canonical partitions of $X$ and $Y$ with respect to $M$ are uniquely defined;
(2) there exists a correspondence $R \subseteq X \times Y$ with $\mathrm{edis}(R) < 4\varepsilon$;
(3) every such correspondence $R$ decomposes as a disjoint union $R = \bigsqcup_{i \in M} R_i$ of
correspondences $R_i \subseteq X_i \times Y_{\sigma(i)}$ for some bijection $\sigma : M \simeq M$.
-/
theorem exists_correspondence_and_decomp_of_isTotallyDiscrete {M X Y : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ}
    (hε : ε ≤ minSep M / 8)
    (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε)
    (hMY : correspondenceEGHDist M Y < ENNReal.ofReal ε) :
    let hX4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε hMX
    let hY4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε hMY
    (∀ R_X : Set (M × X), IsCorrespondence R_X →
        edistortion R_X < ENNReal.ofReal (2 * ε) →
        Set.range (relImage R_X) = canonicalPartition hX4) ∧
      (∀ R_Y : Set (M × Y), IsCorrespondence R_Y →
        edistortion R_Y < ENNReal.ofReal (2 * ε) →
        Set.range (relImage R_Y) = canonicalPartition hY4) ∧
      (∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (4 * ε)) ∧
      (∀ R : Set (X × Y), IsCorrespondence R → edistortion R < ENNReal.ofReal (4 * ε) →
        ∃ (σ : M ≃ M)
          (R_sub : ∀ i : M,
            Set (canonicalIndexedPartition hX4 i × canonicalIndexedPartition hY4 (σ i))),
          (∀ i : M, IsCorrespondence (R_sub i)) ∧
            Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i) ∧
            R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i) := by
  intro hX4 hY4
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hMX)
  have hε4 : ε ≤ minSep M / 4 := by linarith
  refine ⟨fun R_X hRX hedX ↦ (existsUnique_equiv_canonicalIndexedPartition hX4 hε4 hRX hedX).1,
    fun R_Y hRY hedY ↦ (existsUnique_equiv_canonicalIndexedPartition hY4 hε4 hRY hedY).1, ?_, ?_⟩
  · have hXY : correspondenceEGHDist X Y < ENNReal.ofReal (2 * ε) :=
      calc
        correspondenceEGHDist X Y
          ≤ correspondenceEGHDist X M + correspondenceEGHDist M Y :=
              correspondenceEGHDist_triangle X M Y
        _ = correspondenceEGHDist M X + correspondenceEGHDist M Y := by
              rw [correspondenceEGHDist_comm X M]
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := ENNReal.add_lt_add hMX hMY
        _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add hε_pos.le hε_pos.le, two_mul]
    obtain ⟨R, hR, hedR, -, -⟩ := exists_correspondence_edistortion_lt hXY
    rw [show (2 : ℝ) * (2 * ε) = 4 * ε by ring] at hedR
    exact ⟨R, hR, hedR⟩
  · intro R hR hedR
    obtain ⟨R_X, hRX, hedX, -, -⟩ := exists_correspondence_edistortion_lt hMX
    obtain ⟨R_Y, hRY, hedY, -, -⟩ := exists_correspondence_edistortion_lt hMY
    obtain ⟨σ, R_sub, hcorr, hdisj, hunion⟩ :=
      decomp_correspondence_of_relImage hε hRX hedX hRY hedY hR hedR
    obtain ⟨σ_X, hσX, -⟩ := (existsUnique_equiv_canonicalIndexedPartition hX4 hε4 hRX hedX).2
    obtain ⟨σ_Y, hσY, -⟩ := (existsUnique_equiv_canonicalIndexedPartition hY4 hε4 hRY hedY).2
    have hX_symm : ∀ i : M, canonicalIndexedPartition hX4 i = relImage R_X (σ_X.symm i) :=
      fun i ↦ by simpa using (hσX (σ_X.symm i)).symm
    have hY_symm : ∀ j : M, canonicalIndexedPartition hY4 j = relImage R_Y (σ_Y.symm j) :=
      fun j ↦ by simpa using (hσY (σ_Y.symm j)).symm
    obtain ⟨R_sub', hcorr', hdisj', hunion'⟩ :=
      transport_decomp_along_equiv σ_X.symm hX_symm σ_Y.symm hY_symm R_sub hcorr hdisj hunion
    exact ⟨σ_X.symm.trans (σ.trans σ_Y.symm.symm), R_sub', hcorr', hdisj', hunion'⟩

/-- Identity-indexed block decomposition of a correspondence $R \subseteq X \times Y$ with
$\mathrm{edis}(R) < 4\varepsilon$ when $\varepsilon \le s(M) / 8$ and $\varepsilon < e(M) / 8$
( relational form). -/
theorem id_decomp_correspondence_of_relImage {M X Y : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ} (hε_sep : ε ≤ minSep M / 8)
    (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    {R_X : Set (M × X)} (hRX : IsCorrespondence R_X)
    (hedX : edistortion R_X < ENNReal.ofReal (2 * ε))
    {R_Y : Set (M × Y)} (hRY : IsCorrespondence R_Y)
    (hedY : edistortion R_Y < ENNReal.ofReal (2 * ε))
    {R : Set (X × Y)} (hR : IsCorrespondence R)
    (hedR : edistortion R < ENNReal.ofReal (4 * ε)) :
    ∃ R_sub : ∀ i : M, Set (relImage R_X i × relImage R_Y i),
      (∀ i : M, IsCorrespondence (R_sub i)) ∧
        Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i) ∧
        R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i := by
  obtain ⟨σ, R_sub, hcorr, hdisj, hunion⟩ :=
    decomp_correspondence_of_relImage hε_sep hRX hedX hRY hedY hR hedR
  suffices hσ_id : σ = Equiv.refl M by subst hσ_id; exact ⟨R_sub, hcorr, hdisj, hunion⟩
  by_contra hσ_ne
  have h4ε : 0 < 4 * ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hedR)
  have h8 : ENNReal.ofReal (8 * ε) < minEAsymm M := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)] at hε_asym
    rwa [mul_comm, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)] at hε_asym
  obtain ⟨i, j, hij⟩ := exists_abs_dist_sub_gt_of_lt_minEAsymm h8 hσ_ne
  obtain ⟨xi, hxi⟩ := IsCorrespondence.nonempty_relImage hRX i
  obtain ⟨xj, hxj⟩ := IsCorrespondence.nonempty_relImage hRX j
  obtain ⟨⟨yi, hyi⟩, hxy_i⟩ := (hcorr i).1 ⟨xi, hxi⟩
  obtain ⟨⟨yj, hyj⟩, hxy_j⟩ := (hcorr j).1 ⟨xj, hxj⟩
  have h_mem_i : (xi, yi) ∈ R := by
    rw [hunion]; exact Set.mem_iUnion.mpr ⟨i, ⟨(⟨xi, hxi⟩, ⟨yi, hyi⟩), hxy_i, rfl⟩⟩
  have h_mem_j : (xj, yj) ∈ R := by
    rw [hunion]; exact Set.mem_iUnion.mpr ⟨j, ⟨(⟨xj, hxj⟩, ⟨yj, hyj⟩), hxy_j, rfl⟩⟩
  have hd_X := abs_dist_sub_lt_of_mem_relImage hedX hxi hxj
  have hd_Y := abs_dist_sub_lt_of_mem_relImage hedY hyi hyj
  have hed_XY : edist (dist xi xj) (dist yi yj) < ENNReal.ofReal (4 * ε) :=
    (edist_dist_le_edistortion h_mem_i h_mem_j).trans_lt hedR
  rw [edist_dist, Real.dist_eq] at hed_XY
  have hd_XY := (ENNReal.ofReal_lt_ofReal_iff h4ε).mp hed_XY
  rw [abs_sub_comm] at hd_X
  have hlt8 : |dist i j - dist (σ i) (σ j)| < 8 * ε :=
    calc
      |dist i j - dist (σ i) (σ j)|
        = |(dist i j - dist xi xj) + ((dist xi xj - dist yi yj) +
            (dist yi yj - dist (σ i) (σ j)))| := by ring_nf
      _ ≤ |dist i j - dist xi xj| +
            (|dist xi xj - dist yi yj| + |dist yi yj - dist (σ i) (σ j)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ < 2 * ε + (4 * ε + 2 * ε) := add_lt_add hd_X (add_lt_add hd_XY hd_Y)
      _ = 8 * ε := by ring
  linarith

/-- Canonical partition decomposition near a totally discrete and totally asymmetric metric
space: if $\varepsilon \le s(M) / 8$, $\varepsilon < e(M) / 8$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, X) < \varepsilon$, and
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(M, Y) < \varepsilon$, then:
(1) the $M$-indexed canonical partitions $\{X_i\}_{i \in M}$ and $\{Y_i\}_{i \in M}$ are uniquely
defined;
(2) there exists a correspondence $R \subseteq X \times Y$ with $\mathrm{edis}(R) < 4\varepsilon$;
(3) every such correspondence $R$ decomposes as $R = \bigsqcup_{i \in M} R_i$ for correspondences
$R_i \subseteq X_i \times Y_i$. -/
theorem exists_correspondence_and_id_decomp_of_isTotallyAsymmetric {M X Y : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℝ}
    (hε_sep : ε ≤ minSep M / 8) (hε_asym : ENNReal.ofReal ε < minEAsymm M / 8)
    (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε)
    (hMY : correspondenceEGHDist M Y < ENNReal.ofReal ε) :
    let hX4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε_sep hMX
    let hY4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε_sep hMY
    (∀ R_X : Set (M × X), IsCorrespondence R_X →
        edistortion R_X < ENNReal.ofReal (2 * ε) →
        relImage R_X = canonicalIndexedPartition hX4) ∧
      (∀ R_Y : Set (M × Y), IsCorrespondence R_Y →
        edistortion R_Y < ENNReal.ofReal (2 * ε) →
        relImage R_Y = canonicalIndexedPartition hY4) ∧
      (∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (4 * ε)) ∧
      (∀ R : Set (X × Y), IsCorrespondence R → edistortion R < ENNReal.ofReal (4 * ε) →
        ∃ R_sub : ∀ i : M,
            Set (canonicalIndexedPartition hX4 i × canonicalIndexedPartition hY4 i),
          (∀ i : M, IsCorrespondence (R_sub i)) ∧
            Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i) ∧
            R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i) := by
  intro hX4 hY4
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hMX)
  have hε4 : ε ≤ minSep M / 4 := by linarith
  have hasym4 : ENNReal.ofReal ε < minEAsymm M / 4 :=
    hε_asym.trans_le (ENNReal.div_le_div_left (by norm_num : (4 : ℝ≥0∞) ≤ 8) (minEAsymm M))
  have hdisc := exists_correspondence_and_decomp_of_isTotallyDiscrete hε_sep hMX hMY
  refine ⟨fun R_X hRX hedX ↦
      (eq_canonicalIndexedPartition_of_lt_minEAsymm hX4 hε4 hasym4 hRX hedX).2,
    fun R_Y hRY hedY ↦
      (eq_canonicalIndexedPartition_of_lt_minEAsymm hY4 hε4 hasym4 hRY hedY).2,
    hdisc.2.2.1, fun R hR hedR ↦ ?_⟩
  obtain ⟨R_X, hRX, hedX, -, -⟩ := exists_correspondence_edistortion_lt hMX
  obtain ⟨R_Y, hRY, hedY, -, -⟩ := exists_correspondence_edistortion_lt hMY
  rw [← (eq_canonicalIndexedPartition_of_lt_minEAsymm hX4 hε4 hasym4 hRX hedX).2,
    ← (eq_canonicalIndexedPartition_of_lt_minEAsymm hY4 hε4 hasym4 hRY hedY).2]
  exact id_decomp_correspondence_of_relImage hε_sep hε_asym hRX hedX hRY hedY hR hedR

/-- Specialization of `exists_correspondence_and_id_decomp_of_isTotallyAsymmetric` to
bounded spaces $M$ with $2 \le \#M$ using real `minAsymm M`. -/
theorem exists_correspondence_and_id_decomp_of_isTotallyAsymmetric_of_boundedSpace
    {M X Y : Type*} [PseudoMetricSpace M] [BoundedSpace M] [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hM : (2 : Cardinal) ≤ #M) {ε : ℝ}
    (hε_sep : ε ≤ minSep M / 8) (hε_asym : ε < minAsymm M / 8)
    (hMX : correspondenceEGHDist M X < ENNReal.ofReal ε)
    (hMY : correspondenceEGHDist M Y < ENNReal.ofReal ε) :
    let hX4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε_sep hMX
    let hY4 := correspondenceEGHDist_lt_quarter_of_le_eighth hε_sep hMY
    (∀ R_X : Set (M × X), IsCorrespondence R_X →
        edistortion R_X < ENNReal.ofReal (2 * ε) →
        relImage R_X = canonicalIndexedPartition hX4) ∧
      (∀ R_Y : Set (M × Y), IsCorrespondence R_Y →
        edistortion R_Y < ENNReal.ofReal (2 * ε) →
        relImage R_Y = canonicalIndexedPartition hY4) ∧
      (∃ R : Set (X × Y), IsCorrespondence R ∧ edistortion R < ENNReal.ofReal (4 * ε)) ∧
      (∀ R : Set (X × Y), IsCorrespondence R → edistortion R < ENNReal.ofReal (4 * ε) →
        ∃ R_sub : ∀ i : M,
            Set (canonicalIndexedPartition hX4 i × canonicalIndexedPartition hY4 i),
          (∀ i : M, IsCorrespondence (R_sub i)) ∧
            Pairwise (Disjoint on fun i : M ↦ Prod.map Subtype.val Subtype.val '' R_sub i) ∧
            R = ⋃ i : M, Prod.map Subtype.val Subtype.val '' R_sub i) := by
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hMX)
  have hasym : ENNReal.ofReal ε < minEAsymm M / 8 := by
    rw [← ofReal_minAsymm_of_boundedSpace hM, ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hε_asym
  exact exists_correspondence_and_id_decomp_of_isTotallyAsymmetric hε_sep hasym hMX hMY

end CanonicalPartitionAndDecomposition

end

end

end Papers.arxiv_2203_02904
