module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Definitions and Spectral Preliminaries for Spherical Two-Distance Sets

Core geometric, combinatorial, and matrix-spectral definitions for Noman and Yao,
*Spectral Conditions for Spherical Two-Distance Sets* (`arXiv:2211.12582`), built on canonical
`EuclideanSpace ℝ (Fin d)`, `Set.IsTwoDistanceSet`, `Set.IsSpherical`, `Set.AreSimilar`,
`SimpleGraph`, and `Matrix.IsHermitian.eigenvalues₀` carriers.

## Main declarations

* `Papers.«arxiv-2211.12582».longerDistance`, `shorterDistance`, `distanceRatio`: the ordered
  pairwise distances $\alpha_1 > \alpha_2 > 0$ and ratio $k = \alpha_1 / \alpha_2 > 1$ of a
  two-distance set.
* `Papers.«arxiv-2211.12582».associatedGraph`: the simple graph $G(S)$ on a two-distance set $S$
  joining pairs at the longer distance $\alpha_1$.
* `Papers.«arxiv-2211.12582».IsRepresentableWithRatio`, `IsRepresentable`,
  `IsSphericallyRepresentableWithRatio`, `IsSphericallyRepresentable`: Euclidean and spherical
  two-distance graph representability in $\mathbb{R}^d$.
* `Papers.«arxiv-2211.12582».schoenbergMatrix`, `distMatrixB`, `pinnedMatrixB'`,
  `shiftedMatrixBBar`, `spectralMatrixBBar`, `onesOrthProjMatrix`, `projectedAdjMatrix`:
  distance and spectral matrices $B'$, $B_G(k)$, $B'_G(k)$, $\overline{B_G}$, $P$, and $P A_G P$.
* `Papers.«arxiv-2211.12582».Cond1`, `Cond2`, `Cond3`, `Cond3Prime`, `Cond4`, `Cond1Bar`,
  `Cond2Bar`, `Cond3Bar`, `Cond4Bar`, `Cond5Bar`: algebraic and positive-semidefinite conditions
  characterizing Euclidean and spherical representability.
* `Papers.«arxiv-2211.12582».firstEigenvalue`, `secondEigenvalue`, `maxEigenvalue`,
  `eigenvalueMultiplicity`, `secondEigenvalueMultExclFirst`: ordered spectral invariants of $A_G$
  and $P A_G P$.

## Source correspondence

* `paper.tex`, Section `preliminaries` (L32--70, `\label{sphericalrep}`, `\label{ns}`):
  two-distance sets, distance ratio, associated graph, Euclidean and spherical representability,
  and Schoenberg's matrix $B'$.
* `paper.tex`, Section `conditions` (L78--155, `\label{eq: 1}`--`\label{eq: 4}`, `\label{eq: 3'}`):
  matrix $B_G(k)$, pinned matrix $B'_G$, and conditions `(1)`--`(4)` and `(3')`.
* `paper.tex`, Sections `Introduction`, `secondeigen`, `reduction` (L18--26, L162--170, L277--283):
  projection $P = I - \frac{1}{|V|} J$, shifted matrices $\overline{B_G}(k)$ and
  $\lambda_2 I - A_G$, conditions `(\overline{1})`--`(\overline{5})`, and spectral multiplicities.

-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators

public section

/-! ### Section 1: Two-Distance Sets, Distance Ratio, and Associated Graph -/

section GeometryDefs

private lemma isTwoDistanceSet_distances_pair {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : S.IsTwoDistanceSet) :
    ∃ α₂ α₁ : ℝ, 0 < α₂ ∧ α₂ < α₁ ∧ S.distances = {α₁, α₂} := by
  rw [Set.isTwoDistanceSet_def] at hS
  rcases hS with ⟨a, b, ha, hab, hdist, ⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩
  refine ⟨Real.sqrt a, Real.sqrt b, Real.sqrt_pos.mpr ha, Real.sqrt_lt_sqrt ha.le hab, ?_⟩
  ext r
  simp only [Set.mem_distances_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rw [dist_eq_norm]
    rcases hdist x hx y hy hxy with hsq | hsq
    · right; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    · left; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · rintro (rfl | rfl)
    · refine ⟨x₂, hx₂, y₂, hy₂, ?_, ?_⟩
      · intro heq; subst heq; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] at h2; linarith
      · rw [dist_eq_norm, ← h2, Real.sqrt_sq (norm_nonneg _)]
    · refine ⟨x₁, hx₁, y₁, hy₁, ?_, ?_⟩
      · intro heq; subst heq; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] at h1; linarith
      · rw [dist_eq_norm, ← h1, Real.sqrt_sq (norm_nonneg _)]

/-- A subset `S` of a normed space is a two-distance set if and only if the set `S.distances` of
pairwise distances between distinct points of `S` has cardinality `2`. -/
theorem isTwoDistanceSet_iff_ncard_distances_eq_two {E : Type*} [NormedAddCommGroup E]
    (S : Set E) : S.IsTwoDistanceSet ↔ S.distances.ncard = 2 := by
  constructor
  · intro hS
    rcases isTwoDistanceSet_distances_pair hS with ⟨α₂, α₁, _, hlt, heq⟩
    rw [heq, Set.ncard_pair (ne_of_gt hlt)]
  · intro hcard
    rw [Set.ncard_eq_two] at hcard
    rcases hcard with ⟨u, v, huv, heq⟩
    have hu_mem : u ∈ S.distances := by rw [heq]; simp
    have hv_mem : v ∈ S.distances := by rw [heq]; simp
    rcases Set.mem_distances_iff.mp hu_mem with ⟨x₁, hx₁, y₁, hy₁, hne₁, hdu⟩
    rcases Set.mem_distances_iff.mp hv_mem with ⟨x₂, hx₂, y₂, hy₂, hne₂, hdv⟩
    have hu_pos : 0 < u := hdu ▸ dist_pos.mpr hne₁
    have hv_pos : 0 < v := hdv ▸ dist_pos.mpr hne₂
    rw [Set.isTwoDistanceSet_def]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · refine ⟨u ^ 2, v ^ 2, sq_pos_of_pos hu_pos, pow_lt_pow_left₀ hlt hu_pos.le two_ne_zero,
        ?_, ⟨x₁, hx₁, y₁, hy₁, by rw [← dist_eq_norm, hdu]⟩,
        ⟨x₂, hx₂, y₂, hy₂, by rw [← dist_eq_norm, hdv]⟩⟩
      intro x hx y hy hxy
      have hm : dist x y ∈ S.distances := ⟨x, hx, y, hy, hxy, rfl⟩
      rw [heq] at hm
      rcases hm with h | h <;> [left; right] <;> rw [← dist_eq_norm, h]
    · refine ⟨v ^ 2, u ^ 2, sq_pos_of_pos hv_pos, pow_lt_pow_left₀ hgt hv_pos.le two_ne_zero,
        ?_, ⟨x₂, hx₂, y₂, hy₂, by rw [← dist_eq_norm, hdv]⟩,
        ⟨x₁, hx₁, y₁, hy₁, by rw [← dist_eq_norm, hdu]⟩⟩
      intro x hx y hy hxy
      have hm : dist x y ∈ S.distances := ⟨x, hx, y, hy, hxy, rfl⟩
      rw [heq] at hm
      rcases hm with h | h <;> [right; left] <;> rw [← dist_eq_norm, h]

/-- The longer pairwise distance $\alpha_1 = \sup D(S)$ of a two-distance set $S$. -/
noncomputable def longerDistance {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (_hS : S.IsTwoDistanceSet) : ℝ :=
  sSup S.distances

theorem longerDistance_def {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : longerDistance hS = sSup S.distances := by rfl

/-- The shorter pairwise distance $\alpha_2 = \inf D(S)$ of a two-distance set $S$. -/
noncomputable def shorterDistance {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (_hS : S.IsTwoDistanceSet) : ℝ :=
  sInf S.distances

theorem shorterDistance_def {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : shorterDistance hS = sInf S.distances := by rfl

/-- The distance ratio $k = \alpha_1 / \alpha_2 > 1$ of a two-distance set $S$. -/
noncomputable def distanceRatio {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : ℝ :=
  longerDistance hS / shorterDistance hS

theorem distanceRatio_def {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) :
    distanceRatio hS = longerDistance hS / shorterDistance hS := by rfl

/-- Characterization of `shorterDistance` and `longerDistance` when `S.distances = {α₁, α₂}`
with `α₂ < α₁`. -/
theorem shorterDistance_and_longerDistance_eq_of_distances_eq {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : S.IsTwoDistanceSet) {α₁ α₂ : ℝ} (hlt : α₂ < α₁)
    (hD : S.distances = {α₁, α₂}) :
    shorterDistance hS = α₂ ∧ longerDistance hS = α₁ := by
  rw [shorterDistance_def, longerDistance_def, hD]
  have hpair : ({α₁, α₂} : Set ℝ) = {α₁} ∪ {α₂} := Set.insert_eq α₁ {α₂}
  rw [hpair, csInf_union (bddBelow_singleton) (Set.singleton_nonempty α₁)
      (bddBelow_singleton) (Set.singleton_nonempty α₂),
    csSup_union (bddAbove_singleton) (Set.singleton_nonempty α₁)
      (bddAbove_singleton) (Set.singleton_nonempty α₂),
    csInf_singleton, csInf_singleton, csSup_singleton, csSup_singleton]
  exact ⟨min_eq_right hlt.le, max_eq_left hlt.le⟩

/-- For any two-distance set `S`, we have `0 < shorterDistance hS`,
`shorterDistance hS < longerDistance hS`, and
`S.distances = {longerDistance hS, shorterDistance hS}`. -/
theorem distances_eq_pair_longer_shorter {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : S.IsTwoDistanceSet) :
    0 < shorterDistance hS ∧ shorterDistance hS < longerDistance hS ∧
      S.distances = {longerDistance hS, shorterDistance hS} := by
  rcases isTwoDistanceSet_distances_pair hS with ⟨α₂, α₁, hpos, hlt, hD⟩
  rcases shorterDistance_and_longerDistance_eq_of_distances_eq hS hlt hD with ⟨hs, hl⟩
  rw [hs, hl]
  exact ⟨hpos, hlt, hD⟩

@[simp]
theorem shorterDistance_pos {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : 0 < shorterDistance hS :=
  (distances_eq_pair_longer_shorter hS).1

theorem shorterDistance_lt_longerDistance {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : shorterDistance hS < longerDistance hS :=
  (distances_eq_pair_longer_shorter hS).2.1

@[simp]
theorem longerDistance_pos {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : 0 < longerDistance hS :=
  lt_trans (shorterDistance_pos hS) (shorterDistance_lt_longerDistance hS)

@[simp]
theorem one_lt_distanceRatio {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : 1 < distanceRatio hS := by
  rw [distanceRatio_def, one_lt_div (shorterDistance_pos hS)]
  exact shorterDistance_lt_longerDistance hS

/-- Distinct points of a two-distance set `S` have distance either `longerDistance hS` or
`shorterDistance hS`. -/
theorem dist_eq_longerDistance_or_shorterDistance {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : S.IsTwoDistanceSet) {x y : E} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    dist x y = longerDistance hS ∨ dist x y = shorterDistance hS := by
  have hm : dist x y ∈ S.distances := ⟨x, hx, y, hy, hxy, rfl⟩
  rw [(distances_eq_pair_longer_shorter hS).2.2] at hm
  exact hm

/-- The associated graph $G(S)$ of a two-distance set $S$, with vertex set $S$ and edges joining
pairs of points at the longer distance $\alpha_1$. -/
def associatedGraph {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) : SimpleGraph S where
  Adj p q := dist p.1 q.1 = longerDistance hS
  symm := ⟨fun _ _ h ↦ by rwa [_root_.dist_comm]⟩
  loopless := ⟨fun p h ↦ by
    have hpos := longerDistance_pos hS
    rw [_root_.dist_self] at h
    linarith⟩

@[simp]
theorem associatedGraph_adj {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) (p q : S) :
    (associatedGraph hS).Adj p q ↔ dist p.1 q.1 = longerDistance hS := by rfl

/-- Non-adjacent distinct vertices of `associatedGraph hS` lie at `shorterDistance hS`. -/
theorem dist_eq_shorterDistance_of_not_adj {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.IsTwoDistanceSet) {p q : S} (hpq : p ≠ q) (hnadj : ¬ (associatedGraph hS).Adj p q) :
    dist p.1 q.1 = shorterDistance hS := by
  rw [associatedGraph_adj] at hnadj
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  rcases dist_eq_longerDistance_or_shorterDistance hS p.2 q.2 hne with hl | hs
  · exact absurd hl hnadj
  · exact hs

/-- A graph `G` is representable in $\mathbb{R}^d$ with distance ratio `k > 1` if there exists a
two-distance set $S \subseteq \mathbb{R}^d$ with distance ratio `k` whose associated graph $G(S)$
is isomorphic to `G`. -/
def IsRepresentableWithRatio {V : Type*} (G : SimpleGraph V) (d : ℕ) (k : ℝ) : Prop :=
  1 < k ∧ ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
    distanceRatio hS = k ∧ Nonempty (G ≃g associatedGraph hS)

theorem isRepresentableWithRatio_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (k : ℝ) :
    IsRepresentableWithRatio G d k ↔
      1 < k ∧ ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
        distanceRatio hS = k ∧ Nonempty (G ≃g associatedGraph hS) := by rfl

/-- A graph `G` is representable in $\mathbb{R}^d$ if it is representable in $\mathbb{R}^d$ with
some distance ratio `k > 1`. -/
def IsRepresentable {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ k : ℝ, IsRepresentableWithRatio G d k

theorem isRepresentable_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    IsRepresentable G d ↔ ∃ k : ℝ, IsRepresentableWithRatio G d k := by rfl

/-- A two-distance set $S \subseteq \mathbb{R}^d$ is spherical if all its points lie on a common
sphere in $\mathbb{R}^d$. -/
def IsSphericalTwoDistanceSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.IsTwoDistanceSet ∧ S.IsSpherical

theorem isSphericalTwoDistanceSet_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSphericalTwoDistanceSet S ↔ S.IsTwoDistanceSet ∧ S.IsSpherical := by rfl

/-- A two-distance set is spherical if and only if it is contained in a Euclidean sphere
`Metric.sphere c r` of strictly positive radius `r > 0`. -/
theorem isSpherical_iff_subset_sphere_pos {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hS : S.IsTwoDistanceSet) :
    S.IsSpherical ↔ ∃ (c : E) (r : ℝ), 0 < r ∧ S ⊆ Metric.sphere c r := by
  rw [Set.isSpherical_def]
  constructor
  · rintro ⟨c, t, hst⟩
    rw [Set.isSphericalOn_def] at hst
    rcases isTwoDistanceSet_distances_pair hS with ⟨α₂, α₁, _, _, hD⟩
    have hm : α₂ ∈ S.distances := by rw [hD]; simp
    rcases Set.mem_distances_iff.mp hm with ⟨x, hx, y, hy, hxy, _⟩
    have ht_pos : 0 < t := by
      rcases lt_or_ge 0 t with ht | ht
      · exact ht
      · have hx0 : ‖x - c‖ ^ 2 ≤ 0 := (hst x hx).le.trans ht
        have hy0 : ‖y - c‖ ^ 2 ≤ 0 := (hst y hy).le.trans ht
        have hxc : x = c := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - c)]))
        have hyc : y = c := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - c)]))
        exact absurd (hxc.trans hyc.symm) hxy
    refine ⟨c, Real.sqrt t, Real.sqrt_pos.mpr ht_pos, fun z hz ↦ ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (z - c)), hst z hz]
  · rintro ⟨c, r, _, hsub⟩
    refine ⟨c, r ^ 2, ?_⟩
    rw [Set.isSphericalOn_def]
    intro z hz
    have hz' := hsub hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz'
    rw [hz']

/-- A graph `G` has a spherical representation in $\mathbb{R}^d$ with distance ratio `k > 1` if
there exists a spherical two-distance set $S \subseteq \mathbb{R}^d$ with ratio `k` whose
associated graph $G(S)$ is isomorphic to `G`. -/
def IsSphericallyRepresentableWithRatio {V : Type*} (G : SimpleGraph V) (d : ℕ) (k : ℝ) : Prop :=
  1 < k ∧ ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
    S.IsSpherical ∧ distanceRatio hS = k ∧ Nonempty (G ≃g associatedGraph hS)

theorem isSphericallyRepresentableWithRatio_def {V : Type*} (G : SimpleGraph V) (d : ℕ) (k : ℝ) :
    IsSphericallyRepresentableWithRatio G d k ↔
      1 < k ∧ ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
        S.IsSpherical ∧ distanceRatio hS = k ∧ Nonempty (G ≃g associatedGraph hS) := by rfl

/-- Every spherical representation with ratio `k` is a Euclidean representation with ratio `k`. -/
theorem IsSphericallyRepresentableWithRatio.isRepresentableWithRatio {V : Type*}
    {G : SimpleGraph V} {d : ℕ} {k : ℝ} (h : IsSphericallyRepresentableWithRatio G d k) :
    IsRepresentableWithRatio G d k := by
  rcases isSphericallyRepresentableWithRatio_def G d k |>.mp h with ⟨hk, S, hS, _, hr, he⟩
  exact (isRepresentableWithRatio_def G d k).mpr ⟨hk, S, hS, hr, he⟩

/-- A graph `G` is spherically representable in $\mathbb{R}^d$ if there exists a spherical
two-distance set $S \subseteq \mathbb{R}^d$ whose associated graph is isomorphic to `G`. -/
def IsSphericallyRepresentable {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
    S.IsSpherical ∧ Nonempty (G ≃g associatedGraph hS)

theorem isSphericallyRepresentable_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    IsSphericallyRepresentable G d ↔
      ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.IsTwoDistanceSet),
        S.IsSpherical ∧ Nonempty (G ≃g associatedGraph hS) := by rfl

@[simp]
theorem exists_isSphericallyRepresentableWithRatio_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    (∃ k : ℝ, IsSphericallyRepresentableWithRatio G d k) ↔ IsSphericallyRepresentable G d := by
  rw [isSphericallyRepresentable_def]
  constructor
  · rintro ⟨k, hk⟩
    rcases (isSphericallyRepresentableWithRatio_def G d k).mp hk with ⟨_, S, hS, hsph, _, he⟩
    exact ⟨S, hS, hsph, he⟩
  · rintro ⟨S, hS, hsph, he⟩
    refine ⟨distanceRatio hS, (isSphericallyRepresentableWithRatio_def G d _).mpr ?_⟩
    exact ⟨one_lt_distanceRatio hS, S, hS, hsph, rfl, he⟩

/-- Every spherically representable graph is representable in $\mathbb{R}^d$. -/
theorem IsSphericallyRepresentable.isRepresentable {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : IsSphericallyRepresentable G d) : IsRepresentable G d := by
  rcases (exists_isSphericallyRepresentableWithRatio_iff G d).mpr h with ⟨k, hk⟩
  exact (isRepresentable_def G d).mpr ⟨k, hk.isRepresentableWithRatio⟩

end GeometryDefs

/-! ### Section 2: Schoenberg Matrix, Distance Matrices, and Orthogonal Projections -/

section MatrixDefs

/-- Schoenberg's $(n-1) \times (n-1)$ bordered-distance matrix $B'$ for an $n$-point distance table
$(m_{ij})_{i,j \in \mathrm{Fin}(m+1)}$, with entries
$b'_{ij} = m_{0, i+1}^2 + m_{0, j+1}^2 - m_{i+1, j+1}^2$. -/
def schoenbergMatrix {m : ℕ} (distTable : Fin (m + 1) → Fin (m + 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ distTable 0 i.succ ^ 2 + distTable 0 j.succ ^ 2 - distTable i.succ j.succ ^ 2

theorem schoenbergMatrix_def {m : ℕ} (distTable : Fin (m + 1) → Fin (m + 1) → ℝ) :
    schoenbergMatrix distTable = Matrix.of fun i j ↦
      distTable 0 i.succ ^ 2 + distTable 0 j.succ ^ 2 - distTable i.succ j.succ ^ 2 := by rfl

@[simp]
theorem schoenbergMatrix_apply {m : ℕ} (distTable : Fin (m + 1) → Fin (m + 1) → ℝ)
    (i j : Fin m) :
    schoenbergMatrix distTable i j =
      distTable 0 i.succ ^ 2 + distTable 0 j.succ ^ 2 - distTable i.succ j.succ ^ 2 := by rfl

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^V$. -/
def onesVec (V : Type*) : V → ℝ := fun _ ↦ 1

theorem onesVec_def (V : Type*) : onesVec V = fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply (V : Type*) (v : V) : onesVec V v = 1 := by rfl

/-- The hyperplane $\mathbf{1}^\perp = \{w \in \mathbb{R}^V \mid \sum_v w_v = 0\}$ orthogonal to
the all-ones vector. -/
def onesOrthSubmodule (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {w : V → ℝ | w ⬝ᵥ onesVec V = 0}
  add_mem' {u v} hu hv := by change (u + v) ⬝ᵥ onesVec V = 0; rw [add_dotProduct, hu, hv, add_zero]
  zero_mem' := by change (0 : V → ℝ) ⬝ᵥ onesVec V = 0; simp
  smul_mem' c {v} hv := by change (c • v) ⬝ᵥ onesVec V = 0; rw [smul_dotProduct, hv, smul_zero]

@[simp]
theorem mem_onesOrthSubmodule_iff {V : Type*} [Fintype V] (w : V → ℝ) :
    w ∈ onesOrthSubmodule V ↔ ∑ v : V, w v = 0 := by
  change w ⬝ᵥ onesVec V = 0 ↔ ∑ v : V, w v = 0
  simp [dotProduct]

theorem dotProduct_onesVec_of_mem_onesOrthSubmodule {V : Type*} [Fintype V] {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) : w ⬝ᵥ onesVec V = 0 := by
  rw [dotProduct, onesVec_def]
  simpa using mem_onesOrthSubmodule_iff w |>.mp hw

theorem onesVec_dotProduct_of_mem_onesOrthSubmodule {V : Type*} [Fintype V] {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) : onesVec V ⬝ᵥ w = 0 := by
  rw [dotProduct_comm]
  exact dotProduct_onesVec_of_mem_onesOrthSubmodule hw

/-- The all-ones matrix $J \in \mathbb{R}^{V \times V}$. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (V : Type*) : allOnesMatrix V = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem allOnesMatrix_apply (V : Type*) (u v : V) : allOnesMatrix V u v = 1 := by rfl

@[simp]
theorem allOnesMatrix_transpose (V : Type*) : (allOnesMatrix V)ᵀ = allOnesMatrix V := by
  ext u v; simp

theorem isHermitian_allOnesMatrix (V : Type*) : (allOnesMatrix V).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact allOnesMatrix_transpose V

@[simp]
theorem allOnesMatrix_mulVec {V : Type*} [Fintype V] (w : V → ℝ) :
    allOnesMatrix V *ᵥ w = (∑ v : V, w v) • onesVec V := by
  ext u
  simp [Matrix.mulVec, dotProduct]

theorem allOnesMatrix_mulVec_of_mem_onesOrthSubmodule {V : Type*} [Fintype V] {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) : allOnesMatrix V *ᵥ w = 0 := by
  rw [allOnesMatrix_mulVec, (mem_onesOrthSubmodule_iff w).mp hw, zero_smul]

@[simp]
theorem allOnesMatrix_mul_allOnesMatrix {V : Type*} [Fintype V] :
    allOnesMatrix V * allOnesMatrix V = (Fintype.card V : ℝ) • allOnesMatrix V := by
  ext u v
  simp [Matrix.mul_apply]

/-- The orthogonal projection matrix $P = I - \frac{1}{|V|} J$ onto $\mathbf{1}^\perp$. -/
noncomputable def onesOrthProjMatrix (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  1 - (1 / (Fintype.card V : ℝ)) • allOnesMatrix V

theorem onesOrthProjMatrix_def (V : Type*) [Fintype V] [DecidableEq V] :
    onesOrthProjMatrix V = 1 - (1 / (Fintype.card V : ℝ)) • allOnesMatrix V := by rfl

@[simp]
theorem onesOrthProjMatrix_transpose (V : Type*) [Fintype V] [DecidableEq V] :
    (onesOrthProjMatrix V)ᵀ = onesOrthProjMatrix V := by
  simp [onesOrthProjMatrix_def]

theorem isHermitian_onesOrthProjMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    (onesOrthProjMatrix V).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact onesOrthProjMatrix_transpose V

@[simp]
theorem onesOrthProjMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    onesOrthProjMatrix V * onesOrthProjMatrix V = onesOrthProjMatrix V := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [onesOrthProjMatrix_def, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, allOnesMatrix_mul_allOnesMatrix, smul_smul]
  have h1 : 1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      1 / (Fintype.card V : ℝ) := by field_simp
  rw [h1, sub_sub, add_sub_cancel]

@[simp]
theorem onesOrthProjMatrix_mulVec_onesVec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    onesOrthProjMatrix V *ᵥ onesVec V = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u
  rw [onesOrthProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, allOnesMatrix_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, onesVec_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

theorem onesOrthProjMatrix_mulVec_of_mem_onesOrthSubmodule {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℝ} (hw : w ∈ onesOrthSubmodule V) :
    onesOrthProjMatrix V *ᵥ w = w := by
  rw [onesOrthProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
    allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, smul_zero, sub_zero]

theorem onesOrthProjMatrix_mulVec_mem_onesOrthSubmodule {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (v : V → ℝ) :
    onesOrthProjMatrix V *ᵥ v ∈ onesOrthSubmodule V := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_onesOrthSubmodule_iff, onesOrthProjMatrix_def, sub_mulVec, one_mulVec, smul_mulVec,
    allOnesMatrix_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The negative squared-distance matrix $B_G(k)$ of a graph $G$ at ratio $k$, with diagonal $0$,
off-diagonal $-k^2$ on edges, and $-1$ on non-edges. -/
def distMatrixB {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if G.Adj i j then -(k ^ 2) else -1

theorem distMatrixB_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) :
    distMatrixB G k =
      Matrix.of fun i j ↦ if i = j then 0 else if G.Adj i j then -(k ^ 2) else -1 := by rfl

@[simp]
theorem distMatrixB_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) (i j : V) :
    distMatrixB G k i j = if i = j then 0 else if G.Adj i j then -(k ^ 2) else -1 := by rfl

@[simp]
theorem distMatrixB_transpose {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) : (distMatrixB G k)ᵀ = distMatrixB G k := by
  ext i j
  simp only [transpose_apply, distMatrixB_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hij' : i ≠ j := Ne.symm hij
    simp [hij, hij', adj_comm]

theorem isHermitian_distMatrixB {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) : (distMatrixB G k).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact distMatrixB_transpose G k

/-- Algebraic identity $B_G(k) = I - J - (k^2 - 1) A_G$. -/
theorem distMatrixB_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) :
    distMatrixB G k = 1 - allOnesMatrix V - (k ^ 2 - 1) • G.adjMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j
    · simp [hij, hadj]; ring
    · simp [hij, hadj]

/-- The vertex-pinned operator $I - e_{v_0} \mathbf{1}^T$ sending $v$ to $v - (\sum_u v_u) e_{v_0}$
used in $B'_G = (I - \mathbf{1} e_{v_0}^T) B_G (I - e_{v_0} \mathbf{1}^T)$. -/
def pinRightMatrix {V : Type*} [DecidableEq V] (v₀ : V) : Matrix V V ℝ :=
  1 - Matrix.of fun i _ ↦ if i = v₀ then 1 else 0

theorem pinRightMatrix_def {V : Type*} [DecidableEq V] (v₀ : V) :
    pinRightMatrix v₀ = 1 - Matrix.of fun i _ ↦ if i = v₀ then 1 else 0 := by rfl

@[simp]
theorem pinRightMatrix_apply {V : Type*} [DecidableEq V] (v₀ i j : V) :
    pinRightMatrix v₀ i j = (if i = j then 1 else 0) - if i = v₀ then 1 else 0 := by
  simp [pinRightMatrix_def, Matrix.one_apply]

/-- The pinned Schoenberg-type matrix
$B'_G(v_0, k) = (I - \mathbf{1} e_{v_0}^T) B_G(k) (I - e_{v_0} \mathbf{1}^T)$ on $V$. -/
def pinnedMatrixB' {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (k : ℝ) : Matrix V V ℝ :=
  (pinRightMatrix v₀)ᵀ * distMatrixB G k * pinRightMatrix v₀

theorem pinnedMatrixB'_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    pinnedMatrixB' G v₀ k = (pinRightMatrix v₀)ᵀ * distMatrixB G k * pinRightMatrix v₀ := by rfl

@[simp]
theorem pinnedMatrixB'_transpose {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    (pinnedMatrixB' G v₀ k)ᵀ = pinnedMatrixB' G v₀ k := by
  simp [pinnedMatrixB'_def, Matrix.mul_assoc]

theorem isHermitian_pinnedMatrixB' {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (k : ℝ) :
    (pinnedMatrixB' G v₀ k).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact pinnedMatrixB'_transpose G v₀ k

/-- The shifted matrix $\overline{B_G}(k) = \frac{1}{k^2 - 1} (B_G(k) + J)$. -/
noncomputable def shiftedMatrixBBar {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) : Matrix V V ℝ :=
  (1 / (k ^ 2 - 1)) • (distMatrixB G k + allOnesMatrix V)

theorem shiftedMatrixBBar_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) :
    shiftedMatrixBBar G k = (1 / (k ^ 2 - 1)) • (distMatrixB G k + allOnesMatrix V) := by rfl

@[simp]
theorem shiftedMatrixBBar_transpose {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℝ) :
    (shiftedMatrixBBar G k)ᵀ = shiftedMatrixBBar G k := by
  simp [shiftedMatrixBBar_def]

/-- For `k ^ 2 - 1 ≠ 0` (in particular `k > 1`), $\overline{B_G}(k) = \frac{1}{k^2 - 1} I - A_G$. -/
theorem shiftedMatrixBBar_eq_sub_adjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℝ} (hk : k ^ 2 - 1 ≠ 0) :
    shiftedMatrixBBar G k = (1 / (k ^ 2 - 1)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  ext i j
  rw [shiftedMatrixBBar_def, distMatrixB_eq]
  change (1 / (k ^ 2 - 1)) *
      ((1 : Matrix V V ℝ) i j - allOnesMatrix V i j - (k ^ 2 - 1) * G.adjMatrix ℝ i j +
        allOnesMatrix V i j) =
    (1 / (k ^ 2 - 1)) * (1 : Matrix V V ℝ) i j - G.adjMatrix ℝ i j
  field_simp
  ring

end MatrixDefs

/-! ### Section 3: Spectral Invariants and Equivalence Conditions -/

section ConditionsFintypeDec

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Condition `(1)`: for all $w \in \mathbf{1}^\perp$, $w^T B_G(k) w \ge 0$. -/
def Cond1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : Prop :=
  ∀ w ∈ onesOrthSubmodule V, 0 ≤ w ⬝ᵥ (distMatrixB G k *ᵥ w)

theorem cond1_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    Cond1 G k ↔ ∀ w ∈ onesOrthSubmodule V, 0 ≤ w ⬝ᵥ (distMatrixB G k *ᵥ w) := by rfl

/-- Condition `(2)`: there exists a nonzero $w \in \mathbf{1}^\perp$ and $\gamma \in \mathbb{R}$
such that $B_G(k) w = \gamma \mathbf{1}$. -/
def Cond2 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : Prop :=
  ∃ w ∈ onesOrthSubmodule V, w ≠ 0 ∧ ∃ γ : ℝ, distMatrixB G k *ᵥ w = γ • onesVec V

theorem cond2_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    Cond2 G k ↔
      ∃ w ∈ onesOrthSubmodule V, w ≠ 0 ∧ ∃ γ : ℝ, distMatrixB G k *ᵥ w = γ • onesVec V := by rfl

/-- The polynomial $\det(X \cdot J + B) \in \mathbb{R}[X]$ appearing in Condition `(3)`. -/
noncomputable def detPencilPoly (B : Matrix V V ℝ) : Polynomial ℝ :=
  ((Polynomial.X : Polynomial ℝ) • (allOnesMatrix V).map Polynomial.C +
    B.map Polynomial.C).det

theorem detPencilPoly_def (B : Matrix V V ℝ) :
    detPencilPoly B =
      ((Polynomial.X : Polynomial ℝ) • (allOnesMatrix V).map Polynomial.C +
        B.map Polynomial.C).det := by rfl

@[simp]
theorem eval_detPencilPoly (B : Matrix V V ℝ) (x : ℝ) :
    (detPencilPoly B).eval x = (x • allOnesMatrix V + B).det := by
  rw [detPencilPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Condition `(3)`: $\det(X \cdot J + B_G(k))$ is the zero polynomial in $\mathbb{R}[X]$. -/
def Cond3 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : Prop :=
  detPencilPoly (distMatrixB G k) = 0

theorem cond3_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    Cond3 G k ↔ detPencilPoly (distMatrixB G k) = 0 := by rfl

/-- Condition `(3')`: $\det(B_G(k)) = 0$. -/
def Cond3Prime (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : Prop :=
  (distMatrixB G k).det = 0

theorem cond3Prime_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) :
    Cond3Prime G k ↔ (distMatrixB G k).det = 0 := by rfl

/-- Condition `(\overline{3})` for a matrix $M$: $\det(M) = 0$. -/
def Cond3Bar (M : Matrix V V ℝ) : Prop := M.det = 0

theorem cond3Bar_def (M : Matrix V V ℝ) : Cond3Bar M ↔ M.det = 0 := by rfl

end ConditionsFintypeDec

section ConditionsPosSemidef

/-- Condition `(4)`: there exists $r_0 \in \mathbb{R}$ such that $r J + B_G(k)$ is positive
semidefinite for all $r \ge r_0$. -/
def Cond4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) : Prop :=
  ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → (r • allOnesMatrix V + distMatrixB G k).PosSemidef

theorem cond4_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) :
    Cond4 G k ↔
      ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → (r • allOnesMatrix V + distMatrixB G k).PosSemidef := by rfl

/-- Condition `(\overline{1})` for a matrix $M$: $w^T M w \ge 0$ for all
$w \in \mathbf{1}^\perp$. -/
def Cond1Bar {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Prop :=
  ∀ w ∈ onesOrthSubmodule V, 0 ≤ w ⬝ᵥ (M *ᵥ w)

theorem cond1Bar_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Cond1Bar M ↔ ∀ w ∈ onesOrthSubmodule V, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by rfl

/-- Condition `(\overline{2})` for a matrix $M$: there exists nonzero $w \in \mathbf{1}^\perp$ and
$\gamma \in \mathbb{R}$ with $M w = \gamma \mathbf{1}$. -/
def Cond2Bar {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Prop :=
  ∃ w ∈ onesOrthSubmodule V, w ≠ 0 ∧ ∃ γ : ℝ, M *ᵥ w = γ • onesVec V

theorem cond2Bar_def {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Cond2Bar M ↔ ∃ w ∈ onesOrthSubmodule V, w ≠ 0 ∧ ∃ γ : ℝ, M *ᵥ w = γ • onesVec V := by rfl

/-- Condition `(\overline{4})` for a matrix $M$: there exists $r_0 \in \mathbb{R}$ such that
$r J + M \succeq 0$ for all $r \ge r_0$. -/
def Cond4Bar {V : Type*} (M : Matrix V V ℝ) : Prop :=
  ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → (r • allOnesMatrix V + M).PosSemidef

theorem cond4Bar_def {V : Type*} (M : Matrix V V ℝ) :
    Cond4Bar M ↔ ∃ r₀ : ℝ, ∀ r : ℝ, r₀ ≤ r → (r • allOnesMatrix V + M).PosSemidef := by rfl

end ConditionsPosSemidef

section SpectralInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Largest eigenvalue $\mu_{\max}(M)$ of a real symmetric matrix $M$ on a nonempty index set. -/
noncomputable def maxEigenvalue {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hV : 1 ≤ Fintype.card V) : ℝ :=
  hM.eigenvalues₀ ⟨0, hV⟩

theorem maxEigenvalue_def {M : Matrix V V ℝ} (hM : M.IsHermitian) (hV : 1 ≤ Fintype.card V) :
    maxEigenvalue hM hV = hM.eigenvalues₀ ⟨0, hV⟩ := by rfl

/-- Multiplicity of a real number $\mu$ in the spectrum of a real symmetric matrix $M$. -/
noncomputable def eigenvalueMultiplicity {M : Matrix V V ℝ} (hM : M.IsHermitian) (μ : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hM.eigenvalues₀ i = μ).card

theorem eigenvalueMultiplicity_def {M : Matrix V V ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    eigenvalueMultiplicity hM μ =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hM.eigenvalues₀ i = μ).card := by rfl

/-- The spectral multiplicity of $\mu$ in a real symmetric matrix $M$ equals the root multiplicity
`M.charpoly.roots.count μ`. -/
theorem eigenvalueMultiplicity_eq_count_roots {M : Matrix V V ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    eigenvalueMultiplicity hM μ = M.charpoly.roots.count μ := by
  rw [eigenvalueMultiplicity_def, hM.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Geometric multiplicity identity: `eigenvalueMultiplicity hM μ` equals the dimension of the
$\mu$-eigenspace of `Matrix.toEuclideanLin M`. -/
theorem eigenvalueMultiplicity_eq_finrank_eigenspace {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (μ : ℝ) :
    eigenvalueMultiplicity hM μ =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) μ) := by
  rw [eigenvalueMultiplicity_eq_count_roots,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
      finrank_euclideanSpace μ,
    hM.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Largest eigenvalue $\lambda_1$ of the adjacency matrix $A_G$. -/
noncomputable def firstEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 1 ≤ Fintype.card V) : ℝ :=
  G.adjEigenvalues ⟨0, hV⟩

theorem firstEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1 ≤ Fintype.card V) :
    firstEigenvalue G hV = G.adjEigenvalues ⟨0, hV⟩ := by rfl

/-- Second largest eigenvalue $\lambda_2$ of the adjacency matrix $A_G$. -/
noncomputable def secondEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : ℝ :=
  G.adjEigenvalues ⟨1, hV⟩

theorem secondEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    secondEigenvalue G hV = G.adjEigenvalues ⟨1, hV⟩ := by rfl

theorem secondEigenvalue_le_firstEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    secondEigenvalue G hV ≤ firstEigenvalue G (by omega) := by
  rw [secondEigenvalue_def, firstEigenvalue_def]
  exact G.adjEigenvalues_antitone (show (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ ⟨1, hV⟩ from
    Fin.mk_le_mk.mpr (Nat.zero_le 1))

/-- The spectral matrix $\overline{B_G} = \lambda_2 I - A_G$. -/
noncomputable def spectralMatrixBBar (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : Matrix V V ℝ :=
  secondEigenvalue G hV • (1 : Matrix V V ℝ) - G.adjMatrix ℝ

theorem spectralMatrixBBar_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    spectralMatrixBBar G hV = secondEigenvalue G hV • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by rfl

@[simp]
theorem spectralMatrixBBar_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    (spectralMatrixBBar G hV)ᵀ = spectralMatrixBBar G hV := by
  rw [spectralMatrixBBar_def, transpose_sub, transpose_smul, transpose_one,
    (G.isSymm_adjMatrix (α := ℝ)).eq]

theorem isHermitian_spectralMatrixBBar (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    (spectralMatrixBBar G hV).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact spectralMatrixBBar_transpose G hV

/-- Condition `(\overline{5})`: $\mathbf{1}^T A_G w = 0$ for all $w \in \mathbf{1}^\perp$ such that
$w^T (\lambda_2 I - A_G) w = 0$. -/
def Cond5Bar (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) : Prop :=
  ∀ w ∈ onesOrthSubmodule V,
    w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 → onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = 0

theorem cond5Bar_def (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    Cond5Bar G hV ↔
      ∀ w ∈ onesOrthSubmodule V,
        w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 → onesVec V ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = 0 := by rfl

/-- Projected adjacency matrix $P A_G P$, where $P = I - \frac{1}{|V|} J$. -/
noncomputable def projectedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  onesOrthProjMatrix V * G.adjMatrix ℝ * onesOrthProjMatrix V

theorem projectedAdjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    projectedAdjMatrix G = onesOrthProjMatrix V * G.adjMatrix ℝ * onesOrthProjMatrix V := by rfl

@[simp]
theorem projectedAdjMatrix_transpose (G : SimpleGraph V) [DecidableRel G.Adj] :
    (projectedAdjMatrix G)ᵀ = projectedAdjMatrix G := by
  rw [projectedAdjMatrix_def, transpose_mul, transpose_mul, onesOrthProjMatrix_transpose,
    (G.isSymm_adjMatrix (α := ℝ)).eq, Matrix.mul_assoc]

theorem isHermitian_projectedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (projectedAdjMatrix G).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact projectedAdjMatrix_transpose G

/-- Multiplicity of $\lambda_2$ in $A_G$, excluding $\lambda_1$ when $\lambda_1 = \lambda_2$. -/
noncomputable def secondEigenvalueMultExclFirst (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : ℕ :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    i.1 ≠ 0 ∧ G.adjEigenvalues i = secondEigenvalue G hV).card

theorem secondEigenvalueMultExclFirst_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    secondEigenvalueMultExclFirst G hV =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        i.1 ≠ 0 ∧ G.adjEigenvalues i = secondEigenvalue G hV).card := by rfl

/-- Explicit formula relating `secondEigenvalueMultExclFirst` to the full multiplicity of
$\lambda_2$ in $A_G$: equal to the full multiplicity when $\lambda_1 \neq \lambda_2$, and one less
when $\lambda_1 = \lambda_2$. -/
theorem secondEigenvalueMultExclFirst_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    secondEigenvalueMultExclFirst G hV =
      if firstEigenvalue G (by omega) = secondEigenvalue G hV then
        eigenvalueMultiplicity G.isHermitian_adjMatrix_real (secondEigenvalue G hV) - 1
      else
        eigenvalueMultiplicity G.isHermitian_adjMatrix_real (secondEigenvalue G hV) := by
  rw [secondEigenvalueMultExclFirst_def, eigenvalueMultiplicity_def, ← G.adjEigenvalues_def,
    firstEigenvalue_def]
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    G.adjEigenvalues i = secondEigenvalue G hV
  have hfilter : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      i.1 ≠ 0 ∧ G.adjEigenvalues i = secondEigenvalue G hV) = S.erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, S, i₀]
  rw [hfilter]
  split_ifs with heq
  · have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    exact Finset.card_erase_of_mem hi₀
  · have hi₀ : i₀ ∉ S := fun hm ↦ heq (Finset.mem_filter.mp hm).2
    rw [Finset.erase_eq_of_notMem hi₀]

end SpectralInvariants

end

end Papers.arxiv_2211_12582
