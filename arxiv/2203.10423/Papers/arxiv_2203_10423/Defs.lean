module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Dung The Tran,
   "The Erdos-Falconer distance problem in the tree setting", arXiv:2203.10423 (v1),
   https://arxiv.org/abs/2203.10423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import PaperLib.Combinatorics.PlanarDistance.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Tree Gluing Lemmas for Pinned Planar Trees

This module develops the foundational definitions, isotropic-line fiber bounds, pinned tree
edge-length vector spaces, and inductive tree decomposition and gluing bounds from
Pham–Senger–Tran (`arXiv:2203.10423v1`) over arbitrary commutative rings and fields, proved
completely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.10423».pinnedNonzeroDistSet`: the pinned nonzero planar distance set
  $\Delta^*_x(E) = \{\lVert x - y \rVert : y \in E,\, \lVert x - y \rVert \neq 0\}$.
- `Papers.«arxiv-2203.10423».IsIsotropicLine`: predicate for affine lines in $F^2$ along which
  the planar quadratic distance vanishes identically, together with slope characterization and
  zero-distance circle fiber bounds (`card_zero_dist_le_of_isotropic_bound`,
  `card_zero_dist_le_two_mul_card_sub_one`).
- `Papers.«arxiv-2203.10423».edgeLengthVector`,
  `Papers.«arxiv-2203.10423».IsPinnedTreeRealization`,
  `Papers.«arxiv-2203.10423».pinnedTreeEdgeLengthVectors`: edge-length vectors of injective
  pinned realizations of a finite graph $(T, v)$ in $F^2$ and equivalence with embedded graph
  isomorphisms (`mem_pinnedTreeEdgeLengthVectors_iff_exists_iso`).
- `Papers.«arxiv-2203.10423».isTree_induce_compl_of_degree_eq_one`,
  `Papers.«arxiv-2203.10423».card_edgeFinset_induce_compl_of_degree_eq_one`,
  `Papers.«arxiv-2203.10423».card_pinnedTreeEdgeLengthVectors_ge_of_degree_eq_one`: leaf-root
  removal and multiplicative gluing lower bound when $\deg_T(v) = 1$.
- `Papers.«arxiv-2203.10423».exists_tree_partition_of_two_le_degree`,
  `Papers.«arxiv-2203.10423».card_pinnedTreeEdgeLengthVectors_ge_of_partition`: root-splitting
  tree decomposition into edge-disjoint subtrees sharing only $v$ and multiplicative gluing
  lower bound when $\deg_T(v) \ge 2$.
- `Papers.«arxiv-2203.10423».exists_disjoint_subsets_card`,
  `Papers.«arxiv-2203.10423».exists_disjoint_family_card`: finite-set disjoint partitioning
  helpers used in the inductive step across prime, finite, and arbitrary fields.

## Source correspondence

- `arXiv:2203.10423v1` (`main.tex`), Section 1 (tree edge-length
  vectors and pinned tree isomorphisms), Section 2 (pinned nonzero distance set $\Delta^*_x(E)$
  and zero-distance bounds), Section 3 (`\label{techP}`, `\label{techPP}`, `\label{techPPF_Q}`
  inductive tree decomposition), and Section 4 (`\label{techArbi}` isotropic line and tree
  gluing analysis).

## Formalization notes

- For a general field $F$ where $-1$ is not a square, no isotropic lines exist in $F^2$, so any
  nonnegative isotropic-line cap $M$ holds vacuously (including $M = 0$), while $\{y \in E :
  \lVert x - y \rVert = 0\}$ has cardinality $1$ whenever $x \in E$; when $-1$ is a square and
  $x \notin E$, the two isotropic lines through $x$ can meet $E$ in up to $2M$ points. These
  exact cases are captured sharply by `card_zero_dist_le_of_isotropic_bound`.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance FiniteFieldIncidence

/-! ### 1. Pinned Nonzero Distance Set -/

section PinnedNonzeroDistSet

variable {F : Type*} [CommRing F] [DecidableEq F]

/-- The pinned nonzero planar distance set
$\Delta^*_x(E) = \{\lVert x - y \rVert : y \in E,\, \lVert x - y \rVert \neq 0\}$
from a point $x \in F \times F$ to a finite point set $E \subseteq F \times F$. -/
def pinnedNonzeroDistSet (x : F × F) (E : Finset (F × F)) : Finset F :=
  (E.image fun y ↦ planarNormSq (x - y)).erase 0

theorem pinnedNonzeroDistSet_def (x : F × F) (E : Finset (F × F)) :
    pinnedNonzeroDistSet x E = (E.image fun y ↦ planarNormSq (x - y)).erase 0 := by rfl

@[simp]
theorem mem_pinnedNonzeroDistSet_iff {x : F × F} {E : Finset (F × F)} {δ : F} :
    δ ∈ pinnedNonzeroDistSet x E ↔ δ ≠ 0 ∧ ∃ y ∈ E, planarNormSq (x - y) = δ := by
  simp [pinnedNonzeroDistSet_def]

/-- Zero never belongs to `pinnedNonzeroDistSet x E`. -/
theorem zero_notMem_pinnedNonzeroDistSet (x : F × F) (E : Finset (F × F)) :
    (0 : F) ∉ pinnedNonzeroDistSet x E := by
  simp

/-- Monotonicity of `pinnedNonzeroDistSet` in the target point set. -/
theorem pinnedNonzeroDistSet_mono {x : F × F} {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    pinnedNonzeroDistSet x E₁ ⊆ pinnedNonzeroDistSet x E₂ :=
  Finset.erase_subset_erase 0 (Finset.image_subset_image h)

/-- The number of pinned nonzero distances from `x` to `E` is at most `|E|`. -/
theorem card_pinnedNonzeroDistSet_le_card (x : F × F) (E : Finset (F × F)) :
    (pinnedNonzeroDistSet x E).card ≤ E.card :=
  Finset.card_erase_le.trans Finset.card_image_le

/-- Over a finite commutative ring `F`, `pinnedNonzeroDistSet x E` omits `0` and therefore has
cardinality strictly less than `Fintype.card F`. -/
theorem card_pinnedNonzeroDistSet_lt_card_field [Fintype F] (x : F × F) (E : Finset (F × F)) :
    (pinnedNonzeroDistSet x E).card < Fintype.card F := by
  have hss : pinnedNonzeroDistSet x E ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
    have h0 : (0 : F) ∈ pinnedNonzeroDistSet x E := h.symm ▸ Finset.mem_univ 0
    exact zero_notMem_pinnedNonzeroDistSet x E h0
  simpa using Finset.card_lt_card hss

/-- Partition of `E` into points at nonzero planar distance from `x` and points at zero planar
distance from `x`. -/
theorem card_filter_planarNormSq_ne_zero_add_eq_zero (x : F × F) (E : Finset (F × F)) :
    (E.filter fun y ↦ planarNormSq (x - y) ≠ 0).card +
      (E.filter fun y ↦ planarNormSq (x - y) = 0).card = E.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hne heq ↦ hne heq)]
  congr 1
  ext y
  by_cases h : planarNormSq (x - y) = 0 <;> simp [h]

/-- Summing circle-fiber multiplicities over `δ ∈ pinnedNonzeroDistSet x E` counts all points of
`E` at nonzero planar distance from `x`. -/
theorem sum_pinnedNonzeroDistSet_card_filter_eq (x : F × F) (E : Finset (F × F)) :
    ∑ δ ∈ pinnedNonzeroDistSet x E, (E.filter fun y ↦ planarNormSq (x - y) = δ).card =
      (E.filter fun y ↦ planarNormSq (x - y) ≠ 0).card := by
  have himg : pinnedNonzeroDistSet x E =
      (E.filter fun y ↦ planarNormSq (x - y) ≠ 0).image (fun y ↦ planarNormSq (x - y)) := by
    ext δ
    simp only [mem_pinnedNonzeroDistSet_iff, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨h0, y, hy, hd⟩ ↦ ⟨y, ⟨hy, hd ▸ h0⟩, hd⟩,
      fun ⟨y, ⟨hy, hy0⟩, hd⟩ ↦ ⟨hd ▸ hy0, y, hy, hd⟩⟩
  rw [himg, ← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
    hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2))]
  congr 1
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨z, ⟨_, hz0⟩, rfl⟩, hyE, hyz⟩ ↦ ⟨hyE, hyz ▸ hz0⟩,
    fun ⟨hyE, hy0⟩ ↦ ⟨planarNormSq (x - y), ⟨y, ⟨hyE, hy0⟩, rfl⟩, hyE, rfl⟩⟩

/-- Summing squared circle-fiber multiplicities over `δ ∈ pinnedNonzeroDistSet x E` counts
ordered pairs `(a, b) ∈ E × E` at equal nonzero planar distance from `x`. -/
theorem sum_pinnedNonzeroDistSet_card_filter_sq_eq (x : F × F) (E : Finset (F × F)) :
    ∑ δ ∈ pinnedNonzeroDistSet x E, (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 =
      ((E ×ˢ E).filter fun p ↦
        planarNormSq (x - p.1) = planarNormSq (x - p.2) ∧ planarNormSq (x - p.1) ≠ 0).card := by
  have hsq : ∀ δ ∈ pinnedNonzeroDistSet x E,
      (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 =
        (((E ×ˢ E).filter fun p ↦ planarNormSq (x - p.1) = planarNormSq (x - p.2) ∧
          planarNormSq (x - p.1) ≠ 0).filter fun p ↦ planarNormSq (x - p.1) = δ).card := by
    intro δ hδ
    have hδ0 : δ ≠ 0 := (mem_pinnedNonzeroDistSet_iff.mp hδ).1
    have hprod : ((E.filter fun y ↦ planarNormSq (x - y) = δ) ×ˢ
        (E.filter fun y ↦ planarNormSq (x - y) = δ)) =
        (((E ×ˢ E).filter fun p ↦ planarNormSq (x - p.1) = planarNormSq (x - p.2) ∧
          planarNormSq (x - p.1) ≠ 0).filter fun p ↦ planarNormSq (x - p.1) = δ) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, hda⟩, ⟨hb, hdb⟩⟩
        exact ⟨⟨⟨ha, hb⟩, hda.trans hdb.symm, hda.symm ▸ hδ0⟩, hda⟩
      · rintro ⟨⟨⟨ha, hb⟩, hab, _⟩, hda⟩
        exact ⟨⟨ha, hda⟩, ⟨hb, hab.symm.trans hda⟩⟩
    rw [sq, ← Finset.card_product, hprod]
  rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    mem_pinnedNonzeroDistSet_iff]
  constructor
  · rintro ⟨δ, -, ⟨⟨ha, hb⟩, hab, hne⟩, _⟩
    exact ⟨⟨ha, hb⟩, hab, hne⟩
  · rintro ⟨⟨ha, hb⟩, hab, hne⟩
    exact ⟨planarNormSq (x - a), ⟨hne, a, ha, rfl⟩, ⟨⟨ha, hb⟩, hab, hne⟩, rfl⟩

end PinnedNonzeroDistSet

/-! ### 2. Isotropic Lines and Zero-Distance Fiber Bounds -/

section IsotropicLines

/-- An affine line $\ell$ in $F \times F$ is isotropic if the planar quadratic norm vanishes on
every difference of points on $\ell$. -/
def IsIsotropicLine {F : Type*} [CommRing F] (ℓ : AffineLine F) : Prop :=
  ∀ x y : F × F, ℓ.mem x → ℓ.mem y → planarNormSq (x - y) = 0

theorem isIsotropicLine_def {F : Type*} [CommRing F] (ℓ : AffineLine F) :
    IsIsotropicLine ℓ ↔ ∀ x y : F × F, ℓ.mem x → ℓ.mem y → planarNormSq (x - y) = 0 := by rfl

/-- Over any nontrivial commutative ring, an affine line is isotropic if and only if it is
non-vertical of slope $m$ satisfying $m^2 + 1 = 0$. -/
theorem isIsotropicLine_iff_nonVertical_slope {F : Type*} [CommRing F] [Nontrivial F]
    (ℓ : AffineLine F) :
    IsIsotropicLine ℓ ↔ ∃ m b : F, ℓ = .nonVertical m b ∧ m ^ 2 + 1 = 0 := by
  cases ℓ with
  | vertical x₀ =>
    simp only [isIsotropicLine_def, AffineLine.mem_vertical, reduceCtorEq, false_and, exists_false,
      iff_false]
    intro h
    have h01 := h (x₀, 1) (x₀, 0) rfl rfl
    simp [planarNormSq_def] at h01
  | nonVertical m b =>
    simp only [isIsotropicLine_def, AffineLine.mem_nonVertical, AffineLine.nonVertical.injEq]
    constructor
    · intro h
      refine ⟨m, b, ⟨rfl, rfl⟩, ?_⟩
      have h10 := h (1, m * 1 + b) (0, m * 0 + b) rfl rfl
      simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at h10
      linear_combination h10
    · rintro ⟨m', b', ⟨rfl, rfl⟩, hm⟩ x y hx hy
      rw [planarNormSq_def, Prod.fst_sub, Prod.snd_sub, hx, hy]
      linear_combination (x.1 - y.1) ^ 2 * hm

/-- When $-1$ is not a square in a nontrivial commutative ring $F$, no affine line in $F \times F$
is isotropic. -/
theorem not_isIsotropicLine_of_not_isSquare_neg_one {F : Type*} [CommRing F] [Nontrivial F]
    (hns : ¬ IsSquare (-1 : F)) (ℓ : AffineLine F) : ¬ IsIsotropicLine ℓ := by
  intro hiso
  obtain ⟨m, _, _, hm⟩ := (isIsotropicLine_iff_nonVertical_slope ℓ).mp hiso
  exact hns ⟨m, by linear_combination -hm⟩

/-- When $-1$ is not a square in a field $F$, at most one point of $E$ lies at zero planar
distance from $x$. -/
theorem card_zero_dist_le_one_of_not_isSquare_neg_one {F : Type*} [Field F] [DecidableEq F]
    (hns : ¬ IsSquare (-1 : F)) (E : Finset (F × F)) (x : F × F) :
    (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤ 1 := by
  have hsub : (E.filter fun y ↦ planarNormSq (x - y) = 0) ⊆ {x} := by
    intro y hy
    have hnorm : planarNormSq (x - y) = 0 := (Finset.mem_filter.mp hy).2
    rw [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hnorm
    have hy2 : x.2 - y.2 = 0 := by
      by_contra hne
      apply hns
      refine ⟨(x.1 - y.1) / (x.2 - y.2), ?_⟩
      field_simp [hne]
      linear_combination -hnorm
    have hy1 : x.1 - y.1 = 0 := by
      have hsq1 : (x.1 - y.1) ^ 2 = 0 := by linear_combination hnorm - (x.2 - y.2) * hy2
      exact sq_eq_zero_iff.mp hsq1
    rw [Finset.mem_singleton]
    exact Prod.ext (sub_eq_zero.mp hy1).symm (sub_eq_zero.mp hy2).symm
  exact (Finset.card_le_card hsub).trans (by simp)

/-- When $-1$ is a square in a field $F$ and every isotropic line meets $E$ in at most $M$ points,
at most $2M$ points of $E$ lie at zero planar distance from $x$. -/
theorem card_zero_dist_le_two_mul_of_isSquare_neg_one {F : Type*} [Field F] [DecidableEq F]
    {E : Finset (F × F)} {M : ℝ} (hsq : IsSquare (-1 : F))
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M)
    (x : F × F) :
    ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤ 2 * M := by
  obtain ⟨i, hi⟩ := hsq
  let ℓ₁ : AffineLine F := .nonVertical i (x.2 - i * x.1)
  let ℓ₂ : AffineLine F := .nonVertical (-i) (x.2 + i * x.1)
  have hℓ₁ : IsIsotropicLine ℓ₁ :=
    (isIsotropicLine_iff_nonVertical_slope ℓ₁).mpr ⟨i, x.2 - i * x.1, rfl, by
      linear_combination -hi⟩
  have hℓ₂ : IsIsotropicLine ℓ₂ :=
    (isIsotropicLine_iff_nonVertical_slope ℓ₂).mpr ⟨-i, x.2 + i * x.1, rfl, by
      linear_combination -hi⟩
  have hsub : (E.filter fun y ↦ planarNormSq (x - y) = 0) ⊆
      (E.filter fun p ↦ ℓ₁.mem p) ∪ (E.filter fun p ↦ ℓ₂.mem p) := by
    intro y hy
    obtain ⟨hyE, hnorm⟩ := Finset.mem_filter.mp hy
    rw [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hnorm
    have hfac : (y.2 - (i * y.1 + (x.2 - i * x.1))) *
        (y.2 - (-i * y.1 + (x.2 + i * x.1))) = 0 := by
      linear_combination hnorm + (x.1 - y.1) ^ 2 * hi
    simp only [Finset.mem_union, Finset.mem_filter, hyE, true_and, ℓ₁, ℓ₂,
      AffineLine.mem_nonVertical]
    rcases mul_eq_zero.mp hfac with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (sub_eq_zero.mp h₂)
  have hnat : (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤
      (E.filter fun p ↦ ℓ₁.mem p).card + (E.filter fun p ↦ ℓ₂.mem p).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hreal : ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤
      ((E.filter fun p ↦ ℓ₁.mem p).card : ℝ) + ((E.filter fun p ↦ ℓ₂.mem p).card : ℝ) := by
    exact_mod_cast hnat
  linarith [hiso ℓ₁ hℓ₁, hiso ℓ₂ hℓ₂]

/-- Sharp bound on the zero-distance fiber $\{y \in E : \lVert x - y \rVert = 0\}$ over an
arbitrary field $F$: at most $2M$ when $-1$ is a square in $F$ (where every isotropic line meets
$E$ in at most $M$ points), and at most $1$ when $-1$ is not a square in $F$. -/
theorem card_zero_dist_le_of_isotropic_bound {F : Type*} [Field F] [DecidableEq F]
    [Decidable (IsSquare (-1 : F))] {E : Finset (F × F)} {M : ℝ}
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M)
    (x : F × F) :
    ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤
      if IsSquare (-1 : F) then 2 * M else 1 := by
  split_ifs with hsq
  · exact card_zero_dist_le_two_mul_of_isSquare_neg_one hsq hiso x
  · exact_mod_cast card_zero_dist_le_one_of_not_isSquare_neg_one hsq E x

/-- Uniform zero-distance fiber bound bounded by $\max(2M, 1)$ over an arbitrary field $F$. -/
theorem card_zero_dist_le_max_of_isotropic_bound {F : Type*} [Field F] [DecidableEq F]
    {E : Finset (F × F)} {M : ℝ}
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M)
    (x : F × F) :
    ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤ max (2 * M) 1 := by
  classical
  refine (card_zero_dist_le_of_isotropic_bound hiso x).trans ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Over a finite field $F$ of odd characteristic, at most $2|F| - 1$ points of $E$ lie at zero
planar distance from any point $x \in F \times F$. -/
theorem card_zero_dist_le_two_mul_card_sub_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E : Finset (F × F)) (x : F × F) :
    (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤ 2 * Fintype.card F - 1 := by
  have hsub : (E.filter fun y ↦ planarNormSq (x - y) = 0) ⊆ planarCircleAt x 0 := by
    intro y hy
    rw [mem_planarCircleAt_iff, planarNormSq_sub_comm]
    exact (Finset.mem_filter.mp hy).2
  have hle : (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤ (planarCircle (0 : F)).card :=
    (Finset.card_le_card hsub).trans_eq (card_planarCircleAt_eq_card_planarCircle x 0)
  by_cases hsq : IsSquare (-1 : F)
  · exact hle.trans_eq (card_planarCircle_zero_of_isSquare_neg_one hF hsq)
  · rw [card_planarCircle_zero_of_not_isSquare_neg_one hsq] at hle
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega

end IsotropicLines

/-! ### 3. Pinned Tree Realizations and Edge-Length Vectors -/

section PinnedTreeRealizations

/-- The planar edge-length vector of a vertex placement $\psi : V \to F \times F$ on the edges
of a finite simple graph $T$. -/
def edgeLengthVector {V : Type*} [Fintype V] {F : Type*} [CommRing F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ψ : V → F × F) : T.edgeFinset → F :=
  fun e ↦ e.1.lift ⟨fun a b ↦ planarNormSq (ψ a - ψ b), fun _ _ ↦ planarNormSq_sub_comm _ _⟩

theorem edgeLengthVector_def {V : Type*} [Fintype V] {F : Type*} [CommRing F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ψ : V → F × F) :
    edgeLengthVector T ψ =
      fun e ↦ e.1.lift ⟨fun a b ↦ planarNormSq (ψ a - ψ b), fun _ _ ↦ planarNormSq_sub_comm _ _⟩ :=
  by rfl

theorem edgeLengthVector_apply {V : Type*} [Fintype V] {F : Type*} [CommRing F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ψ : V → F × F) (e : T.edgeFinset) :
    edgeLengthVector T ψ e =
      e.1.lift ⟨fun a b ↦ planarNormSq (ψ a - ψ b), fun _ _ ↦ planarNormSq_sub_comm _ _⟩ :=
  by rfl

@[simp]
theorem edgeLengthVector_mk {V : Type*} [Fintype V] {F : Type*} [CommRing F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ψ : V → F × F) {a b : V}
    (he : s(a, b) ∈ T.edgeFinset) :
    edgeLengthVector T ψ ⟨s(a, b), he⟩ = planarNormSq (ψ a - ψ b) := by rfl

/-- An injective vertex placement $\psi : V \hookrightarrow F \times F$ is a pinned realization
sending $v$ to $x$ with all remaining vertices in $E$. -/
def IsPinnedTreeRealization {V : Type*} {F : Type*}
    (v : V) (x : F × F) (E : Finset (F × F)) (ψ : V ↪ F × F) : Prop :=
  ψ v = x ∧ ∀ w : V, w ≠ v → ψ w ∈ E

theorem isPinnedTreeRealization_def {V : Type*} {F : Type*}
    (v : V) (x : F × F) (E : Finset (F × F)) (ψ : V ↪ F × F) :
    IsPinnedTreeRealization v x E ψ ↔ ψ v = x ∧ ∀ w : V, w ≠ v → ψ w ∈ E := by rfl

@[simp]
theorem isPinnedTreeRealization_iff {V : Type*} {F : Type*}
    {v : V} {x : F × F} {E : Finset (F × F)} {ψ : V ↪ F × F} :
    IsPinnedTreeRealization v x E ψ ↔ ψ v = x ∧ ∀ w : V, w ≠ v → ψ w ∈ E := by rfl

/-- The finite set of edge-length vectors of all injective realizations of $(T, v)$ in
$F \times F$ sending $v$ to $x$ and all vertices $w \neq v$ into $E$. -/
def pinnedTreeEdgeLengthVectors {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [CommRing F] [DecidableEq F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) (x : F × F)
    (E : Finset (F × F)) : Finset (T.edgeFinset → F) :=
  ((Fintype.piFinset fun w : V ↦ if w = v then ({x} : Finset (F × F)) else E).filter
    Function.Injective).image (edgeLengthVector T)

theorem pinnedTreeEdgeLengthVectors_def {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [CommRing F] [DecidableEq F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) (x : F × F) (E : Finset (F × F)) :
    pinnedTreeEdgeLengthVectors T v x E =
      ((Fintype.piFinset fun w : V ↦ if w = v then ({x} : Finset (F × F)) else E).filter
        Function.Injective).image (edgeLengthVector T) := by rfl

@[simp]
theorem mem_pinnedTreeEdgeLengthVectors_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [CommRing F] [DecidableEq F]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} {x : F × F}
    {E : Finset (F × F)} {L : T.edgeFinset → F} :
    L ∈ pinnedTreeEdgeLengthVectors T v x E ↔
      ∃ ψ : V ↪ F × F, IsPinnedTreeRealization v x E ψ ∧ edgeLengthVector T ψ = L := by
  simp only [pinnedTreeEdgeLengthVectors_def, Finset.mem_image, Finset.mem_filter,
    Fintype.mem_piFinset, isPinnedTreeRealization_iff]
  constructor
  · rintro ⟨f, ⟨hf_mem, hf_inj⟩, rfl⟩
    refine ⟨⟨f, hf_inj⟩, ⟨by simpa using hf_mem v, fun w hw ↦ by simpa [hw] using hf_mem w⟩, rfl⟩
  · rintro ⟨ψ, ⟨hψv, hψE⟩, rfl⟩
    refine ⟨ψ, ⟨fun w ↦ ?_, ψ.injective⟩, rfl⟩
    by_cases hw : w = v <;> simp [hw, hψv, hψE]

/-- Monotonicity of `pinnedTreeEdgeLengthVectors` in the unpinned target set `E`. -/
theorem pinnedTreeEdgeLengthVectors_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [CommRing F] [DecidableEq F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V) (x : F × F)
    {E₁ E₂ : Finset (F × F)} (h : E₁ ⊆ E₂) :
    pinnedTreeEdgeLengthVectors T v x E₁ ⊆ pinnedTreeEdgeLengthVectors T v x E₂ := by
  intro L hL
  obtain ⟨ψ, ⟨hv, hE⟩, rfl⟩ := mem_pinnedTreeEdgeLengthVectors_iff.mp hL
  exact mem_pinnedTreeEdgeLengthVectors_iff.mpr ⟨ψ, ⟨hv, fun w hw ↦ h (hE w hw)⟩, rfl⟩

/-- Equivalence between `pinnedTreeEdgeLengthVectors` and edge-length vectors of finite point
configurations $S' \subseteq F \times F$ carrying a graph $T'$ isomorphic to $T$ via
$\varphi : T' \simeq_g T$ with $\varphi(x) = v$ and $S' \setminus \{x\} \subseteq E$. -/
theorem mem_pinnedTreeEdgeLengthVectors_iff_exists_iso {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [CommRing F] [DecidableEq F]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} {x : F × F}
    {E : Finset (F × F)} {L : T.edgeFinset → F} :
    L ∈ pinnedTreeEdgeLengthVectors T v x E ↔
      ∃ (S' : Finset (F × F)) (hx : x ∈ S') (_ : S'.erase x ⊆ E)
        (T' : SimpleGraph S') (φ : T' ≃g T),
        φ ⟨x, hx⟩ = v ∧
        (fun e : T.edgeFinset ↦ e.1.lift
          ⟨fun a b ↦ planarNormSq ((φ.symm a : F × F) - (φ.symm b : F × F)),
            fun _ _ ↦ planarNormSq_sub_comm _ _⟩) = L := by
  rw [mem_pinnedTreeEdgeLengthVectors_iff]
  constructor
  · rintro ⟨ψ, ⟨hψv, hψE⟩, rfl⟩
    let S' : Finset (F × F) := Finset.univ.image ψ
    have hx : x ∈ S' := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hψv⟩
    have herase : S'.erase x ⊆ E := by
      intro p hp
      obtain ⟨hp_ne, w, _, rfl⟩ := (Finset.mem_erase.mp hp).imp_right Finset.mem_image.mp
      exact hψE w (fun hw ↦ hp_ne (hw ▸ hψv))
    let eqv : V ≃ S' := Equiv.ofBijective
      (fun w ↦ ⟨ψ w, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩)
      ⟨fun a b h ↦ ψ.injective (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦
        let ⟨w, _, hw⟩ := Finset.mem_image.mp hp; ⟨w, Subtype.ext hw⟩⟩
    let T' : SimpleGraph S' := SimpleGraph.comap eqv.symm T
    let φ : T' ≃g T := { toEquiv := eqv.symm, map_rel_iff' := Iff.rfl }
    have hφx : φ ⟨x, hx⟩ = v := by
      apply eqv.injective
      rw [show φ ⟨x, hx⟩ = eqv.symm ⟨x, hx⟩ from rfl, eqv.apply_symm_apply]
      exact Subtype.ext hψv.symm
    refine ⟨S', hx, herase, T', φ, hφx, funext fun e ↦ ?_⟩
    exact (edgeLengthVector_apply T ψ e).symm
  · rintro ⟨S', hx, herase, T', φ, hφx, rfl⟩
    let ψ : V ↪ F × F :=
      ⟨fun w ↦ (φ.symm w : F × F), fun a b hab ↦ φ.symm.injective (Subtype.ext hab)⟩
    refine ⟨ψ, ⟨congrArg Subtype.val (φ.symm_apply_eq.mpr hφx.symm), fun w hw ↦ ?_⟩,
      funext fun e ↦ edgeLengthVector_apply T ψ e⟩
    refine herase (Finset.mem_erase.mpr ⟨fun hval ↦ hw ?_, (φ.symm w).2⟩)
    have hsub : φ.symm w = ⟨x, hx⟩ := Subtype.ext hval
    rw [← hφx, ← hsub, φ.apply_symm_apply]

/-- Reindexing `T.edgeFinset` by any finite equivalence
$\sigma : \iota \simeq T.\mathrm{edgeFinset}$ preserves the cardinality of
`pinnedTreeEdgeLengthVectors`. -/
theorem card_image_reindex_pinnedTreeEdgeLengthVectors {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] {F : Type*} [CommRing F] [DecidableEq F]
    (T : SimpleGraph V) [DecidableRel T.Adj] (σ : ι ≃ T.edgeFinset) (v : V) (x : F × F)
    (E : Finset (F × F)) :
    ((pinnedTreeEdgeLengthVectors T v x E).image (fun L i ↦ L (σ i))).card =
      (pinnedTreeEdgeLengthVectors T v x E).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ funext fun e ↦ by simpa using congr_fun h (σ.symm e)

/-- Base case $k = 1$: when $T$ is a tree with a single edge, every pinned nonzero distance in
$\Delta^*_x(E)$ yields a distinct pinned tree edge-length vector of $(T, v)$. -/
theorem card_pinnedNonzeroDistSet_le_card_pinnedTreeEdgeLengthVectors
    {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [CommRing F] [DecidableEq F]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hk : T.edgeFinset.card = 1)
    (v : V) (x : F × F) (E : Finset (F × F)) :
    (pinnedNonzeroDistSet x E).card ≤ (pinnedTreeEdgeLengthVectors T v x E).card := by
  classical
  have hcardV : Fintype.card V = 2 := by have := hT.card_edgeFinset; omega
  have herase_card : ((Finset.univ : Finset V).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardV]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase_card
  have hu_ne : u ≠ v := (Finset.mem_erase.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
  have hV_two : ∀ w : V, w = v ∨ w = u := fun w ↦
    if hw : w = v then Or.inl hw else
      Or.inr (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
  have hadj : T.Adj v u := by
    obtain ⟨p, _⟩ := hT.connected.exists_isPath v u
    have hadj_snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hu_ne.symm)
    exact (hV_two p.snd).elim (fun h1 ↦ absurd h1 hadj_snd.ne') (fun h2 ↦ h2 ▸ hadj_snd)
  have he : s(v, u) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hadj
  let pickY : F → F × F := fun δ ↦
    if h : ∃ y ∈ E, planarNormSq (x - y) = δ then h.choose else (0, 0)
  have hpickY : ∀ {δ : F}, δ ∈ pinnedNonzeroDistSet x E →
      pickY δ ∈ E ∧ planarNormSq (x - pickY δ) = δ ∧ pickY δ ≠ x := by
    intro δ hδ
    obtain ⟨hδ0, hex⟩ := mem_pinnedNonzeroDistSet_iff.mp hδ
    have hdef : pickY δ = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    obtain ⟨hyE, hynorm⟩ := hex.choose_spec
    refine ⟨hdef ▸ hyE, hdef ▸ hynorm, fun hyx ↦ hδ0 ?_⟩
    rw [← hynorm, ← hdef, hyx, sub_self, planarNormSq_zero]
  let mkVec : F → T.edgeFinset → F := fun δ ↦
    edgeLengthVector T (fun w ↦ if w = v then x else pickY δ)
  refine Finset.card_le_card_of_injOn mkVec ?_ ?_
  · intro δ hδ
    obtain ⟨hyE, _, hy_ne⟩ := hpickY (Finset.mem_coe.mp hδ)
    have hinj : Function.Injective (fun w : V ↦ if w = v then x else pickY δ) := by
      intro w₁ w₂ hw
      rcases hV_two w₁ with rfl | rfl <;> rcases hV_two w₂ with rfl | rfl
      · rfl
      · simp only [↓reduceIte, hu_ne] at hw; exact absurd hw.symm hy_ne
      · simp only [↓reduceIte, hu_ne] at hw; exact absurd hw hy_ne
      · rfl
    rw [Finset.mem_coe, mem_pinnedTreeEdgeLengthVectors_iff]
    exact ⟨⟨fun w ↦ if w = v then x else pickY δ, hinj⟩,
      ⟨by simp, fun w hw ↦ by simp [hw, hyE]⟩, rfl⟩
  · intro δ₁ hδ₁ δ₂ hδ₂ hEq
    obtain ⟨_, hnorm₁, _⟩ := hpickY (Finset.mem_coe.mp hδ₁)
    obtain ⟨_, hnorm₂, _⟩ := hpickY (Finset.mem_coe.mp hδ₂)
    simpa [mkVec, hu_ne, hnorm₁, hnorm₂] using congr_fun hEq ⟨s(v, u), he⟩

end PinnedTreeRealizations

/-! ### 4. Tree Decomposition and Gluing Lemmas -/

section TreeDecomposition

/-- Removing a degree-one vertex $v$ from a finite tree $T$ yields an induced tree on
$\{w : V \mid w \neq v\}$. -/
theorem isTree_induce_compl_of_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V}
    (hT : T.IsTree) (hv : T.degree v = 1) :
    (T.induce {w : V | w ≠ v}).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩

/-- Removing a degree-one vertex $v$ from a finite tree $T$ decreases the number of edges by
exactly one. -/
theorem card_edgeFinset_induce_compl_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V}
    (hT : T.IsTree) (hv : T.degree v = 1) :
    (T.induce {w : V | w ≠ v}).edgeFinset.card + 1 = T.edgeFinset.card := by
  have hT₁ := isTree_induce_compl_of_degree_eq_one hT hv
  have hc₁ := hT₁.card_edgeFinset
  have hc := hT.card_edgeFinset
  have hcard : Fintype.card {w : V | w ≠ v} + 1 = Fintype.card V := by
    have heq : Fintype.card {w : V | w ≠ v} = ((Finset.univ : Finset V).erase v).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩⟩
          invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]
  omega

/-- Multiplicative gluing lower bound along an incident edge $v u$ of $T$: if $F_2' \subseteq F_2$,
$x \notin F_1$, and every $y \in F_2'$ admits at least $m$ pinned edge-length vectors of
$T \setminus \{v\}$ rooted at $u$ inside $F_1$, then $(T, v)$ admits at least
$|\Delta^*_x(F_2')| \cdot m$ pinned edge-length vectors at $x$ inside $F_1 \cup F_2$. -/
theorem card_pinnedTreeEdgeLengthVectors_ge_of_degree_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [CommRing F] [DecidableEq F]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v u : V} (hvu : T.Adj v u)
    {F₁ F₂ F₂' : Finset (F × F)} {x : F × F} {m : ℕ}
    (hF₂' : F₂' ⊆ F₂) (hx : x ∉ F₁)
    (hm : ∀ y ∈ F₂', m ≤
      (pinnedTreeEdgeLengthVectors (T.induce {w : V | w ≠ v}) ⟨u, hvu.ne'⟩ y F₁).card) :
    (pinnedNonzeroDistSet x F₂').card * m ≤
      (pinnedTreeEdgeLengthVectors T v x (F₁ ∪ F₂)).card := by
  classical
  let T₁ := T.induce {w : V | w ≠ v}
  let u₁ : {w : V | w ≠ v} := ⟨u, hvu.ne'⟩
  have he_vu : s(v, u) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hvu
  let D := pinnedNonzeroDistSet x F₂'
  let pickY : F → F × F := fun δ ↦
    if h : ∃ y ∈ F₂', planarNormSq (x - y) = δ then h.choose else (0, 0)
  have hpickY : ∀ {δ : F}, δ ∈ D →
      pickY δ ∈ F₂' ∧ planarNormSq (x - pickY δ) = δ ∧ pickY δ ≠ x := by
    intro δ hδ
    obtain ⟨hδ0, hex⟩ := mem_pinnedNonzeroDistSet_iff.mp hδ
    have hdef : pickY δ = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    obtain ⟨hy, hnorm⟩ := hex.choose_spec
    refine ⟨hdef ▸ hy, hdef ▸ hnorm, fun hyx ↦ hδ0 ?_⟩
    rw [← hnorm, ← hdef, hyx, sub_self, planarNormSq_zero]
  let fiber : F → Finset (T₁.edgeFinset → F) := fun δ ↦
    pinnedTreeEdgeLengthVectors T₁ u₁ (pickY δ) F₁
  let S := D.sigma fiber
  have hScard : D.card * m ≤ S.card := by
    calc D.card * m = ∑ _ ∈ D, m := by simp
      _ ≤ ∑ δ ∈ D, (fiber δ).card := Finset.sum_le_sum fun δ hδ ↦ hm (pickY δ) (hpickY hδ).1
      _ = S.card := by rw [Finset.card_sigma]
  let pickΨ : (p : Σ _ : F, T₁.edgeFinset → F) → p ∈ S → ({w : V | w ≠ v} ↪ F × F) :=
    fun p hp ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp (Finset.mem_sigma.mp hp).2).choose
  have hpickΨ : ∀ (p : Σ _ : F, T₁.edgeFinset → F) (hp : p ∈ S),
      IsPinnedTreeRealization u₁ (pickY p.1) F₁ (pickΨ p hp) ∧
        edgeLengthVector T₁ (pickΨ p hp) = p.2 :=
    fun p hp ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp (Finset.mem_sigma.mp hp).2).choose_spec
  let glue : (Σ _ : F, T₁.edgeFinset → F) → (T.edgeFinset → F) := fun p ↦
    if hp : p ∈ S then
      edgeLengthVector T (fun w ↦ if hw : w = v then x else pickΨ p hp ⟨w, hw⟩)
    else fun _ ↦ 0
  refine hScard.trans (Finset.card_le_card_of_injOn glue ?_ ?_)
  · intro p hp
    have hpS : p ∈ S := Finset.mem_coe.mp hp
    obtain ⟨hyF₂', _, hy_ne⟩ := hpickY (Finset.mem_sigma.mp hpS).1
    obtain ⟨⟨hψu, hψF₁⟩, _⟩ := hpickΨ p hpS
    let f : V → F × F := fun w ↦ if hw : w = v then x else pickΨ p hpS ⟨w, hw⟩
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact ha.trans hb.symm
      · have hab' : x = pickΨ p hpS ⟨b, hb⟩ := by simpa [f, ha, hb] using hab
        by_cases hbu : b = u
        · have hbu' : (⟨b, hb⟩ : {w : V | w ≠ v}) = u₁ := Subtype.ext hbu
          exact absurd ((hab'.trans (hbu' ▸ hψu)).symm) hy_ne
        · have hb_ne : (⟨b, hb⟩ : {w : V | w ≠ v}) ≠ u₁ := fun h ↦ hbu (congrArg Subtype.val h)
          exact absurd (hab' ▸ hψF₁ ⟨b, hb⟩ hb_ne) hx
      · have hab' : pickΨ p hpS ⟨a, ha⟩ = x := by simpa [f, ha, hb] using hab
        by_cases hau : a = u
        · have hau' : (⟨a, ha⟩ : {w : V | w ≠ v}) = u₁ := Subtype.ext hau
          exact absurd (hψu.symm.trans (hau' ▸ hab')) hy_ne
        · have ha_ne : (⟨a, ha⟩ : {w : V | w ≠ v}) ≠ u₁ := fun h ↦ hau (congrArg Subtype.val h)
          exact absurd (hab'.symm ▸ hψF₁ ⟨a, ha⟩ ha_ne) hx
      · have hab' : pickΨ p hpS ⟨a, ha⟩ = pickΨ p hpS ⟨b, hb⟩ := by simpa [f, ha, hb] using hab
        exact congrArg Subtype.val ((pickΨ p hpS).injective hab')
    rw [Finset.mem_coe]
    have hglue : glue p = edgeLengthVector T f := by simp [glue, hpS, f]
    rw [hglue, mem_pinnedTreeEdgeLengthVectors_iff]
    refine ⟨⟨f, hinj⟩, ⟨by simp [f], ?_⟩, rfl⟩
    intro w hw
    simp only [Function.Embedding.coeFn_mk, f, hw, ↓reduceDIte]
    by_cases hwu : w = u
    · have hwu' : (⟨w, hw⟩ : {w : V | w ≠ v}) = u₁ := Subtype.ext hwu
      rw [hwu', hψu]
      exact Finset.mem_union_right _ (hF₂' hyF₂')
    · have hw_ne : (⟨w, hw⟩ : {w : V | w ≠ v}) ≠ u₁ := fun h ↦ hwu (congrArg Subtype.val h)
      exact Finset.mem_union_left _ (hψF₁ ⟨w, hw⟩ hw_ne)
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hp₁S : p₁ ∈ S := Finset.mem_coe.mp hp₁
    have hp₂S : p₂ ∈ S := Finset.mem_coe.mp hp₂
    obtain ⟨_, hnorm₁, _⟩ := hpickY (Finset.mem_sigma.mp hp₁S).1
    obtain ⟨_, hnorm₂, _⟩ := hpickY (Finset.mem_sigma.mp hp₂S).1
    obtain ⟨⟨hψu₁, _⟩, hL₁⟩ := hpickΨ p₁ hp₁S
    obtain ⟨⟨hψu₂, _⟩, hL₂⟩ := hpickΨ p₂ hp₂S
    have hEq' :
        edgeLengthVector T (fun w ↦ if hw : w = v then x else pickΨ p₁ hp₁S ⟨w, hw⟩) =
          edgeLengthVector T (fun w ↦ if hw : w = v then x else pickΨ p₂ hp₂S ⟨w, hw⟩) := by
      simpa [glue, hp₁S, hp₂S] using hEq
    have hd : p₁.1 = p₂.1 := by
      have heval := congr_fun hEq' ⟨s(v, u), he_vu⟩
      simpa [hvu.ne', u₁, hψu₁, hψu₂, hnorm₁, hnorm₂] using heval
    have hL : p₁.2 = p₂.2 := by
      rw [← hL₁, ← hL₂]
      funext ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        have heT : s(a₁.1, b₁.1) ∈ T.edgeFinset :=
          T.mem_edgeFinset.mpr (T₁.mem_edgeFinset.mp he₁)
        have ha₁ : a₁.1 ≠ v := a₁.2
        have hb₁ : b₁.1 ≠ v := b₁.2
        simpa [ha₁, hb₁] using congr_fun hEq' ⟨s(a₁.1, b₁.1), heT⟩
    exact Sigma.ext hd (heq_of_eq hL)

/-- Root-splitting decomposition when $\deg_T(v) \ge 2$: a finite tree $T$ splits into two
induced subtrees $T[S_1]$ and $T[S_2]$ sharing only the vertex $v$, each having at least one
edge, with every edge of $T$ contained in $S_1$ or $S_2$ and edge counts summing to
$|E(T)|$. -/
theorem exists_tree_partition_of_two_le_degree
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {v : V}
    (hT : T.IsTree) (hv : 2 ≤ T.degree v) :
    ∃ S₁ S₂ : Finset V,
      v ∈ S₁ ∧ v ∈ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧ S₁ ∩ S₂ = {v} ∧
      (T.induce (S₁ : Set V)).IsTree ∧ (T.induce (S₂ : Set V)).IsTree ∧
      1 ≤ (T.induce (S₁ : Set V)).edgeFinset.card ∧
      1 ≤ (T.induce (S₂ : Set V)).edgeFinset.card ∧
      (T.induce (S₁ : Set V)).edgeFinset.card +
        (T.induce (S₂ : Set V)).edgeFinset.card = T.edgeFinset.card ∧
      ∀ a b : V, T.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
  classical
  have hdeg : 1 < (T.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁₂⟩ := Finset.one_lt_card_iff.mp hdeg
  have hadj₁ : T.Adj v u₁ := (SimpleGraph.mem_neighborFinset T v u₁).mp hu₁_mem
  have hadj₂ : T.Adj v u₂ := (SimpleGraph.mem_neighborFinset T v u₂).mp hu₂_mem
  let pathTo : ∀ w : V, T.Walk v w := fun w ↦ (hT.existsUnique_path v w).choose
  have pathTo_isPath : ∀ w : V, (pathTo w).IsPath :=
    fun w ↦ (hT.existsUnique_path v w).choose_spec.1
  have pathTo_eq : ∀ {w : V} (q : T.Walk v w), q.IsPath → q = pathTo w :=
    fun q hq ↦ (hT.existsUnique_path v _).choose_spec.2 q hq
  have pathTo_v : pathTo v = .nil := (pathTo_eq .nil SimpleGraph.Walk.IsPath.nil).symm
  have pathTo_adj : ∀ {u : V} (hadj : T.Adj v u), pathTo u = .cons hadj .nil := fun hadj ↦
    (pathTo_eq (.cons hadj .nil)
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))).symm
  let S₁ : Finset V := insert v (Finset.univ.filter fun w ↦ u₁ ∈ (pathTo w).support)
  let S₂ : Finset V := Finset.univ.filter fun w ↦ u₁ ∉ (pathTo w).support
  have hv₁ : v ∈ S₁ := Finset.mem_insert_self v _
  have hv₂ : v ∈ S₂ := by simp [S₂, pathTo_v, hadj₁.ne']
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext w; by_cases h : u₁ ∈ (pathTo w).support <;> simp [S₁, S₂, h]
  have hinter : S₁ ∩ S₂ = {v} := by
    ext w
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn,
      fun h ↦ ⟨Or.inl h, by rw [h, pathTo_v]; simp [hadj₁.ne']⟩⟩
  have hstep : ∀ {a b : V}, a ≠ v → b ≠ v → T.Adj a b →
      u₁ ∈ (pathTo a).support → u₁ ∈ (pathTo b).support := by
    intro a b ha hb hadj hua
    by_cases hab_supp : a ∈ (pathTo b).support
    · rw [hT.isAcyclic.path_concat (pathTo_isPath a) (pathTo_isPath b) hadj hab_supp,
        SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl hua
    · have hba_supp : b ∈ (pathTo a).support :=
        hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (pathTo_isPath a) (pathTo_isPath b) hadj hab_supp
      rw [hT.isAcyclic.path_concat (pathTo_isPath b) (pathTo_isPath a) hadj.symm hba_supp,
        SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hua
      refine hua.elim id fun hu₁a ↦ ?_
      rw [← hu₁a, pathTo_adj hadj₁] at hba_supp
      simp [hb, (hu₁a ▸ hadj).ne'] at hba_supp
  have hadj_part : ∀ a b : V, T.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂) := by
    intro a b hadj
    by_cases ha : a = v
    · exact if hbS₁ : b ∈ S₁ then Or.inl ⟨ha ▸ hv₁, hbS₁⟩ else
        Or.inr ⟨ha ▸ hv₂, (Finset.mem_union.mp (huniv ▸ Finset.mem_univ b)).resolve_left hbS₁⟩
    · by_cases hb : b = v
      · exact if haS₁ : a ∈ S₁ then Or.inl ⟨haS₁, hb ▸ hv₁⟩ else
          Or.inr ⟨(Finset.mem_union.mp (huniv ▸ Finset.mem_univ a)).resolve_left haS₁, hb ▸ hv₂⟩
      · by_cases hua : u₁ ∈ (pathTo a).support
        · exact Or.inl ⟨by simp [S₁, hua], by simp [S₁, hstep ha hb hadj hua]⟩
        · have hub : u₁ ∉ (pathTo b).support := fun hub ↦ hua (hstep hb ha hadj.symm hub)
          exact Or.inr ⟨by simp [S₂, hua], by simp [S₂, hub]⟩
  have hsupp_S₁ : ∀ {w : V}, w ∈ S₁ → ∀ z ∈ (pathTo w).support, z ∈ (S₁ : Set V) := by
    intro w hw z hz
    simp only [Finset.mem_coe, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw ⊢
    rcases hw with rfl | huw
    · rw [pathTo_v] at hz; exact Or.inl (by simpa using hz)
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · right
        obtain ⟨p₀, p₁, hp₀, _, happend⟩ :=
          (pathTo_isPath w).mem_support_iff_exists_append.mp hz
        have hp₀_ne : ¬ p₀.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzv)
        have hsnd_w : u₁ = (pathTo w).snd :=
          hT.isAcyclic.eq_snd_of_adj_start (pathTo_isPath w) hadj₁ huw
        have hsnd_eq : (p₀.append p₁).snd = p₀.snd := by
          cases p₀ with
          | nil => exact absurd SimpleGraph.Walk.Nil.nil hp₀_ne
          | cons _ _ => simp [SimpleGraph.Walk.snd]
        rw [← pathTo_eq p₀ hp₀, hsnd_w, happend, hsnd_eq]
        exact List.mem_of_mem_tail (p₀.snd_mem_tail_support hp₀_ne)
  have hsupp_S₂ : ∀ {w : V}, w ∈ S₂ → ∀ z ∈ (pathTo w).support, z ∈ (S₂ : Set V) := by
    intro w hw z hz
    simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨p₀, p₁, hp₀, _, happend⟩ :=
      (pathTo_isPath w).mem_support_iff_exists_append.mp hz
    rw [← pathTo_eq p₀ hp₀]
    exact fun huz ↦ hw (happend ▸ SimpleGraph.Walk.support_subset_support_append_left p₀ p₁ huz)
  have hconn₁ : (T.induce (S₁ : Set V)).Connected := by
    have : Nonempty (S₁ : Set V) := ⟨⟨v, hv₁⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have hra : (T.induce (S₁ : Set V)).Reachable ⟨v, hv₁⟩ a :=
      ⟨((pathTo a.1).induce (S₁ : Set V) (hsupp_S₁ a.2)).copy rfl rfl⟩
    have hrb : (T.induce (S₁ : Set V)).Reachable ⟨v, hv₁⟩ b :=
      ⟨((pathTo b.1).induce (S₁ : Set V) (hsupp_S₁ b.2)).copy rfl rfl⟩
    exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hra) hrb
  have hconn₂ : (T.induce (S₂ : Set V)).Connected := by
    have : Nonempty (S₂ : Set V) := ⟨⟨v, hv₂⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have hra : (T.induce (S₂ : Set V)).Reachable ⟨v, hv₂⟩ a :=
      ⟨((pathTo a.1).induce (S₂ : Set V) (hsupp_S₂ a.2)).copy rfl rfl⟩
    have hrb : (T.induce (S₂ : Set V)).Reachable ⟨v, hv₂⟩ b :=
      ⟨((pathTo b.1).induce (S₂ : Set V) (hsupp_S₂ b.2)).copy rfl rfl⟩
    exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hra) hrb
  have hT₁ : (T.induce (S₁ : Set V)).IsTree := ⟨hconn₁, hT.isAcyclic.induce _⟩
  have hT₂ : (T.induce (S₂ : Set V)).IsTree := ⟨hconn₂, hT.isAcyclic.induce _⟩
  have hcoe : ∀ S : Finset V, Fintype.card (S : Set V) = S.card := fun S ↦
    (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe S)
  have hcard₁ : 2 ≤ Fintype.card (S₁ : Set V) := by
    rw [hcoe S₁, ← Finset.card_pair hadj₁.ne]
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hv₁
    · rw [Finset.mem_singleton.mp hz']; simp [S₁, pathTo_adj hadj₁]
  have hcard₂ : 2 ≤ Fintype.card (S₂ : Set V) := by
    rw [hcoe S₂, ← Finset.card_pair hadj₂.ne]
    refine Finset.card_le_card fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hv₂
    · rw [Finset.mem_singleton.mp hz']; simp [S₂, pathTo_adj hadj₂, hadj₁.ne', hu₁₂]
  have he₁ := hT₁.card_edgeFinset
  have he₂ := hT₂.card_edgeFinset
  have he := hT.card_edgeFinset
  have hsum_V : Fintype.card (S₁ : Set V) + Fintype.card (S₂ : Set V) = Fintype.card V + 1 := by
    rw [hcoe S₁, hcoe S₂, ← Finset.card_union_add_card_inter, huniv, hinter,
      Finset.card_univ, Finset.card_singleton]
  exact ⟨S₁, S₂, hv₁, hv₂, huniv, hinter, hT₁, hT₂, by omega, by omega, by omega, hadj_part⟩

/-- Helper gluing two injective pinned realizations on $S_1$ and $S_2$ sharing only $v$ into an
injective pinned realization on $V = S_1 \cup S_2$. -/
private lemma glue_partition_embedding
    {V : Type*} [DecidableEq V] {F : Type*} [DecidableEq F]
    {v : V} {S₁ S₂ : Finset V} (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂)
    (hmem_S₂ : ∀ {w : V}, w ∉ S₁ → w ∈ S₂) (hinter : S₁ ∩ S₂ = {v})
    {F₁ F₂ : Finset (F × F)} (hdisj : Disjoint F₁ F₂) {x : F × F}
    (ψ₁ : S₁ ↪ F × F) (ψ₂ : S₂ ↪ F × F)
    (h₁ : IsPinnedTreeRealization ⟨v, hv₁⟩ x F₁ ψ₁)
    (h₂ : IsPinnedTreeRealization ⟨v, hv₂⟩ x F₂ ψ₂) :
    (∀ w : S₁,
      (if hw₁ : w.1 ∈ S₁ then ψ₁ ⟨w.1, hw₁⟩ else ψ₂ ⟨w.1, hmem_S₂ hw₁⟩) = ψ₁ w) ∧
    (∀ w : S₂,
      (if hw₁ : w.1 ∈ S₁ then ψ₁ ⟨w.1, hw₁⟩ else ψ₂ ⟨w.1, hmem_S₂ hw₁⟩) = ψ₂ w) ∧
    Function.Injective
      (fun w : V ↦ if hw₁ : w ∈ S₁ then ψ₁ ⟨w, hw₁⟩ else ψ₂ ⟨w, hmem_S₂ hw₁⟩) ∧
    (∀ w : V, w ≠ v →
      (if hw₁ : w ∈ S₁ then ψ₁ ⟨w, hw₁⟩ else ψ₂ ⟨w, hmem_S₂ hw₁⟩) ∈ F₁ ∪ F₂) := by
  let f : V → F × F := fun w ↦ if hw₁ : w ∈ S₁ then ψ₁ ⟨w, hw₁⟩ else ψ₂ ⟨w, hmem_S₂ hw₁⟩
  have hf₁ : ∀ w : S₁, f w.1 = ψ₁ w := fun w ↦ by simp [f, w.2]
  have hf₂ : ∀ w : S₂, f w.1 = ψ₂ w := by
    intro w
    by_cases hw₁ : w.1 ∈ S₁
    · have hw_v : w.1 = v := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hw₁, w.2⟩)
      have heq₁ : (⟨w.1, hw₁⟩ : S₁) = ⟨v, hv₁⟩ := Subtype.ext hw_v
      have heq₂ : w = ⟨v, hv₂⟩ := Subtype.ext hw_v
      have hfw : f w.1 = ψ₁ ⟨w.1, hw₁⟩ := by simp [f, hw₁]
      rw [hfw, heq₁, h₁.1, heq₂, h₂.1]
    · simp [f, hw₁]
  refine ⟨hf₁, hf₂, ?_, ?_⟩
  · intro a b hab
    change f a = f b at hab
    by_cases ha₁ : a ∈ S₁ <;> by_cases hb₁ : b ∈ S₁
    · rw [hf₁ ⟨a, ha₁⟩, hf₁ ⟨b, hb₁⟩] at hab
      exact congrArg Subtype.val (ψ₁.injective hab)
    · have hb₂ : b ∈ S₂ := hmem_S₂ hb₁
      by_cases ha_v : a = v
      · have ha₂ : a ∈ S₂ := ha_v ▸ hv₂
        rw [hf₂ ⟨a, ha₂⟩, hf₂ ⟨b, hb₂⟩] at hab
        exact congrArg Subtype.val (ψ₂.injective hab)
      · have hb_v : b ≠ v := fun h ↦ hb₁ (h ▸ hv₁)
        rw [hf₁ ⟨a, ha₁⟩, hf₂ ⟨b, hb₂⟩] at hab
        have hm₁ := h₁.2 ⟨a, ha₁⟩ (fun h ↦ ha_v (congrArg Subtype.val h))
        have hm₂ := h₂.2 ⟨b, hb₂⟩ (fun h ↦ hb_v (congrArg Subtype.val h))
        exact absurd (hab ▸ hm₁) (Finset.disjoint_right.mp hdisj hm₂)
    · have ha₂ : a ∈ S₂ := hmem_S₂ ha₁
      by_cases hb_v : b = v
      · have hb₂ : b ∈ S₂ := hb_v ▸ hv₂
        rw [hf₂ ⟨a, ha₂⟩, hf₂ ⟨b, hb₂⟩] at hab
        exact congrArg Subtype.val (ψ₂.injective hab)
      · have ha_v : a ≠ v := fun h ↦ ha₁ (h ▸ hv₁)
        rw [hf₂ ⟨a, ha₂⟩, hf₁ ⟨b, hb₁⟩] at hab
        have hm₁ := h₁.2 ⟨b, hb₁⟩ (fun h ↦ hb_v (congrArg Subtype.val h))
        have hm₂ := h₂.2 ⟨a, ha₂⟩ (fun h ↦ ha_v (congrArg Subtype.val h))
        exact absurd (hab.symm ▸ hm₁) (Finset.disjoint_right.mp hdisj hm₂)
    · rw [hf₂ ⟨a, hmem_S₂ ha₁⟩, hf₂ ⟨b, hmem_S₂ hb₁⟩] at hab
      exact congrArg Subtype.val (ψ₂.injective hab)
  · intro w hw
    change f w ∈ F₁ ∪ F₂
    by_cases hw₁ : w ∈ S₁
    · rw [hf₁ ⟨w, hw₁⟩]
      exact Finset.mem_union_left _ (h₁.2 ⟨w, hw₁⟩ (fun h ↦ hw (congrArg Subtype.val h)))
    · rw [hf₂ ⟨w, hmem_S₂ hw₁⟩]
      exact Finset.mem_union_right _
        (h₂.2 ⟨w, hmem_S₂ hw₁⟩ (fun h ↦ hw (congrArg Subtype.val h)))

/-- Multiplicative gluing lower bound across a vertex partition $V = S_1 \cup S_2$ with
$S_1 \cap S_2 = \{v\}$: for any disjoint target sets $F_1, F_2 \subseteq F \times F$ and any
root image $x \in F \times F$, gluing realizations of $(T[S_1], v)$ in $F_1$ and $(T[S_2], v)$
in $F_2$ produces at least the product number of distinct pinned edge-length vectors of
$(T, v)$ in $F_1 \cup F_2$. -/
theorem card_pinnedTreeEdgeLengthVectors_ge_of_partition
    {V : Type*} [Fintype V] [DecidableEq V] {F : Type*} [CommRing F] [DecidableEq F]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V} {S₁ S₂ : Finset V}
    (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂)
    (huniv : S₁ ∪ S₂ = Finset.univ) (hinter : S₁ ∩ S₂ = {v})
    {F₁ F₂ : Finset (F × F)} (hdisj : Disjoint F₁ F₂) (x : F × F) :
    (pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x F₁).card *
      (pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V)) ⟨v, hv₂⟩ x F₂).card ≤
      (pinnedTreeEdgeLengthVectors T v x (F₁ ∪ F₂)).card := by
  classical
  let T₁ := T.induce (S₁ : Set V)
  let T₂ := T.induce (S₂ : Set V)
  let A₁ := pinnedTreeEdgeLengthVectors T₁ ⟨v, hv₁⟩ x F₁
  let A₂ := pinnedTreeEdgeLengthVectors T₂ ⟨v, hv₂⟩ x F₂
  have hmem_S₂ : ∀ {w : V}, w ∉ S₁ → w ∈ S₂ := fun hw ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ _)).resolve_left hw
  let pickΨ₁ : (L₁ : T₁.edgeFinset → F) → L₁ ∈ A₁ → (S₁ ↪ F × F) :=
    fun _ hL₁ ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp hL₁).choose
  have hpickΨ₁ : ∀ (L₁ : T₁.edgeFinset → F) (hL₁ : L₁ ∈ A₁),
      IsPinnedTreeRealization ⟨v, hv₁⟩ x F₁ (pickΨ₁ L₁ hL₁) ∧
        edgeLengthVector T₁ (pickΨ₁ L₁ hL₁) = L₁ :=
    fun _ hL₁ ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp hL₁).choose_spec
  let pickΨ₂ : (L₂ : T₂.edgeFinset → F) → L₂ ∈ A₂ → (S₂ ↪ F × F) :=
    fun _ hL₂ ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp hL₂).choose
  have hpickΨ₂ : ∀ (L₂ : T₂.edgeFinset → F) (hL₂ : L₂ ∈ A₂),
      IsPinnedTreeRealization ⟨v, hv₂⟩ x F₂ (pickΨ₂ L₂ hL₂) ∧
        edgeLengthVector T₂ (pickΨ₂ L₂ hL₂) = L₂ :=
    fun _ hL₂ ↦ (mem_pinnedTreeEdgeLengthVectors_iff.mp hL₂).choose_spec
  let glueFun : (L₁ : T₁.edgeFinset → F) → L₁ ∈ A₁ → (L₂ : T₂.edgeFinset → F) → L₂ ∈ A₂ →
      V → F × F := fun L₁ hL₁ L₂ hL₂ w ↦
    if hw₁ : w ∈ S₁ then pickΨ₁ L₁ hL₁ ⟨w, hw₁⟩ else pickΨ₂ L₂ hL₂ ⟨w, hmem_S₂ hw₁⟩
  let glue : (T₁.edgeFinset → F) × (T₂.edgeFinset → F) → (T.edgeFinset → F) := fun p ↦
    if hp : p.1 ∈ A₁ ∧ p.2 ∈ A₂ then edgeLengthVector T (glueFun p.1 hp.1 p.2 hp.2) else fun _ ↦ 0
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn glue ?_ ?_
  · intro p hp
    obtain ⟨hL₁, hL₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    have hpA : p.1 ∈ A₁ ∧ p.2 ∈ A₂ := ⟨hL₁, hL₂⟩
    obtain ⟨hf₁, _, hinj, hmem⟩ := glue_partition_embedding hv₁ hv₂ hmem_S₂ hinter hdisj
      (pickΨ₁ p.1 hL₁) (pickΨ₂ p.2 hL₂) (hpickΨ₁ p.1 hL₁).1 (hpickΨ₂ p.2 hL₂).1
    have hdef : glue p = edgeLengthVector T (glueFun p.1 hL₁ p.2 hL₂) := by simp [glue, hpA]
    rw [Finset.mem_coe, hdef, mem_pinnedTreeEdgeLengthVectors_iff]
    refine ⟨⟨glueFun p.1 hL₁ p.2 hL₂, hinj⟩, ⟨?_, fun w hw ↦ hmem w hw⟩, rfl⟩
    exact (hf₁ ⟨v, hv₁⟩).trans (hpickΨ₁ p.1 hL₁).1.1
  · intro p hp q hq hEq
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have hpA : p.1 ∈ A₁ ∧ p.2 ∈ A₂ := ⟨hp₁, hp₂⟩
    have hqA : q.1 ∈ A₁ ∧ q.2 ∈ A₂ := ⟨hq₁, hq₂⟩
    obtain ⟨hp_S₁, hp_S₂, _, _⟩ := glue_partition_embedding hv₁ hv₂ hmem_S₂ hinter hdisj
      (pickΨ₁ p.1 hp₁) (pickΨ₂ p.2 hp₂) (hpickΨ₁ p.1 hp₁).1 (hpickΨ₂ p.2 hp₂).1
    obtain ⟨hq_S₁, hq_S₂, _, _⟩ := glue_partition_embedding hv₁ hv₂ hmem_S₂ hinter hdisj
      (pickΨ₁ q.1 hq₁) (pickΨ₂ q.2 hq₂) (hpickΨ₁ q.1 hq₁).1 (hpickΨ₂ q.2 hq₂).1
    have hEq' :
        edgeLengthVector T (glueFun p.1 hp₁ p.2 hp₂) =
          edgeLengthVector T (glueFun q.1 hq₁ q.2 hq₂) := by
      simpa [glue, hpA, hqA] using hEq
    have h₁ : p.1 = q.1 := by
      rw [← (hpickΨ₁ p.1 hp₁).2, ← (hpickΨ₁ q.1 hq₁).2]
      funext ⟨e₁, he₁⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        have heT : s(a₁.1, b₁.1) ∈ T.edgeFinset :=
          T.mem_edgeFinset.mpr (T₁.mem_edgeFinset.mp he₁)
        have heval := congr_fun hEq' ⟨s(a₁.1, b₁.1), heT⟩
        rw [edgeLengthVector_mk, edgeLengthVector_mk] at heval ⊢
        dsimp only [glueFun] at heval
        rw [hp_S₁ a₁, hp_S₁ b₁, hq_S₁ a₁, hq_S₁ b₁] at heval
        exact heval
    have h₂ : p.2 = q.2 := by
      rw [← (hpickΨ₂ p.2 hp₂).2, ← (hpickΨ₂ q.2 hq₂).2]
      funext ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have heT : s(a₂.1, b₂.1) ∈ T.edgeFinset :=
          T.mem_edgeFinset.mpr (T₂.mem_edgeFinset.mp he₂)
        have heval := congr_fun hEq' ⟨s(a₂.1, b₂.1), heT⟩
        rw [edgeLengthVector_mk, edgeLengthVector_mk] at heval ⊢
        dsimp only [glueFun] at heval
        rw [hp_S₂ a₂, hp_S₂ b₂, hq_S₂ a₂, hq_S₂ b₂] at heval
        exact heval
    exact Prod.ext h₁ h₂

end TreeDecomposition

/-! ### 5. Finite Set Partitioning Helpers -/

section FinsetPartitions

/-- Every finite set $S$ with $a + b \le |S|$ contains disjoint subsets $S_1, S_2 \subseteq S$
of cardinalities $a$ and $b$. -/
theorem exists_disjoint_subsets_card {α : Type*} (S : Finset α) (a b : ℕ)
    (h : a + b ≤ S.card) :
    ∃ S₁ S₂ : Finset α, S₁ ⊆ S ∧ S₂ ⊆ S ∧ Disjoint S₁ S₂ ∧ S₁.card = a ∧ S₂.card = b := by
  classical
  have ha : a ≤ S.card := Nat.le_of_add_right_le h
  obtain ⟨S₁, hS₁_mem⟩ := Finset.powersetCard_nonempty.mpr ha
  obtain ⟨hS₁_sub, hS₁_card⟩ := Finset.mem_powersetCard.mp hS₁_mem
  have hb : b ≤ (S \ S₁).card := by
    rw [Finset.card_sdiff_of_subset hS₁_sub, hS₁_card]
    omega
  obtain ⟨S₂, hS₂_mem⟩ := Finset.powersetCard_nonempty.mpr hb
  obtain ⟨hS₂_sub, hS₂_card⟩ := Finset.mem_powersetCard.mp hS₂_mem
  exact ⟨S₁, S₂, hS₁_sub, hS₂_sub.trans Finset.sdiff_subset,
    Disjoint.mono_right hS₂_sub disjoint_sdiff_self_right, hS₁_card, hS₂_card⟩

/-- Every finite set $S$ with $s \cdot m \le |S|$ contains a pairwise disjoint family
$G : \mathrm{Fin}\, s \to \mathrm{Finset}\, \alpha$ of subsets of $S$, each of cardinality $m$. -/
theorem exists_disjoint_family_card {α : Type*} (S : Finset α) (s m : ℕ)
    (h : s * m ≤ S.card) :
    ∃ G : Fin s → Finset α,
      (∀ j, G j ⊆ S) ∧ (∀ j, (G j).card = m) ∧ Pairwise (fun i j ↦ Disjoint (G i) (G j)) := by
  induction s generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  | succ s ih =>
    have hadd : m + s * m ≤ S.card := by
      rw [Nat.succ_mul, add_comm] at h
      exact h
    obtain ⟨G₀, S', hG₀_sub, hS'_sub, hdisj₀, hG₀_card, hS'_card⟩ :=
      exists_disjoint_subsets_card S m (s * m) hadd
    obtain ⟨G', hG'_sub, hG'_card, hG'_disj⟩ := ih S' (hS'_card.symm.le)
    refine ⟨Fin.cons G₀ G', ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases hG₀_sub (fun i ↦ (hG'_sub i).trans hS'_sub) j
    · intro j
      refine Fin.cases hG₀_card hG'_card j
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hdisj₀.mono_right (hG'_sub j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (hdisj₀.mono_right (hG'_sub i)).symm
        | succ j => exact hG'_disj (fun h ↦ hij (congrArg Fin.succ h))

/-- Covering a finite set $E$ by removing two disjoint sets $F_1, F_2$: $|E| \le
|E \setminus F_1| + |E \setminus F_2|$. -/
theorem card_le_add_card_sdiff_of_disjoint {α : Type*} [DecidableEq α]
    (E F₁ F₂ : Finset α) (hdisj : Disjoint F₁ F₂) :
    E.card ≤ (E \ F₁).card + (E \ F₂).card := by
  have hsub : E ⊆ (E \ F₁) ∪ (E \ F₂) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hx₁ : x ∈ F₁
    · exact Or.inr ⟨hx, Finset.disjoint_left.mp hdisj hx₁⟩
    · exact Or.inl ⟨hx, hx₁⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end FinsetPartitions

end Papers.arxiv_2203_10423

end
