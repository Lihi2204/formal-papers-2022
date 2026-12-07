module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07572.CartesianGrid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Quadtree 2:1 AMR Mesh, Spatial Transfer, and Multirate Subcycling (Section 3)

Formalization of the quadtree mesh, spatial transfer operators, and multirate subcycling
framework from Section 3 (Sections 3.1–3.2 and Figures 2–6) of Donna Calhoun,
Erik Chudzik, and Christiane Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh
Refinement" (`arXiv:2205.07572v2`, CC BY 4.0).

## Main declarations

- Quadtree 2:1 AMR mesh (Figure 2): `Quadrant`, `quadrantWidth`, `quadrantArea`, `quadrantRect`,
  `childQuadrant`, `refineQuadrant`, `iUnion_refineQuadrant_quadrantRect`,
  `disjoint_interior_refineQuadrant`, `sum_refineQuadrant_quadrantArea`, `volume_quadrantRect`,
  `volume_quadrantRect_eq_sum_refineQuadrant`, `IsQuadtreePartition`, `QuadrantAdjacent`,
  `IsWellBalanced`, `twoLevelBalancedMesh`, `threeLevelBalancedMesh`, `unbalancedMeshWitness`.
- Spatial transfer operators (Section 3.1, Figures 3–4): `fineToCoarseCell`,
  `fineToCoarseCell_conservation`, `coarseToFineLattice`, `coarseToFineCell`,
  `coarseToFineCell_conservation`, `coarseToFineCell_evalBiquadratic`,
  `coarseToFineCell_qBar_eq_integral`, `coarseToFineCell_compatible`,
  `fineToCoarseCell_coarseToFineCell`, `isCompatibleCellDofs_refineGrid`.
- Multirate subcycling & ghost-layer reachability (Section 3.2, Figures 5–6): `subcycleDt`,
  `subcycleCascade`, `subcycleTrace`, `subcycleTrace_three_levels`, `count_subcycleTrace`,
  `length_subcycleTrace`, `subcycleTrace_total_time`, `subcycleLevelSteps_sync`, `patchGridBox`,
  `upwind_mem_twoGhostLayer_of_cfl`, `not_upwind_mem_oneGhostLayer_of_twoSteps_cfl_one`.

## Source correspondence

- `af_amr.tex`, Section 3:
  - Figure 2 (`mesh_01.pdf`): `Quadrant`, `refineQuadrant`, `IsQuadtreePartition`,
    `IsWellBalanced`.
  - Section 3.1, Figures 3–4 (`FtoC-eps-converted-to.pdf`, `CtoF-eps-converted-to.pdf`):
    `fineToCoarseCell`, `coarseToFineLattice`, `coarseToFineCell`.
  - Section 3.2, Figures 5–6 (`AMRgrid1d-eps-converted-to.pdf`, `multirate_multirate_drawing.pdf`):
    `subcycleTrace`, `upwind_mem_twoGhostLayer_of_cfl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 1. Quadtree 2:1 AMR Mesh -/

section QuadtreeMesh

/-- A quadtree quadrant at refinement level `level` with integer grid coordinates `(ix, iy)`. -/
@[ext]
structure Quadrant where
  /-- Refinement level $\ell \in \mathbb{N}$ (level `0` is the coarsest base resolution). -/
  level : ℕ
  /-- Horizontal integer quadrant coordinate at level `level`. -/
  ix : ℤ
  /-- Vertical integer quadrant coordinate at level `level`. -/
  iy : ℤ
  deriving DecidableEq

/-- Side length $L / 2^\ell$ of a quadrant at refinement level $\ell$ relative to base domain
width `L`. -/
@[expose] noncomputable def quadrantWidth (L : ℝ) (q : Quadrant) : ℝ :=
  L / (2 : ℝ) ^ q.level

theorem quadrantWidth_def (L : ℝ) (q : Quadrant) :
    quadrantWidth L q = L / (2 : ℝ) ^ q.level := by rfl

theorem quadrantWidth_nonneg {L : ℝ} (hL : 0 ≤ L) (q : Quadrant) : 0 ≤ quadrantWidth L q :=
  div_nonneg hL (pow_nonneg (by norm_num) q.level)

theorem quadrantWidth_pos {L : ℝ} (hL : 0 < L) (q : Quadrant) : 0 < quadrantWidth L q :=
  div_pos hL (pow_pos (by norm_num) q.level)

/-- Physical area $(L / 2^\ell)^2$ of a quadrant `q` on base domain width `L`. -/
noncomputable def quadrantArea (L : ℝ) (q : Quadrant) : ℝ :=
  quadrantWidth L q ^ 2

theorem quadrantArea_def (L : ℝ) (q : Quadrant) :
    quadrantArea L q = quadrantWidth L q ^ 2 := by rfl

/-- Closed physical rectangle $[i_x w, (i_x + 1) w] \times [i_y w, (i_y + 1) w]$ occupied by
quadrant `q` with width $w = L / 2^{q.\mathrm{level}}$. -/
@[expose] noncomputable def quadrantRect (L : ℝ) (q : Quadrant) : Set (ℝ × ℝ) :=
  let w := quadrantWidth L q
  Set.Icc ((q.ix : ℝ) * w) (((q.ix : ℝ) + 1) * w) ×ˢ
    Set.Icc ((q.iy : ℝ) * w) (((q.iy : ℝ) + 1) * w)

theorem quadrantRect_def (L : ℝ) (q : Quadrant) :
    quadrantRect L q =
      Set.Icc ((q.ix : ℝ) * quadrantWidth L q) (((q.ix : ℝ) + 1) * quadrantWidth L q) ×ˢ
        Set.Icc ((q.iy : ℝ) * quadrantWidth L q) (((q.iy : ℝ) + 1) * quadrantWidth L q) := by rfl

@[grind =]
theorem mem_quadrantRect_iff (L : ℝ) (q : Quadrant) (p : ℝ × ℝ) :
    p ∈ quadrantRect L q ↔
      (q.ix : ℝ) * quadrantWidth L q ≤ p.1 ∧
        p.1 ≤ ((q.ix : ℝ) + 1) * quadrantWidth L q ∧
        (q.iy : ℝ) * quadrantWidth L q ≤ p.2 ∧
        p.2 ≤ ((q.iy : ℝ) + 1) * quadrantWidth L q := by
  rw [quadrantRect_def L q, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- The child quadrant at level `q.level + 1` indexed by local offsets `(ox, oy) ∈ Fin 2 × Fin 2`
within parent quadrant `q`. -/
def childQuadrant (q : Quadrant) (ox oy : Fin 2) : Quadrant :=
  ⟨q.level + 1, 2 * q.ix + ox, 2 * q.iy + oy⟩

theorem childQuadrant_def (q : Quadrant) (ox oy : Fin 2) :
    childQuadrant q ox oy = ⟨q.level + 1, 2 * q.ix + ox, 2 * q.iy + oy⟩ := by rfl

theorem childQuadrant_injective (q : Quadrant) :
    Function.Injective (fun p : Fin 2 × Fin 2 ↦ childQuadrant q p.1 p.2) := by
  rintro ⟨ox₁, oy₁⟩ ⟨ox₂, oy₂⟩ h
  simp only [childQuadrant, Quadrant.mk.injEq, true_and] at h
  rcases h with ⟨hx, hy⟩
  have hox : (ox₁ : ℤ) = ox₂ := by linarith
  have hoy : (oy₁ : ℤ) = oy₂ := by linarith
  fin_cases ox₁ <;> fin_cases ox₂ <;> fin_cases oy₁ <;> fin_cases oy₂ <;> simp_all

/-- Refinement of a quadrant `q` at level `ℓ` into its four children at level `ℓ + 1`. -/
def refineQuadrant (q : Quadrant) : Finset Quadrant :=
  {childQuadrant q 0 0, childQuadrant q 1 0, childQuadrant q 0 1, childQuadrant q 1 1}

theorem mem_refineQuadrant_iff (q c : Quadrant) :
    c ∈ refineQuadrant q ↔ ∃ ox oy : Fin 2, c = childQuadrant q ox oy := by
  simp only [refineQuadrant, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  · rintro ⟨ox, oy, rfl⟩
    fin_cases ox <;> fin_cases oy <;> simp

private lemma refineQuadrant_eq_map (q : Quadrant) :
    refineQuadrant q = (Finset.univ : Finset (Fin 2 × Fin 2)).map
      ⟨fun p ↦ childQuadrant q p.1 p.2, childQuadrant_injective q⟩ := by
  ext c
  simp [mem_refineQuadrant_iff, Finset.mem_map, eq_comm]

theorem card_refineQuadrant (q : Quadrant) : (refineQuadrant q).card = 4 := by
  rw [refineQuadrant_eq_map q, Finset.card_map]
  decide

theorem quadrantWidth_childQuadrant (L : ℝ) (q : Quadrant) (ox oy : Fin 2) :
    quadrantWidth L (childQuadrant q ox oy) = quadrantWidth L q / 2 := by
  rw [childQuadrant_def, quadrantWidth_def, quadrantWidth_def L q, pow_succ]
  ring

theorem quadrantArea_childQuadrant (L : ℝ) (q : Quadrant) (ox oy : Fin 2) :
    quadrantArea L (childQuadrant q ox oy) = quadrantArea L q / 4 := by
  rw [quadrantArea_def, quadrantWidth_childQuadrant L q, quadrantArea_def]
  ring

/-- Algebraic area conservation under quadrant refinement: the sum of the areas of the four
children equals the parent quadrant area. -/
theorem sum_refineQuadrant_quadrantArea (L : ℝ) (q : Quadrant) :
    ∑ c ∈ refineQuadrant q, quadrantArea L c = quadrantArea L q := by
  rw [refineQuadrant_eq_map q, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, quadrantArea_childQuadrant, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num; ring

theorem quadrantRect_child_subset (L : ℝ) (q : Quadrant) (ox oy : Fin 2) :
    quadrantRect L (childQuadrant q ox oy) ⊆ quadrantRect L q := by
  intro p hp
  rw [mem_quadrantRect_iff] at hp ⊢
  rw [quadrantWidth_childQuadrant] at hp
  rcases le_or_gt 0 L with hL | hL
  · have hw := quadrantWidth_nonneg hL q
    fin_cases ox <;> fin_cases oy <;>
      (simp only [childQuadrant] at hp; push_cast at hp; norm_num at hp;
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
  · have hw : quadrantWidth L q < 0 := div_neg_of_neg_of_pos hL (pow_pos (by norm_num) _)
    fin_cases ox <;> fin_cases oy <;>
      (simp only [childQuadrant] at hp; push_cast at hp; norm_num at hp; linarith)

/-- **Union decomposition of a refined quadrant**: `quadrantRect L q` equals the union of the
rectangles of its four children in `refineQuadrant q`. -/
theorem iUnion_refineQuadrant_quadrantRect (L : ℝ) (q : Quadrant) :
    (⋃ c ∈ refineQuadrant q, quadrantRect L c) = quadrantRect L q := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun c hc ↦ by
      rcases (mem_refineQuadrant_iff q c).mp hc with ⟨ox, oy, rfl⟩
      exact quadrantRect_child_subset L q ox oy
  · intro p hp
    rw [mem_quadrantRect_iff] at hp; rcases hp with ⟨hx1, hx2, hy1, hy2⟩
    let w := quadrantWidth L q
    have ins : ∀ ox oy : Fin 2, p ∈ quadrantRect L (childQuadrant q ox oy) →
        p ∈ ⋃ c ∈ refineQuadrant q, quadrantRect L c := fun ox oy h ↦
      Set.mem_iUnion₂.mpr ⟨childQuadrant q ox oy, (mem_refineQuadrant_iff q _).mpr ⟨ox, oy, rfl⟩, h⟩
    rcases le_total p.1 (((q.ix : ℝ) + 1 / 2) * w) with hxL | hxR <;>
      rcases le_total p.2 (((q.iy : ℝ) + 1 / 2) * w) with hyB | hyT
    · refine ins 0 0 ?_; rw [mem_quadrantRect_iff, quadrantWidth_childQuadrant]
      simp only [childQuadrant]; push_cast; norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · refine ins 0 1 ?_; rw [mem_quadrantRect_iff, quadrantWidth_childQuadrant]
      simp only [childQuadrant]; push_cast; norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · refine ins 1 0 ?_; rw [mem_quadrantRect_iff, quadrantWidth_childQuadrant]
      simp only [childQuadrant]; push_cast; norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · refine ins 1 1 ?_; rw [mem_quadrantRect_iff, quadrantWidth_childQuadrant]
      simp only [childQuadrant]; push_cast; norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Distinct children of a refined quadrant have disjoint interiors. -/
theorem disjoint_interior_refineQuadrant (L : ℝ) (q : Quadrant) {c₁ c₂ : Quadrant}
    (hc₁ : c₁ ∈ refineQuadrant q) (hc₂ : c₂ ∈ refineQuadrant q) (hne : c₁ ≠ c₂) :
    interior (quadrantRect L c₁) ∩ interior (quadrantRect L c₂) = ∅ := by
  rcases (mem_refineQuadrant_iff q c₁).mp hc₁ with ⟨ox₁, oy₁, rfl⟩
  rcases (mem_refineQuadrant_iff q c₂).mp hc₂ with ⟨ox₂, oy₂, rfl⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Set.mem_inter_iff, quadrantRect_def, quadrantRect_def, interior_prod_eq, interior_prod_eq,
    interior_Icc, interior_Icc, interior_Icc, interior_Icc, Set.mem_prod, Set.mem_prod,
    Set.mem_Ioo, Set.mem_Ioo, Set.mem_Ioo, Set.mem_Ioo,
    quadrantWidth_childQuadrant, quadrantWidth_childQuadrant] at hp
  fin_cases ox₁ <;> fin_cases oy₁ <;> fin_cases ox₂ <;> fin_cases oy₂
  all_goals first
    | exact hne rfl
    | (simp only [childQuadrant] at hp; push_cast at hp; norm_num at hp; linarith)

/-- Exact two-dimensional Lebesgue area of `quadrantRect L q` for `0 ≤ L`. -/
theorem volume_quadrantRect {L : ℝ} (hL : 0 ≤ L) (q : Quadrant) :
    MeasureTheory.volume (quadrantRect L q) = ENNReal.ofReal (quadrantArea L q) := by
  rw [quadrantRect_def, show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      MeasureTheory.volume.prod MeasureTheory.volume from rfl,
    MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [show ((q.ix : ℝ) + 1) * quadrantWidth L q - (q.ix : ℝ) * quadrantWidth L q =
      quadrantWidth L q by ring,
    show ((q.iy : ℝ) + 1) * quadrantWidth L q - (q.iy : ℝ) * quadrantWidth L q =
      quadrantWidth L q by ring,
    ← ENNReal.ofReal_mul (quadrantWidth_nonneg hL q), ← sq, quadrantArea_def]

/-- Measure-theoretic area decomposition of a refined quadrant into its four children. -/
theorem volume_quadrantRect_eq_sum_refineQuadrant {L : ℝ} (hL : 0 ≤ L) (q : Quadrant) :
    MeasureTheory.volume (quadrantRect L q) =
      ∑ c ∈ refineQuadrant q, MeasureTheory.volume (quadrantRect L c) := by
  simp_rw [volume_quadrantRect hL]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ by rw [quadrantArea_def]; positivity),
    sum_refineQuadrant_quadrantArea L q]

/-- A finite set of leaf quadrants `mesh` partitions a root quadrant `root` at scale `L` if the
union of its rectangles equals `quadrantRect L root` and distinct leaves have disjoint interiors.
-/
@[expose] def IsQuadtreePartition (L : ℝ) (root : Quadrant) (mesh : Finset Quadrant) : Prop :=
  (⋃ q ∈ mesh, quadrantRect L q) = quadrantRect L root ∧
    ∀ q₁ ∈ mesh, ∀ q₂ ∈ mesh, q₁ ≠ q₂ →
      interior (quadrantRect L q₁) ∩ interior (quadrantRect L q₂) = ∅

theorem isQuadtreePartition_singleton (L : ℝ) (root : Quadrant) :
    IsQuadtreePartition L root {root} := by
  refine ⟨by simp, fun q₁ h₁ q₂ h₂ hne ↦ ?_⟩
  simp only [Finset.mem_singleton] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) hne

theorem interior_quadrantRect_nonempty {L : ℝ} (hL : 0 < L) (q : Quadrant) :
    (interior (quadrantRect L q)).Nonempty := by
  have hw := quadrantWidth_pos hL q
  refine ⟨(((q.ix : ℝ) + 1 / 2) * quadrantWidth L q,
      ((q.iy : ℝ) + 1 / 2) * quadrantWidth L q), ?_⟩
  rw [quadrantRect_def, interior_prod_eq, interior_Icc, interior_Icc, Set.mem_prod,
    Set.mem_Ioo, Set.mem_Ioo]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

theorem isQuadtreePartition_refineMesh {L : ℝ} (hL : 0 < L) {root q : Quadrant}
    {mesh : Finset Quadrant} (hpart : IsQuadtreePartition L root mesh) (hq : q ∈ mesh) :
    IsQuadtreePartition L root ((mesh.erase q) ∪ refineQuadrant q) := by
  have _ := hL
  refine ⟨?_, ?_⟩
  · ext p
    simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨x, ⟨_, hxm⟩ | hxc, hp⟩
      · rw [← hpart.1]; exact Set.mem_iUnion₂.mpr ⟨x, hxm, hp⟩
      · rw [← hpart.1]; refine Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩
        rw [← iUnion_refineQuadrant_quadrantRect L q]
        exact Set.mem_iUnion₂.mpr ⟨x, hxc, hp⟩
    · intro hp
      rw [← hpart.1] at hp
      rcases Set.mem_iUnion₂.mp hp with ⟨x, hxm, hxp⟩
      by_cases hxq : x = q
      · subst hxq; rw [← iUnion_refineQuadrant_quadrantRect L x] at hxp
        rcases Set.mem_iUnion₂.mp hxp with ⟨c, hc, hcp⟩
        exact ⟨c, Or.inr hc, hcp⟩
      · exact ⟨x, Or.inl ⟨hxq, hxm⟩, hxp⟩
  · intro q₁ h₁ q₂ h₂ hne
    rw [Finset.mem_union] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hpart.2 q₁ (Finset.mem_erase.mp h₁).2 q₂ (Finset.mem_erase.mp h₂).2 hne
    · rcases (mem_refineQuadrant_iff q q₂).mp h₂ with ⟨ox, oy, rfl⟩
      have hdisj := hpart.2 q₁ (Finset.mem_erase.mp h₁).2 q hq (Finset.mem_erase.mp h₁).1
      have hsub := interior_mono (quadrantRect_child_subset L q ox oy)
      exact Set.Subset.antisymm (fun p hp ↦ hdisj ▸ ⟨hp.1, hsub hp.2⟩) (Set.empty_subset _)
    · rcases (mem_refineQuadrant_iff q q₁).mp h₁ with ⟨ox, oy, rfl⟩
      have hdisj := hpart.2 q hq q₂ (Finset.mem_erase.mp h₂).2 (Finset.mem_erase.mp h₂).1.symm
      have hsub := interior_mono (quadrantRect_child_subset L q ox oy)
      exact Set.Subset.antisymm (fun p hp ↦ hdisj ▸ ⟨hsub hp.1, hp.2⟩) (Set.empty_subset _)
    · exact disjoint_interior_refineQuadrant L q h₁ h₂ hne

/-- Two distinct quadrants are adjacent if their closed unit-scale rectangles intersect (either
along an edge or at a corner). -/
def QuadrantAdjacent (q₁ q₂ : Quadrant) : Prop :=
  q₁ ≠ q₂ ∧ (quadrantRect 1 q₁ ∩ quadrantRect 1 q₂).Nonempty

private lemma mem_quadrantRect_scale_iff {L : ℝ} (hL : 0 < L) (q : Quadrant) (p : ℝ × ℝ) :
    p ∈ quadrantRect L q ↔ (p.1 / L, p.2 / L) ∈ quadrantRect 1 q := by
  simp only [mem_quadrantRect_iff, quadrantWidth]
  rw [le_div_iff₀ hL, div_le_iff₀ hL, le_div_iff₀ hL, div_le_iff₀ hL]
  simp only [show ∀ a : ℝ, a * (1 / (2 : ℝ) ^ q.level) * L = a * (L / (2 : ℝ) ^ q.level) from
    fun _ ↦ by ring]

/-- Scale invariance of `QuadrantAdjacent` for any positive domain width `L > 0`. -/
theorem quadrantAdjacent_iff_rect_inter {L : ℝ} (hL : 0 < L) (q₁ q₂ : Quadrant) :
    QuadrantAdjacent q₁ q₂ ↔ q₁ ≠ q₂ ∧ (quadrantRect L q₁ ∩ quadrantRect L q₂).Nonempty := by
  simp only [QuadrantAdjacent, Set.Nonempty, Set.mem_inter_iff]
  constructor
  · rintro ⟨hne, ⟨x, y⟩, h1, h2⟩
    refine ⟨hne, (L * x, L * y), ?_, ?_⟩
    · rw [mem_quadrantRect_scale_iff hL]; simpa [hL.ne'] using h1
    · rw [mem_quadrantRect_scale_iff hL]; simpa [hL.ne'] using h2
  · rintro ⟨hne, p, h1, h2⟩
    rw [mem_quadrantRect_scale_iff hL] at h1 h2
    exact ⟨hne, (p.1 / L, p.2 / L), h1, h2⟩

/-- Decidable exact integer characterization of `QuadrantAdjacent`. -/
theorem quadrantAdjacent_iff_int (q₁ q₂ : Quadrant) :
    QuadrantAdjacent q₁ q₂ ↔
      q₁ ≠ q₂ ∧
        q₁.ix * (2 : ℤ) ^ q₂.level ≤ (q₂.ix + 1) * (2 : ℤ) ^ q₁.level ∧
        q₂.ix * (2 : ℤ) ^ q₁.level ≤ (q₁.ix + 1) * (2 : ℤ) ^ q₂.level ∧
        q₁.iy * (2 : ℤ) ^ q₂.level ≤ (q₂.iy + 1) * (2 : ℤ) ^ q₁.level ∧
        q₂.iy * (2 : ℤ) ^ q₁.level ≤ (q₁.iy + 1) * (2 : ℤ) ^ q₂.level := by
  have hi_iff : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
      ((Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty ↔ a₁ ≤ b₂ ∧ a₂ ≤ b₁) := fun a₁ b₁ a₂ b₂ h₁ h₂ ↦
    ⟨fun ⟨_, hx1, hx2⟩ ↦ ⟨hx1.1.trans hx2.2, hx2.1.trans hx1.2⟩,
     fun ⟨h12, h21⟩ ↦ ⟨max a₁ a₂, ⟨le_max_left _ _, max_le h₁ h21⟩,
       ⟨le_max_right _ _, max_le h12 h₂⟩⟩⟩
  have hxle : ∀ q : Quadrant,
      (q.ix : ℝ) * quadrantWidth 1 q ≤ ((q.ix : ℝ) + 1) * quadrantWidth 1 q :=
    fun q ↦ by have := quadrantWidth_nonneg zero_le_one q; linarith
  have hyle : ∀ q : Quadrant,
      (q.iy : ℝ) * quadrantWidth 1 q ≤ ((q.iy : ℝ) + 1) * quadrantWidth 1 q :=
    fun q ↦ by have := quadrantWidth_nonneg zero_le_one q; linarith
  simp only [QuadrantAdjacent, quadrantRect_def, Set.prod_inter_prod, Set.prod_nonempty_iff,
    hi_iff _ _ _ _ (hxle q₁) (hxle q₂), hi_iff _ _ _ _ (hyle q₁) (hyle q₂)]
  have hcast : ∀ (k : ℤ) (ℓ : ℕ) (m : ℤ) (r : ℕ),
      (k : ℝ) * (1 / (2 : ℝ) ^ ℓ) ≤ ((m : ℝ) + 1) * (1 / (2 : ℝ) ^ r) ↔
        k * (2 : ℤ) ^ r ≤ (m + 1) * (2 : ℤ) ^ ℓ := by
    intro k ℓ m r
    have hreal : (k : ℝ) * (1 / (2 : ℝ) ^ ℓ) ≤ ((m : ℝ) + 1) * (1 / (2 : ℝ) ^ r) ↔
        (k : ℝ) * (2 : ℝ) ^ r ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ ℓ := by
      simp only [div_eq_mul_inv, one_mul]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)]
    rw [hreal]; norm_cast
  simp only [quadrantWidth_def, hcast]
  tauto

instance decidableQuadrantAdjacent : DecidableRel QuadrantAdjacent := fun q₁ q₂ ↦
  decidable_of_iff' _ (quadrantAdjacent_iff_int q₁ q₂)

/-- A quadtree mesh `mesh` is well-balanced (satisfies the 2:1 refinement ratio) if every pair of
adjacent quadrants in `mesh` differs in refinement level by at most `1`. -/
@[expose] def IsWellBalanced (mesh : Finset Quadrant) : Prop :=
  ∀ q₁ ∈ mesh, ∀ q₂ ∈ mesh, QuadrantAdjacent q₁ q₂ →
    q₁.level ≤ q₂.level + 1 ∧ q₂.level ≤ q₁.level + 1

instance decidableIsWellBalanced : DecidablePred IsWellBalanced := fun mesh ↦
  inferInstanceAs (Decidable (∀ q₁ ∈ mesh, ∀ q₂ ∈ mesh, QuadrantAdjacent q₁ q₂ →
    q₁.level ≤ q₂.level + 1 ∧ q₂.level ≤ q₁.level + 1))

/-- **2:1 width ratio**: in a well-balanced mesh on positive domain width `L > 0`, any two
adjacent quadrants satisfy `quadrantWidth L q₁ ≤ 2 * quadrantWidth L q₂` and symmetrically. -/
theorem IsWellBalanced.width_ratio {mesh : Finset Quadrant} (hbal : IsWellBalanced mesh)
    {L : ℝ} (hL : 0 < L) {q₁ q₂ : Quadrant} (h₁ : q₁ ∈ mesh) (h₂ : q₂ ∈ mesh)
    (hadj : QuadrantAdjacent q₁ q₂) :
    quadrantWidth L q₁ ≤ 2 * quadrantWidth L q₂ ∧
      quadrantWidth L q₂ ≤ 2 * quadrantWidth L q₁ := by
  obtain ⟨hl1, hl2⟩ := hbal q₁ h₁ q₂ h₂ hadj
  have hpow : ∀ a b : ℕ, a ≤ b + 1 → L / (2 : ℝ) ^ b ≤ 2 * (L / (2 : ℝ) ^ a) := by
    intro a b hab
    have h2 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b + 1) := by gcongr; norm_num
    rw [pow_succ'] at h2
    calc L / (2 : ℝ) ^ b = 2 * L / (2 * (2 : ℝ) ^ b) := by ring
      _ ≤ 2 * L / (2 : ℝ) ^ a := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = 2 * (L / (2 : ℝ) ^ a) := by ring
  exact ⟨hpow q₂.level q₁.level hl2, hpow q₁.level q₂.level hl1⟩

/-- Non-degenerate 2-level well-balanced mesh on the unit square (levels `1` and `2`, obtained
by refining the root quadrant once and refining its top-right child once). -/
@[expose] def twoLevelBalancedMesh : Finset Quadrant :=
  {⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩}

theorem twoLevelBalancedMesh_def : twoLevelBalancedMesh =
    {⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨2, 2, 3⟩, ⟨2, 3, 3⟩} := by rfl

theorem twoLevelBalancedMesh_partition {L : ℝ} (hL : 0 < L) :
    IsQuadtreePartition L ⟨0, 0, 0⟩ twoLevelBalancedMesh := by
  have h1 := isQuadtreePartition_refineMesh hL (isQuadtreePartition_singleton L ⟨0, 0, 0⟩)
    (Finset.mem_singleton_self _)
  have h2 := isQuadtreePartition_refineMesh hL h1 (by decide : (⟨1, 1, 1⟩ : Quadrant) ∈ _)
  rwa [show (((({⟨0, 0, 0⟩} : Finset Quadrant).erase ⟨0, 0, 0⟩) ∪
    refineQuadrant ⟨0, 0, 0⟩).erase ⟨1, 1, 1⟩) ∪ refineQuadrant ⟨1, 1, 1⟩ =
      twoLevelBalancedMesh by decide] at h2

theorem twoLevelBalancedMesh_wellBalanced : IsWellBalanced twoLevelBalancedMesh := by decide

/-- Non-degenerate 3-level well-balanced mesh on the unit square containing leaves at levels `1`,
`2`, and `3` (global level span `2`, while every adjacent pair satisfies `|ℓ₁ - ℓ₂| ≤ 1`). -/
def threeLevelBalancedMesh : Finset Quadrant :=
  {⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩,
   ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨2, 2, 3⟩,
   ⟨3, 6, 6⟩, ⟨3, 7, 6⟩, ⟨3, 6, 7⟩, ⟨3, 7, 7⟩}

theorem threeLevelBalancedMesh_partition {L : ℝ} (hL : 0 < L) :
    IsQuadtreePartition L ⟨0, 0, 0⟩ threeLevelBalancedMesh := by
  have h3 := isQuadtreePartition_refineMesh hL (twoLevelBalancedMesh_partition hL)
    (by decide : (⟨2, 3, 3⟩ : Quadrant) ∈ _)
  rwa [show ((twoLevelBalancedMesh.erase ⟨2, 3, 3⟩) ∪ refineQuadrant ⟨2, 3, 3⟩) =
      threeLevelBalancedMesh by decide] at h3

theorem threeLevelBalancedMesh_wellBalanced : IsWellBalanced threeLevelBalancedMesh := by
  decide

/-- Non-tautology witness: refining `⟨2, 2, 2⟩` directly adjacent to level-`1` quadrants produces
a valid partition that violates `IsWellBalanced` (level jump `3 - 1 = 2`). -/
def unbalancedMeshWitness : Finset Quadrant :=
  (twoLevelBalancedMesh.erase ⟨2, 2, 2⟩) ∪ refineQuadrant ⟨2, 2, 2⟩

theorem not_unbalancedMeshWitness_wellBalanced : ¬ IsWellBalanced unbalancedMeshWitness := by
  decide

end QuadtreeMesh

/-! ### 2. Spatial Transfer Operators (Section 3.1) -/

section SpatialTransfer

/-- Fine-to-coarse transfer operator: given four `2 × 2` fine cell DOF records `f 0 0`
(bottom-left), `f 1 0` (bottom-right), `f 0 1` (top-left), and `f 1 1` (top-right), computes
the coarse cell DOF record by averaging the four fine cell averages and copying the eight
outer-boundary vertex values of the `2 × 2` block. -/
noncomputable def fineToCoarseCell (f : Fin 2 → Fin 2 → CellDofs) : CellDofs where
  qMM := (f 0 0).qMM
  qPM := (f 1 0).qPM
  qMP := (f 0 1).qMP
  qPP := (f 1 1).qPP
  qZM := (f 0 0).qPM
  qPZ := (f 1 0).qPP
  qZP := (f 0 1).qPP
  qMZ := (f 0 0).qMP
  qBar := (1 / 4 : ℝ) * ((f 0 0).qBar + (f 1 0).qBar + (f 0 1).qBar + (f 1 1).qBar)

theorem fineToCoarseCell_qBar_eq (f : Fin 2 → Fin 2 → CellDofs) :
    (fineToCoarseCell f).qBar =
      (1 / 4 : ℝ) * ∑ ix : Fin 2, ∑ iy : Fin 2, (f ix iy).qBar := by
  simp [fineToCoarseCell, Fin.sum_univ_two]
  ring

/-- **Fine-to-coarse conservation**: four times the coarse cell average equals the sum of the
four fine cell averages. -/
theorem fineToCoarseCell_conservation (f : Fin 2 → Fin 2 → CellDofs) :
    4 * (fineToCoarseCell f).qBar = ∑ ix : Fin 2, ∑ iy : Fin 2, (f ix iy).qBar := by
  rw [fineToCoarseCell_qBar_eq]
  ring

/-- On any compatible `2 × 2` fine cell block, `fineToCoarseCell` yields identical copied
boundary midpoint values regardless of which adjacent fine cell supplies the shared vertex. -/
theorem fineToCoarseCell_eq_of_compatible {f : Fin 2 → Fin 2 → CellDofs}
    (hB : (f 0 0).qPM = (f 1 0).qMM) (hR : (f 1 0).qPP = (f 1 1).qPM)
    (hT : (f 0 1).qPP = (f 1 1).qMP) (hL : (f 0 0).qMP = (f 0 1).qMM) :
    (fineToCoarseCell f).qZM = (f 1 0).qMM ∧
      (fineToCoarseCell f).qPZ = (f 1 1).qPM ∧
      (fineToCoarseCell f).qZP = (f 1 1).qMP ∧
      (fineToCoarseCell f).qMZ = (f 0 1).qMM :=
  ⟨hB, hR, hT, hL⟩

/-- Point values of the coarse reconstructed biquadratic polynomial on the `5 × 5` fine lattice
$\{-1, -1/2, 0, 1/2, 1\}^2$. -/
noncomputable def coarseToFineLattice (d : CellDofs) (k l : Fin 5) : ℝ :=
  evalBiquadratic (reconstructBiquadratic d) ((k : ℝ) / 2 - 1) ((l : ℝ) / 2 - 1)

theorem coarseToFineLattice_def (d : CellDofs) (k l : Fin 5) :
    coarseToFineLattice d k l =
      evalBiquadratic (reconstructBiquadratic d) ((k : ℝ) / 2 - 1) ((l : ℝ) / 2 - 1) := by rfl

/-- Coarse-to-fine transfer operator: evaluates the coarse reconstructed biquadratic polynomial
`evalBiquadratic (reconstructBiquadratic d)` at the `5 × 5` fine lattice
$\{-1, -1/2, 0, 1/2, 1\}^2$ and computes each of the four fine cell averages via 2D Simpson's
rule (`simpsonFlux2D id ...`). -/
noncomputable def coarseToFineCell (d : CellDofs) (ix iy : Fin 2) : CellDofs :=
  let qRec := evalBiquadratic (reconstructBiquadratic d)
  let xL : ℝ := (ix : ℝ) - 1
  let xM : ℝ := (ix : ℝ) - 1 / 2
  let xR : ℝ := (ix : ℝ)
  let yL : ℝ := (iy : ℝ) - 1
  let yM : ℝ := (iy : ℝ) - 1 / 2
  let yR : ℝ := (iy : ℝ)
  { qMM := qRec xL yL
    qPM := qRec xR yL
    qMP := qRec xL yR
    qPP := qRec xR yR
    qZM := qRec xM yL
    qPZ := qRec xR yM
    qZP := qRec xM yR
    qMZ := qRec xL yM
    qBar := simpsonFlux2D id
      (qRec xL yL) (qRec xM yL) (qRec xR yL)
      (qRec xL yM) (qRec xM yM) (qRec xR yM)
      (qRec xL yR) (qRec xM yR) (qRec xR yR) }

/-- Explicit equivalence between `coarseToFineCell` and sampling `coarseToFineLattice` at the
`3 × 3` sub-grid of the `5 × 5` fine lattice for `(ix, iy) ∈ Fin 2 × Fin 2`. -/
theorem coarseToFineCell_eq_lattice (d : CellDofs) (ix iy : Fin 2) :
    let k0 : Fin 5 := ⟨2 * ix.val, by omega⟩
    let k1 : Fin 5 := ⟨2 * ix.val + 1, by omega⟩
    let k2 : Fin 5 := ⟨2 * ix.val + 2, by omega⟩
    let l0 : Fin 5 := ⟨2 * iy.val, by omega⟩
    let l1 : Fin 5 := ⟨2 * iy.val + 1, by omega⟩
    let l2 : Fin 5 := ⟨2 * iy.val + 2, by omega⟩
    coarseToFineCell d ix iy =
      { qMM := coarseToFineLattice d k0 l0, qPM := coarseToFineLattice d k2 l0
        qMP := coarseToFineLattice d k0 l2, qPP := coarseToFineLattice d k2 l2
        qZM := coarseToFineLattice d k1 l0, qPZ := coarseToFineLattice d k2 l1
        qZP := coarseToFineLattice d k1 l2, qMZ := coarseToFineLattice d k0 l1
        qBar := simpsonFlux2D id
          (coarseToFineLattice d k0 l0) (coarseToFineLattice d k1 l0)
          (coarseToFineLattice d k2 l0) (coarseToFineLattice d k0 l1)
          (coarseToFineLattice d k1 l1) (coarseToFineLattice d k2 l1)
          (coarseToFineLattice d k0 l2) (coarseToFineLattice d k1 l2)
          (coarseToFineLattice d k2 l2) } := by
  fin_cases ix <;> fin_cases iy <;> simp only [coarseToFineCell, coarseToFineLattice] <;> norm_num

private def affineShift1D (a0 a1 : ℝ) (a α : Fin 3) : ℝ :=
  match a.val, α.val with
  | 0, 0 => 1 | 1, 0 => a0 | 1, 1 => a1
  | 2, 0 => a0 ^ 2 | 2, 1 => 2 * a0 * a1 | 2, 2 => a1 ^ 2 | _, _ => 0

private def shiftBiquadratic (c : BiquadraticCoeff) (a0 a1 b0 b1 : ℝ) : BiquadraticCoeff where
  coeff α β :=
    ∑ a : Fin 3, ∑ b : Fin 3, c.coeff a b * affineShift1D a0 a1 a α * affineShift1D b0 b1 b β

private lemma evalBiquadratic_shiftBiquadratic (c : BiquadraticCoeff) (a0 a1 b0 b1 ξ η : ℝ) :
    evalBiquadratic (shiftBiquadratic c a0 a1 b0 b1) ξ η =
      evalBiquadratic c (a0 + a1 * ξ) (b0 + b1 * η) := by
  simp only [evalBiquadratic_eq, shiftBiquadratic, affineShift1D, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private lemma simpsonFlux2D_biquadratic_eq_cellAverageRef (c : BiquadraticCoeff) :
    simpsonFlux2D id
        (evalBiquadratic c (-1) (-1)) (evalBiquadratic c 0 (-1)) (evalBiquadratic c 1 (-1))
        (evalBiquadratic c (-1) 0) (evalBiquadratic c 0 0) (evalBiquadratic c 1 0)
        (evalBiquadratic c (-1) 1) (evalBiquadratic c 0 1) (evalBiquadratic c 1 1) =
      cellAverageRef c := by
  rw [simpsonFlux2D_def, cellAverageRef_eq]; simp only [evalBiquadratic_eq, id_eq]; ring

private lemma coarseToFineCell_eq_dofsOfBiquadratic_shift (d : CellDofs) (ix iy : Fin 2) :
    coarseToFineCell d ix iy =
      dofsOfBiquadratic (shiftBiquadratic (reconstructBiquadratic d)
        ((ix : ℝ) - 1 / 2) (1 / 2) ((iy : ℝ) - 1 / 2) (1 / 2)) := by
  have hsh : ∀ a b : ℝ,
      evalBiquadratic (shiftBiquadratic (reconstructBiquadratic d)
        ((ix : ℝ) - 1 / 2) (1 / 2) ((iy : ℝ) - 1 / 2) (1 / 2)) a b =
      evalBiquadratic (reconstructBiquadratic d)
        ((ix : ℝ) - 1 / 2 + 1 / 2 * a) ((iy : ℝ) - 1 / 2 + 1 / 2 * b) :=
    fun a b ↦ evalBiquadratic_shiftBiquadratic _ _ _ _ _ a b
  refine CellDofs.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) (-1) (-1)
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) 1 (-1)
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) (-1) 1
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) 1 1
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) 0 (-1)
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) 1 0
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) 0 1
    rw [hsh]; congr 1 <;> ring_nf
  · change evalBiquadratic _ _ _ = evalBiquadratic (shiftBiquadratic _ _ _ _ _) (-1) 0
    rw [hsh]; congr 1 <;> ring_nf
  · change simpsonFlux2D id _ _ _ _ _ _ _ _ _ =
      cellAverageRef (shiftBiquadratic (reconstructBiquadratic d) _ _ _ _)
    rw [← simpsonFlux2D_biquadratic_eq_cellAverageRef]; simp only [hsh]; congr 2 <;> ring_nf

/-- **Sub-cell biquadratic consistency**: reconstructing the biquadratic polynomial on each fine
cell produced by `coarseToFineCell d ix iy` reproduces the coarse reconstructed polynomial on that
sub-quadrant under the affine change of reference coordinates. -/
theorem coarseToFineCell_evalBiquadratic (d : CellDofs) (ix iy : Fin 2) (ξ η : ℝ) :
    evalBiquadratic (reconstructBiquadratic (coarseToFineCell d ix iy)) ξ η =
      evalBiquadratic (reconstructBiquadratic d)
        ((ix : ℝ) - 1 / 2 + (1 / 2) * ξ) ((iy : ℝ) - 1 / 2 + (1 / 2) * η) := by
  rw [coarseToFineCell_eq_dofsOfBiquadratic_shift d, reconstructBiquadratic_dofsOfBiquadratic,
    evalBiquadratic_shiftBiquadratic]

/-- **Exactness of 2D Simpson fine cell averages**: each fine cell average `(coarseToFineCell d
ix iy).qBar` equals the exact double integral of the coarse biquadratic polynomial over the
sub-quadrant `[ix - 1, ix] × [iy - 1, iy]`. -/
theorem coarseToFineCell_qBar_eq_integral (d : CellDofs) (ix iy : Fin 2) :
    (coarseToFineCell d ix iy).qBar =
      ∫ y in ((iy : ℝ) - 1)..(iy : ℝ), ∫ x in ((ix : ℝ) - 1)..(ix : ℝ),
        evalBiquadratic (reconstructBiquadratic d) x y := by
  let c := reconstructBiquadratic d
  let c4 : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if ha : a.val < 3 then if hb : b.val < 3 then c.coeff ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0 else 0
  have hP : ∀ x y : ℝ,
      (∑ a : Fin 4, ∑ b : Fin 4, c4 a b * x ^ (a : ℕ) * y ^ (b : ℕ)) =
        evalBiquadratic c x y := fun x y ↦ by
    simp only [c4, evalBiquadratic_eq, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; ring
  have hsim := mul_simpsonFlux2D_bicubic_poly c4 ((ix : ℝ) - 1) (ix : ℝ) ((iy : ℝ) - 1) (iy : ℝ)
  simp_rw [hP] at hsim
  rw [show ((ix : ℝ) - ((ix : ℝ) - 1)) * ((iy : ℝ) - ((iy : ℝ) - 1)) = 1 by ring, one_mul,
    show (((ix : ℝ) - 1) + (ix : ℝ)) / 2 = (ix : ℝ) - 1 / 2 by ring,
    show (((iy : ℝ) - 1) + (iy : ℝ)) / 2 = (iy : ℝ) - 1 / 2 by ring] at hsim
  simpa [coarseToFineCell, c] using hsim

/-- **Coarse-to-fine conservation**: the sum of the four fine cell averages produced by
`coarseToFineCell d` equals `4 * d.qBar` (matching the coarse cell integral over `[-1, 1]^2`). -/
theorem coarseToFineCell_conservation (d : CellDofs) :
    (∑ ix : Fin 2, ∑ iy : Fin 2, (coarseToFineCell d ix iy).qBar) = 4 * d.qBar := by
  have hbar : cellAverageRef (reconstructBiquadratic d) = d.qBar :=
    congrArg CellDofs.qBar (dofsOfBiquadratic_reconstructBiquadratic d)
  rw [← hbar, cellAverageRef_eq]
  simp only [Fin.sum_univ_two, coarseToFineCell, simpsonFlux2D_def, evalBiquadratic_eq, id_eq,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

theorem coarseToFineCell_conservation_sum (d : CellDofs) :
    (coarseToFineCell d 0 0).qBar + (coarseToFineCell d 1 0).qBar +
      (coarseToFineCell d 0 1).qBar + (coarseToFineCell d 1 1).qBar = 4 * d.qBar := by
  have h := coarseToFineCell_conservation d; simp only [Fin.sum_univ_two] at h; linarith

/-- Internal interface compatibility among the four fine cells produced by `coarseToFineCell d`.
-/
theorem coarseToFineCell_compatible (d : CellDofs) :
    (∀ iy : Fin 2,
      (coarseToFineCell d 0 iy).qPM = (coarseToFineCell d 1 iy).qMM ∧
      (coarseToFineCell d 0 iy).qPZ = (coarseToFineCell d 1 iy).qMZ ∧
      (coarseToFineCell d 0 iy).qPP = (coarseToFineCell d 1 iy).qMP) ∧
    (∀ ix : Fin 2,
      (coarseToFineCell d ix 0).qMP = (coarseToFineCell d ix 1).qMM ∧
      (coarseToFineCell d ix 0).qZP = (coarseToFineCell d ix 1).qZM ∧
      (coarseToFineCell d ix 0).qPP = (coarseToFineCell d ix 1).qPM) :=
  ⟨fun _ ↦ by simp [coarseToFineCell], fun _ ↦ by simp [coarseToFineCell]⟩

/-- **Retraction property**: coarsening the four fine cells produced by `coarseToFineCell d` via
`fineToCoarseCell` recovers `d` identically. -/
@[simp]
theorem fineToCoarseCell_coarseToFineCell (d : CellDofs) :
    fineToCoarseCell (coarseToFineCell d) = d := by
  have hd := dofsOfBiquadratic_reconstructBiquadratic d
  have hcons := coarseToFineCell_conservation_sum d
  ext
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qMM hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qPM hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qMP hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qPP hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qZM hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qPZ hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qZP hd
  · simp only [fineToCoarseCell, coarseToFineCell]; norm_num; exact congrArg CellDofs.qMZ hd
  · simp only [fineToCoarseCell]; linarith

/-- Global 2:1 refinement of a compatible 2D array of `CellDofs` via `coarseToFineCell`. -/
noncomputable def refineGridDofs (d : ℤ → ℤ → CellDofs) (i j : ℤ) : CellDofs :=
  coarseToFineCell (d (i / 2) (j / 2))
    (if i % 2 = 0 then 0 else 1) (if j % 2 = 0 then 0 else 1)

/-- Refining any interface-compatible grid DOF array via `coarseToFineCell` preserves global
interface compatibility `IsCompatibleCellDofs` (hence yields a globally $C^0$ fine reconstruction
via `continuous_globalReconstructOfDofs`). -/
theorem isCompatibleCellDofs_refineGrid {d : ℤ → ℤ → CellDofs} (hd : IsCompatibleCellDofs d) :
    IsCompatibleCellDofs (refineGridDofs d) := by
  have hmod : ∀ n : ℤ, n % 2 = 0 ∨ n % 2 = 1 := fun n ↦ by omega
  have hsucc0 : ∀ n : ℤ, n % 2 = 0 → (n + 1) / 2 = n / 2 ∧ (n + 1) % 2 = 1 := fun n hn ↦ by omega
  have hsucc1 : ∀ n : ℤ, n % 2 = 1 → (n + 1) / 2 = n / 2 + 1 ∧ (n + 1) % 2 = 0 :=
    fun n hn ↦ by omega
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases hmod i with hi | hi
    · obtain ⟨hdiv, hrem⟩ := hsucc0 i hi
      simp only [refineGridDofs, hi, hdiv, hrem, ite_true, one_ne_zero, ite_false]
      exact (coarseToFineCell_compatible (d (i / 2) (j / 2))).1 _
    · obtain ⟨hdiv, hrem⟩ := hsucc1 i hi
      have hv := hd.1 (i / 2) (j / 2)
      have hV := evalBiquadratic_reconstruct_continuous_vertical _ _ hv.1 hv.2.1 hv.2.2
      rcases hmod j with hj | hj <;>
        simp only [refineGridDofs, hi, hj, hdiv, hrem, ite_true, one_ne_zero, ite_false,
          coarseToFineCell, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      · refine ⟨by simpa using hV (-1),
          by convert hV (-1 / 2) using 2 <;> norm_num, by simpa using hV 0⟩
      · refine ⟨by simpa using hV 0,
          by convert hV (1 / 2) using 2 <;> norm_num, by simpa using hV 1⟩
  · rcases hmod j with hj | hj
    · obtain ⟨hdiv, hrem⟩ := hsucc0 j hj
      simp only [refineGridDofs, hj, hdiv, hrem, ite_true, one_ne_zero, ite_false]
      exact (coarseToFineCell_compatible (d (i / 2) (j / 2))).2 _
    · obtain ⟨hdiv, hrem⟩ := hsucc1 j hj
      have hh := hd.2 (i / 2) (j / 2)
      have hH := evalBiquadratic_reconstruct_continuous_horizontal _ _ hh.1 hh.2.1 hh.2.2
      rcases hmod i with hi | hi <;>
        simp only [refineGridDofs, hi, hj, hdiv, hrem, ite_true, one_ne_zero, ite_false,
          coarseToFineCell, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      · refine ⟨by simpa using hH (-1),
          by convert hH (-1 / 2) using 2 <;> norm_num, by simpa using hH 0⟩
      · refine ⟨by simpa using hH 0,
          by convert hH (1 / 2) using 2 <;> norm_num, by simpa using hH 1⟩

private lemma witnessQuadratic_eval (x y : ℝ) :
    witnessQuadratic x y = x ^ 2 * y ^ 2 + 2 * x - 3 * y + 5 := by rfl

/-- Concrete verification of `coarseToFineCell` and `fineToCoarseCell` on the non-degenerate
biquadratic benchmark `sampleCellDofs witnessQuadratic 2 2 0 0`: exact fine cell averages,
exact sub-cell reconstruction, conservation, and retraction. -/
theorem witnessQuadratic_coarseToFine_check :
    let d := sampleCellDofs witnessQuadratic 2 2 0 0
    (coarseToFineCell d 0 0).qBar = 101 / 18 ∧
      (coarseToFineCell d 1 0).qBar = 137 / 18 ∧
      (coarseToFineCell d 0 1).qBar = 47 / 18 ∧
      (coarseToFineCell d 1 1).qBar = 83 / 18 ∧
      (∑ ix : Fin 2, ∑ iy : Fin 2, (coarseToFineCell d ix iy).qBar) = 4 * d.qBar ∧
      fineToCoarseCell (coarseToFineCell d) = d ∧
      ∀ ix iy : Fin 2, ∀ ξ η : ℝ,
        evalBiquadratic (reconstructBiquadratic (coarseToFineCell d ix iy)) ξ η =
          witnessQuadratic ((ix : ℝ) - 1 / 2 + (1 / 2) * ξ)
            ((iy : ℝ) - 1 / 2 + (1 / 2) * η) := by
  intro d
  have hrec : ∀ ξ η : ℝ,
      evalBiquadratic (reconstructBiquadratic d) ξ η = witnessQuadratic ξ η :=
    evalBiquadratic_reconstruct_witnessQuadratic
  refine ⟨?_, ?_, ?_, ?_, coarseToFineCell_conservation d,
    fineToCoarseCell_coarseToFineCell d, fun ix iy ξ η ↦ ?_⟩
  · simp only [coarseToFineCell, hrec, simpsonFlux2D_def, witnessQuadratic_eval, id_eq,
      Fin.val_zero, Nat.cast_zero]; norm_num
  · simp only [coarseToFineCell, hrec, simpsonFlux2D_def, witnessQuadratic_eval, id_eq,
      Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]; norm_num
  · simp only [coarseToFineCell, hrec, simpsonFlux2D_def, witnessQuadratic_eval, id_eq,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; norm_num
  · simp only [coarseToFineCell, hrec, simpsonFlux2D_def, witnessQuadratic_eval, id_eq,
      Fin.val_one, Nat.cast_one]; norm_num
  · rw [coarseToFineCell_evalBiquadratic, hrec]

end SpatialTransfer

/-! ### 3. Multirate Subcycling and Ghost-Layer Reachability (Section 3.2) -/

section Subcycling

/-- Local time step $\Delta t_{\ell + r} = \Delta t_\ell / 2^r$ at relative refinement depth `r`
for a base coarse time step `dt₀`. -/
noncomputable def subcycleDt (dt₀ : ℝ) (r : ℕ) : ℝ :=
  dt₀ / (2 : ℝ) ^ r

theorem subcycleDt_def (dt₀ : ℝ) (r : ℕ) : subcycleDt dt₀ r = dt₀ / (2 : ℝ) ^ r := by rfl

theorem subcycleDt_succ (dt₀ : ℝ) (r : ℕ) : subcycleDt dt₀ (r + 1) = subcycleDt dt₀ r / 2 := by
  simp only [subcycleDt, pow_succ]
  ring

/-- Recursive multirate cascade at finest-level substep index `k` across levels `ℓ` through
`ℓ + r`: level `ℓ + r` advances one step, and on even substeps `k % 2 = 0` it recursively triggers
the coarser cascade at substep index `k / 2`. -/
def subcycleCascade (ℓ : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [ℓ]
  | r + 1, k =>
    if k % 2 = 0 then (ℓ + r + 1) :: subcycleCascade ℓ r (k / 2)
    else [ℓ + r + 1]

/-- Ordered trace of refinement levels advanced during one coarse-grid step `Δt_ℓ` across
levels `ℓ, ℓ + 1, ..., ℓ + d`. -/
def subcycleTrace (ℓ d : ℕ) : List ℕ :=
  (List.range (2 ^ d)).flatMap (subcycleCascade ℓ d)

/-- Prefix count of steps taken at refinement level `lvl` during the first `m` finest-level
substeps of a `d`-deep multirate cycle starting at base level `ℓ`. -/
def subcycleLevelSteps (ℓ d m lvl : ℕ) : ℕ :=
  ((List.range m).flatMap (subcycleCascade ℓ d)).count lvl

theorem subcycleTrace_zero (ℓ : ℕ) : subcycleTrace ℓ 0 = [ℓ] := by
  simp [subcycleTrace, subcycleCascade]

theorem subcycleTrace_one (ℓ : ℕ) : subcycleTrace ℓ 1 = [ℓ + 1, ℓ, ℓ + 1] := by
  simp [subcycleTrace, subcycleCascade, List.range_succ]

/-- Exact match with the 3-level subcycling sequence (7 substeps):
`[ℓ + 2, ℓ + 1, ℓ, ℓ + 2, ℓ + 2, ℓ + 1, ℓ + 2]`. -/
theorem subcycleTrace_three_levels (ℓ : ℕ) :
    subcycleTrace ℓ 2 = [ℓ + 2, ℓ + 1, ℓ, ℓ + 2, ℓ + 2, ℓ + 1, ℓ + 2] := by
  simp [subcycleTrace, subcycleCascade, List.range_succ, Nat.add_assoc]

private lemma mem_subcycleCascade_bounds {ℓ r k m : ℕ} (hm : m ∈ subcycleCascade ℓ r k) :
    ℓ ≤ m ∧ m ≤ ℓ + r := by
  induction r generalizing k with
  | zero => simp only [subcycleCascade, List.mem_singleton] at hm; subst hm; exact ⟨le_rfl, le_rfl⟩
  | succ r ih =>
    simp only [subcycleCascade] at hm; split_ifs at hm
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨by omega, by omega⟩
      · have := ih hm'; exact ⟨this.1, by omega⟩
    · simp only [List.mem_singleton] at hm; subst hm; exact ⟨by omega, by omega⟩

private lemma count_subcycleCascade_top (ℓ r k : ℕ) :
    (subcycleCascade ℓ r k).count (ℓ + r) = 1 := by
  cases r with
  | zero => simp [subcycleCascade]
  | succ r =>
    simp only [subcycleCascade, ← Nat.add_assoc]
    split_ifs
    · rw [List.count_cons_self, List.count_eq_zero.mpr (fun hm ↦ by
        have := (mem_subcycleCascade_bounds hm).2; omega)]
    · simp

private lemma count_flatMap_range {α : Type*} [DecidableEq α] (f : ℕ → List α) (n : ℕ) (x : α) :
    ((List.range n).flatMap f).count x = ∑ k ∈ Finset.range n, (f k).count x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih,
      Finset.sum_range_succ]

private lemma sum_range_two_mul (g : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]; ring

private lemma subcycleLevelSteps_two_mul_top (ℓ d m : ℕ) :
    subcycleLevelSteps ℓ (d + 1) (2 * m) (ℓ + d + 1) = 2 * m := by
  rw [subcycleLevelSteps, count_flatMap_range]
  have h1 : ∀ k : ℕ, (subcycleCascade ℓ (d + 1) k).count (ℓ + d + 1) = 1 := fun k ↦ by
    simpa [Nat.add_assoc] using count_subcycleCascade_top ℓ (d + 1) k
  simp [h1]

private lemma subcycleLevelSteps_two_mul_le (ℓ d m lvl : ℕ) (hlvl : lvl ≤ ℓ + d) :
    subcycleLevelSteps ℓ (d + 1) (2 * m) lvl = subcycleLevelSteps ℓ d m lvl := by
  rw [subcycleLevelSteps, subcycleLevelSteps, count_flatMap_range, count_flatMap_range,
    sum_range_two_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : (subcycleCascade ℓ (d + 1) (2 * k)).count lvl =
      (subcycleCascade ℓ d k).count lvl := by
    simp only [subcycleCascade, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [List.count_cons_of_ne (by omega)]
  have hod : (subcycleCascade ℓ (d + 1) (2 * k + 1)).count lvl = 0 := by
    simp only [subcycleCascade, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    simp [List.count_singleton]; omega
  rw [hev, hod, add_zero]

/-- **Exact multirate step counts**: in `subcycleTrace ℓ d`, level `ℓ + r` (`r ≤ d`) is updated
exact `2 ^ r` times, while levels outside `[ℓ, ℓ + d]` are updated `0` times. -/
theorem count_subcycleTrace (ℓ d : ℕ) :
    (∀ r ≤ d, (subcycleTrace ℓ d).count (ℓ + r) = 2 ^ r) ∧
      (∀ m, m < ℓ ∨ ℓ + d < m → (subcycleTrace ℓ d).count m = 0) := by
  have hsteps : ∀ d' r, r ≤ d' → subcycleLevelSteps ℓ d' (2 ^ d') (ℓ + r) = 2 ^ r := by
    intro d'; induction d' with
    | zero =>
      intro r hr; have hr0 : r = 0 := by omega
      subst hr0; simp [subcycleLevelSteps, subcycleCascade]
    | succ d' ih =>
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · rw [pow_succ', show ℓ + (d' + 1) = ℓ + d' + 1 by omega]
        exact subcycleLevelSteps_two_mul_top ℓ d' (2 ^ d')
      · rw [pow_succ', subcycleLevelSteps_two_mul_le ℓ d' (2 ^ d') (ℓ + r) (by omega)]
        exact ih r (by omega)
  refine ⟨fun r hr ↦ by simpa [subcycleTrace, subcycleLevelSteps] using hsteps d r hr,
    fun m hm ↦ ?_⟩
  rw [List.count_eq_zero]; intro hmem
  rcases (List.mem_flatMap.mp hmem) with ⟨k, _, hmk⟩
  have := mem_subcycleCascade_bounds hmk; omega

/-- Total number of single-level grid advances in `subcycleTrace ℓ d` equals `2 ^ (d + 1) - 1`. -/
theorem length_subcycleTrace (ℓ d : ℕ) :
    (subcycleTrace ℓ d).length = 2 ^ (d + 1) - 1 := by
  have hlen : ∀ m, (subcycleTrace ℓ m).length = ∑ k ∈ Finset.range (2 ^ m),
      (subcycleCascade ℓ m k).length := fun m ↦ by
    rw [subcycleTrace, List.length_flatMap]
    induction (2 ^ m) with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  induction d with
  | zero => simp [subcycleTrace, subcycleCascade]
  | succ d ih =>
    have hsum : ∑ k ∈ Finset.range (2 ^ (d + 1)), (subcycleCascade ℓ (d + 1) k).length =
        2 ^ (d + 1) + ∑ k ∈ Finset.range (2 ^ d), (subcycleCascade ℓ d k).length := by
      rw [pow_succ', sum_range_two_mul]
      have hterm : ∀ k, (subcycleCascade ℓ (d + 1) (2 * k)).length +
          (subcycleCascade ℓ (d + 1) (2 * k + 1)).length =
          2 + (subcycleCascade ℓ d k).length := fun k ↦ by
        simp [subcycleCascade, Nat.mul_mod_right, show (2 * k + 1) % 2 = 1 by omega]; omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hlen (d + 1), hsum, ← hlen d, ih]
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- **Total physical time conservation**: at every level `ℓ + r` (`r ≤ d`), multiplying the step
count in `subcycleTrace ℓ d` by its local time step `subcycleDt dt₀ r` equals `dt₀`. -/
theorem subcycleTrace_total_time (dt₀ : ℝ) (ℓ d r : ℕ) (hr : r ≤ d) :
    ((subcycleTrace ℓ d).count (ℓ + r) : ℝ) * subcycleDt dt₀ r = dt₀ := by
  rw [(count_subcycleTrace ℓ d).1 r hr, subcycleDt_def]; push_cast
  field_simp [show ((2 : ℝ) ^ r) ≠ 0 by positivity]

/-- **Multirate synchronization invariant**: after `tIdx * 2 ^ (d - r)` finest-level substeps,
every level `ℓ + s` with `r ≤ s ≤ d` has reached exact physical time `tIdx * subcycleDt dt₀ r`. -/
theorem subcycleLevelSteps_sync (dt₀ : ℝ) (ℓ d r s tIdx : ℕ) (hr : r ≤ s) (hs : s ≤ d) :
    (subcycleLevelSteps ℓ d (tIdx * 2 ^ (d - r)) (ℓ + s) : ℝ) * subcycleDt dt₀ s =
      (tIdx : ℝ) * subcycleDt dt₀ r := by
  have htop : ∀ d' m, subcycleLevelSteps ℓ d' m (ℓ + d') = m := fun d' m ↦ by
    rw [subcycleLevelSteps, count_flatMap_range]; simp [count_subcycleCascade_top]
  have hcnt : ∀ d' s', r ≤ s' → s' ≤ d' →
      subcycleLevelSteps ℓ d' (tIdx * 2 ^ (d' - r)) (ℓ + s') = tIdx * 2 ^ (s' - r) := by
    intro d'; induction d' with
    | zero =>
      intro s' hrs hsd
      have hs0 : s' = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hs0 hr0; simpa using htop 0 tIdx
    | succ d' ih =>
      intro s' hrs hsd
      rcases eq_or_lt_of_le hsd with rfl | hlt
      · exact htop (d' + 1) _
      · rw [show tIdx * 2 ^ (d' + 1 - r) = 2 * (tIdx * 2 ^ (d' - r)) by
          rw [show d' + 1 - r = (d' - r) + 1 by omega, pow_succ']; ring,
          subcycleLevelSteps_two_mul_le ℓ d' _ (ℓ + s') (by omega)]
        exact ih s' hrs (by omega)
  rw [hcnt d s hr hs, subcycleDt_def, subcycleDt_def]; push_cast
  rw [show (2 : ℝ) ^ s = (2 : ℝ) ^ r * (2 : ℝ) ^ (s - r) by rw [← pow_add, Nat.add_sub_cancel' hr]]
  field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity, show (2 : ℝ) ^ (s - r) ≠ 0 by positivity]

/-- Physical coordinate box $[x_{i_{\min}-1/2}, x_{i_{\max}+1/2}] \times
[y_{j_{\min}-1/2}, y_{j_{\max}+1/2}]$ covered by a Cartesian patch of cells `[iMin, iMax] ×
[jMin, jMax]`. -/
noncomputable def patchGridBox (dx dy : ℝ) (iMin iMax jMin jMax : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (cellLeftEdge dx iMin) (cellRightEdge dx iMax) ×ˢ
    Set.Icc (cellLeftEdge dy jMin) (cellRightEdge dy jMax)

theorem mem_patchGridBox_iff (dx dy : ℝ) (iMin iMax jMin jMax : ℤ) (p : ℝ × ℝ) :
    p ∈ patchGridBox dx dy iMin iMax jMin jMax ↔
      cellLeftEdge dx iMin ≤ p.1 ∧ p.1 ≤ cellRightEdge dx iMax ∧
        cellLeftEdge dy jMin ≤ p.2 ∧ p.2 ≤ cellRightEdge dy jMax := by
  rw [patchGridBox, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- First substep stencil reachability: every cell `(i, j)` in the 1st ghost layer draws its
1-cell neighborhood inside the 2nd ghost layer. -/
theorem ghostLayer_step_one_stencil {iMin iMax jMin jMax i j i' j' : ℤ}
    (hi : i ∈ Set.Icc (iMin - 1) (iMax + 1)) (hj : j ∈ Set.Icc (jMin - 1) (jMax + 1))
    (hi' : i' ∈ Set.Icc (i - 1) (i + 1)) (hj' : j' ∈ Set.Icc (j - 1) (j + 1)) :
    i' ∈ Set.Icc (iMin - 2) (iMax + 2) ∧ j' ∈ Set.Icc (jMin - 2) (jMax + 2) :=
  ⟨⟨by linarith [hi.1, hi'.1], by linarith [hi.2, hi'.2]⟩,
   ⟨by linarith [hj.1, hj'.1], by linarith [hj.2, hj'.2]⟩⟩

/-- Second substep stencil reachability: every interior cell `(i, j)` draws its 1-cell
neighborhood inside the 1st ghost layer (updated during the first substep). -/
theorem ghostLayer_step_two_stencil {iMin iMax jMin jMax i j i' j' : ℤ}
    (hi : i ∈ Set.Icc iMin iMax) (hj : j ∈ Set.Icc jMin jMax)
    (hi' : i' ∈ Set.Icc (i - 1) (i + 1)) (hj' : j' ∈ Set.Icc (j - 1) (j + 1)) :
    i' ∈ Set.Icc (iMin - 1) (iMax + 1) ∧ j' ∈ Set.Icc (jMin - 1) (jMax + 1) :=
  ⟨⟨by linarith [hi.1, hi'.1], by linarith [hi.2, hi'.2]⟩,
   ⟨by linarith [hj.1, hj'.1], by linarith [hj.2, hj'.2]⟩⟩

/-- **2-ghost-layer physical reachability under `CFL ≤ 1`**: over two substeps `0 ≤ τ ≤ 2 * dt`
satisfying `max (|a| * dt / dx) (|b| * dt / dy) ≤ 1`, any upwind foot `(x - a * τ, y - b * τ)`
originating in the interior patch box stays inside the 2-ghost-layer patch box. -/
theorem upwind_mem_twoGhostLayer_of_cfl {a b dt dx dy τ x y : ℝ} {iMin iMax jMin jMax : ℤ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hτ0 : 0 ≤ τ) (hτdt : τ ≤ 2 * dt)
    (hcfl : max (|a| * dt / dx) (|b| * dt / dy) ≤ 1)
    (hp : (x, y) ∈ patchGridBox dx dy iMin iMax jMin jMax) :
    (x - a * τ, y - b * τ) ∈
      patchGridBox dx dy (iMin - 2) (iMax + 2) (jMin - 2) (jMax + 2) := by
  have hx_dt : |a| * dt ≤ dx := by simpa using (div_le_iff₀ hdx).mp ((le_max_left _ _).trans hcfl)
  have hy_dt : |b| * dt ≤ dy := by simpa using (div_le_iff₀ hdy).mp ((le_max_right _ _).trans hcfl)
  have hx_bound : |a * τ| ≤ 2 * dx := by
    rw [abs_mul, abs_of_nonneg hτ0]
    nlinarith [mul_le_mul_of_nonneg_left hτdt (abs_nonneg a)]
  have hy_bound : |b * τ| ≤ 2 * dy := by
    rw [abs_mul, abs_of_nonneg hτ0]
    nlinarith [mul_le_mul_of_nonneg_left hτdt (abs_nonneg b)]
  obtain ⟨_, _⟩ := abs_le.mp hx_bound; obtain ⟨_, _⟩ := abs_le.mp hy_bound
  rw [mem_patchGridBox_iff] at hp ⊢
  simp only [cellLeftEdge_def, cellRightEdge_def] at hp ⊢
  push_cast at hp ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Sharpness witness: one layer of ghost cells is insufficient for two substeps at `CFL = 1`. -/
theorem not_upwind_mem_oneGhostLayer_of_twoSteps_cfl_one :
    max (|1| * (1 : ℝ) / 1) (|0| * (1 : ℝ) / 1) ≤ 1 ∧
      (cellLeftEdge 1 0, cellCenter 1 0) ∈ patchGridBox 1 1 0 3 0 3 ∧
      (cellLeftEdge 1 0 - 1 * (2 * 1), cellCenter 1 0 - 0 * (2 * 1)) ∉
        patchGridBox 1 1 (0 - 1) (3 + 1) (0 - 1) (3 + 1) := by
  simp only [mem_patchGridBox_iff, cellLeftEdge_def, cellRightEdge_def, cellCenter_def]
  norm_num

end Subcycling


end Papers.arxiv_2205_07572
