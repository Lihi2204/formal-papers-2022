module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.SphericalVoronoiCounting

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Spherical Order-$k$ Voronoi Cells, Density, and Supporting Hyperplanes (`arXiv:2204.01077`)

Defines the closed and open spherical Voronoi cells `sphericalVoronoiCell` and
`sphericalVoronoiOpenCell` and their generating cones `cellCone`, proves pointedness of
`cellCone`, density of open cells inside closed cells under general position, full covering of
$\mathbb{S}^2$, and existence of a supporting normal `n_Q ∈ \mathbb{S}^2` separating the cell
from the origin via Carathéodory's theorem and geometric Hahn–Banach separation.

## Main declarations

- `sphericalVoronoiCell`, `sphericalVoronoiOpenCell`, `cellCone`
- `disjoint_sphericalVoronoiOpenCell`, `sphere_eq_biUnion_sphericalVoronoiCell`
- `cellCone_pointed`, `exists_openCell_near_of_mem_cell`, `closure_sphericalVoronoiOpenCell`,
  `nonempty_sphericalVoronoiOpenCell_iff`
- `exists_supporting_normal_sphericalVoronoiCell`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 406–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Spherical Voronoi Cells and Generating Cones -/

section CellsAndCones

/-- Closed spherical Voronoi cell of a subset `Q` inside `A` on the unit 2-sphere `S²`. -/
noncomputable def sphericalVoronoiCell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) ≤ inner ℝ p (siteLiftVec b)}

theorem sphericalVoronoiCell_def (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiCell A Q =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) ≤ inner ℝ p (siteLiftVec b)} := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiCell_iff {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiCell A Q ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) ≤ inner ℝ p (siteLiftVec b) :=
  Iff.rfl

/-- Open spherical Voronoi cell of a subset `Q` inside `A` on the unit 2-sphere `S²`. -/
noncomputable def sphericalVoronoiOpenCell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) < inner ℝ p (siteLiftVec b)}

theorem sphericalVoronoiOpenCell_def (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiOpenCell A Q =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) < inner ℝ p (siteLiftVec b)} := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiOpenCell_iff {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiOpenCell A Q ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ p (siteLiftVec q) < inner ℝ p (siteLiftVec b) :=
  Iff.rfl

/-- Polyhedral cone in `ℝ³` cutting out `sphericalVoronoiCell A Q` on `S²`. -/
noncomputable def cellCone (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y : EuclideanSpace ℝ (Fin 3) |
    ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ y (siteLiftVec q) ≤ inner ℝ y (siteLiftVec b)}

theorem cellCone_def (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    cellCone A Q =
      {y : EuclideanSpace ℝ (Fin 3) |
        ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ y (siteLiftVec q) ≤ inner ℝ y (siteLiftVec b)} := by
  rfl

@[simp, grind =]
theorem mem_cellCone_iff {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ cellCone A Q ↔
      ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ y (siteLiftVec q) ≤ inner ℝ y (siteLiftVec b) :=
  Iff.rfl

theorem sphericalVoronoiOpenCell_subset_cell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiOpenCell A Q ⊆ sphericalVoronoiCell A Q := by
  intro p hp
  rw [mem_sphericalVoronoiOpenCell_iff] at hp
  exact mem_sphericalVoronoiCell_iff.2 ⟨hp.1, fun q hq b hb ↦ (hp.2 q hq b hb).le⟩

theorem sphericalVoronoiCell_subset_cellCone (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiCell A Q ⊆ cellCone A Q := by
  intro p hp
  exact mem_cellCone_iff.2 (mem_sphericalVoronoiCell_iff.1 hp).2

theorem isClosed_cellCone (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (cellCone A Q) := by
  have heq : cellCone A Q =
      ⋂ q ∈ Q, ⋂ b ∈ A \ Q, {y : EuclideanSpace ℝ (Fin 3) |
        inner ℝ y (siteLiftVec q) ≤ inner ℝ y (siteLiftVec b)} := by
    ext y
    simp only [mem_cellCone_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_biInter fun q _ ↦ isClosed_biInter fun b _ ↦ ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem convex_cellCone (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    Convex ℝ (cellCone A Q) := by
  intro x hx y hy a b ha hb _ q hq d hd
  rw [mem_cellCone_iff] at hx hy
  simp only [inner_add_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx q hq d hd) ha)
    (mul_le_mul_of_nonneg_left (hy q hq d hd) hb)

theorem smul_mem_cellCone {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ cellCone A Q) {r : ℝ} (hr : 0 ≤ r) :
    r • y ∈ cellCone A Q := by
  rw [mem_cellCone_iff] at hy ⊢
  intro q hq b hb
  simp only [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hy q hq b hb) hr

theorem zero_mem_cellCone (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ cellCone A Q := by
  rw [mem_cellCone_iff]
  intro q _ b _
  simp

theorem isClosed_sphericalVoronoiCell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsClosed (sphericalVoronoiCell A Q) := by
  have heq : sphericalVoronoiCell A Q =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ cellCone A Q := by
    ext p
    simp [mem_sphericalVoronoiCell_iff, mem_cellCone_iff]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isClosed.inter (isClosed_cellCone A Q)

theorem isCompact_sphericalVoronoiCell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCompact (sphericalVoronoiCell A Q) := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    (isClosed_sphericalVoronoiCell A Q) fun p hp ↦ (mem_sphericalVoronoiCell_iff.1 hp).1

theorem isOpen_preimage_sphericalVoronoiOpenCell (A Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOpen ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) ⁻¹' sphericalVoronoiOpenCell A Q) := by
  have heq : ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) ⁻¹' sphericalVoronoiOpenCell A Q) =
      ⋂ q ∈ Q, ⋂ b ∈ A \ Q, {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        inner ℝ p.1 (siteLiftVec q) < inner ℝ p.1 (siteLiftVec b)} := by
    ext p
    simp only [Set.mem_preimage, mem_sphericalVoronoiOpenCell_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact and_iff_right p.2
  rw [heq]
  refine isOpen_biInter_finset fun q _ ↦ isOpen_biInter_finset fun b _ ↦ ?_
  exact isOpen_lt (Continuous.inner continuous_subtype_val continuous_const)
    (Continuous.inner continuous_subtype_val continuous_const)

theorem disjoint_sphericalVoronoiOpenCell {A : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hQ₁ : Q₁ ∈ A.powersetCard k)
    (hQ₂ : Q₂ ∈ A.powersetCard k) (hne : Q₁ ≠ Q₂) :
    Disjoint (sphericalVoronoiOpenCell A Q₁) (sphericalVoronoiOpenCell A Q₂) := by
  classical
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h1 : ¬ Q₁ ⊆ Q₂ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub
    (by rw [(Finset.mem_powersetCard.1 hQ₁).2, (Finset.mem_powersetCard.1 hQ₂).2]))
  have h2 : ¬ Q₂ ⊆ Q₁ := fun hsub ↦ hne.symm (Finset.eq_of_subset_of_card_le hsub
    (by rw [(Finset.mem_powersetCard.1 hQ₁).2, (Finset.mem_powersetCard.1 hQ₂).2]))
  obtain ⟨q, hq1, hq2⟩ := Finset.not_subset.1 h1
  obtain ⟨b, hb2, hb1⟩ := Finset.not_subset.1 h2
  have hlt1 := (mem_sphericalVoronoiOpenCell_iff.1 hp₁).2 q hq1 b
    (Finset.mem_sdiff.2 ⟨(Finset.mem_powersetCard.1 hQ₂).1 hb2, hb1⟩)
  have hlt2 := (mem_sphericalVoronoiOpenCell_iff.1 hp₂).2 b hb2 q
    (Finset.mem_sdiff.2 ⟨(Finset.mem_powersetCard.1 hQ₁).1 hq1, hq2⟩)
  linarith

theorem sphere_eq_biUnion_sphericalVoronoiCell {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {k : ℕ} (hk : k ≤ A.card) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q := by
  classical
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun Q _ p hp ↦
    (mem_sphericalVoronoiCell_iff.1 hp).1)
  intro p hp
  suffices h : ∀ m ≤ A.card, ∃ Q ∈ A.powersetCard m, p ∈ sphericalVoronoiCell A Q by
    obtain ⟨Q, hQ, hpQ⟩ := h k hk
    exact Set.mem_biUnion hQ hpQ
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, Finset.mem_powersetCard.2 ⟨Finset.empty_subset _, Finset.card_empty⟩,
      mem_sphericalVoronoiCell_iff.2 ⟨hp, by simp⟩⟩
  | succ m ih =>
    intro hm
    obtain ⟨Q, hQ, hpQ⟩ := ih (by omega)
    rcases Finset.mem_powersetCard.1 hQ with ⟨hQA, hQc⟩
    have hsdiff : (A \ Q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]
      omega
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      (A \ Q).exists_min_image (fun x ↦ inner ℝ p (siteLiftVec x)) hsdiff
    have hq₀A := (Finset.mem_sdiff.1 hq₀_mem).1
    have hq₀Q := (Finset.mem_sdiff.1 hq₀_mem).2
    refine ⟨insert q₀ Q, Finset.mem_powersetCard.2
      ⟨Finset.insert_subset_iff.2 ⟨hq₀A, hQA⟩, by rw [Finset.card_insert_of_notMem hq₀Q, hQc]⟩,
      mem_sphericalVoronoiCell_iff.2 ⟨hp, fun q hq b hb ↦ ?_⟩⟩
    have hb_sdiff : b ∈ A \ Q := by
      rw [Finset.mem_sdiff] at hb ⊢
      exact ⟨hb.1, fun hbQ ↦ hb.2 (Finset.mem_insert_of_mem hbQ)⟩
    rcases Finset.mem_insert.1 hq with rfl | hqQ
    · exact hq₀_min b hb_sdiff
    · exact (mem_sphericalVoronoiCell_iff.1 hpQ).2 q hqQ b hb_sdiff

end CellsAndCones

/-! ### Pointedness and Perturbation Density -/

section PointedAndDensity

theorem cellCone_pointed {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ cellCone A Q) (hny : -y ∈ cellCone A Q) :
    y = 0 := by
  by_contra hy0
  rw [mem_cellCone_iff] at hy hny
  have heq_qb : ∀ q ∈ Q, ∀ b ∈ A \ Q, inner ℝ y (siteLiftVec q) = inner ℝ y (siteLiftVec b) := by
    intro q hq b hb
    have h1 := hy q hq b hb
    have h2 := hny q hq b hb
    simp only [inner_neg_left] at h2
    linarith
  obtain ⟨q₀, hq₀⟩ := hQ
  obtain ⟨b₀, hb₀⟩ := hAQ
  let c : ℝ := inner ℝ y (siteLiftVec q₀)
  have hall : ∀ x ∈ A, inner ℝ y (siteLiftVec x) = c := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact (heq_qb x hxQ b₀ hb₀).trans (heq_qb q₀ hq₀ b₀ hb₀).symm
    · exact (heq_qb q₀ hq₀ x (Finset.mem_sdiff.2 ⟨hx, hxQ⟩)).symm
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy0
  let p : EuclideanSpace ℝ (Fin 3) := (‖y‖)⁻¹ • y
  have hp_sp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']
  exact no_four_equal_score_of_generalPosition hgp Finset.Subset.rfl hA hp_sp
    (c := (‖y‖)⁻¹ * c) fun x hx ↦ by
      simp only [p, real_inner_smul_left, hall x hx]

private lemma exists_common_pos_dir_of_linearIndependent
    {w₁ w₂ : EuclideanSpace ℝ (Fin 3)} (hli : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ u : EuclideanSpace ℝ (Fin 3), 0 < inner ℝ u w₁ ∧ 0 < inner ℝ u w₂ := by
  have hw₁ : w₁ ≠ 0 := by
    intro h0
    have hc := (Fintype.linearIndependent_iff.1 hli) ![1, 0]
      (by simp [Fin.sum_univ_two, h0]) 0
    simp at hc
  have hw₂ : w₂ ≠ 0 := by
    intro h0
    have hc := (Fintype.linearIndependent_iff.1 hli) ![0, 1]
      (by simp [Fin.sum_univ_two, h0]) 1
    simp at hc
  have hn₁ : 0 < ‖w₁‖ := norm_pos_iff.2 hw₁
  have hn₂ : 0 < ‖w₂‖ := norm_pos_iff.2 hw₂
  let e₁ : EuclideanSpace ℝ (Fin 3) := (‖w₁‖)⁻¹ • w₁
  let e₂ : EuclideanSpace ℝ (Fin 3) := (‖w₂‖)⁻¹ • w₂
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn₁, inv_mul_cancel₀ hn₁.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn₂, inv_mul_cancel₀ hn₂.ne']
  have hsum_ne : e₁ + e₂ ≠ 0 := by
    intro h0
    have hc := (Fintype.linearIndependent_iff.1 hli) ![(‖w₁‖)⁻¹, (‖w₂‖)⁻¹]
      (by simpa [Fin.sum_univ_two, e₁, e₂] using h0) 0
    simp only [Fin.isValue, Matrix.cons_val_zero, inv_eq_zero] at hc
    exact hn₁.ne' hc
  have hsum_sq : 0 < ‖e₁ + e₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hsum_ne)
  have hid₁ : 2 * inner ℝ (e₁ + e₂) e₁ = ‖e₁ + e₂‖ ^ 2 := by
    rw [norm_add_sq_real, he₁_norm, he₂_norm, inner_add_left, real_inner_self_eq_norm_sq,
      he₁_norm, real_inner_comm e₂ e₁]
    ring
  have hid₂ : 2 * inner ℝ (e₁ + e₂) e₂ = ‖e₁ + e₂‖ ^ 2 := by
    rw [norm_add_sq_real, he₁_norm, he₂_norm, inner_add_left, real_inner_self_eq_norm_sq,
      he₂_norm]
    ring
  refine ⟨e₁ + e₂, ?_, ?_⟩
  · have h1 : 0 < inner ℝ (e₁ + e₂) e₁ := by linarith
    have hw : w₁ = ‖w₁‖ • e₁ := by
      simp [e₁, smul_smul, mul_inv_cancel₀ hn₁.ne']
    rw [hw, real_inner_smul_right]
    exact mul_pos hn₁ h1
  · have h2 : 0 < inner ℝ (e₁ + e₂) e₂ := by linarith
    have hw : w₂ = ‖w₂‖ • e₂ := by
      simp [e₂, smul_smul, mul_inv_cancel₀ hn₂.ne']
    rw [hw, real_inner_smul_right]
    exact mul_pos hn₂ h2

private lemma exists_inward_dir_of_boundary_cell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ sphericalVoronoiCell A Q)
    {c : ℝ} :
    ∃ u : EuclideanSpace ℝ (Fin 3),
      ∀ q ∈ Q, inner ℝ p₀ (siteLiftVec q) = c →
        ∀ b ∈ A \ Q, inner ℝ p₀ (siteLiftVec b) = c →
          inner ℝ u (siteLiftVec q) < inner ℝ u (siteLiftVec b) := by
  classical
  let TQ := Q.filter fun q ↦ inner ℝ p₀ (siteLiftVec q) = c
  let TB := (A \ Q).filter fun b ↦ inner ℝ p₀ (siteLiftVec b) = c
  by_cases hne : TQ.Nonempty ∧ TB.Nonempty
  · rcases hne with ⟨hTQ, hTB⟩
    have hdisj : Disjoint TQ TB := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx2).1).2 (Finset.mem_filter.1 hx1).1
    have hsub : TQ ∪ TB ⊆ A := Finset.union_subset
      ((Finset.filter_subset _ _).trans hQA)
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset))
    have hcard_le3 : (TQ ∪ TB).card ≤ 3 := by
      by_contra! hgt
      exact no_four_equal_score_of_generalPosition hgp hsub (by omega)
        (mem_sphericalVoronoiCell_iff.1 hp₀).1 fun x hx ↦ by
          rcases Finset.mem_union.1 hx with h | h
          · exact (Finset.mem_filter.1 h).2
          · exact (Finset.mem_filter.1 h).2
    rw [Finset.card_union_of_disjoint hdisj] at hcard_le3
    have hTQ1 : 1 ≤ TQ.card := Finset.card_pos.2 hTQ
    have hTB1 : 1 ≤ TB.card := Finset.card_pos.2 hTB
    have hcases : (TQ.card = 1 ∧ TB.card = 1) ∨ (TQ.card = 2 ∧ TB.card = 1) ∨
        (TQ.card = 1 ∧ TB.card = 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h2
      have hqb : q ≠ b := fun heq ↦ Finset.disjoint_left.1 hdisj
        (hq ▸ Finset.mem_singleton_self q) (hb ▸ heq ▸ Finset.mem_singleton_self b)
      let u := siteLiftVec b - siteLiftVec q
      have hu : u ≠ 0 := sub_ne_zero.2 (siteLiftVec_injective.ne hqb.symm)
      refine ⟨u, fun q' hq' hcq' b' hb' hcb' ↦ ?_⟩
      have hq_eq : q' = q := Finset.mem_singleton.1 (hq ▸ Finset.mem_filter.2 ⟨hq', hcq'⟩)
      have hb_eq : b' = b := Finset.mem_singleton.1 (hb ▸ Finset.mem_filter.2 ⟨hb', hcb'⟩)
      subst hq_eq hb_eq
      rw [← sub_pos, ← inner_sub_right]
      exact real_inner_self_pos.2 hu
    · obtain ⟨q₁, q₂, hq₁₂, hq⟩ := Finset.card_eq_two.1 h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h2
      have hq₁b : q₁ ≠ b := fun heq ↦ Finset.disjoint_left.1 hdisj
        (hq ▸ Finset.mem_insert_self q₁ {q₂}) (hb ▸ heq ▸ Finset.mem_singleton_self b)
      have hq₂b : q₂ ≠ b := fun heq ↦ Finset.disjoint_left.1 hdisj
        (hq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
        (hb ▸ heq ▸ Finset.mem_singleton_self b)
      have hli0 := linearIndependent_siteLiftVec_sub hq₁b.symm hq₁₂ hq₂b.symm
      have hli : LinearIndependent ℝ ![siteLiftVec b - siteLiftVec q₁,
          siteLiftVec b - siteLiftVec q₂] := by
        convert hli0.units_smul ![-1, -1] using 1
        ext i j
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
        · rw [show i = 0 from Fin.ext hi]; simp
        · rw [show i = 1 from Fin.ext hi]; simp
      obtain ⟨u, hu1, hu2⟩ := exists_common_pos_dir_of_linearIndependent hli
      refine ⟨u, fun q' hq' hcq' b' hb' hcb' ↦ ?_⟩
      have hq_mem : q' ∈ TQ := Finset.mem_filter.2 ⟨hq', hcq'⟩
      rw [hq, Finset.mem_insert, Finset.mem_singleton] at hq_mem
      have hb_mem : b' ∈ TB := Finset.mem_filter.2 ⟨hb', hcb'⟩
      rw [hb, Finset.mem_singleton] at hb_mem
      subst hb_mem
      rw [← sub_pos, ← inner_sub_right]
      rcases hq_mem with rfl | rfl <;> assumption
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
      obtain ⟨b₁, b₂, hb₁₂, hb⟩ := Finset.card_eq_two.1 h2
      have hqb₁ : q ≠ b₁ := fun heq ↦ by
        have hq' : q ∈ TQ := by rw [hq]; exact Finset.mem_singleton_self q
        have hb' : b₁ ∈ TB := by rw [hb]; exact Finset.mem_insert_self b₁ {b₂}
        exact Finset.disjoint_left.1 hdisj hq' (heq ▸ hb')
      have hqb₂ : q ≠ b₂ := fun heq ↦ by
        have hq' : q ∈ TQ := by rw [hq]; exact Finset.mem_singleton_self q
        have hb' : b₂ ∈ TB := by
          rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
        exact Finset.disjoint_left.1 hdisj hq' (heq ▸ hb')
      have hli := linearIndependent_siteLiftVec_sub hqb₁ hb₁₂ hqb₂
      obtain ⟨u, hu1, hu2⟩ := exists_common_pos_dir_of_linearIndependent hli
      refine ⟨u, fun q' hq' hcq' b' hb' hcb' ↦ ?_⟩
      have hq_mem : q' ∈ TQ := Finset.mem_filter.2 ⟨hq', hcq'⟩
      rw [hq, Finset.mem_singleton] at hq_mem
      have hb_mem : b' ∈ TB := Finset.mem_filter.2 ⟨hb', hcb'⟩
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hb_mem
      subst hq_mem
      rw [← sub_pos, ← inner_sub_right]
      rcases hb_mem with rfl | rfl <;> assumption
  · refine ⟨0, fun q hq hcq b hb hcb ↦ False.elim ?_⟩
    exact hne ⟨⟨q, Finset.mem_filter.2 ⟨hq, hcq⟩⟩, ⟨b, Finset.mem_filter.2 ⟨hb, hcb⟩⟩⟩

theorem exists_openCell_near_of_mem_cell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ sphericalVoronoiCell A Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ sphericalVoronoiOpenCell A Q, dist p p₀ < ε := by
  classical
  let cmax := Q.sup' hQ fun q ↦ inner ℝ p₀ (siteLiftVec q)
  let cmin := (A \ Q).inf' hAQ fun b ↦ inner ℝ p₀ (siteLiftVec b)
  have hmax_le : ∀ q ∈ Q, inner ℝ p₀ (siteLiftVec q) ≤ cmax := fun q hq ↦
    Finset.le_sup' (fun q ↦ inner ℝ p₀ (siteLiftVec q)) hq
  have hmin_le : ∀ b ∈ A \ Q, cmin ≤ inner ℝ p₀ (siteLiftVec b) := fun b hb ↦
    Finset.inf'_le (fun b ↦ inner ℝ p₀ (siteLiftVec b)) hb
  have hcm : cmax ≤ cmin := by
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hQ fun q ↦ inner ℝ p₀ (siteLiftVec q)
    obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hAQ fun b ↦ inner ℝ p₀ (siteLiftVec b)
    dsimp only [cmax, cmin]
    rw [hq₀_eq, hb₀_eq]
    exact (mem_sphericalVoronoiCell_iff.1 hp₀).2 q₀ hq₀ b₀ hb₀
  rcases hcm.lt_or_eq with hlt | heq
  · refine ⟨p₀, mem_sphericalVoronoiOpenCell_iff.2
      ⟨(mem_sphericalVoronoiCell_iff.1 hp₀).1, fun q hq b hb ↦ ?_⟩, by simpa using hε⟩
    exact (hmax_le q hq).trans_lt (hlt.trans_le (hmin_le b hb))
  · obtain ⟨u, hu⟩ := exists_inward_dir_of_boundary_cell hgp hQA hp₀ (c := cmax)
    let P := Q ×ˢ (A \ Q)
    let Plt := P.filter fun qb ↦
      inner ℝ p₀ (siteLiftVec qb.1) < inner ℝ p₀ (siteLiftVec qb.2)
    let t₁ : ℝ := 1 / (2 * (‖u‖ + 1))
    let t₂ : ℝ := if h : Plt.Nonempty then Plt.inf' h fun qb ↦
      (inner ℝ p₀ (siteLiftVec qb.2) - inner ℝ p₀ (siteLiftVec qb.1)) /
        (|inner ℝ u (siteLiftVec qb.2 - siteLiftVec qb.1)| + 1) else 1
    let t₃ : ℝ := ε / (4 * (‖u‖ + 1))
    have ht₁ : 0 < t₁ := by positivity
    have ht₂ : 0 < t₂ := by
      dsimp [t₂]; split_ifs with h
      · refine (Finset.lt_inf'_iff h).2 fun qb hqb ↦ div_pos ?_ (by positivity)
        linarith [(Finset.mem_filter.1 hqb).2]
      · exact one_pos
    have ht₃ : 0 < t₃ := by positivity
    let t := min t₁ (min t₂ t₃) / 2
    have ht_pos : 0 < t := half_pos (lt_min ht₁ (lt_min ht₂ ht₃))
    have ht_lt₁ : t < t₁ :=
      (half_lt_self (lt_min ht₁ (lt_min ht₂ ht₃))).trans_le (min_le_left _ _)
    have ht_lt₂ : t < t₂ :=
      (half_lt_self (lt_min ht₁ (lt_min ht₂ ht₃))).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have ht_lt₃ : t < t₃ :=
      (half_lt_self (lt_min ht₁ (lt_min ht₂ ht₃))).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    let y := p₀ + t • u
    have hp₀_norm : ‖p₀‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using (mem_sphericalVoronoiCell_iff.1 hp₀).1
    have htu_lt : t * ‖u‖ < 1 / 2 := by
      have h1 : t * ‖u‖ < t₁ * (‖u‖ + 1) := by
        nlinarith [norm_nonneg u]
      have h2 : t₁ * (‖u‖ + 1) = 1 / 2 := by dsimp [t₁]; field_simp
      linarith
    have hy_norm_gt : 1 / 2 < ‖y‖ := by
      have htri : ‖p₀‖ ≤ ‖y‖ + ‖-(t • u)‖ := by
        simpa [y] using norm_add_le y (-(t • u))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
      linarith
    have hy_pos : 0 < ‖y‖ := by linarith
    let p := (‖y‖)⁻¹ • y
    have hp_sp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hp_open : p ∈ sphericalVoronoiOpenCell A Q := by
      refine mem_sphericalVoronoiOpenCell_iff.2 ⟨hp_sp, fun q hq b hb ↦ ?_⟩
      simp only [p, real_inner_smul_left]
      rw [mul_lt_mul_iff_right₀ (inv_pos.2 hy_pos)]
      dsimp [y]
      simp only [inner_add_left, real_inner_smul_left]
      by_cases hlt_qb : inner ℝ p₀ (siteLiftVec q) < inner ℝ p₀ (siteLiftVec b)
      · have hqb_mem : (q, b) ∈ Plt :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hb⟩, hlt_qb⟩
        have htle : t < (inner ℝ p₀ (siteLiftVec b) - inner ℝ p₀ (siteLiftVec q)) /
            (|inner ℝ u (siteLiftVec b - siteLiftVec q)| + 1) := by
          refine ht_lt₂.trans_le ?_
          dsimp [t₂]; rw [dite_eq_left ⟨(q, b), hqb_mem⟩]
          exact Finset.inf'_le _ hqb_mem
        rw [lt_div_iff₀ (by positivity)] at htle
        have habs : -(inner ℝ u (siteLiftVec b) - inner ℝ u (siteLiftVec q)) ≤
            |inner ℝ u (siteLiftVec b - siteLiftVec q)| := by
          rw [inner_sub_right]
          exact neg_le_abs _
        have hmul : -(t * (inner ℝ u (siteLiftVec b) - inner ℝ u (siteLiftVec q))) ≤
            t * |inner ℝ u (siteLiftVec b - siteLiftVec q)| := by
          have := mul_le_mul_of_nonneg_left habs ht_pos.le
          linarith
        linarith
      · have hq_eq : inner ℝ p₀ (siteLiftVec q) = cmax :=
          le_antisymm (hmax_le q hq) (by linarith [hmin_le b hb])
        have hb_eq : inner ℝ p₀ (siteLiftVec b) = cmax :=
          le_antisymm (by linarith) (heq ▸ hmin_le b hb)
        have hu_qb := hu q hq hq_eq b hb hb_eq
        nlinarith
    have hp_dist : dist p p₀ < ε := by
      have hp_sub : p - p₀ = (‖y‖)⁻¹ • ((1 - ‖y‖) • p₀ + t • u) := by
        apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hy_pos.ne'
        dsimp [p, y]
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
        module
      have hdiff_norm : |1 - ‖y‖| ≤ t * ‖u‖ := by
        have h1 : |‖p₀‖ - ‖y‖| ≤ ‖p₀ - y‖ := abs_norm_sub_norm_le p₀ y
        rw [hp₀_norm] at h1
        have h2 : ‖p₀ - y‖ = t * ‖u‖ := by
          dsimp [y]; rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        linarith
      have hle : dist p p₀ ≤ ‖y‖⁻¹ * (2 * t * ‖u‖) := by
        rw [dist_eq_norm, hp_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hy_pos.le)
        calc ‖(1 - ‖y‖) • p₀ + t • u‖
            ≤ ‖(1 - ‖y‖) • p₀‖ + ‖t • u‖ := norm_add_le _ _
          _ = |1 - ‖y‖| * ‖p₀‖ + t * ‖u‖ := by
              rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          _ ≤ t * ‖u‖ + t * ‖u‖ := by rw [hp₀_norm, mul_one]; gcongr
          _ = 2 * t * ‖u‖ := by ring
      have hinv_le : (‖y‖)⁻¹ < 2 := by
        rw [inv_lt_comm₀ hy_pos zero_lt_two]; linarith
      have htu_eps : 4 * t * ‖u‖ < ε := by
        have h1 : 4 * t * ‖u‖ ≤ 4 * t * (‖u‖ + 1) := by nlinarith [ht_pos]
        have h2 : 4 * t * (‖u‖ + 1) < 4 * t₃ * (‖u‖ + 1) := by
          nlinarith [norm_nonneg u]
        have h3 : 4 * t₃ * (‖u‖ + 1) = ε := by dsimp [t₃]; field_simp
        linarith
      calc dist p p₀ ≤ (‖y‖)⁻¹ * (2 * t * ‖u‖) := hle
        _ ≤ 2 * (2 * t * ‖u‖) := mul_le_mul_of_nonneg_right hinv_le.le (by positivity)
        _ = 4 * t * ‖u‖ := by ring
        _ < ε := htu_eps
    exact ⟨p, hp_open, hp_dist⟩

theorem closure_sphericalVoronoiOpenCell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty) :
    closure (sphericalVoronoiOpenCell A Q) = sphericalVoronoiCell A Q := by
  refine Set.Subset.antisymm ((isClosed_sphericalVoronoiCell A Q).closure_subset_iff.2
    (sphericalVoronoiOpenCell_subset_cell A Q)) fun p₀ hp₀ ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp, hdist⟩ := exists_openCell_near_of_mem_cell hgp hQA hQ hAQ hp₀ hε
  exact ⟨p, hp, by rwa [dist_comm]⟩

theorem nonempty_sphericalVoronoiOpenCell_iff
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQA : Q ⊆ A) (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty) :
    (sphericalVoronoiOpenCell A Q).Nonempty ↔ (sphericalVoronoiCell A Q).Nonempty := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, sphericalVoronoiOpenCell_subset_cell A Q hp⟩, fun ⟨p₀, hp₀⟩ ↦ ?_⟩
  obtain ⟨p, hp, -⟩ := exists_openCell_near_of_mem_cell hgp hQA hQ hAQ hp₀ one_pos
  exact ⟨p, hp⟩

end PointedAndDensity

/-! ### Compactness of Convex Hull and Supporting Hyperplanes -/

section SupportingNormal

private lemma isCompact_convexHull_fin_three
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp
  let Δ : Set (Fin 4 → ℝ) := {w ∈ Set.Icc (0 : Fin 4 → ℝ) 1 | ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ :=
    isClosed_Icc.inter (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_cpt : IsCompact Δ :=
    (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := 1)).of_isClosed_subset hΔ_closed fun _ h ↦ h.1
  let K4 : Set (Fin 4 → EuclideanSpace ℝ (Fin 3)) := Set.pi Set.univ fun _ ↦ K
  have hK4_cpt : IsCompact K4 := isCompact_univ_pi fun _ ↦ hK
  let F : (Fin 4 → ℝ) × (Fin 4 → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
    fun wz ↦ ∑ i : Fin 4, wz.1 i • wz.2 i
  have hF_cont : Continuous F := by fun_prop
  have himg : convexHull ℝ K = F '' (Δ ×ˢ K4) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨ι, _, z, w, hzK, hli, hw_pos, hw_sum, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard_le : Fintype.card ι ≤ 4 := by
        have h1 := hli.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
            Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.finrank_le _
        have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
        omega
      let m := Fintype.card ι
      let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
      let w' : Fin 4 → ℝ := fun i ↦ if h : i.1 < m then w (e ⟨i.1, h⟩) else 0
      let z' : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
        if h : i.1 < m then z (e ⟨i.1, h⟩) else k₀
      have hsum_w' : ∑ i : Fin 4, w' i = 1 := by
        have hm_eq : ∑ i : Fin 4, w' i = ∑ j : Fin m, w (e j) := by
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin 4)) (fun i : Fin 4 ↦ i.1 < m) w'
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ¬ i.1 < m), w' i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ dite_eq_right (Finset.mem_filter.1 hi).2
          rw [← hsplit, hzero, add_zero]
          refine Finset.sum_bij (fun (i : Fin 4) hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hcard_le⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            fun i hi ↦ dite_eq_left (Finset.mem_filter.1 hi).2
        rw [hm_eq, Equiv.sum_comp e w, hw_sum]
      have hw'_mem : w' ∈ Δ := by
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, hsum_w'⟩
        · dsimp [w']; split_ifs with h
          · exact (hw_pos _).le
          · exact le_rfl
        · have hle : w' i ≤ ∑ j : Fin 4, w' j := by
            refine Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ i)
            dsimp [w']; split_ifs with h
            · exact (hw_pos _).le
            · exact le_rfl
          simpa using hle.trans_eq hsum_w'
      have hz'_mem : z' ∈ K4 := by
        intro i _
        dsimp [z']; split_ifs with h
        · exact hzK ⟨e ⟨i.1, h⟩, rfl⟩
        · exact hk₀
      have hval : F (w', z') = ∑ j : ι, w j • z j := by
        change ∑ i : Fin 4, w' i • z' i = ∑ j : ι, w j • z j
        have hm_eq : ∑ i : Fin 4, w' i • z' i = ∑ j : Fin m, w (e j) • z (e j) := by
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin 4)) (fun i : Fin 4 ↦ i.1 < m) (fun i ↦ w' i • z' i)
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ¬ i.1 < m),
              w' i • z' i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              dsimp [w', z']
              rw [dite_eq_right (Finset.mem_filter.1 hi).2, zero_smul]
          rw [← hsplit, hzero, add_zero]
          refine Finset.sum_bij (fun (i : Fin 4) hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hcard_le⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            fun i hi ↦ by
              dsimp [w', z']
              rw [dite_eq_left (Finset.mem_filter.1 hi).2,
                dite_eq_left (Finset.mem_filter.1 hi).2]
        rw [hm_eq, Equiv.sum_comp e (fun j ↦ w j • z j)]
      exact ⟨(w', z'), ⟨hw'_mem, hz'_mem⟩, hval⟩
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw_icc, hw_sum⟩, hz_mem⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ ↦ hw_icc.1 i) hw_sum
        fun i _ ↦ subset_convexHull ℝ K (hz_mem i (Set.mem_univ i))
  rw [himg]
  exact (hΔ_cpt.prod hK4_cpt).image hF_cont

private lemma zero_notMem_convexHull_sphericalVoronoiCell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ convexHull ℝ (sphericalVoronoiCell A Q) := by
  classical
  intro h0
  obtain ⟨ι, _, z, w, hzK, -, hw_pos, hw_sum, hsum0⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0
  have hne : Nonempty ι := by
    by_contra hemp
    have : IsEmpty ι := not_nonempty_iff.1 hemp
    simp at hw_sum
  obtain ⟨i₀⟩ := hne
  have hz_cone : ∀ i : ι, z i ∈ cellCone A Q := fun i ↦
    sphericalVoronoiCell_subset_cellCone A Q (hzK ⟨i, rfl⟩)
  have hpos_mem : w i₀ • z i₀ ∈ cellCone A Q :=
    smul_mem_cellCone (hz_cone i₀) (hw_pos i₀).le
  have hrest_mem : ∑ i ∈ Finset.univ.erase i₀, w i • z i ∈ cellCone A Q := by
    refine Finset.induction_on (Finset.univ.erase i₀) (zero_mem_cellCone A Q) ?_
    intro i s _ hs
    rw [Finset.sum_insert ‹i ∉ s›]
    have hadd := convex_cellCone A Q (smul_mem_cellCone (hz_cone i) (hw_pos i).le) hs
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add, smul_smul] using smul_mem_cellCone hadd (show (0 : ℝ) ≤ 2 by norm_num)
  have heq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)
    rw [hsum0] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit |>.symm
  have hneg_mem : -(w i₀ • z i₀) ∈ cellCone A Q := heq ▸ hrest_mem
  have hz0 : w i₀ • z i₀ = 0 := cellCone_pointed hA hgp hQ hAQ hpos_mem hneg_mem
  have hzi0 : z i₀ = 0 := (smul_eq_zero.1 hz0).resolve_left (hw_pos i₀).ne'
  have hnorm : ‖z i₀‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using
      (mem_sphericalVoronoiCell_iff.1 (hzK ⟨i₀, rfl⟩)).1
  simp [hzi0] at hnorm

theorem exists_supporting_normal_sphericalVoronoiCell
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : Q.Nonempty) (hAQ : (A \ Q).Nonempty)
    (hne : (sphericalVoronoiCell A Q).Nonempty) :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ 0 < δ ∧
        ∀ p ∈ sphericalVoronoiCell A Q, δ < inner ℝ n p := by
  have hconv_cpt : IsCompact (convexHull ℝ (sphericalVoronoiCell A Q)) :=
    isCompact_convexHull_fin_three (isCompact_sphericalVoronoiCell A Q)
  have h0_not : (0 : EuclideanSpace ℝ (Fin 3)) ∉ convexHull ℝ (sphericalVoronoiCell A Q) :=
    zero_notMem_convexHull_sphericalVoronoiCell hA hgp hQ hAQ
  obtain ⟨f, u, hfu0, hfu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (sphericalVoronoiCell A Q)) hconv_cpt.isClosed h0_not
  rw [map_zero] at hfu0
  let v : EuclideanSpace ℝ (Fin 3) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm f
  have hv_inner : ∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ v y = f y := fun y ↦
    InnerProductSpace.toDual_symm_apply
  have hv_ne : v ≠ 0 := by
    intro h0
    obtain ⟨p₀, hp₀⟩ := hne
    have hlt := hfu p₀ (subset_convexHull ℝ _ hp₀)
    rw [← hv_inner, h0, inner_zero_left] at hlt
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  let n : EuclideanSpace ℝ (Fin 3) := (‖v‖)⁻¹ • v
  have hn_sp : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  refine ⟨n, u / ‖v‖, hn_sp, div_pos hfu0 hv_pos, fun p hp ↦ ?_⟩
  have hlt := hfu p (subset_convexHull ℝ _ hp)
  rw [← hv_inner] at hlt
  simp only [n, real_inner_smul_left, inv_mul_eq_div]
  exact div_lt_div_of_pos_right hlt hv_pos

end SupportingNormal

end Papers.arxiv_2204_01077

end
