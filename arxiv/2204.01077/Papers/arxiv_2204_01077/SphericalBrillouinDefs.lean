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

public import Mathlib.Topology.Subpath
public import Papers.arxiv_2204_01077.SphericalVoronoiComplex

import PaperLib.Topology.Path.Arc

/-!
# Spherical Order-$k$ Brillouin Complex Definitions and Disjointness (`arXiv:2204.01077`, §2.4)

Defines the spherical order-$k$ Brillouin tessellation (`sphericalBrillouinVertices`,
`sphericalBrillouinEdgePairs`, `sphericalBrillouinRegions`) as the overlay of the spherical
order-$(k-1)$ and order-$k$ Voronoi tessellations, establishes edge-pair and open-edge/vertex
disjointness across adjacent orders, proves existence of a nonempty Brillouin open region, and
packages half-arc subpath parametrization lemmas for the bipartite Euler subdivision.

## Main declarations

- `sphericalBrillouinVertices`, `sphericalBrillouinEdgePairs`, `sphericalBrillouinRegions`
- `disjoint_sphericalVoronoiEdgePairs_pred`, `disjoint_openEdgeSet_brillouin`,
  `disjoint_sphericalBrillouinVertices_openEdgeSet`
- `exists_mem_brillouin_openCell_inter`, `subpath_half_props`, `exists_brillouinEdgeArc_param`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 427–441).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace unitInterval

namespace Papers.arxiv_2204_01077

/-! ### Spherical Order-$k$ Brillouin Complex Definitions -/

section BrillouinDefs

/-- Vertices of the spherical order-$k$ Brillouin tessellation (`Vor_{k-1} ∪ Vor_k`).
For `k = 1`, `Vor_0` and `Vor_1` share `V_0`, so this coincides with `Vor_1`. -/
noncomputable def sphericalBrillouinVertices (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  sphericalVoronoiVertices (k - 1) A ∪ sphericalVoronoiVertices k A

theorem sphericalBrillouinVertices_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalBrillouinVertices k A =
      sphericalVoronoiVertices (k - 1) A ∪ sphericalVoronoiVertices k A := by
  rfl

@[simp, grind =]
theorem mem_sphericalBrillouinVertices_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalBrillouinVertices k A ↔
      p ∈ sphericalVoronoiVertices (k - 1) A ∨ p ∈ sphericalVoronoiVertices k A := by
  rw [sphericalBrillouinVertices_def, Finset.mem_union]

/-- Edge pairs of the spherical order-$k$ Brillouin tessellation (`E_{k-1} ∪ E_k`). -/
noncomputable def sphericalBrillouinEdgePairs (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))) :=
  sphericalVoronoiEdgePairs (k - 1) A ∪ sphericalVoronoiEdgePairs k A

theorem sphericalBrillouinEdgePairs_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalBrillouinEdgePairs k A =
      sphericalVoronoiEdgePairs (k - 1) A ∪ sphericalVoronoiEdgePairs k A := by
  rfl

@[simp, grind =]
theorem mem_sphericalBrillouinEdgePairs_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {sp : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))} :
    sp ∈ sphericalBrillouinEdgePairs k A ↔
      sp ∈ sphericalVoronoiEdgePairs (k - 1) A ∨ sp ∈ sphericalVoronoiEdgePairs k A := by
  rw [sphericalBrillouinEdgePairs_def, Finset.mem_union]

/-- Regions of the spherical order-$k$ Brillouin tessellation: pairs `(Q₁, Q₂)` of `(k-1)`- and
`k`-subsets with nonempty open-cell intersection. -/
noncomputable def sphericalBrillouinRegions (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ((A.powersetCard (k - 1)) ×ˢ (A.powersetCard k)).filter fun qp ↦
    (sphericalVoronoiOpenCell A qp.1 ∩ sphericalVoronoiOpenCell A qp.2).Nonempty

theorem sphericalBrillouinRegions_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalBrillouinRegions k A = by
      classical
      exact ((A.powersetCard (k - 1)) ×ˢ (A.powersetCard k)).filter fun qp ↦
        (sphericalVoronoiOpenCell A qp.1 ∩ sphericalVoronoiOpenCell A qp.2).Nonempty := by
  rfl

@[simp, grind =]
theorem mem_sphericalBrillouinRegions_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {qp : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))} :
    qp ∈ sphericalBrillouinRegions k A ↔
      qp.1 ∈ A.powersetCard (k - 1) ∧ qp.2 ∈ A.powersetCard k ∧
        (sphericalVoronoiOpenCell A qp.1 ∩ sphericalVoronoiOpenCell A qp.2).Nonempty := by
  classical
  simp only [sphericalBrillouinRegions_def, Finset.mem_filter, Finset.mem_product, and_assoc]

end BrillouinDefs

/-! ### Edge/Vertex Disjointness and Arc Subpath Infrastructure -/

section BrillouinDisjointnessAndArcs

/-- Edge sets of order `k - 1` and order `k` spherical Voronoi tessellations are disjoint for
`2 ≤ k`. -/
theorem disjoint_sphericalVoronoiEdgePairs_pred {k : ℕ} (hk2 : 2 ≤ k)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (sphericalVoronoiEdgePairs (k - 1) A) (sphericalVoronoiEdgePairs k A) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have h1 := (Finset.mem_powersetCard.1 (mem_sphericalVoronoiEdgePairs_iff.1 he₁).1).2
  have h2 := (Finset.mem_powersetCard.1 (mem_sphericalVoronoiEdgePairs_iff.1 he₂).1).2
  omega

private lemma mem_sphericalBrillouinEdgePairs_bounds {k : ℕ} (hk2 : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {e : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ sphericalBrillouinEdgePairs k A) :
    e.1 ⊆ A ∧ e.2 ⊆ A \ e.1 ∧ e.2.card = 2 ∧ k - 2 ≤ e.1.card ∧ e.1.card ≤ k - 1 := by
  rw [mem_sphericalBrillouinEdgePairs_iff] at he
  rcases he with he' | he' <;> rcases mem_sphericalVoronoiEdgePairs_iff.1 he' with ⟨hS, hP, -⟩
  · have hSc := (Finset.mem_powersetCard.1 hS).2
    exact ⟨(Finset.mem_powersetCard.1 hS).1, (Finset.mem_powersetCard.1 hP).1,
      (Finset.mem_powersetCard.1 hP).2, by omega, by omega⟩
  · have hSc := (Finset.mem_powersetCard.1 hS).2
    exact ⟨(Finset.mem_powersetCard.1 hS).1, (Finset.mem_powersetCard.1 hP).1,
      (Finset.mem_powersetCard.1 hP).2, by omega, by omega⟩

/-- Distinct edge pairs in the order-$k$ Brillouin tessellation (`2 ≤ k`) have disjoint open
edge interiors. -/
theorem disjoint_openEdgeSet_brillouin {k : ℕ} (hk2 : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ sphericalBrillouinEdgePairs k A) (he₂ : e₂ ∈ sphericalBrillouinEdgePairs k A)
    (hne : e₁ ≠ e₂) :
    Disjoint (openEdgeSet A e₁.1 e₁.2) (openEdgeSet A e₂.1 e₂.2) := by
  obtain ⟨hS₁A, hP₁S, hP₁c, hc₁_lo, hc₁_hi⟩ := mem_sphericalBrillouinEdgePairs_bounds hk2 he₁
  obtain ⟨hS₂A, hP₂S, hP₂c, hc₂_lo, hc₂_hi⟩ := mem_sphericalBrillouinEdgePairs_bounds hk2 he₂
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_openEdgeSet_iff] at hp₁ hp₂
  rcases hp₁ with ⟨_, c₁, hs₁, hx₁, hy₁⟩
  rcases hp₂ with ⟨_, c₂, hs₂, hx₂, hy₂⟩
  have hc_eq : c₁ = c₂ := by
    by_contra hne_c
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · have hsub : e₁.1 ∪ e₁.2 ⊆ e₂.1 := by
        intro x hx
        have hxA : x ∈ A := (Finset.mem_union.1 hx).elim (fun h ↦ hS₁A h)
          (fun h ↦ Finset.sdiff_subset (hP₁S h))
        have hlt2 : inner ℝ p (siteLiftVec x) < c₂ :=
          (Finset.mem_union.1 hx).elim (fun h ↦ (hs₁ x h).trans hlt)
            (fun h ↦ by rw [hx₁ x h]; exact hlt)
        by_contra hxS₂
        by_cases hxP₂ : x ∈ e₂.2
        · linarith [hx₂ x hxP₂]
        · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₂, hxP₂]⟩)) hlt2.not_gt
      have hdisj : Disjoint e₁.1 e₁.2 := Finset.disjoint_sdiff.mono_right hP₁S
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hP₁c] at hle
      omega
    · have hsub : e₂.1 ∪ e₂.2 ⊆ e₁.1 := by
        intro x hx
        have hxA : x ∈ A := (Finset.mem_union.1 hx).elim (fun h ↦ hS₂A h)
          (fun h ↦ Finset.sdiff_subset (hP₂S h))
        have hlt1 : inner ℝ p (siteLiftVec x) < c₁ :=
          (Finset.mem_union.1 hx).elim (fun h ↦ (hs₂ x h).trans hgt)
            (fun h ↦ by rw [hx₂ x h]; exact hgt)
        by_contra hxS₁
        by_cases hxP₁ : x ∈ e₁.2
        · linarith [hx₁ x hxP₁]
        · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₁, hxP₁]⟩)) hlt1.not_gt
      have hdisj : Disjoint e₂.1 e₂.2 := Finset.disjoint_sdiff.mono_right hP₂S
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hP₂c] at hle
      omega
  subst hc_eq
  have hS_eq : e₁.1 = e₂.1 := by
    ext x
    constructor
    · intro hx
      have hlt := hs₁ x hx
      by_contra hxS₂
      by_cases hxP₂ : x ∈ e₂.2
      · linarith [hx₂ x hxP₂]
      · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨hS₁A hx, by simp [hxS₂, hxP₂]⟩)) hlt.not_gt
    · intro hx
      have hlt := hs₂ x hx
      by_contra hxS₁
      by_cases hxP₁ : x ∈ e₁.2
      · linarith [hx₁ x hxP₁]
      · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨hS₂A hx, by simp [hxS₁, hxP₁]⟩)) hlt.not_gt
  have hP_eq : e₁.2 = e₂.2 := by
    ext x
    constructor
    · intro hx
      have heq := hx₁ x hx
      by_contra hxP₂
      by_cases hxS₂ : x ∈ e₂.1
      · linarith [hs₂ x hxS₂]
      · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨Finset.sdiff_subset (hP₁S hx),
          by simp [hxS₂, hxP₂]⟩)) (by linarith)
    · intro hx
      have heq := hx₂ x hx
      by_contra hxP₁
      by_cases hxS₁ : x ∈ e₁.1
      · linarith [hs₁ x hxS₁]
      · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨Finset.sdiff_subset (hP₂S hx),
          by simp [hxS₁, hxP₁]⟩)) (by linarith)
  exact hne (Prod.ext hS_eq hP_eq)

/-- No vertex of the order-$k$ Brillouin tessellation (`2 ≤ k`) lies in any open Brillouin edge
interior. -/
theorem disjoint_sphericalBrillouinVertices_openEdgeSet {k : ℕ} (hk2 : 2 ≤ k)
    {A S P : Finset (EuclideanSpace ℝ (Fin 2))} (he : (S, P) ∈ sphericalBrillouinEdgePairs k A) :
    Disjoint (sphericalBrillouinVertices k A : Set (EuclideanSpace ℝ (Fin 3)))
      (openEdgeSet A S P) := by
  obtain ⟨hSA, hPS, hPc, hSc_lo, hSc_hi⟩ := mem_sphericalBrillouinEdgePairs_bounds hk2 he
  dsimp only at hSc_lo hSc_hi
  rw [Set.disjoint_left]
  intro p hpV hpE
  rw [mem_openEdgeSet_iff] at hpE
  rcases hpE with ⟨_, cE, hsE, hxE, hyE⟩
  have hcore : ∀ j, k - 3 ≤ j → j ≤ k - 1 → p ∉ sphericalVoronoiVertexSet j A := by
    intro j hj_lo hj_hi hpj
    rw [mem_sphericalVoronoiVertexSet_iff] at hpj
    rcases hpj with ⟨_, T, hT, cT, hcT, hcardT, -⟩
    rcases lt_trichotomy cT cE with hlt | rfl | hgt
    · have hsub : T ⊆ S := fun t ht ↦ by
        by_contra htS
        have htA := (Finset.mem_powersetCard.1 hT).1 ht
        by_cases htP : t ∈ P
        · linarith [hcT t ht, hxE t htP]
        · linarith [hcT t ht, hyE t (Finset.mem_sdiff.2 ⟨htA, by simp [htS, htP]⟩)]
      have hfilt : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < cT) ⊆ S := fun x hx ↦ by
        have hxA := (Finset.mem_filter.1 hx).1
        have hlt_x := (Finset.mem_filter.1 hx).2
        by_contra hxS
        by_cases hxP : x ∈ P
        · linarith [hxE x hxP]
        · linarith [hyE x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩)]
      have hdisj : Disjoint (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cT) T :=
        Finset.disjoint_left.2 fun x hx hxT ↦ by linarith [(Finset.mem_filter.1 hx).2, hcT x hxT]
      have hle := Finset.card_le_card (Finset.union_subset hfilt hsub)
      rw [Finset.card_union_of_disjoint hdisj, hcardT, (Finset.mem_powersetCard.1 hT).2] at hle
      omega
    · have hsub : T ⊆ P := fun t ht ↦ by
        have htA := (Finset.mem_powersetCard.1 hT).1 ht
        by_contra htP
        by_cases htS : t ∈ S
        · linarith [hcT t ht, hsE t htS]
        · linarith [hcT t ht, hyE t (Finset.mem_sdiff.2 ⟨htA, by simp [htS, htP]⟩)]
      have hle := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.1 hT).2, hPc] at hle
      omega
    · have hsub : S ∪ P ⊆ A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cT := fun x hx ↦
        Finset.mem_filter.2 (Finset.mem_union.1 hx |>.elim
          (fun h ↦ ⟨hSA h, (hsE x h).trans hgt⟩)
          (fun h ↦ ⟨Finset.sdiff_subset (hPS h), (hxE x h).symm ▸ hgt⟩))
      have hdisj : Disjoint S P := Finset.disjoint_sdiff.mono_right hPS
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hPc, hcardT] at hle
      omega
  rw [Finset.mem_coe, mem_sphericalBrillouinVertices_iff, mem_sphericalVoronoiVertices_iff,
    mem_sphericalVoronoiVertices_iff] at hpV
  rcases hpV with (⟨h3, hp⟩ | hp) | (⟨h2, hp⟩ | hp)
  · exact hcore (k - 3) (by omega) (by omega)
      (by simpa [show k - 1 - 2 = k - 3 by omega] using hp)
  · exact hcore (k - 2) (by omega) (by omega)
      (by simpa [show k - 1 - 1 = k - 2 by omega] using hp)
  · exact hcore (k - 2) (by omega) (by omega) hp
  · exact hcore (k - 1) (by omega) (by omega) hp

/-- There exists a sphere point lying simultaneously in an open order-$(k-1)$ Voronoi cell and
an open order-$k$ Voronoi cell, providing the point at infinity `pInf` for stereographic
projection. -/
theorem exists_mem_brillouin_openCell_inter {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1) :
    ∃ (Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))) (p₀ : EuclideanSpace ℝ (Fin 3)),
      Q₁ ∈ A.powersetCard (k - 1) ∧ Q₂ ∈ A.powersetCard k ∧
      p₀ ∈ sphericalVoronoiOpenCell A Q₁ ∩ sphericalVoronoiOpenCell A Q₂ := by
  have hcov₁ := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k - 1) (by omega)
  have h1_mem : northernLift 0 ∈ ⋃ Q ∈ A.powersetCard (k - 1), sphericalVoronoiCell A Q :=
    hcov₁ ▸ northernLift_mem_sphere 0
  obtain ⟨Q₁, hQ₁_pow, hp_cell₁⟩ := Set.mem_iUnion₂.1 h1_mem
  rcases Finset.mem_powersetCard.1 hQ₁_pow with ⟨hQ₁A, hQ₁c⟩
  have hQ₁_ne : Q₁.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ₁_ne : (A \ Q₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQ₁A]; omega
  obtain ⟨p₁, hp₁_open, -⟩ :=
    exists_openCell_near_of_mem_cell hgp hQ₁A hQ₁_ne hAQ₁_ne hp_cell₁ one_pos
  have hp₁_sp : p₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (mem_sphericalVoronoiOpenCell_iff.1 hp₁_open).1
  have hopen₁ := isOpen_preimage_sphericalVoronoiOpenCell A Q₁
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen₁ ⟨p₁, hp₁_sp⟩ hp₁_open
  have hcov₂ := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k) (by omega)
  have h2_mem : p₁ ∈ ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q := hcov₂ ▸ hp₁_sp
  obtain ⟨Q₂, hQ₂_pow, hp_cell₂⟩ := Set.mem_iUnion₂.1 h2_mem
  rcases Finset.mem_powersetCard.1 hQ₂_pow with ⟨hQ₂A, hQ₂c⟩
  have hQ₂_ne : Q₂.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ₂_ne : (A \ Q₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQ₂A]; omega
  obtain ⟨p₀, hp₀_open₂, hp₀_dist⟩ :=
    exists_openCell_near_of_mem_cell hgp hQ₂A hQ₂_ne hAQ₂_ne hp_cell₂ hε
  have hp₀_sp : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (mem_sphericalVoronoiOpenCell_iff.1 hp₀_open₂).1
  have hp₀_ball : (⟨p₀, hp₀_sp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
      Metric.ball ⟨p₁, hp₁_sp⟩ ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact hp₀_dist
  exact ⟨Q₁, Q₂, p₀, hQ₁_pow, hQ₂_pow, hball hp₀_ball, hp₀_open₂⟩

/-- Injectivity, range, and open-interior identities for the two half-subpaths splitting an
injective path `γ` at parameter `1 / 2`. -/
theorem subpath_half_props {x y : EuclideanSpace ℝ (Fin 3)} {γ : Path x y}
    (hγ : Function.Injective γ) :
    let m₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let γ₀ : Path x (γ m₀) := (γ.subpath 0 m₀).cast γ.source.symm rfl
    let γ₁ : Path y (γ m₀) := (γ.subpath 1 m₀).cast γ.target.symm rfl
    Function.Injective γ₀ ∧ Set.range γ₀ = γ '' Set.Icc 0 m₀ ∧
      γ₀ '' Set.Ioo (0 : unitInterval) 1 = γ '' Set.Ioo 0 m₀ ∧
    Function.Injective γ₁ ∧ Set.range γ₁ = γ '' Set.Icc m₀ 1 ∧
      γ₁ '' Set.Ioo (0 : unitInterval) 1 = γ '' Set.Ioo m₀ 1 := by
  intro m₀ γ₀ γ₁
  have hm₀0 : (0 : unitInterval) ≠ m₀ := fun h ↦ by
    have h1 := congrArg Subtype.val h; norm_num [m₀] at h1
  have hm₀1 : (1 : unitInterval) ≠ m₀ := fun h ↦ by
    have h1 := congrArg Subtype.val h; norm_num [m₀] at h1
  have hγ₀_inj : Function.Injective γ₀ := (Path.injective_subpath_iff hγ 0 m₀).2 hm₀0
  have hγ₁_inj : Function.Injective γ₁ := (Path.injective_subpath_iff hγ 1 m₀).2 hm₀1
  have hγ₀_range : Set.range γ₀ = γ '' Set.Icc 0 m₀ := by
    change Set.range (γ.subpath 0 m₀) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : unitInterval) ≤ m₀ from m₀.2.1)]
  have hγ₁_range : Set.range γ₁ = γ '' Set.Icc m₀ 1 := by
    change Set.range (γ.subpath 1 m₀) = _
    rw [Path.range_subpath, Set.uIcc_of_ge (show m₀ ≤ (1 : unitInterval) from m₀.2.2)]
  have hγ₀_ioo : γ₀ '' Set.Ioo (0 : unitInterval) 1 = γ '' Set.Ioo 0 m₀ := by
    rw [← Path.range_sdiff_endpoints_eq_image_Ioo hγ₀_inj, hγ₀_range]
    ext z
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzx, hzm⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · intro h; subst h; exact hzx γ.source
      · intro h; subst h; exact hzm rfl
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · have : t = 0 := hγ (h.trans γ.source.symm)
        subst this; exact lt_irrefl _ ht.1
      · have : t = m₀ := hγ h
        subst this; exact lt_irrefl _ ht.2
  have hγ₁_ioo : γ₁ '' Set.Ioo (0 : unitInterval) 1 = γ '' Set.Ioo m₀ 1 := by
    rw [← Path.range_sdiff_endpoints_eq_image_Ioo hγ₁_inj, hγ₁_range]
    ext z
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzy, hzm⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · intro h; subst h; exact hzm rfl
      · intro h; subst h; exact hzy γ.target
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, fun h ↦ ?_, fun h ↦ ?_⟩
      · have : t = 1 := hγ (h.trans γ.target.symm)
        subst this; exact lt_irrefl _ ht.2
      · have : t = m₀ := hγ h
        subst this; exact lt_irrefl _ ht.1
  exact ⟨hγ₀_inj, hγ₀_range, hγ₀_ioo, hγ₁_inj, hγ₁_range, hγ₁_ioo⟩

/-- Extracts an injective closed-edge arc parametrization with endpoints in
`sphericalBrillouinVertices k A` for any pair in `sphericalBrillouinEdgePairs k A`. -/
theorem exists_brillouinEdgeArc_param {k : ℕ}
    {A S P : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (he : (S, P) ∈ sphericalBrillouinEdgePairs k A) :
    ∃ (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) (γ : Path v₁ v₂),
      v₁ ≠ v₂ ∧
      v₁ ∈ sphericalBrillouinVertices k A ∧
      v₂ ∈ sphericalBrillouinVertices k A ∧
      Function.Injective γ ∧
      Set.range γ = closedEdgeSet A S P ∧
      γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P := by
  rw [mem_sphericalBrillouinEdgePairs_iff] at he
  rcases he with he' | he'
  · obtain ⟨v₁, v₂, γ, hne, hv₁, hv₂, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp he'
    exact ⟨v₁, v₂, γ, hne, mem_sphericalBrillouinVertices_iff.2 (Or.inl hv₁),
      mem_sphericalBrillouinVertices_iff.2 (Or.inl hv₂), hγ, hrange, hioo⟩
  · obtain ⟨v₁, v₂, γ, hne, hv₁, hv₂, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp he'
    exact ⟨v₁, v₂, γ, hne, mem_sphericalBrillouinVertices_iff.2 (Or.inr hv₁),
      mem_sphericalBrillouinVertices_iff.2 (Or.inr hv₂), hγ, hrange, hioo⟩

end BrillouinDisjointnessAndArcs

end Papers.arxiv_2204_01077

end
