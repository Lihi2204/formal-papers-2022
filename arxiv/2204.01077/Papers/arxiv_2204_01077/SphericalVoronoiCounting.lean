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

public import Papers.arxiv_2204_01077.SphericalVoronoiLift

/-!
# Spherical Voronoi Vertex Enumeration and Deletion Double-Counting (`arXiv:2204.01077`, §2.4)

Defines the order-$j$ spherical Voronoi vertex sets $V_j(A)$ and counts $N_j(A) = |V_j(A)|$,
establishes disjointness of $V_{j_1}(A)$ and $V_{j_2}(A)$ for $0 < |j_1 - j_2| < 3$, proves
the deletion double-counting identity
$(n - 3 - j) N_j(A) + (j + 1) N_{j+1}(A) = \sum_{x \in A} N_j(A \setminus \{x\})$, and
reduces the closed form $N_j(A) = 2 (j + 1)(n - j - 2)$ to the base case $N_0(B) = 2 |B| - 4$.

## Main declarations

- `tripleEquidistantFinset`, `sphericalVoronoiVertexSet`, `sphericalVoronoiVertexCount`
- `sphericalVoronoiVertexCount_card_three`, `sphericalVoronoiVertexSet_disjoint_of_abs_lt_three`,
  `sphericalVoronoiVertexSet_disjoint_succ`, `vertex_unique_triple_score_of_mem`
- `deletion_sphericalVoronoiVertexCount`, `sphericalVoronoiVertexCount_eq_of_zero`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Spherical Voronoi Vertices and Deletion Double-Counting -/

section VerticesAndDeletion

/-- Constructive finset of points on `S²` equidistant in lifting score to a 3-subset `T`. -/
noncomputable def tripleEquidistantFinset (T : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical exact if h : (tripleEquidistantSet T).Finite then h.toFinset else ∅

theorem mem_tripleEquidistantFinset_iff {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT : T.card = 3) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ tripleEquidistantFinset T ↔ p ∈ tripleEquidistantSet T := by
  classical
  have hfin := finite_tripleEquidistantSet_of_card_three hT
  simp [tripleEquidistantFinset, hfin]

/-- The finite set $V_j(A)$ of spherical Voronoi vertices of order $j$: points
$p \in \mathbb{S}^2$ having a 3-subset $T \subseteq A$ with equal score $c$, exactly $j$ sites of
$A$ strictly below $c$, and all sites of $A \setminus T$ not equal to $c$. -/
noncomputable def sphericalVoronoiVertexSet (j : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact ((A.powersetCard 3).biUnion tripleEquidistantFinset).filter fun p ↦
    ∃ T ∈ A.powersetCard 3, ∃ c : ℝ,
      (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
      (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j ∧
      (∀ b ∈ A \ T, inner ℝ p (siteLiftVec b) ≠ c)

theorem sphericalVoronoiVertexSet_def (j : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiVertexSet j A = by
      classical
      exact ((A.powersetCard 3).biUnion tripleEquidistantFinset).filter fun p ↦
        ∃ T ∈ A.powersetCard 3, ∃ c : ℝ,
          (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
          (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j ∧
          (∀ b ∈ A \ T, inner ℝ p (siteLiftVec b) ≠ c) := by rfl

@[simp, grind =]
theorem mem_sphericalVoronoiVertexSet_iff {j : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiVertexSet j A ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ∃ T ∈ A.powersetCard 3, ∃ c : ℝ,
        (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
        (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j ∧
        (∀ b ∈ A \ T, inner ℝ p (siteLiftVec b) ≠ c) := by
  classical
  simp only [sphericalVoronoiVertexSet_def, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨T', hT', hpT'⟩, T, ⟨hTA, hTc⟩, c, hc1, hc2, hc3⟩
    have hp_sp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (mem_tripleEquidistantSet_iff.1 ((mem_tripleEquidistantFinset_iff hT'.2).1 hpT')).1
    exact ⟨hp_sp, T, ⟨hTA, hTc⟩, c, hc1, hc2, hc3⟩
  · rintro ⟨hp_sp, T, ⟨hTA, hTc⟩, c, hc1, hc2, hc3⟩
    refine ⟨⟨T, ⟨hTA, hTc⟩, (mem_tripleEquidistantFinset_iff hTc).2
      (mem_tripleEquidistantSet_iff.2 ⟨hp_sp, fun x hx y hy ↦ ?_⟩)⟩,
      T, ⟨hTA, hTc⟩, c, hc1, hc2, hc3⟩
    rw [hc1 x hx, hc1 y hy]

/-- Number $N_j(A) = |V_j(A)|$ of spherical Voronoi vertices of order $j$. -/
noncomputable def sphericalVoronoiVertexCount (j : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (sphericalVoronoiVertexSet j A).card

theorem sphericalVoronoiVertexCount_def (j : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiVertexCount j A = (sphericalVoronoiVertexSet j A).card := by rfl

/-- Base case: for any 3-point set `A`, `N_0(A) = 2`. -/
theorem sphericalVoronoiVertexCount_card_three {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : A.card = 3) : sphericalVoronoiVertexCount 0 A = 2 := by
  classical
  obtain ⟨p₀, hp₀_sp, hp₀_eq⟩ := tripleEquidistantSet_eq_pair_of_card_three hA
  have hp₀_ne : p₀ ≠ -p₀ := by
    intro heq
    have h2 : p₀ = 0 := by
      have : (2 : ℝ) • p₀ = 0 := by
        calc (2 : ℝ) • p₀ = p₀ + p₀ := two_smul ℝ p₀
          _ = p₀ + (-p₀) := by conv_rhs => rw [← heq]
          _ = 0 := add_neg_cancel p₀
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hn : ‖p₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp₀_sp
    simp [h2] at hn
  have hset : sphericalVoronoiVertexSet 0 A = {p₀, -p₀} := by
    ext p
    rw [mem_sphericalVoronoiVertexSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp_sp, T, hT, c, hc1, -⟩
      have hTA : T = A := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.1 hT).1
        (by rw [(Finset.mem_powersetCard.1 hT).2, hA])
      subst hTA
      have hmem : p ∈ tripleEquidistantSet T :=
        mem_tripleEquidistantSet_iff.2 ⟨hp_sp, fun x hx y hy ↦ by rw [hc1 x hx, hc1 y hy]⟩
      rw [hp₀_eq] at hmem
      exact hmem
    · intro hp_or
      have hp_mem : p ∈ tripleEquidistantSet A := by rw [hp₀_eq]; exact hp_or
      have hp_pair := mem_tripleEquidistantSet_iff.1 hp_mem
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      refine ⟨hp_pair.1, A, Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, hA⟩,
        inner ℝ p (siteLiftVec a), fun t ht ↦ hp_pair.2 t ht a ha, ?_, by simp⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb
      rw [hp_pair.2 b hb a ha]
      exact lt_irrefl _
  rw [sphericalVoronoiVertexCount_def, hset, Finset.card_pair hp₀_ne]

private lemma vertex_triple_unique_of_gp
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hT₁ : T₁ ∈ A.powersetCard 3)
    (hT₂ : T₂ ∈ A.powersetCard 3) {c₁ c₂ : ℝ}
    (hc₁ : ∀ t ∈ T₁, inner ℝ p (siteLiftVec t) = c₁)
    (hc₂ : ∀ t ∈ T₂, inner ℝ p (siteLiftVec t) = c₂)
    (hdisj₁ : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₁).card =
      (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₂).card ∨ c₁ = c₂) :
    T₁ = T₂ ∧ c₁ = c₂ := by
  have hc_eq : c₁ = c₂ := by
    rcases hdisj₁ with hcard | rfl
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c₁) ⊂
            A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨t, ht⟩ := Finset.card_pos.1
              (by rw [(Finset.mem_powersetCard.1 hT₁).2]; omega : 0 < T₁.card)
            refine ⟨t, Finset.mem_filter.2 ⟨(Finset.mem_powersetCard.1 hT₁).1 ht, ?_⟩, ?_⟩
            · rw [hc₁ t ht]; exact hlt
            · simp [hc₁ t ht]
          · intro b hb
            rw [Finset.mem_filter] at hb ⊢
            exact ⟨hb.1, hb.2.trans hlt⟩
        have hlt_card := Finset.card_lt_card hsub
        omega
      · have hsub : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c₂) ⊂
            A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · obtain ⟨t, ht⟩ := Finset.card_pos.1
              (by rw [(Finset.mem_powersetCard.1 hT₂).2]; omega : 0 < T₂.card)
            refine ⟨t, Finset.mem_filter.2 ⟨(Finset.mem_powersetCard.1 hT₂).1 ht, ?_⟩, ?_⟩
            · rw [hc₂ t ht]; exact hgt
            · simp [hc₂ t ht]
          · intro b hb
            rw [Finset.mem_filter] at hb ⊢
            exact ⟨hb.1, hb.2.trans hgt⟩
        have hlt_card := Finset.card_lt_card hsub
        omega
    · rfl
  subst hc_eq
  refine ⟨?_, rfl⟩
  by_contra hne
  have h4 : 4 ≤ (T₁ ∪ T₂).card := by
    by_contra hle
    have hle' : (T₁ ∪ T₂).card ≤ 3 := by omega
    have h1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [(Finset.mem_powersetCard.1 hT₁).2]; exact hle')
    have h2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [(Finset.mem_powersetCard.1 hT₂).2]; exact hle')
    exact hne (h1.trans h2.symm)
  exact no_four_equal_score_of_generalPosition hgp
    (Finset.union_subset (Finset.mem_powersetCard.1 hT₁).1 (Finset.mem_powersetCard.1 hT₂).1)
    h4 hp fun x hx ↦ by
      rcases Finset.mem_union.1 hx with h | h
      · exact hc₁ x h
      · exact hc₂ x h

private lemma card_lt_add_three_le_of_lt
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)}
    {T₁ : Finset (EuclideanSpace ℝ (Fin 2))} (hT₁ : T₁ ∈ A.powersetCard 3) {c₁ c₂ : ℝ}
    (hc₁ : ∀ t ∈ T₁, inner ℝ p (siteLiftVec t) = c₁) (hlt : c₁ < c₂) :
    (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₁).card + 3 ≤
      (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₂).card := by
  let S₁ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₁
  let S₂ := A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₂
  have hsub : S₁ ∪ T₁ ⊆ S₂ := by
    intro b hb
    rw [Finset.mem_union] at hb
    rw [Finset.mem_filter]
    rcases hb with hb | hb
    · rw [Finset.mem_filter] at hb
      exact ⟨hb.1, hb.2.trans hlt⟩
    · exact ⟨(Finset.mem_powersetCard.1 hT₁).1 hb, by rw [hc₁ b hb]; exact hlt⟩
  have hdisj : Disjoint S₁ T₁ := by
    rw [Finset.disjoint_left]
    intro b hb₁ hbT
    rw [Finset.mem_filter] at hb₁
    linarith [hc₁ b hbT, hb₁.2]
  calc S₁.card + 3 = S₁.card + T₁.card := by rw [(Finset.mem_powersetCard.1 hT₁).2]
    _ = (S₁ ∪ T₁).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ S₂.card := Finset.card_le_card hsub

theorem sphericalVoronoiVertexSet_disjoint_of_abs_lt_three {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) (hj₁ : j₁ < j₂ + 3) (hj₂ : j₂ < j₁ + 3)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    Disjoint (sphericalVoronoiVertexSet j₁ A) (sphericalVoronoiVertexSet j₂ A) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_sphericalVoronoiVertexSet_iff] at hp₁ hp₂
  rcases hp₁ with ⟨_, T₁, hT₁, c₁, hc₁, hcard₁, -⟩
  rcases hp₂ with ⟨_, T₂, hT₂, c₂, hc₂, hcard₂, -⟩
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have := card_lt_add_three_le_of_lt hT₁ hc₁ hlt
    omega
  · omega
  · have := card_lt_add_three_le_of_lt hT₂ hc₂ hgt
    omega

theorem sphericalVoronoiVertexSet_disjoint_succ (j : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (sphericalVoronoiVertexSet j A) (sphericalVoronoiVertexSet (j + 1) A) :=
  sphericalVoronoiVertexSet_disjoint_of_abs_lt_three (by omega) (by omega) (by omega)

private lemma vertex_mem_sdiff_ne_of_gp
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T ∈ A.powersetCard 3) {c : ℝ}
    (hc : ∀ t ∈ T, inner ℝ p (siteLiftVec t) = c)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ A \ T) :
    inner ℝ p (siteLiftVec b) ≠ c := by
  intro heq
  have hbA := (Finset.mem_sdiff.1 hb).1
  have hbT := (Finset.mem_sdiff.1 hb).2
  have h4 : (insert b T).card = 4 := by
    rw [Finset.card_insert_of_notMem hbT, (Finset.mem_powersetCard.1 hT).2]
  exact no_four_equal_score_of_generalPosition hgp
    (Finset.insert_subset_iff.2 ⟨hbA, (Finset.mem_powersetCard.1 hT).1⟩) h4.ge hp fun x hx ↦ by
      rcases Finset.mem_insert.1 hx with rfl | hxT
      · exact heq
      · exact hc x hxT

theorem vertex_unique_triple_score_of_mem
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {j : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sphericalVoronoiVertexSet j A) :
    ∃! T : Finset (EuclideanSpace ℝ (Fin 2)),
      T ∈ A.powersetCard 3 ∧ ∃ c : ℝ,
        (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
        (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j ∧
        (∀ b ∈ A \ T, inner ℝ p (siteLiftVec b) ≠ c) := by
  rw [mem_sphericalVoronoiVertexSet_iff] at hp
  rcases hp with ⟨hp_sp, T₁, hT₁, c₁, hc₁, hcard₁, hne₁⟩
  refine ⟨T₁, ⟨hT₁, c₁, hc₁, hcard₁, hne₁⟩, ?_⟩
  rintro T₂ ⟨hT₂, c₂, hc₂, hcard₂, -⟩
  exact (vertex_triple_unique_of_gp hgp hp_sp hT₁ hT₂ hc₁ hc₂
    (Or.inl (hcard₁.trans hcard₂.symm))).1.symm

private lemma vertex_score_eq_of_mem_same
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {j : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {T₁ T₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hT₁ : T₁ ∈ A.powersetCard 3)
    (hT₂ : T₂ ∈ A.powersetCard 3) {c₁ c₂ : ℝ}
    (hc₁ : ∀ t ∈ T₁, inner ℝ p (siteLiftVec t) = c₁)
    (hc₂ : ∀ t ∈ T₂, inner ℝ p (siteLiftVec t) = c₂)
    (hcard₁ : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₁).card = j)
    (hcard₂ : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c₂).card = j) :
    T₁ = T₂ ∧ c₁ = c₂ :=
  vertex_triple_unique_of_gp hgp hp hT₁ hT₂ hc₁ hc₂ (Or.inl (hcard₁.trans hcard₂.symm))

private lemma mem_vertex_erase_iff
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (j : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiVertexSet j (A.erase x) ↔
      (p ∈ sphericalVoronoiVertexSet j A ∧ ∃ T ∈ A.powersetCard 3, ∃ c : ℝ,
        (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
        (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j ∧
        c < inner ℝ p (siteLiftVec x)) ∨
      (p ∈ sphericalVoronoiVertexSet (j + 1) A ∧ ∃ T ∈ A.powersetCard 3, ∃ c : ℝ,
        (∀ t ∈ T, inner ℝ p (siteLiftVec t) = c) ∧
        (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j + 1 ∧
        inner ℝ p (siteLiftVec x) < c) := by
  classical
  rw [mem_sphericalVoronoiVertexSet_iff, mem_sphericalVoronoiVertexSet_iff,
    mem_sphericalVoronoiVertexSet_iff]
  constructor
  · rintro ⟨hp_sp, T, hT_er, c, hcT, hcard_er, _⟩
    have hxT : x ∉ T := fun h ↦
      (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT_er).1 h)).1 rfl
    have hTA : T ∈ A.powersetCard 3 := Finset.mem_powersetCard.2
      ⟨(Finset.mem_powersetCard.1 hT_er).1.trans (Finset.erase_subset x A),
        (Finset.mem_powersetCard.1 hT_er).2⟩
    have hne_all : ∀ b ∈ A \ T, inner ℝ p (siteLiftVec b) ≠ c :=
      fun b hb ↦ vertex_mem_sdiff_ne_of_gp hgp hp_sp hTA hcT hb
    have hx_ne : inner ℝ p (siteLiftVec x) ≠ c := hne_all x (Finset.mem_sdiff.2 ⟨hx, hxT⟩)
    have hfilt : (A.erase x).filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) =
        (A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c)).erase x := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · right
      have hx_mem : x ∈ A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) :=
        Finset.mem_filter.2 ⟨hx, hlt⟩
      have hcardA : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j + 1 := by
        have := Finset.card_erase_add_one hx_mem
        rw [← hfilt, hcard_er] at this
        exact this.symm
      exact ⟨⟨hp_sp, T, hTA, c, hcT, hcardA, hne_all⟩, T, hTA, c, hcT, hcardA, hlt⟩
    · left
      have hx_not : x ∉ A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) := by
        simp [Finset.mem_filter, hgt.not_gt]
      have hcardA : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j := by
        rwa [hfilt, Finset.erase_eq_of_notMem hx_not] at hcard_er
      exact ⟨⟨hp_sp, T, hTA, c, hcT, hcardA, hne_all⟩, T, hTA, c, hcT, hcardA, hgt⟩
  · rintro (⟨⟨hp_sp, -⟩, T, hTA, c, hcT, hcardA, hgt⟩ |
        ⟨⟨hp_sp, -⟩, T, hTA, c, hcT, hcardA, hlt⟩)
    · have hxT : x ∉ T := fun hx_in ↦ by linarith [hcT x hx_in]
      have hT_er : T ∈ (A.erase x).powersetCard 3 := Finset.mem_powersetCard.2
        ⟨Finset.subset_erase.2 ⟨(Finset.mem_powersetCard.1 hTA).1, hxT⟩,
          (Finset.mem_powersetCard.1 hTA).2⟩
      have hfilt : (A.erase x).filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) =
          A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, hbA⟩, hbc⟩ ↦ ⟨hbA, hbc⟩, fun ⟨hbA, hbc⟩ ↦ ⟨⟨?_, hbA⟩, hbc⟩⟩
        rintro rfl
        linarith
      refine ⟨hp_sp, T, hT_er, c, hcT, by rw [hfilt, hcardA], fun b hb ↦ ?_⟩
      exact vertex_mem_sdiff_ne_of_gp hgp hp_sp hTA hcT
        (Finset.mem_sdiff.2 ⟨Finset.erase_subset x A (Finset.mem_sdiff.1 hb).1,
          (Finset.mem_sdiff.1 hb).2⟩)
    · have hxT : x ∉ T := fun hx_in ↦ by linarith [hcT x hx_in]
      have hT_er : T ∈ (A.erase x).powersetCard 3 := Finset.mem_powersetCard.2
        ⟨Finset.subset_erase.2 ⟨(Finset.mem_powersetCard.1 hTA).1, hxT⟩,
          (Finset.mem_powersetCard.1 hTA).2⟩
      have hfilt : (A.erase x).filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) =
          (A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c)).erase x := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      have hx_mem : x ∈ A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) :=
        Finset.mem_filter.2 ⟨hx, hlt⟩
      have hcard_er : ((A.erase x).filter fun b ↦ inner ℝ p (siteLiftVec b) < c).card = j := by
        rw [hfilt]
        have := Finset.card_erase_add_one hx_mem
        omega
      refine ⟨hp_sp, T, hT_er, c, hcT, hcard_er, fun b hb ↦ ?_⟩
      exact vertex_mem_sdiff_ne_of_gp hgp hp_sp hTA hcT
        (Finset.mem_sdiff.2 ⟨Finset.erase_subset x A (Finset.mem_sdiff.1 hb).1,
          (Finset.mem_sdiff.1 hb).2⟩)

/-- **Deletion double-counting identity** for spherical Voronoi vertices: for `A` in
general position and any `j : ℕ`,
`(A.card - 3 - j) * N_j(A) + (j + 1) * N_{j+1}(A) = ∑ x ∈ A, N_j(A.erase x)`. -/
theorem deletion_sphericalVoronoiVertexCount {j : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (A.card - 3 - j) * sphericalVoronoiVertexCount j A +
        (j + 1) * sphericalVoronoiVertexCount (j + 1) A =
      ∑ x ∈ A, sphericalVoronoiVertexCount j (A.erase x) := by
  classical
  let P₁ : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :=
    (sphericalVoronoiVertexSet j A ×ˢ A).filter fun px ↦
      px.1 ∈ sphericalVoronoiVertexSet j (A.erase px.2)
  let P₂ : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :=
    (sphericalVoronoiVertexSet (j + 1) A ×ˢ A).filter fun px ↦
      px.1 ∈ sphericalVoronoiVertexSet j (A.erase px.2)
  let P : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :=
    ((sphericalVoronoiVertexSet j A ∪ sphericalVoronoiVertexSet (j + 1) A) ×ˢ A).filter fun px ↦
      px.1 ∈ sphericalVoronoiVertexSet j (A.erase px.2)
  have hP_eq : P = P₁ ∪ P₂ := by
    ext px
    simp only [P, P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    tauto
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro px h1 h2
    rw [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact Finset.disjoint_left.1 (sphericalVoronoiVertexSet_disjoint_succ j A) h1.1.1 h2.1.1
  have hP₁_card : P₁.card = (A.card - 3 - j) * sphericalVoronoiVertexCount j A := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := sphericalVoronoiVertexSet j A) fun px hpx ↦
        (Finset.mem_product.1 (Finset.mem_filter.1 hpx).1).1]
    have hfib : ∀ p ∈ sphericalVoronoiVertexSet j A,
        (P₁.filter fun px ↦ px.1 = p).card = A.card - 3 - j := by
      intro p hp
      have hp' := hp
      rw [mem_sphericalVoronoiVertexSet_iff] at hp'
      rcases hp' with ⟨hp_sp, T, hTA, c, hcT, hcardA, hne⟩
      let S_gt := A.filter fun x ↦ c < inner ℝ p (siteLiftVec x)
      have hbij : (P₁.filter fun px ↦ px.1 = p).card = S_gt.card := by
        refine Finset.card_bij (fun px _ ↦ px.2) (fun px hpx ↦ ?_) ?_ (fun x hx ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hpx
          rcases hpx with ⟨⟨⟨_, hxA⟩, hp_er⟩, rfl⟩
          rw [mem_vertex_erase_iff hgp j hxA] at hp_er
          rcases hp_er with ⟨_, T', hTA', c', hcT', hcardA', hgt⟩ | ⟨hp_succ, -⟩
          · obtain ⟨-, rfl⟩ := vertex_score_eq_of_mem_same hgp hp_sp hTA hTA' hcT hcT'
              hcardA hcardA'
            exact Finset.mem_filter.2 ⟨hxA, hgt⟩
          · exact False.elim (Finset.disjoint_left.1 (sphericalVoronoiVertexSet_disjoint_succ j A)
              hp hp_succ)
        · rintro ⟨p₁, x₁⟩ h1 ⟨p₂, x₂⟩ h2 hx_eq
          rw [Finset.mem_filter] at h1 h2
          simp only [Prod.ext_iff]
          exact ⟨h1.2.trans h2.2.symm, hx_eq⟩
        · rw [Finset.mem_filter] at hx
          refine ⟨(p, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨hp, hx.1⟩, ?_⟩, rfl⟩, rfl⟩
          rw [mem_vertex_erase_iff hgp j hx.1]
          exact Or.inl ⟨hp, T, hTA, c, hcT, hcardA, hx.2⟩
      have hpart : S_gt = (A \ T) \ (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c) := by
        ext x
        simp only [S_gt, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxA, hcx⟩
          exact ⟨⟨hxA, fun hxT ↦ by linarith [hcT x hxT]⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩
        · rintro ⟨⟨hxA, hxT⟩, hnot⟩
          have hne_x := hne x (Finset.mem_sdiff.2 ⟨hxA, hxT⟩)
          have hnot_lt : ¬ inner ℝ p (siteLiftVec x) < c := fun h ↦ hnot ⟨hxA, h⟩
          exact ⟨hxA, lt_of_le_of_ne (not_lt.1 hnot_lt) hne_x.symm⟩
      have hsub_lt : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < c) ⊆ A \ T := by
        intro b hb
        rw [Finset.mem_filter] at hb
        exact Finset.mem_sdiff.2 ⟨hb.1, fun hbT ↦ by linarith [hcT b hbT]⟩
      rw [hbij, hpart, Finset.card_sdiff_of_subset hsub_lt,
        Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hTA).1,
        (Finset.mem_powersetCard.1 hTA).2, hcardA]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hP₂_card : P₂.card = (j + 1) * sphericalVoronoiVertexCount (j + 1) A := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := sphericalVoronoiVertexSet (j + 1) A) fun px hpx ↦
        (Finset.mem_product.1 (Finset.mem_filter.1 hpx).1).1]
    have hfib : ∀ p ∈ sphericalVoronoiVertexSet (j + 1) A,
        (P₂.filter fun px ↦ px.1 = p).card = j + 1 := by
      intro p hp
      have hp' := hp
      rw [mem_sphericalVoronoiVertexSet_iff] at hp'
      rcases hp' with ⟨hp_sp, T, hTA, c, hcT, hcardA, -⟩
      let S_lt := A.filter fun x ↦ inner ℝ p (siteLiftVec x) < c
      have hbij : (P₂.filter fun px ↦ px.1 = p).card = S_lt.card := by
        refine Finset.card_bij (fun px _ ↦ px.2) (fun px hpx ↦ ?_) ?_ (fun x hx ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hpx
          rcases hpx with ⟨⟨⟨_, hxA⟩, hp_er⟩, rfl⟩
          rw [mem_vertex_erase_iff hgp j hxA] at hp_er
          rcases hp_er with ⟨hp_j, -⟩ | ⟨_, T', hTA', c', hcT', hcardA', hlt⟩
          · exact False.elim (Finset.disjoint_left.1 (sphericalVoronoiVertexSet_disjoint_succ j A)
              hp_j hp)
          · obtain ⟨-, rfl⟩ := vertex_score_eq_of_mem_same hgp hp_sp hTA hTA' hcT hcT'
              hcardA hcardA'
            exact Finset.mem_filter.2 ⟨hxA, hlt⟩
        · rintro ⟨p₁, x₁⟩ h1 ⟨p₂, x₂⟩ h2 hx_eq
          rw [Finset.mem_filter] at h1 h2
          simp only [Prod.ext_iff]
          exact ⟨h1.2.trans h2.2.symm, hx_eq⟩
        · rw [Finset.mem_filter] at hx
          refine ⟨(p, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨hp, hx.1⟩, ?_⟩, rfl⟩, rfl⟩
          rw [mem_vertex_erase_iff hgp j hx.1]
          exact Or.inr ⟨hp, T, hTA, c, hcT, hcardA, hx.2⟩
      rw [hbij, hcardA]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hP_rhs : P.card = ∑ x ∈ A, sphericalVoronoiVertexCount j (A.erase x) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := A) fun px hpx ↦
      (Finset.mem_product.1 (Finset.mem_filter.1 hpx).1).2]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    refine Finset.card_bij (fun px _ ↦ px.1) (fun px hpx ↦ ?_) ?_ (fun p hp ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hpx
      exact hpx.2 ▸ hpx.1.2
    · rintro ⟨p₁, x₁⟩ h1 ⟨p₂, x₂⟩ h2 hp_eq
      rw [Finset.mem_filter] at h1 h2
      simp only [Prod.ext_iff]
      exact ⟨hp_eq, h1.2.trans h2.2.symm⟩
    · have hp_er := (mem_vertex_erase_iff hgp j hx).1 hp
      have hp_un : p ∈ sphericalVoronoiVertexSet j A ∪ sphericalVoronoiVertexSet (j + 1) A := by
        rw [Finset.mem_union]
        rcases hp_er with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      exact ⟨(p, x), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp_un, hx⟩,
        hp⟩, rfl⟩, rfl⟩
  rw [← hP₁_card, ← hP₂_card, ← Finset.card_union_of_disjoint hP_disj, ← hP_eq, hP_rhs]

/-- Induction from `N_0(B) = 2 * B.card - 4` (for all general-position `B` with `4 ≤ B.card`) to
the exact closed form `N_j(A) = 2 * (j + 1) * (A.card - j - 2)` for all `j ≤ A.card - 3`. -/
theorem sphericalVoronoiVertexCount_eq_of_zero
    (hbase : ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), 4 ≤ B.card →
      EuclideanSpace.InCrescentGeneralPosition (B : Set (EuclideanSpace ℝ (Fin 2))) →
      sphericalVoronoiVertexCount 0 B = 2 * B.card - 4) :
    ∀ (j : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))),
      j + 3 ≤ A.card →
      EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))) →
      sphericalVoronoiVertexCount j A = 2 * (j + 1) * (A.card - j - 2) := by
  intro j
  induction j with
  | zero =>
    intro A hA hgp
    rcases (by omega : A.card = 3 ∨ 4 ≤ A.card) with h3 | h4
    · rw [sphericalVoronoiVertexCount_card_three h3, h3]
    · rw [hbase A h4 hgp]
      omega
  | succ j ih =>
    intro A hA hgp
    have hdel := deletion_sphericalVoronoiVertexCount (j := j) hgp
    have hA_j := ih A (by omega) hgp
    have hsum : ∑ x ∈ A, sphericalVoronoiVertexCount j (A.erase x) =
        A.card * (2 * (j + 1) * (A.card - j - 3)) := by
      have hterm : ∀ x ∈ A, sphericalVoronoiVertexCount j (A.erase x) =
          2 * (j + 1) * (A.card - j - 3) := by
        intro x hx
        have hx_card : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
        have hx_gp : EuclideanSpace.InCrescentGeneralPosition
            ((A.erase x : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
          hgp.subset (Finset.coe_subset.2 (Finset.erase_subset x A))
        rw [ih (A.erase x) (by omega) hx_gp, hx_card]
        congr 1
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hA_j, hsum] at hdel
    have h_eq : (j + 1) * sphericalVoronoiVertexCount (j + 1) A =
        (j + 1) * (2 * (j + 2) * (A.card - (j + 1) - 2)) := by
      have h1 : A.card - 3 - j = A.card - j - 3 := by omega
      have h2 : A.card - (j + 1) - 2 = A.card - j - 3 := by omega
      have h3 : A.card - j - 2 = (A.card - j - 3) + 1 := by omega
      have hA_eq : A.card = (A.card - j - 3) + j + 3 := by omega
      rw [h1, h3] at hdel
      rw [h2]
      zify at hdel hA_eq ⊢
      rw [hA_eq] at hdel
      have hid : (↑(#A - j - 3) : ℤ) * (2 * ((j : ℤ) + 1) * (↑(#A - j - 3) + 1)) +
          ((j : ℤ) + 1) * (2 * ((j : ℤ) + 2) * ↑(#A - j - 3)) =
          (↑(#A - j - 3) + (j : ℤ) + 3) * (2 * ((j : ℤ) + 1) * ↑(#A - j - 3)) := by ring
      linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h_eq

end VerticesAndDeletion

end Papers.arxiv_2204_01077

end
