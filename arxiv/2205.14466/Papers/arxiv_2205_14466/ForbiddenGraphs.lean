module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2205_14466.Defs

/-!
# Structural Inequalities, Subadditivity, and Forbidden Graphs (`arXiv:2205.14466`)

Structural inter-invariant inequalities (`\chi(G) \le 2\,\mathrm{inspc}(G)`, cover vs. partition
and SP vs. star/path vs. isometric-path bounds), finite-union subadditivity, exact disjoint-sum
additivity (`inspp`, `insp`, `inpp`), and the canonical forbidden subgraph families (`K^*_n`,
`S^*_n`, `\tilde{S}_n`, `F^{(1)}_n`–`F^{(5)}_n`) for Chiba–Furuya (`arXiv:2205.14466v2`).

## Main declarations

* **Inter-invariant inequalities and subadditivity**:
  `chromaticNumber_le_two_mul_inspc`, `inspc_le_inspp`, `insc_le_insp`, `inpc_le_inpp`,
  `ispc_le_ispp`, `inspc_le_insc`, `inspp_le_insp`, `inspc_le_inpc`, `inspp_le_inpp`,
  `inpc_le_ispc`, `inpp_le_ispp`, `insc_le_sum_of_biUnion`, `inpc_le_sum_of_biUnion`,
  `inspc_le_sum_of_biUnion`, `insp_le_sum_of_disjoint_biUnion`, `inpp_le_sum_of_disjoint_biUnion`,
  `inspp_le_sum_of_disjoint_biUnion`, `ispc_le_sum_of_no_cross_edges`,
  `ispp_le_sum_of_disjoint_no_cross_edges`, `inspp_sum`, `insp_sum`, `inpp_sum`,
  `inspp_eq_add_of_no_cross_edges`, `inpp_eq_add_of_no_cross_edges`,
  `insp_eq_add_of_no_cross_edges`.
* **Canonical forbidden graphs (Section 1.2, Figure 1, Section 2)**:
  `pendantCompleteGraph`, `subdividedStarOneGraph`, `triangleStarGraph`, `graphF1`, `graphF2`,
  `graphF3`, `graphF4`, `graphF5`, their `FinGraph` packagings (`FinGraph.pendantComplete`,
  `FinGraph.subdividedStarOne`, `FinGraph.triangleStar`, `FinGraph.graphF1`–`FinGraph.graphF5`),
  connectedness proofs, `FinGraph` freeness bridges, and induced subgraph containments
  (`top_isIndContained_pendantCompleteGraph`, `starGraph_isIndContained_subdividedStarOneGraph`,
  `graphF4_isIndContained_graphF3`, `pathGraph_isIndContained_graphF1`–`graphF5`, etc.).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* Sections 1 and 1.1, Remark 1, Section 5:
  inter-invariant inequalities, subadditivity, and disjoint-sum additivity.
* Section 1.2, Figure 1: `subdividedStarOneGraph` ($S^*_n$), `triangleStarGraph`
  ($\tilde{S}_n$), and `graphF1`–`graphF5` ($F^{(1)}_n$–$F^{(5)}_n$).
* Section 2: `pendantCompleteGraph` ($K^*_n$).
-/

public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Structural Inequalities, Subadditivity, and Disjoint-Sum Additivity -/

section InequalitiesAndAdditivity

variable {V W : Type*}

/-- Every finite simple graph `G` satisfies $\chi(G) \le 2 \, \mathrm{inspc}(G)$. -/
theorem chromaticNumber_le_two_mul_inspc [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (2 * inspc G : ℕ∞) := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isInducedSPCover_card_eq_inspc G
  rw [isInducedCover_familySP_iff] at hcov
  have hbip : ∀ S ∈ fam, (G.induce S).Colorable 2 :=
    fun S hS ↦ (hcov.1 S hS).isBipartite
  have huniv : (Set.univ : Set V) ⊆ ⋃ S ∈ fam, S := fun v _ ↦ by
    obtain ⟨S, hS, hv⟩ := hcov.2 v
    exact Set.mem_biUnion hS hv
  have hcol_univ : (G.induce Set.univ).Colorable (∑ _S ∈ fam, 2) :=
    colorable_induce_of_subset_biUnion huniv hbip
  have hcol : G.Colorable (2 * inspc G) := by
    have hsum : ∑ _S ∈ fam, 2 = 2 * inspc G := by
      simp [Finset.sum_const, hcard, Nat.mul_comm]
    rw [hsum] at hcol_univ
    exact hcol_univ.of_hom (induceUnivIso G).symm.toHom
  simpa using hcol.chromaticNumber_le

lemma inspc_le_inspp [Finite V] (G : SimpleGraph V) : inspc G ≤ inspp G :=
  minVertexCoverCard_le_minVertexPartitionCard (isInducedSPSet_singleton G)

lemma insc_le_insp [Finite V] (G : SimpleGraph V) : insc G ≤ insp G :=
  minVertexCoverCard_le_minVertexPartitionCard (isInducedStarSet_singleton G)

lemma inpc_le_inpp [Finite V] (G : SimpleGraph V) : inpc G ≤ inpp G :=
  minVertexCoverCard_le_minVertexPartitionCard (isInducedPathSet_singleton G)

lemma ispc_le_ispp [Finite V] (G : SimpleGraph V) : ispc G ≤ ispp G :=
  minVertexCoverCard_le_minVertexPartitionCard (isIsometricPathSet_singleton G)

lemma inspc_le_insc [Finite V] (G : SimpleGraph V) : inspc G ≤ insc G :=
  minVertexCoverCard_mono (isInducedStarSet_singleton G) fun _ ↦ IsInducedStarSet.isInducedSPSet

lemma inspp_le_insp [Finite V] (G : SimpleGraph V) : inspp G ≤ insp G :=
  minVertexPartitionCard_mono (isInducedStarSet_singleton G) fun _ ↦
    IsInducedStarSet.isInducedSPSet

lemma inspc_le_inpc [Finite V] (G : SimpleGraph V) : inspc G ≤ inpc G :=
  minVertexCoverCard_mono (isInducedPathSet_singleton G) fun _ ↦ IsInducedPathSet.isInducedSPSet

lemma inspp_le_inpp [Finite V] (G : SimpleGraph V) : inspp G ≤ inpp G :=
  minVertexPartitionCard_mono (isInducedPathSet_singleton G) fun _ ↦
    IsInducedPathSet.isInducedSPSet

lemma inpc_le_ispc [Finite V] (G : SimpleGraph V) : inpc G ≤ ispc G :=
  minVertexCoverCard_mono (isIsometricPathSet_singleton G) fun _ ↦
    IsIsometricPathSet.isInducedPathSet

lemma inpp_le_ispp [Finite V] (G : SimpleGraph V) : inpp G ≤ ispp G :=
  minVertexPartitionCard_mono (isIsometricPathSet_singleton G) fun _ ↦
    IsIsometricPathSet.isInducedPathSet

private lemma minVertexCoverCard_le_sum_of_biUnion {V : Type*} [Finite V] {ι : Type*}
    {I : Finset ι} {A : ι → Set V}
    (PG : Set V → Prop) (PA : ∀ i : ι, Set (A i) → Prop)
    (hsing : ∀ (i : ι) (u : A i), PA i {u})
    (hlift : ∀ (i : ι) (S : Set (A i)), PA i S → PG (Subtype.val '' S))
    (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i) :
    minVertexCoverCard PG ≤ ∑ i ∈ I, minVertexCoverCard (PA i) := by
  classical
  have hcov : ∀ i : ι, ∃ fam : Finset (Set (A i)),
      fam.card = minVertexCoverCard (PA i) ∧ IsVertexCoverBy (PA i) fam :=
    fun i ↦ exists_isVertexCoverBy_card_eq_minVertexCoverCard (hsing i)
  let liftFam (i : ι) : Finset (Set V) := (hcov i).choose.image (fun S ↦ Subtype.val '' S)
  let fam : Finset (Set V) := I.biUnion liftFam
  have hfam : IsVertexCoverBy PG fam := by
    refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨i, -, hSi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
      exact hlift i T ((hcov i).choose_spec.2.1 T hT)
    · obtain ⟨i, hi, hv⟩ := huniv v
      obtain ⟨T, hT, hvT⟩ := (hcov i).choose_spec.2.2 ⟨v, hv⟩
      exact ⟨Subtype.val '' T, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hT⟩,
        ⟨v, hv⟩, hvT, rfl⟩
  calc minVertexCoverCard PG
      ≤ fam.card := minVertexCoverCard_le_of_isVertexCoverBy hfam
    _ ≤ ∑ i ∈ I, (liftFam i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, minVertexCoverCard (PA i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.card_image_le.trans_eq (hcov i).choose_spec.1

private lemma minVertexPartitionCard_le_sum_of_disjoint_biUnion {V : Type*} [Finite V] {ι : Type*}
    {I : Finset ι} {A : ι → Set V}
    (PG : Set V → Prop) (PA : ∀ i : ι, Set (A i) → Prop)
    (hsing : ∀ (i : ι) (u : A i), PA i {u})
    (hlift : ∀ (i : ι) (S : Set (A i)), PA i S → PG (Subtype.val '' S))
    (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    minVertexPartitionCard PG ≤ ∑ i ∈ I, minVertexPartitionCard (PA i) := by
  classical
  have hpart : ∀ i : ι, ∃ fam : Finset (Set (A i)),
      fam.card = minVertexPartitionCard (PA i) ∧ IsVertexPartitionBy (PA i) fam :=
    fun i ↦ exists_isVertexPartitionBy_card_eq_minVertexPartitionCard (hsing i)
  let liftFam (i : ι) : Finset (Set V) := (hpart i).choose.image (fun S ↦ Subtype.val '' S)
  let fam : Finset (Set V) := I.biUnion liftFam
  have hfam : IsVertexPartitionBy PG fam := by
    refine ⟨⟨fun S hS ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · obtain ⟨i, -, hSi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
      exact hlift i T ((hpart i).choose_spec.2.1.1 T hT)
    · obtain ⟨i, hi, hv⟩ := huniv v
      obtain ⟨T, hT, hvT⟩ := (hpart i).choose_spec.2.1.2 ⟨v, hv⟩
      exact ⟨Subtype.val '' T, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hT⟩,
        ⟨v, hv⟩, hvT, rfl⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨i₁, hi₁, hSi₁⟩ := Finset.mem_biUnion.mp hS₁
      obtain ⟨i₂, hi₂, hSi₂⟩ := Finset.mem_biUnion.mp hS₂
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hSi₁
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hSi₂
      by_cases hij : i₁ = i₂
      · subst hij
        have hTne : T₁ ≠ T₂ := fun h ↦ hne (by subst h; rfl)
        exact Set.disjoint_image_of_injective Subtype.val_injective
          ((hpart i₁).choose_spec.2.2 hT₁ hT₂ hTne)
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          obtain ⟨⟨u₁, hu₁⟩, -, rfl⟩ := hx₁
          obtain ⟨⟨u₂, hu₂⟩, -, heq⟩ := hx₂
          change u₂ = u₁ at heq
          exact Set.disjoint_left.mp (hdisj hi₁ hi₂ hij) hu₁ (heq ▸ hu₂)
  calc minVertexPartitionCard PG
      ≤ fam.card := minVertexPartitionCard_le_of_isVertexPartitionBy hfam
    _ ≤ ∑ i ∈ I, (liftFam i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, minVertexPartitionCard (PA i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.card_image_le.trans_eq (hpart i).choose_spec.1

theorem insc_le_sum_of_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i) :
    insc G ≤ ∑ i ∈ I, insc (G.induce (A i)) :=
  minVertexCoverCard_le_sum_of_biUnion (IsInducedStarSet G)
    (fun i ↦ IsInducedStarSet (G.induce (A i)))
    (fun i u ↦ isInducedStarSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedStarSet_image_iff (Embedding.induce (A i)) _).mpr h) huniv

theorem inpc_le_sum_of_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i) :
    inpc G ≤ ∑ i ∈ I, inpc (G.induce (A i)) :=
  minVertexCoverCard_le_sum_of_biUnion (IsInducedPathSet G)
    (fun i ↦ IsInducedPathSet (G.induce (A i)))
    (fun i u ↦ isInducedPathSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedPathSet_image_iff (Embedding.induce (A i)) _).mpr h) huniv

theorem inspc_le_sum_of_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i) :
    inspc G ≤ ∑ i ∈ I, inspc (G.induce (A i)) :=
  minVertexCoverCard_le_sum_of_biUnion (IsInducedSPSet G) (fun i ↦ IsInducedSPSet (G.induce (A i)))
    (fun i u ↦ isInducedSPSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedSPSet_image_iff (Embedding.induce (A i)) _).mpr h) huniv

theorem insp_le_sum_of_disjoint_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    insp G ≤ ∑ i ∈ I, insp (G.induce (A i)) :=
  minVertexPartitionCard_le_sum_of_disjoint_biUnion (IsInducedStarSet G)
    (fun i ↦ IsInducedStarSet (G.induce (A i)))
    (fun i u ↦ isInducedStarSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedStarSet_image_iff (Embedding.induce (A i)) _).mpr h)
    huniv hdisj

theorem inpp_le_sum_of_disjoint_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    inpp G ≤ ∑ i ∈ I, inpp (G.induce (A i)) :=
  minVertexPartitionCard_le_sum_of_disjoint_biUnion (IsInducedPathSet G)
    (fun i ↦ IsInducedPathSet (G.induce (A i)))
    (fun i u ↦ isInducedPathSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedPathSet_image_iff (Embedding.induce (A i)) _).mpr h)
    huniv hdisj

theorem inspp_le_sum_of_disjoint_biUnion [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    inspp G ≤ ∑ i ∈ I, inspp (G.induce (A i)) :=
  minVertexPartitionCard_le_sum_of_disjoint_biUnion (IsInducedSPSet G)
    (fun i ↦ IsInducedSPSet (G.induce (A i)))
    (fun i u ↦ isInducedSPSet_singleton (G.induce (A i)) u)
    (fun i _ h ↦ (Embedding.isInducedSPSet_image_iff (Embedding.induce (A i)) _).mpr h)
    huniv hdisj

private lemma biUnion_bool_univ {A B : Set V} (huniv : ∀ v : V, v ∈ A ∨ v ∈ B) :
    ∀ v : V, ∃ b ∈ (Finset.univ : Finset Bool), v ∈ (if b then A else B) := by
  intro v
  rcases huniv v with hA | hB
  · exact ⟨true, Finset.mem_univ _, hA⟩
  · exact ⟨false, Finset.mem_univ _, hB⟩

private lemma pairwiseDisjoint_bool {A B : Set V} (hdisj : Disjoint A B) :
    ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint (fun b : Bool ↦ if b then A else B) :=
  fun b₁ _ b₂ _ hne ↦ by
    rcases b₁ <;> rcases b₂
    · exact absurd rfl hne
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hne

theorem insc_le_add_of_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) :
    insc G ≤ insc (G.induce A) + insc (G.induce B) := by
  simpa [Fintype.sum_bool] using insc_le_sum_of_biUnion (biUnion_bool_univ h)

theorem inpc_le_add_of_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) :
    inpc G ≤ inpc (G.induce A) + inpc (G.induce B) := by
  simpa [Fintype.sum_bool] using inpc_le_sum_of_biUnion (biUnion_bool_univ h)

theorem inspc_le_add_of_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) :
    inspc G ≤ inspc (G.induce A) + inspc (G.induce B) := by
  simpa [Fintype.sum_bool] using inspc_le_sum_of_biUnion (biUnion_bool_univ h)

theorem insp_le_add_of_disjoint_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) (hdisj : Disjoint A B) :
    insp G ≤ insp (G.induce A) + insp (G.induce B) := by
  simpa [Fintype.sum_bool] using
    insp_le_sum_of_disjoint_biUnion (biUnion_bool_univ h) (pairwiseDisjoint_bool hdisj)

theorem inpp_le_add_of_disjoint_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) (hdisj : Disjoint A B) :
    inpp G ≤ inpp (G.induce A) + inpp (G.induce B) := by
  simpa [Fintype.sum_bool] using
    inpp_le_sum_of_disjoint_biUnion (biUnion_bool_univ h) (pairwiseDisjoint_bool hdisj)

theorem inspp_le_add_of_disjoint_union [Finite V] {G : SimpleGraph V} {A B : Set V}
    (h : ∀ v : V, v ∈ A ∨ v ∈ B) (hdisj : Disjoint A B) :
    inspp G ≤ inspp (G.induce A) + inspp (G.induce B) := by
  simpa [Fintype.sum_bool] using
    inspp_le_sum_of_disjoint_biUnion (biUnion_bool_univ h) (pairwiseDisjoint_bool hdisj)

private lemma walk_mem_of_no_cross {G : SimpleGraph V} {A : Set V}
    (hcl : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) {a b : V} (p : G.Walk a b) (ha : a ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a b c hab p' ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ha
    · exact ih (hcl a ha b hab) z hz'

private lemma length_induce_eq {G : SimpleGraph V} (A : Set V) {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ A) :
    (p.induce A hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => exact congrArg Nat.succ (ih _)

private lemma isIsometricPathSet_lift_of_no_cross_edges {G : SimpleGraph V} {A : Set V}
    (hno : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) {S : Set A}
    (hS : IsIsometricPathSet (G.induce A) S) :
    IsIsometricPathSet G (Subtype.val '' S) := by
  obtain ⟨x, y, w, hw, rfl⟩ := hS
  have hcl : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A :=
    fun u hu v huv ↦ by_contra fun hv ↦ hno u hu v hv huv
  let w' : G.Walk x.1 y.1 := w.map (Embedding.induce A).toHom
  have hw'_geo : w'.IsGeodesic := by
    rw [Walk.isGeodesic_iff] at hw ⊢
    refine le_antisymm ?_ ?_
    · have hlen : w'.length = (G.induce A).dist x y :=
        (Walk.length_map (Embedding.induce A).toHom w).trans hw
      rw [hlen]
      obtain ⟨p, hp⟩ := ((show G.Reachable x.1 y.1 from ⟨w'⟩)).exists_walk_length_eq_dist
      have hp_supp : ∀ z ∈ p.support, z ∈ A := fun z hz ↦ walk_mem_of_no_cross hcl p x.2 z hz
      let pA : (G.induce A).Walk x y := p.induce A hp_supp
      have hdistA : (G.induce A).dist x y ≤ pA.length := dist_le pA
      have hlenA : pA.length = p.length := length_induce_eq A p hp_supp
      omega
    · exact dist_le w'
  refine ⟨x.1, y.1, w', hw'_geo, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, w', Set.mem_image]
  constructor
  · intro hv
    have hv' : v ∈ (w.map (Embedding.induce A).toHom).support := hv
    rw [Walk.support_map, List.mem_map] at hv'
    obtain ⟨z, hz, rfl⟩ := hv'
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    change (z : V) ∈ (w.map (Embedding.induce A).toHom).support
    rw [Walk.support_map, List.mem_map]
    exact ⟨z, hz, rfl⟩

theorem ispc_le_sum_of_no_cross_edges [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hno : ∀ i ∈ I, ∀ u ∈ A i, ∀ v ∉ A i, ¬ G.Adj u v) :
    ispc G ≤ ∑ i ∈ I, ispc (G.induce (A i)) := by
  classical
  have hcov : ∀ i : ι, ∃ fam : Finset (Set (A i)),
      fam.card = ispc (G.induce (A i)) ∧
        IsVertexCoverBy (IsIsometricPathSet (G.induce (A i))) fam :=
    fun i ↦ exists_isIsometricPathCover_card_eq_ispc (G.induce (A i))
  let liftFam (i : ι) : Finset (Set V) := (hcov i).choose.image (fun S ↦ Subtype.val '' S)
  let fam : Finset (Set V) := I.biUnion liftFam
  have hfam : IsVertexCoverBy (IsIsometricPathSet G) fam := by
    refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨i, hi, hSi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
      exact isIsometricPathSet_lift_of_no_cross_edges (hno i hi) ((hcov i).choose_spec.2.1 T hT)
    · obtain ⟨i, hi, hv⟩ := huniv v
      obtain ⟨T, hT, hvT⟩ := (hcov i).choose_spec.2.2 ⟨v, hv⟩
      exact ⟨Subtype.val '' T, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hT⟩,
        ⟨v, hv⟩, hvT, rfl⟩
  calc ispc G
      ≤ fam.card := ispc_le_of_isVertexCoverBy hfam
    _ ≤ ∑ i ∈ I, (liftFam i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, ispc (G.induce (A i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.card_image_le.trans_eq (hcov i).choose_spec.1

theorem ispp_le_sum_of_disjoint_no_cross_edges [Finite V] {ι : Type*} {G : SimpleGraph V}
    {I : Finset ι} {A : ι → Set V} (huniv : ∀ v : V, ∃ i ∈ I, v ∈ A i)
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hno : ∀ i ∈ I, ∀ u ∈ A i, ∀ v ∉ A i, ¬ G.Adj u v) :
    ispp G ≤ ∑ i ∈ I, ispp (G.induce (A i)) := by
  classical
  have hpart : ∀ i : ι, ∃ fam : Finset (Set (A i)),
      fam.card = ispp (G.induce (A i)) ∧
        IsVertexPartitionBy (IsIsometricPathSet (G.induce (A i))) fam :=
    fun i ↦ exists_isIsometricPathPartition_card_eq_ispp (G.induce (A i))
  let liftFam (i : ι) : Finset (Set V) := (hpart i).choose.image (fun S ↦ Subtype.val '' S)
  let fam : Finset (Set V) := I.biUnion liftFam
  have hfam : IsVertexPartitionBy (IsIsometricPathSet G) fam := by
    refine ⟨⟨fun S hS ↦ ?_, fun v ↦ ?_⟩, ?_⟩
    · obtain ⟨i, hi, hSi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
      exact isIsometricPathSet_lift_of_no_cross_edges (hno i hi)
        ((hpart i).choose_spec.2.1.1 T hT)
    · obtain ⟨i, hi, hv⟩ := huniv v
      obtain ⟨T, hT, hvT⟩ := (hpart i).choose_spec.2.1.2 ⟨v, hv⟩
      exact ⟨Subtype.val '' T, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ hT⟩,
        ⟨v, hv⟩, hvT, rfl⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨i₁, hi₁, hSi₁⟩ := Finset.mem_biUnion.mp hS₁
      obtain ⟨i₂, hi₂, hSi₂⟩ := Finset.mem_biUnion.mp hS₂
      obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hSi₁
      obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hSi₂
      by_cases hij : i₁ = i₂
      · subst hij
        have hTne : T₁ ≠ T₂ := fun h ↦ hne (by subst h; rfl)
        exact Set.disjoint_image_of_injective Subtype.val_injective
          ((hpart i₁).choose_spec.2.2 hT₁ hT₂ hTne)
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          obtain ⟨⟨u₁, hu₁⟩, -, rfl⟩ := hx₁
          obtain ⟨⟨u₂, hu₂⟩, -, heq⟩ := hx₂
          change u₂ = u₁ at heq
          exact Set.disjoint_left.mp (hdisj hi₁ hi₂ hij) hu₁ (heq ▸ hu₂)
  calc ispp G
      ≤ fam.card := ispp_le_of_isVertexPartitionBy hfam
    _ ≤ ∑ i ∈ I, (liftFam i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, ispp (G.induce (A i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.card_image_le.trans_eq (hpart i).choose_spec.1

private lemma isInducedSet_connected_subset_of_sum {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V ⊕ W)} (hconn : ((G ⊕g H).induce S).Connected) :
    (∃ A : Set V, S = Sum.inl '' A) ∨ (∃ B : Set W, S = Sum.inr '' B) := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  rcases x₀ with v₀ | w₀
  · refine Or.inl ⟨Sum.inl ⁻¹' S, ?_⟩
    ext (v | w)
    · simp
    · simp only [Set.mem_image, Set.mem_preimage, reduceCtorEq, and_false, exists_false, iff_false]
      intro hwS
      obtain ⟨p⟩ := hconn.preconnected ⟨.inl v₀, hx₀⟩ ⟨.inr w, hwS⟩
      have hp' := p.map (Embedding.induce S).toHom
      exact not_reachable_sum_inl_inr v₀ w ⟨hp'⟩
  · refine Or.inr ⟨Sum.inr ⁻¹' S, ?_⟩
    ext (v | w)
    · simp only [Set.mem_image, Set.mem_preimage, reduceCtorEq, and_false, exists_false, iff_false]
      intro hvS
      obtain ⟨p⟩ := hconn.preconnected ⟨.inr w₀, hx₀⟩ ⟨.inl v, hvS⟩
      have hp' := p.map (Embedding.induce S).toHom
      exact not_reachable_sum_inl_inr v w₀ ⟨hp'.reverse⟩
    · simp

private lemma minVertexPartitionCard_sum_aux {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (PV : Set V → Prop) (PW : Set W → Prop) (PSum : Set (V ⊕ W) → Prop)
    (hsingSum : ∀ x : V ⊕ W, PSum {x})
    (hsingV : ∀ v : V, PV {v}) (hsingW : ∀ w : W, PW {w})
    (hconnV : ∀ {A : Set V}, PV A → (G.induce A).Connected)
    (hconnSum : ∀ {S : Set (V ⊕ W)}, PSum S → ((G ⊕g H).induce S).Connected)
    (hembL : ∀ A : Set V, PSum (Sum.inl '' A) ↔ PV A)
    (hembR : ∀ B : Set W, PSum (Sum.inr '' B) ↔ PW B) :
    minVertexPartitionCard PSum =
      minVertexPartitionCard PV + minVertexPartitionCard PW := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨famG, hcardG, hpartG⟩ :=
      exists_isVertexPartitionBy_card_eq_minVertexPartitionCard hsingV
    obtain ⟨famH, hcardH, hpartH⟩ :=
      exists_isVertexPartitionBy_card_eq_minVertexPartitionCard hsingW
    let famL : Finset (Set (V ⊕ W)) := famG.image (fun A ↦ Sum.inl '' A)
    let famR : Finset (Set (V ⊕ W)) := famH.image (fun B ↦ Sum.inr '' B)
    have hdisj_LR : Disjoint famL famR := Finset.disjoint_left.mpr fun S hSL hSR ↦ by
      obtain ⟨A, hAG, rfl⟩ := Finset.mem_image.mp hSL
      obtain ⟨B, hBH, hEq⟩ := Finset.mem_image.mp hSR
      have hAne : A.Nonempty := by
        obtain ⟨x, hx⟩ := (hconnV (hpartG.1.1 A hAG)).nonempty
        exact ⟨x, hx⟩
      obtain ⟨v, hv⟩ := hAne
      have hmem : Sum.inl v ∈ Sum.inr '' B := hEq ▸ Set.mem_image_of_mem _ hv
      simp at hmem
    let fam : Finset (Set (V ⊕ W)) := famL ∪ famR
    have hfam : IsVertexPartitionBy PSum fam := by
      refine ⟨⟨fun S hS ↦ ?_, fun x ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_union.mp hS with hL | hR
        · obtain ⟨A, hAG, rfl⟩ := Finset.mem_image.mp hL
          exact (hembL A).mpr (hpartG.1.1 A hAG)
        · obtain ⟨B, hBH, rfl⟩ := Finset.mem_image.mp hR
          exact (hembR B).mpr (hpartH.1.1 B hBH)
      · rcases x with v | w
        · obtain ⟨A, hAG, hvA⟩ := hpartG.1.2 v
          exact ⟨Sum.inl '' A, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hAG),
            v, hvA, rfl⟩
        · obtain ⟨B, hBH, hwB⟩ := hpartH.1.2 w
          exact ⟨Sum.inr '' B, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hBH),
            w, hwB, rfl⟩
      · intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_union.mp hS₁ with hL₁ | hR₁ <;>
          rcases Finset.mem_union.mp hS₂ with hL₂ | hR₂
        · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hL₁
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hL₂
          exact Set.disjoint_image_of_injective Sum.inl_injective
            (hpartG.2 hA₁ hA₂ (fun h ↦ hne (by subst h; rfl)))
        · obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp hL₁
          obtain ⟨B₂, _, rfl⟩ := Finset.mem_image.mp hR₂
          exact Set.disjoint_left.mpr fun x ⟨a, _, ha⟩ ⟨b, _, hb⟩ ↦
            Sum.inl_ne_inr (ha.trans hb.symm)
        · obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hR₁
          obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp hL₂
          exact Set.disjoint_left.mpr fun x ⟨b, _, hb⟩ ⟨a, _, ha⟩ ↦
            Sum.inr_ne_inl (hb.trans ha.symm)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hR₁
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hR₂
          exact Set.disjoint_image_of_injective Sum.inr_injective
            (hpartH.2 hB₁ hB₂ (fun h ↦ hne (by subst h; rfl)))
    have hle := minVertexPartitionCard_le_of_isVertexPartitionBy hfam
    have hcard_fam : fam.card = famL.card + famR.card :=
      Finset.card_union_of_disjoint hdisj_LR
    have hcardL : famL.card ≤ famG.card := Finset.card_image_le
    have hcardR : famR.card ≤ famH.card := Finset.card_image_le
    omega
  · obtain ⟨fam, hcard, hpart⟩ :=
      exists_isVertexPartitionBy_card_eq_minVertexPartitionCard hsingSum
    let famL : Finset (Set V) :=
      (fam.filter (fun S ↦ ∃ A : Set V, S = Sum.inl '' A)).image (fun S ↦ Sum.inl ⁻¹' S)
    let famR : Finset (Set W) :=
      (fam.filter (fun S ↦ ∃ B : Set W, S = Sum.inr '' B)).image (fun S ↦ Sum.inr ⁻¹' S)
    have hpartL : IsVertexPartitionBy PV famL := by
      refine ⟨⟨fun A hA ↦ ?_, fun v ↦ ?_⟩, ?_⟩
      · obtain ⟨S, hSf, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hS, A₀, rfl⟩ := Finset.mem_filter.mp hSf
        have hpre : (Sum.inl : V → V ⊕ W) ⁻¹' (Sum.inl '' A₀) = A₀ :=
          Set.preimage_image_eq _ Sum.inl_injective
        rw [hpre]
        exact (hembL A₀).mp (hpart.1.1 _ hS)
      · obtain ⟨S, hS, hvS⟩ := hpart.1.2 (.inl v)
        rcases isInducedSet_connected_subset_of_sum (hconnSum (hpart.1.1 S hS)) with
          ⟨A, rfl⟩ | ⟨B, rfl⟩
        · refine ⟨(Sum.inl : V → V ⊕ W) ⁻¹' (Sum.inl '' A),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hS, A, rfl⟩), ?_⟩
          simpa using hvS
        · simp at hvS
      · intro A₁ hA₁ A₂ hA₂ hne
        obtain ⟨S₁, hSf₁, rfl⟩ := Finset.mem_image.mp hA₁
        obtain ⟨S₂, hSf₂, rfl⟩ := Finset.mem_image.mp hA₂
        obtain ⟨hS₁, A₀₁, rfl⟩ := Finset.mem_filter.mp hSf₁
        obtain ⟨hS₂, A₀₂, rfl⟩ := Finset.mem_filter.mp hSf₂
        have hSne : (Sum.inl : V → V ⊕ W) '' A₀₁ ≠ Sum.inl '' A₀₂ :=
          fun h ↦ hne (congrArg ((Sum.inl : V → V ⊕ W) ⁻¹' ·) h)
        have hdisjS := hpart.2 hS₁ hS₂ hSne
        exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
          Set.disjoint_left.mp hdisjS (Set.mem_image_of_mem _ (by simpa using hv₁))
            (Set.mem_image_of_mem _ (by simpa using hv₂))
    have hpartR : IsVertexPartitionBy PW famR := by
      refine ⟨⟨fun B hB ↦ ?_, fun w ↦ ?_⟩, ?_⟩
      · obtain ⟨S, hSf, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hS, B₀, rfl⟩ := Finset.mem_filter.mp hSf
        have hpre : (Sum.inr : W → V ⊕ W) ⁻¹' (Sum.inr '' B₀) = B₀ :=
          Set.preimage_image_eq _ Sum.inr_injective
        rw [hpre]
        exact (hembR B₀).mp (hpart.1.1 _ hS)
      · obtain ⟨S, hS, hwS⟩ := hpart.1.2 (.inr w)
        rcases isInducedSet_connected_subset_of_sum (hconnSum (hpart.1.1 S hS)) with
          ⟨A, rfl⟩ | ⟨B, rfl⟩
        · simp at hwS
        · refine ⟨(Sum.inr : W → V ⊕ W) ⁻¹' (Sum.inr '' B),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hS, B, rfl⟩), ?_⟩
          simpa using hwS
      · intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨S₁, hSf₁, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨S₂, hSf₂, rfl⟩ := Finset.mem_image.mp hB₂
        obtain ⟨hS₁, B₀₁, rfl⟩ := Finset.mem_filter.mp hSf₁
        obtain ⟨hS₂, B₀₂, rfl⟩ := Finset.mem_filter.mp hSf₂
        have hSne : (Sum.inr : W → V ⊕ W) '' B₀₁ ≠ Sum.inr '' B₀₂ :=
          fun h ↦ hne (congrArg ((Sum.inr : W → V ⊕ W) ⁻¹' ·) h)
        have hdisjS := hpart.2 hS₁ hS₂ hSne
        exact Set.disjoint_left.mpr fun w hw₁ hw₂ ↦
          Set.disjoint_left.mp hdisjS (Set.mem_image_of_mem _ (by simpa using hw₁))
            (Set.mem_image_of_mem _ (by simpa using hw₂))
    let fL := fam.filter (fun S ↦ ∃ A : Set V, S = Sum.inl '' A)
    let fR := fam.filter (fun S ↦ ∃ B : Set W, S = Sum.inr '' B)
    have hdisj_f : Disjoint fL fR := Finset.disjoint_left.mpr fun S hSL hSR ↦ by
      obtain ⟨hS, A, rfl⟩ := Finset.mem_filter.mp hSL
      obtain ⟨-, B, hEq⟩ := Finset.mem_filter.mp hSR
      have hSne : (Sum.inl '' A : Set (V ⊕ W)).Nonempty := by
        obtain ⟨x, hx⟩ := (hconnSum (hpart.1.1 _ hS)).nonempty
        exact ⟨x, hx⟩
      obtain ⟨x, hx⟩ := hSne
      obtain ⟨a, haA, rfl⟩ := hx
      have hx' : Sum.inl a ∈ Sum.inr '' B := by
        rw [← hEq]
        exact Set.mem_image_of_mem _ haA
      simp at hx'
    have hsub_f : fL ∪ fR ⊆ fam :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hleL : minVertexPartitionCard PV ≤ famL.card :=
      minVertexPartitionCard_le_of_isVertexPartitionBy hpartL
    have hleR : minVertexPartitionCard PW ≤ famR.card :=
      minVertexPartitionCard_le_of_isVertexPartitionBy hpartR
    have hcardL : famL.card ≤ fL.card := Finset.card_image_le
    have hcardR : famR.card ≤ fR.card := Finset.card_image_le
    have hcard_union : fL.card + fR.card ≤ fam.card := by
      rw [← Finset.card_union_of_disjoint hdisj_f]
      exact Finset.card_le_card hsub_f
    omega

theorem inspp_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    inspp (G ⊕g H) = inspp G + inspp H :=
  minVertexPartitionCard_sum_aux (IsInducedSPSet G) (IsInducedSPSet H) (IsInducedSPSet (G ⊕g H))
    (isInducedSPSet_singleton (G ⊕g H)) (isInducedSPSet_singleton G) (isInducedSPSet_singleton H)
    (fun h ↦ h.connected) (fun h ↦ h.connected)
    (fun A ↦ Embedding.isInducedSPSet_image_iff (Embedding.sumInl (G := G) (H := H)) A)
    (fun B ↦ Embedding.isInducedSPSet_image_iff (Embedding.sumInr (G := G) (H := H)) B)

theorem insp_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    insp (G ⊕g H) = insp G + insp H :=
  minVertexPartitionCard_sum_aux (IsInducedStarSet G) (IsInducedStarSet H)
    (IsInducedStarSet (G ⊕g H))
    (isInducedStarSet_singleton (G ⊕g H)) (isInducedStarSet_singleton G)
    (isInducedStarSet_singleton H) (fun h ↦ h.connected) (fun h ↦ h.connected)
    (fun A ↦ Embedding.isInducedStarSet_image_iff (Embedding.sumInl (G := G) (H := H)) A)
    (fun B ↦ Embedding.isInducedStarSet_image_iff (Embedding.sumInr (G := G) (H := H)) B)

theorem inpp_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    inpp (G ⊕g H) = inpp G + inpp H :=
  minVertexPartitionCard_sum_aux (IsInducedPathSet G) (IsInducedPathSet H)
    (IsInducedPathSet (G ⊕g H))
    (isInducedPathSet_singleton (G ⊕g H)) (isInducedPathSet_singleton G)
    (isInducedPathSet_singleton H) (fun h ↦ h.connected) (fun h ↦ h.connected)
    (fun A ↦ Embedding.isInducedPathSet_image_iff (Embedding.sumInl (G := G) (H := H)) A)
    (fun B ↦ Embedding.isInducedPathSet_image_iff (Embedding.sumInr (G := G) (H := H)) B)

private noncomputable def isoInduceSumOfNoCross {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    (G.induce A ⊕g G.induce B) ≃g G := by
  classical
  refine
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        if hv : v ∈ A then .inl ⟨v, hv⟩
        else .inr ⟨v, (huniv ▸ Set.mem_univ v : v ∈ A ∪ B).resolve_left hv⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · simp [ha]
    · have hnb : b ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h hb
      simp [hnb]
  · intro v
    by_cases hv : v ∈ A <;> simp [hv]
  · rintro (⟨a₁, ha₁⟩ | ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩ | ⟨b₂, hb₂⟩)
    · simp
    · simpa [sum_adj] using hno a₁ ha₁ b₂ hb₂
    · simpa [sum_adj] using fun hadj ↦ hno a₂ ha₂ b₁ hb₁ hadj.symm
    · simp

/-- Exact additivity of `inspp` across a vertex partition `A ∪ B = univ` with no cross-edges. -/
theorem inspp_eq_add_of_no_cross_edges [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    inspp G = inspp (G.induce A) + inspp (G.induce B) := by
  rw [← Iso.inspp_eq (isoInduceSumOfNoCross hdisj huniv hno), inspp_sum]

/-- Exact additivity of `inpp` across a vertex partition `A ∪ B = univ` with no cross-edges. -/
theorem inpp_eq_add_of_no_cross_edges [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    inpp G = inpp (G.induce A) + inpp (G.induce B) := by
  rw [← Iso.inpp_eq (isoInduceSumOfNoCross hdisj huniv hno), inpp_sum]

/-- Exact additivity of `insp` across a vertex partition `A ∪ B = univ` with no cross-edges. -/
theorem insp_eq_add_of_no_cross_edges [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hno : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    insp G = insp (G.induce A) + insp (G.induce B) := by
  rw [← Iso.insp_eq (isoInduceSumOfNoCross hdisj huniv hno), insp_sum]

end InequalitiesAndAdditivity

/-! ### 2. Canonical Forbidden Graphs (`K^*_n`, `S^*_n`, `\tilde{S}_n`, `F^{(1)}_n`–`F^{(5)}_n`) -/

section ForbiddenGraphs

/-- Vertex type for `pendantCompleteGraph n`: a clique of size `n` together with one pendant
leaf attached to each clique vertex (`Fin n × Bool`). -/
@[expose]
def pendantCompleteGraph (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj u v := (u.2 = false ∧ v.2 = false ∧ u.1 ≠ v.1) ∨
    (u.1 = v.1 ∧ ((u.2 = false ∧ v.2 = true) ∨ (u.2 = true ∧ v.2 = false)))
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.elim
      (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩)⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, hne⟩ ↦ hne rfl)
    (fun ⟨_, h2⟩ ↦ h2.elim (fun ⟨ha, hb⟩ ↦ Bool.false_ne_true (ha.symm.trans hb))
      (fun ⟨ha, hb⟩ ↦ Bool.false_ne_true (hb.symm.trans ha)))⟩

@[simp] lemma pendantCompleteGraph_adj (n : ℕ) (u v : Fin n × Bool) :
    (pendantCompleteGraph n).Adj u v ↔
      (u.2 = false ∧ v.2 = false ∧ u.1 ≠ v.1) ∨
        (u.1 = v.1 ∧ ((u.2 = false ∧ v.2 = true) ∨ (u.2 = true ∧ v.2 = false))) := Iff.rfl

/-- Graph $S^*_n$ (`subdividedStarOneGraph n`): a center `none` joined to `n` vertices
`some (i, false)` each joined to a leaf `some (i, true)`. -/
@[expose]
def subdividedStarOneGraph (n : ℕ) : SimpleGraph (Option (Fin n × Bool)) where
  Adj u v :=
    match u, v with
    | none, some (_, false) => True
    | some (_, false), none => True
    | some (i, false), some (j, true) => i = j
    | some (i, true), some (j, false) => i = j
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩ <;> simp_all⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> simp at h⟩

@[simp] lemma subdividedStarOneGraph_adj_none_some (n : ℕ) (p : Fin n × Bool) :
    (subdividedStarOneGraph n).Adj none (some p) ↔ p.2 = false := by
  rcases p with ⟨i, _ | _⟩ <;> simp [subdividedStarOneGraph]

@[simp] lemma subdividedStarOneGraph_adj_some_none (n : ℕ) (p : Fin n × Bool) :
    (subdividedStarOneGraph n).Adj (some p) none ↔ p.2 = false := by
  rcases p with ⟨i, _ | _⟩ <;> simp [subdividedStarOneGraph]

@[simp] lemma subdividedStarOneGraph_adj_some_some (n : ℕ) (p q : Fin n × Bool) :
    (subdividedStarOneGraph n).Adj (some p) (some q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;> simp [subdividedStarOneGraph]

lemma subdividedStarOneGraph_adj (n : ℕ) (u v : Option (Fin n × Bool)) :
    (subdividedStarOneGraph n).Adj u v ↔
      (u = none ∧ ∃ p : Fin n × Bool, v = some p ∧ p.2 = false) ∨
      (v = none ∧ ∃ p : Fin n × Bool, u = some p ∧ p.2 = false) ∨
      (∃ p q : Fin n × Bool, u = some p ∧ v = some q ∧ p.1 = q.1 ∧ p.2 ≠ q.2) := by
  rcases u with _ | p <;> rcases v with _ | q
  · simp [subdividedStarOneGraph]
  · simp
  · simp
  · simp

lemma subdividedStarOneGraph_adj_none_false (n : ℕ) (i : Fin n) :
    (subdividedStarOneGraph n).Adj none (some (i, false)) := trivial

lemma subdividedStarOneGraph_adj_false_true (n : ℕ) (i : Fin n) :
    (subdividedStarOneGraph n).Adj (some (i, false)) (some (i, true)) := rfl

lemma subdividedStarOneGraph_adj_false_true_iff (n : ℕ) (i j : Fin n) :
    (subdividedStarOneGraph n).Adj (some (i, false)) (some (j, true)) ↔ i = j := Iff.rfl

/-- Graph $\tilde{S}_n$ (`triangleStarGraph n`): obtained from $S^*_n$ by adding edges from the
center `none` to all leaves `some (i, true)`. -/
@[expose]
def triangleStarGraph (n : ℕ) : SimpleGraph (Option (Fin n × Bool)) where
  Adj u v :=
    match u, v with
    | none, some (_, _) => True
    | some (_, _), none => True
    | some (i, false), some (j, true) => i = j
    | some (i, true), some (j, false) => i = j
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩ <;> simp_all⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨i, _ | _⟩ <;> simp at h⟩

@[simp] lemma triangleStarGraph_adj_none_some (n : ℕ) (p : Fin n × Bool) :
    (triangleStarGraph n).Adj none (some p) := trivial

@[simp] lemma triangleStarGraph_adj_some_none (n : ℕ) (p : Fin n × Bool) :
    (triangleStarGraph n).Adj (some p) none := trivial

@[simp] lemma triangleStarGraph_adj_some_some (n : ℕ) (p q : Fin n × Bool) :
    (triangleStarGraph n).Adj (some p) (some q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;> simp [triangleStarGraph]

lemma triangleStarGraph_adj (n : ℕ) (u v : Option (Fin n × Bool)) :
    (triangleStarGraph n).Adj u v ↔
      (u = none ∧ v.isSome) ∨ (u.isSome ∧ v = none) ∨
      (∃ p q : Fin n × Bool, u = some p ∧ v = some q ∧ p.1 = q.1 ∧ p.2 ≠ q.2) := by
  rcases u with _ | p <;> rcases v with _ | q
  · simp [triangleStarGraph]
  · simp
  · simp
  · simp

/-- Shared vertex type for `graphF1`, `graphF4`, and `graphF5`: two attachment vertices
`Sum.inl false` (`x₁`), `Sum.inl true` (`x₂`) and two $n$-paths `Sum.inr (false, i)` (`y_{i+1}`)
and `Sum.inr (true, i)` (`z_{i+1}`). -/
abbrev FTwoAttachVert (n : ℕ) : Type := Bool ⊕ (Bool × Fin n)

/-- Graph $F^{(1)}_n$ (`graphF1 n`): `x₁x₂`, `x₁y₁`, `x₁z₁`, and the paths $y_1\dots y_n$ and
$z_1\dots z_n$. -/
@[expose]
def graphF1 (n : ℕ) : SimpleGraph (FTwoAttachVert n) where
  Adj u v :=
    match u, v with
    | .inl false, .inl true => True
    | .inl true, .inl false => True
    | .inl false, .inr (_, ⟨0, _⟩) => True
    | .inr (_, ⟨0, _⟩), .inl false => True
    | .inr (b₁, i), .inr (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (_ | _) | ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases v with (_ | _) | ⟨b₂, ⟨_ | j, hj⟩⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (_ | _) | ⟨b, ⟨_ | i, hi⟩⟩ <;> simp at h⟩

@[simp] lemma graphF1_adj_inl_inl (n : ℕ) (a b : Bool) :
    (graphF1 n).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  cases a <;> cases b <;> simp [graphF1]

@[simp] lemma graphF1_adj_inl_inr (n : ℕ) (a : Bool) (p : Bool × Fin n) :
    (graphF1 n).Adj (.inl a) (.inr p) ↔ a = false ∧ p.2.val = 0 := by
  rcases a with _ | _ <;> rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF1]

@[simp] lemma graphF1_adj_inr_inl (n : ℕ) (p : Bool × Fin n) (a : Bool) :
    (graphF1 n).Adj (.inr p) (.inl a) ↔ a = false ∧ p.2.val = 0 := by
  rcases a with _ | _ <;> rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF1]

@[simp] lemma graphF1_adj_inr_inr (n : ℕ) (p q : Bool × Fin n) :
    (graphF1 n).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by
  rcases p with ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases q with ⟨b₂, ⟨_ | j, hj⟩⟩ <;> simp [graphF1]

lemma graphF1_adj (n : ℕ) (u v : FTwoAttachVert n) :
    (graphF1 n).Adj u v ↔
      (∃ a b : Bool, u = .inl a ∧ v = .inl b ∧ a ≠ b) ∨
      (∃ (a : Bool) (p : Bool × Fin n), u = .inl a ∧ v = .inr p ∧ a = false ∧ p.2.val = 0) ∨
      (∃ (p : Bool × Fin n) (a : Bool), u = .inr p ∧ v = .inl a ∧ a = false ∧ p.2.val = 0) ∨
      (∃ p q : Bool × Fin n, u = .inr p ∧ v = .inr q ∧
        p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := by
  rcases u with a | p <;> rcases v with b | q <;> simp

/-- Shared vertex type for `graphF2`: one attachment vertex `none` (`x₁`) and two $n$-paths
`some (false, i)` (`y_{i+1}`) and `some (true, i)` (`z_{i+1}`). -/
abbrev FOneAttachVert (n : ℕ) : Type := Option (Bool × Fin n)

/-- Graph $F^{(2)}_n$ (`graphF2 n`): triangle `x₁y₁z₁` attached to the paths $y_1\dots y_n$ and
$z_1\dots z_n$. -/
@[expose]
def graphF2 (n : ℕ) : SimpleGraph (FOneAttachVert n) where
  Adj u v :=
    match u, v with
    | none, some (_, ⟨0, _⟩) => True
    | some (_, ⟨0, _⟩), none => True
    | some (b₁, ⟨0, _⟩), some (b₂, ⟨0, _⟩) => b₁ ≠ b₂
    | some (b₁, i), some (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases v with _ | ⟨b₂, ⟨_ | j, hj⟩⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨b, ⟨_ | i, hi⟩⟩ <;> simp_all⟩

@[simp] lemma graphF2_adj_none_some (n : ℕ) (p : Bool × Fin n) :
    (graphF2 n).Adj none (some p) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF2]

@[simp] lemma graphF2_adj_some_none (n : ℕ) (p : Bool × Fin n) :
    (graphF2 n).Adj (some p) none ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF2]

@[simp] lemma graphF2_adj_some_some (n : ℕ) (p q : Bool × Fin n) :
    (graphF2 n).Adj (some p) (some q) ↔
      (p.1 ≠ q.1 ∧ p.2.val = 0 ∧ q.2.val = 0) ∨
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := by
  rcases p with ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases q with ⟨b₂, ⟨_ | j, hj⟩⟩ <;> simp [graphF2]

lemma graphF2_adj (n : ℕ) (u v : FOneAttachVert n) :
    (graphF2 n).Adj u v ↔
      (u = none ∧ ∃ p : Bool × Fin n, v = some p ∧ p.2.val = 0) ∨
      (v = none ∧ ∃ p : Bool × Fin n, u = some p ∧ p.2.val = 0) ∨
      (∃ p q : Bool × Fin n, u = some p ∧ v = some q ∧
        ((p.1 ≠ q.1 ∧ p.2.val = 0 ∧ q.2.val = 0) ∨
         (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)))) := by
  rcases u with _ | p <;> rcases v with _ | q
  · simp [graphF2]
  · simp
  · simp
  · simp

/-- Shared vertex type for `graphF3`: `n` attachment vertices `Sum.inl k` (`x_{k+1}`) and two
$n$-paths `Sum.inr (false, i)` (`y_{i+1}`) and `Sum.inr (true, i)` (`z_{i+1}`). -/
abbrev FNBranchVert (n : ℕ) : Type := Fin n ⊕ (Bool × Fin n)

/-- Graph $F^{(3)}_n$ (`graphF3 n`): `x_k y₁`, `x_k z₁` for all `k : Fin n`, plus paths
$y_1\dots y_n$ and $z_1\dots z_n$. -/
@[expose]
def graphF3 (n : ℕ) : SimpleGraph (FNBranchVert n) where
  Adj u v :=
    match u, v with
    | .inl _, .inr (_, ⟨0, _⟩) => True
    | .inr (_, ⟨0, _⟩), .inl _ => True
    | .inr (b₁, i), .inr (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases v with _ | ⟨b₂, ⟨_ | j, hj⟩⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨b, ⟨_ | i, hi⟩⟩ <;> simp at h⟩

@[simp] lemma not_graphF3_adj_inl_inl (n : ℕ) (a b : Fin n) :
    ¬ (graphF3 n).Adj (.inl a) (.inl b) := by
  simp [graphF3]

@[simp] lemma graphF3_adj_inl_inr (n : ℕ) (a : Fin n) (p : Bool × Fin n) :
    (graphF3 n).Adj (.inl a) (.inr p) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF3]

@[simp] lemma graphF3_adj_inr_inl (n : ℕ) (p : Bool × Fin n) (a : Fin n) :
    (graphF3 n).Adj (.inr p) (.inl a) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF3]

@[simp] lemma graphF3_adj_inr_inr (n : ℕ) (p q : Bool × Fin n) :
    (graphF3 n).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by
  rcases p with ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases q with ⟨b₂, ⟨_ | j, hj⟩⟩ <;> simp [graphF3]

lemma graphF3_adj (n : ℕ) (u v : FNBranchVert n) :
    (graphF3 n).Adj u v ↔
      (∃ (a : Fin n) (p : Bool × Fin n), u = .inl a ∧ v = .inr p ∧ p.2.val = 0) ∨
      (∃ (p : Bool × Fin n) (a : Fin n), u = .inr p ∧ v = .inl a ∧ p.2.val = 0) ∨
      (∃ p q : Bool × Fin n, u = .inr p ∧ v = .inr q ∧
        p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := by
  rcases u with a | p <;> rcases v with b | q <;> simp

/-- Graph $F^{(4)}_n$ (`graphF4 n`): `x₁, x₂` both joined to `y₁` and `z₁`, plus paths
$y_1\dots y_n$ and $z_1\dots z_n$. -/
@[expose]
def graphF4 (n : ℕ) : SimpleGraph (FTwoAttachVert n) where
  Adj u v :=
    match u, v with
    | .inl _, .inr (_, ⟨0, _⟩) => True
    | .inr (_, ⟨0, _⟩), .inl _ => True
    | .inr (b₁, i), .inr (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases v with _ | ⟨b₂, ⟨_ | j, hj⟩⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨b, ⟨_ | i, hi⟩⟩ <;> simp at h⟩

@[simp] lemma not_graphF4_adj_inl_inl (n : ℕ) (a b : Bool) :
    ¬ (graphF4 n).Adj (.inl a) (.inl b) := by
  simp [graphF4]

@[simp] lemma graphF4_adj_inl_inr (n : ℕ) (a : Bool) (p : Bool × Fin n) :
    (graphF4 n).Adj (.inl a) (.inr p) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF4]

@[simp] lemma graphF4_adj_inr_inl (n : ℕ) (p : Bool × Fin n) (a : Bool) :
    (graphF4 n).Adj (.inr p) (.inl a) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF4]

@[simp] lemma graphF4_adj_inr_inr (n : ℕ) (p q : Bool × Fin n) :
    (graphF4 n).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by
  rcases p with ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases q with ⟨b₂, ⟨_ | j, hj⟩⟩ <;> simp [graphF4]

lemma graphF4_adj (n : ℕ) (u v : FTwoAttachVert n) :
    (graphF4 n).Adj u v ↔
      (∃ (a : Bool) (p : Bool × Fin n), u = .inl a ∧ v = .inr p ∧ p.2.val = 0) ∨
      (∃ (p : Bool × Fin n) (a : Bool), u = .inr p ∧ v = .inl a ∧ p.2.val = 0) ∨
      (∃ p q : Bool × Fin n, u = .inr p ∧ v = .inr q ∧
        p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := by
  rcases u with a | p <;> rcases v with b | q <;> simp

/-- Graph $F^{(5)}_n$ (`graphF5 n`): $F^{(4)}_n$ together with the edge `x₁x₂`. -/
@[expose]
def graphF5 (n : ℕ) : SimpleGraph (FTwoAttachVert n) where
  Adj u v :=
    match u, v with
    | .inl false, .inl true => True
    | .inl true, .inl false => True
    | .inl _, .inr (_, ⟨0, _⟩) => True
    | .inr (_, ⟨0, _⟩), .inl _ => True
    | .inr (b₁, i), .inr (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (_ | _) | ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases v with (_ | _) | ⟨b₂, ⟨_ | j, hj⟩⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (_ | _) | ⟨b, ⟨_ | i, hi⟩⟩ <;> simp at h⟩

@[simp] lemma graphF5_adj_inl_inl (n : ℕ) (a b : Bool) :
    (graphF5 n).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  cases a <;> cases b <;> simp [graphF5]

@[simp] lemma graphF5_adj_inl_inr (n : ℕ) (a : Bool) (p : Bool × Fin n) :
    (graphF5 n).Adj (.inl a) (.inr p) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF5]

@[simp] lemma graphF5_adj_inr_inl (n : ℕ) (p : Bool × Fin n) (a : Bool) :
    (graphF5 n).Adj (.inr p) (.inl a) ↔ p.2.val = 0 := by
  rcases p with ⟨b, ⟨_ | i, hi⟩⟩ <;> simp [graphF5]

@[simp] lemma graphF5_adj_inr_inr (n : ℕ) (p q : Bool × Fin n) :
    (graphF5 n).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by
  rcases p with ⟨b₁, ⟨_ | i, hi⟩⟩ <;> rcases q with ⟨b₂, ⟨_ | j, hj⟩⟩ <;> simp [graphF5]

lemma graphF5_adj (n : ℕ) (u v : FTwoAttachVert n) :
    (graphF5 n).Adj u v ↔
      (∃ a b : Bool, u = .inl a ∧ v = .inl b ∧ a ≠ b) ∨
      (∃ (a : Bool) (p : Bool × Fin n), u = .inl a ∧ v = .inr p ∧ p.2.val = 0) ∨
      (∃ (p : Bool × Fin n) (a : Bool), u = .inr p ∧ v = .inl a ∧ p.2.val = 0) ∨
      (∃ p q : Bool × Fin n, u = .inr p ∧ v = .inr q ∧
        p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) := by
  rcases u with a | p <;> rcases v with b | q <;> simp

/-- `FinGraph` packaging of `pendantCompleteGraph n`. -/
@[expose]
noncomputable def FinGraph.pendantComplete (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (pendantCompleteGraph n)

/-- `FinGraph` packaging of `subdividedStarOneGraph n`. -/
@[expose]
noncomputable def FinGraph.subdividedStarOne (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (subdividedStarOneGraph n)

/-- `FinGraph` packaging of `triangleStarGraph n`. -/
@[expose]
noncomputable def FinGraph.triangleStar (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (triangleStarGraph n)

/-- `FinGraph` packaging of `graphF1 n`. -/
@[expose]
noncomputable def FinGraph.graphF1 (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (Papers.arxiv_2205_14466.graphF1 n)

/-- `FinGraph` packaging of `graphF2 n`. -/
@[expose]
noncomputable def FinGraph.graphF2 (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (Papers.arxiv_2205_14466.graphF2 n)

/-- `FinGraph` packaging of `graphF3 n`. -/
@[expose]
noncomputable def FinGraph.graphF3 (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (Papers.arxiv_2205_14466.graphF3 n)

/-- `FinGraph` packaging of `graphF4 n`. -/
@[expose]
noncomputable def FinGraph.graphF4 (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (Papers.arxiv_2205_14466.graphF4 n)

/-- `FinGraph` packaging of `graphF5 n`. -/
@[expose]
noncomputable def FinGraph.graphF5 (n : ℕ) : FinGraph :=
  FinGraph.ofSimpleGraph (Papers.arxiv_2205_14466.graphF5 n)

lemma connected_pendantCompleteGraph {n : ℕ} (hn : 2 ≤ n) :
    (pendantCompleteGraph n).Connected := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hbase : ∀ u : Fin n × Bool, (pendantCompleteGraph n).Reachable (v₀, false) u := by
    rintro ⟨i, _ | _⟩
    · by_cases hi : i = v₀
      · subst hi; exact Reachable.rfl
      · exact Adj.reachable (Or.inl ⟨rfl, rfl, Ne.symm hi⟩)
    · by_cases hi : i = v₀
      · subst hi
        exact Adj.reachable (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · exact (Adj.reachable (Or.inl ⟨rfl, rfl, Ne.symm hi⟩)).trans
          (Adj.reachable (show (pendantCompleteGraph n).Adj (i, false) (i, true) from
            Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
  have : Nonempty (Fin n × Bool) := ⟨(v₀, false)⟩
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_subdividedStarOneGraph (n : ℕ) :
    (subdividedStarOneGraph n).Connected := by
  have hbase : ∀ u : Option (Fin n × Bool), (subdividedStarOneGraph n).Reachable none u := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact Reachable.rfl
    · exact Adj.reachable (subdividedStarOneGraph_adj_none_false n i)
    · exact (Adj.reachable (subdividedStarOneGraph_adj_none_false n i)).trans
        (Adj.reachable (subdividedStarOneGraph_adj_false_true n i))
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_triangleStarGraph (n : ℕ) : (triangleStarGraph n).Connected := by
  have hbase : ∀ u : Option (Fin n × Bool), (triangleStarGraph n).Reachable none u := by
    rintro (_ | p)
    · exact Reachable.rfl
    · exact Adj.reachable (triangleStarGraph_adj_none_some n p)
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

private lemma reachable_path_branch {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (φ : Fin n → V) (hstep : ∀ k (hk : k + 1 < n), G.Adj (φ ⟨k, by omega⟩) (φ ⟨k + 1, hk⟩)) :
    ∀ k (hk : k < n) (hn0 : 0 < n), G.Reachable (φ ⟨0, hn0⟩) (φ ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero => intro _ _; exact Reachable.rfl
  | succ k ih =>
    intro hk hn0
    exact (ih (by omega) hn0).trans (Adj.reachable (hstep k hk))

lemma connected_graphF1 {n : ℕ} (hn : 1 ≤ n) : (graphF1 n).Connected := by
  let x₁ : FTwoAttachVert n := .inl false
  have hbranch (b : Bool) (i : Fin n) :
      (graphF1 n).Reachable x₁ (.inr (b, i)) := by
    have h0 : (graphF1 n).Adj x₁ (.inr (b, ⟨0, hn⟩)) := trivial
    have hstep : ∀ k (hk : k + 1 < n),
        (graphF1 n).Adj (.inr (b, ⟨k, by omega⟩)) (.inr (b, ⟨k + 1, hk⟩)) := by
      intro k hk
      simp [graphF1]
    have hpath := reachable_path_branch (fun j : Fin n ↦ Sum.inr (b, j)) hstep i.val i.isLt hn
    exact (Adj.reachable h0).trans (by simpa using hpath)
  have hbase : ∀ u : FTwoAttachVert n, (graphF1 n).Reachable x₁ u := by
    rintro ((_ | _) | ⟨b, i⟩)
    · exact Reachable.rfl
    · exact Adj.reachable trivial
    · exact hbranch b i
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_graphF2 {n : ℕ} (hn : 1 ≤ n) : (graphF2 n).Connected := by
  have hbranch (b : Bool) (i : Fin n) :
      (graphF2 n).Reachable none (some (b, i)) := by
    have h0 : (graphF2 n).Adj none (some (b, ⟨0, hn⟩)) := trivial
    have hstep : ∀ k (hk : k + 1 < n),
        (graphF2 n).Adj (some (b, ⟨k, by omega⟩)) (some (b, ⟨k + 1, hk⟩)) := fun k hk ↦ by
      rcases k with _ | k
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
    have hpath := reachable_path_branch (fun j : Fin n ↦ some (b, j)) hstep i.val i.isLt hn
    exact (Adj.reachable h0).trans (by simpa using hpath)
  have hbase : ∀ u : FOneAttachVert n, (graphF2 n).Reachable none u := by
    rintro (_ | ⟨b, i⟩)
    · exact Reachable.rfl
    · exact hbranch b i
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_graphF3 {n : ℕ} (hn : 1 ≤ n) : (graphF3 n).Connected := by
  let x₀ : FNBranchVert n := .inl ⟨0, hn⟩
  have hbranch (b : Bool) (i : Fin n) :
      (graphF3 n).Reachable x₀ (.inr (b, i)) := by
    have h0 : (graphF3 n).Adj x₀ (.inr (b, ⟨0, hn⟩)) := trivial
    have hstep : ∀ k (hk : k + 1 < n),
        (graphF3 n).Adj (.inr (b, ⟨k, by omega⟩)) (.inr (b, ⟨k + 1, hk⟩)) := by
      intro k hk
      simp [graphF3]
    have hpath := reachable_path_branch (fun j : Fin n ↦ Sum.inr (b, j)) hstep i.val i.isLt hn
    exact (Adj.reachable h0).trans (by simpa using hpath)
  have hbase : ∀ u : FNBranchVert n, (graphF3 n).Reachable x₀ u := by
    rintro (k | ⟨b, i⟩)
    · have hk0 : (graphF3 n).Adj (.inl k) (.inr (false, ⟨0, hn⟩)) := trivial
      exact (hbranch false ⟨0, hn⟩).trans (Adj.reachable hk0.symm)
    · exact hbranch b i
  have : Nonempty (FNBranchVert n) := ⟨x₀⟩
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_graphF4 {n : ℕ} (hn : 1 ≤ n) : (graphF4 n).Connected := by
  let x₁ : FTwoAttachVert n := .inl false
  have hbranch (b : Bool) (i : Fin n) :
      (graphF4 n).Reachable x₁ (.inr (b, i)) := by
    have h0 : (graphF4 n).Adj x₁ (.inr (b, ⟨0, hn⟩)) := trivial
    have hstep : ∀ k (hk : k + 1 < n),
        (graphF4 n).Adj (.inr (b, ⟨k, by omega⟩)) (.inr (b, ⟨k + 1, hk⟩)) := by
      intro k hk
      simp [graphF4]
    have hpath := reachable_path_branch (fun j : Fin n ↦ Sum.inr (b, j)) hstep i.val i.isLt hn
    exact (Adj.reachable h0).trans (by simpa using hpath)
  have hbase : ∀ u : FTwoAttachVert n, (graphF4 n).Reachable x₁ u := by
    rintro (b | ⟨b, i⟩)
    · have hb0 : (graphF4 n).Adj (.inl b) (.inr (false, ⟨0, hn⟩)) := trivial
      exact (hbranch false ⟨0, hn⟩).trans (Adj.reachable hb0.symm)
    · exact hbranch b i
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma connected_graphF5 {n : ℕ} (hn : 1 ≤ n) : (graphF5 n).Connected := by
  let x₁ : FTwoAttachVert n := .inl false
  have hbranch (b : Bool) (i : Fin n) :
      (graphF5 n).Reachable x₁ (.inr (b, i)) := by
    have h0 : (graphF5 n).Adj x₁ (.inr (b, ⟨0, hn⟩)) := trivial
    have hstep : ∀ k (hk : k + 1 < n),
        (graphF5 n).Adj (.inr (b, ⟨k, by omega⟩)) (.inr (b, ⟨k + 1, hk⟩)) := by
      intro k hk
      simp [graphF5]
    have hpath := reachable_path_branch (fun j : Fin n ↦ Sum.inr (b, j)) hstep i.val i.isLt hn
    exact (Adj.reachable h0).trans (by simpa using hpath)
  have hbase : ∀ u : FTwoAttachVert n, (graphF5 n).Reachable x₁ u := by
    rintro ((_ | _) | ⟨b, i⟩)
    · exact Reachable.rfl
    · exact Adj.reachable trivial
    · exact hbranch b i
  exact Connected.mk fun u v ↦ (hbase u).symm.trans (hbase v)

lemma FinGraph.connected_pendantComplete {n : ℕ} (hn : 2 ≤ n) :
    (FinGraph.pendantComplete n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (connected_pendantCompleteGraph hn)

lemma FinGraph.connected_subdividedStarOne (n : ℕ) :
    (FinGraph.subdividedStarOne n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (connected_subdividedStarOneGraph n)

lemma FinGraph.connected_triangleStar (n : ℕ) :
    (FinGraph.triangleStar n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (connected_triangleStarGraph n)

lemma FinGraph.connected_graphF1 {n : ℕ} (hn : 1 ≤ n) : (FinGraph.graphF1 n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (Papers.arxiv_2205_14466.connected_graphF1 hn)

lemma FinGraph.connected_graphF2 {n : ℕ} (hn : 1 ≤ n) : (FinGraph.graphF2 n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (Papers.arxiv_2205_14466.connected_graphF2 hn)

lemma FinGraph.connected_graphF3 {n : ℕ} (hn : 1 ≤ n) : (FinGraph.graphF3 n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (Papers.arxiv_2205_14466.connected_graphF3 hn)

lemma FinGraph.connected_graphF4 {n : ℕ} (hn : 1 ≤ n) : (FinGraph.graphF4 n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (Papers.arxiv_2205_14466.connected_graphF4 hn)

lemma FinGraph.connected_graphF5 {n : ℕ} (hn : 1 ≤ n) : (FinGraph.graphF5 n).Connected :=
  FinGraph.connected_ofSimpleGraph.mpr (Papers.arxiv_2205_14466.connected_graphF5 hn)

/-- Canonical isomorphism between `FinGraph.pendantComplete n` and `pendantCompleteGraph n`. -/
@[expose]
noncomputable def FinGraph.isoPendantComplete (n : ℕ) :
    (FinGraph.pendantComplete n).2 ≃g pendantCompleteGraph n :=
  FinGraph.isoOfSimpleGraph (pendantCompleteGraph n)

/-- Canonical isomorphism between `FinGraph.subdividedStarOne n` and
`subdividedStarOneGraph n`. -/
@[expose]
noncomputable def FinGraph.isoSubdividedStarOne (n : ℕ) :
    (FinGraph.subdividedStarOne n).2 ≃g subdividedStarOneGraph n :=
  FinGraph.isoOfSimpleGraph (subdividedStarOneGraph n)

/-- Canonical isomorphism between `FinGraph.triangleStar n` and `triangleStarGraph n`. -/
@[expose]
noncomputable def FinGraph.isoTriangleStar (n : ℕ) :
    (FinGraph.triangleStar n).2 ≃g triangleStarGraph n :=
  FinGraph.isoOfSimpleGraph (triangleStarGraph n)

/-- Canonical isomorphism between `FinGraph.graphF1 n` and `graphF1 n`. -/
@[expose]
noncomputable def FinGraph.isoGraphF1 (n : ℕ) :
    (FinGraph.graphF1 n).2 ≃g Papers.arxiv_2205_14466.graphF1 n :=
  FinGraph.isoOfSimpleGraph (Papers.arxiv_2205_14466.graphF1 n)

/-- Canonical isomorphism between `FinGraph.graphF2 n` and `graphF2 n`. -/
@[expose]
noncomputable def FinGraph.isoGraphF2 (n : ℕ) :
    (FinGraph.graphF2 n).2 ≃g Papers.arxiv_2205_14466.graphF2 n :=
  FinGraph.isoOfSimpleGraph (Papers.arxiv_2205_14466.graphF2 n)

/-- Canonical isomorphism between `FinGraph.graphF3 n` and `graphF3 n`. -/
@[expose]
noncomputable def FinGraph.isoGraphF3 (n : ℕ) :
    (FinGraph.graphF3 n).2 ≃g Papers.arxiv_2205_14466.graphF3 n :=
  FinGraph.isoOfSimpleGraph (Papers.arxiv_2205_14466.graphF3 n)

/-- Canonical isomorphism between `FinGraph.graphF4 n` and `graphF4 n`. -/
@[expose]
noncomputable def FinGraph.isoGraphF4 (n : ℕ) :
    (FinGraph.graphF4 n).2 ≃g Papers.arxiv_2205_14466.graphF4 n :=
  FinGraph.isoOfSimpleGraph (Papers.arxiv_2205_14466.graphF4 n)

/-- Canonical isomorphism between `FinGraph.graphF5 n` and `graphF5 n`. -/
@[expose]
noncomputable def FinGraph.isoGraphF5 (n : ℕ) :
    (FinGraph.graphF5 n).2 ≃g Papers.arxiv_2205_14466.graphF5 n :=
  FinGraph.isoOfSimpleGraph (Papers.arxiv_2205_14466.graphF5 n)

lemma isInducedSubgraphFree_finGraph_complete_iff {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.complete n).2 ↔ G.CliqueFree n := by
  simpa using isInducedSubgraphFree_top_iff_cliqueFree_fin (G := G) n

lemma isInducedSubgraphFree_finGraph_star_iff {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.star n).2 ↔
      G.IsInducedSubgraphFree (optionStarGraph n) := by
  simpa using (FinGraph.starIsoOptionStarGraph n).isInducedSubgraphFree_iff_right G

lemma isInducedSubgraphFree_finGraph_path_iff {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.path n).2 ↔ G.IsInducedSubgraphFree (pathGraph n) := by
  simp

@[simp] lemma isInducedSubgraphFree_finGraph_pendantComplete_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.pendantComplete n).2 ↔
      G.IsInducedSubgraphFree (pendantCompleteGraph n) :=
  (FinGraph.isoPendantComplete n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_subdividedStarOne_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.subdividedStarOne n).2 ↔
      G.IsInducedSubgraphFree (subdividedStarOneGraph n) :=
  (FinGraph.isoSubdividedStarOne n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_triangleStar_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.triangleStar n).2 ↔
      G.IsInducedSubgraphFree (triangleStarGraph n) :=
  (FinGraph.isoTriangleStar n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_graphF1_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.graphF1 n).2 ↔ G.IsInducedSubgraphFree (graphF1 n) :=
  (FinGraph.isoGraphF1 n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_graphF2_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.graphF2 n).2 ↔ G.IsInducedSubgraphFree (graphF2 n) :=
  (FinGraph.isoGraphF2 n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_graphF3_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.graphF3 n).2 ↔ G.IsInducedSubgraphFree (graphF3 n) :=
  (FinGraph.isoGraphF3 n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_graphF4_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.graphF4 n).2 ↔ G.IsInducedSubgraphFree (graphF4 n) :=
  (FinGraph.isoGraphF4 n).isInducedSubgraphFree_iff_right G

@[simp] lemma isInducedSubgraphFree_finGraph_graphF5_iff {V : Type*}
    (G : SimpleGraph V) (n : ℕ) :
    G.IsInducedSubgraphFree (FinGraph.graphF5 n).2 ↔ G.IsInducedSubgraphFree (graphF5 n) :=
  (FinGraph.isoGraphF5 n).isInducedSubgraphFree_iff_right G

/-- $K_n$ is an induced subgraph of $K^*_n$. -/
theorem top_isIndContained_pendantCompleteGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)) ⊴ pendantCompleteGraph n := by
  refine ⟨⟨⟨fun i ↦ (i, false), fun i j h ↦ (Prod.mk.inj h).1⟩, fun {i j} ↦ ?_⟩⟩
  change (pendantCompleteGraph n).Adj (i, false) (j, false) ↔ (⊤ : SimpleGraph (Fin n)).Adj i j
  simp [pendantCompleteGraph]

/-- $K_{1,n}$ is an induced subgraph of $S^*_n$. -/
theorem starGraph_isIndContained_subdividedStarOneGraph (n : ℕ) :
    optionStarGraph n ⊴ subdividedStarOneGraph n := by
  refine ⟨⟨⟨Option.map (fun i ↦ (i, false)), ?_⟩, fun {u v} ↦ ?_⟩⟩
  · rintro (_ | i) (_ | j) h <;> simp_all
  · rcases u with _ | i <;> rcases v with _ | j
    · change (subdividedStarOneGraph n).Adj none none ↔ (optionStarGraph n).Adj none none
      simp [subdividedStarOneGraph]
    · change (subdividedStarOneGraph n).Adj none (some (j, false)) ↔
        (optionStarGraph n).Adj none (some j)
      simp [subdividedStarOneGraph, optionStarGraph_adj]
    · change (subdividedStarOneGraph n).Adj (some (i, false)) none ↔
        (optionStarGraph n).Adj (some i) none
      simp [subdividedStarOneGraph, optionStarGraph_adj]
    · change (subdividedStarOneGraph n).Adj (some (i, false)) (some (j, false)) ↔
        (optionStarGraph n).Adj (some i) (some j)
      simp [subdividedStarOneGraph, optionStarGraph_adj]

/-- $K_{1,n}$ is an induced subgraph of $\tilde{S}_n$. -/
theorem starGraph_isIndContained_triangleStarGraph (n : ℕ) :
    optionStarGraph n ⊴ triangleStarGraph n := by
  refine ⟨⟨⟨Option.map (fun i ↦ (i, false)), ?_⟩, fun {u v} ↦ ?_⟩⟩
  · rintro (_ | i) (_ | j) h <;> simp_all
  · rcases u with _ | i <;> rcases v with _ | j
    · change (triangleStarGraph n).Adj none none ↔ (optionStarGraph n).Adj none none
      simp [triangleStarGraph]
    · change (triangleStarGraph n).Adj none (some (j, false)) ↔
        (optionStarGraph n).Adj none (some j)
      simp [triangleStarGraph, optionStarGraph_adj]
    · change (triangleStarGraph n).Adj (some (i, false)) none ↔
        (optionStarGraph n).Adj (some i) none
      simp [triangleStarGraph, optionStarGraph_adj]
    · change (triangleStarGraph n).Adj (some (i, false)) (some (j, false)) ↔
        (optionStarGraph n).Adj (some i) (some j)
      simp [triangleStarGraph, optionStarGraph_adj]

/-- $F^{(4)}_n$ is an induced subgraph of $F^{(3)}_n$ for `2 ≤ n`. -/
theorem graphF4_isIndContained_graphF3 {n : ℕ} (hn : 2 ≤ n) :
    graphF4 n ⊴ graphF3 n := by
  let f : FTwoAttachVert n → FNBranchVert n
    | .inl false => .inl ⟨0, by omega⟩
    | .inl true => .inl ⟨1, by omega⟩
    | .inr p => .inr p
  have hinj : Function.Injective f := by
    rintro ((_ | _) | ⟨b₁, i₁⟩) ((_ | _) | ⟨b₂, i₂⟩) h <;> simp_all [f, Fin.ext_iff]
  refine ⟨⟨⟨f, hinj⟩, fun {u v} ↦ ?_⟩⟩
  rcases u with (_ | _) | ⟨b₁, ⟨_ | i₁, hi₁⟩⟩ <;>
    rcases v with (_ | _) | ⟨b₂, ⟨_ | i₂, hi₂⟩⟩ <;> simp [f, graphF4, graphF3]

/-- $P_n$ is an induced subgraph of $F^{(1)}_n$. -/
theorem pathGraph_isIndContained_graphF1 (n : ℕ) : pathGraph n ⊴ graphF1 n := by
  refine ⟨⟨⟨fun i ↦ .inr (false, i), fun i j h ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · exact (Prod.mk.inj (Sum.inr.inj h)).2
  · change (graphF1 n).Adj (.inr (false, i)) (.inr (false, j)) ↔ (pathGraph n).Adj i j
    simp [graphF1, pathGraph_adj]

/-- $P_n$ is an induced subgraph of $F^{(2)}_n$. -/
theorem pathGraph_isIndContained_graphF2 (n : ℕ) : pathGraph n ⊴ graphF2 n := by
  refine ⟨⟨⟨fun i ↦ some (false, i), fun i j h ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · exact (Prod.mk.inj (Option.some.inj h)).2
  · rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
    · change (graphF2 n).Adj (some (false, ⟨0, hi⟩)) (some (false, ⟨0, hj⟩)) ↔
        (pathGraph n).Adj ⟨0, hi⟩ ⟨0, hj⟩
      simp [graphF2]
    · change (graphF2 n).Adj (some (false, ⟨0, hi⟩)) (some (false, ⟨j + 1, hj⟩)) ↔
        (pathGraph n).Adj ⟨0, hi⟩ ⟨j + 1, hj⟩
      simp [graphF2, pathGraph_adj]
    · change (graphF2 n).Adj (some (false, ⟨i + 1, hi⟩)) (some (false, ⟨0, hj⟩)) ↔
        (pathGraph n).Adj ⟨i + 1, hi⟩ ⟨0, hj⟩
      simp [graphF2, pathGraph_adj]
    · change (graphF2 n).Adj (some (false, ⟨i + 1, hi⟩)) (some (false, ⟨j + 1, hj⟩)) ↔
        (pathGraph n).Adj ⟨i + 1, hi⟩ ⟨j + 1, hj⟩
      simp [graphF2, pathGraph_adj]

/-- $P_n$ is an induced subgraph of $F^{(3)}_n$. -/
theorem pathGraph_isIndContained_graphF3 (n : ℕ) : pathGraph n ⊴ graphF3 n := by
  refine ⟨⟨⟨fun i ↦ .inr (false, i), fun i j h ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · exact (Prod.mk.inj (Sum.inr.inj h)).2
  · change (graphF3 n).Adj (.inr (false, i)) (.inr (false, j)) ↔ (pathGraph n).Adj i j
    simp [graphF3, pathGraph_adj]

/-- $P_n$ is an induced subgraph of $F^{(4)}_n$. -/
theorem pathGraph_isIndContained_graphF4 (n : ℕ) : pathGraph n ⊴ graphF4 n := by
  refine ⟨⟨⟨fun i ↦ .inr (false, i), fun i j h ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · exact (Prod.mk.inj (Sum.inr.inj h)).2
  · change (graphF4 n).Adj (.inr (false, i)) (.inr (false, j)) ↔ (pathGraph n).Adj i j
    simp [graphF4, pathGraph_adj]

/-- $P_n$ is an induced subgraph of $F^{(5)}_n$. -/
theorem pathGraph_isIndContained_graphF5 (n : ℕ) : pathGraph n ⊴ graphF5 n := by
  refine ⟨⟨⟨fun i ↦ .inr (false, i), fun i j h ↦ ?_⟩, fun {i j} ↦ ?_⟩⟩
  · exact (Prod.mk.inj (Sum.inr.inj h)).2
  · change (graphF5 n).Adj (.inr (false, i)) (.inr (false, j)) ↔ (pathGraph n).Adj i j
    simp [graphF5, pathGraph_adj]

/-- Monotonicity of `pendantCompleteGraph` in `n`. -/
theorem pendantCompleteGraph_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    pendantCompleteGraph m ⊴ pendantCompleteGraph n := by
  refine ⟨⟨⟨fun p ↦ (Fin.castLE hmn p.1, p.2), fun a b h ↦ ?_⟩, fun {a b} ↦ ?_⟩⟩
  · exact Prod.ext (Fin.castLE_injective hmn (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · change (pendantCompleteGraph n).Adj (Fin.castLE hmn a.1, a.2) (Fin.castLE hmn b.1, b.2) ↔
      (pendantCompleteGraph m).Adj a b
    simp [pendantCompleteGraph, Fin.ext_iff]

/-- Monotonicity of `subdividedStarOneGraph` in `n`. -/
theorem subdividedStarOneGraph_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    subdividedStarOneGraph m ⊴ subdividedStarOneGraph n := by
  refine ⟨⟨⟨Option.map (fun p ↦ (Fin.castLE hmn p.1, p.2)), ?_⟩, fun {u v} ↦ ?_⟩⟩
  · rintro (_ | ⟨i, bi⟩) (_ | ⟨j, bj⟩) h <;> simp_all [Fin.ext_iff]
  · rcases u with _ | ⟨i, bi⟩ <;> rcases v with _ | ⟨j, bj⟩
    · simp [subdividedStarOneGraph]
    · change (subdividedStarOneGraph n).Adj none (some (Fin.castLE hmn j, bj)) ↔
        (subdividedStarOneGraph m).Adj none (some (j, bj))
      cases bj <;> simp [subdividedStarOneGraph]
    · change (subdividedStarOneGraph n).Adj (some (Fin.castLE hmn i, bi)) none ↔
        (subdividedStarOneGraph m).Adj (some (i, bi)) none
      cases bi <;> simp [subdividedStarOneGraph]
    · change (subdividedStarOneGraph n).Adj (some (Fin.castLE hmn i, bi))
          (some (Fin.castLE hmn j, bj)) ↔
        (subdividedStarOneGraph m).Adj (some (i, bi)) (some (j, bj))
      cases bi <;> cases bj <;> simp [subdividedStarOneGraph, Fin.ext_iff]

/-- Monotonicity of `triangleStarGraph` in `n`. -/
theorem triangleStarGraph_isIndContained_of_le {m n : ℕ} (hmn : m ≤ n) :
    triangleStarGraph m ⊴ triangleStarGraph n := by
  refine ⟨⟨⟨Option.map (fun p ↦ (Fin.castLE hmn p.1, p.2)), ?_⟩, fun {u v} ↦ ?_⟩⟩
  · rintro (_ | ⟨i, bi⟩) (_ | ⟨j, bj⟩) h <;> simp_all [Fin.ext_iff]
  · rcases u with _ | ⟨i, bi⟩ <;> rcases v with _ | ⟨j, bj⟩
    · simp [triangleStarGraph]
    · change (triangleStarGraph n).Adj none (some (Fin.castLE hmn j, bj)) ↔
        (triangleStarGraph m).Adj none (some (j, bj))
      simp [triangleStarGraph]
    · change (triangleStarGraph n).Adj (some (Fin.castLE hmn i, bi)) none ↔
        (triangleStarGraph m).Adj (some (i, bi)) none
      simp [triangleStarGraph]
    · change (triangleStarGraph n).Adj (some (Fin.castLE hmn i, bi))
          (some (Fin.castLE hmn j, bj)) ↔
        (triangleStarGraph m).Adj (some (i, bi)) (some (j, bj))
      cases bi <;> cases bj <;> simp [triangleStarGraph, Fin.ext_iff]

end ForbiddenGraphs

end Papers.arxiv_2205_14466
