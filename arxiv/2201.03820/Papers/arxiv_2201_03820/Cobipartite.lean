module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03820.Defs

/-!
# Eternal Vertex Cover on Co-Bipartite Graphs (Section 4)

This module formalizes the complete structural characterization of the eternal vertex cover number
`evc(G)` on finite co-bipartite graphs from Section 4 of `arXiv:2201.03820`:

* `IsNormalizedCobipartition` and `exists_isNormalizedCobipartition`: every finite co-bipartite
  graph admits a clique bipartition `(A, B)` with `|A| ≤ |B|` and no global vertices in `A`.
* `claim_vc_cobipartite` (Claim `vc`, `main.tex:1916`): for `|A| ≥ 1`, `mvc(G) = p + q - 2` and
  `p + q - 2 ≤ evc(G) ≤ p + q - 1`.
* `lemma_cobipartite_p_eq_zero` (Lemma `p=0`, `main.tex:3225`): for `p = 0`, `evc = mvc = q - 1`.
* `lemma_cobipartite_p_eq_one` (Lemma `p=1`, `main.tex:3231`): for `p = 1`, `evc = mvc` iff `a₁`
  has no neighbors in `B`.
* `lemma_cobipartite_p_eq_two_q_eq_two` (Lemma `p=q=2`, `main.tex:3242`): for `p = q = 2`,
  `evc = mvc = 2` iff there are no cross-edges or the cross-edges form a matching of size `2`.
* `lemma_cobipartite_p_eq_two_q_gt_two` (Lemma `p=2q>2`, `main.tex:3437`): for `p = 2 < q`,
  `evc ≠ mvc` iff exactly one vertex of `A` has a neighbor in `B` or `B` has a unique non-global
  vertex.
* `lemma_cobipartite_big` (Lemma `big`, `main.tex:1972`): for `3 ≤ p ≤ q`, `evc ≠ mvc` iff `B`
  has a unique non-global vertex.
* `evc_cobipartite_eq`: unified closed-form formula for `evc(G)` used to establish Theorem 2 in
  `CobipartitePolyTime.lean`.
-/

namespace Papers.arxiv_2201_03820

public section

variable {V : Type*}

/-- A normalized clique bipartition `(A, B)` of a finite co-bipartite graph `G` (`arXiv:2201.03820`,
Section 4, line 1912): `A` and `B` partition `V` into two cliques with `|A| ≤ |B|` and no global
vertex in `A` (every `a ∈ A` has at least one non-neighbor in `B`). -/
def IsNormalizedCobipartition (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧
    A.card ≤ B.card ∧ ∀ a ∈ A, ∃ b ∈ B, ¬G.Adj a b

/-- Unpacking characterization of `IsNormalizedCobipartition`. -/
theorem isNormalizedCobipartition_iff {G : SimpleGraph V} {A B : Finset V} :
    IsNormalizedCobipartition G A B ↔
      Disjoint A B ∧ (∀ v : V, v ∈ A ∨ v ∈ B) ∧ G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧
        A.card ≤ B.card ∧ ∀ a ∈ A, ∃ b ∈ B, ¬G.Adj a b :=
  Iff.rfl

/-- Every finite co-bipartite graph admits a normalized clique bipartition `(A, B)`. -/
theorem exists_isNormalizedCobipartition [Finite V] {G : SimpleGraph V} (h : IsCobipartite G) :
    ∃ A B : Finset V, IsNormalizedCobipartition G A B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨A0, B0, hdisj0, hunion0, hA0, hB0⟩ := isCobipartite_iff_exists_cliques.1 h
  let A1 : Finset V := A0.toFinset
  let B1 : Finset V := B0.toFinset
  have hdisj1 : Disjoint A1 B1 := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Set.disjoint_left.1 hdisj0 (Set.mem_toFinset.1 hvA) (Set.mem_toFinset.1 hvB)
  have hunion1 : ∀ v : V, v ∈ A1 ∨ v ∈ B1 := fun v => by
    have hv : v ∈ A0 ∪ B0 := hunion0 ▸ Set.mem_univ v
    rcases hv with hv | hv
    · exact Or.inl (Set.mem_toFinset.2 hv)
    · exact Or.inr (Set.mem_toFinset.2 hv)
  have hA1 : G.IsClique (A1 : Set V) := fun a ha b hb hab =>
    hA0 (Set.mem_toFinset.1 ha) (Set.mem_toFinset.1 hb) hab
  have hB1 : G.IsClique (B1 : Set V) := fun a ha b hb hab =>
    hB0 (Set.mem_toFinset.1 ha) (Set.mem_toFinset.1 hb) hab
  have hordered : ∃ A2 B2 : Finset V, Disjoint A2 B2 ∧ (∀ v : V, v ∈ A2 ∨ v ∈ B2) ∧
      G.IsClique (A2 : Set V) ∧ G.IsClique (B2 : Set V) ∧ A2.card ≤ B2.card := by
    by_cases hle : A1.card ≤ B1.card
    · exact ⟨A1, B1, hdisj1, hunion1, hA1, hB1, hle⟩
    · exact ⟨B1, A1, hdisj1.symm, fun v => (hunion1 v).symm, hB1, hA1, by omega⟩
  obtain ⟨A2, B2, hdisj2, hunion2, hA2, hB2, hle2⟩ := hordered
  let A : Finset V := A2.filter fun a => ∃ b ∈ B2, ¬G.Adj a b
  let Ag : Finset V := A2.filter fun a => ∀ b ∈ B2, G.Adj a b
  let B : Finset V := B2 ∪ Ag
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨hvA2, b, hbB2, hnot⟩ := Finset.mem_filter.1 hvA
    rcases Finset.mem_union.1 hvB with hvB2 | hvAg
    · exact Finset.disjoint_left.1 hdisj2 hvA2 hvB2
    · exact hnot ((Finset.mem_filter.1 hvAg).2 b hbB2)
  · intro v
    rcases hunion2 v with hvA2 | hvB2
    · by_cases hng : ∃ b ∈ B2, ¬G.Adj v b
      · exact Or.inl (Finset.mem_filter.2 ⟨hvA2, hng⟩)
      · push Not at hng
        exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvA2, hng⟩))
    · exact Or.inr (Finset.mem_union_left _ hvB2)
  · intro a ha b hb hab
    exact hA2 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1 hab
  · intro a ha b hb hab
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with haB2 | haAg <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hbB2 | hbAg
    · exact hB2 haB2 hbB2 hab
    · exact ((Finset.mem_filter.1 hbAg).2 a haB2).symm
    · exact (Finset.mem_filter.1 haAg).2 b hbB2
    · exact hA2 (Finset.mem_filter.1 haAg).1 (Finset.mem_filter.1 hbAg).1 hab
  · calc A.card ≤ A2.card := Finset.card_filter_le _ _
      _ ≤ B2.card := hle2
      _ ≤ B.card := Finset.card_le_card Finset.subset_union_left
  · intro a ha
    obtain ⟨-, b, hbB2, hnot⟩ := Finset.mem_filter.1 ha
    exact ⟨b, Finset.mem_union_left _ hbB2, hnot⟩

section BasicCobipartiteFacts

private theorem clique_inter_card_ge [DecidableEq V] {G : SimpleGraph V} {C S : Finset V}
    (hC : G.IsClique (C : Set V)) (hS : G.IsVertexCover (S : Set V)) :
    C.card - 1 ≤ (S ∩ C).card := by
  have hsub : (C \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hxC : x ∈ C := (Finset.mem_sdiff.1 hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hx).2
    have hyC : y ∈ C := (Finset.mem_sdiff.1 hy).1
    have hyS : y ∉ S := (Finset.mem_sdiff.1 hy).2
    rcases hS (hC hxC hyC hxy) with hx' | hy'
    · exact hxS hx'
    · exact hyS hy'
  have hsum : (S ∩ C).card + (C \ S).card = C.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff C S
  omega

/-- The candidate vertex cover `S_{a,b} = (A \ {a}) ∪ (B \ {b})` of size `|A| + |B| - 2`. -/
private def covSet [DecidableEq V] (A B : Finset V) (a b : V) : Finset V :=
  A.erase a ∪ B.erase b

private theorem mem_covSet [DecidableEq V] {A B : Finset V} {a b x : V} :
    x ∈ covSet A B a b ↔ (x ≠ a ∧ x ∈ A) ∨ (x ≠ b ∧ x ∈ B) := by
  simp [covSet, Finset.mem_union, Finset.mem_erase]

private theorem notMem_covSet_of_partition [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B)
    {a b x : V} (ha : a ∈ A) (hb : b ∈ B) :
    x ∉ covSet A B a b ↔ x = a ∨ x = b := by
  rw [mem_covSet]
  constructor
  · intro h
    push Not at h
    rcases hunion x with hxA | hxB
    · left; by_contra hxa; exact h.1 hxa hxA
    · right; by_contra hxb; exact h.2 hxb hxB
  · rintro (rfl | rfl) h
    · rcases h with ⟨hne, -⟩ | ⟨-, haB⟩
      · exact hne rfl
      · exact Finset.disjoint_left.1 hdisj ha haB
    · rcases h with ⟨-, hbA⟩ | ⟨hne, -⟩
      · exact Finset.disjoint_right.1 hdisj hb hbA
      · exact hne rfl

private theorem card_covSet [DecidableEq V] {A B : Finset V} (hdisj : Disjoint A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (covSet A B a b).card = A.card + B.card - 2 := by
  have hdisj' : Disjoint (A.erase a) (B.erase b) :=
    hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  rw [covSet, Finset.card_union_of_disjoint hdisj', Finset.card_erase_of_mem ha,
    Finset.card_erase_of_mem hb]
  have hApos : 1 ≤ A.card := Finset.card_pos.2 ⟨a, ha⟩
  have hBpos : 1 ≤ B.card := Finset.card_pos.2 ⟨b, hb⟩
  omega

private theorem covSet_isVertexCover [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hnot : ¬G.Adj a b) :
    G.IsVertexCover (covSet A B a b : Set V) := by
  intro u v huv
  by_contra h
  push Not at h
  have hu : u = a ∨ u = b :=
    (notMem_covSet_of_partition hdisj hunion ha hb).1 (by simpa [Finset.mem_coe] using h.1)
  have hv : v = a ∨ v = b :=
    (notMem_covSet_of_partition hdisj hunion ha hb).1 (by simpa [Finset.mem_coe] using h.2)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv.ne rfl
  · exact hnot huv
  · exact hnot huv.symm
  · exact huv.ne rfl

private theorem insert_erase_covSet_left [DecidableEq V] {A B : Finset V} (hdisj : Disjoint A B)
    {a a' b : V} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a' ≠ a) :
    insert a ((covSet A B a b).erase a') = covSet A B a' b := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, mem_covSet]
  constructor
  · rintro (rfl | ⟨hza', ⟨-, hzA⟩ | ⟨hzb, hzB⟩⟩)
    · exact Or.inl ⟨hne.symm, ha⟩
    · exact Or.inl ⟨hza', hzA⟩
    · exact Or.inr ⟨hzb, hzB⟩
  · rintro (⟨hza', hzA⟩ | ⟨hzb, hzB⟩)
    · by_cases hza : z = a
      · exact Or.inl hza
      · exact Or.inr ⟨hza', Or.inl ⟨hza, hzA⟩⟩
    · have hza' : z ≠ a' := fun h => Finset.disjoint_left.1 hdisj (h ▸ ha') hzB
      exact Or.inr ⟨hza', Or.inr ⟨hzb, hzB⟩⟩

private theorem insert_erase_covSet_right [DecidableEq V] {A B : Finset V} (hdisj : Disjoint A B)
    {a b b' : V} (hb : b ∈ B) (hb' : b' ∈ B) (hne : b' ≠ b) :
    insert b ((covSet A B a b).erase b') = covSet A B a b' := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, mem_covSet]
  constructor
  · rintro (rfl | ⟨hzb', ⟨hza, hzA⟩ | ⟨-, hzB⟩⟩)
    · exact Or.inr ⟨hne.symm, hb⟩
    · exact Or.inl ⟨hza, hzA⟩
    · exact Or.inr ⟨hzb', hzB⟩
  · rintro (⟨hza, hzA⟩ | ⟨hzb', hzB⟩)
    · have hzb' : z ≠ b' := fun h => Finset.disjoint_right.1 hdisj (h ▸ hb') hzA
      exact Or.inr ⟨hzb', Or.inl ⟨hza, hzA⟩⟩
    · by_cases hzb : z = b
      · exact Or.inl hzb
      · exact Or.inr ⟨hzb', Or.inr ⟨hzb, hzB⟩⟩

private theorem insert_insert_erase_erase_covSet [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) {a a' b b' : V} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hna : a' ≠ a) (hnb : b' ≠ b) :
    insert a (insert b (((covSet A B a b).erase a').erase b')) = covSet A B a' b' := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, mem_covSet]
  constructor
  · rintro (rfl | rfl | ⟨hzb', hza', ⟨-, hzA⟩ | ⟨-, hzB⟩⟩)
    · exact Or.inl ⟨hna.symm, ha⟩
    · exact Or.inr ⟨hnb.symm, hb⟩
    · exact Or.inl ⟨hza', hzA⟩
    · exact Or.inr ⟨hzb', hzB⟩
  · rintro (⟨hza', hzA⟩ | ⟨hzb', hzB⟩)
    · by_cases hza : z = a
      · exact Or.inl hza
      · have hzb' : z ≠ b' := fun h => Finset.disjoint_left.1 hdisj hzA (h ▸ hb')
        exact Or.inr (Or.inr ⟨hzb', hza', Or.inl ⟨hza, hzA⟩⟩)
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have hza' : z ≠ a' := fun h => Finset.disjoint_right.1 hdisj hzB (h ▸ ha')
        exact Or.inr (Or.inr ⟨hzb', hza', Or.inr ⟨hzb, hzB⟩⟩)

private theorem natCard_eq_add [Finite V] {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B) :
    Nat.card V = A.card + B.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have huniv : A ∪ B = Finset.univ := by
    ext v; simp [Finset.mem_union, hunion v]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]

private theorem vc_eq_covSet_of_card_le [DecidableEq V] {G : SimpleGraph V} {A B S : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 1 ≤ A.card)
    (hS : G.IsVertexCover (S : Set V)) (hcard : S.card ≤ A.card + B.card - 2) :
    ∃ a ∈ A, ∃ b ∈ B, ¬G.Adj a b ∧ S = covSet A B a b := by
  obtain ⟨hdisj, hunion, hA, hB, hle, -⟩ := h
  have hq : 1 ≤ B.card := hp.trans hle
  have hSA : A.card - 1 ≤ (S ∩ A).card := clique_inter_card_ge hA hS
  have hSB : B.card - 1 ≤ (S ∩ B).card := clique_inter_card_ge hB hS
  have hpartS : S = (S ∩ A) ∪ (S ∩ B) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv; rcases hunion v with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
    · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
  have hdisjS : Disjoint (S ∩ A) (S ∩ B) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsumS : S.card = (S ∩ A).card + (S ∩ B).card := by
    calc S.card = ((S ∩ A) ∪ (S ∩ B)).card := congrArg Finset.card hpartS
      _ = (S ∩ A).card + (S ∩ B).card := Finset.card_union_of_disjoint hdisjS
  have hSA_eq : (S ∩ A).card = A.card - 1 := by omega
  have hSB_eq : (S ∩ B).card = B.card - 1 := by omega
  have hAdiff_card : (A \ S).card = 1 := by
    have := Finset.card_inter_add_card_sdiff A S
    rw [Finset.inter_comm] at this
    omega
  have hBdiff_card : (B \ S).card = 1 := by
    have := Finset.card_inter_add_card_sdiff B S
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hAdiff_card
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.1 hBdiff_card
  have ha_mem : a ∈ A \ S := ha_eq.symm ▸ Finset.mem_singleton_self a
  have hb_mem : b ∈ B \ S := hb_eq.symm ▸ Finset.mem_singleton_self b
  have haA : a ∈ A := (Finset.mem_sdiff.1 ha_mem).1
  have haS : a ∉ S := (Finset.mem_sdiff.1 ha_mem).2
  have hbB : b ∈ B := (Finset.mem_sdiff.1 hb_mem).1
  have hbS : b ∉ S := (Finset.mem_sdiff.1 hb_mem).2
  have hnot : ¬G.Adj a b := fun hadj => by
    rcases hS hadj with h1 | h2
    · exact haS h1
    · exact hbS h2
  refine ⟨a, haA, b, hbB, hnot, ?_⟩
  ext v
  rw [mem_covSet]
  constructor
  · intro hvS
    rcases hunion v with hvA | hvB
    · exact Or.inl ⟨fun h => haS (h ▸ hvS), hvA⟩
    · exact Or.inr ⟨fun h => hbS (h ▸ hvS), hvB⟩
  · rintro (⟨hva, hvA⟩ | ⟨hvb, hvB⟩)
    · by_contra hvS
      have hv_in : v ∈ A \ S := Finset.mem_sdiff.2 ⟨hvA, hvS⟩
      rw [ha_eq, Finset.mem_singleton] at hv_in
      exact hva hv_in
    · by_contra hvS
      have hv_in : v ∈ B \ S := Finset.mem_sdiff.2 ⟨hvB, hvS⟩
      rw [hb_eq, Finset.mem_singleton] at hv_in
      exact hvb hv_in

/-- **Claim `vc` (`arXiv:2201.03820`, Section 4, `main.tex:1916–1924`)**: for any finite
co-bipartite graph with normalized bipartition `(A, B)` and `|A| ≥ 1`, we have
`mvc(G) = |A| + |B| - 2` and `|A| + |B| - 2 ≤ evc(G) ≤ |A| + |B| - 1`. -/
theorem claim_vc_cobipartite [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 1 ≤ A.card) :
    mvc G = A.card + B.card - 2 ∧
    A.card + B.card - 2 ≤ evc G ∧
    evc G ≤ A.card + B.card - 1 := by
  classical
  obtain ⟨hdisj, hunion, hA, hB, hle, hngA⟩ := h
  have hq : 1 ≤ B.card := hp.trans hle
  obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀B, hnot₀⟩ := hngA a₀ ha₀A
  have hmvc_le : mvc G ≤ A.card + B.card - 2 :=
    mvc_le_iff.2 ⟨covSet A B a₀ b₀, covSet_isVertexCover hdisj hunion ha₀A hb₀B hnot₀,
      (card_covSet hdisj ha₀A hb₀B).le⟩
  have hmvc_ge : A.card + B.card - 2 ≤ mvc G := by
    obtain ⟨S, hS, hScard⟩ := exists_vertexCover_card_eq_mvc G
    have hSA := clique_inter_card_ge hA hS
    have hSB := clique_inter_card_ge hB hS
    have hsub : (S ∩ A) ∪ (S ∩ B) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hdisjS : Disjoint (S ∩ A) (S ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hleS : (S ∩ A).card + (S ∩ B).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      exact Finset.card_le_card hsub
    omega
  have hmvc_eq : mvc G = A.card + B.card - 2 := le_antisymm hmvc_le hmvc_ge
  have hevc_ge : A.card + B.card - 2 ≤ evc G := hmvc_eq ▸ mvc_le_evc G
  have hne : Nonempty V := ⟨a₀⟩
  have hevc_le : evc G ≤ A.card + B.card - 1 := by
    rw [← natCard_eq_add hdisj hunion]
    exact evc_le_card_sub_one G
  exact ⟨hmvc_eq, hevc_ge, hevc_le⟩

end BasicCobipartiteFacts

section GuardMovePrimitives

private theorem cobip_move_chain2 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x₂ x₁ y : V} (hx₂ : x₂ ∈ S) (hx₁ : x₁ ∈ S) (h12 : x₂ ≠ x₁) (hy : y ∉ S)
    (h21 : G.Adj x₂ x₁) (h1y : G.Adj x₁ y) :
    IsGuardMove G S (insert y (S.erase x₂)) x₁ y :=
  isGuardMove_chain2 hx₂ hx₁ h12 hy h21 h1y

private theorem cobip_move_chain3 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x₃ x₂ x₁ y : V} (hx₃ : x₃ ∈ S) (hx₂ : x₂ ∈ S) (hx₁ : x₁ ∈ S)
    (h32 : x₃ ≠ x₂) (h31 : x₃ ≠ x₁) (h21 : x₂ ≠ x₁) (hy : y ∉ S)
    (e32 : G.Adj x₃ x₂) (e21 : G.Adj x₂ x₁) (e1y : G.Adj x₁ y) :
    IsGuardMove G S (insert y (S.erase x₃)) x₁ y :=
  isGuardMove_chain3 hx₃ hx₂ hx₁ h32 h31 h21 hy e32 e21 e1y

private theorem cobip_move_two_disj [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (h12 : x₁ ≠ x₂)
    (hy₁ : y₁ ∉ S) (hy₂ : y₂ ∉ S) (hy12 : y₁ ≠ y₂)
    (e1 : G.Adj x₁ y₁) (e2 : G.Adj x₂ y₂) :
    IsGuardMove G S (insert y₁ (insert y₂ ((S.erase x₁).erase x₂))) x₁ y₁ :=
  isGuardMove_two_disj hx₁ hx₂ h12 hy12 hy₁ hy₂ e1 e2

private theorem cobip_move_chain2_single [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {x₂ x₁ x₃ y₁ y₂ : V} (hx₂ : x₂ ∈ S) (hx₁ : x₁ ∈ S) (hx₃ : x₃ ∈ S)
    (h21 : x₂ ≠ x₁) (h23 : x₂ ≠ x₃) (h13 : x₁ ≠ x₃)
    (hy₁ : y₁ ∉ S) (hy₂ : y₂ ∉ S) (hy12 : y₁ ≠ y₂)
    (e21 : G.Adj x₂ x₁) (e1y : G.Adj x₁ y₁) (e3y : G.Adj x₃ y₂) :
    IsGuardMove G S (insert y₁ (insert y₂ ((S.erase x₂).erase x₃))) x₁ y₁ ∧
    IsGuardMove G S (insert y₁ (insert y₂ ((S.erase x₂).erase x₃))) x₃ y₂ := by
  let g : V → V := fun z =>
    if z = x₂ then x₁ else if z = x₁ then y₁ else if z = x₃ then y₂ else z
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have ha' : a ∈ S := Finset.mem_coe.1 ha
    have hb' : b ∈ S := Finset.mem_coe.1 hb
    simp only [g] at hab; grind
  have himg : S.image g = insert y₁ (insert y₂ ((S.erase x₂).erase x₃)) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, g]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, haS, rfl⟩
      split_ifs with h2 h1 h3
      · exact Or.inr (Or.inr ⟨h13, h21.symm, hx₁⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h3, h2, haS⟩)
    · rintro (rfl | rfl | ⟨hz3, hz2, hzS⟩)
      · exact ⟨x₁, hx₁, by simp [h21.symm]⟩
      · exact ⟨x₃, hx₃, by simp [h23.symm, h13.symm]⟩
      · by_cases hz1 : z = x₁
        · subst hz1; exact ⟨x₂, hx₂, by simp⟩
        · exact ⟨z, hzS, by simp [hz2, hz1, hz3]⟩
  have hmv : ∀ a ∈ S, g a = a ∨ G.Adj a (g a) := by
    intro a _
    simp only [g]
    split_ifs with h2 h1 h3
    · subst h2; exact Or.inr e21
    · subst h1; exact Or.inr e1y
    · subst h3; exact Or.inr e3y
    · exact Or.inl rfl
  exact ⟨isGuardMove_of_fn g hinj himg hmv ⟨x₁, hx₁, Or.inl ⟨rfl, by simp [g, h21.symm]⟩⟩,
    isGuardMove_of_fn g hinj himg hmv ⟨x₃, hx₃, Or.inl ⟨rfl, by simp [g, h23.symm, h13.symm]⟩⟩⟩

end GuardMovePrimitives

section LowerBounds

/-- Universal lower bound (`main.tex:2241, 3428, 3684`): whenever `1 ≤ |A|`, `2 ≤ |B|`, and `B`
contains a unique non-global vertex, `|A| + |B| - 2` guards do not suffice. -/
private theorem not_hasEVC_of_unique_nonGlobal_B {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 1 ≤ A.card) (hq : 2 ≤ B.card)
    (huniq : ∃! b, b ∈ B ∧ ∃ a ∈ A, ¬G.Adj a b) :
    ¬HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  obtain ⟨b₁, ⟨hb₁B, -⟩, hb₁_uniq⟩ := huniq
  intro hEVC
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 hEVC
  have hno_b₁ : ∀ S ∈ F, b₁ ∉ S := by
    intro S hSF
    obtain ⟨a, haA, b, hbB, hnot, rfl⟩ :=
      vc_eq_covSet_of_card_le h hp (hF.isVertexCover hSF) (hF.card_le hSF)
    have hbe : b = b₁ := hb₁_uniq b ⟨hbB, a, haA, hnot⟩
    subst hbe
    exact (notMem_covSet_of_partition h.1 h.2.1 haA hbB).2 (Or.inr rfl)
  obtain ⟨S₀, hS₀F⟩ := hF.nonempty
  obtain ⟨b₂, hb₂B, hb₂ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b₁
  have hadj : G.Adj b₂ b₁ := h.2.2.2.1 hb₂B hb₁B hb₂ne
  obtain ⟨S₁, hS₁F, hmv⟩ := hF.defend hS₀F hadj
  exact hno_b₁ S₁ hS₁F (hmv.dest_mem_of_notMem (hno_b₁ S₀ hS₀F))

/-- Helper: if `S₀ = covSet A B a₁ b` where `a₁ ∈ A` has neighbor `b₁ ∈ B` and EVERY vertex in
`A.erase a₁` has no neighbor in `B`, then attacking `(b₁, a₁)` cannot be defended by any vertex
cover `S₁` of `G`. -/
private theorem no_defend_unique_active_step [DecidableEq V] {G : SimpleGraph V}
    {A B S₀ S₁ : Finset V}
    (h : IsNormalizedCobipartition G A B) {a₁ b b₁ : V}
    (ha₁A : a₁ ∈ A) (hbB : b ∈ B) (hb₁B : b₁ ∈ B) (hnot : ¬G.Adj a₁ b) (hadj : G.Adj b₁ a₁)
    (hother : ∀ a ∈ A, a ≠ a₁ → ∀ y ∈ B, ¬G.Adj a y)
    (hS₀ : S₀ = covSet A B a₁ b) (hS₁_vc : G.IsVertexCover (S₁ : Set V))
    (hmv : IsGuardMove G S₀ S₁ b₁ a₁) : False := by
  obtain ⟨hdisj, -, -, hB, -, -⟩ := h
  have hb₁ne : b₁ ≠ b := fun heq => hnot (heq ▸ hadj.symm)
  have hb₁S₀ : b₁ ∈ S₀ := by
    rw [hS₀, mem_covSet]; exact Or.inr ⟨hb₁ne, hb₁B⟩
  have ha₁S₀ : a₁ ∉ S₀ := by
    rw [hS₀, mem_covSet]
    rintro (⟨hne, -⟩ | ⟨-, ha₁B⟩)
    · exact hne rfl
    · exact Finset.disjoint_left.1 hdisj ha₁A ha₁B
  obtain ⟨f, hfmove, x, hx⟩ := isGuardMove_iff.1 hmv
  have hxb₁ : (x : V) = b₁ ∧ (f x : V) = a₁ := by
    rcases hx with h1 | ⟨hxa₁, -⟩
    · exact h1
    · exact absurd (hxa₁ ▸ x.2) ha₁S₀
  have hBsub : S₁ ∩ B ⊆ ((B.erase b).erase b₁).image
      (fun v => if hv : v ∈ S₀ then (f ⟨v, hv⟩ : V) else v) := by
    intro y hy
    obtain ⟨hyS₁, hyB⟩ := Finset.mem_inter.1 hy
    let z : S₀ := f.symm ⟨y, hyS₁⟩
    have hfz : (f z : V) = y := congrArg Subtype.val (f.apply_symm_apply ⟨y, hyS₁⟩)
    have hz_mem : (z : V) ∈ (B.erase b).erase b₁ := by
      have hzS₀ : (z : V) ∈ covSet A B a₁ b := hS₀ ▸ z.2
      rcases mem_covSet.1 hzS₀ with ⟨hza₁, hzA⟩ | ⟨hzb, hzB⟩
      · exfalso
        rcases hfmove z with hstay | hstep
        · exact Finset.disjoint_left.1 hdisj hzA ((hstay.symm.trans hfz) ▸ hyB)
        · exact hother z hzA hza₁ y hyB (hfz ▸ hstep)
      · refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hzb, hzB⟩⟩
        intro hzb₁
        have hzx : z = x := Subtype.ext (hzb₁.trans hxb₁.1.symm)
        have hy_eq : y = a₁ := hfz.symm.trans (congrArg (fun t => (f t : V)) hzx |>.trans hxb₁.2)
        exact Finset.disjoint_left.1 hdisj ha₁A (hy_eq ▸ hyB)
    exact Finset.mem_image.2 ⟨z.1, hz_mem, by simp [z.2, hfz]⟩
  have hcard_le : (S₁ ∩ B).card ≤ B.card - 2 := by
    calc (S₁ ∩ B).card
        ≤ (((B.erase b).erase b₁).image
            (fun v => if hv : v ∈ S₀ then (f ⟨v, hv⟩ : V) else v)).card :=
          Finset.card_le_card hBsub
      _ ≤ ((B.erase b).erase b₁).card := Finset.card_image_le
      _ = B.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hb₁ne, hb₁B⟩),
            Finset.card_erase_of_mem hbB]
          omega
  have hcard_ge := clique_inter_card_ge hB hS₁_vc
  have hB2 : 2 ≤ B.card := by
    have : ({b, b₁} : Finset V) ⊆ B := by
      intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hbB
      · exact (Finset.mem_singleton.1 hw') ▸ hb₁B
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb₁ne.symm] at h2
  omega

/-- Universal lower bound for `|A| = 1` or `|A| = 2` (`main.tex:3240, 3432, 3445`): if `1 ≤ |A| ≤ 2`
and a unique vertex of `A` has a neighbor in `B`, then `|A| + |B| - 2` guards do not suffice. -/
private theorem not_hasEVC_of_p_le_two_unique_act_A {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp1 : 1 ≤ A.card) (hp2 : A.card ≤ 2)
    (huniq : ∃! a, a ∈ A ∧ ∃ b ∈ B, G.Adj a b) :
    ¬HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  obtain ⟨a₁, ⟨ha₁A, b₁, hb₁B, ha₁b₁⟩, ha₁_uniq⟩ := huniq
  have hother : ∀ a ∈ A, a ≠ a₁ → ∀ y ∈ B, ¬G.Adj a y := fun a haA hne y hyB hadj =>
    hne (ha₁_uniq a ⟨haA, y, hyB, hadj⟩)
  intro hEVC
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 hEVC
  have hno_a₁ : ∀ S ∈ F, a₁ ∈ S := by
    intro S hSF
    by_contra ha₁S
    obtain ⟨a, haA, b, hbB, hnot, hSeq⟩ :=
      vc_eq_covSet_of_card_le h hp1 (hF.isVertexCover hSF) (hF.card_le hSF)
    have ha_eq : a = a₁ := by
      rcases (notMem_covSet_of_partition h.1 h.2.1 haA hbB).1 (hSeq ▸ ha₁S) with h1 | h2
      · exact h1.symm
      · exact False.elim (Finset.disjoint_left.1 h.1 ha₁A (h2 ▸ hbB))
    subst ha_eq
    obtain ⟨S₁, hS₁F, hmv⟩ := hF.defend hSF ha₁b₁.symm
    exact no_defend_unique_active_step h haA hbB hb₁B hnot ha₁b₁.symm hother hSeq
      (hF.isVertexCover hS₁F) hmv
  obtain ⟨S₀, hS₀F⟩ := hF.nonempty
  obtain ⟨a₂, ha₂A, b₀, hb₀B, hnot₀, hS₀eq⟩ :=
    vc_eq_covSet_of_card_le h hp1 (hF.isVertexCover hS₀F) (hF.card_le hS₀F)
  have ha₂ne : a₂ ≠ a₁ := fun heq =>
    (notMem_covSet_of_partition h.1 h.2.1 ha₂A hb₀B).2 (Or.inl heq.symm) (hS₀eq ▸ hno_a₁ S₀ hS₀F)
  have ha₁a₂ : G.Adj a₁ a₂ := h.2.2.1 ha₁A ha₂A ha₂ne.symm
  obtain ⟨S₁, hS₁F, hmv⟩ := hF.defend hS₀F ha₁a₂
  have ha₁S₁ : a₁ ∈ S₁ := hno_a₁ S₁ hS₁F
  have ha₂S₀ : a₂ ∉ S₀ := hS₀eq ▸ (notMem_covSet_of_partition h.1 h.2.1 ha₂A hb₀B).2 (Or.inl rfl)
  obtain ⟨f, hfmove, x, hx⟩ := isGuardMove_iff.1 hmv
  have hxa₁ : (x : V) = a₁ ∧ (f x : V) = a₂ := by
    rcases hx with h1 | ⟨hxa₂, -⟩
    · exact h1
    · exact absurd (hxa₂ ▸ x.2) ha₂S₀
  let y : S₀ := f.symm ⟨a₁, ha₁S₁⟩
  have hfy : (f y : V) = a₁ := congrArg Subtype.val (f.apply_symm_apply ⟨a₁, ha₁S₁⟩)
  have hyx : y ≠ x := by
    intro heq
    have : a₁ = a₂ := hfy.symm.trans (congrArg (fun t => (f t : V)) heq |>.trans hxa₁.2)
    exact ha₂ne this.symm
  have hya₁ : (y : V) ≠ a₁ := fun heq => hyx (Subtype.ext (heq.trans hxa₁.1.symm))
  have hyB : (y : V) ∈ B.erase b₀ := by
    have hyS₀ : (y : V) ∈ covSet A B a₂ b₀ := hS₀eq ▸ y.2
    rcases mem_covSet.1 hyS₀ with ⟨hya₂, hyA⟩ | ⟨hyb₀, hyB⟩
    · exfalso
      have h3 : ({a₁, a₂, (y : V)} : Finset V) ⊆ A := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw1
        · exact ha₁A
        · rcases Finset.mem_insert.1 hw1 with rfl | hw2
          · exact ha₂A
          · exact (Finset.mem_singleton.1 hw2) ▸ hyA
      have hcard3 := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [ha₂ne.symm, hya₁.symm]),
        Finset.card_insert_of_notMem (by simp [hya₂.symm]), Finset.card_singleton] at hcard3
      omega
    · exact Finset.mem_erase.2 ⟨hyb₀, hyB⟩
  have hBsub : S₁ ∩ B ⊆ ((B.erase b₀).erase (y : V)).image
      (fun v => if hv : v ∈ S₀ then (f ⟨v, hv⟩ : V) else v) := by
    intro w hw
    obtain ⟨hwS₁, hwB⟩ := Finset.mem_inter.1 hw
    let z : S₀ := f.symm ⟨w, hwS₁⟩
    have hfz : (f z : V) = w := congrArg Subtype.val (f.apply_symm_apply ⟨w, hwS₁⟩)
    have hz_mem : (z : V) ∈ (B.erase b₀).erase (y : V) := by
      have hzS₀ : (z : V) ∈ covSet A B a₂ b₀ := hS₀eq ▸ z.2
      rcases mem_covSet.1 hzS₀ with ⟨hza₂, hzA⟩ | ⟨hzb₀, hzB⟩
      · exfalso
        have hza₁ : (z : V) = a₁ := by
          by_contra hne
          have h3 : ({a₁, a₂, (z : V)} : Finset V) ⊆ A := by
            intro t ht
            rcases Finset.mem_insert.1 ht with rfl | ht1
            · exact ha₁A
            · rcases Finset.mem_insert.1 ht1 with rfl | ht2
              · exact ha₂A
              · exact (Finset.mem_singleton.1 ht2) ▸ hzA
          have hcard3 := Finset.card_le_card h3
          rw [Finset.card_insert_of_notMem (by simp [ha₂ne.symm, Ne.symm hne]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hza₂]), Finset.card_singleton] at hcard3
          omega
        have hzx : z = x := Subtype.ext (hza₁.trans hxa₁.1.symm)
        have hwa₂ : w = a₂ := hfz.symm.trans (congrArg (fun t => (f t : V)) hzx |>.trans hxa₁.2)
        exact Finset.disjoint_left.1 h.1 ha₂A (hwa₂ ▸ hwB)
      · refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hzb₀, hzB⟩⟩
        intro hzy
        have hzy' : z = y := Subtype.ext hzy
        have hwa₁ : w = a₁ := hfz.symm.trans (congrArg (fun t => (f t : V)) hzy' |>.trans hfy)
        exact Finset.disjoint_left.1 h.1 ha₁A (hwa₁ ▸ hwB)
    exact Finset.mem_image.2 ⟨z.1, hz_mem, by simp [z.2, hfz]⟩
  have hcard_le : (S₁ ∩ B).card ≤ B.card - 2 := by
    calc (S₁ ∩ B).card
        ≤ (((B.erase b₀).erase (y : V)).image
            (fun v => if hv : v ∈ S₀ then (f ⟨v, hv⟩ : V) else v)).card :=
          Finset.card_le_card hBsub
      _ ≤ ((B.erase b₀).erase (y : V)).card := Finset.card_image_le
      _ = B.card - 2 := by
          rw [Finset.card_erase_of_mem hyB, Finset.card_erase_of_mem hb₀B]
          omega
  have hcard_ge := clique_inter_card_ge h.2.2.2.1 (hF.isVertexCover hS₁F)
  have hB2 : 2 ≤ B.card := by
    have : 2 ≤ A.card := by
      have : ({a₁, a₂} : Finset V) ⊆ A := by
        intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact ha₁A
        · exact (Finset.mem_singleton.1 hw') ▸ ha₂A
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair ha₂ne.symm] at h2
    exact this.trans h.2.2.2.2.1
  omega

end LowerBounds

section UpperBounds

/-- Case A: when there are no edges between `A` and `B`, `evc(G) ≤ |A| + |B| - 2`
(for `1 ≤ |A|`). -/
private theorem hasEVC_no_cross_edges [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 1 ≤ A.card)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  obtain ⟨hdisj, hunion, hA, hB, hle, -⟩ := h
  have hA_top : G.induce (A : Set V) = ⊤ := by
    ext x y
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq]
    exact ⟨fun hadj heq => hadj.ne (congrArg Subtype.val heq),
      fun hne => hA x.2 y.2 (fun heq => hne (Subtype.ext heq))⟩
  have hB_top : G.induce (B : Set V) = ⊤ := by
    ext x y
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq]
    exact ⟨fun hadj heq => hadj.ne (congrArg Subtype.val heq),
      fun hne => hB x.2 y.2 (fun heq => hne (Subtype.ext heq))⟩
  have hevc := evc_le_sum_of_no_cross_edges hdisj hunion hno
  rw [hA_top, hB_top, evc_top, evc_top, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Set.ncard_coe_finset] at hevc
  rw [← evc_le_iff]
  omega

/-- Helper to reduce defending an arbitrary edge `(u, v)` from `S ∈ F` to the asymmetric case
`u ∈ S ∧ v ∉ S` (since `u, v ∈ S` is handled by `isGuardMove_swap`, and `u, v ∉ S` is impossible
for a vertex cover). -/
private theorem defend_of_asym {G : SimpleGraph V} {F : Set (Finset V)} {S : Finset V}
    (hSF : S ∈ F) (hvc : G.IsVertexCover (S : Set V))
    (hasym : ∀ u v, G.Adj u v → u ∈ S → v ∉ S → ∃ S' ∈ F, IsGuardMove G S S' u v)
    {u v : V} (huv : G.Adj u v) : ∃ S' ∈ F, IsGuardMove G S S' u v := by
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · exact ⟨S, hSF, isGuardMove_swap hu hv huv⟩
  · exact hasym u v huv hu hv
  · obtain ⟨S', hS'F, hmv⟩ := hasym v u huv.symm hv hu
    exact ⟨S', hS'F, hmv.symm_edge⟩
  · exfalso
    rcases hvc huv with h1 | h2
    · exact hu h1
    · exact hv h2

/-- Case B1 (`main.tex:1994`): `3 ≤ |A| ≤ |B|` and there is a unique cross-edge `(a₁, b₁)`. -/
private theorem hasEVC_single_edge {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 3 ≤ A.card) {a₁ b₁ : V}
    (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B)
    (honly : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = a₁ ∧ b = b₁) :
    HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  obtain ⟨hdisj, hunion, hA, hB, hle, -⟩ := h
  have hq : 3 ≤ B.card := hp.trans hle
  let F : Set (Finset V) := {S | ∃ a ∈ A, ∃ b ∈ B, a ≠ a₁ ∧ b ≠ b₁ ∧ S = covSet A B a b}
  obtain ⟨a₀, ha₀A, ha₀ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a₁
  obtain ⟨b₀, hb₀B, hb₀ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b₁
  rw [hasEternalVertexCover_iff_exists_family]
  refine ⟨F, isEternalVertexCoverFamily_iff.2
    ⟨⟨covSet A B a₀ b₀, a₀, ha₀A, b₀, hb₀B, ha₀ne, hb₀ne, rfl⟩, ?_, ?_⟩⟩
  · rintro _ ⟨a, haA, b, hbB, -, -, rfl⟩
    exact (card_covSet hdisj haA hbB).le
  · rintro _ ⟨a, haA, b, hbB, hane, hbne, rfl⟩ u v huv
    have hnot : ¬G.Adj a b := fun hadj => hane (honly a haA b hbB hadj).1
    refine defend_of_asym (F := F) ⟨a, haA, b, hbB, hane, hbne, rfl⟩
      (covSet_isVertexCover hdisj hunion haA hbB hnot) ?_ huv
    intro x y hxy hxS hyS
    rcases (notMem_covSet_of_partition hdisj hunion haA hbB).1 hyS with hy_eq | hy_eq
    · subst y
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨hxb, hxB⟩
      · by_cases hxa₁ : x = a₁
        · subst hxa₁
          have hcardA : 1 ≤ ((A.erase a).erase x).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxa, hxA⟩),
              Finset.card_erase_of_mem haA]; omega
          obtain ⟨a', ha'm⟩ := Finset.card_pos.1 hcardA
          have ha'x : a' ≠ x := (Finset.mem_erase.1 ha'm).1
          have ha'a : a' ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 ha'm).2).1
          have ha'A : a' ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 ha'm).2).2
          have ha'S : a' ∈ covSet A B a b := mem_covSet.2 (Or.inl ⟨ha'a, ha'A⟩)
          refine ⟨covSet A B a' b, ⟨a', ha'A, b, hbB, ha'x, hbne, rfl⟩, ?_⟩
          have hmv := cobip_move_chain2 ha'S hxS ha'x hyS (hA ha'A hxA ha'x) hxy
          rwa [insert_erase_covSet_left hdisj haA ha'A ha'a] at hmv
        · refine ⟨covSet A B x b, ⟨x, hxA, b, hbB, hxa₁, hbne, rfl⟩, ?_⟩
          have hmv := isGuardMove_single hxS hyS hxy
          rwa [insert_erase_covSet_left hdisj haA hxA hxa] at hmv
      · exact False.elim (hane (honly a haA x hxB hxy.symm).1)
    · subst y
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨hxb, hxB⟩
      · exact False.elim (hbne (honly x hxA b hbB hxy).2)
      · by_cases hxb₁ : x = b₁
        · subst hxb₁
          have hcardB : 1 ≤ ((B.erase b).erase x).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxb, hxB⟩),
              Finset.card_erase_of_mem hbB]; omega
          obtain ⟨b', hb'm⟩ := Finset.card_pos.1 hcardB
          have hb'x : b' ≠ x := (Finset.mem_erase.1 hb'm).1
          have hb'b : b' ≠ b := (Finset.mem_erase.1 (Finset.mem_erase.1 hb'm).2).1
          have hb'B : b' ∈ B := (Finset.mem_erase.1 (Finset.mem_erase.1 hb'm).2).2
          have hb'S : b' ∈ covSet A B a b := mem_covSet.2 (Or.inr ⟨hb'b, hb'B⟩)
          refine ⟨covSet A B a b', ⟨a, haA, b', hb'B, hane, hb'x, rfl⟩, ?_⟩
          have hmv := cobip_move_chain2 hb'S hxS hb'x hyS (hB hb'B hxB hb'x) hxy
          rwa [insert_erase_covSet_right hdisj hbB hb'B hb'b] at hmv
        · refine ⟨covSet A B a x, ⟨a, haA, x, hxB, hane, hxb₁, rfl⟩, ?_⟩
          have hmv := isGuardMove_single hxS hyS hxy
          rwa [insert_erase_covSet_right hdisj hbB hxB hxb] at hmv

/-- Case B2 / Case C (`main.tex:2768, 2969`): if `3 ≤ |A|`, `1 ≤ |B|`, a unique `a₁ ∈ A` has
neighbors in `B`, and `a₁` has at least two neighbors in `B`, then `evc(G) ≤ |A| + |B| - 2`.
(Applies symmetrically with `A` and `B` swapped.) -/
private theorem hasEVC_star_side {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B) (hA : G.IsClique (A : Set V))
    (hp : 3 ≤ A.card) {a₁ : V} (ha₁A : a₁ ∈ A)
    (honly : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = a₁)
    (hb₀_ex : ∃ b₀ ∈ B, G.Adj a₁ b₀)
    (hdeg : ∀ b ∈ B, ∃ b' ∈ B, b' ≠ b ∧ G.Adj a₁ b') :
    HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  let F : Set (Finset V) := {S | ∃ a ∈ A, ∃ b ∈ B, a ≠ a₁ ∧ S = covSet A B a b}
  obtain ⟨a₀, ha₀A, ha₀ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a₁
  obtain ⟨b₀, hb₀B, -⟩ := hb₀_ex
  rw [hasEternalVertexCover_iff_exists_family]
  refine ⟨F, isEternalVertexCoverFamily_iff.2
    ⟨⟨covSet A B a₀ b₀, a₀, ha₀A, b₀, hb₀B, ha₀ne, rfl⟩, ?_, ?_⟩⟩
  · rintro _ ⟨a, haA, b, hbB, -, rfl⟩
    exact (card_covSet hdisj haA hbB).le
  · rintro _ ⟨a, haA, b, hbB, hane, rfl⟩ u v huv
    have hnot : ¬G.Adj a b := fun hadj => hane (honly a haA b hbB hadj)
    refine defend_of_asym (F := F) ⟨a, haA, b, hbB, hane, rfl⟩
      (covSet_isVertexCover hdisj hunion haA hbB hnot) ?_ huv
    intro x y hxy hxS hyS
    rcases (notMem_covSet_of_partition hdisj hunion haA hbB).1 hyS with hy_eq | hy_eq
    · subst y
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨-, hxB⟩
      · by_cases hxa₁ : x = a₁
        · subst hxa₁
          have hcardA : 1 ≤ ((A.erase a).erase x).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxa, hxA⟩),
              Finset.card_erase_of_mem haA]; omega
          obtain ⟨a', ha'm⟩ := Finset.card_pos.1 hcardA
          have ha'x : a' ≠ x := (Finset.mem_erase.1 ha'm).1
          have ha'a : a' ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 ha'm).2).1
          have ha'A : a' ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 ha'm).2).2
          have ha'S : a' ∈ covSet A B a b := mem_covSet.2 (Or.inl ⟨ha'a, ha'A⟩)
          refine ⟨covSet A B a' b, ⟨a', ha'A, b, hbB, ha'x, rfl⟩, ?_⟩
          have hmv := cobip_move_chain2 ha'S hxS ha'x hyS (hA ha'A hxA ha'x) hxy
          rwa [insert_erase_covSet_left hdisj haA ha'A ha'a] at hmv
        · refine ⟨covSet A B x b, ⟨x, hxA, b, hbB, hxa₁, rfl⟩, ?_⟩
          have hmv := isGuardMove_single hxS hyS hxy
          rwa [insert_erase_covSet_left hdisj haA hxA hxa] at hmv
      · exact False.elim (hane (honly a haA x hxB hxy.symm))
    · subst y
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨hxb, hxB⟩
      · have hxa₁ : x = a₁ := honly x hxA b hbB hxy
        subst hxa₁
        obtain ⟨b', hb'B, hb'ne, hx_b'⟩ := hdeg b hbB
        have hb'S : b' ∈ covSet A B a b := mem_covSet.2 (Or.inr ⟨hb'ne, hb'B⟩)
        have hb'x : b' ≠ x := fun heq => Finset.disjoint_left.1 hdisj hxA (heq ▸ hb'B)
        refine ⟨covSet A B a b', ⟨a, haA, b', hb'B, hane, rfl⟩, ?_⟩
        have hmv := cobip_move_chain2 hb'S hxS hb'x hyS hx_b'.symm hxy
        rwa [insert_erase_covSet_right hdisj hbB hb'B hb'ne] at hmv
      · refine ⟨covSet A B a x, ⟨a, haA, x, hxB, hane, rfl⟩, ?_⟩
        have hmv := isGuardMove_single hxS hyS hxy
        rwa [insert_erase_covSet_right hdisj hbB hxB hxb] at hmv

/-- Master Case D (`main.tex:2514, 2973, 3255, 3453, 3479`): whenever `(A, B)` is normalized,
at least `2` vertices of `A` have neighbors in `B`, at least `2` vertices of `B` have neighbors
in `A`, and at least `2` vertices of `B` are non-global, the family of ALL `S_{a, b}` with
`¬G.Adj a b` is an eternal vertex cover family of size `|A| + |B| - 2`. -/
private theorem hasEVC_general_case {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hAne : A.Nonempty)
    (hAact : ∀ a ∈ A, ∃ a' ∈ A, a' ≠ a ∧ ∃ b ∈ B, G.Adj a' b)
    (hBact : ∀ b ∈ B, ∃ b' ∈ B, b' ≠ b ∧ ∃ a ∈ A, G.Adj a b')
    (hBng : ∀ b ∈ B, ∃ b' ∈ B, b' ≠ b ∧ ∃ a ∈ A, ¬G.Adj a b') :
    HasEternalVertexCover G (A.card + B.card - 2) := by
  classical
  obtain ⟨hdisj, hunion, hA, hB, -, hngA⟩ := h
  let F : Set (Finset V) := {S | ∃ a ∈ A, ∃ b ∈ B, ¬G.Adj a b ∧ S = covSet A B a b}
  obtain ⟨a₀, ha₀A⟩ := hAne
  obtain ⟨b₀, hb₀B, hnot₀⟩ := hngA a₀ ha₀A
  rw [hasEternalVertexCover_iff_exists_family]
  refine ⟨F, isEternalVertexCoverFamily_iff.2
    ⟨⟨covSet A B a₀ b₀, a₀, ha₀A, b₀, hb₀B, hnot₀, rfl⟩, ?_, ?_⟩⟩
  · rintro _ ⟨a, haA, b, hbB, -, rfl⟩
    exact (card_covSet hdisj haA hbB).le
  · rintro _ ⟨a, haA, b, hbB, hnot, rfl⟩ u v huv
    set S := covSet A B a b
    have hab_ne : a ≠ b := fun heq => Finset.disjoint_left.1 hdisj haA (heq ▸ hbB)
    have haS : a ∉ S := (notMem_covSet_of_partition hdisj hunion haA hbB).2 (Or.inl rfl)
    have hbS : b ∉ S := (notMem_covSet_of_partition hdisj hunion haA hbB).2 (Or.inr rfl)
    refine defend_of_asym (F := F) ⟨a, haA, b, hbB, hnot, rfl⟩
      (covSet_isVertexCover hdisj hunion haA hbB hnot) ?_ huv
    intro x y hxy hxS hyS
    rcases (notMem_covSet_of_partition hdisj hunion haA hbB).1 hyS with hy_eq | hy_eq
    · subst y
      -- Attacked edge `(x, a)` incident to `a`
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨hxb, hxB⟩
      · -- Attack Type 1: `x ∈ A \ {a}`, `y = a`
        by_cases hxb_adj : G.Adj x b
        · obtain ⟨b', hb'B, hnot'⟩ := hngA x hxA
          have hb'b : b' ≠ b := fun heq => hnot' (heq ▸ hxb_adj)
          have hb'S : b' ∈ S := mem_covSet.2 (Or.inr ⟨hb'b, hb'B⟩)
          have hxb' : x ≠ b' := fun heq => Finset.disjoint_left.1 hdisj hxA (heq ▸ hb'B)
          refine ⟨covSet A B x b', ⟨x, hxA, b', hb'B, hnot', rfl⟩, ?_⟩
          have hmv := cobip_move_two_disj hxS hb'S hxb' haS hbS hab_ne hxy (hB hb'B hbB hb'b)
          rwa [insert_insert_erase_erase_covSet hdisj haA hxA hbB hb'B hxa hb'b] at hmv
        · refine ⟨covSet A B x b, ⟨x, hxA, b, hbB, hxb_adj, rfl⟩, ?_⟩
          have hmv := isGuardMove_single hxS haS hxy
          rwa [insert_erase_covSet_left hdisj haA hxA hxa] at hmv
      · -- Attack Type 3: cross-edge `(x, a)` with `x ∈ B \ {b}`
        by_cases hb_has : ∃ a' ∈ A, a' ≠ a ∧ G.Adj a' b
        · obtain ⟨a', ha'A, ha'a, ha'b⟩ := hb_has
          have ha'S : a' ∈ S := mem_covSet.2 (Or.inl ⟨ha'a, ha'A⟩)
          have hxa' : x ≠ a' := fun heq => Finset.disjoint_right.1 hdisj hxB (heq ▸ ha'A)
          by_cases ha'x : G.Adj a' x
          · by_cases hx_ng : ∃ a'' ∈ A, ¬G.Adj a'' x
            · -- Subcase 3a(ii): `a'' → a' → b` and `x → a`
              obtain ⟨a'', ha''A, ha''not⟩ := hx_ng
              have ha''a : a'' ≠ a := fun heq => ha''not (heq ▸ hxy.symm)
              have ha''a' : a'' ≠ a' := fun heq => ha''not (heq ▸ ha'x)
              have ha''x : a'' ≠ x := fun heq => Finset.disjoint_left.1 hdisj ha''A (heq ▸ hxB)
              have ha''S : a'' ∈ S := mem_covSet.2 (Or.inl ⟨ha''a, ha''A⟩)
              refine ⟨covSet A B a'' x, ⟨a'', ha''A, x, hxB, ha''not, rfl⟩, ?_⟩
              have hmv := (cobip_move_chain2_single ha''S ha'S hxS ha''a' ha''x hxa'.symm
                hbS haS hab_ne.symm (hA ha''A ha'A ha''a') ha'b hxy).2
              rw [Finset.insert_comm b a] at hmv
              rwa [insert_insert_erase_erase_covSet hdisj haA ha''A hbB hxB ha''a hxb] at hmv
            · -- Subcase 3a(iii): `x` is global, so `b'' → x → a` and `a' → b`
              push Not at hx_ng
              obtain ⟨b'', hb''B, ha'b''not⟩ := hngA a' ha'A
              have hb''b : b'' ≠ b := fun heq => ha'b''not (heq ▸ ha'b)
              have hb''x : b'' ≠ x := fun heq => ha'b''not (heq ▸ ha'x)
              have hb''a' : b'' ≠ a' := fun heq => Finset.disjoint_right.1 hdisj hb''B (heq ▸ ha'A)
              have hb''S : b'' ∈ S := mem_covSet.2 (Or.inr ⟨hb''b, hb''B⟩)
              refine ⟨covSet A B a' b'', ⟨a', ha'A, b'', hb''B, ha'b''not, rfl⟩, ?_⟩
              have hmv := (cobip_move_chain2_single hb''S hxS ha'S hb''x hb''a' hxa'
                haS hbS hab_ne (hB hb''B hxB hb''x) hxy ha'b).1
              rw [Finset.erase_right_comm] at hmv
              rwa [insert_insert_erase_erase_covSet hdisj haA ha'A hbB hb''B ha'a hb''b] at hmv
          · -- Subcase 3a(i): `x → a` and `a' → b`
            refine ⟨covSet A B a' x, ⟨a', ha'A, x, hxB, ha'x, rfl⟩, ?_⟩
            have hmv := cobip_move_two_disj hxS ha'S hxa' haS hbS hab_ne hxy ha'b
            rw [Finset.erase_right_comm] at hmv
            rwa [insert_insert_erase_erase_covSet hdisj haA ha'A hbB hxB ha'a hxb] at hmv
        · -- Subcase 3b: `b` has no neighbor in `A` at all
          push Not at hb_has
          have hb_noA : ∀ a' ∈ A, ¬G.Adj a' b := fun a' ha'A => by
            by_cases h1 : a' = a
            · subst h1; exact hnot
            · exact hb_has a' ha'A h1
          obtain ⟨a', ha'A, ha'a, b'', hb''B, ha'b''⟩ := hAact a haA
          have ha'S : a' ∈ S := mem_covSet.2 (Or.inl ⟨ha'a, ha'A⟩)
          have ha'x : a' ≠ x := fun heq => Finset.disjoint_left.1 hdisj ha'A (heq ▸ hxB)
          refine ⟨covSet A B a' b, ⟨a', ha'A, b, hbB, hb_noA a' ha'A, rfl⟩, ?_⟩
          by_cases hax_adj : G.Adj a' x
          · have hmv := cobip_move_chain2 ha'S hxS ha'x haS hax_adj hxy
            rwa [insert_erase_covSet_left hdisj haA ha'A ha'a] at hmv
          · have hb''b : b'' ≠ b := fun heq => hb_noA a' ha'A (heq ▸ ha'b'')
            have hb''x : b'' ≠ x := fun heq => hax_adj (heq ▸ ha'b'')
            have ha'b''_ne : a' ≠ b'' :=
              fun heq => Finset.disjoint_left.1 hdisj ha'A (heq ▸ hb''B)
            have hb''S : b'' ∈ S := mem_covSet.2 (Or.inr ⟨hb''b, hb''B⟩)
            have hmv := cobip_move_chain3 ha'S hb''S hxS ha'b''_ne ha'x hb''x haS
              ha'b'' (hB hb''B hxB hb''x) hxy
            rwa [insert_erase_covSet_left hdisj haA ha'A ha'a] at hmv
    · subst y
      -- Attacked edge `(x, b)` incident to `b`
      rcases mem_covSet.1 hxS with ⟨hxa, hxA⟩ | ⟨hxb, hxB⟩
      · -- Attack Type 4: cross-edge `(x, b)` with `x ∈ A \ {a}`
        by_cases ha_has : ∃ b' ∈ B, b' ≠ b ∧ G.Adj a b'
        · obtain ⟨b', hb'B, hb'b, hab'⟩ := ha_has
          have hb'S : b' ∈ S := mem_covSet.2 (Or.inr ⟨hb'b, hb'B⟩)
          have hxb' : x ≠ b' := fun heq => Finset.disjoint_left.1 hdisj hxA (heq ▸ hb'B)
          by_cases hxb'_adj : G.Adj x b'
          · -- Subcase 4a(ii): `b'' → b' → a` and `x → b`
            obtain ⟨b'', hb''B, hxb''not⟩ := hngA x hxA
            have hb''b : b'' ≠ b := fun heq => hxb''not (heq ▸ hxy)
            have hb''b' : b'' ≠ b' := fun heq => hxb''not (heq ▸ hxb'_adj)
            have hb''x : b'' ≠ x := fun heq => Finset.disjoint_right.1 hdisj hb''B (heq ▸ hxA)
            have hb''S : b'' ∈ S := mem_covSet.2 (Or.inr ⟨hb''b, hb''B⟩)
            refine ⟨covSet A B x b'', ⟨x, hxA, b'', hb''B, hxb''not, rfl⟩, ?_⟩
            have hmv := (cobip_move_chain2_single hb''S hb'S hxS hb''b' hb''x hxb'.symm
              haS hbS hab_ne (hB hb''B hb'B hb''b') hab'.symm hxy).2
            rw [Finset.erase_right_comm] at hmv
            rwa [insert_insert_erase_erase_covSet hdisj haA hxA hbB hb''B hxa hb''b] at hmv
          · -- Subcase 4a(i): `x → b` and `b' → a`
            refine ⟨covSet A B x b', ⟨x, hxA, b', hb'B, hxb'_adj, rfl⟩, ?_⟩
            have hmv := cobip_move_two_disj hxS hb'S hxb' hbS haS hab_ne.symm hxy hab'.symm
            rw [Finset.insert_comm b a] at hmv
            rwa [insert_insert_erase_erase_covSet hdisj haA hxA hbB hb'B hxa hb'b] at hmv
        · -- Subcase 4b: `a` has no neighbor in `B` at all
          push Not at ha_has
          have ha_noB : ∀ b' ∈ B, ¬G.Adj a b' := fun b' hb'B => by
            by_cases h1 : b' = b
            · subst h1; exact hnot
            · exact ha_has b' hb'B h1
          obtain ⟨b', hb'B, hb'b, a'', ha''A, ha''b'⟩ := hBact b hbB
          have hb'S : b' ∈ S := mem_covSet.2 (Or.inr ⟨hb'b, hb'B⟩)
          have hb'x : b' ≠ x := fun heq => Finset.disjoint_right.1 hdisj hb'B (heq ▸ hxA)
          refine ⟨covSet A B a b', ⟨a, haA, b', hb'B, ha_noB b' hb'B, rfl⟩, ?_⟩
          by_cases hxb'_adj : G.Adj x b'
          · have hmv := cobip_move_chain2 hb'S hxS hb'x hbS hxb'_adj.symm hxy
            rwa [insert_erase_covSet_right hdisj hbB hb'B hb'b] at hmv
          · have ha''a : a'' ≠ a := fun heq => ha_noB b' hb'B (heq ▸ ha''b')
            have ha''x : a'' ≠ x := fun heq => hxb'_adj (heq ▸ ha''b')
            have hb'a''_ne : b' ≠ a'' :=
              fun heq => Finset.disjoint_right.1 hdisj hb'B (heq ▸ ha''A)
            have ha''S : a'' ∈ S := mem_covSet.2 (Or.inl ⟨ha''a, ha''A⟩)
            have hmv := cobip_move_chain3 hb'S ha''S hxS hb'a''_ne hb'x ha''x hbS
              ha''b'.symm (hA ha''A hxA ha''x) hxy
            rwa [insert_erase_covSet_right hdisj hbB hb'B hb'b] at hmv
      · -- Attack Type 2: `x ∈ B \ {b}`, `y = b`
        by_cases hax_adj : G.Adj a x
        · by_cases hx_ng : ∃ a' ∈ A, ¬G.Adj a' x
          · -- Subcase 2b: `x` is non-global (`x → b` and `a' → a`)
            obtain ⟨a', ha'A, ha'not⟩ := hx_ng
            have ha'a : a' ≠ a := fun heq => ha'not (heq ▸ hax_adj)
            have hxa' : x ≠ a' := fun heq => Finset.disjoint_right.1 hdisj hxB (heq ▸ ha'A)
            have ha'S : a' ∈ S := mem_covSet.2 (Or.inl ⟨ha'a, ha'A⟩)
            refine ⟨covSet A B a' x, ⟨a', ha'A, x, hxB, ha'not, rfl⟩, ?_⟩
            have hmv := cobip_move_two_disj hxS ha'S hxa' hbS haS hab_ne.symm hxy (hA ha'A haA ha'a)
            rw [Finset.insert_comm b a, Finset.erase_right_comm] at hmv
            rwa [insert_insert_erase_erase_covSet hdisj haA ha'A hbB hxB ha'a hxb] at hmv
          · -- Subcase 2c: `x` is global; pick another non-global `b'' ∈ B \ {b}`
            push Not at hx_ng
            obtain ⟨b'', hb''B, hb''b, a'', ha''A, ha''not⟩ := hBng b hbB
            have hb''x : b'' ≠ x := fun heq => ha''not (heq ▸ hx_ng a'' ha''A)
            have hb''S : b'' ∈ S := mem_covSet.2 (Or.inr ⟨hb''b, hb''B⟩)
            by_cases ha''a : a'' = a
            · subst ha''a
              refine ⟨covSet A B a'' b'', ⟨a'', ha''A, b'', hb''B, ha''not, rfl⟩, ?_⟩
              have hmv := cobip_move_chain2 hb''S hxS hb''x hbS (hB hb''B hxB hb''x) hxy
              rwa [insert_erase_covSet_right hdisj hbB hb''B hb''b] at hmv
            · have hb''a'' : b'' ≠ a'' :=
                fun heq => Finset.disjoint_right.1 hdisj hb''B (heq ▸ ha''A)
              have hxa'' : x ≠ a'' :=
                fun heq => Finset.disjoint_right.1 hdisj hxB (heq ▸ ha''A)
              have ha''S : a'' ∈ S := mem_covSet.2 (Or.inl ⟨ha''a, ha''A⟩)
              refine ⟨covSet A B a'' b'', ⟨a'', ha''A, b'', hb''B, ha''not, rfl⟩, ?_⟩
              have hmv := (cobip_move_chain2_single hb''S hxS ha''S hb''x hb''a'' hxa''
                hbS haS hab_ne.symm (hB hb''B hxB hb''x) hxy (hA ha''A haA ha''a)).1
              rw [Finset.insert_comm b a, Finset.erase_right_comm] at hmv
              rwa [insert_insert_erase_erase_covSet hdisj haA ha''A hbB hb''B ha''a hb''b] at hmv
        · -- Subcase 2a: `¬G.Adj a x`, single move `x → b`
          refine ⟨covSet A B a x, ⟨a, haA, x, hxB, hax_adj, rfl⟩, ?_⟩
          have hmv := isGuardMove_single hxS hbS hxy
          rwa [insert_erase_covSet_right hdisj hbB hxB hxb] at hmv

private theorem exists_ne_of_two_le_card_filter {C : Finset V} {P : V → Prop} [DecidablePred P]
    (h : 2 ≤ (C.filter P).card) (x : V) : ∃ y ∈ C, y ≠ x ∧ P y := by
  obtain ⟨y, hyf, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < (C.filter P).card) x
  exact ⟨y, (Finset.mem_filter.1 hyf).1, hyne, (Finset.mem_filter.1 hyf).2⟩

private theorem hasEVC_of_unique_act_side {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B) (hA : G.IsClique (A : Set V))
    (hp : 3 ≤ A.card)
    (hA1 : ∃! a, a ∈ A ∧ ∃ b ∈ B, G.Adj a b)
    (hB2 : ∀ b : V, ∃ b' ∈ B, b' ≠ b ∧ ∃ a ∈ A, G.Adj a b') :
    HasEternalVertexCover G (A.card + B.card - 2) := by
  obtain ⟨a₁, ⟨ha₁A, b₀, hb₀B, hadj₀⟩, huniq⟩ := hA1
  have honly : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = a₁ := fun a haA b hbB hadj =>
    huniq a ⟨haA, b, hbB, hadj⟩
  refine hasEVC_star_side hdisj hunion hA hp ha₁A honly ⟨b₀, hb₀B, hadj₀⟩ fun b _ => ?_
  obtain ⟨b', hb'B, hb'ne, a, haA, hadj⟩ := hB2 b
  exact ⟨b', hb'B, hb'ne, (honly a haA b' hb'B hadj) ▸ hadj⟩

end UpperBounds

section SectionFourLemmas

private theorem card_filter_eq_one_iff (C : Finset V) (P : V → Prop) [DecidablePred P] :
    (C.filter P).card = 1 ↔ ∃! x, x ∈ C ∧ P x := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.1 (hx.symm ▸ Finset.mem_singleton_self x),
      fun y hy => by
        have : y ∈ C.filter P := Finset.mem_filter.2 hy
        rwa [hx, Finset.mem_singleton] at this⟩,
    fun ⟨x, hx, huniq⟩ => ⟨x, by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩⟩⟩

/-- **Lemma `p=0` (`arXiv:2201.03820`, Section 4, `main.tex:3225`)**: if `p = |A| = 0`, then `G`
is a complete graph on `q = |B|` vertices, and `evc(G) = mvc(G) = p + q - 1`. -/
theorem lemma_cobipartite_p_eq_zero [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : A.card = 0) :
    evc G = mvc G ∧ mvc G = A.card + B.card - 1 := by
  obtain ⟨hdisj, hunion, -, hB, -, -⟩ := h
  have hA0 : A = ∅ := Finset.card_eq_zero.1 hp
  have hGtop : G = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨fun hadj => hadj.ne, fun huv => ?_⟩
    have huB : u ∈ B := (hunion u).resolve_left (by simp [hA0])
    have hvB : v ∈ B := (hunion v).resolve_left (by simp [hA0])
    exact hB huB hvB huv
  have hcard : Nat.card V = A.card + B.card := natCard_eq_add hdisj hunion
  rw [hGtop, evc_top, mvc_top, hcard]
  exact ⟨rfl, rfl⟩

/-- **Lemma `p=1` (`arXiv:2201.03820`, Section 4, `main.tex:3231`)**: if `p = |A| = 1`, then
`evc(G) = mvc(G) = p + q - 2` if and only if the unique vertex of `A` has no neighbors in `B`;
otherwise `evc(G) = p + q - 1`. -/
theorem lemma_cobipartite_p_eq_one [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : A.card = 1) :
    (evc G = mvc G ↔ ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) ∧
    ((∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) → evc G = A.card + B.card - 2) ∧
    ((∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → evc G = A.card + B.card - 1) := by
  have ⟨hmvc, hge, hle⟩ := claim_vc_cobipartite h (by omega)
  have hiff : evc G = mvc G ↔ ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b := by
    constructor
    · intro heq a haA b hbB hadj
      have huniq : ∃! a', a' ∈ A ∧ ∃ b' ∈ B, G.Adj a' b' := by
        obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 hp
        refine ⟨a, ⟨haA, b, hbB, hadj⟩, fun a' ⟨ha'A, _⟩ => ?_⟩
        rw [ha₀, Finset.mem_singleton] at haA ha'A
        exact ha'A.trans haA.symm
      have hnot := not_hasEVC_of_p_le_two_unique_act_A h (by omega) (by omega) huniq
      exact hnot (evc_le_iff.1 (by omega))
    · intro hno
      have hevc_le : evc G ≤ A.card + B.card - 2 :=
        evc_le_iff.2 (hasEVC_no_cross_edges h (by omega) hno)
      omega
  refine ⟨hiff, fun hno => by have := hiff.2 hno; omega, fun ⟨a, haA, b, hbB, hadj⟩ => ?_⟩
  have hne : evc G ≠ mvc G := fun heq => hiff.1 heq a haA b hbB hadj
  omega

/-- **Lemma `p=q=2` (`arXiv:2201.03820`, Section 4, `main.tex:3242`)**: if `p = |A| = 2` and
`q = |B| = 2`, then `evc(G) = mvc(G) = 2` if and only if either there are no cross-edges between
`A` and `B`, or `a₁` and `a₂` each have a unique distinct neighbor in `B`. -/
theorem lemma_cobipartite_p_eq_two_q_eq_two [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : A.card = 2) (hq : B.card = 2) :
    evc G = mvc G ↔
      (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) ∨
      ((∀ a ∈ A, ∃! b, b ∈ B ∧ G.Adj a b) ∧ (∀ b ∈ B, ∃! a, a ∈ A ∧ G.Adj a b)) := by
  classical
  have ⟨hmvc, hge, hle⟩ := claim_vc_cobipartite h (by omega)
  let Aact := A.filter fun a => ∃ b ∈ B, G.Adj a b
  let Bact := B.filter fun b => ∃ a ∈ A, G.Adj a b
  let Bng := B.filter fun b => ∃ a ∈ A, ¬G.Adj a b
  have hAact_le : Aact.card ≤ 2 := (Finset.card_filter_le _ _).trans hp.le
  have hBact_le : Bact.card ≤ 2 := (Finset.card_filter_le _ _).trans hq.le
  constructor
  · intro heq
    have hEVC : HasEternalVertexCover G (A.card + B.card - 2) := evc_le_iff.1 (by omega)
    by_cases h0 : Aact.card = 0
    · left
      intro a haA b hbB hadj
      have hmem : a ∈ Aact := Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
      rw [Finset.card_eq_zero.1 h0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · by_cases h1 : Aact.card = 1
      · exfalso
        obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.1 h1
        have huniq : ∃! a, a ∈ A ∧ ∃ b ∈ B, G.Adj a b := by
          have ha₁m : a₁ ∈ Aact := ha₁_eq.symm ▸ Finset.mem_singleton_self a₁
          refine ⟨a₁, Finset.mem_filter.1 ha₁m, fun a ha => ?_⟩
          have : a ∈ Aact := Finset.mem_filter.2 ha
          rwa [ha₁_eq, Finset.mem_singleton] at this
        exact not_hasEVC_of_p_le_two_unique_act_A h (by omega) (by omega) huniq hEVC
      · have hA2 : Aact.card = 2 := by omega
        have hAeq : Aact = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hBpos : 0 < Bact.card := by
          obtain ⟨a, haA⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
          obtain ⟨-, b, hbB, hadj⟩ := Finset.mem_filter.1 (hAeq.symm ▸ haA)
          exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hbB, a, haA, hadj⟩⟩
        by_cases hB1 : Bact.card = 1
        · exfalso
          obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.1 hB1
          have hb₁B : b₁ ∈ B := (Finset.mem_filter.1 (hb₁_eq.symm ▸ Finset.mem_singleton_self b₁)).1
          obtain ⟨b₂, hb₂B, hb₂ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b₁
          have hBng_uniq : ∃! b, b ∈ B ∧ ∃ a ∈ A, ¬G.Adj a b := by
            have hb₁_all : ∀ a ∈ A, G.Adj a b₁ := by
              intro a haA
              obtain ⟨-, b, hbB, hadj⟩ := Finset.mem_filter.1 (hAeq.symm ▸ haA)
              have hb_in : b ∈ Bact := Finset.mem_filter.2 ⟨hbB, a, haA, hadj⟩
              rw [hb₁_eq, Finset.mem_singleton] at hb_in
              exact hb_in ▸ hadj
            obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
            obtain ⟨b₀, hb₀B, hnot₀⟩ := h.2.2.2.2.2 a₀ ha₀A
            have hb₀ne : b₀ ≠ b₁ := fun heq => hnot₀ (heq ▸ hb₁_all a₀ ha₀A)
            refine ⟨b₀, ⟨hb₀B, a₀, ha₀A, hnot₀⟩, fun b ⟨hbB, a, haA, hnot⟩ => ?_⟩
            have hbne1 : b ≠ b₁ := fun heq => hnot (heq ▸ hb₁_all a haA)
            have hcard3 : ({b₁, b₀} : Finset V) = B :=
              Finset.eq_of_subset_of_card_le
                (fun w hw => by rcases Finset.mem_insert.1 hw with rfl | hw'
                                · exact hb₁B
                                · exact (Finset.mem_singleton.1 hw') ▸ hb₀B)
                (by rw [Finset.card_pair hb₀ne.symm]; omega)
            rw [← hcard3, Finset.mem_insert, Finset.mem_singleton] at hbB
            exact hbB.resolve_left hbne1
          exact not_hasEVC_of_unique_nonGlobal_B h (by omega) (by omega) hBng_uniq hEVC
        · have hB2 : Bact.card = 2 := by omega
          have hBeq : Bact = B :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          right
          have huniqA : ∀ a ∈ A, ∃! b, b ∈ B ∧ G.Adj a b := by
            intro a haA
            obtain ⟨-, b₁, hb₁B, hadj₁⟩ := Finset.mem_filter.1 (hAeq.symm ▸ haA)
            obtain ⟨b₂, hb₂B, hnot₂⟩ := h.2.2.2.2.2 a haA
            have hb12 : b₁ ≠ b₂ := fun heq => hnot₂ (heq ▸ hadj₁)
            have hBeq2 : ({b₁, b₂} : Finset V) = B :=
              Finset.eq_of_subset_of_card_le
                (fun w hw => by rcases Finset.mem_insert.1 hw with rfl | hw'
                                · exact hb₁B
                                · exact (Finset.mem_singleton.1 hw') ▸ hb₂B)
                (by rw [Finset.card_pair hb12]; omega)
            refine ⟨b₁, ⟨hb₁B, hadj₁⟩, fun b ⟨hbB, hadj⟩ => ?_⟩
            rw [← hBeq2, Finset.mem_insert, Finset.mem_singleton] at hbB
            exact hbB.resolve_right (fun heq => hnot₂ (heq ▸ hadj))
          refine ⟨huniqA, fun b hbB => ?_⟩
          obtain ⟨-, a₁, ha₁A, hadj₁⟩ := Finset.mem_filter.1 (hBeq.symm ▸ hbB)
          refine ⟨a₁, ⟨ha₁A, hadj₁⟩, fun a₂ ⟨ha₂A, hadj₂⟩ => ?_⟩
          by_contra hne
          have hAeq2 : ({a₁, a₂} : Finset V) = A :=
            Finset.eq_of_subset_of_card_le
              (fun w hw => by rcases Finset.mem_insert.1 hw with rfl | hw'
                              · exact ha₁A
                              · exact (Finset.mem_singleton.1 hw') ▸ ha₂A)
              (by rw [Finset.card_pair (Ne.symm hne)]; omega)
          obtain ⟨b', hb'B, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) b
          obtain ⟨-, a', ha'A, hadj'⟩ := Finset.mem_filter.1 (hBeq.symm ▸ hb'B)
          rw [← hAeq2, Finset.mem_insert, Finset.mem_singleton] at ha'A
          rcases ha'A with rfl | rfl
          · exact hb'ne (((huniqA a' ha₁A).unique ⟨hb'B, hadj'⟩ ⟨hbB, hadj₁⟩))
          · exact hb'ne (((huniqA a' ha₂A).unique ⟨hb'B, hadj'⟩ ⟨hbB, hadj₂⟩))
  · rintro (hno | ⟨hA1, hB1⟩)
    · have := evc_le_iff.2 (hasEVC_no_cross_edges h (by omega) hno); omega
    · have hAact2 : 2 ≤ Aact.card := by
        have hsub : A ⊆ Aact := fun a haA => by
          obtain ⟨b, ⟨hbB, hadj⟩, -⟩ := hA1 a haA
          exact Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
        exact hp ▸ Finset.card_le_card hsub
      have hBact2 : 2 ≤ Bact.card := by
        have hsub : B ⊆ Bact := fun b hbB => by
          obtain ⟨a, ⟨haA, hadj⟩, -⟩ := hB1 b hbB
          exact Finset.mem_filter.2 ⟨hbB, a, haA, hadj⟩
        exact hq ▸ Finset.card_le_card hsub
      have hBng2 : 2 ≤ Bng.card := by
        have hsub : B ⊆ Bng := fun b hbB => by
          obtain ⟨a₁, ⟨ha₁A, hadj₁⟩, huniq⟩ := hB1 b hbB
          obtain ⟨a₂, ha₂A, ha₂ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a₁
          exact Finset.mem_filter.2 ⟨hbB, a₂, ha₂A, fun hadj => ha₂ne (huniq a₂ ⟨ha₂A, hadj⟩)⟩
        exact hq ▸ Finset.card_le_card hsub
      have := evc_le_iff.2 (hasEVC_general_case h (Finset.card_pos.1 (by omega))
        (fun a _ => exists_ne_of_two_le_card_filter hAact2 a)
        (fun b _ => exists_ne_of_two_le_card_filter hBact2 b)
        (fun b _ => exists_ne_of_two_le_card_filter hBng2 b)); omega

/-- **Lemma `p=2q>2` (`arXiv:2201.03820`, Section 4, `main.tex:3437`)**: if `p = |A| = 2` and
`q = |B| > 2`, then `evc(G) ≠ mvc(G)` if and only if either exactly one vertex of `A` has a
neighbor in `B`, or there is a unique non-global vertex in `B`. -/
theorem lemma_cobipartite_p_eq_two_q_gt_two [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : A.card = 2) (hq : 2 < B.card) :
    evc G ≠ mvc G ↔
      (∃! a, a ∈ A ∧ ∃ b ∈ B, G.Adj a b) ∨ (∃! b, b ∈ B ∧ ∃ a ∈ A, ¬G.Adj a b) := by
  classical
  have ⟨hmvc, hge, hle⟩ := claim_vc_cobipartite h (by omega)
  let Aact := A.filter fun a => ∃ b ∈ B, G.Adj a b
  let Bact := B.filter fun b => ∃ a ∈ A, G.Adj a b
  let Bng := B.filter fun b => ∃ a ∈ A, ¬G.Adj a b
  constructor
  · intro hne
    by_contra hneither
    push Not at hneither
    have hEVC : HasEternalVertexCover G (A.card + B.card - 2) := by
      by_cases hA0 : Aact.card = 0
      · refine hasEVC_no_cross_edges h (by omega) fun a haA b hbB hadj => ?_
        have hm : a ∈ Aact := Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
        rw [Finset.card_eq_zero.1 hA0] at hm
        exact absurd hm (Finset.notMem_empty _)
      · by_cases hA1 : Aact.card = 1
        · exact absurd ((card_filter_eq_one_iff A _).1 hA1) hneither.1
        · have hA2 : 2 ≤ Aact.card := by omega
          have hBng_pos : 0 < Bng.card := by
            obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
            obtain ⟨b₀, hb₀B, hnot₀⟩ := h.2.2.2.2.2 a₀ ha₀A
            exact Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hnot₀⟩⟩
          have hBng_ne1 : Bng.card ≠ 1 := fun h1 =>
            hneither.2 ((card_filter_eq_one_iff B _).1 h1)
          have hBng2 : 2 ≤ Bng.card := by omega
          have hBact_pos : 0 < Bact.card := by
            obtain ⟨a₀, ha₀f⟩ := Finset.card_pos.1 (by omega : 0 < Aact.card)
            obtain ⟨ha₀A, b₀, hb₀B, hadj₀⟩ := Finset.mem_filter.1 ha₀f
            exact Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hadj₀⟩⟩
          by_cases hB1 : Bact.card = 1
          · have hstar := hasEVC_of_unique_act_side h.1.symm (fun v => (h.2.1 v).symm) h.2.2.2.1
              (by omega : 3 ≤ B.card)
              (by
                simpa [SimpleGraph.adj_comm] using
                  (card_filter_eq_one_iff B fun b => ∃ a ∈ A, G.Adj a b).1 hB1)
              (fun a => by
                obtain ⟨a', ha'A, ha'ne, b', hb'B, hadj⟩ := exists_ne_of_two_le_card_filter hA2 a
                exact ⟨a', ha'A, ha'ne, b', hb'B, hadj.symm⟩)
            rwa [Nat.add_comm] at hstar
          · exact hasEVC_general_case h (Finset.card_pos.1 (by omega))
              (fun a _ => exists_ne_of_two_le_card_filter hA2 a)
              (fun b _ => exists_ne_of_two_le_card_filter (by omega : 2 ≤ Bact.card) b)
              (fun b _ => exists_ne_of_two_le_card_filter hBng2 b)
    have := evc_le_iff.2 hEVC
    omega
  · rintro (hAuniq | hBuniq) heq
    · exact not_hasEVC_of_p_le_two_unique_act_A h (by omega) (by omega) hAuniq
        (evc_le_iff.1 (by omega))
    · exact not_hasEVC_of_unique_nonGlobal_B h (by omega) (by omega) hBuniq
        (evc_le_iff.1 (by omega))

/-- **Lemma `big` (`arXiv:2201.03820`, Section 4, `main.tex:1972`)**: if `3 ≤ p = |A| ≤ q = |B|`,
then `evc(G) ≠ mvc(G)` if and only if there is a unique non-global vertex in `B`. -/
theorem lemma_cobipartite_big [Finite V] {G : SimpleGraph V} {A B : Finset V}
    (h : IsNormalizedCobipartition G A B) (hp : 3 ≤ A.card) :
    evc G ≠ mvc G ↔ ∃! b, b ∈ B ∧ ∃ a ∈ A, ¬G.Adj a b := by
  classical
  have ⟨hmvc, hge, hle⟩ := claim_vc_cobipartite h (by omega)
  have hq : 3 ≤ B.card := hp.trans h.2.2.2.2.1
  let Aact := A.filter fun a => ∃ b ∈ B, G.Adj a b
  let Bact := B.filter fun b => ∃ a ∈ A, G.Adj a b
  let Bng := B.filter fun b => ∃ a ∈ A, ¬G.Adj a b
  constructor
  · intro hne
    by_contra hnot_uniq
    have hBng_pos : 0 < Bng.card := by
      obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      obtain ⟨b₀, hb₀B, hnot₀⟩ := h.2.2.2.2.2 a₀ ha₀A
      exact Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hnot₀⟩⟩
    have hBng_ne1 : Bng.card ≠ 1 := fun h1 => hnot_uniq ((card_filter_eq_one_iff B _).1 h1)
    have hBng2 : 2 ≤ Bng.card := by omega
    have hEVC : HasEternalVertexCover G (A.card + B.card - 2) := by
      by_cases hA0 : Aact.card = 0
      · refine hasEVC_no_cross_edges h (by omega) fun a haA b hbB hadj => ?_
        have hm : a ∈ Aact := Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
        rw [Finset.card_eq_zero.1 hA0] at hm
        exact absurd hm (Finset.notMem_empty _)
      · have hBact_pos : 0 < Bact.card := by
          obtain ⟨a₀, ha₀f⟩ := Finset.card_pos.1 (by omega : 0 < Aact.card)
          obtain ⟨ha₀A, b₀, hb₀B, hadj₀⟩ := Finset.mem_filter.1 ha₀f
          exact Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hadj₀⟩⟩
        by_cases hA1 : Aact.card = 1
        · obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.1 hA1
          have ha₁A : a₁ ∈ A := (Finset.mem_filter.1
            (ha₁_eq.symm ▸ Finset.mem_singleton_self a₁)).1
          have honlyA : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = a₁ := fun a haA b hbB hadj => by
            have hm : a ∈ Aact := Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
            rwa [ha₁_eq, Finset.mem_singleton] at hm
          by_cases hB1 : Bact.card = 1
          · obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.1 hB1
            have hb₁B : b₁ ∈ B := (Finset.mem_filter.1
              (hb₁_eq.symm ▸ Finset.mem_singleton_self b₁)).1
            have honlyB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → b = b₁ := fun a haA b hbB hadj => by
              have hm : b ∈ Bact := Finset.mem_filter.2 ⟨hbB, a, haA, hadj⟩
              rwa [hb₁_eq, Finset.mem_singleton] at hm
            exact hasEVC_single_edge h hp ha₁A hb₁B fun a haA b hbB hadj =>
              ⟨honlyA a haA b hbB hadj, honlyB a haA b hbB hadj⟩
          · exact hasEVC_of_unique_act_side h.1 h.2.1 h.2.2.1 hp
              ((card_filter_eq_one_iff A fun a => ∃ b ∈ B, G.Adj a b).1 hA1)
              (fun b => exists_ne_of_two_le_card_filter (by omega : 2 ≤ Bact.card) b)
        · by_cases hB1 : Bact.card = 1
          · have hstar := hasEVC_of_unique_act_side h.1.symm (fun v => (h.2.1 v).symm) h.2.2.2.1
              hq (by
                simpa [SimpleGraph.adj_comm] using
                  (card_filter_eq_one_iff B fun b => ∃ a ∈ A, G.Adj a b).1 hB1)
              (fun a => by
                obtain ⟨a', ha'A, ha'ne, b', hb'B, hadj⟩ :=
                  exists_ne_of_two_le_card_filter (by omega : 2 ≤ Aact.card) a
                exact ⟨a', ha'A, ha'ne, b', hb'B, hadj.symm⟩)
            rwa [Nat.add_comm] at hstar
          · exact hasEVC_general_case h (Finset.card_pos.1 (by omega))
              (fun a _ => exists_ne_of_two_le_card_filter (by omega : 2 ≤ Aact.card) a)
              (fun b _ => exists_ne_of_two_le_card_filter (by omega : 2 ≤ Bact.card) b)
              (fun b _ => exists_ne_of_two_le_card_filter hBng2 b)
    have := evc_le_iff.2 hEVC
    omega
  · intro hBuniq heq
    exact not_hasEVC_of_unique_nonGlobal_B h (by omega) (by omega) hBuniq
      (evc_le_iff.1 (by omega))

/-- **Unified exact formula for `evc(G)` on any finite co-bipartite graph** given a normalized
bipartition `(A, B)`, synthesizing Claim `vc` and Lemmas `p=0`, `p=1`, `p=q=2`, `p=2q>2`, and
`big` (`arXiv:2201.03820`, Section 4, `main.tex:3690`). -/
theorem evc_cobipartite_eq [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (h : IsNormalizedCobipartition G A B) :
    evc G =
      if A.card = 0 then B.card - 1
      else if A.card = 1 then
        if (A.filter fun a => ∃ b ∈ B, G.Adj a b).card = 1 then A.card + B.card - 1
        else A.card + B.card - 2
      else if A.card = 2 then
        if (A.filter fun a => ∃ b ∈ B, G.Adj a b).card = 1 ∨
            (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card = 1 then A.card + B.card - 1
        else A.card + B.card - 2
      else
        if (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card = 1 then A.card + B.card - 1
        else A.card + B.card - 2 := by
  have huniqA := card_filter_eq_one_iff A (fun a => ∃ b ∈ B, G.Adj a b)
  have huniqB := card_filter_eq_one_iff B (fun b => ∃ a ∈ A, ¬G.Adj a b)
  by_cases hp0 : A.card = 0
  · simp only [hp0, ↓reduceIte]
    have ⟨h1, h2⟩ := lemma_cobipartite_p_eq_zero h hp0; omega
  · simp only [hp0, ↓reduceIte]
    have ⟨hmvc, hge, hle⟩ := claim_vc_cobipartite h (by omega)
    by_cases hp1 : A.card = 1
    · simp only [hp1, ↓reduceIte]
      have ⟨_, hno, hyes⟩ := lemma_cobipartite_p_eq_one h hp1
      by_cases hact1 : (A.filter fun a => ∃ b ∈ B, G.Adj a b).card = 1
      · simp only [hact1, ↓reduceIte]
        obtain ⟨a, ⟨haA, b, hbB, hadj⟩, -⟩ := huniqA.1 hact1
        have := hyes ⟨a, haA, b, hbB, hadj⟩; omega
      · simp only [hact1, ↓reduceIte]
        have hno' : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b := fun a haA b hbB hadj => hact1 (huniqA.2 (by
          obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 hp1
          exact ⟨a, ⟨haA, b, hbB, hadj⟩, fun a' ⟨ha'A, _⟩ => by
            rw [ha₀, Finset.mem_singleton] at haA ha'A; exact ha'A.trans haA.symm⟩))
        have := hno hno'; omega
    · simp only [hp1, ↓reduceIte]
      by_cases hp2 : A.card = 2
      · simp only [hp2, ↓reduceIte]
        by_cases hcond : (A.filter fun a => ∃ b ∈ B, G.Adj a b).card = 1 ∨
            (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card = 1
        · simp only [hcond, ↓reduceIte]
          have hnot : ¬HasEternalVertexCover G (A.card + B.card - 2) := by
            rcases hcond with h1 | h2
            · exact not_hasEVC_of_p_le_two_unique_act_A h (by omega) (by omega) (huniqA.1 h1)
            · have := h.2.2.2.2.1
              exact not_hasEVC_of_unique_nonGlobal_B h (by omega) (by omega) (huniqB.1 h2)
          have hne : evc G ≠ A.card + B.card - 2 := fun heq => hnot (evc_le_iff.1 heq.le)
          omega
        · simp only [hcond, ↓reduceIte]
          by_cases hq2 : B.card = 2
          · push Not at hcond
            have hEVC : HasEternalVertexCover G (A.card + B.card - 2) := by
              by_cases hA0 : (A.filter fun a => ∃ b ∈ B, G.Adj a b).card = 0
              · refine hasEVC_no_cross_edges h (by omega) fun a haA b hbB hadj => ?_
                have hm : a ∈ A.filter fun a => ∃ b ∈ B, G.Adj a b :=
                  Finset.mem_filter.2 ⟨haA, b, hbB, hadj⟩
                rw [Finset.card_eq_zero.1 hA0] at hm; exact absurd hm (Finset.notMem_empty _)
              · have hA2 : 2 ≤ (A.filter fun a => ∃ b ∈ B, G.Adj a b).card := by omega
                have hBng2 : 2 ≤ (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card := by
                  obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
                  obtain ⟨b₀, hb₀B, hnot₀⟩ := h.2.2.2.2.2 a₀ ha₀A
                  have : 0 < (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card :=
                    Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hnot₀⟩⟩
                  omega
                have hBact2 : 2 ≤ (B.filter fun b => ∃ a ∈ A, G.Adj a b).card := by
                  by_contra hlt
                  obtain ⟨a₀, ha₀f⟩ := Finset.card_pos.1
                    (by omega : 0 < (A.filter fun a => ∃ b ∈ B, G.Adj a b).card)
                  obtain ⟨ha₀A, b₀, hb₀B, hadj₀⟩ := Finset.mem_filter.1 ha₀f
                  have : 0 < (B.filter fun b => ∃ a ∈ A, G.Adj a b).card :=
                    Finset.card_pos.2 ⟨b₀, Finset.mem_filter.2 ⟨hb₀B, a₀, ha₀A, hadj₀⟩⟩
                  obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.1 (by omega :
                    (B.filter fun b => ∃ a ∈ A, G.Adj a b).card = 1)
                  have hAeq : (A.filter fun a => ∃ b ∈ B, G.Adj a b) = A :=
                    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
                  have hb₁_glob : ∀ a ∈ A, G.Adj a b₁ := fun a haA => by
                    obtain ⟨-, b, hbB, hadj⟩ := Finset.mem_filter.1 (hAeq.symm ▸ haA)
                    have hm : b ∈ B.filter fun b => ∃ a ∈ A, G.Adj a b :=
                      Finset.mem_filter.2 ⟨hbB, a, haA, hadj⟩
                    rw [hb₁_eq, Finset.mem_singleton] at hm; exact hm ▸ hadj
                  classical
                  have hsub : (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b) ⊆ B.erase b₁ := fun b hb =>
                    Finset.mem_erase.2 ⟨fun heq => by
                      obtain ⟨-, a, haA, hnot⟩ := Finset.mem_filter.1 hb
                      exact hnot (heq ▸ hb₁_glob a haA), (Finset.mem_filter.1 hb).1⟩
                  have hb₁B : b₁ ∈ B := (Finset.mem_filter.1
                    (hb₁_eq.symm ▸ Finset.mem_singleton_self b₁)).1
                  have := Finset.card_le_card hsub
                  rw [Finset.card_erase_of_mem hb₁B] at this; omega
                exact hasEVC_general_case h (Finset.card_pos.1 (by omega))
                  (fun a _ => exists_ne_of_two_le_card_filter hA2 a)
                  (fun b _ => exists_ne_of_two_le_card_filter hBact2 b)
                  (fun b _ => exists_ne_of_two_le_card_filter hBng2 b)
            have := evc_le_iff.2 hEVC; omega
          · have hlem := lemma_cobipartite_p_eq_two_q_gt_two h hp2 (by have := h.2.2.2.2.1; omega)
            rw [← huniqA, ← huniqB] at hlem
            have : evc G = mvc G := by_contra fun hne => hcond (hlem.1 hne)
            omega
      · simp only [hp2, ↓reduceIte]
        have hlem := lemma_cobipartite_big h (by omega)
        rw [← huniqB] at hlem
        by_cases hcond : (B.filter fun b => ∃ a ∈ A, ¬G.Adj a b).card = 1
        · simp only [hcond, ↓reduceIte]; have := hlem.2 hcond; omega
        · simp only [hcond, ↓reduceIte]
          have : evc G = mvc G := by_contra fun hne => hcond (hlem.1 hne)
          omega

end SectionFourLemmas

end

end Papers.arxiv_2201_03820
