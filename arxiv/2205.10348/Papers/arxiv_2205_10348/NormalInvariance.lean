module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.Noninterference

/-!
# Normal-Safe Noninterference: Lemma `l:patch` and Theorem `t:norminvar` (Appendix A.4)

This module completes Appendix A.4 (`ms.tex:3789-4074`) of Danner and Royer (`arXiv:2205.10348`),
proving:

- `SpanIso.sub_normSpanGraph`: restricting a supergraph `SpanIso` to any embedded `normSpanGraph`.
- `MultiSpanIso.proj`, `MultiSpanIso.destr`, `MultiSpanIso.case_branch`: destructuring lemmas.
- `EnvNormIso.toMultiSpanIso`, `MultiSpanIso.toAssemblyIso`: context-tuple and assembly bridges.
- `lemma_patch`: DAG-isomorphism preservation across `EvalDP` when all free variables have full
  normal-span isomorphism (Lemma `l:patch`, `ms.tex:3835-3866`).
- `theorem_norminvar`: every ground-type `RS₁⁻` typing judgment is normal-invariant
  (Theorem `t:norminvar`, `ms.tex:3789-3791`).

## Main definitions

- `SpanGraph.SubgraphOf`, `SpanGraph.SubOfHeap`: edge-subgraph and heap-compatibility predicates.
- `ctxItems`: list of `(γ_i, θ₁(x_i), θ₂(x_i))` triples for a context `Γ`.

## Main results

- `lemma_patch`: Lemma `l:patch` (`ms.tex:3835-3866`).
- `theorem_norminvar`: Theorem `t:norminvar` (`ms.tex:3789-3791`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Edge-Subgraph Restriction for `SpanIso` -/

/-- `G` is an edge-subgraph of `S` (vertices subset and edge-wise `SpanNode.Le`). -/
@[expose] def SpanGraph.SubgraphOf (G S : SpanGraph) : Prop :=
  G.verts ⊆ S.verts ∧ ∀ u ∈ G.verts, (G.label u).Le (S.label u)

/-- Every vertex label of `S` is an edge-subset of the underlying `Heap` node. -/
@[expose] def SpanGraph.SubOfHeap (S : SpanGraph) (H : Heap) : Prop :=
  ∀ u ∈ S.verts, ∃ hu : u < H.len, (S.label u).SubOf (H.nodes[u]'hu)

theorem SpanGraph.SubgraphOf.trans {G₁ G₂ G₃ : SpanGraph}
    (h₁ : G₁.SubgraphOf G₂) (h₂ : G₂.SubgraphOf G₃) : G₁.SubgraphOf G₃ :=
  ⟨Finset.Subset.trans h₁.1 h₂.1,
    fun u hu ↦ SpanNode.le_trans (h₁.2 u hu) (h₂.2 u (h₁.1 hu))⟩

theorem Heap.fullSpanGraph_subgraph_child {H : Heap} {r c : ℕ} (hr : r < H.len)
    (hc : c ∈ (H.nodes[r]'hr).children) :
    (H.fullSpanGraph c).SubgraphOf (H.fullSpanGraph r) := by
  refine ⟨fun u hu ↦ ?_, fun u _ ↦ SpanNode.le_refl _⟩
  exact H.reach_trans (H.child_mem_reach (H.mem_reach_self hr) hr hc) hu

theorem Heap.normSpanGraph_subOfHeap (H : Heap) (γ : RTy) {r : ℕ} (hr : r < H.len) :
    (H.normSpanGraph γ r).SubOfHeap H :=
  H.normSpanGraph_label_subOf γ hr

/-- Restricting a `SpanIso` on heap-compatible supergraphs to a full span subgraph. -/
theorem SpanIso.sub_fullSpanGraph {H₁ H₂ : Heap} {S₁ S₂ : SpanGraph}
    (φ : SpanIso S₁ S₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < H₁.len) (hr₂ : r₂ < H₂.len)
    (hsub₁ : (H₁.fullSpanGraph r₁).SubgraphOf S₁)
    (hsub₂ : (H₂.fullSpanGraph r₂).SubgraphOf S₂)
    (hmap : φ.toFun r₁ = r₂) :
    (∀ u ∈ (H₁.fullSpanGraph r₁).verts, φ.toFun u ∈ (H₂.fullSpanGraph r₂).verts) ∧
    (∀ v ∈ (H₂.fullSpanGraph r₂).verts, φ.invFun v ∈ (H₁.fullSpanGraph r₁).verts) ∧
    (∀ u ∈ (H₁.fullSpanGraph r₁).verts,
      ((H₁.fullSpanGraph r₁).label u).map φ.toFun =
        (H₂.fullSpanGraph r₂).label (φ.toFun u)) := by
  induction r₁ using Nat.strong_induction_on generalizing r₂ with
  | ind r₁ ih =>
    have hr₁_mem : r₁ ∈ (H₁.fullSpanGraph r₁).verts := H₁.mem_reach_self hr₁
    have hr₂_mem : r₂ ∈ (H₂.fullSpanGraph r₂).verts := H₂.mem_reach_self hr₂
    have hr₁_S : r₁ ∈ S₁.verts := hsub₁.1 hr₁_mem
    have hr₂_S : r₂ ∈ S₂.verts := hsub₂.1 hr₂_mem
    have hlb₁ : S₁.label r₁ = (H₁.nodes[r₁]'hr₁).toSpanNode := by
      have hle := hsub₁.2 r₁ hr₁_mem
      simp only [Heap.fullSpanGraph_label,
        List.getElem?_eq_getElem hr₁] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hlb₂ : S₂.label r₂ = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have hle := hsub₂.2 r₂ hr₂_mem
      simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hr₂] at hle
      exact SpanNode.eq_toSpanNode_of_le hle
    have hnd_eq : (H₁.nodes[r₁]'hr₁).toSpanNode.map φ.toFun = (H₂.nodes[r₂]'hr₂).toSpanNode := by
      have h := φ.map_label r₁ hr₁_S
      rw [hlb₁, hmap, hlb₂] at h
      exact h
    have hinv_r : φ.invFun r₂ = r₁ := by rw [← hmap, φ.left_inv r₁ hr₁_S]
    cases hnd₁ : H₁.nodes[r₁]'hr₁ <;> cases hnd₂ : H₂.nodes[r₂]'hr₂
    all_goals rw [hnd₁, hnd₂] at hnd_eq
    all_goals simp only [VNode.toSpanNode_unit, VNode.toSpanNode_inj, VNode.toSpanNode_pair,
                VNode.toSpanNode_constr, SpanNode.map_unit, SpanNode.map_inj, SpanNode.map_pair,
                SpanNode.map_constr, Option.map_some] at hnd_eq
    all_goals try (cases hnd_eq; done)
    · -- unit / unit
      have hv₁ : (H₁.fullSpanGraph r₁).verts = {r₁} := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₁.reach_eq hr₁, hnd₁]
      have hv₂ : (H₂.fullSpanGraph r₂).verts = {r₂} := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₂.reach_eq hr₂, hnd₂]
      refine ⟨fun u hu ↦ by rw [hv₁, Finset.mem_singleton] at hu; subst hu; rw [hv₂]; simp [hmap],
        fun v hv ↦ by rw [hv₂, Finset.mem_singleton] at hv; subst hv; rw [hv₁]; simp [hinv_r],
        fun u hu ↦ by
          rw [hv₁, Finset.mem_singleton] at hu; subst hu
          simp [List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂, hnd₁, hnd₂, hmap]⟩
    · -- inj / inj
      rename_i b₁ t₁ t₂ c₁ b₂ t₁' t₂' c₂
      injection hnd_eq with hb ht1 ht2 hc
      injection hc with hfc
      subst hb; subst ht1; subst ht2
      have hc₁_lt : c₁ < r₁ := H₁.acyclic r₁ hr₁ c₁ (by simp [hnd₁])
      have hc₁_len : c₁ < H₁.len := Nat.lt_trans hc₁_lt hr₁
      have hc₂_lt : c₂ < r₂ := H₂.acyclic r₂ hr₂ c₂ (by simp [hnd₂])
      have hc₂_len : c₂ < H₂.len := Nat.lt_trans hc₂_lt hr₂
      obtain ⟨hm1, hm2, hlb⟩ := ih c₁ hc₁_lt hc₁_len hc₂_len
        ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
        ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfc
      have hv₁ : (H₁.fullSpanGraph r₁).verts = insert r₁ (H₁.fullSpanGraph c₁).verts := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₁.reach_eq hr₁, hnd₁]
      have hv₂ : (H₂.fullSpanGraph r₂).verts = insert r₂ (H₂.fullSpanGraph c₂).verts := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₂.reach_eq hr₂, hnd₂]
      refine ⟨fun u hu ↦ by
          rw [hv₁, Finset.mem_insert] at hu; rw [hv₂, Finset.mem_insert]
          exact hu.elim (fun h ↦ Or.inl (h ▸ hmap)) (fun h ↦ Or.inr (hm1 u h)),
        fun v hv ↦ by
          rw [hv₂, Finset.mem_insert] at hv; rw [hv₁, Finset.mem_insert]
          exact hv.elim (fun h ↦ Or.inl (h ▸ hinv_r)) (fun h ↦ Or.inr (hm2 v h)),
        fun u hu ↦ by
          rw [hv₁, Finset.mem_insert] at hu
          rcases hu with rfl | hc
          · simp [List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂, hnd₁, hnd₂, hmap, hfc]
          · exact hlb u hc⟩
    · -- pair / pair
      rename_i t₁ t₂ a₁ b₁ t₁' t₂' a₂ b₂
      injection hnd_eq with ht1 ht2 ha hb
      injection ha with hfa; injection hb with hfb
      subst ht1; subst ht2
      have ha₁_lt : a₁ < r₁ := H₁.acyclic r₁ hr₁ a₁ (by simp [hnd₁])
      have hb₁_lt : b₁ < r₁ := H₁.acyclic r₁ hr₁ b₁ (by simp [hnd₁])
      have ha₂_lt : a₂ < r₂ := H₂.acyclic r₂ hr₂ a₂ (by simp [hnd₂])
      have hb₂_lt : b₂ < r₂ := H₂.acyclic r₂ hr₂ b₂ (by simp [hnd₂])
      obtain ⟨hma1, hma2, hlba⟩ := ih a₁ ha₁_lt (Nat.lt_trans ha₁_lt hr₁) (Nat.lt_trans ha₂_lt hr₂)
        ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
        ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfa
      obtain ⟨hmb1, hmb2, hlbb⟩ := ih b₁ hb₁_lt (Nat.lt_trans hb₁_lt hr₁) (Nat.lt_trans hb₂_lt hr₂)
        ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
        ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfb
      have hv₁ : (H₁.fullSpanGraph r₁).verts =
          insert r₁ ((H₁.fullSpanGraph a₁).verts ∪ (H₁.fullSpanGraph b₁).verts) := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₁.reach_eq hr₁, hnd₁]
      have hv₂ : (H₂.fullSpanGraph r₂).verts =
          insert r₂ ((H₂.fullSpanGraph a₂).verts ∪ (H₂.fullSpanGraph b₂).verts) := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₂.reach_eq hr₂, hnd₂]
      refine ⟨fun u hu ↦ by
          rw [hv₁, Finset.mem_insert, Finset.mem_union] at hu
          rw [hv₂, Finset.mem_insert, Finset.mem_union]
          rcases hu with rfl | h1 | h2
          · exact Or.inl hmap
          · exact Or.inr (Or.inl (hma1 u h1))
          · exact Or.inr (Or.inr (hmb1 u h2)),
        fun v hv ↦ by
          rw [hv₂, Finset.mem_insert, Finset.mem_union] at hv
          rw [hv₁, Finset.mem_insert, Finset.mem_union]
          rcases hv with rfl | h1 | h2
          · exact Or.inl hinv_r
          · exact Or.inr (Or.inl (hma2 v h1))
          · exact Or.inr (Or.inr (hmb2 v h2)),
        fun u hu ↦ by
          rw [hv₁, Finset.mem_insert, Finset.mem_union] at hu
          rcases hu with rfl | h1 | h2
          · simp [List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂, hnd₁, hnd₂, hmap, hfa,
              hfb]
          · exact hlba u h1
          · exact hlbb u h2⟩
    · -- constr / constr
      rename_i P₁ c₁ P₂ c₂
      injection hnd_eq with hP hfc
      subst hP
      have hc₁_lt : c₁ < r₁ := H₁.acyclic r₁ hr₁ c₁ (by simp [hnd₁])
      have hc₂_lt : c₂ < r₂ := H₂.acyclic r₂ hr₂ c₂ (by simp [hnd₂])
      obtain ⟨hm1, hm2, hlb⟩ := ih c₁ hc₁_lt (Nat.lt_trans hc₁_lt hr₁) (Nat.lt_trans hc₂_lt hr₂)
        ((H₁.fullSpanGraph_subgraph_child hr₁ (by simp [hnd₁])).trans hsub₁)
        ((H₂.fullSpanGraph_subgraph_child hr₂ (by simp [hnd₂])).trans hsub₂) hfc
      have hv₁ : (H₁.fullSpanGraph r₁).verts = insert r₁ (H₁.fullSpanGraph c₁).verts := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₁.reach_eq hr₁, hnd₁]
      have hv₂ : (H₂.fullSpanGraph r₂).verts = insert r₂ (H₂.fullSpanGraph c₂).verts := by
        simp only [Heap.fullSpanGraph_verts]; rw [H₂.reach_eq hr₂, hnd₂]
      refine ⟨fun u hu ↦ by
          rw [hv₁, Finset.mem_insert] at hu; rw [hv₂, Finset.mem_insert]
          exact hu.elim (fun h ↦ Or.inl (h ▸ hmap)) (fun h ↦ Or.inr (hm1 u h)),
        fun v hv ↦ by
          rw [hv₂, Finset.mem_insert] at hv; rw [hv₁, Finset.mem_insert]
          exact hv.elim (fun h ↦ Or.inl (h ▸ hinv_r)) (fun h ↦ Or.inr (hm2 v h)),
        fun u hu ↦ by
          rw [hv₁, Finset.mem_insert] at hu
          rcases hu with rfl | hc
          · simp [List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂, hnd₁, hnd₂, hmap, hfc]
          · exact hlb u hc⟩

/-- Subgraph inclusion for mixed product components inside a product `normSpanGraph`. -/
theorem Heap.normSpanGraph_prod_subgraph_left {H : Heap} {γ₁ γ₂ : RTy} {r c₁ c₂ : ℕ}
    {t₁ t₂ : NormTy} (hr : r < H.len) (hnd : H.nodes[r]'hr = .pair t₁ t₂ c₁ c₂) :
    (H.normSpanGraph γ₁ c₁).SubgraphOf (H.normSpanGraph (.prod γ₁ γ₂) r) := by
  by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
  · have hn' := hn; simp only [
                      RTy.isNormal_prod,
                        Bool.and_eq_true] at hn'
    rw [H.normSpanGraph_of_isNormal hn r, H.normSpanGraph_of_isNormal hn'.1 c₁]
    exact H.fullSpanGraph_subgraph_child hr (by simp [hnd])
  · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
    · have hs' := hs; simp only [
      RTy.isSafe_prod, Bool.and_eq_true] at hs'
      rw [H.normSpanGraph_of_isSafe hs r, H.normSpanGraph_of_isSafe hs'.1 c₁]
      exact ⟨Finset.Subset.rfl, fun u hu ↦ by simp at hu⟩
    · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
      have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
      obtain ⟨hv, _, hlb⟩ := H.normSpanGraph_prod_pair hn' hs' hr hnd
      have hc₁ : c₁ < H.len :=
        Nat.lt_trans (H.acyclic r hr c₁ (by simp [hnd])) hr
      have hc₂ : c₂ < H.len :=
        Nat.lt_trans (H.acyclic r hr c₂ (by simp [hnd])) hr
      refine ⟨fun u hu ↦ by rw [hv]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu),
        fun u hu ↦ ?_⟩
      have hne : u ≠ r := by
        have hlt := H.acyclic r hr c₁ (by simp [hnd])
        have hle := H.reach_le (H.normSpanGraph_verts_subset_reach γ₁ c₁ hu)
        omega
      rw [hlb u]; simp only [hne, ↓reduceIte, hu]
      split_ifs with hu₂
      · obtain ⟨_, hs₁⟩ := H.normSpanGraph_label_subOf γ₁ hc₁ u hu
        obtain ⟨_, hs₂⟩ := H.normSpanGraph_label_subOf γ₂ hc₂ u hu₂
        exact SpanNode.le_union_left hs₁ hs₂
      · exact SpanNode.le_refl _

/-- Subgraph inclusion for the right component inside a product `normSpanGraph`. -/
theorem Heap.normSpanGraph_prod_subgraph_right {H : Heap} {γ₁ γ₂ : RTy} {r c₁ c₂ : ℕ}
    {t₁ t₂ : NormTy} (hr : r < H.len) (hnd : H.nodes[r]'hr = .pair t₁ t₂ c₁ c₂) :
    (H.normSpanGraph γ₂ c₂).SubgraphOf (H.normSpanGraph (.prod γ₁ γ₂) r) := by
  by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
  · have hn' := hn; simp only [
                      RTy.isNormal_prod,
                        Bool.and_eq_true] at hn'
    rw [H.normSpanGraph_of_isNormal hn r, H.normSpanGraph_of_isNormal hn'.2 c₂]
    exact H.fullSpanGraph_subgraph_child hr (by simp [hnd])
  · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
    · have hs' := hs; simp only [
      RTy.isSafe_prod, Bool.and_eq_true] at hs'
      rw [H.normSpanGraph_of_isSafe hs r, H.normSpanGraph_of_isSafe hs'.2 c₂]
      exact ⟨Finset.Subset.rfl, fun u hu ↦ by simp at hu⟩
    · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
      have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
      obtain ⟨hv, _, hlb⟩ := H.normSpanGraph_prod_pair hn' hs' hr hnd
      have hc₁ : c₁ < H.len :=
        Nat.lt_trans (H.acyclic r hr c₁ (by simp [hnd])) hr
      have hc₂ : c₂ < H.len :=
        Nat.lt_trans (H.acyclic r hr c₂ (by simp [hnd])) hr
      refine ⟨fun u hu ↦ by rw [hv]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hu),
        fun u hu ↦ ?_⟩
      have hne : u ≠ r := by
        have hlt := H.acyclic r hr c₂ (by simp [hnd])
        have hle := H.reach_le (H.normSpanGraph_verts_subset_reach γ₂ c₂ hu)
        omega
      rw [hlb u]; simp only [hne, ↓reduceIte]
      split_ifs with hu₁
      · obtain ⟨_, hs₁⟩ := H.normSpanGraph_label_subOf γ₁ hc₁ u hu₁
        obtain ⟨_, hs₂⟩ := H.normSpanGraph_label_subOf γ₂ hc₂ u hu
        exact SpanNode.le_union_right hs₁ hs₂
      · exact SpanNode.le_refl _

/-- Subgraph inclusion for the payload of an injection inside a sum `normSpanGraph`. -/
theorem Heap.normSpanGraph_sum_subgraph {H : Heap} {γ₁ γ₂ : RTy} {r c : ℕ} {b : Bool}
    {t₁ t₂ : NormTy} (hr : r < H.len) (hnd : H.nodes[r]'hr = .inj b t₁ t₂ c) :
    (H.normSpanGraph (if b then γ₁ else γ₂) c).SubgraphOf (H.normSpanGraph (.sum γ₁ γ₂) r) := by
  by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
  · have hn' := hn; simp only [
                      RTy.isNormal_sum,
                        Bool.and_eq_true] at hn'
    have hnb : (if b then γ₁ else γ₂).isNormal = true := by cases b <;> simp [hn']
    rw [H.normSpanGraph_of_isNormal hn r, H.normSpanGraph_of_isNormal hnb c]
    exact H.fullSpanGraph_subgraph_child hr (by simp [hnd])
  · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
    · have hs' := hs; simp only [
      RTy.isSafe_sum, Bool.and_eq_true] at hs'
      have hsb : (if b then γ₁ else γ₂).isSafe = true := by cases b <;> simp [hs']
      rw [H.normSpanGraph_of_isSafe hs r, H.normSpanGraph_of_isSafe hsb c]
      exact ⟨Finset.Subset.rfl, fun u hu ↦ by simp at hu⟩
    · have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
      have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
      obtain ⟨hv, _, hlb⟩ := H.normSpanGraph_sum_inj hn' hs' hr hnd
      refine ⟨fun u hu ↦ by rw [hv]; exact Finset.mem_insert_of_mem hu, fun u hu ↦ ?_⟩
      have hne : u ≠ r := by
        have hlt := H.acyclic r hr c (by simp [hnd])
        have hle := H.reach_le (H.normSpanGraph_verts_subset_reach _ c hu)
        omega
      rw [hlb u]; simp only [hne, ↓reduceIte]; exact SpanNode.le_refl _

/-- Restricting a `SpanIso` on heap-compatible supergraphs to any embedded `normSpanGraph`. -/
theorem SpanIso.sub_normSpanGraph {H₁ H₂ : Heap} {S₁ S₂ : SpanGraph}
    (hS₂ : S₂.SubOfHeap H₂) (φ : SpanIso S₁ S₂)
    {γ : RTy} {r₁ r₂ : ℕ} (hr₁ : H₁.HasType r₁ γ.toNorm) (hr₂ : H₂.HasType r₂ γ.toNorm)
    (hsub₁ : (H₁.normSpanGraph γ r₁).SubgraphOf S₁)
    (hsub₂ : (H₂.normSpanGraph γ r₂).SubgraphOf S₂)
    (hroot : (H₁.normSpanGraph γ r₁).root.map φ.toFun = (H₂.normSpanGraph γ r₂).root) :
    (∀ u ∈ (H₁.normSpanGraph γ r₁).verts, φ.toFun u ∈ (H₂.normSpanGraph γ r₂).verts) ∧
    (∀ v ∈ (H₂.normSpanGraph γ r₂).verts, φ.invFun v ∈ (H₁.normSpanGraph γ r₁).verts) ∧
    (∀ u ∈ (H₁.normSpanGraph γ r₁).verts,
      ((H₁.normSpanGraph γ r₁).label u).map φ.toFun =
        (H₂.normSpanGraph γ r₂).label (φ.toFun u)) := by
  induction γ generalizing r₁ r₂ with
  | normUnit | normMu _ =>
    rw [H₁.normSpanGraph_of_isNormal rfl r₁] at hsub₁ hroot ⊢
    rw [H₂.normSpanGraph_of_isNormal rfl r₂] at hsub₂ hroot ⊢
    simp only [Heap.fullSpanGraph_root,
      hr₁.lt_len, hr₂.lt_len, ↓reduceIte, Option.map_some, Option.some.injEq] at hroot
    exact φ.sub_fullSpanGraph hr₁.lt_len hr₂.lt_len hsub₁ hsub₂ hroot
  | safeUnit | safeMu _ =>
    rw [H₁.normSpanGraph_of_isSafe rfl r₁, H₂.normSpanGraph_of_isSafe rfl r₂]
    simp
  | sum γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · rw [H₁.normSpanGraph_of_isNormal hn r₁] at hsub₁ hroot ⊢
      rw [H₂.normSpanGraph_of_isNormal hn r₂] at hsub₂ hroot ⊢
      simp only [Heap.fullSpanGraph_root,
        hr₁.lt_len, hr₂.lt_len, ↓reduceIte, Option.map_some, Option.some.injEq] at hroot
      exact φ.sub_fullSpanGraph hr₁.lt_len hr₂.lt_len hsub₁ hsub₂ hroot
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H₁.normSpanGraph_of_isSafe hs r₁, H₂.normSpanGraph_of_isSafe hs r₂]
        simp
      · have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        have hl1 := hr₁.lt_len; have hl2 := hr₂.lt_len
        have hw1 := hr₁; rw [H₁.hasType_eq hl1] at hw1
        have hw2 := hr₂; rw [H₂.hasType_eq hl2] at hw2
        cases hnd₁ : H₁.nodes[r₁]'hl1 with
        | inj b₁ t₁ t₂ c₁ =>
          cases hnd₂ : H₂.nodes[r₂]'hl2 with
          | inj b₂ t₁' t₂' c₂ =>
            rw [hnd₁] at hw1; rw [hnd₂] at hw2
            simp only [
              RTy.toNorm_sum, NormTy.sum.injEq] at hw1 hw2
            obtain ⟨⟨rfl, rfl⟩, hc₁_ty⟩ := hw1
            obtain ⟨⟨rfl, rfl⟩, hc₂_ty⟩ := hw2
            obtain ⟨hv₁, hrt₁, hlb₁⟩ := H₁.normSpanGraph_sum_inj hn' hs' hl1 hnd₁
            obtain ⟨hv₂, hrt₂, hlb₂⟩ := H₂.normSpanGraph_sum_inj hn' hs' hl2 hnd₂
            rw [hrt₁, hrt₂, Option.map_some, Option.some.injEq] at hroot
            have hr₁_v : r₁ ∈ (H₁.normSpanGraph (.sum γ₁ γ₂) r₁).verts := by rw [hv₁]; simp
            have hr₂_v : r₂ ∈ (H₂.normSpanGraph (.sum γ₁ γ₂) r₂).verts := by rw [hv₂]; simp
            have hinv_r : φ.invFun r₂ = r₁ := by rw [← hroot, φ.left_inv r₁ (hsub₁.1 hr₁_v)]
            have hle₁ := hsub₁.2 r₁ hr₁_v
            have hle₂ := hsub₂.2 r₂ hr₂_v
            rw [hlb₁ r₁] at hle₁; rw [hlb₂ r₂] at hle₂
            simp only [↓reduceIte] at hle₁ hle₂
            have hml := φ.map_label r₁ (hsub₁.1 hr₁_v)
            rw [hroot] at hml
            obtain ⟨_, hsS₂⟩ := hS₂ r₂ (hsub₂.1 hr₂_v)
            cases hS1r : S₁.label r₁ with
            | inj bs1 _ _ cs1 =>
              rw [hS1r] at hle₁ hml
              simp only [SpanNode.le_inj_iff] at hle₁
              rw [← hml] at hle₂ hsS₂
              simp only [SpanNode.map_inj,
                SpanNode.le_inj_iff,
                hnd₂] at hle₂ hsS₂
              have hbeq : b₁ = b₂ := hle₁.1.trans hle₂.1.symm
              subst hbeq
              have hc₁_ty' : H₁.HasType c₁ (if b₁ then γ₁ else γ₂).toNorm := by
                cases b₁ <;> exact hc₁_ty
              have hc₂_ty' : H₂.HasType c₂ (if b₁ then γ₁ else γ₂).toNorm := by
                cases b₁ <;> exact hc₂_ty
              have hrt_c : (H₁.normSpanGraph (if b₁ then γ₁ else γ₂) c₁).root.map φ.toFun =
                  (H₂.normSpanGraph (if b₁ then γ₁ else γ₂) c₂).root := by
                rw [H₁.normSpanGraph_root_of_hasType hc₁_ty',
                  H₂.normSpanGraph_root_of_hasType hc₂_ty']
                by_cases hsb : (if b₁ then γ₁ else γ₂).isSafe = true
                · simp [hsb]
                · simp only [eq_false hsb, ↓reduceIte, Option.map_some, Option.some.injEq]
                  have hcs1 : cs1 = some c₁ := by
                    apply hle₁.2.2.2 c₁
                    rw [H₁.normSpanGraph_root_of_hasType hc₁_ty']; simp [hsb]
                  exact hsS₂.2.2.2 (φ.toFun c₁) (by simp [hcs1])
              have hih :
                  (∀ u ∈ (H₁.normSpanGraph (if b₁ then γ₁ else γ₂) c₁).verts,
                    φ.toFun u ∈ (H₂.normSpanGraph (if b₁ then γ₁ else γ₂) c₂).verts) ∧
                  (∀ v ∈ (H₂.normSpanGraph (if b₁ then γ₁ else γ₂) c₂).verts,
                    φ.invFun v ∈ (H₁.normSpanGraph (if b₁ then γ₁ else γ₂) c₁).verts) ∧
                  (∀ u ∈ (H₁.normSpanGraph (if b₁ then γ₁ else γ₂) c₁).verts,
                    ((H₁.normSpanGraph (if b₁ then γ₁ else γ₂) c₁).label u).map φ.toFun =
                      (H₂.normSpanGraph (if b₁ then γ₁ else γ₂) c₂).label (φ.toFun u)) := by
                have hs1c := (H₁.normSpanGraph_sum_subgraph hl1 hnd₁).trans hsub₁
                have hs2c := (H₂.normSpanGraph_sum_subgraph hl2 hnd₂).trans hsub₂
                cases b₁
                · exact ih₂ hc₁_ty hc₂_ty hs1c hs2c hrt_c
                · exact ih₁ hc₁_ty hc₂_ty hs1c hs2c hrt_c
              obtain ⟨hm1, hm2, hlbc⟩ := hih
              refine ⟨fun u hu ↦ by
                  rw [hv₁, Finset.mem_insert] at hu; rw [hv₂, Finset.mem_insert]
                  exact hu.elim (fun h ↦ Or.inl (h ▸ hroot)) (fun h ↦ Or.inr (hm1 u h)),
                fun v hv ↦ by
                  rw [hv₂, Finset.mem_insert] at hv; rw [hv₁, Finset.mem_insert]
                  exact hv.elim (fun h ↦ Or.inl (h ▸ hinv_r)) (fun h ↦ Or.inr (hm2 v h)),
                fun u hu ↦ by
                  rw [hv₁, Finset.mem_insert] at hu
                  rcases hu with rfl | hc
                  · rw [hlb₁ u, hroot, hlb₂ r₂]
                    simp only [↓reduceIte, SpanNode.map_inj,
                      hrt_c]
                  · have hne1 : u ≠ r₁ := by
                      have hlt := H₁.acyclic r₁ hl1 c₁ (by simp [hnd₁])
                      have hle := H₁.reach_le (H₁.normSpanGraph_verts_subset_reach _ c₁ hc)
                      omega
                    have hne2 : φ.toFun u ≠ r₂ := by
                      have hlt := H₂.acyclic r₂ hl2 c₂ (by simp [hnd₂])
                      have hle := H₂.reach_le (H₂.normSpanGraph_verts_subset_reach _ c₂ (hm1 u hc))
                      omega
                    rw [hlb₁ u, hlb₂ (φ.toFun u)]
                    simp only [hne1, hne2, ↓reduceIte]
                    exact hlbc u hc⟩
            | _ => rw [hS1r] at hle₁; exact False.elim hle₁
          | _ => rw [hnd₂] at hw2; simp at hw2
        | _ => rw [hnd₁] at hw1; simp at hw1
  | prod γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · rw [H₁.normSpanGraph_of_isNormal hn r₁] at hsub₁ hroot ⊢
      rw [H₂.normSpanGraph_of_isNormal hn r₂] at hsub₂ hroot ⊢
      simp only [Heap.fullSpanGraph_root,
        hr₁.lt_len, hr₂.lt_len, ↓reduceIte, Option.map_some, Option.some.injEq] at hroot
      exact φ.sub_fullSpanGraph hr₁.lt_len hr₂.lt_len hsub₁ hsub₂ hroot
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H₁.normSpanGraph_of_isSafe hs r₁, H₂.normSpanGraph_of_isSafe hs r₂]
        simp
      · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        have hl1 := hr₁.lt_len; have hl2 := hr₂.lt_len
        have hw1 := hr₁; rw [H₁.hasType_eq hl1] at hw1
        have hw2 := hr₂; rw [H₂.hasType_eq hl2] at hw2
        cases hnd₁ : H₁.nodes[r₁]'hl1 with
        | pair t₁ t₂ a₁ b₁ =>
          cases hnd₂ : H₂.nodes[r₂]'hl2 with
          | pair t₁' t₂' a₂ b₂ =>
            rw [hnd₁] at hw1; rw [hnd₂] at hw2
            simp only [
              RTy.toNorm_prod, NormTy.prod.injEq] at hw1 hw2
            obtain ⟨⟨rfl, rfl⟩, ha₁_ty, hb₁_ty⟩ := hw1
            obtain ⟨⟨rfl, rfl⟩, ha₂_ty, hb₂_ty⟩ := hw2
            obtain ⟨hv₁, hrt₁, hlb₁⟩ := H₁.normSpanGraph_prod_pair hn' hs' hl1 hnd₁
            obtain ⟨hv₂, hrt₂, hlb₂⟩ := H₂.normSpanGraph_prod_pair hn' hs' hl2 hnd₂
            rw [hrt₁, hrt₂, Option.map_some, Option.some.injEq] at hroot
            have hr₁_v : r₁ ∈ (H₁.normSpanGraph (.prod γ₁ γ₂) r₁).verts := by rw [hv₁]; simp
            have hr₂_v : r₂ ∈ (H₂.normSpanGraph (.prod γ₁ γ₂) r₂).verts := by rw [hv₂]; simp
            have hinv_r : φ.invFun r₂ = r₁ := by rw [← hroot, φ.left_inv r₁ (hsub₁.1 hr₁_v)]
            have hle₁ := hsub₁.2 r₁ hr₁_v
            rw [hlb₁ r₁] at hle₁; simp only [↓reduceIte] at hle₁
            have hml := φ.map_label r₁ (hsub₁.1 hr₁_v); rw [hroot] at hml
            obtain ⟨_, hsS₂⟩ := hS₂ r₂ (hsub₂.1 hr₂_v)
            cases hS1r : S₁.label r₁ with
            | pair _ _ pa1 pb1 =>
              rw [hS1r] at hle₁ hml
              simp only [
                SpanNode.le_pair_iff] at hle₁
              rw [← hml] at hsS₂
              simp only [SpanNode.map_pair,
                hnd₂] at hsS₂
              have hrt_a : (H₁.normSpanGraph γ₁ a₁).root.map φ.toFun =
                  (H₂.normSpanGraph γ₁ a₂).root := by
                rw [H₁.normSpanGraph_root_of_hasType ha₁_ty,
                  H₂.normSpanGraph_root_of_hasType ha₂_ty]
                by_cases hsa : γ₁.isSafe = true
                · simp [hsa]
                · simp only [eq_false hsa, ↓reduceIte, Option.map_some, Option.some.injEq]
                  have hpa1 : pa1 = some a₁ := by
                    apply hle₁.2.2.1 a₁
                    rw [H₁.normSpanGraph_root_of_hasType ha₁_ty]; simp [hsa]
                  exact hsS₂.2.2.1 (φ.toFun a₁) (by simp [hpa1])
              have hrt_b : (H₁.normSpanGraph γ₂ b₁).root.map φ.toFun =
                  (H₂.normSpanGraph γ₂ b₂).root := by
                rw [H₁.normSpanGraph_root_of_hasType hb₁_ty,
                  H₂.normSpanGraph_root_of_hasType hb₂_ty]
                by_cases hsb : γ₂.isSafe = true
                · simp [hsb]
                · simp only [eq_false hsb, ↓reduceIte, Option.map_some, Option.some.injEq]
                  have hpb1 : pb1 = some b₁ := by
                    apply hle₁.2.2.2 b₁
                    rw [H₁.normSpanGraph_root_of_hasType hb₁_ty]; simp [hsb]
                  exact hsS₂.2.2.2 (φ.toFun b₁) (by simp [hpb1])
              obtain ⟨hma1, hma2, hlba⟩ := ih₁ ha₁_ty ha₂_ty
                ((H₁.normSpanGraph_prod_subgraph_left hl1 hnd₁).trans hsub₁)
                ((H₂.normSpanGraph_prod_subgraph_left hl2 hnd₂).trans hsub₂) hrt_a
              obtain ⟨hmb1, hmb2, hlbb⟩ := ih₂ hb₁_ty hb₂_ty
                ((H₁.normSpanGraph_prod_subgraph_right hl1 hnd₁).trans hsub₁)
                ((H₂.normSpanGraph_prod_subgraph_right hl2 hnd₂).trans hsub₂) hrt_b
              refine ⟨fun u hu ↦ by
                  rw [hv₁, Finset.mem_insert, Finset.mem_union] at hu
                  rw [hv₂, Finset.mem_insert, Finset.mem_union]
                  rcases hu with rfl | h1 | h2
                  · exact Or.inl hroot
                  · exact Or.inr (Or.inl (hma1 u h1))
                  · exact Or.inr (Or.inr (hmb1 u h2)),
                fun v hv ↦ by
                  rw [hv₂, Finset.mem_insert, Finset.mem_union] at hv
                  rw [hv₁, Finset.mem_insert, Finset.mem_union]
                  rcases hv with rfl | h1 | h2
                  · exact Or.inl hinv_r
                  · exact Or.inr (Or.inl (hma2 v h1))
                  · exact Or.inr (Or.inr (hmb2 v h2)),
                fun u hu ↦ by
                  rw [hv₁, Finset.mem_insert, Finset.mem_union] at hu
                  rcases hu with rfl | h1 | h2
                  · rw [hlb₁ u, hroot, hlb₂ r₂]
                    simp only [↓reduceIte, SpanNode.map_pair,
                      hrt_a, hrt_b]
                  · have hne1 : u ≠ r₁ := by
                      have hlt := H₁.acyclic r₁ hl1 a₁ (by simp [hnd₁])
                      have hle := H₁.reach_le (H₁.normSpanGraph_verts_subset_reach _ a₁ h1)
                      omega
                    have hne2 : φ.toFun u ≠ r₂ := by
                      have hlt := H₂.acyclic r₂ hl2 a₂ (by simp [hnd₂])
                      have hle := H₂.reach_le
                        (H₂.normSpanGraph_verts_subset_reach _ a₂ (hma1 u h1))
                      omega
                    rw [hlb₁ u, hlb₂ (φ.toFun u)]
                    simp only [hne1, hne2, ↓reduceIte, h1, hma1 u h1]
                    by_cases h2 : u ∈ (H₁.normSpanGraph γ₂ b₁).verts
                    · simp only [h2, hmb1 u h2, ↓reduceIte]
                      obtain ⟨_, hsu1⟩ := H₁.normSpanGraph_label_subOf γ₁ ha₁_ty.lt_len u h1
                      obtain ⟨_, hsu2⟩ := H₁.normSpanGraph_label_subOf γ₂ hb₁_ty.lt_len u h2
                      rw [SpanNode.map_union_of_subOf hsu1 hsu2, hlba u h1, hlbb u h2]
                    · have hnot2 : φ.toFun u ∉ (H₂.normSpanGraph γ₂ b₂).verts := by
                        intro hm
                        have hb := hmb2 (φ.toFun u) hm
                        have huS : u ∈ S₁.verts := hsub₁.1 (by
                          rw [hv₁]
                          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
                        rw [φ.left_inv u huS] at hb; exact h2 hb
                      simp only [eq_false h2, eq_false hnot2, ↓reduceIte]; exact hlba u h1
                  · have hne1 : u ≠ r₁ := by
                      have hlt := H₁.acyclic r₁ hl1 b₁ (by simp [hnd₁])
                      have hle := H₁.reach_le (H₁.normSpanGraph_verts_subset_reach _ b₁ h2)
                      omega
                    have hne2 : φ.toFun u ≠ r₂ := by
                      have hlt := H₂.acyclic r₂ hl2 b₂ (by simp [hnd₂])
                      have hle := H₂.reach_le
                        (H₂.normSpanGraph_verts_subset_reach _ b₂ (hmb1 u h2))
                      omega
                    rw [hlb₁ u, hlb₂ (φ.toFun u)]
                    simp only [hne1, hne2, ↓reduceIte]
                    by_cases h1 : u ∈ (H₁.normSpanGraph γ₁ a₁).verts
                    · simp only [h1, hma1 u h1, h2, hmb1 u h2, ↓reduceIte]
                      obtain ⟨_, hsu1⟩ := H₁.normSpanGraph_label_subOf γ₁ ha₁_ty.lt_len u h1
                      obtain ⟨_, hsu2⟩ := H₁.normSpanGraph_label_subOf γ₂ hb₁_ty.lt_len u h2
                      rw [SpanNode.map_union_of_subOf hsu1 hsu2, hlba u h1, hlbb u h2]
                    · have hnot1 : φ.toFun u ∉ (H₂.normSpanGraph γ₁ a₂).verts := by
                        intro hm
                        have ha := hma2 (φ.toFun u) hm
                        have huS : u ∈ S₁.verts := hsub₁.1 (by
                          rw [hv₁]
                          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2))
                        rw [φ.left_inv u huS] at ha; exact h1 ha
                      simp only [eq_false h1, eq_false hnot1, ↓reduceIte]; exact hlbb u h2⟩
            | unit | inj _ _ _ _ | constr _ _ => rw [hS1r] at hle₁; exact False.elim hle₁
          | unit | inj _ _ _ _ | constr _ _ => rw [hnd₂] at hw2; simp at hw2
        | unit | inj _ _ _ _ | constr _ _ => rw [hnd₁] at hw1; simp at hw1

/-! ### Destructuring Lemmas for `MultiSpanIso` -/

/-- Projecting a pair item `(.prod γ₁ γ₂, r₁, r₂) ∈ items` extends `MultiSpanIso` to the
projected component without modifying `(toFun, invFun)`. -/
def MultiSpanIso.proj {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (fst : Bool) {γ₁ γ₂ : RTy} {r₁ r₂ a₁ b₁ a₂ b₂ : ℕ} {t₁ t₂ t₁' t₂' : NormTy}
    (hr₁ : H₁.HasType r₁ (RTy.prod γ₁ γ₂).toNorm)
    (hr₂ : H₂.HasType r₂ (RTy.prod γ₁ γ₂).toNorm)
    (hnd₁ : H₁.nodes[r₁]? = some (.pair t₁ t₂ a₁ b₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.pair t₁' t₂' a₂ b₂))
    (hmem : (.prod γ₁ γ₂, r₁, r₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso H₁ H₂
      (((if fst then γ₁ else γ₂), if fst then a₁ else b₁, if fst then a₂ else b₂) :: items) :=
  let h : (∀ u ∈ multiSpanVerts H₁
        ((((if fst then γ₁ else γ₂), if fst then a₁ else b₁, if fst then a₂ else b₂) :: items).map
          fun p ↦ (p.1, p.2.1)), φ.invFun (φ.toFun u) = u) ∧
      (∀ v ∈ multiSpanVerts H₂
        ((((if fst then γ₁ else γ₂), if fst then a₁ else b₁, if fst then a₂ else b₂) :: items).map
          fun p ↦ (p.1, p.2.2)), φ.toFun (φ.invFun v) = v) ∧
      (∀ p ∈ (((if fst then γ₁ else γ₂), if fst then a₁ else b₁, if fst then a₂ else b₂) :: items),
        let G₁ := H₁.normSpanGraph p.1 p.2.1
        let G₂ := H₂.normSpanGraph p.1 p.2.2
        (∀ u ∈ G₁.verts, φ.toFun u ∈ G₂.verts) ∧
        (∀ v ∈ G₂.verts, φ.invFun v ∈ G₁.verts) ∧
        G₁.root.map φ.toFun = G₂.root ∧
        (∀ u ∈ G₁.verts, (G₁.label u).map φ.toFun = G₂.label (φ.toFun u))) := by
    by_cases hs : (if fst then γ₁ else γ₂).isSafe = true
    · let ψ := φ.cons_safe hs (if fst then a₁ else b₁) (if fst then a₂ else b₂)
      exact ⟨by simpa [ψ] using ψ.left_inv, by simpa [ψ] using ψ.right_inv,
        by simpa [ψ] using ψ.item_iso⟩
    · have hsp : (RTy.prod γ₁ γ₂).isSafe = false := by
        cases h : (RTy.prod γ₁ γ₂).isSafe with
        | false => rfl
        | true =>
          simp only [
            RTy.isSafe_prod, Bool.and_eq_true] at h
          cases fst <;> simp [h] at hs
      have hl1 := hr₁.lt_len; have hl2 := hr₂.lt_len
      rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
      rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
      have hw1 := hr₁; rw [H₁.hasType_eq hl1, hnd₁] at hw1
      have hw2 := hr₂; rw [H₂.hasType_eq hl2, hnd₂] at hw2
      simp only [
        RTy.toNorm_prod, NormTy.prod.injEq] at hw1 hw2
      obtain ⟨⟨rfl, rfl⟩, ha₁_ty, hb₁_ty⟩ := hw1
      obtain ⟨⟨rfl, rfl⟩, ha₂_ty, hb₂_ty⟩ := hw2
      obtain ⟨_, _, hrt_p, hml_all⟩ := φ.item_iso _ hmem
      dsimp only at hrt_p hml_all
      rw [H₁.normSpanGraph_root_of_hasType hr₁, H₂.normSpanGraph_root_of_hasType hr₂] at hrt_p
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hrt_p
      have hsub₁ : (H₁.normSpanGraph (if fst then γ₁ else γ₂) (if fst then a₁ else b₁)).SubgraphOf
          (H₁.normSpanGraph (.prod γ₁ γ₂) r₁) := by
        cases fst
        · exact H₁.normSpanGraph_prod_subgraph_right hl1 hnd₁
        · exact H₁.normSpanGraph_prod_subgraph_left hl1 hnd₁
      have hsub₂ : (H₂.normSpanGraph (if fst then γ₁ else γ₂) (if fst then a₂ else b₂)).SubgraphOf
          (H₂.normSpanGraph (.prod γ₁ γ₂) r₂) := by
        cases fst
        · exact H₂.normSpanGraph_prod_subgraph_right hl2 hnd₂
        · exact H₂.normSpanGraph_prod_subgraph_left hl2 hnd₂
      have hc₁_ty : H₁.HasType (if fst then a₁ else b₁) (if fst then γ₁ else γ₂).toNorm := by
        cases fst <;> assumption
      have hc₂_ty : H₂.HasType (if fst then a₂ else b₂) (if fst then γ₁ else γ₂).toNorm := by
        cases fst <;> assumption
      have hrt_c : (H₁.normSpanGraph (if fst then γ₁ else γ₂)
          (if fst then a₁ else b₁)).root.map φ.toFun =
          (H₂.normSpanGraph (if fst then γ₁ else γ₂) (if fst then a₂ else b₂)).root := by
        rw [H₁.normSpanGraph_root_of_hasType hc₁_ty, H₂.normSpanGraph_root_of_hasType hc₂_ty]
        simp only [eq_false hs, ↓reduceIte, Option.map_some, Option.some.injEq]
        have hr₁_v : r₁ ∈ (H₁.normSpanGraph (.prod γ₁ γ₂) r₁).verts :=
          (H₁.normSpanGraph (.prod γ₁ γ₂) r₁).root_mem r₁
            (by rw [H₁.normSpanGraph_root_of_hasType hr₁]; simp [hsp])
        have hml := hml_all r₁ hr₁_v
        rw [hrt_p] at hml
        by_cases hnp : (RTy.prod γ₁ γ₂).isNormal = true
        · rw [H₁.normSpanGraph_of_isNormal hnp, H₂.normSpanGraph_of_isNormal hnp] at hml
          simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hl1,
            List.getElem?_eq_getElem hl2, hnd₁, hnd₂,
            VNode.toSpanNode_pair,
            SpanNode.map_pair,
            Option.map_some] at hml
          injection hml with _ _ ha hb
          cases fst
          · exact Option.some.inj hb
          · exact Option.some.inj ha
        · have hnp' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hnp
          rw [(H₁.normSpanGraph_prod_pair hnp' hsp hl1 hnd₁).2.2 r₁,
            (H₂.normSpanGraph_prod_pair hnp' hsp hl2 hnd₂).2.2 r₂] at hml
          simp only [↓reduceIte, SpanNode.map_pair] at hml
          injection hml with _ _ ha hb
          cases fst
          · rw [H₁.normSpanGraph_root_of_hasType hb₁_ty,
              H₂.normSpanGraph_root_of_hasType hb₂_ty] at hb
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            simp only [eq_false hs, ↓reduceIte, Option.map_some, Option.some.injEq] at hb
            exact hb
          · rw [H₁.normSpanGraph_root_of_hasType ha₁_ty,
              H₂.normSpanGraph_root_of_hasType ha₂_ty] at ha
            simp only [↓reduceIte] at hs
            simp only [eq_false hs, ↓reduceIte, Option.map_some, Option.some.injEq] at ha
            exact ha
      let hsi := φ.toSpanIso hmem
      obtain ⟨hm1, hm2, hlbc⟩ := hsi.sub_normSpanGraph
        (H₂.normSpanGraph_subOfHeap _ hl2)
        hc₁_ty hc₂_ty hsub₁ hsub₂ (by simpa [hsi] using hrt_c)
      simp only [hsi, MultiSpanIso.toSpanIso_toFun, MultiSpanIso.toSpanIso_invFun] at hm1 hm2 hlbc
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
        simp only [List.map_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr
            ⟨(.prod γ₁ γ₂, r₁), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₁.1 hqu⟩)
        · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
      · intro v hv
        rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
        simp only [List.map_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr
            ⟨(.prod γ₁ γ₂, r₂), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₂.1 hqv⟩)
        · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨hm1, hm2, hrt_c, hlbc⟩
        · exact φ.item_iso p hp
  ⟨φ.toFun, φ.invFun, h.1, h.2.1, h.2.2⟩

@[simp] theorem MultiSpanIso.proj_toFun {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (fst : Bool) {γ₁ γ₂ : RTy} {r₁ r₂ a₁ b₁ a₂ b₂ : ℕ} {t₁ t₂ t₁' t₂' : NormTy}
    (hr₁ : H₁.HasType r₁ (RTy.prod γ₁ γ₂).toNorm)
    (hr₂ : H₂.HasType r₂ (RTy.prod γ₁ γ₂).toNorm)
    (hnd₁ : H₁.nodes[r₁]? = some (.pair t₁ t₂ a₁ b₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.pair t₁' t₂' a₂ b₂))
    (hmem : (.prod γ₁ γ₂, r₁, r₂) ∈ items) (φ : MultiSpanIso H₁ H₂ items) :
    (φ.proj fst hr₁ hr₂ hnd₁ hnd₂ hmem).toFun = φ.toFun := by
  simp only [MultiSpanIso.proj]

@[simp] theorem MultiSpanIso.proj_invFun {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    (fst : Bool) {γ₁ γ₂ : RTy} {r₁ r₂ a₁ b₁ a₂ b₂ : ℕ} {t₁ t₂ t₁' t₂' : NormTy}
    (hr₁ : H₁.HasType r₁ (RTy.prod γ₁ γ₂).toNorm)
    (hr₂ : H₂.HasType r₂ (RTy.prod γ₁ γ₂).toNorm)
    (hnd₁ : H₁.nodes[r₁]? = some (.pair t₁ t₂ a₁ b₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.pair t₁' t₂' a₂ b₂))
    (hmem : (.prod γ₁ γ₂, r₁, r₂) ∈ items) (φ : MultiSpanIso H₁ H₂ items) :
    (φ.proj fst hr₁ hr₂ hnd₁ hnd₂ hmem).invFun = φ.invFun := by
  simp only [MultiSpanIso.proj]

/-- Destructuring a normal `μP` constructor item extends `MultiSpanIso` to its payload. -/
def MultiSpanIso.destr {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {P : PolyF} {r₁ r₂ a₁ a₂ : ℕ}
    (hr₁ : H₁.HasType r₁ (.mu P)) (hr₂ : H₂.HasType r₂ (.mu P))
    (hnd₁ : H₁.nodes[r₁]? = some (.constr P a₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.constr P a₂))
    (hmem : (.normMu P, r₁, r₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    MultiSpanIso H₁ H₂ ((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items) :=
  let h : (∀ u ∈ multiSpanVerts H₁
        (((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items).map fun p ↦ (p.1, p.2.1)),
          φ.invFun (φ.toFun u) = u) ∧
      (∀ v ∈ multiSpanVerts H₂
        (((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items).map fun p ↦ (p.1, p.2.2)),
          φ.toFun (φ.invFun v) = v) ∧
      (∀ p ∈ ((RTy.ofNorm (P.applyNorm (.mu P)), a₁, a₂) :: items),
        let G₁ := H₁.normSpanGraph p.1 p.2.1
        let G₂ := H₂.normSpanGraph p.1 p.2.2
        (∀ u ∈ G₁.verts, φ.toFun u ∈ G₂.verts) ∧
        (∀ v ∈ G₂.verts, φ.invFun v ∈ G₁.verts) ∧
        G₁.root.map φ.toFun = G₂.root ∧
        (∀ u ∈ G₁.verts, (G₁.label u).map φ.toFun = G₂.label (φ.toFun u))) := by
    have hl1 := hr₁.lt_len; have hl2 := hr₂.lt_len
    rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
    rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
    have hw1 := hr₁; rw [H₁.hasType_eq hl1, hnd₁] at hw1
    have hw2 := hr₂; rw [H₂.hasType_eq hl2, hnd₂] at hw2
    have ha₁_ty : H₁.HasType a₁ (P.applyNorm (.mu P)) := hw1.2
    have ha₂_ty : H₂.HasType a₂ (P.applyNorm (.mu P)) := hw2.2
    obtain ⟨_, _, hrt, hml_all⟩ := φ.item_iso _ hmem
    dsimp only at hrt hml_all
    rw [H₁.normSpanGraph_of_isNormal rfl, H₂.normSpanGraph_of_isNormal rfl] at hrt
    simp only [Heap.fullSpanGraph_root, hl1, hl2, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hrt
    have hr₁_v : r₁ ∈ (H₁.normSpanGraph (.normMu P) r₁).verts := by
      rw [H₁.normSpanGraph_of_isNormal rfl]; exact H₁.mem_reach_self hl1
    have hml := hml_all r₁ hr₁_v
    rw [H₁.normSpanGraph_of_isNormal rfl, H₂.normSpanGraph_of_isNormal rfl, hrt] at hml
    simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hl1,
      List.getElem?_eq_getElem hl2, hnd₁, hnd₂, VNode.toSpanNode_constr, SpanNode.map_constr] at hml
    injection hml with _ hfa
    have hsub₁ : (H₁.fullSpanGraph a₁).SubgraphOf (H₁.normSpanGraph (.normMu P) r₁) := by
      rw [H₁.normSpanGraph_of_isNormal rfl]
      exact H₁.fullSpanGraph_subgraph_child hl1 (by simp [hnd₁])
    have hsub₂ : (H₂.fullSpanGraph a₂).SubgraphOf (H₂.normSpanGraph (.normMu P) r₂) := by
      rw [H₂.normSpanGraph_of_isNormal rfl]
      exact H₂.fullSpanGraph_subgraph_child hl2 (by simp [hnd₂])
    let hsi := φ.toSpanIso hmem
    obtain ⟨hm1, hm2, hlba⟩ := hsi.sub_fullSpanGraph
      ha₁_ty.lt_len ha₂_ty.lt_len hsub₁ hsub₂ (by simpa [hsi] using hfa)
    simp only [hsi, MultiSpanIso.toSpanIso_toFun, MultiSpanIso.toSpanIso_invFun] at hm1 hm2 hlba
    have hG1 : H₁.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₁ = H₁.fullSpanGraph a₁ :=
      H₁.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) a₁
    have hG2 : H₂.normSpanGraph (RTy.ofNorm (P.applyNorm (.mu P))) a₂ = H₂.fullSpanGraph a₂ :=
      H₂.normSpanGraph_of_isNormal (RTy.isNormal_ofNorm _) a₂
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hG1] at hqu
        exact φ.left_inv u (mem_multiSpanVerts_iff.mpr
          ⟨(.normMu P, r₁), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₁.1 hqu⟩)
      · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
    · intro v hv
      rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [hG2] at hqv
        exact φ.right_inv v (mem_multiSpanVerts_iff.mpr
          ⟨(.normMu P, r₂), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₂.1 hqv⟩)
      · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [hG1, hG2]
        exact ⟨hm1, hm2, by simp [ha₁_ty.lt_len, ha₂_ty.lt_len, hfa], hlba⟩
      · exact φ.item_iso p hp
  ⟨φ.toFun, φ.invFun, h.1, h.2.1, h.2.2⟩

@[simp] theorem MultiSpanIso.destr_toFun {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {P : PolyF} {r₁ r₂ a₁ a₂ : ℕ}
    (hr₁ : H₁.HasType r₁ (.mu P)) (hr₂ : H₂.HasType r₂ (.mu P))
    (hnd₁ : H₁.nodes[r₁]? = some (.constr P a₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.constr P a₂))
    (hmem : (.normMu P, r₁, r₂) ∈ items) (φ : MultiSpanIso H₁ H₂ items) :
    (φ.destr hr₁ hr₂ hnd₁ hnd₂ hmem).toFun = φ.toFun := by
  simp only [MultiSpanIso.destr]

@[simp] theorem MultiSpanIso.destr_invFun {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {P : PolyF} {r₁ r₂ a₁ a₂ : ℕ}
    (hr₁ : H₁.HasType r₁ (.mu P)) (hr₂ : H₂.HasType r₂ (.mu P))
    (hnd₁ : H₁.nodes[r₁]? = some (.constr P a₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.constr P a₂))
    (hmem : (.normMu P, r₁, r₂) ∈ items) (φ : MultiSpanIso H₁ H₂ items) :
    (φ.destr hr₁ hr₂ hnd₁ hnd₂ hmem).invFun = φ.invFun := by
  simp only [MultiSpanIso.destr]

/-- Case-analysis branching on a normal sum item `(.sum γ₁ γ₂, r₁, r₂) ∈ items` forces identical
injection tags `b₁ = b₂` and extends `MultiSpanIso` to the unpacked payload with the exact same
vertex maps `(φ.toFun, φ.invFun)`. -/
theorem MultiSpanIso.case_branch {H₁ H₂ : Heap} {items : List (RTy × ℕ × ℕ)}
    {γ₁ γ₂ : RTy} {r₁ r₂ a₁ a₂ : ℕ} {b₁ b₂ : Bool} {t₁ t₂ t₁' t₂' : NormTy}
    (hnorm : (RTy.sum γ₁ γ₂).isNormal = true)
    (hr₁ : H₁.HasType r₁ (RTy.sum γ₁ γ₂).toNorm)
    (hr₂ : H₂.HasType r₂ (RTy.sum γ₁ γ₂).toNorm)
    (hnd₁ : H₁.nodes[r₁]? = some (.inj b₁ t₁ t₂ a₁))
    (hnd₂ : H₂.nodes[r₂]? = some (.inj b₂ t₁' t₂' a₂))
    (hmem : (.sum γ₁ γ₂, r₁, r₂) ∈ items)
    (φ : MultiSpanIso H₁ H₂ items) :
    b₁ = b₂ ∧ ∃ ψ : MultiSpanIso H₁ H₂ (((if b₁ then γ₁ else γ₂), a₁, a₂) :: items),
      ψ.toFun = φ.toFun ∧ ψ.invFun = φ.invFun := by
  have hl1 := hr₁.lt_len; have hl2 := hr₂.lt_len
  rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hnd₁
  rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hnd₂
  have hw1 := hr₁; rw [H₁.hasType_eq hl1, hnd₁] at hw1
  have hw2 := hr₂; rw [H₂.hasType_eq hl2, hnd₂] at hw2
  simp only [
    RTy.toNorm_sum, NormTy.sum.injEq] at hw1 hw2
  obtain ⟨⟨rfl, rfl⟩, ha₁_ty⟩ := hw1
  obtain ⟨⟨rfl, rfl⟩, ha₂_ty⟩ := hw2
  obtain ⟨_, _, hrt, hml_all⟩ := φ.item_iso _ hmem
  dsimp only at hrt hml_all
  rw [H₁.normSpanGraph_of_isNormal hnorm, H₂.normSpanGraph_of_isNormal hnorm] at hrt
  simp only [Heap.fullSpanGraph_root, hl1, hl2, ↓reduceIte, Option.map_some,
    Option.some.injEq] at hrt
  have hr₁_v : r₁ ∈ (H₁.normSpanGraph (.sum γ₁ γ₂) r₁).verts := by
    rw [H₁.normSpanGraph_of_isNormal hnorm]; exact H₁.mem_reach_self hl1
  have hml := hml_all r₁ hr₁_v
  rw [H₁.normSpanGraph_of_isNormal hnorm, H₂.normSpanGraph_of_isNormal hnorm, hrt] at hml
  simp only [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hl1,
    List.getElem?_eq_getElem hl2, hnd₁, hnd₂, VNode.toSpanNode_inj,
    SpanNode.map_inj, Option.map_some] at hml
  injection hml with hb _ _ hfa
  injection hfa with hfa'
  subst hb
  refine ⟨rfl, ?_⟩
  have hsub₁ := H₁.normSpanGraph_sum_subgraph (γ₁ := γ₁) (γ₂ := γ₂) hl1 hnd₁
  have hsub₂ := H₂.normSpanGraph_sum_subgraph (γ₁ := γ₁) (γ₂ := γ₂) hl2 hnd₂
  have hnb : (if b₁ then γ₁ else γ₂).isNormal = true := by
    simp only [
      RTy.isNormal_sum, Bool.and_eq_true] at hnorm
    cases b₁ <;> simp [hnorm]
  have hG1 : H₁.normSpanGraph (if b₁ then γ₁ else γ₂) a₁ = H₁.fullSpanGraph a₁ :=
    H₁.normSpanGraph_of_isNormal hnb a₁
  have hG2 : H₂.normSpanGraph (if b₁ then γ₁ else γ₂) a₂ = H₂.fullSpanGraph a₂ :=
    H₂.normSpanGraph_of_isNormal hnb a₂
  have hrt_a : (H₁.normSpanGraph (if b₁ then γ₁ else γ₂) a₁).root.map φ.toFun =
      (H₂.normSpanGraph (if b₁ then γ₁ else γ₂) a₂).root := by
    rw [hG1, hG2]; simp [ha₁_ty.lt_len, ha₂_ty.lt_len, hfa']
  let hsi := φ.toSpanIso hmem
  obtain ⟨hm1, hm2, hlba⟩ := hsi.sub_normSpanGraph
    (H₂.normSpanGraph_subOfHeap _ hl2)
    (by cases b₁ <;> exact ha₁_ty) (by cases b₁ <;> exact ha₂_ty) hsub₁ hsub₂
    (by simpa [hsi] using hrt_a)
  simp only [hsi, MultiSpanIso.toSpanIso_toFun, MultiSpanIso.toSpanIso_invFun] at hm1 hm2 hlba
  refine ⟨⟨φ.toFun, φ.invFun, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro u hu
    rw [mem_multiSpanVerts_iff] at hu; obtain ⟨q, hq, hqu⟩ := hu
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr
        ⟨(.sum γ₁ γ₂, r₁), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₁.1 hqu⟩)
    · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqu⟩)
  · intro v hv
    rw [mem_multiSpanVerts_iff] at hv; obtain ⟨q, hq, hqv⟩ := hv
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr
        ⟨(.sum γ₁ γ₂, r₂), List.mem_map.mpr ⟨_, hmem, rfl⟩, hsub₂.1 hqv⟩)
    · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr ⟨q, hq, hqv⟩)
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hm1, hm2, hrt_a, hlba⟩
    · exact φ.item_iso p hp

/-! ### Context-Tuple & Assembly Spine Bridges -/

/-- Active `(γ, θ₁(x), θ₂(x))` triples for all distinct variables bound in `Γ`.
Using `dedup` + `lookup` guarantees every entry respects lexical shadowing. -/
@[expose] def ctxActiveItems (Γ : Ctx RTy) (θ₁ θ₂ : Env) : List (RTy × ℕ × ℕ) :=
  (Γ.map Prod.fst).dedup.filterMap fun x ↦
    match Γ.lookup x, θ₁.lookup x, θ₂.lookup x with
    | some γ, some r₁, some r₂ => some (γ, r₁, r₂)
    | _, _, _ => none

private theorem mem_map_fst_of_lookup {α : Type} {Γ : Ctx α} {x : ℕ} {a : α}
    (h : Γ.lookup x = some a) : x ∈ Γ.map Prod.fst := by
  induction Γ with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨y, b⟩
    simp only [Ctx.lookup_cons] at h
    split_ifs at h with hxy
    · subst hxy; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_ctxActiveItems_iff {Γ : Ctx RTy} {θ₁ θ₂ : Env} {p : RTy × ℕ × ℕ} :
    p ∈ ctxActiveItems Γ θ₁ θ₂ ↔
      ∃ x, Γ.lookup x = some p.1 ∧ θ₁.lookup x = some p.2.1 ∧ θ₂.lookup x = some p.2.2 := by
  simp only [ctxActiveItems, List.mem_filterMap, List.mem_dedup]
  constructor
  · rintro ⟨x, _, hx⟩
    cases hΓ : Γ.lookup x with
    | none => simp [hΓ] at hx
    | some γ =>
      cases h₁ : θ₁.lookup x with
      | none => simp [hΓ, h₁] at hx
      | some r₁ =>
        cases h₂ : θ₂.lookup x with
        | none => simp [hΓ, h₁, h₂] at hx
        | some r₂ =>
          simp only [hΓ, h₁, h₂, Option.some.injEq] at hx
          subst hx; exact ⟨x, hΓ, h₁, h₂⟩
  · rintro ⟨x, hΓ, h₁, h₂⟩
    exact ⟨x, mem_map_fst_of_lookup hΓ, by simp [hΓ, h₁, h₂]⟩

theorem ctxActiveItems_hasType {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂) :
    ∀ p ∈ ctxActiveItems Γ θ₁ θ₂, H₁.HasType p.2.1 p.1.toNorm ∧ H₂.HasType p.2.2 p.1.toNorm := by
  intro p hp
  rw [mem_ctxActiveItems_iff] at hp
  obtain ⟨x, hΓ, h₁, h₂⟩ := hp
  obtain ⟨r₁', hr₁', ht₁⟩ := hwt₁ x p.1.toNorm (by rw [Ctx.lookup_toNorm, hΓ]; rfl)
  obtain ⟨r₂', hr₂', ht₂⟩ := hwt₂ x p.1.toNorm (by rw [Ctx.lookup_toNorm, hΓ]; rfl)
  rw [h₁, Option.some.injEq] at hr₁'; subst hr₁'
  rw [h₂, Option.some.injEq] at hr₂'; subst hr₂'
  exact ⟨ht₁, ht₂⟩

theorem ctxActiveItems_lt {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂) :
    ∀ p ∈ ctxActiveItems Γ θ₁ θ₂, p.2.1 < H₁.len ∧ p.2.2 < H₂.len := fun p hp ↦
  let h := ctxActiveItems_hasType hwt₁ hwt₂ p hp
  ⟨h.1.lt_len, h.2.lt_len⟩

theorem ctxActiveItems_extend_subset {Γ : Ctx RTy} {θ₁ θ₂ : Env} {z r₁ r₂ : ℕ} {γ₁ : RTy} :
    ∀ p ∈ ctxActiveItems (Γ.extend z γ₁) (θ₁.extend z r₁) (θ₂.extend z r₂),
      p ∈ (γ₁, r₁, r₂) :: ctxActiveItems Γ θ₁ θ₂ := by
  intro p hp
  rw [mem_ctxActiveItems_iff] at hp
  obtain ⟨x, hΓ, h₁, h₂⟩ := hp
  by_cases hxz : x = z
  · subst hxz
    simp only [Ctx.lookup_extend_self, Env.lookup_extend_self, Option.some.injEq] at hΓ h₁ h₂
    rcases p with ⟨γ, a, b⟩
    simp only at hΓ h₁ h₂
    subst hΓ; subst h₁; subst h₂
    exact List.mem_cons_self
  · simp only [Ctx.lookup_extend_ne _ hxz, Env.lookup_extend_ne _ hxz] at hΓ h₁ h₂
    exact List.mem_cons_of_mem _ (mem_ctxActiveItems_iff.mpr ⟨x, hΓ, h₁, h₂⟩)

private theorem env_wellTypedR_tail {H : Heap} {x : ℕ} {γ : RTy} {rest : Ctx RTy} {θ : Env}
    (hnd : x ∉ rest.map Prod.fst) (hwt : Env.WellTypedR H ((x, γ) :: rest) θ) :
    Env.WellTypedR H rest θ := by
  intro y τ hlu
  have hyx : y ≠ x := by
    intro h; subst h
    rw [Ctx.lookup_toNorm] at hlu
    cases h' : rest.lookup y with
    | none => simp [h'] at hlu
    | some _ => exact hnd (mem_map_fst_of_lookup h')
  exact hwt y τ (by
    rw [Ctx.lookup_toNorm] at hlu ⊢
    simp only [Ctx.lookup_cons, hyx, ↓reduceIte]
    exact hlu)

private theorem hasType_push_pair {H : Heap} {t₁ t₂ : NormTy} {a b : ℕ}
    (ha : H.HasType a t₁) (hb : H.HasType b t₂) :
    (H.push (.pair t₁ t₂ a b) (children_pair_lt ha.lt_len hb.lt_len)).HasType
      H.len (.prod t₁ t₂) := by
  have hp := H.prefix_push (.pair t₁ t₂ a b) (children_pair_lt ha.lt_len hb.lt_len)
  rw [Heap.hasType_eq (H.lt_len_push _ _), Heap.getElem_push_self]
  exact ⟨rfl, ha.mono hp, hb.mono hp⟩

private theorem evalDP_ctxTupleExpr_exists {H : Heap} {Γ : Ctx RTy} {θ : Env}
    (hnodup : (Γ.map Prod.fst).Nodup) (hwt : Env.WellTypedR H Γ θ) :
    ∃ r H' c, EvalDP (ctxTupleExpr Γ) θ H r H' c ∧ H'.HasType r (ctxTupleTy Γ).toNorm := by
  induction Γ generalizing H with
  | nil =>
    refine ⟨H.len, H.push .unit (children_unit_lt' H), 1, .unit, ?_⟩
    rw [Heap.hasType_eq (H.lt_len_push _ _), Heap.getElem_push_self]; rfl
  | cons p rest ih =>
    rcases p with ⟨x, γ⟩
    cases rest with
    | nil =>
      obtain ⟨r, hl, ht⟩ := hwt x γ.toNorm (by simp)
      exact ⟨r, H, 1, .var hl ht.lt_len, ht⟩
    | cons q rest' =>
      have hnd_cons : x ∉ (q :: rest').map Prod.fst ∧ ((q :: rest').map Prod.fst).Nodup := by
        simpa [List.map_cons, List.nodup_cons] using hnodup
      obtain ⟨r₁, hl₁, ht₁⟩ := hwt x γ.toNorm (by simp)
      have hwt_r : Env.WellTypedR H (q :: rest') θ := env_wellTypedR_tail hnd_cons.1 hwt
      obtain ⟨r₂, H₂, c₂, he₂, ht₂⟩ := ih hnd_cons.2 hwt_r
      have ht₁' : H₂.HasType r₁ γ.toNorm := ht₁.mono he₂.prefix_le
      have hnt₁ : H₂.nodeTy r₁ = γ.toNorm := H₂.nodeTy_eq_of_hasType ht₁'
      have hnt₂ : H₂.nodeTy r₂ = (ctxTupleTy (q :: rest')).toNorm := H₂.nodeTy_eq_of_hasType ht₂
      refine ⟨H₂.len, H₂.push (.pair (H₂.nodeTy r₁) (H₂.nodeTy r₂) r₁ r₂)
        (children_pair_lt ht₁'.lt_len ht₂.lt_len),
        1 + 1 + c₂, .pair (.var hl₁ ht₁.lt_len) he₂ ht₁'.lt_len ht₂.lt_len, ?_⟩
      simpa [hnt₁, hnt₂] using hasType_push_pair ht₁' ht₂

private theorem ctxTuple_peel {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    {r₁ r₂ c₁ c₂ : ℕ} {H₁' H₂' : Heap} {items : List (RTy × ℕ × ℕ)}
    (hnodup : (Γ.map Prod.fst).Nodup)
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂)
    (he₁ : EvalDP (ctxTupleExpr Γ) θ₁ H₁ r₁ H₁' c₁)
    (he₂ : EvalDP (ctxTupleExpr Γ) θ₂ H₂ r₂ H₂' c₂)
    (hmem : (ctxTupleTy Γ, r₁, r₂) ∈ items)
    (φ : MultiSpanIso H₁' H₂' items) :
    ∃ ψ : MultiSpanIso H₁' H₂' (ctxActiveItems Γ θ₁ θ₂ ++ items),
      ψ.toFun = φ.toFun ∧ ψ.invFun = φ.invFun := by
  induction Γ generalizing H₁ H₂ r₁ r₂ c₁ c₂ H₁' H₂' items with
  | nil =>
    exact ⟨by simpa [ctxActiveItems] using φ, rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨x, γ⟩
    cases rest with
    | nil =>
      cases he₁ with
      | var hl₁ _ =>
        cases he₂ with
        | var hl₂ _ =>
          refine ⟨φ.sublist fun q hq ↦ ?_, by simp, by simp⟩
          rw [List.mem_append] at hq
          rcases hq with hq | hq
          · rw [mem_ctxActiveItems_iff] at hq
            obtain ⟨y, hΓ, hy₁, hy₂⟩ := hq
            simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hΓ
            split_ifs at hΓ with hyx
            subst hyx
            injection hΓ with hγ; rw [hl₁, Option.some.injEq] at hy₁
            rw [hl₂, Option.some.injEq] at hy₂
            rcases q with ⟨γ', a, b⟩; simp only at hγ hy₁ hy₂
            subst hγ; subst hy₁; subst hy₂; exact hmem
          · exact hq
    | cons q rest' =>
      have hnd_cons : x ∉ (q :: rest').map Prod.fst ∧ ((q :: rest').map Prod.fst).Nodup := by
        simpa [List.map_cons, List.nodup_cons] using hnodup
      have hwt₁_r : Env.WellTypedR H₁ (q :: rest') θ₁ := env_wellTypedR_tail hnd_cons.1 hwt₁
      have hwt₂_r : Env.WellTypedR H₂ (q :: rest') θ₂ := env_wellTypedR_tail hnd_cons.1 hwt₂
      cases he₁ with
      | @pair _ _ _ _ r₁x H₁a _ r₁b H₁m c₁b he₁x he₁r hlt₁x hlt₁r =>
        cases he₁x with
        | var hl₁ _ =>
          cases he₂ with
          | @pair _ _ _ _ r₂x H₂a _ r₂b H₂m c₂b he₂x he₂r hlt₂x hlt₂r =>
            cases he₂x with
            | var hl₂ _ =>
              have hx₁_ty : H₁.HasType r₁x γ.toNorm := by
                obtain ⟨v, hlv, htv⟩ := hwt₁ x γ.toNorm (by simp)
                rw [hl₁, Option.some.injEq] at hlv; subst hlv; exact htv
              have hx₂_ty : H₂.HasType r₂x γ.toNorm := by
                obtain ⟨v, hlv, htv⟩ := hwt₂ x γ.toNorm (by simp)
                rw [hl₂, Option.some.injEq] at hlv; subst hlv; exact htv
              obtain ⟨r₁e, H₁e, c₁e, he₁e, ht₁e⟩ := evalDP_ctxTupleExpr_exists hnd_cons.2 hwt₁_r
              obtain ⟨r₂e, H₂e, c₂e, he₂e, ht₂e⟩ := evalDP_ctxTupleExpr_exists hnd_cons.2 hwt₂_r
              obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he₁r he₁e
              obtain ⟨rfl, rfl, rfl⟩ := EvalDP.det he₂r he₂e
              have hx₁m : H₁m.HasType r₁x γ.toNorm := hx₁_ty.mono he₁r.prefix_le
              have hx₂m : H₂m.HasType r₂x γ.toNorm := hx₂_ty.mono he₂r.prefix_le
              have hnt₁a : H₁m.nodeTy r₁x = γ.toNorm := H₁m.nodeTy_eq_of_hasType hx₁m
              have hnt₂a : H₂m.nodeTy r₂x = γ.toNorm := H₂m.nodeTy_eq_of_hasType hx₂m
              have hnt₁b : H₁m.nodeTy r₁b = (ctxTupleTy (q :: rest')).toNorm :=
                H₁m.nodeTy_eq_of_hasType ht₁e
              have hnt₂b : H₂m.nodeTy r₂b = (ctxTupleTy (q :: rest')).toNorm :=
                H₂m.nodeTy_eq_of_hasType ht₂e
              let nd₁ := VNode.pair (H₁m.nodeTy r₁x) (H₁m.nodeTy r₁b) r₁x r₁b
              let nd₂ := VNode.pair (H₂m.nodeTy r₂x) (H₂m.nodeTy r₂b) r₂x r₂b
              let Hp₁ := H₁m.push nd₁ (children_pair_lt hlt₁x hlt₁r)
              let Hp₂ := H₂m.push nd₂ (children_pair_lt hlt₂x hlt₂r)
              have hp₁_ty : Hp₁.HasType H₁m.len (RTy.prod γ (ctxTupleTy (q :: rest'))).toNorm := by
                simpa [Hp₁, nd₁, hnt₁a, hnt₁b] using hasType_push_pair hx₁m ht₁e
              have hp₂_ty : Hp₂.HasType H₂m.len (RTy.prod γ (ctxTupleTy (q :: rest'))).toNorm := by
                simpa [Hp₂, nd₂, hnt₂a, hnt₂b] using hasType_push_pair hx₂m ht₂e
              have hnd₁ : Hp₁.nodes[H₁m.len]? = some nd₁ := by
                simp [Hp₁, Heap.nodes_push, Heap.len_eq_length]
              have hnd₂ : Hp₂.nodes[H₂m.len]? = some nd₂ := by
                simp [Hp₂, Heap.nodes_push, Heap.len_eq_length]
              let φ₁ := φ.proj true hp₁_ty hp₂_ty hnd₁ hnd₂ hmem
              let φ₂ := φ₁.proj false hp₁_ty hp₂_ty hnd₁ hnd₂ (List.mem_cons_of_mem _ hmem)
              have hpre₁ : H₁m.Prefix Hp₁ := Heap.prefix_push H₁m nd₁ _
              have hpre₂ : H₂m.Prefix Hp₂ := Heap.prefix_push H₂m nd₂ _
              let φ_mid : MultiSpanIso H₁m H₂m [(ctxTupleTy (q :: rest'), r₁b, r₂b)] :=
                (φ₂.sublist fun p hp ↦ by
                  simp only [List.mem_singleton] at hp; subst hp; exact List.mem_cons_self).restrict
                  hpre₁ hpre₂ (fun p hp ↦ by
                    simp only [List.mem_singleton] at hp; subst hp; exact ⟨hlt₁r, hlt₂r⟩)
              obtain ⟨φ_rest, hto, hinv⟩ :=
                ih hnd_cons.2 hwt₁_r hwt₂_r he₁r he₂r List.mem_cons_self φ_mid
              have hφ1_to : φ₁.toFun = φ.toFun :=
                MultiSpanIso.proj_toFun true hp₁_ty hp₂_ty hnd₁ hnd₂ hmem φ
              have hφ1_inv : φ₁.invFun = φ.invFun :=
                MultiSpanIso.proj_invFun true hp₁_ty hp₂_ty hnd₁ hnd₂ hmem φ
              have hφ2_to : φ₂.toFun = φ.toFun :=
                (MultiSpanIso.proj_toFun false hp₁_ty hp₂_ty hnd₁ hnd₂ _ φ₁).trans hφ1_to
              have hφ2_inv : φ₂.invFun = φ.invFun :=
                (MultiSpanIso.proj_invFun false hp₁_ty hp₂_ty hnd₁ hnd₂ _ φ₁).trans hφ1_inv
              have hto' : φ_rest.toFun = φ.toFun := by simpa [φ_mid, hφ2_to] using hto
              have hinv' : φ_rest.invFun = φ.invFun := by simpa [φ_mid, hφ2_inv] using hinv
              let φ_rest' : MultiSpanIso Hp₁ Hp₂ (ctxActiveItems (q :: rest') θ₁ θ₂) :=
                (φ_rest.sublist fun p hp ↦ List.mem_append_left _ hp).mono hpre₁ hpre₂
                  (fun p hp ↦ let h := ctxActiveItems_lt hwt₁_r hwt₂_r p hp
                    ⟨Nat.lt_of_lt_of_le h.1 he₁r.prefix_le.len_le,
                     Nat.lt_of_lt_of_le h.2 he₂r.prefix_le.len_le⟩)
              refine ⟨⟨φ.toFun, φ.invFun, ?_, ?_, ?_⟩, rfl, rfl⟩
              · intro u hu
                rw [mem_multiSpanVerts_iff] at hu; obtain ⟨a, ha, hau⟩ := hu
                simp only [List.mem_map] at ha; obtain ⟨s, hs, rfl⟩ := ha
                rw [List.mem_append] at hs
                rcases hs with hs | hs
                · rw [mem_ctxActiveItems_iff] at hs
                  obtain ⟨y, hΓy, hy₁, hy₂⟩ := hs
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [Ctx.lookup_cons, ↓reduceIte,
                      Option.some.injEq] at hΓy
                    rw [hl₁, Option.some.injEq] at hy₁; rw [hl₂, Option.some.injEq] at hy₂
                    rcases s with ⟨γs, s₁, s₂⟩; simp only at hΓy hy₁ hy₂
                    subst hΓy; subst hy₁; subst hy₂
                    have hli := φ₁.left_inv u (mem_multiSpanVerts_iff.mpr
                      ⟨(γ, r₁x), List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, hau⟩)
                    simpa [hφ1_to, hφ1_inv] using hli
                  · simp only [Ctx.lookup_cons, hyx, ↓reduceIte] at hΓy
                    have hsr : s ∈ ctxActiveItems (q :: rest') θ₁ θ₂ :=
                      mem_ctxActiveItems_iff.mpr ⟨y, hΓy, hy₁, hy₂⟩
                    have hli := φ_rest'.left_inv u (mem_multiSpanVerts_iff.mpr
                      ⟨(s.1, s.2.1), List.mem_map.mpr ⟨s, hsr, rfl⟩, hau⟩)
                    simpa [φ_rest', hto', hinv'] using hli
                · exact φ.left_inv u (mem_multiSpanVerts_iff.mpr
                    ⟨(s.1, s.2.1), List.mem_map.mpr ⟨s, hs, rfl⟩, hau⟩)
              · intro v hv
                rw [mem_multiSpanVerts_iff] at hv; obtain ⟨a, ha, hav⟩ := hv
                simp only [List.mem_map] at ha; obtain ⟨s, hs, rfl⟩ := ha
                rw [List.mem_append] at hs
                rcases hs with hs | hs
                · rw [mem_ctxActiveItems_iff] at hs
                  obtain ⟨y, hΓy, hy₁, hy₂⟩ := hs
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [Ctx.lookup_cons, ↓reduceIte,
                      Option.some.injEq] at hΓy
                    rw [hl₁, Option.some.injEq] at hy₁; rw [hl₂, Option.some.injEq] at hy₂
                    rcases s with ⟨γs, s₁, s₂⟩; simp only at hΓy hy₁ hy₂
                    subst hΓy; subst hy₁; subst hy₂
                    have hri := φ₁.right_inv v (mem_multiSpanVerts_iff.mpr
                      ⟨(γ, r₂x), List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩, hav⟩)
                    simpa [hφ1_to, hφ1_inv] using hri
                  · simp only [Ctx.lookup_cons, hyx, ↓reduceIte] at hΓy
                    have hsr : s ∈ ctxActiveItems (q :: rest') θ₁ θ₂ :=
                      mem_ctxActiveItems_iff.mpr ⟨y, hΓy, hy₁, hy₂⟩
                    have hri := φ_rest'.right_inv v (mem_multiSpanVerts_iff.mpr
                      ⟨(s.1, s.2.2), List.mem_map.mpr ⟨s, hsr, rfl⟩, hav⟩)
                    simpa [φ_rest', hto', hinv'] using hri
                · exact φ.right_inv v (mem_multiSpanVerts_iff.mpr
                    ⟨(s.1, s.2.2), List.mem_map.mpr ⟨s, hs, rfl⟩, hav⟩)
              · intro s hs
                rw [List.mem_append] at hs
                rcases hs with hs | hs
                · rw [mem_ctxActiveItems_iff] at hs
                  obtain ⟨y, hΓy, hy₁, hy₂⟩ := hs
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [Ctx.lookup_cons, ↓reduceIte,
                      Option.some.injEq] at hΓy
                    rw [hl₁, Option.some.injEq] at hy₁; rw [hl₂, Option.some.injEq] at hy₂
                    rcases s with ⟨γs, s₁, s₂⟩; simp only at hΓy hy₁ hy₂
                    subst hΓy; subst hy₁; subst hy₂
                    have hii := φ₁.item_iso _ List.mem_cons_self
                    simpa [hφ1_to, hφ1_inv] using hii
                  · simp only [Ctx.lookup_cons, hyx, ↓reduceIte] at hΓy
                    have hsr : s ∈ ctxActiveItems (q :: rest') θ₁ θ₂ :=
                      mem_ctxActiveItems_iff.mpr ⟨y, hΓy, hy₁, hy₂⟩
                    have hii := φ_rest'.item_iso s hsr
                    simpa [φ_rest', hto', hinv'] using hii
                · exact φ.item_iso s hs

/-- Convert an `EnvNormIso` witness into a `MultiSpanIso` on `ctxActiveItems Γ θ₁ θ₂`
in `(H₁, H₂)`. -/
theorem EnvNormIso.toMultiSpanIso {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    (hnodup : (Γ.map Prod.fst).Nodup)
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂)
    (hiso : EnvNormIso Γ H₁ H₂ θ₁ θ₂) :
    Nonempty (MultiSpanIso H₁ H₂ (ctxActiveItems Γ θ₁ θ₂)) := by
  obtain ⟨r₁, H₁', c₁, he₁, _⟩ := evalDP_ctxTupleExpr_exists hnodup hwt₁
  obtain ⟨r₂, H₂', c₂, he₂, _⟩ := evalDP_ctxTupleExpr_exists hnodup hwt₂
  obtain ⟨φ⟩ := hiso r₁ H₁' c₁ r₂ H₂' c₂ he₁ he₂
  obtain ⟨φm, _, _⟩ := ctxTuple_peel hnodup hwt₁ hwt₂ he₁ he₂ List.mem_cons_self φ.toMultiSpanIso
  exact ⟨(φm.sublist fun p hp ↦ List.mem_append_left _ hp).restrict
    he₁.prefix_le he₂.prefix_le (ctxActiveItems_lt hwt₁ hwt₂)⟩

private theorem assembly_build {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    {e : Expr} {γ : RTy} {extra : List (RTy × ℕ × ℕ)} {a₁ a₂ c₁ c₂ : ℕ} {H₁' H₂' : Heap}
    (hnodup : (Γ.map Prod.fst).Nodup)
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂)
    (he₁ : EvalDP (assemblyExpr Γ e) θ₁ H₁ a₁ H₁' c₁)
    (he₂ : EvalDP (assemblyExpr Γ e) θ₂ H₂ a₂ H₂' c₂)
    (hex_sub : ∀ p ∈ ctxActiveItems Γ θ₁ θ₂, p ∈ extra)
    (hex_lt : ∀ p ∈ extra, p.2.1 < H₁.len ∧ p.2.2 < H₂.len)
    (hcore : ∀ {r₁ r₂ H₁e H₂e c₁e c₂e},
      EvalDP e θ₁ H₁ r₁ H₁e c₁e → EvalDP e θ₂ H₂ r₂ H₂e c₂e →
      H₁e.HasType r₁ γ.toNorm ∧ H₂e.HasType r₂ γ.toNorm ∧
      Nonempty (MultiSpanIso H₁e H₂e ((γ, r₁, r₂) :: extra))) :
    H₁'.HasType a₁ (assemblyTy Γ γ).toNorm ∧
    H₂'.HasType a₂ (assemblyTy Γ γ).toNorm ∧
    Nonempty (MultiSpanIso H₁' H₂' ((assemblyTy Γ γ, a₁, a₂) :: extra)) := by
  induction Γ generalizing a₁ a₂ c₁ c₂ H₁' H₂' with
  | nil =>
    exact hcore he₁ he₂
  | cons p rest ih =>
    rcases p with ⟨x, γ₁⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hwt₁_r : Env.WellTypedR H₁ rest θ₁ := env_wellTypedR_tail hnodup.1 hwt₁
    have hwt₂_r : Env.WellTypedR H₂ rest θ₂ := env_wellTypedR_tail hnodup.1 hwt₂
    have hex_sub_r : ∀ q ∈ ctxActiveItems rest θ₁ θ₂, q ∈ extra := by
      intro q hq
      apply hex_sub
      rw [mem_ctxActiveItems_iff] at hq ⊢
      obtain ⟨y, hΓy, hy₁, hy₂⟩ := hq
      have hyx : y ≠ x := fun h ↦ hnodup.1 (h ▸ mem_map_fst_of_lookup hΓy)
      exact ⟨y, by simp [hyx, hΓy], hy₁, hy₂⟩
    cases he₁ with
    | @pair _ _ _ _ r₁x H₁a _ r₁b H₁m c₁b he₁x he₁r hlt₁x hlt₁r =>
      cases he₁x with
      | var hl₁ _ =>
        cases he₂ with
        | @pair _ _ _ _ r₂x H₂a _ r₂b H₂m c₂b he₂x he₂r hlt₂x hlt₂r =>
          cases he₂x with
          | var hl₂ _ =>
            have hx₁_ty : H₁.HasType r₁x γ₁.toNorm := by
              obtain ⟨v, hlv, htv⟩ := hwt₁ x γ₁.toNorm (by simp)
              rw [hl₁, Option.some.injEq] at hlv; subst hlv; exact htv
            have hx₂_ty : H₂.HasType r₂x γ₁.toNorm := by
              obtain ⟨v, hlv, htv⟩ := hwt₂ x γ₁.toNorm (by simp)
              rw [hl₂, Option.some.injEq] at hlv; subst hlv; exact htv
            obtain ⟨hb₁_ty, hb₂_ty, ⟨φm⟩⟩ := ih hnodup.2 hwt₁_r hwt₂_r he₁r he₂r hex_sub_r
            have hx₁m : H₁m.HasType r₁x γ₁.toNorm := hx₁_ty.mono he₁r.prefix_le
            have hx₂m : H₂m.HasType r₂x γ₁.toNorm := hx₂_ty.mono he₂r.prefix_le
            have hnt₁a : H₁m.nodeTy r₁x = γ₁.toNorm := H₁m.nodeTy_eq_of_hasType hx₁m
            have hnt₂a : H₂m.nodeTy r₂x = γ₁.toNorm := H₂m.nodeTy_eq_of_hasType hx₂m
            have hnt₁b : H₁m.nodeTy r₁b = (assemblyTy rest γ).toNorm :=
              H₁m.nodeTy_eq_of_hasType hb₁_ty
            have hnt₂b : H₂m.nodeTy r₂b = (assemblyTy rest γ).toNorm :=
              H₂m.nodeTy_eq_of_hasType hb₂_ty
            have hx_in : (γ₁, r₁x, r₂x) ∈ (assemblyTy rest γ, r₁b, r₂b) :: extra :=
              List.mem_cons_of_mem _ (hex_sub _ (mem_ctxActiveItems_iff.mpr
                ⟨x, by simp, hl₁, hl₂⟩))
            have hlt_m : ∀ q ∈ (assemblyTy rest γ, r₁b, r₂b) :: extra,
                q.2.1 < H₁m.len ∧ q.2.2 < H₂m.len := by
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact ⟨hb₁_ty.lt_len, hb₂_ty.lt_len⟩
              · exact ⟨Nat.lt_of_lt_of_le (hex_lt q hq).1 he₁r.prefix_le.len_le,
                  Nat.lt_of_lt_of_le (hex_lt q hq).2 he₂r.prefix_le.len_le⟩
            have φ_fin := φm.push_pair hx₁m hb₁_ty hx₂m hb₂_ty hlt_m hx_in List.mem_cons_self
            have hty₁ : (H₁m.push (.pair (H₁m.nodeTy r₁x) (H₁m.nodeTy r₁b) r₁x r₁b)
                (children_pair_lt hlt₁x hlt₁r)).HasType H₁m.len
                (assemblyTy ((x, γ₁) :: rest) γ).toNorm := by
              simpa [hnt₁a, hnt₁b] using hasType_push_pair hx₁m hb₁_ty
            have hty₂ : (H₂m.push (.pair (H₂m.nodeTy r₂x) (H₂m.nodeTy r₂b) r₂x r₂b)
                (children_pair_lt hlt₂x hlt₂r)).HasType H₂m.len
                (assemblyTy ((x, γ₁) :: rest) γ).toNorm := by
              simpa [hnt₂a, hnt₂b] using hasType_push_pair hx₂m hb₂_ty
            refine ⟨hty₁, hty₂, ⟨?_⟩⟩
            have φ_fin' : MultiSpanIso
                (H₁m.push (.pair (H₁m.nodeTy r₁x) (H₁m.nodeTy r₁b) r₁x r₁b)
                  (children_pair_lt hlt₁x hlt₁r))
                (H₂m.push (.pair (H₂m.nodeTy r₂x) (H₂m.nodeTy r₂b) r₂x r₂b)
                  (children_pair_lt hlt₂x hlt₂r))
                ((.prod γ₁ (assemblyTy rest γ), H₁m.len, H₂m.len) ::
                  (assemblyTy rest γ, r₁b, r₂b) :: extra) := by
              simpa [hnt₁a, hnt₁b, hnt₂a, hnt₂b] using φ_fin
            exact φ_fin'.sublist fun q hq ↦ by
              simp only [List.mem_cons] at hq ⊢
              rcases hq with rfl | hq
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hq)

/-- Lift a `MultiSpanIso` on `(γ, r₁, r₂) :: ctxActiveItems Γ θ₁ θ₂` through the assembly spine
`assemblyExpr Γ e` to a `SpanIso` on `assemblyTy Γ γ`. -/
theorem MultiSpanIso.toAssemblyIso {H₁ H₂ : Heap} {Γ : Ctx RTy} {θ₁ θ₂ : Env}
    {e : Expr} {γ : RTy} {a₁ a₂ c₁ c₂ : ℕ} {H₁' H₂' : Heap}
    (hnodup : (Γ.map Prod.fst).Nodup)
    (hwt₁ : Env.WellTypedR H₁ Γ θ₁) (hwt₂ : Env.WellTypedR H₂ Γ θ₂)
    (he₁ : EvalDP (assemblyExpr Γ e) θ₁ H₁ a₁ H₁' c₁)
    (he₂ : EvalDP (assemblyExpr Γ e) θ₂ H₂ a₂ H₂' c₂)
    (hcore : ∀ {r₁ r₂ H₁e H₂e c₁e c₂e},
      EvalDP e θ₁ H₁ r₁ H₁e c₁e → EvalDP e θ₂ H₂ r₂ H₂e c₂e →
      H₁e.HasType r₁ γ.toNorm ∧ H₂e.HasType r₂ γ.toNorm ∧
      Nonempty (MultiSpanIso H₁e H₂e ((γ, r₁, r₂) :: ctxActiveItems Γ θ₁ θ₂))) :
    (H₁'.normSpanGraph (assemblyTy Γ γ) a₁).Isomorphic
      (H₂'.normSpanGraph (assemblyTy Γ γ) a₂) := by
  obtain ⟨_, _, ⟨φ⟩⟩ := assembly_build hnodup hwt₁ hwt₂ he₁ he₂
    (fun _ h ↦ h) (ctxActiveItems_lt hwt₁ hwt₂) hcore
  exact ⟨φ.toSpanIso List.mem_cons_self⟩

end Papers.arxiv_2205_10348
