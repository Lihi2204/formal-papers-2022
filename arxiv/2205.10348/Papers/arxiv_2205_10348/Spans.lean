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

public import Papers.arxiv_2205_10348.Vtg

/-!
# Normal and Safe Spans, Span Graphs, DAG Isomorphism, and Set Identities

This module formalizes Appendix A.1 (Definition `d:spans` and Lemma `l:setids`) and the graph
isomorphism infrastructure of Appendix A.4 of Danner and Royer (`arXiv:2205.10348`).

## Main definitions

- `Heap.normSpanVerts`, `Heap.safeSpanVerts`: vertex sets of `♯_γ(v)` and `♭_γ(v)`
  (Definition `d:spans`, `ms.tex:2889-2926`).
- `Heap.cNormSpan`, `Heap.cSafeSpan`, `Heap.cNonNormSpan`: constructor vertices of `♯_γ(v)`,
  `♭_γ(v)`, and `nn_γ(v) = v \ ♯_γ(v)`.
- `SpanNode`, `SpanGraph`, `Heap.normSpanGraph`, `SpanIso`, `SpanGraph.Isomorphic`: labeled
  span subgraphs and DAG isomorphism `G₁ ≅ G₂`.

## Main results

- `Heap.reach_subset_normSpan_union_safeSpan`: every vertex of a well-typed VTG belongs to
  `♯_γ(v) ∪ ♭_γ(v)`.
- `finset_union_sdiff_subset`, `finset_sdiff_sdiff_union`, `set_union_sdiff_subset`,
  `set_sdiff_sdiff_union`: Lemma `l:setids` (`ms.tex:3129-3138`).
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Normal and Safe Spans (Definition `d:spans`, `ms.tex:2889-2926`) -/

/-- Vertex set of the `γ`-normal span `♯_γ(v)` of vertex `r` in heap `H`
(Definition `d:spans`(b), `ms.tex:2894-2921`). -/
def Heap.normSpanVerts (H : Heap) (γ : RTy) (r : ℕ) : Finset ℕ :=
  if γ.isNormal then H.reach r
  else if γ.isSafe then ∅
  else if hr : r < H.nodes.length then
    match γ, H.nodes[r] with
    | .sum γ₁ _, .inj true _ _ c =>
      insert r (H.normSpanVerts γ₁ c)
    | .sum _ γ₂, .inj false _ _ c =>
      insert r (H.normSpanVerts γ₂ c)
    | .prod γ₁ γ₂, .pair _ _ c₁ c₂ =>
      insert r (H.normSpanVerts γ₁ c₁ ∪ H.normSpanVerts γ₂ c₂)
    | _, _ => ∅
  else ∅

/-- Vertex set of the `γ`-safe span `♭_γ(v)` of vertex `r` in heap `H`
(Definition `d:spans`(c), `ms.tex:2922-2924`). -/
def Heap.safeSpanVerts (H : Heap) (γ : RTy) (r : ℕ) : Finset ℕ :=
  if γ.isSafe then H.reach r
  else if γ.isNormal then ∅
  else if hr : r < H.nodes.length then
    match γ, H.nodes[r] with
    | .sum γ₁ _, .inj true _ _ c =>
      insert r (H.safeSpanVerts γ₁ c)
    | .sum _ γ₂, .inj false _ _ c =>
      insert r (H.safeSpanVerts γ₂ c)
    | .prod γ₁ γ₂, .pair _ _ c₁ c₂ =>
      insert r (H.safeSpanVerts γ₁ c₁ ∪ H.safeSpanVerts γ₂ c₂)
    | _, _ => ∅
  else ∅

/-- Constructor vertices in the `γ`-normal span `♯_γ(v)`. -/
def Heap.cNormSpan (H : Heap) (γ : RTy) (r : ℕ) : Finset ℕ :=
  (H.normSpanVerts γ r).filter (fun u ↦ H.isConstr u)

/-- Constructor vertices in the `γ`-safe span `♭_γ(v)`. -/
def Heap.cSafeSpan (H : Heap) (γ : RTy) (r : ℕ) : Finset ℕ :=
  (H.safeSpanVerts γ r).filter (fun u ↦ H.isConstr u)

/-- Constructor vertices in the `γ`-nonnormal span `nn_γ(v) = v \ ♯_γ(v)`
(Definition `d:resSize`(b), `ms.tex:2975-2979`). -/
@[expose] def Heap.cNonNormSpan (H : Heap) (γ : RTy) (r : ℕ) : Finset ℕ :=
  H.cVerts r \ H.cNormSpan γ r

theorem Heap.normSpanVerts_of_isNormal (H : Heap) {γ : RTy} (h : γ.isNormal = true) (r : ℕ) :
    H.normSpanVerts γ r = H.reach r := by
  unfold Heap.normSpanVerts; simp [h]

theorem Heap.normSpanVerts_of_isSafe (H : Heap) {γ : RTy} (h : γ.isSafe = true) (r : ℕ) :
    H.normSpanVerts γ r = ∅ := by
  have hn : γ.isNormal = false := by
    cases hn' : γ.isNormal
    · rfl
    · exact absurd ⟨hn', h⟩ (RTy.not_isNormal_and_isSafe γ)
  unfold Heap.normSpanVerts; simp [hn, h]

theorem Heap.safeSpanVerts_of_isSafe (H : Heap) {γ : RTy} (h : γ.isSafe = true) (r : ℕ) :
    H.safeSpanVerts γ r = H.reach r := by
  unfold Heap.safeSpanVerts; simp [h]

theorem Heap.safeSpanVerts_of_isNormal (H : Heap) {γ : RTy} (h : γ.isNormal = true) (r : ℕ) :
    H.safeSpanVerts γ r = ∅ := by
  have hs : γ.isSafe = false := by
    cases hs' : γ.isSafe
    · rfl
    · exact absurd ⟨h, hs'⟩ (RTy.not_isNormal_and_isSafe γ)
  unfold Heap.safeSpanVerts; simp [hs, h]

theorem Heap.cNormSpan_of_isNormal (H : Heap) {γ : RTy} (h : γ.isNormal = true) (r : ℕ) :
    H.cNormSpan γ r = H.cVerts r := by
  simp [Heap.cNormSpan, Heap.cVerts_eq_filter, H.normSpanVerts_of_isNormal h]

theorem Heap.cNormSpan_of_isSafe (H : Heap) {γ : RTy} (h : γ.isSafe = true) (r : ℕ) :
    H.cNormSpan γ r = ∅ := by
  simp [Heap.cNormSpan, H.normSpanVerts_of_isSafe h]

theorem Heap.cSafeSpan_of_isSafe (H : Heap) {γ : RTy} (h : γ.isSafe = true) (r : ℕ) :
    H.cSafeSpan γ r = H.cVerts r := by
  simp [Heap.cSafeSpan, Heap.cVerts_eq_filter, H.safeSpanVerts_of_isSafe h]

theorem Heap.cSafeSpan_of_isNormal (H : Heap) {γ : RTy} (h : γ.isNormal = true) (r : ℕ) :
    H.cSafeSpan γ r = ∅ := by
  simp [Heap.cSafeSpan, H.safeSpanVerts_of_isNormal h]

/-- `♯_γ(v) ⊆ v` as vertex sets. -/
theorem Heap.normSpanVerts_subset_reach (H : Heap) (γ : RTy) (r : ℕ) :
    H.normSpanVerts γ r ⊆ H.reach r := by
  induction γ generalizing r with
  | normUnit | safeUnit | normMu _ | safeMu _ =>
    unfold Heap.normSpanVerts; split_ifs <;> simp
  | sum γ₁ γ₂ ih₁ ih₂ =>
    unfold Heap.normSpanVerts
    split_ifs with hn hs hr
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · cases hnd : H.nodes[r]'hr with
      | inj b t₁ t₂ c =>
        rw [H.reach_eq hr, hnd]
        cases b <;> dsimp only
        · exact Finset.insert_subset_insert r (ih₂ c)
        · exact Finset.insert_subset_insert r (ih₁ c)
      | _ => exact Finset.empty_subset _
    · exact Finset.empty_subset _
  | prod γ₁ γ₂ ih₁ ih₂ =>
    unfold Heap.normSpanVerts
    split_ifs with hn hs hr
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · cases hnd : H.nodes[r]'hr with
      | pair t₁ t₂ c₁ c₂ =>
        rw [H.reach_eq hr, hnd]
        dsimp only
        exact Finset.insert_subset_insert r (Finset.union_subset_union (ih₁ c₁) (ih₂ c₂))
      | _ => exact Finset.empty_subset _
    · exact Finset.empty_subset _

/-- `♭_γ(v) ⊆ v` as vertex sets. -/
theorem Heap.safeSpanVerts_subset_reach (H : Heap) (γ : RTy) (r : ℕ) :
    H.safeSpanVerts γ r ⊆ H.reach r := by
  induction γ generalizing r with
  | normUnit | safeUnit | normMu _ | safeMu _ =>
    unfold Heap.safeSpanVerts; split_ifs <;> simp
  | sum γ₁ γ₂ ih₁ ih₂ =>
    unfold Heap.safeSpanVerts
    split_ifs with hs hn hr
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · cases hnd : H.nodes[r]'hr with
      | inj b t₁ t₂ c =>
        rw [H.reach_eq hr, hnd]
        cases b <;> dsimp only
        · exact Finset.insert_subset_insert r (ih₂ c)
        · exact Finset.insert_subset_insert r (ih₁ c)
      | _ => exact Finset.empty_subset _
    · exact Finset.empty_subset _
  | prod γ₁ γ₂ ih₁ ih₂ =>
    unfold Heap.safeSpanVerts
    split_ifs with hs hn hr
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · cases hnd : H.nodes[r]'hr with
      | pair t₁ t₂ c₁ c₂ =>
        rw [H.reach_eq hr, hnd]
        dsimp only
        exact Finset.insert_subset_insert r (Finset.union_subset_union (ih₁ c₁) (ih₂ c₂))
      | _ => exact Finset.empty_subset _
    · exact Finset.empty_subset _

/-- `cNormSpan γ r ⊆ cVerts r`. -/
theorem Heap.cNormSpan_subset_cVerts (H : Heap) (γ : RTy) (r : ℕ) :
    H.cNormSpan γ r ⊆ H.cVerts r :=
  Finset.filter_subset_filter _ (H.normSpanVerts_subset_reach γ r)

/-- `cSafeSpan γ r ⊆ cVerts r`. -/
theorem Heap.cSafeSpan_subset_cVerts (H : Heap) (γ : RTy) (r : ℕ) :
    H.cSafeSpan γ r ⊆ H.cVerts r :=
  Finset.filter_subset_filter _ (H.safeSpanVerts_subset_reach γ r)

/-- Every vertex of a well-typed VTG lies in `♯_γ(v) ∪ ♭_γ(v)` (key for Lemma `l:res`). -/
theorem Heap.reach_subset_normSpan_union_safeSpan {H : Heap} {γ : RTy} {r : ℕ}
    (h : H.HasType r γ.toNorm) :
    H.reach r ⊆ H.normSpanVerts γ r ∪ H.safeSpanVerts γ r := by
  induction γ generalizing r with
  | normUnit | normMu _ =>
    rw [H.normSpanVerts_of_isNormal rfl]; exact Finset.subset_union_left
  | safeUnit | safeMu _ =>
    rw [H.safeSpanVerts_of_isSafe rfl]; exact Finset.subset_union_right
  | sum γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · rw [H.normSpanVerts_of_isNormal hn]; exact Finset.subset_union_left
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H.safeSpanVerts_of_isSafe hs]; exact Finset.subset_union_right
      · have hr := h.lt_len
        have hwt := h
        rw [H.hasType_eq hr] at hwt
        cases hnd : H.nodes[r]'hr with
        | inj b t₁ t₂ c =>
          rw [hnd] at hwt
          simp only [RTy.toNorm_sum, NormTy.sum.injEq] at hwt
          obtain ⟨⟨rfl, rfl⟩, hc_ty⟩ := hwt
          rw [H.reach_eq hr, hnd]
          unfold Heap.normSpanVerts Heap.safeSpanVerts
          simp only [hn, hs, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hnd]
          cases b
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢
            rcases hu with rfl | hcu
            · exact Or.inl (Or.inl rfl)
            · have := ih₂ hc_ty hcu
              simp only [Finset.mem_union] at this
              rcases this with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inr h2)
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢
            rcases hu with rfl | hcu
            · exact Or.inl (Or.inl rfl)
            · have := ih₁ hc_ty hcu
              simp only [Finset.mem_union] at this
              rcases this with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inr h2)
        | _ => rw [hnd] at hwt; simp at hwt
  | prod γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · rw [H.normSpanVerts_of_isNormal hn]; exact Finset.subset_union_left
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H.safeSpanVerts_of_isSafe hs]; exact Finset.subset_union_right
      · have hr := h.lt_len
        have hwt := h
        rw [H.hasType_eq hr] at hwt
        cases hnd : H.nodes[r]'hr with
        | pair t₁ t₂ c₁ c₂ =>
          rw [hnd] at hwt
          simp only [RTy.toNorm_prod, NormTy.prod.injEq] at hwt
          obtain ⟨⟨rfl, rfl⟩, h₁, h₂⟩ := hwt
          rw [H.reach_eq hr, hnd]
          unfold Heap.normSpanVerts Heap.safeSpanVerts
          simp only [hn, hs, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hnd]
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_union] at hu ⊢
          rcases hu with rfl | hu₁ | hu₂
          · exact Or.inl (Or.inl rfl)
          · have := ih₁ h₁ hu₁
            simp only [Finset.mem_union] at this
            rcases this with ha | hb
            · exact Or.inl (Or.inr (Or.inl ha))
            · exact Or.inr (Or.inr (Or.inl hb))
          · have := ih₂ h₂ hu₂
            simp only [Finset.mem_union] at this
            rcases this with ha | hb
            · exact Or.inl (Or.inr (Or.inr ha))
            · exact Or.inr (Or.inr (Or.inr hb))
        | _ => rw [hnd] at hwt; simp at hwt

/-- Every constructor vertex of a well-typed VTG lies in `cNormSpan ∪ cSafeSpan`. -/
theorem Heap.cVerts_subset_cNormSpan_union_cSafeSpan {H : Heap} {γ : RTy} {r : ℕ}
    (h : H.HasType r γ.toNorm) :
    H.cVerts r ⊆ H.cNormSpan γ r ∪ H.cSafeSpan γ r := by
  intro u hu
  obtain ⟨hreach, hcon⟩ := Finset.mem_filter.mp hu
  have hcov := H.reach_subset_normSpan_union_safeSpan h hreach
  simp only [Finset.mem_union] at hcov ⊢
  rcases hcov with hn | hs
  · exact Or.inl (Finset.mem_filter.mpr ⟨hn, hcon⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hs, hcon⟩)

/-- Normal span vertex sets are invariant under heap extension. -/
theorem Heap.normSpanVerts_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy)
    {r : ℕ} (hr : r < H₁.len) : H₂.normSpanVerts γ r = H₁.normSpanVerts γ r := by
  induction γ generalizing r with
  | normUnit | safeUnit | normMu _ | safeMu _ =>
    unfold Heap.normSpanVerts; split_ifs <;> simp [H₁.reach_prefix_eq hp hr]
  | sum γ₁ γ₂ ih₁ ih₂ =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · rw [H₂.normSpanVerts_of_isNormal hn, H₁.normSpanVerts_of_isNormal hn,
        H₁.reach_prefix_eq hp hr]
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H₂.normSpanVerts_of_isSafe hs, H₁.normSpanVerts_of_isSafe hs]
      · unfold Heap.normSpanVerts
        simp only [hn, hs, hr, hr₂, ↓reduceIte, ↓reduceDIte, hp.getElem_eq hr, Bool.false_eq_true]
        cases hnd : H₁.nodes[r]'hr with
        | inj b t₁ t₂ c =>
          have hc : c < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c (by simp [hnd])) hr
          cases b <;> dsimp only
          · rw [ih₂ hc]
          · rw [ih₁ hc]
        | _ => rfl
  | prod γ₁ γ₂ ih₁ ih₂ =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · rw [H₂.normSpanVerts_of_isNormal hn, H₁.normSpanVerts_of_isNormal hn,
        H₁.reach_prefix_eq hp hr]
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H₂.normSpanVerts_of_isSafe hs, H₁.normSpanVerts_of_isSafe hs]
      · unfold Heap.normSpanVerts
        simp only [hn, hs, hr, hr₂, ↓reduceIte, ↓reduceDIte, hp.getElem_eq hr, Bool.false_eq_true]
        cases hnd : H₁.nodes[r]'hr with
        | pair t₁ t₂ c₁ c₂ =>
          have hc₁ : c₁ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₁ (by simp [hnd])) hr
          have hc₂ : c₂ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₂ (by simp [hnd])) hr
          dsimp only
          rw [ih₁ hc₁, ih₂ hc₂]
        | _ => rfl

/-- Safe span vertex sets are invariant under heap extension. -/
theorem Heap.safeSpanVerts_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy)
    {r : ℕ} (hr : r < H₁.len) : H₂.safeSpanVerts γ r = H₁.safeSpanVerts γ r := by
  induction γ generalizing r with
  | normUnit | safeUnit | normMu _ | safeMu _ =>
    unfold Heap.safeSpanVerts; split_ifs <;> simp [H₁.reach_prefix_eq hp hr]
  | sum γ₁ γ₂ ih₁ ih₂ =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
    · rw [H₂.safeSpanVerts_of_isSafe hs, H₁.safeSpanVerts_of_isSafe hs, H₁.reach_prefix_eq hp hr]
    · by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
      · rw [H₂.safeSpanVerts_of_isNormal hn, H₁.safeSpanVerts_of_isNormal hn]
      · unfold Heap.safeSpanVerts
        simp only [hs, hn, hr, hr₂, ↓reduceIte, ↓reduceDIte, hp.getElem_eq hr, Bool.false_eq_true]
        cases hnd : H₁.nodes[r]'hr with
        | inj b t₁ t₂ c =>
          have hc : c < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c (by simp [hnd])) hr
          cases b <;> dsimp only
          · rw [ih₂ hc]
          · rw [ih₁ hc]
        | _ => rfl
  | prod γ₁ γ₂ ih₁ ih₂ =>
    have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
    by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
    · rw [H₂.safeSpanVerts_of_isSafe hs, H₁.safeSpanVerts_of_isSafe hs, H₁.reach_prefix_eq hp hr]
    · by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
      · rw [H₂.safeSpanVerts_of_isNormal hn, H₁.safeSpanVerts_of_isNormal hn]
      · unfold Heap.safeSpanVerts
        simp only [hs, hn, hr, hr₂, ↓reduceIte, ↓reduceDIte, hp.getElem_eq hr, Bool.false_eq_true]
        cases hnd : H₁.nodes[r]'hr with
        | pair t₁ t₂ c₁ c₂ =>
          have hc₁ : c₁ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₁ (by simp [hnd])) hr
          have hc₂ : c₂ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₂ (by simp [hnd])) hr
          dsimp only
          rw [ih₁ hc₁, ih₂ hc₂]
        | _ => rfl

/-- `cNormSpan` is invariant under heap extension. -/
theorem Heap.cNormSpan_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy)
    {r : ℕ} (hr : r < H₁.len) : H₂.cNormSpan γ r = H₁.cNormSpan γ r := by
  unfold Heap.cNormSpan
  rw [H₁.normSpanVerts_prefix_eq hp γ hr]
  apply Finset.filter_congr
  intro u hu
  have hult := H₁.reach_lt_len hr (H₁.normSpanVerts_subset_reach γ r hu)
  simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq hult]

/-- `cSafeSpan` is invariant under heap extension. -/
theorem Heap.cSafeSpan_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy)
    {r : ℕ} (hr : r < H₁.len) : H₂.cSafeSpan γ r = H₁.cSafeSpan γ r := by
  unfold Heap.cSafeSpan
  rw [H₁.safeSpanVerts_prefix_eq hp γ hr]
  apply Finset.filter_congr
  intro u hu
  have hult := H₁.reach_lt_len hr (H₁.safeSpanVerts_subset_reach γ r hu)
  simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq hult]

/-- `cNonNormSpan` is invariant under heap extension. -/
theorem Heap.cNonNormSpan_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy)
    {r : ℕ} (hr : r < H₁.len) : H₂.cNonNormSpan γ r = H₁.cNonNormSpan γ r := by
  unfold Heap.cNonNormSpan
  have hcv : H₂.cVerts r = H₁.cVerts r := by
    rw [Heap.cVerts_eq_filter]
    rw [H₁.reach_prefix_eq hp hr]
    apply Finset.filter_congr
    intro u hu
    simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq (H₁.reach_lt_len hr hu)]
  rw [hcv, H₁.cNormSpan_prefix_eq hp γ hr]

/-- Constructor vertices of the normal span of a pair equal the union of its components' normal
spans. -/
theorem Heap.cNormSpan_pair {H : Heap} {γ₁ γ₂ : RTy} {r c₁ c₂ : ℕ} {t₁ t₂ : NormTy}
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .pair t₁ t₂ c₁ c₂) :
    H.cNormSpan (.prod γ₁ γ₂) r = H.cNormSpan γ₁ c₁ ∪ H.cNormSpan γ₂ c₂ := by
  have hnot : H.isConstr r = false := by
    simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr, hnd]
  by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
  · simp only [RTy.isNormal_prod, Bool.and_eq_true] at hn
    rw [H.cNormSpan_of_isNormal (by simp [hn]),
      H.cNormSpan_of_isNormal hn.1, H.cNormSpan_of_isNormal hn.2]
    simp only [Heap.cVerts_eq_filter]
    rw [H.reach_eq hr, hnd]
    simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true, ↓reduceIte]
  · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
    · simp only [RTy.isSafe_prod, Bool.and_eq_true] at hs
      rw [H.cNormSpan_of_isSafe (by simp [hs]),
        H.cNormSpan_of_isSafe hs.1, H.cNormSpan_of_isSafe hs.2]
      simp
    · conv_lhs => unfold Heap.cNormSpan Heap.normSpanVerts
      simp only [hn, hs, hr, ↓reduceDIte, hnd]
      simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Constructor vertices of the normal span of an injection equal the normal span of its child. -/
theorem Heap.cNormSpan_inj {H : Heap} {γ₁ γ₂ : RTy} {r c : ℕ} {b : Bool} {t₁ t₂ : NormTy}
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .inj b t₁ t₂ c) :
    H.cNormSpan (.sum γ₁ γ₂) r = H.cNormSpan (if b then γ₁ else γ₂) c := by
  have hnot : H.isConstr r = false := by
    simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr, hnd]
  by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
  · simp only [RTy.isNormal_sum, Bool.and_eq_true] at hn
    rw [H.cNormSpan_of_isNormal (by simp [hn])]
    have hnb : (if b then γ₁ else γ₂).isNormal = true := by cases b <;> simp [hn]
    rw [H.cNormSpan_of_isNormal hnb]
    simp only [Heap.cVerts_eq_filter]
    rw [H.reach_eq hr, hnd]
    simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
  · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
    · simp only [RTy.isSafe_sum, Bool.and_eq_true] at hs
      rw [H.cNormSpan_of_isSafe (by simp [hs])]
      have hsb : (if b then γ₁ else γ₂).isSafe = true := by cases b <;> simp [hs]
      rw [H.cNormSpan_of_isSafe hsb]
    · conv_lhs => unfold Heap.cNormSpan Heap.normSpanVerts
      simp only [hn, hs, hr, ↓reduceDIte, hnd]
      cases b <;>
        simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Constructor vertices of the safe span of a pair equal the union of its components' safe
spans. -/
theorem Heap.cSafeSpan_pair {H : Heap} {γ₁ γ₂ : RTy} {r c₁ c₂ : ℕ} {t₁ t₂ : NormTy}
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .pair t₁ t₂ c₁ c₂) :
    H.cSafeSpan (.prod γ₁ γ₂) r = H.cSafeSpan γ₁ c₁ ∪ H.cSafeSpan γ₂ c₂ := by
  have hnot : H.isConstr r = false := by
    simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr, hnd]
  by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
  · simp only [RTy.isSafe_prod, Bool.and_eq_true] at hs
    rw [H.cSafeSpan_of_isSafe (by simp [hs]),
      H.cSafeSpan_of_isSafe hs.1, H.cSafeSpan_of_isSafe hs.2]
    simp only [Heap.cVerts_eq_filter]
    rw [H.reach_eq hr, hnd]
    simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true, ↓reduceIte]
  · by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · simp only [RTy.isNormal_prod, Bool.and_eq_true] at hn
      rw [H.cSafeSpan_of_isNormal (by simp [hn]),
        H.cSafeSpan_of_isNormal hn.1, H.cSafeSpan_of_isNormal hn.2]
      simp
    · conv_lhs => unfold Heap.cSafeSpan Heap.safeSpanVerts
      simp only [hs, hn, hr, ↓reduceDIte, hnd]
      simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Constructor vertices of the safe span of an injection equal the safe span of its child. -/
theorem Heap.cSafeSpan_inj {H : Heap} {γ₁ γ₂ : RTy} {r c : ℕ} {b : Bool} {t₁ t₂ : NormTy}
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .inj b t₁ t₂ c) :
    H.cSafeSpan (.sum γ₁ γ₂) r = H.cSafeSpan (if b then γ₁ else γ₂) c := by
  have hnot : H.isConstr r = false := by
    simp [Heap.isConstr_eq_getElem?, List.getElem?_eq_getElem hr, hnd]
  by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
  · simp only [RTy.isSafe_sum, Bool.and_eq_true] at hs
    rw [H.cSafeSpan_of_isSafe (by simp [hs])]
    have hsb : (if b then γ₁ else γ₂).isSafe = true := by cases b <;> simp [hs]
    rw [H.cSafeSpan_of_isSafe hsb]
    simp only [Heap.cVerts_eq_filter]
    rw [H.reach_eq hr, hnd]
    simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
  · by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · simp only [RTy.isNormal_sum, Bool.and_eq_true] at hn
      rw [H.cSafeSpan_of_isNormal (by simp [hn])]
      have hnb : (if b then γ₁ else γ₂).isNormal = true := by cases b <;> simp [hn]
      rw [H.cSafeSpan_of_isNormal hnb]
    · conv_lhs => unfold Heap.cSafeSpan Heap.safeSpanVerts
      simp only [hs, hn, hr, ↓reduceDIte, hnd]
      cases b <;>
        simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ### Labeled Span Subgraphs and DAG Isomorphism (Appendix A.4) -/

/-- Labeled node in a span subgraph `♯_γ(v)`, where outgoing edges to empty (`K_0`) child spans
are omitted (`Option ℕ`), faithful to Definition `d:spans`(b) (`ms.tex:2903-2920`). -/
inductive SpanNode : Type
  /-- Unit vertex. -/
  | unit : SpanNode
  /-- Injection vertex with optional outgoing edge (omitted when child span is `K_0`). -/
  | inj (left : Bool) (t₁ t₂ : NormTy) (child : Option ℕ) : SpanNode
  /-- Pair vertex with optional `π₁`, `π₂` edges (each omitted when its child span is `K_0`). -/
  | pair (t₁ t₂ : NormTy) (fst snd : Option ℕ) : SpanNode
  /-- Data-type constructor vertex. -/
  | constr (P : PolyF) (child : ℕ) : SpanNode
  deriving DecidableEq, Repr

/-- Map vertex identifiers inside a `SpanNode` along a function `f`. -/
@[expose] def SpanNode.map (f : ℕ → ℕ) : SpanNode → SpanNode
  | .unit => .unit
  | .inj b t₁ t₂ c => .inj b t₁ t₂ (c.map f)
  | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (c₁.map f) (c₂.map f)
  | .constr P c => .constr P (f c)

/-- Outgoing child vertex identifiers of a `SpanNode`. -/
@[expose] def SpanNode.children : SpanNode → List ℕ
  | .unit => []
  | .inj _ _ _ none => []
  | .inj _ _ _ (some c) => [c]
  | .pair _ _ none none => []
  | .pair _ _ (some c₁) none => [c₁]
  | .pair _ _ none (some c₂) => [c₂]
  | .pair _ _ (some c₁) (some c₂) => [c₁, c₂]
  | .constr _ c => [c]

/-- Convert a full `VNode` into a `SpanNode` with all outgoing edges present. -/
@[expose] def VNode.toSpanNode : VNode → SpanNode
  | .unit => .unit
  | .inj b t₁ t₂ c => .inj b t₁ t₂ (some c)
  | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (some c₁) (some c₂)
  | .constr P c => .constr P c

/-- Edge-wise union of two `SpanNode`s at the same vertex (`ms.tex:2880, 2916`). -/
@[expose] def SpanNode.union : SpanNode → SpanNode → SpanNode
  | .inj b t₁ t₂ c₁, .inj _ _ _ c₂ => .inj b t₁ t₂ (c₁ <|> c₂)
  | .pair t₁ t₂ a₁ b₁, .pair _ _ a₂ b₂ => .pair t₁ t₂ (a₁ <|> a₂) (b₁ <|> b₂)
  | n₁, _ => n₁

theorem SpanNode.mem_children_union {n₁ n₂ : SpanNode} {d : ℕ}
    (hd : d ∈ (n₁.union n₂).children) : d ∈ n₁.children ∨ d ∈ n₂.children := by
  cases n₁ with
  | unit => exact Or.inl hd
  | constr _ _ => exact Or.inl hd
  | inj _ _ _ c₁ =>
    cases n₂ with
    | inj _ _ _ c₂ =>
      cases c₁ <;> cases c₂ <;> simp [SpanNode.union, SpanNode.children] at hd ⊢ <;> tauto
    | _ => exact Or.inl hd
  | pair _ _ a₁ b₁ =>
    cases n₂ with
    | pair _ _ a₂ b₂ =>
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp [SpanNode.union, SpanNode.children] at hd ⊢ <;> tauto
    | _ => exact Or.inl hd

/-- A labeled rooted span subgraph (possibly empty `K_0` when `root = none`). -/
structure SpanGraph : Type where
  /-- Finite set of vertices in the subgraph. -/
  verts : Finset ℕ
  /-- Optional root vertex (`none` represents the empty graph `K_0`). -/
  root : Option ℕ
  /-- Node label and outgoing edges for each vertex in `verts`. -/
  label : ℕ → SpanNode
  /-- If the graph is nonempty, its root belongs to `verts`. -/
  root_mem : ∀ r, root = some r → r ∈ verts
  /-- Every outgoing edge of a vertex in `verts` targets a vertex in `verts`. -/
  closed : ∀ u ∈ verts, ∀ c ∈ (label u).children, c ∈ verts

/-- Empty span graph `K_0 = (∅, ∅)` (`ms.tex:2878`). -/
@[expose] def SpanGraph.empty : SpanGraph where
  verts := ∅
  root := none
  label := fun _ ↦ .unit
  root_mem := by intro r hr; cases hr
  closed := by intro u hu; simp at hu

/-- Full VTG subgraph rooted at `r` in heap `H` as a `SpanGraph`. -/
@[expose] def Heap.fullSpanGraph (H : Heap) (r : ℕ) : SpanGraph where
  verts := H.reach r
  root := if r < H.len then some r else none
  label := fun u ↦
    match H.nodes[u]? with
    | some nd => nd.toSpanNode
    | none => .unit
  root_mem := by
    intro r' hr'
    split_ifs at hr' with hr
    cases hr'; exact H.mem_reach_self hr
  closed := by
    intro u hu c hc
    have hru : u ≤ r := H.reach_le hu
    have hr : r < H.len := by
      by_contra h
      rw [H.reach_of_ge h] at hu
      simp at hu
    have hult : u < H.len := Nat.lt_of_le_of_lt hru hr
    rw [List.getElem?_eq_getElem hult] at hc
    have hch : c ∈ (H.nodes[u]'hult).children := by
      cases hnd : H.nodes[u]'hult <;>
        simp only [hnd, VNode.toSpanNode, SpanNode.children, VNode.children_unit,
          VNode.children_inj, VNode.children_pair, VNode.children_constr] at hc ⊢ <;> exact hc
    exact H.child_mem_reach hu hult hch

/-- Exact `γ`-normal span subgraph `♯_γ(v)` of vertex `r` in heap `H`
(Definition `d:spans`(b), `ms.tex:2894-2921`). -/
@[expose] def Heap.normSpanGraph (H : Heap) (γ : RTy) (r : ℕ) : SpanGraph :=
  if γ.isNormal then H.fullSpanGraph r
  else if γ.isSafe then SpanGraph.empty
  else if hr : r < H.nodes.length then
    match γ, H.nodes[r] with
    | .sum γ₁ _, .inj true t₁ t₂ c =>
      let G := H.normSpanGraph γ₁ c
      let nd : SpanNode := .inj true t₁ t₂ G.root
      ⟨insert r G.verts, some r, fun u ↦ if u = r then nd else G.label u,
        by intro r' hr'; cases hr'; simp,
        by
          intro u hu d hd
          simp only [Finset.mem_insert] at hu
          by_cases hur : u = r
          · subst hur
            simp only [↓reduceIte, nd] at hd
            cases hGr : G.root with
            | none => simp [hGr, SpanNode.children] at hd
            | some rg =>
              simp only [hGr, SpanNode.children, List.mem_singleton] at hd
              subst hd
              exact Finset.mem_insert_of_mem (G.root_mem d hGr)
          · simp only [hur, ↓reduceIte] at hd
            have huG : u ∈ G.verts := hu.resolve_left hur
            exact Finset.mem_insert_of_mem (G.closed u huG d hd)⟩
    | .sum _ γ₂, .inj false t₁ t₂ c =>
      let G := H.normSpanGraph γ₂ c
      let nd : SpanNode := .inj false t₁ t₂ G.root
      ⟨insert r G.verts, some r, fun u ↦ if u = r then nd else G.label u,
        by intro r' hr'; cases hr'; simp,
        by
          intro u hu d hd
          simp only [Finset.mem_insert] at hu
          by_cases hur : u = r
          · subst hur
            simp only [↓reduceIte, nd] at hd
            cases hGr : G.root with
            | none => simp [hGr, SpanNode.children] at hd
            | some rg =>
              simp only [hGr, SpanNode.children, List.mem_singleton] at hd
              subst hd
              exact Finset.mem_insert_of_mem (G.root_mem d hGr)
          · simp only [hur, ↓reduceIte] at hd
            have huG : u ∈ G.verts := hu.resolve_left hur
            exact Finset.mem_insert_of_mem (G.closed u huG d hd)⟩
    | .prod γ₁ γ₂, .pair t₁ t₂ c₁ c₂ =>
      let G₁ := H.normSpanGraph γ₁ c₁
      let G₂ := H.normSpanGraph γ₂ c₂
      let nd : SpanNode := .pair t₁ t₂ G₁.root G₂.root
      ⟨insert r (G₁.verts ∪ G₂.verts), some r,
        fun u ↦ if u = r then nd
          else if u ∈ G₁.verts then
            if u ∈ G₂.verts then (G₁.label u).union (G₂.label u) else G₁.label u
          else G₂.label u,
        by intro r' hr'; cases hr'; simp,
        by
          intro u hu d hd
          simp only [Finset.mem_insert, Finset.mem_union] at hu
          by_cases hur : u = r
          · subst hur
            simp only [↓reduceIte, nd] at hd
            cases hG₁ : G₁.root <;> cases hG₂ : G₂.root <;>
              simp only [hG₁, hG₂, SpanNode.children, List.mem_cons, List.not_mem_nil,
                or_false] at hd
            · subst hd
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (G₂.root_mem _ hG₂))
            · subst hd
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (G₁.root_mem _ hG₁))
            · rcases hd with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (G₁.root_mem _ hG₁))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (G₂.root_mem _ hG₂))
          · simp only [hur, ↓reduceIte] at hd
            split_ifs at hd with hu₁ hu₂
            · rcases SpanNode.mem_children_union hd with h1 | h2
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (G₁.closed u hu₁ d h1))
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (G₂.closed u hu₂ d h2))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (G₁.closed u hu₁ d hd))
            · have hu₂' : u ∈ G₂.verts := by
                rcases hu with h | h | h
                · exact absurd h hur
                · exact absurd h hu₁
                · exact h
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (G₂.closed u hu₂' d hd))⟩
    | _, _ => SpanGraph.empty
  else SpanGraph.empty

theorem Heap.normSpanGraph_of_isNormal (H : Heap) {γ : RTy} (h : γ.isNormal = true) (r : ℕ) :
    H.normSpanGraph γ r = H.fullSpanGraph r := by
  unfold Heap.normSpanGraph; simp [h]

theorem Heap.normSpanGraph_of_isSafe (H : Heap) {γ : RTy} (h : γ.isSafe = true) (r : ℕ) :
    H.normSpanGraph γ r = SpanGraph.empty := by
  have hn : γ.isNormal = false := by
    cases hn' : γ.isNormal with
    | false => rfl
    | true => exact absurd ⟨hn', h⟩ (RTy.not_isNormal_and_isSafe γ)
  unfold Heap.normSpanGraph; simp [hn, h]

theorem Heap.normSpanGraph_sum_inj {H : Heap} {γ₁ γ₂ : RTy} {r c : ℕ} {b : Bool} {t₁ t₂ : NormTy}
    (hn : (RTy.sum γ₁ γ₂).isNormal = false) (hs : (RTy.sum γ₁ γ₂).isSafe = false)
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .inj b t₁ t₂ c) :
    let G := H.normSpanGraph (.sum γ₁ γ₂) r
    let Gc := H.normSpanGraph (if b then γ₁ else γ₂) c
    G.verts = insert r Gc.verts ∧ G.root = some r ∧
    (∀ u, G.label u = if u = r then .inj b t₁ t₂ Gc.root else Gc.label u) := by
  have hr' : r < H.nodes.length := hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]
    cases b <;> rfl
  · conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]
    cases b <;> rfl
  · intro u
    conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]
    cases b <;> rfl

theorem Heap.normSpanGraph_prod_pair {H : Heap} {γ₁ γ₂ : RTy} {r c₁ c₂ : ℕ} {t₁ t₂ : NormTy}
    (hn : (RTy.prod γ₁ γ₂).isNormal = false) (hs : (RTy.prod γ₁ γ₂).isSafe = false)
    (hr : r < H.len) (hnd : H.nodes[r]'hr = .pair t₁ t₂ c₁ c₂) :
    let G := H.normSpanGraph (.prod γ₁ γ₂) r
    let G₁ := H.normSpanGraph γ₁ c₁
    let G₂ := H.normSpanGraph γ₂ c₂
    G.verts = insert r (G₁.verts ∪ G₂.verts) ∧ G.root = some r ∧
    (∀ u, G.label u = if u = r then .pair t₁ t₂ G₁.root G₂.root
      else if u ∈ G₁.verts then
        if u ∈ G₂.verts then (G₁.label u).union (G₂.label u) else G₁.label u
      else G₂.label u) := by
  have hr' : r < H.nodes.length := hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]
  · conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]
  · intro u
    conv_lhs => unfold Heap.normSpanGraph
    simp only [hn, hs, Bool.false_eq_true, ↓reduceIte, hr', ↓reduceDIte, hnd]

theorem Heap.normSpanGraph_of_ge {H : Heap} {γ : RTy} {r : ℕ}
    (hn : γ.isNormal = false) (hs : γ.isSafe = false) (hge : ¬ r < H.len) :
    H.normSpanGraph γ r = SpanGraph.empty := by
  have hge' : ¬ r < H.nodes.length := hge
  unfold Heap.normSpanGraph
  simp [hn, hs, hge']

theorem Heap.normSpanGraph_root_eq_some {H : Heap} {γ : RTy} {r x : ℕ}
    (hx : (H.normSpanGraph γ r).root = some x) : x = r := by
  unfold Heap.normSpanGraph at hx
  split_ifs at hx with h1 h2 h3
  · simp only [Heap.fullSpanGraph] at hx; split_ifs at hx; exact (Option.some.inj hx).symm
  · simp [SpanGraph.empty] at hx
  · cases γ with
    | normUnit | safeUnit | normMu _ | safeMu _ => simp [SpanGraph.empty] at hx
    | sum _ _ =>
      cases hnd : H.nodes[r]'h3 with
      | inj b _ _ _ =>
        rw [hnd] at hx
        cases b <;> exact (Option.some.inj hx).symm
      | unit | pair _ _ _ _ | constr _ _ => rw [hnd] at hx; simp [SpanGraph.empty] at hx
    | prod _ _ =>
      cases hnd : H.nodes[r]'h3 with
      | pair _ _ _ _ => rw [hnd] at hx; exact (Option.some.inj hx).symm
      | unit | inj _ _ _ _ | constr _ _ => rw [hnd] at hx; simp [SpanGraph.empty] at hx
  · simp [SpanGraph.empty] at hx

theorem Heap.normSpanGraph_verts_subset_reach (H : Heap) (γ : RTy) (r : ℕ) :
    (H.normSpanGraph γ r).verts ⊆ H.reach r := by
  induction γ generalizing r with
  | normUnit | normMu _ =>
    rw [H.normSpanGraph_of_isNormal rfl]; simp [Heap.fullSpanGraph]
  | safeUnit | safeMu _ =>
    rw [H.normSpanGraph_of_isSafe rfl]; simp [SpanGraph.empty]
  | sum γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · rw [H.normSpanGraph_of_isNormal hn]; simp [Heap.fullSpanGraph]
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H.normSpanGraph_of_isSafe hs]; simp [SpanGraph.empty]
      · have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        by_cases hr : r < H.len
        · cases hnd : H.nodes[r]'hr with
          | inj b t₁ t₂ c =>
            rw [(H.normSpanGraph_sum_inj hn' hs' hr hnd).1]
            intro u hu; simp only [Finset.mem_insert] at hu
            rw [H.reach_eq hr, hnd]
            rcases hu with rfl | hcu
            · exact Finset.mem_insert_self _ _
            · cases b
              · exact Finset.mem_insert_of_mem (ih₂ c hcu)
              · exact Finset.mem_insert_of_mem (ih₁ c hcu)
          | unit | pair _ _ _ _ | constr _ _ =>
            have hr' : r < H.nodes.length := hr
            unfold Heap.normSpanGraph
            simp [hn', hs', hr', hnd, SpanGraph.empty]
        · rw [H.normSpanGraph_of_ge hn' hs' hr]; simp [SpanGraph.empty]
  | prod γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · rw [H.normSpanGraph_of_isNormal hn]; simp [Heap.fullSpanGraph]
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H.normSpanGraph_of_isSafe hs]; simp [SpanGraph.empty]
      · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        by_cases hr : r < H.len
        · cases hnd : H.nodes[r]'hr with
          | pair t₁ t₂ c₁ c₂ =>
            rw [(H.normSpanGraph_prod_pair hn' hs' hr hnd).1]
            intro u hu; simp only [Finset.mem_insert, Finset.mem_union] at hu
            rw [H.reach_eq hr, hnd]
            rcases hu with rfl | h1 | h2
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ c₁ h1))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ c₂ h2))
          | unit | inj _ _ _ _ | constr _ _ =>
            have hr' : r < H.nodes.length := hr
            unfold Heap.normSpanGraph
            simp [hn', hs', hr', hnd, SpanGraph.empty]
        · rw [H.normSpanGraph_of_ge hn' hs' hr]; simp [SpanGraph.empty]

theorem Heap.normSpanGraph_verts_lt_len (H : Heap) (γ : RTy) {r : ℕ} (hr : r < H.len) :
    ∀ u ∈ (H.normSpanGraph γ r).verts, u < H.len := fun _ hu ↦
  H.reach_lt_len hr (H.normSpanGraph_verts_subset_reach γ r hu)

theorem Heap.fullSpanGraph_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) {r : ℕ}
    (hr : r < H₁.len) :
    (H₂.fullSpanGraph r).verts = (H₁.fullSpanGraph r).verts ∧
    (H₂.fullSpanGraph r).root = (H₁.fullSpanGraph r).root ∧
    (∀ u ∈ (H₁.fullSpanGraph r).verts,
      (H₂.fullSpanGraph r).label u = (H₁.fullSpanGraph r).label u) := by
  have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
  refine ⟨H₁.reach_prefix_eq hp hr, by simp [Heap.fullSpanGraph, hr, hr₂], fun u hu ↦ ?_⟩
  simp only [Heap.fullSpanGraph] at hu ⊢
  rw [hp.getElem?_eq (H₁.reach_lt_len hr hu)]

theorem Heap.normSpanGraph_prefix_eq {H₁ H₂ : Heap} (hp : H₁.Prefix H₂) (γ : RTy) {r : ℕ}
    (hr : r < H₁.len) :
    (H₂.normSpanGraph γ r).verts = (H₁.normSpanGraph γ r).verts ∧
    (H₂.normSpanGraph γ r).root = (H₁.normSpanGraph γ r).root ∧
    (∀ u ∈ (H₁.normSpanGraph γ r).verts,
      (H₂.normSpanGraph γ r).label u = (H₁.normSpanGraph γ r).label u) := by
  induction γ generalizing r with
  | normUnit | normMu _ =>
    rw [H₂.normSpanGraph_of_isNormal rfl, H₁.normSpanGraph_of_isNormal rfl]
    exact H₁.fullSpanGraph_prefix_eq hp hr
  | safeUnit | safeMu _ =>
    rw [H₂.normSpanGraph_of_isSafe rfl, H₁.normSpanGraph_of_isSafe rfl]
    simp [SpanGraph.empty]
  | sum γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · rw [H₂.normSpanGraph_of_isNormal hn, H₁.normSpanGraph_of_isNormal hn]
      exact H₁.fullSpanGraph_prefix_eq hp hr
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H₂.normSpanGraph_of_isSafe hs, H₁.normSpanGraph_of_isSafe hs]
        simp [SpanGraph.empty]
      · have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
        cases hnd : H₁.nodes[r]'hr with
        | inj b t₁ t₂ c =>
          have hnd₂ : H₂.nodes[r]'hr₂ = .inj b t₁ t₂ c := by rw [hp.getElem_eq hr, hnd]
          obtain ⟨hv1, hrt1, hlb1⟩ := H₁.normSpanGraph_sum_inj hn' hs' hr hnd
          obtain ⟨hv2, hrt2, hlb2⟩ := H₂.normSpanGraph_sum_inj hn' hs' hr₂ hnd₂
          have hc : c < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c (by simp [hnd])) hr
          have hih : (H₂.normSpanGraph (if b then γ₁ else γ₂) c).verts =
              (H₁.normSpanGraph (if b then γ₁ else γ₂) c).verts ∧
              (H₂.normSpanGraph (if b then γ₁ else γ₂) c).root =
              (H₁.normSpanGraph (if b then γ₁ else γ₂) c).root ∧
              ∀ u ∈ (H₁.normSpanGraph (if b then γ₁ else γ₂) c).verts,
                (H₂.normSpanGraph (if b then γ₁ else γ₂) c).label u =
                (H₁.normSpanGraph (if b then γ₁ else γ₂) c).label u := by
            cases b
            · exact ih₂ hc
            · exact ih₁ hc
          obtain ⟨hv, hrt, hlb⟩ := hih
          refine ⟨by rw [hv1, hv2, hv], by rw [hrt1, hrt2], fun u hu ↦ ?_⟩
          rw [hv1, Finset.mem_insert] at hu
          rw [hlb1 u, hlb2 u]
          by_cases hur : u = r
          · subst hur; simp [hrt]
          · simp only [hur, ↓reduceIte]; exact hlb u (hu.resolve_left hur)
        | unit | pair _ _ _ _ | constr _ _ =>
          have hr1' : r < H₁.nodes.length := hr
          have hr2' : r < H₂.nodes.length := hr₂
          have hnd₂ : H₂.nodes[r]'hr2' = H₁.nodes[r]'hr1' := hp.getElem_eq hr
          unfold Heap.normSpanGraph
          simp [hn', hs', hr1', hr2', hnd₂, hnd, SpanGraph.empty]
  | prod γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · rw [H₂.normSpanGraph_of_isNormal hn, H₁.normSpanGraph_of_isNormal hn]
      exact H₁.fullSpanGraph_prefix_eq hp hr
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H₂.normSpanGraph_of_isSafe hs, H₁.normSpanGraph_of_isSafe hs]
        simp [SpanGraph.empty]
      · have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        have hr₂ : r < H₂.len := Nat.lt_of_lt_of_le hr hp.len_le
        cases hnd : H₁.nodes[r]'hr with
        | pair t₁ t₂ c₁ c₂ =>
          have hnd₂ : H₂.nodes[r]'hr₂ = .pair t₁ t₂ c₁ c₂ := by rw [hp.getElem_eq hr, hnd]
          obtain ⟨hv1, hrt1, hlb1⟩ := H₁.normSpanGraph_prod_pair hn' hs' hr hnd
          obtain ⟨hv2, hrt2, hlb2⟩ := H₂.normSpanGraph_prod_pair hn' hs' hr₂ hnd₂
          have hc₁ : c₁ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₁ (by simp [hnd])) hr
          have hc₂ : c₂ < H₁.len :=
            Nat.lt_trans (H₁.acyclic r hr c₂ (by simp [hnd])) hr
          obtain ⟨hvc₁, hrtc₁, hlbc₁⟩ := ih₁ hc₁
          obtain ⟨hvc₂, hrtc₂, hlbc₂⟩ := ih₂ hc₂
          refine ⟨by rw [hv1, hv2, hvc₁, hvc₂], by rw [hrt1, hrt2], fun u hu ↦ ?_⟩
          rw [hv1, Finset.mem_insert, Finset.mem_union] at hu
          rw [hlb1 u, hlb2 u]
          by_cases hur : u = r
          · subst hur; simp [hrtc₁, hrtc₂]
          · simp only [hur, ↓reduceIte, hvc₁, hvc₂]
            split_ifs with hu₁ hu₂
            · rw [hlbc₁ u hu₁, hlbc₂ u hu₂]
            · exact hlbc₁ u hu₁
            · rcases hu with h | h | h
              · exact absurd h hur
              · exact absurd h hu₁
              · exact hlbc₂ u h
        | unit | inj _ _ _ _ | constr _ _ =>
          have hr1' : r < H₁.nodes.length := hr
          have hr2' : r < H₂.nodes.length := hr₂
          have hnd₂ : H₂.nodes[r]'hr2' = H₁.nodes[r]'hr1' := hp.getElem_eq hr
          unfold Heap.normSpanGraph
          simp [hn', hs', hr1', hr2', hnd₂, hnd, SpanGraph.empty]

theorem Heap.normSpanGraph_root_of_hasType {H : Heap} {γ : RTy} {r : ℕ}
    (h : H.HasType r γ.toNorm) :
    (H.normSpanGraph γ r).root = if γ.isSafe then none else some r := by
  have hr := h.lt_len
  cases γ with
  | normUnit | normMu _ =>
    rw [H.normSpanGraph_of_isNormal rfl]; simp [Heap.fullSpanGraph, hr]
  | safeUnit | safeMu _ =>
    rw [H.normSpanGraph_of_isSafe rfl]; simp [SpanGraph.empty]
  | sum γ₁ γ₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · have hs : (RTy.sum γ₁ γ₂).isSafe = false := by
        cases hsb : (RTy.sum γ₁ γ₂).isSafe with
        | false => rfl
        | true => exact absurd (RTy.not_isNormal_and_isSafe _ ⟨hn, hsb⟩) id
      rw [H.normSpanGraph_of_isNormal hn]; simp [hs, Heap.fullSpanGraph, hr]
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · rw [H.normSpanGraph_of_isSafe hs]; simp [hs, SpanGraph.empty]
      · have hwt := h; rw [H.hasType_eq hr] at hwt
        cases hnd : H.nodes[r]'hr with
        | inj b _ _ _ =>
          have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
          have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
          rw [(H.normSpanGraph_sum_inj hn' hs' hr hnd).2.1]; simp [hs]
        | _ => rw [hnd] at hwt; simp at hwt
  | prod γ₁ γ₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · have hs : (RTy.prod γ₁ γ₂).isSafe = false := by
        cases hsb : (RTy.prod γ₁ γ₂).isSafe with
        | false => rfl
        | true => exact absurd (RTy.not_isNormal_and_isSafe _ ⟨hn, hsb⟩) id
      rw [H.normSpanGraph_of_isNormal hn]; simp [hs, Heap.fullSpanGraph, hr]
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · rw [H.normSpanGraph_of_isSafe hs]; simp [hs, SpanGraph.empty]
      · have hwt := h; rw [H.hasType_eq hr] at hwt
        cases hnd : H.nodes[r]'hr with
        | pair _ _ _ _ =>
          have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
          have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
          rw [(H.normSpanGraph_prod_pair hn' hs' hr hnd).2.1]; simp [hs]
        | _ => rw [hnd] at hwt; simp at hwt

/-- `sn` is an edge-subset of the full `VNode` `vn` (same constructor, type tags, and matching
present children). -/
@[expose] def SpanNode.SubOf : SpanNode → VNode → Prop
  | .unit, .unit => True
  | .inj b t₁ t₂ c, .inj b' t₁' t₂' c' =>
    b = b' ∧ t₁ = t₁' ∧ t₂ = t₂' ∧ ∀ x, c = some x → x = c'
  | .pair t₁ t₂ a b, .pair t₁' t₂' a' b' =>
    t₁ = t₁' ∧ t₂ = t₂' ∧ (∀ x, a = some x → x = a') ∧ ∀ y, b = some y → y = b'
  | .constr P c, .constr P' c' => P = P' ∧ c = c'
  | _, _ => False

/-- Edge-subset partial order on `SpanNode`s at the same vertex. -/
@[expose] def SpanNode.Le : SpanNode → SpanNode → Prop
  | .unit, .unit => True
  | .inj b t₁ t₂ c₁, .inj b' t₁' t₂' c₂ =>
    b = b' ∧ t₁ = t₁' ∧ t₂ = t₂' ∧ ∀ x, c₁ = some x → c₂ = some x
  | .pair t₁ t₂ a₁ b₁, .pair t₁' t₂' a₂ b₂ =>
    t₁ = t₁' ∧ t₂ = t₂' ∧ (∀ x, a₁ = some x → a₂ = some x) ∧ ∀ y, b₁ = some y → b₂ = some y
  | .constr P c₁, .constr P' c₂ => P = P' ∧ c₁ = c₂
  | _, _ => False

private theorem option_orElse_sub {a b : Option ℕ} {c : ℕ}
    (ha : ∀ x, a = some x → x = c) (hb : ∀ x, b = some x → x = c) :
    ∀ x, (a <|> b) = some x → x = c := by
  intro x hx
  cases a with
  | none => exact hb x hx
  | some y =>
    have hxy : some y = some x := hx
    injection hxy with hyx
    subst hyx; exact ha y rfl

private theorem option_le_orElse_right {a b : Option ℕ} {c : ℕ}
    (ha : ∀ x, a = some x → x = c) (hb : ∀ x, b = some x → x = c) :
    ∀ x, b = some x → (a <|> b) = some x := by
  intro x hx
  cases a with
  | none => exact hx
  | some y =>
    have hy := ha y rfl
    have hx' := hb x hx
    change some y = some x
    rw [hy, hx']

theorem SpanNode.union_self (n : SpanNode) : n.union n = n := by
  cases n with
  | unit | constr _ _ => rfl
  | inj _ _ _ c => cases c <;> rfl
  | pair _ _ a b => cases a <;> cases b <;> rfl

theorem VNode.toSpanNode_subOf (vn : VNode) : vn.toSpanNode.SubOf vn := by
  cases vn <;> simp [VNode.toSpanNode, SpanNode.SubOf]

theorem SpanNode.union_subOf {s₁ s₂ : SpanNode} {vn : VNode}
    (h₁ : s₁.SubOf vn) (h₂ : s₂.SubOf vn) : (s₁.union s₂).SubOf vn := by
  cases vn with
  | unit =>
    cases s₁ <;> try exact False.elim h₁
    exact trivial
  | constr _ _ =>
    cases s₁ <;> try exact False.elim h₁
    exact h₁
  | inj _ _ _ _ =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, option_orElse_sub h₁.2.2.2 h₂.2.2.2⟩
  | pair _ _ _ _ =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    exact ⟨h₁.1, h₁.2.1, option_orElse_sub h₁.2.2.1 h₂.2.2.1,
      option_orElse_sub h₁.2.2.2 h₂.2.2.2⟩

theorem SpanNode.map_union_of_subOf {s₁ s₂ : SpanNode} {vn : VNode}
    (h₁ : s₁.SubOf vn) (h₂ : s₂.SubOf vn) (f : ℕ → ℕ) :
    (s₁.union s₂).map f = (s₁.map f).union (s₂.map f) := by
  cases vn with
  | unit =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    rfl
  | constr _ _ =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    rfl
  | inj _ _ _ _ =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    rename_i _ _ _ c₁ _ _ _ c₂; cases c₁ <;> cases c₂ <;> rfl
  | pair _ _ _ _ =>
    cases s₁ <;> try exact False.elim h₁
    cases s₂ <;> try exact False.elim h₂
    rename_i _ _ a₁ b₁ _ _ a₂ b₂; cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

theorem SpanNode.le_refl (s : SpanNode) : s.Le s := by
  cases s <;> simp [Le]

theorem SpanNode.le_trans {s₁ s₂ s₃ : SpanNode} (h₁ : s₁.Le s₂) (h₂ : s₂.Le s₃) :
    s₁.Le s₃ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> first
    | exact False.elim h₁
    | exact False.elim h₂
    | exact trivial
    | exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
        fun x hx ↦ h₂.2.2.2 x (h₁.2.2.2 x hx)⟩
    | exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1,
        fun x hx ↦ h₂.2.2.1 x (h₁.2.2.1 x hx), fun y hy ↦ h₂.2.2.2 y (h₁.2.2.2 y hy)⟩
    | exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem SpanNode.le_union_left {s₁ s₂ : SpanNode} {vn : VNode}
    (h₁ : s₁.SubOf vn) (h₂ : s₂.SubOf vn) : s₁.Le (s₁.union s₂) := by
  cases vn with
  | unit =>
    cases s₁ <;> first | exact False.elim h₁ | exact trivial
  | constr _ _ =>
    cases s₁ <;> first | exact False.elim h₁ | exact ⟨rfl, rfl⟩
  | inj _ _ _ _ =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁
      | exact False.elim h₂
      | exact ⟨rfl, rfl, rfl, fun x hx ↦ by simp [hx]⟩
  | pair _ _ _ _ =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁
      | exact False.elim h₂
      | exact ⟨rfl, rfl, fun x hx ↦ by simp [hx], fun y hy ↦ by simp [hy]⟩

theorem SpanNode.le_union_right {s₁ s₂ : SpanNode} {vn : VNode}
    (h₁ : s₁.SubOf vn) (h₂ : s₂.SubOf vn) : s₂.Le (s₁.union s₂) := by
  cases vn with
  | unit =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁ | exact False.elim h₂ | exact trivial
  | constr _ _ =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁ | exact False.elim h₂
      | exact ⟨h₂.1.trans h₁.1.symm, h₂.2.trans h₁.2.symm⟩
  | inj _ _ _ _ =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁ | exact False.elim h₂
      | exact ⟨h₂.1.trans h₁.1.symm, h₂.2.1.trans h₁.2.1.symm, h₂.2.2.1.trans h₁.2.2.1.symm,
          option_le_orElse_right h₁.2.2.2 h₂.2.2.2⟩
  | pair _ _ _ _ =>
    cases s₁ <;> cases s₂ <;> first
      | exact False.elim h₁ | exact False.elim h₂
      | exact ⟨h₂.1.trans h₁.1.symm, h₂.2.1.trans h₁.2.1.symm,
          option_le_orElse_right h₁.2.2.1 h₂.2.2.1, option_le_orElse_right h₁.2.2.2 h₂.2.2.2⟩

theorem SpanNode.eq_toSpanNode_of_le {s : SpanNode} {vn : VNode}
    (hle : vn.toSpanNode.Le s) : s = vn.toSpanNode := by
  cases vn with
  | unit => cases s <;> first | exact False.elim hle | rfl
  | constr _ _ =>
    cases s <;> first
      | exact False.elim hle
      | simp [VNode.toSpanNode, hle.1, hle.2]
  | inj _ _ _ _ =>
    cases s <;> first
      | exact False.elim hle
      | (simp only [VNode.toSpanNode, Le] at hle
         simp [VNode.toSpanNode, hle.1, hle.2.1, hle.2.2.1, hle.2.2.2])
  | pair _ _ _ _ =>
    cases s <;> first
      | exact False.elim hle
      | (simp only [VNode.toSpanNode, Le] at hle
         simp [VNode.toSpanNode, hle.1, hle.2.1, hle.2.2.1, hle.2.2.2])

/-- Every vertex of `H.normSpanGraph γ r` has label `SpanNode.SubOf (H.nodes[u])`. -/
theorem Heap.normSpanGraph_label_subOf (H : Heap) (γ : RTy) {r : ℕ} (hr : r < H.len) :
    ∀ u ∈ (H.normSpanGraph γ r).verts,
      ∃ hu : u < H.len, ((H.normSpanGraph γ r).label u).SubOf (H.nodes[u]'hu) := by
  induction γ generalizing r with
  | normUnit | normMu _ =>
    intro u hu
    rw [H.normSpanGraph_of_isNormal rfl] at hu ⊢
    have hult := H.reach_lt_len hr hu
    exact ⟨hult, by
      simp only [Heap.fullSpanGraph, List.getElem?_eq_getElem hult]
      exact (H.nodes[u]'hult).toSpanNode_subOf⟩
  | safeUnit | safeMu _ =>
    intro u hu; rw [H.normSpanGraph_of_isSafe rfl] at hu; simp [SpanGraph.empty] at hu
  | sum γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.sum γ₁ γ₂).isNormal = true
    · intro u hu
      rw [H.normSpanGraph_of_isNormal hn] at hu ⊢
      have hult := H.reach_lt_len hr hu
      exact ⟨hult, by
        simp only [Heap.fullSpanGraph, List.getElem?_eq_getElem hult]
        exact (H.nodes[u]'hult).toSpanNode_subOf⟩
    · by_cases hs : (RTy.sum γ₁ γ₂).isSafe = true
      · intro u hu; rw [H.normSpanGraph_of_isSafe hs] at hu; simp [SpanGraph.empty] at hu
      · intro u hu
        have hn' : (RTy.sum γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.sum γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        cases hnd : H.nodes[r]'hr with
        | inj b t₁ t₂ c =>
          obtain ⟨hv, _, hlb⟩ := H.normSpanGraph_sum_inj hn' hs' hr hnd
          have hc : c < H.len :=
            Nat.lt_trans (H.acyclic r hr c (by simp [hnd])) hr
          rw [hv, Finset.mem_insert] at hu
          rw [hlb u]
          by_cases hur : u = r
          · subst hur; refine ⟨hr, ?_⟩
            simp only [↓reduceIte, hnd, SpanNode.SubOf, true_and]
            exact fun x hx ↦ H.normSpanGraph_root_eq_some hx
          · simp only [hur, ↓reduceIte]
            cases b
            · exact ih₂ hc u (hu.resolve_left hur)
            · exact ih₁ hc u (hu.resolve_left hur)
        | unit | pair _ _ _ _ | constr _ _ =>
          have hr' : r < H.nodes.length := hr
          unfold Heap.normSpanGraph at hu
          simp [hn', hs', hr', hnd, SpanGraph.empty] at hu
  | prod γ₁ γ₂ ih₁ ih₂ =>
    by_cases hn : (RTy.prod γ₁ γ₂).isNormal = true
    · intro u hu
      rw [H.normSpanGraph_of_isNormal hn] at hu ⊢
      have hult := H.reach_lt_len hr hu
      exact ⟨hult, by
        simp only [Heap.fullSpanGraph, List.getElem?_eq_getElem hult]
        exact (H.nodes[u]'hult).toSpanNode_subOf⟩
    · by_cases hs : (RTy.prod γ₁ γ₂).isSafe = true
      · intro u hu; rw [H.normSpanGraph_of_isSafe hs] at hu; simp [SpanGraph.empty] at hu
      · intro u hu
        have hn' : (RTy.prod γ₁ γ₂).isNormal = false := Bool.eq_false_iff.mpr hn
        have hs' : (RTy.prod γ₁ γ₂).isSafe = false := Bool.eq_false_iff.mpr hs
        cases hnd : H.nodes[r]'hr with
        | pair t₁ t₂ c₁ c₂ =>
          obtain ⟨hv, _, hlb⟩ := H.normSpanGraph_prod_pair hn' hs' hr hnd
          have hc₁ : c₁ < H.len :=
            Nat.lt_trans (H.acyclic r hr c₁ (by simp [hnd])) hr
          have hc₂ : c₂ < H.len :=
            Nat.lt_trans (H.acyclic r hr c₂ (by simp [hnd])) hr
          rw [hv, Finset.mem_insert, Finset.mem_union] at hu
          rw [hlb u]
          by_cases hur : u = r
          · subst hur; refine ⟨hr, ?_⟩
            simp only [↓reduceIte, hnd, SpanNode.SubOf, true_and]
            exact ⟨fun x hx ↦ H.normSpanGraph_root_eq_some hx,
              fun y hy ↦ H.normSpanGraph_root_eq_some hy⟩
          · simp only [hur, ↓reduceIte]
            split_ifs with hu₁ hu₂
            · obtain ⟨hult, hs₁⟩ := ih₁ hc₁ u hu₁
              obtain ⟨_, hs₂⟩ := ih₂ hc₂ u hu₂
              exact ⟨hult, SpanNode.union_subOf hs₁ hs₂⟩
            · exact ih₁ hc₁ u hu₁
            · rcases hu with h | h | h
              · exact absurd h hur
              · exact absurd h hu₁
              · exact ih₂ hc₂ u h
        | unit | inj _ _ _ _ | constr _ _ =>
          have hr' : r < H.nodes.length := hr
          unfold Heap.normSpanGraph at hu
          simp [hn', hs', hr', hnd, SpanGraph.empty] at hu

/-- Labeled rooted DAG isomorphism `G₁ ≅ G₂` between span graphs (`ms.tex:3720`, `3760-3776`). -/
structure SpanIso (G₁ G₂ : SpanGraph) : Type where
  /-- Forward vertex map. -/
  toFun : ℕ → ℕ
  /-- Inverse vertex map. -/
  invFun : ℕ → ℕ
  /-- `toFun` maps `G₁.verts` into `G₂.verts`. -/
  maps_to : ∀ u ∈ G₁.verts, toFun u ∈ G₂.verts
  /-- `invFun` maps `G₂.verts` into `G₁.verts`. -/
  maps_inv : ∀ v ∈ G₂.verts, invFun v ∈ G₁.verts
  /-- Left inverse on `G₁.verts`. -/
  left_inv : ∀ u ∈ G₁.verts, invFun (toFun u) = u
  /-- Right inverse on `G₂.verts`. -/
  right_inv : ∀ v ∈ G₂.verts, toFun (invFun v) = v
  /-- Root preservation. -/
  map_root : G₁.root.map toFun = G₂.root
  /-- Label and outgoing-edge preservation. -/
  map_label : ∀ u ∈ G₁.verts, (G₁.label u).map toFun = G₂.label (toFun u)

/-- Existence of a DAG isomorphism `G₁ ≅ G₂`. -/
@[expose] def SpanGraph.Isomorphic (G₁ G₂ : SpanGraph) : Prop := Nonempty (SpanIso G₁ G₂)

theorem SpanGraph.Isomorphic.refl (G : SpanGraph) : G.Isomorphic G :=
  ⟨⟨id, id, fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    by cases G.root <;> rfl,
    fun u _ ↦ by
      dsimp only [id]
      cases G.label u with
      | unit => rfl
      | inj b t₁ t₂ c => cases c <;> rfl
      | pair t₁ t₂ c₁ c₂ => cases c₁ <;> cases c₂ <;> rfl
      | constr P c => rfl⟩⟩

theorem SpanGraph.Isomorphic.symm {G₁ G₂ : SpanGraph} (h : G₁.Isomorphic G₂) :
    G₂.Isomorphic G₁ := by
  rcases h with ⟨φ⟩
  refine ⟨⟨φ.invFun, φ.toFun, φ.maps_inv, φ.maps_to, φ.right_inv, φ.left_inv, ?_, ?_⟩⟩
  · cases hr₁ : G₁.root with
    | none =>
      have hm := φ.map_root
      rw [hr₁] at hm
      rw [← hm]; rfl
    | some r₁ =>
      have hm := φ.map_root
      rw [hr₁, Option.map_some] at hm
      rw [← hm, Option.map_some, φ.left_inv r₁ (G₁.root_mem r₁ hr₁)]
  · intro v hv
    have hu : φ.invFun v ∈ G₁.verts := φ.maps_inv v hv
    have hml := φ.map_label (φ.invFun v) hu
    rw [φ.right_inv v hv] at hml
    rw [← hml]
    cases hnd : G₁.label (φ.invFun v) with
    | unit => rfl
    | inj b t₁ t₂ c =>
      cases c with
      | none => rfl
      | some c =>
        have hc : c ∈ G₁.verts := G₁.closed _ hu c (by simp [hnd, SpanNode.children])
        simp [SpanNode.map, φ.left_inv c hc]
    | pair t₁ t₂ c₁ c₂ =>
      cases c₁ <;> cases c₂
      · rfl
      · rename_i c₂
        have hc₂ : c₂ ∈ G₁.verts := G₁.closed _ hu c₂ (by simp [hnd, SpanNode.children])
        simp [SpanNode.map, φ.left_inv c₂ hc₂]
      · rename_i c₁
        have hc₁ : c₁ ∈ G₁.verts := G₁.closed _ hu c₁ (by simp [hnd, SpanNode.children])
        simp [SpanNode.map, φ.left_inv c₁ hc₁]
      · rename_i c₁ c₂
        have hc₁ : c₁ ∈ G₁.verts := G₁.closed _ hu c₁ (by simp [hnd, SpanNode.children])
        have hc₂ : c₂ ∈ G₁.verts := G₁.closed _ hu c₂ (by simp [hnd, SpanNode.children])
        simp [SpanNode.map, φ.left_inv c₁ hc₁, φ.left_inv c₂ hc₂]
    | constr P c =>
      have hc : c ∈ G₁.verts := G₁.closed _ hu c (by simp [hnd, SpanNode.children])
      simp [SpanNode.map, φ.left_inv c hc]

theorem SpanGraph.Isomorphic.trans {G₁ G₂ G₃ : SpanGraph}
    (h₁ : G₁.Isomorphic G₂) (h₂ : G₂.Isomorphic G₃) : G₁.Isomorphic G₃ := by
  rcases h₁ with ⟨φ⟩
  rcases h₂ with ⟨ψ⟩
  refine ⟨⟨ψ.toFun ∘ φ.toFun, φ.invFun ∘ ψ.invFun,
    fun u hu ↦ ψ.maps_to _ (φ.maps_to u hu),
    fun w hw ↦ φ.maps_inv _ (ψ.maps_inv w hw),
    fun u hu ↦ by simp [ψ.left_inv _ (φ.maps_to u hu), φ.left_inv u hu],
    fun w hw ↦ by simp [φ.right_inv _ (ψ.maps_inv w hw), ψ.right_inv w hw],
    ?_, ?_⟩⟩
  · rw [← Option.map_map, φ.map_root, ψ.map_root]
  · intro u hu
    have h1 := φ.map_label u hu
    have h2 := ψ.map_label (φ.toFun u) (φ.maps_to u hu)
    change (G₁.label u).map (ψ.toFun ∘ φ.toFun) = G₃.label (ψ.toFun (φ.toFun u))
    rw [← h2, ← h1]
    cases G₁.label u with
    | unit => rfl
    | inj b t₁ t₂ c => cases c <;> rfl
    | pair t₁ t₂ c₁ c₂ => cases c₁ <;> cases c₂ <;> rfl
    | constr P c => rfl

/-! ### Lemma `l:setids`: Set Identities (`ms.tex:3129-3148`) -/

/-- **Lemma `l:setids`(a)** (`ms.tex:3132-3133`): `(A ∪ C) \ (B ∪ D) ⊆ (A \ B) ∪ (C \ D)`. -/
theorem finset_union_sdiff_subset {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ C) \ (B ∪ D) ⊆ (A \ B) ∪ (C \ D) := by
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
  rcases hx with ⟨hA | hC, hB, hD⟩
  · exact Or.inl ⟨hA, hB⟩
  · exact Or.inr ⟨hC, hD⟩

/-- **Lemma `l:setids`(b)** (`ms.tex:3134-3136`):
`A \ ((B \ C) ∪ D) = (A \ (B ∪ D)) ∪ ((A ∩ C) \ D)`. -/
theorem finset_sdiff_sdiff_union {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    A \ ((B \ C) ∪ D) = (A \ (B ∪ D)) ∪ ((A ∩ C) \ D) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  tauto

/-- **Lemma `l:setids`(a)** for arbitrary sets (`ms.tex:3132-3133`). -/
theorem set_union_sdiff_subset {α : Type*} (A B C D : Set α) :
    (A ∪ C) \ (B ∪ D) ⊆ (A \ B) ∪ (C \ D) := by
  intro x hx
  rcases hx with ⟨hA | hC, hBD⟩
  · exact Or.inl ⟨hA, fun hB ↦ hBD (Or.inl hB)⟩
  · exact Or.inr ⟨hC, fun hD ↦ hBD (Or.inr hD)⟩

/-- **Lemma `l:setids`(b)** for arbitrary sets (`ms.tex:3134-3136`). -/
theorem set_sdiff_sdiff_union {α : Type*} (A B C D : Set α) :
    A \ ((B \ C) ∪ D) = (A \ (B ∪ D)) ∪ ((A ∩ C) \ D) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  tauto

/-! ### Constructor Equations and Semantic API -/

/-- `SpanNode.map` on `.unit`. -/
@[simp] theorem SpanNode.map_unit (f : ℕ → ℕ) : SpanNode.unit.map f = .unit := rfl
/-- `SpanNode.map` on `.inj`. -/
@[simp] theorem SpanNode.map_inj (f : ℕ → ℕ) (b : Bool) (t₁ t₂ : NormTy) (c : Option ℕ) :
    (SpanNode.inj b t₁ t₂ c).map f = .inj b t₁ t₂ (c.map f) := rfl
/-- `SpanNode.map` on `.pair`. -/
@[simp] theorem SpanNode.map_pair (f : ℕ → ℕ) (t₁ t₂ : NormTy) (c₁ c₂ : Option ℕ) :
    (SpanNode.pair t₁ t₂ c₁ c₂).map f = .pair t₁ t₂ (c₁.map f) (c₂.map f) := rfl
/-- `SpanNode.map` on `.constr`. -/
@[simp] theorem SpanNode.map_constr (f : ℕ → ℕ) (P : PolyF) (c : ℕ) :
    (SpanNode.constr P c).map f = .constr P (f c) := rfl

/-- `VNode.toSpanNode` on `.unit`. -/
@[simp] theorem VNode.toSpanNode_unit : VNode.unit.toSpanNode = .unit := rfl
/-- `VNode.toSpanNode` on `.inj`. -/
@[simp] theorem VNode.toSpanNode_inj (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).toSpanNode = .inj b t₁ t₂ (some c) := rfl
/-- `VNode.toSpanNode` on `.pair`. -/
@[simp] theorem VNode.toSpanNode_pair (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    (VNode.pair t₁ t₂ c₁ c₂).toSpanNode = .pair t₁ t₂ (some c₁) (some c₂) := rfl
/-- `VNode.toSpanNode` on `.constr`. -/
@[simp] theorem VNode.toSpanNode_constr (P : PolyF) (c : ℕ) :
    (VNode.constr P c).toSpanNode = .constr P c := rfl

/-- `SpanNode.children` on `.unit`. -/
@[simp] theorem SpanNode.children_unit : SpanNode.unit.children = [] := rfl
/-- `SpanNode.children` on `.inj ... none`. -/
@[simp] theorem SpanNode.children_inj_none (b : Bool) (t₁ t₂ : NormTy) :
    (SpanNode.inj b t₁ t₂ none).children = [] := rfl
/-- `SpanNode.children` on `.inj ... (some c)`. -/
@[simp] theorem SpanNode.children_inj_some (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (SpanNode.inj b t₁ t₂ (some c)).children = [c] := rfl
/-- `SpanNode.children` on `.pair ... none none`. -/
@[simp] theorem SpanNode.children_pair_none_none (t₁ t₂ : NormTy) :
    (SpanNode.pair t₁ t₂ none none).children = [] := rfl
/-- `SpanNode.children` on `.pair ... (some c₁) none`. -/
@[simp] theorem SpanNode.children_pair_some_none (t₁ t₂ : NormTy) (c₁ : ℕ) :
    (SpanNode.pair t₁ t₂ (some c₁) none).children = [c₁] := rfl
/-- `SpanNode.children` on `.pair ... none (some c₂)`. -/
@[simp] theorem SpanNode.children_pair_none_some (t₁ t₂ : NormTy) (c₂ : ℕ) :
    (SpanNode.pair t₁ t₂ none (some c₂)).children = [c₂] := rfl
/-- `SpanNode.children` on `.pair ... (some c₁) (some c₂)`. -/
@[simp] theorem SpanNode.children_pair_some_some (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    (SpanNode.pair t₁ t₂ (some c₁) (some c₂)).children = [c₁, c₂] := rfl
/-- `SpanNode.children` on `.constr`. -/
@[simp] theorem SpanNode.children_constr (P : PolyF) (c : ℕ) :
    (SpanNode.constr P c).children = [c] := rfl

/-- Vertices of `SpanGraph.empty`. -/
@[simp] theorem SpanGraph.empty_verts : SpanGraph.empty.verts = ∅ := rfl
/-- Root of `SpanGraph.empty`. -/
@[simp] theorem SpanGraph.empty_root : SpanGraph.empty.root = none := rfl
/-- Label of `SpanGraph.empty`. -/
@[simp] theorem SpanGraph.empty_label (u : ℕ) : SpanGraph.empty.label u = .unit := rfl

/-- Vertices of `Heap.fullSpanGraph`. -/
@[simp] theorem Heap.fullSpanGraph_verts (H : Heap) (r : ℕ) :
    (H.fullSpanGraph r).verts = H.reach r := rfl
/-- Root of `Heap.fullSpanGraph`. -/
@[simp] theorem Heap.fullSpanGraph_root (H : Heap) (r : ℕ) :
    (H.fullSpanGraph r).root = if r < H.len then some r else none := rfl
/-- Label of `Heap.fullSpanGraph`. -/
@[simp] theorem Heap.fullSpanGraph_label (H : Heap) (r u : ℕ) :
    (H.fullSpanGraph r).label u =
      match H.nodes[u]? with | some nd => nd.toSpanNode | none => .unit := rfl
/-- Label of `Heap.fullSpanGraph` at an in-bounds vertex. -/
theorem Heap.fullSpanGraph_label_of_lt {H : Heap} {r u : ℕ} (hu : u < H.len) :
    (H.fullSpanGraph r).label u = (H.nodes[u]'hu).toSpanNode := by
  simp [Heap.fullSpanGraph_label, List.getElem?_eq_getElem hu]
/-- Semantic equation for `Heap.cNonNormSpan`. -/
theorem Heap.cNonNormSpan_eq_sdiff (H : Heap) (γ : RTy) (r : ℕ) :
    H.cNonNormSpan γ r = H.cVerts r \ H.cNormSpan γ r := rfl
/-- `SpanNode.Le` on `.unit` and `.unit`. -/
theorem SpanNode.le_unit : SpanNode.Le .unit .unit := trivial
/-- `SpanNode.Le` on `.constr`. -/
theorem SpanNode.le_constr_iff (P₁ P₂ : PolyF) (c₁ c₂ : ℕ) :
    SpanNode.Le (.constr P₁ c₁) (.constr P₂ c₂) ↔ P₁ = P₂ ∧ c₁ = c₂ := Iff.rfl
/-- `SpanNode.Le` on `.inj`. -/
theorem SpanNode.le_inj_iff (b₁ b₂ : Bool) (t₁ t₂ u₁ u₂ : NormTy) (c₁ c₂ : Option ℕ) :
    SpanNode.Le (.inj b₁ t₁ t₂ c₁) (.inj b₂ u₁ u₂ c₂) ↔
      b₁ = b₂ ∧ t₁ = u₁ ∧ t₂ = u₂ ∧ (∀ x, c₁ = some x → c₂ = some x) := Iff.rfl
/-- `SpanNode.Le` on `.pair`. -/
theorem SpanNode.le_pair_iff (t₁ t₂ u₁ u₂ : NormTy) (a₁ b₁ a₂ b₂ : Option ℕ) :
    SpanNode.Le (.pair t₁ t₂ a₁ b₁) (.pair u₁ u₂ a₂ b₂) ↔
      t₁ = u₁ ∧ t₂ = u₂ ∧ (∀ x, a₁ = some x → a₂ = some x) ∧
        (∀ y, b₁ = some y → b₂ = some y) := Iff.rfl
/-- `SpanNode.SubOf` on `.unit`. -/
theorem SpanNode.subOf_unit : SpanNode.SubOf .unit .unit := trivial
/-- `SpanNode.SubOf` on `.constr`. -/
theorem SpanNode.subOf_constr_iff (P₁ P₂ : PolyF) (c₁ c₂ : ℕ) :
    SpanNode.SubOf (.constr P₁ c₁) (.constr P₂ c₂) ↔ P₁ = P₂ ∧ c₁ = c₂ := Iff.rfl

end Papers.arxiv_2205_10348
