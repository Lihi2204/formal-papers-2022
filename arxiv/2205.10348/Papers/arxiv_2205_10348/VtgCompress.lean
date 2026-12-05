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
# Tree Allocation and Maximal-Sharing Compression of Value Term Graphs

This module completes Section 3.4 (exact max/min characterizations of `ts` and `cs`,
Definition `d:sizes`) and Section 6.2 (maximal-sharing compression of VTGs, `ms.tex:2474-2484`)
of Danner and Royer (`arXiv:2205.10348`).

## Main definitions

- `AllocRes`: bundled heap allocation result preserving prefix monotonicity and root bounds.
- `Heap.allocTree`: allocates a sharing-free tree VTG for any `ValTree`.
- `Heap.allocCompressed`, `Vtg.compress`: allocates the maximally shared compressed VTG.

## Main results

- `vtg_ts_isGreatest`: `v.ts = max { size(v') | v ~ v' }` (Definition `d:sizes`).
- `vtg_cs_isLeast`: `v.cs = min { size(v') | v ~ v' }` (Definition `d:sizes`).
- `vtg_compress_spec`: `v.compress` is bisimilar to `v`, maximally shared, and has `size = cs`.
-/

public section

namespace Papers.arxiv_2205_10348

/-- Bundled result of allocating a value on top of a heap `H`. -/
structure AllocRes (H : Heap) : Type where
  /-- Extended heap containing the newly allocated vertex. -/
  heap : Heap
  /-- Root vertex identifier of the allocated value. -/
  root : ℕ
  /-- The extended heap has `H` as a prefix. -/
  prefix_le : H.Prefix heap
  /-- The root lies in bounds of the extended heap. -/
  root_lt : root < heap.len

private theorem children_unit_lt (H : Heap) : ∀ c ∈ VNode.unit.children, c < H.len := by
  intro c hc; simp at hc

/-- Allocate an unshared (tree-structured) VTG for a `ValTree` on top of heap `H`. -/
def Heap.allocTree (H : Heap) : ValTree → AllocRes H
  | .unit =>
    let H' := H.push .unit (children_unit_lt H)
    ⟨H', H.len, H.prefix_push _ _, H.lt_len_push _ _⟩
  | .inj b t₁ t₂ c =>
    let r₁ := H.allocTree c
    let H' := r₁.heap.push (.inj b t₁ t₂ r₁.root) (by
      intro x hx
      simp only [VNode.children_inj,
        List.mem_singleton] at hx
      subst hx; exact r₁.root_lt)
    ⟨H', r₁.heap.len, Heap.prefix_trans r₁.prefix_le (r₁.heap.prefix_push _ _),
      r₁.heap.lt_len_push _ _⟩
  | .pair t₁ t₂ l r =>
    let r₁ := H.allocTree l
    let r₂ := r₁.heap.allocTree r
    let h₁ : r₁.root < r₂.heap.len := Nat.lt_of_lt_of_le r₁.root_lt r₂.prefix_le.len_le
    let H' := r₂.heap.push (.pair t₁ t₂ r₁.root r₂.root) (by
      intro x hx
      simp only [VNode.children_pair,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h₁
      · exact r₂.root_lt)
    ⟨H', r₂.heap.len,
      Heap.prefix_trans (Heap.prefix_trans r₁.prefix_le r₂.prefix_le) (r₂.heap.prefix_push _ _),
      r₂.heap.lt_len_push _ _⟩
  | .constr P c =>
    let r₁ := H.allocTree c
    let H' := r₁.heap.push (.constr P r₁.root) (by
      intro x hx
      simp only [VNode.children_constr,
        List.mem_singleton] at hx
      subst hx; exact r₁.root_lt)
    ⟨H', r₁.heap.len, Heap.prefix_trans r₁.prefix_le (r₁.heap.prefix_push _ _),
      r₁.heap.lt_len_push _ _⟩

/-- Equation lemma for `Heap.allocTree` on `ValTree.unit`. -/
theorem Heap.allocTree_unit (H : Heap) :
    (H.allocTree .unit).heap =
      H.push .unit (fun c hc ↦ by simp [VNode.children] at hc) ∧
    (H.allocTree .unit).root = H.len :=
  ⟨rfl, rfl⟩

/-- Equation lemma for `Heap.allocTree` on `ValTree.inj`. -/
theorem Heap.allocTree_inj (H : Heap) (b : Bool) (t₁ t₂ : NormTy) (c : ValTree) :
    let r₁ := H.allocTree c
    (H.allocTree (.inj b t₁ t₂ c)).heap =
      r₁.heap.push (.inj b t₁ t₂ r₁.root) (fun x hx ↦ by
        simp only [VNode.children_inj,
          List.mem_singleton] at hx; subst hx; exact r₁.root_lt) ∧
    (H.allocTree (.inj b t₁ t₂ c)).root = r₁.heap.len :=
  ⟨rfl, rfl⟩

/-- Equation lemma for `Heap.allocTree` on `ValTree.pair`. -/
theorem Heap.allocTree_pair (H : Heap) (t₁ t₂ : NormTy) (l r : ValTree) :
    let r₁ := H.allocTree l
    let r₂ := r₁.heap.allocTree r
    (H.allocTree (.pair t₁ t₂ l r)).heap =
      r₂.heap.push (.pair t₁ t₂ r₁.root r₂.root) (fun x hx ↦ by
        simp only [VNode.children_pair,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Nat.lt_of_lt_of_le r₁.root_lt r₂.prefix_le.len_le
        · exact r₂.root_lt) ∧
    (H.allocTree (.pair t₁ t₂ l r)).root = r₂.heap.len :=
  ⟨rfl, rfl⟩

/-- Equation lemma for `Heap.allocTree` on `ValTree.constr`. -/
theorem Heap.allocTree_constr (H : Heap) (P : PolyF) (c : ValTree) :
    let r₁ := H.allocTree c
    (H.allocTree (.constr P c)).heap =
      r₁.heap.push (.constr P r₁.root) (fun x hx ↦ by
        simp only [VNode.children_constr,
          List.mem_singleton] at hx; subst hx; exact r₁.root_lt) ∧
    (H.allocTree (.constr P c)).root = r₁.heap.len :=
  ⟨rfl, rfl⟩

/-- Specification of `Heap.allocTree`: exact unfolding, typing, fresh vertices, and
`size = cSize`. -/
theorem Heap.allocTree_spec (H : Heap) (t : ValTree) :
    let res := H.allocTree t
    res.heap.unfold res.root = t ∧
    (∀ u ∈ res.heap.reach res.root, H.len ≤ u) ∧
    res.heap.size res.root = t.cSize ∧
    (∀ τ, t.HasType τ → res.heap.HasType res.root τ) := by
  induction t generalizing H with
  | unit =>
    have hlt : H.len < (H.push .unit (children_unit_lt H)).len := H.lt_len_push _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Heap.allocTree]
      rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
    · intro u hu
      simp only [Heap.allocTree] at hu
      rw [Heap.reach_eq hlt, Heap.getElem_push_self] at hu
      simp only [Finset.mem_singleton] at hu
      omega
    · dsimp only [Heap.allocTree, Heap.size_eq_card_cVerts, Heap.cVerts_eq_filter]
      rw [Heap.reach_eq hlt, Heap.getElem_push_self]
      dsimp only
      have hnot : (H.push .unit (children_unit_lt H)).isConstr H.len = false := by
        simp [Heap.isConstr_eq_getElem?, Heap.getElem_push_self]
      simp [Finset.filter_singleton, hnot]
    · intro τ hτ
      cases hτ
      simp only [Heap.allocTree]
      rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
  | inj b t₁ t₂ c ih =>
    have ihc := ih H
    set r₁ := H.allocTree c
    have hch : ∀ x ∈ (VNode.inj b t₁ t₂ r₁.root).children, x < r₁.heap.len := by
      intro x hx; simp only [VNode.children_inj,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt
    set H' := r₁.heap.push (.inj b t₁ t₂ r₁.root) hch
    have hp : r₁.heap.Prefix H' := r₁.heap.prefix_push _ _
    have hlt : r₁.heap.len < H'.len := by simp [H']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Heap.allocTree]
      rw [H'.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp r₁.root_lt, ihc.1]
    · intro u hu
      simp only [Heap.allocTree] at hu
      rw [H'.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only at hu
      rw [r₁.heap.reach_prefix_eq hp r₁.root_lt] at hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | hcu
      · exact r₁.prefix_le.len_le
      · exact ihc.2.1 u hcu
    · dsimp only [Heap.allocTree, Heap.size_eq_card_cVerts, Heap.cVerts_eq_filter]
      rw [H'.reach_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.reach_prefix_eq hp r₁.root_lt]
      have hnot : H'.isConstr r₁.heap.len = false := by
        simp [Heap.isConstr_eq_getElem?, H', Heap.getElem_push_self]
      change ((insert r₁.heap.len (r₁.heap.reach r₁.root)).filter (fun u ↦ H'.isConstr u)).card =
        c.cSize
      simp only [Finset.filter_insert, hnot, Bool.false_eq_true, ↓reduceIte]
      have hcf : (r₁.heap.reach r₁.root).filter (fun u ↦ H'.isConstr u) =
          r₁.heap.cVerts r₁.root := by
        rw [Heap.cVerts_eq_filter]
        apply Finset.filter_congr
        intro u hu
        simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq (r₁.heap.reach_lt_len r₁.root_lt hu)]
      rw [hcf]
      exact ihc.2.2.1
    · intro τ hτ
      cases hτ with
      | inj_left hct =>
        simp only [Heap.allocTree]
        rw [H'.hasType_eq hlt, Heap.getElem_push_self]
        exact ⟨rfl, (ihc.2.2.2 t₁ hct).mono hp⟩
      | inj_right hct =>
        simp only [Heap.allocTree]
        rw [H'.hasType_eq hlt, Heap.getElem_push_self]
        exact ⟨rfl, (ihc.2.2.2 t₂ hct).mono hp⟩
  | pair t₁ t₂ l r ihl ihr =>
    have ihl' := ihl H
    set r₁ := H.allocTree l
    have ihr' := ihr r₁.heap
    set r₂ := r₁.heap.allocTree r
    have hr₁_lt : r₁.root < r₂.heap.len := Nat.lt_of_lt_of_le r₁.root_lt r₂.prefix_le.len_le
    have hch : ∀ x ∈ (VNode.pair t₁ t₂ r₁.root r₂.root).children, x < r₂.heap.len := by
      intro x hx
      simp only [VNode.children_pair,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hr₁_lt
      · exact r₂.root_lt
    set H' := r₂.heap.push (.pair t₁ t₂ r₁.root r₂.root) hch
    have hp₂ : r₂.heap.Prefix H' := r₂.heap.prefix_push _ _
    have hp₁ : r₁.heap.Prefix H' := Heap.prefix_trans r₂.prefix_le hp₂
    have hlt : r₂.heap.len < H'.len := by simp [H']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Heap.allocTree]
      rw [H'.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp₁ r₁.root_lt, r₂.heap.unfold_prefix_eq hp₂ r₂.root_lt,
        ihl'.1, ihr'.1]
    · intro u hu
      simp only [Heap.allocTree] at hu
      rw [H'.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only at hu
      rw [r₁.heap.reach_prefix_eq hp₁ r₁.root_lt,
        r₂.heap.reach_prefix_eq hp₂ r₂.root_lt] at hu
      simp only [Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | h₁ | h₂
      · exact le_trans r₁.prefix_le.len_le r₂.prefix_le.len_le
      · exact ihl'.2.1 u h₁
      · exact le_trans r₁.prefix_le.len_le (ihr'.2.1 u h₂)
    · dsimp only [Heap.allocTree, Heap.size_eq_card_cVerts, Heap.cVerts_eq_filter]
      rw [H'.reach_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.reach_prefix_eq hp₁ r₁.root_lt,
        r₂.heap.reach_prefix_eq hp₂ r₂.root_lt]
      have hnot : H'.isConstr r₂.heap.len = false := by
        simp [Heap.isConstr_eq_getElem?, H', Heap.getElem_push_self]
      change ((insert r₂.heap.len (r₁.heap.reach r₁.root ∪ r₂.heap.reach r₂.root)).filter
        (fun u ↦ H'.isConstr u)).card = l.cSize + r.cSize
      simp only [Finset.filter_insert, Finset.filter_union, hnot, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint ((r₁.heap.reach r₁.root).filter (fun u ↦ H'.isConstr u))
          ((r₂.heap.reach r₂.root).filter (fun u ↦ H'.isConstr u)) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [Finset.mem_filter] at hu₁ hu₂
        have hlt1 := r₁.heap.reach_lt_len r₁.root_lt hu₁.1
        have hge2 := ihr'.2.1 u hu₂.1
        omega
      rw [Finset.card_union_of_disjoint hdisj]
      have hcf₁ : (r₁.heap.reach r₁.root).filter (fun u ↦ H'.isConstr u) =
          r₁.heap.cVerts r₁.root := by
        rw [Heap.cVerts_eq_filter]
        apply Finset.filter_congr
        intro u hu
        simp [Heap.isConstr_eq_getElem?, hp₁.getElem?_eq (r₁.heap.reach_lt_len r₁.root_lt hu)]
      have hcf₂ : (r₂.heap.reach r₂.root).filter (fun u ↦ H'.isConstr u) =
          r₂.heap.cVerts r₂.root := by
        rw [Heap.cVerts_eq_filter]
        apply Finset.filter_congr
        intro u hu
        simp [Heap.isConstr_eq_getElem?, hp₂.getElem?_eq (r₂.heap.reach_lt_len r₂.root_lt hu)]
      rw [hcf₁, hcf₂]
      exact congrArg₂ (· + ·) ihl'.2.2.1 ihr'.2.2.1
    · intro τ hτ
      cases hτ with
      | pair htl htr =>
        simp only [Heap.allocTree]
        rw [H'.hasType_eq hlt, Heap.getElem_push_self]
        exact ⟨rfl, (ihl'.2.2.2 t₁ htl).mono hp₁, (ihr'.2.2.2 t₂ htr).mono hp₂⟩
  | constr P c ih =>
    have ihc := ih H
    set r₁ := H.allocTree c
    have hch : ∀ x ∈ (VNode.constr P r₁.root).children, x < r₁.heap.len := by
      intro x hx; simp only [VNode.children_constr,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt
    set H' := r₁.heap.push (.constr P r₁.root) hch
    have hp : r₁.heap.Prefix H' := r₁.heap.prefix_push _ _
    have hlt : r₁.heap.len < H'.len := by simp [H']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Heap.allocTree]
      rw [H'.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp r₁.root_lt, ihc.1]
    · intro u hu
      simp only [Heap.allocTree] at hu
      rw [H'.reach_eq hlt, Heap.getElem_push_self] at hu
      dsimp only at hu
      rw [r₁.heap.reach_prefix_eq hp r₁.root_lt] at hu
      simp only [Finset.mem_insert] at hu
      rcases hu with rfl | hcu
      · exact r₁.prefix_le.len_le
      · exact ihc.2.1 u hcu
    · dsimp only [Heap.allocTree, Heap.size_eq_card_cVerts, Heap.cVerts_eq_filter]
      rw [H'.reach_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.reach_prefix_eq hp r₁.root_lt]
      have his : H'.isConstr r₁.heap.len = true := by
        simp [Heap.isConstr_eq_getElem?, H', Heap.getElem_push_self]
      change ((insert r₁.heap.len (r₁.heap.reach r₁.root)).filter (fun u ↦ H'.isConstr u)).card =
        1 + c.cSize
      simp only [Finset.filter_insert, his, ↓reduceIte]
      have hcf : (r₁.heap.reach r₁.root).filter (fun u ↦ H'.isConstr u) =
          r₁.heap.cVerts r₁.root := by
        rw [Heap.cVerts_eq_filter]
        apply Finset.filter_congr
        intro u hu
        simp [Heap.isConstr_eq_getElem?, hp.getElem?_eq (r₁.heap.reach_lt_len r₁.root_lt hu)]
      rw [hcf]
      have hnotmem : r₁.heap.len ∉ r₁.heap.cVerts r₁.root := by
        intro hmem
        simp only [Heap.cVerts_eq_filter, Finset.mem_filter] at hmem
        have := r₁.heap.reach_lt_len r₁.root_lt hmem.1
        omega
      rw [Finset.card_insert_of_notMem hnotmem]
      have := ihc.2.2.1
      simp only [Heap.size_eq_card_cVerts] at this ⊢
      omega
    · intro τ hτ
      cases hτ with
      | constr hct =>
        simp only [Heap.allocTree]
        rw [H'.hasType_eq hlt, Heap.getElem_push_self]
        exact ⟨rfl, (ihc.2.2.2 _ hct).mono hp⟩

/-- Every vertex newly allocated by `Heap.allocTree` is reachable from its root. -/
theorem Heap.allocTree_new_mem_reach (H : Heap) (t : ValTree) {u : ℕ}
    (h1 : H.len ≤ u) (h2 : u < (H.allocTree t).heap.len) :
    u ∈ (H.allocTree t).heap.reach (H.allocTree t).root := by
  induction t generalizing H with
  | unit =>
    dsimp only [Heap.allocTree] at h2 ⊢
    rw [Heap.len_push] at h2
    have hueq : u = H.len := by omega
    subst hueq
    exact (H.push .unit (children_unit_lt H)).mem_reach_self (H.lt_len_push _ _)
  | inj b t₁ t₂ c ih =>
    set ra := H.allocTree c
    have hch : ∀ x ∈ (VNode.inj b t₁ t₂ ra.root).children, x < ra.heap.len := by
      intro x hx; simp only [VNode.children_inj,
                    List.mem_singleton] at hx; subst hx; exact ra.root_lt
    have hlt := ra.heap.lt_len_push (.inj b t₁ t₂ ra.root) hch
    dsimp only [Heap.allocTree] at h2 ⊢
    rw [Heap.len_push] at h2
    change u < ra.heap.len + 1 at h2
    rw [Heap.reach_eq hlt, Heap.getElem_push_self]
    dsimp only
    rw [ra.heap.reach_prefix_eq (ra.heap.prefix_push _ _) ra.root_lt]
    simp only [Finset.mem_insert]
    by_cases hu' : u < ra.heap.len
    · exact Or.inr (ih H h1 hu')
    · exact Or.inl (by omega)
  | pair t₁ t₂ l r ihl ihr =>
    set ra := H.allocTree l
    set rb := ra.heap.allocTree r
    have hra : ra.root < rb.heap.len := Nat.lt_of_lt_of_le ra.root_lt rb.prefix_le.len_le
    have hch : ∀ x ∈ (VNode.pair t₁ t₂ ra.root rb.root).children, x < rb.heap.len := by
      intro x hx
      simp only [VNode.children_pair,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hra
      · exact rb.root_lt
    have hlt := rb.heap.lt_len_push (.pair t₁ t₂ ra.root rb.root) hch
    dsimp only [Heap.allocTree] at h2 ⊢
    rw [Heap.len_push] at h2
    change u < rb.heap.len + 1 at h2
    rw [Heap.reach_eq hlt, Heap.getElem_push_self]
    dsimp only
    rw [ra.heap.reach_prefix_eq (Heap.prefix_trans rb.prefix_le (rb.heap.prefix_push _ _))
      ra.root_lt, rb.heap.reach_prefix_eq (rb.heap.prefix_push _ _) rb.root_lt]
    simp only [Finset.mem_insert, Finset.mem_union]
    by_cases hu₁ : u < ra.heap.len
    · exact Or.inr (Or.inl (ihl H h1 hu₁))
    · by_cases hu₂ : u < rb.heap.len
      · exact Or.inr (Or.inr (ihr ra.heap (Nat.le_of_not_lt hu₁) hu₂))
      · exact Or.inl (by omega)
  | constr P c ih =>
    set ra := H.allocTree c
    have hch : ∀ x ∈ (VNode.constr P ra.root).children, x < ra.heap.len := by
      intro x hx; simp only [VNode.children_constr,
                    List.mem_singleton] at hx; subst hx; exact ra.root_lt
    have hlt := ra.heap.lt_len_push (.constr P ra.root) hch
    dsimp only [Heap.allocTree] at h2 ⊢
    rw [Heap.len_push] at h2
    change u < ra.heap.len + 1 at h2
    rw [Heap.reach_eq hlt, Heap.getElem_push_self]
    dsimp only
    rw [ra.heap.reach_prefix_eq (ra.heap.prefix_push _ _) ra.root_lt]
    simp only [Finset.mem_insert]
    by_cases hu' : u < ra.heap.len
    · exact Or.inr (ih H h1 hu')
    · exact Or.inl (by omega)

/-- Build the unshared tree VTG of a well-typed `ValTree`. -/
@[expose] def Vtg.ofValTree (t : ValTree) (τ : NormTy) (ht : t.HasType τ) : Vtg :=
  let res := Heap.empty.allocTree t
  ⟨res.heap, res.root, τ, (Heap.allocTree_spec Heap.empty t).2.2.2 τ ht⟩

/-- **Definition `d:sizes` (`ts` characterization)**: `v.ts` is the exact maximum of `size(v')`
over all `v' ~ v` (`ms.tex:1324`). -/
theorem vtg_ts_isGreatest (v : Vtg) :
    (∀ v' : Vtg, v.Bisim v' → v'.size ≤ v.ts) ∧
    (∃ v' : Vtg, v.Bisim v' ∧ v'.size = v.ts) := by
  refine ⟨?_, ?_⟩
  · intro v' hb
    have hle := v'.heap.size_le_unfold_cSize v'.root
    change v'.heap.size v'.root ≤ v.unfold.cSize
    rw [hb.2]
    exact hle
  · refine ⟨Vtg.ofValTree v.unfold v.ty (v.heap.hasType_unfold v.well_typed), ?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      exact (Heap.allocTree_spec Heap.empty v.unfold).1.symm
    · exact (Heap.allocTree_spec Heap.empty v.unfold).2.2.1

/-- Search a heap `H` for an existing vertex whose unfolding equals `t`. -/
private def Heap.findUnfoldAux (H : Heap) (t : ValTree) :
    (n : ℕ) → n ≤ H.len → Option { i : ℕ // i < H.len ∧ H.unfold i = t }
  | 0, _ => none
  | n + 1, hn =>
    if h : H.unfold n = t then some ⟨n, by omega, h⟩
    else H.findUnfoldAux t n (by omega)

private theorem Heap.findUnfoldAux_none {H : Heap} {t : ValTree} {n : ℕ} (hn : n ≤ H.len)
    (hnone : H.findUnfoldAux t n hn = none) :
    ∀ i < n, H.unfold i ≠ t := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold Heap.findUnfoldAux at hnone
    split_ifs at hnone with h
    intro i hi
    by_cases heq : i = n
    · subst heq; exact h
    · exact ih (by omega) hnone i (by omega)

/-- Search a heap `H` for an existing vertex with unfolding `t`. -/
def Heap.findUnfold (H : Heap) (t : ValTree) : Option { i : ℕ // i < H.len ∧ H.unfold i = t } :=
  H.findUnfoldAux t H.len (Nat.le_refl _)

theorem Heap.findUnfold_none {H : Heap} {t : ValTree} (hnone : H.findUnfold t = none) :
    ∀ i < H.len, H.unfold i ≠ t :=
  H.findUnfoldAux_none (Nat.le_refl _) hnone

/-- A heap has maximal sharing when distinct allocated vertices have distinct unfoldings. -/
def Heap.IsHashConsed (H : Heap) : Prop :=
  ∀ i < H.len, ∀ j < H.len, H.unfold i = H.unfold j → i = j

private def Heap.pushOrReuse (H : Heap) (t : ValTree) (nd : VNode)
    (hch : ∀ c ∈ nd.children, c < H.len) : AllocRes H :=
  match H.findUnfold t with
  | some ⟨i, hi, _⟩ => ⟨H, i, Heap.prefix_refl H, hi⟩
  | none => ⟨H.push nd hch, H.len, H.prefix_push nd hch, by simp⟩

/-- Allocate a maximally shared (compressed) VTG for `t` on top of heap `H`. -/
def Heap.allocCompressed (H : Heap) : ValTree → AllocRes H
  | .unit =>
    H.pushOrReuse .unit .unit (children_unit_lt H)
  | .inj b t₁ t₂ c =>
    let r₁ := H.allocCompressed c
    let r₂ := r₁.heap.pushOrReuse (.inj b t₁ t₂ c) (.inj b t₁ t₂ r₁.root) (by
      intro x hx; simp only [VNode.children_inj,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt)
    ⟨r₂.heap, r₂.root, Heap.prefix_trans r₁.prefix_le r₂.prefix_le, r₂.root_lt⟩
  | .pair t₁ t₂ l r =>
    let r₁ := H.allocCompressed l
    let r₂ := r₁.heap.allocCompressed r
    let hr₁ : r₁.root < r₂.heap.len := Nat.lt_of_lt_of_le r₁.root_lt r₂.prefix_le.len_le
    let r₃ := r₂.heap.pushOrReuse (.pair t₁ t₂ l r) (.pair t₁ t₂ r₁.root r₂.root) (by
      intro x hx
      simp only [VNode.children_pair,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hr₁
      · exact r₂.root_lt)
    ⟨r₃.heap, r₃.root,
      Heap.prefix_trans (Heap.prefix_trans r₁.prefix_le r₂.prefix_le) r₃.prefix_le, r₃.root_lt⟩
  | .constr P c =>
    let r₁ := H.allocCompressed c
    let r₂ := r₁.heap.pushOrReuse (.constr P c) (.constr P r₁.root) (by
      intro x hx; simp only [VNode.children_constr,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt)
    ⟨r₂.heap, r₂.root, Heap.prefix_trans r₁.prefix_le r₂.prefix_le, r₂.root_lt⟩

private theorem Heap.pushOrReuse_spec (H : Heap) (t : ValTree) (nd : VNode)
    (hch : ∀ c ∈ nd.children, c < H.len)
    (hunf_nd : (H.push nd hch).unfold H.len = t)
    (hty_nd : ∀ τ, t.HasType τ → (H.push nd hch).HasType H.len τ)
    (hH_ty : ∀ i < H.len, ∀ τ, (H.unfold i).HasType τ → H.HasType i τ)
    (hH_hc : H.IsHashConsed) :
    let res := H.pushOrReuse t nd hch
    res.heap.unfold res.root = t ∧
    res.heap.IsHashConsed ∧
    (∀ i < res.heap.len, ∀ τ, (res.heap.unfold i).HasType τ → res.heap.HasType i τ) := by
  unfold Heap.pushOrReuse
  cases hf : H.findUnfold t with
  | some found =>
    rcases found with ⟨i, hi, heq⟩
    exact ⟨heq, hH_hc, hH_ty⟩
  | none =>
    have hnone := H.findUnfold_none hf
    have hp := H.prefix_push nd hch
    refine ⟨hunf_nd, ?_, ?_⟩
    · intro i hi j hj hij
      rw [Heap.len_push] at hi hj
      by_cases hi' : i < H.len <;> by_cases hj' : j < H.len
      · rw [H.unfold_prefix_eq hp hi', H.unfold_prefix_eq hp hj'] at hij
        exact hH_hc i hi' j hj' hij
      · have hjeq : j = H.len := by omega
        subst hjeq
        rw [H.unfold_prefix_eq hp hi', hunf_nd] at hij
        exact absurd hij (hnone i hi')
      · have hieq : i = H.len := by omega
        subst hieq
        rw [H.unfold_prefix_eq hp hj', hunf_nd] at hij
        exact absurd hij.symm (hnone j hj')
      · omega
    · intro i hi τ hτ
      rw [Heap.len_push] at hi
      by_cases hi' : i < H.len
      · rw [H.unfold_prefix_eq hp hi'] at hτ
        exact (hH_ty i hi' τ hτ).mono hp
      · have hieq : i = H.len := by omega
        subst hieq
        rw [hunf_nd] at hτ
        exact hty_nd τ hτ

/-- Specification of `Heap.allocCompressed`: exact unfolding, maximal sharing, and typing. -/
theorem Heap.allocCompressed_spec (H : Heap) (t : ValTree)
    (hH_hc : H.IsHashConsed)
    (hH_ty : ∀ i < H.len, ∀ τ, (H.unfold i).HasType τ → H.HasType i τ) :
    let res := H.allocCompressed t
    res.heap.unfold res.root = t ∧
    res.heap.IsHashConsed ∧
    (∀ i < res.heap.len, ∀ τ, (res.heap.unfold i).HasType τ → res.heap.HasType i τ) := by
  induction t generalizing H with
  | unit =>
    have hlt : H.len < (H.push .unit (children_unit_lt H)).len := H.lt_len_push _ _
    apply H.pushOrReuse_spec .unit .unit (children_unit_lt H)
    · rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
    · intro τ hτ
      cases hτ
      rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
    · exact hH_ty
    · exact hH_hc
  | inj b t₁ t₂ c ih =>
    have ihc := ih H hH_hc hH_ty
    set r₁ := H.allocCompressed c
    have hch : ∀ x ∈ (VNode.inj b t₁ t₂ r₁.root).children, x < r₁.heap.len := by
      intro x hx; simp only [VNode.children_inj,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt
    have hlt : r₁.heap.len < (r₁.heap.push (.inj b t₁ t₂ r₁.root) hch).len := by simp
    apply r₁.heap.pushOrReuse_spec (.inj b t₁ t₂ c) (.inj b t₁ t₂ r₁.root) hch
    · have hp := r₁.heap.prefix_push (.inj b t₁ t₂ r₁.root) hch
      rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp r₁.root_lt, ihc.1]
    · intro τ hτ
      have hp := r₁.heap.prefix_push (.inj b t₁ t₂ r₁.root) hch
      cases hτ with
      | inj_left hct =>
        rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
        rw [← ihc.1] at hct
        exact ⟨rfl, (ihc.2.2 r₁.root r₁.root_lt t₁ hct).mono hp⟩
      | inj_right hct =>
        rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
        rw [← ihc.1] at hct
        exact ⟨rfl, (ihc.2.2 r₁.root r₁.root_lt t₂ hct).mono hp⟩
    · exact ihc.2.2
    · exact ihc.2.1
  | pair t₁ t₂ l r ihl ihr =>
    have ihl' := ihl H hH_hc hH_ty
    set r₁ := H.allocCompressed l
    have ihr' := ihr r₁.heap ihl'.2.1 ihl'.2.2
    set r₂ := r₁.heap.allocCompressed r
    have hr₁ : r₁.root < r₂.heap.len := Nat.lt_of_lt_of_le r₁.root_lt r₂.prefix_le.len_le
    have hch : ∀ x ∈ (VNode.pair t₁ t₂ r₁.root r₂.root).children, x < r₂.heap.len := by
      intro x hx
      simp only [VNode.children_pair,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hr₁
      · exact r₂.root_lt
    have hlt : r₂.heap.len < (r₂.heap.push (.pair t₁ t₂ r₁.root r₂.root) hch).len := by simp
    apply r₂.heap.pushOrReuse_spec (.pair t₁ t₂ l r) (.pair t₁ t₂ r₁.root r₂.root) hch
    · have hp₂ := r₂.heap.prefix_push (.pair t₁ t₂ r₁.root r₂.root) hch
      have hp₁ := Heap.prefix_trans r₂.prefix_le hp₂
      rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp₁ r₁.root_lt, r₂.heap.unfold_prefix_eq hp₂ r₂.root_lt,
        ihl'.1, ihr'.1]
    · intro τ hτ
      have hp₂ := r₂.heap.prefix_push (.pair t₁ t₂ r₁.root r₂.root) hch
      cases hτ with
      | pair htl htr =>
        rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
        have hu₁ : r₂.heap.unfold r₁.root = l := by
          rw [r₁.heap.unfold_prefix_eq r₂.prefix_le r₁.root_lt, ihl'.1]
        rw [← hu₁] at htl
        rw [← ihr'.1] at htr
        exact ⟨rfl, (ihr'.2.2 r₁.root hr₁ t₁ htl).mono hp₂,
          (ihr'.2.2 r₂.root r₂.root_lt t₂ htr).mono hp₂⟩
    · exact ihr'.2.2
    · exact ihr'.2.1
  | constr P c ih =>
    have ihc := ih H hH_hc hH_ty
    set r₁ := H.allocCompressed c
    have hch : ∀ x ∈ (VNode.constr P r₁.root).children, x < r₁.heap.len := by
      intro x hx; simp only [VNode.children_constr,
                    List.mem_singleton] at hx; subst hx; exact r₁.root_lt
    have hlt : r₁.heap.len < (r₁.heap.push (.constr P r₁.root) hch).len := by simp
    apply r₁.heap.pushOrReuse_spec (.constr P c) (.constr P r₁.root) hch
    · have hp := r₁.heap.prefix_push (.constr P r₁.root) hch
      rw [Heap.unfold_eq hlt, Heap.getElem_push_self]
      dsimp only
      rw [r₁.heap.unfold_prefix_eq hp r₁.root_lt, ihc.1]
    · intro τ hτ
      have hp := r₁.heap.prefix_push (.constr P r₁.root) hch
      cases hτ with
      | constr hct =>
        rw [Heap.hasType_eq hlt, Heap.getElem_push_self]
        rw [← ihc.1] at hct
        exact ⟨rfl, (ihc.2.2 r₁.root r₁.root_lt _ hct).mono hp⟩
    · exact ihc.2.2
    · exact ihc.2.1

/-- Construct the maximally shared (compressed) version of a VTG (`ms.tex:2474-2484`). -/
@[expose] def Vtg.compress (v : Vtg) : Vtg :=
  let res := Heap.empty.allocCompressed v.unfold
  have hspec := Heap.allocCompressed_spec Heap.empty v.unfold
    (by intro i hi; simp at hi)
    (by intro i hi; simp at hi)
  ⟨res.heap, res.root, v.ty, by
    have hty : v.unfold.HasType v.ty := v.heap.hasType_unfold v.well_typed
    rw [← hspec.1] at hty
    exact hspec.2.2 res.root res.root_lt v.ty hty⟩

/-- Specification of `Vtg.compress`: bisimilar, maximally shared, and achieves minimal size `cs`. -/
theorem vtg_compress_spec (v : Vtg) :
    v.Bisim v.compress ∧ v.compress.IsCompressed ∧ v.compress.size = v.cs := by
  have hspec := Heap.allocCompressed_spec Heap.empty v.unfold
    (by intro i hi; simp at hi)
    (by intro i hi; simp at hi)
  have hbisim : v.Bisim v.compress := ⟨rfl, hspec.1.symm⟩
  have hcomp : v.compress.IsCompressed := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hlt₁ := v.compress.heap.reach_lt_len v.compress.well_typed.lt_len hu₁
    have hlt₂ := v.compress.heap.reach_lt_len v.compress.well_typed.lt_len hu₂
    exact hspec.2.1 u₁ hlt₁ u₂ hlt₂ heq
  have hsize : v.compress.size = v.cs := by
    rw [v.compress.size_eq_cs_of_isCompressed hcomp]
    simp only [Vtg.cs_eq_compressedSize, ← hbisim.2]
  exact ⟨hbisim, hcomp, hsize⟩

/-- **Definition `d:sizes` (`cs` characterization)**: `v.cs` is the exact minimum of `size(v')`
over all `v' ~ v` (`ms.tex:1325`). -/
theorem vtg_cs_isLeast (v : Vtg) :
    (∀ v' : Vtg, v.Bisim v' → v.cs ≤ v'.size) ∧
    (∃ v' : Vtg, v.Bisim v' ∧ v'.size = v.cs) := by
  refine ⟨?_, ?_⟩
  · intro v' hb
    have hle := v'.heap.unfold_compressedSize_le_size v'.well_typed.lt_len
    change v.unfold.compressedSize ≤ v'.heap.size v'.root
    rw [hb.2]
    exact hle
  · obtain ⟨hb, _, hs⟩ := vtg_compress_spec v
    exact ⟨v.compress, hb, hs⟩

end Papers.arxiv_2205_10348
