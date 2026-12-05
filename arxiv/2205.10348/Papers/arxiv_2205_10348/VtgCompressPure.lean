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

public import Papers.arxiv_2205_10348.VtgOps

/-!
# Pure Two-Pass VTG Reachability and Hash-Consing Compression

This module develops the pure two-pass DAG compression algorithm (`reachNodesList` followed by
`compressNodes`) over acyclic vertex heaps, together with `cSize` lower bounds for `encVtgNodes`
used to clock the corresponding sequential `RS₁⁻` expressions in `VtgCompressAlg.lean`.

## Main definitions
- `ValTree.nodeSize`, `VNode.remapAddr`.
- `reachStepFun`, `reachNodesList`, `hashConsStepFun`, `compressNodes`.

## Main results
- `Heap.unfold_nodeSize_lt_of_mem_reach_ne`, `Heap.hasType_of_unfold`, `Heap.IsMaxShared`,
  `Heap.isMaxShared_push_of_notMem`.
- `cSize_encVtgNodes_ge_two_mul`, `boundSize_le_cSize_encVtgNodes`.
- `mem_reachNodesList_iff`, `reachNodesList_length_le`, `compressNodes_spec`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Structural Size, Unfold Typing, and Hash-Consed Push Helpers -/

/-- Total number of nodes (all constructors, not just `μ`-constructors) in a `ValTree`. -/
@[expose] def ValTree.nodeSize : ValTree → ℕ
  | .unit => 1
  | .inj _ _ _ c => 1 + c.nodeSize
  | .pair _ _ l r => 1 + l.nodeSize + r.nodeSize
  | .constr _ c => 1 + c.nodeSize

/-- Every node in a `ValTree` has positive `nodeSize`. -/
theorem ValTree.nodeSize_pos : ∀ t : ValTree, 0 < t.nodeSize
  | .unit => by simp [nodeSize]
  | .inj _ _ _ _ => by simp [nodeSize]
  | .pair _ _ _ _ => by simp [nodeSize]
  | .constr _ _ => by simp [nodeSize]

/-- Any strict proper descendant in an acyclic heap unfolds to a strictly smaller `ValTree`. -/
theorem Heap.unfold_nodeSize_lt_of_mem_reach_ne {H : Heap} :
    ∀ {r u : ℕ}, r < H.len → u ∈ H.reach r → u ≠ r →
      (H.unfold u).nodeSize < (H.unfold r).nodeSize := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro u hr hu hne
    rw [H.reach_eq hr] at hu
    rw [H.unfold_eq hr]
    cases hnd : H.nodes[r]'hr with
    | unit =>
      rw [hnd] at hu; simp only [Finset.mem_singleton] at hu; exact absurd hu hne
    | inj b t₁ t₂ c =>
      rw [hnd] at hu; simp only [Finset.mem_insert] at hu
      have hc : c < r := H.acyclic r hr c (by simp [hnd])
      rcases hu with rfl | hcu
      · exact absurd rfl hne
      · by_cases huc : u = c
        · subst huc; simp [ValTree.nodeSize]
        · have hlt := ih c hc (Nat.lt_trans hc hr) hcu huc
          simp only [ValTree.nodeSize]; omega
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at hu; simp only [Finset.mem_insert, Finset.mem_union] at hu
      have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd])
      have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd])
      rcases hu with rfl | h₁ | h₂
      · exact absurd rfl hne
      · by_cases huc : u = c₁
        · subst huc; simp only [ValTree.nodeSize]; have := ValTree.nodeSize_pos (H.unfold c₂); omega
        · have hlt := ih c₁ hc₁ (Nat.lt_trans hc₁ hr) h₁ huc
          simp only [ValTree.nodeSize]; omega
      · by_cases huc : u = c₂
        · subst huc; simp only [ValTree.nodeSize]; have := ValTree.nodeSize_pos (H.unfold c₁); omega
        · have hlt := ih c₂ hc₂ (Nat.lt_trans hc₂ hr) h₂ huc
          simp only [ValTree.nodeSize]; omega
    | constr P c =>
      rw [hnd] at hu; simp only [Finset.mem_insert] at hu
      have hc : c < r := H.acyclic r hr c (by simp [hnd])
      rcases hu with rfl | hcu
      · exact absurd rfl hne
      · by_cases huc : u = c
        · subst huc; simp [ValTree.nodeSize]
        · have hlt := ih c hc (Nat.lt_trans hc hr) hcu huc
          simp only [ValTree.nodeSize]; omega

/-- Typing of an unfolded vertex implies heap-level typing at that vertex. -/
theorem Heap.hasType_of_unfold {H : Heap} :
    ∀ {r : ℕ} {τ : NormTy}, r < H.len → (H.unfold r).HasType τ → H.HasType r τ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro τ hr ht
    rw [H.unfold_eq hr] at ht
    rw [H.hasType_eq hr]
    cases hnd : H.nodes[r]'hr with
    | unit => rw [hnd] at ht; cases ht; rfl
    | inj b t₁ t₂ c =>
      rw [hnd] at ht
      have hc : c < r := H.acyclic r hr c (by simp [hnd])
      cases b with
      | true => cases ht with | inj_left h1 => exact ⟨rfl, ih c hc (Nat.lt_trans hc hr) h1⟩
      | false => cases ht with | inj_right h2 => exact ⟨rfl, ih c hc (Nat.lt_trans hc hr) h2⟩
    | pair t₁ t₂ c₁ c₂ =>
      rw [hnd] at ht
      have hc₁ : c₁ < r := H.acyclic r hr c₁ (by simp [hnd])
      have hc₂ : c₂ < r := H.acyclic r hr c₂ (by simp [hnd])
      cases ht with
      | pair h1 h2 => exact ⟨rfl, ih c₁ hc₁ (Nat.lt_trans hc₁ hr) h1,
          ih c₂ hc₂ (Nat.lt_trans hc₂ hr) h2⟩
    | constr P c =>
      rw [hnd] at ht
      have hc : c < r := H.acyclic r hr c (by simp [hnd])
      cases ht with | constr h1 => exact ⟨rfl, ih c hc (Nat.lt_trans hc hr) h1⟩

/-- Transparent maximal-sharing predicate on an acyclic heap (distinct vertices have distinct
unfoldings). -/
@[expose] def Heap.IsMaxShared (H : Heap) : Prop :=
  ∀ i < H.len, ∀ j < H.len, H.unfold i = H.unfold j → i = j

/-- Pushing a fresh `VNode` absent from a maximally shared heap preserves `IsMaxShared`. -/
theorem Heap.isMaxShared_push_of_notMem {H : Heap} (hH : H.IsMaxShared)
    {nd : VNode} (hch : ∀ c ∈ nd.children, c < H.len) (hnot : nd ∉ H.nodes) :
    (H.push nd hch).IsMaxShared := by
  have hp := H.prefix_push nd hch
  have hlt_top : H.len < (H.push nd hch).len := H.lt_len_push nd hch
  have hne_top : ∀ i < H.len, H.unfold i ≠ (H.push nd hch).unfold H.len := by
    intro i hi heq
    rw [H.unfold_eq hi, (H.push nd hch).unfold_eq hlt_top, Heap.getElem_push_self] at heq
    have hnd_eq : H.nodes[i]'hi = nd := by
      cases hni : H.nodes[i]'hi with
      | unit => cases nd <;> simp [hni] at heq; rfl
      | inj b₁ t₁ t₂ c₁ =>
        cases nd with
        | inj b₂ s₁ s₂ c₂ =>
          simp only [hni, ValTree.inj.injEq] at heq
          obtain ⟨rfl, rfl, rfl, hc⟩ := heq
          have hc₁ : c₁ < H.len :=
            Nat.lt_trans (H.acyclic i hi c₁ (by simp [hni])) hi
          have hc₂ : c₂ < H.len := hch c₂ (by simp)
          rw [H.unfold_prefix_eq hp hc₂] at hc
          rw [hH c₁ hc₁ c₂ hc₂ hc]
        | _ => simp [hni] at heq
      | pair t₁ t₂ a₁ a₂ =>
        cases nd with
        | pair s₁ s₂ b₁ b₂ =>
          simp only [hni, ValTree.pair.injEq] at heq
          obtain ⟨rfl, rfl, h1, h2⟩ := heq
          have ha₁ : a₁ < H.len :=
            Nat.lt_trans (H.acyclic i hi a₁ (by simp [hni])) hi
          have ha₂ : a₂ < H.len :=
            Nat.lt_trans (H.acyclic i hi a₂ (by simp [hni])) hi
          have hb₁ : b₁ < H.len := hch b₁ (by simp)
          have hb₂ : b₂ < H.len := hch b₂ (by simp)
          rw [H.unfold_prefix_eq hp hb₁] at h1
          rw [H.unfold_prefix_eq hp hb₂] at h2
          rw [hH a₁ ha₁ b₁ hb₁ h1, hH a₂ ha₂ b₂ hb₂ h2]
        | _ => simp [hni] at heq
      | constr P₁ c₁ =>
        cases nd with
        | constr P₂ c₂ =>
          simp only [hni, ValTree.constr.injEq] at heq
          obtain ⟨rfl, hc⟩ := heq
          have hc₁ : c₁ < H.len :=
            Nat.lt_trans (H.acyclic i hi c₁ (by simp [hni])) hi
          have hc₂ : c₂ < H.len := hch c₂ (by simp)
          rw [H.unfold_prefix_eq hp hc₂] at hc
          rw [hH c₁ hc₁ c₂ hc₂ hc]
        | _ => simp [hni] at heq
    exact hnot (hnd_eq ▸ List.getElem_mem hi)
  intro i hi j hj hij
  rw [Heap.len_push] at hi hj
  by_cases hi' : i < H.len <;> by_cases hj' : j < H.len
  · rw [H.unfold_prefix_eq hp hi', H.unfold_prefix_eq hp hj'] at hij
    exact hH i hi' j hj' hij
  · have hjeq : j = H.len := by omega
    subst hjeq; rw [H.unfold_prefix_eq hp hi'] at hij
    exact absurd hij (hne_top i hi')
  · have hieq : i = H.len := by omega
    subst hieq; rw [H.unfold_prefix_eq hp hj'] at hij
    exact absurd hij.symm (hne_top j hj')
  · omega

/-! ### `cSize` Lower Bounds for `encVtgNodes` -/

/-- Constructor size of `ValTree.ofNat n`. -/
theorem cSize_ofNat (n : ℕ) : (ValTree.ofNat n).cSize = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ValTree.ofNat_succ, ih]; omega

/-- Constructor size of `ValTree.ofBits bs`. -/
@[simp] theorem cSize_ofBits (bs : List Bool) : (ValTree.ofBits bs).cSize = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : (ValTree.ofBool b).cSize = 0 := by cases b <;> rfl
    simp [ValTree.ofBits_eq, ValTree.ofList_cons, hb] at ih ⊢
    omega

/-- Every encoded vertex has `cSize ≥ 1`. -/
theorem cSize_encVNode_pos (nd : VNode) : 1 ≤ (encVNode nd).cSize := by
  cases nd with
  | unit => simp [cSize_valVertUnit]
  | inj b _ _ _ => cases b <;> simp [cSize_valVertInj1, cSize_valVertInj2]
  | pair _ _ _ _ => simp [cSize_valVertPair]
  | constr _ _ => simp [cSize_valVertMu]

/-- Every vertex's `boundSize` is bounded by `(encVNode nd).cSize`. -/
theorem boundSize_le_cSize_encVNode (nd : VNode) : nd.boundSize ≤ (encVNode nd).cSize := by
  cases nd with
  | unit => simp
  | inj b t₁ t₂ c =>
    cases b <;> simp [cSize_valVertInj1, cSize_valVertInj2] <;> omega
  | pair t₁ t₂ c₁ c₂ =>
    simp [cSize_valVertPair]; omega
  | constr P c =>
    simp [cSize_valVertMu]; omega

/-- Constructor size of `ValTree.ofList α xs` for any list `xs`. -/
theorem cSize_ofList (α : NormTy) (xs : List ValTree) :
    (ValTree.ofList α xs).cSize = 1 + xs.length + (xs.map ValTree.cSize).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ValTree.ofList_cons, ih]; omega

/-- `(encVtgNodes nodes).cSize` always dominates `2 * nodes.length + 1`. -/
theorem cSize_encVtgNodes_ge_two_mul (nodes : List VNode) :
    2 * nodes.length + 1 ≤ (encVtgNodes nodes).cSize := by
  have hsum : ∀ l : List VNode, l.length ≤ ((l.map encVNode).map ValTree.cSize).sum := by
    intro l
    induction l with
    | nil => simp
    | cons nd l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpos := cSize_encVNode_pos nd; omega
  have h1 := cSize_ofList tyVertex (nodes.reverse.map encVNode)
  have h2 := hsum nodes.reverse
  simp only [encVtgNodes_eq_ofList, h1, List.length_map, List.length_reverse] at h2 ⊢
  omega

/-- Every vertex in `nodes` has `boundSize ≤ (encVtgNodes nodes).cSize`. -/
theorem boundSize_le_cSize_encVtgNodes {nodes : List VNode} {nd : VNode} (h : nd ∈ nodes) :
    nd.boundSize ≤ (encVtgNodes nodes).cSize := by
  have hmem : (encVNode nd).cSize ∈ (nodes.reverse.map encVNode).map ValTree.cSize :=
    List.mem_map.mpr ⟨encVNode nd, List.mem_map.mpr ⟨nd, List.mem_reverse.mpr h, rfl⟩, rfl⟩
  have hle_sum : ∀ {x : ℕ} {l : List ℕ}, x ∈ l → x ≤ l.sum := by
    intro x l hx
    induction l with
    | nil => simp at hx
    | cons a l ih =>
      simp only [List.mem_cons, List.sum_cons] at hx ⊢
      rcases hx with rfl | hx'
      · omega
      · have := ih hx'; omega
  have hle := hle_sum hmem
  have h1 := cSize_ofList tyVertex (nodes.reverse.map encVNode)
  have h2 := boundSize_le_cSize_encVNode nd
  simp only [encVtgNodes_eq_ofList, h1]
  omega

/-! ### Pass 1: Pure Downward Reachability Specification -/

/-- One downward reachability step over a reverse-ordered vertex list. -/
@[expose] def reachStepFun : (ℕ × (List VNode × List ℕ)) → (ℕ × (List VNode × List ℕ))
  | (idx, ([], reach)) => (idx, ([], reach))
  | (idx, (nd :: rest, reach)) =>
    if idx ∈ reach then
      let reach' := match nd with
        | .unit => reach
        | .inj _ _ _ c => c :: reach
        | .pair _ _ c₁ c₂ => c₁ :: c₂ :: reach
        | .constr _ c => c :: reach
      (idx - 1, (rest, reach'))
    else (idx - 1, (rest, reach))

/-- Pure downward reachability list starting from root `r` on `nodes`. -/
@[expose] def reachNodesList (nodes : List VNode) (r : ℕ) : List ℕ :=
  (reachStepFun^[nodes.length] (nodes.length - 1, (nodes.reverse, [r]))).2.2

/-- After `k` steps of `reachStepFun` from `(idx, (xs, reach))` with `xs.length ≤ k`,
the remaining list is empty and `reach` grows by at most `2 * xs.length`. -/
theorem reachStepFun_iter_eq : ∀ (k idx : ℕ) (xs : List VNode) (reach : List ℕ),
    xs.length ≤ k →
      reachStepFun^[k] (idx, (xs, reach)) = reachStepFun^[xs.length] (idx, (xs, reach))
  | 0, _, [], _, _ => rfl
  | 0, _, _ :: _, _, h => by simp at h
  | k + 1, idx, [], reach, _ => by
    simp only [List.length_nil, Function.iterate_zero, id_eq]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, reachStepFun] using ih
  | k + 1, idx, nd :: rest, reach, h => by
    simp only [List.length_cons, Function.iterate_succ_apply, reachStepFun]
    split_ifs <;> exact reachStepFun_iter_eq k (idx - 1) rest _ (by simp at h; omega)

/-- One step of `reachStepFun` adds at most 2 elements to `reach`. -/
theorem reachStepFun_len_le (st : ℕ × (List VNode × List ℕ)) :
    (reachStepFun st).2.2.length ≤ st.2.2.length + 2 := by
  rcases st with ⟨idx, ⟨xs, reach⟩⟩
  cases xs with
  | nil => simp [reachStepFun]
  | cons nd rest =>
    simp only [reachStepFun]
    split_ifs
    · cases nd <;> simp
    · simp

/-- `t` steps of `reachStepFun` add at most `2 * t` elements to `reach`. -/
theorem reachStepFun_iter_len_le (t : ℕ) (st : ℕ × (List VNode × List ℕ)) :
    (reachStepFun^[t] st).2.2.length ≤ st.2.2.length + 2 * t := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (reachStepFun st)
    have h2 := reachStepFun_len_le st
    omega

/-- Bound on the length of `reachNodesList`. -/
theorem reachNodesList_length_le (nodes : List VNode) (r : ℕ) :
    (reachNodesList nodes r).length ≤ 2 * nodes.length + 1 := by
  have h := reachStepFun_iter_len_le nodes.length (nodes.length - 1, (nodes.reverse, [r]))
  simp only [reachNodesList, List.length_singleton] at h ⊢; omega

/-- Downward pass invariant: processing `(H.nodes.take k).reverse` from index `k - 1`
preserves soundness, root membership, and closure under children above `k`. -/
private theorem reachStepFun_invariant (H : Heap) {r : ℕ} :
    ∀ (k : ℕ), k ≤ H.len → ∀ (reach : List ℕ),
      (∀ x ∈ reach, x ∈ H.reach r) →
      r ∈ reach →
      (∀ v ∈ reach, ∀ (hv : v < H.len), k ≤ v → ∀ c ∈ (H.nodes[v]'hv).children, c ∈ reach) →
      let out := (reachStepFun^[k] (k - 1, ((H.nodes.take k).reverse, reach))).2.2
      (∀ x ∈ out, x ∈ H.reach r) ∧
      r ∈ out ∧
      (∀ v ∈ out, ∀ (hv : v < H.len), ∀ c ∈ (H.nodes[v]'hv).children, c ∈ out) := by
  intro k
  induction k with
  | zero =>
    intro _ reach hsound hr_mem hclosed
    refine ⟨hsound, hr_mem, fun v hv hlt ↦ hclosed v hv hlt (Nat.zero_le v)⟩
  | succ k ih =>
    intro hk reach hsound hr_mem hclosed
    have hk_lt : k < H.nodes.length := by simp only [Heap.len_eq_length] at hk; omega
    have htake : (H.nodes.take (k + 1)).reverse =
        H.nodes[k]'hk_lt :: (H.nodes.take k).reverse := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [Function.iterate_succ_apply, htake, Nat.add_sub_cancel, reachStepFun]
    split_ifs with hk_mem
    · let reach' := match H.nodes[k]'hk_lt with
        | .unit => reach
        | .inj _ _ _ c => c :: reach
        | .pair _ _ c₁ c₂ => c₁ :: c₂ :: reach
        | .constr _ c => c :: reach
      have hmem_reach' : ∀ x, x ∈ reach' ↔ x ∈ (H.nodes[k]'hk_lt).children ∨ x ∈ reach := by
        intro x
        cases hnd : H.nodes[k]'hk_lt <;> simp [reach', hnd, or_assoc]
      refine ih (by omega) reach' ?_ ?_ ?_
      · intro x hx
        rcases (hmem_reach' x).mp hx with hch | hro
        · exact H.child_mem_reach (hsound k hk_mem) hk_lt hch
        · exact hsound x hro
      · exact (hmem_reach' r).mpr (Or.inr hr_mem)
      · intro v hv hlt hkv c hc
        by_cases hvk : v = k
        · subst hvk; exact (hmem_reach' c).mpr (Or.inl hc)
        · have hv_gt : k + 1 ≤ v := by omega
          have hv_old : v ∈ reach := by
            rcases (hmem_reach' v).mp hv with hch | hro
            · have := H.acyclic k hk_lt v hch; omega
            · exact hro
          exact (hmem_reach' c).mpr (Or.inr (hclosed v hv_old hlt hv_gt c hc))
    · refine ih (by omega) reach hsound hr_mem ?_
      intro v hv hlt hkv c hc
      by_cases hvk : v = k
      · subst hvk; exact absurd hv hk_mem
      · exact hclosed v hv hlt (by omega) c hc

/-- `reachNodesList H.nodes r` contains precisely the vertices in `H.reach r`. -/
theorem mem_reachNodesList_iff (H : Heap) {r : ℕ} (hr : r < H.len) (u : ℕ) :
    u ∈ reachNodesList H.nodes r ↔ u ∈ H.reach r := by
  have hinv := reachStepFun_invariant H H.len (le_refl _) [r]
    (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact H.mem_reach_self hr)
    (List.mem_singleton_self r)
    (fun v _ hv hge ↦ by omega)
  have htake : H.nodes.take H.len = H.nodes := List.take_length
  simp only [htake] at hinv
  change (∀ x ∈ reachNodesList H.nodes r, x ∈ H.reach r) ∧
      r ∈ reachNodesList H.nodes r ∧
      (∀ v ∈ reachNodesList H.nodes r, ∀ (hv : v < H.len),
        ∀ c ∈ (H.nodes[v]'hv).children, c ∈ reachNodesList H.nodes r) at hinv
  refine ⟨fun hu ↦ hinv.1 u hu, fun hu ↦ ?_⟩
  have hsub : ∀ v, v < H.len → v ∈ reachNodesList H.nodes r →
      ∀ w ∈ H.reach v, w ∈ reachNodesList H.nodes r := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv hv_mem w hw
      rw [H.reach_eq hv] at hw
      cases hnd : H.nodes[v]'hv with
      | unit =>
        rw [hnd] at hw; simp only [Finset.mem_singleton] at hw; subst hw; exact hv_mem
      | inj b t₁ t₂ c =>
        rw [hnd] at hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hcw
        · exact hv_mem
        · have hc : c < v := H.acyclic v hv c (by simp [hnd])
          exact ih c hc (Nat.lt_trans hc hv)
            (hinv.2.2 v hv_mem hv c (by simp [hnd])) w hcw
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hw; simp only [Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | h1 | h2
        · exact hv_mem
        · have hc₁ : c₁ < v := H.acyclic v hv c₁ (by simp [hnd])
          exact ih c₁ hc₁ (Nat.lt_trans hc₁ hv)
            (hinv.2.2 v hv_mem hv c₁ (by simp [hnd])) w h1
        · have hc₂ : c₂ < v := H.acyclic v hv c₂ (by simp [hnd])
          exact ih c₂ hc₂ (Nat.lt_trans hc₂ hv)
            (hinv.2.2 v hv_mem hv c₂ (by simp [hnd])) w h2
      | constr P c =>
        rw [hnd] at hw; simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hcw
        · exact hv_mem
        · have hc : c < v := H.acyclic v hv c (by simp [hnd])
          exact ih c hc (Nat.lt_trans hc hv)
            (hinv.2.2 v hv_mem hv c (by simp [hnd])) w hcw
  exact hsub r hr hinv.2.1 u hu

/-! ### Pass 2: Pure Bottom-Up Hash-Consing Specification -/

/-- Apply an address remapping function `f : ℕ → ℕ` to all child pointers of a `VNode`. -/
@[expose] def VNode.remapAddr (f : ℕ → ℕ) : VNode → VNode
  | .unit => .unit
  | .inj b t₁ t₂ c => .inj b t₁ t₂ (f c)
  | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (f c₁) (f c₂)
  | .constr P c => .constr P (f c)

/-- Pure association-list lookup for `ℕ × ℕ` matching `eLookupNatS tyNat`. -/
@[expose] def lookupNatMap (k : ℕ) (m : List (ℕ × ℕ)) : Option ℕ :=
  (m.find? (fun p ↦ p.1 == k)).map Prod.snd

/-- One bottom-up hash-consing step on `((idx, rem), (out, remap))`. -/
@[expose] def hashConsStepFun (reach : List ℕ) :
    ((ℕ × List VNode) × (List VNode × List (ℕ × ℕ))) →
    ((ℕ × List VNode) × (List VNode × List (ℕ × ℕ)))
  | ((idx, []), st) => ((idx, []), st)
  | ((idx, nd :: rest), (out, remap)) =>
    if idx ∈ reach then
      let nd' := nd.remapAddr (fun c ↦ (lookupNatMap c remap).getD 0)
      match findNodeIdx nd' 0 out with
      | some j => ((idx + 1, rest), (out, (idx, j) :: remap))
      | none => ((idx + 1, rest), (out ++ [nd'], (idx, out.length) :: remap))
    else ((idx + 1, rest), (out, remap))

/-- Pure two-pass compressed vertex list for `(nodes, r)`. -/
@[expose] def compressNodes (nodes : List VNode) (r : ℕ) : List VNode :=
  let reach := reachNodesList nodes r
  ((hashConsStepFun reach)^[nodes.length] ((0, nodes), ([], []))).2.1

/-- Once `rem` is empty, `hashConsStepFun` is stationary. -/
theorem hashConsStepFun_iter_eq (reach : List ℕ) :
    ∀ (k idx : ℕ) (xs out : List VNode) (remap : List (ℕ × ℕ)),
      xs.length ≤ k →
      (hashConsStepFun reach)^[k] ((idx, xs), (out, remap)) =
        (hashConsStepFun reach)^[xs.length] ((idx, xs), (out, remap))
  | 0, _, [], _, _, _ => rfl
  | 0, _, _ :: _, _, _, h => by simp at h
  | k + 1, idx, [], out, remap, _ => by
    simp only [List.length_nil, Function.iterate_zero, id_eq]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, hashConsStepFun] using ih
  | k + 1, idx, nd :: rest, out, remap, h => by
    simp only [List.length_cons, Function.iterate_succ_apply, hashConsStepFun]
    split_ifs
    · cases findNodeIdx _ 0 out <;>
        exact hashConsStepFun_iter_eq reach k (idx + 1) rest _ _ (by simp at h; omega)
    · exact hashConsStepFun_iter_eq reach k (idx + 1) rest _ _ (by simp at h; omega)

/-- Inductive state invariant after `k` steps of `hashConsStepFun`. -/
structure HashConsInv (H : Heap) (r k : ℕ)
    (out : List VNode) (remap : List (ℕ × ℕ)) : Prop where
  /-- Current accumulated vertices form an acyclic list. -/
  acyclic : ∀ (i : ℕ) (hi : i < out.length) (c : ℕ), c ∈ (out[i]'hi).children → c < i
  /-- `⟨out, acyclic⟩` has maximal sharing (`IsMaxShared`). -/
  isMaxShared : (Heap.mk out acyclic).IsMaxShared
  /-- At most `k` vertices allocated so far. -/
  len_le : out.length ≤ k
  /-- At most `k` entries in `remap` so far. -/
  remap_len_le : remap.length ≤ k
  /-- Every reachable vertex `< k` is mapped in `remap` to an equivalent vertex in `out`. -/
  complete : ∀ i < k, i ∈ H.reach r →
    ∃ j < out.length, lookupNatMap i remap = some j ∧
      (Heap.mk out acyclic).unfold j = H.unfold i
  /-- Every allocated vertex in `out` unfolds to some reachable vertex `< k` of `H`. -/
  surj : ∀ j < out.length, ∃ i < k, i ∈ H.reach r ∧
    (Heap.mk out acyclic).unfold j = H.unfold i
  /-- Once `r < k`, the root `r` sits at the last vertex `out.length - 1`. -/
  root_last : r < k → 1 ≤ out.length ∧ (Heap.mk out acyclic).unfold (out.length - 1) = H.unfold r

/-- Extract the acyclic heap witnessed by `HashConsInv`. -/
@[expose] def HashConsInv.heap {H : Heap} {r k : ℕ} {out : List VNode} {remap : List (ℕ × ℕ)}
    (inv : HashConsInv H r k out remap) : Heap :=
  ⟨out, inv.acyclic⟩

/-- `lookupNatMap` on cons. -/
@[simp] theorem lookupNatMap_cons (k a b : ℕ) (m : List (ℕ × ℕ)) :
    lookupNatMap k ((a, b) :: m) = if a = k then some b else lookupNatMap k m := by
  by_cases h : a = k <;> simp [lookupNatMap, h]

/-- Step preservation for `HashConsInv`. -/
private theorem hashConsInv_step (H : Heap) {r : ℕ} (hr : r < H.len) {reach : List ℕ}
    (hreach : ∀ u, u ∈ reach ↔ u ∈ H.reach r) {k : ℕ} (hk : k < H.len)
    {out : List VNode} {remap : List (ℕ × ℕ)} (inv : HashConsInv H r k out remap) :
    let st := hashConsStepFun reach ((k, H.nodes.drop k), (out, remap))
    st.1 = (k + 1, H.nodes.drop (k + 1)) ∧ HashConsInv H r (k + 1) st.2.1 st.2.2 := by
  have hdrop : H.nodes.drop k = H.nodes[k]'hk :: H.nodes.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  simp only [hdrop, hashConsStepFun]
  split_ifs with hk_mem
  · have hk_reach : k ∈ H.reach r := (hreach k).mp hk_mem
    let f : ℕ → ℕ := fun c ↦ (lookupNatMap c remap).getD 0
    let nd := H.nodes[k]'hk
    let nd' := nd.remapAddr f
    have hch_spec : ∀ c ∈ nd.children,
        f c < inv.heap.len ∧ lookupNatMap c remap = some (f c) ∧
          inv.heap.unfold (f c) = H.unfold c := by
      intro c hc
      have hclt : c < k := H.acyclic k hk c hc
      have hcr : c ∈ H.reach r := H.child_mem_reach hk_reach hk hc
      obtain ⟨j, hj, hlu, hunf⟩ := inv.complete c hclt hcr
      have hfc : f c = j := by simp [f, hlu]
      rw [hfc]; exact ⟨hj, hlu, hunf⟩
    have hch_lt : ∀ d ∈ nd'.children, d < inv.heap.len := by
      intro d hd
      cases hnd : nd with
      | unit => simp [nd', hnd, VNode.remapAddr] at hd
      | inj b t₁ t₂ c =>
        simp only [nd', hnd, VNode.remapAddr, VNode.children_inj,
          List.mem_singleton] at hd
        subst hd; exact (hch_spec c (by simp [hnd])).1
      | pair t₁ t₂ c₁ c₂ =>
        simp only [nd', hnd, VNode.remapAddr,
          VNode.children_pair, List.mem_cons, List.not_mem_nil,
            or_false] at hd
        rcases hd with rfl | rfl
        · exact (hch_spec c₁ (by simp [hnd])).1
        · exact (hch_spec c₂ (by simp [hnd])).1
      | constr P c =>
        simp only [nd', hnd, VNode.remapAddr,
          VNode.children_constr, List.mem_singleton] at hd
        subst hd; exact (hch_spec c (by simp [hnd])).1
    let unfoldNd : Heap → VNode → ValTree := fun H₀ u ↦ match u with
      | .unit => .unit
      | .inj b t₁ t₂ c => .inj b t₁ t₂ (H₀.unfold c)
      | .pair t₁ t₂ c₁ c₂ => .pair t₁ t₂ (H₀.unfold c₁) (H₀.unfold c₂)
      | .constr P c => .constr P (H₀.unfold c)
    have hunfold_push : ∀ (H₀ : Heap) (u : VNode) (hu : ∀ c ∈ u.children, c < H₀.len),
        (H₀.push u hu).unfold H₀.len = unfoldNd H₀ u := by
      intro H₀ u hu
      have hp := H₀.prefix_push u hu
      rw [(H₀.push u hu).unfold_eq (H₀.lt_len_push u hu), Heap.getElem_push_self]
      cases u with
      | unit => rfl
      | inj b t₁ t₂ c =>
        dsimp only [unfoldNd]; rw [H₀.unfold_prefix_eq hp (hu c (by simp))]
      | pair t₁ t₂ c₁ c₂ =>
        dsimp only [unfoldNd]
        rw [H₀.unfold_prefix_eq hp (hu c₁ (by simp)),
          H₀.unfold_prefix_eq hp (hu c₂ (by simp))]
      | constr P c =>
        dsimp only [unfoldNd]; rw [H₀.unfold_prefix_eq hp (hu c (by simp))]
    have hpush_unfold : (inv.heap.push nd' hch_lt).unfold inv.heap.len = H.unfold k := by
      rw [hunfold_push, H.unfold_eq hk]
      cases hnd : nd with
      | unit =>
        have hget : H.nodes[k]'hk = .unit := hnd
        simp only [nd', hnd, VNode.remapAddr, unfoldNd, hget]
      | inj b t₁ t₂ c =>
        have hc := hch_spec c (by simp [hnd])
        have hget : H.nodes[k]'hk = .inj b t₁ t₂ c := hnd
        simp only [nd', hnd, VNode.remapAddr, unfoldNd, hget, hc.2.2]
      | pair t₁ t₂ c₁ c₂ =>
        have hc₁ := hch_spec c₁ (by simp [hnd])
        have hc₂ := hch_spec c₂ (by simp [hnd])
        have hget : H.nodes[k]'hk = .pair t₁ t₂ c₁ c₂ := hnd
        simp only [nd', hnd, VNode.remapAddr, unfoldNd, hget, hc₁.2.2, hc₂.2.2]
      | constr P c =>
        have hc := hch_spec c (by simp [hnd])
        have hget : H.nodes[k]'hk = .constr P c := hnd
        simp only [nd', hnd, VNode.remapAddr, unfoldNd, hget, hc.2.2]
    have hkr : k ≤ r := H.reach_le hk_reach
    cases hf : findNodeIdx nd' 0 out with
    | some j =>
      obtain ⟨hj_len, _, hget_j⟩ := (findNodeIdx_spec (nd := nd') (idx := 0) (xs := out)).1 j hf
      simp only [Nat.sub_zero] at hj_len hget_j
      have hj_lt : j < inv.heap.len := hj_len
      have hj_unfold : inv.heap.unfold j = H.unfold k := by
        have hget_h : inv.heap.nodes[j]'hj_lt = nd' := hget_j
        rw [← hpush_unfold, hunfold_push, inv.heap.unfold_eq hj_lt, hget_h]
        cases nd' <;> rfl
      have hk_ne_r : k ≠ r := by
        intro hkr_eq; subst hkr_eq
        obtain ⟨i, hi_lt, hi_r, hi_unf⟩ := inv.surj j hj_lt
        have hlt_sz := H.unfold_nodeSize_lt_of_mem_reach_ne hr hi_r (by omega)
        change inv.heap.unfold j = H.unfold i at hi_unf
        rw [← hi_unf, hj_unfold] at hlt_sz; omega
      refine ⟨rfl, ⟨inv.acyclic, inv.isMaxShared, Nat.le_succ_of_le inv.len_le,
        Nat.succ_le_succ inv.remap_len_le, ?_, ?_, ?_⟩⟩
      · intro i hi hir
        by_cases hik : i = k
        · subst hik; exact ⟨j, hj_lt, by simp [lookupNatMap_cons], hj_unfold⟩
        · obtain ⟨j', hj', hlu', hunf'⟩ := inv.complete i (by omega) hir
          exact ⟨j', hj', by rw [lookupNatMap_cons]; simp [Ne.symm hik, hlu'], hunf'⟩
      · intro j' hj'
        obtain ⟨i, hi, hir, hunf⟩ := inv.surj j' hj'
        exact ⟨i, by omega, hir, hunf⟩
      · intro hrk; omega
    | none =>
      have hnot : nd' ∉ inv.heap.nodes :=
        (findNodeIdx_spec (nd := nd') (idx := 0) (xs := out)).2 hf
      let H' := inv.heap.push nd' hch_lt
      have hp : inv.heap.Prefix H' := inv.heap.prefix_push nd' hch_lt
      have hhc' : H'.IsMaxShared :=
        inv.heap.isMaxShared_push_of_notMem inv.isMaxShared hch_lt hnot
      have hlen' : H'.len = inv.heap.len + 1 := Heap.len_push _ _ _
      refine ⟨rfl, ⟨H'.acyclic, hhc',
        by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ inv.len_le,
        Nat.succ_le_succ inv.remap_len_le, ?_, ?_, ?_⟩⟩
      · intro i hi hir
        by_cases hik : i = k
        · subst hik
          refine ⟨inv.heap.len, by simp [HashConsInv.heap], ?_, hpush_unfold⟩
          rw [lookupNatMap_cons]; simp [HashConsInv.heap, Heap.len_eq_length]
        · obtain ⟨j', hj', hlu', hunf'⟩ := inv.complete i (by omega) hir
          refine ⟨j', by simp; omega, ?_, ?_⟩
          · rw [lookupNatMap_cons]; simp [Ne.symm hik, hlu']
          · exact (inv.heap.unfold_prefix_eq hp hj').trans hunf'
      · intro j' hj'
        by_cases hj_old : j' < inv.heap.len
        · obtain ⟨i, hi, hir, hunf⟩ := inv.surj j' hj_old
          exact ⟨i, by omega, hir, (inv.heap.unfold_prefix_eq hp hj_old).trans hunf⟩
        · have hjeq : j' = inv.heap.len := by
            simp only [HashConsInv.heap, Heap.len_eq_length, List.length_append,
              List.length_singleton] at hj_old hj' ⊢
            omega
          subst hjeq
          exact ⟨k, by omega, hk_reach, hpush_unfold⟩
      · intro hrk
        have hkr_eq : k = r := by omega
        subst hkr_eq
        refine ⟨by simp, ?_⟩
        change H'.unfold (H'.len - 1) = H.unfold k
        rw [hlen', Nat.add_sub_cancel]; exact hpush_unfold
  · have hk_not : k ∉ H.reach r := fun h ↦ hk_mem ((hreach k).mpr h)
    refine ⟨rfl, ⟨inv.acyclic, inv.isMaxShared, Nat.le_succ_of_le inv.len_le,
      Nat.le_succ_of_le inv.remap_len_le, ?_, ?_, ?_⟩⟩
    · intro i hi hir
      by_cases hik : i = k
      · subst hik; exact absurd hir hk_not
      · exact inv.complete i (by omega) hir
    · intro j hj
      obtain ⟨i, hi, hir, hunf⟩ := inv.surj j hj
      exact ⟨i, by omega, hir, hunf⟩
    · intro hrk
      by_cases hkr : k = r
      · subst hkr; exact absurd (H.mem_reach_self hr) hk_not
      · exact inv.root_last (by omega)

/-- Multi-step invariant for `hashConsStepFun`. -/
theorem hashConsStepFun_inv (H : Heap) {r : ℕ} (hr : r < H.len) {reach : List ℕ}
    (hreach : ∀ u, u ∈ reach ↔ u ∈ H.reach r) :
    ∀ (k : ℕ), k ≤ H.len →
      let st := (hashConsStepFun reach)^[k] ((0, H.nodes), ([], []))
      st.1 = (k, H.nodes.drop k) ∧ HashConsInv H r k st.2.1 st.2.2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, ⟨fun i hi ↦ by simp at hi, fun i hi ↦ by simp [Heap.len_eq_length] at hi,
      by simp, by simp, fun i hi ↦ by omega, fun j hj ↦ by simp at hj, fun h ↦ by omega⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨hst1, hinv⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    rcases hst : (hashConsStepFun reach)^[k] ((0, H.nodes), ([], [])) with ⟨⟨idx, rem⟩, ⟨out, rm⟩⟩
    simp only [hst] at hst1 hinv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst1
    exact hashConsInv_step H hr hreach (by omega) hinv

/-- Every vertex in a maximally shared heap whose unfoldings match subtrees of `H.unfold r`
is reachable from the compressed root. -/
private theorem hashCons_all_mem_reach (H H' : Heap) {r root' : ℕ}
    (hr : r < H.len) (hroot' : root' < H'.len) (hH' : H'.IsMaxShared)
    (hunf_root : H'.unfold root' = H.unfold r)
    (hsurj : ∀ j < H'.len, ∃ i ∈ H.reach r, H'.unfold j = H.unfold i) :
    ∀ j < H'.len, j ∈ H'.reach root' := by
  have hsub : ∀ v ∈ H.reach r, ∀ j < H'.len, H'.unfold j = H.unfold v →
      j ∈ H'.reach root' →
      ∀ u ∈ H.reach v, ∀ j' < H'.len, H'.unfold j' = H.unfold u → j' ∈ H'.reach root' := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv j hj hj_unf hj_reach u hu j' hj' hj'_unf
      have hv_lt : v < H.len := H.reach_lt_len hr hv
      have hj_eq : H'.unfold j = H.unfold v := hj_unf
      rw [H.reach_eq hv_lt] at hu
      rw [H.unfold_eq hv_lt, H'.unfold_eq hj] at hj_unf
      cases hnd : H.nodes[v]'hv_lt with
      | unit =>
        rw [hnd] at hu; simp only [Finset.mem_singleton] at hu; subst hu
        have : j' = j := hH' j' hj' j hj (hj'_unf.trans hj_eq.symm)
        exact this ▸ hj_reach
      | inj b t₁ t₂ c =>
        rw [hnd] at hu hj_unf; simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · have : j' = j := hH' j' hj' j hj (hj'_unf.trans hj_eq.symm)
          exact this ▸ hj_reach
        · cases hnd' : H'.nodes[j]'hj with
          | inj b' t₁' t₂' c' =>
            simp only [hnd', ValTree.inj.injEq] at hj_unf
            obtain ⟨_, _, _, hcu_unf⟩ := hj_unf
            have hc_lt : c < v := H.acyclic v hv_lt c (by simp [hnd])
            have hc'_lt : c' < H'.len :=
              Nat.lt_trans (H'.acyclic j hj c' (by simp [hnd'])) hj
            have hc'_reach : c' ∈ H'.reach root' :=
              H'.child_mem_reach hj_reach hj (by simp [hnd'])
            exact ih c hc_lt (H.child_mem_reach hv hv_lt (by simp [hnd]))
              c' hc'_lt hcu_unf hc'_reach u hcu j' hj' hj'_unf
          | _ => simp [hnd'] at hj_unf
      | pair t₁ t₂ c₁ c₂ =>
        rw [hnd] at hu hj_unf; simp only [Finset.mem_insert, Finset.mem_union] at hu
        rcases hu with rfl | h1 | h2
        · have : j' = j := hH' j' hj' j hj (hj'_unf.trans hj_eq.symm)
          exact this ▸ hj_reach
        · cases hnd' : H'.nodes[j]'hj with
          | pair t₁' t₂' d₁ d₂ =>
            simp only [hnd', ValTree.pair.injEq] at hj_unf
            obtain ⟨_, _, h1_unf, _⟩ := hj_unf
            have hc₁ : c₁ < v := H.acyclic v hv_lt c₁ (by simp [hnd])
            have hd₁ : d₁ < H'.len :=
              Nat.lt_trans (H'.acyclic j hj d₁ (by simp [hnd'])) hj
            have hd₁_r : d₁ ∈ H'.reach root' :=
              H'.child_mem_reach hj_reach hj (by simp [hnd'])
            exact ih c₁ hc₁ (H.child_mem_reach hv hv_lt (by simp [hnd]))
              d₁ hd₁ h1_unf hd₁_r u h1 j' hj' hj'_unf
          | _ => simp [hnd'] at hj_unf
        · cases hnd' : H'.nodes[j]'hj with
          | pair t₁' t₂' d₁ d₂ =>
            simp only [hnd', ValTree.pair.injEq] at hj_unf
            obtain ⟨_, _, _, h2_unf⟩ := hj_unf
            have hc₂ : c₂ < v := H.acyclic v hv_lt c₂ (by simp [hnd])
            have hd₂ : d₂ < H'.len :=
              Nat.lt_trans (H'.acyclic j hj d₂ (by simp [hnd'])) hj
            have hd₂_r : d₂ ∈ H'.reach root' :=
              H'.child_mem_reach hj_reach hj (by simp [hnd'])
            exact ih c₂ hc₂ (H.child_mem_reach hv hv_lt (by simp [hnd]))
              d₂ hd₂ h2_unf hd₂_r u h2 j' hj' hj'_unf
          | _ => simp [hnd'] at hj_unf
      | constr P c =>
        rw [hnd] at hu hj_unf; simp only [Finset.mem_insert] at hu
        rcases hu with rfl | hcu
        · have : j' = j := hH' j' hj' j hj (hj'_unf.trans hj_eq.symm)
          exact this ▸ hj_reach
        · cases hnd' : H'.nodes[j]'hj with
          | constr P' c' =>
            simp only [hnd', ValTree.constr.injEq] at hj_unf
            obtain ⟨_, hcu_unf⟩ := hj_unf
            have hc_lt : c < v := H.acyclic v hv_lt c (by simp [hnd])
            have hc'_lt : c' < H'.len :=
              Nat.lt_trans (H'.acyclic j hj c' (by simp [hnd'])) hj
            have hc'_reach : c' ∈ H'.reach root' :=
              H'.child_mem_reach hj_reach hj (by simp [hnd'])
            exact ih c hc_lt (H.child_mem_reach hv hv_lt (by simp [hnd]))
              c' hc'_lt hcu_unf hc'_reach u hcu j' hj' hj'_unf
          | _ => simp [hnd'] at hj_unf
  intro j hj
  obtain ⟨i, hi_r, hi_unf⟩ := hsurj j hj
  exact hsub r (H.mem_reach_self hr) root' hroot' hunf_root (H'.mem_reach_self hroot')
    i hi_r j hj hi_unf

/-- Complete mathematical specification of `compressNodes H.nodes r`: produces an acyclic,
maximally shared, garbage-free heap `H'` whose last vertex `H'.len - 1` unfolds to `H.unfold r`
and achieves minimal constructor size `compressedSize`. -/
theorem compressNodes_spec (H : Heap) {r : ℕ} (hr : r < H.len) :
    ∃ H' : Heap, H'.nodes = compressNodes H.nodes r ∧
      1 ≤ H'.len ∧ H'.len ≤ H.len ∧
      H'.unfold (H'.len - 1) = H.unfold r ∧
      H'.IsMaxShared ∧
      (∀ j < H'.len, j ∈ H'.reach (H'.len - 1)) ∧
      (∀ τ, H.HasType r τ → H'.HasType (H'.len - 1) τ) ∧
      (∀ τ, H.HasType r τ → H'.size (H'.len - 1) = (H.unfold r).compressedSize) := by
  have hinv := (hashConsStepFun_inv H hr (mem_reachNodesList_iff H hr) H.len (le_refl _)).2
  obtain ⟨hpos, hunf⟩ := hinv.root_last hr
  change 1 ≤ hinv.heap.len at hpos
  change hinv.heap.unfold (hinv.heap.len - 1) = H.unfold r at hunf
  have hroot_lt : hinv.heap.len - 1 < hinv.heap.len := by omega
  have hall_reach : ∀ j < hinv.heap.len, j ∈ hinv.heap.reach (hinv.heap.len - 1) :=
    hashCons_all_mem_reach H hinv.heap hr hroot_lt hinv.isMaxShared hunf
      (fun j hj ↦ by obtain ⟨i, _, hir, hu⟩ := hinv.surj j hj; exact ⟨i, hir, hu⟩)
  have hty : ∀ τ, H.HasType r τ → hinv.heap.HasType (hinv.heap.len - 1) τ := fun τ hτ ↦ by
    have ht := H.hasType_unfold hτ
    rw [← hunf] at ht
    exact hinv.heap.hasType_of_unfold hroot_lt ht
  refine ⟨hinv.heap, rfl, hpos, hinv.len_le, hunf, hinv.isMaxShared, hall_reach, hty,
    fun τ hτ ↦ ?_⟩
  let v' : Vtg := ⟨hinv.heap, hinv.heap.len - 1, τ, hty τ hτ⟩
  have hcomp : v'.IsCompressed := fun u₁ hu₁ u₂ hu₂ heq ↦
    hinv.isMaxShared u₁ (hinv.heap.reach_lt_len hroot_lt hu₁)
      u₂ (hinv.heap.reach_lt_len hroot_lt hu₂) heq
  have hsz := v'.size_eq_cs_of_isCompressed hcomp
  change hinv.heap.size (hinv.heap.len - 1) = (hinv.heap.unfold (hinv.heap.len - 1)).compressedSize
    at hsz
  rw [hunf] at hsz
  exact hsz

/-! ### Constructor Equations and Semantic API -/

/-- `ValTree.nodeSize` on `.unit`. -/
@[simp] theorem ValTree.nodeSize_unit : ValTree.unit.nodeSize = 1 := rfl
/-- `ValTree.nodeSize` on `.inj`. -/
@[simp] theorem ValTree.nodeSize_inj (b : Bool) (t₁ t₂ : NormTy) (c : ValTree) :
    (ValTree.inj b t₁ t₂ c).nodeSize = 1 + c.nodeSize := rfl
/-- `ValTree.nodeSize` on `.pair`. -/
@[simp] theorem ValTree.nodeSize_pair (t₁ t₂ : NormTy) (l r : ValTree) :
    (ValTree.pair t₁ t₂ l r).nodeSize = 1 + l.nodeSize + r.nodeSize := rfl
/-- `ValTree.nodeSize` on `.constr`. -/
@[simp] theorem ValTree.nodeSize_constr (P : PolyF) (c : ValTree) :
    (ValTree.constr P c).nodeSize = 1 + c.nodeSize := rfl

/-- `VNode.remapAddr` on `.unit`. -/
@[simp] theorem VNode.remapAddr_unit (f : ℕ → ℕ) : VNode.unit.remapAddr f = .unit := rfl
/-- `VNode.remapAddr` on `.inj`. -/
@[simp] theorem VNode.remapAddr_inj (f : ℕ → ℕ) (b : Bool) (t₁ t₂ : NormTy) (c : ℕ) :
    (VNode.inj b t₁ t₂ c).remapAddr f = .inj b t₁ t₂ (f c) := rfl
/-- `VNode.remapAddr` on `.pair`. -/
@[simp] theorem VNode.remapAddr_pair (f : ℕ → ℕ) (t₁ t₂ : NormTy) (c₁ c₂ : ℕ) :
    (VNode.pair t₁ t₂ c₁ c₂).remapAddr f = .pair t₁ t₂ (f c₁) (f c₂) := rfl
/-- `VNode.remapAddr` on `.constr`. -/
@[simp] theorem VNode.remapAddr_constr (f : ℕ → ℕ) (P : PolyF) (c : ℕ) :
    (VNode.constr P c).remapAddr f = .constr P (f c) := rfl

/-- `reachStepFun` when the node queue is empty. -/
theorem reachStepFun_nil (idx : ℕ) (R : List ℕ) :
    reachStepFun (idx, ([], R)) = (idx, ([], R)) := rfl
/-- `reachStepFun` on a cons queue. -/
theorem reachStepFun_cons (idx : ℕ) (nd : VNode) (rest : List VNode) (R : List ℕ) :
    reachStepFun (idx, (nd :: rest, R)) =
      let R' := if idx ∈ R then nd.children ++ R else R
      (idx - 1, (rest, R')) := by
  by_cases h : idx ∈ R <;> cases nd <;> simp [reachStepFun, h]
/-- `lookupNatMap` on empty map. -/
@[simp] theorem lookupNatMap_nil (k : ℕ) : lookupNatMap k [] = none := rfl
/-- `lookupNatMap` characterized via `List.find?`. -/
theorem lookupNatMap_eq_find? (k : ℕ) (m : List (ℕ × ℕ)) :
    lookupNatMap k m = (m.find? (fun p ↦ p.1 == k)).map Prod.snd := rfl
/-- `hashConsStepFun` on empty queue. -/
theorem hashConsStepFun_nil (reach : List ℕ) (idx : ℕ) (H' : List VNode) (M : List (ℕ × ℕ)) :
    hashConsStepFun reach ((idx, []), (H', M)) = ((idx, []), (H', M)) := rfl
/-- `hashConsStepFun` on a cons queue. -/
theorem hashConsStepFun_cons (reach : List ℕ) (idx : ℕ) (nd : VNode) (rest : List VNode)
    (out : List VNode) (remap : List (ℕ × ℕ)) :
    hashConsStepFun reach ((idx, nd :: rest), (out, remap)) =
      if idx ∈ reach then
        let nd' := nd.remapAddr (fun c ↦ (lookupNatMap c remap).getD 0)
        match findNodeIdx nd' 0 out with
        | some j => ((idx + 1, rest), (out, (idx, j) :: remap))
        | none => ((idx + 1, rest), (out ++ [nd'], (idx, out.length) :: remap))
      else ((idx + 1, rest), (out, remap)) := rfl

end Papers.arxiv_2205_10348
