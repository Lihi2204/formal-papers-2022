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

public import Papers.arxiv_2205_10348.Deserialization

/-!
# Sequential `RS₁⁻` VTG Constructor Combinators and Constructor Counting

This module builds the reusable safe-tier clocked and normal-tier closed sequential `RS₁⁻`
combinators that construct compressed `tyVtg` representations (for unit, sum injection, pair merge
with hash-consing compression, and `μ`-constructor wrapping) and count `VERT_μ` vertices in a
`tyVtg` list. These combinators power both `Serialization.lean` (Lemma `l:compress`, Corollary
`c:cs`) and `Completeness.lean` (Theorem `t:ser:RSmii`).

## Main definitions
- `Heap.mergeDisjoint`: disjoint concatenation of two acyclic heaps topped by a pair root.
- `eVtgUnitS`, `eVtgInjStepS`, `eVtgMuStepS`, `eVtgPairStepS`: clocked safe `RS₁⁻` VTG builders.
- `eVtgUnitRS1`, `eVtgInjRS1`, `eVtgMuRS1`, `eVtgPairRS1`: closed normal sequential `RS₁⁻`
  wrappers.
- `eCountMuStep`, `eCountMuRS1`: sequential `RS₁⁻` counter of `VERT_μ` vertices in a `tyVtg` list.

## Main results
- `VtgCompressedRep.heap_spec`, `vtgCompressedRep_unit`, `vtgCompressedRep_push_inj`,
  `vtgCompressedRep_push_constr`, `vtgCompressedRep_merge_pair`.
- Sequentiality, `RS₁⁻` typing, and exact `EvalVal` semantics for all VTG builders and
  `eCountMuRS1`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Pure Heap Compression & Disjoint-Merge Lemmas -/

/-- Shifting child addresses by `δ` increases `VNode.boundSize` by at most `δ`. -/
theorem VNode.boundSize_shiftAddr_le (nd : VNode) (δ : ℕ) :
    (nd.shiftAddr δ).boundSize ≤ nd.boundSize + δ := by
  cases nd <;> simp only [VNode.shiftAddr_unit, VNode.shiftAddr_inj, VNode.shiftAddr_pair,
                 VNode.shiftAddr_constr, VNode.boundSize_unit, VNode.boundSize_inj,
                 VNode.boundSize_pair, VNode.boundSize_constr] <;> omega

/-- Counting `isConstr` vertices in a garbage-free heap equals `H.size (H.len - 1)`. -/
theorem Heap.countP_isConstr_eq_size {H : Heap} (hpos : 1 ≤ H.len)
    (hall : ∀ j < H.len, j ∈ H.reach (H.len - 1)) :
    (H.nodes.countP VNode.isConstr) = H.size (H.len - 1) := by
  have hfilter : H.cVerts (H.len - 1) =
      (Finset.range H.len).filter (fun u ↦ (H.nodes[u]?.map VNode.isConstr).getD false = true) := by
    ext u
    simp only [Heap.cVerts_eq_filter, Finset.mem_filter, Finset.mem_range]
    have hisc : H.isConstr u = (H.nodes[u]?.map VNode.isConstr).getD false := by
      cases h : H.nodes[u]? <;> simp [Heap.isConstr_eq_getElem?, h]
    rw [hisc]
    constructor
    · intro ⟨hr, hc⟩; exact ⟨H.reach_lt_len (by omega) hr, hc⟩
    · intro ⟨hlt, hc⟩; exact ⟨hall u hlt, hc⟩
  have hcount : ∀ (l : List VNode),
      l.countP VNode.isConstr =
        ((Finset.range l.length).filter (fun u ↦
          (l[u]?.map VNode.isConstr).getD false = true)).card := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton xs nd ih =>
      rw [List.countP_append, List.countP_singleton, ih, List.length_append,
        List.length_singleton, Finset.range_add_one, Finset.filter_insert]
      have hcongr : (Finset.range xs.length).filter (fun u ↦
            ((xs ++ [nd])[u]?.map VNode.isConstr).getD false = true) =
          (Finset.range xs.length).filter (fun u ↦
            (xs[u]?.map VNode.isConstr).getD false = true) := by
        refine Finset.filter_congr fun u hu ↦ ?_
        rw [List.getElem?_append_left (Finset.mem_range.mp hu)]
      rw [hcongr]
      have hlast : (((xs ++ [nd])[xs.length]?).map VNode.isConstr).getD false = nd.isConstr := by
        simp
      have hnotmem : xs.length ∉ (Finset.range xs.length).filter (fun u ↦
          (xs[u]?.map VNode.isConstr).getD false = true) := by
        simp
      simp only [hlast]
      cases hc : nd.isConstr <;> simp [hnotmem]
  have hlen : H.size (H.len - 1) = (H.cVerts (H.len - 1)).card := rfl
  rw [hlen, hfilter, hcount H.nodes]

private theorem valTree_ofList_injective {α : NormTy} :
    ∀ {l₁ l₂ : List ValTree}, ValTree.ofList α l₁ = ValTree.ofList α l₂ → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ValTree.ofList] at h
  | _ :: _, [], h => by simp [ValTree.ofList] at h
  | x :: xs, y :: ys, h => by
    simp only [ValTree.ofList, ValTree.constr.injEq, ValTree.inj.injEq, ValTree.pair.injEq,
      true_and] at h
    rw [h.1, valTree_ofList_injective h.2]

/-- Every `VtgCompressedRep L v` gives an explicit maximally shared, garbage-free heap `H`
with `L = encVtgNodes H.nodes`, `H.size (H.len - 1) = v.unfold.compressedSize`, and
`H.nodes.countP VNode.isConstr = v.unfold.compressedSize`. -/
theorem VtgCompressedRep.heap_spec {L : ValTree} {v : Vtg} (hrep : VtgCompressedRep L v) :
    ∃ H : Heap, L = encVtgNodes H.nodes ∧ 1 ≤ H.len ∧
      H.unfold (H.len - 1) = v.unfold ∧ H.HasType (H.len - 1) v.ty ∧
      H.IsMaxShared ∧ (∀ j < H.len, j ∈ H.reach (H.len - 1)) ∧
      H.size (H.len - 1) = v.unfold.compressedSize ∧
      H.nodes.countP VNode.isConstr = v.unfold.compressedSize := by
  obtain ⟨v', hbisim, hcomp, hrep'⟩ := hrep
  obtain ⟨H, rfl, hpos, _, hunf, hty, hall⟩ := hrep'.heap_spec
  obtain ⟨H_tmp, φ, hEq_enc, hmap⟩ := hrep'
  have hms : H.IsMaxShared := by
    intro i hi j hj heq
    have hnodes_eq : H.nodes = H_tmp.nodes :=
      List.reverse_injective (List.map_injective_iff.mpr encVNode_injective
        (valTree_ofList_injective hEq_enc))
    have hH_eq : H = H_tmp := by cases H; cases H_tmp; simp only at hnodes_eq; subst hnodes_eq; rfl
    subst hH_eq
    let ui := φ.symm ⟨i, hi⟩
    let uj := φ.symm ⟨j, hj⟩
    have hui := vtgRepresents_unfold_eq φ hmap ui.1 ui.2
    have huj := vtgRepresents_unfold_eq φ hmap uj.1 uj.2
    have hφi : (φ ⟨ui.1, ui.2⟩).1 = i := congrArg Fin.val (Equiv.apply_symm_apply φ ⟨i, hi⟩)
    have hφj : (φ ⟨uj.1, uj.2⟩).1 = j := congrArg Fin.val (Equiv.apply_symm_apply φ ⟨j, hj⟩)
    rw [hφi] at hui; rw [hφj] at huj
    have hv_eq : v'.heap.unfold ui.1 = v'.heap.unfold uj.1 := by rw [← hui, ← huj, heq]
    have hsub := hcomp ui.1 ui.2 uj.1 uj.2 hv_eq
    have hφ_eq : φ ui = φ uj := congrArg φ (Subtype.ext hsub)
    simp only [ui, uj, Equiv.apply_symm_apply] at hφ_eq
    exact congrArg Fin.val hφ_eq
  have hunf_v : H.unfold (H.len - 1) = v.unfold := by rw [hunf, hbisim.2]
  have hty_v : H.HasType (H.len - 1) v.ty := by rw [hbisim.1]; exact hty
  have hcs : H.size (H.len - 1) = v.unfold.compressedSize := by
    have hcomp_H : (⟨H, H.len - 1, v.ty, hty_v⟩ : Vtg).IsCompressed :=
      fun u₁ hu₁ u₂ hu₂ heq ↦ hms u₁ (H.reach_lt_len (by change H.len - 1 < H.len; omega) hu₁)
        u₂ (H.reach_lt_len (by change H.len - 1 < H.len; omega) hu₂) heq
    have h1 := Vtg.size_eq_cs_of_isCompressed (v := ⟨H, H.len - 1, v.ty, hty_v⟩) hcomp_H
    have h2 : (⟨H, H.len - 1, v.ty, hty_v⟩ : Vtg).cs = v.unfold.compressedSize := by
      simp [Vtg.cs_eq_compressedSize, Vtg.unfold_eq_heap_unfold, hunf_v]
    simpa [Vtg.size_eq_heap_size, h2] using h1
  have hcnt : H.nodes.countP VNode.isConstr = v.unfold.compressedSize := by
    rw [H.countP_isConstr_eq_size hpos hall, hcs]
  exact ⟨H, rfl, hpos, hunf_v, hty_v, hms, hall, hcs, hcnt⟩

/-- Single-node heap `[.unit]` represents any unit VTG in compressed form. -/
theorem vtgCompressedRep_unit {v : Vtg} (hv : v.ty = .unit) :
    VtgCompressedRep (encVtgNodes [.unit]) v := by
  let H : Heap := ⟨[.unit], fun i hi c hc ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp at hc⟩
  have hty : H.HasType 0 .unit := by rw [H.hasType_eq (by simp [Heap.len_eq_length, H])]; rfl
  let v' : Vtg := ⟨H, 0, .unit, hty⟩
  have hunf_v : v.unfold = .unit := by
    have ht : v.unfold.HasType .unit := hv ▸ v.heap.hasType_unfold v.well_typed
    generalize hx : v.unfold = x at ht ⊢
    cases ht; rfl
  have hunf_v' : v'.unfold = .unit := by
    change H.unfold 0 = .unit
    rw [H.unfold_eq (by simp [Heap.len_eq_length, H])]; rfl
  have hbisim : v.Bisim v' := ⟨hv, by rw [hunf_v, hunf_v']⟩
  have hcomp : v'.IsCompressed := fun u₁ hu₁ u₂ hu₂ _ ↦ by
    have h1 := H.reach_lt_len (by simp [Heap.len_eq_length, H]) (show u₁ ∈ H.reach 0 from hu₁)
    have h2 := H.reach_lt_len (by simp [Heap.len_eq_length, H]) (show u₂ ∈ H.reach 0 from hu₂)
    simp only [Heap.len_eq_length, H, List.length_singleton] at h1 h2; omega
  have hrep : VtgRepresents (encVtgNodes [.unit]) v' :=
    vtgRepresents_self_of_all_reach H .unit (by simp [Heap.len_eq_length, H]) hty (fun j hj ↦ by
      have hj0 : j = 0 := by simp [Heap.len_eq_length, H] at hj; omega
      subst hj0; exact H.mem_reach_self (by simp [Heap.len_eq_length, H]))
  exact ⟨v', hbisim, hcomp, hrep⟩

/-- Pushing a fresh unary root node (`inj` or `constr`) referencing `H.len - 1` onto a maximally
shared, garbage-free heap `H` preserves maximal sharing and garbage-freeness. -/
private theorem push_root_compressed {H : Heap} (hpos : 1 ≤ H.len) (hms : H.IsMaxShared)
    (hall : ∀ j < H.len, j ∈ H.reach (H.len - 1))
    {nd : VNode} (hch : nd.children = [H.len - 1])
    (hch_lt : ∀ c ∈ nd.children, c < H.len)
    (hsz_gt : ∀ u < H.len, (H.unfold u).nodeSize < ((H.push nd hch_lt).unfold H.len).nodeSize)
    {τ : NormTy} (hty : (H.push nd hch_lt).HasType H.len τ) :
    let H' := H.push nd hch_lt
    H'.IsMaxShared ∧ (∀ j < H'.len, j ∈ H'.reach (H'.len - 1)) ∧
    VtgCompressedRep (encVtgNodes H'.nodes)
      ⟨H', H'.len - 1, τ, by simpa [H', Heap.len_push] using hty⟩ := by
  intro H'
  have hp : H.Prefix H' := H.prefix_push nd hch_lt
  have hlen' : H'.len = H.len + 1 := H.len_push nd hch_lt
  have hms' : H'.IsMaxShared := by
    intro i hi j hj heq
    rw [hlen'] at hi hj
    by_cases hiH : i < H.len <;> by_cases hjH : j < H.len
    · rw [H.unfold_prefix_eq hp hiH, H.unfold_prefix_eq hp hjH] at heq
      exact hms i hiH j hjH heq
    · have hj_eq : j = H.len := by omega
      subst hj_eq
      rw [H.unfold_prefix_eq hp hiH] at heq
      have hlt := hsz_gt i hiH
      change (H.unfold i).nodeSize < (H'.unfold H.len).nodeSize at hlt
      rw [heq] at hlt; omega
    · have hi_eq : i = H.len := by omega
      subst hi_eq
      rw [H.unfold_prefix_eq hp hjH] at heq
      have hlt := hsz_gt j hjH
      change (H.unfold j).nodeSize < (H'.unfold H.len).nodeSize at hlt
      rw [← heq] at hlt; omega
    · omega
  have hall' : ∀ j < H'.len, j ∈ H'.reach (H'.len - 1) := by
    intro j hj
    have htop : H'.len - 1 = H.len := by omega
    rw [htop]
    by_cases hjH : j < H.len
    · have hchild_in : H.len - 1 ∈ H'.reach H.len := by
        have htop_lt : H.len < H'.len := H.lt_len_push nd hch_lt
        exact H'.child_mem_reach (H'.mem_reach_self htop_lt) htop_lt
          (by rw [Heap.getElem_push_self, hch]; simp)
      have hj_in : j ∈ H'.reach (H.len - 1) := by
        rw [H.reach_prefix_eq hp (by omega)]; exact hall j hjH
      exact H'.reach_trans hchild_in hj_in
    · have hj_eq : j = H.len := by omega
      subst hj_eq; exact H'.mem_reach_self (H.lt_len_push nd hch_lt)
  have hty' : H'.HasType (H'.len - 1) τ := by simpa [H', Heap.len_push] using hty
  let v' : Vtg := ⟨H', H'.len - 1, τ, hty'⟩
  have hcomp : v'.IsCompressed := fun u₁ hu₁ u₂ hu₂ heq ↦
    hms' u₁ (H'.reach_lt_len (by change H'.len - 1 < H'.len; omega) hu₁)
      u₂ (H'.reach_lt_len (by change H'.len - 1 < H'.len; omega) hu₂) heq
  have hrep : VtgRepresents (encVtgNodes H'.nodes) v' :=
    vtgRepresents_self_of_all_reach H' τ (by omega) hty' hall'
  exact ⟨hms', hall', ⟨v', ⟨rfl, rfl⟩, hcomp, hrep⟩⟩

/-- Pushing `VNode.inj b γ₁ γ₂ (H.len - 1)` onto a compressed representation `H` of `v` gives a
compressed representation of any VTG unfolding to `.inj b γ₁ γ₂ v.unfold`. -/
theorem vtgCompressedRep_push_inj {H : Heap} {b : Bool} {γ₁ γ₂ : NormTy} {w : Vtg}
    (hpos : 1 ≤ H.len) (hms : H.IsMaxShared) (hall : ∀ j < H.len, j ∈ H.reach (H.len - 1))
    (hty_c : H.HasType (H.len - 1) (if b then γ₁ else γ₂))
    (hw_ty : w.ty = .sum γ₁ γ₂)
    (hw_unf : w.unfold = .inj b γ₁ γ₂ (H.unfold (H.len - 1))) :
    VtgCompressedRep (encVtgNodes (H.nodes ++ [.inj b γ₁ γ₂ (H.len - 1)])) w := by
  let nd := VNode.inj b γ₁ γ₂ (H.len - 1)
  have hch : nd.children = [H.len - 1] := rfl
  have hch_lt : ∀ c ∈ nd.children, c < H.len := fun c hc ↦ by
    rw [hch, List.mem_singleton] at hc; omega
  let H' := H.push nd hch_lt
  have hp : H.Prefix H' := H.prefix_push nd hch_lt
  have hunf_c : H'.unfold (H.len - 1) = H.unfold (H.len - 1) :=
    H.unfold_prefix_eq hp (by omega : H.len - 1 < H.len)
  have hunf_top : H'.unfold H.len = .inj b γ₁ γ₂ (H.unfold (H.len - 1)) := by
    rw [H'.unfold_eq (H.lt_len_push nd hch_lt), Heap.getElem_push_self]
    simp only [nd, hunf_c]
  have hsz_gt : ∀ u < H.len, (H.unfold u).nodeSize < (H'.unfold H.len).nodeSize := by
    intro u hu
    rw [hunf_top]; simp only [ValTree.nodeSize_inj]
    by_cases hueq : u = H.len - 1
    · subst hueq; omega
    · have hlt := H.unfold_nodeSize_lt_of_mem_reach_ne (by omega) (hall u hu) hueq
      omega
  have hty_top : H'.HasType H.len (.sum γ₁ γ₂) := by
    rw [H'.hasType_eq (H.lt_len_push nd hch_lt), Heap.getElem_push_self]
    exact ⟨rfl, hty_c.mono hp⟩
  obtain ⟨_, _, v', hbisim', hcomp', hrep'⟩ :=
    push_root_compressed hpos hms hall hch hch_lt hsz_gt hty_top
  refine ⟨v', ⟨hw_ty.trans hbisim'.1, ?_⟩, hcomp', hrep'⟩
  have hlen' : H'.len - 1 = H.len := by simp [H', Heap.len_push]
  have hv'_unf : v'.unfold = H'.unfold (H'.len - 1) := hbisim'.2.symm
  rw [hv'_unf, hlen', hunf_top, hw_unf]

/-- Pushing `VNode.constr P (H.len - 1)` onto a compressed representation `H` of `v` gives a
compressed representation of any VTG unfolding to `.constr P v.unfold`. -/
theorem vtgCompressedRep_push_constr {H : Heap} {P : PolyF} {w : Vtg}
    (hpos : 1 ≤ H.len) (hms : H.IsMaxShared) (hall : ∀ j < H.len, j ∈ H.reach (H.len - 1))
    (hty_c : H.HasType (H.len - 1) (P.applyNorm (.mu P)))
    (hw_ty : w.ty = .mu P)
    (hw_unf : w.unfold = .constr P (H.unfold (H.len - 1))) :
    VtgCompressedRep (encVtgNodes (H.nodes ++ [.constr P (H.len - 1)])) w := by
  let nd := VNode.constr P (H.len - 1)
  have hch : nd.children = [H.len - 1] := rfl
  have hch_lt : ∀ c ∈ nd.children, c < H.len := fun c hc ↦ by
    rw [hch, List.mem_singleton] at hc; omega
  let H' := H.push nd hch_lt
  have hp : H.Prefix H' := H.prefix_push nd hch_lt
  have hunf_c : H'.unfold (H.len - 1) = H.unfold (H.len - 1) :=
    H.unfold_prefix_eq hp (by omega : H.len - 1 < H.len)
  have hunf_top : H'.unfold H.len = .constr P (H.unfold (H.len - 1)) := by
    rw [H'.unfold_eq (H.lt_len_push nd hch_lt), Heap.getElem_push_self]
    simp only [nd, hunf_c]
  have hsz_gt : ∀ u < H.len, (H.unfold u).nodeSize < (H'.unfold H.len).nodeSize := by
    intro u hu
    rw [hunf_top]; simp only [
                     ValTree.nodeSize_constr]
    by_cases hueq : u = H.len - 1
    · subst hueq; omega
    · have hlt := H.unfold_nodeSize_lt_of_mem_reach_ne (by omega) (hall u hu) hueq
      omega
  have hty_top : H'.HasType H.len (.mu P) := by
    rw [H'.hasType_eq (H.lt_len_push nd hch_lt), Heap.getElem_push_self]
    exact ⟨rfl, hty_c.mono hp⟩
  obtain ⟨_, _, v', hbisim', hcomp', hrep'⟩ :=
    push_root_compressed hpos hms hall hch hch_lt hsz_gt hty_top
  refine ⟨v', ⟨hw_ty.trans hbisim'.1, ?_⟩, hcomp', hrep'⟩
  have hlen' : H'.len - 1 = H.len := by simp [H', Heap.len_push]
  have hv'_unf : v'.unfold = H'.unfold (H'.len - 1) := hbisim'.2.symm
  rw [hv'_unf, hlen', hunf_top, hw_unf]

/-- Disjoint union of two acyclic heaps `H₁`, `H₂` topped by a `.pair γ₁ γ₂` root vertex at
index `H₁.len + H₂.len`. -/
@[expose] def Heap.mergeDisjoint (H₁ H₂ : Heap) (γ₁ γ₂ : NormTy)
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len) : Heap where
  nodes := H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len) ++
    [.pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1)]
  acyclic := by
    intro i hi c hc
    have hlen12 : (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length = H₁.len + H₂.len := by
      simp [Heap.len_eq_length]
    by_cases hi1 : i < H₁.len
    · have hi12 : i < (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length := by omega
      rw [List.getElem_append_left hi12, List.getElem_append_left hi1] at hc
      exact H₁.acyclic i hi1 c hc
    · by_cases hi2 : i < H₁.len + H₂.len
      · have hi12 : i < (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length := by omega
        rw [List.getElem_append_left hi12, List.getElem_append_right (Nat.le_of_not_lt hi1)] at hc
        have hj : i - H₁.len < H₂.len := by omega
        rw [List.getElem_map] at hc
        have hc_ex : ∃ c₀ ∈ (H₂.nodes[i - H₁.len]'hj).children, c = c₀ + H₁.len := by
          cases hnd : H₂.nodes[i - H₁.len]'hj <;>
            simp only [hnd, VNode.shiftAddr_unit, VNode.shiftAddr_inj, VNode.shiftAddr_pair,
              VNode.shiftAddr_constr, VNode.children_unit, VNode.children_inj,
              VNode.children_pair, VNode.children_constr, List.mem_cons, List.not_mem_nil,
              or_false] at hc
          · exact ⟨_, by simp, hc⟩
          · rcases hc with rfl | rfl
            · exact ⟨_, by simp, rfl⟩
            · exact ⟨_, by simp, rfl⟩
          · exact ⟨_, by simp, hc⟩
        obtain ⟨c₀, hc₀, rfl⟩ := hc_ex
        have hlt := H₂.acyclic (i - H₁.len) hj c₀ hc₀
        omega
      · have hi_eq : i = H₁.len + H₂.len := by
          simp only [List.length_append, List.length_map, List.length_singleton] at hi
          simp only [Heap.len_eq_length] at hi1 hi2 ⊢; omega
        have hi_ge : (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length ≤ i := by omega
        rw [List.getElem_append_right hi_ge] at hc
        have hzero : i - (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length = 0 := by omega
        simp only [hzero, List.getElem_cons_zero,
          VNode.children_pair, List.mem_cons, List.not_mem_nil,
            or_false] at hc
        rcases hc with rfl | rfl <;> omega

/-- Length of `Heap.mergeDisjoint`. -/
@[simp] theorem Heap.len_mergeDisjoint (H₁ H₂ : Heap) (γ₁ γ₂ : NormTy)
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len) :
    (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).len = H₁.len + H₂.len + 1 := by
  simp only [Heap.mergeDisjoint, Heap.len_eq_length, List.length_append, List.length_map,
    List.length_singleton]

/-- Unfolding at indices `< H₁.len` in `Heap.mergeDisjoint` agrees with `H₁`. -/
theorem Heap.unfold_mergeDisjoint_left (H₁ H₂ : Heap) (γ₁ γ₂ : NormTy)
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len) :
    ∀ i < H₁.len, (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).unfold i = H₁.unfold i := by
  have hp : H₁.Prefix (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂) :=
    ⟨H₂.nodes.map (VNode.shiftAddr H₁.len) ++ [.pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1)],
      by simp [Heap.mergeDisjoint, List.append_assoc]⟩
  exact fun i hi ↦ H₁.unfold_prefix_eq hp hi

/-- Unfolding at shifted indices `H₁.len + j` (`j < H₂.len`) in `Heap.mergeDisjoint` agrees with
`H₂.unfold j`. -/
theorem Heap.unfold_mergeDisjoint_right (H₁ H₂ : Heap) (γ₁ γ₂ : NormTy)
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len) :
    ∀ j < H₂.len, (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).unfold (H₁.len + j) = H₂.unfold j := by
  let Hm := Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hlt : H₁.len + j < Hm.len := by simp [Hm]; omega
    have h12 : H₁.len + j < (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length := by
      simp [Heap.len_eq_length]; omega
    have hget : Hm.nodes[H₁.len + j]'hlt = (H₂.nodes[j]'hj).shiftAddr H₁.len := by
      simp only [Hm, Heap.mergeDisjoint]
      rw [List.getElem_append_left h12, List.getElem_append_right (Nat.le_add_right H₁.len j)]
      have hsub : H₁.len + j - H₁.nodes.length = j := by simp [Heap.len_eq_length]
      simp [hsub]
    rw [Hm.unfold_eq hlt, H₂.unfold_eq hj, hget]
    cases hnd : H₂.nodes[j]'hj with
    | unit => simp
    | inj b t₁ t₂ c =>
      have hc : c < j := H₂.acyclic j hj c (by simp [hnd])
      simp only [VNode.shiftAddr_inj,
        Nat.add_comm c H₁.len]
      rw [ih c hc (Nat.lt_trans hc hj)]
    | pair t₁ t₂ c₁ c₂ =>
      have hc₁ : c₁ < j := H₂.acyclic j hj c₁ (by simp [hnd])
      have hc₂ : c₂ < j := H₂.acyclic j hj c₂ (by simp [hnd])
      simp only [VNode.shiftAddr_pair,
        Nat.add_comm c₁ H₁.len, Nat.add_comm c₂ H₁.len]
      rw [ih c₁ hc₁ (Nat.lt_trans hc₁ hj), ih c₂ hc₂ (Nat.lt_trans hc₂ hj)]
    | constr P c =>
      have hc : c < j := H₂.acyclic j hj c (by simp [hnd])
      simp only [
        VNode.shiftAddr_constr, Nat.add_comm c H₁.len]
      rw [ih c hc (Nat.lt_trans hc hj)]

/-- Root unfolding and typing of `Heap.mergeDisjoint`. -/
theorem Heap.unfold_mergeDisjoint_root (H₁ H₂ : Heap) (γ₁ γ₂ : NormTy)
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len) :
    (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).unfold (H₁.len + H₂.len) =
      .pair γ₁ γ₂ (H₁.unfold (H₁.len - 1)) (H₂.unfold (H₂.len - 1)) := by
  let Hm := Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂
  have hlt : H₁.len + H₂.len < Hm.len := by simp [Hm]
  have hget : Hm.nodes[H₁.len + H₂.len]'hlt = .pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1) := by
    simp only [Hm, Heap.mergeDisjoint]
    have hlen12 : (H₁.nodes ++ H₂.nodes.map (VNode.shiftAddr H₁.len)).length = H₁.len + H₂.len := by
      simp [Heap.len_eq_length]
    rw [List.getElem_append_right (by omega)]
    simp [hlen12]
  rw [Hm.unfold_eq hlt, hget]
  dsimp only
  rw [Heap.unfold_mergeDisjoint_left H₁ H₂ γ₁ γ₂ h₁ h₂ (H₁.len - 1) (by omega)]
  have hidx : H₁.len + H₂.len - 1 = H₁.len + (H₂.len - 1) := by omega
  rw [hidx, Heap.unfold_mergeDisjoint_right H₁ H₂ γ₁ γ₂ h₁ h₂ (H₂.len - 1) (by omega)]

/-- Compressing `Heap.mergeDisjoint H₁ H₂ γ₁ γ₂` yields a `VtgCompressedRep` of any pair VTG
unfolding to `.pair γ₁ γ₂ (H₁.unfold (H₁.len - 1)) (H₂.unfold (H₂.len - 1))`. -/
theorem vtgCompressedRep_merge_pair {H₁ H₂ : Heap} {γ₁ γ₂ : NormTy} {w : Vtg}
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len)
    (ht₁ : H₁.HasType (H₁.len - 1) γ₁) (ht₂ : H₂.HasType (H₂.len - 1) γ₂)
    (hw_ty : w.ty = .prod γ₁ γ₂)
    (hw_unf : w.unfold = .pair γ₁ γ₂ (H₁.unfold (H₁.len - 1)) (H₂.unfold (H₂.len - 1))) :
    VtgCompressedRep
      (encVtgNodes (compressNodes (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).nodes (H₁.len + H₂.len)))
      w := by
  let Hm := Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂
  have hroot_lt : H₁.len + H₂.len < Hm.len := by simp [Hm]
  have hunf_m := Heap.unfold_mergeDisjoint_root H₁ H₂ γ₁ γ₂ h₁ h₂
  have hty_m : Hm.HasType (H₁.len + H₂.len) (.prod γ₁ γ₂) :=
    Hm.hasType_of_unfold hroot_lt
      (by rw [hunf_m]; exact .pair (H₁.hasType_unfold ht₁) (H₂.hasType_unfold ht₂))
  let wm : Vtg := ⟨Hm, H₁.len + H₂.len, .prod γ₁ γ₂, hty_m⟩
  obtain ⟨v', hbisim', hcomp', hrep'⟩ := vtgCompressedRep_of_compressNodes wm
  refine ⟨v', ⟨hw_ty.trans hbisim'.1, ?_⟩, hcomp', hrep'⟩
  rw [← hbisim'.2]
  exact hw_unf.trans hunf_m.symm

/-! ### Safe Clocked `RS₁⁻` VTG Constructor Combinators -/

/-- Closed safe `RS₁⁻` unit VTG `[\VERT_{()}] : safeTy tyVtg`. -/
@[expose] def eVtgUnitS : Expr :=
  eConsS tyVertex eVertUnitS (eNilS tyVertex)

/-- `eVtgUnitS` has sequential folds after erasure. -/
theorem seq_eVtgUnitS : eVtgUnitS.eraseRS1.allFoldsSequential = true :=
  seq_eConsS tyVertex seq_eVertUnitS (seq_eNilS tyVertex)

/-- Typing of `eVtgUnitS`. -/
theorem hasTypeRS1_eVtgUnitS (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgUnitS (.ground (safeTy tyVtg)) :=
  hasTypeRS1_eConsS isInhabited_tyVertex (hasTypeRS1_eVertUnitS Γ)
    (hasTypeRS1_eNilS isInhabited_tyVertex Γ)

/-- Semantics of `eVtgUnitS`. -/
theorem evalVal_eVtgUnitS (ρ : ValEnv) :
    EvalVal eVtgUnitS ρ (encVtgNodes [.unit]) :=
  evalVal_eConsS (hasType_encVNode .unit) (fun _ h ↦ nomatch h)
    (evalVal_eVertUnitS ρ) (evalVal_eNilS tyVertex ρ)

/-- Clocked safe `RS₁⁻` injection wrapper
`eVtgInjStepS b γ₁ γ₂ : tyNat × safe(tyVtg) → safe(tyVtg)` prepending `VERT_{ι_j}(⌈γ₁+γ₂⌉, len-1)`.
-/
@[expose] def eVtgInjStepS (b : Bool) (γ₁ γ₂ : NormTy) : Expr :=
  let sE := eStringLitS (NormTy.sum γ₁ γ₂).encodeBits
  let rE := Expr.app ePredS (.app (eLenS tyVertex) (.var 0))
  let vE := if b then eVertInj1S sE rE else eVertInj2S sE rE
  .lam 0 (eConsS tyVertex vE (.proj false (.var 0)))

/-- `eVtgInjStepS` has sequential folds after erasure. -/
theorem seq_eVtgInjStepS (b : Bool) (γ₁ γ₂ : NormTy) :
    (eVtgInjStepS b γ₁ γ₂).eraseRS1.allFoldsSequential = true := by
  cases b <;> simp [eVtgInjStepS, seq_eStringLitS,
    seq_ePredS,
                seq_eLenS]

/-- Typing of `eVtgInjStepS`. -/
theorem hasTypeRS1_eVtgInjStepS (b : Bool) (γ₁ γ₂ : NormTy) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgInjStepS b γ₁ γ₂)
      (.arrow (.prod (.normMu polyNat) (safeTy tyVtg)) (safeTy tyVtg)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy tyVtg)).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy tyVtg))
  change HasTypeRS1 Γ₀ _ _
  have hv0 : HasTypeRS1 Γ₀ (.var 0) (.ground (.prod (.normMu polyNat) (safeTy tyVtg))) :=
    .var (by simp [Γ₀]) hDom
  have hr : HasTypeRS1 Γ₀ (.app ePredS (.app (eLenS tyVertex) (.var 0)))
      (.ground (safeTy tyNat)) :=
    .app (hasTypeRS1_ePredS Γ₀) (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₀) hv0)
  have hvert : HasTypeRS1 Γ₀ (if b then eVertInj1S (eStringLitS (NormTy.sum γ₁ γ₂).encodeBits)
      (.app ePredS (.app (eLenS tyVertex) (.var 0)))
      else eVertInj2S (eStringLitS (NormTy.sum γ₁ γ₂).encodeBits)
        (.app ePredS (.app (eLenS tyVertex) (.var 0)))) (.ground (safeTy tyVertex)) := by
    cases b
    · exact hasTypeRS1_eVertInj2S (hasTypeRS1_eStringLitS Γ₀ _) hr
    · exact hasTypeRS1_eVertInj1S (hasTypeRS1_eStringLitS Γ₀ _) hr
  exact hasTypeRS1_eConsS isInhabited_tyVertex hvert (.proj (b := false) hv0)

/-- Exact `EvalVal` semantics of `eVtgInjStepS` whenever `nodes.length ≤ clock` and
`1 ≤ nodes.length`. -/
theorem evalVal_eVtgInjStepS (b : Bool) (γ₁ γ₂ : NormTy) {e : Expr} {ρ : ValEnv}
    {clock : ℕ} {nodes : List VNode} (hlen : nodes.length ≤ clock)
    (he : EvalVal e ρ (.pair tyNat tyVtg (ValTree.ofNat clock) (encVtgNodes nodes))) :
    EvalVal (.app (eVtgInjStepS b γ₁ γ₂) e) ρ
      (encVtgNodes (nodes ++ [.inj b γ₁ γ₂ (nodes.length - 1)])) := by
  refine .app he ?_
  let arg0 := ValTree.pair tyNat tyVtg (ValTree.ofNat clock) (encVtgNodes nodes)
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hlen_ev : EvalVal (.app (eLenS tyVertex) (.var 0)) ρ0 (ValTree.ofNat nodes.length) := by
    have h1 := evalVal_eLenS (α := tyVertex) (vs := nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simpa using hlen) hv0
    simpa using h1
  have hr_ev : EvalVal (.app ePredS (.app (eLenS tyVertex) (.var 0))) ρ0
      (ValTree.ofNat (nodes.length - 1)) := evalVal_ePredS hlen_ev
  have hv_ev : EvalVal (if b then eVertInj1S (eStringLitS (NormTy.sum γ₁ γ₂).encodeBits)
      (.app ePredS (.app (eLenS tyVertex) (.var 0)))
      else eVertInj2S (eStringLitS (NormTy.sum γ₁ γ₂).encodeBits)
        (.app ePredS (.app (eLenS tyVertex) (.var 0))))
      ρ0 (encVNode (.inj b γ₁ γ₂ (nodes.length - 1))) := by
    cases b
    · exact evalVal_eVertInj2S (evalVal_eStringLitS ρ0 _) hr_ev
    · exact evalVal_eVertInj1S (evalVal_eStringLitS ρ0 _) hr_ev
  have hcons := evalVal_eConsS (hasType_encVNode (.inj b γ₁ γ₂ (nodes.length - 1)))
    (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
    hv_ev (evalVal_proj_false hv0)
  simpa [encVtgNodes_eq_ofList] using hcons

/-- Clocked safe `RS₁⁻` `μ`-constructor wrapper
`eVtgMuStepS P : tyNat × safe(tyVtg) → safe(tyVtg)` prepending `VERT_μ(⌈μP⌉, len-1)`. -/
@[expose] def eVtgMuStepS (P : PolyF) : Expr :=
  let sE := eStringLitS (NormTy.mu P).encodeBits
  let rE := Expr.app ePredS (.app (eLenS tyVertex) (.var 0))
  .lam 0 (eConsS tyVertex (eVertMuS sE rE) (.proj false (.var 0)))

/-- `eVtgMuStepS` has sequential folds after erasure. -/
theorem seq_eVtgMuStepS (P : PolyF) : (eVtgMuStepS P).eraseRS1.allFoldsSequential = true := by
  simp [eVtgMuStepS, seq_eStringLitS, seq_ePredS, seq_eLenS]

/-- Typing of `eVtgMuStepS`. -/
theorem hasTypeRS1_eVtgMuStepS (P : PolyF) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgMuStepS P)
      (.arrow (.prod (.normMu polyNat) (safeTy tyVtg)) (safeTy tyVtg)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy tyVtg)).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy tyVtg))
  change HasTypeRS1 Γ₀ _ _
  have hv0 : HasTypeRS1 Γ₀ (.var 0) (.ground (.prod (.normMu polyNat) (safeTy tyVtg))) :=
    .var (by simp [Γ₀]) hDom
  have hr : HasTypeRS1 Γ₀ (.app ePredS (.app (eLenS tyVertex) (.var 0)))
      (.ground (safeTy tyNat)) :=
    .app (hasTypeRS1_ePredS Γ₀) (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₀) hv0)
  exact hasTypeRS1_eConsS isInhabited_tyVertex
    (hasTypeRS1_eVertMuS (hasTypeRS1_eStringLitS Γ₀ _) hr) (.proj (b := false) hv0)

/-- Exact `EvalVal` semantics of `eVtgMuStepS` whenever `nodes.length ≤ clock`. -/
theorem evalVal_eVtgMuStepS (P : PolyF) {e : Expr} {ρ : ValEnv}
    {clock : ℕ} {nodes : List VNode} (hlen : nodes.length ≤ clock)
    (he : EvalVal e ρ (.pair tyNat tyVtg (ValTree.ofNat clock) (encVtgNodes nodes))) :
    EvalVal (.app (eVtgMuStepS P) e) ρ
      (encVtgNodes (nodes ++ [.constr P (nodes.length - 1)])) := by
  refine .app he ?_
  let arg0 := ValTree.pair tyNat tyVtg (ValTree.ofNat clock) (encVtgNodes nodes)
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hlen_ev : EvalVal (.app (eLenS tyVertex) (.var 0)) ρ0 (ValTree.ofNat nodes.length) := by
    have h1 := evalVal_eLenS (α := tyVertex) (vs := nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simpa using hlen) hv0
    simpa using h1
  have hr_ev : EvalVal (.app ePredS (.app (eLenS tyVertex) (.var 0))) ρ0
      (ValTree.ofNat (nodes.length - 1)) := evalVal_ePredS hlen_ev
  have hv_ev : EvalVal (eVertMuS (eStringLitS (NormTy.mu P).encodeBits)
      (.app ePredS (.app (eLenS tyVertex) (.var 0)))) ρ0
      (encVNode (.constr P (nodes.length - 1))) :=
    evalVal_eVertMuS (evalVal_eStringLitS ρ0 _) hr_ev
  have hcons := evalVal_eConsS (hasType_encVNode (.constr P (nodes.length - 1)))
    (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
    hv_ev (evalVal_proj_false hv0)
  simpa [encVtgNodes_eq_ofList] using hcons

/-- Clocked safe `RS₁⁻` pair-merge + compression combinator
`eVtgPairStepS γ₁ γ₂ : tyNat × safe(tyVtg × tyVtg) → safe(tyVtg)`. -/
@[expose] def eVtgPairStepS (γ₁ γ₂ : NormTy) : Expr :=
  let bE := Expr.proj true (.var 0)
  let l1E := Expr.proj true (.proj false (.var 0))
  let l2E := Expr.proj false (.proj false (.var 0))
  let n1E := Expr.app (eLenS tyVertex) (.pair bE l1E)
  let n2E := Expr.app (eLenS tyVertex) (.pair bE l2E)
  let n12E := Expr.app eAddNatS (.pair bE (.pair (.var 10) (.var 11)))
  let l2sh := Expr.app eVtgShiftS (.pair bE (.pair (.var 10) l2E))
  let l12 := Expr.app (eAppendS tyVertex) (.pair bE (.pair l2sh l1E))
  let rootV := eVertPairS (eStringLitS (NormTy.prod γ₁ γ₂).encodeBits)
    (.app ePredS (.var 10)) (.app ePredS (.var 12))
  let lraw := eConsS tyVertex rootV l12
  .lam 0 (.app (.lam 10 (.app (.lam 11 (.app (.lam 12
    (.app eVtgCompressS (.pair bE (.pair lraw (.var 12))))) n12E)) n2E)) n1E)

/-- `eVtgPairStepS` has sequential folds after erasure. -/
theorem seq_eVtgPairStepS (γ₁ γ₂ : NormTy) :
    (eVtgPairStepS γ₁ γ₂).eraseRS1.allFoldsSequential = true := by
  simp [eVtgPairStepS, seq_eVtgCompressS, seq_eStringLitS, seq_ePredS,
    seq_eAppendS, seq_eVtgShiftS, seq_eAddNatS, seq_eLenS]

/-- Typing of `eVtgPairStepS`. -/
theorem hasTypeRS1_eVtgPairStepS (γ₁ γ₂ : NormTy) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgPairStepS γ₁ γ₂)
      (.arrow (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg))) (safeTy tyVtg)) := by
  have hDom : (RTy.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg))).isInhabited = true := by
    simp [show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
  refine .lam hDom ?_
  let Γ₀ := Γ.extend 0 (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg)))
  change HasTypeRS1 Γ₀ _ _
  have hb0 : ∀ Γ', Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg))) →
      HasTypeRS1 Γ' (.proj true (.var 0)) (.ground (.normMu polyNat)) :=
    fun _ h0 ↦ .proj (b := true) (.var h0 hDom)
  have hl1 : ∀ Γ', Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg))) →
      HasTypeRS1 Γ' (.proj true (.proj false (.var 0))) (.ground (safeTy tyVtg)) :=
    fun _ h0 ↦ .proj (b := true) (.proj (b := false)
      (.var (γ := .prod (.normMu polyNat) (.prod (safeTy tyVtg) (safeTy tyVtg)))
        (by simpa [safeTy_prod] using h0) (by simp [
          show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat])))
  have hl2 : ∀ Γ', Γ'.lookup 0 = some (.prod (.normMu polyNat) (safeTy (.prod tyVtg tyVtg))) →
      HasTypeRS1 Γ' (.proj false (.proj false (.var 0))) (.ground (safeTy tyVtg)) :=
    fun _ h0 ↦ .proj (b := false) (.proj (b := false)
      (.var (γ := .prod (.normMu polyNat) (.prod (safeTy tyVtg) (safeTy tyVtg)))
        (by simpa [safeTy_prod] using h0) (by simp [
          show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat])))
  refine .app (.lam (by simp) ?_) (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ₀)
    (.pair (hb0 Γ₀ (by simp [Γ₀])) (hl1 Γ₀ (by simp [Γ₀]))))
  let Γ10 := Γ₀.extend 10 (safeTy tyNat)
  change HasTypeRS1 Γ10 _ _
  refine .app (.lam (by simp) ?_) (.app (hasTypeRS1_eLenS isInhabited_tyVertex Γ10)
    (.pair (hb0 Γ10 (by simp [Γ10, Γ₀])) (hl2 Γ10 (by simp [Γ10, Γ₀]))))
  let Γ11 := Γ10.extend 11 (safeTy tyNat)
  change HasTypeRS1 Γ11 _ _
  refine .app (.lam (by simp) ?_) (.app (hasTypeRS1_eAddNatS Γ11)
    (.pair (hb0 Γ11 (by simp [Γ11, Γ10, Γ₀]))
      (.pair (.var (by simp [Γ11, Γ10]) (by simp)) (.var (by simp [Γ11]) (by simp)))))
  let Γ12 := Γ11.extend 12 (safeTy tyNat)
  change HasTypeRS1 Γ12 _ _
  have hv10 : HasTypeRS1 Γ12 (.var 10) (.ground (safeTy tyNat)) :=
    .var (by simp [Γ12, Γ11, Γ10]) (by simp)
  have hv12 : HasTypeRS1 Γ12 (.var 12) (.ground (safeTy tyNat)) :=
    .var (by simp [Γ12]) (by simp)
  have hl2sh : HasTypeRS1 Γ12 (.app eVtgShiftS (.pair (.proj true (.var 0))
      (.pair (.var 10) (.proj false (.proj false (.var 0)))))) (.ground (safeTy tyVtg)) :=
    .app (hasTypeRS1_eVtgShiftS Γ12)
      (.pair (hb0 Γ12 (by simp [Γ12, Γ11, Γ10, Γ₀])) (.pair hv10
        (hl2 Γ12 (by simp [Γ12, Γ11, Γ10, Γ₀]))))
  have hl12 : HasTypeRS1 Γ12 (.app (eAppendS tyVertex) (.pair (.proj true (.var 0))
      (.pair (.app eVtgShiftS (.pair (.proj true (.var 0))
        (.pair (.var 10) (.proj false (.proj false (.var 0))))))
        (.proj true (.proj false (.var 0)))))) (.ground (safeTy tyVtg)) :=
    .app (hasTypeRS1_eAppendS isInhabited_tyVertex Γ12)
      (.pair (hb0 Γ12 (by simp [Γ12, Γ11, Γ10, Γ₀]))
        (.pair hl2sh (hl1 Γ12 (by simp [Γ12, Γ11, Γ10, Γ₀]))))
  have hraw : HasTypeRS1 Γ12 (eConsS tyVertex
      (eVertPairS (eStringLitS (NormTy.prod γ₁ γ₂).encodeBits)
        (.app ePredS (.var 10)) (.app ePredS (.var 12))) _) (.ground (safeTy tyVtg)) :=
    hasTypeRS1_eConsS isInhabited_tyVertex
      (hasTypeRS1_eVertPairS (hasTypeRS1_eStringLitS Γ12 _)
        (.app (hasTypeRS1_ePredS Γ12) hv10) (.app (hasTypeRS1_ePredS Γ12) hv12)) hl12
  exact .app (hasTypeRS1_eVtgCompressS Γ12)
    (.pair (hb0 Γ12 (by simp [Γ12, Γ11, Γ10, Γ₀])) (.pair hraw hv12))

/-- Exact `EvalVal` semantics of `eVtgPairStepS` on two non-empty acyclic heaps `H₁`, `H₂`
whenever `clock ≥ (encVtgNodes H₁.nodes).cSize + (encVtgNodes H₂.nodes).cSize +
(NormTy.prod γ₁ γ₂).encodeBits.length + 3`. -/
theorem evalVal_eVtgPairStepS (γ₁ γ₂ : NormTy) {H₁ H₂ : Heap} {clock : ℕ} {e : Expr} {ρ : ValEnv}
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len)
    (hbd : (encVtgNodes H₁.nodes).cSize + (encVtgNodes H₂.nodes).cSize +
      (NormTy.prod γ₁ γ₂).encodeBits.length + 3 ≤ clock)
    (he : EvalVal e ρ (.pair tyNat (.prod tyVtg tyVtg) (ValTree.ofNat clock)
      (.pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes)))) :
    EvalVal (.app (eVtgPairStepS γ₁ γ₂) e) ρ
      (encVtgNodes (compressNodes (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).nodes
        (H₁.len + H₂.len))) := by
  have hc1 := cSize_encVtgNodes_ge_two_mul H₁.nodes
  have hc2 := cSize_encVtgNodes_ge_two_mul H₂.nodes
  have hlen1_le : H₁.len ≤ clock := by simp only [Heap.len_eq_length]; omega
  have hlen2_le : H₂.len ≤ clock := by simp only [Heap.len_eq_length]; omega
  let arg0 := ValTree.pair tyNat (.prod tyVtg tyVtg) (ValTree.ofNat clock)
    (.pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes))
  let ρ0 := ρ.extend 0 arg0
  refine .app he ?_
  change EvalVal _ ρ0 _
  have hv0_0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hn1 : EvalVal (.app (eLenS tyVertex) (.pair (.proj true (.var 0))
      (.proj true (.proj false (.var 0))))) ρ0 (ValTree.ofNat H₁.len) := by
    have h := evalVal_eLenS (α := tyVertex) (vs := H₁.nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simpa [Heap.len_eq_length] using hlen1_le)
      (evalVal_pair' (ValTree.hasType_ofNat clock) (hasType_encVtgNodes H₁.nodes)
        (evalVal_proj_true hv0_0) (evalVal_proj_true (evalVal_proj_false hv0_0)))
    simpa [Heap.len_eq_length] using h
  refine .app hn1 ?_
  let ρ10 := ρ0.extend 10 (ValTree.ofNat H₁.len)
  change EvalVal _ ρ10 _
  have hv0_10 : EvalVal (.var 0) ρ10 arg0 := EvalVal.var (by simp [ρ10, ρ0, arg0])
  have hn2 : EvalVal (.app (eLenS tyVertex) (.pair (.proj true (.var 0))
      (.proj false (.proj false (.var 0))))) ρ10 (ValTree.ofNat H₂.len) := by
    have h := evalVal_eLenS (α := tyVertex) (vs := H₂.nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simpa [Heap.len_eq_length] using hlen2_le)
      (evalVal_pair' (ValTree.hasType_ofNat clock) (hasType_encVtgNodes H₂.nodes)
        (evalVal_proj_true hv0_10) (evalVal_proj_false (evalVal_proj_false hv0_10)))
    simpa [Heap.len_eq_length] using h
  refine .app hn2 ?_
  let ρ11 := ρ10.extend 11 (ValTree.ofNat H₂.len)
  change EvalVal _ ρ11 _
  have hv0_11 : EvalVal (.var 0) ρ11 arg0 := EvalVal.var (by simp [ρ11, ρ10, ρ0, arg0])
  have hn12 : EvalVal (.app eAddNatS (.pair (.proj true (.var 0)) (.pair (.var 10) (.var 11))))
      ρ11 (ValTree.ofNat (H₁.len + H₂.len)) :=
    evalVal_eAddNatS hlen2_le
      (evalVal_pair' (ValTree.hasType_ofNat clock)
        (.pair (ValTree.hasType_ofNat H₁.len) (ValTree.hasType_ofNat H₂.len))
        (evalVal_proj_true hv0_11)
        (evalVal_pair' (ValTree.hasType_ofNat H₁.len) (ValTree.hasType_ofNat H₂.len)
          (EvalVal.var (by simp [ρ11, ρ10])) (EvalVal.var (by simp [ρ11]))))
  refine .app hn12 ?_
  let ρ12 := ρ11.extend 12 (ValTree.ofNat (H₁.len + H₂.len))
  change EvalVal _ ρ12 _
  have hv0_12 : EvalVal (.var 0) ρ12 arg0 := EvalVal.var (by simp [ρ12, ρ11, ρ10, ρ0, arg0])
  have hv10_12 : EvalVal (.var 10) ρ12 (ValTree.ofNat H₁.len) :=
    EvalVal.var (by simp [ρ12, ρ11, ρ10])
  have hv12_12 : EvalVal (.var 12) ρ12 (ValTree.ofNat (H₁.len + H₂.len)) :=
    EvalVal.var (by simp [ρ12])
  let sh2 := H₂.nodes.map (VNode.shiftAddr H₁.len)
  have hl2sh : EvalVal (.app eVtgShiftS (.pair (.proj true (.var 0))
      (.pair (.var 10) (.proj false (.proj false (.var 0)))))) ρ12 (encVtgNodes sh2) :=
    evalVal_eVtgShiftS hlen1_le (by simpa [Heap.len_eq_length] using hlen2_le)
      (evalVal_pair' (ValTree.hasType_ofNat clock)
        (.pair (ValTree.hasType_ofNat H₁.len) (hasType_encVtgNodes H₂.nodes))
        (evalVal_proj_true hv0_12)
        (evalVal_pair' (ValTree.hasType_ofNat H₁.len) (hasType_encVtgNodes H₂.nodes)
          hv10_12 (evalVal_proj_false (evalVal_proj_false hv0_12))))
  have hl12 : EvalVal (.app (eAppendS tyVertex) (.pair (.proj true (.var 0))
      (.pair (.app eVtgShiftS (.pair (.proj true (.var 0))
        (.pair (.var 10) (.proj false (.proj false (.var 0))))))
        (.proj true (.proj false (.var 0)))))) ρ12 (encVtgNodes (H₁.nodes ++ sh2)) := by
    have h1 := evalVal_eAppendS (α := tyVertex)
      (xs := sh2.reverse.map encVNode) (ys := H₁.nodes.reverse.map encVNode)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
      (by simpa [sh2, Heap.len_eq_length] using hlen2_le)
      (evalVal_pair' (ValTree.hasType_ofNat clock)
        (.pair (hasType_encVtgNodes sh2) (hasType_encVtgNodes H₁.nodes))
        (evalVal_proj_true hv0_12)
        (evalVal_pair' (hasType_encVtgNodes sh2) (hasType_encVtgNodes H₁.nodes)
          hl2sh (evalVal_proj_true (evalVal_proj_false hv0_12))))
    simpa [encVtgNodes_eq_ofList, List.reverse_append, List.map_append] using h1
  let Hm := Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂
  have hv_root := evalVal_eVertPairS (evalVal_eStringLitS ρ12 (NormTy.prod γ₁ γ₂).encodeBits)
    (evalVal_ePredS hv10_12) (evalVal_ePredS hv12_12)
  have hraw := evalVal_eConsS
    (hasType_encVNode (.pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1)))
    (fun u hu ↦ by obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd)
    hv_root hl12
  have hraw_eq : ValTree.ofList tyVertex
      (encVNode (.pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1)) ::
        (H₁.nodes ++ sh2).reverse.map encVNode) = encVtgNodes Hm.nodes := by
    simp [Hm, Heap.mergeDisjoint, sh2, encVtgNodes_eq_ofList]
  rw [hraw_eq] at hraw
  have hnd_bd : ∀ i (hi : i < Hm.len), (Hm.nodes[i]'hi).boundSize ≤ clock := by
    intro i hi
    have hlen12 : (H₁.nodes ++ sh2).length = H₁.len + H₂.len := by simp [sh2, Heap.len_eq_length]
    by_cases hi1 : i < H₁.len
    · have hi12 : i < (H₁.nodes ++ sh2).length := by omega
      have hget : Hm.nodes[i]'hi = H₁.nodes[i]'hi1 := by
        simp only [Hm, Heap.mergeDisjoint]
        rw [List.getElem_append_left hi12, List.getElem_append_left hi1]
      rw [hget]
      have := boundSize_le_cSize_encVtgNodes (List.getElem_mem hi1)
      omega
    · by_cases hi2 : i < H₁.len + H₂.len
      · have hi12 : i < (H₁.nodes ++ sh2).length := by omega
        have hj : i - H₁.len < H₂.len := by omega
        have hget : Hm.nodes[i]'hi = (H₂.nodes[i - H₁.len]'hj).shiftAddr H₁.len := by
          simp only [Hm, Heap.mergeDisjoint]
          rw [List.getElem_append_left hi12, List.getElem_append_right (Nat.le_of_not_lt hi1)]
          simp [sh2, Heap.len_eq_length]
        rw [hget]
        have hsh_le := VNode.boundSize_shiftAddr_le (H₂.nodes[i - H₁.len]'hj) H₁.len
        have hb2 := boundSize_le_cSize_encVtgNodes (List.getElem_mem hj)
        simp only [Heap.len_eq_length] at hc1 hsh_le hb2 ⊢
        omega
      · have hi_ge : (H₁.nodes ++ sh2).length ≤ i := by omega
        have hget : Hm.nodes[i]'hi = .pair γ₁ γ₂ (H₁.len - 1) (H₁.len + H₂.len - 1) := by
          simp only [Hm, Heap.mergeDisjoint]
          rw [List.getElem_append_right hi_ge]
          simp
        rw [hget]
        simp only [VNode.boundSize_pair,
          Heap.len_eq_length] at hc1 hc2 ⊢
        omega
  exact evalVal_eVtgCompressS (H := Hm) (r := H₁.len + H₂.len) (b := clock)
    (by simp [Hm]) (by simp only [Hm, Heap.len_mergeDisjoint,
      Heap.len_eq_length] at hc1 hc2 ⊢; omega) hnd_bd
    (evalVal_pair' (ValTree.hasType_ofNat clock)
      (.pair (hasType_encVtgNodes Hm.nodes) (ValTree.hasType_ofNat (H₁.len + H₂.len)))
      (evalVal_proj_true hv0_12)
      (evalVal_pair' (hasType_encVtgNodes Hm.nodes) (ValTree.hasType_ofNat (H₁.len + H₂.len))
        hraw hv12_12))

/-! ### Closed Normal-Tier Sequential `RS₁⁻` Wrappers -/

/-- Closed sequential `RS₁⁻` unit VTG serializer `eVtgUnitRS1 : unit → tyVtg`. -/
@[expose] def eVtgUnitRS1 : Expr :=
  .lam 0 (.toNorm eVtgUnitS)

/-- `eVtgUnitRS1` has sequential folds after erasure. -/
theorem seq_eVtgUnitRS1 : eVtgUnitRS1.eraseRS1.allFoldsSequential = true := seq_eVtgUnitS

/-- Typing of `eVtgUnitRS1`. -/
theorem hasTypeRS1_eVtgUnitRS1 (Γ : Ctx RTy) :
    HasTypeRS1 Γ eVtgUnitRS1 (.arrow (RTy.ofNorm .unit) (RTy.ofNorm tyVtg)) := by
  refine .lam rfl ?_
  have htn : (safeTy tyVtg).toNormRTy = RTy.ofNorm tyVtg := by simp
  rw [← htn]
  refine .toNorm ?_ (hasTypeRS1_eVtgUnitS _)
  intro x hx
  obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem (hasTypeRS1_eVtgUnitS []) x hx
  simp at hlu

/-- Semantics of `eVtgUnitRS1`. -/
theorem evalVal_eVtgUnitRS1 {e : Expr} {ρ : ValEnv} {v : ValTree} (he : EvalVal e ρ v) :
    EvalVal (.app eVtgUnitRS1 e) ρ (encVtgNodes [.unit]) :=
  .app he (.toNorm (evalVal_eVtgUnitS _))

/-- Closed sequential `RS₁⁻` injection wrapper `eVtgInjRS1 b γ₁ γ₂ : tyVtg → tyVtg`. -/
@[expose] def eVtgInjRS1 (b : Bool) (γ₁ γ₂ : NormTy) : Expr :=
  .lam 0 (.toNorm (.app (eVtgInjStepS b γ₁ γ₂)
    (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0)))))

/-- `eVtgInjRS1` has sequential folds after erasure. -/
theorem seq_eVtgInjRS1 (b : Bool) (γ₁ γ₂ : NormTy) :
    (eVtgInjRS1 b γ₁ γ₂).eraseRS1.allFoldsSequential = true := by
  simp [eVtgInjRS1, seq_eVtgInjStepS, seq_treeSizeExpr isHSeq_tyVtg]

private theorem hasTypeRS1_lam0_toNorm {Γ : Ctx RTy} {e : Expr} {γ : NormTy}
    (_hγ : γ.isInhabited = true)
    (hbody : ∀ Γ' : Ctx RTy, Γ'.lookup 0 = some (RTy.ofNorm tyVtg) →
      HasTypeRS1 Γ' e (.ground (safeTy γ))) :
    HasTypeRS1 Γ (.lam 0 (.toNorm e)) (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm γ)) := by
  refine .lam (by simp) ?_
  let Γ₀ := Γ.extend 0 (RTy.ofNorm tyVtg)
  change HasTypeRS1 Γ₀ _ _
  have htn : (safeTy γ).toNormRTy = RTy.ofNorm γ := by simp [safeTy_eq]
  rw [← htn]
  refine .toNorm ?_ (hbody Γ₀ (by simp [Γ₀]))
  intro x hfv
  obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem (hbody [(0, RTy.ofNorm tyVtg)] (by simp)) x hfv
  simp only [Ctx.lookup_cons, Ctx.lookup_nil] at hlu
  split_ifs at hlu with hx0
  subst hx0; exact ⟨RTy.ofNorm tyVtg, by simp [Γ₀], by simp⟩

/-- Typing of `eVtgInjRS1`. -/
theorem hasTypeRS1_eVtgInjRS1 (b : Bool) (γ₁ γ₂ : NormTy) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgInjRS1 b γ₁ γ₂) (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) :=
  hasTypeRS1_lam0_toNorm isInhabited_tyVtg fun Γ' h0 ↦ by
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (RTy.ofNorm tyVtg)) := .var h0 (by simp)
    exact .app (hasTypeRS1_eVtgInjStepS b γ₁ γ₂ Γ')
      (.pair (.app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg) hv0)
        (.toSafe hv0))

/-- Exact `EvalVal` semantics of `eVtgInjRS1`. -/
theorem evalVal_eVtgInjRS1 (b : Bool) (γ₁ γ₂ : NormTy) {e : Expr} {ρ : ValEnv} {nodes : List VNode}
    (he : EvalVal e ρ (encVtgNodes nodes)) :
    EvalVal (.app (eVtgInjRS1 b γ₁ γ₂) e) ρ
      (encVtgNodes (nodes ++ [.inj b γ₁ γ₂ (nodes.length - 1)])) := by
  refine .app he ?_
  let ρ0 := ρ.extend 0 (encVtgNodes nodes)
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 (encVtgNodes nodes) := EvalVal.var (by simp [ρ0])
  have hts := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes nodes) hv0
  have hlen : nodes.length ≤ (encVtgNodes nodes).cSize := by
    have := cSize_encVtgNodes_ge_two_mul nodes; omega
  exact .toNorm (evalVal_eVtgInjStepS b γ₁ γ₂ hlen
    (evalVal_pair' (ValTree.hasType_ofNat _) (hasType_encVtgNodes nodes) hts (.toSafe hv0)))

/-- Closed sequential `RS₁⁻` `μ`-constructor wrapper `eVtgMuRS1 P : tyVtg → tyVtg`. -/
@[expose] def eVtgMuRS1 (P : PolyF) : Expr :=
  .lam 0 (.toNorm (.app (eVtgMuStepS P)
    (.pair (.app (treeSizeExpr tyVtg) (.var 0)) (.toSafe (.var 0)))))

/-- `eVtgMuRS1` has sequential folds after erasure. -/
theorem seq_eVtgMuRS1 (P : PolyF) : (eVtgMuRS1 P).eraseRS1.allFoldsSequential = true := by
  simp [eVtgMuRS1, seq_eVtgMuStepS, seq_treeSizeExpr isHSeq_tyVtg]

/-- Typing of `eVtgMuRS1`. -/
theorem hasTypeRS1_eVtgMuRS1 (P : PolyF) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgMuRS1 P) (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg)) :=
  hasTypeRS1_lam0_toNorm isInhabited_tyVtg fun Γ' h0 ↦ by
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (RTy.ofNorm tyVtg)) := .var h0 (by simp)
    exact .app (hasTypeRS1_eVtgMuStepS P Γ')
      (.pair (.app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg) hv0)
        (.toSafe hv0))

/-- Exact `EvalVal` semantics of `eVtgMuRS1`. -/
theorem evalVal_eVtgMuRS1 (P : PolyF) {e : Expr} {ρ : ValEnv} {nodes : List VNode}
    (he : EvalVal e ρ (encVtgNodes nodes)) :
    EvalVal (.app (eVtgMuRS1 P) e) ρ
      (encVtgNodes (nodes ++ [.constr P (nodes.length - 1)])) := by
  refine .app he ?_
  let ρ0 := ρ.extend 0 (encVtgNodes nodes)
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 (encVtgNodes nodes) := EvalVal.var (by simp [ρ0])
  have hts := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes nodes) hv0
  have hlen : nodes.length ≤ (encVtgNodes nodes).cSize := by
    have := cSize_encVtgNodes_ge_two_mul nodes; omega
  exact .toNorm (evalVal_eVtgMuStepS P hlen
    (evalVal_pair' (ValTree.hasType_ofNat _) (hasType_encVtgNodes nodes) hts (.toSafe hv0)))

/-- Closed sequential `RS₁⁻` pair-merge + compress wrapper
`eVtgPairRS1 γ₁ γ₂ : tyVtg × tyVtg → tyVtg`. -/
@[expose] def eVtgPairRS1 (γ₁ γ₂ : NormTy) : Expr :=
  let cE := Expr.app ePlus (.pair
    (.app ePlus (.pair (.app (treeSizeExpr tyVtg) (.proj true (.var 0)))
      (.app (treeSizeExpr tyVtg) (.proj false (.var 0)))))
    (eNumeral ((NormTy.prod γ₁ γ₂).encodeBits.length + 3)))
  .lam 0 (.toNorm (.app (eVtgPairStepS γ₁ γ₂) (.pair cE (.toSafe (.var 0)))))

/-- `eVtgPairRS1` has sequential folds after erasure. -/
theorem seq_eVtgPairRS1 (γ₁ γ₂ : NormTy) :
    (eVtgPairRS1 γ₁ γ₂).eraseRS1.allFoldsSequential = true := by
  simp [eVtgPairRS1, seq_eVtgPairStepS, seq_ePlus, seq_eNumeral, seq_treeSizeExpr isHSeq_tyVtg]

/-- Typing of `eVtgPairRS1`. -/
theorem hasTypeRS1_eVtgPairRS1 (γ₁ γ₂ : NormTy) (Γ : Ctx RTy) :
    HasTypeRS1 Γ (eVtgPairRS1 γ₁ γ₂)
      (.arrow (RTy.ofNorm (.prod tyVtg tyVtg)) (RTy.ofNorm tyVtg)) := by
  have hbody : ∀ Γ' : Ctx RTy, Γ'.lookup 0 = some (RTy.ofNorm (.prod tyVtg tyVtg)) →
      HasTypeRS1 Γ' (.app (eVtgPairStepS γ₁ γ₂) (.pair
        (.app ePlus (.pair (.app ePlus (.pair (.app (treeSizeExpr tyVtg) (.proj true (.var 0)))
          (.app (treeSizeExpr tyVtg) (.proj false (.var 0)))))
          (eNumeral ((NormTy.prod γ₁ γ₂).encodeBits.length + 3))))
        (.toSafe (.var 0)))) (.ground (safeTy tyVtg)) := fun Γ' h0 ↦ by
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (.prod (RTy.ofNorm tyVtg) (RTy.ofNorm tyVtg))) :=
      .var (by simpa using h0)
        (by simp)
    have hc : HasTypeRS1 Γ' (.app ePlus (.pair (.app ePlus (.pair
        (.app (treeSizeExpr tyVtg) (.proj true (.var 0)))
        (.app (treeSizeExpr tyVtg) (.proj false (.var 0)))))
        (eNumeral ((NormTy.prod γ₁ γ₂).encodeBits.length + 3)))) (.ground (.normMu polyNat)) :=
      .app (hasTypeRS1_ePlus Γ') (.pair (.app (hasTypeRS1_ePlus Γ')
        (.pair (.app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg)
            (.proj (b := true) hv0))
          (.app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg)
            (.proj (b := false) hv0)))) (hasTypeRS1_eNumeral Γ' _))
    have hts : HasTypeRS1 Γ' (.toSafe (.var 0)) (.ground (safeTy (.prod tyVtg tyVtg))) := by
      have := HasTypeRSExt.toSafe (I := primNone) hv0
      simpa [safeTy_prod] using this
    exact .app (hasTypeRS1_eVtgPairStepS γ₁ γ₂ Γ') (.pair hc hts)
  refine .lam (by simp) ?_
  let Γ₀ := Γ.extend 0 (RTy.ofNorm (.prod tyVtg tyVtg))
  change HasTypeRS1 Γ₀ _ _
  have htn : (safeTy tyVtg).toNormRTy = RTy.ofNorm tyVtg := by simp
  rw [← htn]
  refine .toNorm ?_ (hbody Γ₀ (by simp [Γ₀]))
  intro x hfv
  obtain ⟨_, hlu⟩ := hasTypeRS1_fv_mem
    (hbody [(0, RTy.ofNorm (.prod tyVtg tyVtg))] (by simp)) x hfv
  simp only [Ctx.lookup_nil, Ctx.lookup_cons] at hlu
  split_ifs at hlu with hx0
  subst hx0; exact ⟨RTy.ofNorm (.prod tyVtg tyVtg), by simp [Γ₀], by simp⟩

/-- Exact `EvalVal` semantics of `eVtgPairRS1`. -/
theorem evalVal_eVtgPairRS1 (γ₁ γ₂ : NormTy) {H₁ H₂ : Heap} {e : Expr} {ρ : ValEnv}
    (h₁ : 1 ≤ H₁.len) (h₂ : 1 ≤ H₂.len)
    (he : EvalVal e ρ (.pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes))) :
    EvalVal (.app (eVtgPairRS1 γ₁ γ₂) e) ρ
      (encVtgNodes (compressNodes (Heap.mergeDisjoint H₁ H₂ γ₁ γ₂ h₁ h₂).nodes
        (H₁.len + H₂.len))) := by
  refine .app he ?_
  let arg0 := ValTree.pair tyVtg tyVtg (encVtgNodes H₁.nodes) (encVtgNodes H₂.nodes)
  let ρ0 := ρ.extend 0 arg0
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 arg0 := EvalVal.var (by simp [ρ0, arg0])
  have hts1 := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes H₁.nodes)
    (evalVal_proj_true hv0)
  have hts2 := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes H₂.nodes)
    (evalVal_proj_false hv0)
  have hsum12 := evalVal_ePlus (evalVal_pair' (ValTree.hasType_ofNat _) (ValTree.hasType_ofNat _)
    hts1 hts2)
  have hclk := evalVal_ePlus (evalVal_pair' (ValTree.hasType_ofNat _)
    (ValTree.hasType_ofNat ((NormTy.prod γ₁ γ₂).encodeBits.length + 3))
    hsum12 (evalVal_eNumeral ρ0 ((NormTy.prod γ₁ γ₂).encodeBits.length + 3)))
  exact .toNorm (evalVal_eVtgPairStepS γ₁ γ₂ h₁ h₂ (le_refl _)
    (evalVal_pair' (ValTree.hasType_ofNat _)
      (.pair (hasType_encVtgNodes H₁.nodes) (hasType_encVtgNodes H₂.nodes))
      hclk (.toSafe hv0)))

/-! ### Sequential `RS₁⁻` Counter of `VERT_μ` Vertices (`eCountMuRS1`, Corollary `c:cs`) -/

/-- Step function for counting `VERT_μ` vertices in a `tyVtg` list.
State `S = tyNat × tyVtg` holds `(acc, rem)`. -/
@[expose] def eCountMuStep : Expr :=
  let stE := Expr.proj false (.var 0)
  let accE := Expr.proj true stE
  let remE := Expr.proj false stE
  .lam 0 (.case (.destrS (polyList tyVertex) remE)
    1 stE
    2 (.pair
        (.case (.destrS (.const tyVertexBody) (.proj true (.var 2)))
          10 accE
          11 (.case (.var 11)
            12 accE
            13 (.case (.var 13)
              14 accE
              15 (.case (.var 15) 16 accE 17 (eSuccS accE)))))
        (.proj false (.var 2))))

/-- Closed sequential `RS₁⁻` function `eCountMuRS1 : tyVtg → tyNat` counting the number of
`VERT_μ` vertices in a `tyVtg` list. -/
@[expose] def eCountMuRS1 : Expr :=
  .lam 0 (.toNorm (.proj true (.app (eIterCtxS (.prod tyNat tyVtg) eCountMuStep)
    (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
      (.pair eZeroS (.toSafe (.var 0)))))))

/-- `eCountMuRS1` has sequential folds after erasure. -/
theorem seq_eCountMuRS1 : eCountMuRS1.eraseRS1.allFoldsSequential = true := by
  simp [eCountMuRS1, eCountMuStep, seq_treeSizeExpr isHSeq_tyVtg]

/-- Typing of `eCountMuRS1`. -/
theorem hasTypeRS1_eCountMuRS1 (Γ : Ctx RTy) :
    HasTypeRS1 Γ eCountMuRS1 (.arrow (RTy.ofNorm tyVtg) (RTy.ofNorm tyNat)) := by
  let S := NormTy.prod tyNat tyVtg
  have hS : S.isInhabited = true := by simp [S, NormTy.isInhabited]
  have hstep : ∀ Γ', HasTypeRS1 Γ' eCountMuStep
      (.arrow (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) (safeTy S)) := by
    intro Γ'
    have hDom : (RTy.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)).isInhabited =
        true := by
      simp [hS,
        show (RTy.normMu polyNat).isInhabited = true from isInhabited_tyNat]
    refine .lam hDom ?_
    let Γ₀ := Γ'.extend 0 (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S))
    change HasTypeRS1 Γ₀ _ _
    have hs : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj false (.var 0)) (.ground (.prod (safeTy tyNat) (safeTy tyVtg))) :=
      fun _ h0 ↦ .proj (b := false) (.var h0 hDom)
    have hacc : ∀ Γ'', Γ''.lookup 0 =
          some (.prod (.prod (.normMu polyNat) (safeTy .unit)) (safeTy S)) →
        HasTypeRS1 Γ'' (.proj true (.proj false (.var 0))) (.ground (safeTy tyNat)) :=
      fun _ h0 ↦ .proj (b := true) (hs _ h0)
    have hd : HasTypeRS1 Γ₀ (.destrS (polyList tyVertex) (.proj false (.proj false (.var 0))))
        (.ground (.sum (safeTy .unit) (.prod (safeTy tyVertex) (safeTy tyVtg)))) :=
      HasTypeRSExt.destrS (I := primNone) (P := polyList tyVertex)
        (.proj (b := false) (hs Γ₀ (by simp [Γ₀])))
    refine .case (Or.inr (by simp)) hd (hs _ (by simp [Γ₀])) ?_
    let Γ₂ := Γ₀.extend 2 (.prod (safeTy tyVertex) (safeTy tyVtg))
    change HasTypeRS1 Γ₂ _ _
    have hv2 : HasTypeRS1 Γ₂ (.var 2) (.ground (.prod (safeTy tyVertex) (safeTy tyVtg))) :=
      .var (by simp [Γ₂]) (by simp)
    refine .pair ?_ (.proj (b := false) hv2)
    have hdv : HasTypeRS1 Γ₂ (.destrS (.const tyVertexBody) (.proj true (.var 2)))
        (.ground (.sum (safeTy .unit) (safeTy tyVertT1))) :=
      HasTypeRSExt.destrS (I := primNone) (P := .const tyVertexBody) (.proj (b := true) hv2)
    refine .case (Or.inr (by simp)) hdv (hacc _ (by simp [Γ₂, Γ₀])) ?_
    refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT2))
        (by simp [tyVertT1_eq, safeTy_sum]) (by simp))
      (hacc _ (by simp [Γ₂, Γ₀])) ?_
    refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString tyNat)) (safeTy tyVertT3))
        (by simp [tyVertT2_eq, safeTy_sum]) (by simp))
      (hacc _ (by simp [Γ₂, Γ₀])) ?_
    refine .case (Or.inr (by simp))
      (.var (γ := .sum (safeTy (.prod tyString (.prod tyNat tyNat)))
          (safeTy (.prod tyString tyNat)))
        (by simp [tyVertT3_eq, safeTy_sum]) (by simp))
      (hacc _ (by simp [Γ₂, Γ₀]))
      (hasTypeRS1_eSuccS (hacc _ (by simp [Γ₂, Γ₀])))
  have hbody : ∀ Γ' : Ctx RTy, Γ'.lookup 0 = some (RTy.ofNorm tyVtg) →
      HasTypeRS1 Γ' (.proj true (.app (eIterCtxS S eCountMuStep)
        (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
          (.pair eZeroS (.toSafe (.var 0)))))) (.ground (safeTy tyNat)) := fun Γ' h0 ↦ by
    have hv0 : HasTypeRS1 Γ' (.var 0) (.ground (RTy.ofNorm tyVtg)) :=
      .var h0 (by simp)
    have hit : HasTypeRS1 Γ' (.app (eIterCtxS S eCountMuStep)
        (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
          (.pair eZeroS (.toSafe (.var 0))))) (.ground (safeTy S)) :=
      .app (hasTypeRS1_eIterCtxS (by simp [NormTy.isInhabited]) hS hstep Γ')
        (.pair (.pair (.app (hasTypeRS1_treeSizeExpr tyVtg Γ' isHSeq_tyVtg isInhabited_tyVtg) hv0)
            (hasTypeRS1_eUnitS Γ'))
          (.pair (hasTypeRS1_eZeroS Γ') (.toSafe hv0)))
    exact .proj (b := true) (γ₁ := safeTy tyNat) (γ₂ := safeTy tyVtg) hit
  exact hasTypeRS1_lam0_toNorm isInhabited_tyNat hbody

private def countMuStepFun : (ℕ × List VNode) → (ℕ × List VNode)
  | (acc, []) => (acc, [])
  | (acc, nd :: rest) => (if nd.isConstr then acc + 1 else acc, rest)

private theorem countMuStepFun_iter : ∀ (k : ℕ) (acc : ℕ) (xs : List VNode),
    xs.length ≤ k → (countMuStepFun^[k] (acc, xs)).1 = acc + xs.countP VNode.isConstr
  | 0, acc, [], _ => by simp
  | 0, _, _ :: _, h => by simp at h
  | k + 1, acc, [], _ => by
    simp only [Function.iterate_succ_apply, countMuStepFun, List.countP_nil, Nat.add_zero]
    clear ‹_›
    induction k with
    | zero => rfl
    | succ k ih => simpa [Function.iterate_succ_apply, countMuStepFun] using ih
  | k + 1, acc, nd :: rest, h => by
    simp only [Function.iterate_succ_apply, countMuStepFun, List.countP_cons]
    rw [countMuStepFun_iter k _ rest (by simp at h; omega)]
    cases nd.isConstr
    · simp
    · simp; omega

/-- Exact `EvalVal` semantics of `eCountMuRS1`: returns `nodes.countP VNode.isConstr`. -/
theorem evalVal_eCountMuRS1 {e : Expr} {ρ : ValEnv} {nodes : List VNode}
    (he : EvalVal e ρ (encVtgNodes nodes)) :
    EvalVal (.app eCountMuRS1 e) ρ (ValTree.ofNat (nodes.countP VNode.isConstr)) := by
  let S := NormTy.prod tyNat tyVtg
  let b := (encVtgNodes nodes).cSize
  have hlen_le : nodes.length ≤ b := by
    have := cSize_encVtgNodes_ge_two_mul nodes; omega
  let F : ℕ → ValTree := fun t ↦
    let st := countMuStepFun^[t] (0, nodes.reverse)
    .pair tyNat tyVtg (ValTree.ofNat st.1) (ValTree.ofList tyVertex (st.2.map encVNode))
  have hty_v : ∀ l : List VNode, (ValTree.ofList tyVertex (l.map encVNode)).HasType tyVtg :=
    fun l ↦ hasType_ofList fun u hu ↦ by
      obtain ⟨nd, _, rfl⟩ := List.mem_map.mp hu; exact hasType_encVNode nd
  refine .app he ?_
  let ρ0 := ρ.extend 0 (encVtgNodes nodes)
  change EvalVal _ ρ0 _
  have hv0 : EvalVal (.var 0) ρ0 (encVtgNodes nodes) := EvalVal.var (by simp [ρ0])
  have hb_ev := evalVal_treeSizeExpr tyVtg isHSeq_tyVtg (hasType_encVtgNodes nodes) hv0
  have hiter : EvalVal (.app (eIterCtxS S eCountMuStep)
      (.pair (.pair (.app (treeSizeExpr tyVtg) (.var 0)) eUnitS)
        (.pair eZeroS (.toSafe (.var 0))))) ρ0 (F b) := by
    refine evalVal_eIterCtxS (C := .unit) (S := S) (b := b) (cV := .unit) (F := F)
      .unit (fun _ _ ↦ .pair (ValTree.hasType_ofNat _) (hty_v _)) ?_ ?_
    · intro t _ e' ρ' he'
      refine .app he' ?_
      rcases hs : countMuStepFun^[t] (0, nodes.reverse) with ⟨acc, rem⟩
      have hFt : F t = .pair tyNat tyVtg (ValTree.ofNat acc)
          (ValTree.ofList tyVertex (rem.map encVNode)) := by simp [F, hs]
      have hFt1 : F (t + 1) =
          let st := countMuStepFun (acc, rem)
          .pair tyNat tyVtg (ValTree.ofNat st.1)
            (ValTree.ofList tyVertex (st.2.map encVNode)) := by
        simp [F, Function.iterate_succ_apply', hs]
      rw [hFt] at *; rw [hFt1]
      let v0 := ValTree.pair (.prod tyNat .unit) S
        (.pair tyNat .unit (ValTree.ofNat b) .unit)
        (.pair tyNat tyVtg (ValTree.ofNat acc) (ValTree.ofList tyVertex (rem.map encVNode)))
      cases rem with
      | nil =>
        exact evalVal_case_true (.destrS (evalVal_proj_false (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0])))))
          (evalVal_proj_false (EvalVal.var (x := 0) (v := v0) (by simp [v0])))
      | cons nd rem' =>
        refine evalVal_case_false (.destrS (evalVal_proj_false (evalVal_proj_false
          (EvalVal.var (x := 0) (v := v0) (by simp [v0]))))) ?_
        let p2 := ValTree.pair tyVertex tyVtg (encVNode nd)
          (ValTree.ofList tyVertex (rem'.map encVNode))
        let ρs := (ρ'.extend 0 v0).extend 2 p2
        change EvalVal _ ρs _
        have hv0s : EvalVal (.var 0) ρs v0 := EvalVal.var (by simp [ρs, v0])
        have hv2s : EvalVal (.var 2) ρs p2 := EvalVal.var (by simp [ρs, p2])
        have hacc_ev : EvalVal (.case (.destrS (.const tyVertexBody) (.proj true (.var 2)))
            10 (.proj true (.proj false (.var 0)))
            11 (.case (.var 11)
              12 (.proj true (.proj false (.var 0)))
              13 (.case (.var 13)
                14 (.proj true (.proj false (.var 0)))
                15 (.case (.var 15) 16 (.proj true (.proj false (.var 0)))
                  17 (eSuccS (.proj true (.proj false (.var 0))))))))
            ρs (ValTree.ofNat (if nd.isConstr then acc + 1 else acc)) := by
          cases nd with
          | unit =>
            simp only [VNode.isConstr_unit,
              Bool.false_eq_true, ↓reduceIte]
            exact evalVal_case_true (.destrS (evalVal_proj_true hv2s))
              (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0)
                (by simp [ρs, v0]))))
          | inj b₁ _ _ _ =>
            simp only [VNode.isConstr_inj,
              Bool.false_eq_true, ↓reduceIte]
            cases b₁ with
            | true =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
              exact evalVal_case_true (.var rfl)
                (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0)
                  (by simp [ρs, v0]))))
            | false =>
              refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
              refine evalVal_case_false (.var rfl) ?_
              exact evalVal_case_true (.var rfl)
                (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0)
                  (by simp [ρs, v0]))))
          | pair _ _ _ _ =>
            simp only [VNode.isConstr_pair,
              Bool.false_eq_true, ↓reduceIte]
            refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            exact evalVal_case_true (.var rfl)
              (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0)
                (by simp [ρs, v0]))))
          | constr _ _ =>
            simp only [
              VNode.isConstr_constr,
              ↓reduceIte]
            refine evalVal_case_false (.destrS (evalVal_proj_true hv2s)) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            refine evalVal_case_false (.var rfl) ?_
            exact evalVal_eSuccS
              (evalVal_proj_true (evalVal_proj_false (EvalVal.var (x := 0) (v := v0)
                (by simp [ρs, v0]))))
        exact evalVal_pair' (ValTree.hasType_ofNat _) (hty_v rem') hacc_ev
          (evalVal_proj_false hv2s)
    · exact evalVal_pair' (.pair (ValTree.hasType_ofNat b) .unit)
        (.pair (ValTree.hasType_ofNat 0) (hasType_encVtgNodes nodes))
        (evalVal_pair' (ValTree.hasType_ofNat b) .unit hb_ev (evalVal_eUnitS ρ0))
        (evalVal_pair' (ValTree.hasType_ofNat 0) (hasType_encVtgNodes nodes)
          (evalVal_eZeroS ρ0) (.toSafe hv0))
  have hp := evalVal_proj_true hiter
  have hres := countMuStepFun_iter b 0 nodes.reverse (by simpa using hlen_le)
  simp only [Nat.zero_add, List.countP_reverse] at hres
  exact .toNorm (by simpa [F, hres] using hp)

end Papers.arxiv_2205_10348
