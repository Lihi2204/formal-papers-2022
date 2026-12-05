module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.DegreeReduction
public import Papers.arxiv_2210_09899.PathwidthApproximation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-Time Path-Decomposition Normalization and Degree-Reduction Kernelization

This module implements and certifies the uniform deterministic polynomial-time multi-tape Turing
machine algorithms for:

* **Lemma (, `fopathwidth.tex:864–872`)** (`initRankedState`): converts a valid
  path decomposition of `G` with bag size at most `bound` (`1 ≤ bound`) into an encoded normalized
  ranked path decomposition `RankedState` with `2 * bound` ranks in `ComputableInPolyTime`.
* **Lemma (, `fopathwidth.tex:1490–1501`)** (`reduceDegreeStep`): using saturating
  arithmetic capped at `bags.length + 1`, exact polynomial-time canonical block-isomorphism testing
  (`isBlockIsoBool`), and greedy disjoint-block counting, contracts one irrelevant ring in
  `ComputableInPolyTime` whenever any vertex exceeds its rank threshold
  `3 * r * pathwidthDelta r q (rank + 1)`.
* **Bounded-degree kernelization (`fopathwidth.tex:1620–1632`)** (`kernelizeFromBags`,
  `kernelizePathwidth`): iterates `reduceDegreeStep` `|V(G)|` times in `ComputableInPolyTime` (with
  `q` in unary), producing an `FO_q`-equivalent graph of maximum degree at most
  `3 * r ^ 2 * pathwidthDelta r q r`.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open PaperLib Cslib.Complexity Turing.MultiTapeTM FirstOrder Language Cslib.Logic.FO

/-! ### Encoded normalized ranked path decomposition state -/

/-- Encoded graph equipped with a normalized ranked path decomposition. -/
@[ext]
structure RankedState where
  /-- Duplicate-free list of active vertices. -/
  verts : List ℕ
  /-- Canonical list of directed edges `(u, w)` with `u, w ∈ verts`. -/
  edges : List (ℕ × ℕ)
  /-- Path-decomposition bags (each a sublist of `verts`). -/
  bags : List (List ℕ)
  /-- Vertex-rank pairs `(v, rank_v)` with `rank_v` stored in unary. -/
  ranks : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Binary encoding of `RankedState` (with rank values in unary). -/
enc_structure encRankedState : RankedState where
  verts : (encList encNat),
  edges : (encList (encPair encNat encNat)),
  bags : encBags,
  ranks : (encList (encPair encNat encUnary))

attribute [local fun_prop] encRankedState_verts_polyTime encRankedState_edges_polyTime
  encRankedState_bags_polyTime encRankedState_ranks_polyTime encRankedState_mk_polyTime

/-- Underlying `Cslib.Complexity.Graph` of a `RankedState`. -/
@[expose] def RankedState.toGraph (st : RankedState) : Graph := ⟨st.verts, st.edges⟩

/-- Look up the rank of vertex `u` in `st.ranks` (defaulting to `0`). -/
@[expose] def RankedState.rankOf (st : RankedState) (u : ℕ) : ℕ :=
  ((st.ranks.find? fun vr ↦ vr.1 == u).map Prod.snd).getD 0

/-- Filtering `st.ranks` to `verts'` preserves `rankOf u` for every `u ∈ verts'`. -/
theorem RankedState.rankOf_filter_verts (st : RankedState) {verts' : List ℕ} {ed : List (ℕ × ℕ)}
    {bs : List (List ℕ)} {u : ℕ} (hu : u ∈ verts') :
    (RankedState.mk verts' ed bs (st.ranks.filter fun vr ↦ verts'.elem vr.1)).rankOf u =
      st.rankOf u := by
  dsimp only [RankedState.rankOf]
  congr 2
  let p : ℕ × ℕ → Bool := fun vr ↦ vr.1 == u
  change (st.ranks.filter fun vr ↦ verts'.elem vr.1).find? p = st.ranks.find? p
  induction st.ranks with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · have hau : a.1 = u := beq_iff_eq.mp ha
      rw [hau, List.elem_eq_true_of_mem hu, ite_eq_left rfl,
        List.find?_cons_of_pos ha, List.find?_cons_of_pos ha]
    · cases hm : verts'.elem a.1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.find?_cons_of_neg ha, ih]
      · simp only [↓reduceIte]; rw [List.find?_cons_of_neg ha, List.find?_cons_of_neg ha, ih]

/-- Count how many bags of `st` contain `u`. -/
@[expose] def RankedState.bagCountOf (st : RankedState) (u : ℕ) : ℕ :=
  (st.bags.filter fun B ↦ B.elem u).length

/-- Every vertex appears in at most `st.bags.length` bags of `st`. -/
theorem RankedState.bagCountOf_le_bags_length (st : RankedState) (u : ℕ) :
    st.bagCountOf u ≤ st.bags.length :=
  List.length_filter_le _ _

/-- Mathematical bag family on `st.toGraph.induced` indexed by `Fin st.bags.length`. -/
@[expose] def RankedState.bagSet (st : RankedState) (b : Fin st.bags.length) :
    Set {v // v ∈ st.toGraph.vertices} :=
  {v | v.val ∈ st.bags[b.val]}

/-- Membership in `st.bagSet b` reduces to `v.val ∈ st.bags[b.val]`. -/
@[simp] theorem RankedState.mem_bagSet_iff (st : RankedState) (b : Fin st.bags.length)
    (v : {u // u ∈ st.toGraph.vertices}) :
    v ∈ st.bagSet b ↔ v.val ∈ st.bags[b.val] := Iff.rfl

/-- Mathematical rank map `V → Fin r` of `st` (truncated via `% r` for total typing). -/
@[expose] def RankedState.rankFin (r : ℕ) (hr : 1 ≤ r) (st : RankedState)
    (v : {u // u ∈ st.toGraph.vertices}) : Fin r :=
  ⟨st.rankOf v.val % r, Nat.mod_lt _ hr⟩

/-- Underlying natural-number value of `st.rankFin r hr v`. -/
@[simp] theorem RankedState.val_rankFin (r : ℕ) (hr : 1 ≤ r) (st : RankedState)
    (v : {u // u ∈ st.toGraph.vertices}) :
    (st.rankFin r hr v).val = st.rankOf v.val % r := rfl

/-- Structural and mathematical validity invariant of `st` with `r` ranks inside base list `V₀`. -/
structure RankedState.Valid (r : ℕ) (hr : 1 ≤ r) (V₀ : List ℕ) (st : RankedState) : Prop where
  /-- `st.verts` is a sublist of `V₀` (hence duplicate-free when `V₀.Nodup`). -/
  verts_sub : st.verts <+ V₀
  /-- `st.verts` is duplicate-free. -/
  verts_nodup : st.verts.Nodup
  /-- Every edge has both endpoints in `st.verts`, and `st.edges` is canonical. -/
  edges_eq : st.edges = st.verts.flatMap fun u ↦
    (st.verts.filter fun w ↦ st.toGraph.adjBool u w).map fun w ↦ (u, w)
  /-- Every bag is a sublist of `st.verts`. -/
  bags_sub : ∀ B ∈ st.bags, B <+ st.verts
  /-- At most `st.verts.length + 1` bags. -/
  bags_len : st.bags.length ≤ st.verts.length + 1
  /-- Every `vr ∈ st.ranks` has `vr.1 ∈ st.verts` and `vr.2 < r`, without duplicate keys. -/
  ranks_sub : st.ranks.map Prod.fst <+ V₀
  /-- Every vertex of `st` has rank `< r`. -/
  rank_lt : ∀ u ∈ st.verts, st.rankOf u < r
  /-- The induced bags and ranking form a `IsNormalizedPathDecomp` of `st.toGraph.induced`. -/
  isNormalized : IsNormalizedPathDecomp st.toGraph.induced st.bagSet (st.rankFin r hr)

theorem RankedState.Valid.rankFin_val {r : ℕ} {hr : 1 ≤ r} {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) (v : {u // u ∈ st.toGraph.vertices}) :
    (st.rankFin r hr v).val = st.rankOf v.val :=
  Nat.mod_eq_of_lt (hv.rank_lt v.val v.2)

theorem RankedState.bagCountOf_eq {st : RankedState} (v : {u // u ∈ st.toGraph.vertices}) :
    st.bagCountOf v.val = bagCount st.bagSet v := by
  classical
  let S : Finset (Fin st.bags.length) := Finset.univ.filter fun b ↦ v.val ∈ st.bags[b.val]
  have hS : (S : Set (Fin st.bags.length)) = {b | v ∈ st.bagSet b} := by ext b; simp [S, bagSet]
  rw [bagCount_eq_ncard, ← hS, Set.ncard_coe_finset, bagCountOf]
  have haux : ∀ (bs : List (List ℕ)), (bs.filter fun B ↦ B.elem v.val).length =
      ((Finset.range bs.length).filter fun j ↦ v.val ∈ bs.getD j []).card := by
    intro bs; induction bs with
    | nil => simp
    | cons B bs ih =>
      have hsucc : Finset.range (bs.length + 1) =
          insert 0 ((Finset.range bs.length).image (· + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        rcases k with _ | k <;> simp
      have hinj : Set.InjOn (· + 1) ((Finset.range bs.length).filter
          (fun j ↦ v.val ∈ bs.getD j []) : Set ℕ) := fun _ _ _ _ h ↦ Nat.succ.inj h
      have hnot0 : 0 ∉ ((Finset.range bs.length).image (· + 1)).filter
          (fun j ↦ v.val ∈ (B :: bs).getD j []) := by simp
      have himg : (((Finset.range bs.length).image (· + 1)).filter
          fun j ↦ v.val ∈ (B :: bs).getD j []).card =
          ((Finset.range bs.length).filter fun j ↦ v.val ∈ bs.getD j []).card := by
        rw [Finset.filter_image]
        have hfeq : Finset.filter (fun j ↦ v.val ∈ (B :: bs).getD (j + 1) [])
            (Finset.range bs.length) =
            Finset.filter (fun j ↦ v.val ∈ bs.getD j []) (Finset.range bs.length) :=
          Finset.filter_congr fun _ _ ↦ Iff.rfl
        rw [hfeq, Finset.card_image_of_injOn hinj]
      rw [List.filter_cons, List.length_cons, hsucc, Finset.filter_insert]
      by_cases hm : v.val ∈ B
      · have h0 : v.val ∈ (B :: bs).getD 0 [] := hm
        simp only [List.elem_eq_true_of_mem hm, ↓reduceIte, List.length_cons, ih, h0,
          Finset.card_insert_of_notMem hnot0, himg]
      · have h0 : v.val ∉ (B :: bs).getD 0 [] := hm
        have hfalse : B.elem v.val = false :=
          Bool.eq_false_iff.mpr fun h ↦ hm (List.mem_of_elem_eq_true h)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih, h0, himg]
  rw [haux st.bags]
  refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun b hb ↦ ⟨b.val, ?_, rfl⟩)
  · obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  · have hm := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.isLt, ?_⟩
    simp [List.getD_eq_getElem?_getD, hm]

/-! ### Polynomial-time path-decomposition normalization -/

/-- Canonical directed edge list of `G` on vertex list `verts`. -/
@[expose] def canonicalEdges (G : Graph) (verts : List ℕ) : List (ℕ × ℕ) :=
  verts.flatMap fun u ↦ (verts.filter fun w ↦ G.adjBool u w).map fun w ↦ (u, w)

/-- Membership characterization of `canonicalEdges G verts`. -/
theorem mem_canonicalEdges_iff {G : Graph} {verts : List ℕ} {u w : ℕ} :
    (u, w) ∈ canonicalEdges G verts ↔ u ∈ verts ∧ w ∈ verts ∧ G.toSimpleGraph.Adj u w := by
  simp only [canonicalEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, hu, _, ⟨hw, ha⟩, rfl, rfl⟩ ↦ ⟨hu, hw, ha⟩,
    fun ⟨hu, hw, ha⟩ ↦ ⟨u, hu, w, ⟨hw, ha⟩, rfl, rfl⟩⟩

/-- Bag-interval endpoints `[firstBag, lastBag]` of each vertex `v ∈ V` in `cbags`. -/
@[expose] def bagIntervals (V : List ℕ) (cbags : List (List ℕ)) : List (ℕ × ℕ) :=
  let ℓ := cbags.length
  V.map fun v ↦
    (((List.range ℓ).find? fun j ↦ (cbags.getD j []).elem v).getD 0,
     ((List.range ℓ).reverse.find? fun j ↦ (cbags.getD j []).elem v).getD 0)

/-- Executable : normalize `bags` of bag size `≤ bound` into a `RankedState`
with `2 * bound` ranks via `PaperLib.SimpleGraph.peelIntervalRankingList`. -/
@[expose] def initRankedState (bound : ℕ) (G : Graph) (bags : List (List ℕ)) : RankedState :=
  let V := G.distinctVertices
  let cbags := dedupBags V bags
  let ivs := bagIntervals V cbags
  let rlist := PaperLib.SimpleGraph.peelIntervalRankingList bound ivs
  let rpairs := (List.range V.length).map fun i ↦ (V.getD i 0, rlist.getD i 0)
  ⟨V, canonicalEdges G V, cbags, rpairs⟩

/-- Soundness of `initRankedState`: given any valid path decomposition `bags` of `G` with bag size
at most `bound` (`1 ≤ bound`), `initRankedState bound G bags` satisfies `RankedState.Valid` with
`2 * bound` ranks and induces a graph isomorphic to `G.induced`. -/
theorem initRankedState_valid {bound : ℕ} (hb : 1 ≤ bound) {G : Graph} {bags : List (List ℕ)}
    (hval : isValidBagsBool G bound G.distinctVertices bags = true) :
    let st := initRankedState bound G bags
    st.Valid (2 * bound) (by omega) G.distinctVertices ∧
    Nonempty (G.induced ≃g st.toGraph.induced) := by
  let V := G.distinctVertices
  have hVnd : V.Nodup := G.nodup_distinctVertices
  obtain ⟨hc_val, hc_sub, _, hc_len⟩ := dedupBags_spec hVnd hval
  set cbags := dedupBags V bags
  obtain ⟨hc_ne, hc_blen, hc_cov, hc_edge, hc_int⟩ :=
    (isValidBagsBool_eq_true_iff G bound V cbags).mp hc_val
  let ℓ := cbags.length
  have hℓ_pos : 1 ≤ ℓ := List.length_pos_of_ne_nil hc_ne
  let ivs := bagIntervals V cbags
  have hivs_len : ivs.length = V.length := List.length_map _
  -- Exact interval characterization for every `i < V.length`.
  have hiv_iff {i : ℕ} (hi : i < V.length) :
      let lo := (ivs.getD i (0, 0)).1
      let hi_b := (ivs.getD i (0, 0)).2
      lo ≤ hi_b ∧ hi_b < ℓ ∧
      ∀ (b : ℕ) (hb' : b < ℓ), V[i] ∈ cbags[b] ↔ lo ≤ b ∧ b ≤ hi_b := by
    have hget_iv : ivs.getD i (0, 0) =
        (((List.range ℓ).find? fun j ↦ (cbags.getD j []).elem V[i]).getD 0,
         ((List.range ℓ).reverse.find? fun j ↦ (cbags.getD j []).elem V[i]).getD 0) := by
      change (V.map fun v ↦
        (((List.range ℓ).find? fun j ↦ (cbags.getD j []).elem v).getD 0,
         ((List.range ℓ).reverse.find? fun j ↦ (cbags.getD j []).elem v).getD 0)).getD i (0, 0) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
    obtain ⟨B₀, hB₀, hvB₀⟩ := hc_cov V[i] (List.getElem_mem hi)
    obtain ⟨j₀, hj₀, rfl⟩ := List.getElem_of_mem hB₀
    have hj₀_pred : (cbags.getD j₀ []).elem V[i] = true :=
      List.elem_eq_true_of_mem (by simpa [List.getD_eq_getElem?_getD, hj₀] using hvB₀)
    cases hf1 : (List.range ℓ).find? (fun j ↦ (cbags.getD j []).elem V[i]) with
    | none =>
      exact absurd hj₀_pred (by simpa using List.find?_eq_none.mp hf1 j₀ (List.mem_range.mpr hj₀))
    | some lo =>
      cases hf2 : (List.range ℓ).reverse.find? (fun j ↦ (cbags.getD j []).elem V[i]) with
      | none =>
        have h0 := List.find?_eq_none.mp hf2 j₀ (List.mem_reverse.mpr (List.mem_range.mpr hj₀))
        exact absurd hj₀_pred (by simpa using h0)
      | some hi_b =>
        have hlo_lt : lo < ℓ := List.mem_range.mp (List.mem_of_find?_eq_some hf1)
        have hhi_lt : hi_b < ℓ :=
          List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf2))
        have hlo_mem : V[i] ∈ cbags[lo] := by
          have hs := List.find?_some hf1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo_lt,
            Option.getD_some] at hs
          exact List.mem_of_elem_eq_true hs
        have hhi_mem : V[i] ∈ cbags[hi_b] := by
          have hs := List.find?_some hf2
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhi_lt,
            Option.getD_some] at hs
          exact List.mem_of_elem_eq_true hs
        have hlo_min : ∀ (b : ℕ) (hb' : b < ℓ), V[i] ∈ cbags[b] → lo ≤ b := fun b hb' hvb ↦ by
          by_contra hlt
          obtain ⟨xs, _, hreq, hall⟩ := (List.find?_eq_some_iff_append.mp hf1).2
          have hb_len : b < (List.range ℓ).length := by simp [hb']
          have hidx : (List.range ℓ)[b]'hb_len = b := List.getElem_range hb_len
          have hlo_idx : (List.range ℓ)[xs.length]'(by rw [hreq]; simp) = lo := by simp [hreq]
          have hxlen : xs.length < (List.range ℓ).length := by rw [hreq]; simp
          have hxs_eq : xs.length = lo := (List.getElem_range hxlen).symm.trans hlo_idx
          have hb_xs : b ∈ xs := by
            have he : (List.range ℓ)[b]'hb_len = xs[b]'(by omega) := by
              simp [hreq, List.getElem_append_left (show b < xs.length by omega)]
            rw [hidx] at he; rw [he]; exact List.getElem_mem _
          have hbef := hall b hb_xs
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', hvb] at hbef
        have hhi_max : ∀ (b : ℕ) (hb' : b < ℓ), V[i] ∈ cbags[b] → b ≤ hi_b := fun b hb' hvb ↦ by
          by_contra hgt
          obtain ⟨xs, _, hreq, hall⟩ := (List.find?_eq_some_iff_append.mp hf2).2
          have hhi_idx : (List.range ℓ).reverse[xs.length]'(by rw [hreq]; simp) = hi_b := by
            simp [hreq]
          rw [List.getElem_reverse, List.getElem_range] at hhi_idx
          have hpos : ℓ - 1 - b < xs.length := by simp at hhi_idx; omega
          have hb_rev : (List.range ℓ).reverse[ℓ - 1 - b]'(by simp; omega) = b := by
            rw [List.getElem_reverse, List.getElem_range]; simp; omega
          have hb_xs : b ∈ xs := by
            have he : (List.range ℓ).reverse[ℓ - 1 - b]'(by simp; omega) = xs[ℓ - 1 - b] := by
              simp [hreq, List.getElem_append_left hpos]
            rw [hb_rev] at he; rw [he]; exact List.getElem_mem _
          have hbef := hall b hb_xs
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', hvb] at hbef
        simp only [hget_iv, hf1, hf2, Option.getD_some]
        exact ⟨hlo_min hi_b hhi_lt hhi_mem, hhi_lt, fun b hb' ↦
          ⟨fun h ↦ ⟨hlo_min b hb' h, hhi_max b hb' h⟩,
           fun ⟨h1, h2⟩ ↦ hc_int V[i] (List.getElem_mem hi) lo b hi_b hlo_lt hb' hhi_lt
             h1 h2 hlo_mem hhi_mem⟩⟩
  have hmult (x : ℕ) :
      ((Finset.range ivs.length).filter
        fun i ↦ (ivs.getD i (0, 0)).1 ≤ x ∧ x ≤ (ivs.getD i (0, 0)).2).card ≤ bound := by
    rw [hivs_len]
    by_cases hx : x < ℓ
    · let f (i : ℕ) : ℕ := V.getD i 0
      have hcard : ((Finset.range V.length).filter
          fun i ↦ (ivs.getD i (0, 0)).1 ≤ x ∧ x ≤ (ivs.getD i (0, 0)).2).card ≤
          cbags[x].toFinset.card :=
        Finset.card_le_card_of_injOn f
          (fun i hi ↦ by
            obtain ⟨hir, hix⟩ := Finset.mem_filter.mp hi
            have hilt := Finset.mem_range.mp hir
            have hmem := ((hiv_iff hilt).2.2 x hx).mpr hix
            simpa [f, List.getD_eq_getElem?_getD, hilt] using List.mem_toFinset.mpr hmem)
          (fun i₁ h₁ i₂ h₂ heq ↦ by
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
            have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
            simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
              List.getElem?_eq_getElem h2, Option.getD_some] at heq
            exact (hVnd.getElem_inj_iff (hi := h1) (hj := h2)).mp heq)
      exact hcard.trans ((List.toFinset_card_le _).trans (hc_blen cbags[x] (List.getElem_mem hx)).1)
    · have hemp : ((Finset.range V.length).filter
          fun i ↦ (ivs.getD i (0, 0)).1 ≤ x ∧ x ≤ (ivs.getD i (0, 0)).2) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro hi _ h2; have := (hiv_iff hi).2.1; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨hr_len, hr_lt, hr_inj, hr_deg⟩ := PaperLib.SimpleGraph.peelIntervalRankingList_spec bound
    ivs (fun i hi ↦ (hiv_iff (hivs_len ▸ hi)).1) hmult
  set st := initRankedState bound G bags
  have hadj_eq {u w : ℕ} (hu : u ∈ V) (hw : w ∈ V) :
      st.toGraph.toSimpleGraph.Adj u w ↔ G.toSimpleGraph.Adj u w := by
    simp only [RankedState.toGraph, st, initRankedState, Graph.toSimpleGraph_adj, canonicalEdges,
      List.mem_flatMap, List.mem_map, List.mem_filter, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, (⟨_, _, _, ⟨_, h⟩, rfl, rfl⟩ | ⟨_, _, _, ⟨_, h⟩, rfl, rfl⟩)⟩
      · exact h
      · exact ⟨h.1.symm, h.2.symm⟩
    · intro h; exact ⟨h.1, Or.inl ⟨u, hu, w, ⟨hw, h⟩, rfl, rfl⟩⟩
  have hrankOf_idx {i : ℕ} (hi : i < V.length) :
      st.rankOf V[i] = (PaperLib.SimpleGraph.peelIntervalRankingList bound ivs).getD i 0 := by
    let rlist := PaperLib.SimpleGraph.peelIntervalRankingList bound ivs
    let rpairs := (List.range V.length).map fun j ↦ (V.getD j 0, rlist.getD j 0)
    have hfind : (rpairs.find? fun vr ↦ vr.1 == V[i]) = some (V[i], rlist.getD i 0) := by
      have hmem : (V[i], rlist.getD i 0) ∈ rpairs :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp [List.getD_eq_getElem?_getD, hi]⟩
      cases hf : rpairs.find? (fun vr ↦ vr.1 == V[i]) with
      | none =>
        have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some vr =>
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
        have hjlt := List.mem_range.mp hj
        have hveq : V[j] = V[i] := by
          simpa [List.getD_eq_getElem?_getD, hjlt] using List.find?_some hf
        have rfl_j : j = i := hVnd.getElem_inj_iff.mp hveq
        subst rfl_j
        simp [List.getD_eq_getElem?_getD, hi]
    change ((rpairs.find? fun vr ↦ vr.1 == V[i]).map Prod.snd).getD 0 = rlist.getD i 0
    simp [hfind]
  have hrank_lt_all : ∀ u ∈ V, st.rankOf u < 2 * bound := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [hrankOf_idx hi]; exact hr_lt i (hivs_len.symm ▸ hi)
  have hPD_st : st.toGraph.induced.IsPathDecomposition st.bagSet := by
    refine ⟨hℓ_pos, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, RankedState.bagSet,
        Set.mem_ofPred_eq]
      obtain ⟨B, hBm, hvB⟩ := hc_cov v.val v.2
      obtain ⟨b, hb', rfl⟩ := List.getElem_of_mem hBm
      exact ⟨⟨b, hb'⟩, hvB⟩
    · intro u w hadj
      have hG := (hadj_eq u.2 w.2).mp hadj
      obtain ⟨B, hBm, huB, hwB⟩ := hc_edge u.val u.2 w.val w.2 hG
      obtain ⟨b, hb', rfl⟩ := List.getElem_of_mem hBm
      exact ⟨⟨b, hb'⟩, huB, hwB⟩
    · intro a b c hab hbc v ⟨hva, hvc⟩
      exact hc_int v.val v.2 a.val b.val c.val a.isLt b.isLt c.isLt hab hbc hva hvc
  have hN_st : IsNormalizedPathDecomp st.toGraph.induced st.bagSet
      (st.rankFin (2 * bound) (by omega)) := by
    have hoverlap {i j : ℕ} (hi : i < V.length) (hj : j < V.length)
        (hb' : ∃ b : Fin cbags.length, V[i] ∈ cbags[b.val] ∧ V[j] ∈ cbags[b.val]) :
        PaperLib.SimpleGraph.IntervalsOverlap
          (fun u ↦ (ivs.getD u (0, 0)).1) (fun u ↦ (ivs.getD u (0, 0)).2) i j := by
      obtain ⟨b, h1, h2⟩ := hb'
      have ⟨hlo1, hhi1⟩ := ((hiv_iff hi).2.2 b.val b.isLt).mp h1
      have ⟨hlo2, hhi2⟩ := ((hiv_iff hj).2.2 b.val b.isLt).mp h2
      exact PaperLib.SimpleGraph.intervalsOverlap_of_mem ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
    refine ⟨⟨hPD_st, fun b u hu w hw hρeq ↦ Subtype.ext ?_⟩, fun v j hvj ↦ ?_,
      fun b hb_pos hsub ↦ ?_⟩
    · have huV : u.val ∈ V := u.2
      have hwV : w.val ∈ V := w.2
      obtain ⟨iu, hiu, hvu⟩ := List.getElem_of_mem huV
      obtain ⟨iw, hiw, hvw⟩ := List.getElem_of_mem hwV
      have hreq : st.rankOf V[iu] = st.rankOf V[iw] := by
        have hval : st.rankOf u.val % (2 * bound) = st.rankOf w.val % (2 * bound) :=
          congrArg Fin.val hρeq
        rw [← hvu, ← hvw, Nat.mod_eq_of_lt (hrank_lt_all V[iu] (List.getElem_mem hiu)),
          Nat.mod_eq_of_lt (hrank_lt_all V[iw] (List.getElem_mem hiw))] at hval
        exact hval
      rw [hrankOf_idx hiu, hrankOf_idx hiw] at hreq
      have heq_i := hr_inj iu (hivs_len.symm ▸ hiu) iw (hivs_len.symm ▸ hiw)
        (hoverlap hiu hiw ⟨b, hvu.symm ▸ hu, hvw.symm ▸ hw⟩) hreq
      calc u.val = V[iu] := hvu.symm
        _ = V[iw] := by simp [heq_i]
        _ = w.val := hvw
    · classical
      have hvV : v.val ∈ V := v.2
      obtain ⟨iv, hiv, hvv⟩ := List.getElem_of_mem hvV
      have hrv_lt : (PaperLib.SimpleGraph.peelIntervalRankingList bound ivs).getD iv 0 < j.val := by
        have hval : st.rankOf v.val % (2 * bound) < j.val := hvj
        rw [← hvv, Nat.mod_eq_of_lt (hrank_lt_all V[iv] (List.getElem_mem hiv)),
          hrankOf_idx hiv] at hval
        exact hval
      let S := {u : {x // x ∈ st.toGraph.vertices} |
        st.rankFin (2 * bound) (by omega) u = j ∧ ∃ b, v ∈ st.bagSet b ∧ u ∈ st.bagSet b}
      let F := (Finset.range ivs.length).filter fun iw ↦
        (PaperLib.SimpleGraph.peelIntervalRankingList bound ivs).getD iw 0 = j.val ∧
        PaperLib.SimpleGraph.IntervalsOverlap
          (fun u ↦ (ivs.getD u (0, 0)).1) (fun u ↦ (ivs.getD u (0, 0)).2) iv iw
      let Sfin : Finset {x // x ∈ st.toGraph.vertices} := (Set.toFinite S).toFinset
      have hinj : Set.InjOn (fun u : {x // x ∈ st.toGraph.vertices} ↦ V.idxOf u.val)
          (Sfin : Set {x // x ∈ st.toGraph.vertices}) :=
        fun u₁ _ u₂ _ heq ↦ Subtype.ext <| by
          have h1 : V.idxOf u₁.val < V.length :=
            List.idxOf_lt_length_of_mem (show u₁.val ∈ V from u₁.2)
          have h2 : V.idxOf u₂.val < V.length :=
            List.idxOf_lt_length_of_mem (show u₂.val ∈ V from u₂.2)
          calc u₁.val = V[V.idxOf u₁.val] := (List.getElem_idxOf h1).symm
            _ = V[V.idxOf u₂.val] := by simp [heq]
            _ = u₂.val := List.getElem_idxOf h2
      have hS_eq : S = (Sfin : Set _) := (Set.Finite.coe_toFinset _).symm
      change S.ncard ≤ 2
      rw [hS_eq, Set.ncard_coe_finset, ← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card fun _ hmem ↦ ?_).trans
        (hr_deg iv (hivs_len.symm ▸ hiv) j.val j.isLt hrv_lt)
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hρu, b, hvb, hub⟩ := (Set.Finite.mem_toFinset _).mp huS
      have hiu : V.idxOf u.val < V.length := List.idxOf_lt_length_of_mem (show u.val ∈ V from u.2)
      have hget : V[V.idxOf u.val] = u.val := List.getElem_idxOf hiu
      simp only [Finset.mem_filter, Finset.mem_range, hivs_len]
      refine ⟨hiu, ?_, hoverlap hiv hiu ⟨b, hvv.symm ▸ hvb, hget.symm ▸ hub⟩⟩
      rw [← hrankOf_idx hiu, hget]
      have := congrArg Fin.val hρu
      simpa [RankedState.rankFin, Nat.mod_eq_of_lt (hrank_lt_all u.val u.2)] using this
    · -- `cbags = dedupBags V bags` has no bag contained in its immediate predecessor!
      have hnr : ∀ (l acc : List (List ℕ)),
          (∀ (r : ℕ) (hr : r + 1 < acc.length), ∃ u ∈ acc[r + 1], u ∉ acc[r]) →
          (∀ B ∈ l, B <+ V) → (∀ A ∈ acc, A <+ V) →
          let res := l.foldl dedupStep acc
          ∀ (r : ℕ) (hr : r + 1 < res.length), ∃ u ∈ res[r + 1], u ∉ res[r] := by
        intro l; induction l with
        | nil => intro _ h _ _; exact h
        | cons B l ih =>
          intro acc hch hl hacc
          have hp := dedupStep_properties V acc B (hl B List.mem_cons_self) hacc hch
          exact ih _ hp.2.2.2.2.2.2 (fun B' h ↦ hl B' (List.mem_cons_of_mem _ h)) hp.2.1
      have hb_pos' : 1 ≤ b.val := hb_pos
      have hb_lt2 : b.val < cbags.length := b.isLt
      have hcb_def : cbags = (bags.map fun B ↦ V.filter B.elem).foldl dedupStep [] := rfl
      obtain ⟨u, hub, hun⟩ := hnr (bags.map fun B ↦ V.filter B.elem) []
        (by intro _ hr; simp at hr) (by intro B hB; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hB; simp)
        (by simp) (b.val - 1) (by rw [← hcb_def]; omega)
      have huV : u ∈ V := (hc_sub _ (List.getElem_mem _)).subset hub
      have hmem : (⟨u, huV⟩ : {x // x ∈ st.toGraph.vertices}) ∈ st.bagSet b := by
        change u ∈ ((bags.map fun B ↦ V.filter B.elem).foldl dedupStep [])[b.val]
        convert hub using 2
        simp [Nat.sub_add_cancel hb_pos']
      exact hun (hsub hmem)
  refine ⟨⟨List.Sublist.refl V, hVnd, ?_, hc_sub, hc_len, ?_, hrank_lt_all, hN_st⟩,
    ⟨{ toFun := fun x ↦ ⟨x.val, Graph.mem_distinctVertices.mpr x.2⟩
       invFun := fun y ↦ ⟨y.val, Graph.mem_distinctVertices.mp y.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_rel_iff' := fun {a b} ↦ hadj_eq (Graph.mem_distinctVertices.mpr a.2)
         (Graph.mem_distinctVertices.mpr b.2) }⟩⟩
  · refine List.flatMap_congr fun u hu ↦ ?_
    congr 1; refine List.filter_congr fun w hw ↦ ?_
    exact Bool.eq_iff_iff.mpr ((Graph.adjBool_eq_true_iff _ _ _).trans
      ((hadj_eq hu hw).symm.trans (Graph.adjBool_eq_true_iff _ _ _).symm))
  · have hrmap : (st.ranks.map Prod.fst) = V :=
      List.ext_getElem (by simp [st, initRankedState, V]) fun i h1 h2 ↦ by
        change (((List.range V.length).map fun k ↦
          (V.getD k 0, (PaperLib.SimpleGraph.peelIntervalRankingList bound ivs).getD k 0)).map
            Prod.fst)[i] = V[i]
        simp [List.getD_eq_getElem?_getD, h2]
    exact hrmap ▸ List.Sublist.refl V

/-! ### Saturating threshold arithmetic, executable block isomorphism, and greedy splicing -/

/-- Saturating multiplication `min cap (a * b)`. -/
@[expose] def satMul (cap a b : ℕ) : ℕ := min cap (a * b)

/-- Below-cap exactness of `satMul`: when `a * b ≤ cap`, `satMul cap a b = a * b`. -/
theorem satMul_of_le {cap a b : ℕ} (h : a * b ≤ cap) : satMul cap a b = a * b :=
  min_eq_right h

/-- Saturating base-`2` power `min cap (2 ^ e)`, computed in at most `cap` doubling steps. -/
@[expose] def satPow2 (cap e : ℕ) : ℕ :=
  (fun x ↦ min cap (x + x))^[min cap e] (min cap 1)

/-- Exact identity `satPow2 cap e = min cap (2 ^ e)`. -/
theorem satPow2_eq (cap e : ℕ) : satPow2 cap e = min cap (2 ^ e) := by
  have hiter : ∀ k : ℕ, (fun x ↦ min cap (x + x))^[k] (min cap 1) = min cap (2 ^ k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.pow_succ]
      by_cases h : cap ≤ 2 ^ k
      · rw [min_eq_left h, min_eq_left (by omega : cap ≤ cap + cap),
          min_eq_left (by omega : cap ≤ 2 ^ k * 2)]
      · rw [min_eq_right (by omega : 2 ^ k ≤ cap)]; congr 1; omega
  rw [satPow2, hiter]
  rcases le_or_gt cap e with h | h
  · rw [min_eq_left h]
    have h1 : cap ≤ 2 ^ cap := Nat.lt_two_pow_self.le
    have h2 : cap ≤ 2 ^ e := h1.trans (Nat.pow_le_pow_right (by omega) h)
    rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_right h.le]

/-- Saturating evaluation of `pathwidthDelta r q i`, capped at `cap` at every step. -/
@[expose] def satDelta (r cap q : ℕ) : ℕ → ℕ
  | 0 => min cap (3 * r)
  | 1 => min cap (3 * r)
  | i + 2 =>
    satPow2 cap (satPow2 cap
      (satMul cap (satDelta r cap q (i + 1))
        (satPow2 cap (satMul cap (20 * r ^ 2) q))))

/-- Exact identity `satDelta r cap q i = min cap (pathwidthDelta r q i)`. -/
theorem satDelta_eq (r cap q : ℕ) : ∀ i : ℕ, satDelta r cap q i = min cap (pathwidthDelta r q i)
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    have hmul_min (a b : ℕ) : min cap (min cap a * min cap b) = min cap (a * b) := by
      rcases le_or_gt cap a with ha | ha <;> rcases le_or_gt cap b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]
        rcases Nat.eq_zero_or_pos cap with rfl | hc
        · simp
        · rw [min_eq_left (Nat.le_mul_of_pos_right cap hc),
            min_eq_left (ha.trans (Nat.le_mul_of_pos_right a (by omega)))]
      · rw [min_eq_left ha, min_eq_right hb.le]
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · simp
        · rw [min_eq_left (Nat.le_mul_of_pos_right cap hb0),
            min_eq_left (ha.trans (Nat.le_mul_of_pos_right a hb0))]
      · rw [min_eq_right ha.le, min_eq_left hb]
        rcases Nat.eq_zero_or_pos a with rfl | ha0
        · simp
        · rw [min_eq_left (Nat.le_mul_of_pos_left cap ha0),
            min_eq_left (hb.trans (Nat.le_mul_of_pos_left b ha0))]
      · rw [min_eq_right ha.le, min_eq_right hb.le]
    have hpow_min (e : ℕ) : min cap (2 ^ min cap e) = min cap (2 ^ e) := by
      rcases le_or_gt cap e with h | h
      · rw [min_eq_left h, min_eq_left Nat.lt_two_pow_self.le,
          min_eq_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) h))]
      · rw [min_eq_right h.le]
    have hexp : 20 * r ^ 2 * q = 20 * q * r ^ 2 := by ring
    dsimp only [satDelta, satMul]
    rw [pathwidthDelta_succ_of_pos (Nat.succ_pos i)]
    calc satPow2 cap (satPow2 cap
          (min cap (satDelta r cap q (i + 1) * satPow2 cap (min cap (20 * r ^ 2 * q)))))
        = min cap (2 ^ min cap (2 ^ min cap
            (min cap (pathwidthDelta r q (i + 1)) *
              min cap (2 ^ min cap (20 * r ^ 2 * q))))) := by
          rw [satPow2_eq, satPow2_eq, satPow2_eq, satDelta_eq r cap q (i + 1)]
      _ = min cap (2 ^ min cap (2 ^ min cap
            (pathwidthDelta r q (i + 1) * 2 ^ (20 * q * r ^ 2)))) := by
          rw [hpow_min (20 * r ^ 2 * q), hexp, hmul_min]
      _ = min cap (2 ^ 2 ^ (pathwidthDelta r q (i + 1) * 2 ^ (20 * q * r ^ 2))) := by
          rw [hpow_min (pathwidthDelta r q (i + 1) * 2 ^ (20 * q * r ^ 2)), hpow_min]

/-- Exact capped threshold identity `satMul cap (3 * r) (satDelta r cap q j) =
min cap (3 * r * pathwidthDelta r q j)` for `1 ≤ r`. -/
theorem satMul_satDelta_eq (r cap q j : ℕ) (hr : 1 ≤ r) :
    satMul cap (3 * r) (satDelta r cap q j) = min cap (3 * r * pathwidthDelta r q j) := by
  rw [satDelta_eq, satMul]
  rcases le_or_gt cap (pathwidthDelta r q j) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.le_mul_of_pos_left cap (by omega)),
      min_eq_left (h.trans (Nat.le_mul_of_pos_left _ (by omega)))]
  · rw [min_eq_right h.le]

/-- Executable canonical block map from `[a₁, b₁]` to `[a₂, a₂ + (b₁ - a₁)]`. -/
@[expose] def execBlockMap (st : RankedState) (a₁ b₁ a₂ u : ℕ) : ℕ :=
  match (List.range (b₁ - a₁ + 1)).find? fun d ↦ (st.bags.getD (a₁ + d) []).elem u with
  | none => u
  | some d => ((st.bags.getD (a₂ + d) []).find? fun w ↦ st.rankOf w == st.rankOf u).getD u

/-- On any valid `RankedState`, `execBlockMap` agrees identically with `canonicalBlockMap`. -/
theorem execBlockMap_eq_canonicalBlockMap {r : ℕ} {hr : 1 ≤ r} {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) {a₁ b₁ a₂ b₂ : ℕ}
    (hp : HasSameRankProfile st.bagSet (st.rankFin r hr) a₁ b₁ a₂ b₂)
    (x : {u // u ∈ st.toGraph.vertices}) :
    execBlockMap st a₁ b₁ a₂ x.val =
      (canonicalBlockMap st.bagSet (st.rankFin r hr) hp x).val := by
  have hR := hv.isNormalized.isRanked
  have ha1_le := hp.le_one; have ha2_le := hp.le_two
  have hb1 := hp.lt_one; have hb2 := hp.lt_two; have hsp := hp.span_eq
  have hbag_get {j : ℕ} (hj : j < st.bags.length) {u : ℕ} :
      u ∈ st.bags.getD j [] ↔ ∃ hu : u ∈ st.verts,
        (⟨u, hu⟩ : {y // y ∈ st.toGraph.vertices}) ∈ st.bagSet ⟨j, hj⟩ := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      RankedState.mem_bagSet_iff]
    exact ⟨fun h ↦ ⟨(hv.bags_sub _ (List.getElem_mem hj)).subset h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  unfold execBlockMap
  by_cases hx_blk : x ∈ blockVertexSet st.bagSet a₁ b₁
  · obtain ⟨j, hj1, hj2, hxj⟩ := hx_blk
    let d₀ := j.val - a₁
    have hd₀ : (st.bags.getD (a₁ + d₀) []).elem x.val = true := by
      refine List.elem_eq_true_of_mem ((hbag_get (by omega)).mpr ⟨x.2, ?_⟩)
      convert hxj using 2; exact Fin.ext (by dsimp [d₀]; omega)
    cases hf1 : (List.range (b₁ - a₁ + 1)).find?
        (fun d ↦ (st.bags.getD (a₁ + d) []).elem x.val) with
    | none =>
      have h0 := List.find?_eq_none.mp hf1 d₀ (List.mem_range.mpr (by omega))
      exact absurd hd₀ (by simpa using h0)
    | some d =>
      have hd_le : d ≤ b₁ - a₁ := by
        have := List.mem_range.mp (List.mem_of_find?_eq_some hf1); omega
      have hfs1 : (st.bags.getD (a₁ + d) []).elem x.val = true :=
        @List.find?_some _ (fun d ↦ (st.bags.getD (a₁ + d) []).elem x.val) _ _ hf1
      have hxd : x ∈ st.bagSet ⟨a₁ + d, by omega⟩ :=
        ((hbag_get (by omega)).mp (List.mem_of_elem_eq_true hfs1)).2
      obtain ⟨hcm, hcρ⟩ := canonicalBlockMap_mem_and_rank hR hp hd_le hxd
      set y := canonicalBlockMap st.bagSet (st.rankFin r hr) hp x
      have hy_mem : y.val ∈ st.bags.getD (a₂ + d) [] := (hbag_get (by omega)).mpr ⟨y.2, hcm⟩
      have hy_rk : (st.rankOf y.val == st.rankOf x.val) = true := beq_iff_eq.mpr <| by
        rw [← hv.rankFin_val y, ← hv.rankFin_val x]; exact congrArg Fin.val hcρ
      cases hf2 : (st.bags.getD (a₂ + d) []).find? (fun w ↦ st.rankOf w == st.rankOf x.val) with
      | none =>
        have h0 := List.find?_eq_none.mp hf2 y.val hy_mem
        exact absurd hy_rk (by simpa using h0)
      | some w =>
        change ((List.find? (fun w ↦ st.rankOf w == st.rankOf x.val)
          (st.bags.getD (a₂ + d) [])).getD x.val) = y.val
        rw [hf2]; dsimp only [Option.getD]
        obtain ⟨hwV, hwm⟩ := (hbag_get (by omega)).mp (List.mem_of_find?_eq_some hf2)
        have hwρ : st.rankFin r hr ⟨w, hwV⟩ = st.rankFin r hr y := Fin.ext <| by
          rw [hv.rankFin_val, hv.rankFin_val, beq_iff_eq.mp
            (@List.find?_some _ (fun w ↦ st.rankOf w == st.rankOf x.val) _ _ hf2),
            ← hv.rankFin_val x, ← hv.rankFin_val y]
          exact (congrArg Fin.val hcρ).symm
        exact congrArg Subtype.val (hR.bag_injOn _ hwm hcm hwρ)
  · cases hf1 : (List.range (b₁ - a₁ + 1)).find?
        (fun d ↦ (st.bags.getD (a₁ + d) []).elem x.val) with
    | none => rw [canonicalBlockMap_of_notMem st.bagSet (st.rankFin r hr) hp hx_blk]
    | some d =>
      have hd_le : d ≤ b₁ - a₁ := by
        have := List.mem_range.mp (List.mem_of_find?_eq_some hf1); omega
      have hfs1 : (st.bags.getD (a₁ + d) []).elem x.val = true :=
        @List.find?_some _ (fun d ↦ (st.bags.getD (a₁ + d) []).elem x.val) _ _ hf1
      have hxd : x ∈ st.bagSet ⟨a₁ + d, by omega⟩ :=
        ((hbag_get (show a₁ + d < st.bags.length by omega)).mp
          (List.mem_of_elem_eq_true hfs1)).2
      exact absurd ⟨⟨a₁ + d, by omega⟩, by dsimp; omega, by dsimp; omega, hxd⟩ hx_blk

/-- Executable polynomial-time decider for `IsBlockIsomorphic` on a ranked decomposition `st`. -/
@[expose] def isBlockIsoBool (r : ℕ) (st : RankedState) (Tlist : List ℕ) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  let ℓ := st.bags.length
  let span := b₁ - a₁
  decide (a₁ ≤ b₁) && decide (a₂ ≤ b₂) && decide (b₁ < ℓ) && decide (b₂ < ℓ) &&
  (b₁ - a₁ == b₂ - a₂) &&
  ((List.range (span + 1)).all fun d ↦ (List.range r).all fun i ↦
    ((st.bags.getD (a₁ + d) []).any fun u ↦ st.rankOf u == i) ==
    ((st.bags.getD (a₂ + d) []).any fun w ↦ st.rankOf w == i)) &&
  ((List.range span).all fun d' ↦
    let d := d' + 1
    (List.range r).all fun i ↦
      ((st.bags.getD (a₁ + d) []).any fun u ↦
        (st.rankOf u == i) && !(st.bags.getD (a₁ + d - 1) []).elem u) ==
      ((st.bags.getD (a₂ + d) []).any fun w ↦
        (st.rankOf w == i) && !(st.bags.getD (a₂ + d - 1) []).elem w)) &&
  (let inBlk (a : ℕ) (u : ℕ) : Bool :=
     Tlist.elem u || (List.range (span + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u
   let sub₁ := st.verts.filter (inBlk a₁)
   let sub₂ := st.verts.filter (inBlk a₂)
   let f := execBlockMap st a₁ b₁ a₂
   (sub₁.length == sub₂.length) &&
   (sub₁.all fun u ↦ sub₂.elem (f u)) &&
   (sub₁.all fun u₁ ↦ sub₁.all fun u₂ ↦ decide (u₁ = u₂) || (f u₁ != f u₂)) &&
   (Tlist.all fun t ↦ f t == t) &&
   (sub₁.all fun u₁ ↦ sub₁.all fun u₂ ↦
     st.toGraph.adjBool u₁ u₂ == st.toGraph.adjBool (f u₁) (f u₂)))

/-- Exact equivalence between `isBlockIsoBool` and `IsBlockIsomorphic`. -/
theorem isBlockIsoBool_eq_true_iff {r : ℕ} {hr : 1 ≤ r} {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) {Tlist : List ℕ} (hT_sub : ∀ t ∈ Tlist, t ∈ st.verts)
    (a₁ b₁ a₂ b₂ : ℕ) :
    let T : Fin Tlist.length → {u // u ∈ st.toGraph.vertices} :=
      fun i ↦ ⟨Tlist[i.val], hT_sub _ (List.getElem_mem i.isLt)⟩
    isBlockIsoBool r st Tlist a₁ b₁ a₂ b₂ = true ↔
      IsBlockIsomorphic st.toGraph.induced T st.bagSet (st.rankFin r hr) a₁ b₁ a₂ b₂ := by
  intro T
  classical
  have hR := hv.isNormalized.isRanked
  have hele : ∀ {l : List ℕ} {x : ℕ}, (l.elem x = true ↔ x ∈ l) :=
    fun {_ _} ↦ ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩
  have hele_f : ∀ {l : List ℕ} {x : ℕ}, (l.elem x = false ↔ x ∉ l) :=
    fun {_ _} ↦ ⟨fun h hm ↦ Bool.noConfusion (h.symm.trans (List.elem_eq_true_of_mem hm)),
      fun h ↦ Bool.eq_false_iff.mpr fun ht ↦ h (List.mem_of_elem_eq_true ht)⟩
  have hT_mem (x : {u // u ∈ st.toGraph.vertices}) :
      x ∈ terminalSet T ↔ x.val ∈ Tlist := by
    simp only [mem_terminalSet_iff, T, Subtype.ext_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
      fun hm ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hm; ⟨⟨i, hi⟩, heq⟩⟩
  have hbag_get {j : ℕ} (hj : j < st.bags.length) {u : ℕ} :
      u ∈ st.bags.getD j [] ↔ ∃ hu : u ∈ st.verts, (⟨u, hu⟩ : {x // x ∈ st.toGraph.vertices}) ∈
        st.bagSet ⟨j, hj⟩ := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      RankedState.bagSet, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(hv.bags_sub _ (List.getElem_mem hj)).subset h, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hbag_get' {j : ℕ} (hj : j < st.bags.length) (u : ℕ) :
      u ∈ st.bags.getD j [] ↔ ∃ hu : u ∈ st.verts, (⟨u, hu⟩ : {x // x ∈ st.toGraph.vertices}) ∈
        st.bagSet ⟨j, hj⟩ := hbag_get hj
  have hmap_eq (hp : HasSameRankProfile st.bagSet (st.rankFin r hr) a₁ b₁ a₂ b₂)
      (x : {u // u ∈ st.toGraph.vertices}) :
      execBlockMap st a₁ b₁ a₂ x.val =
        (canonicalBlockMap st.bagSet (st.rankFin r hr) hp x).val :=
    execBlockMap_eq_canonicalBlockMap hv hp x
  -- Convert boolean conjunctions ↔ `HasSameRankProfile` + graph isomorphism!
  have hprofile_iff :
      (a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ b₁ < st.bags.length ∧ b₂ < st.bags.length ∧ b₁ - a₁ = b₂ - a₂ ∧
       ((List.range (b₁ - a₁ + 1)).all fun d ↦ (List.range r).all fun i ↦
         ((st.bags.getD (a₁ + d) []).any fun u ↦ st.rankOf u == i) ==
         ((st.bags.getD (a₂ + d) []).any fun w ↦ st.rankOf w == i)) = true ∧
       ((List.range (b₁ - a₁)).all fun d' ↦
         let d := d' + 1
         (List.range r).all fun i ↦
           ((st.bags.getD (a₁ + d) []).any fun u ↦
             (st.rankOf u == i) && !(st.bags.getD (a₁ + d - 1) []).elem u) ==
           ((st.bags.getD (a₂ + d) []).any fun w ↦
             (st.rankOf w == i) && !(st.bags.getD (a₂ + d - 1) []).elem w)) = true) ↔
      HasSameRankProfile st.bagSet (st.rankFin r hr) a₁ b₁ a₂ b₂ := by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, hp1, hp2⟩
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hp1 hp2
      refine ⟨h1, h3, h2, h4, h5, fun d hd i ↦ ?_, fun d hd1 hd i ↦ ?_⟩
      · have h := Bool.eq_iff_iff.mp (hp1 d (by omega) i.val i.isLt)
        simp only [List.any_eq_true, beq_iff_eq, hbag_get' (show a₁ + d < _ by omega),
          hbag_get' (show a₂ + d < _ by omega)] at h
        exact ⟨fun ⟨x, hxm, hxρ⟩ ↦
            let ⟨w, ⟨hwV, hwm⟩, hwρ⟩ := h.mp ⟨x.val, ⟨x.2, hxm⟩,
              (hv.rankFin_val x).symm.trans (congrArg Fin.val hxρ)⟩
            ⟨⟨w, hwV⟩, hwm, Fin.ext ((hv.rankFin_val ⟨w, hwV⟩).trans hwρ)⟩,
          fun ⟨y, hym, hyρ⟩ ↦
            let ⟨u, ⟨huV, hum⟩, huρ⟩ := h.mpr ⟨y.val, ⟨y.2, hym⟩,
              (hv.rankFin_val y).symm.trans (congrArg Fin.val hyρ)⟩
            ⟨⟨u, huV⟩, hum, Fin.ext ((hv.rankFin_val ⟨u, huV⟩).trans huρ)⟩⟩
      · have h := Bool.eq_iff_iff.mp (hp2 (d - 1) (by omega) i.val i.isLt)
        have hd_eq : d - 1 + 1 = d := by omega
        rw [hd_eq] at h
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hele_f,
          hbag_get' (show a₁ + d < _ by omega), hbag_get' (show a₂ + d < _ by omega),
          hbag_get' (show a₁ + d - 1 < _ by omega), hbag_get' (show a₂ + d - 1 < _ by omega)] at h
        have hidx1 : (⟨a₁ + d - 1, by omega⟩ : Fin st.bags.length) = ⟨a₁ + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        have hidx2 : (⟨a₂ + d - 1, by omega⟩ : Fin st.bags.length) = ⟨a₂ + (d - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc hd1 _)
        constructor
        · rintro ⟨x, hxm, hxρ, hxn⟩
          obtain ⟨w, ⟨hwV, hwm⟩, hwρ, hwn⟩ := h.mp ⟨x.val, ⟨x.2, hxm⟩,
            (hv.rankFin_val x).symm.trans (congrArg Fin.val hxρ),
            fun ⟨_, hp'⟩ ↦ hxn (hidx1 ▸ hp')⟩
          exact ⟨⟨w, hwV⟩, hwm, Fin.ext ((hv.rankFin_val ⟨w, hwV⟩).trans hwρ),
            fun hp' ↦ hwn ⟨hwV, hidx2.symm ▸ hp'⟩⟩
        · rintro ⟨y, hym, hyρ, hyn⟩
          obtain ⟨u, ⟨huV, hum⟩, huρ, hun⟩ := h.mpr ⟨y.val, ⟨y.2, hym⟩,
            (hv.rankFin_val y).symm.trans (congrArg Fin.val hyρ),
            fun ⟨_, hp'⟩ ↦ hyn (hidx2 ▸ hp')⟩
          exact ⟨⟨u, huV⟩, hum, Fin.ext ((hv.rankFin_val ⟨u, huV⟩).trans huρ),
            fun hp' ↦ hun ⟨huV, hidx1.symm ▸ hp'⟩⟩
    · rintro ⟨h1, h3, h2, h4, h5, hri, hfi⟩
      refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
      · simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
        intro d hd i hi
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, beq_iff_eq, hbag_get' (show a₁ + d < _ by omega),
          hbag_get' (show a₂ + d < _ by omega)]
        have hr' := hri d (by omega) ⟨i, hi⟩
        exact ⟨fun ⟨u, ⟨huV, hum⟩, huρ⟩ ↦
            let ⟨y, hym, hyρ⟩ := hr'.mp ⟨⟨u, huV⟩, hum,
              Fin.ext ((hv.rankFin_val ⟨u, huV⟩).trans huρ)⟩
            ⟨y.val, ⟨y.2, hym⟩, (hv.rankFin_val y).symm.trans (congrArg Fin.val hyρ)⟩,
          fun ⟨w, ⟨hwV, hwm⟩, hwρ⟩ ↦
            let ⟨x, hxm, hxρ⟩ := hr'.mpr ⟨⟨w, hwV⟩, hwm,
              Fin.ext ((hv.rankFin_val ⟨w, hwV⟩).trans hwρ)⟩
            ⟨x.val, ⟨x.2, hxm⟩, (hv.rankFin_val x).symm.trans (congrArg Fin.val hxρ)⟩⟩
      · simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
        intro d' hd' i hi
        apply Bool.eq_iff_iff.mpr
        have hlt1 : a₁ + (d' + 1) < st.bags.length :=
          (Nat.add_le_add_left (Nat.succ_le_of_lt hd') a₁).trans_lt
            ((Nat.add_sub_of_le h1).trans_lt h3)
        have hlt2 : a₂ + (d' + 1) < st.bags.length :=
          (Nat.add_le_add_left (Nat.succ_le_of_lt (h5 ▸ hd')) a₂).trans_lt
            ((Nat.add_sub_of_le h2).trans_lt h4)
        have hlt3 : a₁ + d' < st.bags.length := (Nat.lt_succ_self _).trans hlt1
        have hlt4 : a₂ + d' < st.bags.length := (Nat.lt_succ_self _).trans hlt2
        have he1 : a₁ + (d' + 1) - 1 = a₁ + d' := Nat.add_succ_sub_one a₁ d'
        have he2 : a₂ + (d' + 1) - 1 = a₂ + d' := Nat.add_succ_sub_one a₂ d'
        have hf' := hfi (d' + 1) (Nat.succ_pos d') (Nat.succ_le_of_lt hd') ⟨i, hi⟩
        have hidx1 : (⟨a₁ + (d' + 1) - 1, by omega⟩ : Fin st.bags.length) = ⟨a₁ + d', hlt3⟩ :=
          Fin.ext he1
        have hidx2 : (⟨a₂ + (d' + 1) - 1, by omega⟩ : Fin st.bags.length) = ⟨a₂ + d', hlt4⟩ :=
          Fin.ext he2
        rw [he1, he2]; rw [hidx1, hidx2] at hf'
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', hele_f,
          hbag_get' hlt1, hbag_get' hlt2, hbag_get' hlt3, hbag_get' hlt4]
        exact ⟨fun ⟨u, ⟨huV, hum⟩, huρ, hun⟩ ↦
            let ⟨y, hym, hyρ, hyn⟩ := hf'.mp ⟨⟨u, huV⟩, hum,
              Fin.ext ((hv.rankFin_val ⟨u, huV⟩).trans huρ), fun hp' ↦ hun ⟨huV, hp'⟩⟩
            ⟨y.val, ⟨y.2, hym⟩, (hv.rankFin_val y).symm.trans (congrArg Fin.val hyρ),
              fun ⟨_, hp'⟩ ↦ hyn hp'⟩,
          fun ⟨w, ⟨hwV, hwm⟩, hwρ, hwn⟩ ↦
            let ⟨x, hxm, hxρ, hxn⟩ := hf'.mpr ⟨⟨w, hwV⟩, hwm,
              Fin.ext ((hv.rankFin_val ⟨w, hwV⟩).trans hwρ), fun hp' ↦ hwn ⟨hwV, hp'⟩⟩
            ⟨x.val, ⟨x.2, hxm⟩, (hv.rankFin_val x).symm.trans (congrArg Fin.val hxρ),
              fun ⟨_, hp'⟩ ↦ hxn hp'⟩⟩
  unfold isBlockIsoBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, hp1, hp2, hlen_eq, hmaps, hinj, hTfix, hadj_pres⟩
    have h5' := beq_iff_eq.mp h5
    have hp := hprofile_iff.mp ⟨h1, h2, h3, h4, h5', hp1, hp2⟩
    let sub₁ := st.verts.filter fun u ↦ Tlist.elem u ||
      (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a₁ + d) []).elem u
    let sub₂ := st.verts.filter fun u ↦ Tlist.elem u ||
      (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a₂ + d) []).elem u
    have hsub_iff (a b : ℕ) (ha_le : a ≤ b) (hab : b - a = b₁ - a₁) (hb : b < st.bags.length)
        (x : {u // u ∈ st.toGraph.vertices}) :
        x ∈ blockSubgraphSet T st.bagSet a b ↔
          x.val ∈ st.verts.filter (fun u ↦ Tlist.elem u ||
            (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u) := by
      have hxV : x.val ∈ st.verts := x.2
      simp only [List.mem_filter, hxV, true_and, Bool.or_eq_true, hele,
        List.any_eq_true, List.mem_range]
      refine or_congr (hT_mem x) ⟨fun ⟨j, hj1, hj2, hxj⟩ ↦ ⟨j.val - a, by omega,
          (hbag_get (by omega)).mpr ⟨x.2, by convert hxj using 2; exact Fin.ext (by dsimp; omega)⟩⟩,
        fun ⟨d, hd, hxd⟩ ↦ ⟨⟨a + d, by omega⟩, by dsimp; omega, by dsimp; omega,
          ((hbag_get (by omega)).mp hxd).2⟩⟩
    let S₁ := blockSubgraphSet T st.bagSet a₁ b₁
    let S₂ := blockSubgraphSet T st.bagSet a₂ b₂
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      beq_iff_eq, hele] at hmaps hinj hTfix hadj_pres
    let toF (a : S₁) : S₂ := by
      have ha1 := (hsub_iff a₁ b₁ h1 rfl h3 a.1).mp a.2
      have hfa2 := hmaps a.1.val ha1
      have hfaV : execBlockMap st a₁ b₁ a₂ a.1.val ∈ st.verts := (List.mem_filter.mp hfa2).1
      exact ⟨⟨_, hfaV⟩, (hsub_iff a₂ b₂ h2 h5'.symm h4 ⟨_, hfaV⟩).mpr hfa2⟩
    have htoF_inj : Function.Injective toF := fun a b heq ↦ Subtype.ext <| Subtype.ext <| by
      have ha1 := (hsub_iff a₁ b₁ h1 rfl h3 a.1).mp a.2
      have hb1 := (hsub_iff a₁ b₁ h1 rfl h3 b.1).mp b.2
      exact (hinj a.1.val ha1 b.1.val hb1).resolve_right (not_not.mpr (congrArg (·.1.val) heq))
    have hcard_eq : Fintype.card S₁ = Fintype.card S₂ := by
      classical
      have hc (a b : ℕ) (ha_le : a ≤ b) (hab : b - a = b₁ - a₁) (hb : b < st.bags.length) :
          Fintype.card (blockSubgraphSet T st.bagSet a b) =
            (st.verts.filter fun u ↦ Tlist.elem u ||
              (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u).length := by
        let l := st.verts.filter fun u ↦ Tlist.elem u ||
          (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u
        have hnd : l.Nodup := hv.verts_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun (x : blockSubgraphSet T st.bagSet a b) ↦
              (⟨x.1.val, List.mem_toFinset.mpr ((hsub_iff a b ha_le hab hb x.1).mp x.2)⟩ :
                l.toFinset)
            invFun := fun (y : l.toFinset) ↦
              let hy := List.mem_toFinset.mp y.2
              ⟨⟨y.1, (List.mem_filter.mp hy).1⟩, (hsub_iff a b ha_le hab hb _).mpr hy⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hc a₁ b₁ h1 rfl h3, hc a₂ b₂ h2 h5'.symm h4, beq_iff_eq.mp hlen_eq]
    have htoF_bij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩
    let e := Equiv.ofBijective toF htoF_bij
    refine ⟨hp, { toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ },
      fun a ↦ Subtype.ext (hmap_eq hp a.1),
      fun i ↦ Subtype.ext (Subtype.ext (hTfix Tlist[i.val] (List.getElem_mem i.isLt)))⟩
    have ha1 := (hsub_iff a₁ b₁ h1 rfl h3 a.1).mp a.2
    have hb1 := (hsub_iff a₁ b₁ h1 rfl h3 b.1).mp b.2
    have := Bool.eq_iff_iff.mp (hadj_pres a.1.val ha1 b.1.val hb1)
    simp only [Graph.adjBool_eq_true_iff] at this
    exact this.symm
  · rintro ⟨hp, iso, hiso, hTiso⟩
    obtain ⟨h1, h2, h3, h4, h5, hp1, hp2⟩ := hprofile_iff.mpr hp
    have hsub_iff (a b : ℕ) (ha_le : a ≤ b) (hab : b - a = b₁ - a₁) (hb : b < st.bags.length)
        (x : {u // u ∈ st.toGraph.vertices}) :
        x ∈ blockSubgraphSet T st.bagSet a b ↔
          x.val ∈ st.verts.filter (fun u ↦ Tlist.elem u ||
            (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u) := by
      have hxV : x.val ∈ st.verts := x.2
      simp only [List.mem_filter, hxV, true_and, Bool.or_eq_true, hele,
        List.any_eq_true, List.mem_range]
      refine or_congr (hT_mem x) ⟨fun ⟨j, hj1, hj2, hxj⟩ ↦ ⟨j.val - a, by omega,
          (hbag_get (by omega)).mpr ⟨x.2, by convert hxj using 2; exact Fin.ext (by dsimp; omega)⟩⟩,
        fun ⟨d, hd, hxd⟩ ↦ ⟨⟨a + d, by omega⟩, by dsimp; omega, by dsimp; omega,
          ((hbag_get (by omega)).mp hxd).2⟩⟩
    have hiso_val (a : blockSubgraphSet T st.bagSet a₁ b₁) :
        execBlockMap st a₁ b₁ a₂ a.1.val = (iso a).1.val :=
      (hmap_eq hp a.1).trans (congrArg Subtype.val (hiso a)).symm
    refine ⟨h1, h2, h3, h4, beq_iff_eq.mpr h5, hp1, hp2, beq_iff_eq.mpr ?_, ?_, ?_, ?_, ?_⟩
    · classical
      have hc (a b : ℕ) (ha_le : a ≤ b) (hab : b - a = b₁ - a₁) (hb : b < st.bags.length) :
          (st.verts.filter fun u ↦ Tlist.elem u ||
            (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u).length =
          Fintype.card (blockSubgraphSet T st.bagSet a b) := by
        let l := st.verts.filter fun u ↦ Tlist.elem u ||
          (List.range (b₁ - a₁ + 1)).any fun d ↦ (st.bags.getD (a + d) []).elem u
        rw [← List.toFinset_card_of_nodup (hv.verts_nodup.filter _), ← Fintype.card_coe]
        exact (Fintype.card_congr
          { toFun := fun (x : blockSubgraphSet T st.bagSet a b) ↦
              (⟨x.1.val, List.mem_toFinset.mpr ((hsub_iff a b ha_le hab hb x.1).mp x.2)⟩ :
                l.toFinset)
            invFun := fun (y : l.toFinset) ↦
              let hy := List.mem_toFinset.mp y.2
              ⟨⟨y.1, (List.mem_filter.mp hy).1⟩, (hsub_iff a b ha_le hab hb _).mpr hy⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).symm
      rw [hc a₁ b₁ h1 rfl h3, hc a₂ b₂ h2 h5.symm h4]
      exact Fintype.card_congr iso.toEquiv
    · simp only [List.all_eq_true, hele]
      intro u hu
      let x : blockSubgraphSet T st.bagSet a₁ b₁ :=
        ⟨⟨u, (List.mem_filter.mp hu).1⟩, (hsub_iff a₁ b₁ h1 rfl h3 _).mpr hu⟩
      rw [hiso_val x]
      exact (hsub_iff a₂ b₂ h2 h5.symm h4 (iso x).1).mp (iso x).2
    · simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      intro u₁ hu₁ u₂ hu₂
      by_cases heq : u₁ = u₂
      · exact Or.inl heq
      · refine Or.inr fun hfeq ↦ heq ?_
        let x₁ : blockSubgraphSet T st.bagSet a₁ b₁ :=
          ⟨⟨u₁, (List.mem_filter.mp hu₁).1⟩, (hsub_iff a₁ b₁ h1 rfl h3 _).mpr hu₁⟩
        let x₂ : blockSubgraphSet T st.bagSet a₁ b₁ :=
          ⟨⟨u₂, (List.mem_filter.mp hu₂).1⟩, (hsub_iff a₁ b₁ h1 rfl h3 _).mpr hu₂⟩
        rw [hiso_val x₁, hiso_val x₂] at hfeq
        exact congrArg (·.1.val) (iso.injective (Subtype.ext (Subtype.ext hfeq)))
    · simp only [List.all_eq_true, beq_iff_eq]
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have heq_t := hiso_val (blockTerminals T st.bagSet a₁ b₁ ⟨i, hi⟩)
      exact heq_t.trans (congrArg (·.1.val) (hTiso ⟨i, hi⟩))
    · simp only [List.all_eq_true, beq_iff_eq]
      intro u₁ hu₁ u₂ hu₂
      apply Bool.eq_iff_iff.mpr
      simp only [Graph.adjBool_eq_true_iff]
      let x₁ : blockSubgraphSet T st.bagSet a₁ b₁ :=
        ⟨⟨u₁, (List.mem_filter.mp hu₁).1⟩, (hsub_iff a₁ b₁ h1 rfl h3 _).mpr hu₁⟩
      let x₂ : blockSubgraphSet T st.bagSet a₁ b₁ :=
        ⟨⟨u₂, (List.mem_filter.mp hu₂).1⟩, (hsub_iff a₁ b₁ h1 rfl h3 _).mpr hu₂⟩
      rw [hiso_val x₁, hiso_val x₂]
      exact (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso x₁ x₂).symm

/-- Executable path-decomposition splice across `(p₀, q₀)` with block radius `L` and terminals
`Tlist` (`fopathwidth.tex:1572–1585`). -/
@[expose] def execSplice (st : RankedState) (Tlist : List ℕ) (L p₀ q₀ : ℕ) : RankedState :=
  let ℓ := st.bags.length
  let Bp := st.bags.getD p₀ []
  let Bq := st.bags.getD q₀ []
  let isMid (u : ℕ) : Bool :=
    !Tlist.elem u && !Bp.elem u && !Bq.elem u &&
    (List.range (q₀ - p₀ - 1)).any fun d ↦ (st.bags.getD (p₀ + 1 + d) []).elem u
  let isRight (u : ℕ) : Bool :=
    !Tlist.elem u && !Bq.elem u &&
    (List.range (ℓ - q₀ - 1)).any fun d ↦ (st.bags.getD (q₀ + 1 + d) []).elem u
  let isRing (u : ℕ) : Bool := isMid u || (Bq.elem u && !Tlist.elem u)
  let verts' := st.verts.filter fun u ↦ !isRing u
  let addR (u w : ℕ) : Bool :=
    isRight u && Bp.elem w &&
    Bq.any fun z ↦ !Tlist.elem z && (st.rankOf z == st.rankOf w) && st.toGraph.adjBool u z
  let adj' (u w : ℕ) : Bool :=
    decide (u ≠ w) && (st.toGraph.adjBool u w || addR u w || addR w u)
  let edges' := verts'.flatMap fun u ↦ (verts'.filter fun w ↦ adj' u w).map fun w ↦ (u, w)
  let π (w : ℕ) : ℕ :=
    if Bq.elem w && !Tlist.elem w then execBlockMap st (q₀ - L) (q₀ + L) (p₀ - L) w else w
  let bags' :=
    ((st.bags.take (p₀ + 1)).map fun B ↦ verts'.filter fun x ↦ B.elem x) ++
    ((st.bags.drop (q₀ + 1)).map fun B ↦ verts'.filter fun x ↦ B.any fun w ↦ π w == x)
  let ranks' := st.ranks.filter fun vr ↦ verts'.elem vr.1
  ⟨verts', edges', bags', ranks'⟩

/-- Greedy left-to-right collector of disjoint block starts `s` matching `[p₀ - L, q₀ + L]`. -/
@[expose] def greedyIsoStarts (r : ℕ) (st : RankedState) (Tlist : List ℕ) (a₄ Δ L p₀ q₀ : ℕ)
  : List ℕ :=
  let ℓ := st.bags.length
  let span := q₀ - p₀ + 2 * L
  let gap := 4 * span + 6 * L + 6 * Δ
  (List.range ℓ).foldl (fun acc s ↦
    if decide (p₀ - L + gap < s) && decide (s + span + 4 * L + 4 * Δ ≤ a₄) &&
       (acc.all fun prev ↦ decide (prev + gap < s)) &&
       isBlockIsoBool r st Tlist (p₀ - L) (q₀ + L) s (s + span)
    then acc ++ [s]
    else acc) []

/-- Pick the longest uncut subinterval `[a₃, a₄] ⊆ [a₁, a₂]` given cut predicate `isCut`. -/
@[expose] def longestUncutSection (st : RankedState) (i₀ a₁ a₂ : ℕ) : ℕ × ℕ :=
  let isCut (b : ℕ) : Bool :=
    st.verts.any fun u ↦ decide (i₀ < st.rankOf u) &&
      ((st.bags.getD b []).elem u != (st.bags.getD (b + 1) []).elem u)
  let cuts := (List.range (a₂ - a₁)).filter fun d ↦ isCut (a₁ + d)
  let starts := a₁ :: cuts.map fun d ↦ a₁ + d + 1
  let ends := (cuts.map fun d ↦ a₁ + d) ++ [a₂]
  let pairs := starts.zip ends
  pairs.foldl (fun best cur ↦ if best.2 - best.1 < cur.2 - cur.1 then cur else best) (a₁, a₁)

/-- One polynomial-time degree-reduction step (, `fopathwidth.tex:1490–1501`). -/
@[expose] def reduceDegreeStep (r : ℕ) (st : RankedState) (q : ℕ) : RankedState :=
  let ℓ := st.bags.length
  let cap := ℓ + 1
  let isOver (u : ℕ) : Bool :=
    decide (satMul cap (3 * r) (satDelta r cap q (st.rankOf u + 1)) < st.bagCountOf u)
  match (List.range r).find? fun i ↦ st.verts.any fun u ↦ (st.rankOf u == i) && isOver u with
  | none => st
  | some i₀ =>
    match st.verts.find? fun u ↦ (st.rankOf u == i₀) && isOver u with
    | none => st
    | some v =>
      if q == 0 then
        let verts' := st.verts.filter fun u ↦ u != v
        let edges' := canonicalEdges st.toGraph verts'
        let bags' := dedupBags verts' st.bags
        let ranks' := st.ranks.filter fun vr ↦ verts'.elem vr.1
        ⟨verts', edges', bags', ranks'⟩
      else
        let a₁ := ((List.range ℓ).find? fun j ↦ (st.bags.getD j []).elem v).getD 0
        let a₂ := ((List.range ℓ).reverse.find? fun j ↦ (st.bags.getD j []).elem v).getD 0
        let sec := longestUncutSection st i₀ a₁ a₂
        let a₃ := sec.1
        let a₄ := sec.2
        let Tlist := (st.bags.getD a₃ []).filter fun u ↦ decide (i₀ ≤ st.rankOf u)
        let Δ := satMul cap (3 * r) (satDelta r cap q i₀)
        let twoPowQ := satPow2 cap q
        let L := satMul cap Δ (twoPowQ - 1)
        let allPairs := (List.range ℓ).flatMap fun p₀ ↦ (List.range ℓ).map fun q₀ ↦ (p₀, q₀)
        let goodPair (pq : ℕ × ℕ) : Bool :=
          let p₀ := pq.1; let q₀ := pq.2
          decide (a₃ + 4 * L + 4 * Δ ≤ p₀) && decide (p₀ + 6 * L < q₀) &&
          decide (q₀ + 4 * L + 4 * Δ ≤ a₄) &&
          isBlockIsoBool r st Tlist (p₀ - L) (p₀ + L) (q₀ - L) (q₀ + L) &&
          decide (twoPowQ ≤ (greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀).length)
        match allPairs.find? goodPair with
        | none => st
        | some pq => execSplice st Tlist L pq.1 pq.2

/-- Iterated polynomial-time bounded-degree kernelization from a valid path decomposition `bags`
with bag size at most `bound` (`1 ≤ bound`) and unary quantifier parameter `q`. -/
@[expose] def kernelizeFromBags (bound : ℕ) (G : Graph) (bags : List (List ℕ)) (q : ℕ) : Graph :=
  let st₀ := initRankedState bound G bags
  ((fun st ↦ reduceDegreeStep (2 * bound) st q)^[st₀.verts.length] st₀).toGraph

/-- Full polynomial-time bounded-degree kernelization for graphs of pathwidth at most `p`: computes
a path decomposition of bag size `≤ approxBagBound p`, normalizes to `2 * approxBagBound p` ranks,
and runs `|V(G)|` reduction steps. -/
@[expose] def kernelizePathwidth (p : ℕ) (G : Graph) (q : ℕ) : Graph :=
  kernelizeFromBags (approxBagBound p) G (approxPathDecomp p G) q

/-- Maximum degree upper bound produced by `kernelizeFromBags bound` at quantifier parameter `q`. -/
@[expose] def kernelDegreeBound (bound q : ℕ) : ℕ :=
  let r := 2 * bound
  3 * r ^ 2 * pathwidthDelta r q r

/-- `kernelDegreeBound bound` is an elementary function of `q` for every fixed `bound : ℕ`. -/
theorem isElementary_kernelDegreeBound (bound : ℕ) :
    IsElementary (kernelDegreeBound bound) :=
  (PaperLib.Complexity.IsElementaryBounded.const (3 * (2 * bound) ^ 2)).mul
    (isElementary_pathwidthDelta (2 * bound))

/-! ### Correctness of `reduceDegreeStep`, `kernelizeFromBags`, and `kernelizePathwidth` -/

/-- Auxiliary helper `longestUncutSection_spec` for polynomial-time degree reduction. -/
lemma longestUncutSection_spec {r : ℕ} {hr : 1 ≤ r} {V₀ : List ℕ} {st : RankedState}
    (hv : st.Valid r hr V₀) {v : {u // u ∈ st.toGraph.vertices}} {a₁ a₂ : ℕ}
    (ha : a₁ ≤ a₂) (ha₂ : a₂ < st.bags.length)
    (hv_mem : ∀ j : Fin st.bags.length, a₁ ≤ j.val → j.val ≤ a₂ → v ∈ st.bagSet j) :
    let sec := longestUncutSection st (st.rankOf v.val) a₁ a₂
    a₁ ≤ sec.1 ∧ sec.1 ≤ sec.2 ∧ sec.2 ≤ a₂ ∧
    a₂ - a₁ + 1 ≤ (4 * (r - 1) + 1) * (sec.2 - sec.1 + 1) ∧
    ∀ (j : Fin st.bags.length), sec.1 ≤ j.val → j.val ≤ sec.2 →
      ∀ u : {x // x ∈ st.toGraph.vertices},
        st.rankFin r hr v ≤ st.rankFin r hr u →
        (u ∈ st.bagSet j ↔ u ∈ st.bagSet ⟨min sec.1 a₂, by omega⟩) := by
  classical
  have hPD := hv.isNormalized.isRanked.isPathDecomp
  let i₀ := st.rankOf v.val
  let isCut (b : ℕ) : Bool :=
    st.verts.any fun u ↦ decide (i₀ < st.rankOf u) &&
      ((st.bags.getD b []).elem u != (st.bags.getD (b + 1) []).elem u)
  let cuts := (List.range (a₂ - a₁)).filter fun d ↦ isCut (a₁ + d)
  -- Bound `cuts.length ≤ 4 * (r - 1)` by bounding leaves and enters of higher-rank bag-mates of
  -- `v`.
  have hcuts_le : cuts.length ≤ 4 * (r - 1) := by
    let H := (Set.toFinite {u : {x // x ∈ st.toGraph.vertices} |
      st.rankFin r hr v < st.rankFin r hr u ∧ ∃ b, v ∈ st.bagSet b ∧ u ∈ st.bagSet b}).toFinset
    let lv (u : {x // x ∈ st.toGraph.vertices}) : Finset ℕ :=
      (Finset.range (a₂ - a₁)).filter fun d ↦
        ∃ h : a₁ + d + 1 < st.bags.length,
          u ∈ st.bagSet ⟨a₁ + d, by omega⟩ ∧ u ∉ st.bagSet ⟨a₁ + d + 1, h⟩
    let en (u : {x // x ∈ st.toGraph.vertices}) : Finset ℕ :=
      (Finset.range (a₂ - a₁)).filter fun d ↦
        ∃ h : a₁ + d + 1 < st.bags.length,
          u ∉ st.bagSet ⟨a₁ + d, by omega⟩ ∧ u ∈ st.bagSet ⟨a₁ + d + 1, h⟩
    have hlv1 (u) : (lv u).card ≤ 1 := Finset.card_le_one.mpr fun d₁ h1 d₂ h2 ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨_, _, hm1, hn1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hm2, _⟩ := Finset.mem_filter.mp h2
        exact hn1 (hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega)) ⟨hm1, hm2⟩)
      · obtain ⟨_, _, hm2, hn2⟩ := Finset.mem_filter.mp h2
        obtain ⟨_, _, hm1, _⟩ := Finset.mem_filter.mp h1
        exact hn2 (hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega)) ⟨hm2, hm1⟩)
    have hen1 (u) : (en u).card ≤ 1 := Finset.card_le_one.mpr fun d₁ h1 d₂ h2 ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨_, _, _, hm1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hn2, hm2⟩ := Finset.mem_filter.mp h2
        exact hn2 (hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega)) ⟨hm1, hm2⟩)
      · obtain ⟨_, _, _, hm2⟩ := Finset.mem_filter.mp h2
        obtain ⟨_, _, hn1, hm1⟩ := Finset.mem_filter.mp h1
        exact hn1 (hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega)) ⟨hm2, hm1⟩)
    have hsub : cuts.toFinset ⊆ H.biUnion (fun u ↦ lv u ∪ en u) := fun d hd ↦ by
      obtain ⟨hdr, hcut⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
      have hdlt := List.mem_range.mp hdr
      simp only [isCut, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcut
      obtain ⟨w, hwV, hwρ, hdiff⟩ := hcut
      let u : {x // x ∈ st.toGraph.vertices} := ⟨w, hwV⟩
      have hru : st.rankFin r hr v < st.rankFin r hr u := Fin.lt_def.mpr <| by
        rwa [hv.rankFin_val v, hv.rankFin_val u]
      have hb0 : a₁ + d < st.bags.length := by omega
      have hb1 : a₁ + d + 1 < st.bags.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0,
        List.getElem?_eq_getElem hb1, Option.getD_some] at hdiff
      by_cases hm0 : w ∈ st.bags[a₁ + d]
      · have hn1 : w ∉ st.bags[a₁ + d + 1] := fun h ↦ hdiff (by simp [hm0, h])
        refine Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdlt, hb1, hm0, hn1⟩)⟩
        simp only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hru, ⟨a₁ + d, hb0⟩, hv_mem _ (by dsimp; omega) (by dsimp; omega), hm0⟩
      · have hm1 : w ∈ st.bags[a₁ + d + 1] := by
          by_contra hn1; exact hdiff (by simp [hm0, hn1])
        refine Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdlt, hb1, hm0, hm1⟩)⟩
        simp only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨hru, ⟨a₁ + d + 1, hb1⟩, hv_mem _ (by dsimp; omega) (by dsimp; omega), hm1⟩
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hH_le : H.card ≤ 2 * (r - 1) := by
      have heq : {u : {x // x ∈ st.toGraph.vertices} |
          st.rankFin r hr v < st.rankFin r hr u ∧ ∃ b, v ∈ st.bagSet b ∧ u ∈ st.bagSet b}.ncard =
          H.card := by rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [H]
      rw [← heq]; exact ncard_all_higher_le hv.isNormalized v
    calc cuts.toFinset.card
        ≤ (H.biUnion fun u ↦ lv u ∪ en u).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ H, (lv u ∪ en u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ H, 2 := Finset.sum_le_sum fun u _ ↦
          (Finset.card_union_le _ _).trans (Nat.add_le_add (hlv1 u) (hen1 u))
      _ = H.card * 2 := by simp
      _ ≤ 4 * (r - 1) := by omega
  -- Properties of the zipped interval partition `pairs = starts.zip ends`.
  have hcuts_pw : cuts.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hcuts_lt : ∀ d ∈ cuts, d < a₂ - a₁ := fun d hd ↦ List.mem_range.mp (List.mem_filter.mp hd).1
  have hpart : ∀ (cs : List ℕ) (lo : ℕ), lo ≤ a₂ → cs.Pairwise (· < ·) →
      (∀ d ∈ cs, lo ≤ a₁ + d ∧ a₁ + d < a₂) →
      let ps := (lo :: cs.map fun d ↦ a₁ + d + 1).zip ((cs.map fun d ↦ a₁ + d) ++ [a₂])
      ps.length = cs.length + 1 ∧
      (∀ ab ∈ ps, lo ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ a₂ ∧
        ∀ d, ab.1 ≤ a₁ + d → a₁ + d < ab.2 → d ∉ cs) ∧
      a₂ - lo + 1 ≤ (ps.map fun ab ↦ ab.2 - ab.1 + 1).sum := by
    intro cs; induction cs with
    | nil =>
      intro lo hlo _ _
      exact ⟨rfl, fun ab h ↦ by
        simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at h
        subst h; exact ⟨le_rfl, hlo, le_rfl, by simp⟩, by simp⟩
    | cons d cs ih =>
      intro lo hlo hpw hbd
      obtain ⟨hd_lt, hcs_pw⟩ := List.pairwise_cons.mp hpw
      have ⟨hd1, hd2⟩ := hbd d List.mem_cons_self
      obtain ⟨hlen, hmem, hsum⟩ := ih (a₁ + d + 1) (by omega) hcs_pw fun d' hd' ↦
        ⟨by have := hd_lt d' hd'; omega, (hbd d' (List.mem_cons_of_mem _ hd')).2⟩
      refine ⟨by simp [hlen], fun ab hab ↦ ?_,
        by simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.sum_cons]; omega⟩
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons] at hab
      rcases List.mem_cons.mp hab with rfl | hrest
      · refine ⟨le_rfl, hd1, hd2.le, fun d' h1 h2 hm ↦ ?_⟩
        dsimp at h1 h2
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · have := hd_lt d' hm'; omega
      · obtain ⟨h1, h2, h3, h4⟩ := hmem ab hrest
        exact ⟨by omega, h2, h3, fun d' g1 g2 hm ↦ (List.mem_cons.mp hm).elim
          (fun heq ↦ by omega) (h4 d' g1 g2)⟩
  obtain ⟨hp_len, hp_mem, hp_sum⟩ := hpart cuts a₁ ha hcuts_pw fun d hd ↦
    ⟨Nat.le_add_right _ _, by have := hcuts_lt d hd; omega⟩
  set pairs := (a₁ :: cuts.map fun d ↦ a₁ + d + 1).zip ((cuts.map fun d ↦ a₁ + d) ++ [a₂])
  have hfold_max : ∀ (ps : List (ℕ × ℕ)) (init : ℕ × ℕ),
      (init ∈ pairs) → (∀ p ∈ ps, p ∈ pairs) →
      let best := ps.foldl (fun b c ↦ if b.2 - b.1 < c.2 - c.1 then c else b) init
      best ∈ pairs ∧ ∀ p ∈ ps, p.2 - p.1 ≤ best.2 - best.1 := by
    intro ps; induction ps with
    | nil => intro init hi _; exact ⟨hi, by simp⟩
    | cons c ps ih =>
      intro init hi hps
      let nxt := if init.2 - init.1 < c.2 - c.1 then c else init
      have hnxt_in : nxt ∈ pairs := by
        dsimp [nxt]; split_ifs
        · exact hps c List.mem_cons_self
        · exact hi
      have hnxt_ge : c.2 - c.1 ≤ nxt.2 - nxt.1 ∧ init.2 - init.1 ≤ nxt.2 - nxt.1 := by
        dsimp [nxt]; split_ifs <;> omega
      obtain ⟨hb_in, hb_ge⟩ := ih nxt hnxt_in fun p hp ↦ hps p (List.mem_cons_of_mem _ hp)
      have hmono : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ),
          acc.2 - acc.1 ≤
            (l.foldl (fun b x ↦ if b.2 - b.1 < x.2 - x.1 then x else b) acc).2 -
            (l.foldl (fun b x ↦ if b.2 - b.1 < x.2 - x.1 then x else b) acc).1 := by
        intro l; induction l with
        | nil => intro _; exact le_rfl
        | cons x l ihl =>
          intro acc
          simp only [List.foldl_cons]
          refine le_trans ?_ (ihl _)
          split_ifs <;> omega
      exact ⟨hb_in, fun p hp ↦ (List.mem_cons.mp hp).elim
        (fun h ↦ by rw [h]; exact hnxt_ge.1.trans (hmono ps nxt)) (hb_ge p)⟩
  have hsec_eq : longestUncutSection st i₀ a₁ a₂ =
      pairs.foldl (fun b c ↦ if b.2 - b.1 < c.2 - c.1 then c else b) (a₁, a₁) := rfl
  rcases hpeq : pairs with _ | ⟨p₀, prest⟩
  · simp [hpeq] at hp_len
  have hstep0 : (if (a₁, a₁).2 - (a₁, a₁).1 < p₀.2 - p₀.1 then p₀ else (a₁, a₁)) = p₀ := by
    have hp0 := hp_mem p₀ (hpeq ▸ List.mem_cons_self)
    have hp0_fst : p₀.1 = a₁ := by
      cases hcs : cuts with
      | nil =>
        have htmp : [ (a₁, a₂) ] = p₀ :: prest := by simpa [pairs, hcs] using hpeq
        exact (congrArg Prod.fst (List.cons.inj htmp).1).symm
      | cons c cs =>
        have htmp : (a₁, a₁ + c) :: (((a₁ + c + 1) :: cs.map fun d ↦ a₁ + d + 1).zip
            (cs.map (fun d ↦ a₁ + d) ++ [a₂])) = p₀ :: prest := by simpa [pairs, hcs] using hpeq
        exact (congrArg Prod.fst (List.cons.inj htmp).1).symm
    split_ifs with h
    · rfl
    · cases p₀; dsimp at hp0 hp0_fst h; congr <;> omega
  have hsec_fold : longestUncutSection st i₀ a₁ a₂ =
      prest.foldl (fun b c ↦ if b.2 - b.1 < c.2 - c.1 then c else b) p₀ := by
    rw [hsec_eq, hpeq, List.foldl_cons, hstep0]
  obtain ⟨hbest_in, hbest_ge⟩ := hfold_max prest p₀ (hpeq ▸ List.mem_cons_self)
    (fun p hp ↦ hpeq ▸ List.mem_cons_of_mem _ hp)
  set sec := longestUncutSection st i₀ a₁ a₂
  rw [← hsec_fold] at hbest_in hbest_ge
  obtain ⟨hs1, hs2, hs3, hs_uncut⟩ := hp_mem sec hbest_in
  have hall_le : ∀ p ∈ pairs, p.2 - p.1 + 1 ≤ sec.2 - sec.1 + 1 := fun p hp ↦ by
    rw [hpeq] at hp
    rcases List.mem_cons.mp hp with rfl | hpr
    · have hmono : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ),
          acc.2 - acc.1 ≤
            (l.foldl (fun b x ↦ if b.2 - b.1 < x.2 - x.1 then x else b) acc).2 -
            (l.foldl (fun b x ↦ if b.2 - b.1 < x.2 - x.1 then x else b) acc).1 := by
        intro l; induction l with
        | nil => intro _; exact le_rfl
        | cons x l ihl =>
          intro acc; simp only [List.foldl_cons]; exact le_trans (by split_ifs <;> omega) (ihl _)
      have := hmono prest p; rw [← hsec_fold] at this; omega
    · have := hbest_ge p hpr; omega
  have hsum_le : (pairs.map fun ab ↦ ab.2 - ab.1 + 1).sum ≤ pairs.length * (sec.2 - sec.1 + 1) := by
    have : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 - p.1 + 1 ≤ sec.2 - sec.1 + 1) →
        (l.map fun ab ↦ ab.2 - ab.1 + 1).sum ≤ l.length * (sec.2 - sec.1 + 1) := by
      intro l hl; induction l with
      | nil => simp
      | cons p l ihl =>
        have h1 := hl p List.mem_cons_self
        have h2 := ihl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
    exact this pairs hall_le
  have hlen_bound : a₂ - a₁ + 1 ≤ (4 * (r - 1) + 1) * (sec.2 - sec.1 + 1) :=
    (hp_sum.trans hsum_le).trans (Nat.mul_le_mul_right _ (by omega))
  have hmin_eq : (⟨min sec.1 a₂, by omega⟩ : Fin st.bags.length) = ⟨sec.1, by omega⟩ :=
    Fin.ext (min_eq_left (hs2.trans hs3))
  refine ⟨hs1, hs2, hs3, hlen_bound, fun j hj1 hj2 u hρu ↦ ?_⟩
  rw [hmin_eq]
  rcases eq_or_lt_of_le hρu with hρeq | hρlt
  · have hvj := hv_mem j (hs1.trans hj1) (hj2.trans hs3)
    have hva3 := hv_mem ⟨sec.1, by omega⟩ hs1 (by dsimp; omega)
    exact ⟨fun huj ↦ hv.isNormalized.isRanked.bag_injOn j huj hvj hρeq.symm ▸ hva3,
      fun hua ↦ hv.isNormalized.isRanked.bag_injOn _ hua hva3 hρeq.symm ▸ hvj⟩
  · have hρu' : i₀ < st.rankOf u.val := by
      have : (st.rankFin r hr v).val < (st.rankFin r hr u).val := hρlt
      rwa [hv.rankFin_val v, hv.rankFin_val u] at this
    have hstep : ∀ k : ℕ, (hk : sec.1 + k ≤ sec.2) →
        (u ∈ st.bagSet ⟨sec.1 + k, by omega⟩ ↔ u ∈ st.bagSet ⟨sec.1, by omega⟩) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have hnotcut : sec.1 + k - a₁ ∉ cuts := hs_uncut (sec.1 + k - a₁) (by omega) (by omega)
        have hnc : isCut (sec.1 + k) = false := by
          by_contra htr
          exact hnotcut (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
            by convert Bool.eq_true_of_not_eq_false htr using 2; omega⟩)
        simp only [isCut, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
          not_and, not_not] at hnc
        have heq_elem := hnc u.val u.2 hρu'
        have hb0 : sec.1 + k < st.bags.length := by omega
        have hb1 : sec.1 + k + 1 < st.bags.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0,
          List.getElem?_eq_getElem hb1, Option.getD_some] at heq_elem
        have hiff : u ∈ st.bagSet ⟨sec.1 + (k + 1), by omega⟩ ↔
            u ∈ st.bagSet ⟨sec.1 + k, hb0⟩ :=
          ⟨fun h ↦ List.mem_of_elem_eq_true (heq_elem.trans (List.elem_eq_true_of_mem h)),
           fun h ↦ List.mem_of_elem_eq_true (heq_elem.symm.trans (List.elem_eq_true_of_mem h))⟩
        exact hiff.trans (ihk (by omega))
    have hsub_add : sec.1 + (j.val - sec.1) = j.val := Nat.add_sub_of_le hj1
    have hjeq : j = ⟨sec.1 + (j.val - sec.1), by omega⟩ := Fin.ext hsub_add.symm
    rw [hjeq]; exact hstep (j.val - sec.1) (hsub_add.symm ▸ hj2)

/-- Greedy interval-selection completeness: if `t : Fin m → ℕ` is a sequence of valid block starts
with `p₀ - L + gap < t 0`, `t c + span + 4 * L + 4 * Δ ≤ a₄`, and pairwise separation `> gap`,
then `greedyIsoStarts` selects at least `m` starts. -/
lemma greedyIsoStarts_length_ge (r : ℕ) (st : RankedState) (Tlist : List ℕ)
    (a₄ Δ L p₀ q₀ : ℕ) (ha₄ : a₄ < st.bags.length) {m : ℕ} (t : Fin m → ℕ)
    (ht_lo : ∀ c, p₀ - L + (4 * (q₀ - p₀ + 2 * L) + 6 * L + 6 * Δ) < t c)
    (ht_hi : ∀ c, t c + (q₀ - p₀ + 2 * L) + 4 * L + 4 * Δ ≤ a₄)
    (ht_sep : ∀ {c₁ c₂ : Fin m}, c₁ < c₂ →
      t c₁ + (4 * (q₀ - p₀ + 2 * L) + 6 * L + 6 * Δ) < t c₂)
    (ht_iso : ∀ c,
      isBlockIsoBool r st Tlist (p₀ - L) (q₀ + L) (t c) (t c + (q₀ - p₀ + 2 * L)) = true) :
    m ≤ (greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀).length := by
  classical
  let span := q₀ - p₀ + 2 * L
  let gap := 4 * span + 6 * L + 6 * Δ
  let step (acc : List ℕ) (s : ℕ) : List ℕ :=
    if decide (p₀ - L + gap < s) && decide (s + span + 4 * L + 4 * Δ ≤ a₄) &&
       (acc.all fun prev ↦ decide (prev + gap < s)) &&
       isBlockIsoBool r st Tlist (p₀ - L) (q₀ + L) s (s + span)
    then acc ++ [s] else acc
  have hfold_inv : ∀ k ≤ st.bags.length,
      let acc := ((List.range k).foldl step [])
      (∀ g ∈ acc, g < k) ∧
      (∀ c : Fin m, t c < k → ∃ g ∈ acc, g ≤ t c ∧ t c ≤ g + gap) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨by simp, fun c hc ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlt, hcov⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl step []
      have hsub : ∀ g ∈ acc, g ∈ step acc k := fun g hg ↦ by
        dsimp [step]; split_ifs
        · exact List.mem_append_left _ hg
        · exact hg
      refine ⟨fun g hg ↦ ?_, fun c hc ↦ ?_⟩
      · dsimp [step] at hg; split_ifs at hg
        · rcases List.mem_append.mp hg with h | h
          · exact Nat.lt_succ_of_lt (hlt g h)
          · simp at h; omega
        · exact Nat.lt_succ_of_lt (hlt g hg)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt_c | heq_c
        · obtain ⟨g, hg, h1, h2⟩ := hcov c hlt_c
          exact ⟨g, hsub g hg, h1, h2⟩
        · by_cases hall : (acc.all fun prev ↦ decide (prev + gap < k)) = true
          · have hcond : (decide (p₀ - L + gap < k) && decide (k + span + 4 * L + 4 * Δ ≤ a₄) &&
                (acc.all fun prev ↦ decide (prev + gap < k)) &&
                isBlockIsoBool r st Tlist (p₀ - L) (q₀ + L) k (k + span)) = true := by
              rw [← heq_c] at hall ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq, hall, and_true]
              exact ⟨⟨ht_lo c, ht_hi c⟩, ht_iso c⟩
            refine ⟨k, by dsimp only [step]; simp only [hcond, ↓reduceIte, List.mem_append,
              List.mem_singleton, or_true], by omega, by omega⟩
          · simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_lt] at hall
            obtain ⟨prev, hprev, hle⟩ := hall
            have hp_lt := hlt prev hprev
            exact ⟨prev, hsub prev hprev, by omega, by omega⟩
  have hfull := (hfold_inv st.bags.length le_rfl).2
  set gs := greedyIsoStarts r st Tlist a₄ Δ L p₀ q₀
  let wit (c : Fin m) : Fin gs.length :=
    let h := hfull c (by have := ht_hi c; omega)
    ⟨gs.idxOf h.choose, List.idxOf_lt_length_of_mem h.choose_spec.1⟩
  have hwit_inj : Function.Injective wit := fun c₁ c₂ heq ↦ by
    by_contra hne
    have hspec (c : Fin m) : gs[(wit c).val] ≤ t c ∧ t c ≤ gs[(wit c).val] + gap := by
      have h := hfull c (by have := ht_hi c; omega)
      have heq_g : gs[(wit c).val] = h.choose := List.getElem_idxOf _
      rw [heq_g]; exact h.choose_spec.2
    have ⟨h1a, h1b⟩ := hspec c₁; have ⟨h2a, h2b⟩ := hspec c₂
    have hgeq : gs[(wit c₁).val] = gs[(wit c₂).val] := by simp [Fin.ext_iff.mp heq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := ht_sep hlt; omega
    · have := ht_sep hgt; omega
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective wit hwit_inj

end Papers.arxiv_2210_09899
