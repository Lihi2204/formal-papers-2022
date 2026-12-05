module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kiselyov, Jeremy Yallop, "let (rec)
   insertion without Effects, Lights or Magic", arXiv:2201.00495,
   https://arxiv.org/abs/2201.00495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00495.Examples
public import Papers.arxiv_2201_00495.TaglessFinal

/-!
# Worked Recursive Let-Insertion Ackermann Examples (§3.2 `cack2` & §4 `sack 2`)

This module proves the exact `S` and `R` denotations of the paper's mutually recursive Ackermann
specialization generators `cack2` (§3.2, `main.tex` L1029–1045) and MetaOCaml `sack 2` (§4,
`main.tex` L1197–1208) under call-site Böhm-tree location passing:

## Main definitions

* `ackExpectedAST`: the canonical mutually recursive 3-binding target AST from `main.tex`
  L1042–1044.

## Main results

* `meaningCodecS_cack2`: `M_R^S[cack2]` terminates with an AST α-equivalent to `ackExpectedAST`.
* `meaningCodecR_cack2`: `M_R^R[cack2] = M_R[ack2]` on all `Flat ℤ` inputs (non-negative, negative,
  and `⊥`).
* `meaningCodecS_sack2`: `M_R^S[sack 2]` produces an AST α-equivalent to `M_R^S[cack2]`
  (`main.tex` L1208).
* `meaningCodecR_sack2`: `M_R^R[sack 2] = M_R[ack2]` on all `Flat ℤ` inputs.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-- Expected specialized Ackermann AST from `main.tex` L1042–1044:
`let rec x = fnu. if u = 0 then y 1 else y (x (u - 1))`
`and y = fnv. if v = 0 then z 1 else z (y (v - 1))`
`and z = fnw. w + 1 in x`. -/
@[expose] public def ackExpectedAST : BaseExpr :=
  .letRec
    [(srcVar "x", .lam (srcVar "u")
       (.ite (.binOp .eq (.var (srcVar "u")) (.intLit 0))
         (.app (.var (srcVar "y")) (.intLit 1))
         (.app (.var (srcVar "y"))
           (.app (.var (srcVar "x")) (.binOp .sub (.var (srcVar "u")) (.intLit 1)))))),
     (srcVar "y", .lam (srcVar "v")
       (.ite (.binOp .eq (.var (srcVar "v")) (.intLit 0))
         (.app (.var (srcVar "z")) (.intLit 1))
         (.app (.var (srcVar "z"))
           (.app (.var (srcVar "y")) (.binOp .sub (.var (srcVar "v")) (.intLit 1)))))),
     (srcVar "z", .lam (srcVar "w") (.binOp .add (.var (srcVar "w")) (.intLit 1)))]
    (.var (srcVar "x"))

/-! ### Shared Three-Step `canon` Theorem for `cack2` and `sack 2` -/

private def ackStepVMap (X : StageTarget) (m : ℤ) (a b c : Name)
    (ra rb rc : DynCodeVal MemoKey X.DynCode) : VMapX X :=
  VMap.merge (VMap.singleton [] ((VTable.empty : VTableX X).addb (m - 1) a (.inr ra)))
    (VMap.merge (VMap.singleton [] ((VTable.empty : VTableX X).addb (m - 1) b (.inr rb)))
      (VMap.singleton [] ((VTable.empty : VTableX X).addb m c (.inr rc))))

private theorem ackStepVMap_eq_singleton (X : StageTarget) (m : ℤ) (a b c : Name) (hba : b ≠ a)
    (ra rb rc : DynCodeVal MemoKey X.DynCode) :
    ∃ t : VTableX X,
      ackStepVMap X m a b c ra rb rc = VMap.singleton [] t ∧
      t.ordered = [(m - 1, ⟨a, .inr ra, {b}⟩), (m, ⟨c, .inr rc, ∅⟩)] := by
  have hm_ne : m ≠ m - 1 := by omega
  let tb : VTableX X := (VTable.empty : VTableX X).addb (m - 1) b (.inr rb)
  let tc : VTableX X := (VTable.empty : VTableX X).addb m c (.inr rc)
  let tbc : VTableX X := tb.mergeTable tc
  have htbc_ord : tbc.ordered = [(m - 1, ⟨b, .inr rb, ∅⟩), (m, ⟨c, .inr rc, ∅⟩)] := by
    have htbc_eq : tbc = ⟨{(m - 1, m - 1), (m, m), (m - 1, m)},
        (DMap.empty.insert (m - 1) ⟨b, .inr rb, ∅⟩).insert m ⟨c, .inr rc, ∅⟩⟩ := by
      dsimp only [tbc, tb]; rw [vtable_mergeTable_eq, vtable_singleton_ordered_eq]
      simp only [List.foldl_cons, List.foldl_nil]
      have h0 : (VTable.empty : VTableX X).binds.lookup (m - 1) = none := by simp
      rw [VTable.addb_of_none h0]
      rw [VTable.addClass_of_none (k := m) (by simp [DMap.lookup_insert_of_ne hm_ne])]
      simp only [VTable.rel_empty, VTable.binds_empty, Finset.erase_empty]
      congr 1
      simp only [VTable.relDom_eq, VTable.rel_empty, Finset.image_empty, Finset.empty_union,
        Finset.union_idempotent, Finset.insert_union]
      ext p; simp
    have hlk : ∀ k, tbc.binds.lookup k =
        if k = m then some ⟨c, .inr rc, ∅⟩
        else if k = m - 1 then some ⟨b, .inr rb, ∅⟩ else none := by
      intro k; rw [htbc_eq]
      by_cases hm : k = m
      · subst hm; simp
      · rw [DMap.lookup_insert_of_ne hm]
        by_cases hm1 : k = m - 1
        · subst hm1; simp [hm]
        · rw [DMap.lookup_insert_of_ne hm1]; simp [hm, hm1]
    have hdom : tbc.binds.dom = ({m - 1, m} : Finset ℤ) := by
      ext k; rw [dmap_mem_dom_iff_lookup, hlk]
      by_cases hm : k = m <;> by_cases hm1 : k = m - 1 <;> simp [hm, hm1]
    have hrel : tbc.rel = ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ)) := by
      rw [htbc_eq]
    have hrk1 : tbc.rank (m - 1) = 1 := by
      rw [VTable.rank_eq, hdom, hrel]
      have hfilt : Finset.filter (fun k' : ℤ => (k', m - 1) ∈
          ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ))) {m - 1, m} = {m - 1} := by
        ext k'
        by_cases h1 : k' = m - 1 <;> by_cases h2 : k' = m <;> simp [h1, h2, hm_ne, hm_ne.symm]
      rw [hfilt]; simp
    have hrk2 : tbc.rank m = 2 := by
      rw [VTable.rank_eq, hdom, hrel]
      have hfilt : Finset.filter (fun k' : ℤ => (k', m) ∈
          ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ))) {m - 1, m} = {m - 1, m} := by
        ext k'
        by_cases h1 : k' = m - 1 <;> by_cases h2 : k' = m <;> simp [h1, h2, hm_ne, hm_ne.symm]
      rw [hfilt, Finset.card_pair hm_ne.symm]
    have ho : tbc.orderedKeys = [m - 1, m] := by
      apply vtable_orderedKeys_eq_list tbc [m - 1, m]
      · simp [hm_ne.symm]
      · intro k; rw [hdom]; simp
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
        simp [VTable.keyOrder_iff, hrk1, hrk2]
    rw [VTable.ordered_eq, ho]
    simp [hlk, hm_ne.symm]
  let ta : VTableX X := (VTable.empty : VTableX X).addb (m - 1) a (.inr ra)
  let tabc : VTableX X := ta.mergeTable tbc
  refine ⟨tabc, ?_, ?_⟩
  · have hmerge_sing : ∀ t₁ t₂ : VTableX X,
        VMap.merge (VMap.singleton [] t₁) (VMap.singleton [] t₂) =
          VMap.singleton [] (t₁.mergeTable t₂) := by
      intro t₁ t₂; apply DMap.ext_lookup; intro l
      rw [VMap.lookup_merge]
      by_cases hl : l = []
      · subst hl; simp
      · simp [VMap.lookup_singleton_ne hl]
    unfold ackStepVMap
    rw [hmerge_sing tb tc, hmerge_sing ta tbc]
  · have her : (insert b (∅ : Finset Name)).erase a = {b} := by
      rw [Finset.erase_insert_of_ne hba]; simp
    have htabc_eq : tabc = ⟨{(m - 1, m - 1), (m, m), (m - 1, m)},
        ((DMap.empty.insert (m - 1) ⟨a, .inr ra, ∅⟩).insert (m - 1)
          ⟨a, .inr ra, {b}⟩).insert m ⟨c, .inr rc, ∅⟩⟩ := by
      dsimp only [tabc, ta]; rw [vtable_mergeTable_eq, htbc_ord]
      simp only [List.foldl_cons, List.foldl_nil]
      have h0 : (VTable.empty : VTableX X).binds.lookup (m - 1) = none := by simp
      rw [VTable.addb_of_none h0]
      rw [VTable.addClass_of_some (k := m - 1) (existing := ⟨a, .inr ra, ∅⟩) (by simp)]
      simp only [her, Finset.empty_union]
      rw [VTable.addClass_of_none (k := m) (by simp [DMap.lookup_insert_of_ne hm_ne])]
      simp only [VTable.rel_empty, VTable.binds_empty, Finset.erase_empty]
      congr 1
      simp only [VTable.relDom_eq, VTable.rel_empty, Finset.image_empty, Finset.empty_union,
        Finset.union_idempotent, Finset.insert_union]
      ext p; simp
    have hlk : ∀ k, tabc.binds.lookup k =
        if k = m then some ⟨c, .inr rc, ∅⟩
        else if k = m - 1 then some ⟨a, .inr ra, {b}⟩ else none := by
      intro k; rw [htabc_eq]
      by_cases hm : k = m
      · subst hm; simp
      · rw [DMap.lookup_insert_of_ne hm]
        by_cases hm1 : k = m - 1
        · subst hm1; simp [hm]
        · rw [DMap.lookup_insert_of_ne hm1, DMap.lookup_insert_of_ne hm1]; simp [hm, hm1]
    have hdom : tabc.binds.dom = ({m - 1, m} : Finset ℤ) := by
      ext k; rw [dmap_mem_dom_iff_lookup, hlk]
      by_cases hm : k = m <;> by_cases hm1 : k = m - 1 <;> simp [hm, hm1]
    have hrel : tabc.rel = ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ)) := by
      rw [htabc_eq]
    have hrk1 : tabc.rank (m - 1) = 1 := by
      rw [VTable.rank_eq, hdom, hrel]
      have hfilt : Finset.filter (fun k' : ℤ => (k', m - 1) ∈
          ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ))) {m - 1, m} = {m - 1} := by
        ext k'
        by_cases h1 : k' = m - 1 <;> by_cases h2 : k' = m <;> simp [h1, h2, hm_ne, hm_ne.symm]
      rw [hfilt]; simp
    have hrk2 : tabc.rank m = 2 := by
      rw [VTable.rank_eq, hdom, hrel]
      have hfilt : Finset.filter (fun k' : ℤ => (k', m) ∈
          ({(m - 1, m - 1), (m, m), (m - 1, m)} : Finset (ℤ × ℤ))) {m - 1, m} = {m - 1, m} := by
        ext k'
        by_cases h1 : k' = m - 1 <;> by_cases h2 : k' = m <;> simp [h1, h2, hm_ne, hm_ne.symm]
      rw [hfilt, Finset.card_pair hm_ne.symm]
    have ho : tabc.orderedKeys = [m - 1, m] := by
      apply vtable_orderedKeys_eq_list tabc [m - 1, m]
      · simp [hm_ne.symm]
      · intro k; rw [hdom]; simp
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
        simp [VTable.keyOrder_iff, hrk1, hrk2]
    rw [VTable.ordered_eq, ho]
    simp [hlk, hm_ne.symm]

private theorem ack_canon_three_steps (X : StageTarget)
    (p2 a2 b2 c2 a1 b1 c1 : Name)
    (hb2a2 : b2 ≠ a2) (hc2p2 : c2 ≠ p2) (hb1a1 : b1 ≠ a1) (hc1a2 : c1 ≠ a2)
    (d2 d1 d0 : X.DynCode) (r2 r1 r0 r1b r2c r0b r1c : DynCodeVal MemoKey X.DynCode)
    (hu2 : DynCodeVal.unfold r2 = Lifted.up (d2, ackStepVMap X 2 a2 b2 c2 r1 r1b r2c))
    (hu1 : DynCodeVal.unfold r1 = Lifted.up (d1, ackStepVMap X 1 a1 b1 c1 r0 r0b r1c))
    (hu0 : DynCodeVal.unfold r0 = Lifted.up (d0, DMap.empty)) :
    ∃ ν3 : VMapX X,
      canon (VMap.singleton [] ((VTable.empty : VTableX X).addb 2 p2 (.inr r2))) [] =
        Lifted.up ν3 ∧
      (VMap.lookupOrEmpty ν3 []).ordered =
        [(2, ⟨p2, .inl d2, {c2}⟩),
         (1, ⟨a2, .inl d1, {b2, c1}⟩),
         (0, ⟨a1, .inl d0, {b1}⟩)] ∧
      ν3.erase [] = DMap.empty := by
  obtain ⟨ts2, hts2_eq, hts2_ord⟩ := ackStepVMap_eq_singleton X 2 a2 b2 c2 hb2a2 r1 r1b r2c
  obtain ⟨ts1, hts1_eq, hts1_ord⟩ := ackStepVMap_eq_singleton X 1 a1 b1 c1 hb1a1 r0 r0b r1c
  simp only [show (2 : ℤ) - 1 = 1 by decide] at hts2_ord
  simp only [show (1 : ℤ) - 1 = 0 by decide] at hts1_ord
  rw [hts2_eq] at hu2; rw [hts1_eq] at hu1
  have hmerge_sing : ∀ t₁ t₂ : VTableX X,
      VMap.merge (VMap.singleton [] t₁) (VMap.singleton [] t₂) =
        VMap.singleton [] (t₁.mergeTable t₂) := by
    intro t₁ t₂; apply DMap.ext_lookup; intro l
    rw [VMap.lookup_merge]
    by_cases hl : l = []
    · subst hl; simp
    · simp [VMap.lookup_singleton_ne hl]
  have hins_sing : ∀ t₁ t₂ : VTableX X,
      (VMap.singleton [] t₁).insert [] t₂ = VMap.singleton [] t₂ := by
    intro t₁ t₂; apply DMap.ext_lookup; intro l
    by_cases hl : l = []
    · subst hl; simp
    · simp [VMap.lookup_singleton_ne hl, DMap.lookup_insert_of_ne hl]
  have hlk_sing : ∀ t : VTableX X, VMap.lookupOrEmpty (VMap.singleton [] t) [] = t :=
    VMap.lookupOrEmpty_singleton_self []
  -- Step 1: unfold key 2
  let t0 : VTableX X := (VTable.empty : VTableX X).addb 2 p2 (.inr r2)
  have ht0_eq : t0 = ⟨{(2, 2)}, DMap.empty.insert 2 ⟨p2, .inr r2, ∅⟩⟩ := by
    dsimp only [t0]
    rw [VTable.addb_of_none (by simp)]
    simp [VTable.rel_empty, VTable.binds_empty, VTable.relDom_eq]
  let ν0 : VMapX X := VMap.singleton [] t0
  have ht0_dom : t0.binds.dom = ({2} : Finset ℤ) := by
    rw [ht0_eq]; simp
  have ht0_ord : t0.orderedKeys = [2] :=
    vtable_orderedKeys_by_ranks t0 [2] {(2, 2)} (by decide) (by rw [ht0_dom]; decide)
      (by rw [ht0_eq]) (by decide)
  have ht0_lk2 : t0.binds.lookup 2 = some ⟨p2, .inr r2, ∅⟩ := by
    rw [ht0_eq]; simp
  have hk0 : (VMap.lookupOrEmpty ν0 []).firstNonCanonKey = some 2 := by
    rw [hlk_sing, VTable.firstNonCanonKey_eq, ht0_ord]; simp [ht0_lk2]
  have hstep1 := canon_step_of_inr (ν := ν0) (l := []) (k := 2)
    (cls := ⟨p2, .inr r2, ∅⟩) hk0 (by rw [hlk_sing]; exact ht0_lk2) rfl hu2
  let t0' : VTableX X := ⟨t0.rel, t0.binds.insert 2 ⟨p2, .inl d2, ∅⟩⟩
  let t1 : VTableX X := t0'.mergeTable ts2
  have hupd1 : canonUpdate [] 2 ν0 ⟨p2, .inr r2, ∅⟩ d2 (VMap.singleton [] ts2) =
      VMap.singleton [] t1 := by
    rw [canonUpdate_eq]; dsimp only; rw [hlk_sing, hins_sing, hmerge_sing]
  rw [hupd1] at hstep1
  have ht0'_rel : t0'.rel = ({(2, 2)} : Finset (ℤ × ℤ)) := by
    dsimp only [t0']; rw [ht0_eq]
  have ht0'_lk2 : t0'.binds.lookup 2 = some ⟨p2, .inl d2, ∅⟩ := by simp [t0']
  have ht0'_lk1 : t0'.binds.lookup 1 = none := by
    dsimp only [t0']; rw [ht0_eq]
    simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 2 by decide)]
  have her_c2 : (insert c2 (∅ : Finset Name)).erase p2 = {c2} := by
    rw [Finset.erase_insert_of_ne hc2p2]; simp
  have ht1_eq : t1 = ⟨{(2, 2), (1, 1), (2, 1)},
      (t0'.binds.insert 1 ⟨a2, .inr r1, {b2}⟩).insert 2 ⟨p2, .inl d2, {c2}⟩⟩ := by
    dsimp only [t1]; rw [vtable_mergeTable_eq, hts2_ord]
    simp only [List.foldl_cons, List.foldl_nil]
    have her_b2 : ({b2} : Finset Name).erase a2 = {b2} := by
      rw [Finset.erase_eq_of_notMem]; simp [hb2a2.symm]
    rw [VTable.addClass_of_none (k := 1) ht0'_lk1]
    simp only [her_b2]
    rw [VTable.addClass_of_some (k := 2) (existing := ⟨p2, .inl d2, ∅⟩)
      (by simp [DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 1 by decide), ht0'_lk2])]
    simp only [her_c2, Finset.empty_union]
    apply VTable.ext
    · simp only [VTable.relDom_eq, ht0'_rel]; decide
    · rfl
  have ht1_lk : ∀ k, t1.binds.lookup k =
      if k = 2 then some ⟨p2, .inl d2, {c2}⟩
      else if k = 1 then some ⟨a2, .inr r1, {b2}⟩ else none := by
    intro k; rw [ht1_eq]
    by_cases h2 : k = 2
    · subst h2; simp
    · rw [DMap.lookup_insert_of_ne h2]
      by_cases h1 : k = 1
      · subst h1; simp [h2]
      · rw [DMap.lookup_insert_of_ne h1]; dsimp only [t0']; rw [ht0_eq]
        simp [DMap.lookup_insert_of_ne h2, h2, h1]
  have ht1_rel : t1.rel = ({(2, 2), (1, 1), (2, 1)} : Finset (ℤ × ℤ)) := by rw [ht1_eq]
  have ht1_dom : t1.binds.dom = ({2, 1} : Finset ℤ) := by
    ext k; rw [dmap_mem_dom_iff_lookup, ht1_lk]
    by_cases h2 : k = 2 <;> by_cases h1 : k = 1 <;> simp [h2, h1]
  have ht1_ord : t1.orderedKeys = [2, 1] :=
    vtable_orderedKeys_by_ranks t1 [2, 1] {(2, 2), (1, 1), (2, 1)}
      (by decide) (by rw [ht1_dom]; decide) ht1_rel (by decide)
  -- Step 2: unfold key 1
  have hk1 : (VMap.lookupOrEmpty (VMap.singleton [] t1) []).firstNonCanonKey = some 1 := by
    rw [hlk_sing, VTable.firstNonCanonKey_eq, ht1_ord]
    simp [ht1_lk]
  have hstep2 := canon_step_of_inr (ν := VMap.singleton [] t1) (l := []) (k := 1)
    (cls := ⟨a2, .inr r1, {b2}⟩) hk1 (by rw [hlk_sing]; simp [ht1_lk]) rfl hu1
  let t1' : VTableX X := ⟨t1.rel, t1.binds.insert 1 ⟨a2, .inl d1, {b2}⟩⟩
  let t2 : VTableX X := t1'.mergeTable ts1
  have hupd2 : canonUpdate [] 1 (VMap.singleton [] t1) ⟨a2, .inr r1, {b2}⟩ d1
      (VMap.singleton [] ts1) = VMap.singleton [] t2 := by
    rw [canonUpdate_eq]; dsimp only; rw [hlk_sing, hins_sing, hmerge_sing]
  rw [hupd2] at hstep2
  have ht1'_lk0 : t1'.binds.lookup 0 = none := by
    simp [t1', DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 1 by decide), ht1_lk]
  have ht1'_lk1 : t1'.binds.lookup 1 = some ⟨a2, .inl d1, {b2}⟩ := by simp [t1']
  have her_b1 : ({b1} : Finset Name).erase a1 = {b1} := by
    rw [Finset.erase_eq_of_notMem]; simp [hb1a1.symm]
  have her_c1 : (insert c1 (∅ : Finset Name)).erase a2 = {c1} := by
    rw [Finset.erase_insert_of_ne hc1a2]; simp
  have ht2_eq : t2 = ⟨{(2, 2), (1, 1), (2, 1), (0, 0), (2, 0), (1, 0)},
      (t1'.binds.insert 0 ⟨a1, .inr r0, {b1}⟩).insert 1 ⟨a2, .inl d1, {b2, c1}⟩⟩ := by
    dsimp only [t2]; rw [vtable_mergeTable_eq, hts1_ord]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [VTable.addClass_of_none (k := 0) ht1'_lk0]
    simp only [her_b1]
    rw [VTable.addClass_of_some (k := 1) (existing := ⟨a2, .inl d1, {b2}⟩)
      (by simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 0 by decide), ht1'_lk1])]
    have hu : ({b2} : Finset Name) ∪ {c1} = {b2, c1} := by ext z; simp
    simp only [her_c1, hu]
    congr 1; simp only [VTable.relDom_eq, t1', ht1_rel]; decide
  have ht2_lk : ∀ k, t2.binds.lookup k =
      if k = 1 then some ⟨a2, .inl d1, {b2, c1}⟩
      else if k = 0 then some ⟨a1, .inr r0, {b1}⟩
      else if k = 2 then some ⟨p2, .inl d2, {c2}⟩ else none := by
    intro k; rw [ht2_eq]
    by_cases h1 : k = 1
    · subst h1; simp
    · rw [DMap.lookup_insert_of_ne h1]
      by_cases h0 : k = 0
      · subst h0; simp [h1]
      · rw [DMap.lookup_insert_of_ne h0]
        simp only [t1', DMap.lookup_insert_of_ne h1, ht1_lk]
        by_cases h2 : k = 2 <;> simp [h1, h0, h2]
  have ht2_rel : t2.rel = ({(2, 2), (1, 1), (2, 1), (0, 0), (2, 0), (1, 0)} : Finset (ℤ × ℤ)) := by
    rw [ht2_eq]
  have ht2_dom : t2.binds.dom = ({2, 1, 0} : Finset ℤ) := by
    ext k; rw [dmap_mem_dom_iff_lookup, ht2_lk]
    by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;> by_cases h2 : k = 2 <;> simp [h1, h0, h2]
  have ht2_ord : t2.orderedKeys = [2, 1, 0] :=
    vtable_orderedKeys_by_ranks t2 [2, 1, 0] {(2, 2), (1, 1), (2, 1), (0, 0), (2, 0), (1, 0)}
      (by decide) (by rw [ht2_dom]; decide) ht2_rel (by decide)
  -- Step 3: unfold key 0
  have hk2 : (VMap.lookupOrEmpty (VMap.singleton [] t2) []).firstNonCanonKey = some 0 := by
    rw [hlk_sing, VTable.firstNonCanonKey_eq, ht2_ord]
    simp [ht2_lk]
  have hstep3 := canon_step_of_inr (ν := VMap.singleton [] t2) (l := []) (k := 0)
    (cls := ⟨a1, .inr r0, {b1}⟩) hk2 (by rw [hlk_sing]; simp [ht2_lk]) rfl hu0
  let t3 : VTableX X := ⟨t2.rel, t2.binds.insert 0 ⟨a1, .inl d0, {b1}⟩⟩
  have hupd3 : canonUpdate [] 0 (VMap.singleton [] t2) ⟨a1, .inr r0, {b1}⟩ d0 DMap.empty =
      VMap.singleton [] t3 := by
    have hmR : ∀ ν : VMapX X, VMap.merge ν DMap.empty = ν := VMap.merge_empty_right
    rw [canonUpdate_eq]; dsimp only; rw [hlk_sing, hins_sing, hmR]
  rw [hupd3] at hstep3
  have ht3_lk : ∀ k, t3.binds.lookup k =
      if k = 0 then some ⟨a1, .inl d0, {b1}⟩
      else if k = 1 then some ⟨a2, .inl d1, {b2, c1}⟩
      else if k = 2 then some ⟨p2, .inl d2, {c2}⟩ else none := by
    intro k
    by_cases h0 : k = 0
    · subst h0; simp [t3]
    · simp only [t3, DMap.lookup_insert_of_ne h0, ht2_lk, h0, ite_false]
  have ht3_dom : t3.binds.dom = ({2, 1, 0} : Finset ℤ) := by
    ext k; rw [dmap_mem_dom_iff_lookup, ht3_lk]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h0, h1, h2]
  have ht3_ordKeys : t3.orderedKeys = [2, 1, 0] :=
    vtable_orderedKeys_by_ranks t3 [2, 1, 0] {(2, 2), (1, 1), (2, 1), (0, 0), (2, 0), (1, 0)}
      (by decide) (by rw [ht3_dom]; decide) ht2_rel (by decide)
  have ht3_canon : (VMap.lookupOrEmpty (VMap.singleton [] t3) []).IsCanonical := by
    rw [hlk_sing]; intro k cls hlk
    rw [ht3_lk] at hlk
    split_ifs at hlk <;> cases hlk <;> rfl
  have hstep4 : canon (VMap.singleton [] t3) [] = Lifted.up (VMap.singleton [] t3) :=
    canon_of_isCanonical ht3_canon
  refine ⟨VMap.singleton [] t3, hstep1.trans (hstep2.trans (hstep3.trans hstep4)), ?_, ?_⟩
  · rw [hlk_sing, VTable.ordered_eq, ht3_ordKeys]
    simp [ht3_lk]
  · exact VMap.erase_singleton_self [] t3

/-! ### Shared `R` and `S` Materialization Theorems for Canonical 3-Binding Ackermann Tables -/

private noncomputable def ackRhsStepR (n a b c : Name) : DR (.arrow .int .int) :=
  mkLamR n (mkIfR (mkBinOpR .eq (mkVarR n .int) (mkIntR 0))
    (mkAppR (mkVarR a (.arrow .int .int)) (mkIntR 1))
    (mkAppR (mkVarR b (.arrow .int .int))
      (mkAppR (mkVarR c (.arrow .int .int)) (mkBinOpR .sub (mkVarR n .int) (mkIntR 1)))))

private noncomputable def ackRhsBaseR (n : Name) : DR (.arrow .int .int) :=
  mkLamR n (mkBinOpR .add (mkVarR n .int) (mkIntR 1))

private def ackRhsStepS (n a b c : Name) : DS :=
  mkLamS n (mkIfS (mkBinOpS .eq (mkVarS n) (mkIntS 0))
    (mkAppS (mkVarS a) (mkIntS 1))
    (mkAppS (mkVarS b) (mkAppS (mkVarS c) (mkBinOpS .sub (mkVarS n) (mkIntS 1)))))

private def ackRhsBaseS (n : Name) : DS :=
  mkLamS n (mkBinOpS .add (mkVarS n) (mkIntS 1))

private def ackGeneratedAST (p2 a2 a1 n2 n1 n0 : Name) : BaseExpr :=
  .letRec
    [(p2, .lam n2 (.ite (.binOp .eq (.var n2) (.intLit 0))
       (.app (.var a2) (.intLit 1))
       (.app (.var a2) (.app (.var p2) (.binOp .sub (.var n2) (.intLit 1)))))),
     (a2, .lam n1 (.ite (.binOp .eq (.var n1) (.intLit 0))
       (.app (.var a1) (.intLit 1))
       (.app (.var a1) (.app (.var a2) (.binOp .sub (.var n1) (.intLit 1)))))),
     (a1, .lam n0 (.binOp .add (.var n0) (.intLit 1)))]
    (.var p2)

private theorem ackGeneratedAST_alphaEquiv (p2 a2 a1 n2 n1 n0 : Name)
    (hp2a2 : p2 ≠ a2) (hp2a1 : p2 ≠ a1) (ha2a1 : a2 ≠ a1)
    (hn2p2 : n2 ≠ p2) (hn2a2 : n2 ≠ a2)
    (hn1a2 : n1 ≠ a2) (hn1a1 : n1 ≠ a1) :
    (ackGeneratedAST p2 a2 a1 n2 n1 n0).AlphaEquiv ackExpectedAST := by
  rw [BaseExpr.alphaEquiv_iff_bool]
  simp [ackGeneratedAST, ackExpectedAST, alphaVarRel_eq,
    hp2a2.symm, hp2a1.symm, ha2a1.symm, hn2p2.symm, hn2a2.symm, hn1a2.symm, hn1a1.symm]

private theorem ack_bindRecR_eq_baseAck2 (p2 a2 b2 c2 a1 b1 c1 n2 n1 n0 : Name)
    (hnd : [p2, a2, b2, c2, a1, b1, c1, n2, n1, n0].Nodup) :
    (bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
      [⟨p2, .inl ⟨.arrow .int .int, ackRhsStepR n2 a2 b2 c2⟩, {c2}⟩,
       ⟨a2, .inl ⟨.arrow .int .int, ackRhsStepR n1 a1 b1 c1⟩, {b2, c1}⟩,
       ⟨a1, .inl ⟨.arrow .int .int, ackRhsBaseR n0⟩, {b1}⟩]
      (mkVarR p2 (.arrow .int .int))).toHom DMap.empty [] = meaningBaseR baseAck2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hp2a2, hp2b2, hp2c2, hp2a1, hp2b1, hp2c1, hp2n2, hp2n1, hp2n0⟩,
    ⟨ha2b2, ha2c2, ha2a1, ha2b1, ha2c1, ha2n2, ha2n1, ha2n0⟩,
    ⟨hb2c2, hb2a1, hb2b1, hb2c1, hb2n2, hb2n1, hb2n0⟩,
    ⟨hc2a1, hc2b1, hc2c1, hc2n2, hc2n1, hc2n0⟩,
    ⟨ha1b1, ha1c1, ha1n2, ha1n1, ha1n0⟩,
    ⟨hb1c1, hb1n2, hb1n1, hb1n0⟩,
    ⟨hc1n2, hc1n1, hc1n0⟩, _, _⟩
  let fnTy : BaseTy := .arrow .int .int
  let al : List (Name × Finset Name) := [(p2, {c2}), (a2, {b2, c1}), (a1, {b1})]
  let bs : List (Name × DynDR) :=
    [(p2, ⟨fnTy, substAllR al (ackRhsStepR n2 a2 b2 c2)⟩),
     (a2, ⟨fnTy, substAllR al (ackRhsStepR n1 a1 b1 c1)⟩),
     (a1, ⟨fnTy, substAllR al (ackRhsBaseR n0)⟩)]
  have hsub_lk : ∀ (p : TupleR bs),
      let ρsub := substEnvR a1 {b1} (substEnvR a2 {b2, c1}
        (substEnvR p2 {c2} (extendTupleR bs p DMap.empty)))
      ρsub.lookupTy p2 (.arrow .int .int) = p.1 ∧
      ρsub.lookupTy c2 (.arrow .int .int) = p.1 ∧
      ρsub.lookupTy a2 (.arrow .int .int) = p.2.1 ∧
      ρsub.lookupTy b2 (.arrow .int .int) = p.2.1 ∧
      ρsub.lookupTy c1 (.arrow .int .int) = p.2.1 ∧
      ρsub.lookupTy a1 (.arrow .int .int) = p.2.2.1 ∧
      ρsub.lookupTy b1 (.arrow .int .int) = p.2.2.1 := by
    intro p; dsimp only
    let ρe := extendTupleR bs p DMap.empty
    have he_p2 : ρe.lookup p2 = some ⟨fnTy, p.1⟩ := by
      simp [ρe, bs, extendTupleR_cons, extendTupleR_nil, EnvR.lookup_insertTy_self]
    have he_a2 : ρe.lookup a2 = some ⟨fnTy, p.2.1⟩ := by
      simp [ρe, bs, extendTupleR_cons, extendTupleR_nil,
        EnvR.lookup_insertTy_of_ne _ (Ne.symm hp2a2), EnvR.lookup_insertTy_self]
    have he_a1 : ρe.lookup a1 = some ⟨fnTy, p.2.2.1⟩ := by
      simp [ρe, bs, extendTupleR_cons, extendTupleR_nil,
        EnvR.lookup_insertTy_of_ne _ (Ne.symm hp2a1),
        EnvR.lookup_insertTy_of_ne _ (Ne.symm ha2a1), EnvR.lookup_insertTy_self]
    let ρ1 := substEnvR p2 {c2} ρe
    have h1_p2 : ρ1.lookup p2 = some ⟨fnTy, p.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [hp2c2])]; exact he_p2
    have h1_c2 : ρ1.lookup c2 = some ⟨fnTy, p.1⟩ :=
      substEnvR_lookup_of_mem he_p2 (by simp)
    have h1_a2 : ρ1.lookup a2 = some ⟨fnTy, p.2.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [ha2c2])]; exact he_a2
    have h1_a1 : ρ1.lookup a1 = some ⟨fnTy, p.2.2.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [Ne.symm hc2a1])]; exact he_a1
    let ρ2 := substEnvR a2 {b2, c1} ρ1
    have h2_p2 : ρ2.lookup p2 = some ⟨fnTy, p.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [hp2b2, hp2c1])]; exact h1_p2
    have h2_c2 : ρ2.lookup c2 = some ⟨fnTy, p.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [Ne.symm hb2c2, hc2c1])]; exact h1_c2
    have h2_a2 : ρ2.lookup a2 = some ⟨fnTy, p.2.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [ha2b2, ha2c1])]; exact h1_a2
    have h2_b2 : ρ2.lookup b2 = some ⟨fnTy, p.2.1⟩ :=
      substEnvR_lookup_of_mem h1_a2 (by simp)
    have h2_c1 : ρ2.lookup c1 = some ⟨fnTy, p.2.1⟩ :=
      substEnvR_lookup_of_mem h1_a2 (by simp)
    have h2_a1 : ρ2.lookup a1 = some ⟨fnTy, p.2.2.1⟩ := by
      rw [substEnvR_lookup_of_not_mem (by simp [Ne.symm hb2a1, ha1c1])]; exact h1_a1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [substEnvR_lookupTy_of_not_mem (show p2 ∉ ({b1} : Finset Name) by simp [hp2b1])]
      exact EnvR.lookupTy_of_lookup_some h2_p2
    · rw [substEnvR_lookupTy_of_not_mem (show c2 ∉ ({b1} : Finset Name) by simp [hc2b1])]
      exact EnvR.lookupTy_of_lookup_some h2_c2
    · rw [substEnvR_lookupTy_of_not_mem (show a2 ∉ ({b1} : Finset Name) by simp [ha2b1])]
      exact EnvR.lookupTy_of_lookup_some h2_a2
    · rw [substEnvR_lookupTy_of_not_mem (show b2 ∉ ({b1} : Finset Name) by simp [hb2b1])]
      exact EnvR.lookupTy_of_lookup_some h2_b2
    · rw [substEnvR_lookupTy_of_not_mem (show c1 ∉ ({b1} : Finset Name) by simp [Ne.symm hb1c1])]
      exact EnvR.lookupTy_of_lookup_some h2_c1
    · rw [substEnvR_lookupTy_of_not_mem (show a1 ∉ ({b1} : Finset Name) by simp [ha1b1])]
      exact EnvR.lookupTy_of_lookup_some h2_a1
    · exact substEnvR_lookupTy_of_mem h2_a1 (show b1 ∈ ({b1} : Finset Name) by simp)
  have hstep : ∀ (p : TupleR bs) (v : Flat ℤ),
      (letRecStepR bs [] DMap.empty p).1 v =
        Flat.bindCPO v (fun n => if decide (n = 0) then p.2.1 (Flat.val 1)
          else p.2.1 (p.1 (Flat.val (n - 1)))) ∧
      (letRecStepR bs [] DMap.empty p).2.1 v =
        Flat.bindCPO v (fun n => if decide (n = 0) then p.2.2.1 (Flat.val 1)
          else p.2.2.1 (p.2.1 (Flat.val (n - 1)))) ∧
      (letRecStepR bs [] DMap.empty p).2.2.1 v =
        Flat.bindCPO v (fun n => Flat.val (n + 1)) := by
    intro p v
    obtain ⟨_, hlc2, hla2, hlb2, hlc1, hla1, hlb1⟩ := hsub_lk p
    refine ⟨?_, ?_, ?_⟩
    · change (substAllR al (ackRhsStepR n2 a2 b2 c2)).toHom (extendTupleR bs p DMap.empty) [1] v = _
      simp only [al, substAllR_cons, substAllR_nil, substR_apply, ackRhsStepR]
      rw [mkLamR_apply]
      simp only [mkIfR_apply, mkAppR_apply, mkBinOpR_apply (op := .eq), mkBinOpR_apply (op := .sub),
        mkVarR_apply, mkIntR_apply, EnvR.lookupTy_insertTy_self,
        EnvR.lookupTy_insertTy_of_ne _ ha2n2, EnvR.lookupTy_insertTy_of_ne _ hb2n2,
        EnvR.lookupTy_insertTy_of_ne _ hc2n2, hla2, hlb2, hlc2]
      cases v with
      | bot => rfl
      | up a => simp [Flat.bindCPO_up, evalBinOpR_eq, evalBinOpR_sub, Flat.val_eq_up]
    · change (substAllR al (ackRhsStepR n1 a1 b1 c1)).toHom (extendTupleR bs p DMap.empty)
        [2] v = _
      simp only [al, substAllR_cons, substAllR_nil, substR_apply, ackRhsStepR]
      rw [mkLamR_apply]
      simp only [mkIfR_apply, mkAppR_apply, mkBinOpR_apply (op := .eq), mkBinOpR_apply (op := .sub),
        mkVarR_apply, mkIntR_apply, EnvR.lookupTy_insertTy_self,
        EnvR.lookupTy_insertTy_of_ne _ ha1n1, EnvR.lookupTy_insertTy_of_ne _ hb1n1,
        EnvR.lookupTy_insertTy_of_ne _ hc1n1, hla1, hlb1, hlc1]
      cases v with
      | bot => rfl
      | up a => simp [Flat.bindCPO_up, evalBinOpR_eq, evalBinOpR_sub, Flat.val_eq_up]
    · change (substAllR al (ackRhsBaseR n0)).toHom (extendTupleR bs p DMap.empty) [3] v = _
      simp only [al, substAllR_cons, substAllR_nil, substR_apply, ackRhsBaseR]
      rw [mkLamR_apply]
      simp only [mkBinOpR_apply (op := .add), mkVarR_apply, mkIntR_apply,
        EnvR.lookupTy_insertTy_self]
      cases v with
      | bot => rfl
      | up a => rfl
  let fix3 : TupleR bs := letRecFixR bs [] DMap.empty
  have hfix : letRecStepR bs [] DMap.empty fix3 = fix3 := letRecFixR_eq bs [] DMap.empty
  have hg2 : ∀ v, fix3.1 v = Flat.bindCPO v (fun n => if decide (n = 0) then fix3.2.1 (Flat.val 1)
      else fix3.2.1 (fix3.1 (Flat.val (n - 1)))) := fun v => by
    have h := congrArg (fun p : TupleR bs => p.1 v) hfix.symm
    exact h.trans (hstep fix3 v).1
  have hg1 : ∀ v, fix3.2.1 v = Flat.bindCPO v (fun n => if decide (n = 0) then
      fix3.2.2.1 (Flat.val 1) else fix3.2.2.1 (fix3.2.1 (Flat.val (n - 1)))) := fun v => by
    have h := congrArg (fun p : TupleR bs => p.2.1 v) hfix.symm
    exact h.trans (hstep fix3 v).2.1
  have hg0 : ∀ n : ℤ, fix3.2.2.1 (Flat.val n) = Flat.val (n + 1) := fun n => by
    have h := congrArg (fun p : TupleR bs => p.2.2.1 (Flat.val n)) hfix.symm
    exact h.trans (hstep fix3 (Flat.val n)).2.2
  have hg1_pos : ∀ k : ℕ, fix3.2.1 (Flat.val (k : ℤ)) = Flat.val ((k : ℤ) + 2) := by
    intro k; induction k with
    | zero =>
      rw [Int.ofNat_zero, hg1 (Flat.val 0)]
      simp [Flat.bindCPO_val, hg0]
    | succ k ih =>
      rw [hg1 (Flat.val ((k + 1 : ℕ) : ℤ))]
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [Flat.bindCPO_val, hne, decide_false, Bool.false_eq_true, ↓reduceIte, hsub, ih, hg0]
      exact congrArg Flat.val (by omega)
  have hg2_pos : ∀ k : ℕ, fix3.1 (Flat.val (k : ℤ)) = Flat.val (2 * (k : ℤ) + 3) := by
    intro k; induction k with
    | zero =>
      rw [Int.ofNat_zero, hg2 (Flat.val 0)]
      have h11 := hg1_pos 1
      simp only [Int.ofNat_one] at h11
      simp [Flat.bindCPO_val, h11]
    | succ k ih =>
      rw [hg2 (Flat.val ((k + 1 : ℕ) : ℤ))]
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      simp only [Flat.bindCPO_val, hne, decide_false, Bool.false_eq_true, ↓reduceIte, hsub, ih]
      have harg : (2 * (k : ℤ) + 3) = ((2 * k + 3 : ℕ) : ℤ) := by omega
      rw [harg, hg1_pos (2 * k + 3)]
      exact congrArg Flat.val (by omega)
  have hg2_neg : ∀ n : ℤ, n < 0 → fix3.1 (Flat.val n) = ⊥ := by
    intro n hn
    let _ : OrderBot (TupleR bs) := instOrderBotTupleR bs
    have hbot1 : ∀ j : ℕ, ((letRecStepR bs [] DMap.empty)^[j] ⊥).2.1 ⊥ = ⊥ := by
      intro j; cases j with
      | zero => rfl
      | succ j' =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ ⊥).2.1
    have hiter : ∀ (j : ℕ) (m : ℤ), m < 0 →
        ((letRecStepR bs [] DMap.empty)^[j] ⊥).1 (Flat.val m) = ⊥ := by
      intro j; induction j with
      | zero => intros; rfl
      | succ j ih =>
        intro m hm
        rw [Function.iterate_succ_apply', (hstep _ (Flat.val m)).1]
        have hm0 : m ≠ 0 := by omega
        simp only [Flat.bindCPO_val, hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih (m - 1) (by omega), hbot1 j]
    apply le_antisymm _ bot_le
    refine map_letRecFixR_le bs [] DMap.empty (fun p : TupleR bs => p.1 (Flat.val n)) ?_ ⊥
      (fun j => by rw [hiter j n hn])
    exact ωScottContinuous.of_monotone_map_ωSup
      ⟨fun _ _ h => h.1 (Flat.val n), fun _ => rfl⟩
  have hmean_eq : (bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
      [⟨p2, .inl ⟨.arrow .int .int, ackRhsStepR n2 a2 b2 c2⟩, {c2}⟩,
       ⟨a2, .inl ⟨.arrow .int .int, ackRhsStepR n1 a1 b1 c1⟩, {b2, c1}⟩,
       ⟨a1, .inl ⟨.arrow .int .int, ackRhsBaseR n0⟩, {b1}⟩]
      (mkVarR p2 (.arrow .int .int))).toHom DMap.empty [] = fix3.1 := by
    rw [bindRecR_eq]
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
      mkLetRecR_apply, substAllR_cons, substAllR_nil, substR_apply, mkVarR_apply]
    exact (hsub_lk fix3).1
  rw [hmean_eq]
  obtain ⟨hbase_val, hbase_bot⟩ := meaningBaseR_ack2
  apply ContinuousHom.ext; intro v
  cases v with
  | bot =>
    change fix3.1 ⊥ = meaningBaseR baseAck2 ⊥
    rw [hg2 ⊥, hbase_bot]; rfl
  | up a =>
    change fix3.1 (Flat.val a.val) = meaningBaseR baseAck2 (Flat.val a.val)
    rw [hbase_val a.val]
    by_cases h0 : 0 ≤ a.val
    · rw [ite_eq_left h0]
      lift a.val to ℕ using h0 with k
      exact hg2_pos k
    · rw [ite_eq_right h0]
      exact hg2_neg a.val (by omega)

private theorem ack_bindRecS_eq (p2 a2 b2 c2 a1 b1 c1 n2 n1 n0 : Name)
    (hnd : [p2, a2, b2, c2, a1, b1, c1, n2, n1, n0].Nodup) :
    bindRecS (C := DynCodeVal MemoKey targetS.DynCode)
      [⟨p2, .inl (ackRhsStepS n2 a2 b2 c2), {c2}⟩,
       ⟨a2, .inl (ackRhsStepS n1 a1 b1 c1), {b2, c1}⟩,
       ⟨a1, .inl (ackRhsBaseS n0), {b1}⟩]
      (mkVarS p2) DMap.empty [] =
      Flat.val (ackGeneratedAST p2 a2 a1 n2 n1 n0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hp2a2, hp2b2, hp2c2, hp2a1, hp2b1, hp2c1, hp2n2, hp2n1, hp2n0⟩,
    ⟨ha2b2, ha2c2, ha2a1, ha2b1, ha2c1, ha2n2, ha2n1, ha2n0⟩,
    ⟨hb2c2, hb2a1, hb2b1, hb2c1, hb2n2, hb2n1, hb2n0⟩,
    ⟨hc2a1, hc2b1, hc2c1, hc2n2, hc2n1, hc2n0⟩,
    ⟨ha1b1, ha1c1, ha1n2, ha1n1, ha1n0⟩,
    ⟨hb1c1, hb1n2, hb1n1, hb1n0⟩,
    ⟨hc1n2, hc1n1, hc1n0⟩, _, _⟩
  let ρe : EnvS := ((DMap.empty.insert p2 p2).insert a2 a2).insert a1 a1
  let ρsub : EnvS := substEnvS a1 {b1} (substEnvS a2 {b2, c1} (substEnvS p2 {c2} ρe))
  have hlk_p2 : ρsub.lookup p2 = some p2 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, DMap.lookup_insert_eq,
      hp2c2, hp2b2, hp2c1, hp2b1, hp2a1, hp2a2]
  have hlk_c2 : ρsub.lookup c2 = some p2 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, hc2b1, Ne.symm hb2c2, hc2c1]
  have hlk_a2 : ρsub.lookup a2 = some a2 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, DMap.lookup_insert_eq,
      ha2c2, ha2b2, ha2c1, ha2b1, ha2a1]
  have hlk_b2 : ρsub.lookup b2 = some a2 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, hb2b1]
  have hlk_c1 : ρsub.lookup c1 = some a2 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, Ne.symm hb1c1]
  have hlk_a1 : ρsub.lookup a1 = some a1 := by
    simp [ρsub, ρe, substEnvS_lookup_eq, Ne.symm hc2a1, Ne.symm hb2a1, ha1c1, ha1b1]
  have hlk_b1 : ρsub.lookup b1 = some a1 := by
    simp [ρsub, ρe, substEnvS_lookup_eq]
  rw [bindRecS_eq]
  simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
    mkLetRecS_apply, evalBindsS_cons, evalBindsS_nil, List.foldl_cons, List.foldl_nil,
    substAllS_cons, substAllS_nil, substS_apply, ackRhsStepS, ackRhsBaseS,
    mkLamS_apply, mkIfS_apply, mkAppS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply,
    Flat.bindCPO_val]
  change Flat.val (.letRec
    [(p2, .lam n2 (.ite (.binOp .eq (.var (((ρsub.insert n2 n2).lookup n2).getD n2)) (.intLit 0))
       (.app (.var (((ρsub.insert n2 n2).lookup a2).getD a2)) (.intLit 1))
       (.app (.var (((ρsub.insert n2 n2).lookup b2).getD b2))
         (.app (.var (((ρsub.insert n2 n2).lookup c2).getD c2))
           (.binOp .sub (.var (((ρsub.insert n2 n2).lookup n2).getD n2)) (.intLit 1)))))),
     (a2, .lam n1 (.ite (.binOp .eq (.var (((ρsub.insert n1 n1).lookup n1).getD n1)) (.intLit 0))
       (.app (.var (((ρsub.insert n1 n1).lookup a1).getD a1)) (.intLit 1))
       (.app (.var (((ρsub.insert n1 n1).lookup b1).getD b1))
         (.app (.var (((ρsub.insert n1 n1).lookup c1).getD c1))
           (.binOp .sub (.var (((ρsub.insert n1 n1).lookup n1).getD n1)) (.intLit 1)))))),
     (a1, .lam n0 (.binOp .add (.var (((ρsub.insert n0 n0).lookup n0).getD n0)) (.intLit 1)))]
    (.var ((ρsub.lookup p2).getD p2))) = Flat.val (ackGeneratedAST p2 a2 a1 n2 n1 n0)
  simp only [DMap.lookup_insert, DMap.lookup_insert_of_ne ha2n2, DMap.lookup_insert_of_ne hb2n2,
    DMap.lookup_insert_of_ne hc2n2, DMap.lookup_insert_of_ne ha1n1, DMap.lookup_insert_of_ne hb1n1,
    DMap.lookup_insert_of_ne hc1n1, hlk_p2, hlk_c2, hlk_a2, hlk_b2, hlk_c1, hlk_a1, hlk_b1,
    Option.getD_some]
  rfl

/-! ### §3.2 `codecCack2` Evaluation (`main.tex` L1029–1045) -/

private def cackL2 : Loc := [3, 2, 0, 1]
private def cackL1 : Loc := 3 :: 2 :: 1 :: 2 :: 3 :: 1 :: 1 :: cackL2
private def cackL0 : Loc := 3 :: 2 :: 1 :: 2 :: 3 :: 1 :: 1 :: cackL1

private def cackP2 : Name := .loc [0, 1]
private def cackN2 : Name := .loc (1 :: cackL2)
private def cackA2 : Name := .loc (1 :: 2 :: 3 :: 1 :: 1 :: cackL2)
private def cackB2 : Name := .loc (1 :: 3 :: 3 :: 1 :: 1 :: cackL2)
private def cackC2 : Name := .loc (1 :: 2 :: 3 :: 3 :: 1 :: 1 :: cackL2)
private def cackN1 : Name := .loc (1 :: cackL1)
private def cackA1 : Name := .loc (1 :: 2 :: 3 :: 1 :: 1 :: cackL1)
private def cackB1 : Name := .loc (1 :: 3 :: 3 :: 1 :: 1 :: cackL1)
private def cackC1 : Name := .loc (1 :: 2 :: 3 :: 3 :: 1 :: 1 :: cackL1)
private def cackN0 : Name := .loc (1 :: cackL0)

private theorem cack_names_nodup :
    [cackP2, cackA2, cackB2, cackC2, cackA1, cackB1, cackC1, cackN2, cackN1, cackN0].Nodup := by
  simp [cackP2, cackA2, cackB2, cackC2, cackA1, cackB1, cackC1, cackN2, cackN1, cackN0,
    cackL2, cackL1, cackL0]

private theorem evalCack2_meaning (X : StageTarget) :
    ∃ tbl : VTableX X,
      meaningCodec X codecCack2 =
        Lifted.up (X.bindRecTable tbl (X.mkVar cackP2 (.arrow .int .int)), DMap.empty) ∧
      tbl.ordered =
        [(2, ⟨cackP2, .inl (X.toDyn (X.mkLam cackN2 (t₁ := .int)
            (X.mkIf (X.mkBinOp .eq (X.mkVar cackN2 .int) (X.mkInt 0))
              (X.mkApp (X.mkVar cackA2 (.arrow .int .int)) (X.mkInt 1))
              (X.mkApp (X.mkVar cackB2 (.arrow .int .int))
                (X.mkApp (X.mkVar cackC2 (.arrow .int .int))
                  (X.mkBinOp .sub (X.mkVar cackN2 .int) (X.mkInt 1))))))), {cackC2}⟩),
         (1, ⟨cackA2, .inl (X.toDyn (X.mkLam cackN1 (t₁ := .int)
            (X.mkIf (X.mkBinOp .eq (X.mkVar cackN1 .int) (X.mkInt 0))
              (X.mkApp (X.mkVar cackA1 (.arrow .int .int)) (X.mkInt 1))
              (X.mkApp (X.mkVar cackB1 (.arrow .int .int))
                (X.mkApp (X.mkVar cackC1 (.arrow .int .int))
                  (X.mkBinOp .sub (X.mkVar cackN1 .int) (X.mkInt 1))))))), {cackB2, cackC1}⟩),
         (0, ⟨cackA1, .inl (X.toDyn (X.mkLam cackN0 (t₁ := .int)
            (X.mkBinOp .add (X.mkVar cackN0 .int) (X.mkInt 1)))), {cackB1}⟩)] := by
  let vm : TypedCodec .int := .var (srcVar "m") .int
  let vn : TypedCodec (.code .int) := .var (srcVar "n") (.code .int)
  let ackTy : CodecTy := .arrow .int (.code (.arrow .int .int))
  let vack : TypedCodec ackTy := .var (srcVar "ack") ackTy
  let ackBody : TypedCodec ackTy :=
    .lam (srcVar "m") .int
      (.clam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0))
          (.cBinOp .add vn (.cint (.intLit 1)))
          (.cif (.cBinOp .eq vn (.cint (.intLit 0)))
            (.capp
              (.genletrec (srcVar "l") (.binOp .sub vm (.intLit 1))
                (.app vack (.binOp .sub vm (.intLit 1))))
              (.cint (.intLit 1)))
            (.capp
              (.genletrec (srcVar "l") (.binOp .sub vm (.intLit 1))
                (.app vack (.binOp .sub vm (.intLit 1))))
              (.capp
                (.genletrec (srcVar "l") vm (.app vack vm))
                (.cBinOp .sub vn (.cint (.intLit 1))))))))
  let σ : LocusEnv := DMap.insert (srcVar "l") [] DMap.empty
  let bs : List (Name × DynDC X) := [(srcVar "ack", ⟨ackTy, evalCodec X ackBody σ⟩)]
  let f : TC X ackTy := (letRecFixC bs [1] DMap.empty).1
  have hfix : letRecStepC bs [1] DMap.empty (letRecFixC bs [1] DMap.empty) =
      letRecFixC bs [1] DMap.empty := letRecFixC_eq bs [1] DMap.empty
  have hσ : σ.lookup (srcVar "l") = some [] := by simp [σ]
  have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
  have hmR : ∀ ν : VMapX X, VMap.merge ν DMap.empty = ν := VMap.merge_empty_right
  have hf_eq : ∀ (m : ℤ) (ℓ : Loc), f (Flat.val m) ℓ =
      if decide (m = 0) then
        Lifted.up (X.mkLam (.loc (1 :: ℓ))
          (X.mkBinOp .add (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 1)), DMap.empty)
      else
        Lifted.up (X.mkLam (.loc (1 :: ℓ))
          (X.mkIf (X.mkBinOp .eq (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 0))
            (X.mkApp (X.mkVar (.loc (1 :: 2 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int)) (X.mkInt 1))
            (X.mkApp (X.mkVar (.loc (1 :: 3 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int))
              (X.mkApp (X.mkVar (.loc (1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int))
                (X.mkBinOp .sub (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 1))))),
          ackStepVMap X m
            (.loc (1 :: 2 :: 3 :: 1 :: 1 :: ℓ))
            (.loc (1 :: 3 :: 3 :: 1 :: 1 :: ℓ))
            (.loc (1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val (m - 1)) (3 :: 2 :: 1 :: 2 :: 3 :: 1 :: 1 :: ℓ))))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val (m - 1)) (3 :: 2 :: 1 :: 3 :: 3 :: 1 :: 1 :: ℓ))))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val m) (3 :: 2 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ))))) := by
    intro m ℓ
    have h1 := congrArg (fun p : TupleC X bs => p.1 (Flat.val m) ℓ) hfix.symm
    dsimp only [f]; rw [h1]
    simp only [letRecStepC_eq, evalTupleC_cons, evalTupleC_nil, extendTupleC_cons,
      extendTupleC_nil, bs, ackBody, vm, vn, vack, ackTy,
      evalCodec_lam, evalCodec_clam, evalCodec_ite, evalCodec_binOp, evalCodec_cBinOp,
      evalCodec_cif, evalCodec_capp, evalCodec_genletrec, evalCodec_app, evalCodec_cint,
      evalCodec_var, evalCodec_intLit]
    rw [mkLamC_apply]
    simp only [mkCLamC_apply, mkIfC_apply, mkCIfC_apply, mkCAppC_apply,
      mkGenLetRecC_apply, mkAppC_apply, mkCIntC_apply,
      mkCBinOpC_apply (op := .add), mkCBinOpC_apply (op := .eq), mkCBinOpC_apply (op := .sub),
      mkBinOpC_apply (op := .eq), mkBinOpC_apply (op := .sub),
      mkVarC_apply, mkIntC_apply, hσ, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "m" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "ack" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "ack" ≠ srcVar "m" by simp),
      Flat.bindCPO_val, evalBinOpC_eq, evalBinOpC_sub]
    split_ifs <;> simp only [Lifted.bind_up, hmL, hmR, ackStepVMap]
  let r2 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 2) cackL2))
  let r1 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 1) cackL1))
  let r0 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 0) cackL0))
  let r1b := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 1) (3 :: 2 :: 1 :: 3 :: 3 :: 1 :: 1 :: cackL2)))
  let r2c := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 2) (3 :: 2 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: cackL2)))
  let r0b := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 0) (3 :: 2 :: 1 :: 3 :: 3 :: 1 :: 1 :: cackL1)))
  let r1c := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 1) (3 :: 2 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: cackL1)))
  have hu2 : DynCodeVal.unfold r2 = Lifted.up (X.toDyn (X.mkLam cackN2 (t₁ := .int)
      (X.mkIf (X.mkBinOp .eq (X.mkVar cackN2 .int) (X.mkInt 0))
        (X.mkApp (X.mkVar cackA2 (.arrow .int .int)) (X.mkInt 1))
        (X.mkApp (X.mkVar cackB2 (.arrow .int .int))
          (X.mkApp (X.mkVar cackC2 (.arrow .int .int))
            (X.mkBinOp .sub (X.mkVar cackN2 .int) (X.mkInt 1)))))),
      ackStepVMap X 2 cackA2 cackB2 cackC2 r1 r1b r2c) := by
    dsimp only [r2]; rw [DynCodeVal.unfold_fold, hf_eq 2 cackL2]
    simp only [show ¬(2 : ℤ) = 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (2 : ℤ) - 1 = 1 by decide, Lifted.map_up]
    rfl
  have hu1 : DynCodeVal.unfold r1 = Lifted.up (X.toDyn (X.mkLam cackN1 (t₁ := .int)
      (X.mkIf (X.mkBinOp .eq (X.mkVar cackN1 .int) (X.mkInt 0))
        (X.mkApp (X.mkVar cackA1 (.arrow .int .int)) (X.mkInt 1))
        (X.mkApp (X.mkVar cackB1 (.arrow .int .int))
          (X.mkApp (X.mkVar cackC1 (.arrow .int .int))
            (X.mkBinOp .sub (X.mkVar cackN1 .int) (X.mkInt 1)))))),
      ackStepVMap X 1 cackA1 cackB1 cackC1 r0 r0b r1c) := by
    dsimp only [r1]; rw [DynCodeVal.unfold_fold, hf_eq 1 cackL1]
    simp only [show ¬(1 : ℤ) = 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (1 : ℤ) - 1 = 0 by decide, Lifted.map_up]
    rfl
  have hu0 : DynCodeVal.unfold r0 = Lifted.up (X.toDyn (X.mkLam cackN0 (t₁ := .int)
      (X.mkBinOp .add (X.mkVar cackN0 .int) (X.mkInt 1))), DMap.empty) := by
    dsimp only [r0]; rw [DynCodeVal.unfold_fold, hf_eq 0 cackL0]
    simp only [decide_true, ↓reduceIte, Lifted.map_up]
    rfl
  obtain ⟨ν3, hcan, hord, herase⟩ := ack_canon_three_steps X
    cackP2 cackA2 cackB2 cackC2 cackA1 cackB1 cackC1
    (by simp [cackB2, cackA2, cackL2]) (by simp [cackC2, cackP2, cackL2])
    (by simp [cackB1, cackA1, cackL1, cackL2]) (by simp [cackC1, cackA2, cackL1, cackL2])
    _ _ _ r2 r1 r0 r1b r2c r0b r1c hu2 hu1 hu0
  refine ⟨VMap.lookupOrEmpty ν3 [], ?_, hord⟩
  change (evalCodec X (.letRecLocus (srcVar "l") _) DMap.empty).toHom DMap.empty [] = _
  rw [evalCodec_letRecLocus, mkLetRecLocusC_apply]
  change Lifted.bind ((evalCodec X (.letRec (.cons (srcVar "ack") ackBody .nil)
    (.genletrec (srcVar "l") (.intLit 2) (.app vack (.intLit 2)))) σ).toHom DMap.empty [1]) _ = _
  have hbody : (evalCodec X (.letRec (.cons (srcVar "ack") ackBody .nil)
      (.genletrec (srcVar "l") (.intLit 2) (.app vack (.intLit 2)))) σ).toHom DMap.empty [1] =
      Lifted.up (X.mkVar cackP2 (.arrow .int .int),
        VMap.singleton [] ((VTable.empty : VTableX X).addb 2 cackP2 (.inr r2))) := by
    dsimp only [vack, ackTy]
    simp only [evalCodec_letRec, evalCodecBinds_cons, evalCodecBinds_nil,
      evalCodec_genletrec, evalCodec_app, evalCodec_var, evalCodec_intLit,
      mkLetRecC_apply, mkGenLetRecC_apply, mkAppC_apply, mkVarC_apply, mkIntC_apply,
      hσ, Flat.bindCPO_val, extendTupleC_cons, extendTupleC_nil, EnvC.lookupTy_insertTy_self]
    rfl
  rw [hbody, Lifted.bind_up, hcan, Lifted.bind_up, herase]

/-- §3.2 `M_R^S[cack2]` (`main.tex` L1040–1045): terminates with an AST α-equivalent to the paper's
3-binding mutually recursive Ackermann specialization `ackExpectedAST`. -/
theorem meaningCodecS_cack2 :
    ∃ e : BaseExpr, meaningCodecS codecCack2 = Flat.val e ∧ e.AlphaEquiv ackExpectedAST := by
  obtain ⟨tbl, hm, hord⟩ := evalCack2_meaning targetS
  have hbt : targetS.bindRecTable tbl (targetS.mkVar cackP2 (.arrow .int .int)) =
      bindRecS (C := DynCodeVal MemoKey targetS.DynCode)
        [⟨cackP2, .inl (ackRhsStepS cackN2 cackA2 cackB2 cackC2), {cackC2}⟩,
         ⟨cackA2, .inl (ackRhsStepS cackN1 cackA1 cackB1 cackC1), {cackB2, cackC1}⟩,
         ⟨cackA1, .inl (ackRhsBaseS cackN0), {cackB1}⟩]
        (mkVarS cackP2) :=
    congrArg
      (fun l : List (MemoKey × VClass targetS.DynCode (DynCodeVal MemoKey targetS.DynCode)) =>
        bindRecS (C := DynCodeVal MemoKey targetS.DynCode) (l.map Prod.snd) (mkVarS cackP2)) hord
  have hS : meaningCodecS codecCack2 =
      Flat.val (ackGeneratedAST cackP2 cackA2 cackA1 cackN2 cackN1 cackN0) := by
    rw [meaningCodecS_of_up hm, hbt]
    exact ack_bindRecS_eq cackP2 cackA2 cackB2 cackC2 cackA1 cackB1 cackC1
      cackN2 cackN1 cackN0 cack_names_nodup
  refine ⟨_, hS, ackGeneratedAST_alphaEquiv cackP2 cackA2 cackA1 cackN2 cackN1 cackN0 ?_ ?_ ?_
    ?_ ?_ ?_ ?_⟩ <;>
    simp [cackP2, cackA2, cackA1, cackN2, cackN1, cackL2, cackL1]

/-- §3.2 `M_R^R[cack2] = M_R[ack2]`: full extensional equality of the staged recursive Ackermann
generator's `R`-denotation with `baseAck2` on all `Flat ℤ` inputs (non-negative, negative, and `⊥`).
-/
theorem meaningCodecR_cack2 :
    meaningCodecR codecCack2 = meaningBaseR baseAck2 := by
  obtain ⟨tbl, hm, hord⟩ := evalCack2_meaning targetR
  have hbt : targetR.bindRecTable tbl (targetR.mkVar cackP2 (.arrow .int .int)) =
      bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
        [⟨cackP2, .inl ⟨.arrow .int .int, ackRhsStepR cackN2 cackA2 cackB2 cackC2⟩, {cackC2}⟩,
         ⟨cackA2, .inl ⟨.arrow .int .int, ackRhsStepR cackN1 cackA1 cackB1 cackC1⟩,
           {cackB2, cackC1}⟩,
         ⟨cackA1, .inl ⟨.arrow .int .int, ackRhsBaseR cackN0⟩, {cackB1}⟩]
        (mkVarR cackP2 (.arrow .int .int)) :=
    congrArg
      (fun l : List (MemoKey × VClass targetR.DynCode (DynCodeVal MemoKey targetR.DynCode)) =>
        bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
          (l.map Prod.snd) (mkVarR cackP2 (.arrow .int .int))) hord
  rw [meaningCodecR_of_up hm, hbt]
  exact ack_bindRecR_eq_baseAck2 cackP2 cackA2 cackB2 cackC2 cackA1 cackB1 cackC1
    cackN2 cackN1 cackN0 cack_names_nodup

/-! ### §4 MetaOCaml `codecSack 2` Evaluation (`main.tex` L1197–1208) -/

private def sackL2 : Loc := [3, 2, 1, 3, 0, 2, 1]
private def sackL1 : Loc := 3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: sackL2
private def sackL0 : Loc := 3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: sackL1

private def sackP2 : Name := .loc [1, 3, 0, 2, 1]
private def sackN2 : Name := .loc (1 :: sackL2)
private def sackA2 : Name := .loc (1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: sackL2)
private def sackB2 : Name := .loc (1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: sackL2)
private def sackC2 : Name := .loc (1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: sackL2)
private def sackN1 : Name := .loc (1 :: sackL1)
private def sackA1 : Name := .loc (1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: sackL1)
private def sackB1 : Name := .loc (1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: sackL1)
private def sackC1 : Name := .loc (1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: sackL1)
private def sackN0 : Name := .loc (1 :: sackL0)

private theorem sack_names_nodup :
    [sackP2, sackA2, sackB2, sackC2, sackA1, sackB1, sackC1, sackN2, sackN1, sackN0].Nodup := by
  simp [sackP2, sackA2, sackB2, sackC2, sackA1, sackB1, sackC1, sackN2, sackN1, sackN0,
    sackL2, sackL1, sackL0]

private theorem evalSack2_meaning (X : StageTarget) :
    ∃ tbl : VTableX X,
      meaningCodec X (codecSack 2) =
        Lifted.up (X.bindRecTable tbl (X.mkVar sackP2 (.arrow .int .int)), DMap.empty) ∧
      tbl.ordered =
        [(2, ⟨sackP2, .inl (X.toDyn (X.mkLam sackN2 (t₁ := .int)
            (X.mkIf (X.mkBinOp .eq (X.mkVar sackN2 .int) (X.mkInt 0))
              (X.mkApp (X.mkVar sackA2 (.arrow .int .int)) (X.mkInt 1))
              (X.mkApp (X.mkVar sackB2 (.arrow .int .int))
                (X.mkApp (X.mkVar sackC2 (.arrow .int .int))
                  (X.mkBinOp .sub (X.mkVar sackN2 .int) (X.mkInt 1))))))), {sackC2}⟩),
         (1, ⟨sackA2, .inl (X.toDyn (X.mkLam sackN1 (t₁ := .int)
            (X.mkIf (X.mkBinOp .eq (X.mkVar sackN1 .int) (X.mkInt 0))
              (X.mkApp (X.mkVar sackA1 (.arrow .int .int)) (X.mkInt 1))
              (X.mkApp (X.mkVar sackB1 (.arrow .int .int))
                (X.mkApp (X.mkVar sackC1 (.arrow .int .int))
                  (X.mkBinOp .sub (X.mkVar sackN1 .int) (X.mkInt 1))))))), {sackB2, sackC1}⟩),
         (0, ⟨sackA1, .inl (X.toDyn (X.mkLam sackN0 (t₁ := .int)
            (X.mkBinOp .add (X.mkVar sackN0 .int) (X.mkInt 1)))), {sackB1}⟩)] := by
  let vm : TypedCodec .int := .var (srcVar "m") .int
  let vn : TypedCodec (.code .int) := .var (srcVar "n") (.code .int)
  let vk : TypedCodec .int := .var (srcVar "k") .int
  let loopTy : CodecTy := .arrow .int (.code (.arrow .int .int))
  let gTy : CodecTy := .arrow loopTy loopTy
  let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
  let vg : TypedCodec gTy := .var (srcVar "g") gTy
  let gDef : TypedCodec gTy :=
    .lam (srcVar "loop") loopTy
      (.lam (srcVar "k") .int (.genletrec (srcVar "l") vk (.app vloop vk)))
  let loopBody : TypedCodec loopTy :=
    .lam (srcVar "m") .int
      (.clam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0))
          (.cBinOp .add vn (.cint (.intLit 1)))
          (.cif (.cBinOp .eq vn (.cint (.intLit 0)))
            (.capp (.app (.app vg vloop) (.binOp .sub vm (.intLit 1))) (.cint (.intLit 1)))
            (.capp (.app (.app vg vloop) (.binOp .sub vm (.intLit 1)))
              (.capp (.app (.app vg vloop) vm) (.cBinOp .sub vn (.cint (.intLit 1))))))))
  let σ : LocusEnv := DMap.insert (srcVar "l") [] DMap.empty
  let gVal : TC X gTy := (evalCodec X gDef σ).toHom DMap.empty [1, 1]
  let ρg : EnvC X := EnvC.insertTy DMap.empty (srcVar "g") gTy gVal
  let bs : List (Name × DynDC X) := [(srcVar "loop", ⟨loopTy, evalCodec X loopBody σ⟩)]
  let f : TC X loopTy := (letRecFixC bs [2, 1] ρg).1
  have hfix : letRecStepC bs [2, 1] ρg (letRecFixC bs [2, 1] ρg) =
      letRecFixC bs [2, 1] ρg := letRecFixC_eq bs [2, 1] ρg
  have hσ : σ.lookup (srcVar "l") = some [] := by simp [σ]
  have hg_app : ∀ (lp : TC X loopTy) (k : ℤ) (ℓ₁ ℓ₂ : Loc),
      gVal lp ℓ₁ (Flat.val k) ℓ₂ =
        Lifted.up (X.mkVar (.loc (1 :: ℓ₂)) (.arrow .int .int),
          VMap.singleton [] ((VTable.empty : VTableX X).addb k (.loc (1 :: ℓ₂))
            (.inr (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (lp (Flat.val k) (3 :: 2 :: 1 :: ℓ₂))))))) := by
    intro lp k ℓ₁ ℓ₂
    simp only [gVal, gDef, vk, vloop, loopTy, evalCodec_lam, evalCodec_genletrec, evalCodec_app,
      evalCodec_var]
    rw [mkLamC_apply, mkLamC_apply]
    simp only [mkGenLetRecC_apply, mkAppC_apply, mkVarC_apply, hσ, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "loop" ≠ srcVar "k" by simp),
      Flat.bindCPO_val]
  have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
  have hmR : ∀ ν : VMapX X, VMap.merge ν DMap.empty = ν := VMap.merge_empty_right
  have hf_eq : ∀ (m : ℤ) (ℓ : Loc), f (Flat.val m) ℓ =
      if decide (m = 0) then
        Lifted.up (X.mkLam (.loc (1 :: ℓ))
          (X.mkBinOp .add (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 1)), DMap.empty)
      else
        Lifted.up (X.mkLam (.loc (1 :: ℓ))
          (X.mkIf (X.mkBinOp .eq (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 0))
            (X.mkApp (X.mkVar (.loc (1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int))
              (X.mkInt 1))
            (X.mkApp (X.mkVar (.loc (1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int))
              (X.mkApp
                (X.mkVar (.loc (1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ)) (.arrow .int .int))
                (X.mkBinOp .sub (X.mkVar (.loc (1 :: ℓ)) .int) (X.mkInt 1))))),
          ackStepVMap X m
            (.loc (1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: ℓ))
            (.loc (1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: ℓ))
            (.loc (1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val (m - 1)) (3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 1 :: 1 :: ℓ))))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val (m - 1)) (3 :: 2 :: 1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: ℓ))))
            (DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
              (f (Flat.val m) (3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: ℓ))))) := by
    intro m ℓ
    have h1 := congrArg (fun p : TupleC X bs => p.1 (Flat.val m) ℓ) hfix.symm
    dsimp only [f]; rw [h1]
    simp only [letRecStepC_eq, evalTupleC_cons, evalTupleC_nil, extendTupleC_cons,
      extendTupleC_nil, bs, loopBody, vm, vn, vloop, vg, loopTy, gTy, ρg,
      evalCodec_lam, evalCodec_clam, evalCodec_ite, evalCodec_binOp, evalCodec_cBinOp,
      evalCodec_cif, evalCodec_capp, evalCodec_app, evalCodec_cint, evalCodec_var,
      evalCodec_intLit]
    rw [mkLamC_apply]
    simp only [mkCLamC_apply, mkIfC_apply, mkCIfC_apply, mkCAppC_apply,
      mkAppC_apply, mkCIntC_apply,
      mkCBinOpC_apply (op := .add), mkCBinOpC_apply (op := .eq), mkCBinOpC_apply (op := .sub),
      mkBinOpC_apply (op := .eq), mkBinOpC_apply (op := .sub),
      mkVarC_apply, mkIntC_apply, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "m" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "loop" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "loop" ≠ srcVar "m" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "m" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "loop" by simp),
      Flat.bindCPO_val, evalBinOpC_eq, evalBinOpC_sub]
    split_ifs
    · simp only [Lifted.bind_up, hmR]
    · simp only [hg_app, Lifted.bind_up, hmL, hmR, ackStepVMap]
  let r2 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 2) sackL2))
  let r1 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 1) sackL1))
  let r0 := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (f (Flat.val 0) sackL0))
  let r1b := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 1) (3 :: 2 :: 1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: sackL2)))
  let r2c := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 2) (3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: sackL2)))
  let r0b := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 0) (3 :: 2 :: 1 :: 3 :: 1 :: 3 :: 3 :: 1 :: 1 :: sackL1)))
  let r1c := DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2))
    (f (Flat.val 1) (3 :: 2 :: 1 :: 3 :: 1 :: 2 :: 3 :: 3 :: 1 :: 1 :: sackL1)))
  have hu2 : DynCodeVal.unfold r2 = Lifted.up (X.toDyn (X.mkLam sackN2 (t₁ := .int)
      (X.mkIf (X.mkBinOp .eq (X.mkVar sackN2 .int) (X.mkInt 0))
        (X.mkApp (X.mkVar sackA2 (.arrow .int .int)) (X.mkInt 1))
        (X.mkApp (X.mkVar sackB2 (.arrow .int .int))
          (X.mkApp (X.mkVar sackC2 (.arrow .int .int))
            (X.mkBinOp .sub (X.mkVar sackN2 .int) (X.mkInt 1)))))),
      ackStepVMap X 2 sackA2 sackB2 sackC2 r1 r1b r2c) := by
    dsimp only [r2]; rw [DynCodeVal.unfold_fold, hf_eq 2 sackL2]
    simp only [show ¬(2 : ℤ) = 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (2 : ℤ) - 1 = 1 by decide, Lifted.map_up]
    rfl
  have hu1 : DynCodeVal.unfold r1 = Lifted.up (X.toDyn (X.mkLam sackN1 (t₁ := .int)
      (X.mkIf (X.mkBinOp .eq (X.mkVar sackN1 .int) (X.mkInt 0))
        (X.mkApp (X.mkVar sackA1 (.arrow .int .int)) (X.mkInt 1))
        (X.mkApp (X.mkVar sackB1 (.arrow .int .int))
          (X.mkApp (X.mkVar sackC1 (.arrow .int .int))
            (X.mkBinOp .sub (X.mkVar sackN1 .int) (X.mkInt 1)))))),
      ackStepVMap X 1 sackA1 sackB1 sackC1 r0 r0b r1c) := by
    dsimp only [r1]; rw [DynCodeVal.unfold_fold, hf_eq 1 sackL1]
    simp only [show ¬(1 : ℤ) = 0 by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
      show (1 : ℤ) - 1 = 0 by decide, Lifted.map_up]
    rfl
  have hu0 : DynCodeVal.unfold r0 = Lifted.up (X.toDyn (X.mkLam sackN0 (t₁ := .int)
      (X.mkBinOp .add (X.mkVar sackN0 .int) (X.mkInt 1))), DMap.empty) := by
    dsimp only [r0]; rw [DynCodeVal.unfold_fold, hf_eq 0 sackL0]
    simp only [decide_true, ↓reduceIte, Lifted.map_up]
    rfl
  obtain ⟨ν3, hcan, hord, herase⟩ := ack_canon_three_steps X
    sackP2 sackA2 sackB2 sackC2 sackA1 sackB1 sackC1
    (by simp [sackB2, sackA2, sackL2]) (by simp [sackC2, sackP2, sackL2])
    (by simp [sackB1, sackA1, sackL1, sackL2]) (by simp [sackC1, sackA2, sackL1, sackL2])
    _ _ _ r2 r1 r0 r1b r2c r0b r1c hu2 hu1 hu0
  refine ⟨VMap.lookupOrEmpty ν3 [], ?_, hord⟩
  change (evalCodec X (.letRecLocus (srcVar "l") _) DMap.empty).toHom DMap.empty [] = _
  rw [evalCodec_letRecLocus, mkLetRecLocusC_apply]
  change Lifted.bind ((evalCodec X (.letIn (srcVar "g") gDef
    (.letRec (.cons (srcVar "loop") loopBody .nil)
      (.app (.app vg vloop) (.intLit 2)))) σ).toHom DMap.empty [1]) _ = _
  have hbody : (evalCodec X (.letIn (srcVar "g") gDef
      (.letRec (.cons (srcVar "loop") loopBody .nil)
        (.app (.app vg vloop) (.intLit 2)))) σ).toHom DMap.empty [1] =
      Lifted.up (X.mkVar sackP2 (.arrow .int .int),
        VMap.singleton [] ((VTable.empty : VTableX X).addb 2 sackP2 (.inr r2))) := by
    rw [evalCodec_letIn, mkLetC_apply]
    change (evalCodec X (.letRec (.cons (srcVar "loop") loopBody .nil)
      (.app (.app vg vloop) (.intLit 2))) σ).toHom ρg [2, 1] = _
    dsimp only [vg, vloop, ρg, gTy, loopTy]
    simp only [evalCodec_letRec, evalCodecBinds_cons, evalCodecBinds_nil, evalCodec_app,
      evalCodec_var, evalCodec_intLit, mkLetRecC_apply, mkAppC_apply, mkVarC_apply,
      mkIntC_apply, extendTupleC_cons, extendTupleC_nil, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "loop" by simp)]
    exact hg_app f 2 [3, 1, 0, 2, 1] [3, 0, 2, 1]
  rw [hbody, Lifted.bind_up, hcan, Lifted.bind_up, herase]

/-- §4 `M_R^S[sack 2]` (`main.tex` L1208): MetaOCaml's `sack 2` produces code α-equivalent to
`M_R^S[cack2]`. -/
theorem meaningCodecS_sack2 :
    ∃ e₁ e₂ : BaseExpr,
      meaningCodecS (codecSack 2) = Flat.val e₁ ∧
      meaningCodecS codecCack2 = Flat.val e₂ ∧
      e₁.AlphaEquiv e₂ := by
  obtain ⟨e₂, he₂, hα₂⟩ := meaningCodecS_cack2
  obtain ⟨tbl, hm, hord⟩ := evalSack2_meaning targetS
  have hbt : targetS.bindRecTable tbl (targetS.mkVar sackP2 (.arrow .int .int)) =
      bindRecS (C := DynCodeVal MemoKey targetS.DynCode)
        [⟨sackP2, .inl (ackRhsStepS sackN2 sackA2 sackB2 sackC2), {sackC2}⟩,
         ⟨sackA2, .inl (ackRhsStepS sackN1 sackA1 sackB1 sackC1), {sackB2, sackC1}⟩,
         ⟨sackA1, .inl (ackRhsBaseS sackN0), {sackB1}⟩]
        (mkVarS sackP2) :=
    congrArg
      (fun l : List (MemoKey × VClass targetS.DynCode (DynCodeVal MemoKey targetS.DynCode)) =>
        bindRecS (C := DynCodeVal MemoKey targetS.DynCode) (l.map Prod.snd) (mkVarS sackP2)) hord
  have hS : meaningCodecS (codecSack 2) =
      Flat.val (ackGeneratedAST sackP2 sackA2 sackA1 sackN2 sackN1 sackN0) := by
    rw [meaningCodecS_of_up hm, hbt]
    exact ack_bindRecS_eq sackP2 sackA2 sackB2 sackC2 sackA1 sackB1 sackC1
      sackN2 sackN1 sackN0 sack_names_nodup
  have hα₁ : (ackGeneratedAST sackP2 sackA2 sackA1 sackN2 sackN1 sackN0).AlphaEquiv
      ackExpectedAST := by
    refine ackGeneratedAST_alphaEquiv sackP2 sackA2 sackA1 sackN2 sackN1 sackN0 ?_ ?_ ?_
      ?_ ?_ ?_ ?_ <;>
      simp [sackP2, sackA2, sackA1, sackN2, sackN1, sackL2, sackL1]
  exact ⟨_, e₂, hS, he₂,
    BaseExpr.alphaEquiv_equivalence.trans hα₁ (BaseExpr.alphaEquiv_equivalence.symm hα₂)⟩

/-- §4 `M_R^R[sack 2] = M_R[ack2]`: full extensional equality of `codecSack 2`'s `R`-denotation
with `baseAck2` on all `Flat ℤ` inputs. -/
theorem meaningCodecR_sack2 :
    meaningCodecR (codecSack 2) = meaningBaseR baseAck2 := by
  obtain ⟨tbl, hm, hord⟩ := evalSack2_meaning targetR
  have hbt : targetR.bindRecTable tbl (targetR.mkVar sackP2 (.arrow .int .int)) =
      bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
        [⟨sackP2, .inl ⟨.arrow .int .int, ackRhsStepR sackN2 sackA2 sackB2 sackC2⟩, {sackC2}⟩,
         ⟨sackA2, .inl ⟨.arrow .int .int, ackRhsStepR sackN1 sackA1 sackB1 sackC1⟩,
           {sackB2, sackC1}⟩,
         ⟨sackA1, .inl ⟨.arrow .int .int, ackRhsBaseR sackN0⟩, {sackB1}⟩]
        (mkVarR sackP2 (.arrow .int .int)) :=
    congrArg
      (fun l : List (MemoKey × VClass targetR.DynCode (DynCodeVal MemoKey targetR.DynCode)) =>
        bindRecR (C := DynCodeVal MemoKey targetR.DynCode)
          (l.map Prod.snd) (mkVarR sackP2 (.arrow .int .int))) hord
  rw [meaningCodecR_of_up hm, hbt]
  exact ack_bindRecR_eq_baseAck2 sackP2 sackA2 sackB2 sackC2 sackA1 sackB1 sackC1
    sackN2 sackN1 sackN0 sack_names_nodup

end

end Papers.arxiv_2201_00495
