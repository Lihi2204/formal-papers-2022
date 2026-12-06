module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan,
   "On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes", arXiv:2209.14588 (v1),
   https://arxiv.org/abs/2209.14588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.CycleFactorization
public import PaperLib.Combinatorics.SimpleGraph.CycleFactorization

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Decidable Certificate Checkers for Directed and Undirected Two-Cycle Factorizations

This module provides kernel-reducible Boolean checkers and soundness theorems under standard Lean
axioms for finite two-cycle-length factorizations used in the small-order base cases of
`arXiv:2209.14588`:

1. **Directed two-cycle factorizations**: `checkDirectedTwoCycle` and
   `hasTwoDirectedCycleFactorization_of_checkDirectedTwoCycle`, certifying
   `((⊤ : SimpleGraph (Fin v)).toDigraph).HasTwoDirectedCycleFactorization m r n s` via
   vertex-grouped out-neighbor duplicate checks.
2. **Undirected two-cycle factorizations**: `checkUndirectedTwoCycle` and
   `hasTwoCycleFactorization_of_checkUndirectedTwoCycle`, certifying
   `(⊤ : SimpleGraph (Fin v)).HasTwoCycleFactorization m r n s` for odd `v ≥ 3` via
   vertex-grouped cycle-neighbor duplicate checks.
-/

public section

namespace Papers.arxiv_2209_14588

/-! ### 1. Kernel-Reducible Boolean Checkers -/

/-- Structural Boolean duplicate-freeness test on `List (Fin v)`. -/
@[expose] def listNodup {v : ℕ} : List (Fin v) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodup xs

/-- Successor of `u : Fin v` in a list of cycles `fac`: locates the first cycle `cyc ∈ fac`
containing `u` at index `k = cyc.idxOf u < cyc.length` and returns `cyc[(k + 1) % cyc.length]?`. -/
@[expose] def dirSucc {v : ℕ} (fac : List (List (Fin v))) (u : Fin v) : Option (Fin v) :=
  fac.findSome? fun cyc ↦
    let k := cyc.idxOf u
    if Nat.ble (k + 1) cyc.length then cyc[(k + 1) % cyc.length]? else none

/-- Predecessor of `u : Fin v` in a list of cycles `fac`: locates the first cycle `cyc ∈ fac`
containing `u` at index `k = cyc.idxOf u < cyc.length` and returns
`cyc[(k + cyc.length - 1) % cyc.length]?`. -/
@[expose] def dirPrev {v : ℕ} (fac : List (List (Fin v))) (u : Fin v) : Option (Fin v) :=
  fac.findSome? fun cyc ↦
    let k := cyc.idxOf u
    if Nat.ble (k + 1) cyc.length then cyc[(k + cyc.length - 1) % cyc.length]? else none

/-- Boolean check that `fac : List (List (Fin v))` partitions `Fin v` into pairwise disjoint
cycles each of length `L`. -/
@[expose] def checkCycleFactor (v L : ℕ) (fac : List (List (Fin v))) : Bool :=
  (fac.all fun cyc ↦ cyc.length == L) &&
    fac.flatten.length == v &&
    listNodup fac.flatten

/-- Kernel-reducible Boolean checker for a two-cycle-length directed factorization of
`(⊤ : SimpleGraph (Fin v)).toDigraph` into `r` directed `m`-cycle factors `fm` and `s` directed
`n`-cycle factors `fn`, using vertex-grouped out-neighbor duplicate checks. -/
@[expose] def checkDirectedTwoCycle (v m r n s : ℕ)
    (fm fn : List (List (List (Fin v)))) : Bool :=
  Nat.ble 2 v && Nat.ble 2 m && Nat.ble 2 n &&
    fm.length == r && fn.length == s && r + s + 1 == v &&
    (fm.all fun fac ↦ checkCycleFactor v m fac) &&
    (fn.all fun fac ↦ checkCycleFactor v n fac) &&
    let all := fm ++ fn
    (List.finRange v).all fun u ↦
      let outs := all.map fun fac ↦ (dirSucc fac u).getD u
      outs.length == v - 1 && !(outs.contains u) && listNodup outs

/-- Kernel-reducible Boolean checker for an undirected two-cycle-length factorization of
`(⊤ : SimpleGraph (Fin v))` (for odd `v ≥ 3`) into `r` `m`-cycle factors `fm` and `s` `n`-cycle
factors `fn`, using vertex-grouped neighbor duplicate checks. -/
@[expose] def checkUndirectedTwoCycle (v m r n s : ℕ)
    (fm fn : List (List (List (Fin v)))) : Bool :=
  Nat.ble 3 v && v % 2 == 1 && Nat.ble 3 m && Nat.ble 3 n &&
    fm.length == r && fn.length == s && 2 * (r + s) + 1 == v &&
    (fm.all fun fac ↦ checkCycleFactor v m fac) &&
    (fn.all fun fac ↦ checkCycleFactor v n fac) &&
    let all := fm ++ fn
    (List.finRange v).all fun u ↦
      let succs := all.map fun fac ↦ (dirSucc fac u).getD u
      let prevs := all.map fun fac ↦ (dirPrev fac u).getD u
      let nbrs := succs ++ prevs
      nbrs.length == v - 1 && !(nbrs.contains u) && listNodup nbrs

/-! ### 2. Private Cycle-Partition and Neighbor Lemmas -/

private lemma nodup_of_listNodup {v : ℕ} {l : List (Fin v)}
    (h : listNodup l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private lemma unpack_checkCycleFactor {v L : ℕ} {fac : List (List (Fin v))}
    (h : checkCycleFactor v L fac = true) :
    (∀ cyc ∈ fac, cyc.length = L) ∧ fac.flatten.length = v ∧ fac.flatten.Nodup := by
  simp only [checkCycleFactor, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, nodup_of_listNodup h.2⟩

private lemma mem_flatten_of_checkCycleFactor {v L : ℕ} {fac : List (List (Fin v))}
    (h : checkCycleFactor v L fac = true) (u : Fin v) : u ∈ fac.flatten := by
  obtain ⟨_, hlen, hnodup⟩ := unpack_checkCycleFactor h
  have hcard : fac.flatten.toFinset.card = v := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have heq : fac.flatten.toFinset = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ u)

private lemma findSome?_eq_of_pairwise_disjoint {α β : Type*} {l : List (List α)}
    (hdisj : l.Pairwise List.Disjoint) {f : List α → Option β} {u : α}
    (hnone : ∀ c ∈ l, u ∉ c → f c = none) {cyc : List α} (hcyc : cyc ∈ l) (hu : u ∈ cyc)
    {y : β} (hy : f cyc = some y) :
    l.findSome? f = some y := by
  induction l with
  | nil => cases hcyc
  | cons c cs ih =>
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.mp hcyc with rfl | hmem
    · simp [List.findSome?, hy]
    · have huc : u ∉ c := fun huc ↦ hdisj.1 cyc hmem huc hu
      rw [List.findSome?_cons_of_isNone]
      · exact ih hdisj.2 (fun c' hc' ↦ hnone c' (List.mem_cons_of_mem _ hc')) hmem
      · simp [hnone c List.mem_cons_self huc]

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) (k : ℕ) (hk : k < l.length) :
    l.idxOf l[k] = k := by
  have hlt : l.idxOf l[k] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)
  exact (hnodup.getElem_inj_iff (i := l.idxOf l[k]) (j := k) (hi := hlt) (hj := hk)).mp
    (List.getElem_idxOf hlt)

private lemma dirSucc_getElem {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) {cyc : List (Fin v)} (hcyc : cyc ∈ fac)
    (i : Fin L) :
    dirSucc fac (cyc[i.val]'(by rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]; exact i.isLt)) =
      some (cyc[(i.val + 1) % L]'(by
        rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
  obtain ⟨hlen_all, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨hcyc_nodup_all, hdisj⟩ := List.nodup_flatten.mp hflat_nodup
  have hlen : cyc.length = L := hlen_all cyc hcyc
  have hi : i.val < cyc.length := hlen ▸ i.isLt
  have hmod : (i.val + 1) % cyc.length < cyc.length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  refine findSome?_eq_of_pairwise_disjoint hdisj ?_ hcyc (List.getElem_mem hi) ?_
  · intro c _ huc
    have hnlt : ¬ c.idxOf cyc[i.val] < c.length := mt List.idxOf_lt_length_iff.mp huc
    have hble : Nat.ble (c.idxOf cyc[i.val] + 1) c.length = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simp [hble]
  · have hidx : cyc.idxOf cyc[i.val] = i.val :=
      idxOf_getElem_of_nodup (hcyc_nodup_all cyc hcyc) i hi
    have hble : Nat.ble (i.val + 1) cyc.length = true := Nat.ble_eq.mpr (by omega)
    simp only [hidx, hble, ↓reduceIte, List.getElem?_eq_getElem hmod]
    congr 2
    rw [hlen]

private lemma dirPrev_getElem {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) {cyc : List (Fin v)} (hcyc : cyc ∈ fac)
    (i : Fin L) :
    dirPrev fac (cyc[i.val]'(by rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]; exact i.isLt)) =
      some (cyc[(i.val + L - 1) % L]'(by
        rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
  obtain ⟨hlen_all, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨hcyc_nodup_all, hdisj⟩ := List.nodup_flatten.mp hflat_nodup
  have hlen : cyc.length = L := hlen_all cyc hcyc
  have hi : i.val < cyc.length := hlen ▸ i.isLt
  have hmod : (i.val + cyc.length - 1) % cyc.length < cyc.length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  refine findSome?_eq_of_pairwise_disjoint hdisj ?_ hcyc (List.getElem_mem hi) ?_
  · intro c _ huc
    have hnlt : ¬ c.idxOf cyc[i.val] < c.length := mt List.idxOf_lt_length_iff.mp huc
    have hble : Nat.ble (c.idxOf cyc[i.val] + 1) c.length = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simp [hble]
  · have hidx : cyc.idxOf cyc[i.val] = i.val :=
      idxOf_getElem_of_nodup (hcyc_nodup_all cyc hcyc) i hi
    have hble : Nat.ble (i.val + 1) cyc.length = true := Nat.ble_eq.mpr (by omega)
    simp only [hidx, hble, ↓reduceIte, List.getElem?_eq_getElem hmod]
    congr 2
    rw [hlen]

private lemma exists_cyc_index {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) (u : Fin v) :
    ∃ (cyc : List (Fin v)) (hcyc : cyc ∈ fac) (i : Fin L),
      cyc[i.val]'(by rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]; exact i.isLt) = u := by
  obtain ⟨cyc, hcyc, hu⟩ := List.mem_flatten.mp (mem_flatten_of_checkCycleFactor hfac u)
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu
  have hlen : cyc.length = L := (unpack_checkCycleFactor hfac).1 cyc hcyc
  exact ⟨cyc, hcyc, ⟨k, hlen ▸ hk⟩, hget⟩

private lemma dirSucc_eq_some_getD {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) (u : Fin v) :
    dirSucc fac u = some ((dirSucc fac u).getD u) := by
  obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
  rw [dirSucc_getElem hfac hcyc i]
  rfl

private lemma dirPrev_eq_some_getD {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) (u : Fin v) :
    dirPrev fac u = some ((dirPrev fac u).getD u) := by
  obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
  rw [dirPrev_getElem hfac hcyc i]
  rfl

private lemma succ_mod_ne_self {L k : ℕ} (hL : 2 ≤ L) (hk : k < L) :
    (k + 1) % L ≠ k := by
  by_cases hlt : k + 1 < L
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : k + 1 = L := by omega
    rw [heq, Nat.mod_self]; omega

private lemma dirSucc_ne_self {v L : ℕ} (hL : 2 ≤ L) {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) {u w : Fin v}
    (hw : dirSucc fac u = some w) : u ≠ w := by
  obtain ⟨hlen_all, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨hcyc_nodup_all, _⟩ := List.nodup_flatten.mp hflat_nodup
  obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
  rw [dirSucc_getElem hfac hcyc i, Option.some.injEq] at hw
  subst hw
  intro heq
  have hlen : cyc.length = L := hlen_all cyc hcyc
  have hidx := (hcyc_nodup_all cyc hcyc).getElem_inj_iff
    (hi := hlen ▸ i.isLt) (hj := hlen ▸ Nat.mod_lt _ (by omega)) |>.mp heq
  exact succ_mod_ne_self hL i.isLt hidx.symm

private lemma pred_succ_mod {L k : ℕ} (hk : k < L) :
    ((k + L - 1) % L + 1) % L = k := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : 0 + L - 1 = L - 1 := by omega
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : L - 1 + 1 = L := by omega
    rw [h0, h1, h2, Nat.mod_self]
  · have h1 : k + L - 1 = (k - 1) + L := by omega
    have h2 : (k - 1) % L = k - 1 := Nat.mod_eq_of_lt (by omega)
    have h3 : k - 1 + 1 = k := by omega
    rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hk]

private lemma succ_pred_mod {L k : ℕ} (hk : k < L) :
    ((k + 1) % L + L - 1) % L = k := by
  by_cases hlt : k + 1 < L
  · have h1 : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hlt
    have h2 : k + 1 + L - 1 = k + L := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have heq : k + 1 = L := by omega
    have h1 : 0 + L - 1 = k := by omega
    rw [heq, Nat.mod_self, h1, Nat.mod_eq_of_lt hk]

private lemma dirPrev_eq_some_iff_dirSucc {v L : ℕ} {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) {u w : Fin v} :
    dirPrev fac u = some w ↔ dirSucc fac w = some u := by
  constructor
  · intro hp
    obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
    rw [dirPrev_getElem hfac hcyc i, Option.some.injEq] at hp
    subst hp
    let j : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hj : dirSucc fac (cyc[j.val]'(by
        rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]; exact j.isLt)) = _ :=
      dirSucc_getElem hfac hcyc j
    rw [hj, Option.some.injEq]
    congr 1
    exact pred_succ_mod i.isLt
  · intro hs
    obtain ⟨cyc, hcyc, j, rfl⟩ := exists_cyc_index hfac w
    rw [dirSucc_getElem hfac hcyc j, Option.some.injEq] at hs
    subst hs
    let i : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hi : dirPrev fac (cyc[i.val]'(by
        rw [(unpack_checkCycleFactor hfac).1 cyc hcyc]; exact i.isLt)) = _ :=
      dirPrev_getElem hfac hcyc i
    rw [hi, Option.some.injEq]
    congr 1
    exact succ_pred_mod j.isLt

private def factorBlocks {v : ℕ} (fac : List (List (Fin v))) : Set (Set (Fin v)) :=
  { S | ∃ cyc ∈ fac, S = { x | x ∈ cyc } }

private lemma pairwise_disjoint_of_mem {α : Type*} {l : List (List α)}
    (h : l.Pairwise List.Disjoint) {c₁ c₂ : List α} (hc₁ : c₁ ∈ l) (hc₂ : c₂ ∈ l)
    (hne : c₁ ≠ c₂) : List.Disjoint c₁ c₂ := by
  induction l with
  | nil => cases hc₁
  | cons c cs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hc₁ with rfl | hm₁ <;> rcases List.mem_cons.mp hc₂ with rfl | hm₂
    · exact (hne rfl).elim
    · exact h.1 c₂ hm₂
    · exact (h.1 c₁ hm₁).symm
    · exact ih h.2 hm₁ hm₂

private lemma factorBlocks_partition {v L : ℕ} (hv : 1 ≤ v)
    {fac : List (List (Fin v))} (hfac : checkCycleFactor v L fac = true) :
    (factorBlocks fac).Nonempty ∧
      (factorBlocks fac).PairwiseDisjoint id ∧
      ⋃₀ (factorBlocks fac) = Set.univ := by
  obtain ⟨_, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨_, hdisj⟩ := List.nodup_flatten.mp hflat_nodup
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨cyc₀, hcyc₀, _⟩ :=
      List.mem_flatten.mp (mem_flatten_of_checkCycleFactor hfac ⟨0, hv⟩)
    exact ⟨{ x | x ∈ cyc₀ }, cyc₀, hcyc₀, rfl⟩
  · rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne
    have hc12 : c₁ ≠ c₂ := fun heq ↦ hne (by rw [heq])
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      pairwise_disjoint_of_mem hdisj hc₁ hc₂ hc12 hx₁ hx₂
  · ext u
    simp only [factorBlocks, Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨cyc, hcyc, hu⟩ := List.mem_flatten.mp (mem_flatten_of_checkCycleFactor hfac u)
    exact ⟨{ x | x ∈ cyc }, ⟨cyc, hcyc, rfl⟩, hu⟩

private lemma mem_of_length_pred_nodup {v : ℕ} {u w : Fin v} {l : List (Fin v)}
    (hlen : l.length = v - 1) (hu : u ∉ l) (hnodup : l.Nodup) (hne : u ≠ w) :
    w ∈ l := by
  have hsub : l.toFinset ⊆ Finset.univ.erase u := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun hxu ↦ hu (hxu ▸ List.mem_toFinset.mp hx), Finset.mem_univ x⟩
  have hcard : (Finset.univ.erase u).card ≤ l.toFinset.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      List.toFinset_card_of_nodup hnodup, hlen]
  have heq : l.toFinset = Finset.univ.erase u := Finset.eq_of_subset_of_card_le hsub hcard
  exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩)

/-! ### 3. Directed Factorization Soundness -/

private def dirFactorDigraph {v : ℕ} (fac : List (List (Fin v))) : Digraph (Fin v) where
  Adj u w := dirSucc fac u = some w

private lemma isDirectedCycleFactor_dirFactorDigraph {v L : ℕ} (hv : 2 ≤ v) (hL : 2 ≤ L)
    {fac : List (List (Fin v))} (hfac : checkCycleFactor v L fac = true) :
    ((⊤ : SimpleGraph (Fin v)).toDigraph).IsDirectedCycleFactor L (dirFactorDigraph fac) := by
  obtain ⟨hlen_all, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨hcyc_nodup_all, _⟩ := List.nodup_flatten.mp hflat_nodup
  obtain ⟨hne, hdisj, hcov⟩ := factorBlocks_partition (by omega : 1 ≤ v) hfac
  rw [Digraph.isDirectedCycleFactor_iff, Digraph.isHFactor_iff]
  refine ⟨hL, ?_, factorBlocks fac, hne, hdisj, hcov, ?_, ?_⟩
  · intro u w hadj
    exact dirSucc_ne_self hL hfac hadj
  · intro u w hadj
    obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
    change dirSucc fac _ = some w at hadj
    rw [dirSucc_getElem hfac hcyc i, Option.some.injEq] at hadj
    subst hadj
    exact ⟨{ x | x ∈ cyc }, ⟨cyc, hcyc, rfl⟩, List.getElem_mem _, List.getElem_mem _⟩
  · rintro _ ⟨cyc, hcyc, rfl⟩
    have hlen : cyc.length = L := hlen_all cyc hcyc
    have hnodup : cyc.Nodup := hcyc_nodup_all cyc hcyc
    let f : Fin L → { x : Fin v | x ∈ cyc } :=
      fun i ↦ ⟨cyc[i.val]'(hlen ▸ i.isLt), List.getElem_mem _⟩
    have hinj : Function.Injective f := fun i j hij ↦
      Fin.ext (hnodup.getElem_inj_iff.mp (congrArg Subtype.val hij))
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩
    let iso : (Digraph.directedCycle L).Iso
        ((dirFactorDigraph fac).induce { x : Fin v | x ∈ cyc }) :=
      { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
        map_rel_iff' := fun {i j} ↦ by
          simp only [Digraph.induce_adj, f]
          change dirSucc fac (cyc[i.val]'(hlen ▸ i.isLt)) =
            some (cyc[j.val]'(hlen ▸ j.isLt)) ↔ (Digraph.directedCycle L).Adj i j
          rw [dirSucc_getElem hfac hcyc i, Option.some.injEq, Digraph.directedCycle_adj,
            hnodup.getElem_inj_iff] }
    exact ⟨iso.symm⟩

/-- **Soundness of `checkDirectedTwoCycle`**: if `checkDirectedTwoCycle v m r n s fm fn = true`,
then `2 ≤ v` and `(⊤ : SimpleGraph (Fin v)).toDigraph` admits a two-cycle-length directed
factorization with `r` directed `m`-cycle factors and `s` directed `n`-cycle factors. -/
theorem hasTwoDirectedCycleFactorization_of_checkDirectedTwoCycle
    {v m r n s : ℕ} {fm fn : List (List (List (Fin v)))}
    (h : checkDirectedTwoCycle v m r n s fm fn = true) :
    2 ≤ v ∧ ((⊤ : SimpleGraph (Fin v)).toDigraph).HasTwoDirectedCycleFactorization m r n s := by
  simp only [checkDirectedTwoCycle, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hv, hm⟩, hn⟩, hfm_len⟩, hfn_len⟩, _⟩, hfm_ok⟩, hfn_ok⟩, houts⟩
  refine ⟨hv, Digraph.hasTwoDirectedCycleFactorization_iff.mpr ⟨hm, hn, ?_⟩⟩
  let all := fm ++ fn
  have hall_len : all.length = r + s := by simp [all, hfm_len, hfn_len]
  have hall_succ : ∀ (k : Fin all.length) (u : Fin v),
      dirSucc all[k.val] u = some ((dirSucc all[k.val] u).getD u) := by
    intro k u
    by_cases hk : k.val < fm.length
    · have hmem : all[k.val] ∈ fm := by
        rw [List.getElem_append_left hk]; exact List.getElem_mem hk
      exact dirSucc_eq_some_getD (hfm_ok _ hmem) u
    · have hk' : k.val - fm.length < fn.length := by omega
      have hmem : all[k.val] ∈ fn := by
        rw [List.getElem_append_right (Nat.le_of_not_lt hk)]; exact List.getElem_mem hk'
      exact dirSucc_eq_some_getD (hfn_ok _ hmem) u
  let Fall : Fin all.length → Digraph (Fin v) := fun k ↦ dirFactorDigraph all[k.val]
  have hFall_decomp : ((⊤ : SimpleGraph (Fin v)).toDigraph).IsArcDecomposition Fall := by
    rw [Digraph.isArcDecomposition_iff]
    refine ⟨fun k₁ k₂ hne ↦ ?_, ?_⟩
    · dsimp only
      rw [disjoint_iff]
      ext u w
      simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
      rintro ⟨h₁, h₂⟩
      have hu := houts u (List.mem_finRange u)
      have hnodup : (all.map fun fac ↦ (dirSucc fac u).getD u).Nodup := nodup_of_listNodup hu.2
      change dirSucc all[k₁.val] u = some w at h₁
      change dirSucc all[k₂.val] u = some w at h₂
      have hg₁ : (dirSucc all[k₁.val] u).getD u = w := by simp [h₁]
      have hg₂ : (dirSucc all[k₂.val] u).getD u = w := by simp [h₂]
      have heq : (all.map fun fac ↦ (dirSucc fac u).getD u)[k₁.val]'(by simp) =
          (all.map fun fac ↦ (dirSucc fac u).getD u)[k₂.val]'(by simp) := by
        simp [hg₁, hg₂]
      exact hne (Fin.ext (hnodup.getElem_inj_iff.mp heq))
    · ext u w
      simp only [Digraph.iSup_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun huw ↦ ?_⟩
      · have hu := houts u (List.mem_finRange u)
        change dirSucc all[k.val] u = some w at hk
        have hmem : w ∈ all.map fun fac ↦ (dirSucc fac u).getD u := by
          refine List.mem_map.mpr ⟨all[k.val], List.getElem_mem k.isLt, ?_⟩
          simp [hk]
        exact fun heq ↦ hu.1.2 (heq ▸ hmem)
      · have hu := houts u (List.mem_finRange u)
        have hmem := mem_of_length_pred_nodup hu.1.1 hu.1.2 (nodup_of_listNodup hu.2) huw
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_map] at hidx
        rw [List.getElem_map] at hget
        refine ⟨⟨idx, hidx⟩, ?_⟩
        change dirSucc all[idx] u = some w
        rw [hall_succ ⟨idx, hidx⟩ u, hget]
  let Fm : Fin r → Digraph (Fin v) :=
    fun i ↦ dirFactorDigraph (fm[i.val]'(hfm_len ▸ i.isLt))
  let Fn : Fin s → Digraph (Fin v) :=
    fun j ↦ dirFactorDigraph (fn[j.val]'(hfn_len ▸ j.isLt))
  let e : Fin r ⊕ Fin s ≃ Fin all.length := finSumFinEquiv.trans (finCongr hall_len.symm)
  have hcomp : Fall ∘ e = Sum.elim Fm Fn := by
    funext x
    cases x with
    | inl i =>
      dsimp only [Function.comp_apply, Sum.elim_inl, Fall, Fm, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd, all]
      congr 1
      exact List.getElem_append_left (hfm_len ▸ i.isLt)
    | inr j =>
      have hval : (e (Sum.inr j)).val = fm.length + j.val := by
        simp [e, hfm_len]
      dsimp only [Function.comp_apply, Sum.elim_inr, Fall, Fn]
      congr 1
      have hlt : fm.length + j.val < (fm ++ fn).length := by
        rw [List.length_append, hfn_len]; omega
      have hget : all[(e (Sum.inr j)).val] = (fm ++ fn)[fm.length + j.val]'hlt := by
        dsimp only [all]
        congr 1
      rw [hget, List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1
      omega
  have hdecomp : ((⊤ : SimpleGraph (Fin v)).toDigraph).IsArcDecomposition (Sum.elim Fm Fn) := by
    rw [← hcomp]
    exact hFall_decomp.comp_equiv e
  refine ⟨Fm, Fn, hdecomp, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact isDirectedCycleFactor_dirFactorDigraph hv hm
      (hfm_ok _ (List.getElem_mem (hfm_len ▸ i.isLt)))
  · exact isDirectedCycleFactor_dirFactorDigraph hv hn
      (hfn_ok _ (List.getElem_mem (hfn_len ▸ j.isLt)))

/-! ### 4. Undirected Factorization Soundness -/

private def undirFactorGraph {v : ℕ} (fac : List (List (Fin v))) : SimpleGraph (Fin v) where
  Adj u w := u ≠ w ∧ (dirSucc fac u = some w ∨ dirSucc fac w = some u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma undirFactorGraph_adj_iff {v L : ℕ} (hL : 2 ≤ L) {fac : List (List (Fin v))}
    (hfac : checkCycleFactor v L fac = true) {u w : Fin v} :
    (undirFactorGraph fac).Adj u w ↔ dirSucc fac u = some w ∨ dirPrev fac u = some w := by
  change (u ≠ w ∧ (dirSucc fac u = some w ∨ dirSucc fac w = some u)) ↔ _
  rw [← dirPrev_eq_some_iff_dirSucc hfac (u := u) (w := w)]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with hs | hp
  · exact dirSucc_ne_self hL hfac hs
  · exact (dirSucc_ne_self hL hfac ((dirPrev_eq_some_iff_dirSucc hfac).mp hp)).symm

private lemma cycleGraph_adj_iff_succ_mod {L : ℕ} (hL : 3 ≤ L) (i j : Fin L) :
    (SimpleGraph.cycleGraph L).Adj i j ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin L, (a - b).val = 1 ↔ (b.val + 1) % L = a.val := by
    intro a b
    have hval : (a - b).val = (L - b.val + a.val) % L := by
      rw [Fin.sub_def]
    rw [hval]
    have ha := a.isLt
    have hb := b.isLt
    by_cases hb1 : b.val + 1 < L
    · rw [Nat.mod_eq_of_lt hb1]
      by_cases hle : b.val ≤ a.val
      · have h1 : L - b.val + a.val = (a.val - b.val) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · have hbL : b.val + 1 = L := by omega
      rw [hbL, Nat.mod_self]
      by_cases ha0 : a.val = 0
      · rw [ha0]
        have h1 : L - b.val + 0 = 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        simp
      · by_cases haL : a.val = b.val
        · rw [haL]
          have h1 : L - b.val + b.val = L := by omega
          rw [h1, Nat.mod_self]
          omega
        · have h1 : L - b.val + a.val < L := by omega
          rw [Nat.mod_eq_of_lt h1]
          omega
  rw [hsub i j, hsub j i, or_comm]

private lemma isCycleFactor_undirFactorGraph {v L : ℕ} (hv : 3 ≤ v) (hL : 3 ≤ L)
    {fac : List (List (Fin v))} (hfac : checkCycleFactor v L fac = true) :
    (⊤ : SimpleGraph (Fin v)).IsCycleFactor L (undirFactorGraph fac) := by
  obtain ⟨hlen_all, _, hflat_nodup⟩ := unpack_checkCycleFactor hfac
  obtain ⟨hcyc_nodup_all, _⟩ := List.nodup_flatten.mp hflat_nodup
  obtain ⟨hne, hdisj, hcov⟩ := factorBlocks_partition (by omega : 1 ≤ v) hfac
  rw [SimpleGraph.isCycleFactor_iff, SimpleGraph.isHFactor_iff]
  refine ⟨hL, ?_, factorBlocks fac, hne, hdisj, hcov, ?_, ?_⟩
  · intro u w hadj
    exact hadj.1
  · intro u w hadj
    rw [undirFactorGraph_adj_iff (by omega : 2 ≤ L) hfac] at hadj
    obtain ⟨cyc, hcyc, i, rfl⟩ := exists_cyc_index hfac u
    rcases hadj with hs | hp
    · rw [dirSucc_getElem hfac hcyc i, Option.some.injEq] at hs
      subst hs
      exact ⟨{ x | x ∈ cyc }, ⟨cyc, hcyc, rfl⟩, List.getElem_mem _, List.getElem_mem _⟩
    · rw [dirPrev_getElem hfac hcyc i, Option.some.injEq] at hp
      subst hp
      exact ⟨{ x | x ∈ cyc }, ⟨cyc, hcyc, rfl⟩, List.getElem_mem _, List.getElem_mem _⟩
  · rintro _ ⟨cyc, hcyc, rfl⟩
    have hlen : cyc.length = L := hlen_all cyc hcyc
    have hnodup : cyc.Nodup := hcyc_nodup_all cyc hcyc
    let f : Fin L → { x : Fin v | x ∈ cyc } :=
      fun i ↦ ⟨cyc[i.val]'(hlen ▸ i.isLt), List.getElem_mem _⟩
    have hinj : Function.Injective f := fun i j hij ↦
      Fin.ext (hnodup.getElem_inj_iff.mp (congrArg Subtype.val hij))
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩
    let iso : SimpleGraph.cycleGraph L ≃g
        (undirFactorGraph fac).induce { x : Fin v | x ∈ cyc } :=
      { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
        map_rel_iff' := fun {i j} ↦ by
          change (undirFactorGraph fac).Adj (cyc[i.val]'(hlen ▸ i.isLt))
              (cyc[j.val]'(hlen ▸ j.isLt)) ↔ (SimpleGraph.cycleGraph L).Adj i j
          rw [undirFactorGraph_adj_iff (by omega : 2 ≤ L) hfac,
            dirPrev_eq_some_iff_dirSucc hfac,
            dirSucc_getElem hfac hcyc i, dirSucc_getElem hfac hcyc j,
            Option.some.injEq, Option.some.injEq,
            hnodup.getElem_inj_iff, hnodup.getElem_inj_iff,
            cycleGraph_adj_iff_succ_mod hL i j] }
    exact ⟨iso.symm⟩

/-- **Soundness of `checkUndirectedTwoCycle`**: if
`checkUndirectedTwoCycle v m r n s fm fn = true`, then `3 ≤ v`, `Odd v`, and
`(⊤ : SimpleGraph (Fin v))` admits an undirected two-cycle-length factorization with `r` `m`-cycle
factors and `s` `n`-cycle factors. -/
theorem hasTwoCycleFactorization_of_checkUndirectedTwoCycle
    {v m r n s : ℕ} {fm fn : List (List (List (Fin v)))}
    (h : checkUndirectedTwoCycle v m r n s fm fn = true) :
    3 ≤ v ∧ Odd v ∧ (⊤ : SimpleGraph (Fin v)).HasTwoCycleFactorization m r n s := by
  simp only [checkUndirectedTwoCycle, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hodd_mod⟩, hm⟩, hn⟩, hfm_len⟩, hfn_len⟩, _⟩, hfm_ok⟩, hfn_ok⟩, hnbrs⟩
  have hodd : Odd v := Nat.odd_iff.mpr hodd_mod
  refine ⟨hv, hodd, SimpleGraph.hasTwoCycleFactorization_iff.mpr ⟨hm, hn, ?_⟩⟩
  let all := fm ++ fn
  have hall_len : all.length = r + s := by simp [all, hfm_len, hfn_len]
  have hall_valid : ∀ k : Fin all.length, ∃ L, 3 ≤ L ∧ checkCycleFactor v L all[k.val] = true := by
    intro k
    by_cases hk : k.val < fm.length
    · refine ⟨m, hm, ?_⟩
      have hmem : all[k.val] ∈ fm := by
        rw [List.getElem_append_left hk]; exact List.getElem_mem hk
      exact hfm_ok _ hmem
    · refine ⟨n, hn, ?_⟩
      have hk' : k.val - fm.length < fn.length := by omega
      have hmem : all[k.val] ∈ fn := by
        rw [List.getElem_append_right (Nat.le_of_not_lt hk)]; exact List.getElem_mem hk'
      exact hfn_ok _ hmem
  let Gall : Fin all.length → SimpleGraph (Fin v) := fun k ↦ undirFactorGraph all[k.val]
  have hGall_adj : ∀ (k : Fin all.length) (u w : Fin v),
      (Gall k).Adj u w ↔
        (dirSucc all[k.val] u).getD u = w ∨ (dirPrev all[k.val] u).getD u = w := by
    intro k u w
    obtain ⟨L, hL, hfac⟩ := hall_valid k
    rw [undirFactorGraph_adj_iff (by omega : 2 ≤ L) hfac]
    refine or_congr ?_ ?_
    · conv_lhs => rw [dirSucc_eq_some_getD hfac u]
      exact ⟨Option.some.inj, congrArg some⟩
    · conv_lhs => rw [dirPrev_eq_some_getD hfac u]
      exact ⟨Option.some.inj, congrArg some⟩
  have hGall_decomp : (⊤ : SimpleGraph (Fin v)).IsEdgeDecomposition Gall := by
    rw [SimpleGraph.isEdgeDecomposition_iff]
    refine ⟨fun k₁ k₂ hne ↦ disjoint_iff_inf_le.mpr fun u w ⟨h₁, h₂⟩ ↦ ?_, ?_⟩
    · rw [hGall_adj] at h₁ h₂
      have hu := hnbrs u (List.mem_finRange u)
      have hnodup_all :
          ((all.map fun fac ↦ (dirSucc fac u).getD u) ++
            (all.map fun fac ↦ (dirPrev fac u).getD u)).Nodup := nodup_of_listNodup hu.2
      have hsplit := List.nodup_append.mp hnodup_all
      have hs_nodup := hsplit.1
      have hp_nodup := hsplit.2.1
      have hdisj_sp := hsplit.2.2
      rcases h₁ with h₁s | h₁p <;> rcases h₂ with h₂s | h₂p
      · have heq : (all.map fun fac ↦ (dirSucc fac u).getD u)[k₁.val]'(by simp) =
            (all.map fun fac ↦ (dirSucc fac u).getD u)[k₂.val]'(by simp) := by
          simp [h₁s, h₂s]
        exact hne (Fin.ext (hs_nodup.getElem_inj_iff.mp heq))
      · have hws : w ∈ all.map fun fac ↦ (dirSucc fac u).getD u :=
          List.mem_map.mpr ⟨all[k₁.val], List.getElem_mem k₁.isLt, h₁s⟩
        have hwp : w ∈ all.map fun fac ↦ (dirPrev fac u).getD u :=
          List.mem_map.mpr ⟨all[k₂.val], List.getElem_mem k₂.isLt, h₂p⟩
        exact hdisj_sp w hws w hwp rfl
      · have hwp : w ∈ all.map fun fac ↦ (dirPrev fac u).getD u :=
          List.mem_map.mpr ⟨all[k₁.val], List.getElem_mem k₁.isLt, h₁p⟩
        have hws : w ∈ all.map fun fac ↦ (dirSucc fac u).getD u :=
          List.mem_map.mpr ⟨all[k₂.val], List.getElem_mem k₂.isLt, h₂s⟩
        exact hdisj_sp w hws w hwp rfl
      · have heq : (all.map fun fac ↦ (dirPrev fac u).getD u)[k₁.val]'(by simp) =
            (all.map fun fac ↦ (dirPrev fac u).getD u)[k₂.val]'(by simp) := by
          simp [h₁p, h₂p]
        exact hne (Fin.ext (hp_nodup.getElem_inj_iff.mp heq))
    · ext u w
      simp only [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
      refine ⟨fun ⟨k, hk⟩ ↦ hk.1, fun huw ↦ ?_⟩
      have hu := hnbrs u (List.mem_finRange u)
      have hmem := mem_of_length_pred_nodup hu.1.1 hu.1.2 (nodup_of_listNodup hu.2) huw
      rcases List.mem_append.mp hmem with hms | hmp
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hms
        rw [List.length_map] at hidx
        rw [List.getElem_map] at hget
        exact ⟨⟨idx, hidx⟩, (hGall_adj ⟨idx, hidx⟩ u w).mpr (Or.inl hget)⟩
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmp
        rw [List.length_map] at hidx
        rw [List.getElem_map] at hget
        exact ⟨⟨idx, hidx⟩, (hGall_adj ⟨idx, hidx⟩ u w).mpr (Or.inr hget)⟩
  let Fm : Fin r → SimpleGraph (Fin v) :=
    fun i ↦ undirFactorGraph (fm[i.val]'(hfm_len ▸ i.isLt))
  let Fn : Fin s → SimpleGraph (Fin v) :=
    fun j ↦ undirFactorGraph (fn[j.val]'(hfn_len ▸ j.isLt))
  let e : Fin r ⊕ Fin s ≃ Fin all.length := finSumFinEquiv.trans (finCongr hall_len.symm)
  have hcomp : Gall ∘ e = Sum.elim Fm Fn := by
    funext x
    cases x with
    | inl i =>
      dsimp only [Function.comp_apply, Sum.elim_inl, Gall, Fm, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd, all]
      congr 1
      exact List.getElem_append_left (hfm_len ▸ i.isLt)
    | inr j =>
      have hval : (e (Sum.inr j)).val = fm.length + j.val := by
        simp [e, hfm_len]
      dsimp only [Function.comp_apply, Sum.elim_inr, Gall, Fn]
      congr 1
      have hlt : fm.length + j.val < (fm ++ fn).length := by
        rw [List.length_append, hfn_len]; omega
      have hget : all[(e (Sum.inr j)).val] = (fm ++ fn)[fm.length + j.val]'hlt := by
        dsimp only [all]
        congr 1
      rw [hget, List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1
      omega
  have hdecomp : (⊤ : SimpleGraph (Fin v)).IsEdgeDecomposition (Sum.elim Fm Fn) := by
    rw [← hcomp]
    exact hGall_decomp.comp_equiv e
  refine ⟨Fm, Fn, hdecomp, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact isCycleFactor_undirFactorGraph hv hm
      (hfm_ok _ (List.getElem_mem (hfm_len ▸ i.isLt)))
  · exact isCycleFactor_undirFactorGraph hv hn
      (hfn_ok _ (List.getElem_mem (hfn_len ▸ j.isLt)))

/-! ### 5. Concrete Non-Vacuity & Kernel Benchmark Witnesses -/

private def certDir16Fm : List (List (List (Fin 16))) :=
  [[[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]],
   [[0, 2, 4, 6], [8, 10, 12, 14], [1, 3, 5, 7], [9, 11, 13, 15]],
   [[0, 3, 9, 12], [1, 5, 13, 8], [2, 6, 14, 7], [10, 15, 11, 4]],
   [[0, 4, 15, 2], [1, 11, 7, 5], [3, 14, 9, 13], [10, 8, 12, 6]],
   [[0, 5, 12, 4], [1, 15, 3, 11], [8, 14, 6, 2], [7, 10, 13, 9]],
   [[0, 6, 11, 5], [1, 7, 12, 9], [2, 15, 4, 8], [3, 13, 10, 14]],
   [[0, 7, 15, 10], [1, 12, 2, 14], [3, 6, 13, 11], [4, 9, 8, 5]],
   [[0, 8, 15, 7], [1, 9, 2, 13], [3, 10, 4, 12], [14, 11, 6, 5]]]

private def certDir16Fn : List (List (List (Fin 16))) :=
  [[[0, 9, 3, 1, 4, 2, 5, 8, 6, 12, 10, 7, 11, 15, 14, 13]],
   [[0, 10, 1, 6, 3, 2, 7, 8, 4, 11, 12, 15, 13, 5, 9, 14]],
   [[0, 11, 2, 1, 8, 3, 4, 13, 7, 14, 12, 5, 10, 6, 9, 15]],
   [[0, 12, 1, 10, 2, 9, 4, 14, 5, 3, 7, 13, 6, 15, 8, 11]],
   [[0, 13, 2, 12, 8, 7, 3, 15, 6, 4, 1, 14, 10, 5, 11, 9]],
   [[0, 14, 2, 11, 10, 9, 5, 15, 1, 13, 4, 3, 12, 7, 6, 8]],
   [[0, 15, 5, 2, 10, 3, 8, 13, 12, 11, 14, 4, 7, 9, 6, 1]]]

/-- Concrete `v = 16` non-vacuity and kernel-reduction witness certifying
`((⊤ : SimpleGraph (Fin 16)).toDigraph).HasTwoDirectedCycleFactorization 4 8 16 7`
via `by decide`. -/
theorem hasTwoDirectedCycleFactorization_fin16_four_eight_sixteen_seven :
    (∃ fm fn, checkDirectedTwoCycle 16 4 8 16 7 fm fn = true) ∧
      ((⊤ : SimpleGraph (Fin 16)).toDigraph).HasTwoDirectedCycleFactorization 4 8 16 7 := by
  have hcert : checkDirectedTwoCycle 16 4 8 16 7 certDir16Fm certDir16Fn = true := by decide
  exact ⟨⟨certDir16Fm, certDir16Fn, hcert⟩,
    (hasTwoDirectedCycleFactorization_of_checkDirectedTwoCycle hcert).2⟩

private def certUndir15Fm : List (List (List (Fin 15))) :=
  [[[0, 6, 2], [1, 7, 9], [3, 13, 4], [5, 14, 12], [8, 10, 11]],
   [[0, 8, 3], [1, 11, 13], [2, 7, 12], [4, 10, 14], [5, 6, 9]],
   [[0, 7, 13], [1, 8, 5], [2, 9, 4], [3, 10, 12], [6, 11, 14]],
   [[0, 9, 10], [1, 14, 3], [2, 11, 5], [4, 6, 7], [8, 13, 12]]]

private def certUndir15Fn : List (List (List (Fin 15))) :=
  [[[0, 11, 7, 3, 5], [1, 12, 4, 8, 6], [2, 10, 13, 9, 14]],
   [[0, 14, 8, 9, 12], [1, 4, 11, 3, 2], [5, 13, 6, 10, 7]],
   [[0, 1, 10, 5, 4], [2, 8, 7, 14, 13], [3, 9, 11, 12, 6]]]

/-- Concrete `v = 15` non-vacuity and kernel-reduction witness certifying
`(⊤ : SimpleGraph (Fin 15)).HasTwoCycleFactorization 3 4 5 3` via `by decide`. -/
theorem hasTwoCycleFactorization_fin15_three_four_five_three :
    (∃ fm fn, checkUndirectedTwoCycle 15 3 4 5 3 fm fn = true) ∧
      (⊤ : SimpleGraph (Fin 15)).HasTwoCycleFactorization 3 4 5 3 := by
  have hcert : checkUndirectedTwoCycle 15 3 4 5 3 certUndir15Fm certUndir15Fn = true := by decide
  exact ⟨⟨certUndir15Fm, certUndir15Fn, hcert⟩,
    (hasTwoCycleFactorization_of_checkUndirectedTwoCycle hcert).2.2⟩

end Papers.arxiv_2209_14588

end
