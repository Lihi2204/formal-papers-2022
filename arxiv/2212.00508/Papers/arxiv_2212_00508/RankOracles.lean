module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
public import CslibFrontier.Algorithms.Lean.Query.Matroid.Greedy
public import Papers.arxiv_2212_00508.Defs
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel

/-!
# Rank-Oracle Primitives: Binary Search Exchange, Greedy Basis, and Buffered Relaxation

This module formalizes the three core rank-oracle subroutines of Ta-Wei Tu, *Subquadratic Weighted
Matroid Intersection Under Rank Oracles* (`arXiv:2212.00508`):

* **Lemma 2.1 (`lemma:find_exchange`, `main.tex:337`)**: `findExchangeIn` and `findExchangeOut`
  find an exchange partner in a candidate list `bs` optimizing a key `key : α → κ` in
  `≤ Nat.log 2 bs.length + 1` rank queries (`0` when `bs = []`), via `Cslib.Query.lowerBoundBy`.
* **Lemma 2.2 (`lemma:greedy`, `main.tex:362`)**: `rankGreedyMaxBasis` finds a maximum-weight
  basis of a matroid in `xs.length` rank queries, lifting `Cslib.Query.matroidGreedyMaxBasis` via
  `RankQuery.indepToRank`.
* **Lemma 3.5 (`lemma:relax`, `main.tex:764`)**: `relaxBuffer₁` and `relaxBuffer₂` relax all edges
  from a buffer `B_i` to a target list `R` with respect to lexicographic `(dist, hops)` labels in
  `≤ R.length * (Nat.log 2 B.length + 1)` rank queries.

## Main definitions

* `findExchangeIn`, `findExchangeOut`: rank-oracle binary search for exchange partners.
* `rankGreedyMaxBasis`: rank-oracle maximum-weight basis algorithm.
* `addEdgeCost`, `shiftKey₁`, `shiftKey₂`: lexicographic `(weight, hops)` distance keys.
* `relaxBuffer₁`, `relaxBuffer₂`: batched relaxation from a buffer to a target set.

## Main results

* `lemma_find_exchange_in`, `lemma_find_exchange_out` (`lemma:find_exchange`, `main.tex:337`).
* `lemma_greedy` (`lemma:greedy`, `main.tex:362`).
* `lemma_relax₁`, `lemma_relax₂` (`lemma:relax`, `main.tex:764`).
-/

public section

open Cslib Cslib.Query Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Matroid

namespace Papers.arxiv_2212_00508

/-! ### Rank characterizations of exchange existence -/

section ExchangeRankChars

variable {α : Type*} [DecidableEq α]

private theorem coe_insert_erase_eq {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    ((insert y (S.erase x) : Finset α) : Set α) = insert y (S : Set α) \ {x} := by
  ext z
  simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
    Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hzS, hne⟩)
    · exact ⟨.inl rfl, fun h ↦ hy (h ▸ hx)⟩
    · exact ⟨.inr hzS, hne⟩
  · rintro ⟨rfl | hzS, hne⟩
    · exact .inl rfl
    · exact .inr ⟨hzS, hne⟩

/-- **Rank test for `A`, `x ∈ M.E \ S`**: for an independent set `S`, a nonempty finite set `A`,
and `x ∈ M.E \ S`, there exists `b ∈ A` with `(S \ {b}) ∪ {x} ∈ I` if and only if
`rk((S \ A) ∪ {x}) = |S \ A| + 1`. -/
theorem exists_exchange_in_iff_rank {M : Matroid α} {S A : Finset α} {x : α}
    (hS : M.Indep (S : Set α)) (hAne : A.Nonempty)
    (hxE : x ∈ M.E) (hxS : x ∉ S) :
    (∃ b ∈ A, M.Indep ((insert x (S.erase b) : Finset α) : Set α)) ↔
      (M.eRk ((insert x (S \ A) : Finset α) : Set α)).toNat = (S \ A).card + 1 := by
  have hx_not_sd : x ∉ S \ A := fun h ↦ hxS (Finset.mem_sdiff.mp h).1
  have hcard : (insert x (S \ A)).card = (S \ A).card + 1 := Finset.card_insert_of_notMem hx_not_sd
  have hind_iff :
      (M.eRk ((insert x (S \ A) : Finset α) : Set α)).toNat = (S \ A).card + 1 ↔
        M.Indep ((insert x (S \ A) : Finset α) : Set α) := by
    rw [← hcard]
    have hfin : ((insert x (S \ A) : Finset α) : Set α).Finite := (insert x (S \ A)).finite_toSet
    have hlt : M.eRk ((insert x (S \ A) : Finset α) : Set α) ≠ ⊤ :=
      (M.isRkFinite_of_finite hfin).eRk_lt_top.ne
    rw [← ENat.natCast_inj, ENat.natCast_toNat hlt, ← Set.encard_coe_eq_coe_finsetCard]
    exact (M.indep_iff_eRk_eq_encard_of_finite hfin).symm
  rw [hind_iff]
  constructor
  · rintro ⟨b, hbA, hind⟩
    refine hind.subset (Finset.coe_subset.mpr ?_)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hsd
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hsd).2 (h ▸ hbA),
          (Finset.mem_sdiff.mp hsd).1⟩)
  · intro hind
    by_cases hSx : M.Indep ((insert x S : Finset α) : Set α)
    · obtain ⟨b, hbA⟩ := hAne
      refine ⟨b, hbA, hSx.subset (Finset.coe_subset.mpr ?_)⟩
      exact Finset.insert_subset_insert x (Finset.erase_subset b S)
    · have hxcl : x ∈ M.closure (S : Set α) := by
        rw [hS.mem_closure_iff']
        exact ⟨hxE, fun hi ↦ (hSx (by simpa [Finset.coe_insert] using hi)).elim⟩
      have hC : M.IsCircuit (M.fundCircuit x (S : Set α)) :=
        hS.fundCircuit_isCircuit hxcl hxS
      have hnot_sub : ¬ M.fundCircuit x (S : Set α) ⊆ ((insert x (S \ A) : Finset α) : Set α) :=
        fun hsub ↦ hC.not_indep (hind.subset hsub)
      obtain ⟨b, hbC, hb_not⟩ := Set.not_subset.mp hnot_sub
      have hb_in : b ∈ insert x (S : Set α) := M.fundCircuit_subset_insert x (S : Set α) hbC
      have hbx : b ≠ x := fun h ↦ hb_not (by simp [h])
      have hbS : b ∈ S := by
        rcases Set.mem_insert_iff.mp hb_in with rfl | hm
        · exact absurd rfl hbx
        · exact Finset.mem_coe.mp hm
      have hbA : b ∈ A := by
        by_contra hbnotA
        exact hb_not (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hbS, hbnotA⟩)))
      refine ⟨b, hbA, ?_⟩
      rw [coe_insert_erase_eq hbS hxS]
      exact (hS.mem_fundCircuit_iff hxcl hxS).mp hbC

/-- **Rank test for `B ⊆ M.E \ S`, `x ∈ S`**: for an independent set `S`, `x ∈ S`, and a subset
`A ⊆ M.E \ S`, there exists `b ∈ A` with `(S \ {x}) ∪ {b} ∈ I` if and only if
`|S| ≤ rk((S \ {x}) ∪ A)`. -/
theorem exists_exchange_out_iff_rank {M : Matroid α} {S A : Finset α} {x : α}
    (hS : M.Indep (S : Set α)) (hxS : x ∈ S) (hAE : (A : Set α) ⊆ M.E) (hdisj : Disjoint A S) :
    (∃ b ∈ A, M.Indep ((insert b (S.erase x) : Finset α) : Set α)) ↔
      S.card ≤ (M.eRk (((S.erase x) ∪ A : Finset α) : Set α)).toNat := by
  set T := S.erase x
  have hT : M.Indep (T : Set α) := hS.subset (Finset.coe_subset.mpr (Finset.erase_subset x S))
  have hcardT : T.card + 1 = S.card := Finset.card_erase_add_one hxS
  have hfinTA : ((T ∪ A : Finset α) : Set α).Finite := (T ∪ A).finite_toSet
  have hltTA : M.eRk ((T ∪ A : Finset α) : Set α) ≠ ⊤ :=
    (M.isRkFinite_of_finite hfinTA).eRk_lt_top.ne
  constructor
  · rintro ⟨b, hbA, hind⟩
    have hbT : b ∉ T := fun h ↦
      Finset.disjoint_left.mp hdisj hbA (Finset.mem_of_mem_erase h)
    have hcard_ins : (insert b T).card = S.card := by
      rw [Finset.card_insert_of_notMem hbT, hcardT]
    have hle : M.eRk ((insert b T : Finset α) : Set α) ≤ M.eRk ((T ∪ A : Finset α) : Set α) := by
      refine M.eRk_mono (Finset.coe_subset.mpr ?_)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · exact Finset.mem_union_right _ hbA
      · exact Finset.mem_union_left _ hzT
    rw [hind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hcard_ins] at hle
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hltTA]
    exact hle
  · intro hge
    by_contra hno
    push Not at hno
    have hsub : ((T ∪ A : Finset α) : Set α) ⊆ M.closure (T : Set α) := by
      intro z hz
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzT | hzA
      · exact M.subset_closure (T : Set α) hT.subset_ground (Finset.mem_coe.mpr hzT)
      · rw [hT.mem_closure_iff']
        exact ⟨hAE (Finset.mem_coe.mpr hzA),
          fun hi ↦ (hno z hzA (by simpa [Finset.coe_insert] using hi)).elim⟩
    have hle : M.eRk ((T ∪ A : Finset α) : Set α) ≤ M.eRk (T : Set α) := by
      calc M.eRk ((T ∪ A : Finset α) : Set α)
          ≤ M.eRk (M.closure (T : Set α)) := M.eRk_mono hsub
        _ = M.eRk (T : Set α) := M.eRk_closure_eq (T : Set α)
    rw [hT.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard] at hle
    have hge_e : (S.card : ℕ∞) ≤ M.eRk ((T ∪ A : Finset α) : Set α) := by
      rw [← ENat.natCast_toNat hltTA]
      exact Nat.cast_le.mpr hge
    have hlt_e : (S.card : ℕ∞) ≤ (T.card : ℕ∞) := hge_e.trans hle
    have hlt_n : S.card ≤ T.card := Nat.cast_le.mp hlt_e
    omega

end ExchangeRankChars

/-! ### Lemma 2.1 (`lemma:find_exchange`): Rank-oracle binary search -/

section FindExchange

variable {α : Type} {κ : Type*} [DecidableEq α] [LinearOrder κ]

omit [DecidableEq α] in
private theorem mergeSort_sorted (key : α → κ) (bs : List α) :
    let L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
    L.Perm bs ∧ L.length = bs.length ∧ L.Pairwise (fun a b ↦ key a ≤ key b) := by
  intro L
  have hperm : L.Perm bs := List.mergeSort_perm bs _
  have hpw := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b)) (l := bs)
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (key a) (key b))
  exact ⟨hperm, hperm.length_eq, hpw.imp fun h ↦ by simpa using h⟩

/-- Rank-oracle binary search (`lemma:find_exchange`, Case 1: `bs ⊆ S`, `x ∉ S`).
Finds an element `b ∈ bs` minimizing `key b` such that `(S \ {b}) ∪ {x} ∈ I`, or returns `none`
if no such element exists, using `≤ Nat.log 2 bs.length + 1` rank queries (`0` when `bs = []`). -/
@[expose] def findExchangeIn (S : Finset α) (bs : List α) (x : α) (key : α → κ) :
    FreeM (RankQuery α) (Option α) :=
  let L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
  do
    let k ← lowerBoundBy
      (fun j ↦ do
        let A := (L.take (j + 1)).toFinset
        let r ← RankQuery.ask (insert x (S \ A))
        pure (decide (r ≠ (S \ A).card + 1)))
      0 L.length
    if h : k < L.length then pure (some (L[k]'h)) else pure none

/-- Rank-oracle binary search (`lemma:find_exchange`, Case 2: `bs ⊆ M.E \ S`, `x ∈ S`).
Finds an element `b ∈ bs` minimizing `key b` such that `(S \ {x}) ∪ {b} ∈ I`, or returns `none`
if no such element exists, using `≤ Nat.log 2 bs.length + 1` rank queries (`0` when `bs = []`). -/
@[expose] def findExchangeOut (S : Finset α) (bs : List α) (x : α) (key : α → κ) :
    FreeM (RankQuery α) (Option α) :=
  let L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
  do
    let k ← lowerBoundBy
      (fun j ↦ do
        let A := (L.take (j + 1)).toFinset
        let r ← RankQuery.ask ((S.erase x) ∪ A)
        pure (decide (r < S.card)))
      0 L.length
    if h : k < L.length then pure (some (L[k]'h)) else pure none

theorem countQueries_findExchangeIn_nil (oracle : {ι : Type} → RankQuery α ι → ι)
    (S : Finset α) (x : α) (key : α → κ) :
    (findExchangeIn S [] x key).countQueries oracle = 0 := by
  simp only [findExchangeIn, List.mergeSort_nil, List.length_nil]
  rw [FreeM.countQueries_bind, countQueries_lowerBoundBy_of_le _ _ le_rfl]
  simp [lowerBoundBy]

theorem countQueries_findExchangeIn_le (oracle : {ι : Type} → RankQuery α ι → ι)
    (S : Finset α) (bs : List α) (x : α) (key : α → κ) :
    (findExchangeIn S bs x key).countQueries oracle ≤
      if bs = [] then 0 else Nat.log 2 bs.length + 1 := by
  by_cases hbs : bs = []
  · subst hbs; simp [countQueries_findExchangeIn_nil]
  · simp only [hbs, ↓reduceIte, findExchangeIn]
    set L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
    have hlen : L.length = bs.length := (mergeSort_sorted key bs).2.1
    rw [FreeM.countQueries_bind]
    have hcont : ∀ m, (if h : m < L.length then pure (some (L[m]'h)) else pure none :
        FreeM (RankQuery α) (Option α)).countQueries oracle = 0 := fun m ↦ by
      split_ifs <;> rfl
    rw [hcont, add_zero]
    have h1 := countQueries_lowerBoundBy_le oracle
      (fun j ↦ do
        let A := (L.take (j + 1)).toFinset
        let r ← RankQuery.ask (insert x (S \ A))
        pure (decide (r ≠ (S \ A).card + 1)))
      (c := 1) (lo := 0) (hi := L.length)
      (fun m _ _ ↦ by simp)
    simpa [hlen] using h1

theorem countQueries_findExchangeOut_nil (oracle : {ι : Type} → RankQuery α ι → ι)
    (S : Finset α) (x : α) (key : α → κ) :
    (findExchangeOut S [] x key).countQueries oracle = 0 := by
  simp only [findExchangeOut, List.mergeSort_nil, List.length_nil]
  rw [FreeM.countQueries_bind, countQueries_lowerBoundBy_of_le _ _ le_rfl]
  simp [lowerBoundBy]

theorem countQueries_findExchangeOut_le (oracle : {ι : Type} → RankQuery α ι → ι)
    (S : Finset α) (bs : List α) (x : α) (key : α → κ) :
    (findExchangeOut S bs x key).countQueries oracle ≤
      if bs = [] then 0 else Nat.log 2 bs.length + 1 := by
  by_cases hbs : bs = []
  · subst hbs; simp [countQueries_findExchangeOut_nil]
  · simp only [hbs, ↓reduceIte, findExchangeOut]
    set L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
    have hlen : L.length = bs.length := (mergeSort_sorted key bs).2.1
    rw [FreeM.countQueries_bind]
    have hcont : ∀ m, (if h : m < L.length then pure (some (L[m]'h)) else pure none :
        FreeM (RankQuery α) (Option α)).countQueries oracle = 0 := fun m ↦ by
      split_ifs <;> rfl
    rw [hcont, add_zero]
    have h1 := countQueries_lowerBoundBy_le oracle
      (fun j ↦ do
        let A := (L.take (j + 1)).toFinset
        let r ← RankQuery.ask ((S.erase x) ∪ A)
        pure (decide (r < S.card)))
      (c := 1) (lo := 0) (hi := L.length)
      (fun m _ _ ↦ by simp)
    simpa [hlen] using h1

/-- **Lemma 2.1 (`lemma:find_exchange`, `main.tex:337`, Case `B ⊆ S, x ∈ M.E \ S`)**:
correctness and `O(log |B|)` rank-query complexity of `findExchangeIn`. -/
theorem lemma_find_exchange_in {M : Matroid α}
    {oracle : {ι : Type} → RankQuery α ι → ι} (hM : RankQuery.ImplementsMatroid oracle M)
    {S : Finset α} {bs : List α} {x : α} (key : α → κ)
    (hS : M.Indep (S : Set α)) (hxE : x ∈ M.E) (hxS : x ∉ S) :
    (match (findExchangeIn S bs x key).eval oracle with
     | some b =>
         b ∈ bs ∧ M.Indep ((insert x (S.erase b) : Finset α) : Set α) ∧
           ∀ b' ∈ bs, M.Indep ((insert x (S.erase b') : Finset α) : Set α) → key b ≤ key b'
     | none =>
         ∀ b ∈ bs, ¬ M.Indep ((insert x (S.erase b) : Finset α) : Set α)) ∧
      (findExchangeIn S bs x key).countQueries oracle ≤
        if bs = [] then 0 else Nat.log 2 bs.length + 1 := by
  refine ⟨?_, countQueries_findExchangeIn_le oracle S bs x key⟩
  set L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
  obtain ⟨hperm, hlen, hpw⟩ := mergeSort_sorted key bs
  have hmemL : ∀ z, z ∈ L ↔ z ∈ bs := fun z ↦ hperm.mem_iff
  let ask : ℕ → FreeM (RankQuery α) Bool := fun j ↦ do
    let A := (L.take (j + 1)).toFinset
    let r ← RankQuery.ask (insert x (S \ A))
    pure (decide (r ≠ (S \ A).card + 1))
  let t : ℕ → Bool := fun j ↦ (ask j).eval oracle
  have ht_iff : ∀ j, j < L.length →
      (t j = false ↔
        ∃ b ∈ L.take (j + 1), M.Indep ((insert x (S.erase b) : Finset α) : Set α)) := by
    intro j hj
    have hAne : (L.take (j + 1)).toFinset.Nonempty := by
      refine ⟨L[0]'(by omega), List.mem_toFinset.mpr ?_⟩
      have h0 : 0 < (L.take (j + 1)).length := by simp; omega
      have hget := List.getElem_mem h0
      simpa [List.getElem_take] using hget
    have heq := exists_exchange_in_iff_rank hS hAne hxE hxS
    simp only [List.mem_toFinset] at heq
    have ht_eval : t j = decide (oracle (.rank (insert x (S \ (L.take (j + 1)).toFinset))) ≠
        (S \ (L.take (j + 1)).toFinset).card + 1) := rfl
    have hrk : oracle (.rank (insert x (S \ (L.take (j + 1)).toFinset))) =
        (M.eRk ((insert x (S \ (L.take (j + 1)).toFinset) : Finset α) : Set α)).toNat := hM _
    rw [ht_eval, hrk, decide_eq_false_iff_not, not_not]
    exact heq.symm
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < L.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' ht'
    by_contra hnot
    have hfm : t m = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨b, hb, hind⟩ := (ht_iff m (lt_of_le_of_lt hmm' hm')).mp hfm
    have hb' : b ∈ L.take (m' + 1) := by
      have htake : L.take (m + 1) = (L.take (m' + 1)).take (m + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake] at hb
      exact List.mem_of_mem_take hb
    have hfm' : t m' = false := (ht_iff m' hm').mpr ⟨b, hb', hind⟩
    rw [ht'] at hfm'; cases hfm'
  obtain ⟨_, hkle, hlt_true, hge_false⟩ := lowerBound_spec t (lo := 0) (hi := L.length) hmono
  have heval : (findExchangeIn S bs x key).eval oracle =
      if h : lowerBound t 0 L.length < L.length then some (L[lowerBound t 0 L.length]'h)
      else none := by
    change (lowerBoundBy ask 0 L.length >>= fun k ↦
      if h : k < L.length then pure (some (L[k]'h)) else pure none).eval oracle = _
    rw [FreeM.eval_bind, eval_lowerBoundBy]
    split_ifs <;> rfl
  rw [heval]
  set k := lowerBound t 0 L.length
  by_cases hk : k < L.length
  · simp only [hk, ↓reduceDIte]
    have hfk : t k = false := hge_false k le_rfl hk
    obtain ⟨b0, hb0_mem, hb0_ind⟩ := (ht_iff k hk).mp hfk
    have hb0_eq : b0 = L[k]'hk := by
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hb0_mem
      rcases hb0_mem with hprev | rfl
      · by_cases hk0 : k = 0
        · simp [hk0] at hprev
        · have htm : t (k - 1) = true := hlt_true (k - 1) (Nat.zero_le _) (by omega)
          have hprev' : b0 ∈ L.take ((k - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
          have hfm : t (k - 1) = false := (ht_iff (k - 1) (by omega)).mpr ⟨b0, hprev', hb0_ind⟩
          rw [htm] at hfm; cases hfm
      · rfl
    subst hb0_eq
    refine ⟨(hmemL _).mp (List.getElem_mem hk), hb0_ind, ?_⟩
    intro b' hb' hind'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmemL b').mpr hb')
    by_cases hki : k ≤ i
    · rcases eq_or_lt_of_le hki with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw k i hk hi hlt
    · have hik : i < k := by omega
      have hti : t i = true := hlt_true i (Nat.zero_le _) hik
      have hmem_take : L[i]'hi ∈ L.take (i + 1) := by
        rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
        exact .inr rfl
      have hfi : t i = false := (ht_iff i hi).mpr ⟨L[i]'hi, hmem_take, hind'⟩
      rw [hti] at hfi; cases hfi
  · simp only [hk, ↓reduceDIte]
    intro b hb hind
    have hk_eq : k = L.length := by
      have : k ≤ L.length := by simpa using hkle
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmemL b).mpr hb)
    have hti : t i = true := hlt_true i (Nat.zero_le _) (hk_eq ▸ hi)
    have hmem_take : L[i]'hi ∈ L.take (i + 1) := by
      rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
      exact .inr rfl
    have hfi : t i = false := (ht_iff i hi).mpr ⟨L[i]'hi, hmem_take, hind⟩
    rw [hti] at hfi; cases hfi

/-- **Lemma 2.1 (`lemma:find_exchange`, `main.tex:337`, Case `B ⊆ M.E \ S, x ∈ S`)**:
correctness and `O(log |B|)` rank-query complexity of `findExchangeOut`. -/
theorem lemma_find_exchange_out {M : Matroid α}
    {oracle : {ι : Type} → RankQuery α ι → ι} (hM : RankQuery.ImplementsMatroid oracle M)
    {S : Finset α} {bs : List α} {x : α} (key : α → κ)
    (hS : M.Indep (S : Set α)) (hxS : x ∈ S)
    (hbsE : ∀ b ∈ bs, b ∈ M.E) (hbsS : ∀ b ∈ bs, b ∉ S) :
    (match (findExchangeOut S bs x key).eval oracle with
     | some b =>
         b ∈ bs ∧ M.Indep ((insert b (S.erase x) : Finset α) : Set α) ∧
           ∀ b' ∈ bs, M.Indep ((insert b' (S.erase x) : Finset α) : Set α) → key b ≤ key b'
     | none =>
         ∀ b ∈ bs, ¬ M.Indep ((insert b (S.erase x) : Finset α) : Set α)) ∧
      (findExchangeOut S bs x key).countQueries oracle ≤
        if bs = [] then 0 else Nat.log 2 bs.length + 1 := by
  refine ⟨?_, countQueries_findExchangeOut_le oracle S bs x key⟩
  set L := bs.mergeSort (fun a b ↦ decide (key a ≤ key b))
  obtain ⟨hperm, hlen, hpw⟩ := mergeSort_sorted key bs
  have hmemL : ∀ z, z ∈ L ↔ z ∈ bs := fun z ↦ hperm.mem_iff
  let ask : ℕ → FreeM (RankQuery α) Bool := fun j ↦ do
    let A := (L.take (j + 1)).toFinset
    let r ← RankQuery.ask ((S.erase x) ∪ A)
    pure (decide (r < S.card))
  let t : ℕ → Bool := fun j ↦ (ask j).eval oracle
  have ht_iff : ∀ j, j < L.length →
      (t j = false ↔
        ∃ b ∈ L.take (j + 1), M.Indep ((insert b (S.erase x) : Finset α) : Set α)) := by
    intro j _
    have hAE : ((L.take (j + 1)).toFinset : Set α) ⊆ M.E := by
      intro z hz
      exact hbsE z
        ((hmemL z).mp (List.mem_of_mem_take (List.mem_toFinset.mp (Finset.mem_coe.mp hz))))
    have hdisj : Disjoint (L.take (j + 1)).toFinset S := by
      rw [Finset.disjoint_left]
      intro z hz
      exact hbsS z ((hmemL z).mp (List.mem_of_mem_take (List.mem_toFinset.mp hz)))
    have heq := exists_exchange_out_iff_rank hS hxS hAE hdisj
    simp only [List.mem_toFinset] at heq
    have ht_eval : t j = decide (oracle (.rank ((S.erase x) ∪ (L.take (j + 1)).toFinset)) <
        S.card) := rfl
    have hrk : oracle (.rank ((S.erase x) ∪ (L.take (j + 1)).toFinset)) =
        (M.eRk (((S.erase x) ∪ (L.take (j + 1)).toFinset : Finset α) : Set α)).toNat := hM _
    rw [ht_eval, hrk, decide_eq_false_iff_not, not_lt]
    exact heq.symm
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < L.length → t m' = true → t m = true := by
    intro m m' _ hmm' hm' ht'
    by_contra hnot
    have hfm : t m = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨b, hb, hind⟩ := (ht_iff m (lt_of_le_of_lt hmm' hm')).mp hfm
    have hb' : b ∈ L.take (m' + 1) := by
      have htake : L.take (m + 1) = (L.take (m' + 1)).take (m + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake] at hb
      exact List.mem_of_mem_take hb
    have hfm' : t m' = false := (ht_iff m' hm').mpr ⟨b, hb', hind⟩
    rw [ht'] at hfm'; cases hfm'
  obtain ⟨_, hkle, hlt_true, hge_false⟩ := lowerBound_spec t (lo := 0) (hi := L.length) hmono
  have heval : (findExchangeOut S bs x key).eval oracle =
      if h : lowerBound t 0 L.length < L.length then some (L[lowerBound t 0 L.length]'h)
      else none := by
    change (lowerBoundBy ask 0 L.length >>= fun k ↦
      if h : k < L.length then pure (some (L[k]'h)) else pure none).eval oracle = _
    rw [FreeM.eval_bind, eval_lowerBoundBy]
    split_ifs <;> rfl
  rw [heval]
  set k := lowerBound t 0 L.length
  by_cases hk : k < L.length
  · simp only [hk, ↓reduceDIte]
    have hfk : t k = false := hge_false k le_rfl hk
    obtain ⟨b0, hb0_mem, hb0_ind⟩ := (ht_iff k hk).mp hfk
    have hb0_eq : b0 = L[k]'hk := by
      rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton] at hb0_mem
      rcases hb0_mem with hprev | rfl
      · by_cases hk0 : k = 0
        · simp [hk0] at hprev
        · have htm : t (k - 1) = true := hlt_true (k - 1) (Nat.zero_le _) (by omega)
          have hprev' : b0 ∈ L.take ((k - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
          have hfm : t (k - 1) = false := (ht_iff (k - 1) (by omega)).mpr ⟨b0, hprev', hb0_ind⟩
          rw [htm] at hfm; cases hfm
      · rfl
    subst hb0_eq
    refine ⟨(hmemL _).mp (List.getElem_mem hk), hb0_ind, ?_⟩
    intro b' hb' hind'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmemL b').mpr hb')
    by_cases hki : k ≤ i
    · rcases eq_or_lt_of_le hki with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw k i hk hi hlt
    · have hik : i < k := by omega
      have hti : t i = true := hlt_true i (Nat.zero_le _) hik
      have hmem_take : L[i]'hi ∈ L.take (i + 1) := by
        rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
        exact .inr rfl
      have hfi : t i = false := (ht_iff i hi).mpr ⟨L[i]'hi, hmem_take, hind'⟩
      rw [hti] at hfi; cases hfi
  · simp only [hk, ↓reduceDIte]
    intro b hb hind
    have hk_eq : k = L.length := by
      have : k ≤ L.length := by simpa using hkle
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmemL b).mpr hb)
    have hti : t i = true := hlt_true i (Nat.zero_le _) (hk_eq ▸ hi)
    have hmem_take : L[i]'hi ∈ L.take (i + 1) := by
      rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
      exact .inr rfl
    have hfi : t i = false := (ht_iff i hi).mpr ⟨L[i]'hi, hmem_take, hind⟩
    rw [hti] at hfi; cases hfi

end FindExchange

/-! ### Lemma 2.2 (`lemma:greedy`): Rank-oracle greedy maximum-weight basis -/

section RankGreedy

variable {α : Type} {β : Type*} [DecidableEq α]

/-- Rank-oracle greedy algorithm (`lemma:greedy`, `main.tex:362`): lifts
`Cslib.Query.matroidGreedyMaxBasis` from independence queries to rank queries via
`RankQuery.indepToRank`, using exactly `xs.length` rank queries. -/
@[expose] def rankGreedyMaxBasis [LinearOrder β] (w : α → β) (xs : List α) :
    FreeM (RankQuery α) (Finset α) :=
  (matroidGreedyMaxBasis w xs).liftM RankQuery.indepToRank

theorem eval_rankGreedyMaxBasis [LinearOrder β]
    (oracle : {ι : Type} → RankQuery α ι → ι) (w : α → β) (xs : List α) :
    (rankGreedyMaxBasis w xs).eval oracle =
      (matroidGreedyMaxBasis w xs).eval (fun q ↦ (RankQuery.indepToRank q).eval oracle) :=
  FreeM.eval_liftM oracle RankQuery.indepToRank (matroidGreedyMaxBasis w xs)

private lemma countQueries_liftM_unit {F G : Type → Type} {γ : Type}
    (handler : {ι : Type} → F ι → FreeM G ι) (oracle : {ι : Type} → G ι → ι)
    (h1 : ∀ {ι} (op : F ι), (handler op).countQueries oracle = 1) :
    ∀ prog : FreeM F γ,
      (prog.liftM handler).countQueries oracle =
        prog.countQueries (fun op ↦ (handler op).eval oracle) := by
  intro prog
  induction prog using FreeM.induction with
  | pure a => simp [FreeM.liftM_pure]
  | lift_bind op cont ih =>
    simp only [FreeM.bind_eq_bind, FreeM.liftM_lift_bind, FreeM.countQueries_bind,
      FreeM.countQueries_lift, FreeM.eval_lift, h1 op, ih]

theorem countQueries_rankGreedyMaxBasis [LinearOrder β]
    (oracle : {ι : Type} → RankQuery α ι → ι) (w : α → β) (xs : List α) :
    (rankGreedyMaxBasis w xs).countQueries oracle = xs.length := by
  rw [rankGreedyMaxBasis, countQueries_liftM_unit RankQuery.indepToRank oracle
    (fun op ↦ RankQuery.countQueries_indepToRank oracle op)]
  exact countQueries_matroidGreedyMaxBasis (fun q ↦ (RankQuery.indepToRank q).eval oracle) w xs

/-- **Lemma 2.2 (`lemma:greedy`, `main.tex:362`)**: `rankGreedyMaxBasis w xs` finds a `w`-maximum
basis of `M` in exactly `xs.length` rank queries. -/
theorem lemma_greedy [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M : Matroid α} {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM : RankQuery.ImplementsMatroid oracle M) (w : α → β) (xs : List α)
    (hE : M.E = (xs.toFinset : Set α)) :
    IsMaxWeightBasis M w ((rankGreedyMaxBasis w xs).eval oracle) ∧
      (rankGreedyMaxBasis w xs).countQueries oracle = xs.length := by
  refine ⟨?_, countQueries_rankGreedyMaxBasis oracle w xs⟩
  let ioracle : {ι : Type} → IndepQuery α ι → ι := fun q ↦ (RankQuery.indepToRank q).eval oracle
  have hiM : IndepQuery.ImplementsMatroid ioracle M :=
    RankQuery.implementsIndep_of_implementsRank hM
  have heval : (rankGreedyMaxBasis w xs).eval oracle =
      (matroidGreedyMaxBasis w xs).eval ioracle :=
    FreeM.eval_liftM oracle RankQuery.indepToRank (matroidGreedyMaxBasis w xs)
  rw [heval]
  have hset : {x | x ∈ xs} = (xs.toFinset : Set α) := by ext x; simp
  have hbasis' := eval_matroidGreedyMaxBasis_isBasis' hiM w xs
  rw [hset, ← hE] at hbasis'
  have hbase : M.IsBase (((matroidGreedyMaxBasis w xs).eval ioracle : Finset α) : Set α) :=
    Matroid.isBasis_ground_iff.mp ((Matroid.isBasis'_iff_isBasis Set.Subset.rfl).mp hbasis')
  refine isMaxWeightBasis_iff.mpr ⟨hbase, ?_⟩
  intro B' hB'
  have hB'basis' : M.IsBasis' (B' : Set α) {x | x ∈ xs} := by
    rw [hset, ← hE]
    exact (Matroid.isBasis'_iff_isBasis Set.Subset.rfl).mpr (Matroid.isBasis_ground_iff.mpr hB')
  exact sum_le_eval_matroidGreedyMaxBasis hiM w xs hB'basis'

end RankGreedy

/-! ### Lemma 3.5 (`lemma:relax`): Batched buffer relaxation in `O(n log n)` rank queries -/

section BufferedRelax

variable {α : Type} {β : Type*} [DecidableEq α]

/-- Add an edge weight `c : β` and increment the hop count by `1` on a lexicographic distance
label in `WithTop (β ×ₗ ℕ)`. -/
def addEdgeCost [Add β] (c : β) : WithTop (β ×ₗ ℕ) → WithTop (β ×ₗ ℕ)
  | ⊤ => ⊤
  | (p : β ×ₗ ℕ) => (toLex ((ofLex p).1 + c, (ofLex p).2 + 1) : β ×ₗ ℕ)

@[simp] theorem addEdgeCost_top [Add β] (c : β) :
    addEdgeCost c (⊤ : WithTop (β ×ₗ ℕ)) = ⊤ := by rfl

@[simp] theorem addEdgeCost_coe [Add β] (c : β) (p : β ×ₗ ℕ) :
    addEdgeCost c (p : WithTop (β ×ₗ ℕ)) =
      (toLex ((ofLex p).1 + c, (ofLex p).2 + 1) : β ×ₗ ℕ) := by rfl

/-- Decoupled `E₁`-sorting key `b ↦ (d(b) + w₁(b), hops(b))` for buffer elements `b ∈ B₁`. -/
def shiftKey₁ [Add β] (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (b : α) : WithTop (β ×ₗ ℕ) :=
  match dist b with
  | ⊤ => ⊤
  | (p : β ×ₗ ℕ) => (toLex ((ofLex p).1 + w₁ b, (ofLex p).2) : β ×ₗ ℕ)

/-- Decoupled `E₂`-sorting key `b ↦ (d(b) - w₂(b), hops(b))` for buffer elements `b ∈ B₂`. -/
def shiftKey₂ [Sub β] (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (b : α) : WithTop (β ×ₗ ℕ) :=
  match dist b with
  | ⊤ => ⊤
  | (p : β ×ₗ ℕ) => (toLex ((ofLex p).1 - w₂ b, (ofLex p).2) : β ×ₗ ℕ)

omit [DecidableEq α] in
/-- Decoupling equivalence for `E₁`: minimizing `shiftKey₁ w₁ dist b` over `b ∈ B₁` is
order-equivalent to minimizing `addEdgeCost (w₁ b - w₁ v) (dist b)` for any fixed target `v`. -/
theorem shiftKey₁_le_iff [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (b₁ b₂ v : α) :
    shiftKey₁ w₁ dist b₁ ≤ shiftKey₁ w₁ dist b₂ ↔
      addEdgeCost (w₁ b₁ - w₁ v) (dist b₁) ≤ addEdgeCost (w₁ b₂ - w₁ v) (dist b₂) := by
  unfold shiftKey₁
  cases h₁ : dist b₁ with
  | top =>
    cases h₂ : dist b₂ with
    | top => simp
    | coe p₂ => simp
  | coe p₁ =>
    cases h₂ : dist b₂ with
    | top => simp
    | coe p₂ =>
      simp only [addEdgeCost_coe, WithTop.coe_le_coe, Prod.Lex.le_iff, ofLex_toLex]
      have heq1 : (ofLex p₁).1 + (w₁ b₁ - w₁ v) = ((ofLex p₁).1 + w₁ b₁) - w₁ v := by abel
      have heq2 : (ofLex p₂).1 + (w₁ b₂ - w₁ v) = ((ofLex p₂).1 + w₁ b₂) - w₁ v := by abel
      rw [heq1, heq2]
      simp [sub_lt_sub_iff_right, sub_left_inj]

omit [DecidableEq α] in
/-- Decoupling equivalence for `E₂`: minimizing `shiftKey₂ w₂ dist b` over `b ∈ B₂` is
order-equivalent to minimizing `addEdgeCost (w₂ v - w₂ b) (dist b)` for any fixed target `v`. -/
theorem shiftKey₂_le_iff [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (b₁ b₂ v : α) :
    shiftKey₂ w₂ dist b₁ ≤ shiftKey₂ w₂ dist b₂ ↔
      addEdgeCost (w₂ v - w₂ b₁) (dist b₁) ≤ addEdgeCost (w₂ v - w₂ b₂) (dist b₂) := by
  unfold shiftKey₂
  cases h₁ : dist b₁ with
  | top =>
    cases h₂ : dist b₂ with
    | top => simp
    | coe p₂ => simp
  | coe p₁ =>
    cases h₂ : dist b₂ with
    | top => simp
    | coe p₂ =>
      simp only [addEdgeCost_coe, WithTop.coe_le_coe, Prod.Lex.le_iff, ofLex_toLex]
      have heq1 : (ofLex p₁).1 + (w₂ v - w₂ b₁) = ((ofLex p₁).1 - w₂ b₁) + w₂ v := by abel
      have heq2 : (ofLex p₂).1 + (w₂ v - w₂ b₂) = ((ofLex p₂).1 - w₂ b₂) + w₂ v := by abel
      rw [heq1, heq2]
      simp [add_lt_add_iff_right]

/-- Batched relaxation of all `E₁`-edges from buffer `B₁ ⊆ S₁` to targets `R ⊆ V \ S₁`
(`lemma:relax`, `main.tex:764`). Returns for each `v ∈ R` an optimal predecessor `b ∈ B₁`
minimizing `addEdgeCost (w₁ b - w₁ v) (dist b)`, or `none` if no `E₁`-edge enters `v` from `B₁`. -/
def relaxBuffer₁ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (S₁ : Finset α) (B₁ : List α) (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) :
    List α → FreeM (RankQuery α) (α → Option α)
  | [] => pure fun _ ↦ none
  | v :: vs => do
    let best ← findExchangeIn S₁ B₁ v (shiftKey₁ w₁ dist)
    let rest ← relaxBuffer₁ S₁ B₁ w₁ dist vs
    pure fun x ↦ if x = v then best else rest x

/-- Batched relaxation of all `E₂`-edges from buffer `B₂ ⊆ V \ S₂` to targets `R ⊆ S₂`
(`lemma:relax`, `main.tex:764`). Returns for each `v ∈ R` an optimal predecessor `b ∈ B₂`
minimizing `addEdgeCost (w₂ v - w₂ b) (dist b)`, or `none` if no `E₂`-edge enters `v` from `B₂`. -/
def relaxBuffer₂ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (S₂ : Finset α) (B₂ : List α) (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) :
    List α → FreeM (RankQuery α) (α → Option α)
  | [] => pure fun _ ↦ none
  | v :: vs => do
    let best ← findExchangeOut S₂ B₂ v (shiftKey₂ w₂ dist)
    let rest ← relaxBuffer₂ S₂ B₂ w₂ dist vs
    pure fun x ↦ if x = v then best else rest x

theorem eval_relaxBuffer₁_of_mem [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₁ : Finset α) (B₁ : List α) (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (R : List α) {v : α} (hv : v ∈ R) :
    (relaxBuffer₁ S₁ B₁ w₁ dist R).eval oracle v =
      (findExchangeIn S₁ B₁ v (shiftKey₁ w₁ dist)).eval oracle := by
  induction R with
  | nil => cases hv
  | cons u us ih =>
    simp only [relaxBuffer₁, FreeM.eval_bind, FreeM.eval_pure]
    by_cases huv : v = u
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      exact ih (List.mem_cons.mp hv |>.resolve_left huv)

theorem eval_relaxBuffer₁_of_notMem [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₁ : Finset α) (B₁ : List α) (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (R : List α) {v : α} (hv : v ∉ R) :
    (relaxBuffer₁ S₁ B₁ w₁ dist R).eval oracle v = none := by
  induction R with
  | nil => rfl
  | cons u us ih =>
    simp only [relaxBuffer₁, FreeM.eval_bind, FreeM.eval_pure]
    have huv : v ≠ u := fun h ↦ hv (h ▸ List.mem_cons_self)
    simp only [huv, ↓reduceIte]
    exact ih (fun h ↦ hv (List.mem_cons_of_mem u h))

theorem countQueries_relaxBuffer₁_le [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₁ : Finset α) (B₁ : List α) (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (R : List α) :
    (relaxBuffer₁ S₁ B₁ w₁ dist R).countQueries oracle ≤
      R.length * (if B₁ = [] then 0 else Nat.log 2 B₁.length + 1) := by
  induction R with
  | nil => simp [relaxBuffer₁]
  | cons u us ih =>
    simp only [relaxBuffer₁, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      List.length_cons, Nat.succ_mul]
    have h1 := countQueries_findExchangeIn_le oracle S₁ B₁ u (shiftKey₁ w₁ dist)
    omega

theorem eval_relaxBuffer₂_of_mem [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₂ : Finset α) (B₂ : List α) (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (R : List α) {v : α} (hv : v ∈ R) :
    (relaxBuffer₂ S₂ B₂ w₂ dist R).eval oracle v =
      (findExchangeOut S₂ B₂ v (shiftKey₂ w₂ dist)).eval oracle := by
  induction R with
  | nil => cases hv
  | cons u us ih =>
    simp only [relaxBuffer₂, FreeM.eval_bind, FreeM.eval_pure]
    by_cases huv : v = u
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      exact ih (List.mem_cons.mp hv |>.resolve_left huv)

theorem eval_relaxBuffer₂_of_notMem [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₂ : Finset α) (B₂ : List α) (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (R : List α) {v : α} (hv : v ∉ R) :
    (relaxBuffer₂ S₂ B₂ w₂ dist R).eval oracle v = none := by
  induction R with
  | nil => rfl
  | cons u us ih =>
    simp only [relaxBuffer₂, FreeM.eval_bind, FreeM.eval_pure]
    have huv : v ≠ u := fun h ↦ hv (h ▸ List.mem_cons_self)
    simp only [huv, ↓reduceIte]
    exact ih (fun h ↦ hv (List.mem_cons_of_mem u h))

theorem countQueries_relaxBuffer₂_le [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (oracle : {ι : Type} → RankQuery α ι → ι)
    (S₂ : Finset α) (B₂ : List α) (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ)) (R : List α) :
    (relaxBuffer₂ S₂ B₂ w₂ dist R).countQueries oracle ≤
      R.length * (if B₂ = [] then 0 else Nat.log 2 B₂.length + 1) := by
  induction R with
  | nil => simp [relaxBuffer₂]
  | cons u us ih =>
    simp only [relaxBuffer₂, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      List.length_cons, Nat.succ_mul]
    have h1 := countQueries_findExchangeOut_le oracle S₂ B₂ u (shiftKey₂ w₂ dist)
    omega

/-- **Lemma 3.5 (`lemma:relax`, `main.tex:764`, Case `i = 1`)**: `relaxBuffer₁` computes for every
`v ∈ R` the exact minimum-cost incoming `E₁`-edge from `B₁`, using
`≤ |R| · (⌊log₂ |B₁|⌋ + 1)` rank queries (`0` when `B₁ = []`). -/
theorem lemma_relax₁ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₁ : Matroid α} {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid oracle M₁)
    {S₁ : Finset α} {B₁ R : List α} (w₁ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (hS₁ : M₁.Indep (S₁ : Set α))
    (hRE : ∀ v ∈ R, v ∈ M₁.E) (hRS₁ : ∀ v ∈ R, v ∉ S₁) :
    (∀ v ∈ R,
      match (relaxBuffer₁ S₁ B₁ w₁ dist R).eval oracle v with
      | some b =>
          b ∈ B₁ ∧ M₁.Indep ((insert v (S₁.erase b) : Finset α) : Set α) ∧
            ∀ b' ∈ B₁, M₁.Indep ((insert v (S₁.erase b') : Finset α) : Set α) →
              addEdgeCost (w₁ b - w₁ v) (dist b) ≤ addEdgeCost (w₁ b' - w₁ v) (dist b')
      | none =>
          ∀ b ∈ B₁, ¬ M₁.Indep ((insert v (S₁.erase b) : Finset α) : Set α)) ∧
      (relaxBuffer₁ S₁ B₁ w₁ dist R).countQueries oracle ≤
        R.length * (if B₁ = [] then 0 else Nat.log 2 B₁.length + 1) := by
  refine ⟨?_, countQueries_relaxBuffer₁_le oracle S₁ B₁ w₁ dist R⟩
  intro v hv
  rw [eval_relaxBuffer₁_of_mem oracle S₁ B₁ w₁ dist R hv]
  have hspec :=
    (lemma_find_exchange_in (bs := B₁) hM₁ (shiftKey₁ w₁ dist) hS₁ (hRE v hv) (hRS₁ v hv)).1
  cases hres : (findExchangeIn S₁ B₁ v (shiftKey₁ w₁ dist)).eval oracle with
  | none =>
    rw [hres] at hspec; exact hspec
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbB, hind, hmin⟩ := hspec
    exact ⟨hbB, hind, fun b' hb' hind' ↦ (shiftKey₁_le_iff w₁ dist b b' v).mp (hmin b' hb' hind')⟩

/-- **Lemma 3.5 (`lemma:relax`, `main.tex:764`, Case `i = 2`)**: `relaxBuffer₂` computes for every
`v ∈ R` the exact minimum-cost incoming `E₂`-edge from `B₂`, using
`≤ |R| · (⌊log₂ |B₂|⌋ + 1)` rank queries (`0` when `B₂ = []`). -/
theorem lemma_relax₂ [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {M₂ : Matroid α} {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM₂ : RankQuery.ImplementsMatroid oracle M₂)
    {S₂ : Finset α} {B₂ R : List α} (w₂ : α → β) (dist : α → WithTop (β ×ₗ ℕ))
    (hS₂ : M₂.Indep (S₂ : Set α)) (hB₂E : ∀ b ∈ B₂, b ∈ M₂.E) (hB₂S : ∀ b ∈ B₂, b ∉ S₂)
    (hRS₂ : ∀ v ∈ R, v ∈ S₂) :
    (∀ v ∈ R,
      match (relaxBuffer₂ S₂ B₂ w₂ dist R).eval oracle v with
      | some b =>
          b ∈ B₂ ∧ M₂.Indep ((insert b (S₂.erase v) : Finset α) : Set α) ∧
            ∀ b' ∈ B₂, M₂.Indep ((insert b' (S₂.erase v) : Finset α) : Set α) →
              addEdgeCost (w₂ v - w₂ b) (dist b) ≤ addEdgeCost (w₂ v - w₂ b') (dist b')
      | none =>
          ∀ b ∈ B₂, ¬ M₂.Indep ((insert b (S₂.erase v) : Finset α) : Set α)) ∧
      (relaxBuffer₂ S₂ B₂ w₂ dist R).countQueries oracle ≤
        R.length * (if B₂ = [] then 0 else Nat.log 2 B₂.length + 1) := by
  refine ⟨?_, countQueries_relaxBuffer₂_le oracle S₂ B₂ w₂ dist R⟩
  intro v hv
  rw [eval_relaxBuffer₂_of_mem oracle S₂ B₂ w₂ dist R hv]
  have hspec := (lemma_find_exchange_out hM₂ (shiftKey₂ w₂ dist) hS₂ (hRS₂ v hv) hB₂E hB₂S).1
  cases hres : (findExchangeOut S₂ B₂ v (shiftKey₂ w₂ dist)).eval oracle with
  | none =>
    rw [hres] at hspec; exact hspec
  | some b =>
    rw [hres] at hspec
    obtain ⟨hbB, hind, hmin⟩ := hspec
    exact ⟨hbB, hind, fun b' hb' hind' ↦ (shiftKey₂_le_iff w₂ dist b b' v).mp (hmin b' hb' hind')⟩

end BufferedRelax

end Papers.arxiv_2212_00508
