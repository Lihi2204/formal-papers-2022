module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.Branchwidth
public import Papers.toc_v018a016.ConcreteMaps
public import Papers.toc_v018a016.SocketWidthLowerBound

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Socket-Width Lower Bounds for Concrete Maps (§7: Claim 7.1–Lemma 7.6 & Theorem 1.2)

This module proves all lower bounds of Section 7 (and Theorem 1.2) of Per Austrin, Petteri Kaski,
and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Claim 7.1 (`exists_balanced_edge_socketTree`)**: Every socket-tree with `n ≥ 2` leaves has an
  edge `e = {x_R, x_C}` with `n / 3 ≤ |L(x_R, e)| < 2 n / 3` (in integers: `n ≤ 3 k ∧ 3 k < 2 n`).
* **Lemma 7.2 (`socketWidth_perm_ge`, `socketWidth_det_ge`)**: For `n ≥ 2`, both `w(permMap)` and
  `w(detMap)` are at least `Nat.choose n ((n + 2) / 3)`.
* **Claim 7.3 & Lemma 7.4 (`socketCutRank_homForm_ge`, `socketWidth_homForm_ge`,
  `mapCost_homForm_ge`)**: For any `k`-uniform hypergraph `P` with `2 ≤ |E(P)|`, the `P`-linear
  form of order `n ≥ 1` has `w(homFormMap P n) ≥ n ^ bw(P)` (and `c(homFormMap P n) ≥ n ^ bw(P)`
  for all nonempty `P`), together with the verified Case-1 boundary counterexample
  `lemma_7_4_counterexample_single_edge` at `|E(P)| = 1`.
* **Lemma 7.6 (`socketWidth_kruskal_ge`, `mapCost_kruskal_one_ge`)**: For `ℓ ≥ 2`, `n ≥ 1`, `r ≥ 1`,
  `w(kruskalMap ℓ n r) ≥ max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r)`, together with the verified Case-1
  boundary counterexample `lemma_7_6_counterexample_arity_one` at `ℓ = 1, r ≥ 2` and direct cost
  lower bound `c(kruskalMap 1 n r) ≥ max n (n * r)` for `ℓ = 1`.
* **Theorem 1.2 (`theorem_1_2_det`, `theorem_1_2_perm`, `theorem_1_2_kruskal`,
  `theorem_1_2_homForm`, `theorem_1_2_hyperclique`)**: Combining Theorem 1.4 with Lemmas 7.2, 7.4,
  7.5, and 7.6.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Section 7.1: Claim 7.1 and Lemma 7.2 (Determinant and Permanent lower bounds) -/

/-- **Claim 7.1**: Every socket-tree `T` with `n ≥ 2` leaves has an edge `(u, v)` with
`n / 3 ≤ |T.cutSet u v| < 2 n / 3` (stated exactly in natural numbers as
`n ≤ 3 * (T.cutSet u v).ncard ∧ 3 * (T.cutSet u v).ncard < 2 * n`). -/
theorem exists_balanced_edge_socketTree {α ι : Type*} [Fintype α] [Finite ι]
    (T : SocketTree α ι) (hn : 2 ≤ Fintype.card α) :
    ∃ u v : ι, T.tree.Adj u v ∧
      Fintype.card α ≤ 3 * (T.cutSet u v).ncard ∧
      3 * (T.cutSet u v).ncard < 2 * Fintype.card α := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set n := Fintype.card α
  -- Consider all directed edges `(u, v)` with `n ≤ 3 * (T.cutSet u v).ncard`.
  let good : Finset (ι × ι) := Finset.univ.filter fun p =>
    T.tree.Adj p.1 p.2 ∧ n ≤ 3 * (T.cutSet p.1 p.2).ncard
  -- `good` is nonempty: pick any leaf `a₀ : α`, let `x_C = (T.leaf a₀).1`; since `n ≥ 2`, `x_C`
  -- has a neighbor `x_R`, and `|cutSet x_R x_C| = n - 1 ≥ n / 3`!
  have hgood_ne : good.Nonempty := by
    have hne_α : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a₀⟩ := hne_α
    let xC : ι := (T.leaf a₀).1
    have hdeg_pos : 0 < (T.tree.neighborSet xC).ncard := by
      by_contra h0
      have hdeg0 : (T.tree.neighborSet xC).ncard = 0 := by omega
      -- Then `T` has only vertex `xC`, so `|α| ≤ 1`, contradicting `n ≥ 2`.
      have hsub : Subsingleton α := ⟨fun a₁ a₂ => by
        apply T.leaf.injective; apply Subtype.ext
        have hEq : ∀ z : ι, z = xC := fun z => by
          by_contra hzx
          obtain ⟨p⟩ := T.isTree.connected.preconnected xC z
          cases p with
          | nil => exact hzx rfl
          | @cons _ y _ hxy _ =>
            have : 0 < (T.tree.neighborSet xC).ncard :=
              (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
            omega
        rw [hEq (T.leaf a₁).1, hEq (T.leaf a₂).1]⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨xR, hCR⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdeg_pos
    have hsideC : T.isTree.treeSide xC xR = {xC} := by
      rw [T.isTree.treeSide_eq_insert_biUnion hCR]
      have hemp : {c : ι | T.tree.Adj xC c ∧ c ≠ xR} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hc
        have hdeg1 : (T.tree.neighborSet xC).ncard = 1 := by
          have hle1 : (T.tree.neighborSet xC).ncard ≤ 1 := (T.leaf a₀).2
          omega
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdeg1
        have h1 : xR = z := by have : xR ∈ T.tree.neighborSet xC := hCR; rwa [hz] at this
        have h2 : c = z := by have : c ∈ T.tree.neighborSet xC := hc; rwa [hz] at this
        exact h2.trans h1.symm
      simp [hemp]
    have hcutC : T.cutSet xC xR = {a₀} := by
      ext a; simp only [SocketTree.mem_cutSet_iff, hsideC, Set.mem_singleton_iff]
      exact ⟨fun ha => T.leaf.injective (Subtype.ext ha), fun ha => ha ▸ rfl⟩
    have hcardR : (T.cutSet xR xC).ncard = n - 1 := by
      have hadd := Set.ncard_add_ncard_compl ({a₀} : Set α)
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hadd
      rw [T.cutSet_compl_of_adj hCR, hcutC]
      omega
    refine ⟨(xR, xC), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCR.symm, ?_⟩⟩
    dsimp only
    omega
  -- Choose `(u, v) ∈ good` minimizing `(T.cutSet u v).ncard`!
  obtain ⟨⟨u, v⟩, huv_good, huv_min⟩ :=
    good.exists_min_image (fun p => (T.cutSet p.1 p.2).ncard) hgood_ne
  have huv_adj : T.tree.Adj u v := (Finset.mem_filter.mp huv_good).2.1
  have huv_ge : n ≤ 3 * (T.cutSet u v).ncard := (Finset.mem_filter.mp huv_good).2.2
  refine ⟨u, v, huv_adj, huv_ge, ?_⟩
  by_contra hbig
  push Not at hbig
  -- Since `3 * |cutSet u v| ≥ 2 n > 3`, `|cutSet u v| ≥ 2`, so `u` cannot be a leaf (degree ≤ 1)!
  have hu_gt : 1 < (T.tree.neighborSet u).ncard := by
    by_contra hle1
    push Not at hle1
    have hdeg1 : (T.tree.neighborSet u).ncard = 1 := by
      have hpos : 0 < (T.tree.neighborSet u).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv_adj⟩
      omega
    have hsideU : T.isTree.treeSide u v = {u} := by
      rw [T.isTree.treeSide_eq_insert_biUnion huv_adj]
      have hemp : {c : ι | T.tree.Adj u c ∧ c ≠ v} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hc
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdeg1
        have h1 : v = z := by have : v ∈ T.tree.neighborSet u := huv_adj; rwa [hz] at this
        have h2 : c = z := by have : c ∈ T.tree.neighborSet u := hc; rwa [hz] at this
        exact h2.trans h1.symm
      simp [hemp]
    have hcutU : T.cutSet u v = {T.leaf.symm ⟨u, hle1⟩} := by
      ext a; simp only [SocketTree.mem_cutSet_iff, hsideU, Set.mem_singleton_iff]
      exact ⟨fun ha => T.leaf.injective (Subtype.ext (by simpa using ha)),
        fun ha => by rw [ha]; simp⟩
    rw [hcutU, Set.ncard_singleton] at hbig
    omega
  -- Therefore `u` has degree 3 with neighbors `v, w₁, w₂`!
  have hdeg3 : (T.tree.neighborSet u).ncard = 3 := T.internal_deg_three u hu_gt
  have hv_mem : v ∈ T.tree.neighborSet u := huv_adj
  have hrest2 : (T.tree.neighborSet u \ {v}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv_mem) (Set.toFinite _),
      Set.ncard_singleton, hdeg3]
  obtain ⟨w₁, w₂, hw12, hdiff⟩ := Set.ncard_eq_two.mp hrest2
  have hw₁_mem : w₁ ∈ T.tree.neighborSet u \ {v} := by
    rw [hdiff]; exact Set.mem_insert w₁ {w₂}
  have hw₂_mem : w₂ ∈ T.tree.neighborSet u \ {v} := by
    rw [hdiff]; exact Set.mem_insert_of_mem w₁ rfl
  have hw₁_adj : T.tree.Adj u w₁ := hw₁_mem.1
  have hw₂_adj : T.tree.Adj u w₂ := hw₂_mem.1
  -- `T.cutSet u v = T.cutSet w₁ u ∪ T.cutSet w₂ u` (disjoint union, since `u` is not a leaf!).
  have hdisj : Disjoint (T.cutSet w₁ u) (T.cutSet w₂ u) :=
    Set.disjoint_left.mpr fun a h1 h2 =>
      Set.disjoint_left.mp (T.isTree.disjoint_treeSide_of_adj hw₁_adj hw₂_adj hw12) h1 h2
  have hunion : T.cutSet u v = T.cutSet w₁ u ∪ T.cutSet w₂ u := by
    ext a
    change (T.leaf a).1 ∈ T.isTree.treeSide u v ↔
      (T.leaf a).1 ∈ T.isTree.treeSide w₁ u ∨ (T.leaf a).1 ∈ T.isTree.treeSide w₂ u
    rw [T.isTree.treeSide_eq_insert_biUnion huv_adj]
    have hset_eq : {c : ι | T.tree.Adj u c ∧ c ≠ v} = {w₁, w₂} := by
      rw [← hdiff]; ext c; rfl
    rw [hset_eq, Set.mem_insert_iff, Set.mem_iUnion₂]
    have hu_not_leaf : (T.leaf a).1 ≠ u := by
      intro heq; have := (T.leaf a).2; rw [heq, hdeg3] at this; omega
    simp [hu_not_leaf]
  have hsum_card : (T.cutSet u v).ncard = (T.cutSet w₁ u).ncard + (T.cutSet w₂ u).ncard := by
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  -- Both `(T.cutSet w₁ u).ncard` and `(T.cutSet w₂ u).ncard` are strictly smaller!
  have hpos1 : 0 < (T.cutSet w₁ u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (T.cutSet_nonempty hw₁_adj.symm)
  have hpos2 : 0 < (T.cutSet w₂ u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (T.cutSet_nonempty hw₂_adj.symm)
  -- At least one of `w₁, w₂` has `3 * |cutSet w_i u| ≥ n`, contradicting minimality of `(u, v)`!
  by_cases h1 : n ≤ 3 * (T.cutSet w₁ u).ncard
  · have hmem1 : (w₁, u) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_adj.symm, h1⟩
    have hle := huv_min (w₁, u) hmem1
    dsimp only at hle
    omega
  · have h2 : n ≤ 3 * (T.cutSet w₂ u).ncard := by omega
    have hmem2 : (w₂, u) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_adj.symm, h2⟩
    have hle := huv_min (w₂, u) hmem2
    dsimp only at hle
    omega

/-- Helper: binomial coefficient lower bound `choose n ((n + 2) / 3) ≤ choose n k` whenever
`n / 3 ≤ k < 2 n / 3` (i.e. `n ≤ 3 * k ∧ 3 * k < 2 * n`). -/
private theorem choose_ceil_third_le {n k : ℕ} (hlo : n ≤ 3 * k) (hhi : 3 * k < 2 * n) :
    n.choose ((n + 2) / 3) ≤ n.choose k := by
  set c := (n + 2) / 3
  have hc_le_k : c ≤ k := by omega
  have hk_le : k ≤ n - c := by omega
  by_cases hmid : k ≤ n / 2
  · exact Cslib.choose_le_choose_of_le_of_le_half hc_le_k hmid
  · push Not at hmid
    rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact Cslib.choose_le_choose_of_le_of_le_half (by omega) (by omega)

/-- Shared diagonal-submatrix rank lower bound for `permMap` and `detMap` across any cut `S` of
size `k`: `Nat.choose n k ≤ socketCutRank A S`. -/
private theorem socketCutRank_perm_det_ge {F : Type*} [Field F] {n : ℕ}
    (A : SocketedMap.{0} F) (hform : IsEmpty A.outModes) (harity : A.arity = n)
    (hin : ∀ k : Fin A.arity, A.inModes k = PUnit)
    (hidx : ∀ k e, A.inIdx k e = Fin n)
    (hhat_nz : ∀ σ : Equiv.Perm (Fin n),
      A.hatTensor (A.combinePos
        (fun k _ => cast (hidx k _).symm (σ (k.cast harity)))
        (fun m => hform.elim m)) ≠ 0)
    (hhat_zero : ∀ j : (∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k)),
      ¬ Function.Bijective (fun i : Fin n =>
          cast (hidx (i.cast harity.symm) (cast (hin _).symm PUnit.unit))
            (j (i.cast harity.symm) (cast (hin _).symm PUnit.unit))) →
      A.hatTensor (A.combinePos j (fun m => hform.elim m)) = 0)
    (S : Set A.Socket) :
    n.choose S.ncard ≤ socketCutRank A S := by
  classical
  -- Map `Fin A.arity ≃ Fin n` via `harity`.
  let eForm : A.Socket ≃ Fin n := (A.socketEquivOfIsForm hform).trans (finCongr harity)
  let S_fin : Finset (Fin n) := Finset.univ.filter fun i : Fin n => eForm.symm i ∈ S
  have hcardS : S_fin.card = S.ncard := by
    have hEq : (S_fin : Set (Fin n)) = eForm '' S := by
      ext i; simp only [S_fin, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_image]
      exact ⟨fun hi => ⟨eForm.symm i, hi, eForm.apply_symm_apply i⟩,
        by rintro ⟨s, hs, rfl⟩; simpa using hs⟩
    rw [← Set.ncard_coe_finset, hEq, Set.ncard_image_of_injective _ eForm.injective]
  rw [← hcardS]
  set k := S_fin.card
  -- Index submatrix rows & columns by `U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))`!
  let SubType := {U : Finset (Fin n) // U.card = k}
  have hcard_Sub : Fintype.card SubType = n.choose k := by
    have hEq : Fintype.card SubType =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun U => ⟨U.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, U.2⟩⟩
          invFun := fun U => ⟨U.1, (Finset.mem_powersetCard.mp U.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Fixed order-isomorphisms from `S_fin` to `Fin k` and from `S_finᶜ` to `Fin (n - k)`.
  let oS : Fin k ≃o S_fin := S_fin.orderIsoOfFin rfl
  let S_finc : Finset (Fin n) := S_finᶜ
  let oSc : Fin (n - k) ≃o S_finc := S_finc.orderIsoOfFin (by
    rw [Finset.card_compl, Fintype.card_fin])
  -- For each `U : SubType`, build a row `rMap U` (mapping `S_fin` bijectively onto `U`)
  -- and a column `cMap U` (mapping `S_finᶜ` bijectively onto `Uᶜ`)!
  let valR : SubType → (i : Fin n) → i ∈ S_fin → Fin n := fun U i hi =>
    (U.1.orderIsoOfFin U.2 (oS.symm ⟨i, hi⟩)).1
  let valC : SubType → (i : Fin n) → i ∉ S_fin → Fin n := fun U i hi =>
    have hc : U.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, U.2]
    (U.1ᶜ.orderIsoOfFin hc (oSc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1
  let rMap : SubType → ∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1 := fun U s =>
    let kA : Fin A.arity := A.socketEquivOfIsForm hform s.1
    have hs_eq : s.1 = A.socketIn kA := (A.socketIn_socketEquivOfIsForm hform s.1).symm
    have hi : kA.cast harity ∈ S_fin := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : eForm.symm (kA.cast harity) = s.1 := by simp [eForm, kA]
      exact this ▸ s.2
    cast (congrArg A.socketPos hs_eq.symm)
      ((A.socketPosInEquiv kA).symm fun m => cast (hidx kA m).symm (valR U (kA.cast harity) hi))
  let cMap : SubType → ∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1 := fun U s =>
    let kA : Fin A.arity := A.socketEquivOfIsForm hform s.1
    have hs_eq : s.1 = A.socketIn kA := (A.socketIn_socketEquivOfIsForm hform s.1).symm
    have hi : kA.cast harity ∉ S_fin := by
      intro hm
      have h' := (Finset.mem_filter.mp hm).2
      have : eForm.symm (kA.cast harity) = s.1 := by simp [eForm, kA]
      exact s.2 (this ▸ h')
    cast (congrArg A.socketPos hs_eq.symm)
      ((A.socketPosInEquiv kA).symm fun m => cast (hidx kA m).symm (valC U (kA.cast harity) hi))
  have hcast_pd : ∀ (kA x : Fin A.arity) (hx : x = kA)
      (hs_eq : A.socketIn kA = A.socketIn x)
      (v : Fin n) (mk : A.inModes kA),
      (A.socketPosInEquiv kA
        (cast (congrArg A.socketPos hs_eq.symm)
          ((A.socketPosInEquiv x).symm fun m => cast (hidx x m).symm v))) mk =
      cast (hidx kA mk).symm v := by
    rintro kA _ rfl hs_eq v mk
    simp
  -- Show `(socketCutMatrix A S).submatrix rMap cMap` is diagonal with nonzero diagonal!
  let M_sub := (socketCutMatrix A S).submatrix rMap cMap
  have hdiag : M_sub = Matrix.diagonal (fun U => M_sub U U) := by
    ext U₁ U₂
    by_cases hU : U₁ = U₂
    · subst hU; simp
    · simp only [Matrix.diagonal_apply, hU, ↓reduceIte]
      -- Since `U₁ ≠ U₂` and both have size `k`, `U₁` and `U₂ᶜ` overlap!
      have hnot_sub : ¬ U₁.1 ⊆ U₂.1 := fun hsub =>
        hU (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [U₁.2, U₂.2])))
      obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp hnot_sub
      -- `x` appears in the image of `valR U₁` on `S_fin` AND `valC U₂` on `S_finᶜ`!
      have hnot_bij : ¬ Function.Bijective (fun i : Fin n =>
          if hi : i ∈ S_fin then valR U₁ i hi else valC U₂ i hi) := by
        intro hbij
        let j1 := (U₁.1.orderIsoOfFin U₁.2).symm ⟨x, hx1⟩
        let i1 : Fin n := (oS j1).1
        have hi1 : i1 ∈ S_fin := (oS j1).2
        have hval1 : valR U₁ i1 hi1 = x := by
          dsimp only [valR, i1, j1]
          have h1 : oS.symm ⟨(oS ((U₁.1.orderIsoOfFin U₁.2).symm ⟨x, hx1⟩)).1, hi1⟩ =
              (U₁.1.orderIsoOfFin U₁.2).symm ⟨x, hx1⟩ :=
            oS.symm_apply_apply _
          rw [h1, OrderIso.apply_symm_apply]
        have hc2 : U₂.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, U₂.2]
        let j2 := (U₂.1ᶜ.orderIsoOfFin hc2).symm ⟨x, Finset.mem_compl.mpr hx2⟩
        let i2 : Fin n := (oSc j2).1
        have hi2 : i2 ∉ S_fin := Finset.mem_compl.mp (oSc j2).2
        have hval2 : valC U₂ i2 hi2 = x := by
          dsimp only [valC, i2, j2]
          have h2 : oSc.symm ⟨(oSc ((U₂.1ᶜ.orderIsoOfFin hc2).symm
              ⟨x, Finset.mem_compl.mpr hx2⟩)).1, Finset.mem_compl.mpr hi2⟩ =
              (U₂.1ᶜ.orderIsoOfFin hc2).symm ⟨x, Finset.mem_compl.mpr hx2⟩ :=
            oSc.symm_apply_apply _
          rw [h2, OrderIso.apply_symm_apply]
        have heq_f : (if hi : i1 ∈ S_fin then valR U₁ i1 hi else valC U₂ i1 hi) =
            (if hi : i2 ∈ S_fin then valR U₁ i2 hi else valC U₂ i2 hi) := by
          rw [dite_eq_left hi1, dite_eq_right hi2, hval1, hval2]
        have hi12 : i1 = i2 := hbij.1 heq_f
        exact hi2 (hi12 ▸ hi1)
      dsimp only [M_sub]
      rw [Matrix.submatrix_apply, socketCutMatrix_apply,
        A.coarseTensor_eq_hatTensor_combinePos_of_isForm hform]
      refine hhat_zero _ fun hbij' => hnot_bij ?_
      convert hbij' using 1
      funext i
      let kA : Fin A.arity := i.cast harity.symm
      have hki : kA.cast harity = i := by ext; rfl
      have hs_iff : A.socketIn kA ∈ S ↔ i ∈ S_fin := by
        simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and]
        have : eForm.symm i = A.socketIn kA := by
          apply eForm.injective
          simp [eForm, kA, A.socketEquivOfIsForm_socketIn hform]
        rw [this]
      by_cases hi : i ∈ S_fin
      · have hs : A.socketIn kA ∈ S := hs_iff.mpr hi
        simp only [dite_eq_left hi]
        have hstep : (A.socketPosInEquiv kA
            (if h : A.socketIn kA ∈ S then rMap U₁ ⟨A.socketIn kA, h⟩
             else cMap U₂ ⟨A.socketIn kA, h⟩)) (cast (hin kA).symm PUnit.unit) =
            cast (hidx kA (cast (hin kA).symm PUnit.unit)).symm (valR U₁ i hi) := by
          rw [dite_eq_left hs]
          dsimp only [rMap]
          have heq := A.socketEquivOfIsForm_socketIn hform kA
          rw [hcast_pd kA _ heq (congrArg A.socketIn heq.symm) _ _]
          congr 1
        rw [hstep, cast_cast, cast_eq]
      · have hs : A.socketIn kA ∉ S := fun hm => hi (hs_iff.mp hm)
        simp only [dite_eq_right hi]
        have hstep : (A.socketPosInEquiv kA
            (if h : A.socketIn kA ∈ S then rMap U₁ ⟨A.socketIn kA, h⟩
             else cMap U₂ ⟨A.socketIn kA, h⟩)) (cast (hin kA).symm PUnit.unit) =
            cast (hidx kA (cast (hin kA).symm PUnit.unit)).symm (valC U₂ i hi) := by
          rw [dite_eq_right hs]
          dsimp only [cMap]
          have heq := A.socketEquivOfIsForm_socketIn hform kA
          rw [hcast_pd kA _ heq (congrArg A.socketIn heq.symm) _ _]
          congr 1
        rw [hstep, cast_cast, cast_eq]
  have hdiag_nz : ∀ U : SubType, M_sub U U ≠ 0 := by
    intro U
    let fU : Fin n → Fin n := fun i => if hi : i ∈ S_fin then valR U i hi else valC U i hi
    have hfU_inj : Function.Injective fU := by
      intro i₁ i₂ h
      by_cases h1 : i₁ ∈ S_fin <;> by_cases h2 : i₂ ∈ S_fin
      · simp only [fU, dite_eq_left h1, dite_eq_left h2, valR] at h
        have h' := (U.1.orderIsoOfFin U.2).injective (Subtype.ext h)
        exact congrArg Subtype.val (oS.symm.injective h')
      · simp only [fU, dite_eq_left h1, dite_eq_right h2, valR, valC] at h
        have hc : U.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, U.2]
        have hm1 : (U.1.orderIsoOfFin U.2 (oS.symm ⟨i₁, h1⟩)).1 ∈ U.1 := (U.1.orderIsoOfFin U.2 _).2
        have hm2 : (U.1ᶜ.orderIsoOfFin hc (oSc.symm ⟨i₂, Finset.mem_compl.mpr h2⟩)).1 ∈ U.1ᶜ :=
          (U.1ᶜ.orderIsoOfFin hc _).2
        exact False.elim ((Finset.mem_compl.mp hm2) (h ▸ hm1))
      · simp only [fU, dite_eq_right h1, dite_eq_left h2, valR, valC] at h
        have hc : U.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, U.2]
        have hm1 : (U.1ᶜ.orderIsoOfFin hc (oSc.symm ⟨i₁, Finset.mem_compl.mpr h1⟩)).1 ∈ U.1ᶜ :=
          (U.1ᶜ.orderIsoOfFin hc _).2
        have hm2 : (U.1.orderIsoOfFin U.2 (oS.symm ⟨i₂, h2⟩)).1 ∈ U.1 := (U.1.orderIsoOfFin U.2 _).2
        exact False.elim ((Finset.mem_compl.mp hm1) (h.symm ▸ hm2))
      · simp only [fU, dite_eq_right h1, dite_eq_right h2, valC] at h
        have hc : U.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, U.2]
        have h' := (U.1ᶜ.orderIsoOfFin hc).injective (Subtype.ext h)
        exact congrArg Subtype.val (oSc.symm.injective h')
    let σU : Equiv.Perm (Fin n) := Equiv.ofBijective fU (Finite.injective_iff_bijective.mp hfU_inj)
    have hEq_val : M_sub U U =
        A.hatTensor (A.combinePos
          (fun kA _ => cast (hidx kA _).symm (σU (kA.cast harity)))
          (fun m => hform.elim m)) := by
      dsimp only [M_sub]
      rw [Matrix.submatrix_apply, socketCutMatrix_apply,
        A.coarseTensor_eq_hatTensor_combinePos_of_isForm hform]
      congr 1; funext m
      cases m with
      | inr mo => exact hform.elim mo
      | inl q =>
        rcases q with ⟨kA, mk⟩
        simp only [SocketedMap.combinePos_inl]
        have hs_iff : A.socketIn kA ∈ S ↔ kA.cast harity ∈ S_fin := by
          simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and]
          have : eForm.symm (kA.cast harity) = A.socketIn kA := by
            apply eForm.injective
            simp [eForm, A.socketEquivOfIsForm_socketIn hform]
          rw [this]
        by_cases hi : kA.cast harity ∈ S_fin
        · have hs : A.socketIn kA ∈ S := hs_iff.mpr hi
          rw [dite_eq_left hs]
          simp only [rMap, σU, Equiv.ofBijective_apply, fU, dite_eq_left hi]
          have heq := A.socketEquivOfIsForm_socketIn hform kA
          rw [hcast_pd kA _ heq (congrArg A.socketIn heq.symm) _ mk]
          congr 1
        · have hs : A.socketIn kA ∉ S := fun hm => hi (hs_iff.mp hm)
          rw [dite_eq_right hs]
          simp only [cMap, σU, Equiv.ofBijective_apply, fU, dite_eq_right hi]
          have heq := A.socketEquivOfIsForm_socketIn hform kA
          rw [hcast_pd kA _ heq (congrArg A.socketIn heq.symm) _ mk]
          congr 1
    rw [hEq_val]
    exact hhat_nz σU
  have hrank_sub : M_sub.rank = n.choose k := by
    rw [hdiag, Matrix.rank_diagonal]
    have hcard_nz : Fintype.card {U : SubType // M_sub U U ≠ 0} = Fintype.card SubType :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv hdiag_nz)
    rw [hcard_nz, hcard_Sub]
  rw [← hrank_sub, socketCutRank_eq_rank]
  convert rank_submatrix_le (socketCutMatrix A S) rMap cMap

/-- **Lemma 7.2 (Permanent)**: For every `n ≥ 2`, `w(permMap F n) ≥ Nat.choose n ((n + 2) / 3)`. -/
theorem socketWidth_perm_ge (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    n.choose ((n + 2) / 3) ≤ socketWidth (permMap F n (by omega)) := by
  classical
  have hform : IsEmpty (permMap F n (by omega)).outModes :=
    (SocketedMap.isForm_iff _).mp (isForm_permMap F n (by omega))
  refine le_socketWidth (permMap F n (by omega)) fun m T => ?_
  have harity : (permMap F n (by omega)).arity = n := rfl
  have hcardS : Fintype.card (permMap F n (by omega)).Socket = n := by
    rw [Fintype.card_congr ((permMap F n (by omega)).socketEquivOfIsForm hform),
      Fintype.card_fin, harity]
  obtain ⟨u, v, huv, hlo, hhi⟩ := exists_balanced_edge_socketTree T (by omega)
  rw [hcardS] at hlo hhi
  have hge := socketCutRank_perm_det_ge (n := n) (permMap F n (by omega)) hform harity
    (fun _ => rfl) (fun _ _ => rfl)
    (fun σ => by
      have harg : (permMap F n (by omega)).combinePos
          (fun k _ => cast rfl (σ (k.cast harity))) (fun m => hform.elim m) =
          (permMap F n (by omega)).combinePos (fun (k : Fin n) (_ : PUnit.{1}) => σ k)
            (fun m => m.elim) := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      have hval := (congrArg (permMap F n (by omega)).hatTensor harg).trans
        (hatTensor_permMap (F := F) (by omega : 0 < n) (fun k _ => σ k) (fun m => m.elim))
      exact ne_of_eq_of_ne hval (by simp))
    (fun j hnb => by
      have harg : (permMap F n (by omega)).combinePos j (fun m => hform.elim m) =
          (permMap F n (by omega)).combinePos j (fun m => m.elim) := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      have hnb' : ¬ Function.Bijective (fun k : Fin n => j k PUnit.unit) := hnb
      exact (congrArg (permMap F n (by omega)).hatTensor harg).trans
        ((hatTensor_permMap (F := F) (by omega : 0 < n) j (fun m => m.elim)).trans
          (by simp only [hnb', ↓reduceIte])))
    (T.cutSet u v)
  exact (choose_ceil_third_le hlo hhi).trans
    (hge.trans (T.cost_cutSet_le (socketCutRank (permMap F n (by omega))) huv))

/-- **Lemma 7.2 (Determinant)**: For every `n ≥ 2`, `w(detMap F n) ≥ Nat.choose n ((n + 2) / 3)`. -/
theorem socketWidth_det_ge (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    n.choose ((n + 2) / 3) ≤ socketWidth (detMap F n (by omega)) := by
  classical
  have hform : IsEmpty (detMap F n (by omega)).outModes :=
    (SocketedMap.isForm_iff _).mp (isForm_detMap F n (by omega))
  refine le_socketWidth (detMap F n (by omega)) fun m T => ?_
  have harity : (detMap F n (by omega)).arity = n := rfl
  have hcardS : Fintype.card (detMap F n (by omega)).Socket = n := by
    rw [Fintype.card_congr ((detMap F n (by omega)).socketEquivOfIsForm hform),
      Fintype.card_fin, harity]
  obtain ⟨u, v, huv, hlo, hhi⟩ := exists_balanced_edge_socketTree T (by omega)
  rw [hcardS] at hlo hhi
  have hge := socketCutRank_perm_det_ge (n := n) (detMap F n (by omega)) hform harity
    (fun _ => rfl) (fun _ _ => rfl)
    (fun σ => by
      have harg : (detMap F n (by omega)).combinePos
          (fun k _ => cast rfl (σ (k.cast harity))) (fun m => hform.elim m) =
          (detMap F n (by omega)).combinePos (fun (k : Fin n) (_ : PUnit.{1}) => σ k)
            (fun m => m.elim) := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      have hval := (congrArg (detMap F n (by omega)).hatTensor harg).trans
        (hatTensor_detMap (F := F) (by omega : 0 < n) (fun k _ => σ k) (fun m => m.elim))
      refine ne_of_eq_of_ne hval ?_
      dsimp only
      rw [dite_eq_left σ.bijective]
      have hof : Equiv.ofBijective (fun k => σ k) σ.bijective = σ := by ext x; rfl
      rw [hof]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1])
    (fun j hnb => by
      have harg : (detMap F n (by omega)).combinePos j (fun m => hform.elim m) =
          (detMap F n (by omega)).combinePos j (fun m => m.elim) := by
        funext m; cases m with | inl _ => rfl | inr mo => exact mo.elim
      refine (congrArg (detMap F n (by omega)).hatTensor harg).trans ?_
      refine (hatTensor_detMap (F := F) (by omega : 0 < n) j (fun m => m.elim)).trans ?_
      dsimp only
      exact dite_eq_right hnb)
    (T.cutSet u v)
  exact (choose_ceil_third_le hlo hhi).trans
    (hge.trans (T.cost_cutSet_le (socketCutRank (detMap F n (by omega))) huv))

/-! ### Section 7.2: Claim 7.3 and Lemma 7.4 (`P`-linear forms) -/

/-- **Claim 7.3**: For any cut `S` of the sockets of `homFormMap F P hk hP n hn` corresponding to
edge subset `S_E` of `P`, `socketCutRank ≥ n ^ |hyperMiddleSet P S_E|`. -/
theorem socketCutRank_homForm_ge (F : Type*) [Field F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n)
    (S : Set (homFormMap F P hk hP n hn).Socket) :
    let eEdge : (homFormMap F P hk hP n hn).Socket ≃ {e : Finset V // e ∈ P.edges} :=
      ((homFormMap F P hk hP n hn).socketEquivOfIsForm
        ((SocketedMap.isForm_iff _).mp (isForm_homFormMap F P hk hP n hn))).trans
        (homFormEdgeEquiv P)
    n ^ (hyperMiddleSet P (eEdge '' S)).ncard ≤ socketCutRank (homFormMap F P hk hP n hn) S := by
  classical
  have hform : IsEmpty (homFormMap F P hk hP n hn).outModes :=
    (SocketedMap.isForm_iff _).mp (isForm_homFormMap F P hk hP n hn)
  let eFin : Fin P.edges.card ≃ {e : Finset V // e ∈ P.edges} := homFormEdgeEquiv P
  let eEdge : (homFormMap F P hk hP n hn).Socket ≃ {e : Finset V // e ∈ P.edges} :=
    ((homFormMap F P hk hP n hn).socketEquivOfIsForm hform).trans eFin
  dsimp only
  set Mid : Set V := hyperMiddleSet P (eEdge '' S)
  let MidType := {v : V // v ∈ Mid} → Fin n
  have hcard_Mid : Fintype.card MidType = n ^ Mid.ncard := by
    simp only [MidType, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [← Nat.card_eq_fintype_card, Set.ncard_def]
    rfl
  let v0 : Fin n := ⟨0, hn⟩
  let extend : MidType → V → Fin n := fun σ v => if hv : v ∈ Mid then σ ⟨v, hv⟩ else v0
  let rMap : MidType → ∀ s : {s : (homFormMap F P hk hP n hn).Socket // s ∈ S},
      (homFormMap F P hk hP n hn).socketPos s.1 := fun σ s =>
    let idx : Fin P.edges.card := (homFormMap F P hk hP n hn).socketEquivOfIsForm hform s.1
    have hs_eq : s.1 = (homFormMap F P hk hP n hn).socketIn idx :=
      ((homFormMap F P hk hP n hn).socketIn_socketEquivOfIsForm hform s.1).symm
    cast (congrArg (homFormMap F P hk hP n hn).socketPos hs_eq.symm)
      (((homFormMap F P hk hP n hn).socketPosInEquiv idx).symm fun v => extend σ v.1)
  let cMap : MidType → ∀ s : {s : (homFormMap F P hk hP n hn).Socket // s ∉ S},
      (homFormMap F P hk hP n hn).socketPos s.1 := fun σ s =>
    let idx : Fin P.edges.card := (homFormMap F P hk hP n hn).socketEquivOfIsForm hform s.1
    have hs_eq : s.1 = (homFormMap F P hk hP n hn).socketIn idx :=
      ((homFormMap F P hk hP n hn).socketIn_socketEquivOfIsForm hform s.1).symm
    cast (congrArg (homFormMap F P hk hP n hn).socketPos hs_eq.symm)
      (((homFormMap F P hk hP n hn).socketPosInEquiv idx).symm fun v => extend σ v.1)
  have hcast_hom : ∀ (idx x : Fin (homFormMap F P hk hP n hn).arity) (hx : x = idx)
      (hs_eq : (homFormMap F P hk hP n hn).socketIn idx =
        (homFormMap F P hk hP n hn).socketIn x)
      (v : Position ((homFormMap F P hk hP n hn).inModes x)
        ((homFormMap F P hk hP n hn).inIdx x)),
      (homFormMap F P hk hP n hn).socketPosInEquiv idx
        (cast (congrArg (homFormMap F P hk hP n hn).socketPos hs_eq.symm)
          (((homFormMap F P hk hP n hn).socketPosInEquiv x).symm v)) =
      cast (by rw [hx]) v := by
    rintro idx _ rfl hs_eq v
    rw [cast_eq, cast_eq, Equiv.apply_symm_apply]
  have hmat_one : (socketCutMatrix (homFormMap F P hk hP n hn) S).submatrix rMap cMap = 1 := by
    ext σ₁ σ₂
    rw [Matrix.submatrix_apply, socketCutMatrix_apply,
      (homFormMap F P hk hP n hn).coarseTensor_eq_hatTensor_combinePos_of_isForm hform,
      Matrix.one_apply]
    have hLHS : (homFormMap F P hk hP n hn).hatTensor ((homFormMap F P hk hP n hn).combinePos
        (fun idx => (homFormMap F P hk hP n hn).socketPosInEquiv idx
          (if h : (homFormMap F P hk hP n hn).socketIn idx ∈ S then
            rMap σ₁ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩
           else cMap σ₂ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩))
        (fun m => hform.elim m)) =
        if ∃ τ : V → Fin n, ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ (eFin idx).1}),
          (if (homFormMap F P hk hP n hn).socketIn idx ∈ S then extend σ₁ v.1
           else extend σ₂ v.1) = τ v.1
        then 1 else 0 := by
      have heq_pos :
          (fun idx => (homFormMap F P hk hP n hn).socketPosInEquiv idx
            (if h : (homFormMap F P hk hP n hn).socketIn idx ∈ S then
              rMap σ₁ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩
             else cMap σ₂ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩)) =
          (fun idx (v : {v : V // v ∈ (eFin idx).1}) =>
            if (homFormMap F P hk hP n hn).socketIn idx ∈ S then extend σ₁ v.1
            else extend σ₂ v.1) := by
        funext idx v
        by_cases hs : (homFormMap F P hk hP n hn).socketIn idx ∈ S
        · simp only [hs, ↓reduceDIte, ↓reduceIte, rMap]
          have heq := (homFormMap F P hk hP n hn).socketEquivOfIsForm_socketIn hform idx
          have h1 := congrFun (hcast_hom idx _ heq
            (congrArg (homFormMap F P hk hP n hn).socketIn heq.symm)
            (fun w => extend σ₁ w.1)) v
          refine h1.trans ?_
          have hc : ∀ (a b : Fin P.edges.card) (hab : a = b) (w : {w : V // w ∈ (eFin b).1}),
              (cast (by rw [hab] :
                Position ((homFormMap F P hk hP n hn).inModes a)
                  ((homFormMap F P hk hP n hn).inIdx a) =
                Position ((homFormMap F P hk hP n hn).inModes b)
                  ((homFormMap F P hk hP n hn).inIdx b)) (fun u => extend σ₁ u.1)) w =
              extend σ₁ w.1 := by rintro a _ rfl w; rfl
          exact hc _ idx heq v
        · simp only [hs, ↓reduceDIte, ↓reduceIte, cMap]
          have heq := (homFormMap F P hk hP n hn).socketEquivOfIsForm_socketIn hform idx
          have h1 := congrFun (hcast_hom idx _ heq
            (congrArg (homFormMap F P hk hP n hn).socketIn heq.symm)
            (fun w => extend σ₂ w.1)) v
          refine h1.trans ?_
          have hc : ∀ (a b : Fin P.edges.card) (hab : a = b) (w : {w : V // w ∈ (eFin b).1}),
              (cast (by rw [hab] :
                Position ((homFormMap F P hk hP n hn).inModes a)
                  ((homFormMap F P hk hP n hn).inIdx a) =
                Position ((homFormMap F P hk hP n hn).inModes b)
                  ((homFormMap F P hk hP n hn).inIdx b)) (fun u => extend σ₂ u.1)) w =
              extend σ₂ w.1 := by rintro a _ rfl w; rfl
          exact hc _ idx heq v
      have harg : (homFormMap F P hk hP n hn).combinePos
          (fun idx => (homFormMap F P hk hP n hn).socketPosInEquiv idx
            (if h : (homFormMap F P hk hP n hn).socketIn idx ∈ S then
              rMap σ₁ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩
             else cMap σ₂ ⟨(homFormMap F P hk hP n hn).socketIn idx, h⟩))
          (fun m => hform.elim m) =
          (homFormMap F P hk hP n hn).combinePos
            (fun (idx : Fin P.edges.card) (v : {v : V // v ∈ (eFin idx).1}) =>
              if (homFormMap F P hk hP n hn).socketIn idx ∈ S then extend σ₁ v.1
              else extend σ₂ v.1)
            (fun m => m.elim) := by
        funext m
        cases m with
        | inl q => exact congrFun (congrFun heq_pos q.1) q.2
        | inr mo => exact mo.elim
      refine (congrArg (homFormMap F P hk hP n hn).hatTensor harg).trans ?_
      refine (hatTensor_homFormMap (F := F) P hk hP n hn _ (fun m => m.elim)).trans ?_
      dsimp only [eFin]
      by_cases h_ex : ∃ τ : V → Fin n,
          ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ (homFormEdgeEquiv P idx).1}),
            (if (homFormMap F P hk hP n hn).socketIn idx ∈ S then extend σ₁ v.1
             else extend σ₂ v.1) = τ v.1
      · exact (ite_eq_left_iff.mpr fun h => absurd h_ex h).trans
          (ite_eq_left_iff.mpr fun h => absurd h_ex h).symm
      · exact (ite_eq_right_iff.mpr fun h => absurd h h_ex).trans
          (ite_eq_right_iff.mpr fun h => absurd h h_ex).symm
    rw [hLHS]
    have hiff : (∃ τ : V → Fin n, ∀ (idx : Fin P.edges.card) (v : {v : V // v ∈ (eFin idx).1}),
        (if (homFormMap F P hk hP n hn).socketIn idx ∈ S then extend σ₁ v.1
         else extend σ₂ v.1) = τ v.1) ↔ σ₁ = σ₂ := by
      constructor
      · rintro ⟨τ, hτ⟩
        funext ⟨v, hv_mem⟩
        have hv' := hv_mem
        obtain ⟨⟨e₁, he₁, hv₁⟩, ⟨e₂, he₂, hv₂⟩⟩ := hv'
        rcases he₁ with ⟨s₁, hs₁, rfl⟩
        let idx₁ : Fin P.edges.card := (homFormMap F P hk hP n hn).socketEquivOfIsForm hform s₁
        have h1_in : (homFormMap F P hk hP n hn).socketIn idx₁ ∈ S := by
          rwa [(homFormMap F P hk hP n hn).socketIn_socketEquivOfIsForm hform]
        have hEq1 : extend σ₁ v = τ v := by
          have := hτ idx₁ ⟨v, hv₁⟩
          simpa [h1_in] using this
        let s₂ : (homFormMap F P hk hP n hn).Socket := eEdge.symm e₂
        let idx₂ : Fin P.edges.card := (homFormMap F P hk hP n hn).socketEquivOfIsForm hform s₂
        have hs₂_not : s₂ ∉ S := fun hm => he₂ ⟨s₂, hm, eEdge.apply_symm_apply e₂⟩
        have h2_not : (homFormMap F P hk hP n hn).socketIn idx₂ ∉ S := by
          rwa [(homFormMap F P hk hP n hn).socketIn_socketEquivOfIsForm hform]
        have hv₂' : v ∈ (eFin idx₂).1 := by
          have : eFin idx₂ = e₂ := eEdge.apply_symm_apply e₂
          exact this ▸ hv₂
        have hEq2 : extend σ₂ v = τ v := by
          have := hτ idx₂ ⟨v, hv₂'⟩
          simpa [h2_not] using this
        have h12 : extend σ₁ v = extend σ₂ v := hEq1.trans hEq2.symm
        simpa [extend, hv_mem] using h12
      · rintro rfl
        refine ⟨extend σ₁, fun idx v => by split_ifs <;> rfl⟩
    rw [if_congr hiff rfl rfl]
  rw [← hcard_Mid, ← Matrix.rank_one (R := F) (n := MidType), ← hmat_one, socketCutRank_eq_rank]
  convert rank_submatrix_le (socketCutMatrix (homFormMap F P hk hP n hn) S) rMap cMap

/-- **Lemma 7.4 (Socket-width of `P`-linear forms for `2 ≤ |E(P)|`)**: For any `k`-uniform
hypergraph `P` with `2 ≤ P.edges.card` (`k ≥ 1`) and any `n ≥ 1`,
`n ^ hypergraphBranchwidth P ≤ socketWidth (homFormMap F P hk hP n hn)`. -/
theorem socketWidth_homForm_ge (F : Type*) [Field F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP2 : 2 ≤ P.edges.card) (n : ℕ) (hn : 0 < n) :
    n ^ hypergraphBranchwidth P ≤
      socketWidth (homFormMap F P hk (Finset.card_pos.mp (by omega)) n hn) := by
  classical
  have hP : P.edges.Nonempty := Finset.card_pos.mp (by omega)
  set A := homFormMap F P hk hP n hn
  have hform : IsEmpty A.outModes := (A.isForm_iff).mp (isForm_homFormMap F P hk hP n hn)
  let eFin : Fin P.edges.card ≃ {e : Finset V // e ∈ P.edges} := homFormEdgeEquiv P
  let eEdge : A.Socket ≃ {e : Finset V // e ∈ P.edges} := (A.socketEquivOfIsForm hform).trans eFin
  refine le_socketWidth A fun m T => ?_
  -- View `T` as a `HypergraphBranchDecomp P (Fin m)` via `eEdge`.
  let D : HypergraphBranchDecomp P (Fin m) :=
    { tree := T.tree
      isTree := T.isTree
      degree_le_three := T.degree_le_three
      leaf := eEdge.symm.trans T.leaf
      internal_deg_three := T.internal_deg_three }
  have hbw_le : hypergraphBranchwidth P ≤ hyperBranchDecompWidth P D := by
    rw [hypergraphBranchwidth_eq_sInf]
    exact Nat.sInf_le ⟨m, D, rfl⟩
  -- Since `|E(P)| ≥ 2`, `T` has at least one edge `(u, v)` attaining `hyperBranchDecompWidth P D`!
  have hne_edge : ∃ u v : Fin m, T.tree.Adj u v := by
    by_contra hno
    push Not at hno
    -- If `T.tree` has no edges, then `T` is connected -> `|Fin m| = 1` -> `|A.Socket| ≤ 1`,
    -- contradicting `|P.edges| ≥ 2`!
    obtain ⟨x₀⟩ := T.isTree.connected.nonempty
    have hsub : Subsingleton (Fin m) := ⟨fun a b => by
      obtain ⟨p⟩ := T.isTree.connected.preconnected a b
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno _ _ hadj)⟩
    have hsubS : Subsingleton A.Socket :=
      ⟨fun s₁ s₂ => T.leaf.injective (Subtype.ext (Subsingleton.elim _ _))⟩
    have hle1 : P.edges.card ≤ 1 := by
      have : Fintype.card A.Socket ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsubS
      rw [Fintype.card_congr eEdge] at this
      simpa using this
    omega
  -- Show `n ^ hyperBranchDecompWidth P D ≤ socketTreeWidth A T`:
  -- Note: `hyperBranchDecompWidth P D = D.costWidth (fun S => (hyperMiddleSet P S).ncard)`.
  -- Since `T` has at least one edge, `costWidth` is achieved at some edge `(u, v)`!
  have hex_max : ∃ u v : Fin m, T.tree.Adj u v ∧
      hyperBranchDecompWidth P D ≤ (hyperMiddleSet P (D.cutSet u v)).ncard := by
    let edges : Finset (Fin m × Fin m) := Finset.univ.filter fun p => T.tree.Adj p.1 p.2
    have hedges_ne : edges.Nonempty := by
      rcases hne_edge with ⟨u, v, huv⟩
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    obtain ⟨⟨u, v⟩, huv_mem, hmax⟩ :=
      edges.exists_max_image (fun p => (hyperMiddleSet P (D.cutSet p.1 p.2)).ncard) hedges_ne
    refine ⟨u, v, (Finset.mem_filter.mp huv_mem).2, ?_⟩
    exact D.costWidth_le_iff.mpr fun a b hab =>
      hmax (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  obtain ⟨u, v, huv, hmax_uv⟩ := hex_max
  have hcut_eq : D.cutSet u v = eEdge '' T.cutSet u v := by
    ext e
    simp only [SocketTree.mem_cutSet_iff, Set.mem_image, D, Equiv.trans_apply]
    exact ⟨fun he => ⟨eEdge.symm e, he, eEdge.apply_symm_apply e⟩,
      by rintro ⟨s, hs, rfl⟩; simpa using hs⟩
  calc n ^ hypergraphBranchwidth P
      ≤ n ^ hyperBranchDecompWidth P D := Nat.pow_le_pow_right hn hbw_le
    _ ≤ n ^ (hyperMiddleSet P (D.cutSet u v)).ncard := Nat.pow_le_pow_right hn hmax_uv
    _ = n ^ (hyperMiddleSet P (eEdge '' T.cutSet u v)).ncard := by rw [hcut_eq]
    _ ≤ socketCutRank A (T.cutSet u v) := socketCutRank_homForm_ge F P hk hP n hn (T.cutSet u v)
    _ ≤ socketTreeWidth A T := T.cost_cutSet_le (socketCutRank A) huv

/-- **Map-cost lower bound for all nonempty `P`-linear forms** (including `|E(P)| = 1`):
`n ^ bw(P) ≤ mapCost (homFormMap F P hk hP n hn)`. -/
theorem mapCost_homForm_ge (F : Type*) [Field F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n) :
    n ^ hypergraphBranchwidth P ≤ mapCost (homFormMap F P hk hP n hn) := by
  by_cases h2 : 2 ≤ P.edges.card
  · exact (socketWidth_homForm_ge F P hk h2 n hn).trans (socketWidth_le_mapCost _)
  · have h1 : P.edges.card ≤ 1 := by omega
    rw [hypergraphBranchwidth_eq_zero_of_card_le_one P h1, pow_zero]
    -- `1 ≤ mapCost A`:
    set A := homFormMap F P hk hP n hn
    obtain ⟨R, hR⟩ := exists_minCost_realization A
    rw [← hR]
    let D := R.attach 0
    let inlD : R.core.V → D.V := Sum.inl
    let inrD : Fin A.arity → D.V := Sum.inr
    have hge2 : 2 ≤ Fintype.card D.V := by
      let m₀ : A.inModes ⟨0, A.arity_pos⟩ := Classical.choice (A.nonemptyInModes ⟨0, A.arity_pos⟩)
      let b₀ := R.boundaryEquiv.symm (.inl ⟨⟨0, A.arity_pos⟩, m₀⟩)
      obtain ⟨u, _⟩ := R.core.nondeg b₀.1
      have hne : inlD u ≠ inrD ⟨0, A.arity_pos⟩ := Sum.inl_ne_inr
      exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_univ _)
    have : Nonempty D.V := ⟨inrD ⟨0, A.arity_pos⟩⟩
    obtain ⟨E, hE⟩ := D.exists_minCost_execution
    change 1 ≤ D.netCost; rw [← hE]
    cases E with
    | done hcard _ => omega
    | step W _ _ _ =>
      rw [HyperTensorNetwork.Execution.cost_step]
      exact le_trans (Nat.succ_le_of_lt (D.contractCost_pos W)) (le_max_left _ _)

/-- **Boundary note for Lemma 7.4 (Case-1 counterexample at `|E(P)| = 1`)**: For a 1-edge
2-uniform hypergraph `P = K_2`, `bw(P) = 0`, so `n ^ bw(P) = 1`, whereas the unique 1-leaf
socket-tree has `0` edges and width `0`, giving `socketWidth = 0 < 1 = n ^ bw(P)`. -/
theorem lemma_7_4_counterexample_single_edge (n : ℕ) (hn : 0 < n) :
    let P : TauCeti.UniformHypergraph 2 (Fin 2) := TauCeti.UniformHypergraph.complete 2 (Fin 2)
    have hP : P.edges.Nonempty := ⟨Finset.univ, by
      rw [TauCeti.UniformHypergraph.mem_edges_complete]; simp⟩
    socketWidth (homFormMap ℚ P (by omega) hP n hn) < n ^ hypergraphBranchwidth P := by
  classical
  intro P hP
  have hcard1 : P.edges.card = 1 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide
  rw [hypergraphBranchwidth_eq_zero_of_card_le_one P hcard1.le, pow_zero]
  set A := homFormMap ℚ P (by omega) hP n hn
  have hform : IsEmpty A.outModes := (A.isForm_iff).mp (isForm_homFormMap ℚ P (by omega) hP n hn)
  have hcardS : Fintype.card A.Socket = 1 := by
    rw [Fintype.card_congr (A.socketEquivOfIsForm hform), Fintype.card_fin]
    exact hcard1
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcardS
  have hpart : IsTreePartition (BinTree.leaf s₀) Set.univ := by
    refine ⟨List.nodup_singleton _, ?_⟩
    ext s; simp [BinTree.leafSet_leaf, hs₀ s]
  have hle0 : socketWidth A ≤ 0 := socketWidth_le_of_binTree A hpart fun S hS hSne => by
    cases hS with
    | here _ => exact False.elim (hSne hpart.2)
  omega

/-! ### Section 7.3: Lemma 7.6 (Kruskal operator lower bound and `ℓ = 1` boundary note) -/

/-- **Lemma 7.6 (Kruskal operator socket-width for `ℓ ≥ 2`)**: For `ℓ ≥ 2`, `n ≥ 1`, `r ≥ 1`,
`max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ socketWidth (kruskalMap F ℓ n r hℓ hn hr)`. -/
theorem socketWidth_kruskal_ge (F : Type*) [Field F] {ℓ n r : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 0 < n) (hr : 0 < r) :
    max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤
      socketWidth (kruskalMap F ℓ n r (by omega) hn hr) := by
  classical
  set A := kruskalMap F ℓ n r (by omega) hn hr
  have hnotform : ¬ IsEmpty A.outModes := fun h => h.elim ⟨0, by omega⟩
  have hℓ_pos : 0 < ℓ := by omega
  let outS : A.Socket := A.socketOut hnotform
  let n0 : Fin n := ⟨0, hn⟩
  let r0 : Fin r := ⟨0, hr⟩
  -- Helper 1: for any cut `S` avoiding `outS` with at least one input socket inside `S` and at
  -- least one input socket outside `S`, `n ^ |I_S| * r ≤ socketCutRank A S`!
  have hrank_side : ∀ (S : Set A.Socket), outS ∉ S →
      let I_S : Finset (Fin ℓ) := Finset.univ.filter fun s => A.socketIn s ∈ S
      I_S.Nonempty → (∃ k : Fin ℓ, A.socketIn k ∉ S) →
      n ^ I_S.card * r ≤ socketCutRank A S := by
    intro S houtS I_S hIne hOutIn
    let SubIdx := (I_S → Fin n) × Fin r
    have hcard_Sub : Fintype.card SubIdx = n ^ I_S.card * r := by
      simp [SubIdx]
    let rMap : SubIdx → ∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1 := fun ⟨g, t⟩ s =>
      match hopt : A.socketEquivOfNotIsForm hnotform s.1 with
      | none =>
        have : s.1 = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
        False.elim (houtS (this ▸ s.2))
      | some k =>
        have hs_eq : s.1 = A.socketIn k := (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
        have hkI : k ∈ I_S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hs_eq ▸ s.2⟩
        cast (congrArg A.socketPos hs_eq.symm)
          ((A.socketPosInEquiv k).symm fun b => match b with | true => g ⟨k, hkI⟩ | false => t)
    let cMap : SubIdx → ∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1 := fun ⟨g, t⟩ s =>
      match hopt : A.socketEquivOfNotIsForm hnotform s.1 with
      | none =>
        have hs_eq : s.1 = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
        cast (congrArg A.socketPos hs_eq.symm)
          ((A.socketPosOutEquiv hnotform).symm fun k =>
            if hk : k ∈ I_S then g ⟨k, hk⟩ else n0)
      | some k =>
        have hs_eq : s.1 = A.socketIn k := (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
        cast (congrArg A.socketPos hs_eq.symm)
          ((A.socketPosInEquiv k).symm fun b => match b with | true => n0 | false => t)
    have hmat_one : (socketCutMatrix A S).submatrix rMap cMap = 1 := by
      ext ⟨g₁, t₁⟩ ⟨g₂, t₂⟩
      rw [Matrix.submatrix_apply, socketCutMatrix_apply,
        A.coarseTensor_eq_hatTensor_combinePos_of_not_isForm hnotform, Matrix.one_apply]
      have hhat := hatTensor_kruskalMap (F := F) hℓ_pos hn hr
      have heq_in :
          (fun k : Fin ℓ => A.socketPosInEquiv k
            (if h : A.socketIn k ∈ S then rMap (g₁, t₁) ⟨A.socketIn k, h⟩
             else cMap (g₂, t₂) ⟨A.socketIn k, h⟩)) =
          (fun k b => match b with
            | true => if hk : k ∈ I_S then g₁ ⟨k, hk⟩ else n0
            | false => if k ∈ I_S then t₁ else t₂) := by
        funext k b
        have hk_iff : k ∈ I_S ↔ A.socketIn k ∈ S := by simp [I_S]
        by_cases hs : A.socketIn k ∈ S
        · have hkI : k ∈ I_S := hk_iff.mpr hs
          simp only [dite_eq_left hs, rMap]
          have heq_opt := A.socketEquivOfNotIsForm_socketIn hnotform k
          split
          next hopt => rw [heq_opt] at hopt; cases hopt
          next k' hopt =>
            have hkk : k' = k := Option.some.inj (hopt.symm.trans heq_opt)
            subst hkk
            cases b <;> (simp [hkI]; rfl)
        · have hkI : k ∉ I_S := fun hm => hs (hk_iff.mp hm)
          simp only [dite_eq_right hs, cMap]
          have heq_opt := A.socketEquivOfNotIsForm_socketIn hnotform k
          split
          next hopt => rw [heq_opt] at hopt; cases hopt
          next k' hopt =>
            have hkk : k' = k := Option.some.inj (hopt.symm.trans heq_opt)
            subst hkk
            cases b <;> (simp [hkI]; rfl)
      have heq_out :
          A.socketPosOutEquiv hnotform
            (if h : outS ∈ S then rMap (g₁, t₁) ⟨outS, h⟩ else cMap (g₂, t₂) ⟨outS, h⟩) =
          (fun k : Fin ℓ => if hk : k ∈ I_S then g₂ ⟨k, hk⟩ else n0) := by
        simp only [dite_eq_right houtS, cMap]
        have heq_opt := A.socketEquivOfNotIsForm_socketOut hnotform
        split
        next hopt =>
          rw [cast_eq, Equiv.apply_symm_apply]
          funext k
          by_cases hk : k ∈ I_S
          · have hL : @dite (A.outIdx k) (k ∈ I_S) (Classical.propDecidable _)
                (fun h => g₂ ⟨k, h⟩) (fun _ => n0) = g₂ ⟨k, hk⟩ := dite_eq_left hk
            have hR : @dite (Fin n) (k ∈ I_S) (Finset.decidableMem k I_S)
                (fun h => g₂ ⟨k, h⟩) (fun _ => n0) = g₂ ⟨k, hk⟩ := dite_eq_left hk
            exact hL.trans hR.symm
          · have hL : @dite (A.outIdx k) (k ∈ I_S) (Classical.propDecidable _)
                (fun h => g₂ ⟨k, h⟩) (fun _ => n0) = n0 := dite_eq_right hk
            have hR : @dite (Fin n) (k ∈ I_S) (Finset.decidableMem k I_S)
                (fun h => g₂ ⟨k, h⟩) (fun _ => n0) = n0 := dite_eq_right hk
            exact hL.trans hR.symm
        next k' hopt => rw [heq_opt] at hopt; cases hopt
      have harg : A.combinePos
          (fun k => A.socketPosInEquiv k
            (if h : A.socketIn k ∈ S then rMap (g₁, t₁) ⟨A.socketIn k, h⟩
             else cMap (g₂, t₂) ⟨A.socketIn k, h⟩))
          (A.socketPosOutEquiv hnotform
            (if h : A.socketOut hnotform ∈ S then rMap (g₁, t₁) ⟨A.socketOut hnotform, h⟩
             else cMap (g₂, t₂) ⟨A.socketOut hnotform, h⟩)) =
          (kruskalMap F ℓ n r hℓ_pos hn hr).combinePos
            (fun (k : Fin ℓ) (b : Bool) => match b with
              | true => if hk : k ∈ I_S then g₁ ⟨k, hk⟩ else n0
              | false => if k ∈ I_S then t₁ else t₂)
            (fun k : Fin ℓ => if hk : k ∈ I_S then g₂ ⟨k, hk⟩ else n0) := by
        funext m
        cases m with
        | inl q =>
          rcases q with ⟨k, b⟩
          simp only [SocketedMap.combinePos_inl]
          convert congrFun (congrFun heq_in k) b
          cases b <;> rfl
        | inr mo =>
          simp only [SocketedMap.combinePos_inr]
          dsimp only [outS] at heq_out
          exact congrFun heq_out mo
      have hval_eq := (congrArg (kruskalMap F ℓ n r hℓ_pos hn hr).hatTensor harg).trans
        (hhat (fun (k : Fin ℓ) (b : Bool) => match b with
            | true => if hk : k ∈ I_S then g₁ ⟨k, hk⟩ else n0
            | false => if k ∈ I_S then t₁ else t₂)
          (fun k : Fin ℓ => if hk : k ∈ I_S then g₂ ⟨k, hk⟩ else n0))
      have hiff :
          ((∀ s : Fin ℓ, (if hk : s ∈ I_S then g₁ ⟨s, hk⟩ else n0) =
              (if hk : s ∈ I_S then g₂ ⟨s, hk⟩ else n0)) ∧
           (∀ s : Fin ℓ, (if s ∈ I_S then t₁ else t₂) =
              (if (⟨0, hℓ_pos⟩ : Fin ℓ) ∈ I_S then t₁ else t₂))) ↔
          (g₁, t₁) = (g₂, t₂) := by
        constructor
        · rintro ⟨hg, ht⟩
          apply Prod.ext
          · funext ⟨s, hs⟩
            have := hg s
            simpa [hs] using this
          · obtain ⟨k₁, hk₁⟩ := hIne
            obtain ⟨k₂, hk₂⟩ := hOutIn
            have hk₂' : k₂ ∉ I_S := by simpa [I_S] using hk₂
            have h1 := ht k₁
            have h2 := ht k₂
            simp only [hk₁, hk₂', ↓reduceIte] at h1 h2
            exact h1.trans h2.symm
        · rintro h
          rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨fun _ => rfl, fun _ => by split_ifs <;> rfl⟩
      exact hval_eq.trans (if_congr hiff rfl rfl)
    rw [← hcard_Sub, ← Matrix.rank_one (R := F) (n := SubIdx), ← hmat_one, socketCutRank_eq_rank]
    convert rank_submatrix_le (socketCutMatrix A S) rMap cMap
  -- Helper 2: across `{outS}`, `n ^ ℓ ≤ socketCutRank A {outS}`!
  have hrank_out : n ^ ℓ ≤ socketCutRank A {outS} := by
    let SubIdx := Fin ℓ → Fin n
    have hcard_Sub : Fintype.card SubIdx = n ^ ℓ := by simp [SubIdx]
    let rMap : SubIdx → ∀ s : {s : A.Socket // s ∈ ({outS} : Set A.Socket)}, A.socketPos s.1 :=
      fun g s =>
        have hs_eq : s.1 = outS := s.2
        cast (congrArg A.socketPos hs_eq.symm) ((A.socketPosOutEquiv hnotform).symm g)
    let cMap : SubIdx → ∀ s : {s : A.Socket // s ∉ ({outS} : Set A.Socket)}, A.socketPos s.1 :=
      fun g s =>
        match hopt : A.socketEquivOfNotIsForm hnotform s.1 with
        | none =>
          have : s.1 = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
          False.elim (s.2 this)
        | some k =>
          have hs_eq : s.1 = A.socketIn k :=
            (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
          cast (congrArg A.socketPos hs_eq.symm)
            ((A.socketPosInEquiv k).symm fun b => match b with | true => g k | false => r0)
    have hmat_one : (socketCutMatrix A {outS}).submatrix rMap cMap = 1 := by
      ext g₁ g₂
      rw [Matrix.submatrix_apply, socketCutMatrix_apply,
        A.coarseTensor_eq_hatTensor_combinePos_of_not_isForm hnotform, Matrix.one_apply]
      have hhat := hatTensor_kruskalMap (F := F) hℓ_pos hn hr
      have heq_in :
          (fun k : Fin ℓ => A.socketPosInEquiv k
            (if h : A.socketIn k ∈ ({outS} : Set A.Socket) then rMap g₁ ⟨A.socketIn k, h⟩
             else cMap g₂ ⟨A.socketIn k, h⟩)) =
          (fun k b => match b with | true => g₂ k | false => r0) := by
        funext k b
        have hne : A.socketIn k ∉ ({outS} : Set A.Socket) := A.socketIn_ne_socketOut hnotform k
        simp only [dite_eq_right hne, cMap]
        have heq_opt := A.socketEquivOfNotIsForm_socketIn hnotform k
        split
        next hopt => rw [heq_opt] at hopt; cases hopt
        next k' hopt =>
          have hkk : k' = k := Option.some.inj (hopt.symm.trans heq_opt)
          subst hkk; cases b <;> (simp; rfl)
      have heq_out :
          A.socketPosOutEquiv hnotform
            (if h : A.socketOut hnotform ∈ ({outS} : Set A.Socket) then
              rMap g₁ ⟨A.socketOut hnotform, h⟩
             else cMap g₂ ⟨A.socketOut hnotform, h⟩) = g₁ := by
        have hmem : A.socketOut hnotform ∈ ({outS} : Set A.Socket) := rfl
        rw [dite_eq_left hmem]
        dsimp only [rMap]
        rw [cast_eq]
        let g₁' : Position A.outModes A.outIdx := g₁
        exact Equiv.apply_symm_apply (A.socketPosOutEquiv hnotform) g₁'
      have harg : A.combinePos
          (fun k => A.socketPosInEquiv k
            (if h : A.socketIn k ∈ ({outS} : Set A.Socket) then rMap g₁ ⟨A.socketIn k, h⟩
             else cMap g₂ ⟨A.socketIn k, h⟩))
          (A.socketPosOutEquiv hnotform
            (if h : A.socketOut hnotform ∈ ({outS} : Set A.Socket) then
              rMap g₁ ⟨A.socketOut hnotform, h⟩
             else cMap g₂ ⟨A.socketOut hnotform, h⟩)) =
          (kruskalMap F ℓ n r hℓ_pos hn hr).combinePos
            (fun (k : Fin ℓ) (b : Bool) => match b with | true => g₂ k | false => r0) g₁ := by
        funext m
        cases m with
        | inl q =>
          rcases q with ⟨k, b⟩
          simp only [SocketedMap.combinePos_inl]
          convert congrFun (congrFun heq_in k) b
          cases b <;> rfl
        | inr mo =>
          simp only [SocketedMap.combinePos_inr]
          exact congrFun heq_out mo
      have hval_eq := (congrArg (kruskalMap F ℓ n r hℓ_pos hn hr).hatTensor harg).trans
        (hhat (fun (k : Fin ℓ) (b : Bool) => match b with | true => g₂ k | false => r0) g₁)
      have hiff : ((∀ s : Fin ℓ, g₂ s = g₁ s) ∧ (∀ _ : Fin ℓ, r0 = r0)) ↔ g₁ = g₂ :=
        ⟨fun h => funext fun s => (h.1 s).symm, fun h => ⟨fun s => by rw [h], fun _ => rfl⟩⟩
      convert hval_eq.trans (if_congr hiff rfl rfl)
    rw [← hcard_Sub, ← Matrix.rank_one (R := F) (n := SubIdx), ← hmat_one, socketCutRank_eq_rank]
    convert rank_submatrix_le (socketCutMatrix A {outS}) rMap cMap
  -- Now prove the lower bound for every socket-tree `T : SocketTree A.Socket (Fin m)`!
  refine le_socketWidth A fun m T => ?_
  have hcardS : Fintype.card A.Socket = ℓ + 1 := by
    have harity : A.arity = ℓ := rfl
    rw [Fintype.card_congr (A.socketEquivOfNotIsForm hnotform), Fintype.card_option,
      Fintype.card_fin, harity]
  let xOut : Fin m := (T.leaf outS).1
  have hdeg_out_pos : 0 < (T.tree.neighborSet xOut).ncard := by
    by_contra h0
    have hsub : Subsingleton A.Socket := ⟨fun s₁ s₂ => by
      apply T.leaf.injective; apply Subtype.ext
      have hEq : ∀ z : Fin m, z = xOut := fun z => by
        by_contra hzx
        obtain ⟨p⟩ := T.isTree.connected.preconnected xOut z
        cases p with
        | nil => exact hzx rfl
        | @cons _ y _ hxy _ =>
          have : 0 < (T.tree.neighborSet xOut).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
          omega
      rw [hEq (T.leaf s₁).1, hEq (T.leaf s₂).1]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨x, hxOut_adj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdeg_out_pos
  have hdeg_out_eq1 : (T.tree.neighborSet xOut).ncard = 1 := by
    have hle1 : (T.tree.neighborSet xOut).ncard ≤ 1 := (T.leaf outS).2
    omega
  have hcut_out : T.cutSet xOut x = {outS} := by
    have hside : T.isTree.treeSide xOut x = {xOut} := by
      rw [T.isTree.treeSide_eq_insert_biUnion hxOut_adj]
      have hemp : {c : Fin m | T.tree.Adj xOut c ∧ c ≠ x} = ∅ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hc
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdeg_out_eq1
        have h1 : x = z := by have : x ∈ T.tree.neighborSet xOut := hxOut_adj; rwa [hz] at this
        have h2 : c = z := by have : c ∈ T.tree.neighborSet xOut := hc; rwa [hz] at this
        exact h2.trans h1.symm
      simp [hemp]
    ext s; simp only [SocketTree.mem_cutSet_iff, hside, Set.mem_singleton_iff]
    exact ⟨fun hs => T.leaf.injective (Subtype.ext hs), fun hs => hs ▸ rfl⟩
  have hbound1 : n ^ ℓ ≤ socketTreeWidth A T :=
    hrank_out.trans (hcut_out ▸ T.cost_cutSet_le (socketCutRank A) hxOut_adj)
  -- Next, show `x` has degree 3 (otherwise `|A.Socket| ≤ 2`, contradicting `ℓ ≥ 2`).
  have hx_gt : 1 < (T.tree.neighborSet x).ncard := by
    by_contra hle1
    push Not at hle1
    have hdeg_x_eq1 : (T.tree.neighborSet x).ncard = 1 := by
      have hpos : 0 < (T.tree.neighborSet x).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨xOut, hxOut_adj.symm⟩
      omega
    have hcut_x : T.cutSet x xOut = {T.leaf.symm ⟨x, hle1⟩} := by
      have hside : T.isTree.treeSide x xOut = {x} := by
        rw [T.isTree.treeSide_eq_insert_biUnion hxOut_adj.symm]
        have hemp : {c : Fin m | T.tree.Adj x c ∧ c ≠ xOut} = ∅ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hc
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdeg_x_eq1
          have h1 : xOut = z := by
            have : xOut ∈ T.tree.neighborSet x := hxOut_adj.symm; rwa [hz] at this
          have h2 : c = z := by have : c ∈ T.tree.neighborSet x := hc; rwa [hz] at this
          exact h2.trans h1.symm
        simp [hemp]
      ext s; simp only [SocketTree.mem_cutSet_iff, hside, Set.mem_singleton_iff]
      exact ⟨fun hs => T.leaf.injective (Subtype.ext (by simpa using hs)),
        fun hs => by rw [hs]; simp⟩
    have huniv : T.cutSet xOut x ∪ T.cutSet x xOut = Set.univ := by
      rw [T.cutSet_compl_of_adj hxOut_adj]; exact Set.union_compl_self _
    rw [hcut_out, hcut_x] at huniv
    have hcard_le2 : Fintype.card A.Socket ≤ 2 := by
      have hnc : (Set.univ : Set A.Socket).ncard ≤ 2 := by
        rw [← huniv]
        calc ({outS} ∪ {T.leaf.symm ⟨x, hle1⟩} : Set A.Socket).ncard
            ≤ ({outS} : Set A.Socket).ncard + ({T.leaf.symm ⟨x, hle1⟩} : Set A.Socket).ncard :=
              Set.ncard_union_le _ _
          _ = 2 := by simp
      simpa using hnc
    omega
  have hdeg3 : (T.tree.neighborSet x).ncard = 3 := T.internal_deg_three x hx_gt
  have hrest2 : (T.tree.neighborSet x \ {xOut}).ncard = 2 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hxOut_adj.symm) (Set.toFinite _),
      Set.ncard_singleton, hdeg3]
  obtain ⟨y₁, y₂, hy12, hdiff⟩ := Set.ncard_eq_two.mp hrest2
  have hy₁_mem : y₁ ∈ T.tree.neighborSet x \ {xOut} := by
    rw [hdiff]; exact Set.mem_insert y₁ {y₂}
  have hy₂_mem : y₂ ∈ T.tree.neighborSet x \ {xOut} := by
    rw [hdiff]; exact Set.mem_insert_of_mem y₁ rfl
  have hy₁_adj : T.tree.Adj x y₁ := hy₁_mem.1
  have hy₂_adj : T.tree.Adj x y₂ := hy₂_mem.1
  have hout_not1 : outS ∉ T.cutSet y₁ x := fun hm =>
    Set.disjoint_left.mp (T.isTree.disjoint_treeSide_of_adj hxOut_adj.symm hy₁_adj
      (Ne.symm hy₁_mem.2))
      (T.isTree.self_mem_treeSide_of_adj hxOut_adj) hm
  have hout_not2 : outS ∉ T.cutSet y₂ x := fun hm =>
    Set.disjoint_left.mp (T.isTree.disjoint_treeSide_of_adj hxOut_adj.symm hy₂_adj
      (Ne.symm hy₂_mem.2))
      (T.isTree.self_mem_treeSide_of_adj hxOut_adj) hm
  let I₁ : Finset (Fin ℓ) := Finset.univ.filter fun k => A.socketIn k ∈ T.cutSet y₁ x
  let I₂ : Finset (Fin ℓ) := Finset.univ.filter fun k => A.socketIn k ∈ T.cutSet y₂ x
  have hdisjI : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun k _ h1 h2 =>
    Set.disjoint_left.mp (T.isTree.disjoint_treeSide_of_adj hy₁_adj hy₂_adj hy12) h1 h2
  have hunionI : I₁ ∪ I₂ = Finset.univ := by
    ext k
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnot_out : A.socketIn k ∉ T.cutSet xOut x := by
      rw [hcut_out]; exact A.socketIn_ne_socketOut hnotform k
    have hin_x : A.socketIn k ∈ T.cutSet x xOut := by
      rw [T.cutSet_compl_of_adj hxOut_adj]; exact hnot_out
    change (T.leaf (A.socketIn k)).1 ∈ T.isTree.treeSide x xOut at hin_x
    rw [T.isTree.treeSide_eq_insert_biUnion hxOut_adj.symm] at hin_x
    have hset_eq : {c : Fin m | T.tree.Adj x c ∧ c ≠ xOut} = {y₁, y₂} := by
      rw [← hdiff]; ext c; rfl
    rw [hset_eq, Set.mem_insert_iff, Set.mem_iUnion₂] at hin_x
    have hx_not_leaf : (T.leaf (A.socketIn k)).1 ≠ x := by
      intro heq; have := (T.leaf (A.socketIn k)).2; rw [heq, hdeg3] at this; omega
    rcases hin_x with h1 | ⟨c, hc, hside⟩
    · exact False.elim (hx_not_leaf h1)
    · rcases hc with rfl | rfl
      · exact Or.inl hside
      · exact Or.inr hside
  have hsumI : I₁.card + I₂.card = ℓ := by
    rw [← Finset.card_union_of_disjoint hdisjI, hunionI, Finset.card_univ, Fintype.card_fin]
  have hI1_ne : I₁.Nonempty := by
    obtain ⟨s, hs⟩ := T.cutSet_nonempty hy₁_adj.symm
    cases hopt : A.socketEquivOfNotIsForm hnotform s with
    | none =>
      have : s = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
      exact False.elim (hout_not1 (this ▸ hs))
    | some k =>
      have : s = A.socketIn k := (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, this ▸ hs⟩⟩
  have hI2_ne : I₂.Nonempty := by
    obtain ⟨s, hs⟩ := T.cutSet_nonempty hy₂_adj.symm
    cases hopt : A.socketEquivOfNotIsForm hnotform s with
    | none =>
      have : s = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
      exact False.elim (hout_not2 (this ▸ hs))
    | some k =>
      have : s = A.socketIn k := (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, this ▸ hs⟩⟩
  have hbound2 : n ^ ((ℓ + 1) / 2) * r ≤ socketTreeWidth A T := by
    by_cases hge : (ℓ + 1) / 2 ≤ I₁.card
    · obtain ⟨k₂, hk₂⟩ := hI2_ne
      have hk₂_not : A.socketIn k₂ ∉ T.cutSet y₁ x := fun hm =>
        Finset.disjoint_left.mp hdisjI (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hm⟩) hk₂
      calc n ^ ((ℓ + 1) / 2) * r
          ≤ n ^ I₁.card * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_right hn hge)
        _ ≤ socketCutRank A (T.cutSet y₁ x) :=
            hrank_side (T.cutSet y₁ x) hout_not1 hI1_ne ⟨k₂, hk₂_not⟩
        _ ≤ socketTreeWidth A T := T.cost_cutSet_le (socketCutRank A) hy₁_adj.symm
    · have hge2 : (ℓ + 1) / 2 ≤ I₂.card := by omega
      obtain ⟨k₁, hk₁⟩ := hI1_ne
      have hk₁_not : A.socketIn k₁ ∉ T.cutSet y₂ x := fun hm =>
        Finset.disjoint_left.mp hdisjI hk₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hm⟩)
      calc n ^ ((ℓ + 1) / 2) * r
          ≤ n ^ I₂.card * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_right hn hge2)
        _ ≤ socketCutRank A (T.cutSet y₂ x) :=
            hrank_side (T.cutSet y₂ x) hout_not2 hI2_ne ⟨k₁, hk₁_not⟩
        _ ≤ socketTreeWidth A T := T.cost_cutSet_le (socketCutRank A) hy₂_adj.symm
  exact max_le hbound1 hbound2

/-- **Boundary note for Lemma 7.6 (Case-1 counterexample at `ℓ = 1`)**: For `ℓ = 1`, `n ≥ 1`, and
`r ≥ 2`, `kruskalMap F 1 n r` has only `2` sockets (output of volume `n`, input of volume `n * r`),
so `socketWidth ≤ n < n * r = max (n ^ 1) (n ^ ((1 + 1) / 2) * r)`. -/
theorem lemma_7_6_counterexample_arity_one (n r : ℕ) (hn : 0 < n) (hr : 2 ≤ r) :
    socketWidth (kruskalMap ℚ 1 n r Nat.one_pos hn (by omega)) <
      max (n ^ 1) (n ^ ((1 + 1) / 2) * r) := by
  classical
  set A := kruskalMap ℚ 1 n r Nat.one_pos hn (by omega)
  have hnotform : ¬ IsEmpty A.outModes := fun h => h.elim ⟨0, Nat.one_pos⟩
  let outS : A.Socket := A.socketOut hnotform
  let inS : A.Socket := A.socketIn ⟨0, Nat.one_pos⟩
  have hne : outS ≠ inS := (A.socketIn_ne_socketOut hnotform ⟨0, Nat.one_pos⟩).symm
  let t : BinTree A.Socket := .node (.leaf outS) (.leaf inS)
  have hpart : IsTreePartition t Set.univ := by
    refine ⟨by simp [t, hne], ?_⟩
    ext s
    simp only [t, BinTree.leafSet_node, BinTree.leafSet_leaf, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_univ, iff_true]
    cases hopt : A.socketEquivOfNotIsForm hnotform s with
    | none => left; exact (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
    | some k =>
      have hk0 : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by
        have hlt := k.isLt
        have har : A.arity = 1 := rfl
        omega)
      subst hk0
      right; exact (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
  have hrank_out_le : socketCutRank A {outS} ≤ n := by
    rw [socketCutRank_eq_rank]
    refine le_trans (by convert Matrix.rank_le_card_height (socketCutMatrix A {outS})) ?_
    have hcard_row :
        Fintype.card
          (∀ s : {s : A.Socket // s ∈ ({outS} : Set A.Socket)}, A.socketPos s.1) = n := by
      let eOut : (∀ s : {s : A.Socket // s ∈ ({outS} : Set A.Socket)}, A.socketPos s.1) ≃
          A.socketPos outS :=
        { toFun := fun f => f ⟨outS, rfl⟩
          invFun := fun x s => cast (congrArg A.socketPos s.2.symm) x
          left_inv := fun f => funext fun ⟨s, hs⟩ => by
            cases hs; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eOut, Fintype.card_congr (A.socketPosOutEquiv hnotform)]
      change Fintype.card (Fin 1 → Fin n) = n
      simp
    exact le_of_eq hcard_row
  have hle_n : socketWidth A ≤ n := socketWidth_le_of_binTree A hpart fun S hS hSne => by
    dsimp only [t] at hS
    cases hS with
    | here _ => exact False.elim (hSne hpart.2)
    | left hSl =>
      cases hSl with | here _ => rw [BinTree.leafSet_leaf]; exact hrank_out_le
    | right hSr =>
      cases hSr with
      | here _ =>
        rw [BinTree.leafSet_leaf]
        have hcomp : ({inS} : Set A.Socket)ᶜ = {outS} := by
          ext s; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          cases hopt : A.socketEquivOfNotIsForm hnotform s with
          | none =>
            have hs : s = outS := (A.socketOut_of_socketEquivOfNotIsForm hnotform hopt).symm
            subst hs; simp [hne]
          | some k =>
            have hk0 : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by
              have hlt := k.isLt
              have har : A.arity = 1 := rfl
              omega)
            subst hk0
            have hs : s = inS := (A.socketIn_of_socketEquivOfNotIsForm hnotform hopt).symm
            subst hs; simp [hne.symm]
        rw [← socketCutRank_compl, hcomp]
        exact hrank_out_le
  have hlt : n < n * r := by nlinarith
  have hmax : max (n ^ 1) (n ^ ((1 + 1) / 2) * r) = n * r := by
    have h1 : (1 + 1) / 2 = 1 := rfl
    rw [h1, pow_one]
    exact max_eq_right (Nat.le_mul_of_pos_right n (by omega))
  omega

/-- Direct map-cost lower bound for the `ℓ = 1` Kruskal operator (`n * r ≤ mapCost`):
every realization must contract the input socket vertex of volume `n * r`. -/
theorem mapCost_kruskal_one_ge (F : Type*) [CommSemiring F] {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    max (n ^ 1) (n ^ ((1 + 1) / 2) * r) ≤ mapCost (kruskalMap F 1 n r Nat.one_pos hn hr) := by
  classical
  set A := kruskalMap F 1 n r Nat.one_pos hn hr
  obtain ⟨R, hR⟩ := exists_minCost_realization A
  rw [← hR]
  let D := R.attach 0
  let inlD : R.core.V → D.V := Sum.inl
  let inrD : Fin A.arity → D.V := Sum.inr
  let toED : R.core.E → D.E := id
  let toER : D.E → R.core.E := id
  let s0 : D.V := inrD ⟨0, Nat.one_pos⟩
  have hge2 : 2 ≤ Fintype.card D.V := by
    let b₀ := R.boundaryEquiv.symm (.inl ⟨⟨0, Nat.one_pos⟩, true⟩)
    obtain ⟨u, _⟩ := R.core.nondeg b₀.1
    have hne : inlD u ≠ s0 := Sum.inl_ne_inr
    exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_univ _)
  have : Nonempty D.V := ⟨s0⟩
  -- Every execution of `D` must contract some `W` containing `s0`, with cost `≥ contractCost {s0}`.
  have hcost_ge_singleton : ∀ (N : HyperTensorNetwork.{0} F) (v : N.V) (hge : 2 ≤ Fintype.card N.V)
      (E : HyperTensorNetwork.Execution N), N.contractCost {v} ≤ E.cost := by
    intro N v hge E
    induction E with
    | done hcard _ => omega
    | @step N₀ W hW _ rest ih =>
      rw [HyperTensorNetwork.Execution.cost_step]
      by_cases hvW : v ∈ W
      · exact (N₀.contractCost_mono (Finset.singleton_subset_iff.mpr hvW)).trans (le_max_left _ _)
      · by_cases hcard1 : Fintype.card (N₀.contract W hW).V = 1
        · -- Impossible: `none` and `some ⟨v, hvW⟩` are 2 distinct vertices in `N₀.contract W hW`!
          have h2 : 2 ≤ Fintype.card (N₀.contract W hW).V :=
            (Finset.card_pair (by simp :
              (none : (N₀.contract W hW).V) ≠ some ⟨v, hvW⟩)).symm.le.trans
              (Finset.card_le_univ _)
          omega
        · have hge' : 2 ≤ Fintype.card (N₀.contract W hW).V := by
            have hpos : 0 < Fintype.card (N₀.contract W hW).V := Fintype.card_pos_iff.mpr ⟨none⟩
            omega
          let v' : (N₀.contract W hW).V := some ⟨v, hvW⟩
          have hcost_eq : (N₀.contract W hW).contractCost {v'} = N₀.contractCost {v} := by
            rw [N₀.contractCost_eq_prod, (N₀.contract W hW).contractCost_eq_prod]
            refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
            · intro e he
              rw [HyperTensorNetwork.mem_incidentModes_iff] at he ⊢
              rcases he with ⟨y, hy, hinc⟩
              rw [Finset.mem_singleton] at hy; rw [hy] at hinc
              exact ⟨v, Finset.mem_singleton_self v, hinc⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro e he
              rw [HyperTensorNetwork.mem_incidentModes_iff] at he
              rcases he with ⟨y, hy, hinc⟩
              rw [Finset.mem_singleton] at hy; rw [hy] at hinc
              let toEc : {e : N₀.E // N₀.boundary e ∨ ∃ w ∉ W, N₀.inc w e} →
                  (N₀.contract W hW).E := id
              refine ⟨toEc ⟨e, Or.inr ⟨v, hvW, hinc⟩⟩, ?_, rfl⟩
              rw [(N₀.contract W hW).mem_incidentModes_iff]
              exact ⟨v', Finset.mem_singleton_self v', hinc⟩
            · intro _ _; rfl
          exact (hcost_eq ▸ ih v' hge').trans (le_max_right _ _)
  -- Compute `D.contractCost {s0} = n * r`!
  have hvol_s0 : D.contractCost {s0} = n * r := by
    let cardB : Bool → ℕ := fun b => match b with | true => n | false => r
    have hbij : D.contractCost {s0} = ∏ b : Bool, cardB b := by
      rw [D.contractCost_eq_prod]
      refine Finset.prod_bij (fun (e : D.E) he => R.inModeEquiv ⟨0, Nat.one_pos⟩ ⟨toER e, by
        rw [D.mem_incidentModes_iff] at he
        rcases he with ⟨v, hv, hi⟩
        rw [Finset.mem_singleton] at hv; rw [hv] at hi
        exact hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have := (R.inModeEquiv ⟨0, Nat.one_pos⟩).injective heq
        exact congrArg Subtype.val this
      · intro b _
        let b₀ := R.boundaryEquiv.symm (.inl ⟨⟨0, Nat.one_pos⟩, b⟩)
        have hin_b₀ : R.isInputMode ⟨0, Nat.one_pos⟩ b₀.1 :=
          (R.isInputMode_iff ⟨0, Nat.one_pos⟩ b₀.1).mpr
            ⟨b₀.2, b, Equiv.apply_symm_apply _ _⟩
        have hmem : toED b₀.1 ∈ D.incidentModes {s0} := by
          rw [D.mem_incidentModes_iff]
          exact ⟨s0, Finset.mem_singleton_self s0, hin_b₀⟩
        refine ⟨toED b₀.1, hmem, ?_⟩
        have hbe := R.boundaryEquiv_inModeEquiv ⟨0, Nat.one_pos⟩ ⟨toER (toED b₀.1), hin_b₀⟩
        have hbe' : R.boundaryEquiv ⟨b₀.1, b₀.2⟩ = .inl ⟨⟨0, Nat.one_pos⟩, b⟩ :=
          Equiv.apply_symm_apply _ _
        have hsig : (⟨⟨0, Nat.one_pos⟩, R.inModeEquiv ⟨0, Nat.one_pos⟩ ⟨toER (toED b₀.1), hin_b₀⟩⟩ :
            Σ k : Fin A.arity, A.inModes k) = ⟨⟨0, Nat.one_pos⟩, b⟩ :=
          Sum.inl.inj (hbe.symm.trans hbe')
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      · intro e he
        have hin : R.isInputMode ⟨0, Nat.one_pos⟩ (toER e) := by
          rw [D.mem_incidentModes_iff] at he
          rcases he with ⟨v, hv, hi⟩
          rw [Finset.mem_singleton] at hv; rw [hv] at hi; exact hi
        have hbe := R.boundaryEquiv_inModeEquiv ⟨0, Nat.one_pos⟩ ⟨toER e, hin⟩
        cases hb : R.inModeEquiv ⟨0, Nat.one_pos⟩ ⟨toER e, hin⟩
        · have hidx_eq : A.allIdx (R.boundaryEquiv ⟨toER e, hin.1⟩) = Fin r := by
            rw [hbe, hb]; rfl
          exact (Fintype.card_congr ((R.idxEquiv ⟨toER e, hin.1⟩).trans (Equiv.cast hidx_eq))).trans
            (Fintype.card_fin r)
        · have hidx_eq : A.allIdx (R.boundaryEquiv ⟨toER e, hin.1⟩) = Fin n := by
            rw [hbe, hb]; rfl
          exact (Fintype.card_congr ((R.idxEquiv ⟨toER e, hin.1⟩).trans (Equiv.cast hidx_eq))).trans
            (Fintype.card_fin n)
    rw [hbij, Fintype.prod_bool]
  obtain ⟨E, hE⟩ := D.exists_minCost_execution
  have hnr : n * r ≤ R.cost := by
    change n * r ≤ D.netCost
    rw [← hE, ← hvol_s0]
    exact hcost_ge_singleton D s0 hge2 E
  have hmax : max (n ^ 1) (n ^ ((1 + 1) / 2) * r) = n * r := by
    have h1 : (1 + 1) / 2 = 1 := rfl
    rw [h1, pow_one]
    exact max_eq_right (Nat.le_mul_of_pos_right n hr)
  omega

/-! ### Theorem 1.2: Headline tensor-network cost lower bounds -/

/-- **Theorem 1.2 (Part 1 — Permanent)**: `c(permMap F n) ≥ Nat.choose n ((n + 2) / 3)`. -/
theorem theorem_1_2_perm (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    n.choose ((n + 2) / 3) ≤ mapCost (permMap F n (by omega)) :=
  (socketWidth_perm_ge F hn).trans (socketWidth_le_mapCost _)

/-- **Theorem 1.2 (Part 1 — Determinant)**: `c(detMap F n) ≥ Nat.choose n ((n + 2) / 3)`. -/
theorem theorem_1_2_det (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    n.choose ((n + 2) / 3) ≤ mapCost (detMap F n (by omega)) :=
  (socketWidth_det_ge F hn).trans (socketWidth_le_mapCost _)

/-- **Theorem 1.2 (Part 2 — Kruskal operator)**: For all `ℓ ≥ 1`, `n ≥ 1`, `r ≥ 1`,
`c(kruskalMap F ℓ n r) ≥ max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r)`. -/
theorem theorem_1_2_kruskal (F : Type*) [Field F] {ℓ n r : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : 0 < n) (hr : 0 < r) :
    max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ mapCost (kruskalMap F ℓ n r (by omega) hn hr) := by
  by_cases h2 : 2 ≤ ℓ
  · exact (socketWidth_kruskal_ge F h2 hn hr).trans (socketWidth_le_mapCost _)
  · have h1 : ℓ = 1 := by omega
    subst h1
    exact mapCost_kruskal_one_ge F hn hr

/-- **Theorem 1.2 (Part 3a — General `P`-linear form)**: For any `k`-uniform hypergraph `P`
(`k ≥ 1`, `P.edges` nonempty) and `n ≥ 1`, `c(homFormMap F P n) ≥ n ^ bw(P)`. -/
theorem theorem_1_2_homForm (F : Type*) [Field F] {k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (P : TauCeti.UniformHypergraph k V)
    (hk : 0 < k) (hP : P.edges.Nonempty) (n : ℕ) (hn : 0 < n) :
    n ^ hypergraphBranchwidth P ≤ mapCost (homFormMap F P hk hP n hn) :=
  mapCost_homForm_ge F P hk hP n hn

/-- **Theorem 1.2 (Part 3b — Complete `k`-uniform hypergraph `v > k ≥ 3`)**:
`c(homFormMap F (complete k (Fin v)) n) ≥ n ^ v`. -/
theorem theorem_1_2_hyperclique (F : Type*) [Field F] {v k n : ℕ}
    (hk : 3 ≤ k) (hkv : k < v) (hn : 0 < n) :
    let P := TauCeti.UniformHypergraph.complete k (Fin v)
    have hP : P.edges.Nonempty := Finset.card_pos.mp (by
      rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
      exact Nat.choose_pos (le_of_lt hkv))
    n ^ v ≤ mapCost (homFormMap F P (by omega) hP n hn) := by
  intro P hP
  calc n ^ v = n ^ hypergraphBranchwidth P := by
        rw [branchwidth_complete_uniformHypergraph hk hkv]
    _ ≤ mapCost (homFormMap F P (by omega) hP n hn) :=
        mapCost_homForm_ge F P (by omega) hP n hn

end Papers.toc_v018a016
