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

public import Papers.toc_v018a016.ExecutionTrees
public import Papers.toc_v018a016.SocketTrees

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Socket-Width Lower Bound for Tensor Network Cost (Section 6: Claim 6.1, Lemma 6.2, Theorem 1.4)

This module proves Section 6 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Matrix rank helpers**: `rank_submatrix_le`, `rank_submatrix_equiv`, `socketCutRank_compl`.
* **Claim 6.1 (`mapCost_toForm_le`, `socketWidth_toForm_eq`)**: Turning the output socket into an
  extra input socket satisfies `c(F(A)) ≤ c(A)` and `w(F(A)) = w(A)`.
* **Lemma 6.2 (`socketWidth_le_mapCost_of_isForm`)**: Every multilinear form `F` satisfies
  `w(F) ≤ c(F)`.
* **Theorem 1.4 (`socketWidth_le_mapCost`)**: Every multilinear map `A` satisfies `w(A) ≤ c(A)`.
* **Padded-realization lower bound (`socketWidth_le_padded_cost`)**: Even zero-padded/reshaped
  realizations `P : PaddedRealization A` satisfy `w(A) ≤ P.real.cost`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap Matrix
open Cslib.Circuits.Frontier.Carving

/-! ### Matrix rank utilities for flattenings -/

/-- Extracting any submatrix never increases `Matrix.rank` over a field. -/
theorem rank_submatrix_le {F : Type*} [Field F] {m n m₀ n₀ : Type*} [Fintype n] [Fintype n₀]
    (M : Matrix m n F) (r : m₀ → m) (c : n₀ → n) :
    (M.submatrix r c).rank ≤ M.rank := by
  rw [← Matrix.eRank_toNat_eq_rank, ← Matrix.eRank_toNat_eq_rank]
  have hle : (M.submatrix r c).eRank ≤ M.eRank := Matrix.eRank_submatrix_le M r c
  have hfin : M.eRank ≠ ⊤ := by
    have h1 : M.eRank ≤ ENat.card n := Matrix.eRank_le_card_width M
    have h2 : (ENat.card n : ℕ∞) < ⊤ := by
      rw [ENat.card_eq_coe_fintype_card]; exact WithTop.coe_lt_top _
    exact ne_of_lt (lt_of_le_of_lt h1 h2)
  exact ENat.toNat_le_toNat hle hfin

/-- Reindexing rows and columns by equivalences preserves `Matrix.rank` over a field. -/
theorem rank_submatrix_equiv {F : Type*} [Field F] {m n m₀ n₀ : Type*} [Fintype n] [Fintype n₀]
    (M : Matrix m n F) (em : m₀ ≃ m) (en : n₀ ≃ n) :
    (M.submatrix em en).rank = M.rank := by
  rw [← Matrix.eRank_toNat_eq_rank, ← Matrix.eRank_toNat_eq_rank, Matrix.eRank_submatrix]

/-- `socketCutRank A Sᶜ = socketCutRank A S` (transposing the flattening preserves rank). -/
@[simp]
theorem socketCutRank_compl {F : Type*} [Field F] (A : SocketedMap.{u} F) (S : Set A.Socket) :
    socketCutRank A Sᶜ = socketCutRank A S := by
  classical
  rw [socketCutRank_eq_rank, socketCutRank_eq_rank]
  let em : (∀ s : {s : A.Socket // s ∈ Sᶜ}, A.socketPos s.1) ≃
      (∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1) :=
    Equiv.piCongrLeft' (fun s : {s : A.Socket // s ∈ Sᶜ} => A.socketPos s.1) (Equiv.refl _)
  let en : (∀ s : {s : A.Socket // s ∉ Sᶜ}, A.socketPos s.1) ≃
      (∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1) :=
    { toFun := fun f s => f ⟨s.1, not_not.mpr s.2⟩
      invFun := fun f s => f ⟨s.1, not_not.mp s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmat : socketCutMatrix A Sᶜ = (socketCutMatrix A S)ᵀ.submatrix em en := by
    ext r c
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, socketCutMatrix_apply,
      socketCutMatrix_apply]
    congr 1
    funext s
    by_cases hs : s ∈ S
    · have hsc : s ∉ Sᶜ := not_not.mpr hs
      simp [hs, hsc, en]
    · have hsc : s ∈ Sᶜ := hs
      simp [hs, hsc, em]
  have hrank : (socketCutMatrix A Sᶜ).rank = (socketCutMatrix A S).rank := by
    rw [hmat, rank_submatrix_equiv, Matrix.rank_transpose]
  convert hrank

/-- `socketWidth A` is attained by some `SocketTree A.Socket (Fin n)`. -/
theorem exists_minWidth_socketTree {F : Type*} [Field F] (A : SocketedMap.{u} F) :
    ∃ (n : ℕ) (T : SocketTree A.Socket (Fin n)), socketTreeWidth A T = socketWidth A := by
  have hne : Nonempty A.Socket := ⟨A.socketIn ⟨0, A.arity_pos⟩⟩
  obtain ⟨n₀, ⟨T₀⟩⟩ := exists_socketTree_of_finite_nonempty A.Socket
  rw [socketWidth_eq_sInf]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ (n : ℕ) (T : SocketTree A.Socket (Fin n)), socketTreeWidth A T = w})
    ⟨socketTreeWidth A T₀, n₀, T₀, rfl⟩

/-- Every edge cut of a finite `SocketTree` is nonempty on both sides. -/
theorem SocketTree.cutSet_nonempty {α ι : Type*} [Finite ι] (T : SocketTree α ι)
    {u v : ι} (huv : T.tree.Adj u v) : (T.cutSet u v).Nonempty := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun w => w ∈ T.isTree.treeSide u v
  have hSne : S.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, T.isTree.self_mem_treeSide_of_adj huv⟩⟩
  obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image (fun x => (T.isTree.pathTo v x).length) hSne
  have hw_side : w ∈ T.isTree.treeSide u v := (Finset.mem_filter.mp hwS).2
  have hw_ne_v : w ≠ v := by
    intro heq
    rw [heq] at hw_side
    have hv_not : v ∉ T.isTree.treeSide u v := by
      intro hm
      have hvu : v ∈ T.isTree.treeSide v u := T.isTree.self_mem_treeSide_of_adj huv.symm
      rw [T.isTree.treeSide_compl_of_adj huv] at hvu
      exact hvu hm
    exact hv_not hw_side
  have hnb_sub : T.tree.neighborSet w ⊆ {T.isTree.parent v w} := by
    intro z hz
    rw [Set.mem_singleton_iff]
    have hzw : T.tree.Adj w z := hz
    rcases (T.isTree.adj_iff_parent v).mp hzw with ⟨_, hpw⟩ | ⟨hz_ne_v, hpz⟩
    · exact hpw.symm
    · exfalso
      have hlen := T.isTree.length_pathTo_parent v hz_ne_v
      rw [hpz] at hlen
      have hz_side : z ∈ T.isTree.treeSide u v := by
        by_contra hzn
        have hcross := T.isTree.eq_of_mem_treeSide_of_adj_notMem huv hw_side hzn hzw
        exact hz_ne_v hcross.2
      have hle := hwmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_side⟩)
      omega
  have hdeg_le : (T.tree.neighborSet w).ncard ≤ 1 := by
    calc (T.tree.neighborSet w).ncard
        ≤ ({T.isTree.parent v w} : Set ι).ncard :=
          Set.ncard_le_ncard hnb_sub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  refine ⟨T.leaf.symm ⟨w, hdeg_le⟩, ?_⟩
  change (T.leaf (T.leaf.symm ⟨w, hdeg_le⟩)).1 ∈ T.isTree.treeSide u v
  simpa using hw_side

/-- Every edge cut of a finite `SocketTree` is a proper subset of `Set.univ`. -/
theorem SocketTree.cutSet_ne_univ {α ι : Type*} [Finite ι] (T : SocketTree α ι)
    {u v : ι} (huv : T.tree.Adj u v) : T.cutSet u v ≠ Set.univ := by
  intro h
  obtain ⟨a, ha⟩ := T.cutSet_nonempty huv.symm
  rw [T.cutSet_compl_of_adj huv, h] at ha
  exact ha trivial

/-- Upper bound on `socketWidth A` from any `BinTree A.Socket` partitioning `Set.univ`, checking
only proper (`S ≠ Set.univ`) subtree sets. -/
theorem socketWidth_le_of_binTree {F : Type*} [Field F] (A : SocketedMap.{u} F)
    {t : BinTree A.Socket} (hp : IsTreePartition t Set.univ) {w : ℕ}
    (hw : ∀ S, t.IsSubtreeSet S → S ≠ Set.univ → socketCutRank A S ≤ w) :
    socketWidth A ≤ w := by
  obtain ⟨n, T, hT⟩ := BinTree.exists_socketTree_of_treePartition t hp
  have hTw : socketTreeWidth A T ≤ w := by
    refine T.costWidth_le_iff.mpr fun u v huv => ?_
    rcases hT u v huv with hS | hSc
    · exact hw _ hS (T.cutSet_ne_univ huv)
    · rw [← socketCutRank_compl]
      have hne_c : (T.cutSet u v)ᶜ ≠ Set.univ := by
        rw [← T.cutSet_compl_of_adj huv]
        exact T.cutSet_ne_univ huv.symm
      exact hw _ hSc hne_c
  rw [socketWidth_eq_sInf]
  exact le_trans (Nat.sInf_le ⟨n, T, rfl⟩) hTw

/-- Lower bound on `socketWidth A` when every socket-tree has width at least `w`. -/
theorem le_socketWidth {F : Type*} [Field F] (A : SocketedMap.{u} F) {w : ℕ}
    (hw : ∀ (n : ℕ) (T : SocketTree A.Socket (Fin n)), w ≤ socketTreeWidth A T) :
    w ≤ socketWidth A := by
  have hne : Nonempty A.Socket := ⟨A.socketIn ⟨0, A.arity_pos⟩⟩
  obtain ⟨n₀, ⟨T₀⟩⟩ := exists_socketTree_of_finite_nonempty A.Socket
  rw [socketWidth_eq_sInf]
  exact le_csInf ⟨socketTreeWidth A T₀, n₀, T₀, rfl⟩ fun _ ⟨n, T, hEq⟩ => hEq ▸ hw n T

/-! ### Claim 6.1: Reduction from general multilinear maps to multilinear forms -/

/-- **Claim 6.1 (socket-width invariance)**: `w(A.toForm) = w(A)` (§6). -/
theorem socketWidth_toForm_eq {F : Type*} [Field F] (A : SocketedMap.{u} F) :
    socketWidth A.toForm = socketWidth A := by
  classical
  let eS : A.Socket ≃ A.toForm.Socket := A.toFormSocketEquiv
  have hrank_eq : ∀ S : Set A.Socket, socketCutRank A.toForm (eS '' S) = socketCutRank A S := by
    intro S
    rw [socketCutRank_eq_rank, socketCutRank_eq_rank]
    let eSub : {s : A.Socket // s ∈ S} ≃ {s : A.toForm.Socket // s ∈ eS '' S} :=
      Equiv.subtypeEquiv eS fun s =>
        ⟨fun hs => Set.mem_image_of_mem eS hs, fun ⟨t, ht, hteq⟩ => eS.injective hteq ▸ ht⟩
    let er : (∀ s : {s : A.toForm.Socket // s ∈ eS '' S}, A.toForm.socketPos s.1) ≃
        (∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1) :=
      (Equiv.piCongrLeft (fun s : {s : A.toForm.Socket // s ∈ eS '' S} => A.toForm.socketPos s.1)
        eSub).symm.trans (Equiv.piCongrRight fun s => (A.toFormSocketPosEquiv s.1).symm)
    let eSubC : {s : A.Socket // s ∉ S} ≃ {s : A.toForm.Socket // s ∉ eS '' S} :=
      Equiv.subtypeEquiv eS fun s =>
        ⟨fun hs ⟨t, ht, hteq⟩ => hs (eS.injective hteq ▸ ht),
         fun hs h => hs (Set.mem_image_of_mem eS h)⟩
    let ec : (∀ s : {s : A.toForm.Socket // s ∉ eS '' S}, A.toForm.socketPos s.1) ≃
        (∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1) :=
      (Equiv.piCongrLeft (fun s : {s : A.toForm.Socket // s ∉ eS '' S} => A.toForm.socketPos s.1)
        eSubC).symm.trans (Equiv.piCongrRight fun s => (A.toFormSocketPosEquiv s.1).symm)
    have hmat : socketCutMatrix A.toForm (eS '' S) = (socketCutMatrix A S).submatrix er ec := by
      ext r c
      rw [Matrix.submatrix_apply, socketCutMatrix_apply, socketCutMatrix_apply,
        A.toForm_coarseTensor_eq]
      congr 1
      funext s
      by_cases hs : s ∈ S
      · have hs' : eS s ∈ eS '' S := Set.mem_image_of_mem eS hs
        change (A.toFormSocketPosEquiv s).symm
          (if h : eS s ∈ eS '' S then r ⟨eS s, h⟩ else c ⟨eS s, h⟩) =
          if h : s ∈ S then er r ⟨s, h⟩ else ec c ⟨s, h⟩
        simp only [hs, hs', ↓reduceDIte]
        have h1 := Equiv.piCongrLeft_symm_apply
          (fun t : {t : A.toForm.Socket // t ∈ eS '' S} => A.toForm.socketPos t.1) eSub r ⟨s, hs⟩
        exact (congrArg (A.toFormSocketPosEquiv s).symm h1).symm
      · have hs' : eS s ∉ eS '' S := fun ⟨t, ht, hteq⟩ => hs (eS.injective hteq ▸ ht)
        change (A.toFormSocketPosEquiv s).symm
          (if h : eS s ∈ eS '' S then r ⟨eS s, h⟩ else c ⟨eS s, h⟩) =
          if h : s ∈ S then er r ⟨s, h⟩ else ec c ⟨s, h⟩
        simp only [hs, hs', ↓reduceDIte]
        have h1 := Equiv.piCongrLeft_symm_apply
          (fun t : {t : A.toForm.Socket // t ∉ eS '' S} => A.toForm.socketPos t.1) eSubC c ⟨s, hs⟩
        exact (congrArg (A.toFormSocketPosEquiv s).symm h1).symm
    have hrank : (socketCutMatrix A.toForm (eS '' S)).rank = (socketCutMatrix A S).rank := by
      rw [hmat, rank_submatrix_equiv]
    convert hrank
  have hset :
      {w : ℕ | ∃ (n : ℕ) (T : SocketTree A.toForm.Socket (Fin n)),
        socketTreeWidth A.toForm T = w} =
      {w : ℕ | ∃ (n : ℕ) (T : SocketTree A.Socket (Fin n)), socketTreeWidth A T = w} := by
    ext w
    constructor
    · rintro ⟨n, T, rfl⟩
      let T' : SocketTree A.Socket (Fin n) :=
        { tree := T.tree
          isTree := T.isTree
          degree_le_three := T.degree_le_three
          leaf := eS.trans T.leaf
          internal_deg_three := T.internal_deg_three }
      refine ⟨n, T', le_antisymm ?_ ?_⟩
      · refine T'.costWidth_le_iff.mpr fun u v huv => ?_
        have hcut : T.cutSet u v = eS '' T'.cutSet u v := by
          ext s
          simp only [SocketTree.mem_cutSet_iff, Set.mem_image, T',
            Equiv.trans_apply]
          exact ⟨fun hs => ⟨eS.symm s, by simpa using hs, eS.apply_symm_apply s⟩,
            by rintro ⟨t, ht, rfl⟩; exact ht⟩
        rw [← hrank_eq, ← hcut]
        exact T.cost_cutSet_le (socketCutRank A.toForm) huv
      · refine T.costWidth_le_iff.mpr fun u v huv => ?_
        have hcut : T.cutSet u v = eS '' T'.cutSet u v := by
          ext s
          simp only [SocketTree.mem_cutSet_iff, Set.mem_image, T',
            Equiv.trans_apply]
          exact ⟨fun hs => ⟨eS.symm s, by simpa using hs, eS.apply_symm_apply s⟩,
            by rintro ⟨t, ht, rfl⟩; exact ht⟩
        rw [hcut, hrank_eq]
        exact T'.cost_cutSet_le (socketCutRank A) huv
    · rintro ⟨n, T, rfl⟩
      let T' : SocketTree A.toForm.Socket (Fin n) :=
        { tree := T.tree
          isTree := T.isTree
          degree_le_three := T.degree_le_three
          leaf := eS.symm.trans T.leaf
          internal_deg_three := T.internal_deg_three }
      refine ⟨n, T', le_antisymm ?_ ?_⟩
      · refine T'.costWidth_le_iff.mpr fun u v huv => ?_
        have hcut : T'.cutSet u v = eS '' T.cutSet u v := by
          ext s
          simp only [SocketTree.mem_cutSet_iff, Set.mem_image, T',
            Equiv.trans_apply]
          exact ⟨fun hs => ⟨eS.symm s, hs, eS.apply_symm_apply s⟩,
            by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
        rw [hcut, hrank_eq]
        exact T.cost_cutSet_le (socketCutRank A) huv
      · refine T.costWidth_le_iff.mpr fun u v huv => ?_
        have hcut : T'.cutSet u v = eS '' T.cutSet u v := by
          ext s
          simp only [SocketTree.mem_cutSet_iff, Set.mem_image, T',
            Equiv.trans_apply]
          exact ⟨fun hs => ⟨eS.symm s, hs, eS.apply_symm_apply s⟩,
            by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
        rw [← hrank_eq, ← hcut]
        exact T'.cost_cutSet_le (socketCutRank A.toForm) huv
  rw [socketWidth_eq_sInf, socketWidth_eq_sInf, hset]

/-- **Claim 6.1 (cost monotonicity)**: For any multilinear map `A`, `c(F(A)) ≤ c(A)` (§6). -/
theorem mapCost_toForm_le {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) :
    mapCost A.toForm ≤ mapCost A := by
  classical
  by_cases hform : IsEmpty A.outModes
  · rw [A.toForm_of_isEmpty hform]
  · obtain ⟨R₀, hR₀⟩ := exists_minCost_realization A
    obtain ⟨R, hcore_ll, hR_ll, hR_le⟩ := R₀.exists_loopless_le_cost
    have hRcost : R.cost = mapCost A :=
      le_antisymm (hR_le.trans_eq hR₀) (mapCost_le_of_realization R)
    -- Turn `R` into a realization `R'` of `A.toForm` sharing the exact same `core`!
    let eAll : A.AllModes ≃ A.toForm.AllModes := A.toFormAllModesEquiv hform
    let eIdx : ∀ m : A.AllModes, A.allIdx m ≃ A.toForm.allIdx (eAll m) :=
      A.toFormAllIdxEquiv hform
    let R' : Realization A.toForm :=
      { core := R.core
        boundaryEquiv := R.boundaryEquiv.trans eAll
        idxEquiv := fun b => (R.idxEquiv b).trans (eIdx (R.boundaryEquiv b))
        value_eq := fun x => by
          have hhat := A.toForm_hatTensor_eq hform x
          rw [hhat, ← R.value_eq (fun m => (eIdx m).symm (x (eAll m)))]
          rfl }
    -- `R'.attach 0` is loopless (every mode is either internal in `R.core`, or boundary in `R.core`
    -- hence incident to both a core vertex and a socket vertex of `A.toForm`!).
    have hR'_ll : (R'.attach 0).IsLoopless := by
      intro e ⟨hnb, hcard1⟩
      by_cases hbd : R.core.boundary e
      · cases hbe : R'.boundaryEquiv ⟨e, hbd⟩ with
        | inr mo => exact A.isForm_toForm.elim mo
        | inl p =>
          rcases p with ⟨k, mk⟩
          obtain ⟨u, hu⟩ := R.core.nondeg e
          let a : (R'.attach 0).V := Sum.inl u
          let b : (R'.attach 0).V := Sum.inr k
          have hle : ({a, b} : Finset (R'.attach 0).V).card ≤ 1 := by
            rw [← hcard1]
            refine Finset.card_le_card fun x hx => ?_
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rcases Finset.mem_singleton.mp hx' with rfl
              exact ⟨hbd, mk, hbe⟩
          have hab : a ≠ b :=
            fun h => nomatch (show (Sum.inl u : R.core.V ⊕ Fin A.toForm.arity) = Sum.inr k from h)
          rw [Finset.card_pair hab] at hle
          omega
      · have hcard_core : (Finset.univ.filter fun u : R.core.V => R.core.inc u e).card = 1 := by
          rw [← hcard1]
          refine Finset.card_bij (fun u _ => Sum.inl u) ?_ ?_ ?_
          · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          · intro _ _ _ _ h; exact Sum.inl.inj h
          · intro v hv
            cases v with
            | inl u =>
              exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
            | inr k => exact False.elim (hbd (Finset.mem_filter.mp hv).2.1)
        exact hcore_ll e ⟨hbd, by convert hcard_core⟩
    -- Take a minimum-cost binary execution tree `t` of `D = R.attach 0`.
    let D := R.attach 0
    let D' := R'.attach 0
    have : Nonempty D.V := ⟨.inr ⟨0, A.arity_pos⟩⟩
    obtain ⟨t, ht, htcost⟩ := exists_minCost_execTree_of_loopless D hR_ll
    -- Embed `D.V` into `D'.V` sending `.inl u ↦ .inl u` and `.inr k ↦ .inr (cast ... k.castSucc)`.
    let embedV : D.V ↪ D'.V :=
      ⟨fun v => match v with
        | .inl u => .inl u
        | .inr k => .inr (cast (by rw [A.toForm_arity hform]) k.castSucc),
       fun v₁ v₂ h => by
         cases v₁ with
         | inl u₁ =>
           cases v₂ with
           | inl u₂ => exact congrArg Sum.inl (Sum.inl.inj h)
           | inr _ => cases h
         | inr k₁ =>
           cases v₂ with
           | inl _ => cases h
           | inr k₂ =>
             have h1 : (cast (by rw [A.toForm_arity hform]) k₁.castSucc : Fin A.toForm.arity) =
                 cast (by rw [A.toForm_arity hform]) k₂.castSucc := Sum.inr.inj h
             have h2 : k₁.castSucc = k₂.castSucc := by
               have := congrArg (cast (by rw [A.toForm_arity hform] :
                 Fin A.toForm.arity = Fin (A.arity + 1))) h1
               simpa using this
             exact congrArg Sum.inr (Fin.castSucc_inj.mp h2)⟩
    let lastSock : D'.V := .inr (cast (by rw [A.toForm_arity hform]) (Fin.last A.arity))
    let mapTree : BinTree D.V → BinTree D'.V :=
      fun s => binTreeSubst (fun v => .leaf (embedV v)) s
    let t' : BinTree D'.V := .node (mapTree t) (.leaf lastSock)
    -- Verify incidence matching between `D` and `D'`:
    have hinc_embed : ∀ (v : D.V) (e : R.core.E), D'.inc (embedV v) e ↔ D.inc v e := by
      intro v e
      cases v with
      | inl u => exact Iff.rfl
      | inr k =>
        change R'.isInputMode _ e ↔ R.isInputMode k e
        rw [R'.isInputMode_iff, R.isInputMode_iff]
        exact exists_congr fun hbd =>
          A.toFormAllModesEquiv_eq_inl_castSucc_iff hform (R.boundaryEquiv ⟨e, hbd⟩) k
    have hinc_last : ∀ e : R.core.E, D'.inc lastSock e ↔ D.boundary e := by
      intro e
      change R'.isInputMode _ e ↔ R.isOutputMode e
      rw [R'.isInputMode_iff, R.isOutputMode_iff]
      exact exists_congr fun hbd =>
        A.toFormAllModesEquiv_eq_inl_last_iff hform (R.boundaryEquiv ⟨e, hbd⟩)
    have hno_bd' : ∀ e : R.core.E, ¬ D'.boundary e := fun e ⟨_, mo, _⟩ => A.isForm_toForm.elim mo
    -- `subBoundary` of any `W.map embedV` in `D'` equals `D.subBoundary W`!
    have hsubBd_map : ∀ W : Finset D.V, D'.subBoundary (W.map embedV) = D.subBoundary W := by
      intro W
      ext e
      let eD : D.E := e
      change e ∈ D'.subBoundary (W.map embedV) ↔ eD ∈ D.subBoundary W
      rw [D'.mem_subBoundary_iff, D.mem_subBoundary_iff]
      have h1 : (∃ v ∈ W.map embedV, D'.inc v e) ↔ ∃ v ∈ W, D.inc v eD := by
        constructor
        · rintro ⟨v, hv, hi⟩
          rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact ⟨u, hu, (hinc_embed u e).mp hi⟩
        · rintro ⟨u, hu, hi⟩
          exact ⟨embedV u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, (hinc_embed u e).mpr hi⟩
      have h2 : (D'.boundary e ∨ ∃ v : D'.V, v ∉ W.map embedV ∧ D'.inc v e) ↔
          (D.boundary eD ∨ ∃ v : D.V, v ∉ W ∧ D.inc v eD) := by
        constructor
        · rintro (hb | ⟨v, hv, hi⟩)
          · exact False.elim (hno_bd' e hb)
          · by_cases hlast : v = lastSock
            · subst hlast; exact Or.inl ((hinc_last e).mp hi)
            · have hv_img : ∃ u : D.V, embedV u = v := by
                cases v with
                | inl u => exact ⟨.inl u, rfl⟩
                | inr j =>
                  let j' : Fin (A.arity + 1) := cast (by rw [A.toForm_arity hform]) j
                  by_cases hjlast : j' = Fin.last A.arity
                  · exfalso
                    apply hlast
                    apply congrArg Sum.inr
                    have hj : j = cast (by rw [A.toForm_arity hform]) j' := by simp [j']
                    rw [hj, hjlast]
                  · have hlt : j'.1 < A.arity := by
                      have hne : j'.1 ≠ A.arity := fun heq => hjlast (Fin.ext heq)
                      have := j'.2
                      omega
                    refine ⟨.inr ⟨j'.1, hlt⟩, ?_⟩
                    dsimp [embedV]
                    apply congrArg Sum.inr
                    have hk : (⟨j'.1, hlt⟩ : Fin A.arity).castSucc = j' := Fin.ext rfl
                    rw [hk]
                    simp [j']
              rcases hv_img with ⟨u, rfl⟩
              exact Or.inr ⟨u, fun hu => hv (Finset.mem_map.mpr ⟨u, hu, rfl⟩),
                (hinc_embed u e).mp hi⟩
        · rintro (hb | ⟨u, hu, hi⟩)
          · right
            refine ⟨lastSock, fun hm => ?_, (hinc_last e).mpr hb⟩
            rcases Finset.mem_map.mp hm with ⟨u, _, huq⟩
            cases u with
            | inl u₀ =>
              dsimp only [embedV, lastSock] at huq
              exact nomatch (show (Sum.inl u₀ : R.core.V ⊕ Fin A.toForm.arity) =
                Sum.inr _ from huq)
            | inr k =>
              have h1' : (cast (by rw [A.toForm_arity hform]) k.castSucc : Fin A.toForm.arity) =
                  cast (by rw [A.toForm_arity hform]) (Fin.last A.arity) := Sum.inr.inj huq
              have h2' : k.castSucc = Fin.last A.arity := by
                have := congrArg (cast (by rw [A.toForm_arity hform] :
                  Fin A.toForm.arity = Fin (A.arity + 1))) h1'
                simp at this
              exact Fin.castSucc_ne_last k h2'
          · exact Or.inr ⟨embedV u, fun hm => by
              rcases Finset.mem_map.mp hm with ⟨w, hw, hweq⟩
              exact hu (embedV.injective hweq ▸ hw), (hinc_embed u e).mpr hi⟩
      rw [h1, h2]
    have htreeFinset_map : ∀ s : BinTree D.V,
        treeFinset (mapTree s) = (treeFinset s).map embedV := by
      intro s
      induction s with
      | leaf v => simp [mapTree, binTreeSubst_leaf]
      | node l r ihl ihr => simp [mapTree, binTreeSubst_node, ihl, ihr, Finset.map_union]
    have hcost_map : ∀ s : BinTree D.V, D'.execTreeCost (mapTree s) = D.execTreeCost s := by
      intro s
      induction s with
      | leaf v => simp [mapTree, binTreeSubst_leaf]
      | node l r ihl ihr =>
        dsimp only [mapTree] at ihl ihr ⊢
        rw [binTreeSubst_node, D'.execTreeCost_node, D.execTreeCost_node, ihl, ihr]
        congr 1
        rw [D'.nodeCost_eq_prod, D.nodeCost_eq_prod]
        change ∏ e ∈ D'.subBoundary (treeFinset (mapTree l)) ∪
            D'.subBoundary (treeFinset (mapTree r)), _ = _
        rw [htreeFinset_map l, htreeFinset_map r, hsubBd_map, hsubBd_map]
        rfl
    -- `t'` is an execution tree of `D'`.
    have ht'_part : D'.IsExecTree t' := by
      have hnd_map : ∀ s : BinTree D.V, (treeLeaves s).Nodup → (treeLeaves (mapTree s)).Nodup := by
        intro s
        induction s with
        | leaf v => intro _; simp [mapTree, binTreeSubst_leaf]
        | node l r ihl ihr =>
          intro hnd
          rw [treeLeaves_node, List.nodup_append] at hnd
          dsimp only [mapTree] at ihl ihr ⊢
          rw [binTreeSubst_node, treeLeaves_node, List.nodup_append]
          refine ⟨ihl hnd.1, ihr hnd.2.1, fun a ha b hb heq => ?_⟩
          subst heq
          have ha' : a ∈ (treeFinset l).map embedV :=
            (htreeFinset_map l) ▸ (mem_treeFinset_iff_mem_treeLeaves (mapTree l) a).mpr ha
          have hb' : a ∈ (treeFinset r).map embedV :=
            (htreeFinset_map r) ▸ (mem_treeFinset_iff_mem_treeLeaves (mapTree r) a).mpr hb
          rcases Finset.mem_map.mp ha' with ⟨u, hu, rfl⟩
          rcases Finset.mem_map.mp hb' with ⟨w, hw, hweq⟩
          have huw := embedV.injective hweq
          rw [huw] at hw
          exact hnd.2.2 u ((mem_treeFinset_iff_mem_treeLeaves l u).mp hu) u
            ((mem_treeFinset_iff_mem_treeLeaves r u).mp hw) rfl
      refine ⟨?_, ?_⟩
      · dsimp only [t']
        rw [treeLeaves_node, List.nodup_append]
        refine ⟨hnd_map t ht.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        simp only [treeLeaves_leaf, List.mem_singleton] at hb
        subst hb; subst heq
        have ha' : lastSock ∈ (treeFinset t).map embedV :=
          (htreeFinset_map t) ▸ (mem_treeFinset_iff_mem_treeLeaves (mapTree t) lastSock).mpr ha
        rcases Finset.mem_map.mp ha' with ⟨u, _, huq⟩
        cases u with
        | inl u₀ =>
          dsimp only [embedV, lastSock] at huq
          exact nomatch (show (Sum.inl u₀ : R.core.V ⊕ Fin A.toForm.arity) =
            Sum.inr _ from huq)
        | inr k =>
          have h1' : (cast (by rw [A.toForm_arity hform]) k.castSucc : Fin A.toForm.arity) =
              cast (by rw [A.toForm_arity hform]) (Fin.last A.arity) := Sum.inr.inj huq
          have h2' : k.castSucc = Fin.last A.arity := by
            have := congrArg (cast (by rw [A.toForm_arity hform] :
              Fin A.toForm.arity = Fin (A.arity + 1))) h1'
            simp at this
          exact Fin.castSucc_ne_last k h2'
      · ext v
        rw [← mem_treeLeaves_iff_mem_leafSet, ← mem_treeFinset_iff_mem_treeLeaves]
        dsimp only [t']
        rw [treeFinset_node, htreeFinset_map t, treeFinset_leaf,
          Finset.mem_union, Finset.mem_singleton]
        simp only [Set.mem_univ, iff_true]
        have huniv : treeFinset t = Finset.univ := by
          ext u
          rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_iff_mem_leafSet, ht.2]
          simp
        rw [huniv]
        cases v with
        | inl u => exact Or.inl (Finset.mem_map.mpr ⟨.inl u, Finset.mem_univ _, rfl⟩)
        | inr j =>
          let j' : Fin (A.arity + 1) := cast (by rw [A.toForm_arity hform]) j
          by_cases hlast : j' = Fin.last A.arity
          · right
            apply congrArg Sum.inr
            have : j = cast (by rw [A.toForm_arity hform]) j' := by simp [j']
            rw [this, hlast]
          · left
            have hlt : j'.1 < A.arity := by
              have := j'.2
              have hne : j'.1 ≠ A.arity := fun h => hlast (Fin.ext h)
              omega
            refine Finset.mem_map.mpr ⟨.inr ⟨j'.1, hlt⟩, Finset.mem_univ _, ?_⟩
            dsimp [embedV]
            apply congrArg Sum.inr
            have hj' : (⟨j'.1, hlt⟩ : Fin A.arity).castSucc = j' := Fin.ext rfl
            rw [hj']
            simp [j']
    -- Bound the root node cost of `t'` by `D.execTreeCost t`!
    have htop_le : D'.nodeCost (mapTree t) (.leaf lastSock) ≤ D.execTreeCost t := by
      have huniv : treeFinset t = Finset.univ := by
        ext u
        rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_iff_mem_leafSet, ht.2]
        simp
      have hsub_last : D'.subBoundary {lastSock} ⊆ D.subBoundary Finset.univ := by
        intro e he
        let eD : D.E := e
        rw [D'.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hi⟩
        rw [Finset.mem_singleton] at hv; subst hv
        have hb : D.boundary eD := (hinc_last e).mp hi
        change eD ∈ D.subBoundary Finset.univ
        rw [D.mem_subBoundary_iff]
        obtain ⟨u, hu⟩ := D.nondeg eD
        exact ⟨⟨u, Finset.mem_univ u, hu⟩, Or.inl hb⟩
      have hroot_le_vol : D'.nodeCost (mapTree t) (.leaf lastSock) ≤ D.subVolume Finset.univ := by
        rw [D'.nodeCost_eq_prod, htreeFinset_map t, hsubBd_map, huniv, treeFinset_leaf,
          D.subVolume_eq_prod, Finset.union_eq_left.mpr hsub_last]
        exact le_rfl
      -- `t` cannot be a leaf because `|D.V| ≥ 2` (some core vertex + input socket `0`).
      have hge2 : 2 ≤ Fintype.card D.V := by
        let m₀ : A.inModes ⟨0, A.arity_pos⟩ := Classical.choice (A.nonemptyInModes ⟨0, A.arity_pos⟩)
        let b₀ := R.boundaryEquiv.symm (.inl ⟨⟨0, A.arity_pos⟩, m₀⟩)
        obtain ⟨u, _⟩ := R.core.nondeg b₀.1
        exact (Finset.card_pair (by simp : (Sum.inl u : D.V) ≠ .inr ⟨0, A.arity_pos⟩)).symm.le.trans
          (Finset.card_le_univ _)
      cases ht_eq : t with
      | leaf v =>
        exfalso
        rw [ht_eq, treeFinset_leaf] at huniv
        have hc1 : Fintype.card D.V = 1 := by
          have := congrArg Finset.card huniv
          simpa using this.symm
        omega
      | node l r =>
        rw [ht_eq] at hroot_le_vol huniv
        rw [treeFinset_node] at huniv
        have hvol_le : D.subVolume Finset.univ ≤ D.nodeCost l r := by
          rw [← huniv, D.subVolume_eq_prod, D.nodeCost_eq_prod]
          exact Finset.prod_le_prod_of_subset_of_one_le (D.subBoundary_union_subset _ _)
            fun e _ _ => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        rw [D.execTreeCost_node]
        exact hroot_le_vol.trans (hvol_le.trans (le_max_left _ _))
    calc mapCost A.toForm
        ≤ R'.cost := mapCost_le_of_realization R'
      _ ≤ D'.execTreeCost t' := HyperTensorNetwork.netCost_le_execTreeCost hR'_ll ht'_part
      _ = max (D'.nodeCost (mapTree t) (.leaf lastSock)) (max (D'.execTreeCost (mapTree t)) 0) := by
          dsimp only [t']
          rw [D'.execTreeCost_node, D'.execTreeCost_leaf]
      _ ≤ D.execTreeCost t := by rw [hcost_map t]; exact max_le htop_le (by simp)
      _ = mapCost A := htcost.trans hRcost

/-! ### Lemma 6.2 and Theorem 1.4: Socket-width lower bound `w(A) ≤ c(A)` -/

/-- Restrict a `BinTree (V ⊕ α)` to leaves of the form `Sum.inr a`. -/
private def restrictRightBinTree {V α : Type*} : BinTree (V ⊕ α) → Option (BinTree α)
  | .leaf (.inl _) => none
  | .leaf (.inr a) => some (.leaf a)
  | .node l r => treeJoinOpt (restrictRightBinTree l) (restrictRightBinTree r)

/-- **Lemma 6.2**: For any multilinear form `A`, `socketWidth A ≤ mapCost A` (§6). -/
theorem socketWidth_le_mapCost_of_isForm {F : Type*} [Field F] (A : SocketedMap.{u} F)
    (hform : A.IsForm) :
    socketWidth A ≤ mapCost A := by
  classical
  rw [A.isForm_iff] at hform
  obtain ⟨R₀, hR₀⟩ := exists_minCost_realization A
  obtain ⟨R, _, hR_ll, hR_le⟩ := R₀.exists_loopless_le_cost
  have hRcost : R.cost = mapCost A :=
    le_antisymm (hR_le.trans_eq hR₀) (mapCost_le_of_realization R)
  let D := R.attach 0
  let inlD : R.core.V → D.V := Sum.inl
  let inrD : Fin A.arity → D.V := Sum.inr
  let toED : R.core.E → D.E := id
  have : Nonempty D.V := ⟨inrD ⟨0, A.arity_pos⟩⟩
  obtain ⟨t, ht, htcost⟩ := exists_minCost_execTree_of_loopless D hR_ll
  -- Step 1: Restrict `t` to socket leaves, tracking that every strict subtree set `S` of `t_S`
  -- comes from a subtree `u` of `t` with `D.subVolume (treeFinset u) ≤ D.execTreeCost t`!
  have hrestrict : ∀ q : BinTree D.V, (treeLeaves q).Nodup →
      match restrictRightBinTree q with
      | none => ∀ k : Fin A.arity, inrD k ∉ q.leafSet
      | some ts =>
        IsTreePartition ts {k : Fin A.arity | inrD k ∈ q.leafSet} ∧
        ∀ S, ts.IsSubtreeSet S →
          S = {k : Fin A.arity | inrD k ∈ q.leafSet} ∨
          ∃ W : Finset D.V,
            S = {k : Fin A.arity | inrD k ∈ W} ∧ D.subVolume W ≤ D.execTreeCost q := by
    intro q
    induction q with
    | leaf v =>
      intro _
      have hleaf : ∀ x : D.V, x ∈ (BinTree.leaf v).leafSet ↔ x = v := fun x => by
        rw [BinTree.leafSet_leaf, Set.mem_singleton_iff]
      have hv_cases : (∃ u : R.core.V, v = inlD u) ∨
          (∃ k : Fin A.arity, v = inrD k) := by
        cases v with
        | inl u => exact Or.inl ⟨u, rfl⟩
        | inr k => exact Or.inr ⟨k, rfl⟩
      rcases hv_cases with ⟨u, hu⟩ | ⟨k, hk⟩
      · have hres : restrictRightBinTree (@BinTree.leaf D.V v) = none := by rw [hu]; rfl
        rw [hres]
        intro k hk'
        have hEq := (hleaf (inrD k)).mp hk'
        rw [hu] at hEq
        exact nomatch (show (Sum.inr k : R.core.V ⊕ Fin A.arity) = Sum.inl u from hEq)
      · have hres : restrictRightBinTree (@BinTree.leaf D.V v) = some (.leaf k) := by rw [hk]; rfl
        rw [hres]
        refine ⟨?_, fun S hS => ?_⟩
        · have hset : {k' : Fin A.arity | inrD k' ∈ (BinTree.leaf v).leafSet} = {k} := by
            ext k'
            rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hleaf, hk]
            exact ⟨fun h => Sum.inr.inj
                (show (Sum.inr k' : R.core.V ⊕ Fin A.arity) = Sum.inr k from h),
              fun h => h ▸ rfl⟩
          rw [hset]
          exact isTreePartition_leaf k
        · cases hS with
          | here _ =>
            left; ext k'
            rw [BinTree.leafSet_leaf, Set.mem_singleton_iff, Set.mem_ofPred_eq, hleaf, hk]
            exact ⟨fun h => h ▸ rfl,
              fun h => Sum.inr.inj (show (Sum.inr k' : R.core.V ⊕ Fin A.arity) = Sum.inr k from h)⟩
    | node l r ihl ihr =>
      intro hnd
      rw [treeLeaves_node, List.nodup_append] at hnd
      have hl := ihl hnd.1
      have hr := ihr hnd.2.1
      have hdisj : Disjoint {k : Fin A.arity | inrD k ∈ l.leafSet}
          {k : Fin A.arity | inrD k ∈ r.leafSet} := by
        rw [Set.disjoint_left]
        intro k hkl hkr
        exact hnd.2.2 (inrD k) ((mem_treeLeaves_iff_mem_leafSet l _).mpr hkl)
          (inrD k) ((mem_treeLeaves_iff_mem_leafSet r _).mpr hkr) rfl
      have hunion : {k : Fin A.arity | inrD k ∈ (BinTree.node l r).leafSet} =
          {k : Fin A.arity | inrD k ∈ l.leafSet} ∪
          {k : Fin A.arity | inrD k ∈ r.leafSet} := by
        ext k
        rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          BinTree.leafSet_node]
        exact Iff.rfl
      have hvol_l : D.subVolume (treeFinset l) ≤ D.execTreeCost (.node l r) := by
        rw [D.execTreeCost_node]
        have h1 : D.subVolume (treeFinset l) ≤ D.nodeCost l r := by
          rw [D.subVolume_eq_prod, D.nodeCost_eq_prod]
          exact Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
            fun e _ _ => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        exact h1.trans (le_max_left _ _)
      have hvol_r : D.subVolume (treeFinset r) ≤ D.execTreeCost (.node l r) := by
        rw [D.execTreeCost_node]
        have h1 : D.subVolume (treeFinset r) ≤ D.nodeCost l r := by
          rw [D.subVolume_eq_prod, D.nodeCost_eq_prod]
          exact Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_right
            fun e _ _ => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        exact h1.trans (le_max_left _ _)
      have hcl_le : D.execTreeCost l ≤ D.execTreeCost (.node l r) := by
        rw [D.execTreeCost_node]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hcr_le : D.execTreeCost r ≤ D.execTreeCost (.node l r) := by
        rw [D.execTreeCost_node]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp only [restrictRightBinTree]
      cases hrl : restrictRightBinTree l <;> cases hrr : restrictRightBinTree r
      · simp only [treeJoinOpt_none_left]
        intro k hk
        rw [BinTree.leafSet_node] at hk
        rcases hk with hkl | hkr
        · rw [hrl] at hl; exact hl k hkl
        · rw [hrr] at hr; exact hr k hkr
      · simp only [treeJoinOpt_none_left]
        rw [hrl] at hl; rw [hrr] at hr
        have hemp_l : {k : Fin A.arity | inrD k ∈ l.leafSet} = ∅ := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hl k
        rw [hunion, hemp_l, Set.empty_union]
        refine ⟨hr.1, fun S hS => ?_⟩
        rcases hr.2 S hS with rfl | ⟨W, hWset, hWvol⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨W, hWset, hWvol.trans hcr_le⟩
      · simp only [treeJoinOpt_some_none]
        rw [hrl] at hl; rw [hrr] at hr
        have hemp_r : {k : Fin A.arity | inrD k ∈ r.leafSet} = ∅ := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hr k
        rw [hunion, hemp_r, Set.union_empty]
        refine ⟨hl.1, fun S hS => ?_⟩
        rcases hl.2 S hS with rfl | ⟨W, hWset, hWvol⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨W, hWset, hWvol.trans hcl_le⟩
      · simp only [treeJoinOpt_some_some]
        rw [hrl] at hl; rw [hrr] at hr
        rw [hunion]
        refine ⟨isTreePartition_node hl.1 hr.1 hdisj, fun S hS => ?_⟩
        cases hS with
        | here _ =>
          left; rw [BinTree.leafSet_node, hl.1.2, hr.1.2]
        | left hSl =>
          right
          rcases hl.2 S hSl with rfl | ⟨W, hWset, hWvol⟩
          · refine ⟨treeFinset l, ?_, hvol_l⟩
            ext k
            exact (mem_treeFinset_iff_mem_leafSet l (inrD k)).symm
          · exact ⟨W, hWset, hWvol.trans hcl_le⟩
        | right hSr =>
          right
          rcases hr.2 S hSr with rfl | ⟨W, hWset, hWvol⟩
          · refine ⟨treeFinset r, ?_, hvol_r⟩
            ext k
            exact (mem_treeFinset_iff_mem_leafSet r (inrD k)).symm
          · exact ⟨W, hWset, hWvol.trans hcr_le⟩
  -- Step 2: Key factorization lemma — for ANY vertex subset `W : Finset D.V`, letting
  -- `S_W := {s : A.Socket | inrD (eForm s) ∈ W}`, we have `socketCutRank A S_W ≤ D.subVolume W`!
  let eForm : A.Socket ≃ Fin A.arity := A.socketEquivOfIsForm hform
  have hrank_le_subVolume : ∀ W : Finset D.V,
      socketCutRank A {s : A.Socket | inrD (eForm s) ∈ W} ≤ D.subVolume W := by
    intro W
    let S_W : Set A.Socket := {s : A.Socket | inrD (eForm s) ∈ W}
    let E_C : Finset R.core.E := D.subBoundary W
    have hinc_inlD : ∀ (u : R.core.V) (e : R.core.E),
        R.core.inc u e → D.inc (inlD u) (toED e) := fun _ _ h => h
    have hinc_inrD : ∀ (k : Fin A.arity) (e : R.core.E),
        R.isInputMode k e → D.inc (inrD k) (toED e) := fun _ _ h => h
    have hmem_EC : ∀ e : R.core.E, e ∈ E_C ↔
        (∃ v ∈ W, D.inc v (toED e)) ∧ (D.boundary (toED e) ∨ ∃ v, v ∉ W ∧ D.inc v (toED e)) :=
      fun e => D.mem_subBoundary_iff W (toED e)
    -- Partition `R.core.V` into `W_R` (in `W`) and `W_C` (not in `W`).
    let W_R : Finset R.core.V := Finset.univ.filter fun u => inlD u ∈ W
    let W_C : Finset R.core.V := Finset.univ.filter fun u => inlD u ∉ W
    -- Partition `R.core.InternalMode` into `E_C_int` (`e ∈ E_C`), `E_R_int` (only in `W_R`),
    -- and `E_C_rem` (only in `W_C`).
    let isEC : R.core.E → Prop := fun e => e ∈ E_C
    let isRInt : R.core.E → Prop := fun e =>
      ¬ R.core.boundary e ∧ e ∉ E_C ∧ ∃ u ∈ W_R, R.core.inc u e
    let isCInt : R.core.E → Prop := fun e =>
      ¬ R.core.boundary e ∧ e ∉ E_C ∧ ¬ ∃ u ∈ W_R, R.core.inc u e
    -- Every boundary mode `e` of `R.core` belongs to a unique input socket `bdSock e : A.Socket`
    -- (since `A.IsForm`!).
    let bdSock : R.core.BoundaryMode → A.Socket := fun b =>
      match R.boundaryEquiv b with
      | .inl ⟨k, _⟩ => eForm.symm k
      | .inr mo => hform.elim mo
    -- Given a row position `r` on `S_W`, a cut position `p` on `E_C`, and `j_R` on `isRInt`,
    -- evaluate `modeValR` on any mode `e` incident to `u ∈ W_R`!
    -- Wait: check EVERY mode `e` incident to `u ∈ W_R`:
    -- 1. If `e ∈ E_C`: read `p ⟨e, he⟩`!
    -- 2. Else if `R.core.boundary e`: then `Sum.inr (eForm (bdSock e)) ∈ W` (otherwise `e` would
    --    meet `u ∈ W` AND `Sum.inr k ∉ W`, forcing `e ∈ E_C`!), so `bdSock e ∈ S_W`, read from `r`!
    -- 3. Else (`¬ R.core.boundary e ∧ e ∉ E_C`): `isRInt e` holds, read from `j_R`!
    let posFromRow :
        (∀ s : {s : A.Socket // s ∈ S_W}, A.socketPos s.1) →
        (b : R.core.BoundaryMode) → bdSock b ∈ S_W → R.core.idx b.1 := fun r b hb =>
      match h : R.boundaryEquiv b with
      | .inr mo => hform.elim mo
      | .inl ⟨k, m⟩ =>
        have hk : eForm.symm k ∈ S_W := by simpa [bdSock, h] using hb
        let p_k : Position (A.inModes k) (A.inIdx k) :=
          A.socketPosInEquiv k
            (cast (congrArg A.socketPos (A.socketIn_eq_symm_of_isForm hform k).symm)
              (r ⟨eForm.symm k, hk⟩))
        (R.idxEquiv b).symm (cast (by rw [h, SocketedMap.allIdx_inl]) (p_k m))
    let posFromCol :
        (∀ s : {s : A.Socket // s ∉ S_W}, A.socketPos s.1) →
        (b : R.core.BoundaryMode) → bdSock b ∉ S_W → R.core.idx b.1 := fun c b hb =>
      match h : R.boundaryEquiv b with
      | .inr mo => hform.elim mo
      | .inl ⟨k, m⟩ =>
        have hk : eForm.symm k ∉ S_W := by simpa [bdSock, h] using hb
        let p_k : Position (A.inModes k) (A.inIdx k) :=
          A.socketPosInEquiv k
            (cast (congrArg A.socketPos (A.socketIn_eq_symm_of_isForm hform k).symm)
              (c ⟨eForm.symm k, hk⟩))
        (R.idxEquiv b).symm (cast (by rw [h, SocketedMap.allIdx_inl]) (p_k m))
    -- Define the two factor matrices `M_R` (rows × `E_C`) and `M_C` (`E_C` × cols)!
    let RowType := ∀ s : {s : A.Socket // s ∈ S_W}, A.socketPos s.1
    let ColType := ∀ s : {s : A.Socket // s ∉ S_W}, A.socketPos s.1
    let CutType := Position {e : R.core.E // e ∈ E_C} (fun e => R.core.idx e.1)
    let RIntType := Position {e : R.core.E // isRInt e} (fun e => R.core.idx e.1)
    let CIntType := Position {e : R.core.E // isCInt e} (fun e => R.core.idx e.1)
    let M_R : Matrix RowType CutType F := Matrix.of fun r p =>
      if ∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C) (hbS : bdSock b ∈ S_W),
          p ⟨b.1, hbc⟩ = posFromRow r b hbS then
        ∑ jR : RIntType, ∏ u ∈ W_R.attach, R.core.tensor u.1 fun e =>
          if hEC : e.1 ∈ E_C then p ⟨e.1, hEC⟩
          else if hbd : R.core.boundary e.1 then
            have hbS : bdSock ⟨e.1, hbd⟩ ∈ S_W := by
              by_contra hnot
              apply hEC
              rw [hmem_EC]
              refine ⟨⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩, Or.inr ?_⟩
              cases hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
              | inr mo => exact hform.elim mo
              | inl q =>
                rcases q with ⟨k, mk⟩
                have hk_not : inrD k ∉ W := by
                  have h' : eForm.symm k ∉ S_W := by simpa [bdSock, hbe] using hnot
                  simpa [S_W] using h'
                exact ⟨inrD k, hk_not,
                  hinc_inrD k e.1 ((R.isInputMode_iff k e.1).mpr ⟨hbd, mk, hbe⟩)⟩
            posFromRow r ⟨e.1, hbd⟩ hbS
          else jR ⟨e.1, hbd, hEC, u.1, u.2, e.2⟩
      else 0
    let M_C : Matrix CutType ColType F := Matrix.of fun p c =>
      if ∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C) (hbS : bdSock b ∉ S_W),
          p ⟨b.1, hbc⟩ = posFromCol c b hbS then
        ∑ jC : CIntType, ∏ u ∈ W_C.attach, R.core.tensor u.1 fun e =>
          if hEC : e.1 ∈ E_C then p ⟨e.1, hEC⟩
          else if hbd : R.core.boundary e.1 then
            have hbS : bdSock ⟨e.1, hbd⟩ ∉ S_W := by
              intro hm
              apply hEC
              rw [hmem_EC]
              cases hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
              | inr mo => exact hform.elim mo
              | inl q =>
                rcases q with ⟨k, mk⟩
                have hk_in : inrD k ∈ W := by
                  have h' : eForm.symm k ∈ S_W := by simpa [bdSock, hbe] using hm
                  simpa [S_W] using h'
                exact ⟨⟨inrD k, hk_in,
                    hinc_inrD k e.1 ((R.isInputMode_iff k e.1).mpr ⟨hbd, mk, hbe⟩)⟩,
                  Or.inr ⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩⟩
            posFromCol c ⟨e.1, hbd⟩ hbS
          else
            have hnotR : ¬ ∃ w ∈ W_R, R.core.inc w e.1 := by
              rintro ⟨w, hw, hwi⟩
              apply hEC
              rw [hmem_EC]
              exact ⟨⟨inlD w, (Finset.mem_filter.mp hw).2, hinc_inlD w e.1 hwi⟩,
                Or.inr ⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩⟩
            jC ⟨e.1, hbd, hEC, hnotR⟩
      else 0
    -- Prove `socketCutMatrix A S_W = M_R * M_C`!
    have hfactor : socketCutMatrix A S_W = M_R * M_C := by
      ext r c
      rw [socketCutMatrix_apply, Matrix.mul_apply]
      let fullY : ∀ s : A.Socket, A.socketPos s := fun s =>
        if h : s ∈ S_W then r ⟨s, h⟩ else c ⟨s, h⟩
      let fullX : Position A.AllModes A.allIdx := A.allPosEquivSocketPos.symm fullY
      have hcast_r : ∀ (s₁ s₂ : A.Socket) (hs : s₁ = s₂) (h₁ : s₁ ∈ S_W) (h₂ : s₂ ∈ S_W),
          r ⟨s₁, h₁⟩ = cast (congrArg A.socketPos hs.symm) (r ⟨s₂, h₂⟩) := by
        rintro _ _ rfl _ _; rfl
      have hcast_c : ∀ (s₁ s₂ : A.Socket) (hs : s₁ = s₂) (h₁ : s₁ ∉ S_W) (h₂ : s₂ ∉ S_W),
          c ⟨s₁, h₁⟩ = cast (congrArg A.socketPos hs.symm) (c ⟨s₂, h₂⟩) := by
        rintro _ _ rfl _ _; rfl
      have hfull_bd : ∀ b : R.core.BoundaryMode,
          (R.idxEquiv b).symm (fullX (R.boundaryEquiv b)) =
            if hbS : bdSock b ∈ S_W then posFromRow r b hbS else posFromCol c b hbS := by
        intro b
        have hform_inl : ∃ (k : Fin A.arity) (mk : A.inModes k),
            R.boundaryEquiv b = .inl ⟨k, mk⟩ := by
          cases h : R.boundaryEquiv b with
          | inl p => exact ⟨p.1, p.2, rfl⟩
          | inr mo => exact hform.elim mo
        rcases hform_inl with ⟨k, mk, hbe⟩
        have hcast_eq : ∀ (x : A.AllModes) (hx : x = .inl ⟨k, mk⟩),
            fullX x = cast (by rw [hx, SocketedMap.allIdx_inl])
              (A.socketPosInEquiv k (fullY (A.socketIn k)) mk) := by
          rintro _ rfl
          exact A.allPosEquivSocketPos_symm_inl_of_isForm hform fullY k mk
        by_cases hbS : bdSock b ∈ S_W
        · rw [dite_eq_left hbS]
          dsimp only [posFromRow]
          split
          next mo heq => rw [hbe] at heq; cases heq
          next k' m' heq =>
            have hpair : (⟨k', m'⟩ : Σ j, A.inModes j) = ⟨k, mk⟩ :=
              Sum.inl.inj (heq.symm.trans hbe)
            cases hpair
            congr 1
            rw [hcast_eq (R.boundaryEquiv b) hbe]
            congr 1
            have hk : eForm.symm k ∈ S_W := by simpa [bdSock, hbe] using hbS
            have hs_eq : A.socketIn k = eForm.symm k := A.socketIn_eq_symm_of_isForm hform k
            have hkin : A.socketIn k ∈ S_W := hs_eq ▸ hk
            have hval : fullY (A.socketIn k) =
                cast (congrArg A.socketPos hs_eq.symm) (r ⟨eForm.symm k, hk⟩) := by
              dsimp only [fullY]
              rw [dite_eq_left hkin]
              exact hcast_r (A.socketIn k) (eForm.symm k) hs_eq hkin hk
            rw [hval]
        · rw [dite_eq_right hbS]
          dsimp only [posFromCol]
          split
          next mo heq => rw [hbe] at heq; cases heq
          next k' m' heq =>
            have hpair : (⟨k', m'⟩ : Σ j, A.inModes j) = ⟨k, mk⟩ :=
              Sum.inl.inj (heq.symm.trans hbe)
            cases hpair
            congr 1
            rw [hcast_eq (R.boundaryEquiv b) hbe]
            congr 1
            have hk : eForm.symm k ∉ S_W := by simpa [bdSock, hbe] using hbS
            have hs_eq : A.socketIn k = eForm.symm k := A.socketIn_eq_symm_of_isForm hform k
            have hkin : A.socketIn k ∉ S_W := hs_eq ▸ hk
            have hval : fullY (A.socketIn k) =
                cast (congrArg A.socketPos hs_eq.symm) (c ⟨eForm.symm k, hk⟩) := by
              dsimp only [fullY]
              rw [dite_eq_right hkin]
              exact hcast_c (A.socketIn k) (eForm.symm k) hs_eq hkin hk
            rw [hval]
      rw [A.coarseTensor_eq_hatTensor]
      have hfull_eq : (A.allPosEquivSocketPos.symm fun s =>
          @dite (A.socketPos s) (s ∈ S_W) (Classical.propDecidable (s ∈ S_W))
            (fun h => r ⟨s, h⟩) (fun h => c ⟨s, h⟩)) = fullX := by
        congr 1; funext s; dsimp only [fullY]
        by_cases h : s ∈ S_W
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h]
      refine Eq.trans (congrArg A.hatTensor hfull_eq) ?_
      refine Eq.trans (R.value_eq fullX).symm ?_
      refine Eq.trans (R.core.value_eq_sum_prod _) ?_
      let ECIntType := Position {e : R.core.E // ¬ R.core.boundary e ∧ e ∈ E_C}
        (fun e => R.core.idx e.1)
      let pinCut : ECIntType → CutType := fun pInt e =>
        if hbd : R.core.boundary e.1 then
          (R.idxEquiv ⟨e.1, hbd⟩).symm (fullX (R.boundaryEquiv ⟨e.1, hbd⟩))
        else pInt ⟨e.1, hbd, e.2⟩
      have hcond_iff : ∀ p : CutType,
          ((∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C) (hbS : bdSock b ∈ S_W),
              p ⟨b.1, hbc⟩ = posFromRow r b hbS) ∧
           (∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C) (hbS : bdSock b ∉ S_W),
              p ⟨b.1, hbc⟩ = posFromCol c b hbS)) ↔
          ∃ pInt : ECIntType, p = pinCut pInt := by
        intro p
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun e => p ⟨e.1, e.2.2⟩, funext fun e => ?_⟩
          dsimp only [pinCut]
          split_ifs with hbd
          · rw [hfull_bd ⟨e.1, hbd⟩]
            split_ifs with hbS
            · exact h1 ⟨e.1, hbd⟩ e.2 hbS
            · exact h2 ⟨e.1, hbd⟩ e.2 hbS
          · rfl
        · rintro ⟨pInt, rfl⟩
          refine ⟨fun b hbc hbS => ?_, fun b hbc hbS => ?_⟩
          · dsimp only [pinCut]; rw [dite_eq_left b.2, hfull_bd b, dite_eq_left hbS]
          · dsimp only [pinCut]; rw [dite_eq_left b.2, hfull_bd b, dite_eq_right hbS]
      have hpin_inj : Function.Injective pinCut := by
        intro p₁ p₂ h
        funext e
        have he := congrFun h ⟨e.1, e.2.2⟩
        dsimp only [pinCut] at he
        rwa [dite_eq_right e.2.1, dite_eq_right e.2.1] at he
      have hsum_cut :
          ∑ p : CutType, M_R r p * M_C p c =
            ∑ pInt : ECIntType,
              (∑ jR : RIntType, ∏ u ∈ W_R.attach, R.core.tensor u.1 fun e =>
                if hEC : e.1 ∈ E_C then pinCut pInt ⟨e.1, hEC⟩
                else if hbd : R.core.boundary e.1 then
                  (R.idxEquiv ⟨e.1, hbd⟩).symm (fullX (R.boundaryEquiv ⟨e.1, hbd⟩))
                else jR ⟨e.1, hbd, hEC, u.1, u.2, e.2⟩) *
              (∑ jC : CIntType, ∏ u ∈ W_C.attach, R.core.tensor u.1 fun e =>
                if hEC : e.1 ∈ E_C then pinCut pInt ⟨e.1, hEC⟩
                else if hbd : R.core.boundary e.1 then
                  (R.idxEquiv ⟨e.1, hbd⟩).symm (fullX (R.boundaryEquiv ⟨e.1, hbd⟩))
                else jC ⟨e.1, hbd, hEC, by
                  rintro ⟨w, hw, hwi⟩; apply hEC
                  rw [hmem_EC]
                  exact ⟨⟨inlD w, (Finset.mem_filter.mp hw).2, hinc_inlD w e.1 hwi⟩,
                    Or.inr ⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩⟩⟩) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pinCut))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hpin_inj h)]
          refine Finset.sum_congr rfl fun pInt _ => ?_
          have hcond := (hcond_iff (pinCut pInt)).mpr ⟨pInt, rfl⟩
          dsimp only [M_R, M_C, Matrix.of_apply]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond.1),
            ite_eq_left_of_eq_true _ _ (eq_true hcond.2)]
          congr 1
          · refine Finset.sum_congr rfl fun jR _ => Finset.prod_congr rfl fun u _ => ?_
            congr 1; funext e
            by_cases hEC : e.1 ∈ E_C
            · simp only [hEC, ↓reduceDIte]
            · simp only [hEC, ↓reduceDIte]
              by_cases hbd : R.core.boundary e.1
              · simp only [hbd, ↓reduceDIte]
                have hbS : bdSock ⟨e.1, hbd⟩ ∈ S_W := by
                  by_contra hnot
                  apply hEC
                  rw [hmem_EC]
                  refine ⟨⟨inlD u.1, (Finset.mem_filter.mp u.2).2,
                    hinc_inlD u.1 e.1 e.2⟩, Or.inr ?_⟩
                  cases hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
                  | inr mo => exact hform.elim mo
                  | inl q =>
                    rcases q with ⟨k, mk⟩
                    have hk_not : inrD k ∉ W := by
                      have h' : eForm.symm k ∉ S_W := by simpa [bdSock, hbe] using hnot
                      simpa [S_W] using h'
                    exact ⟨inrD k, hk_not,
                  hinc_inrD k e.1 ((R.isInputMode_iff k e.1).mpr ⟨hbd, mk, hbe⟩)⟩
                rw [hfull_bd ⟨e.1, hbd⟩, dite_eq_left hbS]
              · simp only [hbd, ↓reduceDIte]
          · refine Finset.sum_congr rfl fun jC _ => Finset.prod_congr rfl fun u _ => ?_
            congr 1; funext e
            by_cases hEC : e.1 ∈ E_C
            · simp only [hEC, ↓reduceDIte]
            · simp only [hEC, ↓reduceDIte]
              by_cases hbd : R.core.boundary e.1
              · simp only [hbd, ↓reduceDIte]
                have hbS : bdSock ⟨e.1, hbd⟩ ∉ S_W := by
                  intro hm
                  apply hEC
                  rw [hmem_EC]
                  cases hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
                  | inr mo => exact hform.elim mo
                  | inl q =>
                    rcases q with ⟨k, mk⟩
                    have hk_in : inrD k ∈ W := by
                      have h' : eForm.symm k ∈ S_W := by simpa [bdSock, hbe] using hm
                      simpa [S_W] using h'
                    exact ⟨⟨inrD k, hk_in,
                    hinc_inrD k e.1 ((R.isInputMode_iff k e.1).mpr ⟨hbd, mk, hbe⟩)⟩,
                      Or.inr ⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩⟩
                rw [hfull_bd ⟨e.1, hbd⟩, dite_eq_right hbS]
              · simp only [hbd, ↓reduceDIte]
        · intro p _ hp
          have hnot : ¬ ((∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C)
                (hbS : bdSock b ∈ S_W), p ⟨b.1, hbc⟩ = posFromRow r b hbS) ∧
               (∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C)
                (hbS : bdSock b ∉ S_W), p ⟨b.1, hbc⟩ = posFromCol c b hbS)) := by
            intro hc
            obtain ⟨pInt, rfl⟩ := (hcond_iff p).mp hc
            exact hp (Finset.mem_image_of_mem pinCut (Finset.mem_univ pInt))
          dsimp only [M_R, M_C, Matrix.of_apply]
          by_cases h1 : ∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C)
              (hbS : bdSock b ∈ S_W), p ⟨b.1, hbc⟩ = posFromRow r b hbS
          · have h2 : ¬ ∀ (b : R.core.BoundaryMode) (hbc : b.1 ∈ E_C)
                (hbS : bdSock b ∉ S_W), p ⟨b.1, hbc⟩ = posFromCol c b hbS :=
              fun h2 => hnot ⟨h1, h2⟩
            simp only [h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, zero_mul]
      refine Eq.trans ?_ hsum_cut.symm
      let intEq : (ECIntType × RIntType × CIntType) ≃
          Position R.core.InternalMode (fun e => R.core.idx e.1) :=
        { toFun := fun ⟨pInt, jR, jC⟩ e =>
            if hEC : e.1 ∈ E_C then pInt ⟨e.1, e.2, hEC⟩
            else if hR : ∃ u ∈ W_R, R.core.inc u e.1 then jR ⟨e.1, e.2, hEC, hR⟩
            else jC ⟨e.1, e.2, hEC, hR⟩
          invFun := fun j =>
            (fun e => j ⟨e.1, e.2.1⟩, fun e => j ⟨e.1, e.2.1⟩, fun e => j ⟨e.1, e.2.1⟩)
          left_inv := fun ⟨pInt, jR, jC⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext e; simp [e.2.2]
            · funext e; simp [e.2.2.1, e.2.2.2]
            · funext e; simp [e.2.2.1, e.2.2.2]
          right_inv := fun j => by
            funext e; dsimp only; split_ifs <;> rfl }
      rw [← Fintype.sum_equiv intEq _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun pInt _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun jR _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jC _ => ?_
      have hdisjW : Disjoint W_R W_C :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunionW : W_R ∪ W_C = Finset.univ := by
        ext u; simp [W_R, W_C, em]
      conv_lhs => rw [← hunionW, Finset.prod_union hdisjW]
      congr 1
      · rw [← Finset.prod_attach W_R]
        refine Finset.prod_congr rfl fun u _ => ?_
        congr 1; funext e
        by_cases hbd : R.core.boundary e.1
        · rw [R.core.combinePos_of_boundary _ _ hbd]
          by_cases hEC : e.1 ∈ E_C <;> simp [hEC, hbd, pinCut]
        · rw [R.core.combinePos_of_not_boundary _ _ hbd]
          by_cases hEC : e.1 ∈ E_C
          · simp [hEC, hbd, pinCut, intEq]
          · have hR : ∃ w ∈ W_R, R.core.inc w e.1 := ⟨u.1, u.2, e.2⟩
            simp [hEC, hbd, hR, intEq]
      · rw [← Finset.prod_attach W_C]
        refine Finset.prod_congr rfl fun u _ => ?_
        congr 1; funext e
        by_cases hbd : R.core.boundary e.1
        · rw [R.core.combinePos_of_boundary _ _ hbd]
          by_cases hEC : e.1 ∈ E_C <;> simp [hEC, hbd, pinCut]
        · rw [R.core.combinePos_of_not_boundary _ _ hbd]
          by_cases hEC : e.1 ∈ E_C
          · simp [hEC, hbd, pinCut, intEq]
          · have hnotR : ¬ ∃ w ∈ W_R, R.core.inc w e.1 := by
              rintro ⟨w, hw, hwi⟩
              apply hEC
              rw [hmem_EC]
              exact ⟨⟨inlD w, (Finset.mem_filter.mp hw).2, hinc_inlD w e.1 hwi⟩,
                Or.inr ⟨inlD u.1, (Finset.mem_filter.mp u.2).2, hinc_inlD u.1 e.1 e.2⟩⟩
            simp [hEC, hbd, hnotR, intEq]
    rw [socketCutRank_eq_rank]
    have hrank_le : (socketCutMatrix A S_W).rank ≤ D.subVolume W := by
      rw [hfactor]
      calc (M_R * M_C).rank
          ≤ M_R.rank := Matrix.rank_mul_le_left M_R M_C
        _ ≤ Fintype.card CutType := Matrix.rank_le_card_width M_R
        _ = D.subVolume W := by
            rw [D.subVolume_eq_prod]
            dsimp only [CutType]
            rw [Fintype.card_pi]
            change (∏ e : {e : R.core.E // e ∈ E_C}, Fintype.card (R.core.idx e.1)) =
              ∏ e ∈ E_C, Fintype.card (R.core.idx e)
            exact Finset.prod_coe_sort E_C (fun e : R.core.E => Fintype.card (R.core.idx e))
    convert hrank_le
  -- Step 3: Apply `hrestrict` to `t`, map leaves from `Fin A.arity` to `A.Socket`, and conclude!
  have hres := hrestrict t ht.1
  cases hrt : restrictRightBinTree t with
  | none =>
    rw [hrt] at hres
    have hmem : inrD ⟨0, A.arity_pos⟩ ∈ t.leafSet := by rw [ht.2]; trivial
    exact False.elim (hres ⟨0, A.arity_pos⟩ hmem)
  | some ts =>
    rw [hrt] at hres
    let tsSock : BinTree A.Socket := binTreeSubst (fun k => .leaf (eForm.symm k)) ts
    have hpart_ts : IsTreePartition ts Set.univ := by
      have hset : {k : Fin A.arity | inrD k ∈ t.leafSet} = Set.univ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [ht.2]; trivial
      simpa [hset] using hres.1
    have hleafSet_subst : ∀ q : BinTree (Fin A.arity),
        (binTreeSubst (fun k => .leaf (eForm.symm k)) q).leafSet = eForm.symm '' q.leafSet := by
      intro q
      induction q with
      | leaf k => simp [binTreeSubst_leaf, BinTree.leafSet_leaf]
      | node l r ihl ihr =>
        simp [binTreeSubst_node, BinTree.leafSet_node, ihl, ihr, Set.image_union]
    have hpart_sock : IsTreePartition tsSock Set.univ := by
      refine ⟨?_, ?_⟩
      · have hnd : ∀ q : BinTree (Fin A.arity), (treeLeaves q).Nodup →
            (treeLeaves (binTreeSubst (fun k => .leaf (eForm.symm k)) q)).Nodup := by
          intro q
          induction q with
          | leaf k => intro _; simp [binTreeSubst_leaf]
          | node l r ihl ihr =>
            intro hnd'
            rw [treeLeaves_node, List.nodup_append] at hnd'
            rw [binTreeSubst_node, treeLeaves_node, List.nodup_append]
            refine ⟨ihl hnd'.1, ihr hnd'.2.1, fun a ha b hb heq => ?_⟩
            subst heq
            have ha' : a ∈ eForm.symm '' l.leafSet :=
              (hleafSet_subst l) ▸ (mem_treeLeaves_iff_mem_leafSet _ a).mp ha
            have hb' : a ∈ eForm.symm '' r.leafSet :=
              (hleafSet_subst r) ▸ (mem_treeLeaves_iff_mem_leafSet _ a).mp hb
            rcases ha' with ⟨k₁, hk₁, rfl⟩
            rcases hb' with ⟨k₂, hk₂, hk12⟩
            exact hnd'.2.2 k₁ ((mem_treeLeaves_iff_mem_leafSet l k₁).mpr hk₁)
              k₂ ((mem_treeLeaves_iff_mem_leafSet r k₂).mpr hk₂) (eForm.symm.injective hk12).symm
        exact hnd ts hpart_ts.1
      · rw [hleafSet_subst, hpart_ts.2, Set.image_univ, Equiv.range_eq_univ]
    have hsub_sock : ∀ S, tsSock.IsSubtreeSet S →
        ∃ S₀, ts.IsSubtreeSet S₀ ∧ S = eForm.symm '' S₀ := by
      have hgen : ∀ q : BinTree (Fin A.arity), ∀ S,
          (binTreeSubst (fun k => .leaf (eForm.symm k)) q).IsSubtreeSet S →
            ∃ S₀, q.IsSubtreeSet S₀ ∧ S = eForm.symm '' S₀ := by
        intro q
        induction q with
        | leaf k =>
          intro S hS
          rw [binTreeSubst_leaf] at hS
          cases hS with
          | here _ => exact ⟨(BinTree.leaf k).leafSet, .here _, by simp [BinTree.leafSet_leaf]⟩
        | node l r ihl ihr =>
          intro S hS
          rw [binTreeSubst_node] at hS
          cases hS with
          | here _ => exact ⟨(BinTree.node l r).leafSet, .here _, by
              rw [← binTreeSubst_node, hleafSet_subst]⟩
          | left hSl =>
            obtain ⟨S₀, hS₀, rfl⟩ := ihl S hSl
            exact ⟨S₀, .left hS₀, rfl⟩
          | right hSr =>
            obtain ⟨S₀, hS₀, rfl⟩ := ihr S hSr
            exact ⟨S₀, .right hS₀, rfl⟩
      exact hgen ts
    rw [← hRcost]
    change socketWidth A ≤ D.netCost
    rw [← htcost]
    refine socketWidth_le_of_binTree A hpart_sock fun S hS hSne => ?_
    obtain ⟨S₀, hS₀, rfl⟩ := hsub_sock S hS
    rcases hres.2 S₀ hS₀ with hSu | ⟨W, hWset, hWvol⟩
    · exfalso
      apply hSne
      rw [hSu]
      have : {k : Fin A.arity | inrD k ∈ t.leafSet} = Set.univ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [ht.2]; trivial
      rw [this, Set.image_univ, Equiv.range_eq_univ]
    · have hEqS : eForm.symm '' S₀ = {s : A.Socket | inrD (eForm s) ∈ W} := by
        rw [hWset]
        ext s
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk,
          fun hs => ⟨eForm s, hs, eForm.symm_apply_apply s⟩⟩
      rw [hEqS]
      exact (hrank_le_subVolume W).trans hWvol

/-- **Theorem 1.4**: For every socketed multilinear map `A`, `w(A) ≤ c(A)` (§6). -/
theorem socketWidth_le_mapCost {F : Type*} [Field F] (A : SocketedMap.{u} F) :
    socketWidth A ≤ mapCost A := by
  calc socketWidth A
      = socketWidth A.toForm := (socketWidth_toForm_eq A).symm
    _ ≤ mapCost A.toForm := socketWidth_le_mapCost_of_isForm A.toForm A.isForm_toForm
    _ ≤ mapCost A := mapCost_toForm_le A

end Papers.toc_v018a016
