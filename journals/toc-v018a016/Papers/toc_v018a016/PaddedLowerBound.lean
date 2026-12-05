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

public import Papers.toc_v018a016.SocketWidthLowerBound

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Socket-Width Lower Bound for Zero-Padded / Reshaped Realizations

This module proves `socketWidth_le_padded_cost`: any zero-padded or reshaped realization
`P : PaddedRealization A` of a socketed multilinear map `A` still satisfies
`socketWidth A ≤ P.real.cost`, showing that the socket-width lower bound of Theorem 1.4
(Per Austrin, Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps*,
Theory of Computing, 2022, doi:10.4086/toc.2022.v018a016) cannot be circumvented by padding
or reshaping socket modes.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open Cslib.Circuits.Frontier.Carving
open scoped HyperTensorNetwork SocketedMap

/-- Restrict a binary partition tree on `β` along an embedding `emb : α ↪ β`. -/
private noncomputable def restrictEmbTree {α β : Type*} (emb : α ↪ β) :
    BinTree β → Option (BinTree α)
  | .leaf s => by
      classical
      exact if h : ∃ a : α, emb a = s then some (.leaf h.choose) else none
  | .node l r => treeJoinOpt (restrictEmbTree emb l) (restrictEmbTree emb r)

/-- **Padded-realization lower bound**: Even zero-padded/reshaped realizations
`P : PaddedRealization A` satisfy `socketWidth A ≤ P.real.cost`. -/
theorem socketWidth_le_padded_cost {F : Type*} [Field F] {A : SocketedMap.{u} F}
    (P : PaddedRealization A) :
    socketWidth A ≤ P.real.cost := by
  classical
  have hPcost_pos : 1 ≤ P.real.cost := by
    let D := P.real.attach 0
    let inlD : P.real.core.V → D.V := Sum.inl
    let inrD : Fin P.padded.arity → D.V := Sum.inr
    have hge2 : 2 ≤ Fintype.card D.V := by
      let m₀ : P.padded.inModes ⟨0, P.padded.arity_pos⟩ :=
        Classical.choice (P.padded.nonemptyInModes ⟨0, P.padded.arity_pos⟩)
      let b₀ := P.real.boundaryEquiv.symm (.inl ⟨⟨0, P.padded.arity_pos⟩, m₀⟩)
      obtain ⟨u, _⟩ := P.real.core.nondeg b₀.1
      have hne : inlD u ≠ inrD ⟨0, P.padded.arity_pos⟩ := Sum.inl_ne_inr
      exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_univ _)
    have : Nonempty D.V := ⟨inrD ⟨0, P.padded.arity_pos⟩⟩
    obtain ⟨E, hE⟩ := D.exists_minCost_execution
    change 1 ≤ D.netCost; rw [← hE]
    cases E with
    | done hcard _ => omega
    | step W _ _ _ =>
      rw [HyperTensorNetwork.Execution.cost_step]
      exact le_trans (Nat.succ_le_of_lt (D.contractCost_pos W)) (le_max_left _ _)
  have : Nonempty P.padded.Socket := ⟨P.padded.socketIn ⟨0, P.padded.arity_pos⟩⟩
  obtain ⟨n, T_pad, hT_pad⟩ := exists_minWidth_socketTree P.padded
  obtain ⟨t_pad, hp_pad, ht_pad⟩ :=
    exists_treePartition_of_socketTree T_pad
  have hpad_le : socketTreeWidth P.padded T_pad ≤ P.real.cost :=
    hT_pad.le.trans ((socketWidth_le_mapCost P.padded).trans (mapCost_le_of_realization P.real))
  have hrank_of_compat : ∀ (S_A : Set A.Socket) (S_pad : Set P.padded.Socket),
      (∀ k : Fin A.arity,
        A.socketIn k ∈ S_A ↔ P.padded.socketIn (k.cast P.arity_eq.symm) ∈ S_pad) →
      (∀ (hA : ¬ IsEmpty A.outModes) (hP : ¬ IsEmpty P.padded.outModes),
        A.socketOut hA ∈ S_A ↔ P.padded.socketOut hP ∈ S_pad) →
      socketCutRank A S_A ≤ socketCutRank P.padded S_pad := by
    intro S_A S_pad hIn hOut
    let defaultOut : Position P.padded.outModes P.padded.outIdx :=
      P.outEmbed (Classical.arbitrary _)
    let rMap : (∀ s : {s : A.Socket // s ∈ S_A}, A.socketPos s.1) →
        (∀ s : {s : P.padded.Socket // s ∈ S_pad}, P.padded.socketPos s.1) := fun r s =>
      if hP : IsEmpty P.padded.outModes then
        let k_p : Fin P.padded.arity := P.padded.socketEquivOfIsForm hP s.1
        let k : Fin A.arity := k_p.cast P.arity_eq
        have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
        have hs_eq : s.1 = P.padded.socketIn (k.cast P.arity_eq.symm) := by
          rw [hkp]; exact (P.padded.socketIn_socketEquivOfIsForm hP s.1).symm
        have hsA : A.socketIn k ∈ S_A := (hIn k).mpr (hs_eq ▸ s.2)
        cast (congrArg P.padded.socketPos hs_eq.symm)
          ((P.padded.socketPosInEquiv (k.cast P.arity_eq.symm)).symm
            (P.inEmbed k (A.socketPosInEquiv k (r ⟨A.socketIn k, hsA⟩))))
      else
        match hopt : P.padded.socketEquivOfNotIsForm hP s.1 with
        | some k_p =>
          let k : Fin A.arity := k_p.cast P.arity_eq
          have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
          have hs_eq : s.1 = P.padded.socketIn (k.cast P.arity_eq.symm) := by
            rw [hkp]; exact (P.padded.socketIn_of_socketEquivOfNotIsForm hP hopt).symm
          have hsA : A.socketIn k ∈ S_A := (hIn k).mpr (hs_eq ▸ s.2)
          cast (congrArg P.padded.socketPos hs_eq.symm)
            ((P.padded.socketPosInEquiv (k.cast P.arity_eq.symm)).symm
              (P.inEmbed k (A.socketPosInEquiv k (r ⟨A.socketIn k, hsA⟩))))
        | none =>
          have hs_eq : s.1 = P.padded.socketOut hP :=
            (P.padded.socketOut_of_socketEquivOfNotIsForm hP hopt).symm
          if hA : IsEmpty A.outModes then
            cast (congrArg P.padded.socketPos hs_eq.symm)
              ((P.padded.socketPosOutEquiv hP).symm defaultOut)
          else
            have hsA : A.socketOut hA ∈ S_A := (hOut hA hP).mpr (hs_eq ▸ s.2)
            cast (congrArg P.padded.socketPos hs_eq.symm)
              ((P.padded.socketPosOutEquiv hP).symm
                (P.outEmbed (A.socketPosOutEquiv hA (r ⟨A.socketOut hA, hsA⟩))))
    let cMap : (∀ s : {s : A.Socket // s ∉ S_A}, A.socketPos s.1) →
        (∀ s : {s : P.padded.Socket // s ∉ S_pad}, P.padded.socketPos s.1) := fun c s =>
      if hP : IsEmpty P.padded.outModes then
        let k_p : Fin P.padded.arity := P.padded.socketEquivOfIsForm hP s.1
        let k : Fin A.arity := k_p.cast P.arity_eq
        have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
        have hs_eq : s.1 = P.padded.socketIn (k.cast P.arity_eq.symm) := by
          rw [hkp]; exact (P.padded.socketIn_socketEquivOfIsForm hP s.1).symm
        have hsA : A.socketIn k ∉ S_A := fun hm => s.2 (hs_eq ▸ (hIn k).mp hm)
        cast (congrArg P.padded.socketPos hs_eq.symm)
          ((P.padded.socketPosInEquiv (k.cast P.arity_eq.symm)).symm
            (P.inEmbed k (A.socketPosInEquiv k (c ⟨A.socketIn k, hsA⟩))))
      else
        match hopt : P.padded.socketEquivOfNotIsForm hP s.1 with
        | some k_p =>
          let k : Fin A.arity := k_p.cast P.arity_eq
          have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
          have hs_eq : s.1 = P.padded.socketIn (k.cast P.arity_eq.symm) := by
            rw [hkp]; exact (P.padded.socketIn_of_socketEquivOfNotIsForm hP hopt).symm
          have hsA : A.socketIn k ∉ S_A := fun hm => s.2 (hs_eq ▸ (hIn k).mp hm)
          cast (congrArg P.padded.socketPos hs_eq.symm)
            ((P.padded.socketPosInEquiv (k.cast P.arity_eq.symm)).symm
              (P.inEmbed k (A.socketPosInEquiv k (c ⟨A.socketIn k, hsA⟩))))
        | none =>
          have hs_eq : s.1 = P.padded.socketOut hP :=
            (P.padded.socketOut_of_socketEquivOfNotIsForm hP hopt).symm
          if hA : IsEmpty A.outModes then
            cast (congrArg P.padded.socketPos hs_eq.symm)
              ((P.padded.socketPosOutEquiv hP).symm defaultOut)
          else
            have hsA : A.socketOut hA ∉ S_A := fun hm => s.2 (hs_eq ▸ (hOut hA hP).mp hm)
            cast (congrArg P.padded.socketPos hs_eq.symm)
              ((P.padded.socketPosOutEquiv hP).symm
                (P.outEmbed (A.socketPosOutEquiv hA (c ⟨A.socketOut hA, hsA⟩))))
    have hmat : socketCutMatrix A S_A = (socketCutMatrix P.padded S_pad).submatrix rMap cMap := by
      ext r c
      rw [Matrix.submatrix_apply, socketCutMatrix_apply, socketCutMatrix_apply]
      let j : ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k) := fun k =>
        A.socketPosInEquiv k
          (if h : A.socketIn k ∈ S_A then r ⟨A.socketIn k, h⟩ else c ⟨A.socketIn k, h⟩)
      let j' : Position A.outModes A.outIdx :=
        if hA : IsEmpty A.outModes then fun m => hA.elim m
        else A.socketPosOutEquiv hA
          (if h : A.socketOut hA ∈ S_A then r ⟨A.socketOut hA, h⟩ else c ⟨A.socketOut hA, h⟩)
      have hLHS : A.coarseTensor (fun s => if h : s ∈ S_A then r ⟨s, h⟩ else c ⟨s, h⟩) =
          A.hatTensor (A.combinePos j j') := by
        by_cases hA : IsEmpty A.outModes
        · rw [A.coarseTensor_eq_hatTensor_combinePos_of_isForm hA]
          congr 1; funext m; cases m with | inl _ => rfl | inr mo => exact hA.elim mo
        · rw [A.coarseTensor_eq_hatTensor_combinePos_of_not_isForm hA]
          congr 1; funext m; cases m with | inl _ => rfl | inr mo => simp [j', hA]
      rw [hLHS, ← P.hatTensor_eq j j']
      have heval_in_j : ∀ (k_p y z : Fin P.padded.arity) (hy : y = k_p) (hz : z = k_p)
          (hs_eq : P.padded.socketIn k_p = P.padded.socketIn y)
          (v : Position (P.padded.inModes y) (P.padded.inIdx y))
          (v₀ : Position (P.padded.inModes z) (P.padded.inIdx z))
          (hv : HEq v v₀)
          (hT : Position (P.padded.inModes z) (P.padded.inIdx z) =
            Position (P.padded.inModes k_p) (P.padded.inIdx k_p))
          (mk : P.padded.inModes k_p),
          (P.padded.socketPosInEquiv k_p
            (cast (congrArg P.padded.socketPos hs_eq.symm)
              ((P.padded.socketPosInEquiv y).symm v))) mk =
          (cast hT v₀) mk := by
        rintro k_p _ _ rfl rfl hs_eq v v₀ hv hT mk
        cases hv
        simp
      by_cases hP : IsEmpty P.padded.outModes
      · rw [P.padded.coarseTensor_eq_hatTensor_combinePos_of_isForm hP]
        congr 1; funext m
        cases m with
        | inr mo => exact hP.elim mo
        | inl q =>
          rcases q with ⟨k_p, mk⟩
          let k : Fin A.arity := k_p.cast P.arity_eq
          have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
          by_cases hk : P.padded.socketIn k_p ∈ S_pad
          · have hsA : A.socketIn k ∈ S_A := (hIn k).mpr (hkp.symm ▸ hk)
            simp only [SocketedMap.combinePos_inl, dite_eq_left hk, rMap, dite_eq_left hP]
            have heq := P.padded.socketEquivOfIsForm_socketIn hP k_p
            have hy : ((P.padded.socketEquivOfIsForm hP (P.padded.socketIn k_p)).cast
                P.arity_eq).cast P.arity_eq.symm = k_p := by rw [heq]; exact hkp
            refine (heval_in_j k_p _ _ hy hkp (congrArg P.padded.socketIn hy.symm) _ _ ?_ _ mk).symm
            have hheq_r : ∀ (x : Fin P.padded.arity) (hx : x = k_p)
                (hxA : A.socketIn (x.cast P.arity_eq) ∈ S_A),
                HEq (P.inEmbed (x.cast P.arity_eq)
                      (A.socketPosInEquiv (x.cast P.arity_eq)
                        (r ⟨A.socketIn (x.cast P.arity_eq), hxA⟩)))
                    (P.inEmbed k (j k)) := by
              rintro _ rfl hxA; dsimp only [k, j]; rw [dite_eq_left hxA]
            exact hheq_r _ heq _
          · have hsA : A.socketIn k ∉ S_A := fun hm => hk (hkp ▸ (hIn k).mp hm)
            simp only [SocketedMap.combinePos_inl, dite_eq_right hk, cMap, dite_eq_left hP]
            have heq := P.padded.socketEquivOfIsForm_socketIn hP k_p
            have hy : ((P.padded.socketEquivOfIsForm hP (P.padded.socketIn k_p)).cast
                P.arity_eq).cast P.arity_eq.symm = k_p := by rw [heq]; exact hkp
            refine (heval_in_j k_p _ _ hy hkp (congrArg P.padded.socketIn hy.symm) _ _ ?_ _ mk).symm
            have hheq_c : ∀ (x : Fin P.padded.arity) (hx : x = k_p)
                (hxA : A.socketIn (x.cast P.arity_eq) ∉ S_A),
                HEq (P.inEmbed (x.cast P.arity_eq)
                      (A.socketPosInEquiv (x.cast P.arity_eq)
                        (c ⟨A.socketIn (x.cast P.arity_eq), hxA⟩)))
                    (P.inEmbed k (j k)) := by
              rintro _ rfl hxA; dsimp only [k, j]; rw [dite_eq_right hxA]
            exact hheq_c _ heq _
      · rw [P.padded.coarseTensor_eq_hatTensor_combinePos_of_not_isForm hP]
        congr 1; funext m
        cases m with
        | inl q =>
          rcases q with ⟨k_p, mk⟩
          let k : Fin A.arity := k_p.cast P.arity_eq
          have hkp : k.cast P.arity_eq.symm = k_p := by ext; rfl
          by_cases hk : P.padded.socketIn k_p ∈ S_pad
          · have hsA : A.socketIn k ∈ S_A := (hIn k).mpr (hkp.symm ▸ hk)
            simp only [SocketedMap.combinePos_inl, dite_eq_left hk, rMap, dite_eq_right hP]
            have heq := P.padded.socketEquivOfNotIsForm_socketIn hP k_p
            split
            next k_p' hopt =>
              have hkk : k_p' = k_p := Option.some.inj (hopt.symm.trans heq)
              subst k_p'
              refine (heval_in_j k_p _ _ hkp hkp (congrArg P.padded.socketIn hkp.symm)
                _ _ ?_ _ mk).symm
              dsimp only [k] at hsA
              exact heq_of_eq (congrArg (P.inEmbed k) (by
                simp only [j]; rw [dite_eq_left hsA]))
            next hopt => rw [heq] at hopt; cases hopt
          · have hsA : A.socketIn k ∉ S_A := fun hm => hk (hkp ▸ (hIn k).mp hm)
            simp only [SocketedMap.combinePos_inl, dite_eq_right hk, cMap, dite_eq_right hP]
            have heq := P.padded.socketEquivOfNotIsForm_socketIn hP k_p
            split
            next k_p' hopt =>
              have hkk : k_p' = k_p := Option.some.inj (hopt.symm.trans heq)
              subst k_p'
              refine (heval_in_j k_p _ _ hkp hkp (congrArg P.padded.socketIn hkp.symm)
                _ _ ?_ _ mk).symm
              dsimp only [k] at hsA
              exact heq_of_eq (congrArg (P.inEmbed k) (by
                simp only [j]; rw [dite_eq_right hsA]))
            next hopt => rw [heq] at hopt; cases hopt
        | inr mo =>
          by_cases hout : P.padded.socketOut hP ∈ S_pad
          · simp only [SocketedMap.combinePos_inr, dite_eq_left hout, rMap, hP, ↓reduceDIte]
            have heq := P.padded.socketEquivOfNotIsForm_socketOut hP
            split
            next k_p' hopt => rw [heq] at hopt; cases hopt
            next hopt =>
              by_cases hA : IsEmpty A.outModes
              · simp only [hA, ↓reduceDIte, defaultOut, j']
                have huniq : Subsingleton (Position A.outModes A.outIdx) :=
                  ⟨fun x y => funext fun a => hA.elim a⟩
                rw [Subsingleton.elim (Classical.arbitrary _) (fun a => hA.elim a)]
                simp
              · have hsA : A.socketOut hA ∈ S_A := (hOut hA hP).mpr hout
                simp [hA, hsA, j']
          · simp only [SocketedMap.combinePos_inr, dite_eq_right hout, cMap, hP, ↓reduceDIte]
            have heq := P.padded.socketEquivOfNotIsForm_socketOut hP
            split
            next k_p' hopt => rw [heq] at hopt; cases hopt
            next hopt =>
              by_cases hA : IsEmpty A.outModes
              · simp only [hA, ↓reduceDIte, defaultOut, j']
                have huniq : Subsingleton (Position A.outModes A.outIdx) :=
                  ⟨fun x y => funext fun a => hA.elim a⟩
                rw [Subsingleton.elim (Classical.arbitrary _) (fun a => hA.elim a)]
                simp
              · have hsA : A.socketOut hA ∉ S_A := fun hm => hout ((hOut hA hP).mp hm)
                simp [hA, hsA, j']
    rw [socketCutRank_eq_rank, socketCutRank_eq_rank]
    convert (hmat ▸ rank_submatrix_le (socketCutMatrix P.padded S_pad) rMap cMap)
  by_cases hP : IsEmpty P.padded.outModes
  · let eP : P.padded.Socket ≃ Fin A.arity :=
      (P.padded.socketEquivOfIsForm hP).trans (finCongr P.arity_eq)
    let t_fin : BinTree A.Socket := binTreeSubst (fun s => .leaf (A.socketIn (eP s))) t_pad
    have hleafSet_fin : ∀ q : BinTree P.padded.Socket,
        (binTreeSubst (fun s => .leaf (A.socketIn (eP s))) q).leafSet =
          (fun s => A.socketIn (eP s)) '' q.leafSet := by
      intro q; induction q with
      | leaf s => simp [binTreeSubst_leaf, BinTree.leafSet_leaf]
      | node l r ihl ihr =>
        simp [binTreeSubst_node, BinTree.leafSet_node, ihl, ihr, Set.image_union]
    have hfin_inj : Function.Injective (fun s => A.socketIn (eP s)) :=
      A.socketIn_injective.comp eP.injective
    have hnd_fin : ∀ q : BinTree P.padded.Socket, (treeLeaves q).Nodup →
        (treeLeaves (binTreeSubst (fun s => .leaf (A.socketIn (eP s))) q)).Nodup := by
      intro q; induction q with
      | leaf s => intro _; simp [binTreeSubst_leaf]
      | node l r ihl ihr =>
        intro hnd; rw [treeLeaves_node, List.nodup_append] at hnd
        rw [binTreeSubst_node, treeLeaves_node, List.nodup_append]
        refine ⟨ihl hnd.1, ihr hnd.2.1, fun a ha b hb heq => ?_⟩
        subst heq
        have ha' : a ∈ (fun s => A.socketIn (eP s)) '' l.leafSet := by
          rw [← hleafSet_fin l]; exact (mem_treeLeaves_iff_mem_leafSet _ a).mp ha
        have hb' : a ∈ (fun s => A.socketIn (eP s)) '' r.leafSet := by
          rw [← hleafSet_fin r]; exact (mem_treeLeaves_iff_mem_leafSet _ a).mp hb
        rcases ha' with ⟨s₁, hs₁, hs1_eq⟩
        rcases hb' with ⟨s₂, hs₂, hs2_eq⟩
        exact hnd.2.2 s₁ ((mem_treeLeaves_iff_mem_leafSet l s₁).mpr hs₁) s₂
          ((mem_treeLeaves_iff_mem_leafSet r s₂).mpr hs₂)
          (hfin_inj (hs1_eq.trans hs2_eq.symm))
    have hsub_fin : ∀ S, t_fin.IsSubtreeSet S →
        ∃ Sp, t_pad.IsSubtreeSet Sp ∧ S = (fun s => A.socketIn (eP s)) '' Sp := by
      have hgen : ∀ q : BinTree P.padded.Socket, ∀ S,
          (binTreeSubst (fun s => .leaf (A.socketIn (eP s))) q).IsSubtreeSet S →
            ∃ Sp, q.IsSubtreeSet Sp ∧ S = (fun s => A.socketIn (eP s)) '' Sp := by
        intro q; induction q with
        | leaf s =>
          intro S hS; rw [binTreeSubst_leaf] at hS
          cases hS with | here _ => exact ⟨_, .here _, by simp [BinTree.leafSet_leaf]⟩
        | node l r ihl ihr =>
          intro S hS; rw [binTreeSubst_node] at hS
          cases hS with
          | here _ => exact ⟨_, .here _, by rw [← binTreeSubst_node, hleafSet_fin]⟩
          | left hSl => obtain ⟨Sp, hSp, rfl⟩ := ihl S hSl; exact ⟨Sp, .left hSp, rfl⟩
          | right hSr => obtain ⟨Sp, hSp, rfl⟩ := ihr S hSr; exact ⟨Sp, .right hSp, rfl⟩
      exact hgen t_pad
    by_cases hA : IsEmpty A.outModes
    · have hpart : IsTreePartition t_fin Set.univ := by
        refine ⟨hnd_fin t_pad hp_pad.1, ?_⟩
        rw [hleafSet_fin, hp_pad.2, Set.image_univ]
        ext s; simp only [Set.mem_range, Set.mem_univ, iff_true]
        exact ⟨eP.symm (A.socketEquivOfIsForm hA s), by simp [A.socketIn_socketEquivOfIsForm hA]⟩
      refine (socketWidth_le_of_binTree A hpart fun S hS hSne => ?_).trans hpad_le
      obtain ⟨Sp, hSp, rfl⟩ := hsub_fin S hS
      rcases ht_pad Sp hSp with rfl | ⟨u, v, huv, rfl⟩
      · exfalso; apply hSne
        rw [← hp_pad.2, ← hleafSet_fin t_pad]
        exact hpart.2
      · refine (hrank_of_compat _ (T_pad.cutSet u v) (fun k => ?_)
            (fun hA' _ => False.elim (hA' hA))).trans
          (T_pad.cost_cutSet_le (socketCutRank P.padded) huv)
        simp only [Set.mem_image]
        constructor
        · rintro ⟨s, hs, hsk⟩
          have hek : eP s = k := A.socketIn_injective hsk
          have hseq : s = P.padded.socketIn (k.cast P.arity_eq.symm) := by
            apply eP.injective; simp [eP, hek, P.padded.socketEquivOfIsForm_socketIn hP]
          exact hseq ▸ hs
        · intro hk
          refine ⟨P.padded.socketIn (k.cast P.arity_eq.symm), hk, ?_⟩
          have hek : eP (P.padded.socketIn (k.cast P.arity_eq.symm)) = k := by
            simp [eP, P.padded.socketEquivOfIsForm_socketIn hP]
          rw [hek]
    · let t_full : BinTree A.Socket := .node t_fin (.leaf (A.socketOut hA))
      have hpart : IsTreePartition t_full Set.univ := by
        refine ⟨?_, ?_⟩
        · dsimp only [t_full]
          rw [treeLeaves_node, List.nodup_append]
          refine ⟨hnd_fin t_pad hp_pad.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          simp only [treeLeaves_leaf, List.mem_singleton] at hb; subst hb; subst heq
          have ha' : A.socketOut hA ∈ (fun s => A.socketIn (eP s)) '' t_pad.leafSet := by
            rw [← hleafSet_fin t_pad]; exact (mem_treeLeaves_iff_mem_leafSet _ _).mp ha
          rcases ha' with ⟨s, _, hs⟩
          exact A.socketIn_ne_socketOut hA (eP s) hs
        · ext s
          dsimp only [t_full, t_fin]
          simp only [BinTree.leafSet_node, BinTree.leafSet_leaf, hleafSet_fin, hp_pad.2,
            Set.image_univ, Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ,
            iff_true]
          cases hopt : A.socketEquivOfNotIsForm hA s with
          | none => right; exact (A.socketOut_of_socketEquivOfNotIsForm hA hopt).symm
          | some k =>
            left; refine ⟨eP.symm k, ?_⟩
            simp [(A.socketIn_of_socketEquivOfNotIsForm hA hopt).symm]
      have hout_rank_le : socketCutRank A {A.socketOut hA} ≤ 1 := by
        rw [socketCutRank_eq_rank]
        refine le_trans (by convert Matrix.rank_le_card_height (socketCutMatrix A {A.socketOut hA}))
          ?_
        have hsub_out : Subsingleton (Position A.outModes A.outIdx) :=
          ⟨fun x y => P.outEmbed.injective (funext fun m => hP.elim m)⟩
        have hsub_pos : Subsingleton (A.socketPos (A.socketOut hA)) :=
          (A.socketPosOutEquiv hA).subsingleton
        have hsub_pi : Subsingleton
            (∀ s : {s : A.Socket // s ∈ ({A.socketOut hA} : Set A.Socket)}, A.socketPos s.1) :=
          ⟨fun f g => funext fun ⟨s, hs⟩ => by
            rw [Set.mem_singleton_iff] at hs; subst hs; exact Subsingleton.elim _ _⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub_pi
      refine socketWidth_le_of_binTree A hpart fun S hS hSne => ?_
      dsimp only [t_full] at hS
      cases hS with
      | here _ => exact False.elim (hSne hpart.2)
      | right hSr =>
        cases hSr with
        | here _ =>
          rw [BinTree.leafSet_leaf]
          exact hout_rank_le.trans hPcost_pos
      | left hSl =>
        obtain ⟨Sp, hSp, rfl⟩ := hsub_fin S hSl
        rcases ht_pad Sp hSp with rfl | ⟨u, v, huv, rfl⟩
        · have hcomp : ((fun s => A.socketIn (eP s)) '' Set.univ)ᶜ = {A.socketOut hA} := by
            ext s
            simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_univ, true_and,
              Set.mem_singleton_iff]
            constructor
            · intro hno
              cases hopt : A.socketEquivOfNotIsForm hA s with
              | none => exact (A.socketOut_of_socketEquivOfNotIsForm hA hopt).symm
              | some k =>
                exact False.elim (hno ⟨eP.symm k, by
                  simp [(A.socketIn_of_socketEquivOfNotIsForm hA hopt).symm]⟩)
            · rintro rfl ⟨t, ht⟩
              exact A.socketIn_ne_socketOut hA (eP t) ht
          rw [← socketCutRank_compl, hcomp]
          exact hout_rank_le.trans hPcost_pos
        · refine (hrank_of_compat _ (T_pad.cutSet u v) (fun k => ?_)
              (fun _ hP' => False.elim (hP' hP))).trans
            ((T_pad.cost_cutSet_le (socketCutRank P.padded) huv).trans hpad_le)
          simp only [Set.mem_image]
          constructor
          · rintro ⟨s, hs, hsk⟩
            have hek : eP s = k := A.socketIn_injective hsk
            have hseq : s = P.padded.socketIn (k.cast P.arity_eq.symm) := by
              apply eP.injective; simp [eP, hek, P.padded.socketEquivOfIsForm_socketIn hP]
            exact hseq ▸ hs
          · intro hk
            refine ⟨P.padded.socketIn (k.cast P.arity_eq.symm), hk, ?_⟩
            have hek : eP (P.padded.socketIn (k.cast P.arity_eq.symm)) = k := by
              simp [eP, P.padded.socketEquivOfIsForm_socketIn hP]
            rw [hek]
  · let embS : A.Socket ↪ P.padded.Socket :=
      ⟨fun s =>
        if hA : IsEmpty A.outModes then
          P.padded.socketIn ((A.socketEquivOfIsForm hA s).cast P.arity_eq.symm)
        else
          match A.socketEquivOfNotIsForm hA s with
          | some k => P.padded.socketIn (k.cast P.arity_eq.symm)
          | none => P.padded.socketOut hP,
       fun s₁ s₂ h => by
        by_cases hA : IsEmpty A.outModes
        · simp only [hA, ↓reduceDIte] at h
          have hk := P.padded.socketIn_injective h
          have hk' : A.socketEquivOfIsForm hA s₁ = A.socketEquivOfIsForm hA s₂ :=
            Fin.ext (congrArg (fun x : Fin P.padded.arity => x.val) hk)
          exact (A.socketEquivOfIsForm hA).injective hk'
        · simp only [hA, ↓reduceDIte] at h
          cases h1 : A.socketEquivOfNotIsForm hA s₁ with
          | none =>
            cases h2 : A.socketEquivOfNotIsForm hA s₂ with
            | none => exact (A.socketEquivOfNotIsForm hA).injective (h1.trans h2.symm)
            | some k₂ =>
              simp only [h1, h2] at h
              exact False.elim (P.padded.socketIn_ne_socketOut hP _ h.symm)
          | some k₁ =>
            cases h2 : A.socketEquivOfNotIsForm hA s₂ with
            | none =>
              simp only [h1, h2] at h
              exact False.elim (P.padded.socketIn_ne_socketOut hP _ h)
            | some k₂ =>
              simp only [h1, h2] at h
              have hk := P.padded.socketIn_injective h
              have hk' : k₁ = k₂ := Fin.ext (congrArg (fun x : Fin P.padded.arity => x.val) hk)
              exact (A.socketEquivOfNotIsForm hA).injective
                (h1.trans (congrArg some hk' |>.trans h2.symm))⟩
    have hrestrict : ∀ q : BinTree P.padded.Socket, (treeLeaves q).Nodup →
        match restrictEmbTree embS q with
        | none => ∀ a : A.Socket, embS a ∉ q.leafSet
        | some q' =>
          IsTreePartition q' {a : A.Socket | embS a ∈ q.leafSet} ∧
          ∀ S, q'.IsSubtreeSet S →
            ∃ Sp, q.IsSubtreeSet Sp ∧ S = {a : A.Socket | embS a ∈ Sp} := by
      intro q; induction q with
      | leaf s =>
        intro _
        dsimp only [restrictEmbTree]
        split_ifs with h
        · refine ⟨?_, fun S hS => ?_⟩
          · have hset : {a : A.Socket | embS a ∈ (BinTree.leaf s).leafSet} = {h.choose} := by
              ext a; simp only [Set.mem_ofPred_eq, BinTree.leafSet_leaf, Set.mem_singleton_iff]
              exact ⟨fun ha => embS.injective (ha.trans h.choose_spec.symm),
                fun ha => ha ▸ h.choose_spec⟩
            rw [hset]; exact isTreePartition_leaf h.choose
          · cases hS with
            | here _ =>
              refine ⟨(BinTree.leaf s).leafSet, .here _, ?_⟩
              ext a; simp only [BinTree.leafSet_leaf, Set.mem_singleton_iff, Set.mem_ofPred_eq]
              exact ⟨fun ha => ha ▸ h.choose_spec,
                fun ha => embS.injective (ha.trans h.choose_spec.symm)⟩
        · intro a ha
          rw [BinTree.leafSet_leaf, Set.mem_singleton_iff] at ha
          exact h ⟨a, ha⟩
      | node l r ihl ihr =>
        intro hnd
        rw [treeLeaves_node, List.nodup_append] at hnd
        have hl := ihl hnd.1; have hr := ihr hnd.2.1
        have hdisj : Disjoint {a : A.Socket | embS a ∈ l.leafSet}
            {a : A.Socket | embS a ∈ r.leafSet} := by
          rw [Set.disjoint_left]; intro a hal har
          exact hnd.2.2 (embS a) ((mem_treeLeaves_iff_mem_leafSet l _).mpr hal)
            (embS a) ((mem_treeLeaves_iff_mem_leafSet r _).mpr har) rfl
        have hunion : {a : A.Socket | embS a ∈ (BinTree.node l r).leafSet} =
            {a : A.Socket | embS a ∈ l.leafSet} ∪ {a : A.Socket | embS a ∈ r.leafSet} := by
          ext a; simp [BinTree.leafSet_node]
        dsimp only [restrictEmbTree]
        cases hrl : restrictEmbTree embS l <;> cases hrr : restrictEmbTree embS r
        · simp only [treeJoinOpt_none_left]; intro a ha; rw [BinTree.leafSet_node] at ha
          rcases ha with hal | har
          · rw [hrl] at hl; exact hl a hal
          · rw [hrr] at hr; exact hr a har
        · simp only [treeJoinOpt_none_left]; rw [hrl] at hl; rw [hrr] at hr
          have hemp : {a : A.Socket | embS a ∈ l.leafSet} = ∅ := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hl a
          rw [hunion, hemp, Set.empty_union]
          refine ⟨hr.1, fun S hS => ?_⟩
          obtain ⟨Sp, hSp, rfl⟩ := hr.2 S hS; exact ⟨Sp, .right hSp, rfl⟩
        · simp only [treeJoinOpt_some_none]; rw [hrl] at hl; rw [hrr] at hr
          have hemp : {a : A.Socket | embS a ∈ r.leafSet} = ∅ := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hr a
          rw [hunion, hemp, Set.union_empty]
          refine ⟨hl.1, fun S hS => ?_⟩
          obtain ⟨Sp, hSp, rfl⟩ := hl.2 S hS; exact ⟨Sp, .left hSp, rfl⟩
        · simp only [treeJoinOpt_some_some]; rw [hrl] at hl; rw [hrr] at hr; rw [hunion]
          refine ⟨isTreePartition_node hl.1 hr.1 hdisj, fun S hS => ?_⟩
          cases hS with
          | here _ =>
            refine ⟨(BinTree.node l r).leafSet, .here _, ?_⟩
            rw [BinTree.leafSet_node, hl.1.2, hr.1.2, ← hunion]
          | left hSl => obtain ⟨Sp, hSp, rfl⟩ := hl.2 S hSl; exact ⟨Sp, .left hSp, rfl⟩
          | right hSr => obtain ⟨Sp, hSp, rfl⟩ := hr.2 S hSr; exact ⟨Sp, .right hSp, rfl⟩
    have hres := hrestrict t_pad hp_pad.1
    cases hrt : restrictEmbTree embS t_pad with
    | none =>
      rw [hrt] at hres
      exact False.elim (hres (A.socketIn ⟨0, A.arity_pos⟩) (by rw [hp_pad.2]; trivial))
    | some t_A =>
      rw [hrt] at hres
      have hpart : IsTreePartition t_A Set.univ := by
        have hset : {a : A.Socket | embS a ∈ t_pad.leafSet} = Set.univ := by ext a; simp [hp_pad.2]
        simpa [hset] using hres.1
      refine (socketWidth_le_of_binTree A hpart fun S hS hSne => ?_).trans hpad_le
      obtain ⟨Sp, hSp, rfl⟩ := hres.2 S hS
      rcases ht_pad Sp hSp with rfl | ⟨u, v, huv, rfl⟩
      · exfalso; exact hSne (by ext a; simp)
      · refine (hrank_of_compat _ (T_pad.cutSet u v) (fun k => ?_) (fun hA hP' => ?_)).trans
          (T_pad.cost_cutSet_le (socketCutRank P.padded) huv)
        · have heq : embS (A.socketIn k) = P.padded.socketIn (k.cast P.arity_eq.symm) := by
            dsimp only [embS, Function.Embedding.coeFn_mk]
            by_cases hA : IsEmpty A.outModes
            · simp [hA, A.socketEquivOfIsForm_socketIn hA]
            · simp [hA, A.socketEquivOfNotIsForm_socketIn hA]
          simp [heq]
        · have heq : embS (A.socketOut hA) = P.padded.socketOut hP' := by
            dsimp only [embS, Function.Embedding.coeFn_mk]
            simp [hA, A.socketEquivOfNotIsForm_socketOut hA]
          simp [heq]

end Papers.toc_v018a016
