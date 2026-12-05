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

public import Papers.toc_v018a016.KruskalSideTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Execution Tree for Lifted Kruskal Networks (§5.7)

This module proves `exists_kruskalLift_execTree` by substituting `kruskalLeftTree` and
`kruskalRightTree` for the two input sockets of a `matMulSpecMap` execution tree `tspec`, showing
exact `subBoundary` and `nodeCost` preservation at every substituted internal node and bounding
both `execTreeCost` and `execTreeArithOpCount`.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-- Execution tree for `kruskalLiftRealization` obtained by folding each socket's `k + tb` inner
identity vertices (at `0` arithmetic cost), combining the `h = ⌈ℓ/2⌉` left and `h` right subtrees,
and substituting them into `tspec`. -/
theorem exists_kruskalLift_execTree {F : Type*} [CommSemiring F] [Nontrivial F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (hll_mm : (Rmm.attach 0).IsLoopless)
    (tspec : BinTree (Rmm.attach 0).V) (htspec : (Rmm.attach 0).IsExecTree tspec) :
    let h := (ℓ + 1) / 2
    let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
    let Dk := Rk.attach 0
    Dk.IsLoopless ∧
    ∃ tk : BinTree Dk.V, Dk.IsExecTree tk ∧
      Dk.execTreeCost tk ≤
        max ((Rmm.attach 0).execTreeCost tspec)
          (max b c * (c ^ (h * q) * (b ^ k * c ^ tb))) ∧
      Dk.execTreeArithOpCount tk ≤
        (Rmm.attach 0).execTreeArithOpCount tspec +
          2 * (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) := by
  classical
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) (tb := tb) hc hb hk hRow
  let Dspec := Rmm.attach 0
  let Rk := kruskalLiftRealization hℓ hc hb hq hk hRow Rmm
  let Dk := Rk.attach 0
  let eLift : Dspec.E → Dk.E := Sum.inl
  let ePriv : Fin ℓ → KruskalInnerMode k tb → Dk.E := fun s m => Sum.inr (s, m)
  let vCore : Rmm.core.V → Dk.V := fun u => Sum.inl (.inl (.inl u))
  let vId : Fin ℓ → KruskalInnerMode k tb → Dk.V := fun s m => Sum.inl (.inl (.inr (s, m)))
  let vSock : Fin ℓ → Dk.V := fun s => Sum.inr s
  let toED : Dspec.E ⊕ (Fin ℓ × KruskalInnerMode k tb) → Dk.E := id
  let fromED : Dk.E → Dspec.E ⊕ (Fin ℓ × KruskalInnerMode k tb) := id
  let s0mm : Fin (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).arity := (0 : Fin 2)
  let s1mm : Fin (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).arity := (1 : Fin 2)
  let tL : BinTree Dk.V := kruskalLeftTree hℓ hc hb hq hk hRow Rmm
  let tR : BinTree Dk.V := kruskalRightTree hℓ hc hb hq hk hRow Rmm
  have hll_Dk : Dk.IsLoopless := kruskalLift_isLoopless hℓ hc hb hq hk hRow Rmm hll_mm
  obtain ⟨hLc, hLa, hRc, hRa⟩ := kruskalSideTrees_bounds hℓ hc hb hq hk hRow Rmm
  have hmem_tL := mem_treeLeaves_kruskalLeftTree hℓ hc hb hq hk hRow Rmm
  have hmem_tR := mem_treeLeaves_kruskalRightTree hℓ hc hb hq hk hRow Rmm
  have hnd_tL : (treeLeaves tL).Nodup := nodup_treeLeaves_kruskalLeftTree hℓ hc hb hq hk hRow Rmm
  have hnd_tR : (treeLeaves tR).Nodup := nodup_treeLeaves_kruskalRightTree hℓ hc hb hq hk hRow Rmm
  let subst : BinTree Dspec.V → BinTree Dk.V := substMatMulSockets vCore tL tR
  have hmem_subst : ∀ (u : BinTree Dspec.V) (v : Dk.V),
      v ∈ treeLeaves (subst u) ↔
        (∃ u₀, (Sum.inl u₀ : Dspec.V) ∈ treeLeaves u ∧ v = vCore u₀) ∨
        ((Sum.inr s0mm : Dspec.V) ∈ treeLeaves u ∧ v ∈ treeLeaves tL) ∨
        ((Sum.inr s1mm : Dspec.V) ∈ treeLeaves u ∧ v ∈ treeLeaves tR) := fun u v =>
    mem_treeLeaves_substMatMulSockets vCore tL tR (u : BinTree (Rmm.core.V ⊕ Fin 2)) v
  -- Incidence correspondence for `tL` (left socket) and `tR` (right socket).
  have hinc_tL : ∀ e₀ : Dspec.E,
      (∃ v ∈ treeLeaves tL, Dk.inc v (eLift e₀)) ↔ Dspec.inc (Sum.inr s0mm) e₀ := by
    intro e₀
    constructor
    · rintro ⟨v, hv, hinc⟩
      rcases (hmem_tL v).mp hv with ⟨s, hsh, rfl | ⟨m, rfl⟩⟩
      · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s (eLift e₀)).mp hinc with
            ⟨_, hEq⟩ | ⟨i, hEq⟩
        · cases hEq
        · rw [dite_eq_left hsh] at hEq
          rcases Sum.inl.inj hEq with rfl
          let b₀ := Rmm.boundaryEquiv.symm (eK.symm (.inl (.inl (⟨s.1, hsh⟩, i))))
          exact isInputMode_zero_of_matMulSpecKruskal hc hb hk hRow Rmm b₀ (⟨s.1, hsh⟩, i)
            (Equiv.apply_symm_apply _ _)
      · have hEq : e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1 := hinc
        rw [kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm hsh] at hEq
        subst hEq
        let b₀ := kruskalInnerMode0 hc hb hk hRow Rmm m
        refine (Rmm.isInputMode_iff (k := s0mm) (e := b₀.1)).mpr ?_
        have hbe : Rmm.boundaryEquiv b₀ = eK.symm (.inl (.inr m)) :=
          boundaryEquiv_kruskalInnerMode0 hc hb hk hRow Rmm m
        cases m with
        | inl t => exact ⟨b₀.2, .inl ((1 : Fin 2), t), hbe⟩
        | inr a => exact ⟨b₀.2, .inr (.inr a), hbe⟩
    · intro hinc
      rcases (Rmm.isInputMode_iff (k := s0mm) (e := e₀)).mp hinc with ⟨hbd, mo, hmo⟩
      have hIn0 : ∃ y, eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) = .inl y := by
        rw [hmo]
        cases mo with
        | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> exact ⟨_, rfl⟩
        | inr q' => cases q' <;> exact ⟨_, rfl⟩
      rcases hIn0 with ⟨⟨s, i⟩ | m, hval⟩
      · refine ⟨vSock ⟨s.1, by omega⟩, (hmem_tL _).mpr ⟨⟨s.1, by omega⟩, s.2, Or.inl rfl⟩, ?_⟩
        refine (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm ⟨s.1, by omega⟩ (eLift e₀)).mpr ?_
        right; refine ⟨i, ?_⟩
        rw [dite_eq_left s.2]
        congr 1
        have : eK.symm (.inl (.inl (s, i))) = Rmm.boundaryEquiv ⟨e₀, hbd⟩ := by
          rw [← hval, Equiv.symm_apply_apply]
        rw [this, Equiv.symm_apply_apply]
      · have h0lt : (0 : ℕ) < (ℓ + 1) / 2 := by omega
        refine ⟨vId ⟨0, hℓ⟩ m, (hmem_tL _).mpr ⟨⟨0, hℓ⟩, h0lt, Or.inr ⟨m, rfl⟩⟩, ?_⟩
        let e₀' : Rmm.core.E := e₀
        change e₀' = (kruskalSharedInnerMode hc hb hk hRow Rmm ⟨0, hℓ⟩ m).1
        rw [kruskalSharedInnerMode_of_lt hc hb hk hRow Rmm h0lt]
        exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
          (show Rmm.boundaryEquiv ⟨e₀, hbd⟩ = _ by
            rw [boundaryEquiv_kruskalInnerMode0 hc hb hk hRow, ← hval, Equiv.symm_apply_apply]))
  have hinc_tR : ∀ e₀ : Dspec.E,
      (∃ v ∈ treeLeaves tR, Dk.inc v (eLift e₀)) ↔ Dspec.inc (Sum.inr s1mm) e₀ := by
    intro e₀
    constructor
    · rintro ⟨v, hv, hinc⟩
      rcases (hmem_tR v).mp hv with ⟨s, hsh, rfl | ⟨m, rfl⟩⟩ | ⟨hodd, rfl⟩
      · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s (eLift e₀)).mp hinc with
            ⟨_, hEq⟩ | ⟨i, hEq⟩
        · cases hEq
        · rw [dite_eq_right (by omega : ¬ s.1 < h)] at hEq
          rcases Sum.inl.inj hEq with rfl
          let b₀ := Rmm.boundaryEquiv.symm
            (eK.symm (.inr (.inl (.inl (⟨s.1 - h, by omega⟩, i)))))
          exact isInputMode_one_of_matMulSpecKruskal hc hb hk hRow Rmm b₀
            (⟨s.1 - h, by omega⟩, i) (Equiv.apply_symm_apply _ _)
      · let e₀' : Rmm.core.E := e₀
        have hEq : e₀' = (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1 := hinc
        rw [kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm (by omega : ¬ s.1 < (ℓ + 1) / 2)] at hEq
        change Dspec.inc (Sum.inr s1mm) e₀'
        rw [hEq]
        let b₀ := kruskalInnerMode1 hc hb hk hRow Rmm m
        refine (Rmm.isInputMode_iff (k := s1mm) (e := b₀.1)).mpr ?_
        have hbe : Rmm.boundaryEquiv b₀ = eK.symm (.inr (.inl (.inr m))) :=
          boundaryEquiv_kruskalInnerMode1 hc hb hk hRow Rmm m
        cases m with
        | inl t => exact ⟨b₀.2, .inl ((0 : Fin 2), t), hbe⟩
        | inr a => exact ⟨b₀.2, .inr (.inl a), hbe⟩
      · rcases hinc with ⟨i, rfl⟩ | ⟨m, rfl⟩
        · let b₀ := kruskalColLastMode hℓ hc hb hk hRow Rmm i
          exact isInputMode_one_of_matMulSpecKruskal hc hb hk hRow Rmm b₀
            (⟨h - 1, by omega⟩, i) (boundaryEquiv_kruskalColLastMode hℓ hc hb hk hRow Rmm i)
        · let b₀ := kruskalInnerMode1 hc hb hk hRow Rmm m
          refine (Rmm.isInputMode_iff (k := s1mm) (e := b₀.1)).mpr ?_
          have hbe : Rmm.boundaryEquiv b₀ = eK.symm (.inr (.inl (.inr m))) :=
            boundaryEquiv_kruskalInnerMode1 hc hb hk hRow Rmm m
          cases m with
          | inl t => exact ⟨b₀.2, .inl ((0 : Fin 2), t), hbe⟩
          | inr a => exact ⟨b₀.2, .inr (.inl a), hbe⟩
    · intro hinc
      rcases (Rmm.isInputMode_iff (k := s1mm) (e := e₀)).mp hinc with ⟨hbd, mo, hmo⟩
      have hIn1 : ∃ y, eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) = .inr (.inl y) := by
        rw [hmo]
        cases mo with
        | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> exact ⟨_, rfl⟩
        | inr q' => cases q' <;> exact ⟨_, rfl⟩
      rcases hIn1 with ⟨⟨s, i⟩ | m, hval⟩
      · by_cases hs : h + s.1 < ℓ
        · have hge : (ℓ + 1) / 2 ≤ h + s.1 := by dsimp only [h]; omega
          refine ⟨vSock ⟨h + s.1, hs⟩,
            (hmem_tR _).mpr (Or.inl ⟨⟨h + s.1, hs⟩, hge, Or.inl rfl⟩), ?_⟩
          refine (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm ⟨h + s.1, hs⟩ (eLift e₀)).mpr ?_
          right; refine ⟨i, ?_⟩
          rw [dite_eq_right (by dsimp only [h]; omega : ¬ h + s.1 < (ℓ + 1) / 2)]
          have hsSub : (⟨h + s.1 - (ℓ + 1) / 2, by dsimp only [h]; omega⟩ : Fin ((ℓ + 1) / 2)) =
              s := Fin.ext (by dsimp only [h]; omega)
          rw [hsSub]
          congr 1
          have : eK.symm (.inr (.inl (.inl (s, i)))) = Rmm.boundaryEquiv ⟨e₀, hbd⟩ := by
            rw [← hval, Equiv.symm_apply_apply]
          rw [this, Equiv.symm_apply_apply]
        · have hodd : ℓ < 2 * h := by dsimp only [h] at *; omega
          have hhpos : h - 1 < (ℓ + 1) / 2 := by clear s hs hval; dsimp only [h]; omega
          have hslast : s = ⟨h - 1, hhpos⟩ := Fin.ext (by dsimp only [h] at *; omega)
          subst hslast
          refine ⟨Sum.inl (.inr ⟨hodd⟩), (hmem_tR _).mpr (Or.inr ⟨hodd, rfl⟩), Or.inl ⟨i, ?_⟩⟩
          exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
            (show Rmm.boundaryEquiv ⟨e₀, hbd⟩ = _ by
              rw [boundaryEquiv_kruskalColLastMode hℓ hc hb hk hRow, ← hval,
                Equiv.symm_apply_apply]))
      · by_cases hge2 : h < ℓ
        · refine ⟨vId ⟨h, hge2⟩ m,
            (hmem_tR _).mpr (Or.inl ⟨⟨h, hge2⟩, le_rfl, Or.inr ⟨m, rfl⟩⟩), ?_⟩
          let e₀' : Rmm.core.E := e₀
          change e₀' = (kruskalSharedInnerMode hc hb hk hRow Rmm ⟨h, hge2⟩ m).1
          rw [kruskalSharedInnerMode_of_ge hc hb hk hRow Rmm (by dsimp only [h]; omega)]
          exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
            (show Rmm.boundaryEquiv ⟨e₀, hbd⟩ = _ by
              rw [boundaryEquiv_kruskalInnerMode1 hc hb hk hRow, ← hval,
                Equiv.symm_apply_apply]))
        · have hodd : ℓ < 2 * h := by omega
          refine ⟨Sum.inl (.inr ⟨hodd⟩), (hmem_tR _).mpr (Or.inr ⟨hodd, rfl⟩), Or.inr ⟨m, ?_⟩⟩
          exact congrArg Subtype.val (Rmm.boundaryEquiv.injective
            (show Rmm.boundaryEquiv ⟨e₀, hbd⟩ = _ by
              rw [boundaryEquiv_kruskalInnerMode1 hc hb hk hRow, ← hval,
                Equiv.symm_apply_apply]))
  have hsubst_exec : Dk.IsExecTree (subst tspec) := by
    refine ⟨nodup_substMatMulSockets
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
      hnd_tL hnd_tR
      (fun u hmem => by
        rcases (hmem_tL _).mp hmem with ⟨_, _, h | ⟨_, h⟩⟩
        · cases h
        · cases Sum.inl.inj (Sum.inl.inj h))
      (fun u hmem => by
        rcases (hmem_tR _).mp hmem with ⟨_, _, h | ⟨_, h⟩⟩ | ⟨_, h⟩
        · cases h
        · cases Sum.inl.inj (Sum.inl.inj h)
        · cases Sum.inl.inj h)
      (fun v hvL hvR => by
        rcases (hmem_tL v).mp hvL with ⟨s₁, hs₁, rfl | ⟨e₁, rfl⟩⟩ <;>
        rcases (hmem_tR _).mp hvR with ⟨s₂, hs₂, hEq | ⟨e₂, hEq⟩⟩ | ⟨_, hEq⟩
        · have := congrArg Fin.val (Sum.inr.inj hEq); omega
        · cases hEq
        · cases hEq
        · cases hEq
        · have := congrArg Fin.val
            (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj hEq)))).1; omega
        · cases Sum.inl.inj hEq)
      htspec.1, ?_⟩
    ext v
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
    rw [hmem_subst]
    have hmem_tspec : ∀ w : Dspec.V, w ∈ treeLeaves tspec :=
      fun w => (mem_treeLeaves_iff_mem_leafSet tspec w).mpr (by rw [htspec.2]; trivial)
    cases v with
    | inr s =>
      by_cases hs : s.1 < h
      · exact Or.inr (Or.inl ⟨hmem_tspec (Sum.inr s0mm), (hmem_tL _).mpr ⟨s, hs, Or.inl rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hmem_tspec (Sum.inr s1mm),
          (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inl rfl⟩)⟩)
    | inl v0 =>
      cases v0 with
      | inr hodd =>
        exact Or.inr (Or.inr ⟨hmem_tspec (Sum.inr s1mm),
          (hmem_tR _).mpr (Or.inr ⟨hodd.down, rfl⟩)⟩)
      | inl v1 =>
        cases v1 with
        | inl u => exact Or.inl ⟨u, hmem_tspec (Sum.inl u), rfl⟩
        | inr sm =>
          rcases sm with ⟨s, m⟩
          by_cases hs : s.1 < h
          · exact Or.inr (Or.inl ⟨hmem_tspec (Sum.inr s0mm),
              (hmem_tL _).mpr ⟨s, hs, Or.inr ⟨m, rfl⟩⟩⟩)
          · exact Or.inr (Or.inr ⟨hmem_tspec (Sum.inr s1mm),
              (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inr ⟨m, rfl⟩⟩)⟩)
  -- Exact `subBoundary` and `nodeCost` preservation for every substituted subtree `u`.
  have hsubB_subst : ∀ (u : BinTree Dspec.V),
      Dk.subBoundary (treeFinset (subst u)) =
        (Dspec.subBoundary (treeFinset u)).image eLift := by
    intro u
    ext e
    rw [Dk.mem_subBoundary_iff, Finset.mem_image]
    have heq : e = toED (fromED e) := rfl
    cases hfe : fromED e with
    | inr p =>
      rcases p with ⟨s, m⟩
      have he' : e = ePriv s m := by rw [heq, hfe]; rfl
      subst he'
      constructor
      · rintro ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
        · rcases (kruskalLift_bd hℓ hc hb hq hk hRow Rmm _).mp hbd with ⟨_, hEq, _⟩; cases hEq
        · rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hv hw
          have hv_or : v = vSock s ∨ v = vId s m := by
            rcases v with ((u' | p') | _) | s'
            · cases hinc
            · have : p' = (s, m) := hinc; subst this; exact Or.inr rfl
            · cases hinc
            · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s' _).mp hinc with
                  ⟨_, hEq⟩ | ⟨_, hEq⟩
              · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact Or.inl rfl
              · cases hEq
          have hw_or : w = vSock s ∨ w = vId s m := by
            rcases w with ((u' | p') | _) | s'
            · cases hwinc
            · have : p' = (s, m) := hwinc; subst this; exact Or.inr rfl
            · cases hwinc
            · rcases (kruskalLift_inc_sock hℓ hc hb hq hk hRow Rmm s' _).mp hwinc with
                  ⟨_, hEq⟩ | ⟨_, hEq⟩
              · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact Or.inl rfl
              · cases hEq
          exfalso; apply hw
          by_cases hs : s.1 < h
          · have h0u : Sum.inr s0mm ∈ treeLeaves u := by
              rcases hv with ⟨_, _, hEq⟩ | ⟨h0, _⟩ | ⟨_, hmemR⟩
              · rcases hv_or with h' | h' <;> (rw [h'] at hEq; cases hEq)
              · exact h0
              · rcases hv_or with rfl | rfl <;>
                  rcases (hmem_tR _).mp hmemR with ⟨s', hs', h' | ⟨_, h'⟩⟩ | ⟨_, h'⟩
                · have := congrArg Fin.val (Sum.inr.inj h'); omega
                · cases h'
                · cases h'
                · cases h'
                · have := congrArg Fin.val
                    (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h')))).1; omega
                · cases Sum.inl.inj h'
            refine Or.inr (Or.inl ⟨h0u, (hmem_tL w).mpr ⟨s, hs, ?_⟩⟩)
            rcases hw_or with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨m, rfl⟩
          · have h1u : Sum.inr s1mm ∈ treeLeaves u := by
              rcases hv with ⟨_, _, hEq⟩ | ⟨_, hmemL⟩ | ⟨h1, _⟩
              · rcases hv_or with h' | h' <;> (rw [h'] at hEq; cases hEq)
              · rcases hv_or with rfl | rfl <;>
                  rcases (hmem_tL _).mp hmemL with ⟨s', hs', h' | ⟨_, h'⟩⟩
                · have := congrArg Fin.val (Sum.inr.inj h'); omega
                · cases h'
                · cases h'
                · have := congrArg Fin.val
                    (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h')))).1; omega
              · exact h1
            refine Or.inr (Or.inr ⟨h1u, (hmem_tR w).mpr (Or.inl ⟨s, by omega, ?_⟩)⟩)
            rcases hw_or with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨m, rfl⟩
      · rintro ⟨_, _, hEq⟩; cases hEq
    | inl e₀ =>
      have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
      subst he'
      have hin_iff : (∃ v ∈ treeFinset (subst u), Dk.inc v (eLift e₀)) ↔
          (∃ w ∈ treeFinset u, Dspec.inc w e₀) := by
        constructor
        · rintro ⟨v, hv, hinc⟩
          rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hv
          rcases hv with ⟨v₀, hv₀, rfl⟩ | ⟨h0, hvL⟩ | ⟨h1, hvR⟩
          · exact ⟨Sum.inl v₀, (mem_treeFinset_iff_mem_treeLeaves u _).mpr hv₀, hinc⟩
          · exact ⟨Sum.inr s0mm, (mem_treeFinset_iff_mem_treeLeaves u _).mpr h0,
              (hinc_tL e₀).mp ⟨v, hvL, hinc⟩⟩
          · exact ⟨Sum.inr s1mm, (mem_treeFinset_iff_mem_treeLeaves u _).mpr h1,
              (hinc_tR e₀).mp ⟨v, hvR, hinc⟩⟩
        · rintro ⟨w, hw, hinc⟩
          rw [mem_treeFinset_iff_mem_treeLeaves] at hw
          cases w with
          | inl v₀ =>
            exact ⟨vCore v₀, (mem_treeFinset_iff_mem_treeLeaves (subst u) _).mpr
              ((mem_treeLeaves_substMatMulSockets vCore tL tR u _).mpr (Or.inl ⟨v₀, hw, rfl⟩)),
              hinc⟩
          | inr s =>
            rcases s with ⟨sv, hlt⟩
            cases sv with
            | zero =>
              obtain ⟨v, hvL, hvinc⟩ := (hinc_tL e₀).mpr hinc
              exact ⟨v, (mem_treeFinset_iff_mem_treeLeaves (subst u) _).mpr
                ((mem_treeLeaves_substMatMulSockets vCore tL tR u _).mpr
                  (Or.inr (Or.inl ⟨hw, hvL⟩))), hvinc⟩
            | succ sv' =>
              cases sv' with
              | zero =>
                obtain ⟨v, hvR, hvinc⟩ := (hinc_tR e₀).mpr hinc
                exact ⟨v, (mem_treeFinset_iff_mem_treeLeaves (subst u) _).mpr
                  ((mem_treeLeaves_substMatMulSockets vCore tL tR u _).mpr
                    (Or.inr (Or.inr ⟨hw, hvR⟩))), hvinc⟩
              | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
      have hout_iff : (∃ v, v ∉ treeFinset (subst u) ∧ Dk.inc v (eLift e₀)) ↔
          (∃ w, w ∉ treeFinset u ∧ Dspec.inc w e₀) := by
        constructor
        · rintro ⟨v, hv, hinc⟩
          rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hv
          rcases v with ((u₀ | ⟨s, m⟩) | hodd) | s
          · exact ⟨Sum.inl u₀, fun hmem => hv (Or.inl
              ⟨u₀, (mem_treeFinset_iff_mem_treeLeaves u _).mp hmem, rfl⟩), hinc⟩
          · by_cases hs : s.1 < h
            · refine ⟨Sum.inr s0mm, fun hmem => hv (Or.inr (Or.inl
                ⟨(mem_treeFinset_iff_mem_treeLeaves u _).mp hmem,
                  (hmem_tL _).mpr ⟨s, hs, Or.inr ⟨m, rfl⟩⟩⟩)),
                (hinc_tL e₀).mp ⟨vId s m, (hmem_tL _).mpr ⟨s, hs, Or.inr ⟨m, rfl⟩⟩, hinc⟩⟩
            · refine ⟨Sum.inr s1mm, fun hmem => hv (Or.inr (Or.inr
                ⟨(mem_treeFinset_iff_mem_treeLeaves u _).mp hmem,
                  (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inr ⟨m, rfl⟩⟩)⟩)),
                (hinc_tR e₀).mp ⟨vId s m,
                  (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inr ⟨m, rfl⟩⟩), hinc⟩⟩
          · refine ⟨Sum.inr s1mm, fun hmem => hv (Or.inr (Or.inr
              ⟨(mem_treeFinset_iff_mem_treeLeaves u _).mp hmem,
                (hmem_tR _).mpr (Or.inr ⟨hodd.down, rfl⟩)⟩)),
              (hinc_tR e₀).mp ⟨Sum.inl (.inr hodd),
                (hmem_tR _).mpr (Or.inr ⟨hodd.down, rfl⟩), hinc⟩⟩
          · by_cases hs : s.1 < h
            · refine ⟨Sum.inr s0mm, fun hmem => hv (Or.inr (Or.inl
                ⟨(mem_treeFinset_iff_mem_treeLeaves u _).mp hmem,
                  (hmem_tL _).mpr ⟨s, hs, Or.inl rfl⟩⟩)),
                (hinc_tL e₀).mp ⟨vSock s, (hmem_tL _).mpr ⟨s, hs, Or.inl rfl⟩, hinc⟩⟩
            · refine ⟨Sum.inr s1mm, fun hmem => hv (Or.inr (Or.inr
                ⟨(mem_treeFinset_iff_mem_treeLeaves u _).mp hmem,
                  (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inl rfl⟩)⟩)),
                (hinc_tR e₀).mp ⟨vSock s,
                  (hmem_tR _).mpr (Or.inl ⟨s, by omega, Or.inl rfl⟩), hinc⟩⟩
        · rintro ⟨w, hw, hinc⟩
          cases w with
          | inl u₀ =>
            refine ⟨vCore u₀, fun hmem => hw ((mem_treeFinset_iff_mem_treeLeaves u _).mpr ?_), hinc⟩
            rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hmem
            rcases hmem with ⟨u₁, hu₁, hEq⟩ | ⟨_, hmemL⟩ | ⟨_, hmemR⟩
            · have := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hEq)); subst this; exact hu₁
            · rcases (hmem_tL _).mp hmemL with ⟨_, _, h' | ⟨_, h'⟩⟩
              · cases h'
              · cases Sum.inl.inj (Sum.inl.inj h')
            · rcases (hmem_tR _).mp hmemR with ⟨_, _, h' | ⟨_, h'⟩⟩ | ⟨_, h'⟩
              · cases h'
              · cases Sum.inl.inj (Sum.inl.inj h')
              · cases Sum.inl.inj h'
          | inr s =>
            rcases s with ⟨sv, hlt⟩
            cases sv with
            | zero =>
              obtain ⟨v, hvL, hvinc⟩ := (hinc_tL e₀).mpr hinc
              refine ⟨v, fun hmem => hw ((mem_treeFinset_iff_mem_treeLeaves u _).mpr ?_), hvinc⟩
              rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hmem
              rcases hmem with ⟨u₁, _, rfl⟩ | ⟨h0, _⟩ | ⟨_, hvR⟩
              · rcases (hmem_tL _).mp hvL with ⟨_, _, h' | ⟨_, h'⟩⟩
                · cases h'
                · cases Sum.inl.inj (Sum.inl.inj h')
              · exact h0
              · exfalso
                rcases (hmem_tL v).mp hvL with ⟨s₁, hs₁, rfl | ⟨_, rfl⟩⟩ <;>
                rcases (hmem_tR _).mp hvR with ⟨s₂, hs₂, h' | ⟨_, h'⟩⟩ | ⟨_, h'⟩
                · have := congrArg Fin.val (Sum.inr.inj h'); omega
                · cases h'
                · cases h'
                · cases h'
                · have := congrArg Fin.val
                    (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h')))).1; omega
                · cases Sum.inl.inj h'
            | succ sv' =>
              cases sv' with
              | zero =>
                obtain ⟨v, hvR, hvinc⟩ := (hinc_tR e₀).mpr hinc
                refine ⟨v, fun hmem => hw ((mem_treeFinset_iff_mem_treeLeaves u _).mpr ?_), hvinc⟩
                rw [mem_treeFinset_iff_mem_treeLeaves, hmem_subst] at hmem
                rcases hmem with ⟨u₁, _, rfl⟩ | ⟨_, hvL⟩ | ⟨h1, _⟩
                · rcases (hmem_tR _).mp hvR with ⟨_, _, h' | ⟨_, h'⟩⟩ | ⟨_, h'⟩
                  · cases h'
                  · cases Sum.inl.inj (Sum.inl.inj h')
                  · cases Sum.inl.inj h'
                · exfalso
                  rcases (hmem_tL v).mp hvL with ⟨s₁, hs₁, rfl | ⟨_, rfl⟩⟩ <;>
                  rcases (hmem_tR _).mp hvR with ⟨s₂, hs₂, h' | ⟨_, h'⟩⟩ | ⟨_, h'⟩
                  · have := congrArg Fin.val (Sum.inr.inj h'); omega
                  · cases h'
                  · cases h'
                  · cases h'
                  · have := congrArg Fin.val
                      (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h')))).1; omega
                  · cases Sum.inl.inj h'
                · exact h1
              | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨e₀, ?_, rfl⟩
        rw [Dspec.mem_subBoundary_iff]
        refine ⟨hin_iff.mp h1, ?_⟩
        rcases h2 with hbd | hout
        · rcases (kruskalLift_bd hℓ hc hb hq hk hRow Rmm _).mp hbd with ⟨e₁, hEq, hbdD⟩
          rcases Sum.inl.inj hEq with rfl
          exact Or.inl hbdD
        · exact Or.inr (hout_iff.mp hout)
      · rintro ⟨e₁, he₁, hEq⟩
        rcases Sum.inl.inj hEq with rfl
        rw [Dspec.mem_subBoundary_iff] at he₁
        refine ⟨hin_iff.mpr he₁.1, ?_⟩
        rcases he₁.2 with hbdD | hout
        · exact Or.inl ((kruskalLift_bd hℓ hc hb hq hk hRow Rmm _).mpr ⟨e₁, rfl, hbdD⟩)
        · exact Or.inr (hout_iff.mpr hout)
  have hnodeCost_subst : ∀ l r : BinTree Dspec.V,
      Dk.nodeCost (subst l) (subst r) = Dspec.nodeCost l r := fun l r => by
    rw [Dk.nodeCost_eq_prod, Dspec.nodeCost_eq_prod, hsubB_subst l, hsubB_subst r,
      ← Finset.image_union, Finset.prod_image (g := eLift) (fun _ _ _ _ h => Sum.inl.inj h)]
    rfl
  -- Identity-vertex preservation for `vCore` and non-identity of socket vertices in `Dspec`.
  have hId_vCore : ∀ u : Rmm.core.V,
      Dspec.IsIdentityVertex (Sum.inl u) → Dk.IsIdentityVertex (vCore u) := by
    intro u ⟨e₁, e₂, he₁, he₂, φ, hne, hinc_iff, hten⟩
    refine ⟨eLift e₁, eLift e₂, he₁, he₂, φ, fun h => hne (Sum.inl.inj h), fun e => ?_, ?_⟩
    · have heq : e = toED (fromED e) := rfl
      cases hfe : fromED e with
      | inr p =>
        have he' : e = ePriv p.1 p.2 := by rw [heq, hfe]; rfl
        subst he'
        exact ⟨False.elim, (fun h => by rcases h with h | h <;> cases h)⟩
      | inl e₀ =>
        have he' : e = eLift e₀ := by rw [heq, hfe]; rfl
        subst he'
        exact (hinc_iff e₀).trans
          ⟨fun h => h.imp (congrArg eLift) (congrArg eLift),
           fun h => h.imp Sum.inl.inj Sum.inl.inj⟩
    · intro x
      exact hten (fun ⟨e₀, he₀⟩ => x ⟨eLift e₀, he₀⟩)
  have hNotId_sock : ∀ s : Fin 2, ¬ Dspec.IsIdentityVertex (Sum.inr s) := by
    intro s ⟨e₁, e₂, he₁, he₂, φ, hne, _, hten⟩
    let x : (e : {e : Dspec.E // Dspec.inc (Sum.inr s) e}) → Dspec.idx e.1 := fun ⟨e, _⟩ =>
      if h : e = e₂ then h ▸ φ ((Dspec.nonemptyIdx e₁).some)
      else (Dspec.nonemptyIdx e).some
    have h0 : Dspec.tensor (Sum.inr s) x = 0 := rfl
    have hx1 : x ⟨e₁, he₁⟩ = (Dspec.nonemptyIdx e₁).some := by
      dsimp only [x]; rw [dite_eq_right hne]
    have hx2 : x ⟨e₂, he₂⟩ = φ ((Dspec.nonemptyIdx e₁).some) := by
      dsimp only [x]; rw [dite_eq_left rfl]
    have h1 : Dspec.tensor (Sum.inr s) x = 1 := by
      rw [hten x, hx1, hx2, ite_eq_left_iff.mpr fun h => absurd rfl h]
    exact zero_ne_one (h0.symm.trans h1)
  have hstep_arith : ∀ (l r : BinTree Dspec.V) (A B : ℕ),
      Dk.execTreeArithOpCount (subst l) ≤ Dspec.execTreeArithOpCount l + A →
      Dk.execTreeArithOpCount (subst r) ≤ Dspec.execTreeArithOpCount r + B →
      Dk.execTreeArithOpCount (.node (subst l) (subst r)) ≤
        Dspec.execTreeArithOpCount (.node l r) + (A + B) := by
    intro l r A B hA hB
    have hgeneral : Dspec.execTreeArithOpCount (.node l r) =
        Dspec.nodeCost l r + Dspec.execTreeArithOpCount l + Dspec.execTreeArithOpCount r →
        Dk.execTreeArithOpCount (.node (subst l) (subst r)) ≤
          Dspec.execTreeArithOpCount (.node l r) + (A + B) := by
      intro heq
      have h1 := Dk.execTreeArithOpCount_node_le (subst l) (subst r)
      rw [hnodeCost_subst l r] at h1
      omega
    by_cases hIdL : ∃ uL : Rmm.core.V, l = .leaf (.inl uL) ∧ Dspec.IsIdentityVertex (.inl uL)
    · rcases hIdL with ⟨uL, rfl, hId⟩
      rw [show subst (.leaf (.inl uL)) = .leaf (vCore uL) from rfl,
        Dk.execTreeArithOpCount_node_leaf_id_left (hId_vCore uL hId),
        Dspec.execTreeArithOpCount_node_leaf_id_left hId]
      omega
    · by_cases hIdR : ∃ uR : Rmm.core.V, r = .leaf (.inl uR) ∧ Dspec.IsIdentityVertex (.inl uR)
      · rcases hIdR with ⟨uR, rfl, hId⟩
        rw [show subst (.leaf (.inl uR)) = .leaf (vCore uR) from rfl,
          Dk.execTreeArithOpCount_node_leaf_id_right _ (hId_vCore uR hId),
          Dspec.execTreeArithOpCount_node_leaf_id_right _ hId]
        omega
      · refine hgeneral (Dspec.execTreeArithOpCount_node_of_not_id
          (fun v hv hId => by
            cases v with
            | inl uL => exact hIdL ⟨uL, hv, hId⟩
            | inr sL => exact hNotId_sock sL hId)
          (fun v hv hId => by
            cases v with
            | inl uR => exact hIdR ⟨uR, hv, hId⟩
            | inr sR => exact hNotId_sock sR hId))
  let B_cost : ℕ := max b c * (c ^ (h * q) * (b ^ k * c ^ tb))
  let B_side : ℕ := (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb))
  let vS0 : Dspec.V := Sum.inr s0mm
  let vS1 : Dspec.V := Sum.inr s1mm
  let n0 : BinTree Dspec.V → ℕ := fun u => if vS0 ∈ treeLeaves u then 1 else 0
  let n1 : BinTree Dspec.V → ℕ := fun u => if vS1 ∈ treeLeaves u then 1 else 0
  have hind : ∀ u : BinTree Dspec.V, (treeLeaves u).Nodup →
      Dk.execTreeCost (subst u) ≤ max (Dspec.execTreeCost u) B_cost ∧
      Dk.execTreeArithOpCount (subst u) ≤
        Dspec.execTreeArithOpCount u + (n0 u + n1 u) * B_side := by
    intro u
    induction u with
    | leaf w =>
      intro _
      cases w with
      | inl u₀ =>
        change Dk.execTreeCost (.leaf (vCore u₀)) ≤ _ ∧
          Dk.execTreeArithOpCount (.leaf (vCore u₀)) ≤ _
        rw [Dk.execTreeCost_leaf, Dk.execTreeArithOpCount_leaf]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | inr s =>
        rcases s with ⟨sv, hlt⟩
        cases sv with
        | zero =>
          have hn0 : n0 (.leaf (Sum.inr ⟨0, hlt⟩)) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd (List.mem_singleton.mpr rfl) h
          change Dk.execTreeCost tL ≤ max (Dspec.execTreeCost _) B_cost ∧
            Dk.execTreeArithOpCount tL ≤ _
          rw [hn0]
          exact ⟨hLc.trans (le_max_right _ _), by
            have hle : B_side ≤ (1 + n1 (.leaf (Sum.inr ⟨0, hlt⟩))) * B_side :=
              Nat.le_mul_of_pos_left _ (by omega)
            exact hLa.trans (hle.trans (Nat.le_add_left _ _))⟩
        | succ sv' =>
          cases sv' with
          | zero =>
            have hn1 : n1 (.leaf (Sum.inr ⟨1, hlt⟩)) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd (List.mem_singleton.mpr rfl) h
            change Dk.execTreeCost tR ≤ max (Dspec.execTreeCost _) B_cost ∧
              Dk.execTreeArithOpCount tR ≤ _
            rw [hn1]
            exact ⟨hRc.trans (le_max_right _ _), by
              have hle : B_side ≤ (n0 (.leaf (Sum.inr ⟨1, hlt⟩)) + 1) * B_side :=
                Nat.le_mul_of_pos_left _ (by omega)
              exact hRa.trans (hle.trans (Nat.le_add_left _ _))⟩
          | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
    | node l r ihl ihr =>
      intro hnd
      rw [treeLeaves_node, List.nodup_append] at hnd
      obtain ⟨hL_c, hL_a⟩ := ihl hnd.1
      obtain ⟨hR_c, hR_a⟩ := ihr hnd.2.1
      have hn0_add : n0 (.node l r) = n0 l + n0 r := by
        dsimp only [n0]
        simp only [treeLeaves_node, List.mem_append]
        by_cases hL : vS0 ∈ treeLeaves l
        · have hR : vS0 ∉ treeLeaves r := fun hr => hnd.2.2 _ hL _ hr rfl
          simp [hL, hR]
        · by_cases hR : vS0 ∈ treeLeaves r <;> simp [hL, hR]
      have hn1_add : n1 (.node l r) = n1 l + n1 r := by
        dsimp only [n1]
        simp only [treeLeaves_node, List.mem_append]
        by_cases hL : vS1 ∈ treeLeaves l
        · have hR : vS1 ∉ treeLeaves r := fun hr => hnd.2.2 _ hL _ hr rfl
          simp [hL, hR]
        · by_cases hR : vS1 ∈ treeLeaves r <;> simp [hL, hR]
      change Dk.execTreeCost (.node (subst l) (subst r)) ≤ _ ∧
        Dk.execTreeArithOpCount (.node (subst l) (subst r)) ≤ _
      refine ⟨?_, ?_⟩
      · rw [Dk.execTreeCost_node, Dspec.execTreeCost_node, hnodeCost_subst l r]
        exact max_le ((le_max_left _ _).trans (le_max_left _ _))
          (max_le (hL_c.trans (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans
              (le_max_left _ _))) (le_max_right _ _)))
            (hR_c.trans (max_le ((le_max_right _ _).trans ((le_max_right _ _).trans
              (le_max_left _ _))) (le_max_right _ _))))
      · have hst := hstep_arith l r ((n0 l + n1 l) * B_side) ((n0 r + n1 r) * B_side) hL_a hR_a
        have hsum : (n0 (.node l r) + n1 (.node l r)) * B_side =
            (n0 l + n1 l) * B_side + (n0 r + n1 r) * B_side := by
          rw [hn0_add, hn1_add]; ring
        rw [hsum]; exact hst
  obtain ⟨hcost_f, harith_f⟩ := hind tspec htspec.1
  have hn0_le : n0 tspec ≤ 1 := by dsimp only [n0]; split_ifs <;> omega
  have hn1_le : n1 tspec ≤ 1 := by dsimp only [n1]; split_ifs <;> omega
  have harith_final : Dk.execTreeArithOpCount (subst tspec) ≤
      Dspec.execTreeArithOpCount tspec + 2 * (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) := by
    have hmul : (n0 tspec + n1 tspec) * B_side ≤ 2 * B_side :=
      Nat.mul_le_mul_right B_side (by omega)
    have h2 : 2 * B_side = 2 * (h - 1) * (c ^ (h * q) * (b ^ k * c ^ tb)) := by
      dsimp only [B_side]; ring
    omega
  exact ⟨hll_Dk, subst tspec, hsubst_exec, hcost_f, harith_final⟩

end Papers.toc_v018a016
