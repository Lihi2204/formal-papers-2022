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

public import Papers.arxiv_2201_00495.Metatheory
import Mathlib.Tactic.Ring

/-!
# Worked Examples from §§1, 2.2, and 3.1

This module establishes the exact `R` and `S` (AST and Fig. 3(d) string) denotations of the
paper's `Codec` examples from §§1, 2.2, and 3.1 (`arXiv:2201.00495`):

## Main results

* `meaningCodec_introClet_and_glet`: §1 `clet` vs. `genlet` hoisting (`main.tex` L176–200),
  confirming distinct α-inequivalent generated ASTs with identical `R` denotation `x ↦ x + 3`.
* `meaningCodec_ct1`, `meaningCodec_csq`, `meaningCodec_cgib5`: §2.2 pure `Codec` generators
  (`main.tex` L633–655), including exact unrolled `cgib5` AST (L651) and full extensional
  equality `meaningCodecR codecCgib5 = meaningBaseR baseGib5`.
* `meaningCodec_dupNoGenlet`, `meaningCodec_dupWithGenlet`: §3.1 duplication warm-up and
  worked 3-`genlet` example (`main.tex` L887–992), verifying all four intermediate dependency
  relations `v₂.rel`, `v₄.rel`, `v₆.rel`, `v₅.rel` (L932–972), exact let-inserted AST (L981–991),
  and extensional agreement `= Flat.val 14`.

The recursive-generator examples `clgib5`/`clgib5Extruded` (§3, §3.1) and `cack2`/`sack` (§3.2,
§4) live in `ExamplesClgib.lean` and `ExamplesAck.lean`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Reusable Concrete `VTable` Ordering & `Base` Strictness Helpers -/

/-- Unfolding equation for `VTable.mergeTable` exposing only the outermost `foldl`. -/
theorem vtable_mergeTable_eq {K : Type*} [LinearOrder K] {D C : Type*}
    (v₁ v₂ : VTable K D C) :
    v₁.mergeTable v₂ = v₂.ordered.foldl (fun acc p => acc.addClass p.1 p.2) v₁ := rfl

/-- Membership in `m.dom` characterized by `∃ b, m.lookup a = some b`. -/
theorem dmap_mem_dom_iff_lookup {α β : Type*} (m : DMap α β) (a : α) :
    a ∈ m.dom ↔ ∃ b, m.lookup a = some b := by
  rw [m.mem_dom a]; exact Option.isSome_iff_exists

/-- If `L` is duplicate-free, contains the exact keys of `v.binds.dom`, and is sorted by
`v.keyOrder`, then `v.orderedKeys = L`. -/
theorem vtable_orderedKeys_eq_list {K : Type*} [LinearOrder K] {D C : Type*}
    (v : VTable K D C) (L : List K) (hnodup : L.Nodup)
    (hmem : ∀ k, k ∈ v.binds.dom ↔ k ∈ L) (hsorted : L.Pairwise v.keyOrder) :
    v.orderedKeys = L := by
  have hperm : v.orderedKeys.Perm L :=
    (List.perm_ext_iff_of_nodup (v.binds.dom.sort_nodup v.keyOrder) hnodup).mpr fun k => by
      rw [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ => Std.Antisymm.antisymm _ _)
    (v.binds.dom.pairwise_sort v.keyOrder) hsorted

/-- Specialization of `vtable_orderedKeys_eq_list` to integer `MemoKey` tables with strictly
increasing ranks. -/
theorem vtable_orderedKeys_by_ranks {D C : Type*} (v : VTable ℤ D C)
    (L : List ℤ) (R : Finset (ℤ × ℤ))
    (hnodup : L.Nodup) (hdom : v.binds.dom = L.toFinset) (hrel : v.rel = R)
    (hsorted : L.Pairwise (fun a b =>
      (L.toFinset.filter fun k' => (k', a) ∈ R).card <
      (L.toFinset.filter fun k' => (k', b) ∈ R).card)) :
    v.orderedKeys = L := by
  apply vtable_orderedKeys_eq_list v L hnodup
  · intro k; rw [hdom, List.mem_toFinset]
  · exact hsorted.imp fun h => Or.inl (by simpa [VTable.rank_eq, hdom, hrel] using h)

/-- Singleton `VTable` ordering equation. -/
theorem vtable_singleton_ordered_eq {K : Type*} [LinearOrder K] {D C : Type*}
    (k : K) (n : Name) (rhs : D ⊕ C) :
    ((VTable.empty : VTable K D C).addb k n rhs).ordered = [(k, ⟨n, rhs, ∅⟩)] := by
  have hnone : (VTable.empty : VTable K D C).binds.lookup k = none := rfl
  have hadd := VTable.addb_of_none (v := (VTable.empty : VTable K D C)) (k := k) (n := n)
    (rhs := rhs) hnone
  have hdom : ((VTable.empty : VTable K D C).addb k n rhs).binds.dom = {k} := by
    rw [hadd]; simp [DMap.dom_insert, VTable.binds_empty]
  have hord : ((VTable.empty : VTable K D C).addb k n rhs).orderedKeys = [k] := by
    apply vtable_orderedKeys_eq_list _ [k] (by simp)
    · intro j; simp [hdom]
    · simp
  rw [VTable.ordered_eq, hord, hadd]; simp

/-- Strictness of `baseGib5` in its first argument (`x = ⊥`). -/
theorem meaningBaseR_gib5_bot_left (y : Flat ℤ) :
    meaningBaseR baseGib5 ⊥ y = ⊥ := by
  let ρxy : EnvR := EnvR.insertTy
    (EnvR.insertTy DMap.empty (srcVar "x") .int ⊥) (srcVar "y") .int y
  let loopTy : BaseTy := .arrow .int .int
  let vx : TypedBase .int := .var (srcVar "x") .int
  let vy : TypedBase .int := .var (srcVar "y") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let vloop : TypedBase loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedBase loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.binOp .add
            (.app vloop (.binOp .sub vn (.intLit 1)))
            (.app vloop (.binOp .sub vn (.intLit 2))))))
  let bs : List (Name × DynDR) := [(srcVar "loop", ⟨loopTy, evalBaseR loopBody⟩)]
  let fixPair := letRecFixR bs [1, 1] ρxy
  have hfp : letRecStepR bs [1, 1] ρxy fixPair = fixPair := letRecFixR_eq bs [1, 1] ρxy
  have hfn : ∀ n : ℤ,
      fixPair.1 (Flat.val n) =
        if n = 0 then ⊥
        else if n = 1 then y
        else Flat.bindCPO (fixPair.1 (Flat.val (n - 1))) fun a =>
          Flat.bindCPO (fixPair.1 (Flat.val (n - 2))) fun b => Flat.val (a + b) := fun n => by
    have h1 := congrArg (fun p : TupleR bs => p.1 (Flat.val n)) hfp
    rw [letRecStepR_eq] at h1
    simp only [evalTupleR_cons, evalTupleR_nil, extendTupleR_cons, extendTupleR_nil,
      bs, loopBody, loopTy, vx, vy, vn, vloop, evalBaseR_lam, evalBaseR_ite, evalBaseR_binOp,
      evalBaseR_app, evalBaseR_var, evalBaseR_intLit, ρxy] at h1
    rw [mkLamR_apply] at h1
    simp only [mkIfR_apply, mkBinOpR_apply, mkAppR_apply, mkVarR_apply, mkIntR_apply,
      evalBinOpR_eq, evalBinOpR_add, evalBinOpR_sub, Flat.bindCPO_val,
      EnvR.lookupTy_insertTy_self] at h1
    rw [EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "y"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "loop" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_self] at h1
    by_cases h0 : n = 0
    · subst h0; simpa only [↓reduceIte, decide_true] using h1.symm
    · by_cases h1n : n = 1
      · subst h1n
        simpa only [h0, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] using h1.symm
      · simp only [h0, h1n, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact h1.symm
  have h0 : fixPair.1 (Flat.val 0) = ⊥ := by rw [hfn 0]; rfl
  have h1 : fixPair.1 (Flat.val 1) = y := by rw [hfn 1]; rfl
  have h2 : fixPair.1 (Flat.val 2) = ⊥ := by rw [hfn 2]; simp [h1, h0]; cases y <;> rfl
  have h3 : fixPair.1 (Flat.val 3) = ⊥ := by rw [hfn 3]; simp [h2]
  have h4 : fixPair.1 (Flat.val 4) = ⊥ := by rw [hfn 4]; simp [h3]
  have h5 : fixPair.1 (Flat.val 5) = ⊥ := by rw [hfn 5]; simp [h4]
  have hmean : meaningBaseR baseGib5 ⊥ y = fixPair.1 (Flat.val 5) := by
    change (evalBaseR
      (.lam (srcVar "x") .int
        (.lam (srcVar "y") .int
          (.letRec (.cons (srcVar "loop") loopBody .nil)
            (.app vloop (.intLit 5)))))).toHom DMap.empty [] ⊥ y = _
    simp only [evalBaseR_lam, evalBaseR_letRec, evalBaseBindsR_cons, evalBaseBindsR_nil,
      evalBaseR_app, evalBaseR_intLit]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkLetRecR_apply, mkAppR_apply, mkIntR_apply, extendTupleR_cons, extendTupleR_nil]
    dsimp only [vloop]
    rw [evalBaseR_var, mkVarR_apply, EnvR.lookupTy_insertTy_self]
  rw [hmean, h5]

/-- Strictness of `baseGib5` in its second argument (`y = ⊥`). -/
theorem meaningBaseR_gib5_bot_right (x : Flat ℤ) :
    meaningBaseR baseGib5 x ⊥ = ⊥ := by
  let ρxy : EnvR := EnvR.insertTy
    (EnvR.insertTy DMap.empty (srcVar "x") .int x) (srcVar "y") .int ⊥
  let loopTy : BaseTy := .arrow .int .int
  let vx : TypedBase .int := .var (srcVar "x") .int
  let vy : TypedBase .int := .var (srcVar "y") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let vloop : TypedBase loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedBase loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.binOp .add
            (.app vloop (.binOp .sub vn (.intLit 1)))
            (.app vloop (.binOp .sub vn (.intLit 2))))))
  let bs : List (Name × DynDR) := [(srcVar "loop", ⟨loopTy, evalBaseR loopBody⟩)]
  let fixPair := letRecFixR bs [1, 1] ρxy
  have hfp : letRecStepR bs [1, 1] ρxy fixPair = fixPair := letRecFixR_eq bs [1, 1] ρxy
  have hfn : ∀ n : ℤ,
      fixPair.1 (Flat.val n) =
        if n = 0 then x
        else if n = 1 then ⊥
        else Flat.bindCPO (fixPair.1 (Flat.val (n - 1))) fun a =>
          Flat.bindCPO (fixPair.1 (Flat.val (n - 2))) fun b => Flat.val (a + b) := fun n => by
    have h1 := congrArg (fun p : TupleR bs => p.1 (Flat.val n)) hfp
    rw [letRecStepR_eq] at h1
    simp only [evalTupleR_cons, evalTupleR_nil, extendTupleR_cons, extendTupleR_nil,
      bs, loopBody, loopTy, vx, vy, vn, vloop, evalBaseR_lam, evalBaseR_ite, evalBaseR_binOp,
      evalBaseR_app, evalBaseR_var, evalBaseR_intLit, ρxy] at h1
    rw [mkLamR_apply] at h1
    simp only [mkIfR_apply, mkBinOpR_apply, mkAppR_apply, mkVarR_apply, mkIntR_apply,
      evalBinOpR_eq, evalBinOpR_add, evalBinOpR_sub, Flat.bindCPO_val,
      EnvR.lookupTy_insertTy_self] at h1
    rw [EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "x" ≠ srcVar "y"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "y" ≠ srcVar "loop"),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (by simp : srcVar "loop" ≠ srcVar "n"),
      EnvR.lookupTy_insertTy_self] at h1
    by_cases h0 : n = 0
    · subst h0; simpa only [↓reduceIte, decide_true] using h1.symm
    · by_cases h1n : n = 1
      · subst h1n
        simpa only [h0, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] using h1.symm
      · simp only [h0, h1n, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact h1.symm
  have h1 : fixPair.1 (Flat.val 1) = ⊥ := by rw [hfn 1]; rfl
  have h2 : fixPair.1 (Flat.val 2) = ⊥ := by rw [hfn 2]; simp [h1]
  have h3 : fixPair.1 (Flat.val 3) = ⊥ := by rw [hfn 3]; simp [h2]
  have h4 : fixPair.1 (Flat.val 4) = ⊥ := by rw [hfn 4]; simp [h3]
  have h5 : fixPair.1 (Flat.val 5) = ⊥ := by rw [hfn 5]; simp [h4]
  have hmean : meaningBaseR baseGib5 x ⊥ = fixPair.1 (Flat.val 5) := by
    change (evalBaseR
      (.lam (srcVar "x") .int
        (.lam (srcVar "y") .int
          (.letRec (.cons (srcVar "loop") loopBody .nil)
            (.app vloop (.intLit 5)))))).toHom DMap.empty [] x ⊥ = _
    simp only [evalBaseR_lam, evalBaseR_letRec, evalBaseBindsR_cons, evalBaseBindsR_nil,
      evalBaseR_app, evalBaseR_intLit]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkLetRecR_apply, mkAppR_apply, mkIntR_apply, extendTupleR_cons, extendTupleR_nil]
    dsimp only [vloop]
    rw [evalBaseR_var, mkVarR_apply, EnvR.lookupTy_insertTy_self]
  rw [hmean, h5]

/-! ### Section 1: Introduction `clet` vs. `genlet` Examples (§1, L176–200) -/

/-- §1 `clet` and `genlet` examples (`main.tex` L176–200):
- `codecIntroClet` generates `λx. let y = 1 + 2 in x + y` (up to α-equivalence);
- `codecIntroGlet` hoists the binding to `let y = 1 + 2 in λx. x + y` (up to α-equivalence);
- both have the exact same extensional `R`-meaning `x ↦ x + 3` (and `⊥ ↦ ⊥`). -/
theorem meaningCodec_introClet_and_glet :
    (∃ e : BaseExpr, meaningCodecS codecIntroClet = Flat.val e ∧
      e.AlphaEquiv (BaseExpr.lam (srcVar "x")
        (.letIn (srcVar "y") (.binOp .add (.intLit 1) (.intLit 2))
          (.binOp .add (.var (srcVar "x")) (.var (srcVar "y")))))) ∧
    (∃ e : BaseExpr, meaningCodecS codecIntroGlet = Flat.val e ∧
      e.AlphaEquiv (BaseExpr.letIn (srcVar "y") (.binOp .add (.intLit 1) (.intLit 2))
        (.lam (srcVar "x") (.binOp .add (.var (srcVar "x")) (.var (srcVar "y")))))) ∧
    meaningCodecR codecIntroClet = meaningCodecR codecIntroGlet ∧
    (∀ x : ℤ, meaningCodecR codecIntroClet (Flat.val x) = Flat.val (x + 3)) ∧
    meaningCodecR codecIntroClet ⊥ = ⊥ := by
  have hClet_eval : ∀ (X : StageTarget),
      meaningCodec X codecIntroClet =
        Lifted.up
          (X.mkLam (.loc []) (t₁ := .int)
            (X.mkLet (.loc [1]) (X.mkBinOp .add (X.mkInt 1) (X.mkInt 2))
              (X.mkBinOp .add (X.mkVar (.loc []) .int) (X.mkVar (.loc [1]) .int))),
           DMap.empty) := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    change (evalCodec X
      (.clam (srcVar "x") .int
        (.clet (.cBinOp .add (.cint (.intLit 1)) (.cint (.intLit 2)))
          (.lam (srcVar "y") (.code .int)
            (.cBinOp .add (.var (srcVar "x") (.code .int))
              (.var (srcVar "y") (.code .int)))))) DMap.empty).toHom DMap.empty [] = _
    simp only [evalCodec_clam, evalCodec_clet, evalCodec_cBinOp, evalCodec_cint, evalCodec_intLit,
      evalCodec_lam, evalCodec_var, mkCLamC_apply, mkCLetC_apply, mkCBinOpC_apply (op := .add),
      mkCIntC_apply, mkIntC_apply, Flat.bindCPO_val, Lifted.bind_up, hmL]
    rw [mkLamC_apply]
    simp only [mkCBinOpC_apply (op := .add), mkVarC_apply, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "y" by simp),
      Lifted.bind_up, hmL]
  have hCletS : meaningCodecS codecIntroClet =
      Flat.val (.lam (.loc []) (.letIn (.loc [1]) (.binOp .add (.intLit 1) (.intLit 2))
        (.binOp .add (.var (.loc [])) (.var (.loc [1]))))) := by
    rw [meaningCodecS_of_up (hClet_eval targetS)]
    simp [targetS_mkLam, targetS_mkLet, targetS_mkBinOp, targetS_mkVar, targetS_mkInt,
      mkLamS_apply, mkLetS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply, DMap.lookup_insert,
      DMap.lookup_insert_of_ne]
  have hGlet_eval : ∀ (X : StageTarget),
      ∃ ν' : VMapX X,
      meaningCodec X codecIntroGlet =
      Lifted.up (X.bindTable
        ((VTable.empty : VTableX X).addb 1 (.loc [2, 1, 1])
          (.inl (X.toDyn (X.mkBinOp .add (X.mkInt 1) (X.mkInt 2)))))
        (X.mkLam (.loc [1]) (X.mkBinOp .add (X.mkVar (.loc [1]) .int)
          (X.mkVar (.loc [2, 1, 1]) .int))), ν') := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    refine ⟨DMap.erase [] (DMap.insert ([] : Loc)
      ((VTable.empty : VTableX X).addb 1 (.loc [2, 1, 1])
        (.inl (X.toDyn (X.mkBinOp .add (X.mkInt 1) (X.mkInt 2)))))
      DMap.empty), ?_⟩
    change (evalCodec X
      (.letLocus (srcVar "l")
        (.clam (srcVar "x") .int
          (.cBinOp .add (.var (srcVar "x") (.code .int))
            (.genlet (srcVar "l") (.intLit 1)
              (.cBinOp .add (.cint (.intLit 1)) (.cint (.intLit 2))))))) DMap.empty).toHom
      DMap.empty [] = _
    simp only [evalCodec_letLocus, evalCodec_clam, evalCodec_cBinOp, evalCodec_var,
      evalCodec_genlet, evalCodec_intLit, evalCodec_cint,
      mkLetLocusC_apply, mkCLamC_apply, mkCBinOpC_apply (op := .add),
      mkGenLetC_apply, mkCIntC_apply, mkIntC_apply, mkVarC_apply, DMap.lookup_insert,
      EnvC.lookupTy_insertTy_self, Flat.bindCPO_val, Lifted.bind_up, hmL]
    rw [VMap.lookupOrEmpty_empty, VMap.lookupOrEmpty_eq, DMap.lookup_insert, Option.getD_some]
  have hGletS : meaningCodecS codecIntroGlet =
      Flat.val (.letIn (.loc [2, 1, 1]) (.binOp .add (.intLit 1) (.intLit 2))
        (.lam (.loc [1]) (.binOp .add (.var (.loc [1])) (.var (.loc [2, 1, 1]))))) := by
    obtain ⟨ν', hG⟩ := hGlet_eval targetS
    rw [meaningCodecS_of_up hG]
    change bindS
      (((VTable.empty : VTable MemoKey DS (DynCodeVal MemoKey DS)).addb 1 (.loc [2, 1, 1])
        (.inl (mkBinOpS .add (mkIntS 1) (mkIntS 2)))).ordered.map Prod.snd)
      (mkLamS (.loc [1]) (mkBinOpS .add (mkVarS (.loc [1])) (mkVarS (.loc [2, 1, 1]))))
      DMap.empty [] = _
    rw [vtable_singleton_ordered_eq (D := DS) (C := DynCodeVal MemoKey DS)]
    simp only [List.map_cons, List.map_nil, bindS_cons_inl, bindS_nil,
      mkLetS_apply, substS_apply, mkLamS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply,
      Flat.bindCPO_val, substEnvS_lookup_eq, DMap.lookup_insert_eq, DMap.lookup_empty]
    simp
  have hCletR_eval : ∀ v : Flat ℤ, meaningCodecR codecIntroClet v =
      Flat.bindCPO v (fun x => Flat.val (x + 3)) := by
    intro v
    rw [meaningCodecR_of_up (hClet_eval targetR)]
    change (mkLamR (.loc []) (t₁ := .int) (mkLetR (.loc [1]) (mkBinOpR .add (mkIntR 1) (mkIntR 2))
      (mkBinOpR .add (mkVarR (.loc []) .int) (mkVarR (.loc [1]) .int)))).toHom DMap.empty [] v = _
    rw [mkLamR_apply]
    simp only [mkLetR_apply, mkBinOpR_apply (op := .add), mkVarR_apply, mkIntR_apply,
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [] ≠ Name.loc [1] by simp),
      Flat.bindCPO_val, evalBinOpR_add]
    cases v <;> rfl
  have hGletR_eval : ∀ v : Flat ℤ, meaningCodecR codecIntroGlet v =
      Flat.bindCPO v (fun x => Flat.val (x + 3)) := by
    intro v
    obtain ⟨ν', hG⟩ := hGlet_eval targetR
    rw [meaningCodecR_of_up hG]
    change (bindR
      (((VTable.empty : VTable MemoKey DynDR (DynCodeVal MemoKey DynDR)).addb 1 (.loc [2, 1, 1])
        (.inl ⟨.int, mkBinOpR .add (mkIntR 1) (mkIntR 2)⟩)).ordered.map Prod.snd)
      (mkLamR (.loc [1]) (t₁ := .int) (mkBinOpR .add (mkVarR (.loc [1]) .int)
        (mkVarR (.loc [2, 1, 1]) .int)))).toHom DMap.empty [] v = _
    rw [vtable_singleton_ordered_eq (D := DynDR) (C := DynCodeVal MemoKey DynDR)]
    simp only [List.map_cons, List.map_nil, bindR_cons_inl, bindR_nil,
      mkLetR_apply, substR_apply]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply (op := .add), mkVarR_apply, mkIntR_apply,
      EnvR.lookupTy_insertTy_self, Flat.bindCPO_val, evalBinOpR_add]
    have hlk : ((substEnvR (.loc [2, 1, 1]) ∅
        (EnvR.insertTy DMap.empty (.loc [2, 1, 1]) .int (Flat.val (1 + 2)))).insertTy
        (.loc [1]) .int v).lookupTy (.loc [2, 1, 1]) .int = Flat.val (1 + 2) := by
      rw [EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [2, 1, 1] ≠ Name.loc [1] by simp),
        substEnvR_lookupTy_of_not_mem (Finset.notMem_empty _), EnvR.lookupTy_insertTy_self]
    rw [hlk]
    cases v <;> rfl
  refine ⟨⟨_, hCletS, by rw [BaseExpr.alphaEquiv_iff_bool]; simp [alphaVarRel_eq]⟩,
    ⟨_, hGletS, by rw [BaseExpr.alphaEquiv_iff_bool]; simp [alphaVarRel_eq]⟩,
    ?_, fun x => hCletR_eval (Flat.val x), hCletR_eval ⊥⟩
  apply ContinuousHom.ext; intro v
  rw [hCletR_eval v, hGletR_eval v]

/-! ### Section 2: §2.2 Pure `Codec` Examples (`ct1`, `csq`, `cgib5`, L633–655) -/

/-- §2.2 `ct1 := cint 1 +% cint 2` (`main.tex` L635, L641–643):
`M_R^R[ct1] = M_R[t1] = 3`, `M_R^S[ct1] = M_S[t1]`, and `M_R^{S,str}[ct1] = "(1+2)"`. -/
theorem meaningCodec_ct1 :
    meaningCodecR codecCt1 = meaningBaseR baseT1 ∧
    meaningCodecS codecCt1 = meaningBaseS baseT1 ∧
    meaningCodecStr codecCt1 = Flat.val "(1+2)" := by
  have hCt1 : ∀ (X : StageTarget),
      meaningCodec X codecCt1 = Lifted.up (X.mkBinOp .add (X.mkInt 1) (X.mkInt 2), DMap.empty) := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    change (evalCodec X (.cBinOp .add (.cint (.intLit 1)) (.cint (.intLit 2))) DMap.empty).toHom
      DMap.empty [] = _
    simp only [evalCodec_cBinOp, evalCodec_cint, evalCodec_intLit,
      mkCBinOpC_apply (op := .add), mkCIntC_apply, mkIntC_apply, Flat.bindCPO_val,
      Lifted.bind_up, hmL]
  have hR : meaningCodecR codecCt1 = Flat.val 3 := by
    rw [meaningCodecR_of_up (hCt1 targetR)]; rfl
  have hS : meaningCodecS codecCt1 = meaningBaseS baseT1 := by
    rw [meaningCodecS_of_up (hCt1 targetS)]; rfl
  refine ⟨hR, hS, ?_⟩
  rw [meaningCodecStr_eq, hS]
  change flatPretty (evalBaseS baseT1 DMap.empty []) = Flat.val "(1+2)"
  rw [← evalBaseStr_eq_pretty baseT1 DMap.empty []]
  exact meaningBaseS_t1.2

/-- §2.2 `csq := fnC x. x *% x` (`main.tex` L636, L643–646):
`M_R^R[csq] = M_R[sq]` and `M_R^S[csq]` is α-equivalent to `sq`. -/
theorem meaningCodec_csq :
    meaningCodecR codecCsq = meaningBaseR baseSq ∧
    (∃ e : BaseExpr, meaningCodecS codecCsq = Flat.val e ∧ e.AlphaEquiv baseSq.erase) := by
  have hCsq : ∀ (X : StageTarget),
      meaningCodec X codecCsq =
        Lifted.up (X.mkLam (.loc []) (t₁ := .int)
          (X.mkBinOp .mul (X.mkVar (.loc []) .int) (X.mkVar (.loc []) .int)), DMap.empty) := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    change (evalCodec X
      (.clam (srcVar "x") .int
        (.cBinOp .mul (.var (srcVar "x") (.code .int))
          (.var (srcVar "x") (.code .int)))) DMap.empty).toHom DMap.empty [] = _
    simp only [evalCodec_clam, evalCodec_cBinOp, evalCodec_var,
      mkCLamC_apply, mkCBinOpC_apply (op := .mul), mkVarC_apply,
      EnvC.lookupTy_insertTy_self, Lifted.bind_up, hmL]
  have hR : meaningCodecR codecCsq = meaningBaseR baseSq := by
    apply ContinuousHom.ext; intro v
    rw [meaningCodecR_of_up (hCsq targetR)]
    change (mkLamR (.loc []) (mkBinOpR .mul (mkVarR (.loc []) .int) (mkVarR (.loc []) .int))).toHom
      DMap.empty [] v =
      (evalBaseR (.lam (srcVar "x") .int
        (.binOp .mul (.var (srcVar "x") .int) (.var (srcVar "x") .int)))).toHom DMap.empty [] v
    simp only [evalBaseR_lam, evalBaseR_binOp, evalBaseR_var]
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkBinOpR_apply (op := .mul), mkVarR_apply, EnvR.lookupTy_insertTy_self]
  have hS : meaningCodecS codecCsq =
      Flat.val (.lam (.loc []) (.binOp .mul (.var (.loc [])) (.var (.loc [])))) := by
    rw [meaningCodecS_of_up (hCsq targetS)]
    simp [targetS_mkLam, targetS_mkBinOp, targetS_mkVar, mkLamS_apply, mkBinOpS_apply,
      mkVarS_apply, DMap.lookup_insert]
  refine ⟨hR, _, hS, ?_⟩
  rw [BaseExpr.alphaEquiv_iff_bool]
  change (BaseExpr.lam (.loc []) (.binOp .mul (.var (.loc [])) (.var (.loc [])))).alphaEquivBool []
    (.lam (srcVar "x") (.binOp .mul (.var (srcVar "x")) (.var (srcVar "x")))) = true
  simp [alphaVarRel_eq]

/-- §2.2 `cgib5` (`main.tex` L637–639, L649–652):
- `M_R^R[cgib5] = M_R[gib5]` (extensional equality on all `x, y : Flat ℤ`, including `⊥`);
- `M_R^S[cgib5]` is α-equivalent to the exact unrolled expression
  `λx. λy. (((y + x) + y) + (y + x)) + ((y + x) + y)` (L651). -/
theorem meaningCodec_cgib5 :
    meaningCodecR codecCgib5 = meaningBaseR baseGib5 ∧
    (∃ e : BaseExpr, meaningCodecS codecCgib5 = Flat.val e ∧
      e.AlphaEquiv (BaseExpr.lam (srcVar "x") (.lam (srcVar "y")
        (let ex := BaseExpr.var (srcVar "x")
         let ey := BaseExpr.var (srcVar "y")
         let e2 := BaseExpr.binOp .add ey ex
         let e3 := BaseExpr.binOp .add e2 ey
         let e4 := BaseExpr.binOp .add e3 e2
         BaseExpr.binOp .add e4 e3)))) := by
  have heval : ∀ (X : StageTarget),
      meaningCodec X codecCgib5 =
      Lifted.up (
        let ex := X.mkVar (.loc []) .int
        let ey := X.mkVar (.loc [1]) .int
        let e2 := X.mkBinOp .add ey ex
        let e3 := X.mkBinOp .add e2 ey
        let e4 := X.mkBinOp .add e3 e2
        X.mkLam (.loc []) (X.mkLam (.loc [1]) (X.mkBinOp .add e4 e3)),
        (DMap.empty : VMapX X)) := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
    let vy : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
    let vn : TypedCodec .int := .var (srcVar "n") .int
    let loopTy : CodecTy := .arrow .int (.code .int)
    let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
    let loopBody : TypedCodec loopTy :=
      .lam (srcVar "n") .int
        (.ite (.binOp .eq vn (.intLit 0)) vx
          (.ite (.binOp .eq vn (.intLit 1)) vy
            (.cBinOp .add
              (.app vloop (.binOp .sub vn (.intLit 1)))
              (.app vloop (.binOp .sub vn (.intLit 2))))))
    let ρxy : EnvC X :=
      EnvC.insertTy
        (EnvC.insertTy DMap.empty (srcVar "x") (.code .int)
          (Lifted.up (X.mkVar (.loc []) .int, DMap.empty)))
        (srcVar "y") (.code .int) (Lifted.up (X.mkVar (.loc [1]) .int, DMap.empty))
    let bs : List (Name × DynDC X) := [(srcVar "loop", ⟨loopTy, evalCodec X loopBody DMap.empty⟩)]
    let f : TC X loopTy := (letRecFixC bs [1, 1] ρxy).1
    have hfix : letRecStepC bs [1, 1] ρxy (letRecFixC bs [1, 1] ρxy) =
        letRecFixC bs [1, 1] ρxy := letRecFixC_eq bs [1, 1] ρxy
    have hf_eq : ∀ (n : ℤ) (ℓ : Loc), f (Flat.val n) ℓ =
        if decide (n = 0) then Lifted.up (X.mkVar (.loc []) .int, DMap.empty)
        else if decide (n = 1) then Lifted.up (X.mkVar (.loc [1]) .int, DMap.empty)
        else Lifted.bind (f (Flat.val (n - 1)) (3 :: 1 :: 3 :: 3 :: 1 :: ℓ)) fun p₁ =>
          Lifted.bind (f (Flat.val (n - 2)) (3 :: 2 :: 3 :: 3 :: 1 :: ℓ)) fun p₂ =>
            Lifted.up (X.mkBinOp .add p₁.1 p₂.1, VMap.merge p₁.2 p₂.2) := by
      intro n ℓ
      have h1 := congrArg (fun p : TupleC X bs => p.1 (Flat.val n) ℓ) hfix.symm
      dsimp only [f]; rw [h1, letRecStepC_eq]
      simp only [evalTupleC_cons, evalTupleC_nil, extendTupleC_cons, extendTupleC_nil,
        bs, loopBody, vx, vy, vn, vloop, loopTy, evalCodec_lam, evalCodec_ite, evalCodec_binOp,
        evalCodec_cBinOp, evalCodec_app, evalCodec_var, evalCodec_intLit, ρxy]
      rw [mkLamC_apply]
      simp only [mkIfC_apply, mkBinOpC_apply (op := .eq), mkBinOpC_apply (op := .sub),
        mkCBinOpC_apply (op := .add), mkAppC_apply, mkVarC_apply, mkIntC_apply,
        EnvC.lookupTy_insertTy_self,
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "n" by simp),
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "loop" by simp),
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "y" by simp),
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "y" ≠ srcVar "n" by simp),
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "y" ≠ srcVar "loop" by simp),
        EnvC.lookupTy_insertTy_of_ne _ (show srcVar "loop" ≠ srcVar "n" by simp),
        Flat.bindCPO_val, evalBinOpC_eq, evalBinOpC_sub]
    have h0 : ∀ ℓ, f (Flat.val 0) ℓ = Lifted.up (X.mkVar (.loc []) .int, DMap.empty) :=
      fun ℓ => by rw [hf_eq 0 ℓ]; rfl
    have h1 : ∀ ℓ, f (Flat.val 1) ℓ = Lifted.up (X.mkVar (.loc [1]) .int, DMap.empty) :=
      fun ℓ => by rw [hf_eq 1 ℓ]; rfl
    have h2 : ∀ ℓ, f (Flat.val 2) ℓ =
        Lifted.up (X.mkBinOp .add (X.mkVar (.loc [1]) .int) (X.mkVar (.loc []) .int),
          DMap.empty) := fun ℓ => by
      rw [hf_eq 2 ℓ]; simp [h1, h0, Lifted.bind_up, hmL]
    have h3 : ∀ ℓ, f (Flat.val 3) ℓ =
        Lifted.up (X.mkBinOp .add
          (X.mkBinOp .add (X.mkVar (.loc [1]) .int) (X.mkVar (.loc []) .int))
          (X.mkVar (.loc [1]) .int), DMap.empty) := fun ℓ => by
      rw [hf_eq 3 ℓ]; simp [h2, h1, Lifted.bind_up, hmL]
    have h4 : ∀ ℓ, f (Flat.val 4) ℓ =
        Lifted.up (X.mkBinOp .add
          (X.mkBinOp .add
            (X.mkBinOp .add (X.mkVar (.loc [1]) .int) (X.mkVar (.loc []) .int))
            (X.mkVar (.loc [1]) .int))
          (X.mkBinOp .add (X.mkVar (.loc [1]) .int) (X.mkVar (.loc []) .int)),
          DMap.empty) := fun ℓ => by
      rw [hf_eq 4 ℓ]; simp [h3, h2, Lifted.bind_up, hmL]
    have h5 : ∀ ℓ, f (Flat.val 5) ℓ =
        Lifted.up (
          let ex := X.mkVar (.loc []) .int
          let ey := X.mkVar (.loc [1]) .int
          let e2 := X.mkBinOp .add ey ex
          let e3 := X.mkBinOp .add e2 ey
          let e4 := X.mkBinOp .add e3 e2
          X.mkBinOp .add e4 e3, DMap.empty) := fun ℓ => by
      rw [hf_eq 5 ℓ]; simp [h4, h3, Lifted.bind_up, hmL]
    change (evalCodec X
      (.clam (srcVar "x") .int
        (.clam (srcVar "y") .int
          (.letRec (.cons (srcVar "loop") loopBody .nil)
            (.app vloop (.intLit 5))))) DMap.empty).toHom DMap.empty [] = _
    simp only [evalCodec_clam, evalCodec_letRec, evalCodecBinds_cons, evalCodecBinds_nil,
      evalCodec_app, evalCodec_intLit, mkCLamC_apply, mkLetRecC_apply, mkAppC_apply, mkIntC_apply]
    dsimp only [vloop]
    rw [evalCodec_var, mkVarC_apply]
    have hl : (extendTupleC bs (letRecFixC bs [1, 1] ρxy) ρxy).lookupTy
        (srcVar "loop") loopTy = f := by
      simp [bs, f, loopTy]
    change Lifted.bind (Lifted.bind
      (((extendTupleC bs (letRecFixC bs [1, 1] ρxy) ρxy).lookupTy (srcVar "loop") loopTy)
        (Flat.val 5) [3, 0, 1, 1])
      (fun p => Lifted.up (X.mkLam (.loc [1]) p.1, p.2)))
      (fun p => Lifted.up (X.mkLam (.loc []) p.1, p.2)) = _
    rw [hl, h5]
    rfl
  refine ⟨?_, ?_⟩
  · apply ContinuousHom.ext; intro vx; apply ContinuousHom.ext; intro vy
    rw [meaningCodecR_of_up (heval targetR)]
    change (mkLamR (.loc []) (mkLamR (.loc [1]) (
      let ex := mkVarR (.loc []) .int
      let ey := mkVarR (.loc [1]) .int
      let e2 := mkBinOpR .add ey ex
      let e3 := mkBinOpR .add e2 ey
      let e4 := mkBinOpR .add e3 e2
      mkBinOpR .add e4 e3))).toHom DMap.empty [] vx vy = meaningBaseR baseGib5 vx vy
    rw [mkLamR_apply, mkLamR_apply]
    simp only [mkBinOpR_apply (op := .add), mkVarR_apply, EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [] ≠ Name.loc [1] by simp)]
    cases vx with
    | bot =>
      change _ = meaningBaseR baseGib5 ⊥ vy
      rw [meaningBaseR_gib5_bot_left]
      cases vy <;> rfl
    | up a =>
      cases vy with
      | bot =>
        change _ = meaningBaseR baseGib5 (Flat.val a.val) ⊥
        rw [meaningBaseR_gib5_bot_right]; rfl
      | up b =>
        change _ = meaningBaseR baseGib5 (Flat.val a.val) (Flat.val b.val)
        rw [meaningBaseR_gib5 a.val b.val]
        simp only [Flat.bindCPO_up, evalBinOpR_add, Flat.val_eq_up]
        congr 1; ext; ring
  · have hS : meaningCodecS codecCgib5 =
        Flat.val (.lam (.loc []) (.lam (.loc [1])
          (let ex := BaseExpr.var (.loc [])
           let ey := BaseExpr.var (.loc [1])
           let e2 := BaseExpr.binOp .add ey ex
           let e3 := BaseExpr.binOp .add e2 ey
           let e4 := BaseExpr.binOp .add e3 e2
           BaseExpr.binOp .add e4 e3))) := by
      rw [meaningCodecS_of_up (heval targetS)]
      simp [targetS_mkLam, targetS_mkBinOp, targetS_mkVar, mkLamS_apply, mkBinOpS_apply,
        mkVarS_apply, DMap.lookup_insert, DMap.lookup_insert_of_ne]
    exact ⟨_, hS, by rw [BaseExpr.alphaEquiv_iff_bool]; simp [alphaVarRel_eq]⟩

/-! ### Section 3: §3.1 Duplication Worked Examples (L887–992) -/

/-- §3.1 duplication warm-up without `genlet` (`main.tex` L888–895):
produces `(((6+7)+20)*((6+7)+30))/100` under `S`, string `"((((6+7)+20)*((6+7)+30))/100)"`,
and `Flat.val 14` under `R`. -/
theorem meaningCodec_dupNoGenlet :
    meaningCodecS codecDupNoGenlet =
      Flat.val (.binOp .div
        (.binOp .mul
          (.binOp .add (.binOp .add (.intLit 6) (.intLit 7)) (.intLit 20))
          (.binOp .add (.binOp .add (.intLit 6) (.intLit 7)) (.intLit 30)))
        (.intLit 100)) ∧
    meaningCodecStr codecDupNoGenlet = Flat.val "((((6+7)+20)*((6+7)+30))/100)" ∧
    meaningCodecR codecDupNoGenlet = Flat.val 14 := by
  have hmean : ∀ (X : StageTarget),
      meaningCodec X codecDupNoGenlet =
      Lifted.up (X.bindTable VTable.empty
        (X.mkBinOp .div
          (X.mkBinOp .mul
            (X.mkBinOp .add (X.mkBinOp .add (X.mkInt 6) (X.mkInt 7)) (X.mkInt 20))
            (X.mkBinOp .add (X.mkBinOp .add (X.mkInt 6) (X.mkInt 7)) (X.mkInt 30)))
          (X.mkInt 100)), (DMap.empty : VMapX X).erase []) := by
    intro X
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    change (evalCodec X
      (.letLocus (srcVar "l")
        (.letIn (srcVar "x") (.cBinOp .add (.cint (.intLit 6)) (.cint (.intLit 7)))
          (.cBinOp .div
            (.cBinOp .mul
              (.cBinOp .add (.var (srcVar "x") (.code .int)) (.cint (.intLit 20)))
              (.cBinOp .add (.var (srcVar "x") (.code .int)) (.cint (.intLit 30))))
            (.cint (.intLit 100))))) DMap.empty).toHom DMap.empty [] = _
    simp only [evalCodec_letLocus, evalCodec_letIn, evalCodec_cBinOp, evalCodec_cint,
      evalCodec_intLit, evalCodec_var, mkLetLocusC_apply, mkLetC_apply,
      mkCBinOpC_apply (op := .add), mkCBinOpC_apply (op := .mul), mkCBinOpC_apply (op := .div),
      mkCIntC_apply, mkIntC_apply, mkVarC_apply, EnvC.lookupTy_insertTy_self,
      Flat.bindCPO_val, Lifted.bind_up, hmL, VMap.lookupOrEmpty_empty]
  have hS : meaningCodecS codecDupNoGenlet =
      Flat.val (.binOp .div
        (.binOp .mul
          (.binOp .add (.binOp .add (.intLit 6) (.intLit 7)) (.intLit 20))
          (.binOp .add (.binOp .add (.intLit 6) (.intLit 7)) (.intLit 30)))
        (.intLit 100)) := by
    rw [meaningCodecS_of_up (hmean targetS)]
    have hord : (VTable.empty : VTableX targetS).ordered = [] := by
      have : (VTable.empty : VTableX targetS).orderedKeys = [] :=
        vtable_orderedKeys_eq_list _ [] (by simp) (by simp [VTable.binds_empty]) (by simp)
      rw [VTable.ordered_eq, this]; rfl
    change bindS ((VTable.empty : VTableX targetS).ordered.map Prod.snd) _ DMap.empty [] = _
    rw [hord]; rfl
  have hStr : meaningCodecStr codecDupNoGenlet = Flat.val "((((6+7)+20)*((6+7)+30))/100)" := by
    rw [meaningCodecStr_eq, hS]; rfl
  have hR : meaningCodecR codecDupNoGenlet = Flat.val 14 := by
    rw [meaningCodecR_of_up (hmean targetR)]
    have hord : (VTable.empty : VTableX targetR).ordered = [] := by
      have : (VTable.empty : VTableX targetR).orderedKeys = [] :=
        vtable_orderedKeys_eq_list _ [] (by simp) (by simp [VTable.binds_empty]) (by simp)
      rw [VTable.ordered_eq, this]; rfl
    change (bindR (t := .int) ((VTable.empty : VTableX targetR).ordered.map Prod.snd) _).toHom
      DMap.empty [] = Flat.val 14
    rw [hord]; rfl
  exact ⟨hS, hStr, hR⟩

/-- §3.1 worked 3-`genlet` example (`main.tex` L899–992):
verifies all four intermediate dependency relations `v₂.rel`, `v₄.rel`, `v₆.rel`, `v₅.rel`
(L932, L947, L959, L972), the exact let-inserted AST `let a = 6+7 in let b = a+20 in let c = a+30
in (b*c)/100` (L981–991), and `M_R^R = Flat.val 14` matching `codecDupNoGenlet`. -/
theorem meaningCodec_dupWithGenlet :
    (let v2 : VTableX targetS :=
       (VTable.empty : VTableX targetS).addb 1 (.loc [1, 1])
         (.inl (mkBinOpS .add (mkIntS 6) (mkIntS 7)))
     let v4 : VTableX targetS :=
       v2.addb 2 (.loc [1, 1, 2, 1]) (.inl (mkBinOpS .add (mkVarS (.loc [1, 1])) (mkIntS 20)))
     let v6 : VTableX targetS :=
       v2.addb 3 (.loc [2, 1, 2, 1]) (.inl (mkBinOpS .add (mkVarS (.loc [1, 1])) (mkIntS 30)))
     let v5 : VTableX targetS := v4.mergeTable v6
     v2.rel = {(1, 1)} ∧
     v4.rel = {(2, 2), (1, 1), (1, 2)} ∧
     v6.rel = {(3, 3), (1, 1), (1, 3)} ∧
     v5.rel = {(3, 3), (2, 2), (1, 1), (1, 3), (1, 2), (2, 3)}) ∧
    (∃ e : BaseExpr, meaningCodecS codecDupWithGenlet = Flat.val e ∧
      e.AlphaEquiv (BaseExpr.letIn (srcVar "a") (.binOp .add (.intLit 6) (.intLit 7))
        (.letIn (srcVar "b") (.binOp .add (.var (srcVar "a")) (.intLit 20))
          (.letIn (srcVar "c") (.binOp .add (.var (srcVar "a")) (.intLit 30))
            (.binOp .div (.binOp .mul (.var (srcVar "b")) (.var (srcVar "c"))) (.intLit 100)))))) ∧
    meaningCodecR codecDupWithGenlet = Flat.val 14 := by
  have hstep : ∀ (X : StageTarget),
      let ℓ2 : Loc := [1, 1]
      let ℓ4 : Loc := [1, 1, 2, 1]
      let ℓ6 : Loc := [2, 1, 2, 1]
      let d3 := X.mkBinOp .add (X.mkInt 6) (X.mkInt 7)
      let d4 := X.mkBinOp .add (X.mkVar (.loc ℓ2) .int) (X.mkInt 20)
      let d6 := X.mkBinOp .add (X.mkVar (.loc ℓ2) .int) (X.mkInt 30)
      let v2 : VTableX X := (VTable.empty : VTableX X).addb 1 (.loc ℓ2) (.inl (X.toDyn d3))
      let v4 : VTableX X := v2.addb 2 (.loc ℓ4) (.inl (X.toDyn d4))
      let v6 : VTableX X := v2.addb 3 (.loc ℓ6) (.inl (X.toDyn d6))
      let v5 : VTableX X := v4.mergeTable v6
      v2.rel = {(1, 1)} ∧
      v4.rel = {(2, 2), (1, 1), (1, 2)} ∧
      v6.rel = {(3, 3), (1, 1), (1, 3)} ∧
      v5.rel = {(3, 3), (2, 2), (1, 1), (1, 3), (1, 2), (2, 3)} ∧
      v5.ordered =
        [(1, ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩),
         (2, ⟨.loc ℓ4, .inl (X.toDyn d4), ∅⟩),
         (3, ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩)] ∧
      meaningCodec X codecDupWithGenlet =
        Lifted.up (X.bindTable v5
          (X.mkBinOp .div (X.mkBinOp .mul (X.mkVar (.loc ℓ4) .int) (X.mkVar (.loc ℓ6) .int))
            (X.mkInt 100)), (VMap.singleton [] v5).erase []) := by
    intro X ℓ2 ℓ4 ℓ6 d3 d4 d6 v2 v4 v6 v5
    have hmL : ∀ ν : VMapX X, VMap.merge DMap.empty ν = ν := VMap.merge_empty_left
    have hmR : ∀ ν : VMapX X, VMap.merge ν DMap.empty = ν := VMap.merge_empty_right
    have hv2_eq : v2 = ⟨{(1, 1)}, DMap.empty.insert 1 ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩⟩ := by
      dsimp only [v2]
      rw [VTable.addb_of_none (show (VTable.empty : VTableX X).binds.lookup 1 = none from rfl)]
      simp [VTable.rel_empty, VTable.binds_empty, VTable.relDom_eq]
    have hv2_rel : v2.rel = {(1, 1)} := by rw [hv2_eq]
    have hv2_lk : ∀ k, v2.binds.lookup k =
        if k = 1 then some ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩ else none := fun k => by
      rw [hv2_eq]; by_cases h1 : k = 1 <;> simp [h1, DMap.lookup_insert_of_ne]
    have hv4_eq : v4 =
        ⟨{(2, 2), (1, 1), (1, 2)}, v2.binds.insert 2 ⟨.loc ℓ4, .inl (X.toDyn d4), ∅⟩⟩ := by
      have h2 : v2.binds.lookup 2 = none := by simp [hv2_lk]
      dsimp only [v4]; rw [VTable.addb_of_none h2]
      congr 1; simp only [VTable.relDom_eq, hv2_rel]; decide
    have hv4_rel : v4.rel = {(2, 2), (1, 1), (1, 2)} := by rw [hv4_eq]
    have hv6_eq : v6 =
        ⟨{(3, 3), (1, 1), (1, 3)}, v2.binds.insert 3 ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩⟩ := by
      have h3 : v2.binds.lookup 3 = none := by simp [hv2_lk]
      dsimp only [v6]; rw [VTable.addb_of_none h3]
      congr 1; simp only [VTable.relDom_eq, hv2_rel]; decide
    have hv6_rel : v6.rel = {(3, 3), (1, 1), (1, 3)} := by rw [hv6_eq]
    have hv6_lk : ∀ k, v6.binds.lookup k =
        if k = 3 then some ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩
        else if k = 1 then some ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩ else none := fun k => by
      rw [hv6_eq]
      by_cases hk3 : k = 3
      · subst hk3; simp
      · simp [DMap.lookup_insert_of_ne hk3, hv2_lk, hk3]
    have hv6_dom : v6.binds.dom = ({1, 3} : Finset ℤ) := by
      ext k; rw [dmap_mem_dom_iff_lookup, hv6_lk]
      by_cases h3 : k = 3 <;> by_cases h1 : k = 1 <;> simp [h3, h1]
    have hv6_ord : v6.ordered =
        [(1, ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩), (3, ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩)] := by
      have ho : v6.orderedKeys = [1, 3] :=
        vtable_orderedKeys_by_ranks v6 [1, 3] {(3, 3), (1, 1), (1, 3)}
          (by decide) (by rw [hv6_dom]; decide) hv6_rel (by decide)
      rw [VTable.ordered_eq, ho]; simp [hv6_lk]
    have hv4_lk : ∀ k, v4.binds.lookup k =
        if k = 2 then some ⟨.loc ℓ4, .inl (X.toDyn d4), ∅⟩
        else if k = 1 then some ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩ else none := fun k => by
      rw [hv4_eq]
      by_cases hk2 : k = 2
      · subst hk2; simp
      · simp [DMap.lookup_insert_of_ne hk2, hv2_lk, hk2]
    have hv5_step :
        v5 =
          ⟨{(3, 3), (2, 2), (1, 1), (1, 3), (1, 2), (2, 3)},
           (v4.binds.insert 1 ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩).insert 3
             ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩⟩ := by
      dsimp only [v5]; rw [vtable_mergeTable_eq, hv6_ord]
      simp only [List.foldl_cons, List.foldl_nil]
      have h1 : v4.binds.lookup 1 = some ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩ := by simp [hv4_lk]
      rw [VTable.addClass_of_some h1]
      have h3 : (v4.binds.insert 1
          ⟨.loc ℓ2, .inl (X.toDyn d3),
            ∅ ∪ (Insert.insert (Name.loc ℓ2) (∅ : Finset Name)).erase (Name.loc ℓ2)⟩).lookup 3 =
          none := by
        rw [DMap.lookup_insert_of_ne (show (3 : ℤ) ≠ 1 by decide)]; simp [hv4_lk]
      rw [VTable.addClass_of_none h3]
      simp only [Finset.empty_union, Finset.erase_insert_eq_erase, Finset.erase_empty]
      congr 1; simp only [VTable.relDom_eq, hv4_rel]; decide
    have hv5_rel : v5.rel = {(3, 3), (2, 2), (1, 1), (1, 3), (1, 2), (2, 3)} := by rw [hv5_step]
    have hv5_lk : ∀ k, v5.binds.lookup k =
        if k = 3 then some ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩
        else if k = 1 then some ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩
        else if k = 2 then some ⟨.loc ℓ4, .inl (X.toDyn d4), ∅⟩ else none := fun k => by
      rw [hv5_step]
      by_cases hk3 : k = 3
      · subst hk3; simp
      · rw [DMap.lookup_insert_of_ne hk3]
        by_cases hk1 : k = 1
        · subst hk1; simp [hk3]
        · rw [DMap.lookup_insert_of_ne hk1, hv4_lk]
          by_cases hk2 : k = 2 <;> simp [hk3, hk1, hk2]
    have hv5_dom : v5.binds.dom = ({1, 2, 3} : Finset ℤ) := by
      ext k; rw [dmap_mem_dom_iff_lookup, hv5_lk]
      by_cases h3 : k = 3 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp [h3, h1, h2]
    have hv5_ord : v5.ordered =
        [(1, ⟨.loc ℓ2, .inl (X.toDyn d3), ∅⟩),
         (2, ⟨.loc ℓ4, .inl (X.toDyn d4), ∅⟩),
         (3, ⟨.loc ℓ6, .inl (X.toDyn d6), ∅⟩)] := by
      have ho : v5.orderedKeys = [1, 2, 3] :=
        vtable_orderedKeys_by_ranks v5 [1, 2, 3]
          {(3, 3), (2, 2), (1, 1), (1, 3), (1, 2), (2, 3)}
          (by decide) (by rw [hv5_dom]; decide) hv5_rel (by decide)
      rw [VTable.ordered_eq, ho]; simp [hv5_lk]
    have hmeaning : meaningCodec X codecDupWithGenlet =
        Lifted.up (X.bindTable (t := .int) v5
          (X.mkBinOp .div (X.mkBinOp .mul (X.mkVar (.loc ℓ4) .int) (X.mkVar (.loc ℓ6) .int))
            (X.mkInt 100)), (VMap.singleton [] v5).erase []) := by
      change (evalCodec X
        (.letLocus (srcVar "l")
          (.letIn (srcVar "x")
            (.genlet (srcVar "l") (.intLit 1)
              (.cBinOp .add (.cint (.intLit 6)) (.cint (.intLit 7))))
            (.cBinOp .div
              (.cBinOp .mul
                (.genlet (srcVar "l") (.intLit 2)
                  (.cBinOp .add (.var (srcVar "x") (.code .int)) (.cint (.intLit 20))))
                (.genlet (srcVar "l") (.intLit 3)
                  (.cBinOp .add (.var (srcVar "x") (.code .int)) (.cint (.intLit 30)))))
              (.cint (.intLit 100))))) DMap.empty).toHom DMap.empty [] = _
      simp only [evalCodec_letLocus, evalCodec_letIn, evalCodec_genlet, evalCodec_cBinOp,
        evalCodec_cint, evalCodec_intLit, evalCodec_var,
        mkLetLocusC_apply, mkLetC_apply, mkGenLetC_apply,
        mkCBinOpC_apply (op := .div), mkCBinOpC_apply (op := .mul), mkCBinOpC_apply (op := .add),
        mkCIntC_apply, mkIntC_apply, mkVarC_apply, DMap.lookup_insert, EnvC.lookupTy_insertTy_self,
        Flat.bindCPO_val, Lifted.bind_up, hmR]
      have hmerge_sing : ∀ (t₁ t₂ : VTableX X),
          VMap.merge (DMap.insert ([] : Loc) t₁ DMap.empty)
            (DMap.insert ([] : Loc) t₂ DMap.empty) =
            VMap.singleton [] (t₁.mergeTable t₂) := by
        intro t₁ t₂; apply DMap.ext_lookup; intro l
        rw [VMap.lookup_merge]
        by_cases hl : l = []
        · subst hl; simp
        · simp [VMap.lookup_singleton_ne hl, DMap.lookup_insert_of_ne hl]
      have hins_self : ∀ (t₁ t₂ : VTableX X),
          DMap.insert ([] : Loc) t₂ (DMap.insert ([] : Loc) t₁ DMap.empty) =
            DMap.insert ([] : Loc) t₂ DMap.empty := by
        intro t₁ t₂; apply DMap.ext_lookup; intro l
        by_cases hl : l = []
        · subst hl; simp
        · simp [DMap.lookup_insert_of_ne hl]
      simp only [VMap.lookupOrEmpty_eq, DMap.lookup_empty, DMap.lookup_insert,
        Option.getD_none, Option.getD_some, hins_self]
      rw [hmerge_sing, VMap.lookup_singleton_self, Option.getD_some]
    exact ⟨hv2_rel, hv4_rel, hv6_rel, hv5_rel, hv5_ord, hmeaning⟩
  obtain ⟨hr2, hr4, hr6, hr5, hordS, hmeanS⟩ := hstep targetS
  obtain ⟨_, _, _, _, hordR, hmeanR⟩ := hstep targetR
  refine ⟨⟨hr2, hr4, hr6, hr5⟩, ?_, ?_⟩
  · have hS : meaningCodecS codecDupWithGenlet =
        Flat.val (.letIn (.loc [1, 1]) (.binOp .add (.intLit 6) (.intLit 7))
          (.letIn (.loc [1, 1, 2, 1]) (.binOp .add (.var (.loc [1, 1])) (.intLit 20))
            (.letIn (.loc [2, 1, 2, 1]) (.binOp .add (.var (.loc [1, 1])) (.intLit 30))
              (.binOp .div
                (.binOp .mul (.var (.loc [1, 1, 2, 1])) (.var (.loc [2, 1, 2, 1])))
                (.intLit 100))))) := by
      have hbt : targetS.bindTable (t := .int) _
            (targetS.mkBinOp .div
              (targetS.mkBinOp .mul (targetS.mkVar (.loc [1, 1, 2, 1]) .int)
                (targetS.mkVar (.loc [2, 1, 2, 1]) .int))
              (targetS.mkInt 100)) =
          bindS (C := DynCodeVal MemoKey targetS.DynCode)
            [⟨.loc [1, 1], .inl (mkBinOpS .add (mkIntS 6) (mkIntS 7)), ∅⟩,
             ⟨.loc [1, 1, 2, 1], .inl (mkBinOpS .add (mkVarS (.loc [1, 1])) (mkIntS 20)), ∅⟩,
             ⟨.loc [2, 1, 2, 1], .inl (mkBinOpS .add (mkVarS (.loc [1, 1])) (mkIntS 30)), ∅⟩]
            (mkBinOpS .div
              (mkBinOpS .mul (mkVarS (.loc [1, 1, 2, 1])) (mkVarS (.loc [2, 1, 2, 1])))
              (mkIntS 100)) :=
        congrArg
          (fun l : List (MemoKey × VClass targetS.DynCode (DynCodeVal MemoKey targetS.DynCode)) =>
            bindS (C := DynCodeVal MemoKey targetS.DynCode) (l.map Prod.snd)
              (mkBinOpS .div
                (mkBinOpS .mul (mkVarS (.loc [1, 1, 2, 1])) (mkVarS (.loc [2, 1, 2, 1])))
                (mkIntS 100))) hordS
      rw [meaningCodecS_of_up hmeanS, hbt]
      simp only [bindS_cons_inl, bindS_nil,
        mkLetS_apply, substS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply,
        Flat.bindCPO_val, substEnvS_lookup_eq, DMap.lookup_insert_eq, DMap.lookup_empty]
      simp
    exact ⟨_, hS, by rw [BaseExpr.alphaEquiv_iff_bool]; simp [alphaVarRel_eq]⟩
  · have hbt : targetR.bindTable (t := .int) _
          (targetR.mkBinOp .div
            (targetR.mkBinOp .mul (targetR.mkVar (.loc [1, 1, 2, 1]) .int)
              (targetR.mkVar (.loc [2, 1, 2, 1]) .int))
            (targetR.mkInt 100)) =
        bindR (C := DynCodeVal MemoKey targetR.DynCode)
          [⟨.loc [1, 1], .inl ⟨.int, mkBinOpR .add (mkIntR 6) (mkIntR 7)⟩, ∅⟩,
           ⟨.loc [1, 1, 2, 1],
             .inl ⟨.int, mkBinOpR .add (mkVarR (.loc [1, 1]) .int) (mkIntR 20)⟩, ∅⟩,
           ⟨.loc [2, 1, 2, 1],
             .inl ⟨.int, mkBinOpR .add (mkVarR (.loc [1, 1]) .int) (mkIntR 30)⟩, ∅⟩]
          (mkBinOpR .div
            (mkBinOpR .mul (mkVarR (.loc [1, 1, 2, 1]) .int) (mkVarR (.loc [2, 1, 2, 1]) .int))
            (mkIntR 100)) :=
      congrArg
        (fun l : List (MemoKey × VClass targetR.DynCode (DynCodeVal MemoKey targetR.DynCode)) =>
          bindR (C := DynCodeVal MemoKey targetR.DynCode) (l.map Prod.snd)
            (mkBinOpR .div
              (mkBinOpR .mul (mkVarR (.loc [1, 1, 2, 1]) .int) (mkVarR (.loc [2, 1, 2, 1]) .int))
              (mkIntR 100))) hordR
    rw [meaningCodecR_of_up hmeanR, hbt]
    simp only [bindR_cons_inl, bindR_nil,
      mkLetR_apply, substR_apply, mkBinOpR_apply (op := .div), mkBinOpR_apply (op := .mul),
      mkBinOpR_apply (op := .add), mkVarR_apply, mkIntR_apply, Flat.bindCPO_val,
      evalBinOpR_add, evalBinOpR_mul, evalBinOpR_div,
      substEnvR_lookupTy_of_not_mem (Finset.notMem_empty _),
      EnvR.lookupTy_insertTy_self,
      EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [1, 1] ≠ Name.loc [1, 1, 2, 1] by simp),
      EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [1, 1, 2, 1] ≠ Name.loc [2, 1, 2, 1] by simp)]
    rfl

end

end Papers.arxiv_2201_00495
