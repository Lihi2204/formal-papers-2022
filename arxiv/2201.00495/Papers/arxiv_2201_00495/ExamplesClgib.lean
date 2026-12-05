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
import Mathlib.Tactic.Ring

/-!
# Worked `clgib5` and Scope-Extrusion Examples (§3, §3.1)

This module proves the exact `R` and `S` denotations of the paper's memoizing let-insertion
Gibonacci generator `clgib5` (`main.tex` L673–712) and its scope-extruded variant
`clgib5Extruded` (`main.tex` L1000–1002):

## Main results

* `meaningCodecR_clgib5`: `M_R^R[clgib5] = M_R[gib5]` (`main.tex` L704), full extensional
  equality on all `x, y : Flat ℤ` (including `⊥`) under call-site Böhm-tree location passing.
* `meaningCodecS_clgib5`: `M_R^S[clgib5]` produces an AST α-equivalent to
  `fnx.fny. let z = y in let u = x in let v = z + u in let w = v + z in let x6 = w + v in x6 + w`
  (`main.tex` L707–709).
* `meaningCodec_clgib5Extruded`: moving `let locus l` above `fnC y` produces generated code with
  unbound variable `Name.loc [1, 1] ∈ e.fv` under `S`, and evaluates to `⊥` under `R` on all
  integer arguments (`main.tex` L1000–1002).
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

private def clgStepL (ℓ : Loc) : Loc := 3 :: 2 :: 1 :: 3 :: 3 :: 1 :: ℓ
private def clgStepR (ℓ : Loc) : Loc := 3 :: 2 :: 2 :: 3 :: 3 :: 1 :: ℓ
private def clgVarL (ℓ : Loc) : Name := .loc (1 :: 3 :: 3 :: 1 :: ℓ)
private def clgVarR (ℓ : Loc) : Name := .loc (2 :: 3 :: 3 :: 1 :: ℓ)

private def clgP1 (ℓ5 : Loc) : Name := clgVarL (clgStepL (clgStepL (clgStepL ℓ5)))
private def clgP0 (ℓ5 : Loc) : Name := clgVarR (clgStepL (clgStepL (clgStepL ℓ5)))
private def clgP2 (ℓ5 : Loc) : Name := clgVarL (clgStepL (clgStepL ℓ5))
private def clgP3 (ℓ5 : Loc) : Name := clgVarL (clgStepL ℓ5)
private def clgP4 (ℓ5 : Loc) : Name := clgVarL ℓ5
private def clgA13 (ℓ5 : Loc) : Name := clgVarR (clgStepL (clgStepL ℓ5))
private def clgA24 (ℓ5 : Loc) : Name := clgVarR (clgStepL ℓ5)
private def clgA35 (ℓ5 : Loc) : Name := clgVarR ℓ5

private def clgAl1 (ℓ5 : Loc) : Finset Name :=
  {clgA13 ℓ5, clgVarL (clgStepR (clgStepL ℓ5)),
   clgVarL (clgStepL (clgStepR ℓ5)), clgVarR (clgStepR ℓ5)}

private def clgAl0 (ℓ5 : Loc) : Finset Name :=
  {clgVarR (clgStepR (clgStepL ℓ5)), clgVarR (clgStepL (clgStepR ℓ5))}

private def clgAl2 (ℓ5 : Loc) : Finset Name :=
  {clgA24 ℓ5, clgVarL (clgStepR ℓ5)}

private def clgAl3 (ℓ5 : Loc) : Finset Name := {clgA35 ℓ5}

private theorem loc_prefix_ne {a b : Loc} (hab : a ≠ b) (ℓ : Loc) :
    Name.loc (a ++ ℓ) ≠ Name.loc (b ++ ℓ) :=
  fun h => hab (List.append_cancel_right (name_loc_inj.mp h))

private theorem lifted_bind_up_comp {α β γ : Type*} (x : Lifted α) (f : α → β) (g : β → Lifted γ) :
    Lifted.bind (Lifted.bind x fun a => Lifted.up (f a)) g = Lifted.bind x fun a => g (f a) := by
  cases x <;> rfl

/-- Shared parametric evaluation of the inner `let rec loop ... in loop 5` body of `clgib5`
and `clgib5Extruded` for any stage target `X`, locus address `locL`, code variables `vx, vy`,
and evaluation location `ℓTop`. -/
private theorem evalClgib5Inner (X : StageTarget) (locL ℓTop : Loc)
    (vx vy : X.CodeVal .int) :
    let vxc : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
    let vyc : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
    let vn : TypedCodec .int := .var (srcVar "n") .int
    let loopTy : CodecTy := .arrow .int (.code .int)
    let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
    let loopBody : TypedCodec loopTy :=
      .lam (srcVar "n") .int
        (.ite (.binOp .eq vn (.intLit 0)) vxc
          (.ite (.binOp .eq vn (.intLit 1)) vyc
            (.cBinOp .add
              (.genlet (srcVar "l") (.binOp .sub vn (.intLit 1))
                (.app vloop (.binOp .sub vn (.intLit 1))))
              (.genlet (srcVar "l") (.binOp .sub vn (.intLit 2))
                (.app vloop (.binOp .sub vn (.intLit 2)))))))
    let ρxy : EnvC X :=
      EnvC.insertTy
        (EnvC.insertTy DMap.empty (srcVar "x") (.code .int) (Lifted.up (vx, DMap.empty)))
        (srcVar "y") (.code .int) (Lifted.up (vy, DMap.empty))
    let σ : LocusEnv := DMap.insert (srcVar "l") locL DMap.empty
    let ℓ5 : Loc := 3 :: 0 :: ℓTop
    ∃ tbl : VTableX X,
      (evalCodec X (.letRec (.cons (srcVar "loop") loopBody .nil) (.app vloop (.intLit 5)))
        σ).toHom ρxy ℓTop =
        Lifted.up (X.mkBinOp .add (X.mkVar (clgP4 ℓ5) .int) (X.mkVar (clgA35 ℓ5) .int),
          VMap.singleton locL tbl) ∧
      tbl.ordered =
        [(1, ⟨clgP1 ℓ5, .inl (X.toDyn vy), clgAl1 ℓ5⟩),
         (0, ⟨clgP0 ℓ5, .inl (X.toDyn vx), clgAl0 ℓ5⟩),
         (2, ⟨clgP2 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP1 ℓ5) .int) (X.mkVar (clgP0 ℓ5) .int))),
           clgAl2 ℓ5⟩),
         (3, ⟨clgP3 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP2 ℓ5) .int) (X.mkVar (clgA13 ℓ5) .int))),
           clgAl3 ℓ5⟩),
         (4, ⟨clgP4 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP3 ℓ5) .int) (X.mkVar (clgA24 ℓ5) .int))),
           ∅⟩)] := by
  intro vxc vyc vn loopTy vloop loopBody ρxy σ ℓ5
  let bs : List (Name × DynDC X) := [(srcVar "loop", ⟨loopTy, evalCodec X loopBody σ⟩)]
  let f : TC X loopTy := (letRecFixC bs ℓTop ρxy).1
  have hfix : letRecStepC bs ℓTop ρxy (letRecFixC bs ℓTop ρxy) =
      letRecFixC bs ℓTop ρxy := letRecFixC_eq bs ℓTop ρxy
  have hσ : σ.lookup (srcVar "l") = some locL := by simp [σ]
  have hf_eq : ∀ (n : ℤ) (ℓ : Loc), f (Flat.val n) ℓ =
      if decide (n = 0) then Lifted.up (vx, DMap.empty)
      else if decide (n = 1) then Lifted.up (vy, DMap.empty)
      else
        Lifted.bind (f (Flat.val (n - 1)) (clgStepL ℓ)) fun p₁ =>
          Lifted.bind (f (Flat.val (n - 2)) (clgStepR ℓ)) fun p₂ =>
            Lifted.up (
              X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int),
              VMap.merge
                (p₁.2.insert locL (VTable.addb (n - 1) (clgVarL ℓ)
                  (.inl (X.toDyn p₁.1)) (VMap.lookupOrEmpty p₁.2 locL)))
                (p₂.2.insert locL (VTable.addb (n - 2) (clgVarR ℓ)
                  (.inl (X.toDyn p₂.1)) (VMap.lookupOrEmpty p₂.2 locL)))) := by
    intro n ℓ
    have h1 := congrArg (fun p : TupleC X bs => p.1 (Flat.val n) ℓ) hfix.symm
    dsimp only [f]; rw [h1]
    simp only [letRecStepC_eq, evalTupleC_cons, evalTupleC_nil, extendTupleC_cons,
      extendTupleC_nil, bs, loopBody, vxc, vyc, vn, vloop, loopTy,
      evalCodec_lam, evalCodec_ite, evalCodec_binOp, evalCodec_cBinOp, evalCodec_genlet,
      evalCodec_app, evalCodec_var, evalCodec_intLit, ρxy]
    rw [mkLamC_apply]
    simp only [mkIfC_apply, mkBinOpC_apply (op := .eq), mkBinOpC_apply (op := .sub),
      mkCBinOpC_apply (op := .add), mkGenLetC_apply, mkAppC_apply, mkVarC_apply, mkIntC_apply,
      hσ, EnvC.lookupTy_insertTy_self,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "loop" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "y" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "y" ≠ srcVar "n" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "y" ≠ srcVar "loop" by simp),
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "loop" ≠ srcVar "n" by simp),
      Flat.bindCPO_val, evalBinOpC_eq, evalBinOpC_sub, lifted_bind_up_comp]
    rfl
  have hmerge_sing : ∀ (t₁ t₂ : VTableX X),
      VMap.merge (DMap.insert locL t₁ DMap.empty) (DMap.insert locL t₂ DMap.empty) =
        VMap.singleton locL (t₁.mergeTable t₂) := by
    intro t₁ t₂; apply DMap.ext_lookup; intro l
    rw [VMap.lookup_merge]
    by_cases hl : l = locL
    · subst hl; simp
    · simp [VMap.lookup_singleton_ne hl, DMap.lookup_insert_of_ne hl]
  have hins_sing : ∀ (t₁ t₂ : VTableX X),
      DMap.insert locL t₂ (VMap.singleton locL t₁) = DMap.insert locL t₂ DMap.empty := by
    intro t₁ t₂; apply DMap.ext_lookup; intro l
    by_cases hl : l = locL
    · subst hl; simp
    · simp [VMap.lookup_singleton_ne hl, DMap.lookup_insert_of_ne hl]
  have hlk_sing : ∀ (t : VTableX X), VMap.lookupOrEmpty (VMap.singleton locL t) locL = t :=
    VMap.lookupOrEmpty_singleton_self locL
  have hf0 : ∀ ℓ, f (Flat.val 0) ℓ = Lifted.up (vx, DMap.empty) :=
    fun ℓ => by rw [hf_eq 0 ℓ]; rfl
  have hf1 : ∀ ℓ, f (Flat.val 1) ℓ = Lifted.up (vy, DMap.empty) :=
    fun ℓ => by rw [hf_eq 1 ℓ]; rfl
  let t2 (ℓ : Loc) : VTableX X :=
    ((VTable.empty : VTableX X).addb 1 (clgVarL ℓ) (.inl (X.toDyn vy))).mergeTable
      ((VTable.empty : VTableX X).addb 0 (clgVarR ℓ) (.inl (X.toDyn vx)))
  have ht2_eq : ∀ ℓ, t2 ℓ = ⟨{(1, 1), (0, 0), (1, 0)},
      (DMap.empty.insert 1 ⟨clgVarL ℓ, .inl (X.toDyn vy), ∅⟩).insert 0
        ⟨clgVarR ℓ, .inl (X.toDyn vx), ∅⟩⟩ := fun ℓ => by
    dsimp only [t2]; rw [vtable_mergeTable_eq, vtable_singleton_ordered_eq]
    simp only [List.foldl_cons, List.foldl_nil]
    have h0 : (VTable.empty : VTableX X).binds.lookup 1 = none := by simp
    rw [VTable.addb_of_none h0]
    rw [VTable.addClass_of_none (k := 0)
      (by simp [DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 1 by decide)])]
    simp only [VTable.rel_empty, VTable.binds_empty, Finset.erase_empty]
    congr 1
  have ht2_rel : ∀ ℓ, (t2 ℓ).rel = ({(1, 1), (0, 0), (1, 0)} : Finset (ℤ × ℤ)) := fun ℓ => by
    rw [ht2_eq]
  have ht2_lk : ∀ ℓ k, (t2 ℓ).binds.lookup k =
      if k = 0 then some ⟨clgVarR ℓ, .inl (X.toDyn vx), ∅⟩
      else if k = 1 then some ⟨clgVarL ℓ, .inl (X.toDyn vy), ∅⟩ else none := fun ℓ k => by
    rw [ht2_eq]
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [DMap.lookup_insert_of_ne h0]
      by_cases h1 : k = 1
      · subst h1; simp [h0]
      · rw [DMap.lookup_insert_of_ne h1]; simp [h0, h1]
  have ht2_dom : ∀ ℓ, (t2 ℓ).binds.dom = ({1, 0} : Finset ℤ) := fun ℓ => by
    ext k; rw [dmap_mem_dom_iff_lookup, ht2_lk]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [h0, h1]
  have hf2 : ∀ ℓ, f (Flat.val 2) ℓ =
      Lifted.up (X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int),
        VMap.singleton locL (t2 ℓ)) := fun ℓ => by
    rw [hf_eq 2 ℓ]
    simp only [show (2 : ℤ) - 1 = 1 by decide, show (2 : ℤ) - 2 = 0 by decide,
      hf1, hf0, Lifted.bind_up, VMap.lookupOrEmpty_empty,
      show ¬(2 : ℤ) = 0 by decide, show ¬(2 : ℤ) = 1 by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact congrArg Lifted.up (Prod.ext rfl (hmerge_sing _ _))
  let rhs2 (ℓ : Loc) : X.DynCode :=
    X.toDyn (X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int))
  let t3 (ℓ : Loc) : VTableX X :=
    ((t2 (clgStepL ℓ)).addb 2 (clgVarL ℓ) (.inl (rhs2 (clgStepL ℓ)))).mergeTable
      ((VTable.empty : VTableX X).addb 1 (clgVarR ℓ) (.inl (X.toDyn vy)))
  have ht3_eq : ∀ ℓ, t3 ℓ = ⟨{(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2)},
      ((t2 (clgStepL ℓ)).binds.insert 2 ⟨clgVarL ℓ, .inl (rhs2 (clgStepL ℓ)), ∅⟩).insert 1
        ⟨clgVarL (clgStepL ℓ), .inl (X.toDyn vy), {clgVarR ℓ}⟩⟩ := fun ℓ => by
    dsimp only [t3]; rw [vtable_mergeTable_eq, vtable_singleton_ordered_eq]
    simp only [List.foldl_cons, List.foldl_nil]
    have hlk2 : (t2 (clgStepL ℓ)).binds.lookup 2 = none := by simp [ht2_lk]
    rw [VTable.addb_of_none hlk2]
    rw [VTable.addClass_of_some (k := 1) (existing := ⟨clgVarL (clgStepL ℓ), .inl (X.toDyn vy), ∅⟩)
      (by simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 2 by decide), ht2_lk])]
    have hne : clgVarR ℓ ≠ clgVarL (clgStepL ℓ) :=
      loc_prefix_ne (a := [2, 3, 3, 1]) (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ
    have her : (insert (clgVarR ℓ) (∅ : Finset Name)).erase (clgVarL (clgStepL ℓ)) =
        {clgVarR ℓ} := by
      rw [Finset.erase_insert_of_ne hne]; simp
    simp only [her, Finset.empty_union]
    congr 1; simp only [VTable.relDom_eq, ht2_rel]; decide
  have ht3_lk : ∀ ℓ k, (t3 ℓ).binds.lookup k =
      if k = 1 then some ⟨clgVarL (clgStepL ℓ), .inl (X.toDyn vy), {clgVarR ℓ}⟩
      else if k = 2 then some ⟨clgVarL ℓ, .inl (rhs2 (clgStepL ℓ)), ∅⟩
      else if k = 0 then some ⟨clgVarR (clgStepL ℓ), .inl (X.toDyn vx), ∅⟩
      else none := fun ℓ k => by
    rw [ht3_eq]
    by_cases h1 : k = 1
    · subst h1; simp
    · rw [DMap.lookup_insert_of_ne h1]
      by_cases h2 : k = 2
      · subst h2; simp [h1]
      · rw [DMap.lookup_insert_of_ne h2, ht2_lk]
        by_cases h0 : k = 0 <;> simp [h1, h2, h0]
  have ht3_rel : ∀ ℓ, (t3 ℓ).rel =
      ({(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2)} : Finset (ℤ × ℤ)) := fun ℓ => by
    rw [ht3_eq]
  have ht3_dom : ∀ ℓ, (t3 ℓ).binds.dom = ({1, 0, 2} : Finset ℤ) := fun ℓ => by
    ext k; rw [dmap_mem_dom_iff_lookup, ht3_lk]
    by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> by_cases h0 : k = 0 <;> simp [h1, h2, h0]
  have hf3 : ∀ ℓ, f (Flat.val 3) ℓ =
      Lifted.up (X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int),
        VMap.singleton locL (t3 ℓ)) := fun ℓ => by
    rw [hf_eq 3 ℓ]
    simp only [show (3 : ℤ) - 1 = 2 by decide, show (3 : ℤ) - 2 = 1 by decide,
      hf2, hf1, Lifted.bind_up, hlk_sing, hins_sing, VMap.lookupOrEmpty_empty,
      show ¬(3 : ℤ) = 0 by decide, show ¬(3 : ℤ) = 1 by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact congrArg Lifted.up (Prod.ext rfl (hmerge_sing _ _))
  let rhs3 (ℓ : Loc) : X.DynCode :=
    X.toDyn (X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int))
  let t4 (ℓ : Loc) : VTableX X :=
    ((t3 (clgStepL ℓ)).addb 3 (clgVarL ℓ) (.inl (rhs3 (clgStepL ℓ)))).mergeTable
      ((t2 (clgStepR ℓ)).addb 2 (clgVarR ℓ) (.inl (rhs2 (clgStepR ℓ))))
  have ht4_rhs_ord : ∀ ℓ,
      ((t2 (clgStepR ℓ)).addb 2 (clgVarR ℓ) (.inl (rhs2 (clgStepR ℓ)))).ordered =
      [(1, ⟨clgVarL (clgStepR ℓ), .inl (X.toDyn vy), ∅⟩),
       (0, ⟨clgVarR (clgStepR ℓ), .inl (X.toDyn vx), ∅⟩),
       (2, ⟨clgVarR ℓ, .inl (rhs2 (clgStepR ℓ)), ∅⟩)] := fun ℓ => by
    have hlk2 : (t2 (clgStepR ℓ)).binds.lookup 2 = none := by simp [ht2_lk]
    have hu := VTable.addb_of_none (v := t2 (clgStepR ℓ)) (k := 2) (n := clgVarR ℓ)
      (rhs := .inl (rhs2 (clgStepR ℓ))) hlk2
    have hdom : ((t2 (clgStepR ℓ)).addb 2 (clgVarR ℓ) (.inl (rhs2 (clgStepR ℓ)))).binds.dom =
        ({1, 0, 2} : Finset ℤ) := by
      rw [hu]; simp only [DMap.dom_insert, ht2_dom]; decide
    have hrel : ((t2 (clgStepR ℓ)).addb 2 (clgVarR ℓ) (.inl (rhs2 (clgStepR ℓ)))).rel =
        ({(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2)} : Finset (ℤ × ℤ)) := by
      rw [hu]; simp only [VTable.relDom_eq, ht2_rel]; decide
    have ho : ((t2 (clgStepR ℓ)).addb 2 (clgVarR ℓ) (.inl (rhs2 (clgStepR ℓ)))).orderedKeys =
        [1, 0, 2] :=
      vtable_orderedKeys_by_ranks _ [1, 0, 2]
        {(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2)}
        (by decide) (by rw [hdom]; decide) hrel (by decide)
    rw [VTable.ordered_eq, ho, hu]
    simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 2 by decide),
      DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 2 by decide), ht2_lk]
  have ht4_eq : ∀ ℓ, t4 ℓ = ⟨{(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2),
        (3, 3), (1, 3), (0, 3), (2, 3)},
      ((((t3 (clgStepL ℓ)).binds.insert 3 ⟨clgVarL ℓ, .inl (rhs3 (clgStepL ℓ)), ∅⟩).insert 1
        ⟨clgVarL (clgStepL (clgStepL ℓ)), .inl (X.toDyn vy),
          {clgVarR (clgStepL ℓ), clgVarL (clgStepR ℓ)}⟩).insert 0
        ⟨clgVarR (clgStepL (clgStepL ℓ)), .inl (X.toDyn vx), {clgVarR (clgStepR ℓ)}⟩).insert 2
        ⟨clgVarL (clgStepL ℓ), .inl (rhs2 (clgStepL (clgStepL ℓ))), {clgVarR ℓ}⟩⟩ := fun ℓ => by
    dsimp only [t4]; rw [vtable_mergeTable_eq, ht4_rhs_ord]
    simp only [List.foldl_cons, List.foldl_nil]
    have hlk3 : (t3 (clgStepL ℓ)).binds.lookup 3 = none := by simp [ht3_lk]
    rw [VTable.addb_of_none hlk3]
    have hne1 : clgVarL (clgStepR ℓ) ≠ clgVarL (clgStepL (clgStepL ℓ)) :=
      loc_prefix_ne (a := [1, 3, 3, 1, 3, 2, 2, 3, 3, 1])
        (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ
    have hne0 : clgVarR (clgStepR ℓ) ≠ clgVarR (clgStepL (clgStepL ℓ)) :=
      loc_prefix_ne (a := [2, 3, 3, 1, 3, 2, 2, 3, 3, 1])
        (b := [2, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ
    have hne2 : clgVarR ℓ ≠ clgVarL (clgStepL ℓ) :=
      loc_prefix_ne (a := [2, 3, 3, 1]) (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ
    rw [VTable.addClass_of_some (k := 1)
      (existing := ⟨clgVarL (clgStepL (clgStepL ℓ)), .inl (X.toDyn vy), {clgVarR (clgStepL ℓ)}⟩)
      (by simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 3 by decide), ht3_lk])]
    have her1 : (insert (clgVarL (clgStepR ℓ)) (∅ : Finset Name)).erase
        (clgVarL (clgStepL (clgStepL ℓ))) = {clgVarL (clgStepR ℓ)} := by
      rw [Finset.erase_insert_of_ne hne1]; simp
    have hu1 : ({clgVarR (clgStepL ℓ)} : Finset Name) ∪ {clgVarL (clgStepR ℓ)} =
        {clgVarR (clgStepL ℓ), clgVarL (clgStepR ℓ)} := by ext z; simp
    simp only [her1, hu1]
    rw [VTable.addClass_of_some (k := 0)
      (existing := ⟨clgVarR (clgStepL (clgStepL ℓ)), .inl (X.toDyn vx), ∅⟩)
      (by simp [DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 1 by decide),
        DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 3 by decide), ht3_lk])]
    have her0 : (insert (clgVarR (clgStepR ℓ)) (∅ : Finset Name)).erase
        (clgVarR (clgStepL (clgStepL ℓ))) = {clgVarR (clgStepR ℓ)} := by
      rw [Finset.erase_insert_of_ne hne0]; simp
    simp only [her0, Finset.empty_union]
    rw [VTable.addClass_of_some (k := 2)
      (existing := ⟨clgVarL (clgStepL ℓ), .inl (rhs2 (clgStepL (clgStepL ℓ))), ∅⟩)
      (by simp [DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 0 by decide),
        DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 1 by decide),
        DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 3 by decide), ht3_lk])]
    have her2 : (insert (clgVarR ℓ) (∅ : Finset Name)).erase (clgVarL (clgStepL ℓ)) =
        {clgVarR ℓ} := by
      rw [Finset.erase_insert_of_ne hne2]; simp
    simp only [her2, Finset.empty_union]
    congr 1; simp only [VTable.relDom_eq, ht3_rel]; decide
  have ht4_lk : ∀ ℓ k, (t4 ℓ).binds.lookup k =
      if k = 2 then some ⟨clgVarL (clgStepL ℓ), .inl (rhs2 (clgStepL (clgStepL ℓ))), {clgVarR ℓ}⟩
      else if k = 0 then some ⟨clgVarR (clgStepL (clgStepL ℓ)), .inl (X.toDyn vx),
        {clgVarR (clgStepR ℓ)}⟩
      else if k = 1 then some ⟨clgVarL (clgStepL (clgStepL ℓ)), .inl (X.toDyn vy),
        {clgVarR (clgStepL ℓ), clgVarL (clgStepR ℓ)}⟩
      else if k = 3 then some ⟨clgVarL ℓ, .inl (rhs3 (clgStepL ℓ)), ∅⟩
      else none := fun ℓ k => by
    rw [ht4_eq]
    by_cases h2 : k = 2
    · subst h2; simp
    · rw [DMap.lookup_insert_of_ne h2]
      by_cases h0 : k = 0
      · subst h0; simp [h2]
      · rw [DMap.lookup_insert_of_ne h0]
        by_cases h1 : k = 1
        · subst h1; simp [h2, h0]
        · rw [DMap.lookup_insert_of_ne h1]
          by_cases h3 : k = 3
          · subst h3; simp [h0, h1]
          · rw [DMap.lookup_insert_of_ne h3, ht3_lk]; simp [h2, h0, h1, h3]
  have ht4_rel : ∀ ℓ, (t4 ℓ).rel =
      ({(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2), (3, 3), (1, 3), (0, 3), (2, 3)} :
        Finset (ℤ × ℤ)) := fun ℓ => by
    rw [ht4_eq]
  have hf4 : ∀ ℓ, f (Flat.val 4) ℓ =
      Lifted.up (X.mkBinOp .add (X.mkVar (clgVarL ℓ) .int) (X.mkVar (clgVarR ℓ) .int),
        VMap.singleton locL (t4 ℓ)) := fun ℓ => by
    rw [hf_eq 4 ℓ]
    simp only [show (4 : ℤ) - 1 = 3 by decide, show (4 : ℤ) - 2 = 2 by decide,
      hf3, hf2, Lifted.bind_up, hlk_sing, hins_sing,
      show ¬(4 : ℤ) = 0 by decide, show ¬(4 : ℤ) = 1 by decide,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Lifted.up (Prod.ext rfl (hmerge_sing _ _))
  let rhs4 : X.DynCode :=
    X.toDyn (X.mkBinOp .add (X.mkVar (clgVarL (clgStepL ℓ5)) .int)
      (X.mkVar (clgVarR (clgStepL ℓ5)) .int))
  let t5 : VTableX X :=
    ((t4 (clgStepL ℓ5)).addb 4 (clgP4 ℓ5) (.inl rhs4)).mergeTable
      ((t3 (clgStepR ℓ5)).addb 3 (clgA35 ℓ5) (.inl (rhs3 (clgStepR ℓ5))))
  have ht5_rhs_ord : ((t3 (clgStepR ℓ5)).addb 3 (clgA35 ℓ5) (.inl (rhs3 (clgStepR ℓ5)))).ordered =
      [(1, ⟨clgVarL (clgStepL (clgStepR ℓ5)), .inl (X.toDyn vy), {clgVarR (clgStepR ℓ5)}⟩),
       (0, ⟨clgVarR (clgStepL (clgStepR ℓ5)), .inl (X.toDyn vx), ∅⟩),
       (2, ⟨clgVarL (clgStepR ℓ5), .inl (rhs2 (clgStepL (clgStepR ℓ5))), ∅⟩),
       (3, ⟨clgA35 ℓ5, .inl (rhs3 (clgStepR ℓ5)), ∅⟩)] := by
    have hlk3 : (t3 (clgStepR ℓ5)).binds.lookup 3 = none := by simp [ht3_lk]
    have hu := VTable.addb_of_none (v := t3 (clgStepR ℓ5)) (k := 3) (n := clgA35 ℓ5)
      (rhs := .inl (rhs3 (clgStepR ℓ5))) hlk3
    have hdom : ((t3 (clgStepR ℓ5)).addb 3 (clgA35 ℓ5) (.inl (rhs3 (clgStepR ℓ5)))).binds.dom =
        ({1, 0, 2, 3} : Finset ℤ) := by
      rw [hu]; simp only [DMap.dom_insert, ht3_dom]; decide
    have hrel : ((t3 (clgStepR ℓ5)).addb 3 (clgA35 ℓ5) (.inl (rhs3 (clgStepR ℓ5)))).rel =
        ({(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2),
          (3, 3), (1, 3), (0, 3), (2, 3)} : Finset (ℤ × ℤ)) := by
      rw [hu]; simp only [VTable.relDom_eq, ht3_rel]; decide
    have ho : ((t3 (clgStepR ℓ5)).addb 3 (clgA35 ℓ5) (.inl (rhs3 (clgStepR ℓ5)))).orderedKeys =
        [1, 0, 2, 3] :=
      vtable_orderedKeys_by_ranks _ [1, 0, 2, 3]
        {(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2), (3, 3), (1, 3), (0, 3), (2, 3)}
        (by decide) (by rw [hdom]; decide) hrel (by decide)
    rw [VTable.ordered_eq, ho, hu]
    simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 3 by decide),
      DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 3 by decide),
      DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 3 by decide), ht3_lk]
  have ht5_eq : t5 = ⟨{(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2), (3, 3), (1, 3), (0, 3),
        (2, 3), (4, 4), (1, 4), (0, 4), (2, 4), (3, 4)},
      (((((t4 (clgStepL ℓ5)).binds.insert 4 ⟨clgP4 ℓ5, .inl rhs4, ∅⟩).insert 1
        ⟨clgP1 ℓ5, .inl (X.toDyn vy), clgAl1 ℓ5⟩).insert 0
        ⟨clgP0 ℓ5, .inl (X.toDyn vx), clgAl0 ℓ5⟩).insert 2
        ⟨clgP2 ℓ5, .inl (rhs2 (clgStepL (clgStepL (clgStepL ℓ5)))), clgAl2 ℓ5⟩).insert 3
        ⟨clgP3 ℓ5, .inl (rhs3 (clgStepL (clgStepL ℓ5))), clgAl3 ℓ5⟩⟩ := by
    dsimp only [t5]; rw [vtable_mergeTable_eq, ht5_rhs_ord]
    simp only [List.foldl_cons, List.foldl_nil]
    have hlk4 : (t4 (clgStepL ℓ5)).binds.lookup 4 = none := by simp [ht4_lk]
    rw [VTable.addb_of_none hlk4]
    have hne1a : clgP1 ℓ5 ≠ clgVarL (clgStepL (clgStepR ℓ5)) :=
      loc_prefix_ne (a := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1])
        (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 2, 3, 3, 1]) (by decide) ℓ5
    have hne1b : clgP1 ℓ5 ≠ clgVarR (clgStepR ℓ5) :=
      loc_prefix_ne (a := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1])
        (b := [2, 3, 3, 1, 3, 2, 2, 3, 3, 1]) (by decide) ℓ5
    have hne0 : clgVarR (clgStepL (clgStepR ℓ5)) ≠ clgP0 ℓ5 :=
      loc_prefix_ne (a := [2, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 2, 3, 3, 1])
        (b := [2, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ5
    have hne2 : clgVarL (clgStepR ℓ5) ≠ clgP2 ℓ5 :=
      loc_prefix_ne (a := [1, 3, 3, 1, 3, 2, 2, 3, 3, 1])
        (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ5
    have hne3 : clgA35 ℓ5 ≠ clgP3 ℓ5 :=
      loc_prefix_ne (a := [2, 3, 3, 1]) (b := [1, 3, 3, 1, 3, 2, 1, 3, 3, 1]) (by decide) ℓ5
    rw [VTable.addClass_of_some (k := 1)
      (existing := ⟨clgP1 ℓ5, .inl (X.toDyn vy), {clgA13 ℓ5, clgVarL (clgStepR (clgStepL ℓ5))}⟩)
      (by simp [DMap.lookup_insert_of_ne (show (1 : ℤ) ≠ 4 by decide), ht4_lk, clgP1, clgA13])]
    have her1 : ({clgVarL (clgStepL (clgStepR ℓ5)), clgVarR (clgStepR ℓ5)} : Finset Name).erase
        (clgP1 ℓ5) = {clgVarL (clgStepL (clgStepR ℓ5)), clgVarR (clgStepR ℓ5)} := by
      rw [Finset.erase_eq_of_notMem]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1a, hne1b⟩
    have hu1 : ({clgA13 ℓ5, clgVarL (clgStepR (clgStepL ℓ5))} : Finset Name) ∪
        {clgVarL (clgStepL (clgStepR ℓ5)), clgVarR (clgStepR ℓ5)} = clgAl1 ℓ5 := by
      ext z; simp [clgAl1, or_left_comm]
    simp only [her1, hu1]
    rw [VTable.addClass_of_some (k := 0)
      (existing := ⟨clgP0 ℓ5, .inl (X.toDyn vx), {clgVarR (clgStepR (clgStepL ℓ5))}⟩)
      (by simp [DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 1 by decide),
        DMap.lookup_insert_of_ne (show (0 : ℤ) ≠ 4 by decide), ht4_lk, clgP0])]
    have her0 : (insert (clgVarR (clgStepL (clgStepR ℓ5))) (∅ : Finset Name)).erase (clgP0 ℓ5) =
        {clgVarR (clgStepL (clgStepR ℓ5))} := by
      rw [Finset.erase_insert_of_ne hne0]; simp
    have hu0 : ({clgVarR (clgStepR (clgStepL ℓ5))} : Finset Name) ∪
        {clgVarR (clgStepL (clgStepR ℓ5))} = clgAl0 ℓ5 := by ext z; simp [clgAl0]
    simp only [her0, hu0]
    rw [VTable.addClass_of_some (k := 2)
      (existing := ⟨clgP2 ℓ5, .inl (rhs2 (clgStepL (clgStepL (clgStepL ℓ5)))), {clgA24 ℓ5}⟩)
      (by simp [DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 0 by decide),
        DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 1 by decide),
        DMap.lookup_insert_of_ne (show (2 : ℤ) ≠ 4 by decide), ht4_lk, clgP2, clgA24])]
    have her2 : (insert (clgVarL (clgStepR ℓ5)) (∅ : Finset Name)).erase (clgP2 ℓ5) =
        {clgVarL (clgStepR ℓ5)} := by
      rw [Finset.erase_insert_of_ne hne2]; simp
    have hu2 : ({clgA24 ℓ5} : Finset Name) ∪ {clgVarL (clgStepR ℓ5)} = clgAl2 ℓ5 := by
      ext z; simp [clgAl2]
    simp only [her2, hu2]
    rw [VTable.addClass_of_some (k := 3)
      (existing := ⟨clgP3 ℓ5, .inl (rhs3 (clgStepL (clgStepL ℓ5))), ∅⟩)
      (by simp [DMap.lookup_insert_of_ne (show (3 : ℤ) ≠ 2 by decide),
        DMap.lookup_insert_of_ne (show (3 : ℤ) ≠ 0 by decide),
        DMap.lookup_insert_of_ne (show (3 : ℤ) ≠ 1 by decide),
        DMap.lookup_insert_of_ne (show (3 : ℤ) ≠ 4 by decide), ht4_lk, clgP3])]
    have her3 : (insert (clgA35 ℓ5) (∅ : Finset Name)).erase (clgP3 ℓ5) = clgAl3 ℓ5 := by
      rw [Finset.erase_insert_of_ne hne3]; simp [clgAl3]
    simp only [her3, Finset.empty_union]
    congr 1; simp only [VTable.relDom_eq, ht4_rel]; decide
  have ht5_lk : ∀ k, t5.binds.lookup k =
      if k = 3 then some ⟨clgP3 ℓ5, .inl (rhs3 (clgStepL (clgStepL ℓ5))), clgAl3 ℓ5⟩
      else if k = 2 then some ⟨clgP2 ℓ5, .inl (rhs2 (clgStepL (clgStepL (clgStepL ℓ5)))),
        clgAl2 ℓ5⟩
      else if k = 0 then some ⟨clgP0 ℓ5, .inl (X.toDyn vx), clgAl0 ℓ5⟩
      else if k = 1 then some ⟨clgP1 ℓ5, .inl (X.toDyn vy), clgAl1 ℓ5⟩
      else if k = 4 then some ⟨clgP4 ℓ5, .inl rhs4, ∅⟩
      else none := by
    intro k; rw [ht5_eq]
    by_cases h3 : k = 3
    · subst h3; simp
    · rw [DMap.lookup_insert_of_ne h3]
      by_cases h2 : k = 2
      · subst h2; simp
      · rw [DMap.lookup_insert_of_ne h2]
        by_cases h0 : k = 0
        · subst h0; simp [h3, h2]
        · rw [DMap.lookup_insert_of_ne h0]
          by_cases h1 : k = 1
          · subst h1; simp [h3, h2, h0]
          · rw [DMap.lookup_insert_of_ne h1]
            by_cases h4 : k = 4
            · subst h4; simp [h0, h1]
            · rw [DMap.lookup_insert_of_ne h4, ht4_lk]; simp [h3, h2, h0, h1, h4]
  have ht5_rel : t5.rel =
      ({(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2), (3, 3), (1, 3), (0, 3), (2, 3),
        (4, 4), (1, 4), (0, 4), (2, 4), (3, 4)} : Finset (ℤ × ℤ)) := by
    rw [ht5_eq]
  have ht5_dom : t5.binds.dom = ({1, 0, 2, 3, 4} : Finset ℤ) := by
    ext k; rw [dmap_mem_dom_iff_lookup, ht5_lk]
    by_cases h3 : k = 3 <;> by_cases h2 : k = 2 <;> by_cases h0 : k = 0 <;>
      by_cases h1 : k = 1 <;> by_cases h4 : k = 4 <;> simp [h3, h2, h0, h1, h4]
  have ht5_ord : t5.ordered =
      [(1, ⟨clgP1 ℓ5, .inl (X.toDyn vy), clgAl1 ℓ5⟩),
       (0, ⟨clgP0 ℓ5, .inl (X.toDyn vx), clgAl0 ℓ5⟩),
       (2, ⟨clgP2 ℓ5,
         .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP1 ℓ5) .int) (X.mkVar (clgP0 ℓ5) .int))),
         clgAl2 ℓ5⟩),
       (3, ⟨clgP3 ℓ5,
         .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP2 ℓ5) .int) (X.mkVar (clgA13 ℓ5) .int))),
         clgAl3 ℓ5⟩),
       (4, ⟨clgP4 ℓ5,
         .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP3 ℓ5) .int) (X.mkVar (clgA24 ℓ5) .int))),
         ∅⟩)] := by
    have ho : t5.orderedKeys = [1, 0, 2, 3, 4] :=
      vtable_orderedKeys_by_ranks t5 [1, 0, 2, 3, 4]
        {(1, 1), (0, 0), (1, 0), (2, 2), (1, 2), (0, 2), (3, 3), (1, 3), (0, 3), (2, 3),
         (4, 4), (1, 4), (0, 4), (2, 4), (3, 4)}
        (by decide) (by rw [ht5_dom]; decide) ht5_rel (by decide)
    rw [VTable.ordered_eq, ho]
    simp [ht5_lk, rhs2, rhs3, rhs4, clgP1, clgP0, clgP2, clgP3, clgP4, clgA13, clgA24]
  have hf5 : f (Flat.val 5) ℓ5 =
      Lifted.up (X.mkBinOp .add (X.mkVar (clgP4 ℓ5) .int) (X.mkVar (clgA35 ℓ5) .int),
        VMap.singleton locL t5) := by
    rw [hf_eq 5 ℓ5]
    simp only [show (5 : ℤ) - 1 = 4 by decide, show (5 : ℤ) - 2 = 3 by decide,
      hf4, hf3, Lifted.bind_up, hlk_sing, hins_sing,
      show ¬(5 : ℤ) = 0 by decide, show ¬(5 : ℤ) = 1 by decide,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exact congrArg Lifted.up (Prod.ext rfl (hmerge_sing _ _))
  refine ⟨t5, ?_, ht5_ord⟩
  simp only [evalCodec_letRec, evalCodecBinds_cons, evalCodecBinds_nil, evalCodec_app,
    evalCodec_intLit, mkLetRecC_apply, mkAppC_apply, mkIntC_apply]
  have hl : (extendTupleC bs (letRecFixC bs ℓTop ρxy) ρxy).lookupTy
      (srcVar "loop") loopTy = f := by
    simp [extendTupleC_cons, extendTupleC_nil, bs, f, loopTy]
  change ((extendTupleC bs (letRecFixC bs ℓTop ρxy) ρxy).lookupTy (srcVar "loop") loopTy)
    (Flat.val 5) ℓ5 = _
  rw [hl, hf5]

/-- §3 `M_R^R[clgib5] = M_R[gib5]` (`main.tex` L704): full extensional equality on all
`x, y : Flat ℤ` (including `⊥`), under call-site Böhm-tree location passing. -/
theorem meaningCodecR_clgib5 :
    meaningCodecR codecClgib5 = meaningBaseR baseGib5 := by
  let ℓ5 : Loc := [3, 0, 1, 1, 1]
  obtain ⟨tbl, heval, hord⟩ :=
    evalClgib5Inner targetR [1, 1] [1, 1, 1] (targetR.mkVar (.loc []) .int)
      (targetR.mkVar (.loc [1]) .int)
  have hm : meaningCodec targetR codecClgib5 =
      Lifted.up (targetR.mkLam (.loc []) (targetR.mkLam (.loc [1])
        (targetR.bindTable tbl (targetR.mkBinOp .add (targetR.mkVar (clgP4 ℓ5) .int)
          (targetR.mkVar (clgA35 ℓ5) .int)))),
        (VMap.singleton [1, 1] tbl).erase [1, 1]) := by
    change (evalCodec targetR (.clam (srcVar "x") .int (.clam (srcVar "y") .int
      (.letLocus (srcVar "l") _))) DMap.empty).toHom DMap.empty [] = _
    rw [evalCodec_clam, mkCLamC_apply, evalCodec_clam, mkCLamC_apply,
      evalCodec_letLocus, mkLetLocusC_apply]
    change Lifted.bind (Lifted.bind (Lifted.bind _ _) _) _ = _
    rw [heval]
    simp only [Lifted.bind_up, VMap.lookupOrEmpty_singleton_self]
    rfl
  apply ContinuousHom.ext; intro vx; apply ContinuousHom.ext; intro vy
  rw [meaningCodecR_of_up hm]
  have hbt : targetR.bindTable tbl
      (targetR.mkBinOp .add (targetR.mkVar (clgP4 ℓ5) .int) (targetR.mkVar (clgA35 ℓ5) .int)) =
      bindR (C := DynCodeVal MemoKey targetR.DynCode)
        ([⟨clgP1 ℓ5, .inl ⟨.int, mkVarR (.loc [1]) .int⟩, clgAl1 ℓ5⟩,
          ⟨clgP0 ℓ5, .inl ⟨.int, mkVarR (.loc []) .int⟩, clgAl0 ℓ5⟩,
          ⟨clgP2 ℓ5, .inl ⟨.int, mkBinOpR .add
            (mkVarR (clgP1 ℓ5) .int) (mkVarR (clgP0 ℓ5) .int)⟩, clgAl2 ℓ5⟩,
          ⟨clgP3 ℓ5, .inl ⟨.int, mkBinOpR .add
            (mkVarR (clgP2 ℓ5) .int) (mkVarR (clgA13 ℓ5) .int)⟩, clgAl3 ℓ5⟩,
          ⟨clgP4 ℓ5, .inl ⟨.int, mkBinOpR .add
            (mkVarR (clgP3 ℓ5) .int) (mkVarR (clgA24 ℓ5) .int)⟩, ∅⟩])
        (mkBinOpR .add (mkVarR (clgP4 ℓ5) .int) (mkVarR (clgA35 ℓ5) .int)) := by
    have h1 := congrArg (fun l => bindR (C := DynCodeVal MemoKey targetR.DynCode)
      (l.map Prod.snd) (mkBinOpR .add (mkVarR (clgP4 ℓ5) .int) (mkVarR (clgA35 ℓ5) .int))) hord
    exact h1
  rw [hbt]
  change (mkLamR (.loc []) (t₁ := .int) (mkLamR (.loc [1]) (t₁ := .int) (t₂ := .int) _)).toHom
    DMap.empty [] vx vy = _
  rw [mkLamR_apply, mkLamR_apply]
  simp only [bindR_cons_inl, bindR_nil,
    mkLetR_apply, substR_apply, mkBinOpR_apply (op := .add), mkVarR_apply]
  set ρ0 : EnvR := (EnvR.insertTy DMap.empty (.loc []) .int vx).insertTy (.loc [1]) .int vy
  have hvy : ρ0.lookupTy (.loc [1]) .int = vy := by simp [ρ0]
  rw [hvy]
  set ρ1 : EnvR := substEnvR (clgP1 ℓ5) (clgAl1 ℓ5) (ρ0.insertTy (clgP1 ℓ5) .int vy)
  have h1_p1 : ρ1.lookupTy (clgP1 ℓ5) .int = vy := by
    dsimp only [ρ1]
    rw [substEnvR_lookupTy_of_not_mem (show clgP1 ℓ5 ∉ clgAl1 ℓ5 by
      simp [clgP1, clgAl1, clgA13, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_self]
  have h1_x : ρ1.lookupTy (.loc []) .int = vx := by
    dsimp only [ρ1]
    rw [substEnvR_lookupTy_of_not_mem (show Name.loc [] ∉ clgAl1 ℓ5 by
        simp [clgAl1, clgA13, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [] ≠ clgP1 ℓ5 by
        simp [clgP1, clgVarL, clgStepL, ℓ5])]
    dsimp only [ρ0]
    rw [EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [] ≠ Name.loc [1] by simp),
      EnvR.lookupTy_insertTy_self]
  rw [h1_x]
  set ρ2 : EnvR := substEnvR (clgP0 ℓ5) (clgAl0 ℓ5) (ρ1.insertTy (clgP0 ℓ5) .int vx)
  have h2_p1 : ρ2.lookupTy (clgP1 ℓ5) .int = vy := by
    dsimp only [ρ2]
    rw [substEnvR_lookupTy_of_not_mem (show clgP1 ℓ5 ∉ clgAl0 ℓ5 by
        simp [clgP1, clgAl0, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_of_ne _ (show clgP1 ℓ5 ≠ clgP0 ℓ5 by
        simp [clgP1, clgP0, clgVarL, clgVarR, clgStepL, ℓ5])]
    exact h1_p1
  have h2_p0 : ρ2.lookupTy (clgP0 ℓ5) .int = vx := by
    dsimp only [ρ2]
    rw [substEnvR_lookupTy_of_not_mem (show clgP0 ℓ5 ∉ clgAl0 ℓ5 by
        simp [clgP0, clgAl0, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_self]
  rw [h2_p1, h2_p0]
  set v2 : Flat ℤ := Flat.bindCPO vy fun a => Flat.bindCPO vx fun b => evalBinOpR .add a b
  set ρ3 : EnvR := substEnvR (clgP2 ℓ5) (clgAl2 ℓ5) (ρ2.insertTy (clgP2 ℓ5) .int v2)
  have h3_p2 : ρ3.lookupTy (clgP2 ℓ5) .int = v2 := by
    dsimp only [ρ3]
    rw [substEnvR_lookupTy_of_not_mem (show clgP2 ℓ5 ∉ clgAl2 ℓ5 by
        simp [clgP2, clgAl2, clgA24, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_self]
  have h1_a13 : ρ1.lookupTy (clgA13 ℓ5) .int = vy :=
    substEnvR_lookupTy_of_mem (EnvR.lookup_insertTy_self _ _ _ _)
      (show clgA13 ℓ5 ∈ clgAl1 ℓ5 by simp [clgAl1])
  have h3_a13 : ρ3.lookupTy (clgA13 ℓ5) .int = vy := by
    dsimp only [ρ3]
    rw [substEnvR_lookupTy_of_not_mem (show clgA13 ℓ5 ∉ clgAl2 ℓ5 by
        simp [clgA13, clgAl2, clgA24, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_of_ne _ (show clgA13 ℓ5 ≠ clgP2 ℓ5 by
        simp [clgA13, clgP2, clgVarL, clgVarR, clgStepL, ℓ5])]
    dsimp only [ρ2]
    rw [substEnvR_lookupTy_of_not_mem (show clgA13 ℓ5 ∉ clgAl0 ℓ5 by
        simp [clgA13, clgAl0, clgVarR, clgStepL, clgStepR, ℓ5]),
      EnvR.lookupTy_insertTy_of_ne _ (show clgA13 ℓ5 ≠ clgP0 ℓ5 by
        simp [clgA13, clgP0, clgVarR, clgStepL, ℓ5])]
    exact h1_a13
  rw [h3_p2, h3_a13]
  set v3 : Flat ℤ := Flat.bindCPO v2 fun a => Flat.bindCPO vy fun b => evalBinOpR .add a b
  set ρ4 : EnvR := substEnvR (clgP3 ℓ5) (clgAl3 ℓ5) (ρ3.insertTy (clgP3 ℓ5) .int v3)
  have h4_p3 : ρ4.lookupTy (clgP3 ℓ5) .int = v3 := by
    dsimp only [ρ4]
    rw [substEnvR_lookupTy_of_not_mem (show clgP3 ℓ5 ∉ clgAl3 ℓ5 by
        simp [clgP3, clgAl3, clgA35, clgVarL, clgVarR, clgStepL, ℓ5]),
      EnvR.lookupTy_insertTy_self]
  have h3_a24 : ρ3.lookupTy (clgA24 ℓ5) .int = v2 :=
    substEnvR_lookupTy_of_mem (EnvR.lookup_insertTy_self _ _ _ _)
      (show clgA24 ℓ5 ∈ clgAl2 ℓ5 by simp [clgAl2])
  have h4_a24 : ρ4.lookupTy (clgA24 ℓ5) .int = v2 := by
    dsimp only [ρ4]
    rw [substEnvR_lookupTy_of_not_mem (show clgA24 ℓ5 ∉ clgAl3 ℓ5 by
        simp [clgA24, clgAl3, clgA35, clgVarR, clgStepL, ℓ5]),
      EnvR.lookupTy_insertTy_of_ne _ (show clgA24 ℓ5 ≠ clgP3 ℓ5 by
        simp [clgA24, clgP3, clgVarL, clgVarR, clgStepL, ℓ5])]
    exact h3_a24
  rw [h4_p3, h4_a24]
  set v4 : Flat ℤ := Flat.bindCPO v3 fun a => Flat.bindCPO v2 fun b => evalBinOpR .add a b
  set ρ5 : EnvR := substEnvR (clgP4 ℓ5) ∅ (ρ4.insertTy (clgP4 ℓ5) .int v4)
  have h5_p4 : ρ5.lookupTy (clgP4 ℓ5) .int = v4 := by
    dsimp only [ρ5]
    rw [substEnvR_lookupTy_of_not_mem (Finset.notMem_empty _), EnvR.lookupTy_insertTy_self]
  have h4_a35 : ρ4.lookupTy (clgA35 ℓ5) .int = v3 :=
    substEnvR_lookupTy_of_mem (EnvR.lookup_insertTy_self _ _ _ _)
      (show clgA35 ℓ5 ∈ clgAl3 ℓ5 by simp [clgAl3])
  have h5_a35 : ρ5.lookupTy (clgA35 ℓ5) .int = v3 := by
    dsimp only [ρ5]
    rw [substEnvR_lookupTy_of_not_mem (Finset.notMem_empty _),
      EnvR.lookupTy_insertTy_of_ne _ (show clgA35 ℓ5 ≠ clgP4 ℓ5 by
        simp [clgA35, clgP4, clgVarL, clgVarR, ℓ5])]
    exact h4_a35
  rw [h5_p4, h5_a35]
  cases vx with
  | bot =>
    change _ = meaningBaseR baseGib5 ⊥ vy
    rw [meaningBaseR_gib5_bot_left]
    cases vy <;> rfl
  | up a =>
    cases vy with
    | bot =>
      change _ = meaningBaseR baseGib5 (Flat.val a.val) ⊥
      rw [meaningBaseR_gib5_bot_right]
      rfl
    | up b =>
      change _ = meaningBaseR baseGib5 (Flat.val a.val) (Flat.val b.val)
      rw [meaningBaseR_gib5 a.val b.val]
      simp only [v2, v3, v4, Flat.bindCPO_up, evalBinOpR_add, Flat.val_eq_up]
      congr 1; ext; ring

/-- §3 `M_R^S[clgib5]` (`main.tex` L705–710): generates an AST α-equivalent to
`fnx.fny. let z = y in let u = x in let v = z + u in let w = v + z in let x6 = w + v in x6 + w`. -/
theorem meaningCodecS_clgib5 :
    ∃ e : BaseExpr, meaningCodecS codecClgib5 = Flat.val e ∧
      e.AlphaEquiv (BaseExpr.lam (srcVar "x") (.lam (srcVar "y")
        (.letIn (srcVar "z") (.var (srcVar "y"))
          (.letIn (srcVar "u") (.var (srcVar "x"))
            (.letIn (srcVar "v") (.binOp .add (.var (srcVar "z")) (.var (srcVar "u")))
              (.letIn (srcVar "w") (.binOp .add (.var (srcVar "v")) (.var (srcVar "z")))
                (.letIn (srcVar "x6") (.binOp .add (.var (srcVar "w")) (.var (srcVar "v")))
                  (.binOp .add (.var (srcVar "x6")) (.var (srcVar "w")))))))))) := by
  let ℓ5 : Loc := [3, 0, 1, 1, 1]
  obtain ⟨tbl, heval, hord⟩ :=
    evalClgib5Inner targetS [1, 1] [1, 1, 1] (targetS.mkVar (.loc []) .int)
      (targetS.mkVar (.loc [1]) .int)
  have hm : meaningCodec targetS codecClgib5 =
      Lifted.up (targetS.mkLam (.loc []) (targetS.mkLam (.loc [1])
        (targetS.bindTable tbl (targetS.mkBinOp .add (targetS.mkVar (clgP4 ℓ5) .int)
          (targetS.mkVar (clgA35 ℓ5) .int)))),
        (VMap.singleton [1, 1] tbl).erase [1, 1]) := by
    change (evalCodec targetS (.clam (srcVar "x") .int (.clam (srcVar "y") .int
      (.letLocus (srcVar "l") _))) DMap.empty).toHom DMap.empty [] = _
    rw [evalCodec_clam, mkCLamC_apply, evalCodec_clam, mkCLamC_apply,
      evalCodec_letLocus, mkLetLocusC_apply]
    change Lifted.bind (Lifted.bind (Lifted.bind _ _) _) _ = _
    rw [heval]
    simp only [Lifted.bind_up, VMap.lookupOrEmpty_singleton_self]
    rfl
  have hbt : targetS.bindTable tbl
      (targetS.mkBinOp .add (targetS.mkVar (clgP4 ℓ5) .int) (targetS.mkVar (clgA35 ℓ5) .int)) =
      bindS (C := DynCodeVal MemoKey targetS.DynCode)
        ([⟨clgP1 ℓ5, .inl (mkVarS (.loc [1])), clgAl1 ℓ5⟩,
          ⟨clgP0 ℓ5, .inl (mkVarS (.loc [])), clgAl0 ℓ5⟩,
          ⟨clgP2 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP1 ℓ5)) (mkVarS (clgP0 ℓ5))), clgAl2 ℓ5⟩,
          ⟨clgP3 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP2 ℓ5)) (mkVarS (clgA13 ℓ5))), clgAl3 ℓ5⟩,
          ⟨clgP4 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP3 ℓ5)) (mkVarS (clgA24 ℓ5))), ∅⟩])
        (mkBinOpS .add (mkVarS (clgP4 ℓ5)) (mkVarS (clgA35 ℓ5))) :=
    congrArg
      (fun l : List (MemoKey × VClass targetS.DynCode (DynCodeVal MemoKey targetS.DynCode)) =>
        bindS (C := DynCodeVal MemoKey targetS.DynCode)
          (l.map Prod.snd) (mkBinOpS .add (mkVarS (clgP4 ℓ5)) (mkVarS (clgA35 ℓ5)))) hord
  have hS : meaningCodecS codecClgib5 =
      Flat.val (.lam (.loc []) (.lam (.loc [1])
        (.letIn (clgP1 ℓ5) (.var (.loc [1]))
          (.letIn (clgP0 ℓ5) (.var (.loc []))
            (.letIn (clgP2 ℓ5) (.binOp .add (.var (clgP1 ℓ5)) (.var (clgP0 ℓ5)))
              (.letIn (clgP3 ℓ5) (.binOp .add (.var (clgP2 ℓ5)) (.var (clgP1 ℓ5)))
                (.letIn (clgP4 ℓ5) (.binOp .add (.var (clgP3 ℓ5)) (.var (clgP2 ℓ5)))
                  (.binOp .add (.var (clgP4 ℓ5)) (.var (clgP3 ℓ5)))))))))) := by
    rw [meaningCodecS_of_up hm, hbt, targetS_mkLam, targetS_mkLam]
    simp only [bindS_cons_inl, bindS_nil, mkLamS_apply, mkLetS_apply, substS_apply,
      mkBinOpS_apply, mkVarS_apply, Flat.bindCPO_val, substEnvS_lookup_eq,
      DMap.lookup_insert_eq, DMap.lookup_empty]
    simp [clgP1, clgP0, clgP2, clgP3, clgP4, clgA13, clgA24, clgA35, clgAl1, clgAl0, clgAl2, clgAl3,
      clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]
  exact ⟨_, hS, by rw [BaseExpr.alphaEquiv_iff_bool]; simp [alphaVarRel_eq, clgP1, clgP0, clgP2,
    clgP3, clgP4, clgVarL, clgVarR, clgStepL, ℓ5]⟩

/-- §3.1 scope extrusion (`main.tex` L1000–1002): moving `let locus l` above `fnC y` produces
generated code with the unbound variable `Name.loc [1, 1] ∈ e.fv` under `S`, and evaluates to `⊥`
under `R` on all integer arguments. -/
theorem meaningCodec_clgib5Extruded :
    (∃ e : BaseExpr, meaningCodecS codecClgib5Extruded = Flat.val e ∧ Name.loc [1, 1] ∈ e.fv) ∧
    (∀ a b : ℤ, meaningCodecR codecClgib5Extruded (Flat.val a) (Flat.val b) = ⊥) := by
  let ℓ5 : Loc := [3, 0, 1, 1, 1]
  have hm : ∀ (X : StageTarget), ∃ tbl : VTableX X,
      meaningCodec X codecClgib5Extruded =
      Lifted.up (X.mkLam (.loc [])
        (X.bindTable tbl (X.mkLam (.loc [1, 1])
          (X.mkBinOp .add (X.mkVar (clgP4 ℓ5) .int) (X.mkVar (clgA35 ℓ5) .int)))),
        (VMap.singleton [1] tbl).erase [1]) ∧
      tbl.ordered =
        [(1, ⟨clgP1 ℓ5, .inl (X.toDyn (X.mkVar (.loc [1, 1]) .int)), clgAl1 ℓ5⟩),
         (0, ⟨clgP0 ℓ5, .inl (X.toDyn (X.mkVar (.loc []) .int)), clgAl0 ℓ5⟩),
         (2, ⟨clgP2 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP1 ℓ5) .int) (X.mkVar (clgP0 ℓ5) .int))),
           clgAl2 ℓ5⟩),
         (3, ⟨clgP3 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP2 ℓ5) .int) (X.mkVar (clgA13 ℓ5) .int))),
           clgAl3 ℓ5⟩),
         (4, ⟨clgP4 ℓ5,
           .inl (X.toDyn (X.mkBinOp .add (X.mkVar (clgP3 ℓ5) .int) (X.mkVar (clgA24 ℓ5) .int))),
           ∅⟩)] := by
    intro X
    obtain ⟨tbl, heval, hord⟩ :=
      evalClgib5Inner X [1] [1, 1, 1] (X.mkVar (.loc []) .int) (X.mkVar (.loc [1, 1]) .int)
    refine ⟨tbl, ?_, hord⟩
    change (evalCodec X (.clam (srcVar "x") .int (.letLocus (srcVar "l")
      (.clam (srcVar "y") .int _))) DMap.empty).toHom DMap.empty [] = _
    rw [evalCodec_clam, mkCLamC_apply, evalCodec_letLocus, mkLetLocusC_apply,
      evalCodec_clam, mkCLamC_apply]
    change Lifted.bind (Lifted.bind (Lifted.bind _ _) _) _ = _
    rw [heval]
    simp only [Lifted.bind_up, VMap.lookupOrEmpty_singleton_self]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨tbl, hms, hord⟩ := hm targetS
    have hbt : targetS.bindTable tbl (targetS.mkLam (.loc [1, 1]) (t₁ := .int)
        (targetS.mkBinOp .add (targetS.mkVar (clgP4 ℓ5) .int) (targetS.mkVar (clgA35 ℓ5) .int))) =
        bindS (C := DynCodeVal MemoKey targetS.DynCode)
          ([⟨clgP1 ℓ5, .inl (mkVarS (.loc [1, 1])), clgAl1 ℓ5⟩,
            ⟨clgP0 ℓ5, .inl (mkVarS (.loc [])), clgAl0 ℓ5⟩,
            ⟨clgP2 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP1 ℓ5)) (mkVarS (clgP0 ℓ5))), clgAl2 ℓ5⟩,
            ⟨clgP3 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP2 ℓ5)) (mkVarS (clgA13 ℓ5))), clgAl3 ℓ5⟩,
            ⟨clgP4 ℓ5, .inl (mkBinOpS .add (mkVarS (clgP3 ℓ5)) (mkVarS (clgA24 ℓ5))), ∅⟩])
          (mkLamS (.loc [1, 1]) (mkBinOpS .add (mkVarS (clgP4 ℓ5)) (mkVarS (clgA35 ℓ5)))) :=
      congrArg
        (fun l : List (MemoKey × VClass targetS.DynCode (DynCodeVal MemoKey targetS.DynCode)) =>
          bindS (C := DynCodeVal MemoKey targetS.DynCode) (l.map Prod.snd)
            (mkLamS (.loc [1, 1]) (mkBinOpS .add (mkVarS (clgP4 ℓ5)) (mkVarS (clgA35 ℓ5))))) hord
    have hS : meaningCodecS codecClgib5Extruded =
        Flat.val (.lam (.loc [])
          (.letIn (clgP1 ℓ5) (.var (.loc [1, 1]))
            (.letIn (clgP0 ℓ5) (.var (.loc []))
              (.letIn (clgP2 ℓ5) (.binOp .add (.var (clgP1 ℓ5)) (.var (clgP0 ℓ5)))
                (.letIn (clgP3 ℓ5) (.binOp .add (.var (clgP2 ℓ5)) (.var (clgP1 ℓ5)))
                  (.letIn (clgP4 ℓ5) (.binOp .add (.var (clgP3 ℓ5)) (.var (clgP2 ℓ5)))
                    (.lam (.loc [1, 1]) (.binOp .add (.var (clgP4 ℓ5)) (.var (clgP3 ℓ5))))))))))
        := by
      rw [meaningCodecS_of_up hms, hbt, targetS_mkLam]
      simp only [bindS_cons_inl, bindS_nil, mkLamS_apply, mkLetS_apply, substS_apply,
        mkBinOpS_apply, mkVarS_apply, Flat.bindCPO_val, substEnvS_lookup_eq,
        DMap.lookup_insert_eq, DMap.lookup_empty]
      simp [clgP1, clgP0, clgP2, clgP3, clgP4, clgA13, clgA24, clgA35,
        clgAl1, clgAl0, clgAl2, clgAl3, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]
    exact ⟨_, hS, by simp⟩
  · intro a b
    obtain ⟨tbl, hmr, hord⟩ := hm targetR
    rw [meaningCodecR_of_up hmr]
    have hbt : targetR.bindTable tbl (targetR.mkLam (.loc [1, 1])
        (targetR.mkBinOp .add (targetR.mkVar (clgP4 ℓ5) .int) (targetR.mkVar (clgA35 ℓ5) .int))) =
        bindR (C := DynCodeVal MemoKey targetR.DynCode)
          ([⟨clgP1 ℓ5, .inl ⟨.int, mkVarR (.loc [1, 1]) .int⟩, clgAl1 ℓ5⟩,
            ⟨clgP0 ℓ5, .inl ⟨.int, mkVarR (.loc []) .int⟩, clgAl0 ℓ5⟩,
            ⟨clgP2 ℓ5, .inl ⟨.int, mkBinOpR .add
              (mkVarR (clgP1 ℓ5) .int) (mkVarR (clgP0 ℓ5) .int)⟩, clgAl2 ℓ5⟩,
            ⟨clgP3 ℓ5, .inl ⟨.int, mkBinOpR .add
              (mkVarR (clgP2 ℓ5) .int) (mkVarR (clgA13 ℓ5) .int)⟩, clgAl3 ℓ5⟩,
            ⟨clgP4 ℓ5, .inl ⟨.int, mkBinOpR .add
              (mkVarR (clgP3 ℓ5) .int) (mkVarR (clgA24 ℓ5) .int)⟩, ∅⟩])
          (mkLamR (.loc [1, 1]) (t₁ := .int)
            (mkBinOpR .add (mkVarR (clgP4 ℓ5) .int) (mkVarR (clgA35 ℓ5) .int))) := by
      have h1 := congrArg (fun l => bindR (C := DynCodeVal MemoKey targetR.DynCode)
        (l.map Prod.snd) (mkLamR (.loc [1, 1]) (t₁ := .int)
          (mkBinOpR .add (mkVarR (clgP4 ℓ5) .int) (mkVarR (clgA35 ℓ5) .int)))) hord
      exact h1
    rw [hbt]
    change (mkLamR (.loc []) (t₁ := .int) (t₂ := .arrow .int .int) _).toHom
      DMap.empty [] (Flat.val a) (Flat.val b) = ⊥
    rw [mkLamR_apply]
    simp only [bindR_cons_inl, bindR_nil, mkLetR_apply, substR_apply]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply (op := .add), mkVarR_apply]
    set ρ0 : EnvR := EnvR.insertTy DMap.empty (.loc []) .int (Flat.val a)
    have hy_bot : ρ0.lookupTy (.loc [1, 1]) .int = ⊥ := by
      rw [EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [1, 1] ≠ Name.loc [] by simp)]; rfl
    rw [hy_bot]
    set ρ1 : EnvR := substEnvR (clgP1 ℓ5) (clgAl1 ℓ5) (ρ0.insertTy (clgP1 ℓ5) .int ⊥)
    have h1_x : ρ1.lookupTy (.loc []) .int = Flat.val a := by
      dsimp only [ρ1]
      rw [substEnvR_lookupTy_of_not_mem (show Name.loc [] ∉ clgAl1 ℓ5 by
          simp [clgAl1, clgA13, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
        EnvR.lookupTy_insertTy_of_ne _ (show Name.loc [] ≠ clgP1 ℓ5 by
          simp [clgP1, clgVarL, clgStepL, ℓ5])]
      exact EnvR.lookupTy_insertTy_self _ _ _ _
    rw [h1_x]
    set ρ2 : EnvR := substEnvR (clgP0 ℓ5) (clgAl0 ℓ5) (ρ1.insertTy (clgP0 ℓ5) .int (Flat.val a))
    have h2_p1 : ρ2.lookupTy (clgP1 ℓ5) .int = ⊥ := by
      dsimp only [ρ2]
      rw [substEnvR_lookupTy_of_not_mem (show clgP1 ℓ5 ∉ clgAl0 ℓ5 by
          simp [clgP1, clgAl0, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
        EnvR.lookupTy_insertTy_of_ne _ (show clgP1 ℓ5 ≠ clgP0 ℓ5 by
          simp [clgP1, clgP0, clgVarL, clgVarR, clgStepL, ℓ5])]
      dsimp only [ρ1]
      rw [substEnvR_lookupTy_of_not_mem (show clgP1 ℓ5 ∉ clgAl1 ℓ5 by
          simp [clgP1, clgAl1, clgA13, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
        EnvR.lookupTy_insertTy_self]
    have hbind_bot : ∀ f : ℤ → Flat ℤ, Flat.bindCPO (⊥ : Flat ℤ) f = ⊥ := fun _ => rfl
    rw [h2_p1, hbind_bot]
    set ρ3 : EnvR := substEnvR (clgP2 ℓ5) (clgAl2 ℓ5) (ρ2.insertTy (clgP2 ℓ5) .int ⊥)
    have h3_p2 : ρ3.lookupTy (clgP2 ℓ5) .int = ⊥ := by
      dsimp only [ρ3]
      rw [substEnvR_lookupTy_of_not_mem (show clgP2 ℓ5 ∉ clgAl2 ℓ5 by
          simp [clgP2, clgAl2, clgA24, clgVarL, clgVarR, clgStepL, clgStepR, ℓ5]),
        EnvR.lookupTy_insertTy_self]
    rw [h3_p2, hbind_bot]
    set ρ4 : EnvR := substEnvR (clgP3 ℓ5) (clgAl3 ℓ5) (ρ3.insertTy (clgP3 ℓ5) .int ⊥)
    have h4_p3 : ρ4.lookupTy (clgP3 ℓ5) .int = ⊥ := by
      dsimp only [ρ4]
      rw [substEnvR_lookupTy_of_not_mem (show clgP3 ℓ5 ∉ clgAl3 ℓ5 by
          simp [clgP3, clgAl3, clgA35, clgVarL, clgVarR, clgStepL, ℓ5]),
        EnvR.lookupTy_insertTy_self]
    rw [h4_p3, hbind_bot]
    set ρ5 : EnvR := substEnvR (clgP4 ℓ5) ∅ (ρ4.insertTy (clgP4 ℓ5) .int ⊥)
    have h5_p4 : (ρ5.insertTy (.loc [1, 1]) .int (Flat.val b)).lookupTy (clgP4 ℓ5) .int = ⊥ := by
      rw [EnvR.lookupTy_insertTy_of_ne _ (show clgP4 ℓ5 ≠ Name.loc [1, 1] by
        simp [clgP4, clgVarL, ℓ5])]
      dsimp only [ρ5]
      rw [substEnvR_lookupTy_of_not_mem (Finset.notMem_empty _), EnvR.lookupTy_insertTy_self]
    rw [h5_p4, hbind_bot]

end

end Papers.arxiv_2201_00495
