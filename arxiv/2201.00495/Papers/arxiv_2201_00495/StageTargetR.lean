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

public import Papers.arxiv_2201_00495.StageTarget

/-!
# Extensional Target Stage `targetR` (`X = R`) for `Codec`

This module constructs the extensional domain-valued target stage `targetR : StageTarget`
(`X = R`, Fig. 3(c), `DR`, `bindR`, `bindRecR`), proving ω-Scott-continuity of every code
combinator and of both non-recursive (`bindR`) and mutually recursive (`bindRecR`) virtual-binding
materializers via shape-indexed order isomorphisms `TupleR (bsToList s ds) ≃o TupleTy s`.

## Main definitions

* `targetR`: concrete extensional target stage for `X = R`.

## Main results

* `toDynR_ωScottContinuous`, `mkUnOpR_ωScottContinuous`, `mkBinOpR_ωScottContinuous`,
  `mkLamR_ωScottContinuous`, `mkAppR_ωScottContinuous`, `mkIfR_ωScottContinuous`,
  `mkLetR_ωScottContinuous`, `bindTableR_ωScottContinuous`, `bindRecTableR_ωScottContinuous`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Continuity of `DR` Combinators -/

private theorem dr_eval_at_cont {t : BaseTy} (ρ : EnvR) (ℓ : Loc) :
    ωScottContinuous (fun d : DR t => d.toHom ρ ℓ) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h ρ ℓ, fun _ => rfl⟩

private theorem dr_toHom_cont {t : BaseTy} : ωScottContinuous (DR.toHom (t := t)) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h, fun _ => rfl⟩

private theorem dr_of_pointwise_cont {α : Type*} [OmegaCompletePartialOrder α] {t : BaseTy}
    (F : α → DR t) (hF : ∀ ρ ℓ, ωScottContinuous (fun a => (F a).toHom ρ ℓ)) :
    ωScottContinuous F := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ h ρ ℓ => (hF ρ ℓ).monotone h, fun c => ?_⟩
  apply DR.ext; apply ContinuousHom.ext; intro ρ; funext ℓ
  exact (hF ρ ℓ).map_ωSup c

/-- Injection `DR t → DynDR` is ω-Scott-continuous. -/
theorem toDynR_ωScottContinuous (t : BaseTy) : ωScottContinuous (fun d : DR t => DynDR.mk t d) := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ h => ⟨rfl, h⟩, fun c => DynDR.ext rfl rfl⟩

/-- `mkUnOpR` is ω-Scott-continuous. -/
theorem mkUnOpR_ωScottContinuous (op : BaseUnOp) : ωScottContinuous (mkUnOpR op) := by
  cases op
  exact dr_of_pointwise_cont _ fun ρ ℓ =>
    show ωScottContinuous (fun d : DR .int =>
        Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun a => Flat.val (a + 1)) from
      Flat.bindCPO_ωScottContinuous (dr_eval_at_cont ρ (1 :: ℓ)) fun a =>
        const_ωScottContinuous (Flat.val (a + 1))

/-- `mkBinOpR` is jointly ω-Scott-continuous. -/
theorem mkBinOpR_ωScottContinuous (op : BaseBinOp) :
    ωScottContinuous (fun p : DR .int × DR .int => mkBinOpR op p.1 p.2) :=
  dr_of_pointwise_cont _ fun ρ ℓ =>
    show ωScottContinuous (fun p : DR .int × DR .int =>
        Flat.bindCPO (p.1.toHom ρ (1 :: ℓ)) fun a =>
          Flat.bindCPO (p.2.toHom ρ (2 :: ℓ)) fun b => evalBinOpR op a b) from
      Flat.bindCPO_ωScottContinuous ((dr_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
        fun a =>
          Flat.bindCPO_ωScottContinuous
            ((dr_eval_at_cont ρ (2 :: ℓ)).comp prod_snd_ωScottContinuous)
            fun b => const_ωScottContinuous (evalBinOpR op a b)

/-- `mkLamR` is ω-Scott-continuous. -/
theorem mkLamR_ωScottContinuous (v : Name) (t₁ t₂ : BaseTy) :
    ωScottContinuous (mkLamR v (t₁ := t₁) (t₂ := t₂)) :=
  dr_of_pointwise_cont _ fun ρ ℓ => by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun _ _ h x => h (ρ.insertTy v t₁ x) (1 :: ℓ), fun c => ?_⟩
    apply ContinuousHom.ext; intro x; rfl

/-- `mkAppR` is jointly ω-Scott-continuous. -/
theorem mkAppR_ωScottContinuous (t₁ t₂ : BaseTy) :
    ωScottContinuous (fun p : DR (.arrow t₁ t₂) × DR t₁ => mkAppR p.1 p.2) :=
  dr_of_pointwise_cont _ fun ρ ℓ =>
    ContinuousHom.ωScottContinuous_apply
      ((dr_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
      ((dr_eval_at_cont ρ (2 :: ℓ)).comp prod_snd_ωScottContinuous)

/-- `mkIfR` is jointly ω-Scott-continuous. -/
theorem mkIfR_ωScottContinuous (t : BaseTy) :
    ωScottContinuous (fun p : DR .bool × DR t × DR t => mkIfR p.1 p.2.1 p.2.2) :=
  dr_of_pointwise_cont _ fun ρ ℓ =>
    show ωScottContinuous (fun p : DR .bool × DR t × DR t =>
        Flat.bindCPO (p.1.toHom ρ (1 :: ℓ)) fun b =>
          if b then p.2.1.toHom ρ (2 :: ℓ) else p.2.2.toHom ρ (3 :: ℓ)) from
      Flat.bindCPO_ωScottContinuous ((dr_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
        fun b => by
          cases b
          · exact (dr_eval_at_cont ρ (3 :: ℓ)).comp
              (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)
          · exact (dr_eval_at_cont ρ (2 :: ℓ)).comp
              (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)

/-- `mkLetR` is jointly ω-Scott-continuous. -/
theorem mkLetR_ωScottContinuous (v : Name) (t₁ t₂ : BaseTy) :
    ωScottContinuous (fun p : DR t₁ × DR t₂ => mkLetR v p.1 p.2) :=
  dr_of_pointwise_cont _ fun ρ ℓ =>
    show ωScottContinuous (fun p : DR t₁ × DR t₂ =>
        (p.2.toHom (ρ.insertTy v t₁ (p.1.toHom ρ (1 :: ℓ)))) (2 :: ℓ)) from
      (pi_eval_ωScottContinuous (2 :: ℓ)).comp
        (ContinuousHom.ωScottContinuous_apply
          (dr_toHom_cont.comp prod_snd_ωScottContinuous)
          ((insertTy_const_env_cont v t₁ ρ).comp
            ((dr_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)))

/-- `substR` is ω-Scott-continuous. -/
theorem substR_ωScottContinuous (n : Name) (aliases : Finset Name) (t : BaseTy) :
    ωScottContinuous (substR n aliases (t := t)) :=
  dr_of_pointwise_cont _ fun ρ ℓ => dr_eval_at_cont (substEnvR n aliases ρ) ℓ

/-- `substAllR` is ω-Scott-continuous. -/
theorem substAllR_ωScottContinuous (aliasList : List (Name × Finset Name)) (t : BaseTy) :
    ωScottContinuous (substAllR aliasList (t := t)) := by
  induction aliasList with
  | nil => exact ωScottContinuous.id
  | cons p rest ih => exact (substR_ωScottContinuous p.1 p.2 t).comp ih

/-! ### Continuity of `bindR` over `VTable` -/

private theorem dynDR_chain_cast_eq {ch : Chain DynDR} {ty : BaseTy} (h0 : (ch 0).ty = ty) (i : ℕ) :
    (ch i).ty = ty :=
  ((ch.monotone (Nat.zero_le i)).1.symm).trans h0

private theorem dynDR_cast_denot_le {a b : DynDR} (h : a ≤ b) {ty : BaseTy}
    (ha : a.ty = ty) (hb : b.ty = ty) : ha ▸ a.denot ≤ hb ▸ b.denot := by
  rcases h with ⟨ht, hd⟩
  cases a; cases b; dsimp only at ha hb ht hd; subst ha; subst ht; exact hd

private theorem dynDR_eqRec_eqRec {a b c : BaseTy} (hab : a = b) (hac : a = c) (hbc : b = c)
    (d : DR b) : hac ▸ (hab.symm ▸ d) = hbc ▸ d := by
  subst hab; subst hbc; rfl

private theorem dynDR_ωSup_cast {ch : Chain DynDR} {ty : BaseTy} (h0 : (ch 0).ty = ty) :
    h0 ▸ (ωSup ch).denot =
      ωSup ({ toFun := fun i => (dynDR_chain_cast_eq h0 i) ▸ (ch i).denot
              monotone' := fun _ _ hij => dynDR_cast_denot_le (ch.monotone hij) _ _ } :
        Chain (DR ty)) := by
  change h0 ▸ ωSup (DynDR.chainDenot ch) = _
  have hcast : ∀ {a : BaseTy} (ha : a = ty) (c' : Chain (DR a)),
      ha ▸ ωSup c' = ωSup (c'.map ⟨fun u => ha ▸ u, fun _ _ h => by subst ha; exact h⟩) := by
    intro a ha c'; subst ha; rfl
  rw [hcast h0]
  apply congrArg ωSup; apply Chain.ext; funext i
  exact dynDR_eqRec_eqRec (ch.monotone (Nat.zero_le i)).1 h0 (dynDR_chain_cast_eq h0 i) (ch i).denot

private theorem mkLetR_cast_rhs (x : Name) {t₁ t₂ t : BaseTy} (h : t₁ = t₂) (e : DR t₁) (b : DR t) :
    mkLetR x (h ▸ e) b = mkLetR x e b := by
  subst h; rfl

private theorem substAllR_cast (al : List (Name × Finset Name)) {t₁ t₂ : BaseTy} (h : t₁ = t₂)
    (e : DR t₁) : substAllR al (h ▸ e) = h ▸ substAllR al e := by
  subst h; rfl

private theorem dynDR_ωSup_mk (ch : Chain DynDR) :
    ωSup ch = DynDR.mk (ch 0).ty
      (ωSup ({ toFun := fun i => (dynDR_chain_cast_eq (ch := ch) rfl i) ▸ (ch i).denot
               monotone' := fun _ _ hij => dynDR_cast_denot_le (ch.monotone hij) _ _ } :
        Chain (DR (ch 0).ty))) :=
  DynDR.ext rfl (dynDR_ωSup_cast (ch := ch) rfl)

private noncomputable def bindKeysR {C : Type*} (ks : List MemoKey)
    (v : VTable MemoKey DynDR C) {t : BaseTy} (body : DR t) : DR t :=
  ks.foldr (fun k acc =>
    match v.binds.lookup k with
    | some cls =>
      match cls.rhs with
      | .inl d => mkLetR cls.name d.denot (substR cls.name cls.aliases acc)
      | .inr _ => acc
    | none => acc) body

private theorem bindR_ordered_eq_bindKeysR {C : Type*} (v : VTable MemoKey DynDR C) {t : BaseTy}
    (body : DR t) :
    bindR (v.ordered.map Prod.snd) body = bindKeysR v.orderedKeys v body := by
  rw [bindR_eq_foldr, VTable.ordered_eq]
  unfold bindKeysR
  generalize v.orderedKeys = ks
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons, List.foldr_cons]
    cases h : v.binds.lookup k with
    | none => simpa using ih
    | some cls => simp [ih]; cases cls.rhs <;> rfl

private theorem bindKeysR_cont {C : Type*} [OmegaCompletePartialOrder C] {t : BaseTy}
    (ks : List MemoKey) :
    ωScottContinuous (fun p : VTable MemoKey DynDR C × DR t => bindKeysR ks p.1 p.2) := by
  induction ks with
  | nil => exact prod_snd_ωScottContinuous
  | cons k rest ih =>
    have hmono : Monotone (fun p : VTable MemoKey DynDR C × DR t =>
        bindKeysR (k :: rest) p.1 p.2) := by
      rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
      have hrec : bindKeysR rest v₁ b₁ ≤ bindKeysR rest v₂ b₂ := ih.monotone ⟨hv, hb⟩
      dsimp only; simp only [bindKeysR, List.foldr_cons]
      cases h1 : v₁.binds.lookup k with
      | none => rw [vtable_lookup_none_of_le hv h1]; exact hrec
      | some c₁ =>
        obtain ⟨c₂, h2, hc⟩ := vtable_lookup_mem_of_le hv h1
        rw [h2]; dsimp only
        cases hr1 : c₁.rhs with
        | inr _ =>
          cases hr2 : c₂.rhs with
          | inr _ => exact hrec
          | inl _ => exact False.elim (vclass_le_inr_inl_false hc hr1 hr2)
        | inl d₁ =>
          cases hr2 : c₂.rhs with
          | inr _ => exact False.elim (vclass_le_inl_inr_false hc hr1 hr2)
          | inl d₂ =>
            have hd : d₁ ≤ d₂ := vclass_le_inl_inl hc hr1 hr2
            rcases d₁ with ⟨t₁, e₁⟩; rcases d₂ with ⟨t₂, e₂⟩
            rcases hd with ⟨hteq, hden⟩; dsimp only at hteq hden; subst hteq
            rw [hc.1, hc.2.1]
            exact (mkLetR_ωScottContinuous c₂.name t₁ t).monotone
              (show (e₁, substR c₂.name c₂.aliases (bindKeysR rest v₁ b₁)) ≤
                (e₂, substR c₂.name c₂.aliases (bindKeysR rest v₂ b₂)) from
                ⟨hden, (substR_ωScottContinuous c₂.name c₂.aliases t).monotone hrec⟩)
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨hmono, fun c => ?_⟩
    let vC := c.map OrderHom.fst
    let recC : Chain (DR t) := c.map ⟨fun p => bindKeysR rest p.1 p.2, ih.monotone⟩
    have hrecSup : bindKeysR rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = ωSup recC :=
      ih.map_ωSup c
    change bindKeysR (k :: rest) (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
    simp only [bindKeysR, List.foldr_cons]
    cases h0 : (vC 0).binds.lookup k with
    | none =>
      rw [vtable_chain_lookup_ωSup_none vC h0]
      change bindKeysR rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
      rw [hrecSup]
      apply congrArg ωSup; apply Chain.ext; funext i
      have hi : (c i).1.binds.lookup k = none :=
        vtable_lookup_none_of_le (vC.monotone (Nat.zero_le i)) h0
      change bindKeysR rest (c i).1 (c i).2 = bindKeysR (k :: rest) (c i).1 (c i).2
      simp only [bindKeysR, List.foldr_cons, hi]
    | some c₀ =>
      obtain ⟨ch, hch, hsupLk⟩ := vtable_chain_lookup_ωSup vC h0
      rw [hsupLk]; dsimp only
      cases hr0 : (ch 0).rhs with
      | inr _ =>
        obtain ⟨hchi, _, _, _, hsupR⟩ := vclass_chain_inr_ωSup ch hr0
        rw [hsupR]
        change bindKeysR rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
        rw [hrecSup]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨_, _, _, hri⟩ := hchi i
        have hli : (c i).1.binds.lookup k = some (ch i) := hch i
        change bindKeysR rest (c i).1 (c i).2 = bindKeysR (k :: rest) (c i).1 (c i).2
        simp only [bindKeysR, List.foldr_cons, hli, hri]
      | inl d₀ =>
        obtain ⟨dc, hdc, hnm, hal, hsupR⟩ := vclass_chain_inl_ωSup ch hr0
        rw [hsupR, hnm, hal]
        let dTyped : Chain (DR (dc 0).ty) :=
          { toFun := fun i => (dynDR_chain_cast_eq (ch := dc) rfl i) ▸ (dc i).denot
            monotone' := fun _ _ hij => dynDR_cast_denot_le (dc.monotone hij) _ _ }
        change mkLetR (ch 0).name (ωSup dc).denot (substR (ch 0).name (ch 0).aliases
          (bindKeysR rest (ωSup vC) (ωSup (c.map OrderHom.snd)))) = _
        rw [hrecSup, dynDR_ωSup_mk dc]
        have hcomp := ((mkLetR_ωScottContinuous (ch 0).name (dc 0).ty t).comp
          (pair_ωScottContinuous prod_fst_ωScottContinuous
            ((substR_ωScottContinuous (ch 0).name (ch 0).aliases t).comp
              prod_snd_ωScottContinuous))).map_ωSup (dTyped.zip recC)
        rw [Prod.ωSup_zip] at hcomp
        dsimp only [Function.comp_apply] at hcomp
        change mkLetR (ch 0).name (ωSup dTyped)
          (substR (ch 0).name (ch 0).aliases (ωSup recC)) = _
        rw [hcomp]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨hnmi, hali, hri⟩ := hdc i
        have hli : (c i).1.binds.lookup k = some (ch i) := hch i
        change mkLetR (ch 0).name ((dynDR_chain_cast_eq (ch := dc) rfl i) ▸ (dc i).denot)
            (substR (ch 0).name (ch 0).aliases (bindKeysR rest (c i).1 (c i).2)) =
          bindKeysR (k :: rest) (c i).1 (c i).2
        simp only [bindKeysR, List.foldr_cons, hli, hri, hnmi, hali]
        exact mkLetR_cast_rhs _ _ _ _

/-- `bindR (v.ordered.map Prod.snd) body` is jointly ω-Scott-continuous in `(v, body)`. -/
theorem bindTableR_ωScottContinuous {C : Type*} [OmegaCompletePartialOrder C] (t : BaseTy) :
    ωScottContinuous (fun p : VTable MemoKey DynDR C × DR t =>
      bindR (p.1.ordered.map Prod.snd) p.2) := by
  have hmono : Monotone (fun p : VTable MemoKey DynDR C × DR t =>
      bindR (p.1.ordered.map Prod.snd) p.2) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
    dsimp only
    rw [bindR_ordered_eq_bindKeysR, bindR_ordered_eq_bindKeysR, vtable_orderedKeys_eq_of_le hv]
    exact (bindKeysR_cont v₂.orderedKeys).monotone ⟨hv, hb⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let ks := (c 0).1.orderedKeys
  have hks : ∀ i, (c i).1.orderedKeys = ks := fun i =>
    (vtable_orderedKeys_eq_of_le (c.monotone (Nat.zero_le i)).1).symm
  have hksSup : (ωSup (c.map OrderHom.fst)).orderedKeys = ks :=
    (vtable_orderedKeys_eq_of_le (le_ωSup (c.map OrderHom.fst) 0)).symm
  change bindR ((ωSup (c.map OrderHom.fst)).ordered.map Prod.snd) (ωSup (c.map OrderHom.snd)) = _
  rw [bindR_ordered_eq_bindKeysR, hksSup]
  change bindKeysR ks (ωSup c).1 (ωSup c).2 = _
  rw [(bindKeysR_cont (C := C) (t := t) ks).map_ωSup c]
  apply congrArg ωSup; apply Chain.ext; funext i
  change bindKeysR ks (c i).1 (c i).2 = bindR ((c i).1.ordered.map Prod.snd) (c i).2
  rw [bindR_ordered_eq_bindKeysR, hks i]

/-! ### Shape-Indexed Order-Isomorphic Continuity of `mkLetRecR` and `bindRecR` -/

@[reducible] private noncomputable def tupleDomTy : List (Name × BaseTy) → PointedCPO
  | [] => ⟨BottomUnit.{0}, inferInstance, inferInstance⟩
  | (_, ty) :: rest =>
    let dr := tupleDomTy rest
    let _ := dr.cpo; let _ := dr.bot
    ⟨TR ty × dr.carrier, inferInstance, inferInstance⟩

private abbrev TupleTy (s : List (Name × BaseTy)) : Type := (tupleDomTy s).carrier

private noncomputable instance instCpoTupleTy (s : List (Name × BaseTy)) :
    OmegaCompletePartialOrder (TupleTy s) := (tupleDomTy s).cpo

private noncomputable instance instBotTupleTy (s : List (Name × BaseTy)) :
    OrderBot (TupleTy s) := (tupleDomTy s).bot

@[reducible] private noncomputable def bsDomTy : List (Name × BaseTy) → PointedCPO
  | [] => ⟨BottomUnit.{0}, inferInstance, inferInstance⟩
  | (_, ty) :: rest =>
    let dr := bsDomTy rest
    let _ := dr.cpo; let _ := dr.bot
    ⟨DR ty × dr.carrier, inferInstance, inferInstance⟩

private abbrev BSOfShape (s : List (Name × BaseTy)) : Type := (bsDomTy s).carrier

private noncomputable instance instCpoBSOfShape (s : List (Name × BaseTy)) :
    OmegaCompletePartialOrder (BSOfShape s) := (bsDomTy s).cpo

private noncomputable def bsToList : (s : List (Name × BaseTy)) → BSOfShape s → List (Name × DynDR)
  | [], _ => []
  | (x, ty) :: rest, (d, ds) => (x, ⟨ty, d⟩) :: bsToList rest ds

private noncomputable def extendTupleTy : (s : List (Name × BaseTy)) → TupleTy s → EnvR → EnvR
  | [], _, ρ => ρ
  | (x, ty) :: rest, (v, vs), ρ => (extendTupleTy rest vs ρ).insertTy x ty v

private theorem extendTupleTy_cont (s : List (Name × BaseTy)) (ρ : EnvR) :
    ωScottContinuous (fun vs : TupleTy s => extendTupleTy s vs ρ) := by
  induction s with
  | nil => exact const_ωScottContinuous ρ
  | cons hd rest ih =>
    rcases hd with ⟨x, ty⟩
    exact (EnvR.insertTy_ωScottContinuous x ty).comp
      (pair_ωScottContinuous prod_fst_ωScottContinuous (ih.comp prod_snd_ωScottContinuous))

private noncomputable def evalTupleTy :
    (s : List (Name × BaseTy)) → BSOfShape s → EnvR → Loc → ℕ → TupleTy s
  | [], _, _, _, _ => BottomUnit.unit
  | (_, _) :: rest, (d, ds), ρ', ℓ, idx =>
      (d.toHom ρ' (idx :: ℓ), evalTupleTy rest ds ρ' ℓ (idx + 1))

private theorem evalTupleTy_cont (s : List (Name × BaseTy)) (ℓ : Loc) :
    ∀ idx : ℕ, ωScottContinuous (fun p : BSOfShape s × EnvR => evalTupleTy s p.1 p.2 ℓ idx) := by
  induction s with
  | nil => intro _; exact const_ωScottContinuous BottomUnit.unit
  | cons hd rest ih =>
    intro idx; rcases hd with ⟨_, ty⟩
    have hhead : ωScottContinuous (fun p : (DR ty × BSOfShape rest) × EnvR =>
        p.1.1.toHom p.2 (idx :: ℓ)) :=
      (pi_eval_ωScottContinuous (idx :: ℓ)).comp
        (ContinuousHom.ωScottContinuous_apply
          (dr_toHom_cont.comp (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous))
          prod_snd_ωScottContinuous)
    have htail : ωScottContinuous (fun p : (DR ty × BSOfShape rest) × EnvR =>
        evalTupleTy rest p.1.2 p.2 ℓ (idx + 1)) :=
      (ih (idx + 1)).comp
        (pair_ωScottContinuous (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous)
          prod_snd_ωScottContinuous)
    exact pair_ωScottContinuous hhead htail

private noncomputable def letRecStepTy (s : List (Name × BaseTy)) (ℓ : Loc) (ρ : EnvR)
    (ds : BSOfShape s) (vs : TupleTy s) : TupleTy s :=
  evalTupleTy s ds (extendTupleTy s vs ρ) ℓ 1

private theorem letRecStepTy_cont_joint (s : List (Name × BaseTy)) (ℓ : Loc) (ρ : EnvR) :
    ωScottContinuous (fun p : BSOfShape s × TupleTy s => letRecStepTy s ℓ ρ p.1 p.2) :=
  (evalTupleTy_cont s ℓ 1).comp
    (pair_ωScottContinuous prod_fst_ωScottContinuous
      ((extendTupleTy_cont s ρ).comp prod_snd_ωScottContinuous))

private theorem letRecStepTy_cont_vs (s : List (Name × BaseTy)) (ℓ : Loc) (ρ : EnvR)
    (ds : BSOfShape s) : ωScottContinuous (letRecStepTy s ℓ ρ ds) :=
  (letRecStepTy_cont_joint s ℓ ρ).comp
    (pair_ωScottContinuous (const_ωScottContinuous ds) ωScottContinuous.id)

private noncomputable def letRecFixTy (s : List (Name × BaseTy)) (ℓ : Loc) (ρ : EnvR)
    (ds : BSOfShape s) : TupleTy s :=
  kleeneFix (letRecStepTy s ℓ ρ) (letRecStepTy_cont_vs s ℓ ρ) ds

private theorem letRecFixTy_cont (s : List (Name × BaseTy)) (ℓ : Loc) (ρ : EnvR) :
    ωScottContinuous (letRecFixTy s ℓ ρ) :=
  kleeneFix_ωScottContinuous (letRecStepTy s ℓ ρ)
    (letRecStepTy_cont_joint s ℓ ρ) (letRecStepTy_cont_vs s ℓ ρ)

private noncomputable def tupleEquiv :
    (s : List (Name × BaseTy)) → (ds : BSOfShape s) → TupleR (bsToList s ds) ≃o TupleTy s
  | [], _ => OrderIso.refl BottomUnit
  | (_, _) :: rest, (_, ds) => OrderIso.prodCongr (OrderIso.refl _) (tupleEquiv rest ds)

private theorem extendTupleR_eq_tupleEquiv :
    (s : List (Name × BaseTy)) → (ds : BSOfShape s) →
      ∀ (v : TupleR (bsToList s ds)) (ρ : EnvR),
        extendTupleR (bsToList s ds) v ρ = extendTupleTy s (tupleEquiv s ds v) ρ
  | [], _, _, _ => rfl
  | (_, _) :: rest, (_, ds), (v1, v2), ρ => by
    change (extendTupleR (bsToList rest ds) v2 ρ).insertTy _ _ v1 =
      (extendTupleTy rest (tupleEquiv rest ds v2) ρ).insertTy _ _ v1
    rw [extendTupleR_eq_tupleEquiv rest ds v2 ρ]

private theorem evalTupleR_eq_tupleEquiv :
    (s : List (Name × BaseTy)) → (ds : BSOfShape s) →
      ∀ (ρ' : EnvR) (ℓ : Loc) (idx : ℕ),
        tupleEquiv s ds (evalTupleR (bsToList s ds) ρ' ℓ idx) = evalTupleTy s ds ρ' ℓ idx
  | [], _, _, _, _ => rfl
  | (_, _) :: rest, (d, ds), ρ', ℓ, idx => by
    change (d.toHom ρ' (idx :: ℓ),
        tupleEquiv rest ds (evalTupleR (bsToList rest ds) ρ' ℓ (idx + 1))) =
      (d.toHom ρ' (idx :: ℓ), evalTupleTy rest ds ρ' ℓ (idx + 1))
    rw [evalTupleR_eq_tupleEquiv rest ds ρ' ℓ (idx + 1)]

private theorem letRecStep_tupleEquiv (s : List (Name × BaseTy)) (ds : BSOfShape s)
    (ℓ : Loc) (ρ : EnvR) (v : TupleR (bsToList s ds)) :
    tupleEquiv s ds (letRecStepR (bsToList s ds) ℓ ρ v) =
      letRecStepTy s ℓ ρ ds (tupleEquiv s ds v) := by
  rw [letRecStepR_eq]
  unfold letRecStepTy
  rw [extendTupleR_eq_tupleEquiv s ds v ρ, evalTupleR_eq_tupleEquiv s ds _ ℓ 1]

private theorem mkLetRecR_bsToList_eq (s : List (Name × BaseTy)) (ds : BSOfShape s) {t : BaseTy}
    (body : DR t) (ρ : EnvR) (ℓ : Loc) :
    (mkLetRecR (bsToList s ds) body).toHom ρ ℓ =
      body.toHom (extendTupleTy s (letRecFixTy s ℓ ρ ds) ρ) (0 :: ℓ) := by
  have hfix : tupleEquiv s ds (letRecFixR (bsToList s ds) ℓ ρ) = letRecFixTy s ℓ ρ ds := by
    apply le_antisymm
    · rw [← (tupleEquiv s ds).le_symm_apply]
      apply letRecFixR_le_prefixed
      rw [← (tupleEquiv s ds).le_iff_le, letRecStep_tupleEquiv, (tupleEquiv s ds).apply_symm_apply]
      exact (kleeneFix_eq (letRecStepTy s ℓ ρ) (letRecStepTy_cont_vs s ℓ ρ) ds).le
    · apply kleeneFix_le_prefixed
      rw [← letRecStep_tupleEquiv, letRecFixR_eq]
  rw [mkLetRecR_apply, extendTupleR_eq_tupleEquiv, hfix]

private theorem filterMap_lookup_forall₂_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DynDR C} (hv : v₁ ≤ v₂) (ks : List MemoKey) :
    List.Forall₂ (· ≤ ·)
      (ks.filterMap fun k => v₁.binds.lookup k)
      (ks.filterMap fun k => v₂.binds.lookup k) := by
  induction ks with
  | nil => exact List.Forall₂.nil
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    cases h1 : v₁.binds.lookup k with
    | none => rw [vtable_lookup_none_of_le hv h1]; exact ih
    | some c₁ =>
      obtain ⟨c₂, h2, hc⟩ := vtable_lookup_mem_of_le hv h1
      rw [h2]; exact List.Forall₂.cons hc ih

private def recShape {C : Type*} (v : VTable MemoKey DynDR C) : List (Name × BaseTy) :=
  (v.ordered.map Prod.snd).filterMap fun cls =>
    match cls.rhs with
    | .inl d => some (cls.name, d.ty)
    | .inr _ => none

private theorem recShape_eq_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DynDR C} (hv : v₁ ≤ v₂) : recShape v₁ = recShape v₂ := by
  unfold recShape
  rw [vtable_ordered_map_snd v₁, vtable_ordered_map_snd v₂, vtable_orderedKeys_eq_of_le hv]
  suffices ∀ {l₁ l₂ : List (VClass DynDR C)}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      l₁.filterMap (fun cls =>
        match cls.rhs with | .inl d => some (cls.name, d.ty) | .inr _ => none) =
      l₂.filterMap (fun cls =>
        match cls.rhs with | .inl d => some (cls.name, d.ty) | .inr _ => none) from
    this (filterMap_lookup_forall₂_of_le hv v₂.orderedKeys)
  intro l₁ l₂ hrel
  induction hrel with
  | nil => rfl
  | @cons c₁ c₂ _ _ hc _ ih =>
    simp only [List.filterMap_cons]
    cases hr1 : c₁.rhs with
    | inr _ =>
      cases hr2 : c₂.rhs with
      | inr _ => exact ih
      | inl _ => exact False.elim (vclass_le_inr_inl_false hc hr1 hr2)
    | inl d₁ =>
      cases hr2 : c₂.rhs with
      | inr _ => exact False.elim (vclass_le_inl_inr_false hc hr1 hr2)
      | inl d₂ =>
        have hd := vclass_le_inl_inl hc hr1 hr2
        simp [hc.1, hd.1, ih]

private theorem bindRecTableR_aliasList_eq_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DynDR C} (hv : v₁ ≤ v₂) :
    (v₁.ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) =
    (v₂.ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) := by
  rw [vtable_ordered_map_snd v₁, vtable_ordered_map_snd v₂, vtable_orderedKeys_eq_of_le hv]
  suffices ∀ {l₁ l₂ : List (VClass DynDR C)}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      l₁.map (fun cls => (cls.name, cls.aliases)) = l₂.map (fun cls => (cls.name, cls.aliases)) from
    this (filterMap_lookup_forall₂_of_le hv v₂.orderedKeys)
  intro l₁ l₂ hrel
  induction hrel with
  | nil => rfl
  | cons hc _ ih => simp [hc.1, hc.2.1, ih]

private noncomputable def listToBS :
    (l : List (Name × DynDR)) → (s : List (Name × BaseTy)) →
      (l.map fun p => (p.1, p.2.ty)) = s → BSOfShape s
  | [], [], _ => BottomUnit.unit
  | (_, d) :: rest, (_, ty) :: srest, h =>
    have hty : d.ty = ty := by
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2
    have hrest : (rest.map fun p => (p.1, p.2.ty)) = srest := by
      simp only [List.map_cons, List.cons.injEq] at h; exact h.2
    (hty ▸ d.denot, listToBS rest srest hrest)

private theorem bsToList_listToBS :
    (l : List (Name × DynDR)) → (s : List (Name × BaseTy)) →
      (h : (l.map fun p => (p.1, p.2.ty)) = s) → bsToList s (listToBS l s h) = l
  | [], [], _ => rfl
  | (x, d) :: rest, (y, ty) :: srest, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, hty⟩, hrest⟩
    rcases d with ⟨dt, dd⟩; dsimp only at hty; subst hty
    simp only [listToBS, bsToList, bsToList_listToBS rest srest hrest]

private noncomputable def recBindsOfKeys {C : Type*} (ks : List MemoKey)
    (v : VTable MemoKey DynDR C) (al : List (Name × Finset Name)) : List (Name × DynDR) :=
  (ks.filterMap (fun k => v.binds.lookup k)).filterMap fun cls =>
    match cls.rhs with
    | .inl d => some (cls.name, ⟨d.ty, substAllR al d.denot⟩)
    | .inr _ => none

private noncomputable def recBindsOf {C : Type*} (v : VTable MemoKey DynDR C)
    (al : List (Name × Finset Name)) : List (Name × DynDR) :=
  recBindsOfKeys v.orderedKeys v al

private theorem recBindsOf_eq_filterMap {C : Type*} (v : VTable MemoKey DynDR C)
    (al : List (Name × Finset Name)) :
    recBindsOf v al =
      (v.ordered.map Prod.snd).filterMap (fun cls =>
        match cls.rhs with
        | .inl d => some (cls.name, ⟨d.ty, substAllR al d.denot⟩)
        | .inr _ => none) := by
  unfold recBindsOf recBindsOfKeys
  rw [vtable_ordered_map_snd]

private theorem recBindsOf_shape {C : Type*} (v : VTable MemoKey DynDR C)
    (al : List (Name × Finset Name)) :
    ((recBindsOf v al).map fun p => (p.1, p.2.ty)) = recShape v := by
  rw [recBindsOf_eq_filterMap]
  unfold recShape
  generalize v.ordered.map Prod.snd = l
  induction l with
  | nil => rfl
  | cons cls rest ih =>
    simp only [List.filterMap_cons]
    cases cls.rhs <;> simp [ih]

private theorem listToBS_le_of_le {l₁ l₂ : List (Name × DynDR)} {s : List (Name × BaseTy)}
    (h1 : (l₁.map fun p => (p.1, p.2.ty)) = s)
    (h2 : (l₂.map fun p => (p.1, p.2.ty)) = s)
    (hle : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2) l₁ l₂) :
    listToBS l₁ s h1 ≤ listToBS l₂ s h2 := by
  induction hle generalizing s with
  | nil => cases s with | nil => exact le_rfl | cons _ _ => simp at h1
  | cons hab _ ih =>
    cases s with
    | nil => simp at h1
    | cons hd srest =>
      rcases hd with ⟨_, _⟩
      exact ⟨dynDR_cast_denot_le hab.2 _ _, ih _ _⟩

private theorem recBindsOf_forall₂_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DynDR C} (hv : v₁ ≤ v₂) (al : List (Name × Finset Name)) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2) (recBindsOf v₁ al) (recBindsOf v₂ al) := by
  unfold recBindsOf recBindsOfKeys
  rw [vtable_orderedKeys_eq_of_le hv]
  suffices ∀ {l₁ l₂ : List (VClass DynDR C)}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      List.Forall₂ (fun a b : Name × DynDR => a.1 = b.1 ∧ a.2 ≤ b.2)
        (l₁.filterMap fun cls =>
          match cls.rhs with
          | .inl d => some (cls.name, DynDR.mk d.ty (substAllR al d.denot))
          | .inr _ => none)
        (l₂.filterMap fun cls =>
          match cls.rhs with
          | .inl d => some (cls.name, DynDR.mk d.ty (substAllR al d.denot))
          | .inr _ => none) from
    this (filterMap_lookup_forall₂_of_le hv v₂.orderedKeys)
  intro l₁ l₂ hrel
  induction hrel with
  | nil => exact List.Forall₂.nil
  | @cons c₁ c₂ _ _ hc _ ih =>
    simp only [List.filterMap_cons]
    cases hr1 : c₁.rhs with
    | inr _ =>
      cases hr2 : c₂.rhs with
      | inr _ => exact ih
      | inl _ => exact False.elim (vclass_le_inr_inl_false hc hr1 hr2)
    | inl d₁ =>
      cases hr2 : c₂.rhs with
      | inr _ => exact False.elim (vclass_le_inl_inr_false hc hr1 hr2)
      | inl d₂ =>
        have hd := vclass_le_inl_inl hc hr1 hr2
        rcases d₁ with ⟨t₁, e₁⟩; rcases d₂ with ⟨t₂, e₂⟩
        rcases hd with ⟨ht, hde⟩; dsimp only at ht hde; subst ht
        exact List.Forall₂.cons ⟨hc.1, ⟨rfl, (substAllR_ωScottContinuous al t₁).monotone hde⟩⟩ ih

private theorem cast_listToBS {s₁ s₂ : List (Name × BaseTy)} (hs : s₁ = s₂)
    (l : List (Name × DynDR)) (hl : (l.map fun p => (p.1, p.2.ty)) = s₁) :
    hs ▸ listToBS l s₁ hl = listToBS l s₂ (hl.trans hs) := by
  subst hs; rfl

private theorem cast_ωSup_bs {s₁ s₂ : List (Name × BaseTy)} (hs : s₁ = s₂)
    (c : Chain (BSOfShape s₁)) : hs ▸ ωSup c = ωSup (hs ▸ c) := by
  subst hs; rfl

private theorem eq_of_cast_eq_bs {s₁ s₂ : List (Name × BaseTy)} (hs : s₁ = s₂)
    {x y : BSOfShape s₁} (h : hs ▸ x = hs ▸ y) : x = y := by
  subst hs; exact h

private theorem bsOfKeys_ωSup {C : Type*} [OmegaCompletePartialOrder C]
    (vc : Chain (VTable MemoKey DynDR C)) (al : List (Name × Finset Name))
    (ks : List MemoKey) :
    ∀ {s : List (Name × BaseTy)}
      (hsup : ((recBindsOfKeys ks (ωSup vc) al).map fun p => (p.1, p.2.ty)) = s)
      (hi : ∀ i, ((recBindsOfKeys ks (vc i) al).map fun p => (p.1, p.2.ty)) = s)
      (bsCh : Chain (BSOfShape s)),
      (∀ i, bsCh i = listToBS (recBindsOfKeys ks (vc i) al) s (hi i)) →
      listToBS (recBindsOfKeys ks (ωSup vc) al) s hsup = ωSup bsCh := by
  induction ks with
  | nil =>
    intro s hsup hi bsCh hbs
    have hs : s = [] := hsup.symm
    subst hs
    cases ωSup bsCh; rfl
  | cons k rest ih =>
    intro s hsup hi bsCh hbs
    cases h0 : (vc 0).binds.lookup k with
    | none =>
      have hsupN := vtable_chain_lookup_ωSup_none vc h0
      have hiN : ∀ i, (vc i).binds.lookup k = none := fun i =>
        vtable_lookup_none_of_le (vc.monotone (Nat.zero_le i)) h0
      have hgetSup :
          recBindsOfKeys (k :: rest) (ωSup vc) al = recBindsOfKeys rest (ωSup vc) al := by
        simp [recBindsOfKeys, hsupN]
      have hgetI : ∀ i, recBindsOfKeys (k :: rest) (vc i) al = recBindsOfKeys rest (vc i) al :=
        fun i => by simp [recBindsOfKeys, hiN i]
      have hsupR : ((recBindsOfKeys rest (ωSup vc) al).map fun p => (p.1, p.2.ty)) = s := by
        rw [← hgetSup]; exact hsup
      have hiR : ∀ i, ((recBindsOfKeys rest (vc i) al).map fun p => (p.1, p.2.ty)) = s :=
        fun i => by rw [← hgetI i]; exact hi i
      have haux := ih hsupR hiR bsCh (fun i => by
        rw [hbs i]; generalize_proofs hp1; revert hp1; rw [hgetI i]; intro hp1; rfl)
      rw [← haux]; revert hsup; rw [hgetSup]; intro hsup; rfl
    | some c₀ =>
      obtain ⟨ch, hch, hsupLk⟩ := vtable_chain_lookup_ωSup vc h0
      cases hr0 : (ch 0).rhs with
      | inr _ =>
        obtain ⟨hchi, _, _, _, hsupR⟩ := vclass_chain_inr_ωSup ch hr0
        have hgetSup : recBindsOfKeys (k :: rest) (ωSup vc) al =
            recBindsOfKeys rest (ωSup vc) al := by
          simp [recBindsOfKeys, hsupLk, hsupR]
        have hgetI : ∀ i, recBindsOfKeys (k :: rest) (vc i) al = recBindsOfKeys rest (vc i) al :=
          fun i => by obtain ⟨_, _, _, hri⟩ := hchi i; simp [recBindsOfKeys, hch i, hri]
        have hsupR' : ((recBindsOfKeys rest (ωSup vc) al).map fun p => (p.1, p.2.ty)) = s := by
          rw [← hgetSup]; exact hsup
        have hiR : ∀ i, ((recBindsOfKeys rest (vc i) al).map fun p => (p.1, p.2.ty)) = s :=
          fun i => by rw [← hgetI i]; exact hi i
        have haux := ih hsupR' hiR bsCh (fun i => by
          rw [hbs i]; generalize_proofs hp1; revert hp1; rw [hgetI i]; intro hp1; rfl)
        rw [← haux]; revert hsup; rw [hgetSup]; intro hsup; rfl
      | inl d₀ =>
        obtain ⟨dc, hdc, hnm, _, hsupR⟩ := vclass_chain_inl_ωSup ch hr0
        let dTyped : Chain (DR (dc 0).ty) :=
          { toFun := fun i => (dynDR_chain_cast_eq (ch := dc) rfl i) ▸ (dc i).denot
            monotone' := fun _ _ hij => dynDR_cast_denot_le (dc.monotone hij) _ _ }
        have hsupR' : (ωSup ch).rhs = Sum.inl (DynDR.mk (dc 0).ty (ωSup dTyped)) := by
          rw [hsupR, dynDR_ωSup_mk dc]
        let sRest := (recBindsOfKeys rest (vc 0) al).map fun p => (p.1, p.2.ty)
        have hgetSup : recBindsOfKeys (k :: rest) (ωSup vc) al =
            ((ch 0).name, ⟨(dc 0).ty, substAllR al (ωSup dTyped)⟩) ::
              recBindsOfKeys rest (ωSup vc) al := by
          simp [recBindsOfKeys, hsupLk, hsupR', hnm]
        have hgetI : ∀ i, recBindsOfKeys (k :: rest) (vc i) al =
            ((ch 0).name, ⟨(dc i).ty, substAllR al (dc i).denot⟩) ::
              recBindsOfKeys rest (vc i) al := fun i => by
          obtain ⟨hni, _, hri⟩ := hdc i; simp [recBindsOfKeys, hch i, hri, hni]
        have hsCons : s = ((ch 0).name, (dc 0).ty) :: sRest := by
          have h1 := hi 0
          rw [hgetI 0, List.map_cons] at h1
          exact h1.symm
        subst hsCons
        have hsupRest :
            ((recBindsOfKeys rest (ωSup vc) al).map fun p => (p.1, p.2.ty)) = sRest := by
          have h1 := hsup
          rw [hgetSup, List.map_cons, List.cons.injEq] at h1
          exact h1.2
        have hiRest : ∀ i, ((recBindsOfKeys rest (vc i) al).map fun p => (p.1, p.2.ty)) = sRest :=
          fun i => by
            have h1 := hi i
            rw [hgetI i, List.map_cons, List.cons.injEq] at h1
            exact h1.2
        have hbsCons : ∀ i, bsCh i =
            ((dynDR_chain_cast_eq (ch := dc) rfl i) ▸ substAllR al (dc i).denot,
              listToBS (recBindsOfKeys rest (vc i) al) sRest (hiRest i)) := fun i => by
          rw [hbs i]
          generalize_proofs hp1; revert hp1; rw [hgetI i]; intro hp1; rfl
        have htail := ih hsupRest hiRest (bsCh.map OrderHom.snd)
          (fun i => by change (bsCh i).2 = _; rw [hbsCons i])
        have hhead : substAllR al (ωSup dTyped) = ωSup (bsCh.map OrderHom.fst) := by
          rw [(substAllR_ωScottContinuous al (dc 0).ty).map_ωSup dTyped]
          apply congrArg ωSup; apply Chain.ext; funext i
          change substAllR al ((dynDR_chain_cast_eq (ch := dc) rfl i) ▸ (dc i).denot) = (bsCh i).1
          rw [hbsCons i]
          exact substAllR_cast al _ _
        have h1 : listToBS (recBindsOfKeys (k :: rest) (ωSup vc) al)
            (((ch 0).name, (dc 0).ty) :: sRest) hsup =
            (substAllR al (ωSup dTyped),
              listToBS (recBindsOfKeys rest (ωSup vc) al) sRest hsupRest) := by
          revert hsup; rw [hgetSup]; intro hsup; rfl
        rw [h1, hhead, htail]; rfl

private theorem bindRecR_eval_eq {C : Type*} (v : VTable MemoKey DynDR C) {t : BaseTy}
    (b : DR t) :
    bindRecR (v.ordered.map Prod.snd) b =
      mkLetRecR (recBindsOf v ((v.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)))
        (substAllR ((v.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)) b) := by
  rw [bindRecR_eq]
  exact congrArg (fun bs => mkLetRecR bs _) (recBindsOf_eq_filterMap v _).symm

/-- `bindRecR (v.ordered.map Prod.snd) body` is jointly ω-Scott-continuous in `(v, body)`. -/
theorem bindRecTableR_ωScottContinuous {C : Type*} [OmegaCompletePartialOrder C] (t : BaseTy) :
    ωScottContinuous (fun p : VTable MemoKey DynDR C × DR t =>
      bindRecR (p.1.ordered.map Prod.snd) p.2) := by
  refine dr_of_pointwise_cont _ fun ρ ℓ => ?_
  have hmono : Monotone (fun p : VTable MemoKey DynDR C × DR t =>
      (bindRecR (p.1.ordered.map Prod.snd) p.2).toHom ρ ℓ) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
    have hal := bindRecTableR_aliasList_eq_of_le hv
    have hs := recShape_eq_of_le hv
    set al := (v₂.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)
    set s := recShape v₂
    have h1s : ((recBindsOf v₁ al).map fun p => (p.1, p.2.ty)) = s :=
      (recBindsOf_shape v₁ al).trans hs
    have h2s : ((recBindsOf v₂ al).map fun p => (p.1, p.2.ty)) = s := recBindsOf_shape v₂ al
    dsimp only
    rw [bindRecR_eval_eq v₁ b₁, bindRecR_eval_eq v₂ b₂, hal,
      ← bsToList_listToBS (recBindsOf v₁ al) s h1s,
      ← bsToList_listToBS (recBindsOf v₂ al) s h2s, mkLetRecR_bsToList_eq, mkLetRecR_bsToList_eq]
    have hbsLe := listToBS_le_of_le h1s h2s (recBindsOf_forall₂_of_le hv al)
    have henvLe := (extendTupleTy_cont s ρ).monotone ((letRecFixTy_cont s ℓ ρ).monotone hbsLe)
    have hbodyLe := (substAllR_ωScottContinuous al t).monotone hb
    exact le_trans (hbodyLe _ (0 :: ℓ)) ((substAllR al b₂).toHom.monotone henvLe (0 :: ℓ))
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let vC := c.map OrderHom.fst
  let bC := c.map OrderHom.snd
  let ks := (vC 0).orderedKeys
  let al := ((vC 0).ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)
  let s := recShape (vC 0)
  have hal : ∀ i, ((vC i).ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) = al :=
    fun i => (bindRecTableR_aliasList_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have halSup : ((ωSup vC).ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) = al :=
    (bindRecTableR_aliasList_eq_of_le (le_ωSup vC 0)).symm
  have hks : ∀ i, (vC i).orderedKeys = ks := fun i =>
    (vtable_orderedKeys_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have hksSup : (ωSup vC).orderedKeys = ks := (vtable_orderedKeys_eq_of_le (le_ωSup vC 0)).symm
  have hsi : ∀ i, ((recBindsOfKeys ks (vC i) al).map fun p => (p.1, p.2.ty)) = s := fun i => by
    rw [← hks i]; exact (recBindsOf_shape (vC i) al).trans
      (recShape_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have hsSup : ((recBindsOfKeys ks (ωSup vC) al).map fun p => (p.1, p.2.ty)) = s := by
    rw [← hksSup]; exact (recBindsOf_shape (ωSup vC) al).trans
      (recShape_eq_of_le (le_ωSup vC 0)).symm
  let bsCh : Chain (BSOfShape s) :=
    { toFun := fun i => listToBS (recBindsOfKeys ks (vC i) al) s (hsi i)
      monotone' := fun i j hij => by
        refine listToBS_le_of_le (hsi i) (hsi j) ?_
        have h := recBindsOf_forall₂_of_le (vC.monotone hij) al
        change List.Forall₂ _ (recBindsOfKeys (vC i).orderedKeys (vC i) al)
          (recBindsOfKeys (vC j).orderedKeys (vC j) al) at h
        rwa [hks i, hks j] at h }
  have hbsSup : listToBS (recBindsOfKeys ks (ωSup vC) al) s hsSup = ωSup bsCh :=
    bsOfKeys_ωSup vC al ks hsSup hsi bsCh (fun _ => rfl)
  have hlhs : (bindRecR ((ωSup vC).ordered.map Prod.snd) (ωSup bC)).toHom ρ ℓ =
      (substAllR al (ωSup bC)).toHom
        (extendTupleTy s (letRecFixTy s ℓ ρ (ωSup bsCh)) ρ) (0 :: ℓ) := by
    rw [bindRecR_eval_eq, halSup]
    unfold recBindsOf
    rw [hksSup, ← bsToList_listToBS (recBindsOfKeys ks (ωSup vC) al) s hsSup,
      mkLetRecR_bsToList_eq, hbsSup]
  change (bindRecR ((ωSup vC).ordered.map Prod.snd) (ωSup bC)).toHom ρ ℓ = _
  rw [hlhs]
  have hevalCont : ωScottContinuous (fun p : BSOfShape s × DR t =>
      (substAllR al p.2).toHom (extendTupleTy s (letRecFixTy s ℓ ρ p.1) ρ) (0 :: ℓ)) :=
    (pi_eval_ωScottContinuous (0 :: ℓ)).comp
      (ContinuousHom.ωScottContinuous_apply
        (dr_toHom_cont.comp ((substAllR_ωScottContinuous al t).comp prod_snd_ωScottContinuous))
        (((extendTupleTy_cont s ρ).comp (letRecFixTy_cont s ℓ ρ)).comp prod_fst_ωScottContinuous))
  have hmap := hevalCont.map_ωSup (bsCh.zip bC)
  rw [Prod.ωSup_zip] at hmap
  refine hmap.trans ?_
  apply congrArg ωSup; apply Chain.ext; funext i
  change (substAllR al (bC i)).toHom (extendTupleTy s (letRecFixTy s ℓ ρ (bsCh i)) ρ) (0 :: ℓ) =
    (bindRecR ((vC i).ordered.map Prod.snd) (bC i)).toHom ρ ℓ
  rw [bindRecR_eval_eq, hal i]
  unfold recBindsOf
  rw [hks i, ← bsToList_listToBS (recBindsOfKeys ks (vC i) al) s (hsi i), mkLetRecR_bsToList_eq]
  rfl

/-- Extensional domain-valued target stage `X = R` (`DR`, Fig. 3(c)). -/
@[expose] public noncomputable def targetR : StageTarget where
  CodeVal := DR
  cpoVal := instOmegaCompletePartialOrderDR
  DynCode := DynDR
  cpoDyn := instOmegaCompletePartialOrderDynDR
  toDyn d := ⟨_, d⟩
  toDyn_cont := toDynR_ωScottContinuous
  mkVar := mkVarR
  mkInt := mkIntR
  mkBool := mkBoolR
  mkUnOp := mkUnOpR
  mkUnOp_cont := mkUnOpR_ωScottContinuous
  mkBinOp := mkBinOpR
  mkBinOp_cont := mkBinOpR_ωScottContinuous
  mkLam v _ _ := mkLamR v
  mkLam_cont := mkLamR_ωScottContinuous
  mkApp := mkAppR
  mkApp_cont := mkAppR_ωScottContinuous
  mkIf := mkIfR
  mkIf_cont := mkIfR_ωScottContinuous
  mkLet v _ _ := mkLetR v
  mkLet_cont := mkLetR_ωScottContinuous
  bindTable v body := bindR (v.ordered.map Prod.snd) body
  bindTable_cont := bindTableR_ωScottContinuous
  bindRecTable v body := bindRecR (v.ordered.map Prod.snd) body
  bindRecTable_cont := bindRecTableR_ωScottContinuous

theorem targetR_toDyn {t : BaseTy} (d : DR t) : targetR.toDyn (t := t) d = ⟨t, d⟩ := rfl
theorem targetR_mkVar (x : Name) (t : BaseTy) : targetR.mkVar x t = mkVarR x t := rfl
theorem targetR_mkInt (n : ℤ) : targetR.mkInt n = mkIntR n := rfl
theorem targetR_mkBool (b : Bool) : targetR.mkBool b = mkBoolR b := rfl
theorem targetR_mkUnOp (op : BaseUnOp) (d : DR .int) : targetR.mkUnOp op d = mkUnOpR op d := rfl
theorem targetR_mkBinOp (op : BaseBinOp) (d₁ d₂ : DR .int) :
    targetR.mkBinOp op d₁ d₂ = mkBinOpR op d₁ d₂ := rfl
theorem targetR_mkLam (v : Name) {t₁ t₂ : BaseTy} (d : DR t₂) :
    targetR.mkLam v (t₁ := t₁) (t₂ := t₂) d = mkLamR v d := rfl
theorem targetR_mkApp {t₁ t₂ : BaseTy} (d₁ : DR (.arrow t₁ t₂)) (d₂ : DR t₁) :
    targetR.mkApp (t₁ := t₁) (t₂ := t₂) d₁ d₂ = mkAppR d₁ d₂ := rfl
theorem targetR_mkIf {t : BaseTy} (dc : DR .bool) (dt de : DR t) :
    targetR.mkIf (t := t) dc dt de = mkIfR dc dt de := rfl
theorem targetR_mkLet (v : Name) {t₁ t₂ : BaseTy} (d₁ : DR t₁) (d₂ : DR t₂) :
    targetR.mkLet v (t₁ := t₁) (t₂ := t₂) d₁ d₂ = mkLetR v d₁ d₂ := rfl
theorem targetR_bindTable {t : BaseTy}
    (v : VTable MemoKey targetR.DynCode (DynCodeVal MemoKey targetR.DynCode))
    (b : targetR.CodeVal t) :
    targetR.bindTable (t := t) v b = bindR (v.ordered.map Prod.snd) b := rfl
theorem targetR_bindRecTable {t : BaseTy}
    (v : VTable MemoKey targetR.DynCode (DynCodeVal MemoKey targetR.DynCode))
    (b : targetR.CodeVal t) :
    targetR.bindRecTable (t := t) v b = bindRecR (v.ordered.map Prod.snd) b := rfl

end

end Papers.arxiv_2201_00495
