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

public import Papers.arxiv_2201_00495.BaseSemanticsS
public import Papers.arxiv_2201_00495.RecursiveDomain

/-!
# Parametric Target-Stage Interface `StageTarget` and `targetS` (`X = S`)

This module defines the abstract target-stage interface `StageTarget` parameterizing the
two-stage `Codec` semantics `E_R^X` (`arXiv:2201.00495`, §§2.2, 3.1, 3.2), provides shared
ω-Scott-continuity helpers on `VTable` and `VClass`, and constructs the intensional AST-valued
target stage `targetS` (`X = S`, Fig. 3(d)). The extensional target stage `targetR` (`X = R`)
is constructed in `StageTargetR.lean`.

## Main definitions

* `StageTarget`: uniform target-stage record carrying `CodeVal`, `DynCode`, `mk*`, `bindTable`,
  `bindRecTable`, and their ω-Scott-continuity proofs.
* `targetS`: concrete intensional target stage for `X = S` (`DS`, `bindS`, `bindRecS`).

## Main results

* `mkUnOpS_ωScottContinuous`, `mkBinOpS_ωScottContinuous`, `mkLamS_ωScottContinuous`,
  `mkAppS_ωScottContinuous`, `mkIfS_ωScottContinuous`, `mkLetS_ωScottContinuous`,
  `bindTableS_ωScottContinuous`, `bindRecTableS_ωScottContinuous`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Shared Continuity Helpers for `VTable`, `VClass`, `DR`, and `DS` -/

/-- `VTable.orderedKeys` is invariant under the same-domain, same-relation order `v₁ ≤ v₂`. -/
theorem vtable_orderedKeys_eq_of_le {K : Type*} [LinearOrder K] {D C : Type*}
    [PartialOrder D] [PartialOrder C] {v₁ v₂ : VTable K D C} (h : v₁ ≤ v₂) :
    v₁.orderedKeys = v₂.orderedKeys := by
  rw [VTable.orderedKeys_eq, VTable.orderedKeys_eq]
  have hdom : v₁.binds.dom = v₂.binds.dom := h.2.1
  have hrel : v₁.rel = v₂.rel := h.1
  have hrank : ∀ k, v₁.rank k = v₂.rank k := fun k => by simp [VTable.rank_eq, hdom, hrel]
  have hord : v₁.keyOrder = v₂.keyOrder := by
    funext a b; exact propext (by simp [VTable.keyOrder_iff, hrank])
  simp [hdom, hord]

/-- `v.ordered.map Prod.snd` equals `v.orderedKeys.filterMap (fun k => v.binds.lookup k)`. -/
theorem vtable_ordered_map_snd {K D C : Type*} [LinearOrder K] (v : VTable K D C) :
    v.ordered.map Prod.snd = v.orderedKeys.filterMap (fun k => v.binds.lookup k) := by
  rw [VTable.ordered_eq]
  generalize v.orderedKeys = ks
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    cases h : v.binds.lookup k <;> simp [ih]

/-- Pointwise evaluation on a `Pi` ω-CPO is ω-Scott-continuous. -/
theorem pi_eval_ωScottContinuous {α : Type*} {β : α → Type*}
    [∀ a, OmegaCompletePartialOrder (β a)] (a : α) :
    ωScottContinuous (fun f : (x : α) → β x => f a) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h a, fun _ => rfl⟩

/-- First projection on a product ω-CPO is ω-Scott-continuous. -/
theorem prod_fst_ωScottContinuous {α β : Type*} [OmegaCompletePartialOrder α]
    [OmegaCompletePartialOrder β] : ωScottContinuous (Prod.fst : α × β → α) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h.1, fun _ => rfl⟩

/-- Second projection on a product ω-CPO is ω-Scott-continuous. -/
theorem prod_snd_ωScottContinuous {α β : Type*} [OmegaCompletePartialOrder α]
    [OmegaCompletePartialOrder β] : ωScottContinuous (Prod.snd : α × β → β) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h.2, fun _ => rfl⟩

/-- Constructing a canonical `VClass` with `Sum.inl d` is ω-Scott-continuous in `d`. -/
theorem vclass_mk_inl_ωScottContinuous {D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (n : Name) :
    ωScottContinuous (fun d : D =>
      ({ name := n, rhs := Sum.inl d, aliases := ∅ } : VClass D C)) := by
  have hmono : Monotone (fun d : D =>
      ({ name := n, rhs := Sum.inl d, aliases := ∅ } : VClass D C)) :=
    fun _ _ h => ⟨rfl, rfl, h⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => le_antisymm ?_ ?_⟩
  · let outC : Chain (VClass D C) :=
      c.map ⟨fun d => { name := n, rhs := Sum.inl d, aliases := ∅ }, hmono⟩
    have h0 := le_ωSup outC 0
    rcases h0 with ⟨hnm, hal, hr0⟩
    cases hrSup : (ωSup outC).rhs with
    | inr _ => rw [hrSup] at hr0; exact False.elim hr0
    | inl dSup =>
      refine ⟨hnm, hal, ?_⟩
      dsimp only
      rw [hrSup]
      apply ωSup_le; intro i
      have hi := (le_ωSup outC i).2.2
      dsimp only [outC] at hi
      rw [hrSup] at hi
      exact hi
  · apply ωSup_le; intro i
    exact ⟨rfl, rfl, le_ωSup c i⟩

/-- Constructing a non-canonical `VClass` with `Sum.inr c` is ω-Scott-continuous in `c`. -/
theorem vclass_mk_inr_ωScottContinuous {D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (n : Name) :
    ωScottContinuous (fun c : C =>
      ({ name := n, rhs := Sum.inr c, aliases := ∅ } : VClass D C)) := by
  have hmono : Monotone (fun c : C =>
      ({ name := n, rhs := Sum.inr c, aliases := ∅ } : VClass D C)) :=
    fun _ _ h => ⟨rfl, rfl, h⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun ch => le_antisymm ?_ ?_⟩
  · let outC : Chain (VClass D C) :=
      ch.map ⟨fun c => { name := n, rhs := Sum.inr c, aliases := ∅ }, hmono⟩
    have h0 := le_ωSup outC 0
    rcases h0 with ⟨hnm, hal, hr0⟩
    cases hrSup : (ωSup outC).rhs with
    | inl _ => rw [hrSup] at hr0; exact False.elim hr0
    | inr cSup =>
      refine ⟨hnm, hal, ?_⟩
      dsimp only
      rw [hrSup]
      apply ωSup_le; intro i
      have hi := (le_ωSup outC i).2.2
      dsimp only [outC] at hi
      rw [hrSup] at hi
      exact hi
  · apply ωSup_le; intro i
    exact ⟨rfl, rfl, le_ωSup ch i⟩

/-- Adding a canonical `Sum.inl` binding via `VTable.addb` is jointly ω-Scott-continuous. -/
theorem addb_inl_ωScottContinuous {K D C : Type*} [DecidableEq K] [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (k : K) (n : Name) :
    ωScottContinuous (fun p : D × VTable K D C => p.2.addb k n (.inl p.1)) :=
  (VTable.addb_ωScottContinuous k n).comp
    (pair_ωScottContinuous
      ((vclass_mk_inl_ωScottContinuous (D := D) (C := C) n).comp prod_fst_ωScottContinuous)
      prod_snd_ωScottContinuous)

/-- Adding a non-canonical `Sum.inr` binding via `VTable.addb` is jointly ω-Scott-continuous. -/
theorem addb_inr_ωScottContinuous {K D C : Type*} [DecidableEq K] [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (k : K) (n : Name) :
    ωScottContinuous (fun p : C × VTable K D C => p.2.addb k n (.inr p.1)) :=
  (VTable.addb_ωScottContinuous k n).comp
    (pair_ωScottContinuous
      ((vclass_mk_inr_ωScottContinuous (D := D) (C := C) n).comp prod_fst_ωScottContinuous)
      prod_snd_ωScottContinuous)

/-- Lookup of a present key is preserved under `v₁ ≤ v₂` with monotone `VClass`. -/
theorem vtable_lookup_mem_of_le {K D C : Type*} [PartialOrder D] [PartialOrder C]
    {v₁ v₂ : VTable K D C} (hv : v₁ ≤ v₂) {k : K} {c₁ : VClass D C}
    (h1 : v₁.binds.lookup k = some c₁) :
    ∃ c₂, v₂.binds.lookup k = some c₂ ∧ c₁ ≤ c₂ := by
  have hk : k ∈ v₂.binds.dom :=
    hv.2.1 ▸ (v₁.binds.mem_dom k).mpr (by change (v₁.binds.lookup k).isSome; simp [h1])
  obtain ⟨c₂, h2⟩ := Option.isSome_iff_exists.mp ((v₂.binds.mem_dom k).mp hk)
  exact ⟨c₂, h2, hv.2.2 k c₁ c₂ h1 h2⟩

/-- Lookup of an absent key is preserved under `v₁ ≤ v₂`. -/
theorem vtable_lookup_none_of_le {K D C : Type*} [PartialOrder D] [PartialOrder C]
    {v₁ v₂ : VTable K D C} (hv : v₁ ≤ v₂) {k : K} (h1 : v₁.binds.lookup k = none) :
    v₂.binds.lookup k = none := by
  cases h2 : v₂.binds.lookup k with
  | none => rfl
  | some c₂ =>
    have hk : k ∈ v₁.binds.dom :=
      hv.2.1.symm ▸ (v₂.binds.mem_dom k).mpr (by change (v₂.binds.lookup k).isSome; simp [h2])
    have his := (v₁.binds.mem_dom k).mp hk
    change (v₁.binds.lookup k).isSome at his
    simp [h1] at his

/-- Extract a `VClass` chain from a `VTable` chain at a key present at step `0`. -/
theorem vtable_chain_lookup_ωSup {K D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (vc : Chain (VTable K D C)) {k : K} {c₀ : VClass D C}
    (h0 : (vc 0).binds.lookup k = some c₀) :
    ∃ ch : Chain (VClass D C),
      (∀ i, (vc i).binds.lookup k = some (ch i)) ∧ (ωSup vc).binds.lookup k = some (ωSup ch) := by
  let bC : Chain (DMap K (VClass D C)) := vc.map VTable.bindsHom
  have hk0 : k ∈ (bC 0).dom :=
    (vc 0).binds.mem_dom k |>.mpr (by change ((vc 0).binds.lookup k).isSome; simp [h0])
  refine ⟨DMap.chainAt bC k hk0, fun i => ?_, ?_⟩
  · obtain ⟨ci, hci, _⟩ := vtable_lookup_mem_of_le (vc.monotone (Nat.zero_le i)) h0
    have hci' : (vc i).binds.lookup k = some ci := hci
    rw [hci', DMap.chainAt_eq_of_lookup bC k hk0 i hci']
  · change (ωSup bC).lookup k = some (ωSup (DMap.chainAt bC k hk0))
    exact DMap.lookup_ωSup_of_mem bC hk0

/-- Absence at step `0` of a `VTable` chain implies absence in its `ωSup`. -/
theorem vtable_chain_lookup_ωSup_none {K D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (vc : Chain (VTable K D C)) {k : K}
    (h0 : (vc 0).binds.lookup k = none) :
    (ωSup vc).binds.lookup k = none := by
  let bC : Chain (DMap K (VClass D C)) := vc.map VTable.bindsHom
  have hk0 : k ∉ (bC 0).dom := by
    intro hmem
    have his := ((vc 0).binds.mem_dom k).mp hmem
    change ((vc 0).binds.lookup k).isSome at his
    simp [h0] at his
  change (ωSup bC).lookup k = none
  exact DMap.lookup_ωSup_of_not_mem bC hk0

/-- Extract `d₁ ≤ d₂` from `c₁ ≤ c₂` when both `VClass`es carry `Sum.inl`. -/
theorem vclass_le_inl_inl {D C : Type*} [PartialOrder D] [PartialOrder C]
    {c₁ c₂ : VClass D C} {d₁ d₂ : D} (hc : c₁ ≤ c₂)
    (h1 : c₁.rhs = Sum.inl d₁) (h2 : c₂.rhs = Sum.inl d₂) : d₁ ≤ d₂ := by
  have h := hc.2.2; rw [h1, h2] at h; exact h

/-- Contradiction from `c₁ ≤ c₂` when `c₁` is `Sum.inl` and `c₂` is `Sum.inr`. -/
theorem vclass_le_inl_inr_false {D C : Type*} [PartialOrder D] [PartialOrder C]
    {c₁ c₂ : VClass D C} {d₁ : D} {x₂ : C} (hc : c₁ ≤ c₂)
    (h1 : c₁.rhs = Sum.inl d₁) (h2 : c₂.rhs = Sum.inr x₂) : False := by
  have h := hc.2.2; rw [h1, h2] at h; exact h

/-- Contradiction from `c₁ ≤ c₂` when `c₁` is `Sum.inr` and `c₂` is `Sum.inl`. -/
theorem vclass_le_inr_inl_false {D C : Type*} [PartialOrder D] [PartialOrder C]
    {c₁ c₂ : VClass D C} {x₁ : C} {d₂ : D} (hc : c₁ ≤ c₂)
    (h1 : c₁.rhs = Sum.inr x₁) (h2 : c₂.rhs = Sum.inl d₂) : False := by
  have h := hc.2.2; rw [h1, h2] at h; exact h

/-- Extract the underlying `D`-chain from a canonical (`Sum.inl`) `VClass` chain. -/
theorem vclass_chain_inl_ωSup {D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (ch : Chain (VClass D C)) {d₀ : D}
    (h0 : (ch 0).rhs = Sum.inl d₀) :
    ∃ dc : Chain D,
      (∀ i, (ch i).name = (ch 0).name ∧ (ch i).aliases = (ch 0).aliases ∧
        (ch i).rhs = Sum.inl (dc i)) ∧
      (ωSup ch).name = (ch 0).name ∧ (ωSup ch).aliases = (ch 0).aliases ∧
      (ωSup ch).rhs = Sum.inl (ωSup dc) := by
  have hi_ex : ∀ i, ∃ d : D, (ch i).rhs = Sum.inl d := fun i => by
    cases hr : (ch i).rhs with
    | inl d => exact ⟨d, rfl⟩
    | inr _ => exact False.elim (vclass_le_inl_inr_false (ch.monotone (Nat.zero_le i)) h0 hr)
  let dc : Chain D :=
    { toFun := fun i => (hi_ex i).choose
      monotone' := fun i j hij =>
        vclass_le_inl_inl (ch.monotone hij) (hi_ex i).choose_spec (hi_ex j).choose_spec }
  have hsup0 := le_ωSup ch 0
  have hnmSup : (ωSup ch).name = (ch 0).name := hsup0.1.symm
  have halSup : (ωSup ch).aliases = (ch 0).aliases := hsup0.2.1.symm
  have hsupR : (ωSup ch).rhs = Sum.inl (ωSup dc) := by
    cases hrs : (ωSup ch).rhs with
    | inr _ => exact False.elim (vclass_le_inl_inr_false hsup0 h0 hrs)
    | inl dSup =>
      congr 1
      apply le_antisymm
      · have hub : ωSup ch ≤ ⟨(ch 0).name, Sum.inl (ωSup dc), (ch 0).aliases⟩ := by
          apply ωSup_le; intro i
          refine ⟨(ch.monotone (Nat.zero_le i)).1.symm,
            (ch.monotone (Nat.zero_le i)).2.1.symm, ?_⟩
          dsimp only
          rw [(hi_ex i).choose_spec]
          exact le_ωSup dc i
        exact vclass_le_inl_inl hub hrs rfl
      · apply ωSup_le; intro i
        exact vclass_le_inl_inl (le_ωSup ch i) (hi_ex i).choose_spec hrs
  exact ⟨dc, fun i => ⟨(ch.monotone (Nat.zero_le i)).1.symm,
    (ch.monotone (Nat.zero_le i)).2.1.symm, (hi_ex i).choose_spec⟩, hnmSup, halSup, hsupR⟩

/-- A non-canonical (`Sum.inr`) `VClass` chain remains `Sum.inr` pointwise and at `ωSup`. -/
theorem vclass_chain_inr_ωSup {D C : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder C] (ch : Chain (VClass D C)) {c₀ : C}
    (h0 : (ch 0).rhs = Sum.inr c₀) :
    (∀ i, ∃ c : C, (ch i).name = (ch 0).name ∧ (ch i).aliases = (ch 0).aliases ∧
      (ch i).rhs = Sum.inr c) ∧
    ∃ cSup : C, (ωSup ch).name = (ch 0).name ∧ (ωSup ch).aliases = (ch 0).aliases ∧
      (ωSup ch).rhs = Sum.inr cSup := by
  refine ⟨fun i => ?_, ?_⟩
  · have hle := ch.monotone (Nat.zero_le i)
    cases hr : (ch i).rhs with
    | inr ci => exact ⟨ci, hle.1.symm, hle.2.1.symm, rfl⟩
    | inl _ => exact False.elim (vclass_le_inr_inl_false hle h0 hr)
  · have hsup0 := le_ωSup ch 0
    cases hrs : (ωSup ch).rhs with
    | inl _ => exact False.elim (vclass_le_inr_inl_false hsup0 h0 hrs)
    | inr cSup => exact ⟨cSup, hsup0.1.symm, hsup0.2.1.symm, rfl⟩

/-! ### Target Stage Interface `StageTarget` -/

/-- Abstract target-stage semantics `X ∈ {R, S}` parameterizing `Codec` denotations `E_R^X`
(§2.2 L603–631, §3.1 L723–876, §3.2 L1054–1144). -/
structure StageTarget : Type 1 where
  /-- Code value domain `D_X[t]` for generated `Base` code of type `t`. -/
  CodeVal : BaseTy → Type
  /-- ω-CPO structure on `CodeVal t`. -/
  cpoVal : ∀ t, OmegaCompletePartialOrder (CodeVal t)
  /-- Dynamically typed code value stored in virtual-binding tables `𝒱'^X`. -/
  DynCode : Type
  /-- ω-CPO structure on `DynCode`. -/
  cpoDyn : OmegaCompletePartialOrder DynCode
  /-- Inject a typed code denotation into `DynCode`. -/
  toDyn : ∀ {t : BaseTy}, CodeVal t → DynCode
  /-- Continuity of `toDyn`. -/
  toDyn_cont : ∀ t,
    let _ := cpoVal t; let _ := cpoDyn
    ωScottContinuous (toDyn (t := t))
  /-- Variable reference `mkvar_X`. -/
  mkVar : Name → (t : BaseTy) → CodeVal t
  /-- Integer literal `mkint_X`. -/
  mkInt : ℤ → CodeVal .int
  /-- Boolean literal `mkbool_X`. -/
  mkBool : Bool → CodeVal .bool
  /-- Unary operator `mkunop_X`. -/
  mkUnOp : BaseUnOp → CodeVal .int → CodeVal .int
  /-- Continuity of `mkUnOp`. -/
  mkUnOp_cont : ∀ op,
    let _ := cpoVal .int
    ωScottContinuous (mkUnOp op)
  /-- Binary operator `mkbinop_X`. -/
  mkBinOp : (op : BaseBinOp) → CodeVal .int → CodeVal .int → CodeVal op.retTy
  /-- Joint continuity of `mkBinOp`. -/
  mkBinOp_cont : ∀ op,
    let _ := cpoVal .int; let _ := cpoVal op.retTy
    ωScottContinuous (fun p : CodeVal .int × CodeVal .int => mkBinOp op p.1 p.2)
  /-- Lambda abstraction `mklam_X`. -/
  mkLam : Name → {t₁ t₂ : BaseTy} → CodeVal t₂ → CodeVal (.arrow t₁ t₂)
  /-- Continuity of `mkLam`. -/
  mkLam_cont : ∀ v t₁ t₂,
    let _ := cpoVal t₂; let _ := cpoVal (.arrow t₁ t₂)
    ωScottContinuous (mkLam v (t₁ := t₁) (t₂ := t₂))
  /-- Application `mkapp_X`. -/
  mkApp : {t₁ t₂ : BaseTy} → CodeVal (.arrow t₁ t₂) → CodeVal t₁ → CodeVal t₂
  /-- Joint continuity of `mkApp`. -/
  mkApp_cont : ∀ t₁ t₂,
    let _ := cpoVal (.arrow t₁ t₂); let _ := cpoVal t₁; let _ := cpoVal t₂
    ωScottContinuous (fun p : CodeVal (.arrow t₁ t₂) × CodeVal t₁ => mkApp p.1 p.2)
  /-- Conditional `mkif_X`. -/
  mkIf : {t : BaseTy} → CodeVal .bool → CodeVal t → CodeVal t → CodeVal t
  /-- Joint continuity of `mkIf`. -/
  mkIf_cont : ∀ t,
    let _ := cpoVal .bool; let _ := cpoVal t
    ωScottContinuous (fun p : CodeVal .bool × CodeVal t × CodeVal t => mkIf p.1 p.2.1 p.2.2)
  /-- Ordinary let-binding `mklet_X`. -/
  mkLet : Name → {t₁ t₂ : BaseTy} → CodeVal t₁ → CodeVal t₂ → CodeVal t₂
  /-- Joint continuity of `mkLet`. -/
  mkLet_cont : ∀ v t₁ t₂,
    let _ := cpoVal t₁; let _ := cpoVal t₂
    ωScottContinuous (fun p : CodeVal t₁ × CodeVal t₂ => mkLet v p.1 p.2)
  /-- Non-recursive virtual-binding materializer `bind (ordered v) body` (§3.1, L836). -/
  bindTable : {t : BaseTy} →
    let _ := cpoDyn
    VTable MemoKey DynCode (DynCodeVal MemoKey DynCode) → CodeVal t → CodeVal t
  /-- Joint continuity of `bindTable`. -/
  bindTable_cont : ∀ t,
    let _ := cpoDyn; let _ := cpoVal t
    ωScottContinuous (fun p : VTable MemoKey DynCode (DynCodeVal MemoKey DynCode) × CodeVal t =>
      bindTable p.1 p.2)
  /-- Recursive virtual-binding materializer `bindRec (ordered v) body` (§3.2, L1140–1143). -/
  bindRecTable : {t : BaseTy} →
    let _ := cpoDyn
    VTable MemoKey DynCode (DynCodeVal MemoKey DynCode) → CodeVal t → CodeVal t
  /-- Joint continuity of `bindRecTable`. -/
  bindRecTable_cont : ∀ t,
    let _ := cpoDyn; let _ := cpoVal t
    ωScottContinuous (fun p : VTable MemoKey DynCode (DynCodeVal MemoKey DynCode) × CodeVal t =>
      bindRecTable p.1 p.2)

/-- ω-CPO instance on `X.CodeVal t`. -/
instance instOmegaCompletePartialOrderStageCodeVal (X : StageTarget) (t : BaseTy) :
    OmegaCompletePartialOrder (X.CodeVal t) :=
  X.cpoVal t

/-- ω-CPO instance on `X.DynCode`. -/
instance instOmegaCompletePartialOrderStageDynCode (X : StageTarget) :
    OmegaCompletePartialOrder X.DynCode :=
  X.cpoDyn

/-! ### Target Instance `targetS` (`X = S`, Intensional AST Semantics) -/

private theorem ds_eval_at_cont (ρ : EnvS) (ℓ : Loc) :
    ωScottContinuous (fun d : DS => d ρ ℓ) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h ρ ℓ, fun _ => rfl⟩

private theorem ds_of_pointwise_cont {α : Type*} [OmegaCompletePartialOrder α]
    (F : α → DS) (hF : ∀ ρ ℓ, ωScottContinuous (fun a => F a ρ ℓ)) :
    ωScottContinuous F := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ h ρ ℓ => (hF ρ ℓ).monotone h, fun c => ?_⟩
  funext ρ ℓ
  exact (hF ρ ℓ).map_ωSup c

/-- `mkUnOpS` is ω-Scott-continuous. -/
theorem mkUnOpS_ωScottContinuous (op : BaseUnOp) : ωScottContinuous (mkUnOpS op) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous (ds_eval_at_cont ρ (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _

/-- `mkBinOpS` is jointly ω-Scott-continuous. -/
theorem mkBinOpS_ωScottContinuous (op : BaseBinOp) :
    ωScottContinuous (fun p : DS × DS => mkBinOpS op p.1 p.2) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous ((ds_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
      fun _ =>
        Flat.bindCPO_ωScottContinuous
          ((ds_eval_at_cont ρ (2 :: ℓ)).comp prod_snd_ωScottContinuous) fun _ =>
            const_ωScottContinuous _

/-- `mkLamS` is ω-Scott-continuous. -/
theorem mkLamS_ωScottContinuous (v : Name) : ωScottContinuous (mkLamS v) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous (ds_eval_at_cont (ρ.insert v v) (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _

/-- `mkAppS` is jointly ω-Scott-continuous. -/
theorem mkAppS_ωScottContinuous : ωScottContinuous (fun p : DS × DS => mkAppS p.1 p.2) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous ((ds_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
      fun _ =>
        Flat.bindCPO_ωScottContinuous
          ((ds_eval_at_cont ρ (2 :: ℓ)).comp prod_snd_ωScottContinuous) fun _ =>
            const_ωScottContinuous _

/-- `mkIfS` is jointly ω-Scott-continuous. -/
theorem mkIfS_ωScottContinuous :
    ωScottContinuous (fun p : DS × DS × DS => mkIfS p.1 p.2.1 p.2.2) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous ((ds_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
      fun _ =>
        Flat.bindCPO_ωScottContinuous
          ((ds_eval_at_cont ρ (2 :: ℓ)).comp
            (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)) fun _ =>
          Flat.bindCPO_ωScottContinuous
            ((ds_eval_at_cont ρ (3 :: ℓ)).comp
              (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)) fun _ =>
            const_ωScottContinuous _

/-- `mkLetS` is jointly ω-Scott-continuous. -/
theorem mkLetS_ωScottContinuous (v : Name) :
    ωScottContinuous (fun p : DS × DS => mkLetS v p.1 p.2) :=
  ds_of_pointwise_cont _ fun ρ ℓ =>
    Flat.bindCPO_ωScottContinuous ((ds_eval_at_cont ρ (1 :: ℓ)).comp prod_fst_ωScottContinuous)
      fun _ =>
        Flat.bindCPO_ωScottContinuous
          ((ds_eval_at_cont (ρ.insert v v) (2 :: ℓ)).comp prod_snd_ωScottContinuous) fun _ =>
            const_ωScottContinuous _

/-- `substS` is ω-Scott-continuous. -/
theorem substS_ωScottContinuous (n : Name) (aliases : Finset Name) :
    ωScottContinuous (substS n aliases) :=
  ds_of_pointwise_cont _ fun ρ ℓ => ds_eval_at_cont (substEnvS n aliases ρ) ℓ

/-- `substAllS` is ω-Scott-continuous. -/
theorem substAllS_ωScottContinuous (aliasList : List (Name × Finset Name)) :
    ωScottContinuous (substAllS aliasList) := by
  induction aliasList with
  | nil => exact ωScottContinuous.id
  | cons p rest ih => exact (substS_ωScottContinuous p.1 p.2).comp ih

private def bindKeysS {C : Type*} (ks : List MemoKey) (v : VTable MemoKey DS C) (body : DS) : DS :=
  ks.foldr (fun k acc =>
    match v.binds.lookup k with
    | some cls =>
      match cls.rhs with
      | .inl d => mkLetS cls.name d (substS cls.name cls.aliases acc)
      | .inr _ => acc
    | none => acc) body

private theorem bindS_ordered_eq_bindKeysS {C : Type*} (v : VTable MemoKey DS C) (body : DS) :
    bindS (v.ordered.map Prod.snd) body = bindKeysS v.orderedKeys v body := by
  rw [bindS_eq_foldr, VTable.ordered_eq]
  unfold bindKeysS
  generalize v.orderedKeys = ks
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons, List.foldr_cons]
    cases h : v.binds.lookup k with
    | none => simpa using ih
    | some cls => simp [ih]; cases cls.rhs <;> rfl

private theorem bindKeysS_cont {C : Type*} [OmegaCompletePartialOrder C] (ks : List MemoKey) :
    ωScottContinuous (fun p : VTable MemoKey DS C × DS => bindKeysS ks p.1 p.2) := by
  induction ks with
  | nil => exact prod_snd_ωScottContinuous
  | cons k rest ih =>
    have hmono : Monotone (fun p : VTable MemoKey DS C × DS => bindKeysS (k :: rest) p.1 p.2) := by
      rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
      have hrec : bindKeysS rest v₁ b₁ ≤ bindKeysS rest v₂ b₂ := ih.monotone ⟨hv, hb⟩
      dsimp only; simp only [bindKeysS, List.foldr_cons]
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
            rw [hc.1, hc.2.1]
            exact (mkLetS_ωScottContinuous c₂.name).monotone
              (show (d₁, substS c₂.name c₂.aliases (bindKeysS rest v₁ b₁)) ≤
                (d₂, substS c₂.name c₂.aliases (bindKeysS rest v₂ b₂)) from
                ⟨vclass_le_inl_inl hc hr1 hr2,
                  (substS_ωScottContinuous c₂.name c₂.aliases).monotone hrec⟩)
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨hmono, fun c => ?_⟩
    let vC := c.map OrderHom.fst
    let recC : Chain DS := c.map ⟨fun p => bindKeysS rest p.1 p.2, ih.monotone⟩
    have hrecSup : bindKeysS rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = ωSup recC :=
      ih.map_ωSup c
    change bindKeysS (k :: rest) (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
    simp only [bindKeysS, List.foldr_cons]
    cases h0 : (vC 0).binds.lookup k with
    | none =>
      rw [vtable_chain_lookup_ωSup_none vC h0]
      change bindKeysS rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
      rw [hrecSup]
      apply congrArg ωSup; apply Chain.ext; funext i
      have hi : (c i).1.binds.lookup k = none :=
        vtable_lookup_none_of_le (vC.monotone (Nat.zero_le i)) h0
      change bindKeysS rest (c i).1 (c i).2 = bindKeysS (k :: rest) (c i).1 (c i).2
      simp only [bindKeysS, List.foldr_cons, hi]
    | some c₀ =>
      obtain ⟨ch, hch, hsupLk⟩ := vtable_chain_lookup_ωSup vC h0
      rw [hsupLk]; dsimp only
      cases hr0 : (ch 0).rhs with
      | inr _ =>
        obtain ⟨hchi, _, _, _, hsupR⟩ := vclass_chain_inr_ωSup ch hr0
        rw [hsupR]
        change bindKeysS rest (ωSup vC) (ωSup (c.map OrderHom.snd)) = _
        rw [hrecSup]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨_, _, _, hri⟩ := hchi i
        have hli : (c i).1.binds.lookup k = some (ch i) := hch i
        change bindKeysS rest (c i).1 (c i).2 = bindKeysS (k :: rest) (c i).1 (c i).2
        simp only [bindKeysS, List.foldr_cons, hli, hri]
      | inl d₀ =>
        obtain ⟨dc, hdc, hnm, hal, hsupR⟩ := vclass_chain_inl_ωSup ch hr0
        rw [hsupR, hnm, hal]
        change mkLetS (ch 0).name (ωSup dc) (substS (ch 0).name (ch 0).aliases
          (bindKeysS rest (ωSup vC) (ωSup (c.map OrderHom.snd)))) = _
        rw [hrecSup]
        have hcomp := ((mkLetS_ωScottContinuous (ch 0).name).comp
          (pair_ωScottContinuous prod_fst_ωScottContinuous
            ((substS_ωScottContinuous (ch 0).name (ch 0).aliases).comp
              prod_snd_ωScottContinuous))).map_ωSup (dc.zip recC)
        rw [Prod.ωSup_zip] at hcomp
        dsimp only [Function.comp_apply] at hcomp
        change mkLetS (ch 0).name (ωSup dc) (substS (ch 0).name (ch 0).aliases (ωSup recC)) = _
        rw [hcomp]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨hnmi, hali, hri⟩ := hdc i
        have hli : (c i).1.binds.lookup k = some (ch i) := hch i
        change mkLetS (ch 0).name (dc i)
            (substS (ch 0).name (ch 0).aliases (bindKeysS rest (c i).1 (c i).2)) =
          bindKeysS (k :: rest) (c i).1 (c i).2
        simp only [bindKeysS, List.foldr_cons, hli, hri, hnmi, hali]

/-- `bindS (v.ordered.map Prod.snd) body` is jointly ω-Scott-continuous in `(v, body)`. -/
theorem bindTableS_ωScottContinuous {C : Type*} [OmegaCompletePartialOrder C] :
    ωScottContinuous (fun p : VTable MemoKey DS C × DS =>
      bindS (p.1.ordered.map Prod.snd) p.2) := by
  have hmono : Monotone (fun p : VTable MemoKey DS C × DS =>
      bindS (p.1.ordered.map Prod.snd) p.2) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
    dsimp only
    rw [bindS_ordered_eq_bindKeysS, bindS_ordered_eq_bindKeysS, vtable_orderedKeys_eq_of_le hv]
    exact (bindKeysS_cont v₂.orderedKeys).monotone ⟨hv, hb⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let ks := (c 0).1.orderedKeys
  have hks : ∀ i, (c i).1.orderedKeys = ks := fun i =>
    (vtable_orderedKeys_eq_of_le (c.monotone (Nat.zero_le i)).1).symm
  have hksSup : (ωSup (c.map OrderHom.fst)).orderedKeys = ks :=
    (vtable_orderedKeys_eq_of_le (le_ωSup (c.map OrderHom.fst) 0)).symm
  change bindS ((ωSup (c.map OrderHom.fst)).ordered.map Prod.snd) (ωSup (c.map OrderHom.snd)) = _
  rw [bindS_ordered_eq_bindKeysS, hksSup]
  change bindKeysS ks (ωSup c).1 (ωSup c).2 = _
  rw [(bindKeysS_cont (C := C) ks).map_ωSup c]
  apply congrArg ωSup; apply Chain.ext; funext i
  change bindKeysS ks (c i).1 (c i).2 = bindS ((c i).1.ordered.map Prod.snd) (c i).2
  rw [bindS_ordered_eq_bindKeysS, hks i]

private theorem evalBindsS_of_keys_cont {C : Type*} [OmegaCompletePartialOrder C]
    (ks : List MemoKey) (aliasList : List (Name × Finset Name)) (ρ' : EnvS) (ℓ : Loc) :
    ∀ idx : ℕ, ωScottContinuous (fun v : VTable MemoKey DS C =>
      evalBindsS
        ((ks.filterMap (fun k => v.binds.lookup k)).filterMap fun cls =>
          match cls.rhs with
          | .inl d => some (cls.name, substAllS aliasList d)
          | .inr _ => none)
        ρ' ℓ idx) := by
  induction ks with
  | nil => intro _; exact const_ωScottContinuous _
  | cons k rest ih =>
    intro idx
    have hmono : Monotone (fun v : VTable MemoKey DS C =>
        evalBindsS
          (((k :: rest).filterMap (fun k' => v.binds.lookup k')).filterMap fun cls =>
            match cls.rhs with
            | .inl d => some (cls.name, substAllS aliasList d)
            | .inr _ => none)
          ρ' ℓ idx) := by
      intro v₁ v₂ hv
      dsimp only; simp only [List.filterMap_cons]
      cases h1 : v₁.binds.lookup k with
      | none => rw [vtable_lookup_none_of_le hv h1]; exact (ih idx).monotone hv
      | some c₁ =>
        obtain ⟨c₂, h2, hc⟩ := vtable_lookup_mem_of_le hv h1
        rw [h2]
        cases hr1 : c₁.rhs with
        | inr _ =>
          cases hr2 : c₂.rhs with
          | inr _ =>
            simp only [List.filterMap_cons, hr1, hr2]
            exact (ih idx).monotone hv
          | inl _ => exact False.elim (vclass_le_inr_inl_false hc hr1 hr2)
        | inl d₁ =>
          cases hr2 : c₂.rhs with
          | inr _ => exact False.elim (vclass_le_inl_inr_false hc hr1 hr2)
          | inl d₂ =>
            simp only [List.filterMap_cons, evalBindsS_cons, hc.1, hr1, hr2]
            have hstep : ωScottContinuous (fun p : DS × Flat (List (Name × BaseExpr)) =>
                Flat.bindCPO (substAllS aliasList p.1 ρ' (idx :: ℓ)) fun e =>
                  Flat.bindCPO p.2 fun erest => Flat.val ((c₂.name, e) :: erest)) :=
              Flat.bindCPO_ωScottContinuous
                ((ds_eval_at_cont ρ' (idx :: ℓ)).comp
                  ((substAllS_ωScottContinuous aliasList).comp prod_fst_ωScottContinuous)) fun e =>
                Flat.bindCPO_ωScottContinuous prod_snd_ωScottContinuous fun erest =>
                  const_ωScottContinuous (Flat.val ((c₂.name, e) :: erest))
            exact hstep.monotone
              (show (d₁, evalBindsS ((rest.filterMap (fun k' => v₁.binds.lookup k')).filterMap
                  fun cls => match cls.rhs with
                    | .inl d => some (cls.name, substAllS aliasList d) | .inr _ => none)
                  ρ' ℓ (idx + 1)) ≤
                (d₂, evalBindsS ((rest.filterMap (fun k' => v₂.binds.lookup k')).filterMap
                  fun cls => match cls.rhs with
                    | .inl d => some (cls.name, substAllS aliasList d) | .inr _ => none)
                  ρ' ℓ (idx + 1)) from
                ⟨vclass_le_inl_inl hc hr1 hr2, (ih (idx + 1)).monotone hv⟩)
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨hmono, fun vc => ?_⟩
    simp only [List.filterMap_cons]
    cases h0 : (vc 0).binds.lookup k with
    | none =>
      rw [vtable_chain_lookup_ωSup_none vc h0]; dsimp only
      rw [(ih idx).map_ωSup vc]
      apply congrArg ωSup; apply Chain.ext; funext i
      have hi : (vc i).binds.lookup k = none :=
        vtable_lookup_none_of_le (vc.monotone (Nat.zero_le i)) h0
      change evalBindsS _ ρ' ℓ idx = evalBindsS
        ((((k :: rest).filterMap (fun k' => (vc i).binds.lookup k')).filterMap fun cls =>
          match cls.rhs with | .inl d => some (cls.name, substAllS aliasList d) | .inr _ => none))
        ρ' ℓ idx
      simp only [List.filterMap_cons, hi]; rfl
    | some c₀ =>
      obtain ⟨ch, hch, hsupLk⟩ := vtable_chain_lookup_ωSup vc h0
      rw [hsupLk]; simp only [List.filterMap_cons]
      cases hr0 : (ch 0).rhs with
      | inr _ =>
        obtain ⟨hchi, _, _, _, hsupR⟩ := vclass_chain_inr_ωSup ch hr0
        rw [hsupR]; dsimp only
        rw [(ih idx).map_ωSup vc]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨_, _, _, hri⟩ := hchi i
        have hli : (vc i).binds.lookup k = some (ch i) := hch i
        change evalBindsS _ ρ' ℓ idx = evalBindsS
          ((((k :: rest).filterMap (fun k' => (vc i).binds.lookup k')).filterMap fun cls =>
            match cls.rhs with
            | .inl d => some (cls.name, substAllS aliasList d)
            | .inr _ => none)) ρ' ℓ idx
        simp only [List.filterMap_cons, hli, hri]; rfl
      | inl d₀ =>
        obtain ⟨dc, hdc, hnm, _, hsupR⟩ := vclass_chain_inl_ωSup ch hr0
        rw [hsupR, hnm]; dsimp only
        simp only [evalBindsS_cons]
        let restC : Chain (Flat (List (Name × BaseExpr))) :=
          vc.map ⟨fun v => evalBindsS
            ((rest.filterMap (fun k' => v.binds.lookup k')).filterMap fun cls =>
              match cls.rhs with
              | .inl d => some (cls.name, substAllS aliasList d)
              | .inr _ => none) ρ' ℓ (idx + 1), (ih (idx + 1)).monotone⟩
        rw [(ih (idx + 1)).map_ωSup vc]
        have hstep := (Flat.bindCPO_ωScottContinuous
          ((ds_eval_at_cont ρ' (idx :: ℓ)).comp
            ((substAllS_ωScottContinuous aliasList).comp prod_fst_ωScottContinuous)) fun e =>
          Flat.bindCPO_ωScottContinuous prod_snd_ωScottContinuous fun erest =>
            const_ωScottContinuous (Flat.val (((ch 0).name, e) :: erest))).map_ωSup (dc.zip restC)
        rw [Prod.ωSup_zip] at hstep
        dsimp only [Function.comp_apply] at hstep
        change Flat.bindCPO (substAllS aliasList (ωSup dc) ρ' (idx :: ℓ))
          (fun e => Flat.bindCPO (ωSup restC) fun erest => Flat.val (((ch 0).name, e) :: erest)) = _
        rw [hstep]
        apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨hnmi, _, hri⟩ := hdc i
        have hli : (vc i).binds.lookup k = some (ch i) := hch i
        change Flat.bindCPO (substAllS aliasList (dc i) ρ' (idx :: ℓ))
            (fun e => Flat.bindCPO (restC i) fun erest => Flat.val (((ch 0).name, e) :: erest)) =
          evalBindsS
            ((((k :: rest).filterMap (fun k' => (vc i).binds.lookup k')).filterMap fun cls =>
              match cls.rhs with
              | .inl d => some (cls.name, substAllS aliasList d)
              | .inr _ => none)) ρ' ℓ idx
        simp only [List.filterMap_cons, hli, hri, hnmi, evalBindsS_cons, restC]; rfl

private theorem bindRecTableS_aliasList_eq_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DS C} (hv : v₁ ≤ v₂) :
    (v₁.ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) =
    (v₂.ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) := by
  rw [vtable_ordered_map_snd v₁, vtable_ordered_map_snd v₂, vtable_orderedKeys_eq_of_le hv]
  generalize v₂.orderedKeys = ks
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    cases h1 : v₁.binds.lookup k with
    | none => rw [vtable_lookup_none_of_le hv h1]; exact ih
    | some c₁ =>
      obtain ⟨c₂, h2, hc⟩ := vtable_lookup_mem_of_le hv h1
      rw [h2]; simp [hc.1, hc.2.1, ih]

private theorem bindRecTableS_names_eq_of_le {C : Type*} [PartialOrder C]
    {v₁ v₂ : VTable MemoKey DS C} (hv : v₁ ≤ v₂) (al : List (Name × Finset Name)) :
    ((v₁.ordered.map Prod.snd).filterMap fun cls =>
      match cls.rhs with
      | .inl d => some (cls.name, substAllS al d)
      | .inr _ => none).map Prod.fst =
    ((v₂.ordered.map Prod.snd).filterMap fun cls =>
      match cls.rhs with
      | .inl d => some (cls.name, substAllS al d)
      | .inr _ => none).map Prod.fst := by
  rw [vtable_ordered_map_snd v₁, vtable_ordered_map_snd v₂, vtable_orderedKeys_eq_of_le hv]
  generalize v₂.orderedKeys = ks
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    cases h1 : v₁.binds.lookup k with
    | none => rw [vtable_lookup_none_of_le hv h1]; exact ih
    | some c₁ =>
      obtain ⟨c₂, h2, hc⟩ := vtable_lookup_mem_of_le hv h1
      rw [h2]
      cases hr1 : c₁.rhs with
      | inr _ =>
        cases hr2 : c₂.rhs with
        | inr _ => simp [hr1, hr2, ih]
        | inl _ => exact False.elim (vclass_le_inr_inl_false hc hr1 hr2)
      | inl _ =>
        cases hr2 : c₂.rhs with
        | inr _ => exact False.elim (vclass_le_inl_inr_false hc hr1 hr2)
        | inl _ => simp [hr1, hr2, hc.1, ih]

private theorem foldl_insert_eq_of_map_fst {α : Type*} {l₁ l₂ : List (Name × α)}
    (h : l₁.map Prod.fst = l₂.map Prod.fst) (ρ : EnvS) :
    l₁.foldl (fun acc p => acc.insert p.1 p.1) ρ =
      l₂.foldl (fun acc p => acc.insert p.1 p.1) ρ := by
  induction l₁ generalizing l₂ ρ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at h
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b t₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.foldl_cons, h.1]
      exact ih h.2 _

private theorem bindRecS_eval_eq {C : Type*} (v : VTable MemoKey DS C) (b : DS)
    (ρ : EnvS) (ℓ : Loc) :
    let al := (v.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)
    let rbs := (v.orderedKeys.filterMap (fun k => v.binds.lookup k)).filterMap fun cls =>
      match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none
    let ρ' := rbs.foldl (fun acc p => acc.insert p.1 p.1) ρ
    bindRecS (v.ordered.map Prod.snd) b ρ ℓ =
      Flat.bindCPO (evalBindsS rbs ρ' ℓ 1) fun ebs =>
        Flat.bindCPO (substAllS al b ρ' (0 :: ℓ)) fun eb => Flat.val (.letRec ebs eb) := by
  rw [bindRecS_eq, mkLetRecS_apply]
  dsimp only
  rw [vtable_ordered_map_snd v]
  rfl

/-- `bindRecS (v.ordered.map Prod.snd) body` is jointly ω-Scott-continuous in `(v, body)`. -/
theorem bindRecTableS_ωScottContinuous {C : Type*} [OmegaCompletePartialOrder C] :
    ωScottContinuous (fun p : VTable MemoKey DS C × DS =>
      bindRecS (p.1.ordered.map Prod.snd) p.2) := by
  refine ds_of_pointwise_cont _ fun ρ ℓ => ?_
  have hmono : Monotone (fun p : VTable MemoKey DS C × DS =>
      bindRecS (p.1.ordered.map Prod.snd) p.2 ρ ℓ) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ ⟨hv, hb⟩
    have hal := bindRecTableS_aliasList_eq_of_le hv
    have hnm := bindRecTableS_names_eq_of_le hv
      ((v₂.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases))
    dsimp only
    rw [bindRecS_eval_eq v₁ b₁ ρ ℓ, bindRecS_eval_eq v₂ b₂ ρ ℓ]
    set al := (v₂.ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)
    rw [hal, ← vtable_ordered_map_snd v₁, ← vtable_ordered_map_snd v₂,
      foldl_insert_eq_of_map_fst hnm ρ,
      vtable_ordered_map_snd v₁, vtable_ordered_map_snd v₂, vtable_orderedKeys_eq_of_le hv]
    set ρ' := ((v₂.orderedKeys.filterMap (fun k => v₂.binds.lookup k)).filterMap fun cls =>
      match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none).foldl
      (fun acc p => acc.insert p.1 p.1) ρ
    have h1 := (evalBindsS_of_keys_cont (C := C) v₂.orderedKeys al ρ' ℓ 1).monotone hv
    have h2 : substAllS al b₁ ρ' (0 :: ℓ) ≤ substAllS al b₂ ρ' (0 :: ℓ) :=
      (substAllS_ωScottContinuous al).monotone hb ρ' (0 :: ℓ)
    have hstep : ωScottContinuous
        (fun p : Flat (List (Name × BaseExpr)) × Flat BaseExpr =>
          Flat.bindCPO p.1 fun ebs => Flat.bindCPO p.2 fun eb =>
            Flat.val (BaseExpr.letRec ebs eb)) :=
      Flat.bindCPO_ωScottContinuous prod_fst_ωScottContinuous fun ebs =>
        Flat.bindCPO_ωScottContinuous prod_snd_ωScottContinuous fun eb =>
          const_ωScottContinuous (Flat.val (BaseExpr.letRec ebs eb))
    exact hstep.monotone (show (_, substAllS al b₁ ρ' (0 :: ℓ)) ≤ (_, substAllS al b₂ ρ' (0 :: ℓ))
      from ⟨h1, h2⟩)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let vC := c.map OrderHom.fst
  let bC := c.map OrderHom.snd
  let ks := (vC 0).orderedKeys
  let al := ((vC 0).ordered.map Prod.snd).map fun cls => (cls.name, cls.aliases)
  let ρ' := (((vC 0).ordered.map Prod.snd).filterMap fun cls =>
    match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none).foldl
    (fun acc p => acc.insert p.1 p.1) ρ
  have hks : ∀ i, (vC i).orderedKeys = ks := fun i =>
    (vtable_orderedKeys_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have hksSup : (ωSup vC).orderedKeys = ks := (vtable_orderedKeys_eq_of_le (le_ωSup vC 0)).symm
  have hal : ∀ i, ((vC i).ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) = al :=
    fun i => (bindRecTableS_aliasList_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have halSup : ((ωSup vC).ordered.map Prod.snd).map (fun cls => (cls.name, cls.aliases)) = al :=
    (bindRecTableS_aliasList_eq_of_le (le_ωSup vC 0)).symm
  have hρ_i : ∀ i, (((vC i).ordered.map Prod.snd).filterMap fun cls =>
      match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none).foldl
      (fun acc p => acc.insert p.1 p.1) ρ = ρ' := fun i =>
    (foldl_insert_eq_of_map_fst (bindRecTableS_names_eq_of_le (vC.monotone (Nat.zero_le i)) al)
      ρ).symm
  have hρSup : (((ωSup vC).ordered.map Prod.snd).filterMap fun cls =>
      match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none).foldl
      (fun acc p => acc.insert p.1 p.1) ρ = ρ' :=
    (foldl_insert_eq_of_map_fst (bindRecTableS_names_eq_of_le (le_ωSup vC 0) al) ρ).symm
  have hlhs : bindRecS ((ωSup vC).ordered.map Prod.snd) (ωSup bC) ρ ℓ =
      Flat.bindCPO
        (evalBindsS
          ((ks.filterMap (fun k => (ωSup c).1.binds.lookup k)).filterMap fun cls =>
            match cls.rhs with | .inl d => some (cls.name, substAllS al d) | .inr _ => none)
          ρ' ℓ 1)
        (fun ebs => Flat.bindCPO (substAllS al (ωSup c).2 ρ' (0 :: ℓ)) fun eb =>
          Flat.val (.letRec ebs eb)) := by
    rw [bindRecS_eval_eq]
    rw [halSup, ← vtable_ordered_map_snd (ωSup vC), hρSup, vtable_ordered_map_snd (ωSup vC), hksSup]
    rfl
  change bindRecS ((ωSup vC).ordered.map Prod.snd) (ωSup bC) ρ ℓ = _
  rw [hlhs]
  have hcont := Flat.bindCPO_ωScottContinuous
    ((evalBindsS_of_keys_cont (C := C) ks al ρ' ℓ 1).comp prod_fst_ωScottContinuous) fun ebs =>
    Flat.bindCPO_ωScottContinuous
      ((ds_eval_at_cont ρ' (0 :: ℓ)).comp
        ((substAllS_ωScottContinuous al).comp prod_snd_ωScottContinuous))
      fun eb => const_ωScottContinuous (Flat.val (BaseExpr.letRec ebs eb))
  have hmap := hcont.map_ωSup c
  dsimp only [Function.comp_apply] at hmap
  rw [hmap]
  apply congrArg ωSup; apply Chain.ext; funext i
  change _ = bindRecS ((vC i).ordered.map Prod.snd) (bC i) ρ ℓ
  rw [bindRecS_eval_eq (vC i) (bC i) ρ ℓ]
  rw [hal i, ← vtable_ordered_map_snd (vC i), hρ_i i, vtable_ordered_map_snd (vC i), hks i]
  rfl

/-- Intensional AST-valued target stage `X = S` (`DS`, Fig. 3(d)). -/
@[expose] public noncomputable def targetS : StageTarget where
  CodeVal _ := DS
  cpoVal _ := inferInstance
  DynCode := DS
  cpoDyn := inferInstance
  toDyn d := d
  toDyn_cont _ := ωScottContinuous.id
  mkVar x _ := mkVarS x
  mkInt := mkIntS
  mkBool := mkBoolS
  mkUnOp := mkUnOpS
  mkUnOp_cont := mkUnOpS_ωScottContinuous
  mkBinOp := mkBinOpS
  mkBinOp_cont := mkBinOpS_ωScottContinuous
  mkLam v _ _ := mkLamS v
  mkLam_cont v _ _ := mkLamS_ωScottContinuous v
  mkApp := mkAppS
  mkApp_cont _ _ := mkAppS_ωScottContinuous
  mkIf := mkIfS
  mkIf_cont _ := mkIfS_ωScottContinuous
  mkLet v _ _ := mkLetS v
  mkLet_cont v _ _ := mkLetS_ωScottContinuous v
  bindTable v body := bindS (v.ordered.map Prod.snd) body
  bindTable_cont _ := bindTableS_ωScottContinuous
  bindRecTable v body := bindRecS (v.ordered.map Prod.snd) body
  bindRecTable_cont _ := bindRecTableS_ωScottContinuous

theorem targetS_toDyn {t : BaseTy} (d : DS) : targetS.toDyn (t := t) d = d := rfl
theorem targetS_mkVar (x : Name) (t : BaseTy) : targetS.mkVar x t = mkVarS x := rfl
theorem targetS_mkInt (n : ℤ) : targetS.mkInt n = mkIntS n := rfl
theorem targetS_mkBool (b : Bool) : targetS.mkBool b = mkBoolS b := rfl
theorem targetS_mkUnOp (op : BaseUnOp) (d : DS) : targetS.mkUnOp op d = mkUnOpS op d := rfl
theorem targetS_mkBinOp (op : BaseBinOp) (d₁ d₂ : DS) :
    targetS.mkBinOp op d₁ d₂ = mkBinOpS op d₁ d₂ := rfl
theorem targetS_mkLam (v : Name) {t₁ t₂ : BaseTy} (d : DS) :
    targetS.mkLam v (t₁ := t₁) (t₂ := t₂) d = mkLamS v d := rfl
theorem targetS_mkApp {t₁ t₂ : BaseTy} (d₁ d₂ : DS) :
    targetS.mkApp (t₁ := t₁) (t₂ := t₂) d₁ d₂ = mkAppS d₁ d₂ := rfl
theorem targetS_mkIf {t : BaseTy} (dc dt de : DS) :
    targetS.mkIf (t := t) dc dt de = mkIfS dc dt de := rfl
theorem targetS_mkLet (v : Name) {t₁ t₂ : BaseTy} (d₁ d₂ : DS) :
    targetS.mkLet v (t₁ := t₁) (t₂ := t₂) d₁ d₂ = mkLetS v d₁ d₂ := rfl
theorem targetS_bindTable {t : BaseTy}
    (v : VTable MemoKey targetS.DynCode (DynCodeVal MemoKey targetS.DynCode))
    (b : targetS.CodeVal t) :
    targetS.bindTable (t := t) v b = bindS (v.ordered.map Prod.snd) b := rfl
theorem targetS_bindRecTable {t : BaseTy}
    (v : VTable MemoKey targetS.DynCode (DynCodeVal MemoKey targetS.DynCode))
    (b : targetS.CodeVal t) :
    targetS.bindRecTable (t := t) v b = bindRecS (v.ordered.map Prod.snd) b := rfl

end

end Papers.arxiv_2201_00495
