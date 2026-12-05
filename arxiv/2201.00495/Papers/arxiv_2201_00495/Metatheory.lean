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

public import Papers.arxiv_2201_00495.CodecSemantics

/-!
# Metatheory of `Base` and `Codec`

This module proves the core metatheoretic properties of `Base` and `Codec` from
`arXiv:2201.00495`:

## Main definitions

* `RelBaseCodec`, `EnvRel`, `TupleRel`: admissible logical relation relating `Base` extensional
  values `TR t` to parametric `Codec` values `TC X t.toCodecTy` (under call-site Böhm-tree
  location passing).
* `EnvS.AvoidsTarget`, `EnvS.NoCapture`, `DS.EliminatesAvoided`: semantic name-hygiene predicates
  for intensional `S` denotations.
* `DR.EnvIndepOn`: semantic environment-independence predicate on `DR t`.

## Main results

* `evalBaseR_rel_evalCodec`, `meaningCodec_toCodec_int`, `meaningCodec_toCodec_bool`:
  conservativity of `Codec` over `Base` for any `X : StageTarget` (§2.2, L603–625).
* `evalBaseS_eliminatesAvoided`, `bindS_eliminatesAvoided`, `bindS_eliminates_all_names`,
  `bindRecS_eliminates_all_names`: zero dangling virtual variables (neither primary nor alias)
  after `bindS` and `bindRecS` materialization (§3.1–§3.2).
* `evalBaseR_envIndepOn_of_disjoint`, `mkLetR_hoist_lam_sound`, `bindR_swap_independent`:
  `R`-soundness of hoisting invariant let-bindings across lambdas (§1) and order-independence
  of merging independent let-insertions (Remark, `main.tex` L245–261).
* `metatheory_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Section 1: Conservativity of `Codec` over `Base` (§2.2, L603–625) -/

/-- Kleene chain `n ↦ F^[n] ⊥` associated to a monotone endomap on a pointed ω-CPO. -/
@[expose] public def iterChain {α : Type*} [OmegaCompletePartialOrder α] [OrderBot α]
    (F : α → α) (hF : Monotone F) : Chain α :=
  ⟨fun n => F^[n] ⊥, monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hF ih⟩

/-- Generic Kleene characterization: any least fixed point of an ω-Scott-continuous endomap `F`
equals `ωSup` of its finite iterates from `⊥`. -/
theorem lfp_eq_ωSup {α : Type*} [OmegaCompletePartialOrder α] [OrderBot α]
    (F : α → α) (hF : ωScottContinuous F) (x : α)
    (hfix : F x = x) (hleast : ∀ y, F y ≤ y → x ≤ y) :
    x = ωSup (iterChain F hF.monotone) := by
  let ch := iterChain F hF.monotone
  apply le_antisymm
  · apply hleast
    rw [hF.map_ωSup ch]
    apply ωSup_le
    intro n
    change F (F^[n] ⊥) ≤ ωSup ch
    rw [← Function.iterate_succ_apply' F n ⊥]
    exact le_ωSup ch (n + 1)
  · apply ωSup_le
    intro n
    change F^[n] ⊥ ≤ x
    induction n with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix]
      exact hF.monotone ih

/-- Logical relation between `Base` runtime values `TR t` and `Codec` values `TC X t.toCodecTy`,
accounting for call-site Böhm-tree location passing on function types. -/
@[expose] public def RelBaseCodec (X : StageTarget) :
    (t : BaseTy) → TR t → TC X t.toCodecTy → Prop
  | .int, v₁, v₂ => v₁ = v₂
  | .bool, v₁, v₂ => v₁ = v₂
  | .arrow t₁ t₂, f₁, f₂ =>
      ∀ x₁ x₂, RelBaseCodec X t₁ x₁ x₂ → ∀ ℓ : Loc, RelBaseCodec X t₂ (f₁ x₁) (f₂ x₂ ℓ)

/-- `RelBaseCodec` relates `⊥` to `⊥` at every `BaseTy`. -/
theorem relBaseCodec_bot (X : StageTarget) : ∀ t : BaseTy, RelBaseCodec X t ⊥ ⊥
  | .int => rfl
  | .bool => rfl
  | .arrow _ t₂ => fun _ _ _ _ => relBaseCodec_bot X t₂

/-- `RelBaseCodec` is admissible (closed under `ωSup` of chains) at every `BaseTy`. -/
theorem relBaseCodec_ωSup (X : StageTarget) :
    ∀ (t : BaseTy) (c₁ : Chain (TR t)) (c₂ : Chain (TC X t.toCodecTy)),
      (∀ i, RelBaseCodec X t (c₁ i) (c₂ i)) → RelBaseCodec X t (ωSup c₁) (ωSup c₂)
  | .int, c₁, c₂, h => by
    have heq : c₁ = c₂ := Chain.ext (funext h)
    rw [heq]; rfl
  | .bool, c₁, c₂, h => by
    have heq : c₁ = c₂ := Chain.ext (funext h)
    rw [heq]; rfl
  | .arrow t₁ t₂, c₁, c₂, h => by
    intro x₁ x₂ hx ℓ
    let d₁ : Chain (TR t₂) := c₁.map ⟨fun f => f x₁, fun _ _ hf => hf x₁⟩
    let d₂ : Chain (TC X t₂.toCodecTy) :=
      c₂.map ⟨fun f => f x₂ ℓ, fun _ _ hf => hf x₂ ℓ⟩
    have h1 : (ωSup c₁) x₁ = ωSup d₁ := rfl
    have h2 : (ωSup c₂) x₂ ℓ = ωSup d₂ := rfl
    rw [h1, h2]
    exact relBaseCodec_ωSup X t₂ d₁ d₂ (fun i => h i x₁ x₂ hx ℓ)

/-- Pointwise logical relation on `EnvR` and `EnvC X` at every embedded `BaseTy`. -/
@[expose] public def EnvRel (X : StageTarget) (ρ₁ : EnvR) (ρ₂ : EnvC X) : Prop :=
  ∀ (x : Name) (t : BaseTy), RelBaseCodec X t (ρ₁.lookupTy x t) (ρ₂.lookupTy x t.toCodecTy)

/-- Empty environments are related by `EnvRel`. -/
theorem envRel_empty (X : StageTarget) : EnvRel X DMap.empty DMap.empty := by
  intro x t
  change RelBaseCodec X t ⊥ ⊥
  exact relBaseCodec_bot X t

/-- Extending related environments with related values preserves `EnvRel`. -/
theorem envRel_insertTy {X : StageTarget} {ρ₁ : EnvR} {ρ₂ : EnvC X}
    (hρ : EnvRel X ρ₁ ρ₂) (x : Name) {t : BaseTy} {v₁ : TR t} {v₂ : TC X t.toCodecTy}
    (hv : RelBaseCodec X t v₁ v₂) :
    EnvRel X (ρ₁.insertTy x t v₁) (ρ₂.insertTy x t.toCodecTy v₂) := by
  intro y ty
  by_cases hyx : y = x
  · subst hyx
    by_cases hty : t = ty
    · subst hty
      rw [EnvR.lookupTy_insertTy_self, EnvC.lookupTy_insertTy_self]
      exact hv
    · have htyC : t.toCodecTy ≠ ty.toCodecTy := fun hc => hty (BaseTy.toCodecTy_injective hc)
      change RelBaseCodec X ty
        (match (ρ₁.insert y ⟨t, v₁⟩).lookup y with
          | some v => if h : v.ty = ty then h ▸ v.val else ⊥ | none => ⊥)
        (match (ρ₂.insert y ⟨t.toCodecTy, v₂⟩).lookup y with
          | some v => if h : v.ty = ty.toCodecTy then h ▸ v.val else ⊥ | none => ⊥)
      simp only [DMap.lookup_insert, dite_eq_right hty, dite_eq_right htyC]
      exact relBaseCodec_bot X ty
  · rw [EnvR.lookupTy_insertTy_of_ne _ hyx, EnvC.lookupTy_insertTy_of_ne _ hyx]
    exact hρ y ty

private theorem evalBinOp_rel (X : StageTarget) (op : BaseBinOp) (a b : ℤ) :
    RelBaseCodec X op.retTy (evalBinOpR op a b) (evalBinOpC (X := X) op a b) := by
  cases op with
  | add => rfl
  | sub => rfl
  | mul => rfl
  | div =>
    change (if b = 0 then (⊥ : Flat ℤ) else Flat.val (a / b)) =
      (if b = 0 then (⊥ : Flat ℤ) else Flat.val (a / b))
    rfl
  | eq => rfl

/-- Product logical relation for mutually recursive binding tuples of `TypedBaseBinds`. -/
@[expose] public def TupleRel (X : StageTarget) (σ : LocusEnv) :
    (bs : TypedBaseBinds) →
      TupleR (evalBaseBindsR bs) → TupleC X (evalCodecBinds X bs.toCodec σ) → Prop
  | .nil, _, _ => True
  | .cons _ (ty := ty) _ rest, p₁, p₂ =>
      RelBaseCodec X ty p₁.1 p₂.1 ∧ TupleRel X σ rest p₁.2 p₂.2

private theorem tupleRel_bot (X : StageTarget) (σ : LocusEnv) :
    ∀ bs : TypedBaseBinds, TupleRel X σ bs ⊥ ⊥
  | .nil => trivial
  | .cons _ (ty := ty) _ rest => ⟨relBaseCodec_bot X ty, tupleRel_bot X σ rest⟩

private theorem tupleRel_ωSup (X : StageTarget) (σ : LocusEnv) :
    ∀ (bs : TypedBaseBinds)
      (c₁ : Chain (TupleR (evalBaseBindsR bs)))
      (c₂ : Chain (TupleC X (evalCodecBinds X bs.toCodec σ))),
      (∀ i, TupleRel X σ bs (c₁ i) (c₂ i)) → TupleRel X σ bs (ωSup c₁) (ωSup c₂)
  | .nil, _, _, _ => trivial
  | .cons _ (ty := ty) _ rest, c₁, c₂, h =>
    ⟨relBaseCodec_ωSup X ty (c₁.map OrderHom.fst) (c₂.map OrderHom.fst) (fun i => (h i).1),
     tupleRel_ωSup X σ rest (c₁.map OrderHom.snd) (c₂.map OrderHom.snd) (fun i => (h i).2)⟩

private theorem envRel_extendTuple {X : StageTarget} {σ : LocusEnv} :
    ∀ (bs : TypedBaseBinds) {vs₁ : TupleR (evalBaseBindsR bs)}
      {vs₂ : TupleC X (evalCodecBinds X bs.toCodec σ)} {ρ₁ : EnvR} {ρ₂ : EnvC X},
      TupleRel X σ bs vs₁ vs₂ → EnvRel X ρ₁ ρ₂ →
      EnvRel X (extendTupleR (evalBaseBindsR bs) vs₁ ρ₁)
        (extendTupleC (evalCodecBinds X bs.toCodec σ) vs₂ ρ₂)
  | .nil, _, _, _, _, _, hρ => hρ
  | .cons x (ty := _) _ rest, (_, _), (_, _), _, _, hvs, hρ =>
    envRel_insertTy (envRel_extendTuple rest hvs.2 hρ) x hvs.1

mutual
/-- Fundamental lemma of `RelBaseCodec`: embedding any `TypedBase` term into `TypedCodec`
preserves its extensional denotation for every stage target `X : StageTarget` and every
locus environment `σ` (§2.2, `main.tex` L603–625). -/
theorem evalBaseR_rel_evalCodec (X : StageTarget) :
    {t : BaseTy} → (e : TypedBase t) → ∀ {σ : LocusEnv} {ρ₁ : EnvR} {ρ₂ : EnvC X},
      EnvRel X ρ₁ ρ₂ → ∀ ℓ₁ ℓ₂ : Loc,
      RelBaseCodec X t ((evalBaseR e).toHom ρ₁ ℓ₁) ((evalCodec X e.toCodec σ).toHom ρ₂ ℓ₂)
  | t, .var x _, _, _, _, hρ, _, _ => hρ x t
  | _, .intLit _, _, _, _, _, _, _ => rfl
  | _, .boolLit _, _, _, _, _, _, _ => rfl
  | _, .unOp op e, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    have he := evalBaseR_rel_evalCodec X e (σ := σ) hρ (1 :: ℓ₁) (1 :: ℓ₂)
    simp only [TypedBase.toCodec_unOp, evalBaseR_unOp, evalCodec_unOp,
      mkUnOpR_apply, mkUnOpC_apply]
    change Flat.bindCPO ((evalBaseR e).toHom ρ₁ (1 :: ℓ₁)) _ =
      Flat.bindCPO ((evalCodec X e.toCodec σ).toHom ρ₂ (1 :: ℓ₂)) _
    rw [he]
  | _, .binOp op e₁ e₂, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    have h1 := evalBaseR_rel_evalCodec X e₁ (σ := σ) hρ (1 :: ℓ₁) (1 :: ℓ₂)
    have h2 := evalBaseR_rel_evalCodec X e₂ (σ := σ) hρ (2 :: ℓ₁) (2 :: ℓ₂)
    simp only [TypedBase.toCodec_binOp, evalBaseR_binOp, evalCodec_binOp,
      mkBinOpR_apply, mkBinOpC_apply]
    rw [← h1, ← h2]
    cases (evalBaseR e₁).toHom ρ₁ (1 :: ℓ₁) with
    | bot => exact relBaseCodec_bot X op.retTy
    | up a =>
      cases (evalBaseR e₂).toHom ρ₁ (2 :: ℓ₁) with
      | bot => exact relBaseCodec_bot X op.retTy
      | up b => exact evalBinOp_rel X op a.val b.val
  | _, .lam x _ body, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    intro v₁ v₂ hv ℓ'
    simp only [TypedBase.toCodec_lam, evalBaseR_lam, evalCodec_lam]
    rw [mkLamR_apply, mkLamC_apply]
    exact evalBaseR_rel_evalCodec X body (envRel_insertTy hρ x hv) (1 :: ℓ₁) (1 :: ℓ')
  | _, .app e₁ e₂, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    simp only [TypedBase.toCodec_app, evalBaseR_app, evalCodec_app, mkAppR_apply, mkAppC_apply]
    exact evalBaseR_rel_evalCodec X e₁ hρ (1 :: ℓ₁) (1 :: ℓ₂) _ _
      (evalBaseR_rel_evalCodec X e₂ hρ (2 :: ℓ₁) (2 :: ℓ₂)) (3 :: ℓ₂)
  | t, .ite c e₁ e₂, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    have hc := evalBaseR_rel_evalCodec X c (σ := σ) hρ (1 :: ℓ₁) (1 :: ℓ₂)
    simp only [TypedBase.toCodec_ite, evalBaseR_ite, evalCodec_ite, mkIfR_apply, mkIfC_apply]
    rw [← hc]
    cases (evalBaseR c).toHom ρ₁ (1 :: ℓ₁) with
    | bot => exact relBaseCodec_bot X t
    | up b =>
      rw [Flat.bindCPO_up, Flat.bindCPO_up]
      cases b.val with
      | false => exact evalBaseR_rel_evalCodec X e₂ hρ (3 :: ℓ₁) (3 :: ℓ₂)
      | true => exact evalBaseR_rel_evalCodec X e₁ hρ (2 :: ℓ₁) (2 :: ℓ₂)
  | _, .letIn x e₁ e₂, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    simp only [TypedBase.toCodec_letIn, evalBaseR_letIn, evalCodec_letIn,
      mkLetR_apply, mkLetC_apply]
    exact evalBaseR_rel_evalCodec X e₂
      (envRel_insertTy hρ x (evalBaseR_rel_evalCodec X e₁ hρ (1 :: ℓ₁) (1 :: ℓ₂)))
      (2 :: ℓ₁) (2 :: ℓ₂)
  | _, .letRec binds body, σ, ρ₁, ρ₂, hρ, ℓ₁, ℓ₂ => by
    simp only [TypedBase.toCodec_letRec, evalBaseR_letRec, evalCodec_letRec,
      mkLetRecR_apply, mkLetRecC_apply]
    let F₁ := letRecStepR (evalBaseBindsR binds) ℓ₁ ρ₁
    let F₂ := letRecStepC (evalCodecBinds X binds.toCodec σ) ℓ₂ ρ₂
    have hF₁ := letRecStepR_ωScottContinuous_vs (evalBaseBindsR binds) ℓ₁ ρ₁
    have hF₂ := letRecStepC_ωScottContinuous_vs (evalCodecBinds X binds.toCodec σ) ℓ₂ ρ₂
    have hfix₁ := lfp_eq_ωSup F₁ hF₁ (letRecFixR (evalBaseBindsR binds) ℓ₁ ρ₁)
      (letRecFixR_eq _ _ _) (fun _ h => letRecFixR_le_prefixed _ _ _ h)
    have hfix₂ := lfp_eq_ωSup F₂ hF₂ (letRecFixC (evalCodecBinds X binds.toCodec σ) ℓ₂ ρ₂)
      (letRecFixC_eq _ _ _) (fun _ h => letRecFixC_le_prefixed _ _ _ h)
    have hiter : ∀ n, TupleRel X σ binds (F₁^[n] ⊥) (F₂^[n] ⊥) := by
      intro n
      induction n with
      | zero => exact tupleRel_bot X σ binds
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact evalBaseBindsR_rel_evalCodec X binds
          (envRel_extendTuple binds ih hρ) ℓ₁ ℓ₂ 1
    have hrelFix : TupleRel X σ binds
        (letRecFixR (evalBaseBindsR binds) ℓ₁ ρ₁)
        (letRecFixC (evalCodecBinds X binds.toCodec σ) ℓ₂ ρ₂) := by
      rw [hfix₁, hfix₂]
      exact tupleRel_ωSup X σ binds _ _ hiter
    exact evalBaseR_rel_evalCodec X body (envRel_extendTuple binds hrelFix hρ)
      (0 :: ℓ₁) (0 :: ℓ₂)

/-- Auxiliary fundamental lemma for mutually recursive `TypedBaseBinds`. -/
theorem evalBaseBindsR_rel_evalCodec (X : StageTarget) :
    (bs : TypedBaseBinds) → ∀ {σ : LocusEnv} {ρ₁ : EnvR} {ρ₂ : EnvC X},
      EnvRel X ρ₁ ρ₂ → ∀ (ℓ₁ ℓ₂ : Loc) (idx : ℕ),
      TupleRel X σ bs (evalTupleR (evalBaseBindsR bs) ρ₁ ℓ₁ idx)
        (evalTupleC (evalCodecBinds X bs.toCodec σ) ρ₂ ℓ₂ idx)
  | .nil, _, _, _, _, _, _, _ => trivial
  | .cons _ rhs rest, _, _, _, hρ, ℓ₁, ℓ₂, idx =>
    ⟨evalBaseR_rel_evalCodec X rhs hρ (idx :: ℓ₁) (idx :: ℓ₂),
     evalBaseBindsR_rel_evalCodec X rest hρ ℓ₁ ℓ₂ (idx + 1)⟩
end

/-- Top-level conservativity of `Codec` over `Base` at arbitrary `BaseTy`. -/
theorem meaningCodec_toCodec_rel (X : StageTarget) {t : BaseTy} (e : TypedBase t) :
    RelBaseCodec X t (meaningBaseR e) (meaningCodec X e.toCodec) :=
  evalBaseR_rel_evalCodec X e (envRel_empty X) [] []

/-- Top-level conservativity at integer type: `M_R^X[e] = M_R[e]`. -/
theorem meaningCodec_toCodec_int (X : StageTarget) (e : TypedBase .int) :
    meaningCodec X e.toCodec = meaningBaseR e :=
  (meaningCodec_toCodec_rel X e).symm

/-- Top-level conservativity at boolean type: `M_R^X[e] = M_R[e]`. -/
theorem meaningCodec_toCodec_bool (X : StageTarget) (e : TypedBase .bool) :
    meaningCodec X e.toCodec = meaningBaseR e :=
  (meaningCodec_toCodec_rel X e).symm

/-! ### Section 2: `S`-Semantics Dependency Hygiene & Zero Dangling Virtual Variables -/

/-- Environment `ρ : EnvS` never resolves any variable name to `a`. -/
@[expose] public def EnvS.AvoidsTarget (ρ : EnvS) (a : Name) : Prop :=
  ∀ x : Name, (ρ.lookup x).getD x ≠ a

/-- Environment `ρ : EnvS` never maps any name other than `a` to `a`. -/
@[expose] public def EnvS.NoCapture (ρ : EnvS) (a : Name) : Prop :=
  ∀ x : Name, x ≠ a → (ρ.lookup x).getD x ≠ a

/-- A symbolic denotation `d : DS` eliminates avoided targets: whenever `ρ` never maps any
variable to `a`, the generated AST has `a ∉ e.fv`. -/
@[expose] public def DS.EliminatesAvoided (d : DS) : Prop :=
  ∀ (ρ : EnvS) (ℓ : Loc) (e : BaseExpr) (a : Name),
    EnvS.AvoidsTarget ρ a → d ρ ℓ = Flat.val e → a ∉ e.fv

/-- Empty `EnvS` trivially satisfies `NoCapture` for every name. -/
theorem envS_empty_noCapture (a : Name) : EnvS.NoCapture DMap.empty a := by
  intro x hxa
  simpa [DMap.lookup_empty] using hxa

/-- Self-binding `ρ.insert v v` preserves `AvoidsTarget a` whenever `v ≠ a`. -/
theorem envS_insert_self_avoidsTarget {ρ : EnvS} {v a : Name}
    (hρ : EnvS.AvoidsTarget ρ a) (hva : v ≠ a) :
    EnvS.AvoidsTarget (ρ.insert v v) a := by
  intro x
  by_cases hxv : x = v
  · subst hxv; simpa [DMap.lookup_insert] using hva
  · rw [DMap.lookup_insert_of_ne hxv]; exact hρ x

/-- Self-binding `ρ.insert v v` always preserves `NoCapture a`. -/
theorem envS_insert_self_noCapture {ρ : EnvS} {v a : Name}
    (hρ : EnvS.NoCapture ρ a) : EnvS.NoCapture (ρ.insert v v) a := by
  intro x hxa
  by_cases hxv : x = v
  · subst hxv; simpa [DMap.lookup_insert] using hxa
  · rw [DMap.lookup_insert_of_ne hxv]; exact hρ x hxa

/-- Folding self-bindings preserves `AvoidsTarget a` if `a` is not among the bound names. -/
theorem envS_foldl_self_avoidsTarget (bs : List (Name × DS)) {ρ : EnvS} {a : Name}
    (hρ : EnvS.AvoidsTarget ρ a) (ha : ∀ p ∈ bs, p.1 ≠ a) :
    EnvS.AvoidsTarget (bs.foldl (fun acc p => acc.insert p.1 p.1) ρ) a := by
  induction bs generalizing ρ with
  | nil => exact hρ
  | cons p rest ih =>
    apply ih (envS_insert_self_avoidsTarget hρ (ha p List.mem_cons_self))
    intro q hq; exact ha q (List.mem_cons_of_mem _ hq)

/-- Folding self-bindings always preserves `NoCapture a`. -/
theorem envS_foldl_self_noCapture (bs : List (Name × DS)) {ρ : EnvS} {a : Name}
    (hρ : EnvS.NoCapture ρ a) :
    EnvS.NoCapture (bs.foldl (fun acc p => acc.insert p.1 p.1) ρ) a := by
  induction bs generalizing ρ with
  | nil => exact hρ
  | cons _ rest ih => exact ih (envS_insert_self_noCapture hρ)

/-- Substituting an alias set `aliases` to `n ≠ a` turns `NoCapture a` into `AvoidsTarget a`
whenever `a ∈ aliases`. -/
theorem substEnvS_avoidsTarget_of_mem {ρ : EnvS} {n a : Name} {aliases : Finset Name}
    (hρ : EnvS.NoCapture ρ a) (ha : a ∈ aliases) (hna : n ≠ a) :
    EnvS.AvoidsTarget (substEnvS n aliases ρ) a := by
  intro x
  change (if x ∈ aliases then some n else ρ.lookup x).getD x ≠ a
  by_cases hx : x ∈ aliases
  · simp [hx, hna]
  · have hxa : x ≠ a := fun h => hx (h ▸ ha)
    simp only [hx, ↓reduceIte]
    exact hρ x hxa

/-- `substEnvS n aliases` preserves `AvoidsTarget a` whenever `n ≠ a`. -/
theorem substEnvS_avoidsTarget_preserve {ρ : EnvS} {n a : Name} {aliases : Finset Name}
    (hρ : EnvS.AvoidsTarget ρ a) (hna : n ≠ a) :
    EnvS.AvoidsTarget (substEnvS n aliases ρ) a := by
  intro x
  change (if x ∈ aliases then some n else ρ.lookup x).getD x ≠ a
  by_cases hx : x ∈ aliases
  · simp [hx, hna]
  · simp only [hx, ↓reduceIte]; exact hρ x

/-- `substEnvS n aliases` preserves `NoCapture a` whenever `n ≠ a`. -/
theorem substEnvS_noCapture_preserve {ρ : EnvS} {n a : Name} {aliases : Finset Name}
    (hρ : EnvS.NoCapture ρ a) (hna : n ≠ a) :
    EnvS.NoCapture (substEnvS n aliases ρ) a := by
  intro x hxa
  change (if x ∈ aliases then some n else ρ.lookup x).getD x ≠ a
  by_cases hx : x ∈ aliases
  · simp [hx, hna]
  · simp only [hx, ↓reduceIte]; exact hρ x hxa

/-- `mkVarS` eliminates avoided targets. -/
theorem mkVarS_eliminatesAvoided (x : Name) : (mkVarS x).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  change Flat.val (BaseExpr.var ((ρ.lookup x).getD x)) = Flat.val e at he
  have heq : BaseExpr.var ((ρ.lookup x).getD x) = e := by cases he; rfl
  subst heq
  simp only [BaseExpr.fv_var, Finset.mem_singleton]
  exact Ne.symm (hρ x)

/-- `mkIntS` eliminates avoided targets. -/
theorem mkIntS_eliminatesAvoided (n : ℤ) : (mkIntS n).EliminatesAvoided := by
  intro ρ ℓ e a _ he
  cases he; simp

/-- `mkBoolS` eliminates avoided targets. -/
theorem mkBoolS_eliminatesAvoided (b : Bool) : (mkBoolS b).EliminatesAvoided := by
  intro ρ ℓ e a _ he
  cases he; simp

/-- `mkUnOpS` preserves `EliminatesAvoided`. -/
theorem mkUnOpS_eliminatesAvoided {op : BaseUnOp} {d : DS} (hd : d.EliminatesAvoided) :
    (mkUnOpS op d).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkUnOpS_apply] at he
  cases h : d ρ (1 :: ℓ) with
  | bot => rw [h, Flat.bindCPO_bot] at he; cases he
  | up e' =>
    rw [h, Flat.bindCPO_up] at he
    cases he
    exact hd ρ (1 :: ℓ) e'.val a hρ h

/-- `mkBinOpS` preserves `EliminatesAvoided`. -/
theorem mkBinOpS_eliminatesAvoided {op : BaseBinOp} {d₁ d₂ : DS}
    (h₁ : d₁.EliminatesAvoided) (h₂ : d₂.EliminatesAvoided) :
    (mkBinOpS op d₁ d₂).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkBinOpS_apply] at he
  cases hd1 : d₁ ρ (1 :: ℓ) with
  | bot => rw [hd1, Flat.bindCPO_bot] at he; cases he
  | up e₁ =>
    cases hd2 : d₂ ρ (2 :: ℓ) with
    | bot => rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up e₂ =>
      rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_up] at he
      cases he
      simp only [BaseExpr.fv_binOp, Finset.mem_union, not_or]
      exact ⟨h₁ ρ (1 :: ℓ) e₁.val a hρ hd1, h₂ ρ (2 :: ℓ) e₂.val a hρ hd2⟩

/-- `mkLamS` preserves `EliminatesAvoided`. -/
theorem mkLamS_eliminatesAvoided {v : Name} {d : DS} (hd : d.EliminatesAvoided) :
    (mkLamS v d).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkLamS_apply] at he
  cases h : d (ρ.insert v v) (1 :: ℓ) with
  | bot => rw [h, Flat.bindCPO_bot] at he; cases he
  | up eb =>
    rw [h, Flat.bindCPO_up] at he
    cases he
    by_cases hav : a = v
    · subst hav; simp
    · simp only [BaseExpr.fv_lam, Finset.mem_erase, not_and]
      intro _
      exact hd (ρ.insert v v) (1 :: ℓ) eb.val a
        (envS_insert_self_avoidsTarget hρ (Ne.symm hav)) h

/-- `mkAppS` preserves `EliminatesAvoided`. -/
theorem mkAppS_eliminatesAvoided {d₁ d₂ : DS}
    (h₁ : d₁.EliminatesAvoided) (h₂ : d₂.EliminatesAvoided) :
    (mkAppS d₁ d₂).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkAppS_apply] at he
  cases hd1 : d₁ ρ (1 :: ℓ) with
  | bot => rw [hd1, Flat.bindCPO_bot] at he; cases he
  | up e₁ =>
    cases hd2 : d₂ ρ (2 :: ℓ) with
    | bot => rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up e₂ =>
      rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_up] at he
      cases he
      simp only [BaseExpr.fv_app, Finset.mem_union, not_or]
      exact ⟨h₁ ρ (1 :: ℓ) e₁.val a hρ hd1, h₂ ρ (2 :: ℓ) e₂.val a hρ hd2⟩

/-- `mkIfS` preserves `EliminatesAvoided`. -/
theorem mkIfS_eliminatesAvoided {dc dt de : DS}
    (hc : dc.EliminatesAvoided) (ht : dt.EliminatesAvoided) (hf : de.EliminatesAvoided) :
    (mkIfS dc dt de).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkIfS_apply] at he
  cases h1 : dc ρ (1 :: ℓ) with
  | bot => rw [h1, Flat.bindCPO_bot] at he; cases he
  | up ec =>
    cases h2 : dt ρ (2 :: ℓ) with
    | bot => rw [h1, h2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up et =>
      cases h3 : de ρ (3 :: ℓ) with
      | bot => rw [h1, h2, h3, Flat.bindCPO_up, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
      | up ee =>
        rw [h1, h2, h3, Flat.bindCPO_up, Flat.bindCPO_up, Flat.bindCPO_up] at he
        cases he
        simp only [BaseExpr.fv_ite, Finset.mem_union, not_or]
        exact ⟨⟨hc ρ (1 :: ℓ) ec.val a hρ h1, ht ρ (2 :: ℓ) et.val a hρ h2⟩,
          hf ρ (3 :: ℓ) ee.val a hρ h3⟩

/-- `mkLetS` preserves `EliminatesAvoided`. -/
theorem mkLetS_eliminatesAvoided {v : Name} {d₁ d₂ : DS}
    (h₁ : d₁.EliminatesAvoided) (h₂ : d₂.EliminatesAvoided) :
    (mkLetS v d₁ d₂).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkLetS_apply] at he
  cases hd1 : d₁ ρ (1 :: ℓ) with
  | bot => rw [hd1, Flat.bindCPO_bot] at he; cases he
  | up e₁ =>
    cases hd2 : d₂ (ρ.insert v v) (2 :: ℓ) with
    | bot => rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up e₂ =>
      rw [hd1, hd2, Flat.bindCPO_up, Flat.bindCPO_up] at he
      cases he
      simp only [BaseExpr.fv_letIn, Finset.mem_union, Finset.mem_erase, not_or, not_and]
      refine ⟨h₁ ρ (1 :: ℓ) e₁.val a hρ hd1, fun hav => ?_⟩
      exact h₂ (ρ.insert v v) (2 :: ℓ) e₂.val a
        (envS_insert_self_avoidsTarget hρ (Ne.symm hav)) hd2

private theorem evalBindsS_map_fst (bs : List (Name × DS)) (ρ : EnvS) (ℓ : Loc) (idx : ℕ)
    {ebs : List (Name × BaseExpr)} (hebs : evalBindsS bs ρ ℓ idx = Flat.val ebs) :
    ebs.map Prod.fst = bs.map Prod.fst := by
  induction bs generalizing idx ebs with
  | nil => cases hebs; rfl
  | cons p rest ih =>
    rcases p with ⟨x, d⟩
    rw [evalBindsS_cons] at hebs
    cases hd : d ρ (idx :: ℓ) with
    | bot => rw [hd, Flat.bindCPO_bot] at hebs; cases hebs
    | up ex =>
      cases hr : evalBindsS rest ρ ℓ (idx + 1) with
      | bot => rw [hd, hr, Flat.bindCPO_up, Flat.bindCPO_bot] at hebs; cases hebs
      | up erest =>
        rw [hd, hr, Flat.bindCPO_up, Flat.bindCPO_up] at hebs
        cases hebs
        simp [ih (idx + 1) hr]

private theorem evalBindsS_fvBinds_not_mem (bs : List (Name × DS))
    (hbs : ∀ p ∈ bs, p.2.EliminatesAvoided) (ρ : EnvS) (ℓ : Loc) (idx : ℕ)
    {ebs : List (Name × BaseExpr)} {a : Name} (hρ : EnvS.AvoidsTarget ρ a)
    (hebs : evalBindsS bs ρ ℓ idx = Flat.val ebs) :
    a ∉ BaseExpr.fvBinds ebs := by
  induction bs generalizing idx ebs with
  | nil => cases hebs; simp
  | cons p rest ih =>
    rcases p with ⟨x, d⟩
    rw [evalBindsS_cons] at hebs
    cases hd : d ρ (idx :: ℓ) with
    | bot => rw [hd, Flat.bindCPO_bot] at hebs; cases hebs
    | up ex =>
      cases hr : evalBindsS rest ρ ℓ (idx + 1) with
      | bot => rw [hd, hr, Flat.bindCPO_up, Flat.bindCPO_bot] at hebs; cases hebs
      | up erest =>
        rw [hd, hr, Flat.bindCPO_up, Flat.bindCPO_up] at hebs
        cases hebs
        simp only [BaseExpr.fvBinds_cons, Finset.mem_union, not_or]
        exact ⟨hbs (x, d) List.mem_cons_self ρ (idx :: ℓ) ex.val a hρ hd,
          ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) (idx + 1) hr⟩

/-- `mkLetRecS` preserves `EliminatesAvoided`. -/
theorem mkLetRecS_eliminatesAvoided {bs : List (Name × DS)} {body : DS}
    (hbs : ∀ p ∈ bs, p.2.EliminatesAvoided) (hbody : body.EliminatesAvoided) :
    (mkLetRecS bs body).EliminatesAvoided := by
  intro ρ ℓ e a hρ he
  rw [mkLetRecS_apply] at he; dsimp only at he
  set ρ' := bs.foldl (fun acc p => acc.insert p.1 p.1) ρ
  cases h1 : evalBindsS bs ρ' ℓ 1 with
  | bot => rw [h1, Flat.bindCPO_bot] at he; cases he
  | up ebs =>
    cases h2 : body ρ' (0 :: ℓ) with
    | bot => rw [h1, h2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up eb =>
      rw [h1, h2, Flat.bindCPO_up, Flat.bindCPO_up] at he
      cases he
      simp only [BaseExpr.fv_letRec, Finset.mem_sdiff, Finset.mem_union, not_and]
      have hfst : ebs.val.map Prod.fst = bs.map Prod.fst := evalBindsS_map_fst bs ρ' ℓ 1 h1
      intro hmem hnotbound
      have ha_not : ∀ p ∈ bs, p.1 ≠ a := by
        intro p hp hpa
        apply hnotbound
        rw [hfst, List.mem_toFinset]
        exact List.mem_map.mpr ⟨p, hp, hpa⟩
      have hρ' : EnvS.AvoidsTarget ρ' a := envS_foldl_self_avoidsTarget bs hρ ha_not
      rcases hmem with hfvB | hfvBody
      · exact evalBindsS_fvBinds_not_mem bs hbs ρ' ℓ 1 hρ' h1 hfvB
      · exact hbody ρ' (0 :: ℓ) eb.val a hρ' h2 hfvBody

mutual
/-- Every `TypedBase` expression's `S`-denotation satisfies `EliminatesAvoided`. -/
theorem evalBaseS_eliminatesAvoided :
    {t : BaseTy} → (e : TypedBase t) → (evalBaseS e).EliminatesAvoided
  | _, .var x _ => mkVarS_eliminatesAvoided x
  | _, .intLit n => mkIntS_eliminatesAvoided n
  | _, .boolLit b => mkBoolS_eliminatesAvoided b
  | _, .unOp _ e => mkUnOpS_eliminatesAvoided (evalBaseS_eliminatesAvoided e)
  | _, .binOp _ e₁ e₂ =>
    mkBinOpS_eliminatesAvoided (evalBaseS_eliminatesAvoided e₁) (evalBaseS_eliminatesAvoided e₂)
  | _, .lam _ _ body => mkLamS_eliminatesAvoided (evalBaseS_eliminatesAvoided body)
  | _, .app e₁ e₂ =>
    mkAppS_eliminatesAvoided (evalBaseS_eliminatesAvoided e₁) (evalBaseS_eliminatesAvoided e₂)
  | _, .ite c e₁ e₂ =>
    mkIfS_eliminatesAvoided (evalBaseS_eliminatesAvoided c)
      (evalBaseS_eliminatesAvoided e₁) (evalBaseS_eliminatesAvoided e₂)
  | _, .letIn _ e₁ e₂ =>
    mkLetS_eliminatesAvoided (evalBaseS_eliminatesAvoided e₁) (evalBaseS_eliminatesAvoided e₂)
  | _, .letRec binds body =>
    mkLetRecS_eliminatesAvoided (evalBaseBindsS_eliminatesAvoided binds)
      (evalBaseS_eliminatesAvoided body)

/-- Every binding RHS in `TypedBaseBinds` satisfies `EliminatesAvoided`. -/
theorem evalBaseBindsS_eliminatesAvoided :
    (bs : TypedBaseBinds) → ∀ p ∈ evalBaseBindsS bs, p.2.EliminatesAvoided
  | .nil, _, hp => by simp [evalBaseBindsS] at hp
  | .cons _ rhs rest, p, hp => by
    simp only [evalBaseBindsS, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact evalBaseS_eliminatesAvoided rhs
    · exact evalBaseBindsS_eliminatesAvoided rest p hrest
end

private def substAllEnvS : List (Name × Finset Name) → EnvS → EnvS
  | [], ρ => ρ
  | (n, al) :: rest, ρ => substAllEnvS rest (substEnvS n al ρ)

private theorem substAllS_eval (aliasList : List (Name × Finset Name)) (d : DS)
    (ρ : EnvS) (ℓ : Loc) :
    substAllS aliasList d ρ ℓ = d (substAllEnvS aliasList ρ) ℓ := by
  induction aliasList generalizing ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, al⟩
    change substAllS rest d (substEnvS n al ρ) ℓ = d (substAllEnvS rest (substEnvS n al ρ)) ℓ
    exact ih (substEnvS n al ρ)

private theorem substAllEnvS_avoidsTarget_preserve (aliasList : List (Name × Finset Name))
    {ρ : EnvS} {a : Name} (hρ : EnvS.AvoidsTarget ρ a)
    (hprim : ∀ p ∈ aliasList, p.1 ≠ a) :
    EnvS.AvoidsTarget (substAllEnvS aliasList ρ) a := by
  induction aliasList generalizing ρ with
  | nil => exact hρ
  | cons p rest ih =>
    rcases p with ⟨n, al⟩
    exact ih (substEnvS_avoidsTarget_preserve hρ (hprim (n, al) List.mem_cons_self))
      (fun q hq => hprim q (List.mem_cons_of_mem _ hq))

private theorem substAllEnvS_avoidsTarget_of_mem (aliasList : List (Name × Finset Name))
    {ρ : EnvS} {a : Name} (hρ : EnvS.NoCapture ρ a)
    (hprim : ∀ p ∈ aliasList, p.1 ≠ a)
    (hmem : ∃ p ∈ aliasList, a ∈ p.2) :
    EnvS.AvoidsTarget (substAllEnvS aliasList ρ) a := by
  induction aliasList generalizing ρ with
  | nil =>
    rcases hmem with ⟨_, hp, _⟩; simp at hp
  | cons p rest ih =>
    rcases p with ⟨n, al⟩
    have hna : n ≠ a := hprim (n, al) List.mem_cons_self
    have hprimRest : ∀ q ∈ rest, q.1 ≠ a :=
      fun q hq => hprim q (List.mem_cons_of_mem _ hq)
    by_cases ha : a ∈ al
    · exact substAllEnvS_avoidsTarget_preserve rest
        (substEnvS_avoidsTarget_of_mem hρ ha hna) hprimRest
    · rcases hmem with ⟨q, hq, haq⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hqrest
      · exact absurd haq ha
      · exact ih (substEnvS_noCapture_preserve hρ hna) hprimRest ⟨q, hqrest, haq⟩

/-- `bindS` preserves `EliminatesAvoided` unconditionally for every list of canonical classes. -/
theorem bindS_eliminatesAvoided {C : Type*} (classes : List (VClass DS C)) (body : DS)
    (hbody : body.EliminatesAvoided)
    (hcanon : ∀ cls ∈ classes, ∃ d : DS, cls.rhs = .inl d ∧ d.EliminatesAvoided) :
    (bindS classes body).EliminatesAvoided := by
  induction classes with
  | nil => exact hbody
  | cons hd rest ih =>
    intro ρ ℓ e a hρ he
    obtain ⟨d, hd_rhs, hd_elim⟩ := hcanon hd List.mem_cons_self
    have hbind_eq : bindS (hd :: rest) body =
        mkLetS hd.name d (substS hd.name hd.aliases (bindS rest body)) := by
      rw [bindS_eq_foldr]; simp [hd_rhs]; rfl
    rw [hbind_eq, mkLetS_apply] at he
    cases he1 : d ρ (1 :: ℓ) with
    | bot => rw [he1, Flat.bindCPO_bot] at he; cases he
    | up e₁ =>
      cases he2 : substS hd.name hd.aliases (bindS rest body) (ρ.insert hd.name hd.name) (2 :: ℓ)
        with
      | bot => rw [he1, he2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
      | up e₂ =>
        rw [he1, he2, Flat.bindCPO_up, Flat.bindCPO_up] at he
        cases he
        simp only [BaseExpr.fv_letIn, Finset.mem_union, Finset.mem_erase, not_or, not_and]
        refine ⟨hd_elim ρ (1 :: ℓ) e₁.val a hρ he1, fun hahd => ?_⟩
        have hρ₂ : EnvS.AvoidsTarget (substEnvS hd.name hd.aliases (ρ.insert hd.name hd.name)) a :=
          substEnvS_avoidsTarget_preserve
            (envS_insert_self_avoidsTarget hρ (Ne.symm hahd)) (Ne.symm hahd)
        exact ih (fun cls hcls => hcanon cls (List.mem_cons_of_mem _ hcls))
          _ (2 :: ℓ) e₂.val a hρ₂ he2

/-- Non-recursive `bindS` eliminates all primary and alias names whenever every binding RHS
is canonical, primaries are pairwise distinct and disjoint from all aliases, and every earlier
RHS respects the dependency order (does not emit free occurrences of its own or later virtual
names) (§3.1, L848–870). -/
theorem bindS_eliminates_all_names {C : Type*} (classes : List (VClass DS C)) (body : DS)
    (hbody : body.EliminatesAvoided)
    (hcanon : ∀ cls ∈ classes, ∃ d : DS, cls.rhs = .inl d ∧ d.EliminatesAvoided)
    (hnodup : (classes.map VClass.name).Nodup)
    (hdisj_prim : ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁.name ∉ c₂.aliases)
    (hdeps : ∀ (i j : ℕ) (hi : i < classes.length) (hj : j < classes.length),
      i ≤ j → ∀ d : DS, classes[i].rhs = .inl d →
        ∀ (ρ : EnvS) (ℓ : Loc) (e : BaseExpr),
          (∀ a ∈ insert classes[j].name classes[j].aliases, EnvS.NoCapture ρ a) →
          d ρ ℓ = Flat.val e →
          ∀ a ∈ insert classes[j].name classes[j].aliases, a ∉ e.fv)
    {ρ : EnvS} {ℓ : Loc} {e : BaseExpr}
    (hρ : ∀ cls ∈ classes, ∀ a ∈ insert cls.name cls.aliases, EnvS.NoCapture ρ a)
    (he : bindS classes body ρ ℓ = Flat.val e) :
    ∀ cls ∈ classes, ∀ a ∈ insert cls.name cls.aliases, a ∉ e.fv := by
  induction classes generalizing ρ ℓ e with
  | nil =>
    intro cls hcls; simp at hcls
  | cons hd rest ih =>
    obtain ⟨d, hd_rhs, _⟩ := hcanon hd List.mem_cons_self
    have hcanonRest : ∀ cls ∈ rest, ∃ d : DS, cls.rhs = .inl d ∧ d.EliminatesAvoided :=
      fun cls hcls => hcanon cls (List.mem_cons_of_mem _ hcls)
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have hbind_eq : bindS (hd :: rest) body =
        mkLetS hd.name d (substS hd.name hd.aliases (bindS rest body)) := by
      rw [bindS_eq_foldr]; simp [hd_rhs]; rfl
    rw [hbind_eq, mkLetS_apply] at he
    cases he1 : d ρ (1 :: ℓ) with
    | bot => rw [he1, Flat.bindCPO_bot] at he; cases he
    | up e₁ =>
      cases he2 : substS hd.name hd.aliases (bindS rest body) (ρ.insert hd.name hd.name) (2 :: ℓ)
        with
      | bot => rw [he1, he2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
      | up e₂ =>
        rw [he1, he2, Flat.bindCPO_up, Flat.bindCPO_up] at he
        cases he
        set ρ₂ := substEnvS hd.name hd.aliases (ρ.insert hd.name hd.name)
        have hρ₂_nc : ∀ cls ∈ rest, ∀ a ∈ insert cls.name cls.aliases, EnvS.NoCapture ρ₂ a := by
          intro cls hcls a ha
          have hna : hd.name ≠ a := by
            simp only [Finset.mem_insert] at ha
            rcases ha with rfl | hal
            · intro heq; exact hnodup.1 ⟨cls, hcls, heq.symm⟩
            · intro heq
              exact hdisj_prim hd List.mem_cons_self cls (List.mem_cons_of_mem _ hcls) (heq ▸ hal)
          exact substEnvS_noCapture_preserve
            (envS_insert_self_noCapture (hρ cls (List.mem_cons_of_mem _ hcls) a ha)) hna
        have hrest_not : ∀ cls ∈ rest, ∀ a ∈ insert cls.name cls.aliases, a ∉ e₂.val.fv := by
          apply ih hcanonRest hnodup.2
            (fun c₁ h1 c₂ h2 =>
              hdisj_prim c₁ (List.mem_cons_of_mem _ h1) c₂ (List.mem_cons_of_mem _ h2))
            (fun i j hi hj hij d' hd' ρ' ℓ' e' hρ' he' =>
              hdeps (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                (Nat.succ_le_succ hij) d' hd' ρ' ℓ' e' hρ' he')
            hρ₂_nc he2
        intro cls hcls a ha
        simp only [BaseExpr.fv_letIn, Finset.mem_union, Finset.mem_erase, not_or, not_and]
        simp only [List.mem_cons] at hcls
        rcases hcls with rfl | hcls_rest
        · refine ⟨hdeps 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.le_refl 0)
            d hd_rhs ρ (1 :: ℓ) e₁.val (hρ cls List.mem_cons_self) he1 a ha, fun hahd => ?_⟩
          have ha_al : a ∈ cls.aliases := by
            simp only [Finset.mem_insert] at ha
            rcases ha with rfl | hal
            · exact absurd rfl hahd
            · exact hal
          have hav : EnvS.AvoidsTarget ρ₂ a :=
            substEnvS_avoidsTarget_of_mem
              (envS_insert_self_noCapture (hρ cls List.mem_cons_self a ha)) ha_al (Ne.symm hahd)
          exact bindS_eliminatesAvoided rest body hbody hcanonRest ρ₂ (2 :: ℓ) e₂.val a hav he2
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcls_rest
          refine ⟨hdeps 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_le _)
            d hd_rhs ρ (1 :: ℓ) e₁.val (hρ rest[j] (List.mem_cons_of_mem _ hcls_rest)) he1 a ha,
            fun _ => hrest_not rest[j] hcls_rest a ha⟩

/-- Recursive `bindRecS` eliminates every virtual name (every primary AND every alias of every
canonical class in `classes`) with zero free occurrences in the generated `let rec` AST, even
under arbitrary mutual recursion (§3.2, L1137–1144). -/
theorem bindRecS_eliminates_all_names {C : Type*} (classes : List (VClass DS C)) (body : DS)
    (hbody : body.EliminatesAvoided)
    (hcanon : ∀ cls ∈ classes, ∃ d : DS, cls.rhs = .inl d ∧ d.EliminatesAvoided)
    (hdisj : ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁.name ∉ c₂.aliases)
    {ρ : EnvS} {ℓ : Loc} {e : BaseExpr}
    (hρ : ∀ cls ∈ classes, ∀ a ∈ cls.aliases, EnvS.NoCapture ρ a)
    (he : bindRecS classes body ρ ℓ = Flat.val e) :
    ∀ cls ∈ classes, ∀ a ∈ insert cls.name cls.aliases, a ∉ e.fv := by
  let aliasList := classes.map fun cls => (cls.name, cls.aliases)
  let recBinds : List (Name × DS) :=
    classes.filterMap fun cls =>
      match cls.rhs with
      | .inl d => some (cls.name, substAllS aliasList d)
      | .inr _ => none
  let ρ' := recBinds.foldl (fun acc p => acc.insert p.1 p.1) ρ
  change Flat.bindCPO (evalBindsS recBinds ρ' ℓ 1)
    (fun ebs => Flat.bindCPO (substAllS aliasList body ρ' (0 :: ℓ))
      (fun eb => Flat.val (.letRec ebs eb))) = Flat.val e at he
  cases h1 : evalBindsS recBinds ρ' ℓ 1 with
  | bot => rw [h1, Flat.bindCPO_bot] at he; cases he
  | up ebs =>
    cases h2 : substAllS aliasList body ρ' (0 :: ℓ) with
    | bot => rw [h1, h2, Flat.bindCPO_up, Flat.bindCPO_bot] at he; cases he
    | up eb =>
      rw [h1, h2, Flat.bindCPO_up, Flat.bindCPO_up] at he
      cases he
      have hfst : ebs.val.map Prod.fst = recBinds.map Prod.fst :=
        evalBindsS_map_fst recBinds ρ' ℓ 1 h1
      intro cls hcls a ha
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | ha_al
      · obtain ⟨d, hd_rhs, _⟩ := hcanon cls hcls
        simp only [BaseExpr.fv_letRec, Finset.mem_sdiff, not_and, not_not]
        intro _
        rw [hfst, List.mem_toFinset]
        exact List.mem_map.mpr
          ⟨(cls.name, substAllS aliasList d),
           List.mem_filterMap.mpr ⟨cls, hcls, by simp [hd_rhs]⟩, rfl⟩
      · have hprim : ∀ p ∈ aliasList, p.1 ≠ a := by
          intro p hp hpa
          obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hp
          dsimp only at hpa
          exact hdisj c₁ hc₁ cls hcls (hpa ▸ ha_al)
        have hmem_al : ∃ p ∈ aliasList, a ∈ p.2 :=
          ⟨(cls.name, cls.aliases), List.mem_map.mpr ⟨cls, hcls, rfl⟩, ha_al⟩
        have hav : EnvS.AvoidsTarget (substAllEnvS aliasList ρ') a :=
          substAllEnvS_avoidsTarget_of_mem aliasList
            (envS_foldl_self_noCapture recBinds (hρ cls hcls a ha_al)) hprim hmem_al
        have hbody_not : a ∉ eb.val.fv := by
          rw [substAllS_eval] at h2
          exact hbody (substAllEnvS aliasList ρ') (0 :: ℓ) eb.val a hav h2
        have hbinds_not : a ∉ BaseExpr.fvBinds ebs.val := by
          have hrec_not : ∀ (bs : List (Name × DS)) (idx : ℕ) (es : List (Name × BaseExpr)),
              (∀ p ∈ bs, ∃ d : DS, p.2 = substAllS aliasList d ∧ d.EliminatesAvoided) →
              evalBindsS bs ρ' ℓ idx = Flat.val es → a ∉ BaseExpr.fvBinds es := by
            intro bs
            induction bs with
            | nil =>
              intro _ es _ hes; cases hes; simp
            | cons q rest ih =>
              intro idx es hq hes
              rcases q with ⟨x, qd⟩
              obtain ⟨d, rfl, hd_elim⟩ := hq (x, qd) List.mem_cons_self
              rw [evalBindsS_cons] at hes
              cases hd1 : substAllS aliasList d ρ' (idx :: ℓ) with
              | bot => rw [hd1, Flat.bindCPO_bot] at hes; cases hes
              | up ex =>
                cases hr : evalBindsS rest ρ' ℓ (idx + 1) with
                | bot => rw [hd1, hr, Flat.bindCPO_up, Flat.bindCPO_bot] at hes; cases hes
                | up erest =>
                  rw [hd1, hr, Flat.bindCPO_up, Flat.bindCPO_up] at hes
                  cases hes
                  rw [substAllS_eval] at hd1
                  simp only [BaseExpr.fvBinds_cons, Finset.mem_union, not_or]
                  exact ⟨hd_elim (substAllEnvS aliasList ρ') (idx :: ℓ) ex.val a hav hd1,
                    ih (idx + 1) erest.val (fun r hr' => hq r (List.mem_cons_of_mem _ hr')) hr⟩
          apply hrec_not recBinds 1 ebs.val _ h1
          intro p hp
          obtain ⟨c, hc, hcm⟩ := List.mem_filterMap.mp hp
          obtain ⟨d, hd_rhs, hd_elim⟩ := hcanon c hc
          rw [hd_rhs] at hcm
          simp only [Option.some.injEq] at hcm
          rw [← hcm]
          exact ⟨d, rfl, hd_elim⟩
        simp only [BaseExpr.fv_letRec, Finset.mem_sdiff, Finset.mem_union, not_and]
        intro hmem _
        rcases hmem with hfvB | hfvBody
        · exact hbinds_not hfvB
        · exact hbody_not hfvBody

/-! ### Section 3: `R`-Soundness of Let-Hoisting & Merge Order-Independence (L245–261) -/

/-- A `DR t` denotation is environment-independent on a finite set of names `S` if modifying
`ρ` only at names in `S` never changes `d.toHom ρ ℓ`. -/
@[expose] public def DR.EnvIndepOn (S : Finset Name) {t : BaseTy} (d : DR t) : Prop :=
  ∀ (ρ₁ ρ₂ : EnvR), (∀ y : Name, y ∉ S → ρ₁.lookup y = ρ₂.lookup y) →
    ∀ ℓ : Loc, d.toHom ρ₁ ℓ = d.toHom ρ₂ ℓ

/-- `DR.EnvIndepOn` is preserved by shrinking `S`. -/
theorem DR.EnvIndepOn.mono {S₁ S₂ : Finset Name} {t : BaseTy} {d : DR t}
    (h : d.EnvIndepOn S₂) (hsub : S₁ ⊆ S₂) : d.EnvIndepOn S₁ :=
  fun ρ₁ ρ₂ hagree ℓ => h ρ₁ ρ₂ (fun y hy => hagree y (fun hy1 => hy (hsub hy1))) ℓ

/-- `DR.EnvIndepOn` implies inserting any name `y ∈ S` leaves `d` unchanged. -/
theorem DR.EnvIndepOn.insertTy_eq {S : Finset Name} {t ty : BaseTy} {d : DR t}
    (h : d.EnvIndepOn S) {y : Name} (hy : y ∈ S) (ρ : EnvR) (v : TR ty) (ℓ : Loc) :
    d.toHom (ρ.insertTy y ty v) ℓ = d.toHom ρ ℓ :=
  h (ρ.insertTy y ty v) ρ (fun z hz => by
    have hzy : z ≠ y := fun hEq => hz (hEq ▸ hy)
    exact EnvR.lookup_insertTy_of_ne ρ hzy ty v) ℓ

/-- `DR.EnvIndepOn` implies substituting aliases `aliases ⊆ S` leaves `d` unchanged. -/
theorem DR.EnvIndepOn.substEnvR_eq {S : Finset Name} {t : BaseTy} {d : DR t}
    (h : d.EnvIndepOn S) (n : Name) {aliases : Finset Name} (hal : aliases ⊆ S)
    (ρ : EnvR) (ℓ : Loc) :
    d.toHom (substEnvR n aliases ρ) ℓ = d.toHom ρ ℓ :=
  h (substEnvR n aliases ρ) ρ
    (fun _ hz => substEnvR_lookup_of_not_mem (fun hza => hz (hal hza))) ℓ

private theorem evalTupleR_agree_on {S : Finset Name} :
    ∀ (bs : List (Name × DynDR)), (∀ p ∈ bs, p.2.denot.EnvIndepOn S) →
      ∀ (ρ₁ ρ₂ : EnvR), (∀ y, y ∉ S → ρ₁.lookup y = ρ₂.lookup y) →
      ∀ (ℓ : Loc) (idx : ℕ), evalTupleR bs ρ₁ ℓ idx = evalTupleR bs ρ₂ ℓ idx
  | [], _, _, _, _, _, _ => rfl
  | (_, d) :: rest, hbs, ρ₁, ρ₂, hagree, ℓ, idx => by
    apply Prod.ext
    · exact hbs (_, d) List.mem_cons_self ρ₁ ρ₂ hagree (idx :: ℓ)
    · exact evalTupleR_agree_on rest (fun q hq => hbs q (List.mem_cons_of_mem _ hq))
        ρ₁ ρ₂ hagree ℓ (idx + 1)

private theorem extendTupleR_lookup_agree_sdiff {S : Finset Name} :
    ∀ (bs : List (Name × DynDR)) (vs : TupleR bs) (ρ₁ ρ₂ : EnvR),
      (∀ y, y ∉ S → ρ₁.lookup y = ρ₂.lookup y) →
      ∀ y, y ∉ S \ (bs.map Prod.fst).toFinset →
        (extendTupleR bs vs ρ₁).lookup y = (extendTupleR bs vs ρ₂).lookup y
  | [], _, _, _, hagree, y, hy => by
    simp only [List.map_nil, List.toFinset_nil, Finset.sdiff_empty] at hy
    exact hagree y hy
  | (x, _) :: rest, (_, vs), ρ₁, ρ₂, hagree, y, hy => by
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [extendTupleR_cons, EnvR.lookup_insertTy_of_ne _ hyx]
      apply extendTupleR_lookup_agree_sdiff rest vs ρ₁ ρ₂ hagree y
      intro hmem
      apply hy
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
        not_or] at hmem ⊢
      exact ⟨hmem.1, hyx, hmem.2⟩

private theorem evalBaseBindsR_map_fst :
    (bs : TypedBaseBinds) → (evalBaseBindsR bs).map Prod.fst = bs.erase.map Prod.fst
  | .nil => rfl
  | .cons _ _ rest => by
    change _ :: (evalBaseBindsR rest).map Prod.fst = _ :: rest.erase.map Prod.fst
    rw [evalBaseBindsR_map_fst rest]

private theorem lookupTy_eq_of_lookup_eq {ρ₁ ρ₂ : EnvR} {x : Name} (t : BaseTy)
    (h : ρ₁.lookup x = ρ₂.lookup x) : ρ₁.lookupTy x t = ρ₂.lookupTy x t := by
  rw [EnvR.lookupTy_eq, EnvR.lookupTy_eq, h]

mutual
/-- Every `TypedBase` expression is environment-independent on any set `S` disjoint from its
free variables `e.erase.fv`. -/
theorem evalBaseR_envIndepOn_of_disjoint :
    {t : BaseTy} → (e : TypedBase t) → ∀ {S : Finset Name},
      Disjoint e.erase.fv S → (evalBaseR e).EnvIndepOn S
  | t, .var x _, S, hdisj, ρ₁, ρ₂, hagree, _ => by
    have hx : x ∉ S := Finset.disjoint_left.mp hdisj (by simp)
    exact lookupTy_eq_of_lookup_eq t (hagree x hx)
  | _, .intLit _, _, _, _, _, _, _ => rfl
  | _, .boolLit _, _, _, _, _, _, _ => rfl
  | _, .unOp op e, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    simp only [evalBaseR_unOp, mkUnOpR_apply]
    rw [evalBaseR_envIndepOn_of_disjoint e hdisj ρ₁ ρ₂ hagree (1 :: ℓ)]
  | _, .binOp op e₁ e₂, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    simp only [TypedBase.erase_binOp, BaseExpr.fv_binOp, Finset.disjoint_union_left] at hdisj
    simp only [evalBaseR_binOp, mkBinOpR_apply]
    rw [evalBaseR_envIndepOn_of_disjoint e₁ hdisj.1 ρ₁ ρ₂ hagree (1 :: ℓ),
      evalBaseR_envIndepOn_of_disjoint e₂ hdisj.2 ρ₁ ρ₂ hagree (2 :: ℓ)]
  | _, .lam x _ body, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    apply ContinuousHom.ext; intro v
    simp only [evalBaseR_lam]; rw [mkLamR_apply, mkLamR_apply]
    have hdisj' : Disjoint body.erase.fv (S.erase x) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz hzs
      exact hdisj (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzs).1, hz⟩)
        (Finset.mem_erase.mp hzs).2
    refine evalBaseR_envIndepOn_of_disjoint body hdisj' _ _ (fun y hy => ?_) (1 :: ℓ)
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [EnvR.lookup_insertTy_of_ne _ hyx]
      exact hagree y (fun hys => hy (Finset.mem_erase.mpr ⟨hyx, hys⟩))
  | _, .app e₁ e₂, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    change Disjoint (e₁.erase.fv ∪ e₂.erase.fv) S at hdisj
    rw [Finset.disjoint_union_left] at hdisj
    simp only [evalBaseR_app, mkAppR_apply]
    rw [evalBaseR_envIndepOn_of_disjoint e₁ hdisj.1 ρ₁ ρ₂ hagree (1 :: ℓ),
      evalBaseR_envIndepOn_of_disjoint e₂ hdisj.2 ρ₁ ρ₂ hagree (2 :: ℓ)]
  | _, .ite c e₁ e₂, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    change Disjoint ((c.erase.fv ∪ e₁.erase.fv) ∪ e₂.erase.fv) S at hdisj
    simp only [Finset.disjoint_union_left] at hdisj
    simp only [evalBaseR_ite, mkIfR_apply]
    rw [evalBaseR_envIndepOn_of_disjoint c hdisj.1.1 ρ₁ ρ₂ hagree (1 :: ℓ),
      evalBaseR_envIndepOn_of_disjoint e₁ hdisj.1.2 ρ₁ ρ₂ hagree (2 :: ℓ),
      evalBaseR_envIndepOn_of_disjoint e₂ hdisj.2 ρ₁ ρ₂ hagree (3 :: ℓ)]
  | _, .letIn x e₁ e₂, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    change Disjoint (e₁.erase.fv ∪ e₂.erase.fv.erase x) S at hdisj
    rw [Finset.disjoint_union_left] at hdisj
    simp only [evalBaseR_letIn, mkLetR_apply]
    rw [evalBaseR_envIndepOn_of_disjoint e₁ hdisj.1 ρ₁ ρ₂ hagree (1 :: ℓ)]
    have hdisj' : Disjoint e₂.erase.fv (S.erase x) := by
      rw [Finset.disjoint_left]
      intro z hz hzs
      exact Finset.disjoint_left.mp hdisj.2
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzs).1, hz⟩) (Finset.mem_erase.mp hzs).2
    refine evalBaseR_envIndepOn_of_disjoint e₂ hdisj' _ _ (fun y hy => ?_) (2 :: ℓ)
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [EnvR.lookup_insertTy_of_ne _ hyx]
      exact hagree y (fun hys => hy (Finset.mem_erase.mpr ⟨hyx, hys⟩))
  | _, .letRec binds body, S, hdisj, ρ₁, ρ₂, hagree, ℓ => by
    simp only [evalBaseR_letRec, mkLetRecR_apply]
    have hnames := evalBaseBindsR_map_fst binds
    set B : Finset Name := ((evalBaseBindsR binds).map Prod.fst).toFinset
    have hdisjBody : Disjoint body.erase.fv (S \ B) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz hzs
      rw [Finset.mem_sdiff] at hzs
      apply hdisj _ hzs.1
      change z ∈ (BaseExpr.fvBinds binds.erase ∪ body.erase.fv) \
        (binds.erase.map Prod.fst).toFinset
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Or.inr hz, by rw [← hnames]; exact hzs.2⟩
    have hdisjBinds : Disjoint (BaseExpr.fvBinds binds.erase) (S \ B) := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz hzs
      rw [Finset.mem_sdiff] at hzs
      apply hdisj _ hzs.1
      change z ∈ (BaseExpr.fvBinds binds.erase ∪ body.erase.fv) \
        (binds.erase.map Prod.fst).toFinset
      rw [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨Or.inl hz, by rw [← hnames]; exact hzs.2⟩
    have hbsIndep : ∀ p ∈ evalBaseBindsR binds, p.2.denot.EnvIndepOn (S \ B) :=
      evalBaseBindsR_envIndepOn_of_disjoint binds hdisjBinds
    have hstepEq : letRecStepR (evalBaseBindsR binds) ℓ ρ₁ =
        letRecStepR (evalBaseBindsR binds) ℓ ρ₂ := by
      funext vs
      exact evalTupleR_agree_on (evalBaseBindsR binds) hbsIndep _ _
        (extendTupleR_lookup_agree_sdiff (evalBaseBindsR binds) vs ρ₁ ρ₂ hagree) ℓ 1
    have hfixEq : letRecFixR (evalBaseBindsR binds) ℓ ρ₁ =
        letRecFixR (evalBaseBindsR binds) ℓ ρ₂ := by
      have h1 := lfp_eq_ωSup (letRecStepR (evalBaseBindsR binds) ℓ ρ₁)
        (letRecStepR_ωScottContinuous_vs _ _ _) (letRecFixR _ _ _)
        (letRecFixR_eq _ _ _) (fun _ h => letRecFixR_le_prefixed _ _ _ h)
      have h2 := lfp_eq_ωSup (letRecStepR (evalBaseBindsR binds) ℓ ρ₂)
        (letRecStepR_ωScottContinuous_vs _ _ _) (letRecFixR _ _ _)
        (letRecFixR_eq _ _ _) (fun _ h => letRecFixR_le_prefixed _ _ _ h)
      rw [h1, h2]
      apply congrArg ωSup; apply Chain.ext; funext n
      change (letRecStepR (evalBaseBindsR binds) ℓ ρ₁)^[n] ⊥ =
        (letRecStepR (evalBaseBindsR binds) ℓ ρ₂)^[n] ⊥
      rw [hstepEq]
    rw [hfixEq]
    exact evalBaseR_envIndepOn_of_disjoint body hdisjBody _ _
      (extendTupleR_lookup_agree_sdiff (evalBaseBindsR binds) _ ρ₁ ρ₂ hagree) (0 :: ℓ)

/-- Auxiliary environment-independence lemma for `TypedBaseBinds`. -/
theorem evalBaseBindsR_envIndepOn_of_disjoint :
    (bs : TypedBaseBinds) → ∀ {S : Finset Name},
      Disjoint (BaseExpr.fvBinds bs.erase) S →
      ∀ p ∈ evalBaseBindsR bs, p.2.denot.EnvIndepOn S
  | .nil, _, _, _, hp => by simp at hp
  | .cons _ rhs rest, S, hdisj, p, hp => by
    change Disjoint (rhs.erase.fv ∪ BaseExpr.fvBinds rest.erase) S at hdisj
    rw [Finset.disjoint_union_left] at hdisj
    simp only [evalBaseBindsR_cons, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact evalBaseR_envIndepOn_of_disjoint rhs hdisj.1
    · exact evalBaseBindsR_envIndepOn_of_disjoint rest hdisj.2 p hrest
end

/-- `R`-soundness of hoisting a loop/lambda-invariant let-binding across `mkLamR`
(§1, `main.tex` L176–200). -/
theorem mkLetR_hoist_lam_sound {t₁ t₂ ty : BaseTy} {x y : Name} (hxy : x ≠ y)
    {d₁ : DR t₁} {d₂ : DR t₂}
    (h1_loc : d₁.LocIndep) (h1_ind : d₁.EnvIndepOn {y}) (h2_loc : d₂.LocIndep) :
    mkLamR y (t₁ := ty) (mkLetR x d₁ d₂) = mkLetR x d₁ (mkLamR y (t₁ := ty) d₂) := by
  apply DR.ext; apply ContinuousHom.ext; intro ρ; funext ℓ; apply ContinuousHom.ext; intro v
  rw [mkLamR_apply, mkLetR_apply, mkLetR_apply, mkLamR_apply]
  have hd1 : d₁.toHom (ρ.insertTy y ty v) (1 :: 1 :: ℓ) = d₁.toHom ρ (1 :: ℓ) := by
    calc d₁.toHom (ρ.insertTy y ty v) (1 :: 1 :: ℓ)
        = d₁.toHom ρ (1 :: 1 :: ℓ) := h1_ind.insertTy_eq (Finset.mem_singleton_self y) ρ v _
      _ = d₁.toHom ρ (1 :: ℓ) := h1_loc ρ (1 :: 1 :: ℓ) (1 :: ℓ)
  rw [hd1]
  have henv : (ρ.insertTy y ty v).insertTy x t₁ (d₁.toHom ρ (1 :: ℓ)) =
      (ρ.insertTy x t₁ (d₁.toHom ρ (1 :: ℓ))).insertTy y ty v := by
    apply DMap.ext_lookup; intro z
    by_cases hzx : z = x
    · subst hzx; simp [EnvR.lookup_insertTy_of_ne _ hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [EnvR.lookup_insertTy_of_ne _ (Ne.symm hxy)]
      · simp [EnvR.lookup_insertTy_of_ne _ hzx, EnvR.lookup_insertTy_of_ne _ hzy]
  rw [henv]
  exact h2_loc _ (2 :: 1 :: ℓ) (1 :: 2 :: ℓ)

/-- `R`-soundness of swapping two independent canonical virtual bindings in `bindR`:
formalizes the Remark (`main.tex` L245–261) that let-insertion of independent subexpressions
is insensitive to evaluation order. -/
theorem bindR_swap_independent {C : Type*} {t : BaseTy}
    (c₁ c₂ : VClass DynDR C) (d₁ d₂ : DynDR) (body : DR t)
    (hr1 : c₁.rhs = .inl d₁) (hr2 : c₂.rhs = .inl d₂)
    (hne : c₁.name ≠ c₂.name)
    (hself1 : c₁.name ∉ c₁.aliases) (hself2 : c₂.name ∉ c₂.aliases)
    (hcross12 : c₁.name ∉ c₂.aliases) (hcross21 : c₂.name ∉ c₁.aliases)
    (hdisj_al : Disjoint c₁.aliases c₂.aliases)
    (hloc1 : d₁.denot.LocIndep) (hloc2 : d₂.denot.LocIndep)
    (hind1 : d₁.denot.EnvIndepOn (insert c₂.name c₂.aliases))
    (hind2 : d₂.denot.EnvIndepOn (insert c₁.name c₁.aliases)) :
    bindR [c₁, c₂] body = bindR [c₂, c₁] body := by
  apply DR.ext; apply ContinuousHom.ext; intro ρ; funext ℓ
  rw [bindR_eq_foldr, bindR_eq_foldr]
  simp only [List.foldr_cons, List.foldr_nil, hr1, hr2, mkLetR_apply, substR_apply]
  set v₁ : TR d₁.ty := d₁.denot.toHom ρ (1 :: ℓ)
  set v₂ : TR d₂.ty := d₂.denot.toHom ρ (1 :: ℓ)
  have hd2_lhs : d₂.denot.toHom
      (substEnvR c₁.name c₁.aliases (ρ.insertTy c₁.name d₁.ty v₁)) (1 :: 2 :: ℓ) = v₂ := by
    calc d₂.denot.toHom
          (substEnvR c₁.name c₁.aliases (ρ.insertTy c₁.name d₁.ty v₁)) (1 :: 2 :: ℓ)
        = d₂.denot.toHom (ρ.insertTy c₁.name d₁.ty v₁) (1 :: 2 :: ℓ) :=
          hind2.substEnvR_eq c₁.name (Finset.subset_insert _ _) _ _
      _ = d₂.denot.toHom ρ (1 :: 2 :: ℓ) :=
          hind2.insertTy_eq (Finset.mem_insert_self _ _) ρ v₁ _
      _ = v₂ := hloc2 ρ (1 :: 2 :: ℓ) (1 :: ℓ)
  have hd1_rhs : d₁.denot.toHom
      (substEnvR c₂.name c₂.aliases (ρ.insertTy c₂.name d₂.ty v₂)) (1 :: 2 :: ℓ) = v₁ := by
    calc d₁.denot.toHom
          (substEnvR c₂.name c₂.aliases (ρ.insertTy c₂.name d₂.ty v₂)) (1 :: 2 :: ℓ)
        = d₁.denot.toHom (ρ.insertTy c₂.name d₂.ty v₂) (1 :: 2 :: ℓ) :=
          hind1.substEnvR_eq c₂.name (Finset.subset_insert _ _) _ _
      _ = d₁.denot.toHom ρ (1 :: 2 :: ℓ) :=
          hind1.insertTy_eq (Finset.mem_insert_self _ _) ρ v₂ _
      _ = v₁ := hloc1 ρ (1 :: 2 :: ℓ) (1 :: ℓ)
  rw [hd2_lhs, hd1_rhs]
  have henv :
      substEnvR c₂.name c₂.aliases
        ((substEnvR c₁.name c₁.aliases (ρ.insertTy c₁.name d₁.ty v₁)).insertTy c₂.name d₂.ty v₂) =
      substEnvR c₁.name c₁.aliases
        ((substEnvR c₂.name c₂.aliases (ρ.insertTy c₂.name d₂.ty v₂)).insertTy c₁.name d₁.ty v₁)
      := by
    apply DMap.ext_lookup; intro z
    have hlk1_l : ((substEnvR c₁.name c₁.aliases
        (ρ.insertTy c₁.name d₁.ty v₁)).insertTy c₂.name d₂.ty v₂).lookup c₂.name =
        some ⟨d₂.ty, v₂⟩ := EnvR.lookup_insertTy_self _ _ _ _
    have hlk2_r : ((substEnvR c₂.name c₂.aliases
        (ρ.insertTy c₂.name d₂.ty v₂)).insertTy c₁.name d₁.ty v₁).lookup c₁.name =
        some ⟨d₁.ty, v₁⟩ := EnvR.lookup_insertTy_self _ _ _ _
    have hlk1_in : (ρ.insertTy c₁.name d₁.ty v₁).lookup c₁.name = some ⟨d₁.ty, v₁⟩ :=
      EnvR.lookup_insertTy_self _ _ _ _
    have hlk2_in : (ρ.insertTy c₂.name d₂.ty v₂).lookup c₂.name = some ⟨d₂.ty, v₂⟩ :=
      EnvR.lookup_insertTy_self _ _ _ _
    by_cases hz2a : z ∈ c₂.aliases
    · have hz1a : z ∉ c₁.aliases := Finset.disjoint_right.mp hdisj_al hz2a
      have hz1 : z ≠ c₁.name := fun h => hcross12 (h ▸ hz2a)
      rw [substEnvR_lookup_of_mem hlk1_l hz2a, substEnvR_lookup_of_not_mem hz1a,
        EnvR.lookup_insertTy_of_ne _ hz1, substEnvR_lookup_of_mem hlk2_in hz2a]
    · rw [substEnvR_lookup_of_not_mem hz2a]
      by_cases hz1a : z ∈ c₁.aliases
      · have hz2 : z ≠ c₂.name := fun h => hcross21 (h ▸ hz1a)
        rw [substEnvR_lookup_of_mem hlk2_r hz1a, EnvR.lookup_insertTy_of_ne _ hz2,
          substEnvR_lookup_of_mem hlk1_in hz1a]
      · rw [substEnvR_lookup_of_not_mem hz1a]
        by_cases hz2 : z = c₂.name
        · subst hz2
          rw [EnvR.lookup_insertTy_self, EnvR.lookup_insertTy_of_ne _ (Ne.symm hne),
            substEnvR_lookup_of_not_mem hself2, EnvR.lookup_insertTy_self]
        · by_cases hz1 : z = c₁.name
          · subst hz1
            rw [EnvR.lookup_insertTy_of_ne _ hne, EnvR.lookup_insertTy_self,
              substEnvR_lookup_of_not_mem hself1, EnvR.lookup_insertTy_self]
          · rw [EnvR.lookup_insertTy_of_ne _ hz2, EnvR.lookup_insertTy_of_ne _ hz1,
              substEnvR_lookup_of_not_mem hz1a, substEnvR_lookup_of_not_mem hz2a,
              EnvR.lookup_insertTy_of_ne _ hz1, EnvR.lookup_insertTy_of_ne _ hz2]
  rw [henv]

/-! ### Section 4: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate intended-domain witness verifying joint satisfiability of the hypotheses of
`bindS_eliminates_all_names`, `bindRecS_eliminates_all_names`, `mkLetR_hoist_lam_sound`, and
`bindR_swap_independent` on concrete non-trivial dependency chains. -/
theorem metatheory_nonvacuity_witness :
    (∃ (classes : List (VClass DS Unit)) (e : BaseExpr),
      classes.length = 2 ∧
      bindS classes (mkBinOpS .add (mkVarS (.loc [2])) (mkIntS 1)) DMap.empty [] = Flat.val e ∧
      (∀ cls ∈ classes, ∀ a ∈ insert cls.name cls.aliases, a ∉ e.fv)) ∧
    (∃ (classes : List (VClass DS Unit)) (e : BaseExpr),
      classes.length = 2 ∧
      bindRecS classes (mkBinOpS .add (mkVarS (.loc [1])) (mkVarS (.loc [2]))) DMap.empty [] =
        Flat.val e ∧
      (∀ cls ∈ classes, ∀ a ∈ insert cls.name cls.aliases, a ∉ e.fv)) ∧
    (mkLamR (srcVar "x") (t₁ := .int)
      (mkLetR (srcVar "y") (evalBaseR baseT1)
        (mkBinOpR .add (mkVarR (srcVar "x") .int) (mkVarR (srcVar "y") .int))) =
      mkLetR (srcVar "y") (evalBaseR baseT1)
        (mkLamR (srcVar "x") (t₁ := .int)
          (mkBinOpR .add (mkVarR (srcVar "x") .int) (mkVarR (srcVar "y") .int)))) ∧
    (∃ (c₁ c₂ : VClass DynDR Unit) (body : DR .int),
      c₁.name ≠ c₂.name ∧ bindR [c₁, c₂] body = bindR [c₂, c₁] body) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Non-recursive `bindS` witness modeling a 2-step dependency chain `a1 := 6+7`, `a2 := a1+20`
    let c₁ : VClass DS Unit := ⟨.loc [10], .inl (mkBinOpS .add (mkIntS 6) (mkIntS 7)), {.loc [1]}⟩
    let c₂ : VClass DS Unit :=
      ⟨.loc [20], .inl (mkBinOpS .add (mkVarS (.loc [1])) (mkIntS 20)), {.loc [2]}⟩
    let body : DS := mkBinOpS .add (mkVarS (.loc [2])) (mkIntS 1)
    have he : bindS [c₁, c₂] body DMap.empty [] =
        Flat.val (.letIn (.loc [10]) (.binOp .add (.intLit 6) (.intLit 7))
          (.letIn (.loc [20]) (.binOp .add (.var (.loc [10])) (.intLit 20))
            (.binOp .add (.var (.loc [20])) (.intLit 1)))) := by
      dsimp only [c₁, c₂, body]
      rw [bindS_cons_inl, bindS_cons_inl, bindS_nil]
      simp only [mkLetS_apply, substS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply,
        Flat.bindCPO_val, substEnvS_lookup_eq, DMap.lookup_insert_eq, DMap.lookup_empty]
      simp
    refine ⟨[c₁, c₂], _, rfl, he, ?_⟩
    exact bindS_eliminates_all_names [c₁, c₂] body
      (mkBinOpS_eliminatesAvoided (mkVarS_eliminatesAvoided _) (mkIntS_eliminatesAvoided _))
      (by
        intro cls hcls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcls
        rcases hcls with rfl | rfl
        · exact ⟨_, rfl, mkBinOpS_eliminatesAvoided (mkIntS_eliminatesAvoided 6)
            (mkIntS_eliminatesAvoided 7)⟩
        · exact ⟨_, rfl, mkBinOpS_eliminatesAvoided (mkVarS_eliminatesAvoided _)
            (mkIntS_eliminatesAvoided 20)⟩)
      (by simp [c₁, c₂])
      (by
        intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [c₁, c₂])
      (by
        intro i j hi hj hij d hd ρ ℓ e hnc hde a ha
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
        rcases hi2 with rfl | rfl
        · dsimp only [List.getElem_cons_zero, c₁] at hd
          cases hd; cases hde; simp
        · rcases hj2 with rfl | rfl
          · omega
          · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, c₂] at hd ha hnc
            cases hd
            change Flat.val (BaseExpr.binOp .add (.var ((ρ.lookup (.loc [1])).getD (.loc [1])))
              (.intLit 20)) = Flat.val e at hde
            have heq : BaseExpr.binOp .add (.var ((ρ.lookup (.loc [1])).getD (.loc [1])))
                (.intLit 20) = e := by cases hde; rfl
            subst heq
            simp only [BaseExpr.fv_binOp, BaseExpr.fv_var, BaseExpr.fv_intLit,
              Finset.union_empty, Finset.mem_singleton]
            intro hEq
            have hne : Name.loc [1] ≠ a := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> simp
            exact hnc a ha (.loc [1]) hne hEq.symm)
      (fun _ _ a _ => envS_empty_noCapture a) he
  · -- Mutually recursive `bindRecS` witness
    let c₁ : VClass DS Unit := ⟨.loc [10], .inl (mkIntS 1), {.loc [1]}⟩
    let c₂ : VClass DS Unit := ⟨.loc [20], .inl (mkIntS 2), {.loc [2]}⟩
    let body : DS := mkBinOpS .add (mkVarS (.loc [1])) (mkVarS (.loc [2]))
    have he : bindRecS [c₁, c₂] body DMap.empty [] =
        Flat.val (.letRec [(.loc [10], .intLit 1), (.loc [20], .intLit 2)]
          (.binOp .add (.var (.loc [10])) (.var (.loc [20])))) := by
      dsimp only [c₁, c₂, body]
      rw [bindRecS_eq, mkLetRecS_apply]
      simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
        List.foldl_cons, List.foldl_nil, evalBindsS_cons, evalBindsS_nil,
        substAllS_cons, substAllS_nil, substS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply,
        Flat.bindCPO_val, substEnvS_lookup_eq, DMap.lookup_insert_eq, DMap.lookup_empty]
      simp
    refine ⟨[c₁, c₂], _, rfl, he, ?_⟩
    exact bindRecS_eliminates_all_names [c₁, c₂] body
      (mkBinOpS_eliminatesAvoided (mkVarS_eliminatesAvoided _) (mkVarS_eliminatesAvoided _))
      (by
        intro cls hcls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcls
        rcases hcls with rfl | rfl
        · exact ⟨mkIntS 1, rfl, mkIntS_eliminatesAvoided 1⟩
        · exact ⟨mkIntS 2, rfl, mkIntS_eliminatesAvoided 2⟩)
      (by
        intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [c₁, c₂])
      (fun _ _ a _ => envS_empty_noCapture a) he
  · exact mkLetR_hoist_lam_sound (by simp)
      (evalBaseR_locIndep baseT1)
      (evalBaseR_envIndepOn_of_disjoint baseT1
        (by change Disjoint (∅ ∪ ∅ : Finset Name) _; simp))
      (fun _ _ _ => rfl)
  · let c₁ : VClass DynDR Unit := ⟨.loc [10], .inl ⟨.int, evalBaseR baseT1⟩, {.loc [1]}⟩
    let c₂ : VClass DynDR Unit := ⟨.loc [20], .inl ⟨.int, mkIntR 7⟩, {.loc [2]}⟩
    let body : DR .int := mkBinOpR .add (mkVarR (.loc [1]) .int) (mkVarR (.loc [2]) .int)
    refine ⟨c₁, c₂, body, by simp [c₁, c₂], ?_⟩
    exact bindR_swap_independent c₁ c₂ ⟨.int, evalBaseR baseT1⟩ ⟨.int, mkIntR 7⟩ body
      rfl rfl (by simp [c₁, c₂]) (by simp [c₁]) (by simp [c₂]) (by simp [c₁, c₂])
      (by simp [c₁, c₂]) (by simp [c₁, c₂])
      (evalBaseR_locIndep baseT1) (fun _ _ _ => rfl)
      (evalBaseR_envIndepOn_of_disjoint baseT1
        (by change Disjoint (∅ ∪ ∅ : Finset Name) _; simp))
      (fun _ _ _ _ => rfl)

end

end Papers.arxiv_2201_00495
