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

public import Papers.arxiv_2201_00495.StageTargetR

/-!
# Parametric Denotational Semantics of `Codec` with `genlet` and `genletrec`

This module formalizes the parametric two-stage denotational semantics `E_R^X` and `M_R^X` of
`Codec` (`arXiv:2201.00495`, §§2.2, 3.1, 3.2, `main.tex` L603–631, L723–876, L1054–1144),
parameterized over a target stage `X : StageTarget` instantiated for both the extensional `R`
semantics (`targetR`) and the intensional `S` semantics (`targetS`).

Following the paper's Böhm-tree path-based fresh-name specification (`main.tex` L629–631),
meta-level abstractions accept the call-site Böhm-tree location (`TC X (.arrow t₁ t₂) =
TC X t₁ →𝒄 (Loc → TC X t₂)`), ensuring distinct call sites generate disjoint fresh names (see
`LiteralFig3.lean` for compiling counterexamples under the literal Fig. 3(c) definition-site rule).

## Main definitions

* `codecDom`, `TC`, `ValC`, `EnvC`, `LocusEnv`, `DC`: semantic domains for `Codec` with recursive
  virtual bindings `VMap MemoKey X.DynCode (DynCodeVal MemoKey X.DynCode)`.
* `evalCodec`, `evalCodecBinds`, `meaningCodec`, `meaningCodecR`, `meaningCodecS`,
  `meaningCodecStr`: compositional `Codec` evaluator and top-level meanings `M_R^R` and `M_R^S`.

## Main results

* `letRecFixC_eq`, `letRecFixC_le_prefixed`, `iterate_le_letRecFixC`: Kleene least fixed-point
  equations for meta-level `let rec` in `Codec`.
* Evaluation equations (`mkVarC_apply`, ..., `mkGenLetRecC_apply`) for clean symbolic and
  extensional reasoning in `Metatheory.lean` and `Examples.lean`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### `Codec` Semantic Domains `TC`, `ValC`, `EnvC`, `LocusEnv`, `DC` -/

/-- Virtual-binding map specialized to stage target `X`: `ℒ ↣ 𝒱'^X` with recursive
`DynCodeVal MemoKey X.DynCode` payloads (§3.2, L1056–1066). -/
public abbrev VMapX (X : StageTarget) : Type :=
  VMap MemoKey X.DynCode (DynCodeVal MemoKey X.DynCode)

/-- Virtual-binding table specialized to stage target `X`. -/
public abbrev VTableX (X : StageTarget) : Type :=
  VTable MemoKey X.DynCode (DynCodeVal MemoKey X.DynCode)

/-- Code-value domain `T_R^X[t code] = (D_X[t] × (ℒ ↣ 𝒱'^X))_⊥` (§3.1 L725, §3.2 L1065). -/
public abbrev CodeDom (X : StageTarget) (t : BaseTy) : Type :=
  Lifted (X.CodeVal t × VMapX X)

/-- Recursive pointed ω-CPO interpretation of `CodecTy` with call-site Böhm-tree location
passing on meta-level arrows (`main.tex` L629–631, L723–731). -/
@[reducible, expose] public noncomputable def codecDom (X : StageTarget) : CodecTy → PointedCPO
  | .int => ⟨Flat ℤ, inferInstance, inferInstance⟩
  | .bool => ⟨Flat Bool, inferInstance, inferInstance⟩
  | .arrow t₁ t₂ =>
    let d₁ := codecDom X t₁
    let d₂ := codecDom X t₂
    let _ := d₁.cpo
    let _ := d₂.cpo
    let _ := d₂.bot
    ⟨d₁.carrier →𝒄 (Loc → d₂.carrier), inferInstance,
      { bot := ContinuousHom.const (fun _ => ⊥), bot_le := fun _ _ _ => bot_le }⟩
  | .code t => ⟨CodeDom X t, inferInstance, inferInstance⟩

/-- Semantic domain `T_R^X[t]` for `Codec` types. -/
public abbrev TC (X : StageTarget) (t : CodecTy) : Type := (codecDom X t).carrier

/-- ω-CPO instance on `TC X t`. -/
noncomputable instance instOmegaCompletePartialOrderTC (X : StageTarget) (t : CodecTy) :
    OmegaCompletePartialOrder (TC X t) :=
  (codecDom X t).cpo

/-- Bottom element instance on `TC X t`. -/
noncomputable instance instOrderBotTC (X : StageTarget) (t : CodecTy) : OrderBot (TC X t) :=
  (codecDom X t).bot

/-- Dynamically typed `Codec` runtime value `Σ t : CodecTy, TC X t` stored in `EnvC X`. -/
structure ValC (X : StageTarget) : Type where
  /-- Type tag of the `Codec` value. -/
  ty : CodecTy
  /-- Semantic value at type `ty`. -/
  val : TC X ty

/-- Extensionality for `ValC X`. -/
theorem ValC.ext {X : StageTarget} {a b : ValC X} (hty : a.ty = b.ty)
    (hval : hty ▸ a.val = b.val) : a = b := by
  cases a; cases b; dsimp only at hty hval; subst hty; subst hval; rfl

/-- Same-type partial order on `ValC X`. -/
@[expose] public def ValC.le {X : StageTarget} (a b : ValC X) : Prop :=
  ∃ h : a.ty = b.ty, h ▸ a.val ≤ b.val

instance instPartialOrderValC (X : StageTarget) : PartialOrder (ValC X) where
  le := ValC.le
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with ⟨ht1, hv1⟩; rcases h2 with ⟨ht2, hv2⟩
    refine ⟨ht1.trans ht2, ?_⟩
    cases a; cases b; cases c; dsimp only at ht1 ht2 hv1 hv2
    subst ht1; subst ht2; exact le_trans hv1 hv2
  le_antisymm a b h1 h2 := by
    rcases h1 with ⟨ht1, hv1⟩; rcases h2 with ⟨ht2, hv2⟩
    cases a; cases b; dsimp only at ht1 ht2 hv1 hv2
    subst ht1; exact congrArg (ValC.mk _) (le_antisymm hv1 hv2)

/-- Cast monotonicity helper for `ValC X` chains. -/
theorem valC_cast_le {X : StageTarget} {a b c : ValC X}
    (hab : a.ty = b.ty) (hac : a.ty = c.ty) (hbc : b ≤ c) :
    hab.symm ▸ b.val ≤ hac.symm ▸ c.val := by
  rcases hbc with ⟨ht, hv⟩
  cases a; cases b; cases c; dsimp only at hab hac ht hv
  subst hab; subst ht; exact hv

/-- Value chain extracted from a `ValC X` chain at constant type tag `(c 0).ty`. -/
@[expose] public def ValC.chainVal {X : StageTarget} (c : Chain (ValC X)) :
    Chain (TC X (c 0).ty) where
  toFun i := (c.monotone (Nat.zero_le i)).1.symm ▸ (c i).val
  monotone' i j hij :=
    valC_cast_le (c.monotone (Nat.zero_le i)).1 (c.monotone (Nat.zero_le j)).1 (c.monotone hij)

/-- ω-supremum on `ValC X` along a chain of constant type tag. -/
@[expose] public noncomputable def ValC.ωSupImpl {X : StageTarget} (c : Chain (ValC X)) :
    ValC X :=
  ⟨(c 0).ty, ωSup (ValC.chainVal c)⟩

noncomputable instance instOmegaCompletePartialOrderValC (X : StageTarget) :
    OmegaCompletePartialOrder (ValC X) where
  ωSup := ValC.ωSupImpl
  le_ωSup c i := ⟨(c.monotone (Nat.zero_le i)).1.symm, le_ωSup (ValC.chainVal c) i⟩
  ωSup_le c x hx := by
    have h0 : (c 0).ty = x.ty := (hx 0).1
    refine ⟨h0, ?_⟩
    cases x with
    | mk tx vx =>
      dsimp only at h0; subst h0
      apply ωSup_le; intro i
      exact valC_cast_le (c := ValC.mk (c 0).ty vx) (c.monotone (Nat.zero_le i)).1 rfl (hx i)

/-- Finite value environment `Env_C^X = Nom ↣ ValC X` for `Codec` semantics. -/
public abbrev EnvC (X : StageTarget) : Type := DMap Name (ValC X)

/-- Lexical locus environment `σ : Nom ↣ Loc` mapping locus variables `l` to their `Loc`. -/
public abbrev LocusEnv : Type := DMap Name Loc

/-- Typed lookup `ρ(x)` in `EnvC X`, returning `⊥` if unbound or mismatched. -/
@[expose] public noncomputable def EnvC.lookupTy {X : StageTarget} (ρ : EnvC X)
    (x : Name) (t : CodecTy) : TC X t :=
  match ρ.lookup x with
  | some v => if h : v.ty = t then h ▸ v.val else ⊥
  | none => ⊥

/-- Typed extension `ρ[x ↦ (t, v)]` in `EnvC X`. -/
@[expose] public def EnvC.insertTy {X : StageTarget} (ρ : EnvC X) (x : Name) (t : CodecTy)
    (v : TC X t) : EnvC X :=
  ρ.insert x ⟨t, v⟩

/-- Typed lookup after inserting at the same key returns the inserted value. -/
@[simp]
theorem EnvC.lookupTy_insertTy_self {X : StageTarget} (ρ : EnvC X) (x : Name) (t : CodecTy)
    (v : TC X t) : (ρ.insertTy x t v).lookupTy x t = v := by
  simp [EnvC.lookupTy, EnvC.insertTy]

/-- Typed lookup after inserting at a distinct key is unchanged. -/
theorem EnvC.lookupTy_insertTy_of_ne {X : StageTarget} (ρ : EnvC X) {x y : Name} (hne : y ≠ x)
    (t : CodecTy) (v : TC X t) (t' : CodecTy) :
    (ρ.insertTy x t v).lookupTy y t' = ρ.lookupTy y t' := by
  simp [EnvC.lookupTy, EnvC.insertTy, DMap.lookup_insert_of_ne hne]

private theorem valC_eqRec_eqRec {X : StageTarget} {a b c : CodecTy} (hab : a = b) (hac : a = c)
    (hbc : b = c) (v : TC X b) : hac ▸ (hab.symm ▸ v) = hbc ▸ v := by
  subst hab; subst hbc; rfl

private theorem valC_cast_of_eq {X : StageTarget} {x : ValC X} {t : CodecTy} {v : TC X t}
    (hx : x = ⟨t, v⟩) (ht : x.ty = t) : ht ▸ x.val = v := by
  subst hx; rfl

/-- `EnvC.lookupTy` is ω-Scott-continuous in `ρ`. -/
theorem EnvC.lookupTy_ωScottContinuous {X : StageTarget} (x : Name) (t : CodecTy) :
    ωScottContinuous (fun ρ : EnvC X => ρ.lookupTy x t) := by
  have hmono : Monotone (fun ρ : EnvC X => ρ.lookupTy x t) := by
    intro ρ₁ ρ₂ h
    change (match ρ₁.lookup x with
        | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) ≤
      (match ρ₂.lookup x with
        | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥)
    cases h1 : ρ₁.lookup x with
    | none => exact bot_le
    | some v₁ =>
      have h2is := (ρ₂.mem_dom x).mp
        (h.1 ▸ (ρ₁.mem_dom x).mpr (by change (ρ₁.lookup x).isSome; simp [h1]))
      obtain ⟨v₂, h2⟩ := Option.isSome_iff_exists.mp h2is
      rw [show ρ₂.lookup x = some v₂ from h2]; dsimp only
      obtain ⟨hteq, hval⟩ := h.2 x v₁ v₂ h1 h2
      by_cases ht1 : v₁.ty = t <;> by_cases ht2 : v₂.ty = t
      · rw [dite_eq_left ht1, dite_eq_left ht2]
        cases v₁; cases v₂; dsimp only at hteq hval ht1 ht2
        subst hteq; subst ht1; exact hval
      · exact absurd (hteq.symm.trans ht1) ht2
      · rw [dite_eq_right ht1]; exact bot_le
      · rw [dite_eq_right ht1, dite_eq_right ht2]
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  by_cases hx0 : x ∈ (c 0).dom
  · have hsup := DMap.lookup_ωSup_of_mem c hx0
    obtain ⟨v₀, hv0⟩ := Option.isSome_iff_exists.mp (((c 0).mem_dom x).mp hx0)
    have hch0 := DMap.chainAt_eq_of_lookup c x hx0 0 hv0
    change (match (ωSup c).lookup x with
      | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) = _
    rw [hsup]; dsimp only
    have htySup : (ωSup (DMap.chainAt c x hx0)).ty = v₀.ty := by
      change (DMap.chainAt c x hx0 0).ty = v₀.ty; rw [hch0]
    by_cases ht : v₀.ty = t
    · have hts : (ωSup (DMap.chainAt c x hx0)).ty = t := htySup.trans ht
      rw [dite_eq_left hts]
      have hcast : ∀ {a : CodecTy} (ha : a = t) (ch : Chain (TC X a)),
          ha ▸ ωSup ch = ωSup (ch.map ⟨fun u => ha ▸ u, fun _ _ h => by subst ha; exact h⟩) := by
        intro a ha ch; subst ha; rfl
      have hts0 : (DMap.chainAt c x hx0 0).ty = t := hts
      change hts0 ▸ ωSup (ValC.chainVal (DMap.chainAt c x hx0)) = _
      rw [hcast]
      apply congrArg ωSup; apply Chain.ext; funext i
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp
        (((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0))
      have hchi := DMap.chainAt_eq_of_lookup c x hx0 i hvi
      have hti : vi.ty = t := by
        have hle : (DMap.chainAt c x hx0 0).ty = (DMap.chainAt c x hx0 i).ty :=
          ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1
        rw [hch0, hchi] at hle; exact hle.symm.trans ht
      change hts0 ▸ (ValC.chainVal (DMap.chainAt c x hx0) i) =
        match (c i).lookup x with | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥
      rw [show (c i).lookup x = some vi from hvi]; dsimp only; rw [dite_eq_left hti]
      cases vi with
      | mk tyi vali =>
        dsimp only at hti; subst hti
        have hti' : (DMap.chainAt c x hx0 i).ty = tyi := by rw [hchi]
        calc hts0 ▸ (ValC.chainVal (DMap.chainAt c x hx0) i)
            = hti' ▸ (DMap.chainAt c x hx0 i).val :=
              valC_eqRec_eqRec ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1 hts0 hti' _
          _ = vali := valC_cast_of_eq hchi hti'
    · have hts : (ωSup (DMap.chainAt c x hx0)).ty ≠ t := fun h => ht (htySup.symm.trans h)
      rw [dite_eq_right hts]
      symm; apply le_antisymm _ bot_le
      apply ωSup_le; intro i
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp
        (((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0))
      have hchi := DMap.chainAt_eq_of_lookup c x hx0 i hvi
      have hti : vi.ty ≠ t := by
        have hle : (DMap.chainAt c x hx0 0).ty = (DMap.chainAt c x hx0 i).ty :=
          ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1
        rw [hch0, hchi] at hle; exact fun h => ht (hle.trans h)
      change (match (c i).lookup x with
        | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) ≤ ⊥
      rw [show (c i).lookup x = some vi from hvi]; dsimp only; rw [dite_eq_right hti]
  · change (match (ωSup c).lookup x with
      | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) = _
    rw [show (ωSup c).lookup x = none from DMap.lookup_ωSup_of_not_mem c hx0]
    symm; apply le_antisymm _ bot_le
    apply ωSup_le; intro i
    have hnone : (c i).lookup x = none := by
      cases h : (c i).lookup x with
      | none => rfl
      | some _ =>
        exact absurd ((c.monotone (Nat.zero_le i)).1 ▸ ((c i).mem_dom x).mpr
          (by change ((c i).lookup x).isSome; simp [h])) hx0
    change (match (c i).lookup x with | some _ => _ | none => ⊥) ≤ ⊥
    rw [hnone]

/-- `EnvC.insertTy` is ω-Scott-continuous in `(v, ρ)`. -/
theorem EnvC.insertTy_ωScottContinuous {X : StageTarget} (x : Name) (t : CodecTy) :
    ωScottContinuous (fun p : TC X t × EnvC X => p.2.insertTy x t p.1) := by
  have hmk : ωScottContinuous (fun v : TC X t => ValC.mk t v) := by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun _ _ h => ⟨rfl, h⟩, fun c => ValC.ext rfl rfl⟩
  exact (DMap.insert_ωScottContinuous x).comp
    (pair_ωScottContinuous (hmk.comp prod_fst_ωScottContinuous) prod_snd_ωScottContinuous)

/-- Denotation of a `Codec` expression of type `t` at fixed locus environment `σ`:
`Env_C^X →𝒄 (Loc → TC X t)`. -/
@[ext]
structure DC (X : StageTarget) (t : CodecTy) : Type where
  /-- Underlying ω-Scott-continuous map from `Codec` environments to location-indexed values. -/
  toHom : EnvC X →𝒄 (Loc → TC X t)

/-- Function coercion `d ρ ℓ` for `d : DC X t`. -/
instance instCoeFunDC (X : StageTarget) (t : CodecTy) :
    CoeFun (DC X t) (fun _ => EnvC X → Loc → TC X t) where
  coe d := fun ρ ℓ => d.toHom ρ ℓ

/-- Construct a `DC X t` from a function continuous in `ρ` at every fixed location `ℓ`. -/
@[expose] public noncomputable def DC.ofFun {X : StageTarget} {t : CodecTy}
    (f : EnvC X → Loc → TC X t) (hf : ∀ ℓ, ωScottContinuous (fun ρ => f ρ ℓ)) : DC X t :=
  ⟨ContinuousHom.ofFun f (by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun _ _ h ℓ => (hf ℓ).monotone h, fun c => ?_⟩
    funext ℓ; exact (hf ℓ).map_ωSup c)⟩

/-- Evaluation of any `d : DC X t` at a fixed location `ℓ` is ω-Scott-continuous in `ρ`. -/
theorem DC.eval_ωScottContinuous {X : StageTarget} {t : CodecTy} (d : DC X t) (ℓ : Loc) :
    ωScottContinuous (fun ρ : EnvC X => d.toHom ρ ℓ) :=
  (pi_eval_ωScottContinuous ℓ).comp d.toHom.ωScottContinuous

/-- Dynamically typed `Codec` denotation `Σ t : CodecTy, DC X t` for meta-level `let rec`. -/
structure DynDC (X : StageTarget) : Type where
  /-- `Codec` type tag. -/
  ty : CodecTy
  /-- Denotation in `DC X ty`. -/
  denot : DC X ty

/-! ### `Codec` Semantic Combinators (`evalCodec`, `meaningCodec`) -/

/-- Primitive binary operation evaluation in `Codec`. -/
@[expose] public noncomputable def evalBinOpC {X : StageTarget} :
    (op : BaseBinOp) → ℤ → ℤ → TC X op.retTy.toCodecTy
  | .add, a, b => Flat.val (a + b)
  | .sub, a, b => Flat.val (a - b)
  | .mul, a, b => Flat.val (a * b)
  | .div, a, b => if b = 0 then ⊥ else Flat.val (a / b)
  | .eq, a, b => Flat.val (decide (a = b))

@[simp] theorem evalBinOpC_add {X : StageTarget} (a b : ℤ) :
    evalBinOpC (X := X) .add a b = Flat.val (a + b) := rfl
@[simp] theorem evalBinOpC_sub {X : StageTarget} (a b : ℤ) :
    evalBinOpC (X := X) .sub a b = Flat.val (a - b) := rfl
@[simp] theorem evalBinOpC_mul {X : StageTarget} (a b : ℤ) :
    evalBinOpC (X := X) .mul a b = Flat.val (a * b) := rfl
@[simp] theorem evalBinOpC_div {X : StageTarget} (a b : ℤ) :
    evalBinOpC (X := X) .div a b = if b = 0 then ⊥ else Flat.val (a / b) := rfl
@[simp] theorem evalBinOpC_eq {X : StageTarget} (a b : ℤ) :
    evalBinOpC (X := X) .eq a b = Flat.val (decide (a = b)) := rfl

/-- `Codec` variable reference `mkvar`. -/
@[expose] public noncomputable def mkVarC {X : StageTarget} (x : Name) (t : CodecTy) : DC X t :=
  DC.ofFun (fun ρ _ => ρ.lookupTy x t) (fun _ => EnvC.lookupTy_ωScottContinuous x t)

/-- `Codec` integer literal. -/
@[expose] public noncomputable def mkIntC {X : StageTarget} (n : ℤ) : DC X .int :=
  DC.ofFun (fun _ _ => Flat.val n) (fun _ => const_ωScottContinuous _)

/-- `Codec` boolean literal. -/
@[expose] public noncomputable def mkBoolC {X : StageTarget} (b : Bool) : DC X .bool :=
  DC.ofFun (fun _ _ => Flat.val b) (fun _ => const_ωScottContinuous _)

/-- `Codec` unary operation (`succ`). -/
@[expose] public noncomputable def mkUnOpC {X : StageTarget} (op : BaseUnOp) (d : DC X .int) :
    DC X .int :=
  DC.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun a => match op with | .succ => Flat.val (a + 1))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- `Codec` binary operation (`+`, `-`, `*`, `/`, `=`). -/
@[expose] public noncomputable def mkBinOpC {X : StageTarget} (op : BaseBinOp)
    (d₁ d₂ : DC X .int) : DC X op.retTy.toCodecTy :=
  DC.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d₁.toHom ρ (1 :: ℓ)) fun a =>
      Flat.bindCPO (d₂.toHom ρ (2 :: ℓ)) fun b => evalBinOpC op a b)
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) fun a =>
      Flat.bindCPO_ωScottContinuous (d₂.eval_ωScottContinuous (2 :: ℓ)) fun b =>
        const_ωScottContinuous (evalBinOpC op a b))

/-- Meta-level lambda abstraction with **call-site Böhm-tree location passing**
(`main.tex` L629–631): `mklam_C v d ρ _ = λx ℓ'. d ρ[v ↦ x] (1 :: ℓ')`. -/
@[expose] public noncomputable def mkLamC {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy}
    (d : DC X t₂) : DC X (.arrow t₁ t₂) :=
  DC.ofFun (fun ρ _ =>
    ContinuousHom.ofFun (fun (x : TC X t₁) (ℓ' : Loc) => d.toHom (ρ.insertTy v t₁ x) (1 :: ℓ'))
      (by
        apply ωScottContinuous.of_monotone_map_ωSup
        refine ⟨fun x₁ x₂ h ℓ' =>
          (d.eval_ωScottContinuous (1 :: ℓ')).monotone
            ((EnvC.insertTy_ωScottContinuous v t₁).monotone
              (show (x₁, ρ) ≤ (x₂, ρ) from ⟨h, le_rfl⟩)), fun c => ?_⟩
        funext ℓ'
        exact ((d.eval_ωScottContinuous (1 :: ℓ')).comp
          ((EnvC.insertTy_ωScottContinuous v t₁).comp
            (pair_ωScottContinuous ωScottContinuous.id (const_ωScottContinuous ρ)))).map_ωSup c))
    (fun _ => by
      apply ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun ρ₁ ρ₂ h x ℓ' =>
        (d.eval_ωScottContinuous (1 :: ℓ')).monotone
          ((EnvC.insertTy_ωScottContinuous v t₁).monotone
            (show (x, ρ₁) ≤ (x, ρ₂) from ⟨le_rfl, h⟩)), fun c => ?_⟩
      apply ContinuousHom.ext; intro x; funext ℓ'
      exact ((d.eval_ωScottContinuous (1 :: ℓ')).comp
        ((EnvC.insertTy_ωScottContinuous v t₁).comp
          (pair_ωScottContinuous (const_ωScottContinuous x) ωScottContinuous.id))).map_ωSup c)

/-- Meta-level application passing call-site location `3 :: ℓ` to the callee. -/
@[expose] public noncomputable def mkAppC {X : StageTarget} {t₁ t₂ : CodecTy}
    (d₁ : DC X (.arrow t₁ t₂)) (d₂ : DC X t₁) : DC X t₂ :=
  DC.ofFun (fun ρ ℓ => (d₁.toHom ρ (1 :: ℓ)) (d₂.toHom ρ (2 :: ℓ)) (3 :: ℓ))
    (fun ℓ => (pi_eval_ωScottContinuous (3 :: ℓ)).comp
      (ContinuousHom.ωScottContinuous_apply
        (d₁.eval_ωScottContinuous (1 :: ℓ)) (d₂.eval_ωScottContinuous (2 :: ℓ))))

/-- Meta-level conditional. -/
@[expose] public noncomputable def mkIfC {X : StageTarget} {t : CodecTy}
    (dc : DC X .bool) (dt de : DC X t) : DC X t :=
  DC.ofFun (fun ρ ℓ =>
    Flat.bindCPO (dc.toHom ρ (1 :: ℓ)) fun b =>
      if b then dt.toHom ρ (2 :: ℓ) else de.toHom ρ (3 :: ℓ))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (dc.eval_ωScottContinuous (1 :: ℓ)) fun b => by
      cases b
      · exact de.eval_ωScottContinuous (3 :: ℓ)
      · exact dt.eval_ωScottContinuous (2 :: ℓ))

/-- Meta-level ordinary let-binding. -/
@[expose] public noncomputable def mkLetC {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy}
    (d₁ : DC X t₁) (d₂ : DC X t₂) : DC X t₂ :=
  DC.ofFun (fun ρ ℓ => d₂.toHom (ρ.insertTy v t₁ (d₁.toHom ρ (1 :: ℓ))) (2 :: ℓ))
    (fun ℓ => (d₂.eval_ωScottContinuous (2 :: ℓ)).comp
      ((EnvC.insertTy_ωScottContinuous v t₁).comp
        (pair_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) ωScottContinuous.id)))

/-! #### Meta-Level Mutually Recursive `mkLetRecC` -/

/-- Recursive pointed ω-CPO for a list of mutually recursive `Codec` bindings. -/
@[reducible, expose] public noncomputable def tupleDomC (X : StageTarget) :
    List (Name × DynDC X) → PointedCPO
  | [] => ⟨BottomUnit.{0}, inferInstance, inferInstance⟩
  | (_, d) :: rest =>
    let dr := tupleDomC X rest
    let _ := dr.cpo
    let _ := dr.bot
    ⟨TC X d.ty × dr.carrier, inferInstance, inferInstance⟩

/-- Product domain of simultaneous values for mutually recursive `Codec` bindings. -/
public abbrev TupleC (X : StageTarget) (bs : List (Name × DynDC X)) : Type :=
  (tupleDomC X bs).carrier

/-- ω-CPO instance on `TupleC X bs`. -/
noncomputable instance instOmegaCompletePartialOrderTupleC (X : StageTarget)
    (bs : List (Name × DynDC X)) : OmegaCompletePartialOrder (TupleC X bs) :=
  (tupleDomC X bs).cpo

/-- Bottom element instance on `TupleC X bs`. -/
noncomputable instance instOrderBotTupleC (X : StageTarget) (bs : List (Name × DynDC X)) :
    OrderBot (TupleC X bs) :=
  (tupleDomC X bs).bot

/-- Extend `EnvC X` simultaneously with all bindings in `bs` and tuple `vs`. -/
@[expose] public noncomputable def extendTupleC {X : StageTarget} :
    (bs : List (Name × DynDC X)) → TupleC X bs → EnvC X → EnvC X
  | [], _, ρ => ρ
  | (x, d) :: rest, (v, vs), ρ => (extendTupleC rest vs ρ).insertTy x d.ty v

@[simp] theorem extendTupleC_nil {X : StageTarget} (u : TupleC X []) (ρ : EnvC X) :
    extendTupleC [] u ρ = ρ := rfl

@[simp] theorem extendTupleC_cons {X : StageTarget} (x : Name) (d : DynDC X)
    (rest : List (Name × DynDC X)) (p : TupleC X ((x, d) :: rest)) (ρ : EnvC X) :
    extendTupleC ((x, d) :: rest) p ρ = (extendTupleC rest p.2 ρ).insertTy x d.ty p.1 := by
  cases p; rfl

private theorem extendTupleC_cont {X : StageTarget} (bs : List (Name × DynDC X)) :
    ωScottContinuous (fun p : TupleC X bs × EnvC X => extendTupleC bs p.1 p.2) := by
  induction bs with
  | nil => exact prod_snd_ωScottContinuous
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    exact (EnvC.insertTy_ωScottContinuous x d.ty).comp
      (pair_ωScottContinuous (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous)
        (ih.comp (pair_ωScottContinuous
          (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous) prod_snd_ωScottContinuous)))

/-- Evaluate every RHS in `bs` inside an already-extended `EnvC X`. -/
@[expose] public noncomputable def evalTupleC {X : StageTarget} :
    (bs : List (Name × DynDC X)) → EnvC X → Loc → ℕ → TupleC X bs
  | [], _, _, _ => BottomUnit.unit
  | (_, d) :: rest, ρ', ℓ, idx => (d.denot.toHom ρ' (idx :: ℓ), evalTupleC rest ρ' ℓ (idx + 1))

@[simp] theorem evalTupleC_nil {X : StageTarget} (ρ' : EnvC X) (ℓ : Loc) (idx : ℕ) :
    evalTupleC [] ρ' ℓ idx = BottomUnit.unit := rfl

@[simp] theorem evalTupleC_cons {X : StageTarget} (x : Name) (d : DynDC X)
    (rest : List (Name × DynDC X)) (ρ' : EnvC X) (ℓ : Loc) (idx : ℕ) :
    evalTupleC ((x, d) :: rest) ρ' ℓ idx =
      (d.denot.toHom ρ' (idx :: ℓ), evalTupleC rest ρ' ℓ (idx + 1)) := rfl

private theorem evalTupleC_cont {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc) :
    ∀ idx : ℕ, ωScottContinuous (fun ρ' : EnvC X => evalTupleC bs ρ' ℓ idx) := by
  induction bs with
  | nil => intro _; exact const_ωScottContinuous BottomUnit.unit
  | cons hd rest ih =>
    intro idx; rcases hd with ⟨_, d⟩
    exact pair_ωScottContinuous (d.denot.eval_ωScottContinuous (idx :: ℓ)) (ih (idx + 1))

/-- One-step mutual-recursion functional for `Codec` `let rec`. -/
@[expose] public noncomputable def letRecStepC {X : StageTarget} (bs : List (Name × DynDC X))
    (ℓ : Loc) (ρ : EnvC X) (vs : TupleC X bs) : TupleC X bs :=
  evalTupleC bs (extendTupleC bs vs ρ) ℓ 1

/-- Evaluation equation for `letRecStepC`. -/
theorem letRecStepC_eq {X : StageTarget} (bs : List (Name × DynDC X))
    (ℓ : Loc) (ρ : EnvC X) (vs : TupleC X bs) :
    letRecStepC bs ℓ ρ vs = evalTupleC bs (extendTupleC bs vs ρ) ℓ 1 := rfl

private theorem letRecStepC_cont_joint {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc) :
    ωScottContinuous (fun p : EnvC X × TupleC X bs => letRecStepC bs ℓ p.1 p.2) :=
  (evalTupleC_cont bs ℓ 1).comp
    ((extendTupleC_cont bs).comp
      (pair_ωScottContinuous prod_snd_ωScottContinuous prod_fst_ωScottContinuous))

/-- `letRecStepC bs ℓ ρ` is ω-Scott-continuous in the recursion tuple `vs`. -/
theorem letRecStepC_ωScottContinuous_vs {X : StageTarget} (bs : List (Name × DynDC X))
    (ℓ : Loc) (ρ : EnvC X) : ωScottContinuous (letRecStepC bs ℓ ρ) :=
  (letRecStepC_cont_joint bs ℓ).comp
    (pair_ωScottContinuous (const_ωScottContinuous ρ) ωScottContinuous.id)

/-- Simultaneous Kleene least fixed point for `Codec` `let rec`. -/
noncomputable def letRecFixC {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc)
    (ρ : EnvC X) : TupleC X bs :=
  kleeneFix (letRecStepC bs ℓ) (letRecStepC_ωScottContinuous_vs bs ℓ) ρ

/-- Fixed-point unfolding equation for `letRecFixC`. -/
theorem letRecFixC_eq {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc) (ρ : EnvC X) :
    letRecStepC bs ℓ ρ (letRecFixC bs ℓ ρ) = letRecFixC bs ℓ ρ :=
  kleeneFix_eq (letRecStepC bs ℓ) (letRecStepC_ωScottContinuous_vs bs ℓ) ρ

/-- Leastness of `letRecFixC` among prefixed points of `letRecStepC`. -/
theorem letRecFixC_le_prefixed {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc)
    (ρ : EnvC X) {vs : TupleC X bs} (hvs : letRecStepC bs ℓ ρ vs ≤ vs) :
    letRecFixC bs ℓ ρ ≤ vs :=
  kleeneFix_le_prefixed (letRecStepC bs ℓ) (letRecStepC_ωScottContinuous_vs bs ℓ) ρ hvs

/-- Any finite Kleene iterate lies below `letRecFixC`. -/
theorem iterate_le_letRecFixC {X : StageTarget} (bs : List (Name × DynDC X)) (ℓ : Loc)
    (ρ : EnvC X) (n : ℕ) : (letRecStepC bs ℓ ρ)^[n] ⊥ ≤ letRecFixC bs ℓ ρ :=
  iterate_le_kleeneFix (letRecStepC bs ℓ) (letRecStepC_ωScottContinuous_vs bs ℓ) ρ n

/-- Meta-level mutually recursive let-binding `mkLetRecC`. -/
noncomputable def mkLetRecC {X : StageTarget} (bs : List (Name × DynDC X)) {t : CodecTy}
    (body : DC X t) : DC X t :=
  DC.ofFun (fun ρ ℓ => body.toHom (extendTupleC bs (letRecFixC bs ℓ ρ) ρ) (0 :: ℓ))
    (fun ℓ =>
      have hfix : ωScottContinuous (letRecFixC bs ℓ) :=
        kleeneFix_ωScottContinuous (letRecStepC bs ℓ)
          (letRecStepC_cont_joint bs ℓ) (letRecStepC_ωScottContinuous_vs bs ℓ)
      (body.eval_ωScottContinuous (0 :: ℓ)).comp
        ((extendTupleC_cont bs).comp (pair_ωScottContinuous hfix ωScottContinuous.id)))

/-! #### Code-Generation Combinators and `genlet` / `genletrec` -/

/-- Code integer combinator `cint e` (`main.tex` L761–762). -/
@[expose] public noncomputable def mkCIntC {X : StageTarget} (d : DC X .int) :
    DC X (.code .int) :=
  DC.ofFun (fun ρ ℓ => Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun n => Lifted.up (X.mkInt n, DMap.empty))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Code boolean combinator `cbool e`. -/
@[expose] public noncomputable def mkCBoolC {X : StageTarget} (d : DC X .bool) :
    DC X (.code .bool) :=
  DC.ofFun (fun ρ ℓ =>
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun b => Lifted.up (X.mkBool b, DMap.empty))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Code unary combinator `csucc e`. -/
@[expose] public noncomputable def mkCUnOpC {X : StageTarget} (op : BaseUnOp)
    (d : DC X (.code .int)) : DC X (.code .int) :=
  DC.ofFun (fun ρ ℓ => Lifted.bind (d.toHom ρ (1 :: ℓ)) fun p => Lifted.up (X.mkUnOp op p.1, p.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.mkUnOp_cont op).comp (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
          (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))

/-- Code binary combinator `e₁ +% e₂`, etc., merging virtual bindings (§3.1, L770–775). -/
@[expose] public noncomputable def mkCBinOpC {X : StageTarget} (op : BaseBinOp)
    (d₁ d₂ : DC X (.code .int)) : DC X (.code op.retTy) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind (d₁.toHom ρ (1 :: ℓ)) fun p₁ =>
      Lifted.bind (d₂.toHom ρ (2 :: ℓ)) fun p₂ =>
        Lifted.up (X.mkBinOp op p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.bind_ωScottContinuous
        ((d₂.eval_ωScottContinuous (2 :: ℓ)).comp prod_fst_ωScottContinuous)
        (Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous
            ((X.mkBinOp_cont op).comp
              (pair_ωScottContinuous
                (prod_fst_ωScottContinuous.comp
                  (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
            (VMap.merge_ωScottContinuous.comp
              (pair_ωScottContinuous
                (prod_snd_ωScottContinuous.comp
                  (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))))

/-- Code lambda combinator `fnC x. body` (§3.1, L764–768). -/
@[expose] public noncomputable def mkCLamC {X : StageTarget} (x : Name) (t₁ : BaseTy)
    {t₂ : BaseTy} (body : DC X (.code t₂)) : DC X (.code (.arrow t₁ t₂)) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind
      (body.toHom (ρ.insertTy x (.code t₁) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty))) (1 :: ℓ))
      fun p => Lifted.up (X.mkLam (.loc ℓ) p.1, p.2))
    (fun ℓ => Lifted.bind_ωScottContinuous
      ((body.eval_ωScottContinuous (1 :: ℓ)).comp
        ((EnvC.insertTy_ωScottContinuous x (.code t₁)).comp
          (pair_ωScottContinuous (const_ωScottContinuous _) ωScottContinuous.id)))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.mkLam_cont (.loc ℓ) t₁ t₂).comp
            (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
          (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))

/-- Code application combinator `e₁ @ e₂` (§3.1, L770–775). -/
@[expose] public noncomputable def mkCAppC {X : StageTarget} {t₁ t₂ : BaseTy}
    (d₁ : DC X (.code (.arrow t₁ t₂))) (d₂ : DC X (.code t₁)) : DC X (.code t₂) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind (d₁.toHom ρ (1 :: ℓ)) fun p₁ =>
      Lifted.bind (d₂.toHom ρ (2 :: ℓ)) fun p₂ =>
        Lifted.up (X.mkApp p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.bind_ωScottContinuous
        ((d₂.eval_ωScottContinuous (2 :: ℓ)).comp prod_fst_ωScottContinuous)
        (Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous
            ((X.mkApp_cont t₁ t₂).comp
              (pair_ωScottContinuous
                (prod_fst_ωScottContinuous.comp
                  (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
            (VMap.merge_ωScottContinuous.comp
              (pair_ωScottContinuous
                (prod_snd_ωScottContinuous.comp
                  (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))))

/-- Code conditional combinator `cif c t e`, merging virtual bindings from all branches. -/
@[expose] public noncomputable def mkCIfC {X : StageTarget} {t : BaseTy}
    (dc : DC X (.code .bool)) (dt de : DC X (.code t)) : DC X (.code t) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind (dc.toHom ρ (1 :: ℓ)) fun pc =>
      Lifted.bind (dt.toHom ρ (2 :: ℓ)) fun pt =>
        Lifted.bind (de.toHom ρ (3 :: ℓ)) fun pe =>
          Lifted.up (X.mkIf pc.1 pt.1 pe.1, VMap.merge (VMap.merge pc.2 pt.2) pe.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (dc.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.bind_ωScottContinuous
        ((dt.eval_ωScottContinuous (2 :: ℓ)).comp prod_fst_ωScottContinuous)
        (Lifted.bind_ωScottContinuous
          ((de.eval_ωScottContinuous (3 :: ℓ)).comp
            (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous))
          (Lifted.up_ωScottContinuous.comp
            (pair_ωScottContinuous
              ((X.mkIf_cont t).comp
                (pair_ωScottContinuous
                  (prod_fst_ωScottContinuous.comp
                    (prod_snd_ωScottContinuous.comp
                      (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous)))
                  (pair_ωScottContinuous
                    (prod_fst_ωScottContinuous.comp
                      (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                    (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))))
              (VMap.merge_ωScottContinuous.comp
                (pair_ωScottContinuous
                  (VMap.merge_ωScottContinuous.comp
                    (pair_ωScottContinuous
                      (prod_snd_ωScottContinuous.comp
                        (prod_snd_ωScottContinuous.comp
                          (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous)))
                      (prod_snd_ωScottContinuous.comp
                        (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))))
                  (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))))))

/-- Local code let combinator `clet e₁ e₂` (`main.tex` L620–622, with virtual-binding merge). -/
@[expose] public noncomputable def mkCLetC {X : StageTarget} {t₁ t₂ : BaseTy}
    (d₁ : DC X (.code t₁)) (d₂ : DC X (.arrow (.code t₁) (.code t₂))) : DC X (.code t₂) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind (d₁.toHom ρ (1 :: ℓ)) fun p₁ =>
      Lifted.bind ((d₂.toHom ρ (2 :: ℓ)) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty)) (3 :: ℓ))
        fun p₂ => Lifted.up (X.mkLet (.loc ℓ) p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))
    (fun ℓ =>
      have harg : ωScottContinuous (fun ρ : EnvC X =>
          (d₂.toHom ρ (2 :: ℓ)) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty)) (3 :: ℓ)) :=
        (pi_eval_ωScottContinuous (3 :: ℓ)).comp
          (ContinuousHom.ωScottContinuous_apply (d₂.eval_ωScottContinuous (2 :: ℓ))
            (const_ωScottContinuous _))
      Lifted.bind_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ))
        (Lifted.bind_ωScottContinuous (harg.comp prod_fst_ωScottContinuous)
          (Lifted.up_ωScottContinuous.comp
            (pair_ωScottContinuous
              ((X.mkLet_cont (.loc ℓ) t₁ t₂).comp
                (pair_ωScottContinuous
                  (prod_fst_ωScottContinuous.comp
                    (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                  (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
              (VMap.merge_ωScottContinuous.comp
                (pair_ωScottContinuous
                  (prod_snd_ωScottContinuous.comp
                    (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                  (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))))

/-- Non-recursive let-insertion locus `let locus l in body` (§3.1, L835–840). -/
@[expose] public noncomputable def mkLetLocusC {X : StageTarget} {t : BaseTy}
    (bodyAt : Loc → DC X (.code t)) : DC X (.code t) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind ((bodyAt ℓ).toHom ρ (1 :: ℓ)) fun p =>
      Lifted.up (X.bindTable (VMap.lookupOrEmpty p.2 ℓ) p.1, p.2.erase ℓ))
    (fun ℓ => Lifted.bind_ωScottContinuous ((bodyAt ℓ).eval_ωScottContinuous (1 :: ℓ))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.bindTable_cont t).comp
            (pair_ωScottContinuous
              ((VMap.lookupOrEmpty_ωScottContinuous ℓ).comp
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))
              (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
          ((DMap.erase_ωScottContinuous ℓ).comp
            (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))

/-- Non-recursive let-insertion `genlet l e_m e` (§3.1, L791–797). -/
@[expose] public noncomputable def mkGenLetC {X : StageTarget} {t : BaseTy}
    (locOpt : Option Loc) (keyD : DC X .int) (rhsD : DC X (.code t)) : DC X (.code t) :=
  DC.ofFun (fun ρ ℓ =>
    Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) fun k =>
      Lifted.bind (rhsD.toHom ρ (2 :: ℓ)) fun p =>
        match locOpt with
        | some loc =>
          Lifted.up (X.mkVar (.loc ℓ) t,
            p.2.insert loc
              (VTable.addb k (.loc ℓ) (.inl (X.toDyn p.1)) (VMap.lookupOrEmpty p.2 loc)))
        | none => Lifted.bot)
    (fun ℓ => Flat.bindCPO_ωScottContinuous (keyD.eval_ωScottContinuous (1 :: ℓ)) fun k =>
      Lifted.bind_ωScottContinuous (rhsD.eval_ωScottContinuous (2 :: ℓ)) (by
        cases locOpt with
        | none => exact const_ωScottContinuous Lifted.bot
        | some loc =>
          have htbl : ωScottContinuous (fun q : EnvC X × (X.CodeVal t × VMapX X) =>
              VTable.addb k (.loc ℓ) (.inl (X.toDyn q.2.1)) (VMap.lookupOrEmpty q.2.2 loc)) :=
            (addb_inl_ωScottContinuous k (.loc ℓ)).comp
              (pair_ωScottContinuous
                ((X.toDyn_cont t).comp (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
                ((VMap.lookupOrEmpty_ωScottContinuous loc).comp
                  (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))
          exact Lifted.up_ωScottContinuous.comp
            (pair_ωScottContinuous (const_ωScottContinuous (X.mkVar (.loc ℓ) t))
              ((DMap.insert_ωScottContinuous loc).comp
                (pair_ωScottContinuous htbl
                  (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))))

/-- Recursive let-insertion locus `let rec locus l in body` (§3.2, L1137–1144). -/
@[expose] public noncomputable def mkLetRecLocusC {X : StageTarget} {t : BaseTy}
    (bodyAt : Loc → DC X (.code t)) : DC X (.code t) :=
  DC.ofFun (fun ρ ℓ =>
    Lifted.bind ((bodyAt ℓ).toHom ρ (1 :: ℓ)) fun p =>
      Lifted.bind (canon p.2 ℓ) fun ν' =>
        Lifted.up (X.bindRecTable (VMap.lookupOrEmpty ν' ℓ) p.1, ν'.erase ℓ))
    (fun ℓ => Lifted.bind_ωScottContinuous ((bodyAt ℓ).eval_ωScottContinuous (1 :: ℓ))
      (Lifted.bind_ωScottContinuous
        ((canon_ωScottContinuous ℓ).comp
          (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))
        (Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous
            ((X.bindRecTable_cont t).comp
              (pair_ωScottContinuous
                ((VMap.lookupOrEmpty_ωScottContinuous ℓ).comp prod_snd_ωScottContinuous)
                (prod_fst_ωScottContinuous.comp
                  (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))))
            ((DMap.erase_ωScottContinuous ℓ).comp prod_snd_ωScottContinuous)))))

/-- Recursive let-insertion `genletrec l e_m e` (§3.2, L1073–1084): lazy in `rhs` via
`Sum.inr (DynCodeVal.fold ...)`, enabling productive mutual recursion. -/
@[expose] public noncomputable def mkGenLetRecC {X : StageTarget} {t : BaseTy}
    (locOpt : Option Loc) (keyD : DC X .int) (rhsD : DC X (.code t)) : DC X (.code t) :=
  DC.ofFun (fun ρ ℓ =>
    Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) fun k =>
      match locOpt with
      | some loc =>
        let rhsDyn : Lifted (X.DynCode × VMapX X) :=
          Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ))
        Lifted.up (X.mkVar (.loc ℓ) t,
          VMap.singleton loc (VTable.addb k (.loc ℓ) (.inr (DynCodeVal.fold rhsDyn)) VTable.empty))
      | none => Lifted.bot)
    (fun ℓ => Flat.bindCPO_ωScottContinuous (keyD.eval_ωScottContinuous (1 :: ℓ)) fun k => by
      cases locOpt with
      | none => exact const_ωScottContinuous Lifted.bot
      | some loc =>
        have hrhs : ωScottContinuous (fun ρ : EnvC X =>
            DynCodeVal.fold
              (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))) :=
          DynCodeVal.fold_ωScottContinuous.comp
            ((Lifted.map_ωScottContinuous
              (pair_ωScottContinuous ((X.toDyn_cont t).comp prod_fst_ωScottContinuous)
                prod_snd_ωScottContinuous)).comp
              (rhsD.eval_ωScottContinuous (2 :: ℓ)))
        have htbl : ωScottContinuous (fun ρ : EnvC X =>
            VTable.addb k (.loc ℓ) (.inr (DynCodeVal.fold
              (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))))
              VTable.empty) :=
          (addb_inr_ωScottContinuous (D := X.DynCode) k (.loc ℓ)).comp
            (pair_ωScottContinuous hrhs (const_ωScottContinuous VTable.empty))
        exact Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous (const_ωScottContinuous (X.mkVar (.loc ℓ) t))
            ((DMap.insert_ωScottContinuous loc).comp
              (pair_ωScottContinuous htbl (const_ωScottContinuous DMap.empty)))))

/-! ### Compositional Evaluator `evalCodec` and Top-Level Meanings `M_R^R`, `M_R^S` -/

mutual
/-- Compositional parametric `Codec` denotation `E_R^X[e]` at lexical locus environment `σ`. -/
@[expose] public noncomputable def evalCodec (X : StageTarget) :
    {t : CodecTy} → TypedCodec t → LocusEnv → DC X t
  | _, .var x t, _ => mkVarC x t
  | _, .intLit n, _ => mkIntC n
  | _, .boolLit b, _ => mkBoolC b
  | _, .unOp op e, σ => mkUnOpC op (evalCodec X e σ)
  | _, .binOp op e₁ e₂, σ => mkBinOpC op (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .lam x _ body, σ => mkLamC x (evalCodec X body σ)
  | _, .app e₁ e₂, σ => mkAppC (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .ite c e₁ e₂, σ => mkIfC (evalCodec X c σ) (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .letIn x e₁ e₂, σ => mkLetC x (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .letRec binds body, σ => mkLetRecC (evalCodecBinds X binds σ) (evalCodec X body σ)
  | _, .cint e, σ => mkCIntC (evalCodec X e σ)
  | _, .cbool e, σ => mkCBoolC (evalCodec X e σ)
  | _, .cUnOp op e, σ => mkCUnOpC op (evalCodec X e σ)
  | _, .cBinOp op e₁ e₂, σ => mkCBinOpC op (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .clam x t₁ body, σ => mkCLamC x t₁ (evalCodec X body σ)
  | _, .capp e₁ e₂, σ => mkCAppC (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .cif c e₁ e₂, σ => mkCIfC (evalCodec X c σ) (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .clet e₁ e₂, σ => mkCLetC (evalCodec X e₁ σ) (evalCodec X e₂ σ)
  | _, .letLocus l body, σ => mkLetLocusC (fun ℓ => evalCodec X body (σ.insert l ℓ))
  | _, .genlet l keyE rhsE, σ => mkGenLetC (σ.lookup l) (evalCodec X keyE σ) (evalCodec X rhsE σ)
  | _, .letRecLocus l body, σ => mkLetRecLocusC (fun ℓ => evalCodec X body (σ.insert l ℓ))
  | _, .genletrec l keyE rhsE, σ =>
      mkGenLetRecC (σ.lookup l) (evalCodec X keyE σ) (evalCodec X rhsE σ)

/-- Compositional parametric `Codec` denotation of mutually recursive `TypedCodecBinds`. -/
@[expose] public noncomputable def evalCodecBinds (X : StageTarget) :
    TypedCodecBinds → LocusEnv → List (Name × DynDC X)
  | .nil, _ => []
  | .cons x (ty := ty) rhs rest, σ => (x, ⟨ty, evalCodec X rhs σ⟩) :: evalCodecBinds X rest σ
end

@[simp] theorem evalCodec_var (X : StageTarget) (x : Name) (t : CodecTy) (σ : LocusEnv) :
    evalCodec X (.var x t) σ = mkVarC x t := rfl
@[simp] theorem evalCodec_intLit (X : StageTarget) (n : ℤ) (σ : LocusEnv) :
    evalCodec X (.intLit n) σ = mkIntC n := rfl
@[simp] theorem evalCodec_boolLit (X : StageTarget) (b : Bool) (σ : LocusEnv) :
    evalCodec X (.boolLit b) σ = mkBoolC b := rfl
@[simp] theorem evalCodec_unOp (X : StageTarget) (op : BaseUnOp) (e : TypedCodec .int)
    (σ : LocusEnv) : evalCodec X (.unOp op e) σ = mkUnOpC op (evalCodec X e σ) := rfl
@[simp] theorem evalCodec_binOp (X : StageTarget) (op : BaseBinOp) (e₁ e₂ : TypedCodec .int)
    (σ : LocusEnv) :
    evalCodec X (.binOp op e₁ e₂) σ = mkBinOpC op (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_lam (X : StageTarget) (x : Name) (t₁ : CodecTy) {t₂ : CodecTy}
    (body : TypedCodec t₂) (σ : LocusEnv) :
    evalCodec X (.lam x t₁ body) σ = mkLamC x (evalCodec X body σ) := rfl
@[simp] theorem evalCodec_app (X : StageTarget) {t₁ t₂ : CodecTy}
    (e₁ : TypedCodec (.arrow t₁ t₂)) (e₂ : TypedCodec t₁) (σ : LocusEnv) :
    evalCodec X (.app e₁ e₂) σ = mkAppC (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_ite (X : StageTarget) {t : CodecTy} (c : TypedCodec .bool)
    (e₁ e₂ : TypedCodec t) (σ : LocusEnv) :
    evalCodec X (.ite c e₁ e₂) σ =
      mkIfC (evalCodec X c σ) (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_letIn (X : StageTarget) (x : Name) {t₁ t₂ : CodecTy}
    (e₁ : TypedCodec t₁) (e₂ : TypedCodec t₂) (σ : LocusEnv) :
    evalCodec X (.letIn x e₁ e₂) σ = mkLetC x (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_letRec (X : StageTarget) {t : CodecTy} (binds : TypedCodecBinds)
    (body : TypedCodec t) (σ : LocusEnv) :
    evalCodec X (.letRec binds body) σ =
      mkLetRecC (evalCodecBinds X binds σ) (evalCodec X body σ) := rfl
@[simp] theorem evalCodec_cint (X : StageTarget) (e : TypedCodec .int) (σ : LocusEnv) :
    evalCodec X (.cint e) σ = mkCIntC (evalCodec X e σ) := rfl
@[simp] theorem evalCodec_cbool (X : StageTarget) (e : TypedCodec .bool) (σ : LocusEnv) :
    evalCodec X (.cbool e) σ = mkCBoolC (evalCodec X e σ) := rfl
@[simp] theorem evalCodec_cUnOp (X : StageTarget) (op : BaseUnOp) (e : TypedCodec (.code .int))
    (σ : LocusEnv) : evalCodec X (.cUnOp op e) σ = mkCUnOpC op (evalCodec X e σ) := rfl
@[simp] theorem evalCodec_cBinOp (X : StageTarget) (op : BaseBinOp)
    (e₁ e₂ : TypedCodec (.code .int)) (σ : LocusEnv) :
    evalCodec X (.cBinOp op e₁ e₂) σ = mkCBinOpC op (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_clam (X : StageTarget) (x : Name) (t₁ : BaseTy) {t₂ : BaseTy}
    (body : TypedCodec (.code t₂)) (σ : LocusEnv) :
    evalCodec X (.clam x t₁ body) σ = mkCLamC x t₁ (evalCodec X body σ) := rfl
@[simp] theorem evalCodec_capp (X : StageTarget) {t₁ t₂ : BaseTy}
    (e₁ : TypedCodec (.code (.arrow t₁ t₂))) (e₂ : TypedCodec (.code t₁)) (σ : LocusEnv) :
    evalCodec X (.capp e₁ e₂) σ = mkCAppC (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_cif (X : StageTarget) {t : BaseTy} (c : TypedCodec (.code .bool))
    (e₁ e₂ : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodec X (.cif c e₁ e₂) σ =
      mkCIfC (evalCodec X c σ) (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_clet (X : StageTarget) {t₁ t₂ : BaseTy} (e₁ : TypedCodec (.code t₁))
    (e₂ : TypedCodec (.arrow (.code t₁) (.code t₂))) (σ : LocusEnv) :
    evalCodec X (.clet e₁ e₂) σ = mkCLetC (evalCodec X e₁ σ) (evalCodec X e₂ σ) := rfl
@[simp] theorem evalCodec_letLocus (X : StageTarget) {t : BaseTy} (l : Name)
    (body : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodec X (.letLocus l body) σ =
      mkLetLocusC (fun ℓ => evalCodec X body (σ.insert l ℓ)) := rfl
@[simp] theorem evalCodec_genlet (X : StageTarget) {t : BaseTy} (l : Name)
    (keyE : TypedCodec .int) (rhsE : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodec X (.genlet l keyE rhsE) σ =
      mkGenLetC (σ.lookup l) (evalCodec X keyE σ) (evalCodec X rhsE σ) := rfl
@[simp] theorem evalCodec_letRecLocus (X : StageTarget) {t : BaseTy} (l : Name)
    (body : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodec X (.letRecLocus l body) σ =
      mkLetRecLocusC (fun ℓ => evalCodec X body (σ.insert l ℓ)) := rfl
@[simp] theorem evalCodec_genletrec (X : StageTarget) {t : BaseTy} (l : Name)
    (keyE : TypedCodec .int) (rhsE : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodec X (.genletrec l keyE rhsE) σ =
      mkGenLetRecC (σ.lookup l) (evalCodec X keyE σ) (evalCodec X rhsE σ) := rfl
@[simp] theorem evalCodecBinds_nil (X : StageTarget) (σ : LocusEnv) :
    evalCodecBinds X .nil σ = [] := rfl
@[simp] theorem evalCodecBinds_cons (X : StageTarget) (x : Name) {ty : CodecTy}
    (rhs : TypedCodec ty) (rest : TypedCodecBinds) (σ : LocusEnv) :
    evalCodecBinds X (.cons x rhs rest) σ =
      (x, ⟨ty, evalCodec X rhs σ⟩) :: evalCodecBinds X rest σ := rfl

/-- Top-level `Codec` meaning `E_R^X[e] ∅ ∅ []`. -/
@[expose] public noncomputable def meaningCodec (X : StageTarget) {t : CodecTy}
    (e : TypedCodec t) : TC X t :=
  (evalCodec X e DMap.empty).toHom DMap.empty []

/-- Evaluation equation for `meaningCodec`. -/
theorem meaningCodec_eq (X : StageTarget) {t : CodecTy} (e : TypedCodec t) :
    meaningCodec X e = (evalCodec X e DMap.empty).toHom DMap.empty [] := rfl

/-- Top-level two-stage `R`-meaning `M_R^R[e]`: runs the generator under `X = R` and evaluates
the resulting generated `Base` code at empty runtime environment and root location `[]`
(`main.tex` L633–639, L704). -/
@[expose] public noncomputable def meaningCodecR {t : BaseTy}
    (e : TypedCodec (.code t)) : TR t :=
  match meaningCodec targetR e with
  | .bot => ⊥
  | .up (d, _) => d.toHom DMap.empty []

/-- Evaluation equation for `meaningCodecR`. -/
theorem meaningCodecR_eq {t : BaseTy} (e : TypedCodec (.code t)) :
    meaningCodecR e =
      match meaningCodec targetR e with
      | .bot => ⊥
      | .up (d, _) => d.toHom DMap.empty [] := rfl

/-- Evaluate `meaningCodecR` when `meaningCodec targetR e` terminates with `Lifted.up (d, ν)`. -/
theorem meaningCodecR_of_up {t : BaseTy} {e : TypedCodec (.code t)} {d : DR t} {ν : VMapX targetR}
    (h : meaningCodec targetR e = Lifted.up (d, ν)) :
    meaningCodecR e = d.toHom DMap.empty [] := by
  simp [meaningCodecR, h]

/-- Top-level two-stage AST `S`-meaning `M_R^S[e]`: runs the generator under `X = S` and extracts
the generated `BaseExpr` AST (`main.tex` L641–652, L705–710, L1040–1045). -/
@[expose] public noncomputable def meaningCodecS {t : BaseTy}
    (e : TypedCodec (.code t)) : Flat BaseExpr :=
  match meaningCodec targetS e with
  | .bot => ⊥
  | .up (d, _) => d DMap.empty []

/-- Evaluation equation for `meaningCodecS`. -/
theorem meaningCodecS_eq {t : BaseTy} (e : TypedCodec (.code t)) :
    meaningCodecS e =
      match meaningCodec targetS e with
      | .bot => ⊥
      | .up (d, _) => d DMap.empty [] := rfl

/-- Evaluate `meaningCodecS` when `meaningCodec targetS e` terminates with `Lifted.up (d, ν)`. -/
theorem meaningCodecS_of_up {t : BaseTy} {e : TypedCodec (.code t)} {d : DS} {ν : VMapX targetS}
    (h : meaningCodec targetS e = Lifted.up (d, ν)) :
    meaningCodecS e = d DMap.empty [] := by
  simp [meaningCodecS, h]

/-- Top-level Fig. 3(d) string `S`-meaning `M_R^{S,str}[e]`. -/
@[expose] public noncomputable def meaningCodecStr {t : BaseTy}
    (e : TypedCodec (.code t)) : Flat String :=
  flatPretty (meaningCodecS e)

/-- Evaluation equation for `meaningCodecStr`. -/
theorem meaningCodecStr_eq {t : BaseTy} (e : TypedCodec (.code t)) :
    meaningCodecStr e = flatPretty (meaningCodecS e) := rfl

/-! ### Clean Evaluation Equations for `mk*C` Combinators -/

/-- Evaluation equation for `mkVarC`. -/
theorem mkVarC_apply {X : StageTarget} (x : Name) (t : CodecTy) (ρ : EnvC X) (ℓ : Loc) :
    (mkVarC (X := X) x t).toHom ρ ℓ = ρ.lookupTy x t := rfl

/-- Evaluation equation for `mkIntC`. -/
theorem mkIntC_apply {X : StageTarget} (n : ℤ) (ρ : EnvC X) (ℓ : Loc) :
    (mkIntC (X := X) n).toHom ρ ℓ = Flat.val n := rfl

/-- Evaluation equation for `mkBoolC`. -/
theorem mkBoolC_apply {X : StageTarget} (b : Bool) (ρ : EnvC X) (ℓ : Loc) :
    (mkBoolC (X := X) b).toHom ρ ℓ = Flat.val b := rfl

/-- Evaluation equation for `mkUnOpC`. -/
theorem mkUnOpC_apply {X : StageTarget} (op : BaseUnOp) (d : DC X .int) (ρ : EnvC X) (ℓ : Loc) :
    (mkUnOpC op d).toHom ρ ℓ =
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) (fun a => match op with | .succ => Flat.val (a + 1)) := rfl

/-- Evaluation equation for `mkBinOpC`. -/
theorem mkBinOpC_apply {X : StageTarget} (op : BaseBinOp) (d₁ d₂ : DC X .int)
    (ρ : EnvC X) (ℓ : Loc) :
    (mkBinOpC op d₁ d₂).toHom ρ ℓ =
      Flat.bindCPO (d₁.toHom ρ (1 :: ℓ))
        (fun a => Flat.bindCPO (d₂.toHom ρ (2 :: ℓ)) (fun b => evalBinOpC op a b)) := rfl

/-- Evaluation equation for `mkLamC` (call-site location `ℓ'`). -/
theorem mkLamC_apply {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy} (d : DC X t₂)
    (ρ : EnvC X) (ℓ : Loc) (x : TC X t₁) (ℓ' : Loc) :
    (mkLamC v d).toHom ρ ℓ x ℓ' = d.toHom (ρ.insertTy v t₁ x) (1 :: ℓ') := rfl

/-- Evaluation equation for `mkAppC`. -/
theorem mkAppC_apply {X : StageTarget} {t₁ t₂ : CodecTy} (d₁ : DC X (.arrow t₁ t₂))
    (d₂ : DC X t₁) (ρ : EnvC X) (ℓ : Loc) :
    (mkAppC d₁ d₂).toHom ρ ℓ = (d₁.toHom ρ (1 :: ℓ)) (d₂.toHom ρ (2 :: ℓ)) (3 :: ℓ) := rfl

/-- Evaluation equation for `mkIfC`. -/
theorem mkIfC_apply {X : StageTarget} {t : CodecTy} (dc : DC X .bool) (dt de : DC X t)
    (ρ : EnvC X) (ℓ : Loc) :
    (mkIfC dc dt de).toHom ρ ℓ =
      Flat.bindCPO (dc.toHom ρ (1 :: ℓ))
        (fun b => if b then dt.toHom ρ (2 :: ℓ) else de.toHom ρ (3 :: ℓ)) := rfl

/-- Evaluation equation for `mkLetC`. -/
theorem mkLetC_apply {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy} (d₁ : DC X t₁)
    (d₂ : DC X t₂) (ρ : EnvC X) (ℓ : Loc) :
    (mkLetC v d₁ d₂).toHom ρ ℓ = d₂.toHom (ρ.insertTy v t₁ (d₁.toHom ρ (1 :: ℓ))) (2 :: ℓ) := rfl

/-- Evaluation equation for `mkLetRecC`. -/
theorem mkLetRecC_apply {X : StageTarget} (bs : List (Name × DynDC X)) {t : CodecTy}
    (body : DC X t) (ρ : EnvC X) (ℓ : Loc) :
    (mkLetRecC bs body).toHom ρ ℓ =
      body.toHom (extendTupleC bs (letRecFixC bs ℓ ρ) ρ) (0 :: ℓ) := by
  unfold mkLetRecC; rfl

/-- Evaluation equation for `mkCIntC`. -/
theorem mkCIntC_apply {X : StageTarget} (d : DC X .int) (ρ : EnvC X) (ℓ : Loc) :
    (mkCIntC d).toHom ρ ℓ =
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) (fun n => Lifted.up (X.mkInt n, DMap.empty)) := rfl

/-- Evaluation equation for `mkCBoolC`. -/
theorem mkCBoolC_apply {X : StageTarget} (d : DC X .bool) (ρ : EnvC X) (ℓ : Loc) :
    (mkCBoolC d).toHom ρ ℓ =
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) (fun b => Lifted.up (X.mkBool b, DMap.empty)) := rfl

/-- Evaluation equation for `mkCUnOpC`. -/
theorem mkCUnOpC_apply {X : StageTarget} (op : BaseUnOp) (d : DC X (.code .int))
    (ρ : EnvC X) (ℓ : Loc) :
    (mkCUnOpC op d).toHom ρ ℓ =
      Lifted.bind (d.toHom ρ (1 :: ℓ)) (fun p => Lifted.up (X.mkUnOp op p.1, p.2)) := rfl

/-- Evaluation equation for `mkCBinOpC`. -/
theorem mkCBinOpC_apply {X : StageTarget} (op : BaseBinOp) (d₁ d₂ : DC X (.code .int))
    (ρ : EnvC X) (ℓ : Loc) :
    (mkCBinOpC op d₁ d₂).toHom ρ ℓ =
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) (fun p₁ =>
        Lifted.bind (d₂.toHom ρ (2 :: ℓ)) (fun p₂ =>
          Lifted.up (X.mkBinOp op p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))) := rfl

/-- Evaluation equation for `mkCLamC`. -/
theorem mkCLamC_apply {X : StageTarget} (x : Name) (t₁ : BaseTy) {t₂ : BaseTy}
    (body : DC X (.code t₂)) (ρ : EnvC X) (ℓ : Loc) :
    (mkCLamC x t₁ body).toHom ρ ℓ =
      Lifted.bind
        (body.toHom
          (ρ.insertTy x (.code t₁) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty))) (1 :: ℓ))
        (fun p => Lifted.up (X.mkLam (.loc ℓ) p.1, p.2)) := rfl

/-- Evaluation equation for `mkCAppC`. -/
theorem mkCAppC_apply {X : StageTarget} {t₁ t₂ : BaseTy} (d₁ : DC X (.code (.arrow t₁ t₂)))
    (d₂ : DC X (.code t₁)) (ρ : EnvC X) (ℓ : Loc) :
    (mkCAppC d₁ d₂).toHom ρ ℓ =
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) (fun p₁ =>
        Lifted.bind (d₂.toHom ρ (2 :: ℓ)) (fun p₂ =>
          Lifted.up (X.mkApp p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))) := rfl

/-- Evaluation equation for `mkCIfC`. -/
theorem mkCIfC_apply {X : StageTarget} {t : BaseTy} (dc : DC X (.code .bool))
    (dt de : DC X (.code t)) (ρ : EnvC X) (ℓ : Loc) :
    (mkCIfC dc dt de).toHom ρ ℓ =
      Lifted.bind (dc.toHom ρ (1 :: ℓ)) (fun pc =>
        Lifted.bind (dt.toHom ρ (2 :: ℓ)) (fun pt =>
          Lifted.bind (de.toHom ρ (3 :: ℓ)) (fun pe =>
            Lifted.up (X.mkIf pc.1 pt.1 pe.1, VMap.merge (VMap.merge pc.2 pt.2) pe.2)))) := rfl

/-- Evaluation equation for `mkCLetC`. -/
theorem mkCLetC_apply {X : StageTarget} {t₁ t₂ : BaseTy} (d₁ : DC X (.code t₁))
    (d₂ : DC X (.arrow (.code t₁) (.code t₂))) (ρ : EnvC X) (ℓ : Loc) :
    (mkCLetC d₁ d₂).toHom ρ ℓ =
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) (fun p₁ =>
        Lifted.bind ((d₂.toHom ρ (2 :: ℓ)) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty)) (3 :: ℓ))
          (fun p₂ => Lifted.up (X.mkLet (.loc ℓ) p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))) := rfl

/-- Evaluation equation for `mkLetLocusC`. -/
theorem mkLetLocusC_apply {X : StageTarget} {t : BaseTy} (bodyAt : Loc → DC X (.code t))
    (ρ : EnvC X) (ℓ : Loc) :
    (mkLetLocusC bodyAt).toHom ρ ℓ =
      Lifted.bind ((bodyAt ℓ).toHom ρ (1 :: ℓ)) (fun p =>
        Lifted.up (X.bindTable (VMap.lookupOrEmpty p.2 ℓ) p.1, p.2.erase ℓ)) := rfl

/-- Evaluation equation for `mkGenLetC`. -/
theorem mkGenLetC_apply {X : StageTarget} {t : BaseTy} (locOpt : Option Loc)
    (keyD : DC X .int) (rhsD : DC X (.code t)) (ρ : EnvC X) (ℓ : Loc) :
    (mkGenLetC locOpt keyD rhsD).toHom ρ ℓ =
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) (fun k =>
        Lifted.bind (rhsD.toHom ρ (2 :: ℓ)) (fun p =>
          match locOpt with
          | some loc =>
            Lifted.up (X.mkVar (.loc ℓ) t,
              p.2.insert loc
                (VTable.addb k (.loc ℓ) (.inl (X.toDyn p.1)) (VMap.lookupOrEmpty p.2 loc)))
          | none => Lifted.bot)) := rfl

/-- Evaluation equation for `mkLetRecLocusC`. -/
theorem mkLetRecLocusC_apply {X : StageTarget} {t : BaseTy} (bodyAt : Loc → DC X (.code t))
    (ρ : EnvC X) (ℓ : Loc) :
    (mkLetRecLocusC bodyAt).toHom ρ ℓ =
      Lifted.bind ((bodyAt ℓ).toHom ρ (1 :: ℓ)) (fun p =>
        Lifted.bind (canon p.2 ℓ) (fun ν' =>
          Lifted.up (X.bindRecTable (VMap.lookupOrEmpty ν' ℓ) p.1, ν'.erase ℓ))) := rfl

/-- Evaluation equation for `mkGenLetRecC`. -/
theorem mkGenLetRecC_apply {X : StageTarget} {t : BaseTy} (locOpt : Option Loc)
    (keyD : DC X .int) (rhsD : DC X (.code t)) (ρ : EnvC X) (ℓ : Loc) :
    (mkGenLetRecC locOpt keyD rhsD).toHom ρ ℓ =
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) (fun k =>
        match locOpt with
        | some loc =>
          let rhsDyn : Lifted (X.DynCode × VMapX X) :=
            Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ))
          Lifted.up (X.mkVar (.loc ℓ) t,
            VMap.singleton loc
              (VTable.addb k (.loc ℓ) (.inr (DynCodeVal.fold rhsDyn)) VTable.empty))
        | none => Lifted.bot) := rfl

end

end Papers.arxiv_2201_00495
