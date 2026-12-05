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
# Literal Figure 3(c) Definition-Site Semantics and Counterexamples

This module formalizes the **literal** Figure 3(c) rule of `main.tex` (L442, L490, L530–534,
L620–622), where function types have semantic domain `T_R[t₁ → t₂] = T_R[t₁] → T_R[t₂]` and
lambda abstractions capture their **definition-site** location `ℓ`:
`mklam_R v d = λρ ℓ. λx. d ρ[v ↦ x] (1 :: ℓ)` and
`mkapp_R d₁ d₂ = λρ ℓ. (d₁ ρ (1 :: ℓ)) (d₂ ρ (2 :: ℓ))`.

Under this literal definition-site passing, any `Codec` function called more than once (either
nested or recursively) reuses the same Böhm-tree location `ℓ` across distinct invocations,
violating fresh-name generation (`main.tex` L624–631). We prove three unconditional counterexamples
under standard Lean axioms:

## Main definitions

- `litCodecDom`, `TCLit`, `DCLit`: Literal Fig. 3(c) domains (`T[t₁ → t₂] = T[t₁] →𝒄 T[t₂]`).
- `evalCodecLit`, `meaningCodecLitR`, `meaningCodecLitS`: Literal Fig. 3(c) `Codec` evaluator.

## Main results

- `vtable_orderedKeys_eq`: Helper characterizing `VTable.orderedKeys` for concrete finite tables.
- `literalFig3_nestedCapture_S_capture`: Under literal Fig. 3(c), `codecNestedCapture` generates
  `λv. (λv. v + v) 2` with variable capture on the identical binder `v = Name.loc [1, 1]`.
- `literalFig3_nestedCapture_R_counterexample`: Under literal Fig. 3(c),
  `meaningCodecLitR codecNestedCapture (Flat.val 1) = Flat.val 4`, whereas the call-site Böhm-tree
  semantics `CodecSemantics` yields `Flat.val 3` (`4 ≠ 3`).

See `LiteralFig3Counterexamples.lean` for the recursive counterexamples on `codecClgib5` (`6 ≠ 3`)
and `codecCack2` (primary-name collision).
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

public section

/-! ### Literal Fig. 3(c) Semantic Domains (`T[t₁ → t₂] = T[t₁] →𝒄 T[t₂]`) -/

/-- Literal Fig. 3(c) pointed ω-CPO interpretation of `CodecTy` (`main.tex` L442). -/
@[reducible, expose] public noncomputable def litCodecDom (X : StageTarget) :
    CodecTy → PointedCPO
  | .int => ⟨Flat ℤ, inferInstance, inferInstance⟩
  | .bool => ⟨Flat Bool, inferInstance, inferInstance⟩
  | .code t => ⟨CodeDom X t, inferInstance, inferInstance⟩
  | .arrow t₁ t₂ =>
    let d₁ := litCodecDom X t₁
    let d₂ := litCodecDom X t₂
    let _ := d₁.cpo
    let _ := d₂.cpo
    let _ := d₂.bot
    ⟨d₁.carrier →𝒄 d₂.carrier, inferInstance,
      { bot := ContinuousHom.const ⊥, bot_le := fun _ _ => bot_le }⟩

/-- Carrier of the literal Fig. 3(c) domain for `CodecTy`. -/
public abbrev TCLit (X : StageTarget) (t : CodecTy) : Type :=
  (litCodecDom X t).carrier

noncomputable instance instOmegaCompletePartialOrderTCLit (X : StageTarget) (t : CodecTy) :
    OmegaCompletePartialOrder (TCLit X t) :=
  (litCodecDom X t).cpo

noncomputable instance instOrderBotTCLit (X : StageTarget) (t : CodecTy) :
    OrderBot (TCLit X t) :=
  (litCodecDom X t).bot

/-- Dynamically typed runtime value in the literal Fig. 3(c) `Codec` environment. -/
@[ext]
structure ValCLit (X : StageTarget) : Type where
  /-- `Codec` type tag. -/
  ty : CodecTy
  /-- Semantic value at type `ty`. -/
  val : TCLit X ty

instance instPartialOrderValCLit (X : StageTarget) : PartialOrder (ValCLit X) where
  le a b := ∃ h : a.ty = b.ty, h ▸ a.val ≤ b.val
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨h1, v1⟩; rcases hbc with ⟨h2, v2⟩
    cases a; cases b; cases c; dsimp only at h1 h2 v1 v2
    subst h1; subst h2; exact ⟨rfl, le_trans v1 v2⟩
  le_antisymm a b hab hba := by
    rcases hab with ⟨h1, v1⟩; rcases hba with ⟨h2, v2⟩
    cases a; cases b; dsimp only at h1 h2 v1 v2
    subst h1; exact congrArg (ValCLit.mk _) (le_antisymm v1 v2)

/-- Cast monotonicity helper for `ValCLit X` chains. -/
theorem valCLit_cast_le {X : StageTarget} {a b c : ValCLit X}
    (hab : a.ty = b.ty) (hac : a.ty = c.ty) (hbc : b ≤ c) :
    hab.symm ▸ b.val ≤ hac.symm ▸ c.val := by
  rcases hbc with ⟨ht, hv⟩
  cases a; cases b; cases c; dsimp only at hab hac ht hv
  subst hab; subst ht; exact hv

/-- Value chain extracted from a `ValCLit X` chain at constant type tag `(c 0).ty`. -/
@[expose] public def ValCLit.chainVal {X : StageTarget} (c : Chain (ValCLit X)) :
    Chain (TCLit X (c 0).ty) where
  toFun i := (c.monotone (Nat.zero_le i)).1.symm ▸ (c i).val
  monotone' i j hij :=
    valCLit_cast_le (c.monotone (Nat.zero_le i)).1 (c.monotone (Nat.zero_le j)).1 (c.monotone hij)

/-- ω-supremum on `ValCLit X` along a chain of constant type tag. -/
@[expose] public noncomputable def ValCLit.ωSupImpl {X : StageTarget} (c : Chain (ValCLit X)) :
    ValCLit X :=
  ⟨(c 0).ty, ωSup (ValCLit.chainVal c)⟩

noncomputable instance instOmegaCompletePartialOrderValCLit (X : StageTarget) :
    OmegaCompletePartialOrder (ValCLit X) where
  ωSup := ValCLit.ωSupImpl
  le_ωSup c i := ⟨(c.monotone (Nat.zero_le i)).1.symm, le_ωSup (ValCLit.chainVal c) i⟩
  ωSup_le c x hx := by
    have h0 : (c 0).ty = x.ty := (hx 0).1
    refine ⟨h0, ?_⟩
    cases x with
    | mk tx vx =>
      dsimp only at h0; subst h0
      apply ωSup_le; intro i
      exact valCLit_cast_le (c := ValCLit.mk (c 0).ty vx)
        (c.monotone (Nat.zero_le i)).1 rfl (hx i)

/-- Finite value environment for literal Fig. 3(c) `Codec` semantics. -/
public abbrev EnvCLit (X : StageTarget) : Type := DMap Name (ValCLit X)

/-- Typed lookup `ρ(x)` in `EnvCLit X`. -/
@[expose] public noncomputable def EnvCLit.lookupTy {X : StageTarget} (ρ : EnvCLit X)
    (x : Name) (t : CodecTy) : TCLit X t :=
  match ρ.lookup x with
  | some v => if h : v.ty = t then h ▸ v.val else ⊥
  | none => ⊥

/-- Typed extension `ρ[x ↦ (t, v)]` in `EnvCLit X`. -/
@[expose] public def EnvCLit.insertTy {X : StageTarget} (ρ : EnvCLit X) (x : Name) (t : CodecTy)
    (v : TCLit X t) : EnvCLit X :=
  ρ.insert x ⟨t, v⟩

/-- Typed lookup after inserting at the same key returns the inserted value. -/
@[simp]
theorem EnvCLit.lookupTy_insertTy_self {X : StageTarget} (ρ : EnvCLit X) (x : Name) (t : CodecTy)
    (v : TCLit X t) : (ρ.insertTy x t v).lookupTy x t = v := by
  simp [EnvCLit.lookupTy, EnvCLit.insertTy]

/-- Typed lookup after inserting at a distinct key is unchanged. -/
theorem EnvCLit.lookupTy_insertTy_of_ne {X : StageTarget} (ρ : EnvCLit X) {x y : Name}
    (hne : y ≠ x) (t : CodecTy) (v : TCLit X t) (t' : CodecTy) :
    (ρ.insertTy x t v).lookupTy y t' = ρ.lookupTy y t' := by
  simp [EnvCLit.lookupTy, EnvCLit.insertTy, DMap.lookup_insert_of_ne hne]

private theorem valCLit_eqRec_eqRec {X : StageTarget} {a b c : CodecTy} (hab : a = b) (hac : a = c)
    (hbc : b = c) (v : TCLit X b) : hac ▸ (hab.symm ▸ v) = hbc ▸ v := by
  subst hab; subst hbc; rfl

private theorem valCLit_cast_of_eq {X : StageTarget} {x : ValCLit X} {t : CodecTy} {v : TCLit X t}
    (hx : x = ⟨t, v⟩) (ht : x.ty = t) : ht ▸ x.val = v := by
  subst hx; rfl

/-- `EnvCLit.lookupTy` is ω-Scott-continuous in `ρ`. -/
theorem EnvCLit.lookupTy_ωScottContinuous {X : StageTarget} (x : Name) (t : CodecTy) :
    ωScottContinuous (fun ρ : EnvCLit X => ρ.lookupTy x t) := by
  have hmono : Monotone (fun ρ : EnvCLit X => ρ.lookupTy x t) := by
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
      have hcast : ∀ {a : CodecTy} (ha : a = t) (ch : Chain (TCLit X a)),
          ha ▸ ωSup ch = ωSup (ch.map ⟨fun u => ha ▸ u, fun _ _ h => by subst ha; exact h⟩) := by
        intro a ha ch; subst ha; rfl
      have hts0 : (DMap.chainAt c x hx0 0).ty = t := hts
      change hts0 ▸ ωSup (ValCLit.chainVal (DMap.chainAt c x hx0)) = _
      rw [hcast]
      apply congrArg ωSup; apply Chain.ext; funext i
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp
        (((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0))
      have hchi := DMap.chainAt_eq_of_lookup c x hx0 i hvi
      have hti : vi.ty = t := by
        have hle : (DMap.chainAt c x hx0 0).ty = (DMap.chainAt c x hx0 i).ty :=
          ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1
        rw [hch0, hchi] at hle; exact hle.symm.trans ht
      change hts0 ▸ (ValCLit.chainVal (DMap.chainAt c x hx0) i) =
        match (c i).lookup x with | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥
      rw [show (c i).lookup x = some vi from hvi]; dsimp only; rw [dite_eq_left hti]
      cases vi with
      | mk tyi vali =>
        dsimp only at hti; subst hti
        have hti' : (DMap.chainAt c x hx0 i).ty = tyi := by rw [hchi]
        calc hts0 ▸ (ValCLit.chainVal (DMap.chainAt c x hx0) i)
            = hti' ▸ (DMap.chainAt c x hx0 i).val :=
              valCLit_eqRec_eqRec ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1 hts0 hti' _
          _ = vali := valCLit_cast_of_eq hchi hti'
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

/-- `EnvCLit.insertTy` is ω-Scott-continuous in `(v, ρ)`. -/
theorem EnvCLit.insertTy_ωScottContinuous {X : StageTarget} (x : Name) (t : CodecTy) :
    ωScottContinuous (fun p : TCLit X t × EnvCLit X => p.2.insertTy x t p.1) := by
  have hmk : ωScottContinuous (fun v : TCLit X t => ValCLit.mk t v) := by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun _ _ h => ⟨rfl, h⟩, fun c => ?_⟩
    apply ValCLit.ext rfl
    exact heq_of_eq (congrArg ωSup (by apply Chain.ext; funext i; rfl))
  exact (DMap.insert_ωScottContinuous x).comp
    (pair_ωScottContinuous (hmk.comp prod_fst_ωScottContinuous) prod_snd_ωScottContinuous)

/-- Denotation of a `Codec` expression under literal Fig. 3(c) definition-site semantics. -/
@[ext]
structure DCLit (X : StageTarget) (t : CodecTy) : Type where
  /-- Underlying ω-Scott-continuous map from environments to location-indexed values. -/
  toHom : EnvCLit X →𝒄 (Loc → TCLit X t)

/-- Construct a `DCLit X t` from a function continuous in `ρ` at every fixed location `ℓ`. -/
@[expose] public noncomputable def DCLit.ofFun {X : StageTarget} {t : CodecTy}
    (f : EnvCLit X → Loc → TCLit X t) (hf : ∀ ℓ, ωScottContinuous (fun ρ => f ρ ℓ)) :
    DCLit X t :=
  ⟨ContinuousHom.ofFun f (by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun _ _ h ℓ => (hf ℓ).monotone h, fun c => ?_⟩
    funext ℓ; exact (hf ℓ).map_ωSup c)⟩

/-- Pointwise evaluation `ρ ↦ d.toHom ρ ℓ` is ω-Scott-continuous. -/
theorem DCLit.eval_ωScottContinuous {X : StageTarget} {t : CodecTy} (d : DCLit X t) (ℓ : Loc) :
    ωScottContinuous (fun ρ => d.toHom ρ ℓ) :=
  (pi_eval_ωScottContinuous ℓ).comp d.toHom.ωScottContinuous

/-! ### Literal Fig. 3(c) Semantic Combinators -/

/-- Literal Fig. 3(c) variable lookup. -/
@[expose] public noncomputable def mkVarLit {X : StageTarget} (x : Name) (t : CodecTy) :
    DCLit X t :=
  DCLit.ofFun (fun ρ _ => ρ.lookupTy x t) (fun _ => EnvCLit.lookupTy_ωScottContinuous x t)

/-- Literal Fig. 3(c) integer literal. -/
@[expose] public noncomputable def mkIntLit {X : StageTarget} (n : ℤ) : DCLit X .int :=
  DCLit.ofFun (fun _ _ => Flat.val n) (fun _ => const_ωScottContinuous (Flat.val n))

/-- Literal Fig. 3(c) boolean literal. -/
@[expose] public noncomputable def mkBoolLit {X : StageTarget} (b : Bool) : DCLit X .bool :=
  DCLit.ofFun (fun _ _ => Flat.val b) (fun _ => const_ωScottContinuous (Flat.val b))

/-- Literal Fig. 3(c) unary primitive. -/
@[expose] public noncomputable def mkUnOpLit {X : StageTarget} (op : BaseUnOp)
    (d : DCLit X .int) : DCLit X .int :=
  DCLit.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun a =>
      match op with
      | .succ => Flat.val (a + 1))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Primitive binary operation evaluation in `TCLit`. -/
@[expose] public noncomputable def evalBinOpLit {X : StageTarget} :
    (op : BaseBinOp) → ℤ → ℤ → TCLit X op.retTy.toCodecTy
  | .add, a, b => Flat.val (a + b)
  | .sub, a, b => Flat.val (a - b)
  | .mul, a, b => Flat.val (a * b)
  | .div, a, b => if b = 0 then ⊥ else Flat.val (a / b)
  | .eq, a, b => Flat.val (decide (a = b))

@[simp] theorem evalBinOpLit_add {X : StageTarget} (a b : ℤ) :
    evalBinOpLit (X := X) .add a b = Flat.val (a + b) := rfl
@[simp] theorem evalBinOpLit_sub {X : StageTarget} (a b : ℤ) :
    evalBinOpLit (X := X) .sub a b = Flat.val (a - b) := rfl
@[simp] theorem evalBinOpLit_mul {X : StageTarget} (a b : ℤ) :
    evalBinOpLit (X := X) .mul a b = Flat.val (a * b) := rfl
@[simp] theorem evalBinOpLit_div {X : StageTarget} (a b : ℤ) :
    evalBinOpLit (X := X) .div a b = if b = 0 then ⊥ else Flat.val (a / b) := rfl
@[simp] theorem evalBinOpLit_eq {X : StageTarget} (a b : ℤ) :
    evalBinOpLit (X := X) .eq a b = Flat.val (decide (a = b)) := rfl

/-- Literal Fig. 3(c) binary primitive. -/
@[expose] public noncomputable def mkBinOpLit {X : StageTarget} (op : BaseBinOp)
    (d₁ d₂ : DCLit X .int) : DCLit X op.retTy.toCodecTy :=
  DCLit.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d₁.toHom ρ (1 :: ℓ)) fun a =>
      Flat.bindCPO (d₂.toHom ρ (2 :: ℓ)) fun b => evalBinOpLit op a b)
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) fun a =>
      Flat.bindCPO_ωScottContinuous (d₂.eval_ωScottContinuous (2 :: ℓ)) fun b =>
        const_ωScottContinuous (evalBinOpLit op a b))

/-- **Literal Fig. 3(c) lambda abstraction** (`main.tex` L490, L530–531):
`mklam_R v d = λρ ℓ. λx. d ρ[v ↦ x] (1 :: ℓ)`, capturing definition-site `ℓ`. -/
@[expose] public noncomputable def mkLamLit {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy}
    (d : DCLit X t₂) : DCLit X (.arrow t₁ t₂) :=
  DCLit.ofFun (fun ρ ℓ =>
    ContinuousHom.ofFun (fun (x : TCLit X t₁) => d.toHom (ρ.insertTy v t₁ x) (1 :: ℓ))
      ((d.eval_ωScottContinuous (1 :: ℓ)).comp
        ((EnvCLit.insertTy_ωScottContinuous v t₁).comp
          (pair_ωScottContinuous ωScottContinuous.id (const_ωScottContinuous ρ)))))
    (fun ℓ => by
      apply ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun ρ₁ ρ₂ h x =>
        (d.eval_ωScottContinuous (1 :: ℓ)).monotone
          ((EnvCLit.insertTy_ωScottContinuous v t₁).monotone
            (show (x, ρ₁) ≤ (x, ρ₂) from ⟨le_rfl, h⟩)), fun c => ?_⟩
      apply ContinuousHom.ext; intro x
      exact ((d.eval_ωScottContinuous (1 :: ℓ)).comp
        ((EnvCLit.insertTy_ωScottContinuous v t₁).comp
          (pair_ωScottContinuous (const_ωScottContinuous x) ωScottContinuous.id))).map_ωSup c)

/-- **Literal Fig. 3(c) application** (`main.tex` L533–534):
`mkapp_R d₁ d₂ = λρ ℓ. (d₁ ρ (1 :: ℓ)) (d₂ ρ (2 :: ℓ))`. -/
@[expose] public noncomputable def mkAppLit {X : StageTarget} {t₁ t₂ : CodecTy}
    (d₁ : DCLit X (.arrow t₁ t₂)) (d₂ : DCLit X t₁) : DCLit X t₂ :=
  DCLit.ofFun (fun ρ ℓ => (d₁.toHom ρ (1 :: ℓ)) (d₂.toHom ρ (2 :: ℓ)))
    (fun ℓ => ContinuousHom.ωScottContinuous_apply
      (d₁.eval_ωScottContinuous (1 :: ℓ)) (d₂.eval_ωScottContinuous (2 :: ℓ)))

/-- Literal Fig. 3(c) conditional. -/
@[expose] public noncomputable def mkIfLit {X : StageTarget} {t : CodecTy}
    (dc : DCLit X .bool) (dt de : DCLit X t) : DCLit X t :=
  DCLit.ofFun (fun ρ ℓ =>
    Flat.bindCPO (dc.toHom ρ (1 :: ℓ)) fun b =>
      if b then dt.toHom ρ (2 :: ℓ) else de.toHom ρ (3 :: ℓ))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (dc.eval_ωScottContinuous (1 :: ℓ)) fun b => by
      cases b
      · exact de.eval_ωScottContinuous (3 :: ℓ)
      · exact dt.eval_ωScottContinuous (2 :: ℓ))

/-- Literal Fig. 3(c) non-recursive `let` (`main.tex` L536–538). -/
@[expose] public noncomputable def mkLetLit {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy}
    (d₁ : DCLit X t₁) (d₂ : DCLit X t₂) : DCLit X t₂ :=
  DCLit.ofFun (fun ρ ℓ => d₂.toHom (ρ.insertTy v t₁ (d₁.toHom ρ (1 :: ℓ))) (2 :: ℓ))
    (fun ℓ => (d₂.eval_ωScottContinuous (2 :: ℓ)).comp
      ((EnvCLit.insertTy_ωScottContinuous v t₁).comp
        (pair_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) ωScottContinuous.id)))

/-! ### Mutually Recursive `let rec` under Literal Fig. 3(c) -/

/-- Dynamically typed literal `DCLit` entry for `let rec` binding lists. -/
@[ext]
structure DynDCLit (X : StageTarget) : Type where
  /-- `Codec` type tag. -/
  ty : CodecTy
  /-- Denotation of the RHS at type `ty`. -/
  denot : DCLit X ty

/-- Product pointed ω-CPO of mutually recursive values under literal Fig. 3(c). -/
@[reducible, expose] public noncomputable def tupleDomLit (X : StageTarget) :
    List (Name × DynDCLit X) → PointedCPO
  | [] => ⟨BottomUnit.{0}, inferInstance, inferInstance⟩
  | (_, d) :: rest =>
    let dr := tupleDomLit X rest
    let _ := dr.cpo; let _ := dr.bot
    ⟨TCLit X d.ty × dr.carrier, inferInstance, inferInstance⟩

/-- Tuple carrier for mutually recursive `let rec` bindings under literal Fig. 3(c). -/
public abbrev TupleLit (X : StageTarget) (bs : List (Name × DynDCLit X)) : Type :=
  (tupleDomLit X bs).carrier

noncomputable instance instOmegaCompletePartialOrderTupleLit (X : StageTarget)
    (bs : List (Name × DynDCLit X)) : OmegaCompletePartialOrder (TupleLit X bs) :=
  (tupleDomLit X bs).cpo

noncomputable instance instOrderBotTupleLit (X : StageTarget)
    (bs : List (Name × DynDCLit X)) : OrderBot (TupleLit X bs) :=
  (tupleDomLit X bs).bot

/-- Extend `ρ` with a tuple of mutually recursive values under literal Fig. 3(c). -/
@[expose] public noncomputable def extendTupleLit {X : StageTarget} :
    (bs : List (Name × DynDCLit X)) → TupleLit X bs → EnvCLit X → EnvCLit X
  | [], _, ρ => ρ
  | (x, d) :: rest, (v, vs), ρ => (extendTupleLit rest vs ρ).insertTy x d.ty v

@[simp] theorem extendTupleLit_nil {X : StageTarget} (u : TupleLit X []) (ρ : EnvCLit X) :
    extendTupleLit [] u ρ = ρ := rfl

@[simp] theorem extendTupleLit_cons {X : StageTarget} (x : Name) (d : DynDCLit X)
    (rest : List (Name × DynDCLit X)) (p : TupleLit X ((x, d) :: rest)) (ρ : EnvCLit X) :
    extendTupleLit ((x, d) :: rest) p ρ = (extendTupleLit rest p.2 ρ).insertTy x d.ty p.1 := by
  cases p; rfl

/-- `extendTupleLit` is jointly ω-Scott-continuous in `(vals, ρ)`. -/
theorem extendTupleLit_ωScottContinuous {X : StageTarget} :
    ∀ bs : List (Name × DynDCLit X),
      ωScottContinuous (fun p : TupleLit X bs × EnvCLit X => extendTupleLit bs p.1 p.2)
  | [] => prod_snd_ωScottContinuous
  | (x, d) :: rest =>
    (EnvCLit.insertTy_ωScottContinuous x d.ty).comp
      (pair_ωScottContinuous
        (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous)
        ((extendTupleLit_ωScottContinuous rest).comp
          (pair_ωScottContinuous
            (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous)
            prod_snd_ωScottContinuous)))

/-- Evaluate every RHS in `bs` inside an already-extended `EnvCLit X`. -/
@[expose] public noncomputable def evalTupleLit {X : StageTarget} :
    (bs : List (Name × DynDCLit X)) → EnvCLit X → Loc → ℕ → TupleLit X bs
  | [], _, _, _ => BottomUnit.unit
  | (_, d) :: rest, ρ', ℓ, idx => (d.denot.toHom ρ' (idx :: ℓ), evalTupleLit rest ρ' ℓ (idx + 1))

/-- `evalTupleLit` is ω-Scott-continuous in `ρ'`. -/
theorem evalTupleLit_ωScottContinuous {X : StageTarget} :
    ∀ (bs : List (Name × DynDCLit X)) (ℓ : Loc) (idx : ℕ),
      ωScottContinuous (fun ρ' : EnvCLit X => evalTupleLit bs ρ' ℓ idx)
  | [], _, _ => const_ωScottContinuous BottomUnit.unit
  | (_, d) :: rest, ℓ, idx =>
    pair_ωScottContinuous (d.denot.eval_ωScottContinuous (idx :: ℓ))
      (evalTupleLit_ωScottContinuous rest ℓ (idx + 1))

/-- One-step mutual-recursion functional under literal Fig. 3(c). -/
@[expose] public noncomputable def letRecStepLit {X : StageTarget} (bs : List (Name × DynDCLit X))
    (ℓ : Loc) (ρ : EnvCLit X) (vs : TupleLit X bs) : TupleLit X bs :=
  evalTupleLit bs (extendTupleLit bs vs ρ) ℓ 1

private theorem letRecStepLit_cont_joint {X : StageTarget} (bs : List (Name × DynDCLit X))
    (ℓ : Loc) :
    ωScottContinuous (fun p : EnvCLit X × TupleLit X bs => letRecStepLit bs ℓ p.1 p.2) :=
  (evalTupleLit_ωScottContinuous bs ℓ 1).comp
    ((extendTupleLit_ωScottContinuous bs).comp
      (pair_ωScottContinuous prod_snd_ωScottContinuous prod_fst_ωScottContinuous))

/-- `letRecStepLit bs ℓ ρ` is ω-Scott-continuous in the recursion tuple `vs`. -/
theorem letRecStepLit_ωScottContinuous_vs {X : StageTarget} (bs : List (Name × DynDCLit X))
    (ℓ : Loc) (ρ : EnvCLit X) : ωScottContinuous (letRecStepLit bs ℓ ρ) :=
  (letRecStepLit_cont_joint bs ℓ).comp
    (pair_ωScottContinuous (const_ωScottContinuous ρ) ωScottContinuous.id)

/-- Least fixed point of mutually recursive `let rec` bindings under literal Fig. 3(c). -/
@[expose] public noncomputable def letRecFixLit {X : StageTarget} (bs : List (Name × DynDCLit X))
    (ℓ : Loc) (ρ : EnvCLit X) : TupleLit X bs :=
  kleeneFix (letRecStepLit bs ℓ) (letRecStepLit_ωScottContinuous_vs bs ℓ) ρ

/-- Fixed-point unfolding equation for `letRecFixLit`. -/
theorem letRecFixLit_eq {X : StageTarget} (bs : List (Name × DynDCLit X)) (ℓ : Loc)
    (ρ : EnvCLit X) :
    letRecStepLit bs ℓ ρ (letRecFixLit bs ℓ ρ) = letRecFixLit bs ℓ ρ :=
  kleeneFix_eq (letRecStepLit bs ℓ) (letRecStepLit_ωScottContinuous_vs bs ℓ) ρ

/-- `letRecFixLit` is ω-Scott-continuous in `ρ`. -/
theorem letRecFixLit_ωScottContinuous {X : StageTarget} (bs : List (Name × DynDCLit X)) (ℓ : Loc) :
    ωScottContinuous (fun ρ : EnvCLit X => letRecFixLit bs ℓ ρ) :=
  kleeneFix_ωScottContinuous (letRecStepLit bs ℓ) (letRecStepLit_cont_joint bs ℓ)
    (letRecStepLit_ωScottContinuous_vs bs ℓ)

/-- Literal Fig. 3(c) mutually recursive `let rec`. -/
@[expose] public noncomputable def mkLetRecLit {X : StageTarget} (bs : List (Name × DynDCLit X))
    {t : CodecTy} (body : DCLit X t) : DCLit X t :=
  DCLit.ofFun (fun ρ ℓ => body.toHom (extendTupleLit bs (letRecFixLit bs ℓ ρ) ρ) (0 :: ℓ))
    (fun ℓ => (body.eval_ωScottContinuous (0 :: ℓ)).comp
      ((extendTupleLit_ωScottContinuous bs).comp
        (pair_ωScottContinuous (letRecFixLit_ωScottContinuous bs ℓ) ωScottContinuous.id)))

/-! ### Staged Code & Locus Combinators under Literal Fig. 3(c) -/

/-- Literal Fig. 3(c) `cint e`. -/
@[expose] public noncomputable def mkCIntLit {X : StageTarget} (d : DCLit X .int) :
    DCLit X (.code .int) :=
  DCLit.ofFun (fun ρ ℓ =>
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun n => Lifted.up (X.mkInt n, DMap.empty))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Literal Fig. 3(c) `cbool e`. -/
@[expose] public noncomputable def mkCBoolLit {X : StageTarget} (d : DCLit X .bool) :
    DCLit X (.code .bool) :=
  DCLit.ofFun (fun ρ ℓ =>
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) fun b => Lifted.up (X.mkBool b, DMap.empty))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Literal Fig. 3(c) `csucc e`. -/
@[expose] public noncomputable def mkCUnOpLit {X : StageTarget} (op : BaseUnOp)
    (d : DCLit X (.code .int)) : DCLit X (.code .int) :=
  DCLit.ofFun (fun ρ ℓ =>
      Lifted.bind (d.toHom ρ (1 :: ℓ)) fun p => Lifted.up (X.mkUnOp op p.1, p.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.mkUnOp_cont op).comp (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
          (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))

/-- Literal Fig. 3(c) binary code combinator. -/
@[expose] public noncomputable def mkCBinOpLit {X : StageTarget} (op : BaseBinOp)
    (d₁ d₂ : DCLit X (.code .int)) : DCLit X (.code op.retTy) :=
  DCLit.ofFun (fun ρ ℓ =>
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

/-- Literal Fig. 3(c) `fnC x. body`. -/
@[expose] public noncomputable def mkCLamLit {X : StageTarget} (x : Name) (t₁ : BaseTy)
    {t₂ : BaseTy} (body : DCLit X (.code t₂)) : DCLit X (.code (.arrow t₁ t₂)) :=
  DCLit.ofFun (fun ρ ℓ =>
    Lifted.bind
      (body.toHom (ρ.insertTy x (.code t₁) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty))) (1 :: ℓ))
      fun p => Lifted.up (X.mkLam (.loc ℓ) p.1, p.2))
    (fun ℓ => Lifted.bind_ωScottContinuous
      ((body.eval_ωScottContinuous (1 :: ℓ)).comp
        ((EnvCLit.insertTy_ωScottContinuous x (.code t₁)).comp
          (pair_ωScottContinuous
            (const_ωScottContinuous (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty)))
            ωScottContinuous.id)))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.mkLam_cont (.loc ℓ) t₁ t₂).comp
            (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
          (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))

/-- Literal Fig. 3(c) `e₁ @ e₂`. -/
@[expose] public noncomputable def mkCAppLit {X : StageTarget} {t₁ t₂ : BaseTy}
    (d₁ : DCLit X (.code (.arrow t₁ t₂))) (d₂ : DCLit X (.code t₁)) : DCLit X (.code t₂) :=
  DCLit.ofFun (fun ρ ℓ =>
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

/-- Literal Fig. 3(c) `cif c t e`. -/
@[expose] public noncomputable def mkCIfLit {X : StageTarget} {t : BaseTy}
    (dc : DCLit X (.code .bool)) (dt de : DCLit X (.code t)) : DCLit X (.code t) :=
  DCLit.ofFun (fun ρ ℓ =>
    Lifted.bind (dc.toHom ρ (1 :: ℓ)) fun pc =>
      Lifted.bind (dt.toHom ρ (2 :: ℓ)) fun pt =>
        Lifted.bind (de.toHom ρ (3 :: ℓ)) fun pe =>
          Lifted.up (X.mkIf pc.1 pt.1 pe.1, VMap.merge pc.2 (VMap.merge pt.2 pe.2)))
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
                  (prod_snd_ωScottContinuous.comp
                    (prod_snd_ωScottContinuous.comp
                      (prod_fst_ωScottContinuous.comp prod_fst_ωScottContinuous)))
                  (VMap.merge_ωScottContinuous.comp
                    (pair_ωScottContinuous
                      (prod_snd_ωScottContinuous.comp
                        (prod_snd_ωScottContinuous.comp prod_fst_ωScottContinuous))
                      (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))))))))))

/-- **Literal `clet e₁ e₂`** (`main.tex` L620–622): applies `e₂ ρ (2 :: ℓ)` to `mkVar ℓ`. -/
@[expose] public noncomputable def mkCLetLit {X : StageTarget} {t₁ t₂ : BaseTy}
    (d₁ : DCLit X (.code t₁)) (d₂ : DCLit X (.arrow (.code t₁) (.code t₂))) :
    DCLit X (.code t₂) :=
  DCLit.ofFun (fun ρ ℓ =>
    Lifted.bind (d₁.toHom ρ (1 :: ℓ)) fun p₁ =>
      Lifted.bind
        ((d₂.toHom ρ (2 :: ℓ)) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty))) fun p₂ =>
          Lifted.up (X.mkLet (.loc ℓ) p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))
    (fun ℓ => Lifted.bind_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ))
      (Lifted.bind_ωScottContinuous
        ((ContinuousHom.ωScottContinuous_apply
          (d₂.eval_ωScottContinuous (2 :: ℓ))
          (const_ωScottContinuous (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty)))).comp
          prod_fst_ωScottContinuous)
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

/-- Literal Fig. 3(c) `let locus l in body`. -/
@[expose] public noncomputable def mkLetLocusLit {X : StageTarget} {t : BaseTy}
    (body : Loc → DCLit X (.code t)) : DCLit X (.code t) :=
  DCLit.ofFun (fun ρ ℓ =>
    Lifted.bind ((body ℓ).toHom ρ (1 :: ℓ)) fun p =>
      Lifted.up (X.bindTable (VMap.lookupOrEmpty p.2 ℓ) p.1, p.2.erase ℓ))
    (fun ℓ => Lifted.bind_ωScottContinuous ((body ℓ).eval_ωScottContinuous (1 :: ℓ))
      (Lifted.up_ωScottContinuous.comp
        (pair_ωScottContinuous
          ((X.bindTable_cont t).comp
            (pair_ωScottContinuous
              ((VMap.lookupOrEmpty_ωScottContinuous ℓ).comp
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous))
              (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous)))
          ((DMap.erase_ωScottContinuous ℓ).comp
            (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))

/-- Literal Fig. 3(c) `genlet l key rhs`. -/
@[expose] public noncomputable def mkGenLetLit {X : StageTarget} {t : BaseTy}
    (locusLoc : Option Loc) (keyD : DCLit X .int) (rhsD : DCLit X (.code t)) :
    DCLit X (.code t) :=
  DCLit.ofFun (fun ρ ℓ =>
    match locusLoc with
    | none => ⊥
    | some loc =>
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) fun k =>
        Lifted.bind (rhsD.toHom ρ (2 :: ℓ)) fun p =>
          let v₀ := VMap.lookupOrEmpty p.2 loc
          let v' := v₀.addb k (.loc ℓ) (.inl (X.toDyn p.1))
          Lifted.up (X.mkVar (.loc ℓ) t, p.2.insert loc v'))
    (fun ℓ => by
      cases locusLoc with
      | none => exact const_ωScottContinuous ⊥
      | some loc =>
        refine Flat.bindCPO_ωScottContinuous (keyD.eval_ωScottContinuous (1 :: ℓ)) fun k => ?_
        refine Lifted.bind_ωScottContinuous (rhsD.eval_ωScottContinuous (2 :: ℓ)) ?_
        have hadd : ωScottContinuous (fun q : EnvCLit X × (X.CodeVal t × VMapX X) =>
            (VMap.lookupOrEmpty q.2.2 loc).addb k (.loc ℓ) (.inl (X.toDyn q.2.1))) :=
          (addb_inl_ωScottContinuous k (.loc ℓ)).comp
            (pair_ωScottContinuous
              ((X.toDyn_cont t).comp (prod_fst_ωScottContinuous.comp prod_snd_ωScottContinuous))
              ((VMap.lookupOrEmpty_ωScottContinuous loc).comp
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))
        exact Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous
            (const_ωScottContinuous (X.mkVar (.loc ℓ) t))
            ((DMap.insert_ωScottContinuous loc).comp
              (pair_ωScottContinuous hadd
                (prod_snd_ωScottContinuous.comp prod_snd_ωScottContinuous)))))

/-- Literal Fig. 3(c) `let rec locus l in body`. -/
@[expose] public noncomputable def mkLetRecLocusLit {X : StageTarget} {t : BaseTy}
    (body : Loc → DCLit X (.code t)) : DCLit X (.code t) :=
  DCLit.ofFun (fun ρ ℓ =>
    Lifted.bind ((body ℓ).toHom ρ (1 :: ℓ)) fun p =>
      Lifted.bind (canon p.2 ℓ) fun ν' =>
        Lifted.up (X.bindRecTable (VMap.lookupOrEmpty ν' ℓ) p.1, ν'.erase ℓ))
    (fun ℓ => Lifted.bind_ωScottContinuous ((body ℓ).eval_ωScottContinuous (1 :: ℓ))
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

/-- Literal Fig. 3(c) `genletrec l key rhs`. -/
@[expose] public noncomputable def mkGenLetRecLit {X : StageTarget} {t : BaseTy}
    (locusLoc : Option Loc) (keyD : DCLit X .int) (rhsD : DCLit X (.code t)) :
    DCLit X (.code t) :=
  DCLit.ofFun (fun ρ ℓ =>
    match locusLoc with
    | none => ⊥
    | some loc =>
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) fun k =>
        let rhsDyn : DynCodeVal MemoKey X.DynCode :=
          DynCodeVal.fold (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))
        let v : VTableX X := VTable.empty.addb k (.loc ℓ) (.inr rhsDyn)
        Lifted.up (X.mkVar (.loc ℓ) t, DMap.empty.insert loc v))
    (fun ℓ => by
      cases locusLoc with
      | none => exact const_ωScottContinuous ⊥
      | some loc =>
        refine Flat.bindCPO_ωScottContinuous (keyD.eval_ωScottContinuous (1 :: ℓ)) fun k => ?_
        have hrhs : ωScottContinuous (fun ρ : EnvCLit X =>
            DynCodeVal.fold
              (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))) :=
          DynCodeVal.fold_ωScottContinuous.comp
            ((Lifted.map_ωScottContinuous
              (pair_ωScottContinuous ((X.toDyn_cont t).comp prod_fst_ωScottContinuous)
                prod_snd_ωScottContinuous)).comp
              (rhsD.eval_ωScottContinuous (2 :: ℓ)))
        have htbl : ωScottContinuous (fun ρ : EnvCLit X =>
            VTable.addb k (.loc ℓ) (.inr (DynCodeVal.fold
              (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))))
              VTable.empty) :=
          (addb_inr_ωScottContinuous (D := X.DynCode) k (.loc ℓ)).comp
            (pair_ωScottContinuous hrhs (const_ωScottContinuous VTable.empty))
        exact Lifted.up_ωScottContinuous.comp
          (pair_ωScottContinuous (const_ωScottContinuous (X.mkVar (.loc ℓ) t))
            ((DMap.insert_ωScottContinuous loc).comp
              (pair_ωScottContinuous htbl (const_ωScottContinuous DMap.empty)))))

/-! ### Literal Fig. 3(c) Evaluator and Top-Level Meanings -/

mutual
/-- Compositional `Codec` evaluator under literal Fig. 3(c) definition-site `ℓ`. -/
@[expose] public noncomputable def evalCodecLit (X : StageTarget) :
    {t : CodecTy} → TypedCodec t → LocusEnv → DCLit X t
  | _, .var x t, _ => mkVarLit x t
  | _, .intLit n, _ => mkIntLit n
  | _, .boolLit b, _ => mkBoolLit b
  | _, .unOp op e, σ => mkUnOpLit op (evalCodecLit X e σ)
  | _, .binOp op e₁ e₂, σ => mkBinOpLit op (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .lam x _ body, σ => mkLamLit x (evalCodecLit X body σ)
  | _, .app e₁ e₂, σ => mkAppLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .ite c e₁ e₂, σ => mkIfLit (evalCodecLit X c σ) (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .letIn x e₁ e₂, σ => mkLetLit x (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .letRec binds body, σ => mkLetRecLit (evalCodecBindsLit X binds σ) (evalCodecLit X body σ)
  | _, .cint e, σ => mkCIntLit (evalCodecLit X e σ)
  | _, .cbool e, σ => mkCBoolLit (evalCodecLit X e σ)
  | _, .cUnOp op e, σ => mkCUnOpLit op (evalCodecLit X e σ)
  | _, .cBinOp op e₁ e₂, σ => mkCBinOpLit op (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .clam x t₁ body, σ => mkCLamLit x t₁ (evalCodecLit X body σ)
  | _, .capp e₁ e₂, σ => mkCAppLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .cif c e₁ e₂, σ => mkCIfLit (evalCodecLit X c σ) (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .clet e₁ e₂, σ => mkCLetLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ)
  | _, .letLocus l body, σ => mkLetLocusLit (fun ℓ => evalCodecLit X body (σ.insert l ℓ))
  | _, .genlet l keyE rhsE, σ =>
      mkGenLetLit (σ.lookup l) (evalCodecLit X keyE σ) (evalCodecLit X rhsE σ)
  | _, .letRecLocus l body, σ => mkLetRecLocusLit (fun ℓ => evalCodecLit X body (σ.insert l ℓ))
  | _, .genletrec l keyE rhsE, σ =>
      mkGenLetRecLit (σ.lookup l) (evalCodecLit X keyE σ) (evalCodecLit X rhsE σ)

/-- Compositional literal Fig. 3(c) evaluator on `TypedCodecBinds`. -/
@[expose] public noncomputable def evalCodecBindsLit (X : StageTarget) :
    TypedCodecBinds → LocusEnv → List (Name × DynDCLit X)
  | .nil, _ => []
  | .cons x (ty := ty) rhs rest, σ => (x, ⟨ty, evalCodecLit X rhs σ⟩) :: evalCodecBindsLit X rest σ
end

@[simp] theorem evalCodecLit_var (X : StageTarget) (x : Name) (t : CodecTy) (σ : LocusEnv) :
    evalCodecLit X (.var x t) σ = mkVarLit x t := rfl
@[simp] theorem evalCodecLit_intLit (X : StageTarget) (n : ℤ) (σ : LocusEnv) :
    evalCodecLit X (.intLit n) σ = mkIntLit n := rfl
@[simp] theorem evalCodecLit_boolLit (X : StageTarget) (b : Bool) (σ : LocusEnv) :
    evalCodecLit X (.boolLit b) σ = mkBoolLit b := rfl
@[simp] theorem evalCodecLit_unOp (X : StageTarget) (op : BaseUnOp) (e : TypedCodec .int)
    (σ : LocusEnv) : evalCodecLit X (.unOp op e) σ = mkUnOpLit op (evalCodecLit X e σ) := rfl
@[simp] theorem evalCodecLit_binOp (X : StageTarget) (op : BaseBinOp) (e₁ e₂ : TypedCodec .int)
    (σ : LocusEnv) :
    evalCodecLit X (.binOp op e₁ e₂) σ =
      mkBinOpLit op (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_lam (X : StageTarget) (x : Name) (t₁ : CodecTy) {t₂ : CodecTy}
    (body : TypedCodec t₂) (σ : LocusEnv) :
    evalCodecLit X (.lam x t₁ body) σ = mkLamLit x (evalCodecLit X body σ) := rfl
@[simp] theorem evalCodecLit_app (X : StageTarget) {t₁ t₂ : CodecTy}
    (e₁ : TypedCodec (.arrow t₁ t₂)) (e₂ : TypedCodec t₁) (σ : LocusEnv) :
    evalCodecLit X (.app e₁ e₂) σ = mkAppLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_ite (X : StageTarget) {t : CodecTy} (c : TypedCodec .bool)
    (e₁ e₂ : TypedCodec t) (σ : LocusEnv) :
    evalCodecLit X (.ite c e₁ e₂) σ =
      mkIfLit (evalCodecLit X c σ) (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_letIn (X : StageTarget) (x : Name) {t₁ t₂ : CodecTy}
    (e₁ : TypedCodec t₁) (e₂ : TypedCodec t₂) (σ : LocusEnv) :
    evalCodecLit X (.letIn x e₁ e₂) σ =
      mkLetLit x (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_letRec (X : StageTarget) {t : CodecTy} (binds : TypedCodecBinds)
    (body : TypedCodec t) (σ : LocusEnv) :
    evalCodecLit X (.letRec binds body) σ =
      mkLetRecLit (evalCodecBindsLit X binds σ) (evalCodecLit X body σ) := rfl
@[simp] theorem evalCodecLit_cint (X : StageTarget) (e : TypedCodec .int) (σ : LocusEnv) :
    evalCodecLit X (.cint e) σ = mkCIntLit (evalCodecLit X e σ) := rfl
@[simp] theorem evalCodecLit_cbool (X : StageTarget) (e : TypedCodec .bool) (σ : LocusEnv) :
    evalCodecLit X (.cbool e) σ = mkCBoolLit (evalCodecLit X e σ) := rfl
@[simp] theorem evalCodecLit_cUnOp (X : StageTarget) (op : BaseUnOp)
    (e : TypedCodec (.code .int)) (σ : LocusEnv) :
    evalCodecLit X (.cUnOp op e) σ = mkCUnOpLit op (evalCodecLit X e σ) := rfl
@[simp] theorem evalCodecLit_cBinOp (X : StageTarget) (op : BaseBinOp)
    (e₁ e₂ : TypedCodec (.code .int)) (σ : LocusEnv) :
    evalCodecLit X (.cBinOp op e₁ e₂) σ =
      mkCBinOpLit op (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_clam (X : StageTarget) (x : Name) (t₁ : BaseTy) {t₂ : BaseTy}
    (body : TypedCodec (.code t₂)) (σ : LocusEnv) :
    evalCodecLit X (.clam x t₁ body) σ = mkCLamLit x t₁ (evalCodecLit X body σ) := rfl
@[simp] theorem evalCodecLit_capp (X : StageTarget) {t₁ t₂ : BaseTy}
    (e₁ : TypedCodec (.code (.arrow t₁ t₂))) (e₂ : TypedCodec (.code t₁)) (σ : LocusEnv) :
    evalCodecLit X (.capp e₁ e₂) σ = mkCAppLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_cif (X : StageTarget) {t : BaseTy} (c : TypedCodec (.code .bool))
    (e₁ e₂ : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodecLit X (.cif c e₁ e₂) σ =
      mkCIfLit (evalCodecLit X c σ) (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_clet (X : StageTarget) {t₁ t₂ : BaseTy}
    (e₁ : TypedCodec (.code t₁)) (e₂ : TypedCodec (.arrow (.code t₁) (.code t₂))) (σ : LocusEnv) :
    evalCodecLit X (.clet e₁ e₂) σ = mkCLetLit (evalCodecLit X e₁ σ) (evalCodecLit X e₂ σ) := rfl
@[simp] theorem evalCodecLit_letLocus (X : StageTarget) {t : BaseTy} (l : Name)
    (body : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodecLit X (.letLocus l body) σ =
      mkLetLocusLit (fun ℓ => evalCodecLit X body (σ.insert l ℓ)) := rfl
@[simp] theorem evalCodecLit_genlet (X : StageTarget) {t : BaseTy} (l : Name)
    (keyE : TypedCodec .int) (rhsE : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodecLit X (.genlet l keyE rhsE) σ =
      mkGenLetLit (σ.lookup l) (evalCodecLit X keyE σ) (evalCodecLit X rhsE σ) := rfl
@[simp] theorem evalCodecLit_letRecLocus (X : StageTarget) {t : BaseTy} (l : Name)
    (body : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodecLit X (.letRecLocus l body) σ =
      mkLetRecLocusLit (fun ℓ => evalCodecLit X body (σ.insert l ℓ)) := rfl
@[simp] theorem evalCodecLit_genletrec (X : StageTarget) {t : BaseTy} (l : Name)
    (keyE : TypedCodec .int) (rhsE : TypedCodec (.code t)) (σ : LocusEnv) :
    evalCodecLit X (.genletrec l keyE rhsE) σ =
      mkGenLetRecLit (σ.lookup l) (evalCodecLit X keyE σ) (evalCodecLit X rhsE σ) := rfl
@[simp] theorem evalCodecBindsLit_nil (X : StageTarget) (σ : LocusEnv) :
    evalCodecBindsLit X .nil σ = [] := rfl
@[simp] theorem evalCodecBindsLit_cons (X : StageTarget) (x : Name) {ty : CodecTy}
    (rhs : TypedCodec ty) (rest : TypedCodecBinds) (σ : LocusEnv) :
    evalCodecBindsLit X (.cons x rhs rest) σ =
      (x, ⟨ty, evalCodecLit X rhs σ⟩) :: evalCodecBindsLit X rest σ := rfl

/-- Top-level literal Fig. 3(c) meaning `E_R^{X,lit}[e] ∅ ∅ []`. -/
@[expose] public noncomputable def meaningCodecLit (X : StageTarget) {t : CodecTy}
    (e : TypedCodec t) : TCLit X t :=
  (evalCodecLit X e DMap.empty).toHom DMap.empty []

/-- Evaluation equation for `meaningCodecLit`. -/
theorem meaningCodecLit_eq (X : StageTarget) {t : CodecTy} (e : TypedCodec t) :
    meaningCodecLit X e = (evalCodecLit X e DMap.empty).toHom DMap.empty [] := rfl

/-- Top-level two-stage `R`-meaning under literal Fig. 3(c). -/
@[expose] public noncomputable def meaningCodecLitR {t : BaseTy}
    (e : TypedCodec (.code t)) : TR t :=
  match meaningCodecLit targetR e with
  | .bot => ⊥
  | .up (d, _) => d.toHom DMap.empty []

/-- Evaluate `meaningCodecLitR` when `meaningCodecLit targetR e` terminates. -/
theorem meaningCodecLitR_of_up {t : BaseTy} {e : TypedCodec (.code t)}
    {d : DR t} {ν : VMapX targetR} (h : meaningCodecLit targetR e = Lifted.up (d, ν)) :
    meaningCodecLitR e = d.toHom DMap.empty [] := by
  simp [meaningCodecLitR, h]

/-- Top-level two-stage AST `S`-meaning under literal Fig. 3(c). -/
@[expose] public noncomputable def meaningCodecLitS {t : BaseTy}
    (e : TypedCodec (.code t)) : Flat BaseExpr :=
  match meaningCodecLit targetS e with
  | .bot => ⊥
  | .up (d, _) => d DMap.empty []

/-- Evaluate `meaningCodecLitS` when `meaningCodecLit targetS e` terminates. -/
theorem meaningCodecLitS_of_up {t : BaseTy} {e : TypedCodec (.code t)}
    {d : DS} {ν : VMapX targetS} (h : meaningCodecLit targetS e = Lifted.up (d, ν)) :
    meaningCodecLitS e = d DMap.empty [] := by
  simp [meaningCodecLitS, h]

/-! ### Clean Evaluation Equations for Literal Fig. 3(c) Combinators -/

/-- Evaluation equation for `mkVarLit`. -/
theorem mkVarLit_apply {X : StageTarget} (x : Name) (t : CodecTy) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkVarLit (X := X) x t).toHom ρ ℓ = ρ.lookupTy x t := rfl

/-- Evaluation equation for `mkIntLit`. -/
theorem mkIntLit_apply {X : StageTarget} (n : ℤ) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkIntLit (X := X) n).toHom ρ ℓ = Flat.val n := rfl

/-- Evaluation equation for `mkBinOpLit`. -/
theorem mkBinOpLit_apply {X : StageTarget} (op : BaseBinOp) (d₁ d₂ : DCLit X .int)
    (ρ : EnvCLit X) (ℓ : Loc) :
    (mkBinOpLit op d₁ d₂).toHom ρ ℓ =
      Flat.bindCPO (d₁.toHom ρ (1 :: ℓ))
        (fun a => Flat.bindCPO (d₂.toHom ρ (2 :: ℓ)) (fun b => evalBinOpLit op a b)) := rfl

/-- Evaluation equation for `mkLamLit` (captures definition-site `ℓ`). -/
theorem mkLamLit_apply {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy} (d : DCLit X t₂)
    (ρ : EnvCLit X) (ℓ : Loc) (x : TCLit X t₁) :
    (mkLamLit v d).toHom ρ ℓ x = d.toHom (ρ.insertTy v t₁ x) (1 :: ℓ) := rfl

/-- Evaluation equation for `mkAppLit`. -/
theorem mkAppLit_apply {X : StageTarget} {t₁ t₂ : CodecTy} (d₁ : DCLit X (.arrow t₁ t₂))
    (d₂ : DCLit X t₁) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkAppLit d₁ d₂).toHom ρ ℓ = (d₁.toHom ρ (1 :: ℓ)) (d₂.toHom ρ (2 :: ℓ)) := rfl

/-- Evaluation equation for `mkIfLit`. -/
theorem mkIfLit_apply {X : StageTarget} {t : CodecTy} (dc : DCLit X .bool) (dt de : DCLit X t)
    (ρ : EnvCLit X) (ℓ : Loc) :
    (mkIfLit dc dt de).toHom ρ ℓ =
      Flat.bindCPO (dc.toHom ρ (1 :: ℓ))
        (fun b => if b then dt.toHom ρ (2 :: ℓ) else de.toHom ρ (3 :: ℓ)) := rfl

/-- Evaluation equation for `mkLetLit`. -/
theorem mkLetLit_apply {X : StageTarget} (v : Name) {t₁ t₂ : CodecTy} (d₁ : DCLit X t₁)
    (d₂ : DCLit X t₂) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkLetLit v d₁ d₂).toHom ρ ℓ =
      d₂.toHom (ρ.insertTy v t₁ (d₁.toHom ρ (1 :: ℓ))) (2 :: ℓ) := rfl

/-- Evaluation equation for `mkLetRecLit`. -/
theorem mkLetRecLit_apply {X : StageTarget} (bs : List (Name × DynDCLit X)) {t : CodecTy}
    (body : DCLit X t) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkLetRecLit bs body).toHom ρ ℓ =
      body.toHom (extendTupleLit bs (letRecFixLit bs ℓ ρ) ρ) (0 :: ℓ) := by
  unfold mkLetRecLit; rfl

/-- Evaluation equation for `mkCIntLit`. -/
theorem mkCIntLit_apply {X : StageTarget} (d : DCLit X .int) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkCIntLit d).toHom ρ ℓ =
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) (fun n => Lifted.up (X.mkInt n, DMap.empty)) := rfl

/-- Evaluation equation for `mkCBinOpLit`. -/
theorem mkCBinOpLit_apply {X : StageTarget} (op : BaseBinOp) (d₁ d₂ : DCLit X (.code .int))
    (ρ : EnvCLit X) (ℓ : Loc) :
    (mkCBinOpLit op d₁ d₂).toHom ρ ℓ =
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) (fun p₁ =>
        Lifted.bind (d₂.toHom ρ (2 :: ℓ)) (fun p₂ =>
          Lifted.up (X.mkBinOp op p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))) := rfl

/-- Evaluation equation for `mkCLamLit`. -/
theorem mkCLamLit_apply {X : StageTarget} (x : Name) (t₁ : BaseTy) {t₂ : BaseTy}
    (body : DCLit X (.code t₂)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkCLamLit x t₁ body).toHom ρ ℓ =
      Lifted.bind
        (body.toHom
          (ρ.insertTy x (.code t₁) (Lifted.up (X.mkVar (.loc ℓ) t₁, DMap.empty))) (1 :: ℓ))
        (fun p => Lifted.up (X.mkLam (.loc ℓ) p.1, p.2)) := rfl

/-- Evaluation equation for `mkCAppLit`. -/
theorem mkCAppLit_apply {X : StageTarget} {t₁ t₂ : BaseTy} (d₁ : DCLit X (.code (.arrow t₁ t₂)))
    (d₂ : DCLit X (.code t₁)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkCAppLit d₁ d₂).toHom ρ ℓ =
      Lifted.bind (d₁.toHom ρ (1 :: ℓ)) (fun p₁ =>
        Lifted.bind (d₂.toHom ρ (2 :: ℓ)) (fun p₂ =>
          Lifted.up (X.mkApp p₁.1 p₂.1, VMap.merge p₁.2 p₂.2))) := rfl

/-- Evaluation equation for `mkCIfLit`. -/
theorem mkCIfLit_apply {X : StageTarget} {t : BaseTy} (dc : DCLit X (.code .bool))
    (dt de : DCLit X (.code t)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkCIfLit dc dt de).toHom ρ ℓ =
      Lifted.bind (dc.toHom ρ (1 :: ℓ)) (fun pc =>
        Lifted.bind (dt.toHom ρ (2 :: ℓ)) (fun pt =>
          Lifted.bind (de.toHom ρ (3 :: ℓ)) (fun pe =>
            Lifted.up (X.mkIf pc.1 pt.1 pe.1, VMap.merge pc.2 (VMap.merge pt.2 pe.2))))) := rfl

/-- Evaluation equation for `mkLetLocusLit`. -/
theorem mkLetLocusLit_apply {X : StageTarget} {t : BaseTy}
    (body : Loc → DCLit X (.code t)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkLetLocusLit body).toHom ρ ℓ =
      Lifted.bind ((body ℓ).toHom ρ (1 :: ℓ)) (fun p =>
        Lifted.up (X.bindTable (VMap.lookupOrEmpty p.2 ℓ) p.1, p.2.erase ℓ)) := rfl

/-- Evaluation equation for `mkGenLetLit` at a bound locus `some loc`. -/
theorem mkGenLetLit_some_apply {X : StageTarget} {t : BaseTy} (loc : Loc)
    (keyD : DCLit X .int) (rhsD : DCLit X (.code t)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkGenLetLit (some loc) keyD rhsD).toHom ρ ℓ =
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) (fun k =>
        Lifted.bind (rhsD.toHom ρ (2 :: ℓ)) (fun p =>
          Lifted.up (X.mkVar (.loc ℓ) t,
            p.2.insert loc ((VMap.lookupOrEmpty p.2 loc).addb k (.loc ℓ) (.inl (X.toDyn p.1)))))) :=
  rfl

/-- Evaluation equation for `mkLetRecLocusLit`. -/
theorem mkLetRecLocusLit_apply {X : StageTarget} {t : BaseTy}
    (body : Loc → DCLit X (.code t)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkLetRecLocusLit body).toHom ρ ℓ =
      Lifted.bind ((body ℓ).toHom ρ (1 :: ℓ)) (fun p =>
        Lifted.bind (canon p.2 ℓ) (fun ν' =>
          Lifted.up (X.bindRecTable (VMap.lookupOrEmpty ν' ℓ) p.1, ν'.erase ℓ))) := rfl

/-- Evaluation equation for `mkGenLetRecLit` at a bound locus `some loc`. -/
theorem mkGenLetRecLit_some_apply {X : StageTarget} {t : BaseTy} (loc : Loc)
    (keyD : DCLit X .int) (rhsD : DCLit X (.code t)) (ρ : EnvCLit X) (ℓ : Loc) :
    (mkGenLetRecLit (some loc) keyD rhsD).toHom ρ ℓ =
      Flat.bindCPO (keyD.toHom ρ (1 :: ℓ)) (fun k =>
        Lifted.up (X.mkVar (.loc ℓ) t,
          DMap.empty.insert loc
            (VTable.empty.addb k (.loc ℓ)
              (.inr (DynCodeVal.fold
                (Lifted.map (fun p => (X.toDyn p.1, p.2)) (rhsD.toHom ρ (2 :: ℓ)))))))) :=
  rfl

/-! ### Helper for Computing Concrete `VTable.orderedKeys` -/

/-- If `L` is duplicate-free, contains exactly the keys of `v.binds.dom`, and is sorted by
`v.keyOrder`, then `v.orderedKeys = L`. -/
theorem vtable_orderedKeys_eq {K : Type*} [LinearOrder K] {D C : Type*}
    (v : VTable K D C) (L : List K)
    (hnodup : L.Nodup) (hmem : ∀ k, k ∈ v.binds.dom ↔ k ∈ L)
    (hsorted : L.Pairwise v.keyOrder) : v.orderedKeys = L := by
  have hperm : v.orderedKeys.Perm L :=
    (List.perm_ext_iff_of_nodup (v.binds.dom.sort_nodup v.keyOrder) hnodup).mpr fun k => by
      rw [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ => Std.Antisymm.antisymm _ _)
    (v.binds.dom.pairwise_sort v.keyOrder) hsorted

/-! ### Counterexample 1: `codecNestedCapture` Variable Capture and `4 ≠ 3` -/

private theorem nestedCapture_lit_eval (X : StageTarget) :
    meaningCodecLit X codecNestedCapture =
      Lifted.up
        (X.mkLam (.loc [1, 1]) (t₁ := .int)
          (X.mkApp (t₁ := .int)
            (X.mkLam (.loc [1, 1]) (t₁ := .int)
              (X.mkBinOp .add (X.mkVar (.loc [1, 1]) .int) (X.mkVar (.loc [1, 1]) .int)))
            (X.mkInt 2)),
        DMap.empty) := by
  let codeInt : CodecTy := .code .int
  let gTy : CodecTy := .arrow codeInt codeInt
  let fTy : CodecTy := .arrow gTy (.code (.arrow .int .int))
  change (evalCodecLit X
    (.letIn (srcVar "f")
      (.lam (srcVar "g") gTy (.clam (srcVar "a") .int (.app (.var (srcVar "g") gTy)
        (.var (srcVar "a") codeInt))))
      (.app (.var (srcVar "f") fTy) (.lam (srcVar "x") codeInt
        (.capp (.app (.var (srcVar "f") fTy) (.lam (srcVar "y") codeInt
          (.cBinOp .add (.var (srcVar "x") codeInt) (.var (srcVar "y") codeInt))))
          (.cint (.intLit 2)))))) DMap.empty).toHom DMap.empty [] = _
  simp only [codeInt, gTy, fTy, evalCodecLit_letIn, evalCodecLit_lam, evalCodecLit_clam,
    evalCodecLit_app, evalCodecLit_capp, evalCodecLit_cBinOp, evalCodecLit_cint,
    evalCodecLit_intLit, evalCodecLit_var, mkLetLit_apply, mkAppLit_apply, mkVarLit_apply,
    EnvCLit.lookupTy_insertTy_self]
  rw [mkLamLit_apply]
  simp only [mkCLamLit_apply, mkAppLit_apply, mkVarLit_apply,
    EnvCLit.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "a" by simp),
    EnvCLit.lookupTy_insertTy_self]
  rw [mkLamLit_apply]
  simp only [mkCAppLit_apply, mkAppLit_apply, mkCIntLit_apply, mkIntLit_apply, mkVarLit_apply,
    EnvCLit.lookupTy_insertTy_of_ne _ (show srcVar "f" ≠ srcVar "x" by simp),
    EnvCLit.lookupTy_insertTy_self]
  rw [mkLamLit_apply]
  simp only [mkCLamLit_apply, mkAppLit_apply, mkVarLit_apply,
    EnvCLit.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "a" by simp),
    EnvCLit.lookupTy_insertTy_self]
  rw [mkLamLit_apply]
  rw [mkCBinOpLit_apply (op := .add)]
  simp only [mkVarLit_apply,
    EnvCLit.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "y" by simp),
    EnvCLit.lookupTy_insertTy_self, Lifted.bind_up, Flat.bindCPO_val]
  have hm : VMap.merge (DMap.empty : VMapX X) DMap.empty = DMap.empty :=
    VMap.merge_empty_left _
  simp only [hm]

/-- Under literal Fig. 3(c) definition-site `ℓ`, `codecNestedCapture` generates
`λv. (λv. v + v) 2` with variable capture on the identical binder `v = Name.loc [1, 1]`. -/
theorem literalFig3_nestedCapture_S_capture :
    meaningCodecLitS codecNestedCapture =
      Flat.val (.lam (.loc [1, 1])
        (.app (.lam (.loc [1, 1])
          (.binOp .add (.var (.loc [1, 1])) (.var (.loc [1, 1])))) (.intLit 2))) := by
  rw [meaningCodecLitS_of_up (nestedCapture_lit_eval targetS)]
  simp only [targetS_mkLam, targetS_mkApp, targetS_mkBinOp, targetS_mkVar, targetS_mkInt,
    mkLamS_apply, mkAppS_apply, mkBinOpS_apply, mkVarS_apply, mkIntS_apply, Flat.bindCPO_val,
    DMap.lookup_insert, Option.getD_some]

/-- Under literal Fig. 3(c), `codecNestedCapture` evaluates to `4` at argument `1`, whereas
call-site Böhm-tree location passing (`CodecSemantics`) yields the intended value `3` (`4 ≠ 3`). -/
theorem literalFig3_nestedCapture_R_counterexample :
    meaningCodecLitR codecNestedCapture (Flat.val 1) = Flat.val 4 ∧
    meaningCodecR codecNestedCapture (Flat.val 1) = Flat.val 3 ∧
    (Flat.val (4 : ℤ) ≠ Flat.val 3) := by
  have hlit := nestedCapture_lit_eval targetR
  have hrep : meaningCodec targetR codecNestedCapture =
      Lifted.up
        (mkLamR (.loc [1, 3, 2])
          (mkAppR
            (mkLamR (.loc [1, 3, 1, 1, 3, 1, 1, 3, 2])
              (mkBinOpR .add
                (mkVarR (.loc [1, 3, 2]) .int)
                (mkVarR (.loc [1, 3, 1, 1, 3, 1, 1, 3, 2]) .int)))
            (mkIntR 2)),
        DMap.empty) := by
    let codeInt : CodecTy := .code .int
    let gTy : CodecTy := .arrow codeInt codeInt
    let fTy : CodecTy := .arrow gTy (.code (.arrow .int .int))
    change (evalCodec targetR
      (.letIn (srcVar "f")
        (.lam (srcVar "g") gTy (.clam (srcVar "a") .int (.app (.var (srcVar "g") gTy)
          (.var (srcVar "a") codeInt))))
        (.app (.var (srcVar "f") fTy) (.lam (srcVar "x") codeInt
          (.capp (.app (.var (srcVar "f") fTy) (.lam (srcVar "y") codeInt
            (.cBinOp .add (.var (srcVar "x") codeInt) (.var (srcVar "y") codeInt))))
            (.cint (.intLit 2)))))) DMap.empty).toHom DMap.empty [] = _
    simp only [codeInt, gTy, fTy, evalCodec_letIn, evalCodec_lam, evalCodec_clam, evalCodec_app,
      evalCodec_capp, evalCodec_cBinOp, evalCodec_cint, evalCodec_intLit, evalCodec_var,
      mkLetC_apply, mkAppC_apply, mkVarC_apply, EnvC.lookupTy_insertTy_self]
    rw [mkLamC_apply]
    simp only [mkCLamC_apply, mkAppC_apply, mkVarC_apply,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "a" by simp),
      EnvC.lookupTy_insertTy_self]
    rw [mkLamC_apply]
    simp only [mkCAppC_apply, mkAppC_apply, mkCIntC_apply, mkIntC_apply, mkVarC_apply,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "f" ≠ srcVar "x" by simp),
      EnvC.lookupTy_insertTy_self]
    rw [mkLamC_apply]
    simp only [mkCLamC_apply, mkAppC_apply, mkVarC_apply,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "g" ≠ srcVar "a" by simp),
      EnvC.lookupTy_insertTy_self]
    rw [mkLamC_apply]
    rw [mkCBinOpC_apply (op := .add)]
    simp only [mkVarC_apply,
      EnvC.lookupTy_insertTy_of_ne _ (show srcVar "x" ≠ srcVar "y" by simp),
      EnvC.lookupTy_insertTy_self, Lifted.bind_up, Flat.bindCPO_val]
    have hm : VMap.merge (DMap.empty : VMapX targetR) DMap.empty = DMap.empty :=
      VMap.merge_empty_left _
    simp only [hm]; rfl
  refine ⟨?_, ?_, by intro h; cases h⟩
  · rw [meaningCodecLitR_of_up hlit]
    simp only [targetR_mkLam, targetR_mkApp, targetR_mkBinOp, targetR_mkVar, targetR_mkInt]
    rw [mkLamR_apply]
    simp only [mkAppR_apply, mkIntR_apply]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply, mkVarR_apply, EnvR.lookupTy_insertTy_self,
      Flat.bindCPO_val, evalBinOpR_add]
    rfl
  · rw [meaningCodecR_of_up hrep]
    rw [mkLamR_apply]
    simp only [mkAppR_apply, mkIntR_apply]
    rw [mkLamR_apply]
    simp only [mkBinOpR_apply, mkVarR_apply,
      EnvR.lookupTy_insertTy_of_ne _
        (show Name.loc [1, 3, 2] ≠ Name.loc [1, 3, 1, 1, 3, 1, 1, 3, 2] by simp),
      EnvR.lookupTy_insertTy_self, Flat.bindCPO_val, evalBinOpR_add]
    rfl

end

end Papers.arxiv_2201_00495
