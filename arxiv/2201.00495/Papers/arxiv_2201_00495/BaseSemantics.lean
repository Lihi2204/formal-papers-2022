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

public import Mathlib.Data.Part
public import Papers.arxiv_2201_00495.RecursiveDomain

/-!
# Extensional `R` Semantics of `Base` (Fig. 3(a)–(c))

This module formalizes the flat-domain and Kleene fixed-point infrastructure together with the
extensional `R` denotational semantics of the target calculus `Base` (§2.1, `main.tex` L426–539,
Fig. 3(a)–(c)) and the virtual-binding materialization combinators `substR`, `bindR`, and
`bindRecR` (§3.1 L847–870, §3.2 L1137–1144).

Intensional `S` semantics (AST and Fig. 3(d) string form) and concrete `Base` evaluations live in
`Papers.arxiv_2201_00495.BaseSemanticsS`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

universe u v w

public section

/-! ### Flat Domain `Flat α` and Bridge to Mathlib `Part α` -/

/-- Discrete (flat) order wrapper on `α`: `a ≤ b ↔ a = b`. -/
@[ext]
structure FlatVal (α : Type u) : Type u where
  /-- Underlying discrete value. -/
  val : α
  deriving DecidableEq, Repr

/-- Discrete partial order on `FlatVal α`. -/
instance instPartialOrderFlatVal {α : Type u} : PartialOrder (FlatVal α) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

/-- Discrete ω-CPO on `FlatVal α`: every chain is constant. -/
instance instOmegaCompletePartialOrderFlatVal {α : Type u} :
    OmegaCompletePartialOrder (FlatVal α) where
  ωSup c := c 0
  le_ωSup c i := (c.monotone (Nat.zero_le i)).symm
  ωSup_le _ _ hx := hx 0

/-- Flat domain `α_⊥` obtained by lifting the discrete ω-CPO `FlatVal α`. -/
public abbrev Flat (α : Type u) : Type u := Lifted (FlatVal α)

/-- Construct a defined value in the flat domain `Flat α`. -/
@[expose] public def Flat.val {α : Type u} (a : α) : Flat α :=
  Lifted.up ⟨a⟩

/-- Characterize `Flat.val` as `Lifted.up ⟨a⟩`. -/
theorem Flat.val_eq_up {α : Type u} (a : α) : Flat.val a = Lifted.up ⟨a⟩ := rfl

/-- Injectivity of `Flat.val`. -/
theorem Flat.val_inj {α : Type u} {a b : α} : Flat.val a = Flat.val b ↔ a = b := by
  constructor
  · intro h; injection h with h'; exact congrArg FlatVal.val h'
  · intro h; rw [h]

/-- Constant maps between ω-CPOs are ω-Scott-continuous. -/
theorem const_ωScottContinuous {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] (b : β) :
    ωScottContinuous (fun _ : α => b) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ _ => le_rfl, fun c => by
    symm; apply le_antisymm
    · exact ωSup_le (c.map ⟨fun _ => b, fun _ _ _ => le_rfl⟩) b (fun _ => le_rfl)
    · exact le_ωSup (c.map ⟨fun _ => b, fun _ _ _ => le_rfl⟩) 0⟩

/-- Pairing two ω-Scott-continuous functions yields an ω-Scott-continuous function. -/
theorem pair_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ]
    {f : α → β} {g : α → γ} (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous (fun a => (f a, g a)) := by
  have hmono : Monotone (fun a => (f a, g a)) :=
    fun _ _ h => Prod.le_def.mpr ⟨hf.monotone h, hg.monotone h⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  change (f (ωSup c), g (ωSup c)) =
    (ωSup ((c.map ⟨fun a => (f a, g a), hmono⟩).map OrderHom.fst),
     ωSup ((c.map ⟨fun a => (f a, g a), hmono⟩).map OrderHom.snd))
  rw [hf.map_ωSup c, hg.map_ωSup c]; rfl

/-- Strict bind from a flat domain `Flat α` into any pointed type `β`. -/
@[expose] public def Flat.bindCPO {α : Type u} {β : Type v} [Bot β]
    (x : Flat α) (f : α → β) : β :=
  match x with
  | .bot => ⊥
  | .up a => f a.val

@[simp]
theorem Flat.bindCPO_bot {α : Type u} {β : Type v} [Bot β] (f : α → β) :
    Flat.bindCPO (Lifted.bot : Flat α) f = ⊥ := rfl

/-- Strictness of `Flat.bindCPO` on `⊥`. -/
theorem Flat.bindCPO_bot_eq {α : Type u} {β : Type v} [Bot β] (f : α → β) :
    Flat.bindCPO (⊥ : Flat α) f = ⊥ := rfl

@[simp]
theorem Flat.bindCPO_val {α : Type u} {β : Type v} [Bot β] (a : α) (f : α → β) :
    Flat.bindCPO (Flat.val a) f = f a := rfl

/-- Evaluation of `Flat.bindCPO` on `Lifted.up a`. -/
theorem Flat.bindCPO_up {α : Type u} {β : Type v} [Bot β] (a : FlatVal α) (f : α → β) :
    Flat.bindCPO (Lifted.up a) f = f a.val := rfl

/-- `Flat.bindCPO` is ω-Scott-continuous when both its scrutinee and every branch are
ω-Scott-continuous. -/
theorem Flat.bindCPO_ωScottContinuous {γ : Type u} {α : Type v} {β : Type w}
    [OmegaCompletePartialOrder γ] [OmegaCompletePartialOrder β] [OrderBot β]
    {x : γ → Flat α} {f : γ → α → β}
    (hx : ωScottContinuous x) (hf : ∀ a, ωScottContinuous (fun g => f g a)) :
    ωScottContinuous (fun g => Flat.bindCPO (x g) (f g)) := by
  have hmono : Monotone (fun g => Flat.bindCPO (x g) (f g)) := by
    intro g₁ g₂ hle
    have hxle := hx.monotone hle
    change Flat.bindCPO (x g₁) (f g₁) ≤ Flat.bindCPO (x g₂) (f g₂)
    cases h1 : x g₁ with
    | bot => exact bot_le
    | up a₁ =>
      cases h2 : x g₂ with
      | bot => rw [h1, h2] at hxle; exact False.elim hxle
      | up a₂ =>
        rw [h1, h2] at hxle
        have ha : a₁ = a₂ := hxle
        subst ha
        exact (hf a₁.val).monotone hle
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let xC : Chain (Flat α) := c.map ⟨x, hx.monotone⟩
  rw [hx.map_ωSup]
  by_cases hall : ∀ i, xC i = Lifted.bot
  · have hbot : ωSup xC = Lifted.bot := Lifted.ωSup_of_all_bot hall
    rw [hbot, Flat.bindCPO_bot]
    symm; apply le_antisymm
    · apply ωSup_le; intro i
      change Flat.bindCPO (x (c i)) (f (c i)) ≤ ⊥
      have hi : x (c i) = Lifted.bot := hall i
      rw [hi, Flat.bindCPO_bot]
    · exact bot_le
  · classical
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    cases h0 : xC i₀ with
    | bot => exact absurd h0 hi₀
    | up a₀ =>
      have htail : ∀ j, xC (i₀ + j) = Lifted.up a₀ := fun j => by
        have hle : xC i₀ ≤ xC (i₀ + j) := xC.monotone (Nat.le_add_right i₀ j)
        rw [h0] at hle
        cases hj : xC (i₀ + j) with
        | bot => rw [hj] at hle; exact False.elim hle
        | up aj =>
          rw [hj] at hle
          have heq : a₀ = aj := hle
          rw [← heq]
      let constA : Chain (FlatVal α) := ⟨fun _ => a₀, fun _ _ _ => rfl⟩
      have hsup : ωSup xC = Lifted.up a₀ :=
        Lifted.ωSup_eq_up_of_tail (c := xC) i₀ constA htail
      rw [hsup]
      change f (ωSup c) a₀.val = ωSup (c.map ⟨fun g => Flat.bindCPO (x g) (f g), hmono⟩)
      rw [(hf a₀.val).map_ωSup]
      apply le_antisymm
      · apply ωSup_le; intro i
        have hle := (c.map ⟨fun g => f g a₀.val, (hf a₀.val).monotone⟩).monotone
          (Nat.le_add_left i i₀)
        have hstep : f (c (i₀ + i)) a₀.val = Flat.bindCPO (x (c (i₀ + i))) (f (c (i₀ + i))) := by
          have hxi : x (c (i₀ + i)) = Lifted.up a₀ := htail i
          rw [hxi]; rfl
        exact le_trans hle (by
          change f (c (i₀ + i)) a₀.val ≤ _
          rw [hstep]
          exact le_ωSup (c.map ⟨fun g => Flat.bindCPO (x g) (f g), hmono⟩) (i₀ + i))
      · apply ωSup_le; intro i
        change Flat.bindCPO (x (c i)) (f (c i)) ≤ _
        cases hxi : x (c i) with
        | bot => exact bot_le
        | up ai =>
          have hle : Lifted.up ai ≤ Lifted.up a₀ := by
            rw [← hxi, ← hsup]; exact le_ωSup xC i
          have heq : ai = a₀ := hle
          subst heq
          exact le_ωSup (c.map ⟨fun g => f g ai.val, (hf ai.val).monotone⟩) i

/-- Order isomorphism between our computable flat domain `Flat α` and Mathlib's `Part α`. -/
noncomputable def flatEquivPart (α : Type u) : Flat α ≃o Part α where
  toFun
    | .bot => Part.none
    | .up a => Part.some a.val
  invFun p := by
    classical
    exact if h : p.Dom then Flat.val (p.get h) else Lifted.bot
  left_inv x := by
    classical
    cases x with
    | bot => simp
    | up a => simp [Flat.val]
  right_inv p := by
    classical
    by_cases h : p.Dom
    · simp only [dite_eq_left h, Flat.val]
      exact Part.some_get h
    · simp only [dite_eq_right h]
      exact (Part.eq_none_iff'.mpr h).symm
  map_rel_iff' {x y} := by
    cases x with
    | bot =>
      cases y with
      | bot => exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
      | up b =>
        exact ⟨fun _ => bot_le, fun _ _ hx => False.elim hx.1⟩
    | up a =>
      cases y with
      | bot =>
        exact ⟨fun h => False.elim (h a.val (Part.mem_some a.val)).1,
          fun h => False.elim h⟩
      | up b =>
        constructor
        · intro h
          have hb : a.val ∈ Part.some b.val := h a.val (Part.mem_some a.val)
          rw [Part.mem_some_iff] at hb
          exact FlatVal.ext hb
        · intro h
          have heq : a = b := h
          subst heq; exact le_rfl

/-! ### Parametric Kleene Least Fixed Point -/

/-- Kleene least fixed point of a parametric ω-Scott-continuous operator `F : α → β → β`. -/
noncomputable def kleeneFix {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder β] [OrderBot β]
    (F : α → β → β) (hF : ∀ a, ωScottContinuous (F a)) (a : α) : β :=
  let hom : β →𝒄 β := ContinuousHom.ofFun (F a) (hF a)
  ωSup (fixedPoints.iterateChain hom.toOrderHom ⊥ bot_le)

/-- Fixed-point unfolding equation `F a (kleeneFix F hF a) = kleeneFix F hF a`. -/
theorem kleeneFix_eq {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder β] [OrderBot β]
    (F : α → β → β) (hF : ∀ a, ωScottContinuous (F a)) (a : α) :
    F a (kleeneFix F hF a) = kleeneFix F hF a :=
  fixedPoints.ωSup_iterate_mem_fixedPoint (ContinuousHom.ofFun (F a) (hF a)) ⊥ bot_le

/-- Leastness of `kleeneFix` among all prefixed points `F a b ≤ b`. -/
theorem kleeneFix_le_prefixed {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder β] [OrderBot β]
    (F : α → β → β) (hF : ∀ a, ωScottContinuous (F a)) (a : α) {b : β} (hb : F a b ≤ b) :
    kleeneFix F hF a ≤ b :=
  fixedPoints.ωSup_iterate_le_prefixedPoint (ContinuousHom.ofFun (F a) (hF a)) ⊥ bot_le hb bot_le

/-- `n`-th Kleene iterate `F^[n] ⊥` lies below `kleeneFix F hF a`. -/
theorem iterate_le_kleeneFix {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder β] [OrderBot β]
    (F : α → β → β) (hF : ∀ a, ωScottContinuous (F a)) (a : α) (n : ℕ) :
    (F a)^[n] ⊥ ≤ kleeneFix F hF a :=
  le_ωSup (fixedPoints.iterateChain (ContinuousHom.ofFun (F a) (hF a)).toOrderHom ⊥ bot_le) n

/-- Parametric Kleene least fixed points preserve ω-Scott-continuity in the parameter `a`. -/
theorem kleeneFix_ωScottContinuous {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OrderBot β]
    (F : α → β → β)
    (hF : ωScottContinuous (fun p : α × β => F p.1 p.2))
    (hFb : ∀ a, ωScottContinuous (F a)) :
    ωScottContinuous (kleeneFix F hFb) := by
  have hiter_cont : ∀ n : ℕ, ωScottContinuous (fun a : α => (F a)^[n] ⊥) := by
    intro n; induction n with
    | zero => exact const_ωScottContinuous ⊥
    | succ n ih =>
      have hpair : ωScottContinuous (fun a : α => (a, (F a)^[n] ⊥)) :=
        pair_ωScottContinuous ωScottContinuous.id ih
      have hcomp := hF.comp hpair
      have heq : (fun a : α => (F a)^[n + 1] ⊥) = (fun a => F a ((F a)^[n] ⊥)) := by
        funext a; exact Function.iterate_succ_apply' (F a) n ⊥
      rw [heq]; exact hcomp
  have hmono : Monotone (kleeneFix F hFb) := fun a₁ a₂ ha => by
    apply ωSup_le; intro n
    exact le_trans ((hiter_cont n).monotone ha) (iterate_le_kleeneFix F hFb a₂ n)
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => le_antisymm ?_ ?_⟩
  · apply ωSup_le; intro n
    change (F (ωSup c))^[n] ⊥ ≤ _
    rw [(hiter_cont n).map_ωSup c]
    apply ωSup_le; intro i
    exact le_trans (iterate_le_kleeneFix F hFb (c i) n)
      (le_ωSup (c.map ⟨kleeneFix F hFb, hmono⟩) i)
  · apply ωSup_le; intro i
    exact hmono (le_ωSup c i)

/-! ### Extensional `R` Semantics of `Base` (§2.1, Fig. 3(c)) -/

/-- Bundled pointed ω-CPO carrier used to define `TR : BaseTy → Type` simultaneously with its
`OmegaCompletePartialOrder` and `OrderBot` structure. -/
structure PointedCPO : Type 1 where
  /-- Underlying domain type. -/
  carrier : Type
  /-- ω-CPO structure on `carrier`. -/
  cpo : OmegaCompletePartialOrder carrier
  /-- Least element on `carrier`. -/
  bot : @OrderBot carrier cpo.toPartialOrder.toLE

/-- Recursive pointed ω-CPO interpretation of `Base` types (`main.tex` L437–443). -/
@[reducible, expose] public noncomputable def baseDom : BaseTy → PointedCPO
  | .int => ⟨Flat ℤ, inferInstance, inferInstance⟩
  | .bool => ⟨Flat Bool, inferInstance, inferInstance⟩
  | .arrow t₁ t₂ =>
    let d₁ := baseDom t₁
    let d₂ := baseDom t₂
    let _ := d₁.cpo
    let _ := d₂.cpo
    let _ := d₂.bot
    ⟨d₁.carrier →𝒄 d₂.carrier, inferInstance,
      { bot := ContinuousHom.const ⊥, bot_le := fun _ _ => bot_le }⟩

/-- Semantic domain `T_R[t]` for `Base` types (`main.tex` L437–443). -/
public abbrev TR (t : BaseTy) : Type := (baseDom t).carrier

/-- ω-CPO instance on `TR t`. -/
noncomputable instance instOmegaCompletePartialOrderTR (t : BaseTy) :
    OmegaCompletePartialOrder (TR t) :=
  (baseDom t).cpo

/-- Bottom element instance on `TR t`. -/
noncomputable instance instOrderBotTR (t : BaseTy) : OrderBot (TR t) :=
  (baseDom t).bot

/-- Dynamically typed `Base` runtime value `Σ t : BaseTy, TR t` stored in `EnvR`. -/
structure ValR : Type where
  /-- Runtime type tag. -/
  ty : BaseTy
  /-- Semantic value at type `ty`. -/
  val : TR ty

/-- Extensionality for `ValR`. -/
theorem ValR.ext {a b : ValR} (hty : a.ty = b.ty) (hval : hty ▸ a.val = b.val) : a = b := by
  cases a; cases b; dsimp only at hty hval; subst hty; subst hval; rfl

/-- Same-type partial order on `ValR`. -/
@[expose] public def ValR.le (a b : ValR) : Prop :=
  ∃ h : a.ty = b.ty, h ▸ a.val ≤ b.val

instance instPartialOrderValR : PartialOrder ValR where
  le := ValR.le
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with ⟨ht1, hv1⟩
    rcases h2 with ⟨ht2, hv2⟩
    refine ⟨ht1.trans ht2, ?_⟩
    cases a; cases b; cases c; dsimp only at ht1 ht2 hv1 hv2
    subst ht1; subst ht2; exact le_trans hv1 hv2
  le_antisymm a b h1 h2 := by
    rcases h1 with ⟨ht1, hv1⟩
    rcases h2 with ⟨ht2, hv2⟩
    cases a; cases b; dsimp only at ht1 ht2 hv1 hv2
    subst ht1; exact congrArg (ValR.mk _) (le_antisymm hv1 hv2)

/-- Cast monotonicity helper for `ValR` chains. -/
theorem valR_cast_le {a b c : ValR} (hab : a.ty = b.ty) (hac : a.ty = c.ty)
    (hbc : b ≤ c) : hab.symm ▸ b.val ≤ hac.symm ▸ c.val := by
  rcases hbc with ⟨ht, hv⟩
  cases a; cases b; cases c; dsimp only at hab hac ht hv
  subst hab; subst ht; exact hv

/-- Value chain extracted from a `ValR` chain at the constant type tag `(c 0).ty`. -/
@[expose] public def ValR.chainVal (c : Chain ValR) : Chain (TR (c 0).ty) where
  toFun i := (c.monotone (Nat.zero_le i)).1.symm ▸ (c i).val
  monotone' i j hij :=
    valR_cast_le (c.monotone (Nat.zero_le i)).1 (c.monotone (Nat.zero_le j)).1 (c.monotone hij)

/-- ω-supremum on `ValR` along a chain of constant type tag `(c 0).ty`. -/
@[expose] public noncomputable def ValR.ωSupImpl (c : Chain ValR) : ValR :=
  ⟨(c 0).ty, ωSup (ValR.chainVal c)⟩

noncomputable instance instOmegaCompletePartialOrderValR : OmegaCompletePartialOrder ValR where
  ωSup := ValR.ωSupImpl
  le_ωSup c i := ⟨(c.monotone (Nat.zero_le i)).1.symm, le_ωSup (ValR.chainVal c) i⟩
  ωSup_le c x hx := by
    have h0 : (c 0).ty = x.ty := (hx 0).1
    refine ⟨h0, ?_⟩
    cases x with
    | mk tx vx =>
      dsimp only at h0; subst h0
      apply ωSup_le; intro i
      exact valR_cast_le (c := ValR.mk (c 0).ty vx) (c.monotone (Nat.zero_le i)).1 rfl (hx i)

/-- Finite runtime environment `Env_R = Nom ↣ T_R[t]` (`main.tex` L470). -/
public abbrev EnvR : Type := DMap Name ValR

/-- Typed lookup `ρ(x)` at expected type `t`, returning `⊥` if unbound or mismatched. -/
@[expose] public noncomputable def EnvR.lookupTy (ρ : EnvR) (x : Name) (t : BaseTy) : TR t :=
  match ρ.lookup x with
  | some v => if h : v.ty = t then h ▸ v.val else ⊥
  | none => ⊥

/-- Typed extension `ρ[x ↦ (t, v)]`. -/
@[expose] public def EnvR.insertTy (ρ : EnvR) (x : Name) (t : BaseTy) (v : TR t) : EnvR :=
  ρ.insert x ⟨t, v⟩

/-- Typed lookup after inserting at the same key returns the inserted value. -/
@[simp]
theorem EnvR.lookupTy_insertTy_self (ρ : EnvR) (x : Name) (t : BaseTy) (v : TR t) :
    (ρ.insertTy x t v).lookupTy x t = v := by
  simp [EnvR.lookupTy, EnvR.insertTy]

/-- Typed lookup after inserting at a distinct key is unchanged. -/
theorem EnvR.lookupTy_insertTy_of_ne (ρ : EnvR) {x y : Name} (hne : y ≠ x)
    (t : BaseTy) (v : TR t) (t' : BaseTy) :
    (ρ.insertTy x t v).lookupTy y t' = ρ.lookupTy y t' := by
  simp [EnvR.lookupTy, EnvR.insertTy, DMap.lookup_insert_of_ne hne]

/-- Characterization equation for `EnvR.lookupTy`. -/
theorem EnvR.lookupTy_eq (ρ : EnvR) (x : Name) (t : BaseTy) :
    ρ.lookupTy x t =
      match ρ.lookup x with
      | some v => if h : v.ty = t then h ▸ v.val else ⊥
      | none => ⊥ := rfl

/-- Typed lookup in the empty environment returns `⊥`. -/
@[simp] theorem EnvR.lookupTy_empty (x : Name) (t : BaseTy) :
    EnvR.lookupTy DMap.empty x t = ⊥ := rfl

/-- Raw lookup after `EnvR.insertTy` at the same key. -/
@[simp] theorem EnvR.lookup_insertTy_self (ρ : EnvR) (x : Name) (t : BaseTy) (v : TR t) :
    (ρ.insertTy x t v).lookup x = some ⟨t, v⟩ := by
  simp [EnvR.insertTy]

/-- Raw lookup after `EnvR.insertTy` at a distinct key. -/
theorem EnvR.lookup_insertTy_of_ne (ρ : EnvR) {x y : Name} (hne : y ≠ x)
    (t : BaseTy) (v : TR t) :
    (ρ.insertTy x t v).lookup y = ρ.lookup y := by
  simp [EnvR.insertTy, DMap.lookup_insert_of_ne hne]

/-- Conditional raw lookup after `EnvR.insertTy`. -/
theorem EnvR.lookup_insertTy_eq (ρ : EnvR) (x y : Name) (t : BaseTy) (v : TR t) :
    (ρ.insertTy x t v).lookup y = if y = x then some ⟨t, v⟩ else ρ.lookup y := by
  simp [EnvR.insertTy, DMap.lookup_insert_eq]

/-- Typed lookup when raw lookup succeeds at matching type. -/
theorem EnvR.lookupTy_of_lookup_some {ρ : EnvR} {x : Name} {t : BaseTy} {v : TR t}
    (h : ρ.lookup x = some ⟨t, v⟩) : ρ.lookupTy x t = v := by
  simp [EnvR.lookupTy, h]

/-- Typed lookup when raw lookup returns `none`. -/
theorem EnvR.lookupTy_of_lookup_none {ρ : EnvR} {x : Name} {t : BaseTy}
    (h : ρ.lookup x = none) : ρ.lookupTy x t = ⊥ := by
  simp [EnvR.lookupTy, h]

private theorem valR_eqRec_eqRec {a b c : BaseTy} (hab : a = b) (hac : a = c)
    (hbc : b = c) (v : TR b) : hac ▸ (hab.symm ▸ v) = hbc ▸ v := by
  subst hab; subst hbc; rfl

private theorem valR_cast_of_eq {x : ValR} {t : BaseTy} {v : TR t}
    (hx : x = ⟨t, v⟩) (ht : x.ty = t) : ht ▸ x.val = v := by
  subst hx; rfl

/-- `EnvR.lookupTy` is ω-Scott-continuous in `ρ`. -/
theorem EnvR.lookupTy_ωScottContinuous (x : Name) (t : BaseTy) :
    ωScottContinuous (fun ρ : EnvR => ρ.lookupTy x t) := by
  have hmono : Monotone (fun ρ : EnvR => ρ.lookupTy x t) := by
    intro ρ₁ ρ₂ hle
    change (match ρ₁.lookup x with | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) ≤
      (match ρ₂.lookup x with | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥)
    cases h1 : ρ₁.lookup x with
    | none => exact bot_le
    | some v₁ =>
      have h2is := (ρ₂.mem_dom x).mp
        (hle.1 ▸ (ρ₁.mem_dom x).mpr (by change (ρ₁.lookup x).isSome; simp [h1]))
      obtain ⟨v₂, h2⟩ := Option.isSome_iff_exists.mp h2is
      rw [show ρ₂.lookup x = some v₂ from h2]
      dsimp only
      obtain ⟨hteq, hval⟩ := hle.2 x v₁ v₂ h1 h2
      split_ifs with ht1 ht2
      · cases v₁; cases v₂; dsimp only at hteq hval ht1 ht2
        subst hteq; subst ht1; exact hval
      · exact absurd (hteq.symm.trans ht1) ht2
      · exact bot_le
      · exact le_rfl
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  by_cases hx0 : x ∈ (c 0).dom
  · have hsup := DMap.lookup_ωSup_of_mem c hx0
    have hi0 := ((c 0).mem_dom x).mp hx0
    obtain ⟨v₀, hv0⟩ := Option.isSome_iff_exists.mp hi0
    have hch0 : DMap.chainAt c x hx0 0 = v₀ := DMap.chainAt_eq_of_lookup c x hx0 0 hv0
    change (match (ωSup c).lookup x with
      | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) = _
    rw [hsup]
    dsimp only
    have htySup : (ωSup (DMap.chainAt c x hx0)).ty = v₀.ty := by
      change (DMap.chainAt c x hx0 0).ty = v₀.ty; rw [hch0]
    by_cases ht : v₀.ty = t
    · have hts : (ωSup (DMap.chainAt c x hx0)).ty = t := htySup.trans ht
      rw [dite_eq_left hts]
      have hcast : ∀ {a : BaseTy} (ha : a = t) (ch : Chain (TR a)),
          ha ▸ ωSup ch = ωSup (ch.map ⟨fun u => ha ▸ u, fun _ _ h => by subst ha; exact h⟩) := by
        intro a ha ch; subst ha; rfl
      have hts0 : (DMap.chainAt c x hx0 0).ty = t := hts
      change hts0 ▸ ωSup (ValR.chainVal (DMap.chainAt c x hx0)) = _
      rw [hcast]
      apply congrArg ωSup; apply Chain.ext; funext i
      have his := ((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0)
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp his
      have hchi := DMap.chainAt_eq_of_lookup c x hx0 i hvi
      have hti : vi.ty = t := by
        have hle : (DMap.chainAt c x hx0 0).ty = (DMap.chainAt c x hx0 i).ty :=
          ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1
        rw [hch0, hchi] at hle
        exact hle.symm.trans ht
      change hts0 ▸ (ValR.chainVal (DMap.chainAt c x hx0) i) =
        match (c i).lookup x with | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥
      rw [show (c i).lookup x = some vi from hvi]; dsimp only; rw [dite_eq_left hti]
      cases vi with
      | mk tyi vali =>
        dsimp only at hti; subst hti
        have hti' : (DMap.chainAt c x hx0 i).ty = tyi := by rw [hchi]
        calc hts0 ▸ (ValR.chainVal (DMap.chainAt c x hx0) i)
            = hti' ▸ (DMap.chainAt c x hx0 i).val :=
              valR_eqRec_eqRec ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1 hts0 hti' _
          _ = vali := valR_cast_of_eq hchi hti'
    · have hts : (ωSup (DMap.chainAt c x hx0)).ty ≠ t := fun h => ht (htySup.symm.trans h)
      rw [dite_eq_right hts]
      symm; apply le_antisymm
      · apply ωSup_le; intro i
        have his := ((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0)
        obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp his
        have hchi := DMap.chainAt_eq_of_lookup c x hx0 i hvi
        have hti : vi.ty ≠ t := by
          have hle : (DMap.chainAt c x hx0 0).ty = (DMap.chainAt c x hx0 i).ty :=
            ((DMap.chainAt c x hx0).monotone (Nat.zero_le i)).1
          rw [hch0, hchi] at hle
          exact fun h => ht (hle.trans h)
        change (match (c i).lookup x with
          | some v => if h : v.ty = t then h ▸ v.val else ⊥
          | none => ⊥) ≤ ⊥
        rw [show (c i).lookup x = some vi from hvi]; dsimp only; rw [dite_eq_right hti]
      · exact bot_le
  · have hsup := DMap.lookup_ωSup_of_not_mem c hx0
    change (match (ωSup c).lookup x with
      | some v => if h : v.ty = t then h ▸ v.val else ⊥ | none => ⊥) = _
    rw [hsup]
    symm; apply le_antisymm
    · apply ωSup_le; intro i
      have hnone : (c i).lookup x = none := by
        cases h : (c i).lookup x with
        | none => rfl
        | some _ =>
          exact absurd ((c.monotone (Nat.zero_le i)).1 ▸ ((c i).mem_dom x).mpr
            (by change ((c i).lookup x).isSome; simp [h])) hx0
      change (match (c i).lookup x with
        | some v => if h : v.ty = t then h ▸ v.val else ⊥
        | none => ⊥) ≤ ⊥
      rw [hnone]
    · exact bot_le

/-- `EnvR.insertTy` is ω-Scott-continuous in `(v, ρ)`. -/
theorem EnvR.insertTy_ωScottContinuous (x : Name) (t : BaseTy) :
    ωScottContinuous (fun p : TR t × EnvR => p.2.insertTy x t p.1) := by
  have hmk : ωScottContinuous (fun p : TR t × EnvR => (ValR.mk t p.1, p.2)) := by
    have hmono : Monotone (fun p : TR t × EnvR => (ValR.mk t p.1, p.2)) :=
      fun _ _ h => ⟨⟨rfl, h.1⟩, h.2⟩
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨hmono, fun c => ?_⟩
    let outC : Chain (ValR × EnvR) := c.map ⟨fun p => (ValR.mk t p.1, p.2), hmono⟩
    change (ValR.mk t (ωSup (c.map OrderHom.fst)), ωSup (c.map OrderHom.snd)) =
      (ωSup (outC.map OrderHom.fst), ωSup (outC.map OrderHom.snd))
    rfl
  exact (DMap.insert_ωScottContinuous x).comp hmk

/-- Environment alias substitution `ρ[n' ↦ ρ(n) | n' ∈ aliases]` (`main.tex` L867–868). -/
@[expose] public def substEnvR (n : Name) (aliases : Finset Name) (ρ : EnvR) : EnvR :=
  match ρ.lookup n with
  | none => ρ
  | some v =>
    { toFun := fun x => if x ∈ aliases then some v else ρ.lookup x
      dom := aliases ∪ ρ.dom
      mem_dom := fun x => by
        by_cases hx : x ∈ aliases
        · simp [hx]
        · simp [hx, ρ.mem_dom_iff_lookup] }

/-- Lookup law for `substEnvR` at an aliased name `x ∈ aliases`. -/
theorem substEnvR_lookup_of_mem {n x : Name} {aliases : Finset Name} {ρ : EnvR} {v : ValR}
    (hn : ρ.lookup n = some v) (hx : x ∈ aliases) :
    (substEnvR n aliases ρ).lookup x = some v := by
  unfold substEnvR
  rw [hn, ← DMap.toFun_eq_lookup]
  simp [hx]

/-- Lookup law for `substEnvR` at a non-aliased name `x ∉ aliases`. -/
theorem substEnvR_lookup_of_not_mem {n x : Name} {aliases : Finset Name} {ρ : EnvR}
    (hx : x ∉ aliases) :
    (substEnvR n aliases ρ).lookup x = ρ.lookup x := by
  unfold substEnvR
  cases ρ.lookup n with
  | none => rfl
  | some v =>
    rw [← DMap.toFun_eq_lookup]
    simp [hx]

/-- `substEnvR` is the identity when `n` is unbound in `ρ`. -/
theorem substEnvR_of_lookup_none {n : Name} {aliases : Finset Name} {ρ : EnvR}
    (h : ρ.lookup n = none) : substEnvR n aliases ρ = ρ := by
  simp [substEnvR, h]

/-- `substEnvR` leaves the empty environment unchanged. -/
@[simp] theorem substEnvR_empty (n : Name) (aliases : Finset Name) :
    substEnvR n aliases DMap.empty = DMap.empty := rfl

/-- Typed lookup law for `substEnvR` at an aliased name `x ∈ aliases`. -/
theorem substEnvR_lookupTy_of_mem {n x : Name} {aliases : Finset Name} {ρ : EnvR}
    {t : BaseTy} {v : TR t} (hn : ρ.lookup n = some ⟨t, v⟩) (hx : x ∈ aliases) :
    (substEnvR n aliases ρ).lookupTy x t = v :=
  EnvR.lookupTy_of_lookup_some (substEnvR_lookup_of_mem hn hx)

/-- Typed lookup law for `substEnvR` at a non-aliased name `x ∉ aliases`. -/
theorem substEnvR_lookupTy_of_not_mem {n x : Name} {aliases : Finset Name} {ρ : EnvR}
    {t : BaseTy} (hx : x ∉ aliases) :
    (substEnvR n aliases ρ).lookupTy x t = ρ.lookupTy x t := by
  simp [EnvR.lookupTy, substEnvR_lookup_of_not_mem hx]

/-- `substEnvR n aliases` is ω-Scott-continuous in `ρ`. -/
theorem substEnvR_ωScottContinuous (n : Name) (aliases : Finset Name) :
    ωScottContinuous (substEnvR n aliases) := by
  have hmono : Monotone (substEnvR n aliases) := by
    intro ρ₁ ρ₂ hle
    unfold substEnvR
    cases h1 : ρ₁.lookup n with
    | none =>
      cases h2 : ρ₂.lookup n with
      | none => exact hle
      | some _ =>
        exact absurd
          ((ρ₁.mem_dom n).mp (hle.1.symm ▸ (ρ₂.mem_dom n).mpr
            (by change (ρ₂.lookup n).isSome; simp [h2])))
          (by change ¬(ρ₁.lookup n).isSome; simp [h1])
    | some v₁ =>
      have h2is := (ρ₂.mem_dom n).mp
        (hle.1 ▸ (ρ₁.mem_dom n).mpr (by change (ρ₁.lookup n).isSome; simp [h1]))
      obtain ⟨v₂, h2⟩ := Option.isSome_iff_exists.mp h2is
      rw [show ρ₂.lookup n = some v₂ from h2]
      refine ⟨by change aliases ∪ ρ₁.dom = aliases ∪ ρ₂.dom; rw [hle.1], fun x a₁ a₂ ha1 ha2 => ?_⟩
      change (if x ∈ aliases then some v₁ else ρ₁.lookup x) = some a₁ at ha1
      change (if x ∈ aliases then some v₂ else ρ₂.lookup x) = some a₂ at ha2
      by_cases hx : x ∈ aliases
      · simp only [hx, ↓reduceIte, Option.some.injEq] at ha1 ha2
        subst ha1; subst ha2; exact hle.2 n v₁ v₂ h1 h2
      · simp only [hx, ↓reduceIte] at ha1 ha2
        exact hle.2 x a₁ a₂ ha1 ha2
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply DMap.ext_lookup; intro x
  let outC : Chain EnvR := c.map ⟨substEnvR n aliases, hmono⟩
  by_cases hn0 : n ∈ (c 0).dom
  · have hnSup : (ωSup c).lookup n = some (ωSup (DMap.chainAt c n hn0)) :=
      DMap.lookup_ωSup_of_mem c hn0
    by_cases hx : x ∈ aliases
    · rw [substEnvR_lookup_of_mem hnSup hx]
      have hxOut : x ∈ (outC 0).dom := by
        obtain ⟨v₀, hv0⟩ := Option.isSome_iff_exists.mp (((c 0).mem_dom n).mp hn0)
        change x ∈ (substEnvR n aliases (c 0)).dom
        simp [substEnvR, show (c 0).lookup n = some v₀ from hv0, hx]
      rw [DMap.lookup_ωSup_of_mem outC hxOut]
      congr 1; apply congrArg ωSup; apply Chain.ext; funext i
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp
        (((c i).mem_dom n).mp ((c.monotone (Nat.zero_le i)).1 ▸ hn0))
      rw [DMap.chainAt_eq_of_lookup c n hn0 i hvi]
      exact (DMap.chainAt_eq_of_lookup outC x hxOut i
        (substEnvR_lookup_of_mem (show (c i).lookup n = some vi from hvi) hx)).symm
    · rw [substEnvR_lookup_of_not_mem hx]
      by_cases hx0 : x ∈ (c 0).dom
      · have hxOut : x ∈ (outC 0).dom := by
          obtain ⟨v₀, hv0⟩ := Option.isSome_iff_exists.mp (((c 0).mem_dom n).mp hn0)
          change x ∈ (substEnvR n aliases (c 0)).dom
          simp [substEnvR, show (c 0).lookup n = some v₀ from hv0, hx0]
        rw [DMap.lookup_ωSup_of_mem c hx0, DMap.lookup_ωSup_of_mem outC hxOut]
        congr 1; apply congrArg ωSup; apply Chain.ext; funext i
        obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp
          (((c i).mem_dom x).mp ((c.monotone (Nat.zero_le i)).1 ▸ hx0))
        rw [DMap.chainAt_eq_of_lookup c x hx0 i hvi]
        exact (DMap.chainAt_eq_of_lookup outC x hxOut i
          ((substEnvR_lookup_of_not_mem hx).trans hvi)).symm
      · have hxOut : x ∉ (outC 0).dom := by
          obtain ⟨v₀, hv0⟩ := Option.isSome_iff_exists.mp (((c 0).mem_dom n).mp hn0)
          change x ∉ (substEnvR n aliases (c 0)).dom
          simp [substEnvR, show (c 0).lookup n = some v₀ from hv0, hx, hx0]
        rw [DMap.lookup_ωSup_of_not_mem c hx0, DMap.lookup_ωSup_of_not_mem outC hxOut]
  · have hnSup : (ωSup c).lookup n = none := DMap.lookup_ωSup_of_not_mem c hn0
    have hnone_i : ∀ i, substEnvR n aliases (c i) = c i := fun i => by
      have hni : (c i).lookup n = none := by
        cases h : (c i).lookup n with
        | none => rfl
        | some _ =>
          exact absurd ((c.monotone (Nat.zero_le i)).1 ▸ ((c i).mem_dom n).mpr
            (by change ((c i).lookup n).isSome; simp [h])) hn0
      simp [substEnvR, hni]
    have hEqC : outC = c := by apply Chain.ext; funext i; exact hnone_i i
    change (substEnvR n aliases (ωSup c)).lookup x = (ωSup outC).lookup x
    rw [hEqC]
    simp [substEnvR, hnSup]

/-- Denotation of a `Base` expression of type `t` under `R` semantics:
`D_R[t] = Env_R →_c (Loc → T_R[t])` (`main.tex` L467). -/
@[ext]
structure DR (t : BaseTy) : Type where
  /-- Underlying ω-Scott-continuous map from runtime environments to location-indexed values. -/
  toHom : EnvR →𝒄 (Loc → TR t)

/-- Function coercion `d ρ ℓ` for `d : DR t`. -/
instance instCoeFunDR (t : BaseTy) : CoeFun (DR t) (fun _ => EnvR → Loc → TR t) where
  coe d := fun ρ ℓ => d.toHom ρ ℓ

/-- Partial order on `DR t`. -/
instance instPartialOrderDR (t : BaseTy) : PartialOrder (DR t) where
  le a b := a.toHom ≤ b.toHom
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := DR.ext (le_antisymm h1 h2)

/-- Bottom element of `DR t`. -/
noncomputable instance instOrderBotDR (t : BaseTy) : OrderBot (DR t) where
  bot := ⟨ContinuousHom.const (fun _ => ⊥)⟩
  bot_le _ _ _ := bot_le

/-- ω-CPO instance on `DR t`. -/
noncomputable instance instOmegaCompletePartialOrderDR (t : BaseTy) :
    OmegaCompletePartialOrder (DR t) :=
  OmegaCompletePartialOrder.lift ⟨DR.toHom, fun _ _ h => h⟩
    (fun c => ⟨ωSup (c.map ⟨DR.toHom, fun _ _ h => h⟩)⟩)
    (fun _ _ h => h) (fun _ => rfl)

/-- Dynamically typed `Base` denotation `Σ t : BaseTy, DR t` stored in virtual bindings for `R`. -/
structure DynDR : Type where
  /-- Base type of the generated code expression. -/
  ty : BaseTy
  /-- Denotation of the generated code expression in `DR ty`. -/
  denot : DR ty

/-- Extensionality for `DynDR`. -/
theorem DynDR.ext {a b : DynDR} (hty : a.ty = b.ty) (hd : hty ▸ a.denot = b.denot) : a = b := by
  cases a; cases b; dsimp only at hty hd; subst hty; subst hd; rfl

/-- Same-type partial order on `DynDR`. -/
@[expose] public def DynDR.le (a b : DynDR) : Prop :=
  ∃ h : a.ty = b.ty, h ▸ a.denot ≤ b.denot

instance instPartialOrderDynDR : PartialOrder DynDR where
  le := DynDR.le
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with ⟨ht1, hd1⟩
    rcases h2 with ⟨ht2, hd2⟩
    refine ⟨ht1.trans ht2, ?_⟩
    cases a; cases b; cases c; dsimp only at ht1 ht2 hd1 hd2
    subst ht1; subst ht2; exact le_trans hd1 hd2
  le_antisymm a b h1 h2 := by
    rcases h1 with ⟨ht1, hd1⟩
    rcases h2 with ⟨ht2, hd2⟩
    cases a; cases b; dsimp only at ht1 ht2 hd1 hd2
    subst ht1; exact congrArg (DynDR.mk _) (le_antisymm hd1 hd2)

/-- Cast monotonicity helper for `DynDR` chains. -/
theorem dynDR_cast_le {a b c : DynDR} (hab : a.ty = b.ty) (hac : a.ty = c.ty)
    (hbc : b ≤ c) : hab.symm ▸ b.denot ≤ hac.symm ▸ c.denot := by
  rcases hbc with ⟨ht, hv⟩
  cases a; cases b; cases c; dsimp only at hab hac ht hv
  subst hab; subst ht; exact hv

/-- Denotation chain extracted from a `DynDR` chain at the constant type tag `(c 0).ty`. -/
@[expose] public def DynDR.chainDenot (c : Chain DynDR) : Chain (DR (c 0).ty) where
  toFun i := (c.monotone (Nat.zero_le i)).1.symm ▸ (c i).denot
  monotone' i j hij :=
    dynDR_cast_le (c.monotone (Nat.zero_le i)).1 (c.monotone (Nat.zero_le j)).1 (c.monotone hij)

/-- ω-supremum on `DynDR` along a chain of constant type tag. -/
@[expose] public noncomputable def DynDR.ωSupImpl (c : Chain DynDR) : DynDR :=
  ⟨(c 0).ty, ωSup (DynDR.chainDenot c)⟩

noncomputable instance instOmegaCompletePartialOrderDynDR : OmegaCompletePartialOrder DynDR where
  ωSup := DynDR.ωSupImpl
  le_ωSup c i := ⟨(c.monotone (Nat.zero_le i)).1.symm, le_ωSup (DynDR.chainDenot c) i⟩
  ωSup_le c x hx := by
    have h0 : (c 0).ty = x.ty := (hx 0).1
    refine ⟨h0, ?_⟩
    cases x with
    | mk tx vx =>
      dsimp only at h0; subst h0
      apply ωSup_le; intro i
      exact dynDR_cast_le (c := DynDR.mk (c 0).ty vx) (c.monotone (Nat.zero_le i)).1 rfl (hx i)

/-! ### `mk` Semantic Combinators for `R` (Fig. 3(b)–(c)) -/

/-- Helper to construct a `DR t` from a function continuous at every fixed location `ℓ`. -/
@[expose] public noncomputable def DR.ofFun {t : BaseTy} (f : EnvR → Loc → TR t)
    (hf : ∀ ℓ, ωScottContinuous (fun ρ => f ρ ℓ)) : DR t :=
  ⟨ContinuousHom.ofFun f (by
    apply ωScottContinuous.of_monotone_map_ωSup
    refine ⟨fun ρ₁ ρ₂ h ℓ => (hf ℓ).monotone h, fun c => ?_⟩
    funext ℓ
    exact (hf ℓ).map_ωSup c)⟩

/-- Evaluation equation for `DR.ofFun`. -/
theorem DR.ofFun_apply {t : BaseTy} (f : EnvR → Loc → TR t)
    (hf : ∀ ℓ, ωScottContinuous (fun ρ => f ρ ℓ)) (ρ : EnvR) (ℓ : Loc) :
    DR.ofFun f hf ρ ℓ = f ρ ℓ := rfl

/-- Evaluation of any `d : DR t` at a fixed location `ℓ` is ω-Scott-continuous in `ρ`. -/
theorem DR.eval_ωScottContinuous {t : BaseTy} (d : DR t) (ℓ : Loc) :
    ωScottContinuous (fun ρ : EnvR => d ρ ℓ) :=
  ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => Pi.le_def.mp (d.toHom.monotone h) ℓ,
     fun c => congrFun (d.toHom.ωScottContinuous.map_ωSup c) ℓ⟩

/-- Variable reference `mkvar x = λρ ℓ. ρ(x)` (Fig. 3(b), L522). -/
@[expose] public noncomputable def mkVarR (x : Name) (t : BaseTy) : DR t :=
  DR.ofFun (fun ρ _ => ρ.lookupTy x t) (fun _ => EnvR.lookupTy_ωScottContinuous x t)

/-- Integer literal `mkint_R i = λρ ℓ. i` (Fig. 3(c), L525). -/
@[expose] public noncomputable def mkIntR (n : ℤ) : DR .int :=
  DR.ofFun (fun _ _ => Flat.val n) (fun _ => const_ωScottContinuous (Flat.val n))

/-- Boolean literal `mkbool_R b = λρ ℓ. b`. -/
@[expose] public noncomputable def mkBoolR (b : Bool) : DR .bool :=
  DR.ofFun (fun _ _ => Flat.val b) (fun _ => const_ωScottContinuous (Flat.val b))

/-- Unary primitive semantics (`succ`). -/
@[expose] public noncomputable def mkUnOpR (op : BaseUnOp) (d : DR .int) : DR .int :=
  DR.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d ρ (1 :: ℓ)) fun a =>
      match op with
      | .succ => Flat.val (a + 1))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d.eval_ωScottContinuous (1 :: ℓ)) fun _ =>
      const_ωScottContinuous _)

/-- Primitive binary operation evaluation (guarding division by zero to `⊥`). -/
@[expose] public noncomputable def evalBinOpR : (op : BaseBinOp) → ℤ → ℤ → TR op.retTy
  | .add, a, b => Flat.val (a + b)
  | .sub, a, b => Flat.val (a - b)
  | .mul, a, b => Flat.val (a * b)
  | .div, a, b => if b = 0 then ⊥ else Flat.val (a / b)
  | .eq, a, b => Flat.val (decide (a = b))

@[simp] theorem evalBinOpR_add (a b : ℤ) : evalBinOpR .add a b = Flat.val (a + b) := rfl
@[simp] theorem evalBinOpR_sub (a b : ℤ) : evalBinOpR .sub a b = Flat.val (a - b) := rfl
@[simp] theorem evalBinOpR_mul (a b : ℤ) : evalBinOpR .mul a b = Flat.val (a * b) := rfl
@[simp] theorem evalBinOpR_div (a b : ℤ) :
    evalBinOpR .div a b = if b = 0 then ⊥ else Flat.val (a / b) := rfl
@[simp] theorem evalBinOpR_eq (a b : ℤ) : evalBinOpR .eq a b = Flat.val (decide (a = b)) := rfl

/-- Binary primitive semantics (`+`, `-`, `*`, `/`, `=`; Fig. 3(c) L527–528). -/
@[expose] public noncomputable def mkBinOpR (op : BaseBinOp) (d₁ d₂ : DR .int) : DR op.retTy :=
  DR.ofFun (fun ρ ℓ =>
    Flat.bindCPO (d₁ ρ (1 :: ℓ)) fun a =>
      Flat.bindCPO (d₂ ρ (2 :: ℓ)) fun b => evalBinOpR op a b)
    (fun ℓ => Flat.bindCPO_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) fun a =>
      Flat.bindCPO_ωScottContinuous (d₂.eval_ωScottContinuous (2 :: ℓ)) fun b =>
        const_ωScottContinuous (evalBinOpR op a b))

/-- `EnvR.insertTy` is ω-Scott-continuous in the inserted value for a fixed environment. -/
theorem insertTy_const_env_cont (x : Name) (t : BaseTy) (ρ : EnvR) :
    ωScottContinuous (fun v : TR t => ρ.insertTy x t v) :=
  (EnvR.insertTy_ωScottContinuous x t).comp
    (pair_ωScottContinuous ωScottContinuous.id (const_ωScottContinuous ρ))

/-- `EnvR.insertTy` is ω-Scott-continuous in the environment for a fixed value. -/
theorem insertTy_const_val_cont (x : Name) (t : BaseTy) (v : TR t) :
    ωScottContinuous (fun ρ : EnvR => ρ.insertTy x t v) :=
  (EnvR.insertTy_ωScottContinuous x t).comp
    (pair_ωScottContinuous (const_ωScottContinuous v) ωScottContinuous.id)

/-- Lambda abstraction `mklam_R v d = λρ ℓ. λx. d ρ[v ↦ x] (1::ℓ)` (Fig. 3(c), L530–531). -/
@[expose] public noncomputable def mkLamR (v : Name) {t₁ t₂ : BaseTy} (d : DR t₂) :
    DR (.arrow t₁ t₂) :=
  DR.ofFun (fun ρ ℓ =>
    ContinuousHom.ofFun (fun x : TR t₁ => d (ρ.insertTy v t₁ x) (1 :: ℓ))
      ((d.eval_ωScottContinuous (1 :: ℓ)).comp (insertTy_const_env_cont v t₁ ρ)))
    (fun ℓ => by
      apply ωScottContinuous.of_monotone_map_ωSup
      refine ⟨fun ρ₁ ρ₂ h x =>
        (d.eval_ωScottContinuous (1 :: ℓ)).monotone ((insertTy_const_val_cont v t₁ x).monotone h),
        fun c => ?_⟩
      apply ContinuousHom.ext; intro x
      exact ((d.eval_ωScottContinuous (1 :: ℓ)).comp
        (insertTy_const_val_cont v t₁ x)).map_ωSup c)

/-- Application `mkapp_R d₁ d₂ = λρ ℓ. (d₁ ρ (1::ℓ)) (d₂ ρ (2::ℓ))` (Fig. 3(c), L533–534). -/
@[expose] public noncomputable def mkAppR {t₁ t₂ : BaseTy} (d₁ : DR (.arrow t₁ t₂)) (d₂ : DR t₁) :
    DR t₂ :=
  DR.ofFun (fun ρ ℓ => (d₁ ρ (1 :: ℓ)) (d₂ ρ (2 :: ℓ)))
    (fun ℓ => ContinuousHom.ωScottContinuous_apply
      (d₁.eval_ωScottContinuous (1 :: ℓ)) (d₂.eval_ωScottContinuous (2 :: ℓ)))

/-- Conditional `mkif_R dc dt de`. -/
@[expose] public noncomputable def mkIfR {t : BaseTy} (dc : DR .bool) (dt de : DR t) : DR t :=
  DR.ofFun (fun ρ ℓ =>
    Flat.bindCPO (dc ρ (1 :: ℓ)) fun b => if b then dt ρ (2 :: ℓ) else de ρ (3 :: ℓ))
    (fun ℓ => Flat.bindCPO_ωScottContinuous (dc.eval_ωScottContinuous (1 :: ℓ)) fun b => by
      cases b
      · exact de.eval_ωScottContinuous (3 :: ℓ)
      · exact dt.eval_ωScottContinuous (2 :: ℓ))

/-- Ordinary let-binding `mklet_R v d₁ d₂ = λρ ℓ. d₂ ρ[v ↦ d₁ ρ (1::ℓ)] (2::ℓ)`
(Fig. 3(c), L536–538). -/
@[expose] public noncomputable def mkLetR (v : Name) {t₁ t₂ : BaseTy} (d₁ : DR t₁) (d₂ : DR t₂) :
    DR t₂ :=
  DR.ofFun (fun ρ ℓ => d₂ (ρ.insertTy v t₁ (d₁ ρ (1 :: ℓ))) (2 :: ℓ))
    (fun ℓ => (d₂.eval_ωScottContinuous (2 :: ℓ)).comp
      ((EnvR.insertTy_ωScottContinuous v t₁).comp
        (pair_ωScottContinuous (d₁.eval_ωScottContinuous (1 :: ℓ)) ωScottContinuous.id)))

/-- Evaluation equation for `mkVarR`. -/
theorem mkVarR_apply (x : Name) (t : BaseTy) (ρ : EnvR) (ℓ : Loc) :
    (mkVarR x t).toHom ρ ℓ = ρ.lookupTy x t := rfl

/-- Evaluation equation for `mkIntR`. -/
theorem mkIntR_apply (n : ℤ) (ρ : EnvR) (ℓ : Loc) :
    (mkIntR n).toHom ρ ℓ = Flat.val n := rfl

/-- Evaluation equation for `mkBoolR`. -/
theorem mkBoolR_apply (b : Bool) (ρ : EnvR) (ℓ : Loc) :
    (mkBoolR b).toHom ρ ℓ = Flat.val b := rfl

/-- Evaluation equation for `mkUnOpR`. -/
theorem mkUnOpR_apply (op : BaseUnOp) (d : DR .int) (ρ : EnvR) (ℓ : Loc) :
    (mkUnOpR op d).toHom ρ ℓ =
      Flat.bindCPO (d.toHom ρ (1 :: ℓ)) (fun a => match op with | .succ => Flat.val (a + 1)) := rfl

/-- Evaluation equation for `mkBinOpR`. -/
theorem mkBinOpR_apply (op : BaseBinOp) (d₁ d₂ : DR .int) (ρ : EnvR) (ℓ : Loc) :
    (mkBinOpR op d₁ d₂).toHom ρ ℓ =
      Flat.bindCPO (d₁.toHom ρ (1 :: ℓ))
        (fun a => Flat.bindCPO (d₂.toHom ρ (2 :: ℓ)) (fun b => evalBinOpR op a b)) := rfl

/-- Evaluation equation for `mkLamR`. -/
theorem mkLamR_apply (v : Name) {t₁ t₂ : BaseTy} (d : DR t₂) (ρ : EnvR) (ℓ : Loc) (x : TR t₁) :
    (mkLamR v d).toHom ρ ℓ x = d.toHom (ρ.insertTy v t₁ x) (1 :: ℓ) := rfl

/-- Evaluation equation for `mkAppR`. -/
theorem mkAppR_apply {t₁ t₂ : BaseTy} (d₁ : DR (.arrow t₁ t₂)) (d₂ : DR t₁) (ρ : EnvR) (ℓ : Loc) :
    (mkAppR d₁ d₂).toHom ρ ℓ = (d₁.toHom ρ (1 :: ℓ)) (d₂.toHom ρ (2 :: ℓ)) := rfl

/-- Evaluation equation for `mkIfR`. -/
theorem mkIfR_apply {t : BaseTy} (dc : DR .bool) (dt de : DR t) (ρ : EnvR) (ℓ : Loc) :
    (mkIfR dc dt de).toHom ρ ℓ =
      Flat.bindCPO (dc.toHom ρ (1 :: ℓ))
        (fun b => if b then dt.toHom ρ (2 :: ℓ) else de.toHom ρ (3 :: ℓ)) := rfl

/-- Evaluation equation for `mkLetR`. -/
theorem mkLetR_apply (v : Name) {t₁ t₂ : BaseTy} (d₁ : DR t₁) (d₂ : DR t₂) (ρ : EnvR) (ℓ : Loc) :
    (mkLetR v d₁ d₂).toHom ρ ℓ = d₂.toHom (ρ.insertTy v t₁ (d₁.toHom ρ (1 :: ℓ))) (2 :: ℓ) := rfl

/-! ### Mutually Recursive `mkLetRecR` via Simultaneous Kleene Least Fixed Point -/

/-- Recursive pointed ω-CPO for a list of mutually recursive bindings. -/
@[reducible, expose] public noncomputable def tupleDomR : List (Name × DynDR) → PointedCPO
  | [] => ⟨BottomUnit.{0}, inferInstance, inferInstance⟩
  | (_, d) :: rest =>
    let dr := tupleDomR rest
    let _ := dr.cpo
    let _ := dr.bot
    ⟨TR d.ty × dr.carrier, inferInstance, inferInstance⟩

/-- Product domain of simultaneous runtime values for a list of mutually recursive bindings. -/
public abbrev TupleR (bs : List (Name × DynDR)) : Type := (tupleDomR bs).carrier

/-- ω-CPO instance for `TupleR bs`. -/
noncomputable instance instOmegaCompletePartialOrderTupleR (bs : List (Name × DynDR)) :
    OmegaCompletePartialOrder (TupleR bs) :=
  (tupleDomR bs).cpo

/-- Bottom element instance for `TupleR bs`. -/
noncomputable instance instOrderBotTupleR (bs : List (Name × DynDR)) : OrderBot (TupleR bs) :=
  (tupleDomR bs).bot

/-- Extend runtime environment `ρ` simultaneously with all bindings in `bs` and tuple `vs`. -/
@[expose] public noncomputable def extendTupleR :
    (bs : List (Name × DynDR)) → TupleR bs → EnvR → EnvR
  | [], _, ρ => ρ
  | (x, d) :: rest, (v, vs), ρ => (extendTupleR rest vs ρ).insertTy x d.ty v

@[simp] theorem extendTupleR_nil (u : TupleR []) (ρ : EnvR) :
    extendTupleR [] u ρ = ρ := rfl

@[simp] theorem extendTupleR_cons (x : Name) (d : DynDR) (rest : List (Name × DynDR))
    (p : TupleR ((x, d) :: rest)) (ρ : EnvR) :
    extendTupleR ((x, d) :: rest) p ρ = (extendTupleR rest p.2 ρ).insertTy x d.ty p.1 := by
  cases p; rfl

private theorem extendTupleR_ωScottContinuous (bs : List (Name × DynDR)) :
    ωScottContinuous (fun p : TupleR bs × EnvR => extendTupleR bs p.1 p.2) := by
  induction bs with
  | nil =>
    exact ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h.2, fun _ => rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨x, d⟩
    have h1 : ωScottContinuous (fun p : (TR d.ty × TupleR rest) × EnvR => p.1.1) :=
      ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h.1.1, fun _ => rfl⟩
    have h2 : ωScottContinuous (fun p : (TR d.ty × TupleR rest) × EnvR => (p.1.2, p.2)) :=
      ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => ⟨h.1.2, h.2⟩, fun _ => rfl⟩
    exact (EnvR.insertTy_ωScottContinuous x d.ty).comp (pair_ωScottContinuous h1 (ih.comp h2))

/-- Evaluate every RHS in `bs` inside an already-extended environment `ρ'`. -/
@[expose] public noncomputable def evalTupleR :
    (bs : List (Name × DynDR)) → EnvR → Loc → ℕ → TupleR bs
  | [], _, _, _ => BottomUnit.unit
  | (_, d) :: rest, ρ', ℓ, idx => (d.denot ρ' (idx :: ℓ), evalTupleR rest ρ' ℓ (idx + 1))

@[simp] theorem evalTupleR_nil (ρ' : EnvR) (ℓ : Loc) (idx : ℕ) :
    evalTupleR [] ρ' ℓ idx = BottomUnit.unit := rfl

@[simp] theorem evalTupleR_cons (x : Name) (d : DynDR) (rest : List (Name × DynDR))
    (ρ' : EnvR) (ℓ : Loc) (idx : ℕ) :
    evalTupleR ((x, d) :: rest) ρ' ℓ idx =
      (d.denot ρ' (idx :: ℓ), evalTupleR rest ρ' ℓ (idx + 1)) := rfl

private theorem evalTupleR_ωScottContinuous (bs : List (Name × DynDR)) (ℓ : Loc) (idx : ℕ) :
    ωScottContinuous (fun ρ' : EnvR => evalTupleR bs ρ' ℓ idx) := by
  induction bs generalizing idx with
  | nil => exact const_ωScottContinuous BottomUnit.unit
  | cons hd rest ih =>
    rcases hd with ⟨_, d⟩
    exact pair_ωScottContinuous (d.denot.eval_ωScottContinuous (idx :: ℓ)) (ih (idx + 1))

/-- One-step mutual-recursion functional for `mkLetRecR`. -/
@[expose] public noncomputable def letRecStepR (bs : List (Name × DynDR)) (ℓ : Loc)
    (ρ : EnvR) (vs : TupleR bs) : TupleR bs :=
  evalTupleR bs (extendTupleR bs vs ρ) ℓ 1

/-- Evaluation equation for `letRecStepR`. -/
theorem letRecStepR_eq (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR) (vs : TupleR bs) :
    letRecStepR bs ℓ ρ vs = evalTupleR bs (extendTupleR bs vs ρ) ℓ 1 := rfl

private theorem letRecStepR_ωScottContinuous_joint (bs : List (Name × DynDR)) (ℓ : Loc) :
    ωScottContinuous (fun p : EnvR × TupleR bs => letRecStepR bs ℓ p.1 p.2) := by
  have hswap : ωScottContinuous (fun p : EnvR × TupleR bs => (p.2, p.1)) :=
    ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => ⟨h.2, h.1⟩, fun _ => rfl⟩
  exact (evalTupleR_ωScottContinuous bs ℓ 1).comp ((extendTupleR_ωScottContinuous bs).comp hswap)

/-- `letRecStepR bs ℓ ρ` is ω-Scott-continuous in the recursion tuple `vs`. -/
theorem letRecStepR_ωScottContinuous_vs (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR) :
    ωScottContinuous (letRecStepR bs ℓ ρ) :=
  (letRecStepR_ωScottContinuous_joint bs ℓ).comp
    (pair_ωScottContinuous (const_ωScottContinuous ρ) ωScottContinuous.id)

/-- Simultaneous Kleene least fixed point of mutually recursive bindings `bs`. -/
noncomputable def letRecFixR (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR) : TupleR bs :=
  kleeneFix (letRecStepR bs ℓ) (letRecStepR_ωScottContinuous_vs bs ℓ) ρ

/-- Fixed-point unfolding equation for `letRecFixR`. -/
theorem letRecFixR_eq (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR) :
    letRecStepR bs ℓ ρ (letRecFixR bs ℓ ρ) = letRecFixR bs ℓ ρ :=
  kleeneFix_eq (letRecStepR bs ℓ) (letRecStepR_ωScottContinuous_vs bs ℓ) ρ

/-- Leastness of `letRecFixR` among all prefixed points of `letRecStepR`. -/
theorem letRecFixR_le_prefixed (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR)
    {vs : TupleR bs} (hvs : letRecStepR bs ℓ ρ vs ≤ vs) :
    letRecFixR bs ℓ ρ ≤ vs :=
  kleeneFix_le_prefixed (letRecStepR bs ℓ) (letRecStepR_ωScottContinuous_vs bs ℓ) ρ hvs

/-- Any upper bound on all finite Kleene iterates bounds `letRecFixR` via any continuous
projection `g : TupleR bs → γ`. -/
theorem map_letRecFixR_le {γ : Type*} [OmegaCompletePartialOrder γ]
    (bs : List (Name × DynDR)) (ℓ : Loc) (ρ : EnvR)
    (g : TupleR bs → γ) (hg : ωScottContinuous g) (z : γ)
    (h : ∀ j : ℕ, g ((letRecStepR bs ℓ ρ)^[j] ⊥) ≤ z) :
    g (letRecFixR bs ℓ ρ) ≤ z := by
  unfold letRecFixR kleeneFix
  rw [hg.map_ωSup]
  exact ωSup_le _ _ h

/-- Mutually recursive let-binding `mkletrec_R bs body` (§2.1, §3.2 L1137–1144). -/
noncomputable def mkLetRecR (bs : List (Name × DynDR)) {t : BaseTy} (body : DR t) : DR t :=
  DR.ofFun (fun ρ ℓ => body (extendTupleR bs (letRecFixR bs ℓ ρ) ρ) (0 :: ℓ))
    (fun ℓ => by
      have hfix : ωScottContinuous (letRecFixR bs ℓ) :=
        kleeneFix_ωScottContinuous (letRecStepR bs ℓ)
          (letRecStepR_ωScottContinuous_joint bs ℓ) (letRecStepR_ωScottContinuous_vs bs ℓ)
      exact (body.eval_ωScottContinuous (0 :: ℓ)).comp
        ((extendTupleR_ωScottContinuous bs).comp
          (pair_ωScottContinuous hfix ωScottContinuous.id)))

/-- Evaluation equation for `mkLetRecR`. -/
theorem mkLetRecR_apply (bs : List (Name × DynDR)) {t : BaseTy} (body : DR t)
    (ρ : EnvR) (ℓ : Loc) :
    (mkLetRecR bs body).toHom ρ ℓ =
      body.toHom (extendTupleR bs (letRecFixR bs ℓ ρ) ρ) (0 :: ℓ) := by
  unfold mkLetRecR; rfl

/-! ### Virtual-Binding Materialization for `R` (`substR`, `bindR`, `bindRecR`) -/

/-- Alias substitution `subst_R n aliases d = λρ ℓ. d ρ[n' ↦ ρ(n) | n' ∈ aliases] ℓ`
(§3.1 L867–868). -/
@[expose] public noncomputable def substR (n : Name) (aliases : Finset Name) {t : BaseTy}
    (d : DR t) : DR t :=
  DR.ofFun (fun ρ ℓ => d (substEnvR n aliases ρ) ℓ)
    (fun ℓ => (d.eval_ωScottContinuous ℓ).comp (substEnvR_ωScottContinuous n aliases))

/-- Evaluation equation for `substR`. -/
theorem substR_apply (n : Name) (aliases : Finset Name) {t : BaseTy}
    (d : DR t) (ρ : EnvR) (ℓ : Loc) :
    (substR n aliases d).toHom ρ ℓ = d.toHom (substEnvR n aliases ρ) ℓ := rfl

/-- Simultaneous alias substitution across a list of `(primary, aliases)` pairs. -/
@[expose] public noncomputable def substAllR (aliasList : List (Name × Finset Name)) {t : BaseTy}
    (d : DR t) : DR t :=
  aliasList.foldr (fun p acc => substR p.1 p.2 acc) d

@[simp] theorem substAllR_nil {t : BaseTy} (d : DR t) :
    substAllR [] d = d := rfl

@[simp] theorem substAllR_cons (p : Name × Finset Name) (rest : List (Name × Finset Name))
    {t : BaseTy} (d : DR t) :
    substAllR (p :: rest) d = substR p.1 p.2 (substAllR rest d) := rfl

/-- Materialize an ordered list of canonical virtual bindings as nested `mkLetR` + `substR`
(`bind`, §3.1 L848–856). -/
@[expose] public noncomputable def bindR {C : Type*} (classes : List (VClass DynDR C)) {t : BaseTy}
    (body : DR t) : DR t :=
  classes.foldr (fun cls acc =>
    match cls.rhs with
    | .inl d => mkLetR cls.name d.denot (substR cls.name cls.aliases acc)
    | .inr _ => acc) body

/-- Characterization of `bindR` as a `foldr` over `classes`. -/
theorem bindR_eq_foldr {C : Type*} (classes : List (VClass DynDR C)) {t : BaseTy} (body : DR t) :
    bindR classes body =
      classes.foldr (fun cls acc =>
        match cls.rhs with
        | .inl d => mkLetR cls.name d.denot (substR cls.name cls.aliases acc)
        | .inr _ => acc) body := rfl

@[simp] theorem bindR_nil {C : Type*} {t : BaseTy} (body : DR t) :
    bindR (C := C) [] body = body := rfl

theorem bindR_cons_inl {C : Type*} (n : Name) (d : DynDR) (al : Finset Name)
    (rest : List (VClass DynDR C)) {t : BaseTy} (body : DR t) :
    bindR (⟨n, .inl d, al⟩ :: rest) body =
      mkLetR n d.denot (substR n al (bindR rest body)) := rfl

theorem bindR_cons_inr {C : Type*} (n : Name) (c : C) (al : Finset Name)
    (rest : List (VClass DynDR C)) {t : BaseTy} (body : DR t) :
    bindR (⟨n, .inr c, al⟩ :: rest) body = bindR rest body := rfl

/-- Materialize a list of canonical virtual bindings as a single `mkLetRecR` block with
simultaneous alias substitution across all RHSs and body (§3.2 L1137–1144). -/
@[expose] public noncomputable def bindRecR {C : Type*} (classes : List (VClass DynDR C))
    {t : BaseTy} (body : DR t) : DR t :=
  let aliasList := classes.map fun cls => (cls.name, cls.aliases)
  let recBinds : List (Name × DynDR) :=
    classes.filterMap fun cls =>
      match cls.rhs with
      | .inl d => some (cls.name, ⟨d.ty, substAllR aliasList d.denot⟩)
      | .inr _ => none
  mkLetRecR recBinds (substAllR aliasList body)

/-- Evaluation equation for `bindRecR`. -/
theorem bindRecR_eq {C : Type*} (classes : List (VClass DynDR C)) {t : BaseTy} (body : DR t) :
    bindRecR classes body =
      let aliasList := classes.map fun cls => (cls.name, cls.aliases)
      let recBinds : List (Name × DynDR) :=
        classes.filterMap fun cls =>
          match cls.rhs with
          | .inl d => some (cls.name, ⟨d.ty, substAllR aliasList d.denot⟩)
          | .inr _ => none
      mkLetRecR recBinds (substAllR aliasList body) := rfl

/-! ### `Base` Evaluator `evalBaseR` and `meaningBaseR` -/

mutual
/-- Compositional `R`-denotation `E_R[e]` of a Church-style `TypedBase` expression (Fig. 3(a)). -/
@[expose] public noncomputable def evalBaseR : {t : BaseTy} → TypedBase t → DR t
  | _, .var x t => mkVarR x t
  | _, .intLit n => mkIntR n
  | _, .boolLit b => mkBoolR b
  | _, .unOp op e => mkUnOpR op (evalBaseR e)
  | _, .binOp op e₁ e₂ => mkBinOpR op (evalBaseR e₁) (evalBaseR e₂)
  | _, .lam x _ body => mkLamR x (evalBaseR body)
  | _, .app e₁ e₂ => mkAppR (evalBaseR e₁) (evalBaseR e₂)
  | _, .ite c e₁ e₂ => mkIfR (evalBaseR c) (evalBaseR e₁) (evalBaseR e₂)
  | _, .letIn x e₁ e₂ => mkLetR x (evalBaseR e₁) (evalBaseR e₂)
  | _, .letRec binds body => mkLetRecR (evalBaseBindsR binds) (evalBaseR body)

/-- Compositional `R`-denotation of a `TypedBaseBinds` list. -/
@[expose] public noncomputable def evalBaseBindsR : TypedBaseBinds → List (Name × DynDR)
  | .nil => []
  | .cons x (ty := ty) rhs rest => (x, ⟨ty, evalBaseR rhs⟩) :: evalBaseBindsR rest
end

@[simp] theorem evalBaseR_var (x : Name) (t : BaseTy) :
    evalBaseR (.var x t) = mkVarR x t := rfl
@[simp] theorem evalBaseR_intLit (n : ℤ) :
    evalBaseR (.intLit n) = mkIntR n := rfl
@[simp] theorem evalBaseR_boolLit (b : Bool) :
    evalBaseR (.boolLit b) = mkBoolR b := rfl
@[simp] theorem evalBaseR_unOp (op : BaseUnOp) (e : TypedBase .int) :
    evalBaseR (.unOp op e) = mkUnOpR op (evalBaseR e) := rfl
@[simp] theorem evalBaseR_binOp (op : BaseBinOp) (e₁ e₂ : TypedBase .int) :
    evalBaseR (.binOp op e₁ e₂) = mkBinOpR op (evalBaseR e₁) (evalBaseR e₂) := rfl
@[simp] theorem evalBaseR_lam (x : Name) (t₁ : BaseTy) {t₂ : BaseTy} (body : TypedBase t₂) :
    evalBaseR (.lam x t₁ body) = mkLamR x (evalBaseR body) := rfl
@[simp] theorem evalBaseR_app {t₁ t₂ : BaseTy} (e₁ : TypedBase (.arrow t₁ t₂)) (e₂ : TypedBase t₁) :
    evalBaseR (.app e₁ e₂) = mkAppR (evalBaseR e₁) (evalBaseR e₂) := rfl
@[simp] theorem evalBaseR_ite {t : BaseTy} (c : TypedBase .bool) (e₁ e₂ : TypedBase t) :
    evalBaseR (.ite c e₁ e₂) = mkIfR (evalBaseR c) (evalBaseR e₁) (evalBaseR e₂) := rfl
@[simp] theorem evalBaseR_letIn (x : Name) {t₁ t₂ : BaseTy}
    (e₁ : TypedBase t₁) (e₂ : TypedBase t₂) :
    evalBaseR (.letIn x e₁ e₂) = mkLetR x (evalBaseR e₁) (evalBaseR e₂) := rfl
@[simp] theorem evalBaseR_letRec {t : BaseTy} (binds : TypedBaseBinds) (body : TypedBase t) :
    evalBaseR (.letRec binds body) = mkLetRecR (evalBaseBindsR binds) (evalBaseR body) := rfl
@[simp] theorem evalBaseBindsR_nil : evalBaseBindsR .nil = [] := rfl
@[simp] theorem evalBaseBindsR_cons (x : Name) {ty : BaseTy} (rhs : TypedBase ty)
    (rest : TypedBaseBinds) :
    evalBaseBindsR (.cons x rhs rest) = (x, ⟨ty, evalBaseR rhs⟩) :: evalBaseBindsR rest := rfl

/-- Program meaning `M_R[e] = E_R[e] ∅ []` (`main.tex` L483). -/
@[expose] public noncomputable def meaningBaseR {t : BaseTy} (e : TypedBase t) : TR t :=
  evalBaseR e DMap.empty []

/-- Evaluation equation for `meaningBaseR`. -/
theorem meaningBaseR_eq {t : BaseTy} (e : TypedBase t) :
    meaningBaseR e = evalBaseR e DMap.empty [] := rfl

/-! ### Location Independence of `Base` `R`-Semantics (`main.tex` L492–493) -/

/-- A `DR t` denotation is location-independent if `d ρ ℓ₁ = d ρ ℓ₂` for all `ρ, ℓ₁, ℓ₂`. -/
@[expose] public def DR.LocIndep {t : BaseTy} (d : DR t) : Prop :=
  ∀ ρ ℓ₁ ℓ₂, d ρ ℓ₁ = d ρ ℓ₂

private theorem evalTupleR_loc_indep :
    (bs : List (Name × DynDR)) → (∀ p ∈ bs, p.2.denot.LocIndep) →
      ∀ ρ ℓ₁ ℓ₂ i₁ i₂, evalTupleR bs ρ ℓ₁ i₁ = evalTupleR bs ρ ℓ₂ i₂
  | [], _, _, _, _, _, _ => rfl
  | (_, d) :: rest, hall, ρ, ℓ₁, ℓ₂, i₁, i₂ => by
    apply Prod.ext
    · exact hall (_, d) List.mem_cons_self ρ (i₁ :: ℓ₁) (i₂ :: ℓ₂)
    · exact evalTupleR_loc_indep rest (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        ρ ℓ₁ ℓ₂ (i₁ + 1) (i₂ + 1)

/-- `mkLetRecR` preserves location independence. -/
theorem mkLetRecR_locIndep {bs : List (Name × DynDR)} {t : BaseTy} {body : DR t}
    (hbs : ∀ p ∈ bs, p.2.denot.LocIndep) (hbody : body.LocIndep) :
    (mkLetRecR bs body).LocIndep := by
  intro ρ ℓ₁ ℓ₂
  have hstep : letRecStepR bs ℓ₁ ρ = letRecStepR bs ℓ₂ ρ := by
    funext vs; exact evalTupleR_loc_indep bs hbs (extendTupleR bs vs ρ) ℓ₁ ℓ₂ 1 1
  have hfix : letRecFixR bs ℓ₁ ρ = letRecFixR bs ℓ₂ ρ := by
    unfold letRecFixR kleeneFix
    apply congrArg ωSup; apply Chain.ext; funext n
    change (letRecStepR bs ℓ₁ ρ)^[n] ⊥ = (letRecStepR bs ℓ₂ ρ)^[n] ⊥
    rw [hstep]
  change body (extendTupleR bs (letRecFixR bs ℓ₁ ρ) ρ) (0 :: ℓ₁) =
    body (extendTupleR bs (letRecFixR bs ℓ₂ ρ) ρ) (0 :: ℓ₂)
  rw [hfix]
  exact hbody _ (0 :: ℓ₁) (0 :: ℓ₂)

mutual
/-- Every `Base` expression has a location-independent `R`-denotation (`main.tex` L492–493). -/
theorem evalBaseR_locIndep : {t : BaseTy} → (e : TypedBase t) → (evalBaseR e).LocIndep
  | _, .var _ _, _, _, _ => rfl
  | _, .intLit _, _, _, _ => rfl
  | _, .boolLit _, _, _, _ => rfl
  | _, .unOp op e, ρ, ℓ₁, ℓ₂ => by
    change Flat.bindCPO (evalBaseR e ρ (1 :: ℓ₁))
        (fun a => match op with | .succ => Flat.val (a + 1)) =
      Flat.bindCPO (evalBaseR e ρ (1 :: ℓ₂))
        (fun a => match op with | .succ => Flat.val (a + 1))
    rw [evalBaseR_locIndep e ρ (1 :: ℓ₁) (1 :: ℓ₂)]
  | _, .binOp op e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    change Flat.bindCPO (evalBaseR e₁ ρ (1 :: ℓ₁))
        (fun a => Flat.bindCPO (evalBaseR e₂ ρ (2 :: ℓ₁)) (fun b => evalBinOpR op a b)) =
      Flat.bindCPO (evalBaseR e₁ ρ (1 :: ℓ₂))
        (fun a => Flat.bindCPO (evalBaseR e₂ ρ (2 :: ℓ₂)) (fun b => evalBinOpR op a b))
    rw [evalBaseR_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂), evalBaseR_locIndep e₂ ρ (2 :: ℓ₁) (2 :: ℓ₂)]
  | _, .lam x _ body, ρ, ℓ₁, ℓ₂ => by
    apply ContinuousHom.ext; intro v
    exact evalBaseR_locIndep body (ρ.insertTy x _ v) (1 :: ℓ₁) (1 :: ℓ₂)
  | _, .app e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    change (evalBaseR e₁ ρ (1 :: ℓ₁)) (evalBaseR e₂ ρ (2 :: ℓ₁)) =
      (evalBaseR e₁ ρ (1 :: ℓ₂)) (evalBaseR e₂ ρ (2 :: ℓ₂))
    rw [evalBaseR_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂), evalBaseR_locIndep e₂ ρ (2 :: ℓ₁) (2 :: ℓ₂)]
  | _, .ite c e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    change Flat.bindCPO (evalBaseR c ρ (1 :: ℓ₁)) (fun b =>
        if b then evalBaseR e₁ ρ (2 :: ℓ₁) else evalBaseR e₂ ρ (3 :: ℓ₁)) =
      Flat.bindCPO (evalBaseR c ρ (1 :: ℓ₂)) (fun b =>
        if b then evalBaseR e₁ ρ (2 :: ℓ₂) else evalBaseR e₂ ρ (3 :: ℓ₂))
    rw [evalBaseR_locIndep c ρ (1 :: ℓ₁) (1 :: ℓ₂),
      evalBaseR_locIndep e₁ ρ (2 :: ℓ₁) (2 :: ℓ₂),
      evalBaseR_locIndep e₂ ρ (3 :: ℓ₁) (3 :: ℓ₂)]
  | _, .letIn x e₁ e₂, ρ, ℓ₁, ℓ₂ => by
    change evalBaseR e₂ (ρ.insertTy x _ (evalBaseR e₁ ρ (1 :: ℓ₁))) (2 :: ℓ₁) =
      evalBaseR e₂ (ρ.insertTy x _ (evalBaseR e₁ ρ (1 :: ℓ₂))) (2 :: ℓ₂)
    rw [evalBaseR_locIndep e₁ ρ (1 :: ℓ₁) (1 :: ℓ₂)]
    exact evalBaseR_locIndep e₂ _ (2 :: ℓ₁) (2 :: ℓ₂)
  | _, .letRec binds body, ρ, ℓ₁, ℓ₂ =>
    mkLetRecR_locIndep (evalBaseBindsR_locIndep binds) (evalBaseR_locIndep body) ρ ℓ₁ ℓ₂

/-- Every binding RHS in `TypedBaseBinds` has a location-independent `R`-denotation. -/
theorem evalBaseBindsR_locIndep :
    (bs : TypedBaseBinds) → ∀ p ∈ evalBaseBindsR bs, p.2.denot.LocIndep
  | .nil, _, hp => by simp [evalBaseBindsR] at hp
  | .cons _ rhs rest, p, hp => by
    simp only [evalBaseBindsR, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact evalBaseR_locIndep rhs
    · exact evalBaseBindsR_locIndep rest p hrest
end

end

end Papers.arxiv_2201_00495
