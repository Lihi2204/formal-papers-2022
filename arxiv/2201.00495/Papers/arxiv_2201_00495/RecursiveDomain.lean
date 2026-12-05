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

public import Papers.arxiv_2201_00495.VMap

/-!
# Recursive Code Domain and Canonicalization

This module solves the recursive domain equation of §3.2 (`main.tex` L1054–1072):
`T^X[t code] ≅ (D_X[t] × (ℒ ↣ 𝒱'^X))_⊥`, where
`ℬ'^X = Nom × (D_X[t] + T^X[t code]) × Finset Nom`.

Because the functor `C ↦ Lifted (D × VMap K D C)` is strictly positive and finitary, Scott's
inverse-limit construction yields an exact order isomorphism
`dynCodeIso : DynCodeVal K D ≃o Lifted (D × VMap K D (DynCodeVal K D))`
whose forward and inverse maps (`unfold`, `fold`) are ω-Scott-continuous.

We then define the canonicalization operator `canon ν l` (`main.tex` L1091–1135) as the Kleene
least fixed point of the single-step unrolling functional `canonStep l`, proving its fixed-point
equation, leastness, ω-Scott-continuity, idempotence on canonical tables, and the specification
theorem `canon_output_isCanonical`: every terminating result of `canon ν l` has a canonical table
at locus `l`.
-/

namespace Papers.arxiv_2201_00495

open OmegaCompletePartialOrder

universe u v w

public section

/-! ### General CPO Helpers -/

/-- Any order isomorphism between ω-CPOs is ω-Scott-continuous. -/
theorem orderIso_ωScottContinuous {α : Type u} {β : Type v}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] (e : α ≃o β) :
    ωScottContinuous e := by
  let eHom : α →o β := ⟨e, e.monotone⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨e.monotone, fun c => le_antisymm ?_ ?_⟩
  · have hle : ωSup c ≤ e.symm (ωSup (c.map eHom)) := by
      apply ωSup_le; intro i
      rw [← e.symm_apply_apply (c i)]
      exact e.symm.monotone (le_ωSup (c.map eHom) i)
    calc e (ωSup c) ≤ e (e.symm (ωSup (c.map eHom))) := e.monotone hle
      _ = ωSup (c.map eHom) := e.apply_symm_apply _
  · apply ωSup_le; intro i
    exact e.monotone (le_ωSup c i)

/-- `Prod.map id f` is ω-Scott-continuous whenever `f` is ω-Scott-continuous. -/
theorem prodMapId_ωScottContinuous {α : Type u} {β : Type v} {γ : Type w}
    [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OmegaCompletePartialOrder γ]
    {f : β → γ} (hf : ωScottContinuous f) :
    ωScottContinuous (Prod.map (id : α → α) f) := by
  have hmono : Monotone (Prod.map (id : α → α) f) :=
    fun _ _ h => ⟨h.1, hf.monotone h.2⟩
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  apply Prod.ext
  · rfl
  · change f (ωSup (c.map OrderHom.snd)) = ωSup ((c.map ⟨Prod.map id f, hmono⟩).map OrderHom.snd)
    rw [hf.map_ωSup]
    rfl

/-! ### Finite-Depth Approximants `CodeApprox` -/

/-- One-element trivial ω-CPO serving as the depth-0 approximant `D_0` of the inverse limit. -/
inductive BottomUnit : Type u
  /-- The unique element of `BottomUnit`. -/
  | unit
  deriving DecidableEq, Repr

/-- Extensionality for `BottomUnit`. -/
@[ext]
theorem BottomUnit.ext (a b : BottomUnit.{u}) : a = b := by
  cases a; cases b; rfl

/-- Partial order on `BottomUnit`. -/
instance instPartialOrderBottomUnit : PartialOrder BottomUnit.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm a b _ _ := BottomUnit.ext a b

/-- Bottom element of `BottomUnit`. -/
instance instOrderBotBottomUnit : OrderBot BottomUnit.{u} where
  bot := .unit
  bot_le _ := trivial

/-- ω-CPO instance on `BottomUnit`. -/
instance instOmegaCompletePartialOrderBottomUnit :
    OmegaCompletePartialOrder BottomUnit.{u} where
  ωSup _ := .unit
  le_ωSup _ _ := trivial
  ωSup_le _ _ _ := trivial

/-- Finite-depth approximants `D_n` for Scott's inverse-limit solution of the recursive code
domain `T^X[t code] ≅ (D × VMap K D T^X[t code])_⊥` (§3.2 L1054–1072). -/
@[expose] public def CodeApprox (K : Type v) (D : Type u) : ℕ → Type max u v
  | 0 => BottomUnit.{max u v}
  | n + 1 => Lifted (D × VMap K D (CodeApprox K D n))

/-- Recursive ω-CPO constructor on `CodeApprox K D n`. -/
@[instance_reducible, expose] public noncomputable def CodeApprox.instCPO {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] : ∀ n : ℕ, OmegaCompletePartialOrder (CodeApprox K D n) :=
  Nat.rec instOmegaCompletePartialOrderBottomUnit fun n ih =>
    let _ : OmegaCompletePartialOrder (CodeApprox K D n) := ih
    inferInstanceAs (OmegaCompletePartialOrder (Lifted (D × VMap K D (CodeApprox K D n))))

/-- Recursive ω-CPO instance on `CodeApprox K D n`. -/
noncomputable instance instOmegaCompletePartialOrderCodeApprox {K : Type v}
    {D : Type u} [OmegaCompletePartialOrder D] (n : ℕ) :
    OmegaCompletePartialOrder (CodeApprox K D n) :=
  CodeApprox.instCPO n

/-- Bottom element of `CodeApprox K D n`. -/
instance instOrderBotCodeApprox {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] : ∀ n : ℕ, OrderBot (CodeApprox K D n) :=
  Nat.rec instOrderBotBottomUnit fun n _ =>
    inferInstanceAs (OrderBot (Lifted (D × VMap K D (CodeApprox K D n))))

/-- Embedding `e_n : CodeApprox K D n → CodeApprox K D (n + 1)` of the inverse system. -/
@[expose] public def embedApprox {K : Type v} {D : Type u} :
    ∀ n : ℕ, CodeApprox K D n → CodeApprox K D (n + 1)
  | 0, _ => Lifted.bot
  | n + 1, x => Lifted.map (Prod.map id (VMap.map (embedApprox n))) x

/-- Projection `p_n : CodeApprox K D (n + 1) → CodeApprox K D n` of the inverse system. -/
@[expose] public def projApprox {K : Type v} {D : Type u} :
    ∀ n : ℕ, CodeApprox K D (n + 1) → CodeApprox K D n
  | 0, _ => BottomUnit.unit
  | n + 1, x => Lifted.map (Prod.map id (VMap.map (projApprox n))) x

/-- `projApprox n ⊥ = ⊥`. -/
theorem projApprox_bot {K : Type v} {D : Type u} [OmegaCompletePartialOrder D] :
    ∀ n : ℕ, projApprox (K := K) (D := D) n ⊥ = ⊥
  | 0 => rfl
  | _ + 1 => rfl

/-- `embedApprox n ⊥ = ⊥`. -/
theorem embedApprox_bot {K : Type v} {D : Type u} [OmegaCompletePartialOrder D] :
    ∀ n : ℕ, embedApprox (K := K) (D := D) n ⊥ = ⊥
  | 0 => rfl
  | _ + 1 => rfl

/-- Retraction law `p_n (e_n x) = x`. -/
theorem projApprox_embedApprox {K : Type v} {D : Type u} :
    ∀ (n : ℕ) (x : CodeApprox K D n), projApprox n (embedApprox n x) = x
  | 0, x => BottomUnit.ext _ x
  | n + 1, .bot => rfl
  | n + 1, .up (d, ν) => by
    change Lifted.up (d, VMap.map (projApprox n) (VMap.map (embedApprox n) ν)) = Lifted.up (d, ν)
    rw [VMap.map_comp]
    have hfun : (projApprox (K := K) (D := D) n ∘ embedApprox n) = id := by
      funext y; exact projApprox_embedApprox n y
    rw [hfun, VMap.map_id]

/-- Projection is ω-Scott-continuous at every level `n`. -/
theorem projApprox_ωScottContinuous {K : Type v} {D : Type u} [OmegaCompletePartialOrder D] :
    ∀ n : ℕ, ωScottContinuous (projApprox (K := K) (D := D) n)
  | 0 =>
    ωScottContinuous.of_monotone_map_ωSup
      ⟨fun _ _ _ => trivial, fun _ => BottomUnit.ext _ _⟩
  | n + 1 =>
    Lifted.map_ωScottContinuous
      (prodMapId_ωScottContinuous (VMap.map_ωScottContinuous (projApprox_ωScottContinuous n)))

/-- Embedding is ω-Scott-continuous at every level `n`. -/
theorem embedApprox_ωScottContinuous {K : Type v} {D : Type u} [OmegaCompletePartialOrder D] :
    ∀ n : ℕ, ωScottContinuous (embedApprox (K := K) (D := D) n)
  | 0 =>
    ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ _ => bot_le, fun c =>
      (Lifted.ωSup_of_all_bot (c := c.map ⟨embedApprox 0, fun _ _ _ => bot_le⟩)
        (fun _ => rfl)).symm⟩
  | n + 1 =>
    Lifted.map_ωScottContinuous
      (prodMapId_ωScottContinuous (VMap.map_ωScottContinuous (embedApprox_ωScottContinuous n)))

/-- Deflation law `e_n (p_n x) ≤ x`. -/
theorem embedApprox_projApprox_le {K : Type v} {D : Type u} [OmegaCompletePartialOrder D] :
    ∀ (n : ℕ) (x : CodeApprox K D (n + 1)), embedApprox n (projApprox n x) ≤ x
  | 0, _ => bot_le
  | n + 1, .bot => bot_le
  | n + 1, .up (d, ν) => by
    change Lifted.up (d, VMap.map (embedApprox n) (VMap.map (projApprox n) ν)) ≤ Lifted.up (d, ν)
    refine ⟨le_rfl, ?_⟩
    rw [VMap.map_comp]
    refine ⟨rfl, fun l v₁ v₂ h1 h2 => ?_⟩
    change Option.map (VTable.map (embedApprox n ∘ projApprox n)) (ν.lookup l) = some v₁ at h1
    rw [h2] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    subst h1
    refine ⟨rfl, rfl, fun k c₁ c₂ hc1 hc2 => ?_⟩
    change Option.map (VClass.map (embedApprox n ∘ projApprox n)) (v₂.binds.lookup k) =
      some c₁ at hc1
    rw [hc2] at hc1
    simp only [Option.map_some, Option.some.injEq] at hc1
    subst hc1
    refine ⟨rfl, rfl, ?_⟩
    cases hr : c₂.rhs with
    | inl d' => simp [VClass.map, hr]
    | inr y =>
      simp only [VClass.map, hr, Sum.map_inr, Function.comp_apply]
      exact embedApprox_projApprox_le n y

/-! ### Scott Inverse Limit `DynCodeVal` -/

/-- Scott's inverse-limit domain `DynCodeVal K D` solving the §3.2 recursive code-domain equation
`DynCodeVal K D ≃o Lifted (D × VMap K D (DynCodeVal K D))` (`main.tex` L1054–1072). -/
@[ext]
structure DynCodeVal (K : Type v) (D : Type u) : Type max u v where
  /-- The `n`-th finite-depth approximation. -/
  approx : ∀ n : ℕ, CodeApprox K D n
  /-- Inverse-limit coherence: projecting level `n + 1` recovers level `n`. -/
  coh : ∀ n : ℕ, projApprox n (approx (n + 1)) = approx n

/-- Pointwise partial order on `DynCodeVal K D`. -/
instance instPartialOrderDynCodeVal {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] : PartialOrder (DynCodeVal K D) where
  le x y := ∀ n, x.approx n ≤ y.approx n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := le_trans (h1 n) (h2 n)
  le_antisymm _ _ h1 h2 := DynCodeVal.ext (funext fun n => le_antisymm (h1 n) (h2 n))

/-- Bottom element of `DynCodeVal K D`. -/
instance instOrderBotDynCodeVal {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] : OrderBot (DynCodeVal K D) where
  bot := ⟨fun _ => ⊥, projApprox_bot⟩
  bot_le _ _ := bot_le

/-- Level-`n` projection `DynCodeVal K D → CodeApprox K D n`. -/
@[expose] public def DynCodeVal.projTo {K : Type v} {D : Type u} (n : ℕ)
    (x : DynCodeVal K D) : CodeApprox K D n :=
  x.approx n

/-- Level-`n` projection bundled as an `OrderHom`. -/
@[expose] public def DynCodeVal.projHom {K : Type v} {D : Type u} [OmegaCompletePartialOrder D]
    (n : ℕ) : DynCodeVal K D →o CodeApprox K D n where
  toFun := DynCodeVal.projTo n
  monotone' _ _ h := h n

/-- Pointwise `ωSup` in the inverse limit `DynCodeVal K D`. -/
@[expose] public noncomputable def DynCodeVal.ωSupImpl {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] (c : Chain (DynCodeVal K D)) : DynCodeVal K D where
  approx n := ωSup (c.map (DynCodeVal.projHom n))
  coh n := by
    rw [(projApprox_ωScottContinuous n).map_ωSup]
    apply congrArg ωSup; apply Chain.ext; funext i
    exact (c i).coh n

/-- ω-CPO instance on `DynCodeVal K D`. -/
noncomputable instance instOmegaCompletePartialOrderDynCodeVal {K : Type v}
    {D : Type u} [OmegaCompletePartialOrder D] :
    OmegaCompletePartialOrder (DynCodeVal K D) where
  ωSup := DynCodeVal.ωSupImpl
  le_ωSup c i n := le_ωSup (c.map (DynCodeVal.projHom n)) i
  ωSup_le _ _ hx n := ωSup_le _ _ fun i => hx i n

/-- `DynCodeVal.projTo n` is ω-Scott-continuous. -/
theorem DynCodeVal.projTo_ωScottContinuous {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] (n : ℕ) :
    ωScottContinuous (DynCodeVal.projTo (K := K) (D := D) n) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h n, fun _ => rfl⟩

/-! ### Exact Domain Isomorphism `fold` / `unfold` -/

/-- Folding map `Lifted (D × VMap K D (DynCodeVal K D)) → DynCodeVal K D`. -/
@[expose] public def DynCodeVal.fold {K : Type v} {D : Type u}
    (x : Lifted (D × VMap K D (DynCodeVal K D))) : DynCodeVal K D where
  approx
    | 0 => BottomUnit.unit
    | n + 1 => Lifted.map (Prod.map id (VMap.map (DynCodeVal.projTo n))) x
  coh
    | 0 => rfl
    | n + 1 => by
      cases x with
      | bot => rfl
      | up p =>
        change Lifted.up (p.1, VMap.map (projApprox n)
          (VMap.map (DynCodeVal.projTo (n + 1)) p.2)) =
          Lifted.up (p.1, VMap.map (DynCodeVal.projTo n) p.2)
        rw [VMap.map_comp]
        have hfun : (projApprox (K := K) (D := D) n ∘ DynCodeVal.projTo (n + 1)) =
            DynCodeVal.projTo n := funext fun y => y.coh n
        rw [hfun]

private def liftedGetUp {α : Type u} : ∀ (x : Lifted α), x ≠ .bot → α
  | .up a, _ => a
  | .bot, h => absurd rfl h

private theorem liftedGetUp_up {α : Type u} (a : α) (h : Lifted.up a ≠ .bot) :
    liftedGetUp (.up a) h = a := rfl

private theorem up_liftedGetUp {α : Type u} : ∀ (x : Lifted α) (h : x ≠ .bot),
    Lifted.up (liftedGetUp x h) = x
  | .up _, _ => rfl
  | .bot, h => absurd rfl h

private theorem projApprox_eq_bot_iff {K : Type v} {D : Type u} (n : ℕ)
    (y : CodeApprox K D (n + 2)) :
    projApprox (n + 1) y = Lifted.bot ↔ y = Lifted.bot := by
  cases y with
  | bot => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | up _ => simp [projApprox, Lifted.map_up]

private theorem approx_succ_ne_bot {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) : ∀ n : ℕ, x.approx (n + 1) ≠ Lifted.bot
  | 0 => h1
  | n + 1 => fun h =>
    approx_succ_ne_bot x h1 n
      ((projApprox_eq_bot_iff n (x.approx (n + 2))).mpr h ▸ (x.coh (n + 1)).symm)

private theorem approx_succ_eq_bot {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 = Lifted.bot) : ∀ n : ℕ, x.approx (n + 1) = Lifted.bot
  | 0 => h1
  | n + 1 =>
    (projApprox_eq_bot_iff n (x.approx (n + 2))).mp
      ((x.coh (n + 1)).trans (approx_succ_eq_bot x h1 n))

private def approxPair {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (n : ℕ) : D × VMap K D (CodeApprox K D n) :=
  liftedGetUp (x.approx (n + 1)) (approx_succ_ne_bot x h1 n)

private theorem approxPair_coh {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (n : ℕ) :
    ((approxPair x h1 (n + 1)).1 = (approxPair x h1 n).1) ∧
    (VMap.map (projApprox n) (approxPair x h1 (n + 1)).2 = (approxPair x h1 n).2) := by
  have hcoh := x.coh (n + 1)
  have hu1 := up_liftedGetUp (x.approx (n + 2)) (approx_succ_ne_bot x h1 (n + 1))
  have hu0 := up_liftedGetUp (x.approx (n + 1)) (approx_succ_ne_bot x h1 n)
  rw [← hu1, ← hu0] at hcoh
  change Lifted.up ((approxPair x h1 (n + 1)).1,
    VMap.map (projApprox n) (approxPair x h1 (n + 1)).2) =
    Lifted.up ((approxPair x h1 n).1, (approxPair x h1 n).2) at hcoh
  injection hcoh with hp
  exact Prod.mk.inj hp

private theorem approxVMap_dom {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) : ∀ n : ℕ, (approxPair x h1 n).2.dom = (approxPair x h1 0).2.dom
  | 0 => rfl
  | n + 1 => by
    have h := (approxPair_coh x h1 n).2
    have hdom : (VMap.map (projApprox n) (approxPair x h1 (n + 1)).2).dom =
        (approxPair x h1 n).2.dom := congrArg DMap.dom h
    exact hdom.trans (approxVMap_dom x h1 n)

private def approxTable {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom) (n : ℕ) :
    VTable K D (CodeApprox K D n) :=
  ((approxPair x h1 n).2.lookup l).get
    (((approxPair x h1 n).2.mem_dom l).mp ((approxVMap_dom x h1 n).symm ▸ hl))

private theorem approxTable_coh {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom) (n : ℕ) :
    VTable.map (projApprox n) (approxTable x h1 l hl (n + 1)) = approxTable x h1 l hl n := by
  have h := congrArg (fun m => m.lookup l) (approxPair_coh x h1 n).2
  change Option.map (VTable.map (projApprox n)) ((approxPair x h1 (n + 1)).2.lookup l) =
    (approxPair x h1 n).2.lookup l at h
  have h1s : (approxPair x h1 (n + 1)).2.lookup l = some (approxTable x h1 l hl (n + 1)) :=
    (Option.some_get _).symm
  have h0s : (approxPair x h1 n).2.lookup l = some (approxTable x h1 l hl n) :=
    (Option.some_get _).symm
  rw [h1s, h0s] at h
  exact Option.some.inj h

private theorem approxTable_binds_dom {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom) :
    ∀ n : ℕ, (approxTable x h1 l hl n).binds.dom = (approxTable x h1 l hl 0).binds.dom
  | 0 => rfl
  | n + 1 => by
    have h := congrArg (fun v => v.binds.dom) (approxTable_coh x h1 l hl n)
    exact h.trans (approxTable_binds_dom x h1 l hl n)

private def approxClass {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom)
    (k : K) (hk : k ∈ (approxTable x h1 l hl 0).binds.dom) (n : ℕ) :
    VClass D (CodeApprox K D n) :=
  ((approxTable x h1 l hl n).binds.lookup k).get
    (((approxTable x h1 l hl n).binds.mem_dom k).mp ((approxTable_binds_dom x h1 l hl n).symm ▸ hk))

private theorem approxClass_coh {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom)
    (k : K) (hk : k ∈ (approxTable x h1 l hl 0).binds.dom) (n : ℕ) :
    VClass.map (projApprox n) (approxClass x h1 l hl k hk (n + 1)) =
      approxClass x h1 l hl k hk n := by
  have h := congrArg (fun v => v.binds.lookup k) (approxTable_coh x h1 l hl n)
  change Option.map (VClass.map (projApprox n))
    ((approxTable x h1 l hl (n + 1)).binds.lookup k) =
    (approxTable x h1 l hl n).binds.lookup k at h
  have h1s : (approxTable x h1 l hl (n + 1)).binds.lookup k =
      some (approxClass x h1 l hl k hk (n + 1)) := (Option.some_get _).symm
  have h0s : (approxTable x h1 l hl n).binds.lookup k =
      some (approxClass x h1 l hl k hk n) := (Option.some_get _).symm
  rw [h1s, h0s] at h
  exact Option.some.inj h

private theorem approxClass_isLeft {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom)
    (k : K) (hk : k ∈ (approxTable x h1 l hl 0).binds.dom) :
    ∀ n : ℕ, (approxClass x h1 l hl k hk n).rhs.isLeft =
      (approxClass x h1 l hl k hk 0).rhs.isLeft
  | 0 => rfl
  | n + 1 => by
    have h := congrArg (fun c => c.rhs.isLeft) (approxClass_coh x h1 l hl k hk n)
    have hm : (VClass.map (projApprox n) (approxClass x h1 l hl k hk (n + 1))).rhs.isLeft =
        (approxClass x h1 l hl k hk (n + 1)).rhs.isLeft := by
      cases hr : (approxClass x h1 l hl k hk (n + 1)).rhs <;> simp [VClass.map_rhs, hr]
    exact hm.symm.trans (h.trans (approxClass_isLeft x h1 l hl k hk n))

private def unfoldClass {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom)
    (k : K) (hk : k ∈ (approxTable x h1 l hl 0).binds.dom) :
    VClass D (DynCodeVal K D) :=
  let c₀ := approxClass x h1 l hl k hk 0
  { name := c₀.name
    aliases := c₀.aliases
    rhs :=
      match h₀ : c₀.rhs with
      | .inl d => .inl d
      | .inr _ =>
        .inr
          { approx := fun n =>
              (approxClass x h1 l hl k hk n).getInr
                ((approxClass_isLeft x h1 l hl k hk n).trans (by simp [c₀, h₀]))
            coh := fun n => by
              have hco := approxClass_coh x h1 l hl k hk n
              have hf1 : (approxClass x h1 l hl k hk (n + 1)).rhs.isLeft = false :=
                (approxClass_isLeft x h1 l hl k hk (n + 1)).trans (by simp [c₀, h₀])
              have hf0 : (approxClass x h1 l hl k hk n).rhs.isLeft = false :=
                (approxClass_isLeft x h1 l hl k hk n).trans (by simp [c₀, h₀])
              have hex : ∃ y, (approxClass x h1 l hl k hk (n + 1)).rhs = .inr y := by
                cases hr : (approxClass x h1 l hl k hk (n + 1)).rhs with
                | inl _ => simp [hr] at hf1
                | inr y => exact ⟨y, rfl⟩
              obtain ⟨y, hr1⟩ := hex
              have hr0 : (approxClass x h1 l hl k hk n).rhs = .inr (projApprox n y) := by
                rw [← hco]; simp [VClass.map_rhs, hr1]
              rw [VClass.getInr_eq_of_eq (h := hf1) hr1, VClass.getInr_eq_of_eq (h := hf0) hr0] } }

private theorem map_projTo_unfoldClass {K : Type v} {D : Type u} (x : DynCodeVal K D)
    (h1 : x.approx 1 ≠ Lifted.bot) (l : Loc) (hl : l ∈ (approxPair x h1 0).2.dom)
    (k : K) (hk : k ∈ (approxTable x h1 l hl 0).binds.dom) (n : ℕ) :
    VClass.map (DynCodeVal.projTo n) (unfoldClass x h1 l hl k hk) =
      approxClass x h1 l hl k hk n := by
  have hname : ∀ m, (approxClass x h1 l hl k hk m).name = (approxClass x h1 l hl k hk 0).name := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => exact (congrArg VClass.name (approxClass_coh x h1 l hl k hk m)).trans ih
  have hal : ∀ m, (approxClass x h1 l hl k hk m).aliases =
      (approxClass x h1 l hl k hk 0).aliases := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => exact (congrArg VClass.aliases (approxClass_coh x h1 l hl k hk m)).trans ih
  apply VClass.ext
  · exact (hname n).symm
  · rw [VClass.map_rhs]
    unfold unfoldClass
    dsimp only
    split
    · rename_i d h₀
      have hinl : ∀ m, (approxClass x h1 l hl k hk m).rhs = .inl d := by
        intro m; induction m with
        | zero => exact h₀
        | succ m ih =>
          have hco := congrArg VClass.rhs (approxClass_coh x h1 l hl k hk m)
          cases hr : (approxClass x h1 l hl k hk (m + 1)).rhs with
          | inl d' =>
            simp only [VClass.map_rhs, hr, Sum.map_inl, id_eq] at hco
            exact congrArg Sum.inl (Sum.inl.inj (hco.trans ih))
          | inr _ =>
            simp only [VClass.map_rhs, hr, Sum.map_inr] at hco
            rw [ih] at hco; cases hco
      rw [hinl n]; rfl
    · rename_i _ h₀
      have hf : (approxClass x h1 l hl k hk n).rhs.isLeft = false :=
        (approxClass_isLeft x h1 l hl k hk n).trans (by simp [h₀])
      cases hr : (approxClass x h1 l hl k hk n).rhs with
      | inl _ => simp [hr] at hf
      | inr y =>
        simp only [Sum.map_inr, Sum.inr.injEq]
        exact VClass.getInr_eq_of_eq (h := hf) hr
  · exact (hal n).symm

/-- Unfolding map `DynCodeVal K D → Lifted (D × VMap K D (DynCodeVal K D))`. -/
public def DynCodeVal.unfold {K : Type v} {D : Type u}
    (x : DynCodeVal K D) : Lifted (D × VMap K D (DynCodeVal K D)) :=
  match h1 : x.approx 1 with
  | .bot => .bot
  | .up _ =>
    have hne : x.approx 1 ≠ Lifted.bot := by rw [h1]; intro hc; cases hc
    .up ((approxPair x hne 0).1,
      { toFun := fun l =>
          match hl0 : (approxPair x hne 0).2.lookup l with
          | none => none
          | some _ =>
            have hl : l ∈ (approxPair x hne 0).2.dom :=
              ((approxPair x hne 0).2.mem_dom l).mpr
                (by change ((approxPair x hne 0).2.lookup l).isSome; simp [hl0])
            some
              { rel := (approxTable x hne l hl 0).rel
                binds :=
                  { toFun := fun k =>
                      match hk0 : (approxTable x hne l hl 0).binds.lookup k with
                      | none => none
                      | some _ =>
                        have hk : k ∈ (approxTable x hne l hl 0).binds.dom :=
                          ((approxTable x hne l hl 0).binds.mem_dom k).mpr
                            (by change ((approxTable x hne l hl 0).binds.lookup k).isSome
                                simp [hk0])
                        some (unfoldClass x hne l hl k hk)
                    dom := (approxTable x hne l hl 0).binds.dom
                    mem_dom := fun k => by
                      have hm := (approxTable x hne l hl 0).binds.mem_dom k
                      split
                      · rename_i hk0
                        simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
                        intro h; have hs := hm.mp h
                        change ((approxTable x hne l hl 0).binds.lookup k).isSome at hs
                        simp [hk0] at hs
                      · rename_i _ hk0
                        simp only [Option.isSome_some, iff_true]
                        exact hm.mpr (by
                          change ((approxTable x hne l hl 0).binds.lookup k).isSome
                          simp [hk0]) } }
        dom := (approxPair x hne 0).2.dom
        mem_dom := fun l => by
          have hm := (approxPair x hne 0).2.mem_dom l
          split
          · rename_i hl0
            simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
            intro h; have hs := hm.mp h
            change ((approxPair x hne 0).2.lookup l).isSome at hs
            simp [hl0] at hs
          · rename_i _ hl0
            simp only [Option.isSome_some, iff_true]
            exact hm.mpr (by change ((approxPair x hne 0).2.lookup l).isSome; simp [hl0]) })

/-- `fold (unfold x) = x`. -/
theorem DynCodeVal.fold_unfold {K : Type v} {D : Type u} (x : DynCodeVal K D) :
    DynCodeVal.fold (DynCodeVal.unfold x) = x := by
  apply DynCodeVal.ext; funext n
  cases n with
  | zero => exact BottomUnit.ext _ _
  | succ n =>
    unfold DynCodeVal.unfold
    split
    · rename_i h1
      exact (approx_succ_eq_bot x h1 n).symm
    · rename_i p₀ h1
      have hne : x.approx 1 ≠ Lifted.bot := by rw [h1]; intro hc; cases hc
      have hfst : ∀ m, (approxPair x hne m).1 = (approxPair x hne 0).1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => exact (approxPair_coh x hne m).1.trans ih
      rw [← up_liftedGetUp (x.approx (n + 1)) (approx_succ_ne_bot x hne n)]
      change Lifted.up ((approxPair x hne 0).1, _) = Lifted.up (approxPair x hne n)
      congr 1; apply Prod.ext
      · exact (hfst n).symm
      · apply DMap.ext_lookup; intro l
        rw [VMap.lookup_map, ← DMap.toFun_eq_lookup]
        dsimp only
        split
        · rename_i hl0
          have hl : l ∉ (approxPair x hne 0).2.dom := fun hm => by
            have his := ((approxPair x hne 0).2.mem_dom_iff_lookup l).mp hm
            simp [hl0] at his
          symm; cases h : (approxPair x hne n).2.lookup l with
          | none => rfl
          | some _ =>
            have hm := ((approxPair x hne n).2.mem_dom_iff_lookup l).mpr (by simp [h])
            exact absurd ((approxVMap_dom x hne n) ▸ hm) hl
        · rename_i _ hl0
          have hl : l ∈ (approxPair x hne 0).2.dom :=
            ((approxPair x hne 0).2.mem_dom_iff_lookup l).mpr (by simp [hl0])
          have hlk : (approxPair x hne n).2.lookup l = some (approxTable x hne l hl n) :=
            (Option.some_get _).symm
          rw [hlk]; dsimp only [Option.map_some]; congr 1
          have hrel : ∀ m, (approxTable x hne l hl m).rel = (approxTable x hne l hl 0).rel := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              exact (congrArg VTable.rel (approxTable_coh x hne l hl m)).trans ih
          apply VTable.ext
          · exact (hrel n).symm
          · apply DMap.ext_lookup; intro k
            rw [VTable.binds_map, DMap.lookup_map, ← DMap.toFun_eq_lookup]
            dsimp only
            split
            · rename_i hk0
              have hk : k ∉ (approxTable x hne l hl 0).binds.dom := fun hm => by
                have his := ((approxTable x hne l hl 0).binds.mem_dom_iff_lookup k).mp hm
                simp [hk0] at his
              symm; cases h : (approxTable x hne l hl n).binds.lookup k with
              | none => rfl
              | some _ =>
                have hm := ((approxTable x hne l hl n).binds.mem_dom_iff_lookup k).mpr (by simp [h])
                exact absurd ((approxTable_binds_dom x hne l hl n) ▸ hm) hk
            · rename_i _ hk0
              have hk : k ∈ (approxTable x hne l hl 0).binds.dom :=
                ((approxTable x hne l hl 0).binds.mem_dom_iff_lookup k).mpr (by simp [hk0])
              have hlk' : (approxTable x hne l hl n).binds.lookup k =
                  some (approxClass x hne l hl k hk n) := (Option.some_get _).symm
              rw [hlk']; dsimp only [Option.map_some]; congr 1
              exact map_projTo_unfoldClass x hne l hl k hk n

/-- `unfold (fold y) = y`. -/
theorem DynCodeVal.unfold_fold {K : Type v} {D : Type u}
    (y : Lifted (D × VMap K D (DynCodeVal K D))) :
    DynCodeVal.unfold (DynCodeVal.fold y) = y := by
  cases y with
  | bot => unfold DynCodeVal.unfold; rfl
  | up p =>
    rcases p with ⟨d, ν⟩
    let x : DynCodeVal K D := DynCodeVal.fold (.up (d, ν))
    have hx1 : x.approx 1 = Lifted.up (d, VMap.map (DynCodeVal.projTo 0) ν) := rfl
    have hne : x.approx 1 ≠ Lifted.bot := by rw [hx1]; intro hc; cases hc
    have hp0_fst : (approxPair x hne 0).1 = d := rfl
    have hp0_snd : (approxPair x hne 0).2 = VMap.map (DynCodeVal.projTo 0) ν := rfl
    change DynCodeVal.unfold x = Lifted.up (d, ν)
    unfold DynCodeVal.unfold
    split
    · rename_i h1; rw [hx1] at h1; cases h1
    · rename_i _ h1
      dsimp only; congr 1; apply Prod.ext
      · exact hp0_fst
      · apply DMap.ext_lookup; intro l
        rw [← DMap.toFun_eq_lookup]
        dsimp only
        split
        · rename_i hl0
          cases hv : ν.lookup l with
          | none => rfl
          | some v =>
            have hlk0 : (approxPair x hne 0).2.lookup l =
                some (VTable.map (DynCodeVal.projTo 0) v) := by
              rw [hp0_snd, VMap.lookup_map, hv]; rfl
            rw [hlk0] at hl0; cases hl0
        · rename_i v₀ hl0
          cases hv : ν.lookup l with
          | none =>
            have hlk0 : (approxPair x hne 0).2.lookup l = none := by
              rw [hp0_snd, VMap.lookup_map, hv]; rfl
            rw [hlk0] at hl0; cases hl0
          | some v =>
            have hl0' : l ∈ (approxPair x hne 0).2.dom :=
              ((approxPair x hne 0).2.mem_dom_iff_lookup l).mpr (by simp [hl0])
            have htab : ∀ m, approxTable x hne l hl0' m =
                VTable.map (DynCodeVal.projTo m) v := fun m => by
              unfold approxTable approxPair
              have hlk : (VMap.map (DynCodeVal.projTo m) ν).lookup l =
                  some (VTable.map (DynCodeVal.projTo m) v) := by
                rw [VMap.lookup_map, hv]; rfl
              exact Option.some.inj ((Option.some_get _).trans hlk)
            congr 1
            apply VTable.ext
            · change (approxTable x hne l hl0' 0).rel = v.rel
              rw [htab 0]; rfl
            · apply DMap.ext_lookup; intro k
              rw [← DMap.toFun_eq_lookup]
              dsimp only
              split
              · rename_i hk0
                cases hcls : v.binds.lookup k with
                | none => rfl
                | some cls =>
                  have hk0' : (approxTable x hne l hl0' 0).binds.lookup k =
                      some (VClass.map (DynCodeVal.projTo 0) cls) := by
                    rw [htab 0, VTable.binds_map, DMap.lookup_map, hcls]; rfl
                  rw [hk0'] at hk0; cases hk0
              · rename_i c₀ hk0
                cases hcls : v.binds.lookup k with
                | none =>
                  have hk0' : (approxTable x hne l hl0' 0).binds.lookup k = none := by
                    rw [htab 0, VTable.binds_map, DMap.lookup_map, hcls]; rfl
                  rw [hk0'] at hk0; cases hk0
                | some cls =>
                  have hk0' : k ∈ (approxTable x hne l hl0' 0).binds.dom :=
                    ((approxTable x hne l hl0' 0).binds.mem_dom_iff_lookup k).mpr (by simp [hk0])
                  have hcl : ∀ m, approxClass x hne l hl0' k hk0' m =
                      VClass.map (DynCodeVal.projTo m) cls := fun m => by
                    unfold approxClass
                    have hlk : (approxTable x hne l hl0' m).binds.lookup k =
                        some (VClass.map (DynCodeVal.projTo m) cls) := by
                      rw [htab m, VTable.binds_map, DMap.lookup_map, hcls]; rfl
                    exact Option.some.inj ((Option.some_get _).trans hlk)
                  congr 1
                  apply VClass.ext
                  · change (approxClass x hne l hl0' k hk0' 0).name = cls.name
                    rw [hcl 0]; rfl
                  · unfold unfoldClass
                    dsimp only
                    split
                    · rename_i d' hd'
                      rw [hcl 0] at hd'
                      cases hr : cls.rhs with
                      | inl d'' =>
                        simp only [VClass.map_rhs, hr, Sum.map_inl, id_eq, Sum.inl.injEq] at hd'
                        rw [hd']
                      | inr _ => simp [VClass.map_rhs, hr] at hd'
                    · rename_i c' hc'
                      rw [hcl 0] at hc'
                      cases hr : cls.rhs with
                      | inl _ => simp [VClass.map_rhs, hr] at hc'
                      | inr z =>
                        congr 1; apply DynCodeVal.ext; funext m
                        have hfm : (approxClass x hne l hl0' k hk0' m).rhs.isLeft = false := by
                          rw [hcl m]; simp [VClass.map_rhs, hr]
                        have hrm : (approxClass x hne l hl0' k hk0' m).rhs = .inr (z.approx m) := by
                          rw [hcl m]; simp [VClass.map_rhs, hr, DynCodeVal.projTo]
                        exact VClass.getInr_eq_of_eq (h := hfm) hrm
                  · change (approxClass x hne l hl0' k hk0' 0).aliases = cls.aliases
                    rw [hcl 0]; rfl

/-- `fold` reflects and preserves the domain order: `fold x ≤ fold y ↔ x ≤ y`. -/
theorem DynCodeVal.fold_le_iff {K : Type v} {D : Type u} [OmegaCompletePartialOrder D]
    {x y : Lifted (D × VMap K D (DynCodeVal K D))} :
    DynCodeVal.fold x ≤ DynCodeVal.fold y ↔ x ≤ y := by
  constructor
  · intro h
    cases x with
    | bot => exact bot_le
    | up px =>
      cases y with
      | bot =>
        have h1 := h 1
        change Lifted.up _ ≤ Lifted.bot at h1
        exact False.elim h1
      | up py =>
        rcases px with ⟨dx, νx⟩
        rcases py with ⟨dy, νy⟩
        have h1 := h 1
        change dx ≤ dy ∧ VMap.map (DynCodeVal.projTo 0) νx ≤ VMap.map (DynCodeVal.projTo 0) νy at h1
        refine ⟨h1.1, h1.2.1, fun l vx vy hlx hly => ?_⟩
        have hvl : ∀ n, VTable.map (DynCodeVal.projTo n) vx ≤ VTable.map (DynCodeVal.projTo n) vy :=
          fun n => by
            have hn := h (n + 1)
            change dx ≤ dy ∧
              VMap.map (DynCodeVal.projTo n) νx ≤ VMap.map (DynCodeVal.projTo n) νy at hn
            exact hn.2.2 l _ _
              (by change Option.map (VTable.map (DynCodeVal.projTo n)) (νx.lookup l) = _
                  rw [hlx]; rfl)
              (by change Option.map (VTable.map (DynCodeVal.projTo n)) (νy.lookup l) = _
                  rw [hly]; rfl)
        refine ⟨(hvl 0).1, (hvl 0).2.1, fun k cx cy hcx hcy => ?_⟩
        have hcl : ∀ n, VClass.map (DynCodeVal.projTo n) cx ≤ VClass.map (DynCodeVal.projTo n) cy :=
          fun n => (hvl n).2.2 k _ _
            (by change Option.map (VClass.map (DynCodeVal.projTo n)) (vx.binds.lookup k) = _
                rw [hcx]; rfl)
            (by change Option.map (VClass.map (DynCodeVal.projTo n)) (vy.binds.lookup k) = _
                rw [hcy]; rfl)
        refine ⟨(hcl 0).1, (hcl 0).2.1, ?_⟩
        cases hrx : cx.rhs with
        | inl dx' =>
          cases hry : cy.rhs with
          | inl dy' =>
            have hr0 := (hcl 0).2.2
            simp only [VClass.map_rhs, hrx, hry, Sum.map_inl, id_eq] at hr0
            exact hr0
          | inr _ =>
            have hr0 := (hcl 0).2.2
            simp only [VClass.map_rhs, hrx, hry, Sum.map_inl, Sum.map_inr, id_eq] at hr0
        | inr zx =>
          cases hry : cy.rhs with
          | inl _ =>
            have hr0 := (hcl 0).2.2
            simp only [VClass.map_rhs, hrx, hry, Sum.map_inl, Sum.map_inr, id_eq] at hr0
          | inr zy =>
            intro n
            have hrn := (hcl n).2.2
            simp only [VClass.map_rhs, hrx, hry, Sum.map_inr] at hrn
            exact hrn
  · intro h n
    cases n with
    | zero => trivial
    | succ n =>
      exact (Lifted.map_ωScottContinuous
        (prodMapId_ωScottContinuous
          (VMap.map_ωScottContinuous (DynCodeVal.projTo_ωScottContinuous n)))).monotone h

/-- Exact domain isomorphism `DynCodeVal K D ≃o Lifted (D × VMap K D (DynCodeVal K D))`
solving the §3.2 recursive code-domain equation (`main.tex` L1054–1072). -/
public def dynCodeIso (K : Type v) (D : Type u) [OmegaCompletePartialOrder D] :
    DynCodeVal K D ≃o Lifted (D × VMap K D (DynCodeVal K D)) where
  toFun := DynCodeVal.unfold
  invFun := DynCodeVal.fold
  left_inv := DynCodeVal.fold_unfold
  right_inv := DynCodeVal.unfold_fold
  map_rel_iff' {a b} := by
    change DynCodeVal.unfold a ≤ DynCodeVal.unfold b ↔ a ≤ b
    rw [← DynCodeVal.fold_le_iff, DynCodeVal.fold_unfold, DynCodeVal.fold_unfold]

/-- `DynCodeVal.unfold` is ω-Scott-continuous. -/
theorem DynCodeVal.unfold_ωScottContinuous {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] :
    ωScottContinuous (DynCodeVal.unfold (K := K) (D := D)) :=
  orderIso_ωScottContinuous (dynCodeIso K D)

/-- `DynCodeVal.fold` is ω-Scott-continuous. -/
theorem DynCodeVal.fold_ωScottContinuous {K : Type v} {D : Type u}
    [OmegaCompletePartialOrder D] :
    ωScottContinuous (DynCodeVal.fold (K := K) (D := D)) :=
  orderIso_ωScottContinuous (dynCodeIso K D).symm

/-! ### Canonicalization `canon` (§3.2, L1086–1135) -/

/-- Deterministically select the first non-canonical key in `v.orderedKeys`, or `none` if every
binding in `v` is already canonical (`Sum.inl`). -/
@[expose] public def VTable.firstNonCanonKey {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} (v : VTable K D C) : Option K :=
  v.orderedKeys.find? fun k =>
    match v.binds.lookup k with
    | some cls => !cls.rhs.isLeft
    | none => false

/-- Evaluation equation for `VTable.firstNonCanonKey`. -/
theorem VTable.firstNonCanonKey_eq {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} (v : VTable K D C) :
    v.firstNonCanonKey = v.orderedKeys.find? fun k =>
      match v.binds.lookup k with
      | some cls => !cls.rhs.isLeft
      | none => false := rfl

/-- `v.firstNonCanonKey = none ↔ v.IsCanonical`. -/
theorem VTable.firstNonCanonKey_eq_none_iff {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} (v : VTable K D C) :
    v.firstNonCanonKey = none ↔ v.IsCanonical := by
  unfold VTable.firstNonCanonKey
  rw [VTable.isCanonical_iff, List.find?_eq_none]
  constructor
  · intro h k cls hlk
    have hmem : k ∈ v.orderedKeys :=
      (v.mem_orderedKeys k).mpr
        ((v.binds.mem_dom k).mpr (by change (v.binds.lookup k).isSome; simp [hlk]))
    have hnot := h k hmem
    simp only [hlk, Bool.not_eq_true', Bool.not_eq_false] at hnot
    exact hnot
  · intro h k hk
    have hdom := (v.mem_orderedKeys k).mp hk
    obtain ⟨cls, hlk⟩ := Option.isSome_iff_exists.mp ((v.binds.mem_dom k).mp hdom)
    have hlk' : v.binds.lookup k = some cls := hlk
    simp [hlk', h k cls hlk']

/-- If `v.firstNonCanonKey = some k`, then `v.binds.lookup k = some cls` with
`cls.rhs.isLeft = false`. -/
theorem VTable.lookup_of_firstNonCanonKey_eq_some {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} {v : VTable K D C} {k : K}
    (h : v.firstNonCanonKey = some k) :
    ∃ cls, v.binds.lookup k = some cls ∧ cls.rhs.isLeft = false := by
  unfold VTable.firstNonCanonKey at h
  have hp := List.find?_some h
  cases hlk : v.binds.lookup k with
  | none => simp [hlk] at hp
  | some cls =>
    simp only [hlk, Bool.not_eq_true'] at hp
    exact ⟨cls, rfl, hp⟩

/-- `VTable.firstNonCanonKey` is invariant along the CPO order `v₁ ≤ v₂`. -/
theorem VTable.firstNonCanonKey_eq_of_le {K : Type u} [LinearOrder K]
    {D : Type v} {C : Type w} [PartialOrder D] [PartialOrder C]
    {v₁ v₂ : VTable K D C} (h : v₁ ≤ v₂) :
    v₁.firstNonCanonKey = v₂.firstNonCanonKey := by
  unfold VTable.firstNonCanonKey
  have hord : v₁.orderedKeys = v₂.orderedKeys := by
    rw [VTable.orderedKeys_eq, VTable.orderedKeys_eq]
    have hrank : ∀ k, v₁.rank k = v₂.rank k := fun k => by simp [VTable.rank_eq, h.2.1, h.1]
    have hko : v₁.keyOrder = v₂.keyOrder := by
      funext a b; exact propext (by simp [VTable.keyOrder_iff, hrank])
    simp [h.2.1, hko]
  rw [hord]
  have hpred : ∀ k ∈ v₂.orderedKeys,
      (match v₁.binds.lookup k with | some cls => !cls.rhs.isLeft | none => false) =
      (match v₂.binds.lookup k with | some cls => !cls.rhs.isLeft | none => false) := by
    intro k hk
    have hdom2 := (v₂.mem_orderedKeys k).mp hk
    have hdom1 : k ∈ v₁.binds.dom := h.2.1.symm ▸ hdom2
    obtain ⟨c₁, h1⟩ := Option.isSome_iff_exists.mp ((v₁.binds.mem_dom k).mp hdom1)
    obtain ⟨c₂, h2⟩ := Option.isSome_iff_exists.mp ((v₂.binds.mem_dom k).mp hdom2)
    have h1' : v₁.binds.lookup k = some c₁ := h1
    have h2' : v₂.binds.lookup k = some c₂ := h2
    rw [h1', h2']
    exact congrArg (!·) (VClass.isLeft_eq_of_le (h.2.2 k c₁ c₂ h1' h2'))
  generalize v₂.orderedKeys = ks at hpred ⊢
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons]
    rw [hpred a List.mem_cons_self]
    cases (match v₂.binds.lookup a with | some cls => !cls.rhs.isLeft | none => false) with
    | true => rfl
    | false => exact ih (fun k hk => hpred k (List.mem_cons_of_mem a hk))

/-- Single-step canonicalization update of `ν` at locus `l` and key `k` when `cls.rhs = inr d'`
and `unfold d' = up (d, ν'')` (`main.tex` L1101–1112). -/
@[expose] public def canonUpdate {K : Type v} [LinearOrder K] {D : Type u}
    (l : Loc) (k : K) (ν : VMap K D (DynCodeVal K D)) (cls : VClass D (DynCodeVal K D))
    (d : D) (ν'' : VMap K D (DynCodeVal K D)) : VMap K D (DynCodeVal K D) :=
  let v := VMap.lookupOrEmpty ν l
  let cls' : VClass D (DynCodeVal K D) := ⟨cls.name, .inl d, cls.aliases⟩
  let v' : VTable K D (DynCodeVal K D) := ⟨v.rel, v.binds.insert k cls'⟩
  VMap.merge (ν.insert l v') ν''

/-- Evaluation equation for `canonUpdate`. -/
theorem canonUpdate_eq {K : Type v} [LinearOrder K] {D : Type u}
    (l : Loc) (k : K) (ν : VMap K D (DynCodeVal K D)) (cls : VClass D (DynCodeVal K D))
    (d : D) (ν'' : VMap K D (DynCodeVal K D)) :
    canonUpdate l k ν cls d ν'' =
      VMap.merge
        (ν.insert l ⟨(VMap.lookupOrEmpty ν l).rel,
          (VMap.lookupOrEmpty ν l).binds.insert k ⟨cls.name, .inl d, cls.aliases⟩⟩) ν'' := rfl

/-- One step of the recursive canonicalization equation (`main.tex` L1097–1113), parameterized by
recursive continuation `f`. -/
@[expose] public def canonStepBody {K : Type v} [LinearOrder K] {D : Type u}
    (l : Loc)
    (f : VMap K D (DynCodeVal K D) → Lifted (VMap K D (DynCodeVal K D)))
    (ν : VMap K D (DynCodeVal K D)) : Lifted (VMap K D (DynCodeVal K D)) :=
  match (VMap.lookupOrEmpty ν l).firstNonCanonKey with
  | none => Lifted.up ν
  | some k =>
    match (VMap.lookupOrEmpty ν l).binds.lookup k with
    | none => Lifted.up ν
    | some cls =>
      match cls.rhs with
      | .inl _ => Lifted.up ν
      | .inr d' => Lifted.bind (DynCodeVal.unfold d') fun ⟨d, ν''⟩ =>
          f (canonUpdate l k ν cls d ν'')

private theorem canonUpdate_mono {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) (k : K)
    {ν₁ ν₂ : VMap K D (DynCodeVal K D)} (hν : ν₁ ≤ ν₂)
    {cls₁ cls₂ : VClass D (DynCodeVal K D)} (hcls : cls₁ ≤ cls₂)
    {d₁ d₂ : D} (hd : d₁ ≤ d₂)
    {ν''₁ ν''₂ : VMap K D (DynCodeVal K D)} (hν'' : ν''₁ ≤ ν''₂) :
    canonUpdate l k ν₁ cls₁ d₁ ν''₁ ≤ canonUpdate l k ν₂ cls₂ d₂ ν''₂ := by
  have hv : VMap.lookupOrEmpty ν₁ l ≤ VMap.lookupOrEmpty ν₂ l :=
    (VMap.lookupOrEmpty_ωScottContinuous l).monotone hν
  have hcls' : (⟨cls₁.name, .inl d₁, cls₁.aliases⟩ : VClass D (DynCodeVal K D)) ≤
      ⟨cls₂.name, .inl d₂, cls₂.aliases⟩ := ⟨hcls.1, hcls.2.1, hd⟩
  have hv' : (⟨(VMap.lookupOrEmpty ν₁ l).rel, (VMap.lookupOrEmpty ν₁ l).binds.insert k
      ⟨cls₁.name, .inl d₁, cls₁.aliases⟩⟩ : VTable K D (DynCodeVal K D)) ≤
      ⟨(VMap.lookupOrEmpty ν₂ l).rel, (VMap.lookupOrEmpty ν₂ l).binds.insert k
        ⟨cls₂.name, .inl d₂, cls₂.aliases⟩⟩ :=
    ⟨hv.1, (DMap.insert_ωScottContinuous k).monotone (show (_, _) ≤ (_, _) from ⟨hcls', hv.2⟩)⟩
  have hins : ν₁.insert l _ ≤ ν₂.insert l _ :=
    (DMap.insert_ωScottContinuous l).monotone (show (_, _) ≤ (_, _) from ⟨hv', hν⟩)
  exact (VMap.merge_ωScottContinuous).monotone (show (_, _) ≤ (_, _) from ⟨hins, hν''⟩)

private theorem canonStepBody_mono {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc)
    {f₁ f₂ : VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))} (hf : f₁ ≤ f₂)
    {ν₁ ν₂ : VMap K D (DynCodeVal K D)} (hν : ν₁ ≤ ν₂) :
    canonStepBody l f₁ ν₁ ≤ canonStepBody l f₂ ν₂ := by
  have hv : VMap.lookupOrEmpty ν₁ l ≤ VMap.lookupOrEmpty ν₂ l :=
    (VMap.lookupOrEmpty_ωScottContinuous l).monotone hν
  have hkey := VTable.firstNonCanonKey_eq_of_le hv
  cases hk : (VMap.lookupOrEmpty ν₂ l).firstNonCanonKey with
  | none =>
    simp only [canonStepBody, hkey, hk]; exact hν
  | some k =>
    obtain ⟨cls₂, hlk2, hf2⟩ := VTable.lookup_of_firstNonCanonKey_eq_some hk
    obtain ⟨cls₁, hlk1, hf1⟩ := VTable.lookup_of_firstNonCanonKey_eq_some (hkey.trans hk)
    simp only [canonStepBody, hkey, hk, hlk1, hlk2]
    have hcls : cls₁ ≤ cls₂ := hv.2.2 k cls₁ cls₂ hlk1 hlk2
    cases hr1 : cls₁.rhs with
    | inl _ => simp [hr1] at hf1
    | inr d'₁ =>
      cases hr2 : cls₂.rhs with
      | inl _ => simp [hr2] at hf2
      | inr d'₂ =>
        have hd' : d'₁ ≤ d'₂ := by
          have hr := hcls.2.2; rw [hr1, hr2] at hr; exact hr
        have hu : DynCodeVal.unfold d'₁ ≤ DynCodeVal.unfold d'₂ :=
          DynCodeVal.unfold_ωScottContinuous.monotone hd'
        cases hu1 : DynCodeVal.unfold d'₁ with
        | bot =>
          simp only [hu1, Lifted.bind_bot]; exact bot_le
        | up p₁ =>
          cases hu2 : DynCodeVal.unfold d'₂ with
          | bot => rw [hu1, hu2] at hu; exact False.elim hu
          | up p₂ =>
            rw [hu1, hu2] at hu
            rcases p₁ with ⟨d₁, ν''₁⟩
            rcases p₂ with ⟨d₂, ν''₂⟩
            simp only [hu1, hu2, Lifted.bind_up]
            exact le_trans (hf _)
              (f₂.monotone (canonUpdate_mono l k hν hcls hu.1 hu.2))

private theorem canonStepBody_ωScottContinuous_ν {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc)
    (f : VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))) :
    ωScottContinuous (canonStepBody l f) := by
  have hmono : Monotone (canonStepBody l f) := fun _ _ hν => canonStepBody_mono l le_rfl hν
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨hmono, fun c => ?_⟩
  let vC : Chain (VTable K D (DynCodeVal K D)) :=
    c.map ⟨fun ν => VMap.lookupOrEmpty ν l, (VMap.lookupOrEmpty_ωScottContinuous l).monotone⟩
  have hvSup : VMap.lookupOrEmpty (ωSup c) l = ωSup vC :=
    (VMap.lookupOrEmpty_ωScottContinuous l).map_ωSup c
  have hkeyAll : ∀ i, (vC i).firstNonCanonKey = (vC 0).firstNonCanonKey := fun i =>
    (VTable.firstNonCanonKey_eq_of_le (vC.monotone (Nat.zero_le i))).symm
  have hkeySup : (VMap.lookupOrEmpty (ωSup c) l).firstNonCanonKey = (vC 0).firstNonCanonKey := by
    rw [hvSup]; exact (VTable.firstNonCanonKey_eq_of_le (le_ωSup vC 0)).symm
  cases hk0 : (vC 0).firstNonCanonKey with
  | none =>
    have hL : canonStepBody l f (ωSup c) = Lifted.up (ωSup c) := by
      simp only [canonStepBody, hkeySup, hk0]
    have hR : ∀ i, canonStepBody l f (c i) = Lifted.up (c i) := fun i => by
      have hki : ((c i).lookupOrEmpty l).firstNonCanonKey = none := (hkeyAll i).trans hk0
      simp only [canonStepBody, hki]
    rw [hL, Lifted.up_ωScottContinuous.map_ωSup]
    apply congrArg ωSup; apply Chain.ext; funext i; exact (hR i).symm
  | some k =>
    obtain ⟨cls₀, hlk0, hf0⟩ := VTable.lookup_of_firstNonCanonKey_eq_some hk0
    let bC : Chain (DMap K (VClass D (DynCodeVal K D))) := vC.map VTable.bindsHom
    have hkDom : k ∈ (bC 0).dom :=
      (vC 0).binds.mem_dom k |>.mpr (by change ((vC 0).binds.lookup k).isSome; simp [hlk0])
    let clsC : Chain (VClass D (DynCodeVal K D)) := DMap.chainAt bC k hkDom
    have hcls0_eq : clsC 0 = cls₀ := DMap.chainAt_eq_of_lookup bC k hkDom 0 hlk0
    have hlkSup : (VMap.lookupOrEmpty (ωSup c) l).binds.lookup k = some (ωSup clsC) := by
      rw [hvSup]; exact DMap.lookup_ωSup_of_mem bC hkDom
    have hclsF0 : (clsC 0).rhs.isLeft = false := by rw [hcls0_eq]; exact hf0
    let d'C : Chain (DynCodeVal K D) := VClass.chainInr clsC hclsF0
    have hrSup : (ωSup clsC).rhs = .inr (ωSup d'C) := VClass.rhs_ωSup_inr clsC hclsF0
    let uC : Chain (Lifted (D × VMap K D (DynCodeVal K D))) :=
      d'C.map ⟨DynCodeVal.unfold, DynCodeVal.unfold_ωScottContinuous.monotone⟩
    have huSup : DynCodeVal.unfold (ωSup d'C) = ωSup uC :=
      DynCodeVal.unfold_ωScottContinuous.map_ωSup d'C
    have hstep_i : ∀ i, canonStepBody l f (c i) =
        Lifted.bind (uC i) fun ⟨d, ν''⟩ => f (canonUpdate l k (c i) (clsC i) d ν'') := fun i => by
      have hki : ((c i).lookupOrEmpty l).firstNonCanonKey = some k := (hkeyAll i).trans hk0
      obtain ⟨clsi, hlki, hfi⟩ := VTable.lookup_of_firstNonCanonKey_eq_some hki
      have hclsi : clsC i = clsi := DMap.chainAt_eq_of_lookup bC k hkDom i hlki
      cases hri : clsi.rhs with
      | inl _ => simp [hri] at hfi
      | inr d'i =>
        have hdi : d'C i = d'i := by
          have hfi' : (clsC i).rhs.isLeft = false := by rw [hclsi]; exact hfi
          change (clsC i).getInr hfi' = d'i
          exact VClass.getInr_eq_of_eq (h := hfi') (by rw [hclsi]; exact hri)
        simp only [canonStepBody, hki, hlki, hri, hclsi]
        change Lifted.bind (DynCodeVal.unfold d'i) _ = Lifted.bind (DynCodeVal.unfold (d'C i)) _
        rw [hdi]
    have hstepSup : canonStepBody l f (ωSup c) =
        Lifted.bind (ωSup uC) fun ⟨d, ν''⟩ => f (canonUpdate l k (ωSup c) (ωSup clsC) d ν'') := by
      simp only [canonStepBody, hkeySup, hk0, hlkSup, hrSup, huSup]
    rw [hstepSup]
    by_cases hall : ∀ i, uC i = Lifted.bot
    · rw [Lifted.ωSup_of_all_bot hall]
      symm
      apply Lifted.ωSup_of_all_bot
      intro i
      change canonStepBody l f (c i) = Lifted.bot
      rw [hstep_i i, hall i]; rfl
    · classical
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      cases hp0 : uC i₀ with
      | bot => exact absurd hp0 hi₀
      | up p₀ =>
        have htail_ex : ∀ j, ∃ p, uC (i₀ + j) = Lifted.up p := fun j => by
          have hle : uC i₀ ≤ uC (i₀ + j) := uC.monotone (Nat.le_add_right i₀ j)
          rw [hp0] at hle
          cases hj : uC (i₀ + j) with
          | bot => rw [hj] at hle; exact False.elim hle
          | up pj => exact ⟨pj, rfl⟩
        let tailP : Chain (D × VMap K D (DynCodeVal K D)) :=
          ⟨fun j => (htail_ex j).choose, fun j₁ j₂ hle => by
            have hu : uC (i₀ + j₁) ≤ uC (i₀ + j₂) := uC.monotone (Nat.add_le_add_left hle i₀)
            rw [(htail_ex j₁).choose_spec, (htail_ex j₂).choose_spec] at hu
            exact hu⟩
        have htail_eq : ∀ j, uC (i₀ + j) = Lifted.up (tailP j) := fun j => (htail_ex j).choose_spec
        rw [Lifted.ωSup_eq_up_of_tail (c := uC) i₀ tailP htail_eq]
        change f (canonUpdate l k (ωSup c) (ωSup clsC) (ωSup (tailP.map OrderHom.fst))
            (ωSup (tailP.map OrderHom.snd))) = _
        let cS : Chain (VMap K D (DynCodeVal K D)) :=
          ⟨fun j => c (i₀ + j), fun a b hab => c.monotone (Nat.add_le_add_left hab i₀)⟩
        let clsS : Chain (VClass D (DynCodeVal K D)) :=
          ⟨fun j => clsC (i₀ + j), fun a b hab => clsC.monotone (Nat.add_le_add_left hab i₀)⟩
        have hcShift : ωSup c = ωSup cS := by
          apply le_antisymm
          · apply ωSup_le; intro i
            exact le_trans (c.monotone (Nat.le_add_left i i₀)) (le_ωSup cS i)
          · apply ωSup_le; intro j; exact le_ωSup c (i₀ + j)
        have hclsShift : ωSup clsC = ωSup clsS := by
          apply le_antisymm
          · apply ωSup_le; intro i
            exact le_trans (clsC.monotone (Nat.le_add_left i i₀)) (le_ωSup clsS i)
          · apply ωSup_le; intro j; exact le_ωSup clsC (i₀ + j)
        let updC : Chain (VMap K D (DynCodeVal K D)) :=
          ⟨fun j => canonUpdate l k (cS j) (clsS j) (tailP j).1 (tailP j).2,
            fun a b hab => canonUpdate_mono l k (cS.monotone hab) (clsS.monotone hab)
              (tailP.monotone hab).1 (tailP.monotone hab).2⟩
        have hupd : canonUpdate l k (ωSup cS) (ωSup clsS) (ωSup (tailP.map OrderHom.fst))
            (ωSup (tailP.map OrderHom.snd)) = ωSup updC := by
          unfold canonUpdate; dsimp only
          have hvS : VMap.lookupOrEmpty (ωSup cS) l =
              ωSup (cS.map ⟨fun ν => VMap.lookupOrEmpty ν l,
                (VMap.lookupOrEmpty_ωScottContinuous l).monotone⟩) :=
            (VMap.lookupOrEmpty_ωScottContinuous l).map_ωSup cS
          let newClsC : Chain (VClass D (DynCodeVal K D)) :=
            ⟨fun j => ⟨(clsS j).name, .inl (tailP j).1, (clsS j).aliases⟩,
              fun a b hab => ⟨(clsS.monotone hab).1, (clsS.monotone hab).2.1,
                (tailP.monotone hab).1⟩⟩
          have hnewCls : (⟨(ωSup clsS).name, .inl (ωSup (tailP.map OrderHom.fst)),
              (ωSup clsS).aliases⟩ : VClass D (DynCodeVal K D)) = ωSup newClsC := by
            apply VClass.ext
            · exact (le_ωSup clsS 0).1.symm.trans (le_ωSup newClsC 0).1
            · symm
              exact (VClass.rhs_ωSup_inl newClsC rfl).trans (by rfl)
            · exact (le_ωSup clsS 0).2.1.symm.trans (le_ωSup newClsC 0).2.1
          let vS : Chain (VTable K D (DynCodeVal K D)) :=
            cS.map ⟨fun ν => VMap.lookupOrEmpty ν l,
              (VMap.lookupOrEmpty_ωScottContinuous l).monotone⟩
          let v'C : Chain (VTable K D (DynCodeVal K D)) :=
            ⟨fun j => ⟨(vS j).rel, (vS j).binds.insert k (newClsC j)⟩, fun a b hab =>
              ⟨(vS.monotone hab).1,
                (DMap.insert_ωScottContinuous k).monotone
                  (show (_, _) ≤ (_, _) from ⟨newClsC.monotone hab, (vS.monotone hab).2⟩)⟩⟩
          have hv' : (⟨(VMap.lookupOrEmpty (ωSup cS) l).rel,
              (VMap.lookupOrEmpty (ωSup cS) l).binds.insert k
                ⟨(ωSup clsS).name, .inl (ωSup (tailP.map OrderHom.fst)),
                  (ωSup clsS).aliases⟩⟩ : VTable K D (DynCodeVal K D)) = ωSup v'C := by
            rw [hvS, hnewCls]
            apply VTable.ext
            · rfl
            · have hins := (DMap.insert_ωScottContinuous (α := K)
                (β := VClass D (DynCodeVal K D)) k).map_ωSup
                (newClsC.zip (vS.map VTable.bindsHom))
              rw [Prod.ωSup_zip] at hins
              exact hins
          let insC : Chain (VMap K D (DynCodeVal K D)) :=
            ⟨fun j => (cS j).insert l (v'C j), fun a b hab =>
              (DMap.insert_ωScottContinuous l).monotone
                (show (_, _) ≤ (_, _) from ⟨v'C.monotone hab, cS.monotone hab⟩)⟩
          have hins : (ωSup cS).insert l (ωSup v'C) = ωSup insC := by
            have h := (DMap.insert_ωScottContinuous (α := Loc)
              (β := VTable K D (DynCodeVal K D)) l).map_ωSup (v'C.zip cS)
            rw [Prod.ωSup_zip] at h
            exact h
          rw [hv', hins]
          have hm := (VMap.merge_ωScottContinuous (K := K) (D := D)
            (C := DynCodeVal K D)).map_ωSup (insC.zip (tailP.map OrderHom.snd))
          rw [Prod.ωSup_zip] at hm
          exact hm
        rw [hcShift, hclsShift, hupd, f.ωScottContinuous.map_ωSup]
        apply le_antisymm
        · apply ωSup_le; intro j
          have hgoal : f (updC j) = canonStepBody l f (c (i₀ + j)) := by
            rw [hstep_i (i₀ + j), htail_eq j]; rfl
          change f (updC j) ≤ _
          rw [hgoal]
          exact le_ωSup (c.map ⟨canonStepBody l f, hmono⟩) (i₀ + j)
        · apply ωSup_le; intro i
          have hle := (c.map ⟨canonStepBody l f, hmono⟩).monotone (Nat.le_add_left i i₀)
          have hgoal : canonStepBody l f (c (i₀ + i)) = f (updC i) := by
            rw [hstep_i (i₀ + i), htail_eq i]; rfl
          exact le_trans hle (by
            change canonStepBody l f (c (i₀ + i)) ≤ _
            rw [hgoal]
            exact le_ωSup (updC.map ⟨f, f.monotone⟩) i)

/-- Single-step canonicalization functional
`canonStep l : (VMap →𝒄 Lifted VMap) →𝒄 (VMap →𝒄 Lifted VMap)`. -/
public noncomputable def canonStep {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) :
    (VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))) →𝒄
    (VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))) where
  toFun f := ContinuousHom.ofFun (canonStepBody l f) (canonStepBody_ωScottContinuous_ν l f)
  monotone' _ _ hf ν := canonStepBody_mono l hf le_rfl
  map_ωSup' fc := by
    apply ContinuousHom.ext; intro ν
    let stepChain : Chain (VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))) :=
      fc.map ⟨fun f => ContinuousHom.ofFun (canonStepBody l f)
        (canonStepBody_ωScottContinuous_ν l f), fun _ _ hf ν' => canonStepBody_mono l hf le_rfl⟩
    let evalStep : Chain (Lifted (VMap K D (DynCodeVal K D))) :=
      stepChain.map ⟨fun f => f ν, fun _ _ hf => hf ν⟩
    change canonStepBody l (ωSup fc : VMap K D (DynCodeVal K D) →𝒄
      Lifted (VMap K D (DynCodeVal K D))) ν = ωSup evalStep
    cases hk : (VMap.lookupOrEmpty ν l).firstNonCanonKey with
    | none =>
      simp only [canonStepBody, hk]
      symm; apply le_antisymm
      · apply ωSup_le; intro i
        change canonStepBody l (fc i) ν ≤ Lifted.up ν
        simp only [canonStepBody, hk]; exact le_rfl
      · exact le_trans (by change Lifted.up ν ≤ canonStepBody l (fc 0) ν
                           simp only [canonStepBody, hk]; exact le_rfl)
          (le_ωSup evalStep 0)
    | some k =>
      obtain ⟨cls, hlk, hf⟩ := VTable.lookup_of_firstNonCanonKey_eq_some hk
      cases hr : cls.rhs with
      | inl _ => simp [hr] at hf
      | inr d' =>
        cases hu : DynCodeVal.unfold d' with
        | bot =>
          simp only [canonStepBody, hk, hlk, hr, hu]
          symm; apply Lifted.ωSup_of_all_bot; intro i
          change canonStepBody l (fc i) ν = Lifted.bot
          simp only [canonStepBody, hk, hlk, hr, hu]; rfl
        | up p =>
          rcases p with ⟨d, ν''⟩
          simp only [canonStepBody, hk, hlk, hr, hu]
          change ωSup (fc.map ⟨fun f => f (canonUpdate l k ν cls d ν''),
            fun _ _ hf => hf _⟩) = ωSup evalStep
          apply congrArg ωSup; apply Chain.ext; funext i
          change fc i (canonUpdate l k ν cls d ν'') = canonStepBody l (fc i) ν
          simp only [canonStepBody, hk, hlk, hr, hu]; rfl

/-- Canonicalization `canonAt l : VMap →𝒄 Lifted VMap` at a fixed locus `l` defined as the Kleene
least fixed point of `canonStep l` (§3.2, L1095–1113). -/
noncomputable def canonAt {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) :
    VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D)) :=
  ωSup (fixedPoints.iterateChain (canonStep l).toOrderHom
    (ContinuousHom.const Lifted.bot) (fun _ => bot_le))

/-- Canonicalization operator `canon ν l` of §3.2 (`main.tex` L1091–1135). -/
noncomputable def canon {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (ν : VMap K D (DynCodeVal K D)) (l : Loc) :
    Lifted (VMap K D (DynCodeVal K D)) :=
  canonAt l ν

/-- `canonAt l` satisfies the fixed-point equation `canonStep l (canonAt l) = canonAt l`. -/
theorem canonAt_fixedPoint {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) :
    canonStep l (canonAt (K := K) (D := D) l) = canonAt l :=
  fixedPoints.ωSup_iterate_mem_fixedPoint (canonStep l) (ContinuousHom.const Lifted.bot)
    (fun _ => bot_le)

/-- `canonAt l` is the least fixed point of `canonStep l`. -/
theorem canonAt_le_fixedPoint {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc)
    {g : VMap K D (DynCodeVal K D) →𝒄 Lifted (VMap K D (DynCodeVal K D))}
    (hg : canonStep l g = g) :
    canonAt l ≤ g :=
  fixedPoints.ωSup_iterate_le_fixedPoint (canonStep l) (ContinuousHom.const Lifted.bot)
    (fun _ => bot_le) hg (fun _ => bot_le)

/-- `fun ν => canon ν l` is ω-Scott-continuous. -/
theorem canon_ωScottContinuous {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) :
    ωScottContinuous (fun ν : VMap K D (DynCodeVal K D) => canon ν l) :=
  (canonAt l).ωScottContinuous

/-- Fixed-point unfolding equation for `canon` (`main.tex` L1097–1113). -/
theorem canon_eq {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (ν : VMap K D (DynCodeVal K D)) (l : Loc) :
    canon ν l = canonStepBody l (fun ν' => canon ν' l) ν := by
  have hfp := congrArg (fun f => f ν) (canonAt_fixedPoint (K := K) (D := D) l)
  exact hfp.symm.trans rfl

/-- Base case of `canon`: if `ν(l)` is already canonical, `canon ν l = Lifted.up ν` (L1099). -/
theorem canon_of_isCanonical {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] {ν : VMap K D (DynCodeVal K D)} {l : Loc}
    (h : (VMap.lookupOrEmpty ν l).IsCanonical) :
    canon ν l = Lifted.up ν := by
  rw [canon_eq]
  unfold canonStepBody; dsimp only
  rw [(VTable.firstNonCanonKey_eq_none_iff _).mpr h]

/-- Recursive step of `canon` when the selected non-canonical class unfolds to `Lifted.up (d, ν'')`
(`main.tex` L1101–1112). -/
theorem canon_step_of_inr {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] {ν : VMap K D (DynCodeVal K D)} {l : Loc} {k : K}
    {cls : VClass D (DynCodeVal K D)} {d' : DynCodeVal K D} {d : D}
    {ν'' : VMap K D (DynCodeVal K D)}
    (hk : (VMap.lookupOrEmpty ν l).firstNonCanonKey = some k)
    (hlk : (VMap.lookupOrEmpty ν l).binds.lookup k = some cls)
    (hrhs : cls.rhs = .inr d')
    (hu : DynCodeVal.unfold d' = Lifted.up (d, ν'')) :
    canon ν l = canon (canonUpdate l k ν cls d ν'') l := by
  rw [canon_eq]
  simp only [canonStepBody, hk, hlk, hrhs, hu]; rfl

/-- Divergence step of `canon`: if the selected non-canonical RHS unfolds to `⊥`, then
`canon ν l = ⊥` (`main.tex` L1118–1119). -/
theorem canon_step_of_inr_bot {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] {ν : VMap K D (DynCodeVal K D)} {l : Loc} {k : K}
    {cls : VClass D (DynCodeVal K D)} {d' : DynCodeVal K D}
    (hk : (VMap.lookupOrEmpty ν l).firstNonCanonKey = some k)
    (hlk : (VMap.lookupOrEmpty ν l).binds.lookup k = some cls)
    (hrhs : cls.rhs = .inr d')
    (hu : DynCodeVal.unfold d' = Lifted.bot) :
    canon ν l = Lifted.bot := by
  rw [canon_eq]
  simp only [canonStepBody, hk, hlk, hrhs, hu]; rfl

private theorem canonStep_iterate_output_isCanonical {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] (l : Loc) :
    ∀ (n : ℕ) (ν ν' : VMap K D (DynCodeVal K D)),
      ((canonStep l)^[n] (ContinuousHom.const Lifted.bot)) ν = Lifted.up ν' →
      (VMap.lookupOrEmpty ν' l).IsCanonical
  | 0, _, _, h => by cases h
  | n + 1, ν, ν', h => by
    rw [Function.iterate_succ_apply'] at h
    change canonStepBody l ((canonStep l)^[n] (ContinuousHom.const Lifted.bot)) ν =
      Lifted.up ν' at h
    cases hk : (VMap.lookupOrEmpty ν l).firstNonCanonKey with
    | none =>
      simp only [canonStepBody, hk] at h
      injection h with heq
      rw [← heq]
      exact (VTable.firstNonCanonKey_eq_none_iff _).mp hk
    | some k =>
      obtain ⟨cls, hlk, hf⟩ := VTable.lookup_of_firstNonCanonKey_eq_some hk
      cases hr : cls.rhs with
      | inl _ => simp [hr] at hf
      | inr d' =>
        cases hu : DynCodeVal.unfold d' with
        | bot => simp only [canonStepBody, hk, hlk, hr, hu] at h; cases h
        | up p =>
          rcases p with ⟨d, ν''⟩
          simp only [canonStepBody, hk, hlk, hr, hu] at h
          exact canonStep_iterate_output_isCanonical l n (canonUpdate l k ν cls d ν'') ν' h

/-- Specification theorem for `canon` (`main.tex` L1093–1094): whenever `canon ν l` terminates with
`Lifted.up ν'`, every virtual binding in `ν'(l)` is canonical (`Sum.inl`). -/
theorem canon_output_isCanonical {K : Type v} [LinearOrder K] {D : Type u}
    [OmegaCompletePartialOrder D] {ν ν' : VMap K D (DynCodeVal K D)} {l : Loc}
    (h : canon ν l = Lifted.up ν') :
    (VMap.lookupOrEmpty ν' l).IsCanonical := by
  let ch := fixedPoints.iterateChain (canonStep (K := K) (D := D) l).toOrderHom
    (ContinuousHom.const Lifted.bot) (fun _ => bot_le)
  let evalCh : Chain (Lifted (VMap K D (DynCodeVal K D))) :=
    ch.map ⟨fun f => f ν, fun _ _ hf => hf ν⟩
  have hsup : ωSup evalCh = Lifted.up ν' := h
  have hex : ∃ n, evalCh n ≠ Lifted.bot := by
    by_contra hall
    push Not at hall
    have hbot : ωSup evalCh = Lifted.bot := Lifted.ωSup_of_all_bot hall
    rw [hbot] at hsup
    cases hsup
  obtain ⟨n, hn⟩ := hex
  cases hvn : evalCh n with
  | bot => exact absurd hvn hn
  | up νₙ =>
    have hcn : (VMap.lookupOrEmpty νₙ l).IsCanonical :=
      canonStep_iterate_output_isCanonical l n ν νₙ hvn
    have hle : Lifted.up νₙ ≤ Lifted.up ν' := by
      rw [← hvn, ← hsup]
      exact le_ωSup evalCh n
    have hvle : VMap.lookupOrEmpty νₙ l ≤ VMap.lookupOrEmpty ν' l :=
      (VMap.lookupOrEmpty_ωScottContinuous l).monotone hle
    exact (VTable.firstNonCanonKey_eq_none_iff _).mp
      ((VTable.firstNonCanonKey_eq_of_le hvle).symm.trans
        ((VTable.firstNonCanonKey_eq_none_iff _).mpr hcn))

end

end Papers.arxiv_2201_00495
