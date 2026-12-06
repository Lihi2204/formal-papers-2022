/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.DatalogBoundedness
public import Papers.arxiv_2209_04837.DatalogStratified
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint.Definability
public import CslibFrontier.Logics.FirstOrder.Operator.Definability.Finite
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fixed-Point Translations: `S-DATALOG^r ⊆ FO(LFP)` and `S-DATALOG ≡ FO(BFP)`

This module develops the forward fixed-point half of Theorem 2 (`thm:S-DALG^r=FO(LFP)`,
`revisedhorn.tex:829-885`) and the bounded fixed-point logic `FO(BFP)` (`revisedhorn.tex:886-888`,
used for Corollary 6):

* `sdatalogR_to_foLFP`: every stratified Datalog formula (`S-DATALOG^r`, and in fact arbitrary
  `StratifiedFormula`) is equivalent on **all** structures (empty, singleton, finite, or infinite)
  to a checked `FO(LFP)` formula `Cslib.Logic.FO.LFP.Formula L [] (Fin free)`.
* `BFPFormula`: first-order logic with bounded / existential-positive fixed points `FO(BFP)`,
  together with a semantics-preserving embedding `BFPFormula.toLFP` into `FO(LFP)`.
-/

public section

universe u v w z s t

open FirstOrder Language Cslib.Logic.FO

namespace Papers.arxiv_2209_04837

/-! ### Helper lemmas for `Cslib.Logic.FO.Operator` -/

section OperatorHelpers

variable {L : Language.{u, v}} {O : Type s} {shape : O → Operator.Shape}
  {policy : Operator.Policy shape}

/-- Map relation variables along a context-preserving map `f : RelVar Γ₁ → RelVar Γ₂`. -/
@[expose] def liftRelVarMap (Δ : List ℕ) {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) :
    ∀ {k}, Operator.RelVar (Δ ++ Γ₁) k → Operator.RelVar (Δ ++ Γ₂) k :=
  match Δ with
  | [] => fun r => f r
  | _ :: Δ' => fun r => match r with
    | .here => .here
    | .there r' => .there (liftRelVarMap Δ' f r')

private theorem split_liftRelVarMap (Δ : List ℕ) {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    {k : ℕ} (r : Operator.RelVar (Δ ++ Γ₁) k) :
    (liftRelVarMap Δ f r).split Δ = Sum.map id (fun r' => f r') (r.split Δ) := by
  induction Δ with
  | nil => rfl
  | cons _ Δ' ih =>
    cases r with
    | here => rfl
    | there r' =>
      simp only [liftRelVarMap, Operator.RelVar.split, ih]
      cases r'.split Δ' <;> rfl

/-- Lift an operator formula along a relation-variable renaming. -/
@[expose] def liftRelVars {Γ₁ Γ₂ : List ℕ} {α : Type w}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) :
    Operator.Formula L shape Γ₁ α → Operator.Formula L shape Γ₂ α
  | .ofFO φ => .ofFO φ
  | .rel r args => .rel (f r) args
  | .neg φ => .neg (liftRelVars f φ)
  | .conj φ ψ => .conj (liftRelVars f φ) (liftRelVars f ψ)
  | .ex φ => .ex (liftRelVars f φ)
  | .op o body args =>
    .op o (fun i => liftRelVars (liftRelVarMap ((shape o).binder i).relations f) (body i)) args

private theorem realize_liftRelVars {M : Type z} [L.Structure M]
    (I : Operator.Interpretation shape M) {Γ₁ Γ₂ : List ℕ} {α : Type w}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    (φ : Operator.Formula L shape Γ₁ α)
    (ρ₁ : Operator.RelEnv Γ₁ M) (ρ₂ : Operator.RelEnv Γ₂ M)
    (hρ : ∀ {k} (r : Operator.RelVar Γ₁ k), ρ₂ (f r) = ρ₁ r)
    (v : α → M) :
    (liftRelVars f φ).Realize I ρ₂ v ↔ φ.Realize I ρ₁ v := by
  induction φ generalizing Γ₂ with
  | ofFO _ => rfl
  | rel r args => simp [liftRelVars, hρ]
  | neg _ ih => exact not_congr (ih f ρ₁ ρ₂ hρ v)
  | conj _ _ ih₁ ih₂ => exact and_congr (ih₁ f ρ₁ ρ₂ hρ v) (ih₂ f ρ₁ ρ₂ hρ v)
  | ex _ ih => exact exists_congr fun x => ih f ρ₁ ρ₂ hρ _
  | op o body args ih =>
    simp only [liftRelVars, Operator.Formula.Realize]
    refine iff_of_eq (congrArg (fun F => I o F _) (funext fun i => funext fun δ => funext fun xs =>
      propext (ih i (liftRelVarMap ((shape o).binder i).relations f) (δ.append ρ₁) (δ.append ρ₂)
        (fun {k} r => by
          simp only [Operator.RelEnv.append, split_liftRelVarMap]
          cases r.split ((shape o).binder i).relations with
          | inl _ => rfl
          | inr r' => exact hρ r')
        (Sum.elim v xs))))

private theorem checkPolarity_liftRelVars (variance : Operator.Variances shape)
    {Γ₁ Γ₂ : List ℕ} {α : Type w}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    (φ : Operator.Formula L shape Γ₁ α) (sign : Bool)
    (mark₁ : Operator.Marking Γ₁) (mark₂ : Operator.Marking Γ₂)
    (hm : ∀ {k} (r : Operator.RelVar Γ₁ k), mark₂ (f r) = mark₁ r) :
    (liftRelVars f φ).checkPolarity variance sign mark₂ =
      φ.checkPolarity variance sign mark₁ := by
  induction φ generalizing Γ₂ sign with
  | ofFO _ => rfl
  | rel r _ => simp [liftRelVars, Operator.Formula.checkPolarity, hm]
  | neg _ ih => exact ih f _ mark₁ mark₂ hm
  | conj _ _ ih₁ ih₂ =>
    simp [liftRelVars, Operator.Formula.checkPolarity, ih₁ f _ mark₁ mark₂ hm,
      ih₂ f _ mark₁ mark₂ hm]
  | ex _ ih => exact ih f _ mark₁ mark₂ hm
  | op o body args ih =>
    simp only [liftRelVars, Operator.Formula.checkPolarity]
    have hslot : ∀ i {k} (r : Operator.RelVar (((shape o).binder i).relations ++ _) k),
        (mark₂.outer ((shape o).binder i).relations)
          (liftRelVarMap ((shape o).binder i).relations f r) =
        (mark₁.outer ((shape o).binder i).relations) r := by
      intro i k r
      simp only [Operator.Marking.outer, split_liftRelVarMap]
      cases r.split ((shape o).binder i).relations with
      | inl _ => rfl
      | inr r' => exact hm r'
    refine decide_eq_decide.mpr (forall_congr' fun i => ?_)
    cases variance o i <;>
      simp [ih i (liftRelVarMap ((shape o).binder i).relations f) _ _ _ (hslot i)]

private theorem wellFormed_liftRelVars (policy : Operator.Policy shape)
    {Γ₁ Γ₂ : List ℕ} {α : Type w}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    (φ : Operator.Formula L shape Γ₁ α) :
    (liftRelVars f φ).wellFormed policy = φ.wellFormed policy := by
  induction φ generalizing Γ₂ with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih f
  | conj _ _ ih₁ ih₂ => simp [liftRelVars, Operator.Formula.wellFormed, ih₁ f, ih₂ f]
  | ex _ ih => exact ih f
  | op o body args ih =>
    simp only [liftRelVars, Operator.Formula.wellFormed]
    refine decide_eq_decide.mpr (forall_congr' fun i => ?_)
    have hinner : ∀ {k} (r : Operator.RelVar (((shape o).binder i).relations ++ _) k),
        Operator.Marking.inner (policy.positive o i)
          (liftRelVarMap ((shape o).binder i).relations f r) =
        Operator.Marking.inner (policy.positive o i) r := by
      intro k r
      simp only [Operator.Marking.inner, split_liftRelVarMap]
      cases r.split ((shape o).binder i).relations <;> rfl
    rw [ih i, checkPolarity_liftRelVars policy.variance _ (body i) true _ _ hinner]

/-- Any predicate definable with empty relation context (`Γ = []`) is polarity-definable in
arbitrary relation context `Γ`, marking `mark`, and sign `sign`. -/
private theorem definable_nil_to_polarityDefinable {ι : Type t} {M : ι → Type z}
    [∀ i, L.Structure (M i)] {I : ∀ i, Operator.Interpretation shape (M i)}
    {Γ : List ℕ} {ρ : ∀ i, Operator.RelEnv Γ (M i)}
    {mark : Operator.Marking Γ} {sign : Bool} {α : Type w}
    {P : ∀ i, (α → M i) → Prop}
    (hP : Operator.Definable (L := L) policy M I (fun _ => Operator.RelEnv.empty) P) :
    Operator.PolarityDefinable (L := L) policy mark sign M I ρ P := by
  obtain ⟨φ, hwf, hreal⟩ := hP
  let f : ∀ {k}, Operator.RelVar [] k → Operator.RelVar Γ k := fun r => nomatch r
  refine ⟨liftRelVars f φ, by rwa [wellFormed_liftRelVars], ?_, fun i v => ?_⟩
  · rw [checkPolarity_liftRelVars policy.variance f φ sign (fun {_} _ => false) mark
      (fun r => nomatch r)]
    exact Operator.Formula.checkPolarity_false policy.variance φ sign
  · exact (realize_liftRelVars (I i) f φ Operator.RelEnv.empty (ρ i)
      (fun r => nomatch r) v).trans (hreal i v)

/-- Universal quantification over a fixed-width tuple preserves certified polarity. -/
private theorem polarityDefinable_alls {ι : Type t} {M : ι → Type z}
    [∀ i, L.Structure (M i)] {I : ∀ i, Operator.Interpretation shape (M i)}
    {Γ : List ℕ} {ρ : ∀ i, Operator.RelEnv Γ (M i)}
    {mark : Operator.Marking Γ} {sign : Bool} {α : Type w} {n : ℕ}
    {P : ∀ i, (α → M i) → (Fin n → M i) → Prop}
    (hP : Operator.PolarityDefinable (L := L) policy mark sign M I ρ
      (fun i v => P i (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Operator.PolarityDefinable (L := L) policy mark sign M I ρ (fun i v => ∀ xs, P i v xs) := by
  have h1 : Operator.PolarityDefinable (L := L) policy mark (!sign) M I ρ
      (fun i v => ¬ P i (v ∘ Sum.inl) (v ∘ Sum.inr)) :=
    Operator.PolarityDefinable.neg (by simpa only [Bool.not_not] using hP)
  have h2 := Operator.PolarityDefinable.neg
    (Operator.PolarityDefinable.exs (P := fun i a xs => ¬ P i a xs) h1)
  exact h2.congr fun _ _ => by simp only [not_exists, not_not]

/-- Relabeling free variables preserves `PolarityDefinable`. -/
private theorem polarityDefinable_relabel {ι : Type t} {M : ι → Type z}
    [∀ i, L.Structure (M i)] {I : ∀ i, Operator.Interpretation shape (M i)}
    {Γ : List ℕ} {ρ : ∀ i, Operator.RelEnv Γ (M i)}
    {mark : Operator.Marking Γ} {sign : Bool} {α β : Type w}
    {P : ∀ i, (α → M i) → Prop}
    (hP : Operator.PolarityDefinable (L := L) policy mark sign M I ρ P) (f : α → β) :
    Operator.PolarityDefinable (L := L) policy mark sign M I ρ (fun i v => P i (v ∘ f)) := by
  obtain ⟨φ, hwf, hpol, hreal⟩ := hP
  refine ⟨φ.relabel f, by simpa using hwf, by simpa using hpol, fun i v => ?_⟩
  exact (Operator.Formula.realize_relabel _ _ _ _ _).trans (hreal i (v ∘ f))

end OperatorHelpers

/-! ### Part 1: `S-DATALOG^r ⊆ FO(LFP)` on All Structures -/

section SDatalogToLFP

/-- A bundled `L`-structure of universe `w` used to index uniform definability families. -/
private structure LStructPack (L : Language.{u, v}) : Type (max u v (w + 1)) where
  carrier : Type w
  struct : L.Structure carrier

private instance (L : Language.{u, v}) (p : LStructPack.{u, v, w} L) : L.Structure p.carrier :=
  p.struct

/-- Every `StratifiedProg` keeps the exact same function symbols as the base language `L`. -/
@[expose] def StratifiedProg.castFun {L L_out : Language.{u, v}} :
    StratifiedProg L L_out → ∀ n, L_out.Functions n → L.Functions n
  | .nil _, _, f => f
  | .cons _ rest, n, f => rest.castFun n f

theorem StratifiedProg.castFun_eval {L L_out : Language.{u, v}} :
    (SP : StratifiedProg L L_out) → (M : Type w) → [inst : L.Structure M] →
    ∀ {n} (f : L_out.Functions n) (xs : Fin n → M),
      @Structure.funMap L_out M (@StratifiedProg.eval _ _ SP M inst) n f xs =
        @Structure.funMap L M inst n (SP.castFun n f) xs
  | .nil _, _, _, _, _, _ => rfl
  | .cons _ rest, M, inst, _, f, xs =>
    rest.castFun_eval M (inst := @addRelsStruct _ _ _ M inst _) f xs

/-- Translate a term across a function-symbol map `castFun`. -/
@[expose] def castTerm {L L' : Language.{u, v}} {α : Type w}
    (castFun : ∀ n, L'.Functions n → L.Functions n) : L'.Term α → L.Term α
  | .var a => .var a
  | .func f ts => .func (castFun _ f) (fun i => castTerm castFun (ts i))

theorem realize_castTerm {L L' : Language.{u, v}} {α : Type w} {M : Type z}
    [inst : L.Structure M] [inst' : Language.Structure L' M]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ {n} (f : L'.Functions n) (xs : Fin n → M),
      @Structure.funMap L' M inst' n f xs = @Structure.funMap L M inst n (castFun n f) xs)
    (v : α → M) (t : L'.Term α) :
    @Term.realize L M inst α v (castTerm castFun t) = @Term.realize L' M inst' α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [castTerm, Term.realize_func, hfun]
    congr 1; funext i; exact ih i

/-- On any `Subsingleton` structure `M`, any `DatalogProgram P` stabilizes by stage `P.numIDB`. -/
theorem stage_eq_lfp_of_subsingleton {L : Language.{u, v}} (P : DatalogProgram L)
    (M : Type w) [L.Structure M] [Subsingleton M] :
    P.stage M P.numIDB = P.lfp M := by
  classical
  let e : RelInterp P.arity M ≃o Set (Σ i : Fin P.numIDB, Fin (P.arity i) → M) :=
    { toFun := fun R => {p | p.2 ∈ R p.1}
      invFun := fun S i => {t | ⟨i, t⟩ ∈ S}
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro R S
        constructor
        · intro h i t ht
          exact h (show (⟨i, t⟩ : Σ i, Fin (P.arity i) → M) ∈ {p | p.2 ∈ R p.1} from ht)
        · intro h p hp
          exact h p.1 hp }
  let eHom : RelInterp P.arity M →o Set (Σ i : Fin P.numIDB, Fin (P.arity i) → M) :=
    ⟨e, fun _ _ h => e.map_rel_iff.mpr h⟩
  let eSymmHom : Set (Σ i : Fin P.numIDB, Fin (P.arity i) → M) →o RelInterp P.arity M :=
    ⟨e.symm, fun _ _ h => e.symm.map_rel_iff.mpr h⟩
  let g : Set (Σ i : Fin P.numIDB, Fin (P.arity i) → M) →o
      Set (Σ i : Fin P.numIDB, Fin (P.arity i) → M) :=
    eHom.comp ((P.step M).comp eSymmHom)
  have hiter : ∀ n, (g^[n]) ⊥ = e (P.stage M n) := by
    intro n
    induction n with
    | zero =>
      ext p; simp [DatalogProgram.stage_zero, e]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, DatalogProgram.stage_succ]
      change e ((P.step M) (e.symm (e (P.stage M n)))) = e ((P.step M) (P.stage M n))
      rw [e.symm_apply_apply]
  have _ : Fintype M := Fintype.ofFinite M
  have hcard : Fintype.card (Σ i : Fin P.numIDB, Fin (P.arity i) → M) ≤ P.numIDB := by
    rw [Fintype.card_sigma]
    have hle : ∀ i : Fin P.numIDB, Fintype.card (Fin (P.arity i) → M) ≤ 1 := fun i =>
      Fintype.card_le_one_iff.mpr fun f g => Subsingleton.elim f g
    calc
      ∑ i : Fin P.numIDB, Fintype.card (Fin (P.arity i) → M)
          ≤ ∑ _i : Fin P.numIDB, 1 := Finset.sum_le_sum fun i _ => hle i
      _ = P.numIDB := by simp
  have hglfp : (g^[P.numIDB]) ⊥ = g.lfp := OrderHom.iterate_bot_eq_lfp_of_card_le g hcard
  have heq_lfp : g.lfp = e (P.lfp M) := by
    have hcomp : ((P.step M).comp eSymmHom).comp eHom = P.step M := by
      apply OrderHom.ext; funext R; exact congrArg (P.step M) (e.symm_apply_apply R)
    rw [DatalogProgram.lfp_def]
    rw [← hcomp]
    exact (eHom.map_lfp_comp ((P.step M).comp eSymmHom)).symm
  rw [hiter, heq_lfp] at hglfp
  exact e.injective hglfp

/-- Translate a first-order `BoundedFormula` of an expanded language `L'` into `Operator.Definable`
over `L` whenever `L'` has the same functions as `L` and every relation of `L'` is uniformly
definable over `L`. -/
private theorem boundedFormula_expanded_definable {L L' : Language.{u, v}}
    {ι : Type t} {M : ι → Type z} [inst : ∀ m, L.Structure (M m)]
    [inst' : ∀ m, L'.Structure (M m)]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ m {n} (f : L'.Functions n) (xs : Fin n → M m),
      @Structure.funMap L' (M m) (inst' m) n f xs =
        @Structure.funMap L (M m) (inst m) n (castFun n f) xs)
    (hrel : ∀ {k} (r : L'.Relations k),
      Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (v : Fin k → M m) => @Structure.RelMap L' (M m) (inst' m) k r v))
    {α : Type} {k : ℕ} (φ : L'.BoundedFormula α k) :
    Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : α ⊕ Fin k → M m) =>
        @BoundedFormula.Realize L' (M m) (inst' m) α k φ (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  induction φ with
  | falsum => exact Operator.Definable.falsity
  | equal t₁ t₂ =>
    refine (Operator.Definable.equal (castTerm castFun t₁) (castTerm castFun t₂)).congr
      fun m v => ?_
    change _ ↔ @Term.realize L' (M m) (inst' m) _ (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) t₁ =
      @Term.realize L' (M m) (inst' m) _ (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) t₂
    have h1 := realize_castTerm castFun (hfun m) v t₁
    have h2 := realize_castTerm castFun (hfun m) v t₂
    have hsum : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext x; cases x <;> rfl
    rw [hsum, h1, h2]
  | rel rs args =>
    rename_i k' l'
    obtain ⟨ψ, hwf, hψ⟩ := hrel rs
    let tArgs : Fin l' → L.Term (α ⊕ Fin k') := fun j => castTerm castFun (args j)
    have hmain : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (v : α ⊕ Fin k' → M m) =>
          ∃ ys : Fin l' → M m,
            (∀ j : Fin l', (tArgs j).realize (M := M m) v = ys j) ∧
              @Structure.RelMap L' (M m) (inst' m) l' rs ys) := by
      apply Operator.Definable.exs
      refine Operator.Definable.conj ?_ ?_
      · have hfin : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
            (fun _ => Operator.RelEnv.empty)
            (fun m (w : (α ⊕ Fin k') ⊕ Fin l' → M m) =>
              ∀ j ∈ List.finRange l',
                ((tArgs j).relabel Sum.inl).realize (M := M m) w = w (Sum.inr j)) :=
          Operator.Definable.forall_mem (List.finRange l') fun j _ =>
            Operator.Definable.equal ((tArgs j).relabel Sum.inl) (.var (Sum.inr j))
        exact hfin.congr fun m w => by
          simp only [List.mem_finRange, true_implies, Term.realize_relabel]
          rfl
      · exact ((Operator.Definable.of_formula ψ hwf).relabel Sum.inr).congr fun m w =>
          hψ m (w ∘ Sum.inr)
    refine hmain.congr fun m v => ?_
    change _ ↔ @Structure.RelMap L' (M m) (inst' m) l' rs
      (fun j => @Term.realize L' (M m) (inst' m) _
        (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) (args j))
    have hsum : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext x; cases x <;> rfl
    have htEq : (fun j => (tArgs j).realize (M := M m) v) =
        (fun j => @Term.realize L' (M m) (inst' m) _
          (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) (args j)) := by
      funext j; rw [hsum]; exact realize_castTerm castFun (hfun m) v (args j)
    constructor
    · rintro ⟨ys, hys, hrs⟩
      have heq : ys = fun j => (tArgs j).realize (M := M m) v := funext fun j => (hys j).symm
      rw [← htEq, ← heq]; exact hrs
    · intro hrs
      exact ⟨fun j => (tArgs j).realize (M := M m) v, fun _ => rfl, by rwa [htEq]⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact (ih₁.imp ih₂).congr fun _ _ => BoundedFormula.realize_imp.symm
  | all φ ih =>
    rename_i k'
    let e : (α ⊕ Fin (k' + 1)) → Option (α ⊕ Fin k') :=
      Sum.elim (fun a => some (Sum.inl a))
        (Fin.lastCases none (fun j => some (Sum.inr j)))
    have h1 : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (w : Option (α ⊕ Fin k') → M m) =>
          @BoundedFormula.Realize L' (M m) (inst' m) α (k' + 1) φ
            (fun a => w (some (Sum.inl a)))
            (Fin.snoc (fun j => w (some (Sum.inr j))) (w none))) := by
      refine (ih.relabel e).congr fun m w => iff_of_eq (congrArg₂ φ.Realize rfl ?_)
      funext j
      refine Fin.lastCases ?_ (fun q => ?_) j
      · simp [e, Fin.snoc_last]
      · simp [e, Fin.snoc_castSucc]
    have h2 := Operator.Definable.all (P := fun m (x : M m) (v : α ⊕ Fin k' → M m) =>
      @BoundedFormula.Realize L' (M m) (inst' m) α (k' + 1) φ
        (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x)) h1
    exact h2.congr fun m v => (BoundedFormula.realize_all).symm

private theorem formula_expanded_definable {L L' : Language.{u, v}}
    {ι : Type t} {M : ι → Type z} [inst : ∀ m, L.Structure (M m)]
    [inst' : ∀ m, L'.Structure (M m)]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ m {n} (f : L'.Functions n) (xs : Fin n → M m),
      @Structure.funMap L' (M m) (inst' m) n f xs =
        @Structure.funMap L (M m) (inst m) n (castFun n f) xs)
    (hrel : ∀ {k} (r : L'.Relations k),
      Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (v : Fin k → M m) => @Structure.RelMap L' (M m) (inst' m) k r v))
    {α : Type} (φ : L'.Formula α) :
    Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : α → M m) => @Formula.Realize L' (M m) (inst' m) α φ v) := by
  have h := (boundedFormula_expanded_definable castFun hfun hrel φ).relabel
    (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α)
  refine h.congr fun m v => ?_
  change @BoundedFormula.Realize L' (M m) (inst' m) α 0 φ _ _ ↔
    @BoundedFormula.Realize L' (M m) (inst' m) α 0 φ v default
  exact iff_of_eq (congrArg₂ (@BoundedFormula.Realize L' (M m) (inst' m) α 0 φ)
    rfl (Subsingleton.elim _ _))

/-! #### Tagging simultaneous `DatalogProgram` IDBs into a single LFP relation -/

section TaggingDatalog

variable {L' : Language.{u, v}} (P : DatalogProgram L')

/-- Maximum arity of all IDBs in `P`. -/
@[expose] def maxArity : ℕ :=
  (List.finRange P.numIDB).foldr (fun i acc => max (P.arity i) acc) 0

theorem arity_le_maxArity (i : Fin P.numIDB) : P.arity i ≤ maxArity P := by
  have hmem : i ∈ List.finRange P.numIDB := List.mem_finRange i
  unfold maxArity
  generalize List.finRange P.numIDB = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a as ih =>
    simp only [List.mem_cons] at hmem
    simp only [List.foldr_cons]
    rcases hmem with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Encode an indexed IDB tuple `⟨i, x⟩` into a tagged single-relation tuple. -/
@[expose] def dlTagTuple {M : Type z} (c₀ c₁ : M) (i : Fin P.numIDB) (x : Fin (P.arity i) → M) :
    Fin (P.numIDB + maxArity P) → M :=
  Fin.append (fun j => if j = i then c₁ else c₀)
    fun p => if h : p.val < P.arity i then x ⟨p.val, h⟩ else c₀

theorem dlTagTuple_injective {M : Type z} {c₀ c₁ : M} (hc : c₀ ≠ c₁)
    {i i' : Fin P.numIDB} {x : Fin (P.arity i) → M} {x' : Fin (P.arity i') → M}
    (h : dlTagTuple P c₀ c₁ i x = dlTagTuple P c₀ c₁ i' x') :
    (⟨i, x⟩ : Σ i, Fin (P.arity i) → M) = ⟨i', x'⟩ := by
  obtain rfl : i = i' := by
    by_contra hne
    have htag := congrFun h (Fin.castAdd (maxArity P) i)
    simp only [dlTagTuple, Fin.append_left, ↓reduceIte, hne] at htag
    exact hc htag.symm
  refine Sigma.ext rfl (heq_of_eq (funext fun p => ?_))
  simpa only [dlTagTuple, Fin.append_right, Fin.val_mk, p.isLt, ↓reduceDIte, Fin.eta] using
    congrFun h (Fin.natAdd P.numIDB ⟨p.val, p.isLt.trans_le (arity_le_maxArity P i)⟩)

/-- Encode a relation family `R` as a set of tagged tuples. -/
@[expose] def dlTagSet {M : Type z} (c₀ c₁ : M) (R : RelInterp P.arity M) :
    Set (Fin (P.numIDB + maxArity P) → M) :=
  {y | ∃ i, ∃ x ∈ R i, dlTagTuple P c₀ c₁ i x = y}

/-- Decode a set of tagged tuples back into an indexed relation family. -/
@[expose] def dlUntagSet {M : Type z} (c₀ c₁ : M) (S : Set (Fin (P.numIDB + maxArity P) → M)) :
    RelInterp P.arity M :=
  fun i => {x | dlTagTuple P c₀ c₁ i x ∈ S}

theorem mem_dlTagSet_iff {M : Type z} {c₀ c₁ : M} (hc : c₀ ≠ c₁)
    {R : RelInterp P.arity M} {i : Fin P.numIDB} {x : Fin (P.arity i) → M} :
    dlTagTuple P c₀ c₁ i x ∈ dlTagSet P c₀ c₁ R ↔ x ∈ R i := by
  constructor
  · rintro ⟨i', x', hx', hy⟩
    cases dlTagTuple_injective P hc hy
    exact hx'
  · exact fun hx => ⟨i, x, hx, rfl⟩

theorem dlUntagSet_dlTagSet {M : Type z} {c₀ c₁ : M} (hc : c₀ ≠ c₁)
    (R : RelInterp P.arity M) :
    dlUntagSet P c₀ c₁ (dlTagSet P c₀ c₁ R) = R :=
  funext fun _ => Set.ext fun _ => mem_dlTagSet_iff P hc

/-- Monotone tagging order homomorphism from relation families to tagged sets. -/
@[expose] def dlTagHom {M : Type z} (c₀ c₁ : M) :
    RelInterp P.arity M →o Set (Fin (P.numIDB + maxArity P) → M) where
  toFun := dlTagSet P c₀ c₁
  monotone' _ _ hRS _ := fun ⟨i, x, hx, hy⟩ => ⟨i, x, hRS i hx, hy⟩

/-- Monotone untagging order homomorphism from tagged sets to relation families. -/
@[expose] def dlUntagHom {M : Type z} (c₀ c₁ : M) :
    Set (Fin (P.numIDB + maxArity P) → M) →o RelInterp P.arity M where
  toFun := dlUntagSet P c₀ c₁
  monotone' _ _ hST _ _ hx := hST hx

/-- Single-predicate step operator conjugated by `dlTagHom` and `dlUntagHom`. -/
@[expose] def dlTagStep {M : Type z} [L'.Structure M] (c₀ c₁ : M) :
    Set (Fin (P.numIDB + maxArity P) → M) →o Set (Fin (P.numIDB + maxArity P) → M) :=
  (dlTagHom P c₀ c₁).comp ((P.step M).comp (dlUntagHom P c₀ c₁))

theorem lfp_dlTagStep {M : Type z} [L'.Structure M] {c₀ c₁ : M} (hc : c₀ ≠ c₁) :
    (dlTagStep P c₀ c₁).lfp = dlTagSet P c₀ c₁ (P.lfp M) := by
  have hid : ((P.step M).comp (dlUntagHom P c₀ c₁)).comp (dlTagHom P c₀ c₁) = P.step M :=
    OrderHom.ext _ _ (funext fun R => congrArg (P.step M) (dlUntagSet_dlTagSet P hc R))
  rw [DatalogProgram.lfp_def]
  rw [← hid]
  exact ((dlTagHom P c₀ c₁).map_lfp_comp _).symm

theorem mem_dlTagStep_iff {M : Type z} [L'.Structure M] (c₀ c₁ : M)
    (S : Set (Fin (P.numIDB + maxArity P) → M)) (y : Fin (P.numIDB + maxArity P) → M) :
    y ∈ dlTagStep P c₀ c₁ S ↔
      ∃ r ∈ P.rules, ∃ v : Fin r.width → M,
        r.BodyHolds (dlUntagSet P c₀ c₁ S) v ∧
        dlTagTuple P c₀ c₁ r.head.rel (fun j => Term.realize v (r.head.args j)) = y := by
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    change t ∈ (P.step M) (dlUntagSet P c₀ c₁ S) i at ht
    rw [DatalogProgram.mem_step_iff] at ht
    obtain ⟨r, hr, v, hbody, hhead⟩ := ht
    cases hhead
    exact ⟨r, hr, v, hbody, rfl⟩
  · rintro ⟨r, hr, v, hbody, rfl⟩
    refine ⟨r.head.rel, fun j => Term.realize v (r.head.args j), ?_, rfl⟩
    change (fun j => Term.realize v (r.head.args j)) ∈ (P.step M) (dlUntagSet P c₀ c₁ S) r.head.rel
    rw [DatalogProgram.mem_step_iff]
    exact ⟨r, hr, v, hbody, rfl⟩

/-- Tagged term tuple parameterized by two free tag terms `c₀, c₁ : L.Term β`. -/
@[expose] def dlTagTerms {L : Language.{u, v}} {β : Type} (c₀ c₁ : L.Term β)
    (i : Fin P.numIDB) (args : Fin (P.arity i) → L.Term β) :
    Fin (P.numIDB + maxArity P) → L.Term β :=
  Fin.append (fun j => if j = i then c₁ else c₀)
    fun p => if h : p.val < P.arity i then args ⟨p.val, h⟩ else c₀

theorem realize_dlTagTerms {L : Language.{u, v}} {β : Type} {N : Type z} [L.Structure N]
    (c₀ c₁ : L.Term β) (i : Fin P.numIDB) (args : Fin (P.arity i) → L.Term β) (v : β → N) :
    (fun p => (dlTagTerms P c₀ c₁ i args p).realize v) =
      dlTagTuple P (c₀.realize v) (c₁.realize v) i (fun j => (args j).realize v) := by
  funext p
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) p <;>
    simp only [dlTagTerms, dlTagTuple, Fin.append_left, Fin.append_right]
  · split_ifs <;> rfl
  · split_ifs <;> rfl

end TaggingDatalog

/-- One stratum `P : DatalogProgram L'` over an expanded language `L'` whose relations are
uniformly `FO(LFP)`-definable over `L` has every IDB `P.lfp · i` uniformly `FO(LFP)`-definable
over `L` (for **all** structures, including empty and singleton structures). -/
private theorem datalogProgram_lfp_definable {L L' : Language.{u, v}}
    {ι : Type t} {M : ι → Type z} [inst : ∀ m, L.Structure (M m)]
    [inst' : ∀ m, L'.Structure (M m)]
    (castFun : ∀ n, L'.Functions n → L.Functions n)
    (hfun : ∀ m {n} (f : L'.Functions n) (xs : Fin n → M m),
      @Structure.funMap L' (M m) (inst' m) n f xs =
        @Structure.funMap L (M m) (inst m) n (castFun n f) xs)
    (hrel : ∀ {k} (r : L'.Relations k),
      Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (v : Fin k → M m) => @Structure.RelMap L' (M m) (inst' m) k r v))
    (P : DatalogProgram L') (i : Fin P.numIDB) :
    Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : Fin (P.arity i) → M m) => v ∈ @DatalogProgram.lfp L' P (M m) (inst' m) i) := by
  let kTag := P.numIDB + maxArity P
  -- Case 1: Subsingleton structures use the pure FO `stageFormula P P.numIDB i`.
  have hStageDef : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : Fin (P.arity i) → M m) =>
        @Formula.Realize L' (M m) (inst' m) _ (stageFormula P P.numIDB i) v) :=
    formula_expanded_definable castFun hfun hrel (stageFormula P P.numIDB i)
  have hSubSing : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : Fin (P.arity i) → M m) =>
        (∀ x y : M m, x = y) →
          @Formula.Realize L' (M m) (inst' m) _ (stageFormula P P.numIDB i) v) := by
    have hEqAll : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (_ : Fin (P.arity i) → M m) => ∀ x y : M m, x = y) :=
      Operator.Definable.all (P := fun m (x : M m) (_ : Fin (P.arity i) → M m) => ∀ y : M m, x = y)
        (Operator.Definable.all
          (P := fun m (y : M m) (w : Option (Fin (P.arity i)) → M m) => w none = y)
          (Operator.Definable.var_eq (some none) none))
    exact hEqAll.imp hStageDef
  -- Case 2: Structures with `c₀ ≠ c₁` use the single packed LFP `dlTagStep`.
  let α2 := Fin (P.arity i) ⊕ Fin 2
  have hTagStepPol : Operator.PolarityDefinable (L := L) LFP.policy LFP.headMark true
      (fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
      (fun _ => LFP.interpretation)
      (fun j => Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
      (fun j (w : α2 ⊕ Fin kTag → M j.1) =>
        w ∘ Sum.inr ∈ @dlTagStep L' P (M j.1) (inst' j.1)
          (w (Sum.inl (Sum.inr 0))) (w (Sum.inl (Sum.inr 1))) j.2) := by
    suffices hRaw : Operator.PolarityDefinable (L := L) LFP.policy LFP.headMark true
        (fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
        (fun _ => LFP.interpretation)
        (fun j => Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
        (fun j (w : α2 ⊕ Fin kTag → M j.1) =>
          ∃ r ∈ P.rules, ∃ v : Fin r.width → M j.1,
            @DatalogRule.BodyHolds L' _ P.arity (M j.1) (inst' j.1) r
              (dlUntagSet P (w (Sum.inl (Sum.inr 0))) (w (Sum.inl (Sum.inr 1))) j.2) v ∧
            dlTagTuple P (w (Sum.inl (Sum.inr 0))) (w (Sum.inl (Sum.inr 1))) r.head.rel
              (fun q => @Term.realize L' (M j.1) (inst' j.1) _ v (r.head.args q)) =
              w ∘ Sum.inr) from
      hRaw.congr fun j w => (@mem_dlTagStep_iff L' P (M j.1) (inst' j.1)
        (w (Sum.inl (Sum.inr 0))) (w (Sum.inl (Sum.inr 1))) j.2 (w ∘ Sum.inr)).symm
    apply Operator.PolarityDefinable.exists_mem P.rules
    intro r _
    apply Operator.PolarityDefinable.exs
    -- Free variables here are `(α2 ⊕ Fin kTag) ⊕ Fin r.width`.
    let c₀t : L.Term ((α2 ⊕ Fin kTag) ⊕ Fin r.width) := .var (Sum.inl (Sum.inl (Sum.inr 0)))
    let c₁t : L.Term ((α2 ⊕ Fin kTag) ⊕ Fin r.width) := .var (Sum.inl (Sum.inl (Sum.inr 1)))
    have hBodyPol : Operator.PolarityDefinable (L := L) LFP.policy LFP.headMark true
        (fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
        (fun _ => LFP.interpretation)
        (fun j => Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
        (fun j (w : (α2 ⊕ Fin kTag) ⊕ Fin r.width → M j.1) =>
          @DatalogRule.BodyHolds L' _ P.arity (M j.1) (inst' j.1) r
            (dlUntagSet P (w (Sum.inl (Sum.inl (Sum.inr 0))))
              (w (Sum.inl (Sum.inl (Sum.inr 1)))) j.2)
            (w ∘ Sum.inr)) := by
      refine Operator.PolarityDefinable.conj ?_ (Operator.PolarityDefinable.conj ?_ ?_)
      · -- Revised IDB atoms: `∀ α ∈ r.body, ∀ u : Fin α.bound, ...`
        apply Operator.PolarityDefinable.forall_mem r.body
        intro α _
        apply polarityDefinable_alls
        let c₀u : L.Term (((α2 ⊕ Fin kTag) ⊕ Fin r.width) ⊕ Fin α.bound) :=
          .var (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))
        let c₁u : L.Term (((α2 ⊕ Fin kTag) ⊕ Fin r.width) ⊕ Fin α.bound) :=
          .var (Sum.inl (Sum.inl (Sum.inl (Sum.inr 1))))
        let argTerms : Fin (P.arity α.rel) →
            L.Term (((α2 ⊕ Fin kTag) ⊕ Fin r.width) ⊕ Fin α.bound) :=
          fun q => (castTerm castFun (α.args q)).relabel (Sum.map Sum.inr id)
        refine (Operator.PolarityDefinable.rel (Γ := [kTag]) .here
          (dlTagTerms P c₀u c₁u α.rel argTerms)).congr fun j w => ?_
        change (fun p => (dlTagTerms P c₀u c₁u α.rel argTerms p).realize w) ∈ j.2 ↔
          dlTagTuple P _ _ α.rel (fun q => _) ∈ j.2
        rw [realize_dlTagTerms]
        refine iff_of_eq (congrArg (· ∈ j.2)
          (congrArg (dlTagTuple P _ _ α.rel) (funext fun q => ?_)))
        simp only [argTerms, Term.realize_relabel, realize_castTerm castFun (hfun j.1)]
        congr 1; funext x; cases x <;> rfl
      · -- EDB literals (do not mention `.here`)
        apply Operator.PolarityDefinable.forall_mem r.lits
        intro l _
        have hdef := formula_expanded_definable castFun hfun hrel l.toFormula
        have hpol := definable_nil_to_polarityDefinable (I := fun _ => LFP.interpretation)
          (Γ := [kTag]) (ρ := fun j : (m : ι) × Set (Fin kTag → M m) =>
            Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
          (mark := LFP.headMark) (sign := true)
          (M := fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
          (P := fun j v => @Formula.Realize L' (M j.1) (inst' j.1) _ l.toFormula v)
          (by
            obtain ⟨ψ, hwf, hψ⟩ := hdef
            exact ⟨ψ, hwf, fun j v => hψ j.1 v⟩)
        exact (polarityDefinable_relabel hpol Sum.inr).congr fun j w =>
          (Literal.realize_toFormula (M := M j.1) l (w ∘ Sum.inr))
      · -- FO guards (do not mention `.here`)
        apply Operator.PolarityDefinable.forall_mem r.foGuards
        intro φ _
        have hdef := formula_expanded_definable castFun hfun hrel φ
        have hpol := definable_nil_to_polarityDefinable (I := fun _ => LFP.interpretation)
          (Γ := [kTag]) (ρ := fun j : (m : ι) × Set (Fin kTag → M m) =>
            Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
          (mark := LFP.headMark) (sign := true)
          (M := fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
          (P := fun j v => @Formula.Realize L' (M j.1) (inst' j.1) _ φ v)
          (by
            obtain ⟨ψ, hwf, hψ⟩ := hdef
            exact ⟨ψ, hwf, fun j v => hψ j.1 v⟩)
        exact polarityDefinable_relabel hpol Sum.inr
    have hHeadPol : Operator.PolarityDefinable (L := L) LFP.policy LFP.headMark true
        (fun j : (m : ι) × Set (Fin kTag → M m) => M j.1)
        (fun _ => LFP.interpretation)
        (fun j => Operator.RelEnv.cons j.2 Operator.RelEnv.empty)
        (fun j (w : (α2 ⊕ Fin kTag) ⊕ Fin r.width → M j.1) =>
          dlTagTuple P (w (Sum.inl (Sum.inl (Sum.inr 0)))) (w (Sum.inl (Sum.inl (Sum.inr 1))))
            r.head.rel (fun q => @Term.realize L' (M j.1) (inst' j.1) _
              (w ∘ Sum.inr) (r.head.args q)) =
          (w ∘ Sum.inl) ∘ Sum.inr) := by
      let headTerms : Fin (P.arity r.head.rel) → L.Term ((α2 ⊕ Fin kTag) ⊕ Fin r.width) :=
        fun q => (castTerm castFun (r.head.args q)).relabel Sum.inr
      refine (Operator.PolarityDefinable.iAll fun p : Fin kTag =>
        Operator.PolarityDefinable.equal
          (dlTagTerms P c₀t c₁t r.head.rel headTerms p)
          (.var (Sum.inl (Sum.inr p)))).congr fun j w => ?_
      rw [funext_iff.symm]
      refine iff_of_eq (congrArg (· = (w ∘ Sum.inl) ∘ Sum.inr) ?_)
      rw [realize_dlTagTerms]
      refine congrArg (dlTagTuple P _ _ r.head.rel) (funext fun q => ?_)
      simp only [headTerms, Term.realize_relabel, realize_castTerm castFun (hfun j.1)]
    exact hBodyPol.conj hHeadPol
  have hLfpTwo : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (w : α2 → M m) =>
        dlTagTuple P (w (Sum.inr 0)) (w (Sum.inr 1)) i (w ∘ Sum.inl) ∈
          (@dlTagStep L' P (M m) (inst' m) (w (Sum.inr 0)) (w (Sum.inr 1))).lfp) := by
    let targetTerms : Fin kTag → L.Term α2 :=
      dlTagTerms P (.var (Sum.inr 0)) (.var (Sum.inr 1)) i (fun q => .var (Sum.inl q))
    refine (LFP.definable_lfp (M := M) (ρ := fun _ => Operator.RelEnv.empty) (α := α2)
      (fun m w => @dlTagStep L' P (M m) (inst' m) (w (Sum.inr 0)) (w (Sum.inr 1)))
      targetTerms hTagStepPol).congr fun m w => ?_
    rw [realize_dlTagTerms]
    rfl
  have hNonSub : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
      (fun _ => Operator.RelEnv.empty)
      (fun m (v : Fin (P.arity i) → M m) =>
        ∀ c₀ c₁ : M m, c₀ ≠ c₁ →
          dlTagTuple P c₀ c₁ i v ∈ (@dlTagStep L' P (M m) (inst' m) c₀ c₁).lfp) := by
    let e2 : α2 → Option (Option (Fin (P.arity i))) :=
      Sum.elim (fun q => some (some q)) (Fin.cases (some none) (fun _ => none))
    have hre := hLfpTwo.relabel e2
    have hneq : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (w : Option (Option (Fin (P.arity i))) → M m) =>
          w (some none) ≠ w none) :=
      (Operator.Definable.var_eq (some none) none).neg
    have himpInner : Operator.Definable (L := L) LFP.policy M (fun _ => LFP.interpretation)
        (fun _ => Operator.RelEnv.empty)
        (fun m (w : Option (Fin (P.arity i)) → M m) =>
          ∀ c₁ : M m, w none ≠ c₁ →
            dlTagTuple P (w none) c₁ i (fun q => w (some q)) ∈
              (@dlTagStep L' P (M m) (inst' m) (w none) c₁).lfp) := by
      refine Operator.Definable.all
        (P := fun m (c₁ : M m) (w : Option (Fin (P.arity i)) → M m) =>
          w none ≠ c₁ →
            dlTagTuple P (w none) c₁ i (fun q => w (some q)) ∈
              (@dlTagStep L' P (M m) (inst' m) (w none) c₁).lfp) ?_
      refine (hneq.imp hre).congr fun m w => imp_congr Iff.rfl ?_
      have h0 : (w ∘ e2) (Sum.inr 0) = w (some none) := rfl
      have h1 : (w ∘ e2) (Sum.inr 1) = w none := rfl
      have harg : (w ∘ e2) ∘ Sum.inl = fun q => w (some (some q)) := by funext q; rfl
      rw [h0, h1, harg]
    exact Operator.Definable.all
      (P := fun m (c₀ : M m) (v : Fin (P.arity i) → M m) =>
        ∀ c₁ : M m, c₀ ≠ c₁ →
          dlTagTuple P c₀ c₁ i v ∈ (@dlTagStep L' P (M m) (inst' m) c₀ c₁).lfp) himpInner
  refine (hSubSing.conj hNonSub).congr fun m v => ?_
  by_cases hsub : ∀ x y : M m, x = y
  · have _ : Subsingleton (M m) := ⟨hsub⟩
    have hno : ∀ c₀ c₁ : M m, c₀ ≠ c₁ →
        dlTagTuple P c₀ c₁ i v ∈ (@dlTagStep L' P (M m) (inst' m) c₀ c₁).lfp :=
      fun c₀ c₁ hne => absurd (hsub c₀ c₁) hne
    constructor
    · intro ⟨h1, _⟩
      have hs := h1 hsub
      rwa [realize_stageFormula, stage_eq_lfp_of_subsingleton] at hs
    · intro hv
      refine ⟨fun _ => ?_, hno⟩
      rwa [realize_stageFormula, stage_eq_lfp_of_subsingleton]
  · push Not at hsub
    obtain ⟨a₀, a₁, hne⟩ := hsub
    have hnotall : ¬ (∀ x y : M m, x = y) := fun hall => hne (hall a₀ a₁)
    constructor
    · intro ⟨_, hall⟩
      have hm := hall a₀ a₁ hne
      rw [lfp_dlTagStep P hne, mem_dlTagSet_iff P hne] at hm
      exact hm
    · intro hv
      refine ⟨fun hall => absurd hall hnotall, fun c₀ c₁ hc => ?_⟩
      rw [lfp_dlTagStep P hc, mem_dlTagSet_iff P hc]
      exact hv

/-- By induction on strata, every relation symbol in the output language of a `StratifiedProg` is
uniformly `FO(LFP)`-definable over the base language `L` on all structures. -/
private theorem stratifiedProg_rels_definable {L L_out : Language.{u, v}}
    (SP : StratifiedProg L L_out) :
    ∀ {k} (r : L_out.Relations k),
      Operator.Definable (L := L) LFP.policy
        (fun p : LStructPack.{u, v, w} L => p.carrier)
        (fun _ => LFP.interpretation) (fun _ => Operator.RelEnv.empty)
        (fun p (v : Fin k → p.carrier) =>
          @Structure.RelMap L_out p.carrier
            (@StratifiedProg.eval _ _ SP p.carrier p.struct) k r v) := by
  suffices h : ∀ {L₀ L₁ : Language.{u, v}} (SP' : StratifiedProg L₀ L₁)
      (castFun₀ : ∀ n, L₀.Functions n → L.Functions n)
      (inst₀ : ∀ p : LStructPack.{u, v, w} L, L₀.Structure p.carrier),
      (∀ p {n} (f : L₀.Functions n) (xs : Fin n → p.carrier),
        @Structure.funMap L₀ p.carrier (inst₀ p) n f xs =
          @Structure.funMap L p.carrier p.struct n (castFun₀ n f) xs) →
      (∀ {k} (r : L₀.Relations k),
        Operator.Definable (L := L) LFP.policy
          (fun p : LStructPack.{u, v, w} L => p.carrier)
          (fun _ => LFP.interpretation) (fun _ => Operator.RelEnv.empty)
          (fun p (v : Fin k → p.carrier) =>
            @Structure.RelMap L₀ p.carrier (inst₀ p) k r v)) →
      ∀ {k} (r : L₁.Relations k),
        Operator.Definable (L := L) LFP.policy
          (fun p : LStructPack.{u, v, w} L => p.carrier)
          (fun _ => LFP.interpretation) (fun _ => Operator.RelEnv.empty)
          (fun p (v : Fin k → p.carrier) =>
            @Structure.RelMap L₁ p.carrier
              (@StratifiedProg.eval _ _ SP' p.carrier (inst₀ p)) k r v) from
    fun {k} r => h SP (fun _ f => f) (fun p => p.struct) (fun _ _ _ _ => rfl)
      (fun r => Operator.Definable.relation_vars r id) r
  intro L₀ L₁ SP'
  induction SP' with
  | nil _ =>
    intro _ _ _ hrel _ r
    exact hrel r
  | cons P rest ih =>
    intro castFun₀ inst₀ hfun₀ hrel₀ k r
    let instMid : ∀ p : LStructPack.{u, v, w} L, (addRels _ P.arity).Structure p.carrier :=
      fun p => @addRelsStruct _ _ P.arity p.carrier (inst₀ p)
        (@DatalogProgram.lfp _ P p.carrier (inst₀ p))
    have hrelMid : ∀ {k'} (r' : (addRels _ P.arity).Relations k'),
        Operator.Definable (L := L) LFP.policy
          (fun p : LStructPack.{u, v, w} L => p.carrier)
          (fun _ => LFP.interpretation) (fun _ => Operator.RelEnv.empty)
          (fun p (v : Fin k' → p.carrier) =>
            @Structure.RelMap (addRels _ P.arity) p.carrier (instMid p) k' r' v) := by
      intro k' r'
      cases r' with
      | inl r₀ => exact hrel₀ r₀
      | inr u =>
        rcases u with ⟨⟨i, hi⟩⟩
        have hdef := datalogProgram_lfp_definable
          (M := fun p : LStructPack.{u, v, w} L => p.carrier) (inst' := inst₀)
          castFun₀ hfun₀ hrel₀ P i
        exact (hdef.relabel (Fin.cast hi)).congr fun p v => Iff.rfl
    exact ih castFun₀ instMid hfun₀ hrelMid r

/-- **Theorem 2 (forward half)**: Every stratified Datalog formula (`S-DATALOG^r`, and in fact any
`StratifiedFormula`) is equivalent on **all** structures to a checked `FO(LFP)` formula
`Cslib.Logic.FO.LFP.Formula L [] (Fin free)`. -/
theorem sdatalogR_to_foLFP {L : Language.{u, v}} {free : ℕ}
    (F : StratifiedFormula L free) :
    ∃ φ : LFP.Formula L [] (Fin free),
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M),
        φ.Realize Operator.RelEnv.empty a ↔ F.Realize a := by
  have hrelMid : ∀ {k} (r : F.midLang.Relations k),
      Operator.Definable (L := L) LFP.policy
        (fun p : LStructPack.{u, v, w} L => p.carrier)
        (fun _ => LFP.interpretation) (fun _ => Operator.RelEnv.empty)
        (fun p (v : Fin k → p.carrier) =>
          @Structure.RelMap F.midLang p.carrier
            (@StratifiedProg.eval _ _ F.prefixProg p.carrier p.struct) k r v) :=
    fun r => stratifiedProg_rels_definable.{u, v, w} F.prefixProg r
  have hfunMid : ∀ (p : LStructPack.{u, v, w} L) {n} (f : F.midLang.Functions n)
      (xs : Fin n → p.carrier),
      @Structure.funMap F.midLang p.carrier
        (@StratifiedProg.eval _ _ F.prefixProg p.carrier p.struct) n f xs =
        @Structure.funMap L p.carrier p.struct n (F.prefixProg.castFun n f) xs :=
    fun p _ f xs => F.prefixProg.castFun_eval p.carrier (inst := p.struct) f xs
  have hdef := datalogProgram_lfp_definable
    (M := fun p : LStructPack.{u, v, w} L => p.carrier)
    (inst' := fun p => @StratifiedProg.eval _ _ F.prefixProg p.carrier p.struct)
    F.prefixProg.castFun hfunMid hrelMid F.final.prog F.final.target
  obtain ⟨φ, hwf, hreal⟩ := hdef.relabel (Fin.cast F.final.arity_target)
  exact ⟨⟨φ, hwf⟩, fun M inst a => hreal ⟨M, inst⟩ a⟩

end SDatalogToLFP

/-! ### Part 2: `FO(BFP)` and Embedding into `FO(LFP)` (`revisedhorn.tex:886-888`, Corollary 6) -/

section FOBFP

mutual
/-- **Bounded / Existential-Positive Fixed-Point Logic `FO(BFP)`** (Ebbinghaus–Flum §9.3/§9.5;
Kolaitis 1991; `revisedhorn.tex:886-888`, `Corollary 6`): closure of first-order logic under
boolean connectives, first-order quantification, and least fixed points of existential-positive
bodies whose base predicates are previously defined `FO(BFP)` formulas (stratified, no universal
quantifiers or negations applied to the bound fixed-point relation). -/
inductive BFPFormula (L : Language.{u, v}) : ℕ → Type (max u v + 1)
  | ofFO {free : ℕ} : L.Formula (Fin free) → BFPFormula L free
  | neg {free : ℕ} : BFPFormula L free → BFPFormula L free
  | conj {free : ℕ} : BFPFormula L free → BFPFormula L free → BFPFormula L free
  | ex {free : ℕ} : BFPFormula L (free + 1) → BFPFormula L free
  | bfp {free k : ℕ} : BFPBody L k (free + k) → (Fin k → L.Term (Fin free)) → BFPFormula L free

/-- Existential-positive body of a bounded fixed-point operator `[LFP_{x̄, R} φ]` over a language
`L`, with a bound `k`-ary fixed-point relation `R` and `n` first-order variables in scope. -/
inductive BFPBody (L : Language.{u, v}) : ℕ → ℕ → Type (max u v + 1)
  | base {k n : ℕ} : BFPFormula L n → BFPBody L k n
  | recAtom {k n : ℕ} : (Fin k → L.Term (Fin n)) → BFPBody L k n
  | conj {k n : ℕ} : BFPBody L k n → BFPBody L k n → BFPBody L k n
  | disj {k n : ℕ} : BFPBody L k n → BFPBody L k n → BFPBody L k n
  | ex {k n : ℕ} : BFPBody L k (n + 1) → BFPBody L k n
end

mutual
/-- Mutual semantics of `FO(BFP)` formulas and existential-positive `BFPBody` bodies on arbitrary
`L`-structures. -/
@[expose] def BFPFormula.Realize {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    {free : ℕ} → BFPFormula L free → (Fin free → M) → Prop
  | _, .ofFO φ, v => φ.Realize v
  | _, .neg φ, v => ¬ BFPFormula.Realize φ v
  | _, .conj φ ψ, v => BFPFormula.Realize φ v ∧ BFPFormula.Realize ψ v
  | _, .ex φ, v => ∃ x : M, BFPFormula.Realize φ (Fin.snoc v x)
  | _, .bfp (k := k) body args, v =>
      (fun j => (args j).realize v) ∈
        sInf {R : Set (Fin k → M) |
          ∀ xs, BFPBody.Realize R body (Fin.append v xs) → xs ∈ R}

/-- Semantics of a `BFPBody` term under parameter relation `R`. -/
@[expose] def BFPBody.Realize {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    {k n : ℕ} → Set (Fin k → M) → BFPBody L k n → (Fin n → M) → Prop
  | _, _, _, .base φ, v => BFPFormula.Realize φ v
  | _, _, R, .recAtom args, v => (fun j => (args j).realize v) ∈ R
  | _, _, R, .conj φ ψ, v => BFPBody.Realize R φ v ∧ BFPBody.Realize R ψ v
  | _, _, R, .disj φ ψ, v => BFPBody.Realize R φ v ∨ BFPBody.Realize R ψ v
  | _, _, R, .ex φ, v => ∃ x : M, BFPBody.Realize R φ (Fin.snoc v x)
end

theorem BFPFormula.realize_ofFO {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free : ℕ} (φ : L.Formula (Fin free)) (v : Fin free → M) :
    (BFPFormula.ofFO φ).Realize v ↔ φ.Realize v := Iff.rfl

theorem BFPFormula.realize_neg {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free : ℕ} (φ : BFPFormula L free) (v : Fin free → M) :
    (BFPFormula.neg φ).Realize v ↔ ¬ φ.Realize v := Iff.rfl

theorem BFPFormula.realize_conj {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free : ℕ} (φ ψ : BFPFormula L free) (v : Fin free → M) :
    (BFPFormula.conj φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v := Iff.rfl

theorem BFPFormula.realize_ex {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free : ℕ} (φ : BFPFormula L (free + 1)) (v : Fin free → M) :
    (BFPFormula.ex φ).Realize v ↔ ∃ x : M, φ.Realize (Fin.snoc v x) := Iff.rfl

theorem BFPBody.realize_base {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k n : ℕ} (R : Set (Fin k → M)) (φ : BFPFormula L n) (v : Fin n → M) :
    (BFPBody.base (k := k) φ).Realize R v ↔ φ.Realize v := Iff.rfl

theorem BFPBody.realize_recAtom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k n : ℕ} (R : Set (Fin k → M)) (args : Fin k → L.Term (Fin n)) (v : Fin n → M) :
    (BFPBody.recAtom args).Realize R v ↔ (fun j => (args j).realize v) ∈ R := Iff.rfl

theorem BFPBody.realize_conj {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k n : ℕ} (R : Set (Fin k → M)) (φ ψ : BFPBody L k n) (v : Fin n → M) :
    (BFPBody.conj φ ψ).Realize R v ↔ φ.Realize R v ∧ ψ.Realize R v := Iff.rfl

theorem BFPBody.realize_disj {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k n : ℕ} (R : Set (Fin k → M)) (φ ψ : BFPBody L k n) (v : Fin n → M) :
    (BFPBody.disj φ ψ).Realize R v ↔ φ.Realize R v ∨ ψ.Realize R v := Iff.rfl

theorem BFPBody.realize_ex {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k n : ℕ} (R : Set (Fin k → M)) (φ : BFPBody L k (n + 1)) (v : Fin n → M) :
    (BFPBody.ex φ).Realize R v ↔ ∃ x : M, φ.Realize R (Fin.snoc v x) := Iff.rfl

theorem BFPBody.realize_monotone {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    {k n : ℕ} → (b : BFPBody L k n) → {R S : Set (Fin k → M)} → (R ⊆ S) → (v : Fin n → M) →
    BFPBody.Realize R b v → BFPBody.Realize S b v
  | _, _, .base _, _, _, _, _, h => h
  | _, _, .recAtom _, _, _, hRS, _, h => hRS h
  | _, _, .conj b₁ b₂, _, _, hRS, v, h => by
      simp only [BFPBody.Realize] at h ⊢
      exact ⟨realize_monotone b₁ hRS v h.1, realize_monotone b₂ hRS v h.2⟩
  | _, _, .disj b₁ b₂, _, _, hRS, v, h => by
      simp only [BFPBody.Realize] at h ⊢
      exact h.elim (fun h₁ => .inl (realize_monotone b₁ hRS v h₁))
        (fun h₂ => .inr (realize_monotone b₂ hRS v h₂))
  | _, _, .ex b', _, _, hRS, v, h => by
      simp only [BFPBody.Realize] at h ⊢
      obtain ⟨x, hx⟩ := h
      exact ⟨x, realize_monotone b' hRS (Fin.snoc v x) hx⟩

/-- Monotone step operator induced by a `BFPBody` with ambient parameters `v : Fin free → M`. -/
@[expose] def BFPBody.stepHom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free k : ℕ} (body : BFPBody L k (free + k)) (v : Fin free → M) :
    Set (Fin k → M) →o Set (Fin k → M) where
  toFun R := {xs | BFPBody.Realize R body (Fin.append v xs)}
  monotone' _ _ hRS _ hx := BFPBody.realize_monotone body hRS _ hx

theorem BFPFormula.realize_bfp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {free k : ℕ} (body : BFPBody L k (free + k)) (args : Fin k → L.Term (Fin free))
    (v : Fin free → M) :
    (BFPFormula.bfp body args).Realize v ↔
      (fun j => (args j).realize v) ∈ (BFPBody.stepHom body v).lfp := Iff.rfl

/-- Vacuous relation-variable map out of the empty context `[]`. -/
@[expose] def emptyRelVar {Γ : List ℕ} {k : ℕ} (r : Operator.RelVar [] k) : Operator.RelVar Γ k :=
  nomatch r

mutual
/-- Translate an `FO(BFP)` formula into an unchecked `LFP.RawFormula` in empty relation context. -/
@[expose] def BFPFormula.toLFPRaw {L : Language.{u, v}} :
    {free : ℕ} → BFPFormula L free → LFP.RawFormula L [] (Fin free)
  | _, .ofFO φ => .ofFO φ
  | _, .neg φ => .neg φ.toLFPRaw
  | _, .conj φ ψ => .conj φ.toLFPRaw ψ.toLFPRaw
  | _, .ex φ => .ex (φ.toLFPRaw.relabel (Fin.lastCases none (fun i => some i)))
  | _, .bfp body args =>
      LFP.lfp (body.toLFPRaw.relabel (Fin.addCases Sum.inl Sum.inr)) args

/-- Translate a `BFPBody` into an unchecked `LFP.RawFormula` with one bound `k`-ary relation. -/
@[expose] def BFPBody.toLFPRaw {L : Language.{u, v}} :
    {k n : ℕ} → BFPBody L k n → LFP.RawFormula L [k] (Fin n)
  | _, _, .base φ => liftRelVars emptyRelVar φ.toLFPRaw
  | _, _, .recAtom args => .rel .here args
  | _, _, .conj φ ψ => .conj φ.toLFPRaw ψ.toLFPRaw
  | _, _, .disj φ ψ => .neg (.conj (.neg φ.toLFPRaw) (.neg ψ.toLFPRaw))
  | _, _, .ex φ => .ex (φ.toLFPRaw.relabel (Fin.lastCases none (fun i => some i)))
end

private theorem BFPBody.checkPolarity_toLFPRaw {L : Language.{u, v}} :
    {k n : ℕ} → (body : BFPBody L k n) →
    body.toLFPRaw.checkPolarity LFP.policy.variance true LFP.headMark = true
  | _, _, .base φ => by
      simp only [BFPBody.toLFPRaw]
      rw [checkPolarity_liftRelVars LFP.policy.variance _ φ.toLFPRaw true
        (fun {_} _ => false) LFP.headMark (fun r => nomatch r)]
      exact Operator.Formula.checkPolarity_false LFP.policy.variance φ.toLFPRaw true
  | _, _, .recAtom _ => rfl
  | _, _, .conj b₁ b₂ => by
      simp [BFPBody.toLFPRaw, Operator.Formula.checkPolarity,
        checkPolarity_toLFPRaw b₁, checkPolarity_toLFPRaw b₂]
  | _, _, .disj b₁ b₂ => by
      simp [BFPBody.toLFPRaw, Operator.Formula.checkPolarity,
        checkPolarity_toLFPRaw b₁, checkPolarity_toLFPRaw b₂]
  | _, _, .ex b' => by
      simp [BFPBody.toLFPRaw, Operator.Formula.checkPolarity, checkPolarity_toLFPRaw b']

mutual
private theorem BFPFormula.toLFPRaw_wellFormed_and_realize {L : Language.{u, v}} :
    {free : ℕ} → (φ : BFPFormula L free) →
    φ.toLFPRaw.wellFormed LFP.policy = true ∧
      ∀ (M : Type w) [L.Structure M] (v : Fin free → M),
        φ.toLFPRaw.Realize LFP.interpretation Operator.RelEnv.empty v ↔ φ.Realize v
  | _, .ofFO _ => ⟨rfl, fun _ _ _ => Iff.rfl⟩
  | _, .neg ψ => by
      obtain ⟨hwf, hreal⟩ := ψ.toLFPRaw_wellFormed_and_realize
      exact ⟨hwf, fun M _ v => not_congr (hreal M v)⟩
  | _, .conj ψ₁ ψ₂ => by
      obtain ⟨hwf₁, hreal₁⟩ := ψ₁.toLFPRaw_wellFormed_and_realize
      obtain ⟨hwf₂, hreal₂⟩ := ψ₂.toLFPRaw_wellFormed_and_realize
      exact ⟨by simp [BFPFormula.toLFPRaw, Operator.Formula.wellFormed, hwf₁, hwf₂],
        fun M _ v => and_congr (hreal₁ M v) (hreal₂ M v)⟩
  | _, .ex ψ => by
      obtain ⟨hwf, hreal⟩ := ψ.toLFPRaw_wellFormed_and_realize
      refine ⟨by simpa [BFPFormula.toLFPRaw, Operator.Formula.wellFormed] using hwf,
        fun M _ v => ?_⟩
      simp only [BFPFormula.toLFPRaw, Operator.Formula.Realize, BFPFormula.Realize]
      refine exists_congr fun x => ?_
      rw [Operator.Formula.realize_relabel]
      have hsnoc : (fun o => Option.elim o x v) ∘ Fin.lastCases none (fun i => some i) =
          Fin.snoc v x := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact hreal M (Fin.snoc v x)
  | _, .bfp body args => by
      obtain ⟨hwfB, hrealB⟩ := body.toLFPRaw_wellFormed_and_realize
      let rawB := body.toLFPRaw.relabel (Fin.addCases Sum.inl Sum.inr)
      have hposB : LFP.Positive rawB := by
        change rawB.checkPolarity LFP.policy.variance true LFP.headMark = true
        simp only [rawB, Operator.Formula.checkPolarity_relabel]
        exact body.checkPolarity_toLFPRaw
      refine ⟨?_, fun M _ v => ?_⟩
      · rw [BFPFormula.toLFPRaw, LFP.wellFormed_lfp]
        exact ⟨by simpa [rawB] using hwfB, hposB⟩
      · rw [BFPFormula.toLFPRaw, LFP.realize_lfp rawB hposB, BFPFormula.realize_bfp]
        have hstepEq : LFP.stepHom rawB hposB Operator.RelEnv.empty v =
            BFPBody.stepHom body v := by
          apply OrderHom.ext
          funext R
          ext xs
          change rawB.Realize LFP.interpretation
            (Operator.RelEnv.cons R Operator.RelEnv.empty) (Sum.elim v xs) ↔ _
          simp only [rawB, Operator.Formula.realize_relabel]
          have happ : Sum.elim v xs ∘ Fin.addCases Sum.inl Sum.inr = Fin.append v xs := by
            funext i
            refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
          rw [happ]
          exact hrealB M R (Fin.append v xs)
        rw [hstepEq]

private theorem BFPBody.toLFPRaw_wellFormed_and_realize {L : Language.{u, v}} :
    {k n : ℕ} → (b : BFPBody L k n) →
    b.toLFPRaw.wellFormed LFP.policy = true ∧
      ∀ (M : Type w) [L.Structure M] (R : Set (Fin k → M)) (v : Fin n → M),
        b.toLFPRaw.Realize LFP.interpretation
            (Operator.RelEnv.cons R Operator.RelEnv.empty) v ↔
          BFPBody.Realize R b v
  | _, _, .base ψ => by
      obtain ⟨hwf, hreal⟩ := ψ.toLFPRaw_wellFormed_and_realize
      refine ⟨by simp [BFPBody.toLFPRaw, wellFormed_liftRelVars, hwf], fun M _ R v => ?_⟩
      simp only [BFPBody.toLFPRaw, BFPBody.Realize]
      exact (realize_liftRelVars LFP.interpretation _ ψ.toLFPRaw Operator.RelEnv.empty
        (Operator.RelEnv.cons R Operator.RelEnv.empty) (fun r => nomatch r) v).trans (hreal M v)
  | _, _, .recAtom _ => ⟨rfl, fun _ _ _ _ => Iff.rfl⟩
  | _, _, .conj b₁ b₂ => by
      obtain ⟨hwf₁, hreal₁⟩ := b₁.toLFPRaw_wellFormed_and_realize
      obtain ⟨hwf₂, hreal₂⟩ := b₂.toLFPRaw_wellFormed_and_realize
      exact ⟨by simp [BFPBody.toLFPRaw, Operator.Formula.wellFormed, hwf₁, hwf₂],
        fun M _ R v => and_congr (hreal₁ M R v) (hreal₂ M R v)⟩
  | _, _, .disj b₁ b₂ => by
      obtain ⟨hwf₁, hreal₁⟩ := b₁.toLFPRaw_wellFormed_and_realize
      obtain ⟨hwf₂, hreal₂⟩ := b₂.toLFPRaw_wellFormed_and_realize
      refine ⟨by simp [BFPBody.toLFPRaw, Operator.Formula.wellFormed, hwf₁, hwf₂],
        fun M _ R v => ?_⟩
      simp only [BFPBody.toLFPRaw, Operator.Formula.Realize, BFPBody.Realize,
        hreal₁ M R v, hreal₂ M R v]
      tauto
  | _, _, .ex b' => by
      obtain ⟨hwf, hreal⟩ := b'.toLFPRaw_wellFormed_and_realize
      refine ⟨by simp [BFPBody.toLFPRaw, Operator.Formula.wellFormed, hwf],
        fun M _ R v => ?_⟩
      simp only [BFPBody.toLFPRaw, Operator.Formula.Realize, BFPBody.Realize]
      refine exists_congr fun x => ?_
      rw [Operator.Formula.realize_relabel]
      have hsnoc : (fun o => Option.elim o x v) ∘ Fin.lastCases none (fun i => some i) =
          Fin.snoc v x := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact hreal M R (Fin.snoc v x)
end

theorem BFPFormula.wellFormed_toLFPRaw {L : Language.{u, v}} {free : ℕ} (φ : BFPFormula L free) :
    φ.toLFPRaw.wellFormed LFP.policy = true :=
  (φ.toLFPRaw_wellFormed_and_realize.{u, v, 0}).1

/-- Every `FO(BFP)` formula embeds semantically into checked `FO(LFP)` on all structures. -/
@[expose] def BFPFormula.toLFP {L : Language.{u, v}} {free : ℕ} (φ : BFPFormula L free) :
    LFP.Formula L [] (Fin free) :=
  ⟨φ.toLFPRaw, φ.wellFormed_toLFPRaw⟩

theorem BFPFormula.realize_toLFP {L : Language.{u, v}} {M : Type w} [L.Structure M] {free : ℕ}
    (φ : BFPFormula L free) (v : Fin free → M) :
    φ.toLFP.Realize Operator.RelEnv.empty v ↔ φ.Realize v :=
  (φ.toLFPRaw_wellFormed_and_realize.{u, v, w}).2 M v

end FOBFP

end Papers.arxiv_2209_04837
