module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.NestedTranslation
public import Papers.arxiv_2210_17139.StructuralRefinement

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.Zorn

/-!
# Intuitionistic Modal Logics and Mono-Modal Nested Calculi

Formalizes $\mathsf{IK}$, $\mathsf{IK}(\mathcal{B})$, their $x$-formula encoding into
$\mathcal{L}(\Sigma)$, canonical prime-theory completeness, mono-modal $x$-projection of nested
sequents, and $\mathsf{NIK}(\mathcal{B})$ from Section 6.1 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Source correspondence
* Modal logics & $x$-encoding (`body-6.tex:14-48`) -> `ModalFormula`, `ModalAxiomSchema`,
  `IKModalThm`, `IKModalBaseThm`, `IKModalThm.fischerServi`, `f2_indispensable_threeWorld_example`,
  `ModalFormula.toFormula`, `IsModalCharFormula`
* $\mathsf{NIK}(\mathcal{B})$ & $g(\mathcal{B})$ (`body-6.tex:50-51`) -> `liftModalAxioms`,
  `mem_grammar_liftModalAxioms_iff`, `ikModalThm_iff_ikmThm_liftModalAxioms`, `NIKDerivAt`,
  `NIKDeriv`, `NIKFormulaDeriv`, `LHSSeq.pruneNonX`, `FullSeq.pruneNonX`

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2210_17139
universe u v w

/-- Formulas of the mono-modal intuitionistic language $\mathcal{L}$ over atoms `P`. -/
inductive ModalFormula (P : Type*) : Type _
  | atom (p : P) | bot | or (A B : ModalFormula P) | and (A B : ModalFormula P)
  | imp (A B : ModalFormula P) | dia (A : ModalFormula P) | box (A : ModalFormula P)
  deriving DecidableEq, Repr
/-- Intuitionistic negation $\neg A := A \supset \bot$ in $\mathcal{L}$. -/
@[expose, simp] def ModalFormula.neg {P : Type*} (A : ModalFormula P) : ModalFormula P :=
  .imp A .bot
/-- Verum $\top := \bot \supset \bot$ in $\mathcal{L}$. -/
@[expose, simp] def ModalFormula.top {P : Type*} : ModalFormula P := .imp .bot .bot
/-- Iterated diamond modality $\Diamond^n A$ in $\mathcal{L}$. -/
@[expose, simp] def ModalFormula.diaIter {P : Type*} : ℕ → ModalFormula P → ModalFormula P
  | 0, A => A | n + 1, A => .dia (ModalFormula.diaIter n A)
/-- Iterated box modality $\Box^n A$ in $\mathcal{L}$. -/
@[expose, simp] def ModalFormula.boxIter {P : Type*} : ℕ → ModalFormula P → ModalFormula P
  | 0, A => A | n + 1, A => .box (ModalFormula.boxIter n A)
/-- Encoding of $A \in \mathcal{L}$ into $\mathcal{L}(\Sigma)$ via $\langle x \rangle, [x]$. -/
@[expose, simp] def ModalFormula.toFormula {P α : Type*} (x : ModalChar α) :
    ModalFormula P → Formula P α
  | .atom p => .atom p | .bot => .bot | .or A B => .or (A.toFormula x) (B.toFormula x)
  | .and A B => .and (A.toFormula x) (B.toFormula x) | .dia A => .dia x (A.toFormula x)
  | .imp A B => .imp (A.toFormula x) (B.toFormula x) | .box A => .box x (A.toFormula x)
private def Formula.unModal {P α : Type*} : Formula P α → ModalFormula P
  | .atom p => .atom p | .bot => .bot | .or A B => (unModal A).or (unModal B)
  | .and A B => (unModal A).and (unModal B) | .imp A B => (unModal A).imp (unModal B)
  | .dia _ A => (unModal A).dia | .box _ A => (unModal A).box
private theorem Formula.unModal_toFormula {P α : Type*} (x : ModalChar α) (A : ModalFormula P) :
    (A.toFormula x).unModal = A := by induction A <;> simp [Formula.unModal, *]
/-- The $x$-encoding `ModalFormula.toFormula x` is injective. -/
theorem ModalFormula.toFormula_injective {P α : Type*} (x : ModalChar α) :
    Function.Injective (ModalFormula.toFormula (P := P) x) :=
  Function.LeftInverse.injective (Formula.unModal_toFormula x)
@[simp] theorem ModalFormula.toFormula_diaIter {P α : Type*} (x : ModalChar α) (n : ℕ)
    (A : ModalFormula P) :
    (A.diaIter n).toFormula x = Formula.diaStr (List.replicate n x) (A.toFormula x) := by
  induction n with | zero => simp | succ _ ih => simp [List.replicate_succ, ih]
@[simp] theorem ModalFormula.toFormula_boxIter {P α : Type*} (x : ModalChar α) (n : ℕ)
    (A : ModalFormula P) :
    (A.boxIter n).toFormula x = Formula.boxStr (List.replicate n x) (A.toFormula x) := by
  induction n with | zero => simp | succ _ ih => simp [List.replicate_succ, ih]
/-- Predicate characterizing $x$-formulas in $\mathcal{L}(\Sigma)$. -/
@[expose, simp] def IsModalCharFormula {P α : Type*} (x : ModalChar α) : Formula P α → Prop
  | .atom _ | .bot => True | .dia y A | .box y A => y = x ∧ IsModalCharFormula x A
  | .or A B | .and A B | .imp A B => IsModalCharFormula x A ∧ IsModalCharFormula x B
/-- Every encoded mono-modal formula is an $x$-formula. -/
@[simp] theorem ModalFormula.isModalCharFormula_toFormula {P α : Type*} (x : ModalChar α)
    (A : ModalFormula P) : IsModalCharFormula x (A.toFormula x) := by induction A <;> simp [*]
/-- $F \in \mathcal{L}(\Sigma)$ is an $x$-formula iff $F$ lies in `Set.range (toFormula x)`. -/
theorem isModalCharFormula_iff_exists_toFormula {P α : Type*} (x : ModalChar α)
    (F : Formula P α) : IsModalCharFormula x F ↔ ∃ A : ModalFormula P, A.toFormula x = F :=
  ⟨fun h => ⟨F.unModal, by induction F <;> simp_all [Formula.unModal]⟩,
   fun ⟨A, hA⟩ => hA ▸ A.isModalCharFormula_toFormula x⟩

/-- Extension axiom schemas for $\mathsf{IK}(\mathcal{B})$: $\mathrm{D}$ and
$\mathrm{HSL}_{n,k}$. -/
inductive ModalAxiomSchema : Type | ser | hsl (n k : ℕ) deriving DecidableEq, Repr
/-- Formula instance of a mono-modal extension axiom schema applied to $A \in \mathcal{L}$. -/
@[expose, simp] def ModalAxiomSchema.instantiate {P : Type*} :
    ModalAxiomSchema → ModalFormula P → ModalFormula P
  | .ser, A => A.box.imp A.dia
  | .hsl n k, A => ((A.box.diaIter n).imp (A.boxIter k)).and ((A.diaIter k).imp (A.dia.boxIter n))
/-- Hilbert theoremhood in the intuitionistic modal logic $\mathsf{IK}(\mathcal{B})$. -/
inductive IKModalThm {P : Type*} (ℬ : Set ModalAxiomSchema) : ModalFormula P → Prop
  | axK (A B : ModalFormula P) : IKModalThm ℬ (A.imp (B.imp A))
  | axS (A B C : ModalFormula P) : IKModalThm ℬ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | andElimL (A B : ModalFormula P) : IKModalThm ℬ ((A.and B).imp A)
  | andElimR (A B : ModalFormula P) : IKModalThm ℬ ((A.and B).imp B)
  | andIntro (A B : ModalFormula P) : IKModalThm ℬ (A.imp (B.imp (A.and B)))
  | orIntroL (A B : ModalFormula P) : IKModalThm ℬ (A.imp (A.or B))
  | orIntroR (A B : ModalFormula P) : IKModalThm ℬ (B.imp (A.or B))
  | orElim (A B C : ModalFormula P) : IKModalThm ℬ ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | exFalso (A : ModalFormula P) : IKModalThm ℬ (ModalFormula.bot.imp A)
  | axA1 (A B : ModalFormula P) : IKModalThm ℬ (((A.imp B).box).imp (A.box.imp B.box))
  | axA2 (A B : ModalFormula P) : IKModalThm ℬ (((A.imp B).box).imp (A.dia.imp B.dia))
  | axA3 : IKModalThm ℬ ModalFormula.bot.dia.neg
  | axA4 (A B : ModalFormula P) : IKModalThm ℬ (((A.or B).dia).imp (A.dia.or B.dia))
  | axA5 (A B : ModalFormula P) : IKModalThm ℬ ((A.dia.imp B.box).imp ((A.imp B).box))
  | axExt {ax : ModalAxiomSchema} : ax ∈ ℬ → ∀ A, IKModalThm ℬ (ax.instantiate A)
  | mp {A B : ModalFormula P} : IKModalThm ℬ A → IKModalThm ℬ (A.imp B) → IKModalThm ℬ B
  | nec {A : ModalFormula P} : IKModalThm ℬ A → IKModalThm ℬ A.box
/-- Theoremhood in the base intuitionistic modal logic $\mathsf{IK} = \mathsf{IK}(\emptyset)$. -/
def IKModalBaseThm {P : Type*} (A : ModalFormula P) : Prop := IKModalThm ∅ A
/-- Encoded theoremhood viewing $\mathsf{IK}(\mathcal{B})$ inside $\mathcal{L}(\Sigma)$ via $x$. -/
def IKModalEncodedThm {P α : Type*} (x : ModalChar α) (ℬ : Set ModalAxiomSchema)
    (F : Formula P α) : Prop := ∃ A : ModalFormula P, A.toFormula x = F ∧ IKModalThm ℬ A
@[simp] theorem ikModalBaseThm_iff {P : Type*} (A : ModalFormula P) :
    IKModalBaseThm A ↔ IKModalThm ∅ A := by rfl
@[simp] theorem ikModalEncodedThm_toFormula_iff {P α : Type*} (x : ModalChar α)
    (ℬ : Set ModalAxiomSchema) (A : ModalFormula P) :
    IKModalEncodedThm x ℬ (A.toFormula x) ↔ IKModalThm ℬ A :=
  ⟨fun ⟨_, hB, hthm⟩ => ModalFormula.toFormula_injective x hB ▸ hthm, fun h => ⟨A, rfl, h⟩⟩

section HilbertCombinators
variable {P : Type*} {ℬ : Set ModalAxiomSchema} {A B C : ModalFormula P}
private theorem IKModalThm.imp_refl (A : ModalFormula P) : IKModalThm ℬ (A.imp A) :=
  .mp (.axK A A) (.mp (.axK A (A.imp A)) (.axS A (A.imp A) A))
private theorem IKModalThm.imp_post (h : IKModalThm ℬ (B.imp C)) :
    IKModalThm ℬ ((A.imp B).imp (A.imp C)) := .mp (.mp h (.axK _ A)) (.axS A B C)
private theorem IKModalThm.imp_trans (h₁ : IKModalThm ℬ (A.imp B)) (h₂ : IKModalThm ℬ (B.imp C)) :
    IKModalThm ℬ (A.imp C) := .mp h₁ (IKModalThm.imp_post h₂)
private theorem IKModalThm.imp_swap (h : IKModalThm ℬ (A.imp (B.imp C))) :
    IKModalThm ℬ (B.imp (A.imp C)) := IKModalThm.imp_trans (.axK B A) (.mp h (.axS A B C))
private theorem IKModalThm.imp_pre (h : IKModalThm ℬ (A.imp B)) :
    IKModalThm ℬ ((B.imp C).imp (A.imp C)) :=
  IKModalThm.imp_swap (IKModalThm.imp_trans h (IKModalThm.imp_swap (IKModalThm.imp_refl _)))
private theorem IKModalThm.or_imp (h₁ : IKModalThm ℬ (A.imp C)) (h₂ : IKModalThm ℬ (B.imp C)) :
    IKModalThm ℬ ((A.or B).imp C) := .mp h₂ (.mp h₁ (.orElim A B C))
private theorem IKModalThm.box_mono (h : IKModalThm ℬ (A.imp B)) : IKModalThm ℬ (A.box.imp B.box) :=
  .mp (.nec h) (.axA1 A B)
private theorem IKModalThm.dia_mono (h : IKModalThm ℬ (A.imp B)) : IKModalThm ℬ (A.dia.imp B.dia) :=
  .mp (.nec h) (.axA2 A B)
/-- Modal interaction law $(\Box A \land \Diamond B) \supset \Diamond(A \land B)$. -/
theorem IKModalThm.box_and_dia (A B : ModalFormula P) :
    IKModalThm ℬ ((A.box.and B.dia).imp ((A.and B).dia)) :=
  .mp (.andElimR A.box B.dia) (.mp (IKModalThm.imp_trans (.andElimL A.box B.dia)
    (IKModalThm.imp_trans (IKModalThm.box_mono (.andIntro A B)) (.axA2 B _))) (.axS _ _ _))
/-- Fischer Servi's principle $\Diamond(A \supset B) \supset (\Box A \supset \Diamond B)$. -/
theorem IKModalThm.fischerServi (A B : ModalFormula P) :
    IKModalThm ℬ (((A.imp B).dia).imp (A.box.imp B.dia)) :=
  IKModalThm.imp_swap (IKModalThm.imp_trans (.andIntro A.box (A.imp B).dia) (IKModalThm.imp_post
    (IKModalThm.imp_trans (IKModalThm.box_and_dia A (A.imp B)) (IKModalThm.dia_mono
      (.mp (.andElimL A (A.imp B)) (.mp (.andElimR A (A.imp B)) (.axS _ _ _)))))))
end HilbertCombinators

/-- Raw forcing on $(W, \leq)$ for an arbitrary relation $R$ and valuation $V$. -/
def PreModelForces {W P : Type*} [Preorder W] (R : W → W → Prop) (V : W → Set P) (w : W) :
    ModalFormula P → Prop
  | .atom p => p ∈ V w | .bot => False | .dia A => ∃ v, R w v ∧ PreModelForces R V v A
  | .or A B => PreModelForces R V w A ∨ PreModelForces R V w B
  | .and A B => PreModelForces R V w A ∧ PreModelForces R V w B
  | .imp A B => ∀ w', w ≤ w' → PreModelForces R V w' A → PreModelForces R V w' B
  | .box A => ∀ w' v', w ≤ w' → R w' v' → PreModelForces R V v' A
/-- Three-world `(F1)`-only example on `Fin 3` showing that without `(F2)`, both Fischer Servi's
principle and intuitionistic persistence of $\Diamond$ fail at world `0`. -/
theorem f2_indispensable_threeWorld_example {P : Type*} (p q : P) :
    let R : Fin 3 → Fin 3 → Prop := fun w v => w = 0 ∧ v = 2
    let V : Fin 3 → Set P := fun _ => ∅
    let A_fs : ModalFormula P := (((ModalFormula.atom p).imp (ModalFormula.atom q)).dia).imp
      ((ModalFormula.atom p).box.imp (ModalFormula.atom q).dia)
    (∀ w v v', R w v → v ≤ v' → ∃ w', w ≤ w' ∧ R w' v') ∧
    ¬ (∀ w w' v, w ≤ w' → R w v → ∃ v', R w' v' ∧ v ≤ v') ∧
    ¬ PreModelForces R V 0 A_fs ∧
    ¬ PreModelForces R V 0
      (ModalFormula.top.dia.imp (ModalFormula.top.imp ModalFormula.top.dia)) := by
  intro R V A_fs; refine ⟨fun _ _ _ ⟨_, hv⟩ _ => ⟨0, by omega, rfl, by omega⟩, fun hf2 => ?_,
    fun hfs => ?_, fun hpers => ?_⟩
  · rcases hf2 0 1 2 (by decide) ⟨rfl, rfl⟩ with ⟨_, ⟨h10, _⟩, _⟩; exact absurd h10 (by decide)
  · rcases hfs 0 le_rfl ⟨2, (⟨rfl, rfl⟩ : R 0 2), fun _ _ hp => hp.elim⟩ 1 (by decide)
      (fun _ _ _ ⟨hw'0, _⟩ => absurd hw'0 (by omega)) with ⟨_, ⟨h10, _⟩, _⟩
    exact absurd h10 (by decide)
  · rcases hpers 0 le_rfl ⟨2, (⟨rfl, rfl⟩ : R 0 2), fun _ _ h => h⟩ 1 (by decide) (fun _ _ h => h)
      with ⟨_, ⟨h10, _⟩, _⟩
    exact absurd h10 (by decide)

/-- Lift a mono-modal axiom schema in $\mathcal{B}$ to $\mathcal{L}(\Sigma)$ at character $x$. -/
@[expose, simp] def liftModalAxiom {α : Type*} (x : ModalChar α) :
    ModalAxiomSchema → AxiomSchema α
  | .ser => .ser x | .hsl n k => .ipa (List.replicate n x.conv ++ List.replicate k x) x
/-- Set of lifted grammar axiom schemas associated with $\mathcal{B}$ at character $x$. -/
def liftModalAxioms {α : Type*} (x : ModalChar α) (ℬ : Set ModalAxiomSchema) :
    Set (AxiomSchema α) := liftModalAxiom x '' ℬ
@[simp] theorem mem_liftModalAxioms_iff {α : Type*} {x : ModalChar α} {ℬ : Set ModalAxiomSchema}
    {ax : AxiomSchema α} : ax ∈ liftModalAxioms x ℬ ↔ ∃ b ∈ ℬ, liftModalAxiom x b = ax := by rfl
/-- Converse of a replicated character list `List.replicate n z`. -/
theorem strConv_replicate {α : Type*} (n : ℕ) (z : ModalChar α) :
    strConv (List.replicate n z) = List.replicate n z.conv := by
  induction n with
  | zero => rfl | succ _ ih => rw [List.replicate_succ, strConv_cons, ih, ← List.replicate_succ']
/-- Exact characterization of production rules in $g(\text{liftModalAxioms}\;x\;\mathcal{B})$. -/
theorem mem_grammar_liftModalAxioms_iff {α : Type*} {x : ModalChar α} {ℬ : Set ModalAxiomSchema}
    {z : ModalChar α} {s : List (ModalChar α)} :
    (z, s) ∈ grammar (liftModalAxioms x ℬ) ↔
      ∃ n k, ModalAxiomSchema.hsl n k ∈ ℬ ∧
        ((z = x ∧ s = List.replicate n x.conv ++ List.replicate k x) ∨
         (z = x.conv ∧ s = List.replicate k x.conv ++ List.replicate n x)) := by
  rw [mem_grammar_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩) <;> cases b <;>
      simp only [liftModalAxiom, AxiomSchema.ipa.injEq, reduceCtorEq] at h
    · exact ⟨_, _, hb, Or.inl ⟨h.2.symm, h.1.symm⟩⟩
    · exact ⟨_, _, hb, Or.inr ⟨by simpa using congrArg ModalChar.conv h.2.symm,
        by simpa [strConv_append, strConv_replicate] using congrArg strConv h.1.symm⟩⟩
  · rintro ⟨n, k, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [Or.inl ⟨.hsl n k, hb, by simp⟩,
      Or.inr ⟨.hsl n k, hb, by simp [strConv_append, strConv_replicate]⟩]

private theorem IKModalThm.toIKmThm {P : Type u} {α : Type v} (x : ModalChar α)
    {ℬ : Set ModalAxiomSchema} {A : ModalFormula P} (h : IKModalThm ℬ A) :
    IKmThm (liftModalAxioms x ℬ) (A.toFormula x) := by
  induction h with
  | axK => exact .axK _ _ | axS => exact .axS _ _ _ | exFalso => exact .exFalso _
  | andElimL => exact .andElimL _ _ | andElimR => exact .andElimR _ _
  | andIntro => exact .andIntro _ _ | orIntroL => exact .orIntroL _ _
  | orIntroR => exact .orIntroR _ _ | orElim => exact .orElim _ _ _
  | axA1 => exact .axA1 x _ _ | axA2 => exact .axA4 x _ _ | axA3 => exact .axA6 x
  | axA4 => exact .mp (.axA3 x _ _) (.andElimL _ _) | axA5 => exact .axA8 x _ _
  | mp _ _ ihA ihAB => exact .mp ihA ihAB | nec _ ih => exact .nec x ih
  | @axExt ax hax B =>
    cases ax with
    | ser => exact .axExt (mem_liftModalAxioms_iff.mpr ⟨.ser, hax, rfl⟩) (B.toFormula x)
    | hsl n k =>
      rw [ikmThm_iff_valid]; intro W _ N hN z₀
      have hcond : ∀ z w u : W, N.relStr (List.replicate n x) z w →
          N.relStr (List.replicate k x) z u → N.rel x w u := fun z w u hzw hzu =>
        hN _ ⟨.hsl n k, hax, rfl⟩ w u ((N.relStr_append _ _ w u).mpr ⟨z,
          by simpa [strConv_replicate] using (N.relStr_f3 _ z w).mp hzw, hzu⟩)
      simp only [ModalAxiomSchema.instantiate, ModalFormula.toFormula,
        ModalFormula.toFormula_diaIter, ModalFormula.toFormula_boxIter, forces_and, forces_imp]
      refine ⟨fun z₁ _ hdia => (forces_boxStr_iff _ _).mpr fun z₂ u hz₁₂ hzu => ?_,
        fun z₁ _ hdia => (forces_boxStr_iff _ _).mpr fun z₂ w hz₁₂ hzw => ?_⟩
      · rcases (forces_diaStr_iff _ _).mp hdia with ⟨w₁, hzw₁, hbox⟩
        rcases N.relStr_f2 _ z₁ z₂ w₁ hz₁₂ hzw₁ with ⟨w₂, hzw₂, hw₁₂⟩
        exact (forces_box _ _ _ _).mp (forces_persistence hw₁₂ hbox) _ _ le_rfl
          (hcond _ _ _ hzw₂ hzu)
      · rcases (forces_diaStr_iff _ _).mp hdia with ⟨u₁, hzu₁, hB⟩
        rcases N.relStr_f2 _ z₁ z₂ u₁ hz₁₂ hzu₁ with ⟨u₂, hzu₂, hu₁₂⟩
        exact (forces_dia _ _ _ _).mpr ⟨u₂, hcond _ _ _ hzw hzu₂, forces_persistence hu₁₂ hB⟩

section MonoCanonical
private inductive IKModalEntails {P : Type*} (ℬ : Set ModalAxiomSchema)
    (Γ : Set (ModalFormula P)) : ModalFormula P → Prop
  | hyp {A} : A ∈ Γ → IKModalEntails ℬ Γ A | thm {A} : IKModalThm ℬ A → IKModalEntails ℬ Γ A
  | mp {A B} : IKModalEntails ℬ Γ A → IKModalEntails ℬ Γ (A.imp B) → IKModalEntails ℬ Γ B
variable {P : Type u} {ℬ : Set ModalAxiomSchema} {Γ Γ₁ Γ₂ : Set (ModalFormula P)}
  {A B : ModalFormula P}
private theorem IKModalEntails.mono (hsub : Γ₁ ⊆ Γ₂) (h : IKModalEntails ℬ Γ₁ A) :
    IKModalEntails ℬ Γ₂ A := by
  induction h with
  | hyp hm => exact .hyp (hsub hm) | thm ht => exact .thm ht | mp _ _ i₁ i₂ => exact .mp i₁ i₂
private theorem IKModalEntails.imp_trans_thm (hA : IKModalEntails ℬ Γ A)
    (hAB : IKModalThm ℬ (A.imp B)) : IKModalEntails ℬ Γ B := .mp hA (.thm hAB)
private theorem ikModalEntails_empty :
    IKModalEntails ℬ (∅ : Set (ModalFormula P)) A ↔ IKModalThm ℬ A :=
  ⟨fun h => by induction h with
    | hyp hm => exact False.elim hm | thm ht => exact ht | mp _ _ i₁ i₂ => exact .mp i₁ i₂, .thm⟩
private theorem ikModalEntails_insert_iff :
    IKModalEntails ℬ (insert A Γ) B ↔ IKModalEntails ℬ Γ (A.imp B) := by
  refine ⟨fun h => ?_, fun h => .mp (.hyp (Set.mem_insert A Γ)) (h.mono (Set.subset_insert A Γ))⟩
  induction h with
  | hyp hm => rcases hm with rfl | hΓ
              exacts [.thm (IKModalThm.imp_refl _), .mp (.hyp hΓ) (.thm (.axK _ A))]
  | thm ht => exact .mp (.thm ht) (.thm (.axK _ A))
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ (.mp ih₂ (.thm (.axS A _ _)))
private structure MonoPrimeTheory (P : Type u) (ℬ : Set ModalAxiomSchema) where
  carrier : Set (ModalFormula P)
  closed : ∀ A, IKModalEntails ℬ carrier A → A ∈ carrier
  bot_not_mem : ModalFormula.bot ∉ carrier
  prime : ∀ A B, ModalFormula.or A B ∈ carrier → A ∈ carrier ∨ B ∈ carrier
private instance instPreorderMonoPrimeTheory : Preorder (MonoPrimeTheory P ℬ) where
  le w u := w.carrier ⊆ u.carrier; le_refl _ := Set.Subset.rfl; le_trans _ _ _ := Set.Subset.trans
private theorem exists_monoPrimeTheory_extension {Δ : Set (ModalFormula P)} (hΔ_ne : Δ.Nonempty)
    (hΔ_or : ∀ D₁ ∈ Δ, ∀ D₂ ∈ Δ, ModalFormula.or D₁ D₂ ∈ Δ)
    (hdisj : ∀ D ∈ Δ, ¬ IKModalEntails ℬ Γ D) :
    ∃ u : MonoPrimeTheory P ℬ, Γ ⊆ u.carrier ∧ ∀ D ∈ Δ, D ∉ u.carrier := by
  let 𝒮 : Set (Set (ModalFormula P)) := {T | Γ ⊆ T ∧ ∀ D ∈ Δ, ¬ IKModalEntails ℬ T D}
  rcases zorn_subset_nonempty 𝒮 (fun c hcS hchain ⟨T₀, hT₀⟩ => ⟨⋃₀ c,
    ⟨Set.Subset.trans (hcS hT₀).1 (Set.subset_sUnion_of_mem hT₀), fun D hD hder => by
      have hfin : ∀ {E}, IKModalEntails ℬ (⋃₀ c) E → ∃ T ∈ c, IKModalEntails ℬ T E := by
        intro E hE; induction hE with
        | hyp hm => rcases Set.mem_sUnion.mp hm with ⟨T, hTc, hET⟩; exact ⟨T, hTc, .hyp hET⟩
        | thm ht => exact ⟨T₀, hT₀, .thm ht⟩
        | mp _ _ i₁ i₂ =>
          rcases i₁ with ⟨T₁, hT₁, d₁⟩; rcases i₂ with ⟨T₂, hT₂, d₂⟩
          exact (hchain.total hT₁ hT₂).elim (fun h₁₂ => ⟨T₂, hT₂, .mp (d₁.mono h₁₂) d₂⟩)
            fun h₂₁ => ⟨T₁, hT₁, .mp d₁ (d₂.mono h₂₁)⟩
      rcases hfin hder with ⟨T, hTc, hTD⟩; exact (hcS hTc).2 D hD hTD⟩,
    fun T hT => Set.subset_sUnion_of_mem hT⟩) Γ ⟨Set.Subset.rfl, hdisj⟩ with ⟨T, _, hTmax⟩
  have hTS : T ∈ 𝒮 := hTmax.prop
  refine ⟨⟨T, fun A hA => (hTmax.eq_of_subset ⟨Set.Subset.trans hTS.1 (Set.subset_insert A T),
      fun D hD hder => hTS.2 D hD (.mp hA (ikModalEntails_insert_iff.mp hder))⟩
      (Set.subset_insert A T)) ▸ Set.mem_insert A T,
    fun hbotT => let ⟨D₀, hD₀⟩ := hΔ_ne; hTS.2 D₀ hD₀ (.imp_trans_thm (.hyp hbotT) (.exFalso D₀)),
    fun A B hor => ?_⟩, hTS.1, fun D hD hDT => hTS.2 D hD (.hyp hDT)⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hA, hB⟩
  have hex : ∀ X ∉ T, ∃ D ∈ Δ, IKModalEntails ℬ (insert X T) D := fun X hX => by
    by_contra hno; push Not at hno
    exact hX ((hTmax.eq_of_subset ⟨Set.Subset.trans hTS.1 (Set.subset_insert X T), hno⟩
      (Set.subset_insert X T)) ▸ Set.mem_insert X T)
  rcases hex A hA with ⟨D₁, hD₁, hder₁⟩; rcases hex B hB with ⟨D₂, hD₂, hder₂⟩
  exact hTS.2 (D₁.or D₂) (hΔ_or D₁ hD₁ D₂ hD₂) (.mp (.hyp hor) (.mp
    (ikModalEntails_insert_iff.mp (hder₂.imp_trans_thm (.orIntroR D₁ D₂)))
    ((ikModalEntails_insert_iff.mp (hder₁.imp_trans_thm (.orIntroL D₁ D₂))).imp_trans_thm
      (.orElim A B (D₁.or D₂)))))
private theorem exists_monoPrimeTheory_of_not_entails (h : ¬ IKModalEntails ℬ Γ A) :
    ∃ u : MonoPrimeTheory P ℬ, Γ ⊆ u.carrier ∧ A ∉ u.carrier := by
  rcases exists_monoPrimeTheory_extension (Δ := {D | IKModalThm ℬ (D.imp A)})
      ⟨A, IKModalThm.imp_refl A⟩ (fun _ h₁ _ h₂ => IKModalThm.or_imp h₁ h₂)
      (fun _ hD hder => h (hder.imp_trans_thm hD)) with ⟨u, hΓu, hdisj⟩
  exact ⟨u, hΓu, hdisj A (IKModalThm.imp_refl A)⟩
private instance instNonemptyMonoPrimeTheory : Nonempty (MonoPrimeTheory P ℬ) := by
  let unitN : BiRelModel Unit P Unit := ⟨⟨()⟩, fun _ _ _ => True, fun _ => ∅,
    fun _ _ _ _ _ _ => ⟨(), le_rfl, trivial⟩, fun _ _ _ _ _ _ => ⟨(), trivial, le_rfl⟩,
    fun _ _ _ => Iff.rfl, fun _ _ _ => Set.Subset.rfl⟩
  have hN : IsExtModel (liftModalAxioms (.fwd ()) ℬ) unitN := by
    rintro _ ⟨b, _, rfl⟩; cases b <;> [exact fun _ => ⟨(), trivial⟩; exact fun _ _ _ => trivial]
  rcases exists_monoPrimeTheory_of_not_entails (Γ := (∅ : Set (ModalFormula P))) (A := .bot)
      (fun h => (forces_bot unitN ()).mp
        (ikmThm_sound hN ((ikModalEntails_empty.mp h).toIKmThm (.fwd ())) ())) with ⟨u, _, _⟩
  exact ⟨u⟩
private def monoCanonRel (w u : MonoPrimeTheory P ℬ) : Prop :=
  (∀ B, B.box ∈ w.carrier → B ∈ u.carrier) ∧ (∀ B, B ∈ u.carrier → B.dia ∈ w.carrier)
private theorem MonoPrimeTheory.top_mem (w : MonoPrimeTheory P ℬ) :
    ModalFormula.top ∈ w.carrier := w.closed .top (.thm (IKModalThm.imp_refl .bot))
private theorem MonoPrimeTheory.mp_mem (w : MonoPrimeTheory P ℬ) (hA : A ∈ w.carrier)
    (hAB : A.imp B ∈ w.carrier) : B ∈ w.carrier := w.closed B (.mp (.hyp hA) (.hyp hAB))
private theorem MonoPrimeTheory.mp_thm (w : MonoPrimeTheory P ℬ) (hA : A ∈ w.carrier)
    (himp : IKModalThm ℬ (A.imp B)) : B ∈ w.carrier := w.closed B (.imp_trans_thm (.hyp hA) himp)
private theorem MonoPrimeTheory.and_mem (w : MonoPrimeTheory P ℬ) (hA : A ∈ w.carrier)
    (hB : B ∈ w.carrier) : A.and B ∈ w.carrier := w.mp_mem hB (w.mp_thm hA (.andIntro A B))
private theorem MonoPrimeTheory.box_of_entails (w : MonoPrimeTheory P ℬ)
    (h : IKModalEntails ℬ {B | B.box ∈ w.carrier} A) : A.box ∈ w.carrier := by
  induction h with
  | hyp hm => exact hm | thm ht => exact w.closed _ (.thm (.nec ht))
  | mp _ _ ih₁ ih₂ => exact w.mp_mem ih₁ (w.mp_thm ih₂ (.axA1 _ _))
private theorem exists_monoPrimeTheory_avoid_not_dia (w : MonoPrimeTheory P ℬ)
    (hdisj : ∀ C, IKModalEntails ℬ Γ C → C.dia ∈ w.carrier) :
    ∃ u : MonoPrimeTheory P ℬ, Γ ⊆ u.carrier ∧ ∀ C ∈ u.carrier, C.dia ∈ w.carrier := by
  rcases exists_monoPrimeTheory_extension (Δ := {C | C.dia ∉ w.carrier})
      ⟨.bot, fun hdia => w.bot_not_mem (w.mp_thm hdia .axA3)⟩
      (fun C₁ hC₁ C₂ hC₂ hdia => (w.prime _ _ (w.mp_thm hdia (.axA4 C₁ C₂))).elim hC₁ hC₂)
      (fun C hC hder => hC (hdisj C hder)) with ⟨u, hΓu, hdisj'⟩
  exact ⟨u, hΓu, fun C hCu => by_contra fun hnot => hdisj' C hnot hCu⟩
private theorem exists_monoCanonRel_upward (w v' : MonoPrimeTheory P ℬ)
    (hbox_v' : ∀ X, X.box ∈ w.carrier → X ∈ v'.carrier) :
    ∃ w' : MonoPrimeTheory P ℬ, w ≤ w' ∧ monoCanonRel w' v' := by
  let Γ₁ : Set (ModalFormula P) := w.carrier ∪ {E | ∃ D ∈ v'.carrier, E = D.dia}
  let Δ₁ : Set (ModalFormula P) := {E | ∃ B ∉ v'.carrier, IKModalThm ℬ (E.imp B.box)}
  have hwit : ∀ {F}, IKModalEntails ℬ Γ₁ F → ∃ D ∈ v'.carrier, D.dia.imp F ∈ w.carrier := by
    intro F hF; induction hF with
    | hyp hm => rcases hm with hw | ⟨D, hD, rfl⟩
                exacts [⟨.top, v'.top_mem, w.mp_thm hw (.axK _ _)⟩,
                  ⟨D, hD, w.closed _ (.thm (IKModalThm.imp_refl D.dia))⟩]
    | thm ht => exact ⟨.top, v'.top_mem, w.closed _ (.thm (.mp ht (.axK _ _)))⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨D₁, hD₁, h₁⟩; rcases ih₂ with ⟨D₂, hD₂, h₂⟩
      exact ⟨D₁.and D₂, v'.and_mem hD₁ hD₂, w.mp_mem
        (w.mp_thm h₁ (IKModalThm.imp_pre (IKModalThm.dia_mono (.andElimL D₁ D₂))))
        (w.mp_thm (w.mp_thm h₂ (IKModalThm.imp_pre (IKModalThm.dia_mono (.andElimR D₁ D₂))))
          (.axS _ _ _))⟩
  rcases exists_monoPrimeTheory_extension (Δ := Δ₁)
      ⟨ModalFormula.bot.box, .bot, v'.bot_not_mem, IKModalThm.imp_refl _⟩
      (fun E₁ ⟨B₁, hB₁, h₁⟩ E₂ ⟨B₂, hB₂, h₂⟩ => ⟨B₁.or B₂,
        fun hor => (v'.prime B₁ B₂ hor).elim hB₁ hB₂,
        IKModalThm.or_imp (IKModalThm.imp_trans h₁ (IKModalThm.box_mono (.orIntroL B₁ B₂)))
          (IKModalThm.imp_trans h₂ (IKModalThm.box_mono (.orIntroR B₁ B₂)))⟩)
      (fun E ⟨B, hBv', hEB⟩ hder => by
        rcases hwit hder with ⟨D, hDv', hDE⟩
        exact hBv' (v'.mp_mem hDv' (hbox_v' _ (w.mp_thm
          (w.mp_thm hDE (IKModalThm.imp_post hEB)) (.axA5 D B))))) with ⟨w', hΓ₁w', hdisj₁'⟩
  exact ⟨w', fun C hC => hΓ₁w' (Or.inl hC),
    ⟨fun B hBw' => by_contra fun hBnot => hdisj₁' B.box ⟨B, hBnot, IKModalThm.imp_refl _⟩ hBw',
     fun D hDv' => hΓ₁w' (Or.inr ⟨D, hDv', rfl⟩)⟩⟩
private theorem monoCanon_f2 (w w' v : MonoPrimeTheory P ℬ) (hww' : w ≤ w')
    (hrel : monoCanonRel w v) : ∃ v', monoCanonRel w' v' ∧ v ≤ v' := by
  have hwit : ∀ {C}, IKModalEntails ℬ (v.carrier ∪ {B | B.box ∈ w'.carrier}) C →
      ∃ D ∈ v.carrier, (D.imp C).box ∈ w'.carrier := by
    intro C hC; induction hC with
    | hyp hm => rcases hm with hCv | hCw'
                exacts [⟨_, hCv, w'.closed _ (.thm (.nec (IKModalThm.imp_refl _)))⟩,
                  ⟨.top, v.top_mem, w'.mp_thm hCw' (IKModalThm.box_mono (.axK _ .top))⟩]
    | thm ht => exact ⟨.top, v.top_mem, w'.closed _ (.thm (.nec (.mp ht (.axK _ .top))))⟩
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨D₁, hD₁, h₁⟩; rcases ih₂ with ⟨D₂, hD₂, h₂⟩
      exact ⟨D₁.and D₂, v.and_mem hD₁ hD₂, w'.mp_mem
        (w'.mp_thm h₁ (IKModalThm.box_mono (IKModalThm.imp_pre (.andElimL D₁ D₂))))
        (w'.mp_thm (w'.mp_thm (w'.mp_thm h₂ (IKModalThm.box_mono
          (IKModalThm.imp_pre (.andElimR D₁ D₂)))) (IKModalThm.box_mono (.axS _ _ _)))
          (.axA1 _ _))⟩
  rcases exists_monoPrimeTheory_avoid_not_dia w' (Γ := v.carrier ∪ {B | B.box ∈ w'.carrier})
      (fun C hder => by rcases hwit hder with ⟨D, hDv, hDC⟩
                        exact w'.mp_mem (hww' (hrel.2 D hDv)) (w'.mp_thm hDC (.axA2 D C))) with
      ⟨v', hΓv', hdia'⟩
  exact ⟨v', ⟨fun B hB => hΓv' (Or.inr hB), hdia'⟩, fun B hB => hΓv' (Or.inl hB)⟩
private noncomputable def monoCanonBiRelModel {α : Type v} (x : ModalChar α) (P : Type u)
    (ℬ : Set ModalAxiomSchema) : BiRelModel (MonoPrimeTheory P ℬ) P α where
  nonempty := inferInstance
  rel z w u := by
    classical
    exact if z = x then monoCanonRel w u else if z = x.conv then monoCanonRel u w else True
  val w := {p | ModalFormula.atom p ∈ w.carrier}
  f1 z w v v' hr hvv' := by
    classical
    by_cases hzx : z = x <;> simp only [hzx, ↓reduceIte] at hr ⊢
    · exact exists_monoCanonRel_upward w v' fun X hX => hvv' (hr.1 X hX)
    · by_cases hzc : z = x.conv <;> simp only [hzc, ↓reduceIte] at hr ⊢
      exacts [(monoCanon_f2 v v' w hvv' hr).imp fun _ => And.symm, ⟨w, le_rfl, trivial⟩]
  f2 z w w' v hww' hr := by
    classical
    by_cases hzx : z = x <;> simp only [hzx, ↓reduceIte] at hr ⊢
    · exact monoCanon_f2 w w' v hww' hr
    · by_cases hzc : z = x.conv <;> simp only [hzc, ↓reduceIte] at hr ⊢
      exacts [(exists_monoCanonRel_upward v w' fun X hX => hww' (hr.1 X hX)).imp fun _ => And.symm,
        ⟨v, trivial, le_rfl⟩]
  f3 z w u := by
    classical
    by_cases hzx : z = x
    · subst z; simp [ModalChar.conv_ne_self x]
    · by_cases hzc : z = x.conv
      · subst z; simp [ModalChar.conv_ne_self x, ModalChar.conv_conv]
      · simp [hzx, hzc,
          show z.conv ≠ x from fun e => hzc (by simpa using congrArg ModalChar.conv e),
          show z.conv ≠ x.conv from fun e => hzx (by simpa using congrArg ModalChar.conv e)]
  val_mono _ _ hwu _ hp := hwu hp
@[simp] private theorem monoCanonBiRelModel_rel_self {α : Type v} (x : ModalChar α)
    (w u : MonoPrimeTheory P ℬ) :
    (monoCanonBiRelModel x P ℬ).rel x w u ↔ monoCanonRel w u := by
  classical simp [monoCanonBiRelModel]
private theorem forces_monoCanonBiRelModel_iff {α : Type v} (x : ModalChar α)
    (w : MonoPrimeTheory P ℬ) (A : ModalFormula P) :
    Forces (monoCanonBiRelModel x P ℬ) w (A.toFormula x) ↔ A ∈ w.carrier := by
  induction A generalizing w with
  | atom _ => simp [monoCanonBiRelModel] | bot => simp [w.bot_not_mem]
  | or A B ihA ihB =>
    simp only [ModalFormula.toFormula, forces_or, ihA, ihB]
    exact ⟨fun h => h.elim (w.mp_thm · (.orIntroL A B)) (w.mp_thm · (.orIntroR A B)), w.prime A B⟩
  | and A B ihA ihB =>
    simp only [ModalFormula.toFormula, forces_and, ihA, ihB]
    exact ⟨fun ⟨hA, hB⟩ => w.and_mem hA hB,
      fun hAB => ⟨w.mp_thm hAB (.andElimL A B), w.mp_thm hAB (.andElimR A B)⟩⟩
  | imp A B ihA ihB =>
    simp only [ModalFormula.toFormula, forces_imp, ihA, ihB]
    refine ⟨fun h => by_contra fun hnot => ?_, fun hAB w' hww' hAw' => w'.mp_mem hAw' (hww' hAB)⟩
    rcases exists_monoPrimeTheory_of_not_entails (fun hder =>
        hnot (w.closed (A.imp B) (ikModalEntails_insert_iff.mp hder))) with ⟨w', hsub, hBw'⟩
    exact hBw' (h w' (fun C hC => hsub (Set.mem_insert_of_mem A hC)) (hsub (Set.mem_insert A _)))
  | dia A ih =>
    simp only [ModalFormula.toFormula, forces_dia, monoCanonBiRelModel_rel_self, ih]
    refine ⟨fun ⟨v, hr, hAv⟩ => hr.2 A hAv, fun hdiaA => ?_⟩
    rcases exists_monoPrimeTheory_avoid_not_dia w (Γ := insert A {B | B.box ∈ w.carrier})
        (fun C hd => w.mp_mem hdiaA (w.mp_thm
          (w.box_of_entails (ikModalEntails_insert_iff.mp hd)) (.axA2 A C))) with ⟨v, hΓv, hdia'⟩
    exact ⟨v, ⟨fun B hB => hΓv (Set.mem_insert_of_mem A hB), hdia'⟩, hΓv (Set.mem_insert A _)⟩
  | box A ih =>
    simp only [ModalFormula.toFormula, forces_box, monoCanonBiRelModel_rel_self, ih]
    refine ⟨fun h => by_contra fun hnot => ?_, fun hbox w' v' hww' hr => hr.1 A (hww' hbox)⟩
    rcases exists_monoPrimeTheory_of_not_entails (Γ := {X | X.box ∈ w.carrier})
        (fun hd => hnot (w.box_of_entails hd)) with ⟨v', hbox_v', hAv'⟩
    rcases exists_monoCanonRel_upward w v' hbox_v' with ⟨w', hww', hrel⟩
    exact hAv' (h w' v' hww' hrel)
private theorem monoCanon_relStr_prop {α : Type v} (x : ModalChar α) (n : ℕ)
    {w u : MonoPrimeTheory P ℬ} (hr : (monoCanonBiRelModel x P ℬ).relStr (List.replicate n x) w u) :
    (∀ B, B.boxIter n ∈ w.carrier → B ∈ u.carrier) ∧
    (∀ B, B ∈ u.carrier → B.diaIter n ∈ w.carrier) := by
  induction n generalizing w u with
  | zero => rw [List.replicate_zero, BiRelModel.relStr_nil] at hr; subst hr; simp
  | succ n ih =>
    rw [List.replicate_succ, BiRelModel.relStr_cons] at hr; rcases hr with ⟨v, hwv, hvu⟩
    rw [monoCanonBiRelModel_rel_self] at hwv; rcases ih hvu with ⟨ihBox, ihDia⟩
    exact ⟨fun B hB => ihBox B (hwv.1 (B.boxIter n) hB),
      fun B hB => hwv.2 (B.diaIter n) (ihDia B hB)⟩
private theorem monoCanonBiRelModel_isExtModel {α : Type v} (x : ModalChar α) :
    IsExtModel (liftModalAxioms x ℬ) (monoCanonBiRelModel x P ℬ) := by
  rintro _ ⟨b, hb, rfl⟩; cases b with
  | ser =>
    intro w; rcases exists_monoPrimeTheory_avoid_not_dia w (Γ := {B | B.box ∈ w.carrier})
        (fun C hd => w.mp_thm (w.box_of_entails hd) (.axExt hb C)) with ⟨u, hΓu, hdia'⟩
    exact ⟨u, (monoCanonBiRelModel_rel_self x w u).mpr ⟨hΓu, hdia'⟩⟩
  | hsl n k =>
    intro w u hrelS
    rcases ((monoCanonBiRelModel x P ℬ).relStr_append _ _ w u).mp hrelS with ⟨z, h₁, h₂⟩
    have hzw : (monoCanonBiRelModel x P ℬ).relStr (List.replicate n x) z w := by
      simpa [strConv_replicate] using ((monoCanonBiRelModel x P ℬ).relStr_f3 _ w z).mp h₁
    rcases monoCanon_relStr_prop x n hzw with ⟨hBoxN, hDiaN⟩
    rcases monoCanon_relStr_prop x k h₂ with ⟨hBoxK, hDiaK⟩
    exact (monoCanonBiRelModel_rel_self x w u).mpr
      ⟨fun B hBw => hBoxK B (z.mp_thm (hDiaN B.box hBw) (.mp (.axExt hb B) (.andElimL _ _))),
       fun B hBu => hBoxN B.dia (z.mp_thm (hDiaK B hBu) (.mp (.axExt hb B) (.andElimR _ _)))⟩
end MonoCanonical

/-- Semantic conservativity criterion: if `(D_x ∈ 𝒜 → D ∈ ℬ)`, `D_{x̄} ∉ 𝒜`, and
`charLang 𝒜 x ⊆ charLang (liftModalAxioms x ℬ) x`, then `IKmThm 𝒜 (A.toFormula x) → IKModalThm ℬ A`.
-/
theorem ikModalThm_of_ikmThm_of_charLang_subset {P : Type u} {α : Type v} (x : ModalChar α)
    {ℬ : Set ModalAxiomSchema} {𝒜 : Set (AxiomSchema α)}
    (hser : AxiomSchema.ser x ∈ 𝒜 → ModalAxiomSchema.ser ∈ ℬ) (hnser : AxiomSchema.ser x.conv ∉ 𝒜)
    (hlang : charLang 𝒜 x ⊆ charLang (liftModalAxioms x ℬ) x) {A : ModalFormula P}
    (h : IKmThm 𝒜 (A.toFormula x)) : IKModalThm ℬ A := by
  classical
  by_contra hnot
  rcases exists_monoPrimeTheory_of_not_entails (Γ := (∅ : Set (ModalFormula P)))
      (fun hd => hnot (ikModalEntails_empty.mp hd)) with ⟨w₀, _, hAw₀⟩
  let N := monoCanonBiRelModel x P ℬ
  have hN₀ : IsExtModel (liftModalAxioms x ℬ) N := monoCanonBiRelModel_isExtModel x
  have hN : IsExtModel 𝒜 N := fun ax hax => by
    cases ax with
    | ser z =>
      by_cases hzx : z = x
      · subst z; exact hN₀ (.ser x) ⟨.ser, hser hax, rfl⟩
      · by_cases hzc : z = x.conv
        · exact False.elim (hnser (hzc ▸ hax))
        · intro w; exact ⟨w, by simp [N, monoCanonBiRelModel, hzx, hzc]⟩
    | ipa s z =>
      by_cases hzx : z = x
      · subst z
        have hg : (x, s) ∈ grammar 𝒜 := mem_grammar_iff.mpr (Or.inl hax)
        have hs := hlang (mem_charLang_iff.mpr (.single (.of_rule hg)))
        intro w u hr; simpa using relStr_of_grammarDerives hN₀ (mem_charLang_iff.mp hs) hr
      · by_cases hzc : z = x.conv
        · subst z
          have hg : (x, strConv s) ∈ grammar 𝒜 := mem_grammar_iff.mpr (Or.inr (by simpa using hax))
          have hs := hlang (mem_charLang_iff.mpr (.single (.of_rule hg)))
          intro w u hr
          have huw := relStr_of_grammarDerives hN₀ (mem_charLang_iff.mp hs)
            ((N.relStr_f3 s w u).mp hr)
          exact (N.f3 x u w).mp (by simpa using huw)
        · intro _ _ _; simp [N, monoCanonBiRelModel, hzx, hzc]
  exact hAw₀ ((forces_monoCanonBiRelModel_iff x w₀ A).mp (ikmThm_sound hN h w₀))

/-- $A \in \mathsf{IK}(\mathcal{B})$ iff
$A.\text{toFormula}\;x \in \mathsf{IK_m}(\Sigma, \text{liftModalAxioms}\;x\;\mathcal{B})$. -/
theorem ikModalThm_iff_ikmThm_liftModalAxioms {P : Type u} {α : Type v} (x : ModalChar α)
    (ℬ : Set ModalAxiomSchema) (A : ModalFormula P) :
    IKModalThm ℬ A ↔ IKmThm (liftModalAxioms x ℬ) (A.toFormula x) :=
  ⟨fun h => h.toIKmThm x, ikModalThm_of_ikmThm_of_charLang_subset x
    (fun h => by
      rcases mem_liftModalAxioms_iff.mp h with ⟨b, hb, e⟩; cases b <;> [exact hb; cases e])
    (fun h => by
      rcases mem_liftModalAxioms_iff.mp h with ⟨b, _, e⟩; cases b
      · injection e with e; exact ModalChar.conv_ne_self x e.symm
      · cases e) Set.Subset.rfl⟩

section PruneNonX
variable {P α : Type*}
private noncomputable def pruneAux (x : ModalChar α) : ℕ → LHSSeq P α →+ LHSSeq P α
  | 0 => 0 | k + 1 => LHSSeq.fold LHSSeq.inp fun y s => by
      classical exact if y = x then .nest x (pruneAux x k s) else 0
private theorem exists_pruneAux_stable (x : ModalChar α) (Δ : LHSSeq P α) :
    ∃ K, ∀ k ≥ K, pruneAux x k Δ = pruneAux x K Δ :=
  LHSSeq.induction_on (motive := fun d => ∃ K, ∀ k ≥ K, pruneAux x k d = pruneAux x K d) Δ
    ⟨0, fun _ _ => by simp⟩
    (fun _ => ⟨1, fun _ hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 1 m]; simp [pruneAux]⟩)
    (fun _ _ ⟨K, hK⟩ => ⟨K + 1, fun _ hk => by
      classical obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show K + 1 + m = (K + m) + 1 by omega]
      simp only [pruneAux, LHSSeq.fold_nest, hK (K + m) (Nat.le_add_right K m)]⟩)
    fun _ _ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ => ⟨max K₁ K₂, fun k hk => by
      simp only [map_add, h₁ k (le_of_max_le_left hk), h₁ _ (le_max_left _ _),
        h₂ k (le_of_max_le_right hk), h₂ _ (le_max_right _ _)]⟩
private noncomputable def pruneIdx (x : ModalChar α) (Δ : LHSSeq P α) : ℕ := by
  classical exact Nat.find (exists_pruneAux_stable x Δ)
private theorem pruneAux_eq_of_ge (x : ModalChar α) (Δ : LHSSeq P α) {k : ℕ}
    (hk : pruneIdx x Δ ≤ k) : pruneAux x k Δ = pruneAux x (pruneIdx x Δ) Δ := by
  classical exact Nat.find_spec (exists_pruneAux_stable x Δ) k hk
/-- Projection of an LHS-sequent retaining input formulas and deleting non-$x$ nestings. -/
noncomputable def LHSSeq.pruneNonX (x : ModalChar α) : LHSSeq P α →+ LHSSeq P α where
  toFun Δ := pruneAux x (pruneIdx x Δ) Δ
  map_zero' := (pruneAux_eq_of_ge x 0 le_rfl).symm.trans (map_zero _)
  map_add' d₁ d₂ := by
    rw [← pruneAux_eq_of_ge x (d₁ + d₂) (le_max_left _ (max (pruneIdx x d₁) (pruneIdx x d₂))),
      map_add, pruneAux_eq_of_ge x d₁ (le_trans (le_max_left _ _) (le_max_right _ _)),
      pruneAux_eq_of_ge x d₂ (le_trans (le_max_right _ _) (le_max_right _ _))]
@[simp] theorem LHSSeq.pruneNonX_inp (x : ModalChar α) (A : Formula P α) :
    LHSSeq.pruneNonX x (.inp A) = .inp A := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_max_left 1 (pruneIdx x (.inp A)))
  exact (pruneAux_eq_of_ge x (.inp A) (le_max_right _ _)).symm.trans
    (by rw [hm, add_comm 1 m]; simp [pruneAux])
private theorem pruneNonX_nest_ite (x y : ModalChar α) (sub : LHSSeq P α) :
    LHSSeq.pruneNonX x (.nest y sub) =
      (by classical exact if y = x then .nest x (LHSSeq.pruneNonX x sub) else 0) := by
  classical
  have hsub := pruneAux_eq_of_ge x sub (le_max_left _ (pruneIdx x (.nest y sub)))
  exact (pruneAux_eq_of_ge x (.nest y sub)
    (le_trans (le_max_right _ _) (Nat.le_succ _))).symm.trans
    (by simp only [pruneAux, LHSSeq.fold_nest]; rw [hsub]; rfl)
@[simp] theorem LHSSeq.pruneNonX_nest_self (x : ModalChar α) (sub : LHSSeq P α) :
    LHSSeq.pruneNonX x (.nest x sub) = .nest x (LHSSeq.pruneNonX x sub) := by
  classical simpa using pruneNonX_nest_ite x x sub
/-- Nestings labeled by $y \neq x$ vanish under `LHSSeq.pruneNonX x`. -/
theorem LHSSeq.pruneNonX_nest_ne {x y : ModalChar α} (hy : y ≠ x) (sub : LHSSeq P α) :
    LHSSeq.pruneNonX x (.nest y sub) = 0 := by classical simpa [hy] using pruneNonX_nest_ite x y sub
/-- Projection of a full nested sequent deleting off-spine non-$x$ LHS nestings. -/
@[expose, simp] noncomputable def FullSeq.pruneNonX (x : ModalChar α) : FullSeq P α → FullSeq P α
  | .here Δ A => .here (LHSSeq.pruneNonX x Δ) A
  | .step Δ y S => .step (LHSSeq.pruneNonX x Δ) y (S.pruneNonX x)
/-- `FullSeq.pruneNonX` acts as the identity on formula sequents `FullSeq.ofFormula A`. -/
theorem FullSeq.pruneNonX_ofFormula (x : ModalChar α) (A : Formula P α) :
    (FullSeq.ofFormula A).pruneNonX x = .ofFormula A :=
  congrArg (FullSeq.here · A) (map_zero _)
/-- Predicate asserting every spine nesting step of a `FullSeq` has character `x`. -/
@[expose, simp] def FullSeq.AllStepsEq (x : ModalChar α) : FullSeq P α → Prop
  | .here _ _ => True | .step _ y S => y = x ∧ S.AllStepsEq x
/-- The unique output formula $A^\circ$ of a full nested sequent. -/
@[expose, simp] def FullSeq.outForm : FullSeq P α → Formula P α
  | .here _ A => A | .step _ _ S => S.outForm
end PruneNonX

/-- Height-indexed derivability in $\mathsf{NIK}(\mathcal{B})$ (encoded at character $x$). -/
inductive NIKDerivAt {P α : Type*} (ℬ : Set ModalAxiomSchema) (x : ModalChar α) :
    ℕ → FullSeq P α → Prop
  | id (C : OutputCtx P α) (p : P) : NIKDerivAt ℬ x 0 (C.fillOut (.inp (.atom p)) (.atom p))
  | botIn (C : InputCtx P α) : NIKDerivAt ℬ x 0 (C.fill (.inp .bot))
  | andIn {h} (C : InputCtx P α) {A B} :
      NIKDerivAt ℬ x h (C.fill (.inp A + .inp B)) → NIKDerivAt ℬ x (h + 1) (C.fill (.inp (A.and B)))
  | orOut₁ {h} (C : OutputCtx P α) {A₁} (A₂ : Formula P α) :
      NIKDerivAt ℬ x h (C.fillOut 0 A₁) → NIKDerivAt ℬ x (h + 1) (C.fillOut 0 (A₁.or A₂))
  | orOut₂ {h} (C : OutputCtx P α) (A₁ : Formula P α) {A₂} :
      NIKDerivAt ℬ x h (C.fillOut 0 A₂) → NIKDerivAt ℬ x (h + 1) (C.fillOut 0 (A₁.or A₂))
  | orIn {h₁ h₂} (C : InputCtx P α) {A B} : NIKDerivAt ℬ x h₁ (C.fill (.inp A)) →
      NIKDerivAt ℬ x h₂ (C.fill (.inp B)) → NIKDerivAt ℬ x (max h₁ h₂ + 1) (C.fill (.inp (A.or B)))
  | diaIn {h} (C : InputCtx P α) {A} : NIKDerivAt ℬ x h (C.fill (.nest x (.inp A))) →
      NIKDerivAt ℬ x (h + 1) (C.fill (.inp (A.dia x)))
  | impOut {h} (C : OutputCtx P α) {A B} :
      NIKDerivAt ℬ x h (C.fillOut (.inp A) B) → NIKDerivAt ℬ x (h + 1) (C.fillOut 0 (A.imp B))
  | serD {h} (C : InputCtx P α) : ModalAxiomSchema.ser ∈ ℬ →
      NIKDerivAt ℬ x h (C.fill (.nest x 0)) → NIKDerivAt ℬ x (h + 1) (C.fill 0)
  | impIn {h₁ h₂} (C : InputCtx P α) {A B} :
      NIKDerivAt ℬ x h₁ (C.prune.fillOut (.inp (A.imp B)) A) →
      NIKDerivAt ℬ x h₂ (C.fill (.inp B)) → NIKDerivAt ℬ x (max h₁ h₂ + 1) (C.fill (.inp (A.imp B)))
  | boxOut {h} (C : OutputCtx P α) {A} : NIKDerivAt ℬ x h (C.fillFull (.step 0 x (.here 0 A))) →
      NIKDerivAt ℬ x (h + 1) (C.fillOut 0 (A.box x))
  | andOut {h₁ h₂} (C : OutputCtx P α) {A B} : NIKDerivAt ℬ x h₁ (C.fillOut 0 A) →
      NIKDerivAt ℬ x h₂ (C.fillOut 0 B) → NIKDerivAt ℬ x (max h₁ h₂ + 1) (C.fillOut 0 (A.and B))
  | propDia {h r w u : ℕ} {Δ S S'} {G : NestedPropGraph ℕ P α} {A} :
      PlaceOutAt (A.dia x) r w Δ S G → PlaceOutAt A r u Δ S' G →
      HasPropPathInGraph (liftModalAxioms x ℬ) ⟨G.verts, G.edges⟩ x w u →
      NIKDerivAt ℬ x h S' → NIKDerivAt ℬ x (h + 1) S
  | propBox {h r w u : ℕ} {S S'} {G : NestedPropGraph ℕ P α} {A} :
      AddInpAt A r u S S' G → (w, .inp (A.box x)) ∈ G.formAssign →
      HasPropPathInGraph (liftModalAxioms x ℬ) ⟨G.verts, G.edges⟩ x w u →
      NIKDerivAt ℬ x h S' → NIKDerivAt ℬ x (h + 1) S
/-- Bounded-height derivability in $\mathsf{NIK}(\mathcal{B})$. -/
@[expose] def NIKDerivLe {P α : Type*} (ℬ : Set ModalAxiomSchema) (x : ModalChar α) (h : ℕ)
    (S : FullSeq P α) : Prop := ∃ h' ≤ h, NIKDerivAt ℬ x h' S
/-- Derivability of a full nested sequent in $\mathsf{NIK}(\mathcal{B})$. -/
@[expose] def NIKDeriv {P α : Type*} (ℬ : Set ModalAxiomSchema) (x : ModalChar α)
    (S : FullSeq P α) : Prop := ∃ h, NIKDerivAt ℬ x h S
/-- Formula derivability in $\mathsf{NIK}(\mathcal{B})$ via `FullSeq.ofFormula`. -/
@[expose] def NIKFormulaDeriv {P α : Type*} (ℬ : Set ModalAxiomSchema) (x : ModalChar α)
    (F : Formula P α) : Prop := NIKDeriv ℬ x (.ofFormula F)
@[simp] theorem nikDerivLe_iff {P α : Type*} {ℬ : Set ModalAxiomSchema} {x : ModalChar α}
    {h : ℕ} {S : FullSeq P α} : NIKDerivLe ℬ x h S ↔ ∃ h' ≤ h, NIKDerivAt ℬ x h' S := by rfl
@[simp] theorem nikDeriv_iff {P α : Type*} {ℬ : Set ModalAxiomSchema} {x : ModalChar α}
    {S : FullSeq P α} : NIKDeriv ℬ x S ↔ ∃ h, NIKDerivAt ℬ x h S := by rfl
@[simp] theorem nikFormulaDeriv_iff {P α : Type*} {ℬ : Set ModalAxiomSchema} {x : ModalChar α}
    {F : Formula P α} : NIKFormulaDeriv ℬ x F ↔ NIKDeriv ℬ x (.ofFormula F) := by rfl
/-- Every derivation in $\mathsf{NIK}(\mathcal{B})$ lifts to `liftModalAxioms x ℬ`. -/
theorem NIKDerivAt.toNCalcDerivAt {P α : Type*} {ℬ : Set ModalAxiomSchema} {x : ModalChar α}
    {h : ℕ} {S : FullSeq P α} (hd : NIKDerivAt ℬ x h S) :
    NCalcDerivAt (liftModalAxioms x ℬ) h S := by
  induction hd with
  | id C p => exact .id C p | botIn C => exact .botIn C | andIn C _ ih => exact .andIn C ih
  | orOut₁ C A₂ _ ih => exact .orOut₁ C A₂ ih | orOut₂ C A₁ _ ih => exact .orOut₂ C A₁ ih
  | orIn C _ _ i₁ i₂ => exact .orIn C i₁ i₂ | diaIn C _ ih => exact .diaIn C ih
  | impOut C _ ih => exact .impOut C ih | serD C hs _ ih => exact .serD C ⟨.ser, hs, by simp⟩ ih
  | impIn C _ _ i₁ i₂ => exact .impIn C i₁ i₂ | boxOut C _ ih => exact .boxOut C ih
  | andOut C _ _ i₁ i₂ => exact .andOut C i₁ i₂
  | propDia p₁ p₂ hp _ ih => exact .propDia p₁ p₂ hp ih
  | propBox ha hm hp _ ih => exact .propBox ha hm hp ih

end Papers.arxiv_2210_17139
