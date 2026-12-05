module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04607.Defs

/-!
# Abstract Logics and Interpolation Properties for Intuitionistic Modal Languages

Abstract logics over `IntModalFormula P`, intuitionistic tautologies (`IsIntTautology`), Lyndon,
Craig, uniform, and uniform Lyndon interpolation (`HasLIP`, `HasCIP`, `HasUIP`, `HasULIP`), and
Theorem 2.5 showing that uniform Lyndon interpolation implies both Lyndon interpolation and
uniform interpolation.

## Main declarations

- `Papers.arxiv_2208_04607.IntModalFormula.IsIntTautology`: modal substitution instances of
  intuitionistic propositional theorems.
- `Papers.arxiv_2208_04607.IntModalFormula.IsLogic`: abstract logic closure conditions.
- `Papers.arxiv_2208_04607.IntModalFormula.HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`:
  interpolation properties.
- `Papers.arxiv_2208_04607.IntModalFormula.IsLogic.hasLIP_and_hasUIP_of_hasULIP`: Theorem 2.5.

## Source correspondence

- `aiml22.tex` (`\label{Logic}`, lines 189–234):
  `IsLogic`, `HasLIP`, `HasCIP`, `HasULIP`, `HasUIP`, `IsLogic.hasUIP_of_hasULIP`,
  `IsLogic.hasLIP_of_hasULIP`, `IsLogic.hasLIP_and_hasUIP_of_hasULIP`, `HasLIP.hasCIP`, and
  `HasUIP.hasCIP`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u v

namespace IntModalFormula

section Interpolation
variable {P : Type u}

/-- Modal substitution instances of intuitionistic propositional theorems (`⊢_IPC`). -/
def IsIntTautology (φ : IntModalFormula P) : Prop :=
  ∃ φ₀ : IntFormula (IntModalFormula P), IntProvable ∅ φ₀ ∧ evalIntFormula φ₀ = φ

lemma isIntTautology_def (φ : IntModalFormula P) :
    IsIntTautology φ =
      ∃ φ₀ : IntFormula (IntModalFormula P), IntProvable ∅ φ₀ ∧ evalIntFormula φ₀ = φ := by rfl

lemma isIntTautology_iff {φ : IntModalFormula P} :
    IsIntTautology φ ↔
      ∃ φ₀ : IntFormula (IntModalFormula P), IntProvable ∅ φ₀ ∧ evalIntFormula φ₀ = φ := by rfl

theorem isIntTautology_iff_exists_bind {φ : IntModalFormula P} :
    IsIntTautology φ ↔
      ∃ (Q : Type u) (ψ₀ : IntFormula Q) (σ : Q → IntModalFormula P),
        IntProvable ∅ ψ₀ ∧ φ = (ofIntFormula ψ₀).bind σ := by
  refine ⟨fun ⟨φ₀, hprov, heval⟩ ↦ ⟨IntModalFormula P, φ₀, id, hprov, ?_⟩,
    fun ⟨Q, ψ₀, σ, hprov, hφ⟩ ↦ ⟨ψ₀.map σ, ?_, ?_⟩⟩
  · rw [← evalIntFormula_map, IntFormula.map_id, heval]
  · simpa using hprov.map σ
  · rw [evalIntFormula_map, hφ]

theorem IsIntTautology.bind {Q : Type v} {φ : IntModalFormula P} (h : IsIntTautology φ)
    (σ : P → IntModalFormula Q) : IsIntTautology (φ.bind σ) := by
  rcases h with ⟨φ₀, hprov, rfl⟩
  refine ⟨φ₀.map (fun χ ↦ χ.bind σ), ?_, (bind_evalIntFormula φ₀ σ).symm⟩
  simpa using hprov.map (fun χ ↦ χ.bind σ)

theorem isIntTautology_of_intProvable (φ₀ : IntFormula (IntModalFormula P))
    (h : IntProvable ∅ φ₀) : IsIntTautology (evalIntFormula φ₀) := ⟨φ₀, h, rfl⟩

private def intToModalSkeleton : IntModalFormula P → IntFormula (IntModalFormula P)
  | .var p => .var (.var p)
  | .bot => .bot
  | .and φ ψ => (intToModalSkeleton φ).and (intToModalSkeleton ψ)
  | .or φ ψ => (intToModalSkeleton φ).or (intToModalSkeleton ψ)
  | .imp φ ψ => (intToModalSkeleton φ).imp (intToModalSkeleton ψ)
  | .box φ => .var (.box φ)

private lemma evalIntFormula_intToModalSkeleton (φ : IntModalFormula P) :
    evalIntFormula (intToModalSkeleton φ) = φ := by
  induction φ with
  | var _ | bot | box _ => simp [intToModalSkeleton]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [intToModalSkeleton, ih₁, ih₂]

private def evalModalHeyting {H : Type*} [HeytingAlgebra H]
    (v : P → H) (mbox : IntModalFormula P → H) : IntModalFormula P → H
  | .var p => v p
  | .bot => ⊥
  | .and φ ψ => evalModalHeyting v mbox φ ⊓ evalModalHeyting v mbox ψ
  | .or φ ψ => evalModalHeyting v mbox φ ⊔ evalModalHeyting v mbox ψ
  | .imp φ ψ => evalModalHeyting v mbox φ ⇨ evalModalHeyting v mbox ψ
  | .box φ => mbox φ

private lemma eval_evalModalHeyting {H : Type*} [HeytingAlgebra H]
    (v : P → H) (mbox : IntModalFormula P → H) (ξ : IntFormula (IntModalFormula P)) :
    ξ.eval (evalModalHeyting v mbox) = evalModalHeyting v mbox (evalIntFormula ξ) := by
  induction ξ <;> simp [evalModalHeyting, *]

private lemma eval_intToModalSkeleton_eq_evalModalHeyting {H : Type*} [HeytingAlgebra H]
    (w : IntModalFormula P → H) (φ : IntModalFormula P) :
    (intToModalSkeleton φ).eval w =
      evalModalHeyting (fun p ↦ w (.var p)) (fun χ ↦ w (.box χ)) φ := by
  induction φ <;> simp [intToModalSkeleton, evalModalHeyting, *]

/-- `IsIntTautology` is closed under modus ponens. -/
theorem IsIntTautology.mp {φ ψ : IntModalFormula P} (hφ : IsIntTautology φ)
    (himp : IsIntTautology (φ.imp ψ)) : IsIntTautology ψ := by
  rcases hφ with ⟨φ₀, h₁, hφ₀⟩
  rcases himp with ⟨θ₀, h₂, hθ₀⟩
  refine ⟨intToModalSkeleton ψ, ?_, evalIntFormula_intToModalSkeleton ψ⟩
  rw [IntProvable.iff_forall_eval_eq_top]
  intro H _ w _
  let v : P → H := fun p ↦ w (.var p)
  let mbox : IntModalFormula P → H := fun χ ↦ w (.box χ)
  have hev₁ := h₁.eval_eq_top (v := evalModalHeyting v mbox) (IntFormula.modelsTheory_empty _)
  have hev₂ := h₂.eval_eq_top (v := evalModalHeyting v mbox) (IntFormula.modelsTheory_empty _)
  rw [eval_evalModalHeyting, hφ₀] at hev₁
  rw [eval_evalModalHeyting, hθ₀] at hev₂
  change evalModalHeyting v mbox φ ⇨ evalModalHeyting v mbox ψ = ⊤ at hev₂
  rw [himp_eq_top_iff, hev₁, top_le_iff] at hev₂
  rw [eval_intToModalSkeleton_eq_evalModalHeyting]
  exact hev₂

/-- Abstract logic over `IntModalFormula P` (Definition 2.2). -/
def IsLogic (L : Set (IntModalFormula P)) : Prop :=
  (∀ φ : IntModalFormula P, IsIntTautology φ → φ ∈ L) ∧
    (∀ (φ : IntModalFormula P) (σ : P → IntModalFormula P), φ ∈ L → φ.bind σ ∈ L) ∧
    (∀ φ ψ : IntModalFormula P, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L)

lemma isLogic_def (L : Set (IntModalFormula P)) :
    IsLogic L = ((∀ φ : IntModalFormula P, IsIntTautology φ → φ ∈ L) ∧
      (∀ (φ : IntModalFormula P) (σ : P → IntModalFormula P), φ ∈ L → φ.bind σ ∈ L) ∧
      (∀ φ ψ : IntModalFormula P, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L)) := by rfl

lemma isLogic_iff {L : Set (IntModalFormula P)} :
    IsLogic L ↔ (∀ φ : IntModalFormula P, IsIntTautology φ → φ ∈ L) ∧
      (∀ (φ : IntModalFormula P) (σ : P → IntModalFormula P), φ ∈ L → φ.bind σ ∈ L) ∧
      (∀ φ ψ : IntModalFormula P, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) := by rfl

lemma IsLogic.intTaut_mem {L : Set (IntModalFormula P)} (hL : IsLogic L)
    {φ : IntModalFormula P} (h : IsIntTautology φ) : φ ∈ L := by exact hL.1 φ h

lemma IsLogic.bind_mem {L : Set (IntModalFormula P)} (hL : IsLogic L)
    {φ : IntModalFormula P} (σ : P → IntModalFormula P) (h : φ ∈ L) : φ.bind σ ∈ L := by
  exact hL.2.1 φ σ h

lemma IsLogic.mp {L : Set (IntModalFormula P)} (hL : IsLogic L)
    {φ ψ : IntModalFormula P} (hφ : φ ∈ L) (himp : φ.imp ψ ∈ L) : ψ ∈ L := by
  exact hL.2.2 φ ψ hφ himp

theorem IsLogic.top_mem {L : Set (IntModalFormula P)} (hL : IsLogic L) :
    (.top : IntModalFormula P) ∈ L := hL.intTaut_mem ⟨.top, IntProvable.top, by simp⟩

theorem IsLogic.imp_refl_mem {L : Set (IntModalFormula P)} (hL : IsLogic L)
    (φ : IntModalFormula P) : φ.imp φ ∈ L :=
  hL.intTaut_mem ⟨(IntFormula.var φ).imp (IntFormula.var φ), IntProvable.imp_refl (.var φ),
    by simp⟩

theorem IsLogic.imp_trans_mem {L : Set (IntModalFormula P)} (hL : IsLogic L)
    {φ ψ χ : IntModalFormula P} (h₁ : φ.imp ψ ∈ L) (h₂ : ψ.imp χ ∈ L) : φ.imp χ ∈ L := by
  have htr : IsIntTautology ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) := by
    refine ⟨((IntFormula.var φ).imp (IntFormula.var ψ)).imp
        (((IntFormula.var ψ).imp (IntFormula.var χ)).imp
          ((IntFormula.var φ).imp (IntFormula.var χ))), ?_, by simp⟩
    rw [← IntProvable.insert_iff, ← IntProvable.insert_iff]
    exact IntProvable.imp_trans (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (.hyp (Set.mem_insert _ _))
  exact hL.mp h₂ (hL.mp h₁ (hL.intTaut_mem htr))

/-- Lyndon interpolation property (LIP) for a set of formulas `L` (Definition 2.3). -/
def HasLIP (L : Set (IntModalFormula P)) : Prop :=
  ∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L → ∃ θ : IntModalFormula P,
    (∀ c : Polarity, θ.signedVars c ⊆ φ.signedVars c ∩ ψ.signedVars c) ∧
    φ.imp θ ∈ L ∧ θ.imp ψ ∈ L

lemma hasLIP_def (L : Set (IntModalFormula P)) :
    HasLIP L = (∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L → ∃ θ : IntModalFormula P,
      (∀ c : Polarity, θ.signedVars c ⊆ φ.signedVars c ∩ ψ.signedVars c) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := by rfl

lemma hasLIP_iff {L : Set (IntModalFormula P)} :
    HasLIP L ↔ (∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L → ∃ θ : IntModalFormula P,
      (∀ c : Polarity, θ.signedVars c ⊆ φ.signedVars c ∩ ψ.signedVars c) ∧
      φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := by rfl

/-- Craig interpolation property (CIP) for a set of formulas `L` (Definition 2.3). -/
def HasCIP (L : Set (IntModalFormula P)) : Prop :=
  ∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L →
    ∃ θ : IntModalFormula P, θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L

lemma hasCIP_def (L : Set (IntModalFormula P)) :
    HasCIP L = (∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L → ∃ θ : IntModalFormula P,
      θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := by rfl

lemma hasCIP_iff {L : Set (IntModalFormula P)} :
    HasCIP L ↔ (∀ φ ψ : IntModalFormula P, φ.imp ψ ∈ L → ∃ θ : IntModalFormula P,
      θ.vars ⊆ φ.vars ∩ ψ.vars ∧ φ.imp θ ∈ L ∧ θ.imp ψ ∈ L) := by rfl

theorem HasLIP.hasCIP {L : Set (IntModalFormula P)} (h : HasLIP L) : HasCIP L := by
  intro φ ψ hmem
  rcases h φ ψ hmem with ⟨θ, hsub, h₁, h₂⟩
  refine ⟨θ, fun p hp ↦ ?_, h₁, h₂⟩
  simp only [vars_def, posVars_def, negVars_def, Set.mem_union] at hp ⊢
  rcases hp with hp | hp
  · exact ⟨Or.inl (hsub .pos hp).1, Or.inl (hsub .pos hp).2⟩
  · exact ⟨Or.inr (hsub .neg hp).1, Or.inr (hsub .neg hp).2⟩

/-- Uniform Lyndon interpolation property (ULIP) for a set of formulas `L` (Definition 2.4). -/
def HasULIP (L : Set (IntModalFormula P)) : Prop :=
  ∀ (φ : IntModalFormula P) (p : P) (c : Polarity), ∃ θE θA : IntModalFormula P,
    p ∉ θE.signedVars c ∧ (∀ d : Polarity, θE.signedVars d ⊆ φ.signedVars d) ∧
    φ.imp θE ∈ L ∧ (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
    p ∉ θA.signedVars c ∧ (∀ d : Polarity, θA.signedVars d ⊆ φ.signedVars d) ∧
    θA.imp φ ∈ L ∧ (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → ψ.imp φ ∈ L → ψ.imp θA ∈ L)

lemma hasULIP_def (L : Set (IntModalFormula P)) :
    HasULIP L = (∀ (φ : IntModalFormula P) (p : P) (c : Polarity), ∃ θE θA : IntModalFormula P,
      p ∉ θE.signedVars c ∧ (∀ d : Polarity, θE.signedVars d ⊆ φ.signedVars d) ∧ φ.imp θE ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
      p ∉ θA.signedVars c ∧ (∀ d : Polarity, θA.signedVars d ⊆ φ.signedVars d) ∧ θA.imp φ ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → ψ.imp φ ∈ L → ψ.imp θA ∈ L)) := by rfl

lemma hasULIP_iff {L : Set (IntModalFormula P)} :
    HasULIP L ↔ (∀ (φ : IntModalFormula P) (p : P) (c : Polarity), ∃ θE θA : IntModalFormula P,
      p ∉ θE.signedVars c ∧ (∀ d : Polarity, θE.signedVars d ⊆ φ.signedVars d) ∧ φ.imp θE ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
      p ∉ θA.signedVars c ∧ (∀ d : Polarity, θA.signedVars d ⊆ φ.signedVars d) ∧ θA.imp φ ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.signedVars c → ψ.imp φ ∈ L → ψ.imp θA ∈ L)) := by rfl

/-- Uniform interpolation property (UIP) for a set of formulas `L` (Definition 2.4). -/
def HasUIP (L : Set (IntModalFormula P)) : Prop :=
  ∀ (φ : IntModalFormula P) (p : P), ∃ θE θA : IntModalFormula P,
    p ∉ θE.vars ∧ θE.vars ⊆ φ.vars ∧ φ.imp θE ∈ L ∧
    (∀ ψ : IntModalFormula P, p ∉ ψ.vars → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
    p ∉ θA.vars ∧ θA.vars ⊆ φ.vars ∧ θA.imp φ ∈ L ∧
    (∀ ψ : IntModalFormula P, p ∉ ψ.vars → ψ.imp φ ∈ L → ψ.imp θA ∈ L)

lemma hasUIP_def (L : Set (IntModalFormula P)) :
    HasUIP L = (∀ (φ : IntModalFormula P) (p : P), ∃ θE θA : IntModalFormula P,
      p ∉ θE.vars ∧ θE.vars ⊆ φ.vars ∧ φ.imp θE ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.vars → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
      p ∉ θA.vars ∧ θA.vars ⊆ φ.vars ∧ θA.imp φ ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.vars → ψ.imp φ ∈ L → ψ.imp θA ∈ L)) := by rfl

lemma hasUIP_iff {L : Set (IntModalFormula P)} :
    HasUIP L ↔ (∀ (φ : IntModalFormula P) (p : P), ∃ θE θA : IntModalFormula P,
      p ∉ θE.vars ∧ θE.vars ⊆ φ.vars ∧ φ.imp θE ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.vars → φ.imp ψ ∈ L → θE.imp ψ ∈ L) ∧
      p ∉ θA.vars ∧ θA.vars ⊆ φ.vars ∧ θA.imp φ ∈ L ∧
      (∀ ψ : IntModalFormula P, p ∉ ψ.vars → ψ.imp φ ∈ L → ψ.imp θA ∈ L)) := by rfl

theorem HasUIP.hasCIP {L : Set (IntModalFormula P)} (hL : IsLogic L) (h : HasUIP L) :
    HasCIP L := by
  classical
  intro φ ψ hφψ
  suffices hfold : ∀ S : Set P, S.Finite → ∃ θ : IntModalFormula P,
      θ.vars ⊆ φ.vars ∧ (∀ p ∈ S, p ∉ θ.vars) ∧ φ.imp θ ∈ L ∧
      ((∀ p ∈ S, p ∉ ψ.vars) → θ.imp ψ ∈ L) from by
    obtain ⟨θ, hsub, hfree, hφθ, hθψ⟩ := hfold (φ.vars \ ψ.vars) (finite_vars φ).sdiff
    exact ⟨θ, fun p hp ↦ ⟨hsub hp, by_contra fun hpψ ↦ hfree p ⟨hsub hp, hpψ⟩ hp⟩,
      hφθ, hθψ fun p hp ↦ hp.2⟩
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨φ, Set.Subset.rfl, fun _ hm ↦ hm.elim, hL.imp_refl_mem φ, fun _ ↦ hφψ⟩
  | @insert p S _ _ ih =>
    obtain ⟨θ₀, hsub₀, hfree₀, hφθ₀, hθ₀ψ⟩ := ih
    obtain ⟨θE, _, hpθE, hsubE, hθ₀θE, hunivE, _⟩ := h θ₀ p
    refine ⟨θE, hsubE.trans hsub₀, ?_, hL.imp_trans_mem hφθ₀ hθ₀θE, fun hnotψ ↦ hunivE ψ
      (hnotψ p (Set.mem_insert p S)) (hθ₀ψ fun q hq ↦ hnotψ q (Set.mem_insert_of_mem p hq))⟩
    rintro q (rfl | hqS)
    · exact hpθE
    · exact fun hq ↦ hfree₀ q hqS (hsubE hq)

/-- Theorem 2.5 (part 1): ULIP implies UIP for every logic `L`. -/
theorem IsLogic.hasUIP_of_hasULIP {L : Set (IntModalFormula P)} (hL : IsLogic L)
    (hULIP : HasULIP L) : HasUIP L := by
  intro φ p
  rcases hULIP φ p .neg with ⟨θEm, θAm, hpEm, hsubEm, hφEm, hunivEm, hpAm, hsubAm, hAmφ, hunivAm⟩
  rcases hULIP θEm p .pos with ⟨θEp, _, hpEp, hsubEp, hEmEp, hunivEp, _⟩
  rcases hULIP θAm p .pos with ⟨_, θAp', _, _, _, _, hpAp', hsubAp', hApAm', hunivAp'⟩
  refine ⟨θEp, θAp', ?_, ?_, hL.imp_trans_mem hφEm hEmEp, ?_, ?_, ?_,
    hL.imp_trans_mem hApAm' hAmφ, ?_⟩
  · simp only [vars_def, posVars_def, negVars_def, Set.mem_union, not_or]
    exact ⟨hpEp, fun h ↦ hpEm (hsubEp .neg h)⟩
  · simp only [vars_def, posVars_def, negVars_def]
    rintro q (hq | hq)
    · exact Or.inl (hsubEm .pos (hsubEp .pos hq))
    · exact Or.inr (hsubEm .neg (hsubEp .neg hq))
  · exact fun ψ hpψ hφψ ↦ by
      simp only [vars_def, posVars_def, negVars_def, Set.mem_union, not_or] at hpψ
      exact hunivEp ψ hpψ.1 (hunivEm ψ hpψ.2 hφψ)
  · simp only [vars_def, posVars_def, negVars_def, Set.mem_union, not_or]
    exact ⟨hpAp', fun h ↦ hpAm (hsubAp' .neg h)⟩
  · simp only [vars_def, posVars_def, negVars_def]
    rintro q (hq | hq)
    · exact Or.inl (hsubAm .pos (hsubAp' .pos hq))
    · exact Or.inr (hsubAm .neg (hsubAp' .neg hq))
  · exact fun ψ hpψ hψφ ↦ by
      simp only [vars_def, posVars_def, negVars_def, Set.mem_union, not_or] at hpψ
      exact hunivAp' ψ hpψ.1 (hunivAm ψ hpψ.2 hψφ)

private theorem fold_exists_signed {L : Set (IntModalFormula P)} (hL : IsLogic L)
    (hULIP : HasULIP L) (c : Polarity) (φ₀ ψ : IntModalFormula P) (S : Set P) (hS : S.Finite) :
    ∃ θ : IntModalFormula P, (∀ d : Polarity, θ.signedVars d ⊆ φ₀.signedVars d) ∧
      (∀ p ∈ S, p ∉ θ.signedVars c) ∧ φ₀.imp θ ∈ L ∧
      ((φ₀.imp ψ ∈ L ∧ ∀ p ∈ S, p ∉ ψ.signedVars c) → θ.imp ψ ∈ L) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨φ₀, fun _ ↦ Set.Subset.rfl, fun _ hm ↦ hm.elim, hL.imp_refl_mem φ₀, fun h ↦ h.1⟩
  | @insert p S _ _ ih =>
    obtain ⟨θ₀, hsub₀, hfree₀, hφθ₀, hθ₀ψ⟩ := ih
    rcases hULIP θ₀ p c with ⟨θE, _, hpθE, hsubE, hθ₀θE, hunivE, _⟩
    refine ⟨θE, fun d ↦ (hsubE d).trans (hsub₀ d), ?_, hL.imp_trans_mem hφθ₀ hθ₀θE,
      fun ⟨hφψ, hnotψ⟩ ↦ hunivE ψ (hnotψ p (Set.mem_insert p S))
        (hθ₀ψ ⟨hφψ, fun q hq ↦ hnotψ q (Set.mem_insert_of_mem p hq)⟩)⟩
    rintro q (rfl | hqS)
    · exact hpθE
    · exact fun hq ↦ hfree₀ q hqS (hsubE c hq)

/-- Theorem 2.5 (part 2): ULIP implies LIP for every logic `L`. -/
theorem IsLogic.hasLIP_of_hasULIP {L : Set (IntModalFormula P)} (hL : IsLogic L)
    (hULIP : HasULIP L) : HasLIP L := by
  classical
  intro φ ψ hφψ
  obtain ⟨θ₁, hsub₁, hfree₁, hφθ₁, hθ₁ψ⟩ := fold_exists_signed hL hULIP .neg φ ψ
    (φ.signedVars .neg \ ψ.signedVars .neg) (finite_signedVars .neg φ).sdiff
  obtain ⟨θ, hsub₂, hfree₂, hθ₁θ, hθψ⟩ := fold_exists_signed hL hULIP .pos θ₁ ψ
    (φ.signedVars .pos \ ψ.signedVars .pos) (finite_signedVars .pos φ).sdiff
  refine ⟨θ, fun c p hp ↦ ?_, hL.imp_trans_mem hφθ₁ hθ₁θ,
    hθψ ⟨hθ₁ψ ⟨hφψ, fun p hp ↦ hp.2⟩, fun p hp ↦ hp.2⟩⟩
  have hpφ : p ∈ φ.signedVars c := hsub₁ c (hsub₂ c hp)
  refine ⟨hpφ, by_contra fun hpψ ↦ ?_⟩
  cases c with
  | pos => exact hfree₂ p ⟨hpφ, hpψ⟩ hp
  | neg => exact hfree₁ p ⟨hpφ, hpψ⟩ (hsub₂ .neg hp)

/-- Theorem 2.5: Every logic with ULIP has both LIP and UIP. -/
theorem IsLogic.hasLIP_and_hasUIP_of_hasULIP {L : Set (IntModalFormula P)} (hL : IsLogic L)
    (hULIP : HasULIP L) : HasLIP L ∧ HasUIP L :=
  ⟨hL.hasLIP_of_hasULIP hULIP, hL.hasUIP_of_hasULIP hULIP⟩

end Interpolation

end IntModalFormula

end

end Papers.arxiv_2208_04607
