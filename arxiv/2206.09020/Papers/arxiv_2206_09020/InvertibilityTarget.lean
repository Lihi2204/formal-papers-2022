module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.StructuralBasic

import Papers.arxiv_2206_09020.StructuralSubst

/-!
# Inversion Target Specification for Deleting `G3ALC*` Rules

Target specification, erasure operation, principal-rule witness inductive, and non-principal side-
formula preservation lemmas supporting the unified height-preserving inversion engine in
`InvertibilityEngine.lean`.

## Main declarations

- `EraseTarget`, `EraseTarget.mem`, `EraseTarget.erase`, `applyTarget`: target formula location
  for deleting inversion and uniform sequent transformation.
- `PrincipalRule`, `PrincipalRule.target`, `PrincipalRule.height`: witness capturing when a
  derivation ends with a deleting rule introducing a target formula.
- `InvertSpec`: specification record bundling the target, replacement multisets, non-axiom side
  conditions, and principal-rule obligation.
- `mem_erase_*`, `antIF_ok`, `conIF_ok`, `antEF_*`, `conEF_*`: preservation lemmas for passive
  formulae under `applyTarget`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section Target

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Component and formula occurrence targeted for deletion during height-preserving inversion. -/
inductive EraseTarget (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃)
    (RelSym : Type u₄) : Type (max u₁ u₂ u₃ u₄)
  /-- Target external formula in `antEF`. -/
  | antEF (F : ExtFormula CName RName Ind RelSym)
  /-- Target internal formula in `antIF`. -/
  | antIF (X : IntFormula CName RName Ind)
  /-- Target internal formula in `conIF`. -/
  | conIF (X : IntFormula CName RName Ind)
  /-- Target external formula in `conEF`. -/
  | conEF (F : ExtFormula CName RName Ind RelSym)
  deriving DecidableEq

/-- Membership of the target formula in the corresponding context of a sequent. -/
@[expose] def EraseTarget.mem :
    EraseTarget CName RName Ind RelSym → Sequent CName RName Ind RelSym → Prop
  | .antEF F, s => F ∈ s.antEF
  | .antIF X, s => X ∈ s.antIF
  | .conIF X, s => X ∈ s.conIF
  | .conEF F, s => F ∈ s.conEF

@[simp] lemma EraseTarget.mem_antEF (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.antEF F).mem s ↔ F ∈ s.antEF := by
  rfl

@[simp] lemma EraseTarget.mem_antIF (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.antIF X : EraseTarget CName RName Ind RelSym).mem s ↔ X ∈ s.antIF := by
  rfl

@[simp] lemma EraseTarget.mem_conIF (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.conIF X : EraseTarget CName RName Ind RelSym).mem s ↔ X ∈ s.conIF := by
  rfl

@[simp] lemma EraseTarget.mem_conEF (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.conEF F).mem s ↔ F ∈ s.conEF := by
  rfl

/-- Erase one occurrence of the target formula from the corresponding multiset of a sequent. -/
@[expose] def EraseTarget.erase [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] :
    EraseTarget CName RName Ind RelSym → Sequent CName RName Ind RelSym →
      Sequent CName RName Ind RelSym
  | .antEF F, s => ⟨s.antEF.erase F, s.antIF, s.conIF, s.conEF⟩
  | .antIF X, s => ⟨s.antEF, s.antIF.erase X, s.conIF, s.conEF⟩
  | .conIF X, s => ⟨s.antEF, s.antIF, s.conIF.erase X, s.conEF⟩
  | .conEF F, s => ⟨s.antEF, s.antIF, s.conIF, s.conEF.erase F⟩

@[simp] lemma EraseTarget.erase_antEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.antEF F).erase s = ⟨s.antEF.erase F, s.antIF, s.conIF, s.conEF⟩ := by
  rfl

@[simp] lemma EraseTarget.erase_antIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.antIF X : EraseTarget CName RName Ind RelSym).erase s =
      ⟨s.antEF, s.antIF.erase X, s.conIF, s.conEF⟩ := by
  rfl

@[simp] lemma EraseTarget.erase_conIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (X : IntFormula CName RName Ind)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.conIF X : EraseTarget CName RName Ind RelSym).erase s =
      ⟨s.antEF, s.antIF, s.conIF.erase X, s.conEF⟩ := by
  rfl

@[simp] lemma EraseTarget.erase_conEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (F : ExtFormula CName RName Ind RelSym)
    (s : Sequent CName RName Ind RelSym) :
    (EraseTarget.conEF F).erase s = ⟨s.antEF, s.antIF, s.conIF, s.conEF.erase F⟩ := by
  rfl

/-- Erase `t` from `s` and prepend `addR`, `addS`, `addP`, `addQ` to the four sequent contexts. -/
@[expose] def applyTarget [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (t : EraseTarget CName RName Ind RelSym)
    (addR : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (s : Sequent CName RName Ind RelSym) : Sequent CName RName Ind RelSym :=
  let s' := t.erase s
  ⟨addR + s'.antEF, addS + s'.antIF, addP + s'.conIF, addQ + s'.conEF⟩

section PureHelpers

private lemma multiset_erase_cons_of_mem {α : Type*} [DecidableEq α] {x u : α} {m : Multiset α}
    (hx : x ∈ m) : (u ::ₘ m).erase x = u ::ₘ m.erase x := by
  conv_lhs => rw [← Multiset.cons_erase hx, Multiset.cons_swap, Multiset.erase_cons_head]

private lemma add_cons_multiset {α : Type*} (s t : Multiset α) (x : α) :
    s + (x ::ₘ t) = x ::ₘ (s + t) := by
  rw [add_comm, Multiset.cons_add, add_comm]

lemma mem_cons_antEF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (F : ExtFormula CName RName Ind RelSym) :
    t.mem ⟨F ::ₘ R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case antEF => exact Multiset.mem_cons_of_mem hmem
  all_goals exact hmem

lemma mem_cons_antIF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (X : IntFormula CName RName Ind) :
    t.mem ⟨R, X ::ₘ S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case antIF => exact Multiset.mem_cons_of_mem hmem
  all_goals exact hmem

lemma mem_cons_conIF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (X : IntFormula CName RName Ind) :
    t.mem ⟨R, S, X ::ₘ P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case conIF => exact Multiset.mem_cons_of_mem hmem
  all_goals exact hmem

lemma mem_cons_conEF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (F : ExtFormula CName RName Ind RelSym) :
    t.mem ⟨R, S, P, F ::ₘ Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case conEF => exact Multiset.mem_cons_of_mem hmem
  all_goals exact hmem

lemma mem_add_antEF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (M : Multiset (ExtFormula CName RName Ind RelSym)) (hmem : t.mem ⟨R, S, P, Q⟩) :
    t.mem ⟨M + R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  · exact Multiset.mem_add.mpr (.inr hmem)
  all_goals exact hmem

lemma mem_add_antIF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (M : Multiset (IntFormula CName RName Ind)) (hmem : t.mem ⟨R, S, P, Q⟩) :
    t.mem ⟨R, M + S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case antIF => exact Multiset.mem_add.mpr (.inr hmem)
  all_goals exact hmem

lemma mem_add_conEF {t : EraseTarget CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (M : Multiset (ExtFormula CName RName Ind RelSym)) (hmem : t.mem ⟨R, S, P, Q⟩) :
    t.mem ⟨R, S, P, M + Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case conEF => exact Multiset.mem_add.mpr (.inr hmem)
  all_goals exact hmem

lemma mem_of_ne_antEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hne : EraseTarget.antEF F ≠ t) (hmem : t.mem ⟨F ::ₘ R, S, P, Q⟩) :
    t.mem ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case antEF => exact (Multiset.mem_cons.mp hmem).resolve_left fun h => hne (congrArg _ h.symm)
  all_goals exact hmem

lemma mem_of_ne_antIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hne : EraseTarget.antIF X ≠ t) (hmem : t.mem ⟨R, X ::ₘ S, P, Q⟩) :
    t.mem ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case antIF => exact (Multiset.mem_cons.mp hmem).resolve_left fun h => hne (congrArg _ h.symm)
  all_goals exact hmem

lemma mem_of_ne_conIF {t : EraseTarget CName RName Ind RelSym}
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hne : EraseTarget.conIF X ≠ t) (hmem : t.mem ⟨R, S, X ::ₘ P, Q⟩) :
    t.mem ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case conIF => exact (Multiset.mem_cons.mp hmem).resolve_left fun h => hne (congrArg _ h.symm)
  all_goals exact hmem

lemma mem_of_ne_conEF {t : EraseTarget CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hne : EraseTarget.conEF F ≠ t) (hmem : t.mem ⟨R, S, P, F ::ₘ Q⟩) :
    t.mem ⟨R, S, P, Q⟩ := by
  cases t <;> simp only [EraseTarget.mem] at hmem ⊢
  case conEF => exact (Multiset.mem_cons.mp hmem).resolve_left fun h => hne (congrArg _ h.symm)
  all_goals exact hmem

lemma notMem_indsSequent_cons_antEF_intro [DecidableEq Ind]
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hF : x ∉ indsEF F) (hs : x ∉ indsSequent ⟨R, S, P, Q⟩) :
    x ∉ indsSequent ⟨F ::ₘ R, S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hs ⊢; simp only [Multiset.mem_cons]; push Not at hs ⊢
  exact ⟨fun G hG => hG.elim (· ▸ hF) (hs.1 G), hs.2⟩

lemma notMem_indsSequent_cons_antIF_intro [DecidableEq Ind]
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hX : x ∉ indsIF X) (hs : x ∉ indsSequent ⟨R, S, P, Q⟩) :
    x ∉ indsSequent ⟨R, X ::ₘ S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hs ⊢; simp only [Multiset.mem_cons]; push Not at hs ⊢
  exact ⟨hs.1, fun Y hY => hY.elim (· ▸ hX) (hs.2.1 Y), hs.2.2⟩

lemma notMem_indsSequent_cons_conIF_intro [DecidableEq Ind]
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hX : x ∉ indsIF X) (hs : x ∉ indsSequent ⟨R, S, P, Q⟩) :
    x ∉ indsSequent ⟨R, S, X ::ₘ P, Q⟩ := by
  rw [mem_indsSequent_iff] at hs ⊢; simp only [Multiset.mem_cons]; push Not at hs ⊢
  exact ⟨hs.1, hs.2.1, fun Y hY => hY.elim (· ▸ hX) (hs.2.2.1 Y), hs.2.2.2⟩

lemma notMem_indsSequent_cons_conEF_intro [DecidableEq Ind]
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hF : x ∉ indsEF F) (hs : x ∉ indsSequent ⟨R, S, P, Q⟩) :
    x ∉ indsSequent ⟨R, S, P, F ::ₘ Q⟩ := by
  rw [mem_indsSequent_iff] at hs ⊢; simp only [Multiset.mem_cons]; push Not at hs ⊢
  exact ⟨hs.1, hs.2.1, hs.2.2.1, fun G hG => hG.elim (· ▸ hF) (hs.2.2.2 G)⟩

end PureHelpers

section Helpers

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]

lemma applyTarget_def (t : EraseTarget CName RName Ind RelSym)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (s : Sequent CName RName Ind RelSym) :
    applyTarget t addR addS addP addQ s =
      ⟨addR + (t.erase s).antEF, addS + (t.erase s).antIF,
        addP + (t.erase s).conIF, addQ + (t.erase s).conEF⟩ :=
  rfl

lemma erase_eq_self_of_notMem {t : EraseTarget CName RName Ind RelSym}
    {s : Sequent CName RName Ind RelSym} (hnot : ¬ t.mem s) : t.erase s = s := by
  cases t <;> rcases s with ⟨R, S, P, Q⟩ <;>
    simp only [EraseTarget.erase, EraseTarget.mem] at hnot ⊢ <;>
    rw [Multiset.erase_of_notMem hnot]

lemma applyTarget_cons_antEF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (F : ExtFormula CName RName Ind RelSym) :
    applyTarget t addR addS addP addQ ⟨F ::ₘ R, S, P, Q⟩ =
      ⟨F ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  · rw [multiset_erase_cons_of_mem hmem, add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_antIF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (X : IntFormula CName RName Ind) :
    applyTarget t addR addS addP addQ ⟨R, X ::ₘ S, P, Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        X ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  case antIF => rw [multiset_erase_cons_of_mem hmem, add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_conIF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (X : IntFormula CName RName Ind) :
    applyTarget t addR addS addP addQ ⟨R, S, X ::ₘ P, Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        X ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  case conIF => rw [multiset_erase_cons_of_mem hmem, add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_conEF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) (F : ExtFormula CName RName Ind RelSym) :
    applyTarget t addR addS addP addQ ⟨R, S, P, F ::ₘ Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        F ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  case conEF => rw [multiset_erase_cons_of_mem hmem, add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_add_antEF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ M R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) :
    applyTarget t addR addS addP addQ ⟨M + R, S, P, Q⟩ =
      ⟨M + (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  · rw [Multiset.erase_add_right_pos M hmem, add_left_comm]
  all_goals rw [add_left_comm]

lemma applyTarget_add_antIF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP M S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) :
    applyTarget t addR addS addP addQ ⟨R, M + S, P, Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        M + (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  case antIF => rw [Multiset.erase_add_right_pos M hmem, add_left_comm]
  all_goals rw [add_left_comm]

lemma applyTarget_add_conEF {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q M : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    (hmem : t.mem ⟨R, S, P, Q⟩) :
    applyTarget t addR addS addP addQ ⟨R, S, P, M + Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        M + (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase, EraseTarget.mem] at hmem ⊢
  case conEF => rw [Multiset.erase_add_right_pos M hmem, add_left_comm]
  all_goals rw [add_left_comm]

lemma applyTarget_cons_antEF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.antEF F ≠ t) :
    applyTarget t addR addS addP addQ ⟨F ::ₘ R, S, P, Q⟩ =
      ⟨F ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase]
  · have hne' : F ≠ _ := fun h => hne (congrArg _ h)
    rw [Multiset.erase_cons_tail R hne', add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_antIF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.antIF X ≠ t) :
    applyTarget t addR addS addP addQ ⟨R, X ::ₘ S, P, Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        X ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase]
  case antIF =>
    have hne' : X ≠ _ := fun h => hne (congrArg _ h)
    rw [Multiset.erase_cons_tail S hne', add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_conIF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    {X : IntFormula CName RName Ind} (hne : EraseTarget.conIF X ≠ t) :
    applyTarget t addR addS addP addQ ⟨R, S, X ::ₘ P, Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        X ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase]
  case conIF =>
    have hne' : X ≠ _ := fun h => hne (congrArg _ h)
    rw [Multiset.erase_cons_tail P hne', add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma applyTarget_cons_conEF_of_ne {t : EraseTarget CName RName Ind RelSym}
    {addR addQ R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP S P : Multiset (IntFormula CName RName Ind)}
    {F : ExtFormula CName RName Ind RelSym} (hne : EraseTarget.conEF F ≠ t) :
    applyTarget t addR addS addP addQ ⟨R, S, P, F ::ₘ Q⟩ =
      ⟨(applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conIF,
        F ::ₘ (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩).conEF⟩ := by
  cases t <;> simp only [applyTarget, EraseTarget.erase]
  case conEF =>
    have hne' : F ≠ _ := fun h => hne (congrArg _ h)
    rw [Multiset.erase_cons_tail Q hne', add_cons_multiset]
  all_goals rw [add_cons_multiset]

lemma notMem_indsSequent_erase {t : EraseTarget CName RName Ind RelSym}
    {s : Sequent CName RName Ind RelSym} {x : Ind} (hx : x ∉ indsSequent s) :
    x ∉ indsSequent (t.erase s) := by
  rw [mem_indsSequent_iff] at hx ⊢; push Not at hx ⊢
  cases t <;> simp only [EraseTarget.erase]
  · exact ⟨fun F hF => hx.1 F (Multiset.mem_of_mem_erase hF), hx.2⟩
  · exact ⟨hx.1, fun Y hY => hx.2.1 Y (Multiset.mem_of_mem_erase hY), hx.2.2⟩
  · exact ⟨hx.1, hx.2.1, fun Y hY => hx.2.2.1 Y (Multiset.mem_of_mem_erase hY), hx.2.2.2⟩
  · exact ⟨hx.1, hx.2.1, hx.2.2.1, fun F hF => hx.2.2.2 F (Multiset.mem_of_mem_erase hF)⟩

lemma notMem_indsSequent_applyTarget {t : EraseTarget CName RName Ind RelSym}
    {addR addQ : Multiset (ExtFormula CName RName Ind RelSym)}
    {addS addP : Multiset (IntFormula CName RName Ind)}
    {s : Sequent CName RName Ind RelSym} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨addR, addS, addP, addQ⟩) (hx₂ : x ∉ indsSequent s) :
    x ∉ indsSequent (applyTarget t addR addS addP addQ s) :=
  notMem_indsSequent_add hx₁ (notMem_indsSequent_erase hx₂)

end Helpers

/-- Witness of a deleting rule application whose principal formula is at the conclusion head. -/
inductive PrincipalRule {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] (cfg : CalcSpec RelSym) :
    Multiset (ExtFormula CName RName Ind RelSym) → Multiset (IntFormula CName RName Ind) →
      Multiset (IntFormula CName RName Ind) → Multiset (ExtFormula CName RName Ind RelSym) →
      Type (max u₁ u₂ u₃ u₄)
  /-- Principal `¬_l` rule. -/
  | negl {R Q S₀ P a A} (d : Deriv cfg ⟨R, S₀, ⟨a, A⟩ ::ₘ P, Q⟩) :
      PrincipalRule cfg R (⟨a, .neg A⟩ ::ₘ S₀) P Q
  /-- Principal `¬_r` rule. -/
  | negr {R Q S P₀ a A} (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P₀, Q⟩) :
      PrincipalRule cfg R S (⟨a, .neg A⟩ ::ₘ P₀) Q
  /-- Principal `⊔_l` rule. -/
  | disl {R Q S₀ P a A B} (d₁ : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S₀, P, Q⟩)
      (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
      PrincipalRule cfg R (⟨a, .dis A B⟩ ::ₘ S₀) P Q
  /-- Principal `⊔_r` rule. -/
  | disr {R Q S P₀ a A B} (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P₀, Q⟩) :
      PrincipalRule cfg R S (⟨a, .dis A B⟩ ::ₘ P₀) Q
  /-- Principal `⊓_l` rule. -/
  | conl {R Q S₀ P a A B} (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
      PrincipalRule cfg R (⟨a, .con A B⟩ ::ₘ S₀) P Q
  /-- Principal `⊓_r` rule. -/
  | conr {R Q S P₀ a A B} (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P₀, Q⟩)
      (d₂ : Deriv cfg ⟨R, S, ⟨a, B⟩ ::ₘ P₀, Q⟩) :
      PrincipalRule cfg R S (⟨a, .con A B⟩ ::ₘ P₀) Q
  /-- Principal `⊑_r` rule. -/
  | gcir {R Q₀ S P b A B} (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q₀⟩)
      (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q₀⟩) :
      PrincipalRule cfg R S P (.gci A B ::ₘ Q₀)
  /-- Principal `∃_l` rule. -/
  | exl {R Q S₀ P r a b A} (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩)
      (d : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S₀, P, Q⟩) :
      PrincipalRule cfg R (⟨a, .ex r A⟩ ::ₘ S₀) P Q
  /-- Principal `∀_r` rule. -/
  | allr {R Q S P₀ r a b A} (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩)
      (d : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P₀, Q⟩) :
      PrincipalRule cfg R S (⟨a, .all r A⟩ ::ₘ P₀) Q
  /-- Principal `DDR_r` rule. -/
  | ddrr {R Q₀ S P rel roles sch f}
      (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
      (hinj : Function.Injective f) (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩)
      (d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
        Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q₀⟩) :
      PrincipalRule cfg R S P (.rra rel roles ::ₘ Q₀)
  /-- Principal `∘_l` rule. -/
  | compl (hcomp : cfg.hasComp = true) {R₀ Q S P r s a b c}
      (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩)
      (d : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R₀, S, P, Q⟩) :
      PrincipalRule cfg (.comp r s a c ::ₘ R₀) S P Q
  /-- Principal `cria_r` rule. -/
  | criar (hcria : cfg.hasCRIA = true) {R Q₀ S P lhs rhs a b} (hne : a ≠ b)
      (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
      (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
      (d : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q₀⟩) :
      PrincipalRule cfg R S P (.cria lhs rhs ::ₘ Q₀)
  /-- Principal qualified at-most right rule `≤ n r. A_r`. -/
  | qAtMostR (hqual : cfg.hasQualNum = true) {R Q S P₀ n r a A b}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
          Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
          P₀, Multiset.ofList (ltEqList b) + Q⟩) :
      PrincipalRule cfg R S (⟨a, .atMost n r A⟩ ::ₘ P₀) Q
  /-- Principal qualified at-least left rule `≥ n r. A_l`. -/
  | qAtLeastL (hqual : cfg.hasQualNum = true) {R Q S₀ P n r a A b}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
          Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S₀,
          P, Multiset.ofList (ltEqList b) + Q⟩) :
      PrincipalRule cfg R (⟨a, .atLeast n r A⟩ ::ₘ S₀) P Q
  /-- Principal unqualified at-most right rule `≤ n r_r`. -/
  | uAtMostR (hunqual : cfg.hasUnqualNum = true) {R Q S P₀ n r a b}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
          S, P₀, Multiset.ofList (ltEqList b) + Q⟩) :
      PrincipalRule cfg R S (⟨a, .atMost n r .top⟩ ::ₘ P₀) Q
  /-- Principal unqualified at-least left rule `≥ n r_l`. -/
  | uAtLeastL (hunqual : cfg.hasUnqualNum = true) {R Q S₀ P n r a b}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
          S₀, P, Multiset.ofList (ltEqList b) + Q⟩) :
      PrincipalRule cfg R (⟨a, .atLeast n r .top⟩ ::ₘ S₀) P Q
  /-- Principal `≉_l` rule. -/
  | ineql (hineq : cfg.hasIneq = true) {R₀ Q S P a b}
      (d : Deriv cfg ⟨R₀, S, P, .eq a b ::ₘ Q⟩) :
      PrincipalRule cfg (.ineq a b ::ₘ R₀) S P Q
  /-- Principal `≉_r` rule. -/
  | ineqr (hineq : cfg.hasIneq = true) {R Q₀ S P a b}
      (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q₀⟩) :
      PrincipalRule cfg R S P (.ineq a b ::ₘ Q₀)
  /-- Principal `¬R_l` rule. -/
  | rnegl (hneg : cfg.hasNegRole = true) {R₀ Q S P r a b}
      (d : Deriv cfg ⟨R₀, S, P, .role r a b ::ₘ Q⟩) :
      PrincipalRule cfg (.negRole r a b ::ₘ R₀) S P Q
  /-- Principal `¬R_r` rule. -/
  | rnegr (hneg : cfg.hasNegRole = true) {R Q₀ S P r a b}
      (d : Deriv cfg ⟨.role r a b ::ₘ R, S, P, Q₀⟩) :
      PrincipalRule cfg R S P (.negRole r a b ::ₘ Q₀)
  /-- Principal `Self_l` rule. -/
  | selfl (hself : cfg.hasSelf = true) {R Q S₀ P r a}
      (d : Deriv cfg ⟨.role r a a ::ₘ R, S₀, P, Q⟩) :
      PrincipalRule cfg R (⟨a, .self r⟩ ::ₘ S₀) P Q
  /-- Principal `Self_r` rule. -/
  | selfr (hself : cfg.hasSelf = true) {R Q S P₀ r a}
      (d : Deriv cfg ⟨R, S, P₀, .role r a a ::ₘ Q⟩) :
      PrincipalRule cfg R S (⟨a, .self r⟩ ::ₘ P₀) Q

/-- Erase target corresponding to the principal formula of a `PrincipalRule` step. -/
@[expose] def PrincipalRule.target {cfg : CalcSpec RelSym} [DecidableEq Ind]
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} :
    PrincipalRule cfg R S P Q → EraseTarget CName RName Ind RelSym
  | .negl (a := a) (A := A) _ => .antIF ⟨a, .neg A⟩
  | .negr (a := a) (A := A) _ => .conIF ⟨a, .neg A⟩
  | .disl (a := a) (A := A) (B := B) _ _ => .antIF ⟨a, .dis A B⟩
  | .disr (a := a) (A := A) (B := B) _ => .conIF ⟨a, .dis A B⟩
  | .conl (a := a) (A := A) (B := B) _ => .antIF ⟨a, .con A B⟩
  | .conr (a := a) (A := A) (B := B) _ _ => .conIF ⟨a, .con A B⟩
  | .gcir (A := A) (B := B) _ _ => .conEF (.gci A B)
  | .exl (r := r) (a := a) (A := A) _ _ => .antIF ⟨a, .ex r A⟩
  | .allr (r := r) (a := a) (A := A) _ _ => .conIF ⟨a, .all r A⟩
  | .ddrr (rel := rel) (roles := roles) _ _ _ _ _ => .conEF (.rra rel roles)
  | .compl (r := r) (s := s) (a := a) (c := c) _ _ _ => .antEF (.comp r s a c)
  | .criar (lhs := lhs) (rhs := rhs) _ _ _ _ _ => .conEF (.cria lhs rhs)
  | .qAtMostR (n := n) (r := r) (a := a) (A := A) _ _ _ _ => .conIF ⟨a, .atMost n r A⟩
  | .qAtLeastL (n := n) (r := r) (a := a) (A := A) _ _ _ _ => .antIF ⟨a, .atLeast n r A⟩
  | .uAtMostR (n := n) (r := r) (a := a) _ _ _ _ => .conIF ⟨a, .atMost n r .top⟩
  | .uAtLeastL (n := n) (r := r) (a := a) _ _ _ _ => .antIF ⟨a, .atLeast n r .top⟩
  | .ineql (a := a) (b := b) _ _ => .antEF (.ineq a b)
  | .ineqr (a := a) (b := b) _ _ => .conEF (.ineq a b)
  | .rnegl (r := r) (a := a) (b := b) _ _ => .antEF (.negRole r a b)
  | .rnegr (r := r) (a := a) (b := b) _ _ => .conEF (.negRole r a b)
  | .selfl (r := r) (a := a) _ _ => .antIF ⟨a, .self r⟩
  | .selfr (r := r) (a := a) _ _ => .conIF ⟨a, .self r⟩

/-- Derivation height of the `PrincipalRule` conclusion. -/
@[expose] def PrincipalRule.height {cfg : CalcSpec RelSym} [DecidableEq Ind]
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} :
    PrincipalRule cfg R S P Q → ℕ
  | .negl d | .negr d | .disr d | .conl d | .gcir _ d | .exl _ d | .allr _ d
  | .ddrr _ _ _ _ d | .compl _ _ d | .criar _ _ _ _ d | .qAtMostR _ _ _ d | .qAtLeastL _ _ _ d
  | .uAtMostR _ _ _ d | .uAtLeastL _ _ _ d | .ineql _ d | .ineqr _ d | .rnegl _ d | .rnegr _ d
  | .selfl _ d | .selfr _ d => d.height + 1
  | .disl d₁ d₂ | .conr d₁ d₂ => max d₁.height d₂.height + 1

section PrincipalRuleSimp

variable {cfg : CalcSpec RelSym} [DecidableEq Ind]
variable {R Q R₀ Q₀ : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P S₀ P₀ : Multiset (IntFormula CName RName Ind)}

@[simp] lemma PrincipalRule.target_negl {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S₀, ⟨a, A⟩ ::ₘ P, Q⟩) :
    (PrincipalRule.negl d).target = .antIF ⟨a, .neg A⟩ := rfl

@[simp] lemma PrincipalRule.target_negr {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P₀, Q⟩) :
    (PrincipalRule.negr d).target = .conIF ⟨a, .neg A⟩ := rfl

@[simp] lemma PrincipalRule.target_disl {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S₀, P, Q⟩) (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.disl d₁ d₂).target = .antIF ⟨a, .dis A B⟩ := rfl

@[simp] lemma PrincipalRule.target_disr {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.disr d).target = .conIF ⟨a, .dis A B⟩ := rfl

@[simp] lemma PrincipalRule.target_conl {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.conl d).target = .antIF ⟨a, .con A B⟩ := rfl

@[simp] lemma PrincipalRule.target_conr {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P₀, Q⟩) (d₂ : Deriv cfg ⟨R, S, ⟨a, B⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.conr d₁ d₂).target = .conIF ⟨a, .con A B⟩ := rfl

@[simp] lemma PrincipalRule.target_gcir {b : Ind} {A B : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q₀⟩) :
    (PrincipalRule.gcir hb d).target = .conEF (.gci A B) := rfl

@[simp] lemma PrincipalRule.target_exl {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.exl hb d).target = .antIF ⟨a, .ex r A⟩ := rfl

@[simp] lemma PrincipalRule.target_allr {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.allr hb d).target = .conIF ⟨a, .all r A⟩ := rfl

@[simp] lemma PrincipalRule.target_ddrr {rel : RelSym} {roles : List (Role RName)}
    {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hinj : Function.Injective f) (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q₀⟩) :
    (PrincipalRule.ddrr hsch hlen hinj hf d).target = .conEF (.rra rel roles) := rfl

@[simp] lemma PrincipalRule.target_compl (hcomp : cfg.hasComp = true) {r s : RoleExpr RName}
    {a b c : Ind} (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩)
    (d : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R₀, S, P, Q⟩) :
    (PrincipalRule.compl hcomp hb d).target = .antEF (.comp r s a c) := rfl

@[simp] lemma PrincipalRule.target_criar (hcria : cfg.hasCRIA = true) {lhs : RoleExpr RName}
    {rhs : Role RName} {a b : Ind} (hne : a ≠ b)
    (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q₀⟩) :
    (PrincipalRule.criar hcria hne ha hb d).target = .conEF (.cria lhs rhs) := rfl

@[simp] lemma PrincipalRule.target_qAtMostR (hqual : cfg.hasQualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P₀, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.qAtMostR hqual hinj hb d).target = .conIF ⟨a, .atMost n r A⟩ := rfl

@[simp] lemma PrincipalRule.target_qAtLeastL (hqual : cfg.hasQualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S₀,
        P, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.qAtLeastL hqual hinj hb d).target = .antIF ⟨a, .atLeast n r A⟩ := rfl

@[simp] lemma PrincipalRule.target_uAtMostR (hunqual : cfg.hasUnqualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        S, P₀, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.uAtMostR hunqual hinj hb d).target = .conIF ⟨a, .atMost n r .top⟩ := rfl

@[simp] lemma PrincipalRule.target_uAtLeastL (hunqual : cfg.hasUnqualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        S₀, P, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.uAtLeastL hunqual hinj hb d).target = .antIF ⟨a, .atLeast n r .top⟩ := rfl

@[simp] lemma PrincipalRule.target_ineql (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨R₀, S, P, .eq a b ::ₘ Q⟩) :
    (PrincipalRule.ineql hineq d).target = .antEF (.ineq a b) := rfl

@[simp] lemma PrincipalRule.target_ineqr (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q₀⟩) :
    (PrincipalRule.ineqr hineq d).target = .conEF (.ineq a b) := rfl

@[simp] lemma PrincipalRule.target_rnegl (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (d : Deriv cfg ⟨R₀, S, P, .role r a b ::ₘ Q⟩) :
    (PrincipalRule.rnegl hneg d).target = .antEF (.negRole r a b) := rfl

@[simp] lemma PrincipalRule.target_rnegr (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (d : Deriv cfg ⟨.role r a b ::ₘ R, S, P, Q₀⟩) :
    (PrincipalRule.rnegr hneg d).target = .conEF (.negRole r a b) := rfl

@[simp] lemma PrincipalRule.target_selfl (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨.role r a a ::ₘ R, S₀, P, Q⟩) :
    (PrincipalRule.selfl hself d).target = .antIF ⟨a, .self r⟩ := rfl

@[simp] lemma PrincipalRule.target_selfr (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨R, S, P₀, .role r a a ::ₘ Q⟩) :
    (PrincipalRule.selfr hself d).target = .conIF ⟨a, .self r⟩ := rfl

@[simp] lemma PrincipalRule.height_negl {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S₀, ⟨a, A⟩ ::ₘ P, Q⟩) :
    (PrincipalRule.negl d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_negr {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P₀, Q⟩) :
    (PrincipalRule.negr d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_disl {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S₀, P, Q⟩) (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.disl d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] lemma PrincipalRule.height_disr {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.disr d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_conl {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.conl d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_conr {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P₀, Q⟩) (d₂ : Deriv cfg ⟨R, S, ⟨a, B⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.conr d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

@[simp] lemma PrincipalRule.height_gcir {b : Ind} {A B : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q₀⟩) :
    (PrincipalRule.gcir hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_exl {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S₀, P, Q⟩) :
    (PrincipalRule.exl hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_allr {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P₀, Q⟩) :
    (PrincipalRule.allr hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_ddrr {rel : RelSym} {roles : List (Role RName)}
    {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hinj : Function.Injective f) (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q₀⟩) :
    (PrincipalRule.ddrr hsch hlen hinj hf d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_compl (hcomp : cfg.hasComp = true) {r s : RoleExpr RName}
    {a b c : Ind} (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩)
    (d : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R₀, S, P, Q⟩) :
    (PrincipalRule.compl hcomp hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_criar (hcria : cfg.hasCRIA = true) {lhs : RoleExpr RName}
    {rhs : Role RName} {a b : Ind} (hne : a ≠ b)
    (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (d : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q₀⟩) :
    (PrincipalRule.criar hcria hne ha hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_qAtMostR (hqual : cfg.hasQualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P₀, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.qAtMostR hqual hinj hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_qAtLeastL (hqual : cfg.hasQualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S₀,
        P, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.qAtLeastL hqual hinj hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_uAtMostR (hunqual : cfg.hasUnqualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        S, P₀, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.uAtMostR hunqual hinj hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_uAtLeastL (hunqual : cfg.hasUnqualNum = true) {n : ℕ}
    {r : Role RName} {a : Ind} {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        S₀, P, Multiset.ofList (ltEqList b) + Q⟩) :
    (PrincipalRule.uAtLeastL hunqual hinj hb d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_ineql (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨R₀, S, P, .eq a b ::ₘ Q⟩) :
    (PrincipalRule.ineql hineq d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_ineqr (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q₀⟩) :
    (PrincipalRule.ineqr hineq d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_rnegl (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (d : Deriv cfg ⟨R₀, S, P, .role r a b ::ₘ Q⟩) :
    (PrincipalRule.rnegl hneg d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_rnegr (hneg : cfg.hasNegRole = true) {r : Role RName}
    {a b : Ind} (d : Deriv cfg ⟨.role r a b ::ₘ R, S, P, Q₀⟩) :
    (PrincipalRule.rnegr hneg d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_selfl (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨.role r a a ::ₘ R, S₀, P, Q⟩) :
    (PrincipalRule.selfl hself d).height = d.height + 1 := rfl

@[simp] lemma PrincipalRule.height_selfr (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨R, S, P₀, .role r a a ::ₘ Q⟩) :
    (PrincipalRule.selfr hself d).height = d.height + 1 := rfl

end PrincipalRuleSimp

/-- Specification for `invertEngine`, bundling the target formula, replacement multisets,
non-passive head checks, and principal-rule obligation. -/
structure InvertSpec {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (cfg : CalcSpec RelSym) where
  /-- Target formula occurrence to erase. -/
  t : EraseTarget CName RName Ind RelSym
  /-- External formulae to add to `antEF`. -/
  addR : Multiset (ExtFormula CName RName Ind RelSym)
  /-- Internal formulae to add to `antIF`. -/
  addS : Multiset (IntFormula CName RName Ind)
  /-- Internal formulae to add to `conIF`. -/
  addP : Multiset (IntFormula CName RName Ind)
  /-- External formulae to add to `conEF`. -/
  addQ : Multiset (ExtFormula CName RName Ind RelSym)
  /-- Side condition ensuring `antIF` targets are principal only for deleting left IF rules. -/
  okAntIF : ∀ X, t = .antIF X →
    match X.concept with
    | .neg _ | .dis _ _ | .con _ _ | .ex _ _ | .atLeast _ _ _ | .self _ => True
    | _ => False
  /-- Side condition ensuring `conIF` targets are principal only for deleting right IF rules. -/
  okConIF : ∀ X, t = .conIF X →
    match X.concept with
    | .neg _ | .dis _ _ | .con _ _ | .all _ _ | .atMost _ _ _ | .self _ => True
    | _ => False
  /-- Side condition ensuring `antEF` targets are principal only for deleting left EF rules. -/
  okAntEF : ∀ F, t = .antEF F →
    match F with
    | .comp _ _ _ _ | .ineq _ _ | .negRole _ _ _ => True
    | _ => False
  /-- Side condition ensuring `conEF` targets are principal only for deleting right EF rules. -/
  okConEF : ∀ F, t = .conEF F →
    match F with
    | .gci _ _ | .rra _ _ | .cria _ _ | .ineq _ _ | .negRole _ _ _ => True
    | _ => False
  /-- Principal-rule inversion obligation when `p.target = t`. -/
  onPrincipal : ∀ {h' : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R S P Q),
    p.target = t → p.height ≤ h' →
    DerivableLe cfg h' (applyTarget t addR addS addP addQ ⟨R, S, P, Q⟩)

section Preservation

variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable {cfg : CalcSpec RelSym}

lemma mem_erase_antEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {F : ExtFormula CName RName Ind RelSym}
    (hF : F ∈ R) (hnot : ∀ F₀, spec.t = .antEF F₀ → F ≠ F₀) :
    F ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF := by
  cases ht : spec.t with
  | antEF F₀ =>
    exact Multiset.mem_add.mpr (.inr ((Multiset.mem_erase_of_ne (hnot F₀ ht)).mpr hF))
  | antIF _ | conIF _ | conEF _ => exact Multiset.mem_add.mpr (.inr hF)

lemma mem_erase_antIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hX : X ∈ S) (hnot : ∀ X₀, spec.t = .antIF X₀ → X ≠ X₀) :
    X ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF := by
  cases ht : spec.t with
  | antIF X₀ =>
    exact Multiset.mem_add.mpr (.inr ((Multiset.mem_erase_of_ne (hnot X₀ ht)).mpr hX))
  | antEF _ | conIF _ | conEF _ => exact Multiset.mem_add.mpr (.inr hX)

lemma mem_erase_conIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hX : X ∈ P) (hnot : ∀ X₀, spec.t = .conIF X₀ → X ≠ X₀) :
    X ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF := by
  cases ht : spec.t with
  | conIF X₀ =>
    exact Multiset.mem_add.mpr (.inr ((Multiset.mem_erase_of_ne (hnot X₀ ht)).mpr hX))
  | antEF _ | antIF _ | conEF _ => exact Multiset.mem_add.mpr (.inr hX)

lemma mem_erase_conEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {F : ExtFormula CName RName Ind RelSym}
    (hF : F ∈ Q) (hnot : ∀ F₀, spec.t = .conEF F₀ → F ≠ F₀) :
    F ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF := by
  cases ht : spec.t with
  | conEF F₀ =>
    exact Multiset.mem_add.mpr (.inr ((Multiset.mem_erase_of_ne (hnot F₀ ht)).mpr hF))
  | antEF _ | antIF _ | conIF _ => exact Multiset.mem_add.mpr (.inr hF)

lemma antIF_ok (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hX : X ∈ S) (hdisj : ∀ X₀, spec.t = .antIF X₀ → X ≠ X₀) :
    X ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF :=
  mem_erase_antIF spec hX hdisj

lemma conIF_ok (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {X : IntFormula CName RName Ind}
    (hX : X ∈ P) (hdisj : ∀ X₀, spec.t = .conIF X₀ → X ≠ X₀) :
    X ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF :=
  mem_erase_conIF spec hX hdisj

lemma antEF_role (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
    (hmem : .role r a b ∈ R) :
    .role r a b ∈
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF :=
  mem_erase_antEF spec hmem fun F₀ ht h => by
    have hok := spec.okAntEF F₀ ht; rw [← h] at hok; exact hok

lemma conEF_role (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
    (hmem : .role r a b ∈ Q) :
    .role r a b ∈
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF :=
  mem_erase_conEF spec hmem fun F₀ ht h => by
    have hok := spec.okConEF F₀ ht; rw [← h] at hok; exact hok

lemma antEF_eq (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind} (hmem : .eq a b ∈ R) :
    .eq a b ∈
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF :=
  mem_erase_antEF spec hmem fun F₀ ht h => by
    have hok := spec.okAntEF F₀ ht; rw [← h] at hok; exact hok

lemma conEF_eq (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind} (hmem : .eq a b ∈ Q) :
    .eq a b ∈
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF :=
  mem_erase_conEF spec hmem fun F₀ ht h => by
    have hok := spec.okConEF F₀ ht; rw [← h] at hok; exact hok

lemma antEF_of_ddAtom (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {l m : ℕ}
    {roles : List (Role RName)} {f : Fin m → Ind} {x : DDAtom l m}
    (hmem : x.evalSyntax roles f ∈ R) :
    x.evalSyntax roles f ∈
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF := by
  cases x with
  | role idx u v => rw [DDAtom.evalSyntax_role] at hmem ⊢; exact antEF_role spec hmem
  | eq u v => rw [DDAtom.evalSyntax_eq] at hmem ⊢; exact antEF_eq spec hmem

lemma antEF_of_replaceAtomic (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (hrep : ReplaceAtomicEF a b F F')
    (hmem : F ∈ R) :
    F ∈ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF := by
  cases hrep with
  | role => exact antEF_role spec hmem
  | eq => exact antEF_eq spec hmem

end Preservation

end Target

end

end Papers.arxiv_2206_09020
