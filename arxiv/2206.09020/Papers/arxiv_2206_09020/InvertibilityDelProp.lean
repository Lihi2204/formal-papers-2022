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

import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst
import Papers.arxiv_2206_09020.InvertibilityTarget
import Papers.arxiv_2206_09020.InvertibilityEngine

/-!
# Height-Preserving Invertibility of Deleting Propositional, GCI, Quantifier, and DDR Rules

Height-preserving invertibility (`DerivableLe cfg h concl → DerivableLe cfg h prem`) for the
deleting propositional (`¬`, `⊔`, `⊓`), GCI (`⊑_r`), quantifier (`∃_l`, `∀_r`), and descriptive
definitional (`DDR_r`) rules of `G3ALC*` (`thm:admissible-rules` (ii)), derived via `invertEngine`.

## Main declarations

- `invertLe_negl`, `invertLe_negr`, `invertLe_disl_left`, `invertLe_disl_right`, `invertLe_disl`,
  `invertLe_disr`, `invertLe_conl`, `invertLe_conr_left`, `invertLe_conr_right`, `invertLe_conr`,
  `invertLe_gcir`, `invertLe_exl`, `invertLe_allr`, `invertLe_ddrr`.

## Source correspondence

- `body-2.tex` (`thm:admissible-rules` (ii)) and
  `appendix.tex` (lines 278–280).

## Formalization Notes

None in this module; all proofs operate on the repaired `Deriv` calculus in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section DeletingProp

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

private lemma run_antIF [DecidableEq CName] [DecidableEq RName]
    (X : IntFormula CName RName Ind)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .ex _ _ | .atLeast _ _ _ | .self _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .antIF X → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S'.erase X, addP + P', addQ + Q'⟩)
    (hd : DerivableLe cfg h ⟨R, X ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .antIF X
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX; exact hok
      okConIF := fun X₀ hX => by cases hX
      okAntEF := fun F hF => by cases hF
      okConEF := fun F hF => by cases hF
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_antIF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_antIF, Multiset.erase_cons_head] using res

private lemma run_conIF [DecidableEq CName] [DecidableEq RName]
    (X : IntFormula CName RName Ind)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match X.concept with
      | .neg _ | .dis _ _ | .con _ _ | .all _ _ | .atMost _ _ _ | .self _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .conIF X → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S', addP + P'.erase X, addQ + Q'⟩)
    (hd : DerivableLe cfg h ⟨R, S, X ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .conIF X
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX
      okConIF := fun X₀ hX => by cases hX; exact hok
      okAntEF := fun F hF => by cases hF
      okConEF := fun F hF => by cases hF
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_conIF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_conIF, Multiset.erase_cons_head] using res

private lemma run_conEF [DecidableEq CName] [DecidableEq RName] [DecidableEq RelSym]
    (F : ExtFormula CName RName Ind RelSym)
    (addR addQ : Multiset (ExtFormula CName RName Ind RelSym))
    (addS addP : Multiset (IntFormula CName RName Ind))
    (hok : match F with
      | .gci _ _ | .rra _ _ | .cria _ _ | .ineq _ _ | .negRole _ _ _ => True
      | _ => False)
    (hon : ∀ {h' : ℕ} {R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
      {S' P' : Multiset (IntFormula CName RName Ind)} (p : PrincipalRule cfg R' S' P' Q'),
      p.target = .conEF F → p.height ≤ h' →
      DerivableLe cfg h' ⟨addR + R', addS + S', addP + P', addQ + Q'.erase F⟩)
    (hd : DerivableLe cfg h ⟨R, S, P, F ::ₘ Q⟩) :
    DerivableLe cfg h ⟨addR + R, addS + S, addP + P, addQ + Q⟩ := by
  classical
  have res := invertEngine (cfg := cfg)
    { t := .conEF F
      addR := addR, addS := addS, addP := addP, addQ := addQ
      okAntIF := fun X₀ hX => by cases hX
      okConIF := fun X₀ hX => by cases hX
      okAntEF := fun F₀ hF => by cases hF
      okConEF := fun F₀ hF => by cases hF; exact hok
      onPrincipal := fun p hm hh => by
        rw [applyTarget_def, EraseTarget.erase_conEF]
        exact hon p hm hh } hd
  simpa only [applyTarget_def, EraseTarget.erase_conEF, Multiset.erase_cons_head] using res

/-- Height-preserving invertibility of left negation (`¬_l`). -/
theorem invertLe_negl (a : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .neg A⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antIF ⟨a, .neg A⟩ 0 0 0 {⟨a, A⟩} trivial (fun p hm hh => by
      cases p with
      | negl d₀ =>
        simp only [PrincipalRule.target_negl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.neg.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right negation (`¬_r`). -/
theorem invertLe_negr (a : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .neg A⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conIF ⟨a, .neg A⟩ 0 0 {⟨a, A⟩} 0 trivial (fun p hm hh => by
      cases p with
      | negr d₀ =>
        simp only [PrincipalRule.target_negr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.neg.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left disjunction (`⊔_l`), first premise. -/
theorem invertLe_disl_left (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antIF ⟨a, .dis A B⟩ 0 0 {⟨a, A⟩} 0 trivial (fun p hm hh => by
      cases p with
      | disl d₁ _ =>
        simp only [PrincipalRule.target_disl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.dis.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₁.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left disjunction (`⊔_l`), second premise. -/
theorem invertLe_disl_right (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antIF ⟨a, .dis A B⟩ 0 0 {⟨a, B⟩} 0 trivial (fun p hm hh => by
      cases p with
      | disl _ d₂ =>
        simp only [PrincipalRule.target_disl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.dis.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₂.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left disjunction (`⊔_l`). -/
theorem invertLe_disl (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩ ∧
      DerivableLe cfg h ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩ :=
  ⟨invertLe_disl_left a A B hd, invertLe_disl_right a A B hd⟩

/-- Height-preserving invertibility of right disjunction (`⊔_r`). -/
theorem invertLe_disr (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .dis A B⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.cons_add, Multiset.singleton_add] using
    run_conIF ⟨a, .dis A B⟩ 0 0 0 (⟨a, A⟩ ::ₘ {⟨a, B⟩}) trivial (fun p hm hh => by
      cases p with
      | disr d₀ =>
        simp only [PrincipalRule.target_disr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.dis.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.cons_add,
          Multiset.singleton_add] using derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left conjunction (`⊓_l`). -/
theorem invertLe_conl (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .con A B⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.cons_add, Multiset.singleton_add] using
    run_antIF ⟨a, .con A B⟩ 0 0 (⟨a, A⟩ ::ₘ {⟨a, B⟩}) 0 trivial (fun p hm hh => by
      cases p with
      | conl d₀ =>
        simp only [PrincipalRule.target_conl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.con.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.cons_add,
          Multiset.singleton_add] using derivableLe_mono (by simp at hh; omega) d₀.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right conjunction (`⊓_r`), first premise. -/
theorem invertLe_conr_left (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conIF ⟨a, .con A B⟩ 0 0 0 {⟨a, A⟩} trivial (fun p hm hh => by
      cases p with
      | conr d₁ _ =>
        simp only [PrincipalRule.target_conr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.con.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₁.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right conjunction (`⊓_r`), second premise. -/
theorem invertLe_conr_right (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conIF ⟨a, .con A B⟩ 0 0 0 {⟨a, B⟩} trivial (fun p hm hh => by
      cases p with
      | conr _ d₂ =>
        simp only [PrincipalRule.target_conr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.con.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) d₂.toDerivableLe
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right conjunction (`⊓_r`). -/
theorem invertLe_conr (a : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ ∧
      DerivableLe cfg h ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩ :=
  ⟨invertLe_conr_left a A B hd, invertLe_conr_right a A B hd⟩

/-- Height-preserving invertibility of right GCI introduction (`⊑_r`) for arbitrary `b`. -/
theorem invertLe_gcir (b : Ind) (A B : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, .gci A B ::ₘ Q⟩) :
    DerivableLe cfg h ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conEF (.gci A B) 0 0 {⟨b, A⟩} {⟨b, B⟩} trivial (fun p hm hh => by
      cases p with
      | @gcir R' Q₀ S' P' b₀ A₀ B₀ hb₀ d₀ =>
        simp only [PrincipalRule.target_gcir, EraseTarget.conEF.injEq, ExtFormula.gci.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        obtain ⟨hb_ef, hb_base⟩ := notMem_indsSequent_cons_conEF hb₀
        simp only [indsEF_gci, Finset.mem_union, not_or] at hb_ef
        obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := b) hb_base
        have hsub := derivableLe_sub (b := b) (a := b₀) d₀.toDerivableLe
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substIF_mk, substIF_mk,
          substInd_self, substConcept_of_notMem hb_ef.1, substConcept_of_notMem hb_ef.2,
          hR, hS, hP, hQ] at hsub
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) hsub
      | _ => simp at hm) hd

/-- Height-preserving invertibility of left existential restriction (`∃_l`) for arbitrary `b`. -/
theorem invertLe_exl (r : Role RName) (a b : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩) :
    DerivableLe cfg h ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S, P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_antIF ⟨a, .ex r A⟩ {.role r a b} 0 {⟨b, A⟩} 0 trivial (fun p hm hh => by
      cases p with
      | @exl R' Q' S₀ P' r₀ a₀ b₀ A₀ hb₀ d₀ =>
        simp only [PrincipalRule.target_exl, EraseTarget.antIF.injEq, IntFormula.mk.injEq,
          Concept.ex.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hb_if, hb_base⟩ := notMem_indsSequent_cons_antIF hb₀
        simp only [indsIF_def, indsConcept_ex, Finset.mem_insert, not_or] at hb_if
        obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := b) hb_base
        have hsub := derivableLe_sub (b := b) (a := b₀) d₀.toDerivableLe
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
          substInd_self, substInd_of_ne (Ne.symm hb_if.1), substConcept_of_notMem hb_if.2,
          hR, hS, hP, hQ] at hsub
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) hsub
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right universal restriction (`∀_r`) for arbitrary `b`. -/
theorem invertLe_allr (r : Role RName) (a b : Ind) (A : Concept CName RName Ind)
    (hd : DerivableLe cfg h ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩) :
    DerivableLe cfg h ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P, Q⟩ := by
  classical
  simpa only [zero_add, Multiset.singleton_add] using
    run_conIF ⟨a, .all r A⟩ {.role r a b} 0 0 {⟨b, A⟩} trivial (fun p hm hh => by
      cases p with
      | @allr R' Q' S' P₀ r₀ a₀ b₀ A₀ hb₀ d₀ =>
        simp only [PrincipalRule.target_allr, EraseTarget.conIF.injEq, IntFormula.mk.injEq,
          Concept.all.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hb_if, hb_base⟩ := notMem_indsSequent_cons_conIF hb₀
        simp only [indsIF_def, indsConcept_all, Finset.mem_insert, not_or] at hb_if
        obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := b) hb_base
        have hsub := derivableLe_sub (b := b) (a := b₀) d₀.toDerivableLe
        rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
          substInd_self, substInd_of_ne (Ne.symm hb_if.1), substConcept_of_notMem hb_if.2,
          hR, hS, hP, hQ] at hsub
        simpa only [Multiset.erase_cons_head, zero_add, Multiset.singleton_add] using
          derivableLe_mono (by simp at hh; omega) hsub
      | _ => simp at hm) hd

/-- Height-preserving invertibility of right descriptive definitional rules (`DDR_r`). -/
theorem invertLe_ddrr {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    (hsch : cfg.ddrSchema rel = some sch) (_hlen : roles.length = sch.roleArity)
    (f : Fin sch.varCount → Ind)
    (hd : DerivableLe cfg h ⟨R, S, P, .rra rel roles ::ₘ Q⟩) :
    DerivableLe cfg h ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩ := by
  classical
  simpa only [zero_add] using
    run_conEF (.rra rel roles)
      (Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)))
      (Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f))) 0 0 trivial
      (fun {h'} {R' Q' S' P'} p hm hh => by
      cases p with
      | @ddrr _ Q₀ _ _ rel₀ roles₀ sch₀ f₀ hsch₀ _ hinj₀ hf₀ d₀ =>
        have hle : d₀.height ≤ h' := by simp at hh; omega
        simp only [PrincipalRule.target_ddrr, EraseTarget.conEF.injEq, ExtFormula.rra.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        have hsch_eq : sch₀ = sch := Option.some.inj (hsch₀.symm.trans hsch)
        subst hsch_eq
        obtain ⟨f', hinj', hf', h1⟩ := rename_ddrr_step
          (fun {s'} b' a' hs' => derivableLe_sub hs')
          (indsSequent ⟨R', S', P', Q₀⟩ ∪ Finset.univ.image f) hinj₀
          (fun i => (notMem_indsSequent_cons_conEF (hf₀ i)).2) le_rfl
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists] at hf'
        have hdisj : ∀ i j, f i ≠ f' j := fun i j h => (hf' j).2 i h
        obtain ⟨_, _, _, hQ⟩ := substSequentList_base_parts f f' (fun i => (hf' i).1)
        have h2 := derivableLe_sub_list (fun {s'} b' a' hs' => derivableLe_sub hs')
          (List.ofFn fun i => (f i, f' i)) h1
        rw [substSequentList_mk] at h2
        simp only [Multiset.map_add, Multiset.map_coe, hQ,
          map_substEFList_evalSyntax f f' hinj' hdisj] at h2
        obtain ⟨hR, hS, hP, _⟩ := substSequentList_base_parts f f' (fun i => (hf' i).1)
        rw [hR, hS, hP] at h2
        simpa only [Multiset.erase_cons_head, zero_add] using derivableLe_mono hle h2
      | _ => simp at hm) hd

end DeletingProp

end

end Papers.arxiv_2206_09020
