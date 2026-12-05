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
public import Papers.arxiv_2206_09020.InvertibilityTarget

import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst

/-!
# Eigenvariable-Renaming Step Lemmas for `invertEngine`

Non-principal induction step lemmas for the ten eigenvariable-introducing rules of `G3ALC*`
(`gcir`, `exl`, `allr`, `ddrr`, `compl`, `criar`, `qAtMostR`, `qAtLeastL`, `uAtMostR`,
`uAtLeastL`), used by `invertEngine` in `InvertibilityEngine.lean`.

## Main declarations

- `step_gcir`, `step_exl`, `step_allr`, `step_ddrr`, `step_compl`, `step_criar`,
  `step_qAtMostR`, `step_qAtLeastL`, `step_uAtMostR`, `step_uAtLeastL`.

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

section Steps

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable {cfg : CalcSpec RelSym}

private lemma fresh_apply_antEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩)
    (hx₂ : x ∉ indsSequent ⟨F ::ₘ R, S, P, Q⟩) :
    x ∉ indsSequent
      ⟨F ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF⟩ :=
  let h := notMem_indsSequent_cons_antEF hx₂
  notMem_indsSequent_cons_antEF_intro h.1 (notMem_indsSequent_applyTarget hx₁ h.2)

private lemma fresh_apply_antIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩)
    (hx₂ : x ∉ indsSequent ⟨R, X ::ₘ S, P, Q⟩) :
    x ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF,
        X ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF⟩ :=
  let h := notMem_indsSequent_cons_antIF hx₂
  notMem_indsSequent_cons_antIF_intro h.1 (notMem_indsSequent_applyTarget hx₁ h.2)

private lemma fresh_apply_conIF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩)
    (hx₂ : x ∉ indsSequent ⟨R, S, X ::ₘ P, Q⟩) :
    x ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF,
        X ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF⟩ :=
  let h := notMem_indsSequent_cons_conIF hx₂
  notMem_indsSequent_cons_conIF_intro h.1 (notMem_indsSequent_applyTarget hx₁ h.2)

private lemma fresh_apply_conEF (spec : InvertSpec (CName := CName) (RName := RName)
    (Ind := Ind) (RelSym := RelSym) cfg)
    {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩)
    (hx₂ : x ∉ indsSequent ⟨R, S, P, F ::ₘ Q⟩) :
    x ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conIF,
        F ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩).conEF⟩ :=
  let h := notMem_indsSequent_cons_conEF hx₂
  notMem_indsSequent_cons_conEF_intro h.1 (notMem_indsSequent_applyTarget hx₁ h.2)

variable [Infinite Ind]

/-- Non-principal inversion step for `⊑_r` (`gcir`). -/
lemma step_gcir {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    {R Q₀ : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {b : Ind} {A B : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q₀⟩)
    (d₀ : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q₀⟩)
    (hm : EraseTarget.conEF (.gci A B) ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, P, .gci A B ::ₘ Q₀⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, .gci A B ::ₘ Q₀⟩) := by
  have hmem' := mem_of_ne_conEF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .gci A B ::ₘ Q₀⟩
  obtain ⟨b', hb', h₁⟩ := rename_gcir_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hb le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_cons_antIF (mem_cons_conIF hmem' _), applyTarget_cons_conIF hmem'] at h₂
  have hb_res := fresh_apply_conEF spec hb'.1 hb'.2
  rw [applyTarget_cons_conEF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.gcir hb_res) (height_gcir hb_res) hd

/-- Non-principal inversion step for `∃_l` (`exl`). -/
lemma step_exl {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩)
    (d₀ : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S₀, P, Q⟩)
    (hm : EraseTarget.antIF ⟨a, .ex r A⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩) := by
  have hmem' := mem_of_ne_antIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨a, .ex r A⟩ ::ₘ S₀, P, Q⟩
  obtain ⟨b', hb', h₁⟩ := rename_exl_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hb le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_cons_antEF (mem_cons_antIF hmem' _), applyTarget_cons_antIF hmem'] at h₂
  have hb_res := fresh_apply_antIF spec hb'.1 hb'.2
  rw [applyTarget_cons_antIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.exl hb_res) (height_exl hb_res) hd

/-- Non-principal inversion step for `∀_r` (`allr`). -/
lemma step_allr {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₀ : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
    {A : Concept CName RName Ind} (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩)
    (d₀ : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P₀, Q⟩)
    (hm : EraseTarget.conIF ⟨a, .all r A⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩) := by
  have hmem' := mem_of_ne_conIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨a, .all r A⟩ ::ₘ P₀, Q⟩
  obtain ⟨b', hb', h₁⟩ := rename_allr_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hb le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_cons_antEF (mem_cons_conIF hmem' _), applyTarget_cons_conIF hmem'] at h₂
  have hb_res := fresh_apply_conIF spec hb'.1 hb'.2
  rw [applyTarget_cons_conIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.allr hb_res) (height_allr hb_res) hd

/-- Non-principal inversion step for `DDR_r` (`ddrr`). -/
lemma step_ddrr {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    {R Q₀ : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {rel : RelSym} {roles : List (Role RName)}
    {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hinj : Function.Injective f) (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩)
    (d₀ : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q₀⟩)
    (hm : EraseTarget.conEF (.rra rel roles) ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩) := by
  have hmem' := mem_of_ne_conEF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .rra rel roles ::ₘ Q₀⟩
  obtain ⟨f', hinj', hf', h₁⟩ := rename_ddrr_step
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hinj
    (fun i => (notMem_indsSequent_cons_conEF (hf i)).2) le_rfl
  simp only [Finset.mem_union, not_or] at hf'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_add_antEF (mem_add_conEF _ hmem'), applyTarget_add_conEF hmem'] at h₂
  have hf'_res : ∀ i, f' i ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q₀⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q₀⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q₀⟩).conIF,
        .rra rel roles ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
          ⟨R, S, P, Q₀⟩).conEF⟩ :=
    fun i => fresh_apply_conEF spec (hf' i).1 (hf' i).2
  rw [applyTarget_cons_conEF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.ddrr hsch hlen hinj' hf'_res)
    (height_ddrr hsch hlen hinj' hf'_res) hd

/-- Non-principal inversion step for `∘_l` (`compl`). -/
lemma step_compl {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hcomp : cfg.hasComp = true) {R₀ Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r s : RoleExpr RName} {a b c : Ind}
    (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩)
    (d₀ : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R₀, S, P, Q⟩)
    (hm : EraseTarget.antEF (.comp r s a c) ≠ spec.t)
    (hmem : spec.t.mem ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩) := by
  have hmem' := mem_of_ne_antEF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨.comp r s a c ::ₘ R₀, S, P, Q⟩
  obtain ⟨b', hb', h₁⟩ := rename_compl_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hb le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_cons_antEF (mem_cons_antEF hmem' _), applyTarget_cons_antEF hmem'] at h₂
  have hb_res := fresh_apply_antEF spec hb'.1 hb'.2
  rw [applyTarget_cons_antEF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.compl hcomp hb_res) (height_compl hcomp hb_res) hd

/-- Non-principal inversion step for `cria_r` (`criar`). -/
lemma step_criar {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hcria : cfg.hasCRIA = true) {R Q₀ : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {lhs : RoleExpr RName} {rhs : Role RName}
    {a b : Ind} (hne : a ≠ b) (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩)
    (d₀ : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q₀⟩)
    (hm : EraseTarget.conEF (.cria lhs rhs) ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩) := by
  have hmem' := mem_of_ne_conEF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .cria lhs rhs ::ₘ Q₀⟩
  obtain ⟨a', b', hne', ha', hb', h₁⟩ := rename_criar_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl)
    hne ha hb le_rfl
  simp only [Finset.mem_union, not_or] at ha' hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_cons_antEF (mem_cons_conEF hmem' _), applyTarget_cons_conEF hmem'] at h₂
  have ha_res := fresh_apply_conEF spec ha'.1 ha'.2
  have hb_res := fresh_apply_conEF spec hb'.1 hb'.2
  rw [applyTarget_cons_conEF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.criar hcria hne' ha_res hb_res)
    (height_criar hcria hne' ha_res hb_res) hd

/-- Non-principal inversion step for `≤ n r. A_r` (`qAtMostR`). -/
lemma step_qAtMostR {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hqual : cfg.hasQualNum = true) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₀ : Multiset (IntFormula CName RName Ind)} {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P₀, Multiset.ofList (ltEqList b) + Q⟩)
    (hm : EraseTarget.conIF ⟨a, .atMost n r A⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩) := by
  have hmem' := mem_of_ne_conIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P₀, Q⟩
  have hb_if := fun i => (notMem_indsSequent_cons_conIF (hb i)).1
  obtain ⟨b', hinj', hb', h₁⟩ := rename_qualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hinj
    (fun i h => hb_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
    (fun i h => hb_if i (by
      rw [indsIF_def, Finset.mem_insert, indsConcept_atMost]; exact .inr h))
    (fun i => (notMem_indsSequent_cons_conIF (hb i)).2) le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_add_antEF (mem_add_antIF _ (mem_add_conEF _ hmem')),
    applyTarget_add_antIF (mem_add_conEF _ hmem'), applyTarget_add_conEF hmem'] at h₂
  have hb'_res : ∀ i, b' i ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).antIF,
        ⟨a, .atMost n r A⟩ ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
          ⟨R, S, P₀, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).conEF⟩ :=
    fun i => fresh_apply_conIF spec (hb' i).1 (hb' i).2
  rw [applyTarget_cons_conIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.qAtMostR hqual hinj' hb'_res)
    (height_qAtMostR hqual hinj' hb'_res) hd

/-- Non-principal inversion step for `≥ n r. A_l` (`qAtLeastL`). -/
lemma step_qAtLeastL {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hqual : cfg.hasQualNum = true) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P : Multiset (IntFormula CName RName Ind)} {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S₀,
        P, Multiset.ofList (ltEqList b) + Q⟩)
    (hm : EraseTarget.antIF ⟨a, .atLeast n r A⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩) := by
  have hmem' := mem_of_ne_antIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S₀, P, Q⟩
  have hb_if := fun i => (notMem_indsSequent_cons_antIF (hb i)).1
  obtain ⟨b', hinj', hb', h₁⟩ := rename_qualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hinj
    (fun i h => hb_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
    (fun i h => hb_if i (by
      rw [indsIF_def, Finset.mem_insert, indsConcept_atLeast]; exact .inr h))
    (fun i => (notMem_indsSequent_cons_antIF (hb i)).2) le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_add_antEF (mem_add_antIF _ (mem_add_conEF _ hmem')),
    applyTarget_add_antIF (mem_add_conEF _ hmem'), applyTarget_add_conEF hmem'] at h₂
  have hb'_res : ∀ i, b' i ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).antEF,
        ⟨a, .atLeast n r A⟩ ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
          ⟨R, S₀, P, Q⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).conEF⟩ :=
    fun i => fresh_apply_antIF spec (hb' i).1 (hb' i).2
  rw [applyTarget_cons_antIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.qAtLeastL hqual hinj' hb'_res)
    (height_qAtLeastL hqual hinj' hb'_res) hd

/-- Non-principal inversion step for `≤ n r_r` (`uAtMostR`). -/
lemma step_uAtMostR {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hunqual : cfg.hasUnqualNum = true) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P₀ : Multiset (IntFormula CName RName Ind)} {n : ℕ} {r : Role RName} {a : Ind}
    {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        S, P₀, Multiset.ofList (ltEqList b) + Q⟩)
    (hm : EraseTarget.conIF ⟨a, .atMost n r .top⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩) := by
  have hmem' := mem_of_ne_conIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P₀, Q⟩
  have hb_if := fun i => (notMem_indsSequent_cons_conIF (hb i)).1
  obtain ⟨b', hinj', hb', h₁⟩ := rename_unqualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hinj
    (fun i h => hb_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
    (fun i => (notMem_indsSequent_cons_conIF (hb i)).2) le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_add_antEF (mem_add_conEF _ hmem'), applyTarget_add_conEF hmem'] at h₂
  have hb'_res : ∀ i, b' i ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).antEF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).antIF,
        ⟨a, .atMost n r .top⟩ ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
          ⟨R, S, P₀, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P₀, Q⟩).conEF⟩ :=
    fun i => fresh_apply_conIF spec (hb' i).1 (hb' i).2
  rw [applyTarget_cons_conIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.uAtMostR hunqual hinj' hb'_res)
    (height_uAtMostR hunqual hinj' hb'_res) hd

/-- Non-principal inversion step for `≥ n r_l` (`uAtLeastL`). -/
lemma step_uAtLeastL {h m : ℕ}
    (spec : InvertSpec (CName := CName) (RName := RName) (Ind := Ind) (RelSym := RelSym) cfg)
    (ih : ∀ m' < h, ∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)},
      DerivableLe cfg m' ⟨R, S, P, Q⟩ →
      DerivableLe cfg m'
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S, P, Q⟩))
    (hunqual : cfg.hasUnqualNum = true) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S₀ P : Multiset (IntFormula CName RName Ind)} {n : ℕ} {r : Role RName} {a : Ind}
    {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩)
    (d₀ : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        S₀, P, Multiset.ofList (ltEqList b) + Q⟩)
    (hm : EraseTarget.antIF ⟨a, .atLeast n r .top⟩ ≠ spec.t)
    (hmem : spec.t.mem ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩) (hlt : d₀.height < h)
    (hd : d₀.height + 1 ≤ m) :
    DerivableLe cfg m
      (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
        ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩) := by
  have hmem' := mem_of_ne_antIF hm hmem
  let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S₀, P, Q⟩
  have hb_if := fun i => (notMem_indsSequent_cons_antIF (hb i)).1
  obtain ⟨b', hinj', hb', h₁⟩ := rename_unqualNum_premise
    (fun {s'} b' a' hs' => derivableLe_sub hs')
    (indsSequent ⟨spec.addR, spec.addS, spec.addP, spec.addQ⟩ ∪ indsSequent s_concl) hinj
    (fun i h => hb_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
    (fun i => (notMem_indsSequent_cons_antIF (hb i)).2) le_rfl
  simp only [Finset.mem_union, not_or] at hb'
  have h₂ := ih d₀.height hlt h₁
  rw [applyTarget_add_antEF (mem_add_conEF _ hmem'), applyTarget_add_conEF hmem'] at h₂
  have hb'_res : ∀ i, b' i ∉ indsSequent
      ⟨(applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).antEF,
        ⟨a, .atLeast n r .top⟩ ::ₘ (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ
          ⟨R, S₀, P, Q⟩).antIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).conIF,
        (applyTarget spec.t spec.addR spec.addS spec.addP spec.addQ ⟨R, S₀, P, Q⟩).conEF⟩ :=
    fun i => fresh_apply_antIF spec (hb' i).1 (hb' i).2
  rw [applyTarget_cons_antIF_of_ne hm]
  exact derivableLe_step₁ h₂ (Deriv.uAtLeastL hunqual hinj' hb'_res)
    (height_uAtLeastL hunqual hinj' hb'_res) hd

end Steps

end

end Papers.arxiv_2206_09020
