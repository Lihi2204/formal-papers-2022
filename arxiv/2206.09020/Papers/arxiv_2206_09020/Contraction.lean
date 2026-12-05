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
public import Papers.arxiv_2206_09020.ContractionCore

import Papers.arxiv_2206_09020.ContractionBase
import Papers.arxiv_2206_09020.StructuralBasic
import Papers.arxiv_2206_09020.StructuralSubst
import Papers.arxiv_2206_09020.InvertibilityNonDel
import Papers.arxiv_2206_09020.InvertibilityDelProp
import Papers.arxiv_2206_09020.InvertibilityDelExt

/-!
# Height-Preserving Contraction and `thm:admissible-rules` for `G3ALC*`

Height-preserving admissibility of left and right multiset contraction (`ctrl`, `ctrr`) across all
four sequent contexts (`antEF`, `antIF`, `conIF`, `conEF`) lifted from `ContractionCore`,
together with the combined `thm:admissible-rules` theorem (`admissible_rules`).

## Main declarations

- `derivableLe_ctrl_antEF`, `derivableLe_ctrl_antIF`, `derivableLe_ctrr_conIF`,
  `derivableLe_ctrr_conEF`, `derivableLe_ctrl`, `derivableLe_ctrr`, `derivable_ctrl`,
  `derivable_ctrr`: height-preserving and unbounded multiset contraction (`ctrl`, `ctrr`).
- `admissible_rules`: combined statement of `thm:admissible-rules` (i)–(iii) (general identity,
  height-preserving invertibility of all rules, and height-preserving admissibility of `sub`, `wkl`,
  `wkr`, `ctrl`, and `ctrr`).

## Source correspondence

- `body-2.tex` (`fig:structural-rules`, `thm:admissible-rules`).
- `appendix.tex` (lines 186–288).

## Formalization Notes

None in this module; contraction holds uniformly on the repaired `Deriv` calculus in
`Papers/arxiv_2206_09020/Calculus.lean` (see
`Papers/arxiv_2206_09020/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

section PublicContraction

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} {h : ℕ}
variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

/-- Height-preserving multiset contraction on `antEF`. -/
theorem derivableLe_ctrl_antEF (R' : Multiset (ExtFormula CName RName Ind RelSym))
    (hd : DerivableLe cfg h ⟨R' + (R' + R), S, P, Q⟩) :
    DerivableLe cfg h ⟨R' + R, S, P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg h ⟨M, S, P, Q⟩)
    (fun x _ h' => derivableLe_ctr_antEF x h') R' R hd

/-- Height-preserving multiset contraction on `antIF`. -/
theorem derivableLe_ctrl_antIF (S' : Multiset (IntFormula CName RName Ind))
    (hd : DerivableLe cfg h ⟨R, S' + (S' + S), P, Q⟩) :
    DerivableLe cfg h ⟨R, S' + S, P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg h ⟨R, M, P, Q⟩)
    (fun x _ h' => derivableLe_ctr_antIF x h') S' S hd

/-- Height-preserving multiset contraction on `conIF`. -/
theorem derivableLe_ctrr_conIF (P' : Multiset (IntFormula CName RName Ind))
    (hd : DerivableLe cfg h ⟨R, S, P' + (P' + P), Q⟩) :
    DerivableLe cfg h ⟨R, S, P' + P, Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg h ⟨R, S, M, Q⟩)
    (fun x _ h' => derivableLe_ctr_conIF x h') P' P hd

/-- Height-preserving multiset contraction on `conEF`. -/
theorem derivableLe_ctrr_conEF (Q' : Multiset (ExtFormula CName RName Ind RelSym))
    (hd : DerivableLe cfg h ⟨R, S, P, Q' + (Q' + Q)⟩) :
    DerivableLe cfg h ⟨R, S, P, Q' + Q⟩ :=
  multiset_dup_elim (fun M => DerivableLe cfg h ⟨R, S, P, M⟩)
    (fun x _ h' => derivableLe_ctr_conEF x h') Q' Q hd

/-- Height-preserving admissibility of left contraction (`ctrl`, `thm:admissible-rules` (iii)). -/
theorem derivableLe_ctrl {R' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S' : Multiset (IntFormula CName RName Ind)}
    (hd : DerivableLe cfg h ⟨R' + (R' + R), S' + (S' + S), P, Q⟩) :
    DerivableLe cfg h ⟨R' + R, S' + S, P, Q⟩ :=
  derivableLe_ctrl_antIF S' (derivableLe_ctrl_antEF R' hd)

/-- Height-preserving admissibility of right contraction (`ctrr`, `thm:admissible-rules` (iii)). -/
theorem derivableLe_ctrr {P' : Multiset (IntFormula CName RName Ind)}
    {Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    (hd : DerivableLe cfg h ⟨R, S, P' + (P' + P), Q' + (Q' + Q)⟩) :
    DerivableLe cfg h ⟨R, S, P' + P, Q' + Q⟩ :=
  derivableLe_ctrr_conEF Q' (derivableLe_ctrr_conIF P' hd)

/-- Admissibility of left contraction (`ctrl`). -/
theorem derivable_ctrl {R' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S' : Multiset (IntFormula CName RName Ind)}
    (hd : Derivable cfg ⟨R' + (R' + R), S' + (S' + S), P, Q⟩) :
    Derivable cfg ⟨R' + R, S' + S, P, Q⟩ := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_ctrl hd⟩

/-- Admissibility of right contraction (`ctrr`). -/
theorem derivable_ctrr {P' : Multiset (IntFormula CName RName Ind)}
    {Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    (hd : Derivable cfg ⟨R, S, P' + (P' + P), Q' + (Q' + Q)⟩) :
    Derivable cfg ⟨R, S, P' + P, Q' + Q⟩ := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_ctrr hd⟩

end PublicContraction

section AdmissibleRulesTheorem

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] [Infinite Ind]

/-- `thm:admissible-rules`: Every well-formed calculus `G3ALC*` satisfies (i) general identity
for all well-formed internal and external formulae, (ii) height-preserving invertibility of all 46
non-axiom rules, and (iii) height-preserving admissibility of `sub`, `wkl`, `wkr`, `ctrl`, and
`ctrr`. -/
theorem admissible_rules {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed) :
    -- (i) General identity
    ((∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P' : Multiset (IntFormula CName RName Ind)} {a : Ind} {P : Concept CName RName Ind},
        P.AllowedIn cfg → Derivable cfg ⟨R, ⟨a, P⟩ ::ₘ S, ⟨a, P⟩ ::ₘ P', Q⟩) ∧
      (∀ {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} {F : ExtFormula CName RName Ind RelSym},
        F.AllowedIn cfg → Derivable cfg ⟨F ::ₘ R, S, P, F ::ₘ Q⟩)) ∧
    -- (ii) Height-preserving invertibility of all rules (24 non-deleting + 22 deleting)
    ((∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ ∧ DerivableLe cfg h ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Ind) (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, ⟨b, A⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Ind) (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (roles : List (Role RName))
        (sch : DDRSchema) (f : Fin sch.varCount → Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ →
        ∀ i : Fin sch.con.length,
          DerivableLe cfg h ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r s : RoleExpr RName) (a b c : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, mkRoleAtom r a b ::ₘ Q⟩ ∧
          DerivableLe cfg h ⟨R, S, P, mkRoleAtom s b c ::ₘ Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (lhs : RoleExpr RName) (rhs : Role RName)
        (a b : Ind), DerivableLe cfg h ⟨R, S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, mkRoleAtom lhs a b ::ₘ Q⟩ ∧
          DerivableLe cfg h ⟨.role rhs a b ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.eq a b ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, P, .eq a b ::ₘ Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, ⟨b, .nominal b⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.role (.inv r) b a ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.role r b a ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, P, .role (.inv r) b a ::ₘ Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, P, .role r b a ::ₘ Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (A : Concept CName RName Ind)
        (b : Fin (n + 1) → Ind), DerivableLe cfg h ⟨R, S, P, Q⟩ →
        (∀ i : Fin (n + 1), DerivableLe cfg h ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩) ∧
          (∀ i j : Fin (n + 1), i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (A : Concept CName RName Ind)
        (b : Fin n → Ind), DerivableLe cfg h ⟨R, S, P, Q⟩ →
        (∀ i : Fin n, DerivableLe cfg h ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩) ∧
          (∀ i j : Fin n, i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Fin (n + 1) → Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ →
        ∀ i j : Fin (n + 1), i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Fin n → Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ →
        ∀ i j : Fin n, i < j → DerivableLe cfg h ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.eq a a ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b c : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.eq b c ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Ind) (C : CName),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, ⟨b, .atom C⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (F' : ExtFormula CName RName Ind RelSym),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨F' ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨.role .univ a b ::ₘ R, S, P, Q⟩)) ∧
    ((∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, ⟨a, .neg A⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .neg A⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩ ∧ DerivableLe cfg h ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .dis A B⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, ⟨a, .con A B⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩ ∧ DerivableLe cfg h ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (b : Ind) (A B : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, P, .gci A B ::ₘ Q⟩ →
        DerivableLe cfg h ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind)
        (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind)
        (A : Concept CName RName Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} {rel : RelSym} {roles : List (Role RName)}
        {sch : DDRSchema}, cfg.ddrSchema rel = some sch → roles.length = sch.roleArity →
        ∀ f : Fin sch.varCount → Ind,
        DerivableLe cfg h ⟨R, S, P, .rra rel roles ::ₘ Q⟩ →
        DerivableLe cfg h ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
          Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasComp = true →
        ∀ (r s : RoleExpr RName) (a b c : Ind),
        DerivableLe cfg h ⟨.comp r s a c ::ₘ R, S, P, Q⟩ →
        DerivableLe cfg h ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasCRIA = true →
        ∀ (lhs : RoleExpr RName) (rhs : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩ →
        DerivableLe cfg h ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasQualNum = true →
        ∀ (r : Role RName) (a : Ind) (A : Concept CName RName Ind) (b : Fin (n + 1) → Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h
          ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
            Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
            P, Multiset.ofList (ltEqList b) + Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasQualNum = true →
        ∀ (r : Role RName) (a : Ind) (A : Concept CName RName Ind) (b : Fin n → Ind),
        DerivableLe cfg h ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h
          ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
            Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S,
            P, Multiset.ofList (ltEqList b) + Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasUnqualNum = true →
        ∀ (r : Role RName) (a : Ind) (b : Fin (n + 1) → Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h
          ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
            S, P, Multiset.ofList (ltEqList b) + Q⟩) ∧
      (∀ {h n : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)}, cfg.hasUnqualNum = true →
        ∀ (r : Role RName) (a : Ind) (b : Fin n → Ind),
        DerivableLe cfg h ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h
          ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
            S, P, Multiset.ofList (ltEqList b) + Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a b : Ind),
        DerivableLe cfg h ⟨.ineq a b ::ₘ R, S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, .eq a b ::ₘ Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, .ineq a b ::ₘ Q⟩ →
        DerivableLe cfg h ⟨.eq a b ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨.negRole r a b ::ₘ R, S, P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, .role r a b ::ₘ Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a b : Ind),
        DerivableLe cfg h ⟨R, S, P, .negRole r a b ::ₘ Q⟩ →
        DerivableLe cfg h ⟨.role r a b ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a : Ind),
        DerivableLe cfg h ⟨R, ⟨a, .self r⟩ ::ₘ S, P, Q⟩ →
        DerivableLe cfg h ⟨.role r a a ::ₘ R, S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P : Multiset (IntFormula CName RName Ind)} (r : Role RName) (a : Ind),
        DerivableLe cfg h ⟨R, S, ⟨a, .self r⟩ ::ₘ P, Q⟩ →
        DerivableLe cfg h ⟨R, S, P, .role r a a ::ₘ Q⟩)) ∧
    -- (iii) Height-preserving admissibility of sub, wkl, wkr, ctrl, ctrr
    ((∀ {h : ℕ} {s : Sequent CName RName Ind RelSym} {b a : Ind},
        DerivableLe cfg h s → DerivableLe cfg h (substSequent b a s)) ∧
      (∀ {h : ℕ} {R Q R' : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P S' : Multiset (IntFormula CName RName Ind)},
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R' + R, S' + S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q Q' : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P P' : Multiset (IntFormula CName RName Ind)},
        DerivableLe cfg h ⟨R, S, P, Q⟩ → DerivableLe cfg h ⟨R, S, P' + P, Q' + Q⟩) ∧
      (∀ {h : ℕ} {R Q R' : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P S' : Multiset (IntFormula CName RName Ind)},
        DerivableLe cfg h ⟨R' + (R' + R), S' + (S' + S), P, Q⟩ →
        DerivableLe cfg h ⟨R' + R, S' + S, P, Q⟩) ∧
      (∀ {h : ℕ} {R Q Q' : Multiset (ExtFormula CName RName Ind RelSym)}
        {S P P' : Multiset (IntFormula CName RName Ind)},
        DerivableLe cfg h ⟨R, S, P' + (P' + P), Q' + (Q' + Q)⟩ →
        DerivableLe cfg h ⟨R, S, P' + P, Q' + Q⟩)) :=
  ⟨⟨fun hP => derivable_id_if hwf hP, fun hF => derivable_id_ef hwf hF⟩,
    ⟨fun a hd => invertLe_botr a hd, fun a hd => invertLe_topl a hd,
      fun a A B hd => invertLe_gcil a A B hd, fun b A hd => invertLe_exr b A hd,
      fun b A hd => invertLe_alll b A hd, fun roles sch f hd => invertLe_ddrl roles sch f hd,
      fun r s a b c hd => invertLe_compr r s a b c hd,
      fun lhs rhs a b hd => invertLe_crial lhs rhs a b hd,
      fun a b hd => invertLe_noml a b hd, fun a b hd => invertLe_nomr a b hd,
      fun b hd => invertLe_nomlii b hd, fun r a b hd => invertLe_invi r a b hd,
      fun r a b hd => invertLe_invii r a b hd, fun r a b hd => invertLe_inviii r a b hd,
      fun r a b hd => invertLe_inviv r a b hd, fun A b hd => invertLe_qAtMostL A b hd,
      fun A b hd => invertLe_qAtLeastR A b hd, fun b hd => invertLe_uAtMostL b hd,
      fun b hd => invertLe_uAtLeastR b hd, fun a hd => invertLe_eql a hd,
      fun b c hd => invertLe_eqeucl b c hd, fun b C hd => invertLe_eqrepli b C hd,
      fun F' hd => invertLe_eqreplii F' hd, fun a b hd => invertLe_univl a b hd⟩,
    ⟨fun a A hd => invertLe_negl a A hd, fun a A hd => invertLe_negr a A hd,
      fun a A B hd => invertLe_disl a A B hd, fun a A B hd => invertLe_disr a A B hd,
      fun a A B hd => invertLe_conl a A B hd, fun a A B hd => invertLe_conr a A B hd,
      fun b A B hd => invertLe_gcir b A B hd, fun r a b A hd => invertLe_exl r a b A hd,
      fun r a b A hd => invertLe_allr r a b A hd,
      fun hsch hlen f hd => invertLe_ddrr hsch hlen f hd,
      fun hcomp r s a b c hd => invertLe_compl hcomp r s a b c hd,
      fun hcria lhs rhs a b hd => invertLe_criar hcria lhs rhs a b hd,
      fun hqual r a A b hd => invertLe_qAtMostR hqual r a A b hd,
      fun hqual r a A b hd => invertLe_qAtLeastL hqual r a A b hd,
      fun hunqual r a b hd => invertLe_uAtMostR hunqual r a b hd,
      fun hunqual r a b hd => invertLe_uAtLeastL hunqual r a b hd,
      fun a b hd => invertLe_ineql a b hd, fun a b hd => invertLe_ineqr a b hd,
      fun r a b hd => invertLe_rnegl r a b hd, fun r a b hd => invertLe_rnegr r a b hd,
      fun r a hd => invertLe_selfl r a hd, fun r a hd => invertLe_selfr r a hd⟩,
    ⟨fun hd => derivableLe_sub hd, fun hd => derivableLe_wkl hd, fun hd => derivableLe_wkr hd,
      fun hd => derivableLe_ctrl hd, fun hd => derivableLe_ctrr hd⟩⟩

end AdmissibleRulesTheorem

end

end Papers.arxiv_2206_09020
