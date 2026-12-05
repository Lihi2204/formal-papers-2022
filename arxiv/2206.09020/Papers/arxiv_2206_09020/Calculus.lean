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

public import Papers.arxiv_2206_09020.Syntax
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

/-!
# Repaired `G3ALC*` Sequent Calculus, Proof Height, and Closure Condition

Formalization of the modular labelled sequent calculus `G3ALC*` for expressive description logics,
incorporating the exact soundness/completeness/invertibility repairs documented in
`Papers/arxiv_2206_09020/README.md#formalization-notes`.

## Main declarations

- `ltEqList`: finite list of pairwise equalities `b i ≈ b j` for `i < j`, used in number
  restriction rules, together with `mem_ltEqList_iff`, `ltEqList_map_substEF`,
  `indsEF_ltEqList`, and `ltEqList_allowedIn`.
- `Deriv`: inductive proof trees for `G3ALC*` parameterized by `cfg : CalcSpec RelSym`, using
  multiset membership `∈` in all axioms and non-deleting rules so weakening, substitution,
  contraction, and invertibility behave uniformly and the DDR closure condition holds natively.
- `Deriv.height`: longest-branch derivation height (`0` at axioms) with `@[simp]` equations and
  strict/non-strict height-bound lemmas for indexed premise families.
- `Derivable`, `DerivableLe`: derivability and height-bounded derivability predicates.
- `functClosureRule`: derivation of the contracted functionality DDR closure-condition instance
  (`appendix.tex:4-25`) via `Deriv.ddrl`.

## Source correspondence

- `body-2.tex`: `G3ALC` (Fig. 1), descriptive definitional rules
  (`ddrl`, `ddrr`), closure condition, and all extensions (`∘`, `cria`, `{b}`, `inv`, `N`, `Q`,
  `≈`, `≉`, `¬R`, `U`, `Self`).
- `appendix.tex` (lines 4–25): functionality DDR closure example.

## Formalization Notes

Four compiled-source rule bugs in `body-2.tex` and `appendix.tex` are repaired directly in `Deriv`
(`gcil` 2-premise keeping `.gci`; `qAtLeastR`/`uAtLeastR` `1 ≤ i < j ≤ n` keeping `a : ≥ n r. P`;
`eqrepli` atomic concepts only; `eqreplii` `ReplaceAtomicEF`); see
`Papers/arxiv_2206_09020/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Pairwise Inequality Disjunction Helper (`ltEqList`) -/

section LtEqList

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- List of pairwise equality atoms `b i ≈ b j` over all `i < j` in `Fin k`. -/
def ltEqList {k : ℕ} (b : Fin k → Ind) : List (ExtFormula CName RName Ind RelSym) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map fun j => .eq (b i) (b j)

lemma ltEqList_def {k : ℕ} (b : Fin k → Ind) :
    (ltEqList b : List (ExtFormula CName RName Ind RelSym)) =
      (List.finRange k).flatMap fun i =>
        ((List.finRange k).filter (fun j => decide (i < j))).map fun j => .eq (b i) (b j) := by
  unfold ltEqList; rfl

@[simp]
lemma mem_ltEqList_iff {k : ℕ} {b : Fin k → Ind} {F : ExtFormula CName RName Ind RelSym} :
    F ∈ ltEqList b ↔ ∃ i j : Fin k, i < j ∧ F = .eq (b i) (b j) := by
  rw [ltEqList_def]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, hij, rfl⟩

@[simp]
lemma ltEqList_map_substEF [DecidableEq Ind] (c d : Ind) {k : ℕ} (b : Fin k → Ind) :
    (ltEqList (CName := CName) (RName := RName) (RelSym := RelSym) b).map (substEF c d) =
      ltEqList (fun i => substInd c d (b i)) := by
  simp only [ltEqList_def, List.map_flatMap, List.map_map]
  congr 1
  ext i
  simp [Function.comp_def]

lemma indsEF_ltEqList [DecidableEq Ind] {k : ℕ} (b : Fin k → Ind) :
    ∀ (F : ExtFormula CName RName Ind RelSym),
      F ∈ ltEqList b → indsEF F ⊆ Finset.univ.image b := by
  intro F hF x hx
  rw [mem_ltEqList_iff] at hF
  rcases hF with ⟨i, j, _, rfl⟩
  simp only [indsEF_eq, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image_of_mem b (Finset.mem_univ i)
  · exact Finset.mem_image_of_mem b (Finset.mem_univ j)

lemma ltEqList_allowedIn {cfg : CalcSpec RelSym} (heq : cfg.hasEq = true)
    {k : ℕ} (b : Fin k → Ind) :
    ∀ (F : ExtFormula CName RName Ind RelSym), F ∈ ltEqList b → F.AllowedIn cfg := by
  intro F hF
  rw [mem_ltEqList_iff] at hF
  rcases hF with ⟨i, j, _, rfl⟩
  simp [heq]

end LtEqList

/-! ### Repaired `G3ALC*` Sequent Calculus (`Deriv`) -/

/-- Repaired `G3ALC*` sequent derivations parameterized by calculus profile `cfg`. -/
inductive Deriv {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] (cfg : CalcSpec RelSym) :
    Sequent CName RName Ind RelSym → Type (max u₁ u₂ u₃ u₄)
  /-- Initial concept axiom `idc`: `a : C` in both antecedent and consequent. -/
  | idc {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {C : CName}
      (hL : ⟨a, .atom C⟩ ∈ S) (hR : ⟨a, .atom C⟩ ∈ P) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Initial role axiom `idrRole`: `r(a, b)` in both `R` and `Q`. -/
  | idrRole {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (hL : .role r a b ∈ R) (hR : .role r a b ∈ Q) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Initial equality axiom `idrEq`: `a ≈ b` in both `R` and `Q`. -/
  | idrEq (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (hL : .eq a b ∈ R) (hR : .eq a b ∈ Q) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Initial bottom axiom `botl`: `a : ⊥` in antecedent. -/
  | botl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (h : ⟨a, .bot⟩ ∈ S) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Initial top axiom `topr`: `a : ⊤` in consequent. -/
  | topr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (h : ⟨a, .top⟩ ∈ P) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right bottom introduction (`⊥_r`). -/
  | botr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (d : Deriv cfg ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left top introduction (`⊤_l`). -/
  | topl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (d : Deriv cfg ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left negation (`¬_l`). -/
  | negl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A : Concept CName RName Ind}
      (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, ⟨a, .neg A⟩ ::ₘ S, P, Q⟩
  /-- Right negation (`¬_r`). -/
  | negr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A : Concept CName RName Ind}
      (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .neg A⟩ ::ₘ P, Q⟩
  /-- Left disjunction (`⊔_l`). -/
  | disl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A B : Concept CName RName Ind}
      (d₁ : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩)
      (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩
  /-- Right disjunction (`⊔_r`). -/
  | disr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A B : Concept CName RName Ind}
      (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .dis A B⟩ ::ₘ P, Q⟩
  /-- Left conjunction (`⊓_l`). -/
  | conl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A B : Concept CName RName Ind}
      (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, ⟨a, .con A B⟩ ::ₘ S, P, Q⟩
  /-- Right conjunction (`⊓_r`). -/
  | conr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A B : Concept CName RName Ind}
      (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩)
      (d₂ : Deriv cfg ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩
  /-- Repaired two-premise left GCI rule (`⊑_l`) keeping `A ⊑ B` in `R`. -/
  | gcil {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind} {A B : Concept CName RName Ind}
      (hgci : .gci A B ∈ R)
      (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩)
      (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right GCI introduction (`⊑_r`) with eigenvariable `b`. -/
  | gcir {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {b : Ind} {A B : Concept CName RName Ind}
      (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q⟩)
      (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, P, .gci A B ::ₘ Q⟩
  /-- Left existential restriction (`∃_l`) with eigenvariable `b`. -/
  | exl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      {A : Concept CName RName Ind}
      (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩)
      (d : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩
  /-- Right existential restriction (`∃_r`) keeping `r(a, b)` and `a : ∃ r. A`. -/
  | exr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      {A : Concept CName RName Ind}
      (hr : .role r a b ∈ R) (hA : ⟨a, .ex r A⟩ ∈ P)
      (d : Deriv cfg ⟨R, S, ⟨b, A⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left universal restriction (`∀_l`) keeping `r(a, b)` and `a : ∀ r. A`. -/
  | alll {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      {A : Concept CName RName Ind}
      (hr : .role r a b ∈ R) (hA : ⟨a, .all r A⟩ ∈ S)
      (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right universal restriction (`∀_r`) with eigenvariable `b`. -/
  | allr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      {A : Concept CName RName Ind}
      (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩)
      (d : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P, Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩
  /-- Left descriptive definitional rule (`DDR_l`) with built-in closure condition via `∈ R`. -/
  | ddrl {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
      (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
      (hrra : .rra rel roles ∈ R) (hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ R)
      (d : (i : Fin sch.con.length) →
        Deriv cfg ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right descriptive definitional rule (`DDR_r`) with injective eigenvariable tuple `f`. -/
  | ddrr {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
      (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
      (hinj : Function.Injective f)
      (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q⟩)
      (d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
        Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩) :
      Deriv cfg ⟨R, S, P, .rra rel roles ::ₘ Q⟩
  /-- Left role composition (`∘_l`) with eigenvariable `b`. -/
  | compl (hcomp : cfg.hasComp = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {r s : RoleExpr RName} {a b c : Ind}
      (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R, S, P, Q⟩)
      (d : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨.comp r s a c ::ₘ R, S, P, Q⟩
  /-- Right role composition (`∘_r`) keeping `(r ∘ s)(a, c)` in `Q`. -/
  | compr (hcomp : cfg.hasComp = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {r s : RoleExpr RName} {a b c : Ind}
      (hr : .comp r s a c ∈ Q)
      (d₁ : Deriv cfg ⟨R, S, P, mkRoleAtom r a b ::ₘ Q⟩)
      (d₂ : Deriv cfg ⟨R, S, P, mkRoleAtom s b c ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left complex role inclusion (`cria_l`) keeping `lhs ⊑ rhs` in `R`. -/
  | crial (hcria : cfg.hasCRIA = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {lhs : RoleExpr RName} {rhs : Role RName} {a b : Ind}
      (hloc : .cria lhs rhs ∈ R)
      (d₁ : Deriv cfg ⟨R, S, P, mkRoleAtom lhs a b ::ₘ Q⟩)
      (d₂ : Deriv cfg ⟨.role rhs a b ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right complex role inclusion (`cria_r`) with distinct eigenvariables `a ≠ b`. -/
  | criar (hcria : cfg.hasCRIA = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {lhs : RoleExpr RName} {rhs : Role RName} {a b : Ind}
      (hne : a ≠ b)
      (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
      (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
      (d : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩
  /-- First left nominal rule (`{b}_l^1`) keeping `a : {b}` in `S`. -/
  | noml (hnom : cfg.hasNom = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (ha : ⟨a, .nominal b⟩ ∈ S)
      (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- First right nominal rule (`{b}_r^1`) keeping `a : {b}` in `P`. -/
  | nomr (hnom : cfg.hasNom = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (ha : ⟨a, .nominal b⟩ ∈ P)
      (d : Deriv cfg ⟨R, S, P, .eq a b ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Second left nominal rule (`{b}_l^2`). -/
  | nomlii (hnom : cfg.hasNom = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {b : Ind}
      (d : Deriv cfg ⟨R, ⟨b, .nominal b⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Second right nominal axiom (`{b}_r^2`). -/
  | nomrii (hnom : cfg.hasNom = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {b : Ind}
      (h : ⟨b, .nominal b⟩ ∈ P) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- First left inverse-role rule (`inv_l^1`) keeping `r(a, b)` in `R`. -/
  | invi (hinv : cfg.hasInv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (hr : .role r a b ∈ R)
      (d : Deriv cfg ⟨.role (.inv r) b a ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Second left inverse-role rule (`inv_l^2`) keeping `r⁻(a, b)` in `R`. -/
  | invii (hinv : cfg.hasInv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (hr : .role (.inv r) a b ∈ R)
      (d : Deriv cfg ⟨.role r b a ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- First right inverse-role rule (`inv_r^1`) keeping `r(a, b)` in `Q`. -/
  | inviii (hinv : cfg.hasInv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (hr : .role r a b ∈ Q)
      (d : Deriv cfg ⟨R, S, P, .role (.inv r) b a ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Second right inverse-role rule (`inv_r^2`) keeping `r⁻(a, b)` in `Q`. -/
  | inviv (hinv : cfg.hasInv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (hr : .role (.inv r) a b ∈ Q)
      (d : Deriv cfg ⟨R, S, P, .role r b a ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left qualified at-most rule (`≤ n r. A_l`). -/
  | qAtMostL (hqual : cfg.hasQualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
      (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R)
      (hA : ⟨a, .atMost n r A⟩ ∈ S)
      (d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
      (d₂ : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right qualified at-most rule (`≤ n r. A_r`) with injective eigenvariables. -/
  | qAtMostR (hqual : cfg.hasQualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
          Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
          P,
          Multiset.ofList (ltEqList b) + Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩
  /-- Left qualified at-least rule (`≥ n r. A_l`) with injective eigenvariables. -/
  | qAtLeastL (hqual : cfg.hasQualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
          Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S,
          P,
          Multiset.ofList (ltEqList b) + Q⟩) :
      Deriv cfg ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩
  /-- Repaired right qualified at-least rule (`≥ n r. A_r`). -/
  | qAtLeastR (hqual : cfg.hasQualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
      (hr : ∀ i : Fin n, .role r a (b i) ∈ R)
      (hA : ⟨a, .atLeast n r A⟩ ∈ P)
      (d₁ : (i : Fin n) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
      (d₂ : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left unqualified at-most rule (`≤ n r_l`). -/
  | uAtMostL (hunqual : cfg.hasUnqualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind}
      (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R)
      (hA : ⟨a, .atMost n r .top⟩ ∈ S)
      (d : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right unqualified at-most rule (`≤ n r_r`) with injective eigenvariables. -/
  | uAtMostR (hunqual : cfg.hasUnqualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
          S, P,
          Multiset.ofList (ltEqList b) + Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P, Q⟩
  /-- Left unqualified at-least rule (`≥ n r_l`) with injective eigenvariables. -/
  | uAtLeastL (hunqual : cfg.hasUnqualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {b : Fin n → Ind}
      (hinj : Function.Injective b)
      (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, P, Q⟩)
      (d : Deriv cfg
        ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
          S, P,
          Multiset.ofList (ltEqList b) + Q⟩) :
      Deriv cfg ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, P, Q⟩
  /-- Repaired right unqualified at-least rule (`≥ n r_r`). -/
  | uAtLeastR (hunqual : cfg.hasUnqualNum = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)}
      {n : ℕ} {r : Role RName} {a : Ind} {b : Fin n → Ind}
      (hr : ∀ i : Fin n, .role r a (b i) ∈ R)
      (hA : ⟨a, .atLeast n r .top⟩ ∈ P)
      (d : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left reflexivity of equality (`≈_l`). -/
  | eql (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (d : Deriv cfg ⟨.eq a a ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right reflexivity axiom (`≈_r`). -/
  | eqr (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a : Ind}
      (h : .eq a a ∈ Q) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Euclidean equality rule (`Euc(≈)`). -/
  | eqeucl (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b c : Ind}
      (hab : .eq a b ∈ R) (hac : .eq a c ∈ R)
      (d : Deriv cfg ⟨.eq b c ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Repaired atomic equality replacement on IFs (`Rep_1(≈)`). -/
  | eqrepli (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind} {C : CName}
      (hab : .eq a b ∈ R) (ha : ⟨a, .atom C⟩ ∈ S)
      (d : Deriv cfg ⟨R, ⟨b, .atom C⟩ ::ₘ S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Repaired atomic single-occurrence equality replacement on EFs (`Rep_2(≈)`). -/
  | eqreplii (heq : cfg.hasEq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      {F F' : ExtFormula CName RName Ind RelSym}
      (hab : .eq a b ∈ R) (hF : F ∈ R) (hrep : ReplaceAtomicEF a b F F')
      (d : Deriv cfg ⟨F' ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left inequality (`≉_l`). -/
  | ineql (hineq : cfg.hasIneq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (d : Deriv cfg ⟨R, S, P, .eq a b ::ₘ Q⟩) :
      Deriv cfg ⟨.ineq a b ::ₘ R, S, P, Q⟩
  /-- Right inequality (`≉_r`). -/
  | ineqr (hineq : cfg.hasIneq = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, .ineq a b ::ₘ Q⟩
  /-- Left negated role (`¬R_l`). -/
  | rnegl (hneg : cfg.hasNegRole = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (d : Deriv cfg ⟨R, S, P, .role r a b ::ₘ Q⟩) :
      Deriv cfg ⟨.negRole r a b ::ₘ R, S, P, Q⟩
  /-- Right negated role (`¬R_r`). -/
  | rnegr (hneg : cfg.hasNegRole = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a b : Ind}
      (d : Deriv cfg ⟨.role r a b ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, .negRole r a b ::ₘ Q⟩
  /-- Left universal role (`U_l`). -/
  | univl (huniv : cfg.hasUniv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (d : Deriv cfg ⟨.role .univ a b ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Right universal role axiom (`U_r`). -/
  | univr (huniv : cfg.hasUniv = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {a b : Ind}
      (h : .role .univ a b ∈ Q) :
      Deriv cfg ⟨R, S, P, Q⟩
  /-- Left local reflexivity (`Self_l`). -/
  | selfl (hself : cfg.hasSelf = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a : Ind}
      (d : Deriv cfg ⟨.role r a a ::ₘ R, S, P, Q⟩) :
      Deriv cfg ⟨R, ⟨a, .self r⟩ ::ₘ S, P, Q⟩
  /-- Right local reflexivity (`Self_r`). -/
  | selfr (hself : cfg.hasSelf = true)
      {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
      {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {a : Ind}
      (d : Deriv cfg ⟨R, S, P, .role r a a ::ₘ Q⟩) :
      Deriv cfg ⟨R, S, ⟨a, .self r⟩ ::ₘ P, Q⟩

/-! ### Proof Height, Height Bounds, and Derivability -/

section HeightAndDerivable

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] {cfg : CalcSpec RelSym}

/-- Longest-branch height of a `G3ALC*` derivation (`0` at axioms). -/
def Deriv.height : ∀ {s : Sequent CName RName Ind RelSym}, Deriv cfg s → ℕ
  | _, .idc _ _ => 0
  | _, .idrRole _ _ => 0
  | _, .idrEq _ _ _ => 0
  | _, .botl _ => 0
  | _, .topr _ => 0
  | _, .nomrii _ _ => 0
  | _, .eqr _ _ => 0
  | _, .univr _ _ => 0
  | _, .botr d => d.height + 1
  | _, .topl d => d.height + 1
  | _, .negl d => d.height + 1
  | _, .negr d => d.height + 1
  | _, .disl d₁ d₂ => max d₁.height d₂.height + 1
  | _, .disr d => d.height + 1
  | _, .conl d => d.height + 1
  | _, .conr d₁ d₂ => max d₁.height d₂.height + 1
  | _, .gcil _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .gcir _ d => d.height + 1
  | _, .exl _ d => d.height + 1
  | _, .exr _ _ d => d.height + 1
  | _, .alll _ _ d => d.height + 1
  | _, .allr _ d => d.height + 1
  | _, .ddrl _ _ _ _ d => (Finset.univ.sup fun i => (d i).height) + 1
  | _, .ddrr _ _ _ _ d => d.height + 1
  | _, .compl _ _ d => d.height + 1
  | _, .compr _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .crial _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .criar _ _ _ _ d => d.height + 1
  | _, .noml _ _ d => d.height + 1
  | _, .nomr _ _ d => d.height + 1
  | _, .nomlii _ d => d.height + 1
  | _, .invi _ _ d => d.height + 1
  | _, .invii _ _ d => d.height + 1
  | _, .inviii _ _ d => d.height + 1
  | _, .inviv _ _ d => d.height + 1
  | _, .qAtMostL _ (n := n) _ _ d₁ d₂ =>
    max (Finset.univ.sup fun i => (d₁ i).height)
      (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
        if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1
  | _, .qAtMostR _ _ _ d => d.height + 1
  | _, .qAtLeastL _ _ _ d => d.height + 1
  | _, .qAtLeastR _ (n := n) _ _ d₁ d₂ =>
    max (Finset.univ.sup fun i => (d₁ i).height)
      (Finset.univ.sup fun p : Fin n × Fin n =>
        if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1
  | _, .uAtMostL _ (n := n) _ _ d =>
    (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
      if h : p.1 < p.2 then (d p.1 p.2 h).height else 0) + 1
  | _, .uAtMostR _ _ _ d => d.height + 1
  | _, .uAtLeastL _ _ _ d => d.height + 1
  | _, .uAtLeastR _ (n := n) _ _ d =>
    (Finset.univ.sup fun p : Fin n × Fin n =>
      if h : p.1 < p.2 then (d p.1 p.2 h).height else 0) + 1
  | _, .eql _ d => d.height + 1
  | _, .eqeucl _ _ _ d => d.height + 1
  | _, .eqrepli _ _ _ d => d.height + 1
  | _, .eqreplii _ _ _ _ d => d.height + 1
  | _, .ineql _ d => d.height + 1
  | _, .ineqr _ d => d.height + 1
  | _, .rnegl _ d => d.height + 1
  | _, .rnegr _ d => d.height + 1
  | _, .univl _ d => d.height + 1
  | _, .selfl _ d => d.height + 1
  | _, .selfr _ d => d.height + 1

section HeightLemmas

variable {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
variable {S P : Multiset (IntFormula CName RName Ind)}

@[simp] lemma height_idc {a : Ind} {C : CName}
    (hL : ⟨a, .atom C⟩ ∈ S) (hR : ⟨a, .atom C⟩ ∈ P) :
    (Deriv.idc (cfg := cfg) (R := R) (Q := Q) hL hR).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_idrRole {r : Role RName} {a b : Ind}
    (hL : .role r a b ∈ R) (hR : .role r a b ∈ Q) :
    (Deriv.idrRole (cfg := cfg) (S := S) (P := P) hL hR).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_idrEq (heq : cfg.hasEq = true) {a b : Ind}
    (hL : .eq a b ∈ R) (hR : .eq a b ∈ Q) :
    (Deriv.idrEq (cfg := cfg) heq (S := S) (P := P) hL hR).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_botl {a : Ind} (h : ⟨a, .bot⟩ ∈ S) :
    (Deriv.botl (cfg := cfg) (R := R) (Q := Q) (P := P) h).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_topr {a : Ind} (h : ⟨a, .top⟩ ∈ P) :
    (Deriv.topr (cfg := cfg) (R := R) (Q := Q) (S := S) h).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_nomrii (hnom : cfg.hasNom = true) {b : Ind} (h : ⟨b, .nominal b⟩ ∈ P) :
    (Deriv.nomrii (cfg := cfg) hnom (R := R) (Q := Q) (S := S) h).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_eqr (heq : cfg.hasEq = true) {a : Ind} (h : .eq a a ∈ Q) :
    (Deriv.eqr (cfg := cfg) heq (R := R) (S := S) (P := P) h).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_univr (huniv : cfg.hasUniv = true) {a b : Ind} (h : .role .univ a b ∈ Q) :
    (Deriv.univr (cfg := cfg) huniv (R := R) (S := S) (P := P) h).height = 0 := by
  delta Deriv.height; rfl

@[simp] lemma height_botr {a : Ind} (d : Deriv cfg ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) :
    (Deriv.botr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_topl {a : Ind} (d : Deriv cfg ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) :
    (Deriv.topl d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_negl {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) :
    (Deriv.negl d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_negr {a : Ind} {A : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩) :
    (Deriv.negr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_disl {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩) (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) :
    (Deriv.disl d₁ d₂).height = max d₁.height d₂.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_disr {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P, Q⟩) :
    (Deriv.disr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_conl {a : Ind} {A B : Concept CName RName Ind}
    (d : Deriv cfg ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S, P, Q⟩) :
    (Deriv.conl d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_conr {a : Ind} {A B : Concept CName RName Ind}
    (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) (d₂ : Deriv cfg ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩) :
    (Deriv.conr d₁ d₂).height = max d₁.height d₂.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_gcil {a : Ind} {A B : Concept CName RName Ind} (hgci : .gci A B ∈ R)
    (d₁ : Deriv cfg ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) (d₂ : Deriv cfg ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) :
    (Deriv.gcil hgci d₁ d₂).height = max d₁.height d₂.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_gcir {b : Ind} {A B : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q⟩)
    (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q⟩) :
    (Deriv.gcir hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_exl {r : Role RName} {a b : Ind} {A : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
    (Deriv.exl hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_exr {r : Role RName} {a b : Ind} {A : Concept CName RName Ind}
    (hr : .role r a b ∈ R) (hA : ⟨a, .ex r A⟩ ∈ P) (d : Deriv cfg ⟨R, S, ⟨b, A⟩ ::ₘ P, Q⟩) :
    (Deriv.exr hr hA d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_alll {r : Role RName} {a b : Ind} {A : Concept CName RName Ind}
    (hr : .role r a b ∈ R) (hA : ⟨a, .all r A⟩ ∈ S) (d : Deriv cfg ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
    (Deriv.alll hr hA d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_allr {r : Role RName} {a b : Ind} {A : Concept CName RName Ind}
    (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩)
    (d : Deriv cfg ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P, Q⟩) :
    (Deriv.allr hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_ddrl {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    {f : Fin sch.varCount → Ind} (hsch : cfg.ddrSchema rel = some sch)
    (hlen : roles.length = sch.roleArity) (hrra : .rra rel roles ∈ R)
    (hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ R)
    (d : (i : Fin sch.con.length) →
      Deriv cfg ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩) :
    (Deriv.ddrl hsch hlen hrra hant d).height =
      (Finset.univ.sup fun i => (d i).height) + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_ddrr {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    {f : Fin sch.varCount → Ind} (hsch : cfg.ddrSchema rel = some sch)
    (hlen : roles.length = sch.roleArity) (hinj : Function.Injective f)
    (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, .rra rel roles ::ₘ Q⟩)
    (d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩) :
    (Deriv.ddrr hsch hlen hinj hf d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_compl (hcomp : cfg.hasComp = true) {r s : RoleExpr RName} {a b c : Ind}
    (hb : b ∉ indsSequent ⟨.comp r s a c ::ₘ R, S, P, Q⟩)
    (d : Deriv cfg ⟨mkRoleAtom r a b ::ₘ mkRoleAtom s b c ::ₘ R, S, P, Q⟩) :
    (Deriv.compl hcomp hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_compr (hcomp : cfg.hasComp = true) {r s : RoleExpr RName} {a b c : Ind}
    (hr : .comp r s a c ∈ Q) (d₁ : Deriv cfg ⟨R, S, P, mkRoleAtom r a b ::ₘ Q⟩)
    (d₂ : Deriv cfg ⟨R, S, P, mkRoleAtom s b c ::ₘ Q⟩) :
    (Deriv.compr hcomp hr d₁ d₂).height = max d₁.height d₂.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_crial (hcria : cfg.hasCRIA = true) {lhs : RoleExpr RName} {rhs : Role RName}
    {a b : Ind} (hloc : .cria lhs rhs ∈ R)
    (d₁ : Deriv cfg ⟨R, S, P, mkRoleAtom lhs a b ::ₘ Q⟩)
    (d₂ : Deriv cfg ⟨.role rhs a b ::ₘ R, S, P, Q⟩) :
    (Deriv.crial hcria hloc d₁ d₂).height = max d₁.height d₂.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_criar (hcria : cfg.hasCRIA = true) {lhs : RoleExpr RName} {rhs : Role RName}
    {a b : Ind} (hne : a ≠ b)
    (ha : a ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
    (hb : b ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
    (d : Deriv cfg ⟨mkRoleAtom lhs a b ::ₘ R, S, P, .role rhs a b ::ₘ Q⟩) :
    (Deriv.criar hcria hne ha hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_noml (hnom : cfg.hasNom = true) {a b : Ind} (ha : ⟨a, .nominal b⟩ ∈ S)
    (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q⟩) :
    (Deriv.noml hnom ha d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_nomr (hnom : cfg.hasNom = true) {a b : Ind} (ha : ⟨a, .nominal b⟩ ∈ P)
    (d : Deriv cfg ⟨R, S, P, .eq a b ::ₘ Q⟩) :
    (Deriv.nomr hnom ha d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_nomlii (hnom : cfg.hasNom = true) {b : Ind}
    (d : Deriv cfg ⟨R, ⟨b, .nominal b⟩ ::ₘ S, P, Q⟩) :
    (Deriv.nomlii hnom d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_invi (hinv : cfg.hasInv = true) {r : Role RName} {a b : Ind}
    (hr : .role r a b ∈ R) (d : Deriv cfg ⟨.role (.inv r) b a ::ₘ R, S, P, Q⟩) :
    (Deriv.invi hinv hr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_invii (hinv : cfg.hasInv = true) {r : Role RName} {a b : Ind}
    (hr : .role (.inv r) a b ∈ R) (d : Deriv cfg ⟨.role r b a ::ₘ R, S, P, Q⟩) :
    (Deriv.invii hinv hr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_inviii (hinv : cfg.hasInv = true) {r : Role RName} {a b : Ind}
    (hr : .role r a b ∈ Q) (d : Deriv cfg ⟨R, S, P, .role (.inv r) b a ::ₘ Q⟩) :
    (Deriv.inviii hinv hr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_inviv (hinv : cfg.hasInv = true) {r : Role RName} {a b : Ind}
    (hr : .role (.inv r) a b ∈ Q) (d : Deriv cfg ⟨R, S, P, .role r b a ::ₘ Q⟩) :
    (Deriv.inviv hinv hr d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_qAtMostL (hqual : cfg.hasQualNum = true) {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r A⟩ ∈ S)
    (d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
    (Deriv.qAtMostL hqual hr hA d₁ d₂).height =
      max (Finset.univ.sup fun i => (d₁ i).height)
        (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
          if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_qAtMostR (hqual : cfg.hasQualNum = true) {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P,
        Multiset.ofList (ltEqList b) + Q⟩) :
    (Deriv.qAtMostR hqual hinj hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_qAtLeastL (hqual : cfg.hasQualNum = true) {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S,
        P,
        Multiset.ofList (ltEqList b) + Q⟩) :
    (Deriv.qAtLeastL hqual hinj hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_qAtLeastR (hqual : cfg.hasQualNum = true) {n : ℕ} {r : Role RName} {a : Ind}
    {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r A⟩ ∈ P)
    (d₁ : (i : Fin n) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
    (Deriv.qAtLeastR hqual hr hA d₁ d₂).height =
      max (Finset.univ.sup fun i => (d₁ i).height)
        (Finset.univ.sup fun p : Fin n × Fin n =>
          if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_uAtMostL (hunqual : cfg.hasUnqualNum = true) {n : ℕ} {r : Role RName}
    {a : Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r .top⟩ ∈ S)
    (d : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
    (Deriv.uAtMostL hunqual hr hA d).height =
      (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
        if h : p.1 < p.2 then (d p.1 p.2 h).height else 0) + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_uAtMostR (hunqual : cfg.hasUnqualNum = true) {n : ℕ} {r : Role RName}
    {a : Ind} {b : Fin (n + 1) → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r .top⟩ ::ₘ P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        S, P,
        Multiset.ofList (ltEqList b) + Q⟩) :
    (Deriv.uAtMostR hunqual hinj hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_uAtLeastL (hunqual : cfg.hasUnqualNum = true) {n : ℕ} {r : Role RName}
    {a : Ind} {b : Fin n → Ind} (hinj : Function.Injective b)
    (hb : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r .top⟩ ::ₘ S, P, Q⟩)
    (d : Deriv cfg
      ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        S, P,
        Multiset.ofList (ltEqList b) + Q⟩) :
    (Deriv.uAtLeastL hunqual hinj hb d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_uAtLeastR (hunqual : cfg.hasUnqualNum = true) {n : ℕ} {r : Role RName}
    {a : Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r .top⟩ ∈ P)
    (d : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
    (Deriv.uAtLeastR hunqual hr hA d).height =
      (Finset.univ.sup fun p : Fin n × Fin n =>
        if h : p.1 < p.2 then (d p.1 p.2 h).height else 0) + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_eql (heq : cfg.hasEq = true) {a : Ind}
    (d : Deriv cfg ⟨.eq a a ::ₘ R, S, P, Q⟩) :
    (Deriv.eql heq d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_eqeucl (heq : cfg.hasEq = true) {a b c : Ind}
    (hab : .eq a b ∈ R) (hac : .eq a c ∈ R) (d : Deriv cfg ⟨.eq b c ::ₘ R, S, P, Q⟩) :
    (Deriv.eqeucl heq hab hac d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_eqrepli (heq : cfg.hasEq = true) {a b : Ind} {C : CName}
    (hab : .eq a b ∈ R) (ha : ⟨a, .atom C⟩ ∈ S) (d : Deriv cfg ⟨R, ⟨b, .atom C⟩ ::ₘ S, P, Q⟩) :
    (Deriv.eqrepli heq hab ha d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_eqreplii (heq : cfg.hasEq = true) {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (hab : .eq a b ∈ R) (hF : F ∈ R)
    (hrep : ReplaceAtomicEF a b F F') (d : Deriv cfg ⟨F' ::ₘ R, S, P, Q⟩) :
    (Deriv.eqreplii heq hab hF hrep d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_ineql (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨R, S, P, .eq a b ::ₘ Q⟩) :
    (Deriv.ineql hineq d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_ineqr (hineq : cfg.hasIneq = true) {a b : Ind}
    (d : Deriv cfg ⟨.eq a b ::ₘ R, S, P, Q⟩) :
    (Deriv.ineqr hineq d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_rnegl (hneg : cfg.hasNegRole = true) {r : Role RName} {a b : Ind}
    (d : Deriv cfg ⟨R, S, P, .role r a b ::ₘ Q⟩) :
    (Deriv.rnegl hneg d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_rnegr (hneg : cfg.hasNegRole = true) {r : Role RName} {a b : Ind}
    (d : Deriv cfg ⟨.role r a b ::ₘ R, S, P, Q⟩) :
    (Deriv.rnegr hneg d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_univl (huniv : cfg.hasUniv = true) {a b : Ind}
    (d : Deriv cfg ⟨.role .univ a b ::ₘ R, S, P, Q⟩) :
    (Deriv.univl huniv d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_selfl (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨.role r a a ::ₘ R, S, P, Q⟩) :
    (Deriv.selfl hself d).height = d.height + 1 := by
  delta Deriv.height; rfl

@[simp] lemma height_selfr (hself : cfg.hasSelf = true) {r : Role RName} {a : Ind}
    (d : Deriv cfg ⟨R, S, P, .role r a a ::ₘ Q⟩) :
    (Deriv.selfr hself d).height = d.height + 1 := by
  delta Deriv.height; rfl

end HeightLemmas

private lemma le_pairSup {m : ℕ} (f : (i j : Fin m) → i < j → ℕ)
    {i j : Fin m} (hij : i < j) :
    f i j hij ≤ Finset.univ.sup
      fun p : Fin m × Fin m => if h : p.1 < p.2 then f p.1 p.2 h else 0 := by
  have hle := Finset.le_sup (f := fun p : Fin m × Fin m =>
    if h : p.1 < p.2 then f p.1 p.2 h else 0) (Finset.mem_univ (i, j))
  simpa [hij] using hle

private lemma pairSup_le {m k : ℕ} (f : (i j : Fin m) → i < j → ℕ)
    (hf : ∀ (i j : Fin m) (h : i < j), f i j h ≤ k) :
    (Finset.univ.sup fun p : Fin m × Fin m => if h : p.1 < p.2 then f p.1 p.2 h else 0) ≤ k := by
  refine Finset.sup_le fun p _ => ?_
  by_cases h : p.1 < p.2
  · simp [h, hf p.1 p.2 h]
  · simp [h]

lemma height_ddrl_lt {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hrra : .rra rel roles ∈ R) (hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ R)
    (d : (i : Fin sch.con.length) →
      Deriv cfg ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩)
    (i : Fin sch.con.length) :
    (d i).height < (Deriv.ddrl hsch hlen hrra hant d).height := by
  rw [height_ddrl]
  have hle := Finset.le_sup (f := fun j : Fin sch.con.length => (d j).height) (Finset.mem_univ i)
  omega

lemma height_ddrl_le {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hrra : .rra rel roles ∈ R) (hant : ∀ x ∈ sch.ant, x.evalSyntax roles f ∈ R)
    (d : (i : Fin sch.con.length) →
      Deriv cfg ⟨(sch.con[i].evalSyntax roles f) ::ₘ R, S, P, Q⟩)
    {m : ℕ} (hm : ∀ i, (d i).height ≤ m) :
    (Deriv.ddrl hsch hlen hrra hant d).height ≤ m + 1 := by
  rw [height_ddrl]
  have hle : (Finset.univ.sup fun i => (d i).height) ≤ m :=
    Finset.sup_le fun i _ => hm i
  omega

lemma height_qAtMostL_lt_left (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r A⟩ ∈ S)
    (d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    (i : Fin (n + 1)) :
    (d₁ i).height < (Deriv.qAtMostL hqual hr hA d₁ d₂).height := by
  rw [height_qAtMostL]
  have hle := Finset.le_sup (f := fun j : Fin (n + 1) => (d₁ j).height) (Finset.mem_univ i)
  omega

lemma height_qAtMostL_lt_eq (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r A⟩ ∈ S)
    (d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {i j : Fin (n + 1)} (hij : i < j) :
    (d₂ i j hij).height < (Deriv.qAtMostL hqual hr hA d₁ d₂).height := by
  rw [height_qAtMostL]
  have hle := le_pairSup (fun x y h => (d₂ x y h).height) hij
  omega

lemma height_qAtMostL_le (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r A⟩ ∈ S)
    (d₁ : (i : Fin (n + 1)) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {m : ℕ} (hm₁ : ∀ i, (d₁ i).height ≤ m) (hm₂ : ∀ i j h, (d₂ i j h).height ≤ m) :
    (Deriv.qAtMostL hqual hr hA d₁ d₂).height ≤ m + 1 := by
  rw [height_qAtMostL]
  have hle₁ : (Finset.univ.sup fun i => (d₁ i).height) ≤ m :=
    Finset.sup_le fun i _ => hm₁ i
  have hle₂ := pairSup_le (fun i j h => (d₂ i j h).height) hm₂
  omega

lemma height_qAtLeastR_lt_left (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r A⟩ ∈ P)
    (d₁ : (i : Fin n) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    (i : Fin n) :
    (d₁ i).height < (Deriv.qAtLeastR hqual hr hA d₁ d₂).height := by
  rw [height_qAtLeastR]
  have hle := Finset.le_sup (f := fun j : Fin n => (d₁ j).height) (Finset.mem_univ i)
  omega

lemma height_qAtLeastR_lt_eq (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r A⟩ ∈ P)
    (d₁ : (i : Fin n) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {i j : Fin n} (hij : i < j) :
    (d₂ i j hij).height < (Deriv.qAtLeastR hqual hr hA d₁ d₂).height := by
  rw [height_qAtLeastR]
  have hle := le_pairSup (fun x y h => (d₂ x y h).height) hij
  omega

lemma height_qAtLeastR_le (hqual : cfg.hasQualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {A : Concept CName RName Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r A⟩ ∈ P)
    (d₁ : (i : Fin n) → Deriv cfg ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
    (d₂ : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {m : ℕ} (hm₁ : ∀ i, (d₁ i).height ≤ m) (hm₂ : ∀ i j h, (d₂ i j h).height ≤ m) :
    (Deriv.qAtLeastR hqual hr hA d₁ d₂).height ≤ m + 1 := by
  rw [height_qAtLeastR]
  have hle₁ : (Finset.univ.sup fun i => (d₁ i).height) ≤ m :=
    Finset.sup_le fun i _ => hm₁ i
  have hle₂ := pairSup_le (fun i j h => (d₂ i j h).height) hm₂
  omega

lemma height_uAtMostL_lt (hunqual : cfg.hasUnqualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r .top⟩ ∈ S)
    (d : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {i j : Fin (n + 1)} (hij : i < j) :
    (d i j hij).height < (Deriv.uAtMostL hunqual hr hA d).height := by
  rw [height_uAtMostL]
  have hle := le_pairSup (fun x y h => (d x y h).height) hij
  omega

lemma height_uAtMostL_le (hunqual : cfg.hasUnqualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {b : Fin (n + 1) → Ind}
    (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r .top⟩ ∈ S)
    (d : (i j : Fin (n + 1)) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {m : ℕ} (hm : ∀ i j h, (d i j h).height ≤ m) :
    (Deriv.uAtMostL hunqual hr hA d).height ≤ m + 1 := by
  rw [height_uAtMostL]
  have hle := pairSup_le (fun i j h => (d i j h).height) hm
  omega

lemma height_uAtLeastR_lt (hunqual : cfg.hasUnqualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r .top⟩ ∈ P)
    (d : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {i j : Fin n} (hij : i < j) :
    (d i j hij).height < (Deriv.uAtLeastR hunqual hr hA d).height := by
  rw [height_uAtLeastR]
  have hle := le_pairSup (fun x y h => (d x y h).height) hij
  omega

lemma height_uAtLeastR_le (hunqual : cfg.hasUnqualNum = true)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {n : ℕ} {r : Role RName} {a : Ind} {b : Fin n → Ind}
    (hr : ∀ i : Fin n, .role r a (b i) ∈ R) (hA : ⟨a, .atLeast n r .top⟩ ∈ P)
    (d : (i j : Fin n) → i < j → Deriv cfg ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩)
    {m : ℕ} (hm : ∀ i j h, (d i j h).height ≤ m) :
    (Deriv.uAtLeastR hunqual hr hA d).height ≤ m + 1 := by
  rw [height_uAtLeastR]
  have hle := pairSup_le (fun i j h => (d i j h).height) hm
  omega

/-- Existence of a `G3ALC*` derivation of `s` under calculus profile `cfg`. -/
def Derivable (cfg : CalcSpec RelSym) (s : Sequent CName RName Ind RelSym) : Prop :=
  Nonempty (Deriv cfg s)

/-- Existence of a `G3ALC*` derivation of `s` of height at most `h`. -/
def DerivableLe (cfg : CalcSpec RelSym) (h : ℕ) (s : Sequent CName RName Ind RelSym) : Prop :=
  ∃ d : Deriv cfg s, d.height ≤ h

lemma derivable_def (cfg : CalcSpec RelSym) (s : Sequent CName RName Ind RelSym) :
    Derivable cfg s ↔ Nonempty (Deriv cfg s) := by
  unfold Derivable; rfl

lemma derivableLe_def (cfg : CalcSpec RelSym) (h : ℕ) (s : Sequent CName RName Ind RelSym) :
    DerivableLe cfg h s ↔ ∃ d : Deriv cfg s, d.height ≤ h := by
  unfold DerivableLe; rfl

lemma Deriv.toDerivable {s : Sequent CName RName Ind RelSym} (d : Deriv cfg s) :
    Derivable cfg s :=
  (derivable_def cfg s).mpr ⟨d⟩

lemma Deriv.toDerivableLe {s : Sequent CName RName Ind RelSym} (d : Deriv cfg s) :
    DerivableLe cfg d.height s :=
  (derivableLe_def cfg d.height s).mpr ⟨d, le_rfl⟩

lemma DerivableLe.toDerivable {h : ℕ} {s : Sequent CName RName Ind RelSym}
    (hd : DerivableLe cfg h s) : Derivable cfg s := by
  rw [derivableLe_def] at hd
  rcases hd with ⟨d, _⟩
  exact d.toDerivable

lemma derivableLe_mono {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {s : Sequent CName RName Ind RelSym}
    (hd : DerivableLe cfg h₁ s) : DerivableLe cfg h₂ s := by
  rw [derivableLe_def] at hd ⊢
  rcases hd with ⟨d, hd⟩
  exact ⟨d, le_trans hd hle⟩

lemma derivable_iff_exists_derivableLe (cfg : CalcSpec RelSym)
    (s : Sequent CName RName Ind RelSym) :
    Derivable cfg s ↔ ∃ h, DerivableLe cfg h s := by
  rw [derivable_def]
  constructor
  · rintro ⟨d⟩
    exact ⟨d.height, d.toDerivableLe⟩
  · rintro ⟨_, hd⟩
    exact hd.toDerivable

end HeightAndDerivable

/-! ### Functionality DDR Closure-Condition Example (`appendix.tex:4-25`) -/

/-- The contracted functionality DDR instance (`funct_l''`) is directly derivable via `Deriv.ddrl`
because antecedent premises are checked via multiset membership `∈ R`, even when `r(a, a)` occurs
only once in `R` (`appendix.tex:4-25`). -/
theorem functClosureRule {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] {cfg : CalcSpec RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {rel : RelSym} {r : Role RName} {a : Ind}
    (hsch : cfg.ddrSchema rel = some
      { roleArity := 1
        varCount := 3
        ant := [.role ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩,
                .role ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩]
        con := [.eq ⟨1, by decide⟩ ⟨2, by decide⟩] })
    (hrra : .rra rel [r] ∈ R) (hr : .role r a a ∈ R)
    (h : Derivable cfg ⟨.eq a a ::ₘ R, S, P, Q⟩) :
    Derivable cfg ⟨R, S, P, Q⟩ := by
  rw [derivable_def] at h ⊢
  rcases h with ⟨d⟩
  refine ⟨Deriv.ddrl hsch (by rfl) hrra (f := fun _ => a) ?_ ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simpa [DDAtom.evalSyntax_role] using hr
  · intro i
    have hi : i.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.2)
    cases i with
    | mk n hn =>
      cases hi
      simp only [Fin.getElem_fin, List.getElem_cons_zero, DDAtom.evalSyntax_eq]
      exact d

end

end Papers.arxiv_2206_09020
