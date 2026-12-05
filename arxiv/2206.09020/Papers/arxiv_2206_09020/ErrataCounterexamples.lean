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
public import Papers.arxiv_2206_09020.Semantics
public import Papers.arxiv_2206_09020.Calculus

import Papers.arxiv_2206_09020.Soundness
import Mathlib.Data.Multiset.Count

/-!
# Literal-Source Discrepancy Counterexamples

Genuine-carrier counterexamples proving why the four compiled-source rule bugs in
`{body-2,appendix}.tex` fail completeness or height-preserving
invertibility, alongside repaired derivations in `Deriv`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-- Base `G3ALC` calculus profile (`has* = false`, `ddrSchema _ = none`). -/
def g3alcSpec : CalcSpec Unit := {}

/-- `G3ALCQ` calculus profile (`hasQualNum = true`, `hasEq = true`). -/
def g3alcqSpec : CalcSpec Unit := { hasQualNum := true, hasEq := true }

/-- `G3ALC(≈)` calculus profile (`hasEq = true`). -/
def g3alceqSpec : CalcSpec Unit := { hasEq := true }

lemma g3alcSpec_def : g3alcSpec = {} := by unfold g3alcSpec; rfl
lemma g3alcqSpec_def : g3alcqSpec = { hasQualNum := true, hasEq := true } := by
  unfold g3alcqSpec; rfl
lemma g3alceqSpec_def : g3alceqSpec = { hasEq := true } := by unfold g3alceqSpec; rfl

/-! ### Unified Literal-Source Calculi (`LitDeriv`) -/

/-- Active literal-source rule bug (`body-2.tex`): 1-premise `(⊑_l)`, literal `(≥ n r. P_r)`,
all-occurrence `(Rep_2(≈))`, non-atomic `(Rep_1(≈))`, or non-atomic `(Rep_2(≈))`. -/
inductive LitRuleBug : Type
  | onePremGci | litAtLeastR | allOccRep2 | nonAtomRep1 | nonAtomRep2
  deriving DecidableEq

/-- Unified literal-source calculi modeling the exact rules in `body-2.tex` for Errata 1–4. -/
inductive LitDeriv {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] (bug : LitRuleBug) :
    Sequent CName RName Ind RelSym → Type (max u₁ u₂ u₃ u₄)
  | idc {R Q S P a C} (hL : ⟨a, .atom C⟩ ∈ S) (hR : ⟨a, .atom C⟩ ∈ P) : LitDeriv bug ⟨R, S, P, Q⟩
  | idrRole {R Q S P r a b} (hL : .role r a b ∈ R) (hR : .role r a b ∈ Q) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | idrEq (hb : bug ≠ .onePremGci) {R Q S P a b} (hL : .eq a b ∈ R) (hR : .eq a b ∈ Q) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | botl {R Q S P a} (h : ⟨a, .bot⟩ ∈ S) : LitDeriv bug ⟨R, S, P, Q⟩
  | topr {R Q S P a} (h : ⟨a, .top⟩ ∈ P) : LitDeriv bug ⟨R, S, P, Q⟩
  | botr {R Q S P a} (d : LitDeriv bug ⟨R, S, ⟨a, .bot⟩ ::ₘ P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | topl {R Q S P a} (d : LitDeriv bug ⟨R, ⟨a, .top⟩ ::ₘ S, P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | negl {R Q S P a A} (d : LitDeriv bug ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) :
      LitDeriv bug ⟨R, ⟨a, .neg A⟩ ::ₘ S, P, Q⟩
  | negr {R Q S P a A} (d : LitDeriv bug ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, S, ⟨a, .neg A⟩ ::ₘ P, Q⟩
  | disl {R Q S P a A B} (d₁ : LitDeriv bug ⟨R, ⟨a, A⟩ ::ₘ S, P, Q⟩)
      (d₂ : LitDeriv bug ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) : LitDeriv bug ⟨R, ⟨a, .dis A B⟩ ::ₘ S, P, Q⟩
  | disr {R Q S P a A B} (d : LitDeriv bug ⟨R, S, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ P, Q⟩) :
      LitDeriv bug ⟨R, S, ⟨a, .dis A B⟩ ::ₘ P, Q⟩
  | conl {R Q S P a A B} (d : LitDeriv bug ⟨R, ⟨a, A⟩ ::ₘ ⟨a, B⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, ⟨a, .con A B⟩ ::ₘ S, P, Q⟩
  | conr {R Q S P a A B} (d₁ : LitDeriv bug ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩)
      (d₂ : LitDeriv bug ⟨R, S, ⟨a, B⟩ ::ₘ P, Q⟩) : LitDeriv bug ⟨R, S, ⟨a, .con A B⟩ ::ₘ P, Q⟩
  | gcil1 (hb : bug = .onePremGci) {R Q S P a A B} (hgci : .gci A B ∈ R) (hA : ⟨a, A⟩ ∈ S)
      (d : LitDeriv bug ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | gcil2 (hb : bug ≠ .onePremGci) {R Q S P a A B} (hgci : .gci A B ∈ R)
      (d₁ : LitDeriv bug ⟨R, S, ⟨a, A⟩ ::ₘ P, Q⟩) (d₂ : LitDeriv bug ⟨R, ⟨a, B⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | gcir {R Q S P b A B} (hb : b ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q⟩)
      (d : LitDeriv bug ⟨R, ⟨b, A⟩ ::ₘ S, ⟨b, B⟩ ::ₘ P, Q⟩) : LitDeriv bug ⟨R, S, P, .gci A B ::ₘ Q⟩
  | exl {R Q S P r a b A} (hb : b ∉ indsSequent ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩)
      (d : LitDeriv bug ⟨.role r a b ::ₘ R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, ⟨a, .ex r A⟩ ::ₘ S, P, Q⟩
  | exr {R Q S P r a b A} (hr : .role r a b ∈ R) (hA : ⟨a, .ex r A⟩ ∈ P)
      (d : LitDeriv bug ⟨R, S, ⟨b, A⟩ ::ₘ P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | alll {R Q S P r a b A} (hr : .role r a b ∈ R) (hA : ⟨a, .all r A⟩ ∈ S)
      (d : LitDeriv bug ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | allr {R Q S P r a b A} (hb : b ∉ indsSequent ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩)
      (d : LitDeriv bug ⟨.role r a b ::ₘ R, S, ⟨b, A⟩ ::ₘ P, Q⟩) :
      LitDeriv bug ⟨R, S, ⟨a, .all r A⟩ ::ₘ P, Q⟩
  | qAtMostL (hb : bug = .litAtLeastR) {R Q S P n r a A} {b : Fin (n + 1) → Ind}
      (hr : ∀ i : Fin (n + 1), .role r a (b i) ∈ R) (hA : ⟨a, .atMost n r A⟩ ∈ S)
      (d₁ : (i : Fin (n + 1)) → LitDeriv bug ⟨R, S, ⟨b i, A⟩ ::ₘ P, Q⟩)
      (d₂ : (i j : Fin (n + 1)) → i < j → LitDeriv bug ⟨.eq (b i) (b j) ::ₘ R, S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | qAtMostR (hb : bug = .litAtLeastR) {R Q S P n r a A} {b : Fin (n + 1) → Ind}
      (hinj : Function.Injective b)
      (hfr : ∀ i : Fin (n + 1), b i ∉ indsSequent ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩)
      (d : LitDeriv bug ⟨Multiset.ofList (List.ofFn fun i : Fin (n + 1) => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin (n + 1) => ⟨b i, A⟩) + S,
        P, Multiset.ofList (ltEqList b) + Q⟩) : LitDeriv bug ⟨R, S, ⟨a, .atMost n r A⟩ ::ₘ P, Q⟩
  | qAtLeastL (hb : bug = .litAtLeastR) {R Q S P n r a A} {b : Fin n → Ind}
      (hinj : Function.Injective b)
      (hfr : ∀ i : Fin n, b i ∉ indsSequent ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩)
      (d : LitDeriv bug ⟨Multiset.ofList (List.ofFn fun i : Fin n => .role r a (b i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin n => ⟨b i, A⟩) + S,
        P, Multiset.ofList (ltEqList b) + Q⟩) : LitDeriv bug ⟨R, ⟨a, .atLeast n r A⟩ ::ₘ S, P, Q⟩
  | qAtLeastR (hb : bug = .litAtLeastR) {R Q S P n r a A}
      {b : Fin n → Ind} {b_ext : Fin (n + 1) → Ind}
      (hb_ext : ∀ i : Fin n, b_ext i.succ = b i) (hr : ∀ i : Fin n, .role r a (b i) ∈ R)
      (d₁ : (i : Fin n) → LitDeriv bug ⟨R, S, ⟨b i, A⟩ ::ₘ ⟨a, .atLeast n r A⟩ ::ₘ P, Q⟩)
      (d₂ : (i j : Fin (n + 1)) → i < j →
        LitDeriv bug ⟨.eq (b_ext i) (b_ext j) ::ₘ R, ⟨a, .atMost n r A⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, S, ⟨a, .atLeast n r A⟩ ::ₘ P, Q⟩
  | eql (hb : bug ≠ .onePremGci) {R Q S P a} (d : LitDeriv bug ⟨.eq a a ::ₘ R, S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | eqr (hb : bug ≠ .onePremGci) {R Q S P a} (h : .eq a a ∈ Q) : LitDeriv bug ⟨R, S, P, Q⟩
  | eqeucl (hb : bug ≠ .onePremGci) {R Q S P a b c} (hab : .eq a b ∈ R) (hac : .eq a c ∈ R)
      (d : LitDeriv bug ⟨.eq b c ::ₘ R, S, P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | eqrepliAtom (hb : bug ≠ .onePremGci ∧ bug ≠ .nonAtomRep1) {R Q S P a b C}
      (hab : .eq a b ∈ R) (ha : ⟨a, .atom C⟩ ∈ S) (d : LitDeriv bug ⟨R, ⟨b, .atom C⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | eqrepliAny (hb : bug = .nonAtomRep1) {R Q S P a b} {A : Concept CName RName Ind}
      (hab : .eq a b ∈ R) (ha : ⟨a, A⟩ ∈ S) (d : LitDeriv bug ⟨R, ⟨b, A⟩ ::ₘ S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | eqrepliiAtom (hb : bug = .litAtLeastR ∨ bug = .nonAtomRep1) {R Q S P a b}
      {F F' : ExtFormula CName RName Ind RelSym} (hab : .eq a b ∈ R) (hF : F ∈ R)
      (hrep : ReplaceAtomicEF a b F F') (d : LitDeriv bug ⟨F' ::ₘ R, S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | eqrepliiAll (hb : bug = .allOccRep2) {R Q S P a b} {F : ExtFormula CName RName Ind RelSym}
      (hab : .eq a b ∈ R) (hF : F ∈ R) (d : LitDeriv bug ⟨substEF b a F ::ₘ R, S, P, Q⟩) :
      LitDeriv bug ⟨R, S, P, Q⟩
  | eqrepliiAny (hb : bug = .nonAtomRep2) {R Q S P a b} {F F' : ExtFormula CName RName Ind RelSym}
      (hab : .eq a b ∈ R) (hF : F ∈ R) (hrep : ReplaceEF a b F F')
      (d : LitDeriv bug ⟨F' ::ₘ R, S, P, Q⟩) : LitDeriv bug ⟨R, S, P, Q⟩
  | rnegl (hb : bug = .nonAtomRep2) {R Q S P r a b}
      (d : LitDeriv bug ⟨R, S, P, .role r a b ::ₘ Q⟩) : LitDeriv bug ⟨.negRole r a b ::ₘ R, S, P, Q⟩
  | rnegr (hb : bug = .nonAtomRep2) {R Q S P r a b}
      (d : LitDeriv bug ⟨.role r a b ::ₘ R, S, P, Q⟩) : LitDeriv bug ⟨R, S, P, .negRole r a b ::ₘ Q⟩

section LitAliases

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄} [DecidableEq Ind]

/-- Literal `G3ALC` calculus using the 1-premise `(⊑_l)` rule from `body-2.tex:126-130`. -/
abbrev LitGCILDeriv (s : Sequent CName RName Ind RelSym) := LitDeriv .onePremGci s

/-- Literal `G3ALCQ` calculus replacing `qAtLeastR` with the literal `body-2.tex:650-655` rule. -/
abbrev LitNumDeriv (s : Sequent CName RName Ind RelSym) := LitDeriv .litAtLeastR s

/-- Literal `G3ALC(≈)` calculus using simultaneous all-occurrence `substEF b a F` in `eqreplii`. -/
abbrev LitEqAllDeriv (s : Sequent CName RName Ind RelSym) := LitDeriv .allOccRep2 s

/-- Literal `G3ALC(≈)` calculus permitting non-atomic concepts in `(Rep_1(≈))`. -/
abbrev LitRep1Deriv (s : Sequent CName RName Ind RelSym) := LitDeriv .nonAtomRep1 s

/-- Literal `G3ALC(≈, ¬R)` calculus permitting `ReplaceEF` (non-atomic EFs) in `(Rep_2(≈))`. -/
abbrev LitRep2Deriv (s : Sequent CName RName Ind RelSym) := LitDeriv .nonAtomRep2 s

/-- Longest-branch height of a `LitDeriv` derivation (`0` at axioms). -/
def LitDeriv.height {bug : LitRuleBug} : ∀ {s : Sequent CName RName Ind RelSym}, LitDeriv bug s → ℕ
  | _, .idc _ _ | _, .idrRole _ _ | _, .idrEq _ _ _ | _, .botl _ | _, .topr _ | _, .eqr _ _ => 0
  | _, .disl d₁ d₂ | _, .conr d₁ d₂ | _, .gcil2 _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, .qAtMostL _ (n := n) _ _ d₁ d₂ =>
    max (Finset.univ.sup fun i => (d₁ i).height)
      (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
        if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1
  | _, .qAtLeastR _ (n := n) _ _ d₁ d₂ =>
    max (Finset.univ.sup fun i => (d₁ i).height)
      (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) =>
        if h : p.1 < p.2 then (d₂ p.1 p.2 h).height else 0) + 1
  | _, .botr d | _, .topl d | _, .negl d | _, .negr d | _, .disr d | _, .conl d
  | _, .gcil1 _ _ _ d | _, .gcir _ d | _, .exl _ d | _, .exr _ _ d | _, .alll _ _ d | _, .allr _ d
  | _, .qAtMostR _ _ _ d | _, .qAtLeastL _ _ _ d | _, .eql _ d | _, .eqeucl _ _ _ d
  | _, .eqrepliAtom _ _ _ d | _, .eqrepliAny _ _ _ d | _, .eqrepliiAtom _ _ _ _ d
  | _, .eqrepliiAll _ _ _ d | _, .eqrepliiAny _ _ _ _ d | _, .rnegl _ d | _, .rnegr _ d =>
    d.height + 1

end LitAliases

/-! ### Erratum 1: One-Premise `(⊑_l)` (`body-2.tex:126-130`) -/

section Erratum1

/-- Counterexample sequent `¬D ⊑ D ⊢ a : D` for 1-premise `(⊑_l)`. -/
def erratum1Sequent : Sequent String String String Unit :=
  ⟨{.gci (.neg (.atom "D")) (.atom "D")}, 0, {⟨"a", .atom "D"⟩}, 0⟩

lemma erratum1Sequent_def : erratum1Sequent =
    ⟨{.gci (.neg (.atom "D")) (.atom "D")}, 0, {⟨"a", .atom "D"⟩}, 0⟩ := by
  unfold erratum1Sequent; rfl

/-- `erratum1Sequent` is derivable in the repaired `G3ALC` calculus `Deriv g3alcSpec`. -/
theorem erratum1Sequent_derivable : Derivable g3alcSpec erratum1Sequent := by
  rw [derivable_def, erratum1Sequent_def]
  exact ⟨Deriv.gcil (a := "a") (A := .neg (.atom "D")) (B := .atom "D")
    (Multiset.mem_cons_self _ _)
    (Deriv.negr (Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)))
    (Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))⟩

/-- `erratum1Sequent` is semantically valid. -/
theorem erratum1Sequent_valid : ValidSequent g3alcSpec.ddrSchema erratum1Sequent :=
  derivable_sound erratum1Sequent_derivable

private def SafeLit1 (s : Sequent String String String Unit) : Prop :=
  (∀ F ∈ s.antEF, F = .gci (.neg (.atom "D")) (.atom "D")) ∧
  (∀ X ∈ s.antIF, ∃ x, X = ⟨x, .top⟩) ∧
  (∀ X ∈ s.conIF, ∃ x, X = ⟨x, .atom "D"⟩ ∨ X = ⟨x, .bot⟩) ∧ s.conEF = 0

private lemma SafeLit1.false {bug : LitRuleBug} {s : Sequent String String String Unit}
    (d : LitDeriv bug s) : bug = .onePremGci → SafeLit1 s → False := by
  intro hbug
  induction d with
  | gcil2 hb | idrEq hb | eql hb | eqr hb | eqeucl hb => exact absurd hbug hb
  | eqrepliAtom hb => exact absurd hbug hb.1
  | qAtMostL hb | qAtMostR hb | qAtLeastL hb | qAtLeastR hb
  | eqrepliAny hb | eqrepliiAll hb | eqrepliiAny hb | rnegl hb | rnegr hb =>
    cases hbug.symm.trans hb
  | eqrepliiAtom hb => rcases hb with hb | hb <;> cases hbug.symm.trans hb
  | botr _ ih => intro hs; exact ih ⟨hs.1, hs.2.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => ⟨_, Or.inr h⟩) (hs.2.2.1 X), hs.2.2.2⟩
  | topl _ ih => intro hs; exact ih ⟨hs.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => ⟨_, h⟩) (hs.2.1 X), hs.2.2.1, hs.2.2.2⟩
  | idc hL _ | botl hL | alll _ hL _ => intro hs; rcases hs.2.1 _ hL with ⟨_, h⟩; simp at h
  | negl | disl | conl | exl =>
    intro hs; rcases hs.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩; simp at h
  | topr hR | exr _ hR _ => intro hs; rcases hs.2.2.1 _ hR with ⟨_, h | h⟩ <;> simp at h
  | negr | disr | conr | allr =>
    intro hs; rcases hs.2.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h | h⟩ <;> simp at h
  | idrRole _ hR =>
    intro hs; have hcon := hs.2.2.2; dsimp only at hcon
    exact absurd (hcon ▸ hR) (Multiset.notMem_zero _)
  | gcir =>
    intro hs; have hcon := hs.2.2.2; dsimp only at hcon
    exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.gci _ _) _) (by simp)
  | gcil1 _ hgci hA _ => intro hs; cases hs.1 _ hgci; rcases hs.2.1 _ hA with ⟨_, h⟩; simp at h

/-- `erratum1Sequent` is underivable under the literal 1-premise `(⊑_l)` rule. -/
theorem erratum1Sequent_not_litGCILDerivable : ¬ Nonempty (LitGCILDeriv erratum1Sequent) := by
  rintro ⟨d⟩
  refine SafeLit1.false d rfl ⟨fun F hF => by simpa [erratum1Sequent_def] using hF,
    fun X hX => by simp [erratum1Sequent_def] at hX,
    fun X hX => ⟨"a", Or.inl (by simpa [erratum1Sequent_def] using hX)⟩, rfl⟩

end Erratum1

/-! ### Erratum 2: Number-Restriction `(≥ n r. P_r)` (`body-2.tex:650-655`) -/

section Erratum2

/-- Counterexample sequent `r(a, b₁), b₁ : C ⊢ a : (≥ 1 r. C)` for literal `(≥ n r. P_r)`. -/
def erratum2Sequent : Sequent String String String Unit :=
  ⟨{.role (.atom "r") "a" "b₁"}, {⟨"b₁", .atom "C"⟩},
   {⟨"a", .atLeast 1 (.atom "r") (.atom "C")⟩}, 0⟩

lemma erratum2Sequent_def : erratum2Sequent = ⟨{.role (.atom "r") "a" "b₁"},
    {⟨"b₁", .atom "C"⟩}, {⟨"a", .atLeast 1 (.atom "r") (.atom "C")⟩}, 0⟩ := by
  unfold erratum2Sequent; rfl

/-- `erratum2Sequent` is derivable in the repaired `G3ALCQ` calculus `Deriv g3alcqSpec`. -/
theorem erratum2Sequent_derivable : Derivable g3alcqSpec erratum2Sequent := by
  rw [derivable_def, erratum2Sequent_def]
  exact ⟨Deriv.qAtLeastR (cfg := g3alcqSpec) rfl (n := 1) (r := .atom "r") (a := "a")
    (A := .atom "C") (b := fun _ => "b₁") (fun _ => Multiset.mem_cons_self _ _)
    (Multiset.mem_cons_self _ _)
    (fun _ => Deriv.idc (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))
    (fun i j hij => by omega)⟩

/-- `erratum2Sequent` is semantically valid. -/
theorem erratum2Sequent_valid : ValidSequent g3alcqSpec.ddrSchema erratum2Sequent :=
  derivable_sound erratum2Sequent_derivable

/-- Two-element `Bool` model satisfying `r(a, b₁)`, `b₁ : C`, `a : (≤ 1 r. C)`, and all `x ≈ y`. -/
@[expose] def erratum2Model : Interpretation String String String where
  dom := Bool; nonempty := ⟨false⟩; interpC _ := {false}; interpR _ := {(false, false)}
  interpInd _ := false

/-- `erratum2Model` satisfies `x : (≤ 1 r. C)` for every individual `x`. -/
theorem erratum2Model_atMost_one (x : String) :
    SatisfiesIF erratum2Model ⟨x, .atMost 1 (.atom "r") (.atom "C")⟩ := by
  rw [satisfiesIF_def, mem_atMost_iff_not_injective]
  intro f hf hinj
  have h0 := (hf 0).2; have h1 := (hf 1).2
  simp only [Concept.interp_atom, erratum2Model] at h0 h1
  exact absurd (hinj (h0.trans h1.symm)) (by decide)

private def SafeLit2 (s : Sequent String String String Unit) : Prop :=
  (∀ F ∈ s.antEF, (∃ r x y, F = .role r x y) ∨ (∃ x y, F = .eq x y)) ∧
  (∀ X ∈ s.antIF, (∃ x, X = ⟨x, .atom "C"⟩) ∨ (∃ x, X = ⟨x, .top⟩) ∨
    (∃ x, X = ⟨x, .atMost 1 (.atom "r") (.atom "C")⟩)) ∧
  s.conEF = 0 ∧ s.conIF.count ⟨"a", .atLeast 1 (.atom "r") (.atom "C")⟩ ≤ 1 ∧
  (∀ X ∈ s.conIF, X = ⟨"a", .atLeast 1 (.atom "r") (.atom "C")⟩ ∨ ∃ x, X = ⟨x, .bot⟩)

private lemma SafeLit2.false {bug : LitRuleBug} {s : Sequent String String String Unit}
    (d : LitDeriv bug s) : bug = .litAtLeastR → SafeLit2 s → False := by
  intro hbug
  induction d with
  | gcil1 hb | eqrepliAny hb | eqrepliiAll hb | eqrepliiAny hb | rnegl hb | rnegr hb =>
    cases hbug.symm.trans hb
  | idc hL hR =>
    intro hs; rcases hs.2.2.2.2 _ hR with h | ⟨_, h⟩ <;> simp only [h] at hL <;>
      rcases hs.2.1 _ hL with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> simp at hc
  | idrRole _ hR | idrEq _ _ hR | eqr _ hR =>
    intro hs; have hcon := hs.2.2.1; dsimp only at hcon
    exact absurd (hcon ▸ hR) (Multiset.notMem_zero _)
  | botl h | alll _ h _ =>
    intro hs; rcases hs.2.1 _ h with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> simp at hc
  | topr h | exr _ h _ => intro hs; rcases hs.2.2.2.2 _ h with hc | ⟨_, hc⟩ <;> simp at hc
  | botr _ ih => intro hs; exact ih ⟨hs.1, hs.2.1, hs.2.2.1,
      by rw [Multiset.count_cons_of_ne (by simp)]; exact hs.2.2.2.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => Or.inr ⟨_, h⟩) (hs.2.2.2.2 X)⟩
  | topl _ ih => intro hs; exact ih ⟨hs.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => Or.inr (Or.inl ⟨_, h⟩)) (hs.2.1 X),
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  | negl | disl | conl | exl | qAtLeastL =>
    intro hs
    rcases hs.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  | negr | disr | conr | allr | qAtMostR =>
    intro hs; rcases hs.2.2.2.2 _ (Multiset.mem_cons_self _ _) with h | ⟨_, h⟩ <;> simp at h
  | gcil2 _ hgci _ _ => intro hs; rcases hs.1 _ hgci with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
  | gcir =>
    intro hs; have hcon := hs.2.2.1; dsimp only at hcon
    exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.gci _ _) _) (by simp)
  | qAtMostL _ _ hA _ _ _ ih₂ =>
    intro hs; rcases hs.2.1 _ hA with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · simp at h
    · simp at h
    · injection h with _ hc; injection hc with h1 h2 h3; subst h1 h2 h3
      exact ih₂ 0 1 (by decide) ⟨fun F hF => (Multiset.mem_cons.mp hF).elim
        (fun h => Or.inr ⟨_, _, h⟩) (hs.1 F), hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  | qAtLeastR _ _ _ _ _ _ ih₂ =>
    intro hs; rcases hs.2.2.2.2 _ (Multiset.mem_cons_self _ _) with h | ⟨_, h⟩
    · injection h with ha hc; cases ha; injection hc with hn hr hA; subst hn hr hA
      have hcnt := hs.2.2.2.1; rw [Multiset.count_cons_self] at hcnt
      exact ih₂ 0 1 (by decide) ⟨fun F hF => (Multiset.mem_cons.mp hF).elim
        (fun h => Or.inr ⟨_, _, h⟩) (hs.1 F), fun X hX => (Multiset.mem_cons.mp hX).elim
        (fun h => Or.inr (Or.inr ⟨"a", h⟩)) (hs.2.1 X), hs.2.2.1, by dsimp only; omega,
        fun X hX => hs.2.2.2.2 X (Multiset.mem_cons_of_mem hX)⟩
    · simp at h
  | eql _ _ ih | eqeucl _ _ _ _ ih => intro hs; exact ih ⟨fun F hF =>
      (Multiset.mem_cons.mp hF).elim (fun h => Or.inr ⟨_, _, h⟩) (hs.1 F),
      hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  | eqrepliAtom _ _ ha _ ih =>
    intro hs; rcases hs.2.1 _ ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · injection h with _ hc; injection hc with hC; subst hC
      exact ih ⟨hs.1, fun X hX => (Multiset.mem_cons.mp hX).elim
        (fun h => Or.inl ⟨_, h⟩) (hs.2.1 X), hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
    · simp at h
    · simp at h
  | eqrepliiAtom _ _ _ hrep _ ih => intro hs; exact ih ⟨fun F' hF' =>
      (Multiset.mem_cons.mp hF').elim (fun h => by
        subst h; cases hrep with
        | role r _ _ => exact Or.inl ⟨r, _, _, rfl⟩
        | eq _ _ => exact Or.inr ⟨_, _, rfl⟩)
      (hs.1 F'), hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- `erratum2Sequent` is underivable under the literal `(≥ n r. P_r)` rule. -/
theorem erratum2Sequent_not_litNumDerivable : ¬ Nonempty (LitNumDeriv erratum2Sequent) := by
  rintro ⟨d⟩
  refine SafeLit2.false d rfl ⟨fun F hF => Or.inl ⟨.atom "r", "a", "b₁",
    by simpa [erratum2Sequent_def] using hF⟩, fun X hX => Or.inl ⟨"b₁",
    by simpa [erratum2Sequent_def] using hX⟩, rfl, by simp [erratum2Sequent_def],
    fun X hX => Or.inl (by simpa [erratum2Sequent_def] using hX)⟩

/-- Invertibility-counterexample sequent for `n = 2` in literal `(≥ n r. P_r)`. -/
def erratum2InvSequent : Sequent String String String Unit :=
  ⟨{.role (.atom "r") "a" "x₁", .role (.atom "r") "a" "x₂", .role (.atom "r") "a" "x₃"},
   {⟨"x₁", .atom "C"⟩, ⟨"x₂", .atom "C"⟩, ⟨"x₃", .atom "C"⟩, ⟨"x₁", .dis (.atom "D") (.atom "E")⟩},
   {⟨"x₂", .atom "D"⟩, ⟨"x₃", .atom "E"⟩, ⟨"a", .atLeast 2 (.atom "r") (.atom "C")⟩}, 0⟩

lemma erratum2InvSequent_def : erratum2InvSequent =
    ⟨{.role (.atom "r") "a" "x₁", .role (.atom "r") "a" "x₂", .role (.atom "r") "a" "x₃"},
     {⟨"x₁", .atom "C"⟩, ⟨"x₂", .atom "C"⟩, ⟨"x₃", .atom "C"⟩,
      ⟨"x₁", .dis (.atom "D") (.atom "E")⟩},
     {⟨"x₂", .atom "D"⟩, ⟨"x₃", .atom "E"⟩, ⟨"a", .atLeast 2 (.atom "r") (.atom "C")⟩}, 0⟩ := by
  unfold erratum2InvSequent; rfl

/-- `erratum2InvSequent` is derivable in the repaired `G3ALCQ` calculus `Deriv g3alcqSpec`. -/
theorem erratum2InvSequent_derivable : Derivable g3alcqSpec erratum2InvSequent := by
  rw [derivable_def, erratum2InvSequent_def]
  let d0 : IntFormula String String String := ⟨"x₁", .dis (.atom "D") (.atom "E")⟩
  let R0 : Multiset (ExtFormula String String String Unit) :=
    {.role (.atom "r") "a" "x₁", .role (.atom "r") "a" "x₂", .role (.atom "r") "a" "x₃"}
  let S0 : Multiset (IntFormula String String String) :=
    {⟨"x₁", .atom "C"⟩, ⟨"x₂", .atom "C"⟩, ⟨"x₃", .atom "C"⟩}
  let P0 : Multiset (IntFormula String String String) :=
    {⟨"x₂", .atom "D"⟩, ⟨"x₃", .atom "E"⟩, ⟨"a", .atLeast 2 (.atom "r") (.atom "C")⟩}
  have hS : ({⟨"x₁", .atom "C"⟩, ⟨"x₂", .atom "C"⟩, ⟨"x₃", .atom "C"⟩, d0} :
      Multiset _) = d0 ::ₘ S0 := by
    change _ ::ₘ _ ::ₘ _ ::ₘ d0 ::ₘ 0 = d0 ::ₘ _ ::ₘ _ ::ₘ _ ::ₘ 0
    rw [Multiset.cons_swap _ d0, Multiset.cons_swap _ d0, Multiset.cons_swap _ d0]
  rw [hS]
  have br : ∀ y C2, .role (.atom "r") "a" y ∈ R0 → ⟨y, .atom "C"⟩ ∈ S0 →
      ⟨y, .atom C2⟩ ∈ P0 → Deriv g3alcqSpec ⟨R0, ⟨"x₁", .atom C2⟩ ::ₘ S0, P0, 0⟩ := by
    intro y C2 hry hyC hyC2
    refine Deriv.qAtLeastR (cfg := g3alcqSpec) rfl (n := 2) (r := .atom "r") (a := "a")
      (A := .atom "C") (b := fun i : Fin 2 => if i.val = 0 then "x₁" else y) ?_ (by simp [P0])
      ?_ ?_
    · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;>
        [exact Multiset.mem_cons_self _ _; exact hry; omega]
    · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;>
        [exact Deriv.idc (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (Multiset.mem_cons_self _ _);
         exact Deriv.idc (Multiset.mem_cons_of_mem hyC) (Multiset.mem_cons_self _ _); omega]
    · intro i j hij; rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
        simp only [Fin.lt_def] at hij <;> try omega
      exact Deriv.eqrepli (cfg := g3alcqSpec) rfl (a := "x₁") (b := y) (C := C2)
        (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
        (Deriv.idc (Multiset.mem_cons_self _ _) hyC2)
  exact ⟨Deriv.disl (br "x₂" "D" (by simp [R0]) (by simp [S0]) (by simp [P0]))
    (br "x₃" "E" (by simp [R0]) (by simp [S0]) (by simp [P0]))⟩

/-- `erratum2InvSequent` is semantically valid. -/
theorem erratum2InvSequent_valid : ValidSequent g3alcqSpec.ddrSchema erratum2InvSequent :=
  derivable_sound erratum2InvSequent_derivable

/-- Literal Premise 2 (`i = 0, j = 1`, `b_ext = ![x₁, x₂, x₃]`) dropping `a : (≥ 2 r. C)`. -/
def erratum2InvPremise : Sequent String String String Unit :=
  ⟨{.eq "x₁" "x₂", .role (.atom "r") "a" "x₁", .role (.atom "r") "a" "x₂",
    .role (.atom "r") "a" "x₃"},
   {⟨"a", .atMost 2 (.atom "r") (.atom "C")⟩, ⟨"x₁", .atom "C"⟩, ⟨"x₂", .atom "C"⟩,
    ⟨"x₃", .atom "C"⟩, ⟨"x₁", .dis (.atom "D") (.atom "E")⟩},
   {⟨"x₂", .atom "D"⟩, ⟨"x₃", .atom "E"⟩}, 0⟩

/-- Two-element `Bool` model (`x₁ = x₂ = false`, `x₃ = true`) falsifying `erratum2InvPremise`. -/
@[expose] def erratum2InvModel : Interpretation String String String where
  dom := Bool; nonempty := ⟨false⟩
  interpC | "C" => Set.univ | "D" => ∅ | "E" => {false} | _ => ∅
  interpR | "r" => {(false, false), (false, true)} | _ => ∅
  interpInd | "x₃" => true | _ => false

/-- Premise 2 of literal `(≥ 2 r. C_r)` on `erratum2InvSequent` is semantically invalid, refuting
height-preserving invertibility of literal `(≥ n r. P_r)`. -/
theorem erratum2InvPremise_invalid :
    ¬ ValidSequent g3alcqSpec.ddrSchema erratum2InvPremise := by
  intro hvalid
  have hsat := (satisfiesSequent_iff _ _ _).mp (hvalid.satisfies erratum2InvModel) ⟨?_, ?_⟩
  · rcases hsat with ⟨X, hX, hXsat⟩ | ⟨F, hF, _⟩
    · simp only [erratum2InvPremise, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> simp [erratum2InvModel] at hXsat
    · simp [erratum2InvPremise] at hF
  · intro F hF; simp only [erratum2InvPremise, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;> simp [erratum2InvModel]
  · intro X hX; simp only [erratum2InvPremise, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · simp only [satisfiesIF_def, Concept.interp_atMost, Set.mem_ofPred_eq]
      refine le_trans (Set.encard_le_encard (Set.subset_univ _)) ?_
      have huniv : (Set.univ : Set Bool) = insert true {false} := by ext b; cases b <;> simp
      rw [erratum2InvModel, huniv, Set.encard_insert_of_notMem (by simp), Set.encard_singleton]
      exact le_of_eq (by simp; rfl)
    all_goals simp [erratum2InvModel]

end Erratum2

/-! ### Erratum 3: Simultaneous All-Occurrence `(Rep_2(≈))` (`body-2.tex:661,720-723`) -/

section Erratum3

/-- Counterexample sequent `r(a, a), a ≈ b ⊢ r(a, b)` for simultaneous `(Rep_2(≈))`. -/
def erratum3Sequent : Sequent String String String Unit :=
  ⟨{.role (.atom "r") "a" "a", .eq "a" "b"}, 0, 0, {.role (.atom "r") "a" "b"}⟩

lemma erratum3Sequent_def : erratum3Sequent =
    ⟨{.role (.atom "r") "a" "a", .eq "a" "b"}, 0, 0, {.role (.atom "r") "a" "b"}⟩ := by
  unfold erratum3Sequent; rfl

/-- `erratum3Sequent` is derivable in the repaired `G3ALC(≈)` calculus `Deriv g3alceqSpec`. -/
theorem erratum3Sequent_derivable : Derivable g3alceqSpec erratum3Sequent := by
  rw [derivable_def, erratum3Sequent_def]
  exact ⟨Deriv.eqreplii (cfg := g3alceqSpec) rfl (a := "a") (b := "b")
    (F := .role (.atom "r") "a" "a") (F' := .role (.atom "r") "a" "b")
    (by simp) (Multiset.mem_cons_self _ _)
    (ReplaceAtomicEF.role (.atom "r") (OptRepl.refl "a" "b" "a")
      (optRepl_def _ _ _ _ ▸ Or.inr ⟨rfl, rfl⟩))
    (Deriv.idrRole (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))⟩

/-- `erratum3Sequent` is semantically valid. -/
theorem erratum3Sequent_valid : ValidSequent g3alceqSpec.ddrSchema erratum3Sequent :=
  derivable_sound erratum3Sequent_derivable

private def SafeLit3 (s : Sequent String String String Unit) : Prop :=
  (∀ F ∈ s.antEF, (∃ r x, F = .role r x x) ∨ (∃ x y, F = .eq x y)) ∧
  (∀ X ∈ s.antIF, ∃ x, X = ⟨x, .top⟩) ∧ (∀ X ∈ s.conIF, ∃ x, X = ⟨x, .bot⟩) ∧
  s.conEF = {.role (.atom "r") "a" "b"}

private lemma SafeLit3.false {bug : LitRuleBug} {s : Sequent String String String Unit}
    (d : LitDeriv bug s) : bug = .allOccRep2 → SafeLit3 s → False := by
  intro hbug
  induction d with
  | gcil1 hb | qAtMostL hb | qAtMostR hb | qAtLeastL hb | qAtLeastR hb
  | eqrepliAny hb | eqrepliiAny hb | rnegl hb | rnegr hb => cases hbug.symm.trans hb
  | eqrepliiAtom hb => rcases hb with hb | hb <;> cases hbug.symm.trans hb
  | idc hL _ | botl hL | alll _ hL _ | eqrepliAtom _ _ hL _ =>
    intro hs; rcases hs.2.1 _ hL with ⟨_, h⟩; simp at h
  | idrRole hL hR =>
    intro hs; have hcon := hs.2.2.2; simp only at hcon; rw [hcon, Multiset.mem_singleton] at hR
    cases hR; rcases hs.1 _ hL with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · injection h with _ h1 h2; subst h1; exact absurd h2 (by decide)
    · cases h
  | idrEq _ _ hR | eqr _ hR =>
    intro hs; have hcon := hs.2.2.2; simp only at hcon
    rw [hcon, Multiset.mem_singleton] at hR; simp at hR
  | topr hR | exr _ hR _ => intro hs; rcases hs.2.2.1 _ hR with ⟨_, h⟩; simp at h
  | botr _ ih => intro hs; exact ih ⟨hs.1, hs.2.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => ⟨_, h⟩) (hs.2.2.1 X), hs.2.2.2⟩
  | topl _ ih => intro hs; exact ih ⟨hs.1, fun X hX =>
      (Multiset.mem_cons.mp hX).elim (fun h => ⟨_, h⟩) (hs.2.1 X), hs.2.2.1, hs.2.2.2⟩
  | negl | disl | conl | exl =>
    intro hs; rcases hs.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩; simp at h
  | negr | disr | conr | allr =>
    intro hs; rcases hs.2.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩; simp at h
  | gcil2 _ hgci _ _ => intro hs; rcases hs.1 _ hgci with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
  | gcir =>
    intro hs; have hcon := hs.2.2.2; dsimp only at hcon
    exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.gci _ _) _) (by simp)
  | eql _ _ ih | eqeucl _ _ _ _ ih => intro hs; exact ih ⟨fun F hF =>
      (Multiset.mem_cons.mp hF).elim (fun h => Or.inr ⟨_, _, h⟩) (hs.1 F),
      hs.2.1, hs.2.2.1, hs.2.2.2⟩
  | eqrepliiAll _ _ hF _ ih =>
    intro hs; exact ih ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h => by
      subst h; rcases hs.1 _ hF with ⟨r, x, rfl⟩ | ⟨x, y, rfl⟩
      · rw [substEF_role]; exact Or.inl ⟨r, substInd _ _ x, rfl⟩
      · rw [substEF_eq]; exact Or.inr ⟨_, _, rfl⟩) (hs.1 G), hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- `erratum3Sequent` is underivable under simultaneous all-occurrence `(Rep_2(≈))`. -/
theorem erratum3Sequent_not_litEqAllDerivable : ¬ Nonempty (LitEqAllDeriv erratum3Sequent) := by
  rintro ⟨d⟩
  refine SafeLit3.false d rfl ⟨fun F hF => ?_, fun X hX => by simp [erratum3Sequent_def] at hX,
    fun X hX => by simp [erratum3Sequent_def] at hX, rfl⟩
  simp only [erratum3Sequent_def, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hF
  rcases hF with rfl | rfl <;> [exact Or.inl ⟨.atom "r", "a", rfl⟩; exact Or.inr ⟨"a", "b", rfl⟩]

end Erratum3

/-! ### Erratum 4: Non-Atomic `(Rep_1(≈))` and `(Rep_2(≈))` (`body-2.tex:688-723`) -/

section Erratum4

private def EqOk (k : ℕ) (x y : String) : Prop :=
  (x = y ∧ (x ≠ "a" ∨ 1 ≤ k)) ∨ (x = "a" ∧ y = "b") ∨ (2 ≤ k ∧ x = "b" ∧ y = "a")

private lemma EqOk.weaken {k m : ℕ} (hkm : k ≤ m) {x y : String} (h : EqOk k x y) :
    EqOk m x y := by
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · exact Or.inl ⟨rfl, hx.imp_right fun h1 => le_trans h1 hkm⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨le_trans hk hkm, rfl, rfl⟩)

private lemma EqOk.eucl {k : ℕ} {a b c : String} (hk : ¬ 2 ≤ k)
    (hab : EqOk k a b) (hac : EqOk k a c) : EqOk (k + 1) b c := by
  rcases hab with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨hk1, _⟩
  · exact hac.weaken (Nat.le_succ k)
  · rcases hac with ⟨rfl, hx⟩ | ⟨_, rfl⟩ | ⟨hk2, _⟩
    · exact Or.inr (Or.inr ⟨by simp at hx; omega, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl (by decide)⟩
    · omega
  · omega

private lemma EqOk.repl {k : ℕ} {a b x x' y y' : String} (hk : ¬ 2 ≤ k)
    (hab : EqOk k a b) (hxy : EqOk k x y)
    (hx : OptRepl a b x x') (hy : OptRepl a b y y') : EqOk (k + 1) x' y' := by
  rw [optRepl_def] at hx hy
  rcases hab with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨hk1, _⟩
  · rcases hx with rfl | ⟨rfl, rfl⟩ <;> rcases hy with rfl | ⟨rfl, rfl⟩ <;>
      exact hxy.weaken (Nat.le_succ k)
  · rcases hx with rfl | ⟨rfl, rfl⟩ <;> rcases hy with rfl | ⟨rfl, rfl⟩
    · exact hxy.weaken (Nat.le_succ k)
    · rcases hxy with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨hk2, _⟩ <;>
        [exact Or.inr (Or.inl ⟨rfl, rfl⟩); exact absurd h (by decide); omega]
    · rcases hxy with ⟨rfl, h1⟩ | ⟨_, rfl⟩ | ⟨hk2, _⟩ <;>
        [exact Or.inr (Or.inr ⟨by simp at h1; omega, rfl, rfl⟩);
         exact Or.inl ⟨rfl, Or.inl (by decide)⟩; omega]
    · exact Or.inl ⟨rfl, Or.inl (by decide)⟩
  · omega

private def RepState (isRep2 : Bool) (k : ℕ) (s : Sequent String String String Unit) : Prop :=
  (∀ F ∈ s.antEF, (∃ x y, F = .eq x y ∧ EqOk k x y) ∨
    (isRep2 = true ∧ F = .role (.atom "r") "b" "c")) ∧
  (∀ X ∈ s.antIF, (isRep2 = false ∧ X = ⟨"b", .atom "C"⟩) ∨ ∃ x, X = ⟨x, .top⟩) ∧
  (∀ X ∈ s.conIF, (isRep2 = false ∧ X = ⟨"a", .atom "C"⟩) ∨ ∃ x, X = ⟨x, .bot⟩) ∧
  s.conEF = if isRep2 then {.role (.atom "r") "a" "c"} else 0

private lemma RepState.weaken {isRep2 : Bool} {k m : ℕ} (hkm : k ≤ m)
    {s : Sequent String String String Unit} (hs : RepState isRep2 k s) : RepState isRep2 m s :=
  ⟨fun G hG => (hs.1 G hG).imp_left (fun ⟨x, y, heq, h⟩ => ⟨x, y, heq, h.weaken hkm⟩),
   hs.2.1, hs.2.2.1, hs.2.2.2⟩

private lemma repState_height {bug : LitRuleBug} {s : Sequent String String String Unit}
    (d : LitDeriv bug s) (isRep2 : Bool)
    (hbug : bug = if isRep2 then .nonAtomRep2 else .nonAtomRep1) :
    ∀ k : ℕ, RepState isRep2 k s → 3 ≤ k + d.height := by
  induction d with
  | gcil1 hb | qAtMostL hb | qAtMostR hb | qAtLeastL hb | qAtLeastR hb | eqrepliiAll hb =>
    cases isRep2 <;> cases hbug.symm.trans hb
  | eqrepliAtom hb _ ha _ =>
    intro k hs; cases isRep2
    · exact absurd hbug hb.2
    · rcases hs.2.1 _ ha with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
  | idc hL hR =>
    intro k hs; rcases hs.2.1 _ hL with ⟨_, h⟩ | ⟨_, h⟩
    · simp only [h] at hR; rcases hs.2.2.1 _ hR with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'
    · simp at h
  | idrRole hL hR =>
    intro k hs; have hcon := hs.2.2.2; cases isRep2 <;> simp only [ite_true] at hcon
    · exact absurd (hcon ▸ hR) (Multiset.notMem_zero _)
    · rw [hcon, Multiset.mem_singleton] at hR; cases hR
      rcases hs.1 _ hL with ⟨_, _, h, _⟩ | ⟨_, h⟩ <;> simp at h
  | idrEq _ _ hR | eqr _ hR =>
    intro k hs; have hcon := hs.2.2.2; cases isRep2 <;> simp only [ite_true] at hcon
    · exact absurd (hcon ▸ hR) (Multiset.notMem_zero _)
    · rw [hcon, Multiset.mem_singleton] at hR; simp at hR
  | botl h | alll _ h _ => intro k hs; rcases hs.2.1 _ h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  | topr h | exr _ h _ => intro k hs; rcases hs.2.2.1 _ h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp at h'
  | negl | disl | conl | exl =>
    intro k hs; rcases hs.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  | negr | disr | conr | allr =>
    intro k hs; rcases hs.2.2.1 _ (Multiset.mem_cons_self _ _) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  | gcil2 _ hgci _ _ =>
    intro k hs; rcases hs.1 _ hgci with ⟨_, _, h, _⟩ | ⟨_, h⟩ <;> simp at h
  | gcir =>
    intro k hs; have hcon := hs.2.2.2; cases isRep2 <;> simp only [ite_true] at hcon
    · exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.gci _ _) _) (by simp)
    · exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.gci _ _) _) (by simp)
  | rnegl hb =>
    intro k hs; cases isRep2
    · cases hbug.symm.trans hb
    · rcases hs.1 _ (Multiset.mem_cons_self _ _) with ⟨_, _, h, _⟩ | ⟨_, h⟩ <;> simp at h
  | rnegr hb =>
    intro k hs; cases isRep2
    · cases hbug.symm.trans hb
    · have hcon := hs.2.2.2; simp only [ite_true] at hcon
      exact absurd (hcon ▸ Multiset.mem_cons_self (ExtFormula.negRole _ _ _) _) (by simp)
  | botr _ ih =>
    intro k hs; have := ih k ⟨hs.1, hs.2.1, fun X hX => (Multiset.mem_cons.mp hX).elim
      (fun h => Or.inr ⟨_, h⟩) (hs.2.2.1 X), hs.2.2.2⟩; simp only [LitDeriv.height]; omega
  | topl _ ih =>
    intro k hs; have := ih k ⟨hs.1, fun X hX => (Multiset.mem_cons.mp hX).elim
      (fun h => Or.inr ⟨_, h⟩) (hs.2.1 X), hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
  | eql _ _ ih =>
    intro k hs; by_cases hk : 2 ≤ k
    · simp only [LitDeriv.height]; omega
    · have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
        Or.inl ⟨_, _, h, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩) ((hs.weaken (Nat.le_succ k)).1 G),
        hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
  | eqeucl _ hab hac _ ih =>
    intro k hs; by_cases hk : 2 ≤ k
    · simp only [LitDeriv.height]; omega
    · rcases hs.1 _ hab with ⟨_, _, heq₁, huv⟩ | ⟨_, h⟩ <;> [skip; simp at h]
      rcases hs.1 _ hac with ⟨_, _, heq₂, huw⟩ | ⟨_, h⟩ <;> [skip; simp at h]
      injection heq₁ with h1 h2; injection heq₂ with h3 h4; subst h1 h2 h3 h4
      have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
        Or.inl ⟨_, _, h, EqOk.eucl hk huv huw⟩) ((hs.weaken (Nat.le_succ k)).1 G),
        hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
  | eqrepliAny hb hab ha _ ih =>
    cases isRep2
    · intro k hs; by_cases hk : 2 ≤ k
      · simp only [LitDeriv.height]; omega
      · rcases hs.1 _ hab with ⟨_, _, heq, huv⟩ | ⟨h, _⟩ <;> [skip; cases h]
        injection heq with h1 h2; subst h1 h2
        rcases hs.2.1 _ ha with ⟨_, h⟩ | ⟨_, h⟩
        · injection h with hua hA; subst hua hA
          rcases huv with ⟨hbv, _⟩ | ⟨hba, _⟩ | ⟨hk1, _⟩
          · subst hbv
            have := ih (k + 1) ⟨(hs.weaken (Nat.le_succ k)).1, fun X hX =>
              (Multiset.mem_cons.mp hX).elim (fun h' => Or.inl ⟨rfl, h'⟩) (hs.2.1 X),
              hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
          · simp at hba
          · omega
        · cases h
          have := ih (k + 1) ⟨(hs.weaken (Nat.le_succ k)).1, fun X hX =>
            (Multiset.mem_cons.mp hX).elim (fun h' => Or.inr ⟨_, h'⟩) (hs.2.1 X),
            hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
    · cases hbug.symm.trans hb
  | eqrepliiAtom hb hab hF hrep _ ih =>
    cases isRep2
    · intro k hs; by_cases hk : 2 ≤ k
      · simp only [LitDeriv.height]; omega
      · rcases hs.1 _ hab with ⟨_, _, heq, huv⟩ | ⟨h, _⟩ <;> [skip; cases h]
        injection heq with h1 h2; subst h1 h2
        rcases hs.1 _ hF with ⟨_, _, hFxy, hxy⟩ | ⟨h, _⟩ <;> [skip; cases h]
        subst hFxy; cases hrep with
        | eq hx hy =>
          have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
            Or.inl ⟨_, _, h, EqOk.repl hk huv hxy hx hy⟩) ((hs.weaken (Nat.le_succ k)).1 G),
            hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
    · rcases hb with h | h <;> cases hbug.symm.trans h
  | eqrepliiAny hb hab hF hrep _ ih =>
    cases isRep2
    · cases hbug.symm.trans hb
    · intro k hs; by_cases hk : 2 ≤ k
      · simp only [LitDeriv.height]; omega
      · rcases hs.1 _ hab with ⟨_, _, heq, huv⟩ | ⟨_, h⟩ <;> [skip; simp at h]
        injection heq with h1 h2; subst h1 h2
        rcases hs.1 _ hF with ⟨_, _, hFxy, hxy⟩ | ⟨_, hFrole⟩
        · subst hFxy; cases hrep with
          | eq hx hy =>
            have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
              Or.inl ⟨_, _, h, EqOk.repl hk huv hxy hx hy⟩) ((hs.weaken (Nat.le_succ k)).1 G),
              hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
          | refl _ =>
            have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
              Or.inl ⟨_, _, h, hxy.weaken (Nat.le_succ k)⟩) ((hs.weaken (Nat.le_succ k)).1 G),
              hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega
        · subst hFrole
          have hF' : ∀ {a' b'} {G : ExtFormula String String String Unit},
              EqOk k a' b' → ReplaceEF a' b' (.role (.atom "r") "b" "c") G →
              G = .role (.atom "r") "b" "c" := by
            intro a' b' G huv' hG; cases hG with
            | role _ hx hy =>
              rw [optRepl_def] at hx hy; rcases huv' with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨hk1, _⟩
              · rcases hx with rfl | ⟨h1, rfl⟩ <;> rcases hy with rfl | ⟨h2, rfl⟩ <;> simp_all
              · rcases hx with rfl | ⟨hx1, _⟩
                · rcases hy with rfl | ⟨hy1, _⟩ <;> [rfl; simp at hy1]
                · simp at hx1
              · omega
            | refl _ => rfl
          have := ih (k + 1) ⟨fun G hG => (Multiset.mem_cons.mp hG).elim (fun h =>
            Or.inr ⟨rfl, h.trans (hF' huv hrep)⟩) ((hs.weaken (Nat.le_succ k)).1 G),
            hs.2.1, hs.2.2.1, hs.2.2.2⟩; simp only [LitDeriv.height]; omega

/-- Conclusion sequent `a ≈ b, a : ¬C, b : C ⊢ ∅` for non-atomic `(Rep_1(≈))`. -/
def erratum4Rep1Concl : Sequent String String String Unit :=
  ⟨{.eq "a" "b"}, {⟨"a", .neg (.atom "C")⟩, ⟨"b", .atom "C"⟩}, 0, 0⟩

/-- `(¬_l)`-inverted premise `a ≈ b, b : C ⊢ a : C` of `erratum4Rep1Concl`. -/
def erratum4Rep1Prem : Sequent String String String Unit :=
  ⟨{.eq "a" "b"}, {⟨"b", .atom "C"⟩}, {⟨"a", .atom "C"⟩}, 0⟩

/-- `erratum4Rep1Concl` has a `LitRep1Deriv` of height `≤ 2`. -/
theorem erratum4Rep1_concl_height_le_two :
    ∃ d : LitRep1Deriv erratum4Rep1Concl, d.height ≤ 2 :=
  ⟨LitDeriv.eqrepliAny rfl (a := "a") (b := "b") (A := .neg (.atom "C"))
    (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    (LitDeriv.negl (LitDeriv.idc (by simp) (Multiset.mem_cons_self _ _))), by decide⟩

/-- `erratum4Rep1Prem` has no `LitRep1Deriv` of height `≤ 2`, refuting hp-invertibility of
non-atomic `(Rep_1(≈))`. -/
theorem erratum4Rep1_prem_not_le_two :
    ¬ ∃ d : LitRep1Deriv erratum4Rep1Prem, d.height ≤ 2 := by
  rintro ⟨d, hd⟩
  have hge := repState_height d false rfl 0 ⟨fun F hF => Or.inl ⟨"a", "b",
    by simpa [erratum4Rep1Prem] using hF, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    fun X hX => Or.inl ⟨rfl, by simpa [erratum4Rep1Prem] using hX⟩,
    fun X hX => Or.inl ⟨rfl, by simpa [erratum4Rep1Prem] using hX⟩, rfl⟩
  omega

/-- Conclusion sequent `a ≈ b, ¬r(a, c), r(b, c) ⊢ ∅` for non-atomic `(Rep_2(≈))`. -/
def erratum4Rep2Concl : Sequent String String String Unit :=
  ⟨{.eq "a" "b", .negRole (.atom "r") "a" "c", .role (.atom "r") "b" "c"}, 0, 0, 0⟩

/-- `(¬R_l)`-inverted premise `a ≈ b, r(b, c) ⊢ r(a, c)` of `erratum4Rep2Concl`. -/
def erratum4Rep2Prem : Sequent String String String Unit :=
  ⟨{.eq "a" "b", .role (.atom "r") "b" "c"}, 0, 0, {.role (.atom "r") "a" "c"}⟩

/-- `erratum4Rep2Concl` has a `LitRep2Deriv` of height `≤ 2`. -/
theorem erratum4Rep2_concl_height_le_two :
    ∃ d : LitRep2Deriv erratum4Rep2Concl, d.height ≤ 2 :=
  ⟨LitDeriv.eqrepliiAny rfl (a := "a") (b := "b")
    (F := .negRole (.atom "r") "a" "c") (F' := .negRole (.atom "r") "b" "c")
    (Multiset.mem_cons_self _ _) (by simp)
    (ReplaceEF.negRole (.atom "r")
      (optRepl_def _ _ _ _ ▸ Or.inr ⟨rfl, rfl⟩) (OptRepl.refl "a" "b" "c"))
    (LitDeriv.rnegl rfl (LitDeriv.idrRole (by simp) (Multiset.mem_cons_self _ _))),
    by decide⟩

/-- `erratum4Rep2Prem` has no `LitRep2Deriv` of height `≤ 2`, refuting hp-invertibility of
non-atomic `(Rep_2(≈))`. -/
theorem erratum4Rep2_prem_not_le_two :
    ¬ ∃ d : LitRep2Deriv erratum4Rep2Prem, d.height ≤ 2 := by
  rintro ⟨d, hd⟩
  have hge := repState_height d true rfl 0 ⟨fun F hF => by
    simp only [erratum4Rep2Prem, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact Or.inl ⟨"a", "b", rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨rfl, rfl⟩,
    fun X hX => by simp [erratum4Rep2Prem] at hX,
    fun X hX => by simp [erratum4Rep2Prem] at hX, rfl⟩
  omega

end Erratum4

end

end Papers.arxiv_2206_09020
