module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.GroupTheory.Equations.ConjunctCompiler
public import PaperLib.GroupTheory.Equations.DiophantineProblem
public import PaperLib.GroupTheory.Equations.HyperbolicPillar
public import PaperLib.GroupTheory.Geometric.GraphProduct.EquationsPillar
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic
import Mathlib.GroupTheory.Abelianization.Finite
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Groups with Finite Abelianization: Recognisable Constraints and Decidability

Formalization of Section 4 (`\label{sec:fin_ab}`, lines 622–740) and Theorem C (lines 163–169) of
Laura Ciobanu and Albert Garreta, *Group equations with abelian predicates*
(`main__1_.tex`), built strictly on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

- **Recognisable subsets & Herbst–Thomas (`\label{rmk:recognisable}`)**:
  `Group.Generators.recognisable_iff_leftCosets`,
  `Group.Generators.recognisable_iff_normal`,
  `Group.Generators.recognisable_independent_of_generators`,
  `Group.Generators.recognisable_isRational`.
- **Reduction from `DP(G, ab)` to recognisable constraints (`\label{thm:finiteab}`)**:
  `abelianConstraintFamily`, `isRecognisable_abelianConstraintFamily`,
  `clauseToAbelianConstraint`, `primrec_clauseToAbelianConstraint`,
  `isSatisfiable_ab_iff_eqConstraint`, `finiteAb_isDecidableDPAb_of_computablePred_eqConstraint`.
- **Quasi-isometrically embeddable rational constraints & hyperbolic groups
  (`\label{def:rat_con}`, `\label{thm:hyp_finiteab}`)**:
  `Group.Generators.recognisable_isQIEmbeddableRational_of_isWordHyperbolicGroup`,
  `hyperbolic_finiteAb_isDecidableDPAb`, `cycleGraph5_racg_isDecidableDPAb`.
- **Graph products of finite groups & right-angled Coxeter groups
  (`\label{ex:graph_product}`, `\label{thm:graph_prod}`, `\label{thm:RACG}`)**:
  `exGraphProduct`, `exGraphProductGen`, `exGraphProductGen_orderOf`,
  `exGraphProduct_commute_adj`, `exGraphProductAbelianizationEquiv`,
  `exGraphProduct_isDecidableDPAb`, `graphProduct_finite_isDecidableDPAb`,
  `racg_isDecidableDPAb`.
- **Intro Theorem C**:
  `thmC_finiteAb_reducible`, `thmC_hyperbolic_finiteAb`,
  `thmC_graphProduct_finite`, `thmC_racg`.

## Source correspondence

Anchored to `main__1_.tex` (lines 163–169 and 622–740):

- `\label{rmk:recognisable}`: `Group.Generators.recognisable_iff_leftCosets`,
  `Group.Generators.recognisable_iff_normal`,
  `Group.Generators.recognisable_independent_of_generators`.
- `\label{thm:finiteab}`: `abelianConstraintFamily`, `isRecognisable_abelianConstraintFamily`,
  `clauseToAbelianConstraint`, `primrec_clauseToAbelianConstraint`,
  `isSatisfiable_ab_iff_eqConstraint`, `finiteAb_isDecidableDPAb_of_computablePred_eqConstraint`.
- `\label{def:rat_con}`: `Group.Generators.IsQIEmbedded`,
  `Group.Generators.IsQIEmbeddableRational`,
  `Group.Generators.recognisable_isQIEmbeddableRational_of_isWordHyperbolicGroup`.
- `\label{thm:hyp_finiteab}`: `hyperbolic_finiteAb_isDecidableDPAb`,
  `cycleGraph5_racg_isDecidableDPAb`.
- `\label{ex:graph_product}`: `exGraphProduct`, `exGraphProductGen`,
  `exGraphProductGen_orderOf`, `exGraphProduct_commute_adj`,
  `exGraphProductAbelianizationEquiv`, `exGraphProduct_isDecidableDPAb`.
- `\label{thm:graph_prod}`: `graphProduct_finite_isDecidableDPAb`.
- `\label{thm:RACG}`: `racg_isDecidableDPAb`.
- Theorem C (lines 163–169): `thmC_finiteAb_reducible`, `thmC_hyperbolic_finiteAb`,
  `thmC_graphProduct_finite`, `thmC_racg`.

## Formalization notes

- Minor omission in Theorem C (lines 163–169): the first sentence states "Let $G$ be a group where
  the $\mathcal{DP}$ with recognisable constraints is decidable. Then $\mathcal{DP}(G, \mathrm{ab})$
  is decidable", omitting the finite-abelianisation hypothesis explicitly stated in Proposition
  `\label{thm:finiteab}` and in the surrounding prose (line 161). Here `thmC_finiteAb_reducible`
  records the faithful finite-abelianisation statement `[Finite (Abelianization G)]`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13946.FiniteAbelianization

section RecognisableRemark

/-- Remark 4.1 (left-coset characterization): a subset `L ⊆ G` is
recognisable if and only if it is a union of left cosets of a finite-index subgroup `H ≤ G`. -/
theorem recognisable_iff_leftCosets {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (L : Set G) :
    P.IsRecognisable L ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g h : G, g ∈ L → g⁻¹ * h ∈ H → h ∈ L :=
  P.isRecognisable_iff_exists_finiteIndex_leftCosets L

/-- Remark 4.1 (normal finite-index characterization): a subset `L ⊆ G` is
recognisable if and only if it is a union of cosets of a normal finite-index subgroup `N ⊴ G`. -/
theorem recognisable_iff_normal {G ι : Type*} [Group G] (P : Group.Generators G ι) (L : Set G) :
    P.IsRecognisable L ↔
      ∃ (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex),
        ∀ g h : G, QuotientGroup.mk' N g = QuotientGroup.mk' N h → (g ∈ L ↔ h ∈ L) :=
  P.isRecognisable_iff_exists_normal_finiteIndex L

/-- Remark 4.1 (generator independence): recognisability of `L ⊆ G` is
independent of the choice of generating family. -/
theorem recognisable_independent_of_generators {G ι₁ ι₂ : Type*} [Group G]
    (P₁ : Group.Generators G ι₁) (P₂ : Group.Generators G ι₂) (L : Set G) :
    P₁.IsRecognisable L ↔ P₂.IsRecognisable L :=
  Group.Generators.isRecognisable_iff_of_generators P₁ P₂ L

/-- Every recognisable subset of a group is rational. -/
theorem recognisable_isRational {G ι : Type*} [Group G] (P : Group.Generators G ι) {L : Set G}
    (hL : P.IsRecognisable L) : P.IsRational L :=
  hL.isRational

end RecognisableRemark

section FiniteAbelianizationReduction

/-- Two-element constraint family `(Abelianization.of ⁻¹' {1}, ∅)` used to encode abelianisation
predicates `ab(u) = ab(v)` and invalid relation atoms as unary recognisable constraints. -/
def abelianConstraintFamily (G : Type*) [Group G] : Fin 2 → Set G
  | 0 => Group.Abelianization.of ⁻¹' ({1} : Set (Group.Abelianization G))
  | 1 => ∅

@[simp]
theorem abelianConstraintFamily_zero (G : Type*) [Group G] :
    abelianConstraintFamily G 0 =
      Group.Abelianization.of ⁻¹' ({1} : Set (Group.Abelianization G)) := rfl

@[simp]
theorem abelianConstraintFamily_one (G : Type*) [Group G] :
    abelianConstraintFamily G 1 = ∅ := rfl

/-- When `Abelianization G` is finite, both sets in `abelianConstraintFamily G` are recognisable
with respect to any generating family `P`. -/
theorem isRecognisable_abelianConstraintFamily {G ι : Type*} [Group G]
    [Finite (Group.Abelianization G)]
    (P : Group.Generators G ι) (j : Fin 2) :
    P.IsRecognisable (abelianConstraintFamily G j) := by
  fin_cases j
  · exact P.isRecognisable_preimage_abelianization {1}
  · exact P.isRecognisable_empty

/-- Extracts `(u, v)` from a two-element argument list `[u, v]`, returning `none` otherwise. -/
def atomArgsPair? {ι : Type*} (args : List (GroupEqWord ι)) :
    Option (GroupEqWord ι × GroupEqWord ι) :=
  List.casesOn args none fun u t1 ↦
    List.casesOn t1 none fun v t2 ↦
      List.casesOn t2 (some (u, v)) fun _ _ ↦ none

private lemma atomArgsPair_eq_some_iff {ι : Type*} {args : List (GroupEqWord ι)}
    {u v : GroupEqWord ι} :
    atomArgsPair? args = some (u, v) ↔ args = [u, v] := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp [atomArgsPair?]

private lemma primrec_atomArgsPair {ι : Type*} [Primcodable ι] :
    Primrec (atomArgsPair? (ι := ι)) := by
  have h2 : Primrec₂
      (fun (p : List (GroupEqWord ι) × (GroupEqWord ι × List (GroupEqWord ι)))
           (q : GroupEqWord ι × List (GroupEqWord ι)) ↦
        List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) q.2
          (some (p.2.1, q.1)) fun _ _ ↦ none) := by
    refine Primrec₂.mk ?_
    refine Primrec.list_casesOn (β := GroupEqWord ι)
      (Primrec.snd.comp Primrec.snd :
        Primrec (fun r : (List (GroupEqWord ι) × (GroupEqWord ι × List (GroupEqWord ι))) ×
          (GroupEqWord ι × List (GroupEqWord ι)) ↦ r.2.2)) ?_
      (Primrec.const (none : Option (GroupEqWord ι × GroupEqWord ι))).to₂
    exact Primrec.option_some.comp <|
      Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have h1 : Primrec₂
      (fun (_ : List (GroupEqWord ι)) (p : GroupEqWord ι × List (GroupEqWord ι)) ↦
        List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) p.2 none
          fun v t2 ↦ List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) t2
            (some (p.1, v)) fun _ _ ↦ none) :=
    Primrec₂.mk <|
      Primrec.list_casesOn (β := GroupEqWord ι)
        (Primrec.snd.comp Primrec.snd :
          Primrec (fun r : List (GroupEqWord ι) × (GroupEqWord ι × List (GroupEqWord ι)) ↦ r.2.2))
        (Primrec.const (none : Option (GroupEqWord ι × GroupEqWord ι))) h2
  have h0 : Primrec (fun args : List (GroupEqWord ι) ↦
      List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) args none
        fun u t1 ↦ List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) t1 none
          fun v t2 ↦ List.casesOn (motive := fun _ ↦ Option (GroupEqWord ι × GroupEqWord ι)) t2
            (some (u, v)) fun _ _ ↦ none) :=
    Primrec.list_casesOn (β := GroupEqWord ι)
      (Primrec.id : Primrec (fun l : List (GroupEqWord ι) ↦ l))
      (Primrec.const (none : Option (GroupEqWord ι × GroupEqWord ι))) h1
  exact h0.of_eq fun _ ↦ rfl

/-- Single fold step translating a relational atom into an auxiliary equation and a unary
constraint. -/
def atomFoldStep {ι : Type*}
    (acc : (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) (a : GroupRelAtom ι) :
    (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ :=
  if a.rel = 0 then
    Option.casesOn (atomArgsPair? a.args)
      ((acc.1.1, (acc.2, 1) :: acc.1.2), acc.2 + 1)
      fun p ↦ ((FreeGroup.of (.inr acc.2) * (p.1 * p.2⁻¹)⁻¹ :: acc.1.1,
        (acc.2, 0) :: acc.1.2), acc.2 + 1)
  else ((acc.1.1, (acc.2, 1) :: acc.1.2), acc.2 + 1)

private lemma primrec_atomFoldStep {ι : Type*} [Primcodable ι] :
    Primrec (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
      atomFoldStep q.1 q.2) := by
  have hrel0 : PrimrecPred
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        q.2.rel = 0) :=
    Primrec.eq.comp (GroupRelAtom.primrec_rel.comp Primrec.snd) (Primrec.const 0)
  have hvar : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have heqs : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcons : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hfail : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        ((q.1.1.1, (q.1.2, (1 : Fin 2)) :: q.1.1.2), q.1.2 + 1)) :=
    Primrec.pair
      (Primrec.pair heqs (Primrec.list_cons.comp (Primrec.pair hvar (Primrec.const 1)) hcons))
      (Primrec.succ.comp hvar)
  have hpairOpt : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        atomArgsPair? q.2.args) :=
    primrec_atomArgsPair.comp (GroupRelAtom.primrec_args.comp Primrec.snd)
  have hsucc : Primrec₂
      (fun (q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι)
          (p : GroupEqWord ι × GroupEqWord ι) ↦
        ((FreeGroup.of (.inr q.1.2) * (p.1 * p.2⁻¹)⁻¹ :: q.1.1.1,
          (q.1.2, (0 : Fin 2)) :: q.1.1.2), q.1.2 + 1)) := by
    refine Primrec₂.mk ?_
    have hrvar : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ r.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hreqs : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ r.1.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hrcons : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ r.1.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hZ : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦
        FreeGroup.of (α := ι ⊕ ℕ) (.inr r.1.1.2) :=
      FreeGroup.primrec_of.comp (Primrec.sumInr.comp hrvar)
    have hu : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ r.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hv : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ r.2.2 :=
      Primrec.snd.comp Primrec.snd
    have huvInv : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦ (r.2.1 * r.2.2⁻¹)⁻¹ :=
      FreeGroup.primrec_inv.comp (FreeGroup.primrec₂_mul.comp hu (FreeGroup.primrec_inv.comp hv))
    have hnewEq : Primrec fun r : (((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) ×
        GroupRelAtom ι) × (GroupEqWord ι × GroupEqWord ι) ↦
        FreeGroup.of (.inr r.1.1.2) * (r.2.1 * r.2.2⁻¹)⁻¹ :=
      FreeGroup.primrec₂_mul.comp hZ huvInv
    exact Primrec.pair
      (Primrec.pair (Primrec.list_cons.comp hnewEq hreqs)
        (Primrec.list_cons.comp (Primrec.pair hrvar (Primrec.const 0)) hrcons))
      (Primrec.succ.comp hrvar)
  have hbranch : Primrec
      (fun q : ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι ↦
        (Option.casesOn (atomArgsPair? q.2.args)
          ((q.1.1.1, (q.1.2, (1 : Fin 2)) :: q.1.1.2), q.1.2 + 1)
          (fun p : GroupEqWord ι × GroupEqWord ι ↦
            ((FreeGroup.of (.inr q.1.2) * (p.1 * p.2⁻¹)⁻¹ :: q.1.1.1,
              (q.1.2, (0 : Fin 2)) :: q.1.1.2), q.1.2 + 1)) :
          (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ)) :=
    Primrec.option_casesOn
      (α := ((List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ) × GroupRelAtom ι)
      (β := GroupEqWord ι × GroupEqWord ι)
      (σ := (List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2)) × ℕ)
      hpairOpt hfail hsucc
  exact (Primrec.ite hrel0 hbranch hfail).of_eq fun _ ↦ rfl

/-- Explicit reduction from a `GroupEqClause ι` with abelianisation predicates to a finite system
of group equations with unary constraints (`abelianConstraintFamily G`, `\label{thm:finiteab}`).
-/
def clauseToAbelianConstraint {ι : Type*} [Primcodable ι] (c : GroupEqClause ι) :
    List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin 2) :=
  (c.atoms.foldl atomFoldStep ((c.eqs, []), c.varBound)).1

/-- `clauseToAbelianConstraint` is primitive recursive (hence `Computable`). -/
theorem primrec_clauseToAbelianConstraint {ι : Type*} [Primcodable ι] :
    Primrec (clauseToAbelianConstraint (ι := ι)) := by
  have hinit : Primrec fun c : GroupEqClause ι ↦
      ((c.eqs, ([] : List (ℕ × Fin 2))), c.varBound) :=
    Primrec.pair (Primrec.pair GroupEqClause.primrec_eqs (Primrec.const []))
      primrec_groupEqClause_varBound
  have hfold : Primrec fun c : GroupEqClause ι ↦
      c.atoms.foldl atomFoldStep ((c.eqs, []), c.varBound) :=
    Primrec.list_foldl GroupEqClause.primrec_atoms hinit
      (primrec_atomFoldStep.comp Primrec.snd).to₂
  exact Primrec.fst.comp hfold

private lemma le_foldr_max_nat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma atomFoldl_eqs_subset {ι : Type*} (l : List (GroupRelAtom ι))
    (eqs : List (FreeGroup (ι ⊕ ℕ))) (cons : List (ℕ × Fin 2)) (n : ℕ) :
    ∀ w ∈ eqs, w ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.1 := by
  induction l generalizing eqs cons n with
  | nil => intro w hw; exact hw
  | cons a t ih =>
    intro w hw
    simp only [List.foldl_cons, atomFoldStep]
    split_ifs
    · cases hopt : atomArgsPair? a.args with
      | none => exact ih _ _ _ w hw
      | some p => exact ih _ _ _ w (List.mem_cons_of_mem _ hw)
    · exact ih _ _ _ w hw

private lemma atomFoldl_eqs_mem_inv {ι : Type*} (l : List (GroupRelAtom ι))
    (eqs : List (FreeGroup (ι ⊕ ℕ))) (cons : List (ℕ × Fin 2)) (n : ℕ)
    {w : FreeGroup (ι ⊕ ℕ)} (hw : w ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.1) :
    w ∈ eqs ∨ ∃ (idx : ℕ) (hidx : idx < l.length) (u v : GroupEqWord ι),
      l[idx].rel = 0 ∧ atomArgsPair? l[idx].args = some (u, v) ∧
        w = FreeGroup.of (.inr (n + idx)) * (u * v⁻¹)⁻¹ := by
  induction l generalizing eqs cons n with
  | nil => exact Or.inl hw
  | cons a t ih =>
    simp only [List.foldl_cons, atomFoldStep] at hw
    by_cases hrel : a.rel = 0
    · simp only [hrel, ↓reduceIte] at hw
      cases hopt : atomArgsPair? a.args with
      | none =>
        rw [hopt] at hw
        rcases ih _ _ _ hw with h | ⟨idx, hidx, u, v, hr, hp, heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨idx + 1, Nat.succ_lt_succ hidx, u, v, hr, hp,
            by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using heq⟩
      | some p =>
        rw [hopt] at hw
        rcases ih _ _ _ hw with h | ⟨idx, hidx, u, v, hr, hp, heq⟩
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr ⟨0, Nat.zero_lt_succ _, p.1, p.2, hrel, hopt, rfl⟩
          · exact Or.inl h'
        · exact Or.inr ⟨idx + 1, Nat.succ_lt_succ hidx, u, v, hr, hp,
            by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using heq⟩
    · simp only [hrel, ↓reduceIte] at hw
      rcases ih _ _ _ hw with h | ⟨idx, hidx, u, v, hr, hp, heq⟩
      · exact Or.inl h
      · exact Or.inr ⟨idx + 1, Nat.succ_lt_succ hidx, u, v, hr, hp,
          by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using heq⟩

private lemma atomFoldl_cons_mem_inv {ι : Type*} (l : List (GroupRelAtom ι))
    (eqs : List (FreeGroup (ι ⊕ ℕ))) (cons : List (ℕ × Fin 2)) (n : ℕ)
    {p : ℕ × Fin 2} (hp : p ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.2) :
    p ∈ cons ∨
      (p.2 = 0 ∧ ∃ (idx : ℕ) (hidx : idx < l.length) (u v : GroupEqWord ι),
        l[idx].rel = 0 ∧ atomArgsPair? l[idx].args = some (u, v) ∧ p.1 = n + idx) ∨
      (p.2 = 1 ∧ ∃ (idx : ℕ) (hidx : idx < l.length),
        ¬ (l[idx].rel = 0 ∧ (atomArgsPair? l[idx].args).isSome)) := by
  induction l generalizing eqs cons n with
  | nil => exact Or.inl hp
  | cons a t ih =>
    simp only [List.foldl_cons, atomFoldStep] at hp
    by_cases hrel : a.rel = 0
    · simp only [hrel, ↓reduceIte] at hp
      cases hopt : atomArgsPair? a.args with
      | none =>
        rw [hopt] at hp
        rcases ih _ _ _ hp with h | ⟨hp2, idx, hidx, u, v, hr, ha, hp1⟩ | ⟨hp2, idx, hidx, hbad⟩
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inr ⟨rfl, 0, Nat.zero_lt_succ _, by simp [hopt]⟩)
          · exact Or.inl h'
        · exact Or.inr (Or.inl ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, u, v, hr, ha,
            by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp1⟩)
        · exact Or.inr (Or.inr ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, hbad⟩)
      | some q =>
        rw [hopt] at hp
        rcases ih _ _ _ hp with h | ⟨hp2, idx, hidx, u, v, hr, ha, hp1⟩ | ⟨hp2, idx, hidx, hbad⟩
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inl ⟨rfl, 0, Nat.zero_lt_succ _, q.1, q.2, hrel, hopt, rfl⟩)
          · exact Or.inl h'
        · exact Or.inr (Or.inl ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, u, v, hr, ha,
            by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp1⟩)
        · exact Or.inr (Or.inr ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, hbad⟩)
    · simp only [hrel, ↓reduceIte] at hp
      rcases ih _ _ _ hp with h | ⟨hp2, idx, hidx, u, v, hr, ha, hp1⟩ | ⟨hp2, idx, hidx, hbad⟩
      · rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inr (Or.inr ⟨rfl, 0, Nat.zero_lt_succ _, by simp [hrel]⟩)
        · exact Or.inl h'
      · exact Or.inr (Or.inl ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, u, v, hr, ha,
          by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp1⟩)
      · exact Or.inr (Or.inr ⟨hp2, idx + 1, Nat.succ_lt_succ hidx, hbad⟩)

private lemma atomFoldl_mem_cons_subset {ι : Type*} (l : List (GroupRelAtom ι))
    (eqs : List (FreeGroup (ι ⊕ ℕ))) (cons : List (ℕ × Fin 2)) (n : ℕ) :
    ∀ p ∈ cons, p ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.2 := by
  induction l generalizing eqs cons n with
  | nil => intro p hp; exact hp
  | cons a t ih =>
    intro p hp
    simp only [List.foldl_cons, atomFoldStep]
    split_ifs
    · cases hopt : atomArgsPair? a.args with
      | none => exact ih _ _ _ p (List.mem_cons_of_mem _ hp)
      | some q => exact ih _ _ _ p (List.mem_cons_of_mem _ hp)
    · exact ih _ _ _ p (List.mem_cons_of_mem _ hp)

private lemma atomFoldl_of_idx {ι : Type*} (l : List (GroupRelAtom ι))
    (eqs : List (FreeGroup (ι ⊕ ℕ))) (cons : List (ℕ × Fin 2)) (n : ℕ)
    {idx : ℕ} (hidx : idx < l.length) :
    (∀ (u v : GroupEqWord ι), l[idx].rel = 0 → atomArgsPair? l[idx].args = some (u, v) →
      FreeGroup.of (.inr (n + idx)) * (u * v⁻¹)⁻¹ ∈
          (l.foldl atomFoldStep ((eqs, cons), n)).1.1 ∧
        (n + idx, (0 : Fin 2)) ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.2) ∧
    (¬ (l[idx].rel = 0 ∧ (atomArgsPair? l[idx].args).isSome) →
      (n + idx, (1 : Fin 2)) ∈ (l.foldl atomFoldStep ((eqs, cons), n)).1.2) := by
  induction l generalizing eqs cons n idx with
  | nil => cases hidx
  | cons a t ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero, List.foldl_cons, atomFoldStep, Nat.add_zero]
      constructor
      · intro u v hrel hopt
        simp only [hrel, ↓reduceIte, hopt]
        exact ⟨atomFoldl_eqs_subset t _ _ (n + 1) _ List.mem_cons_self,
          atomFoldl_mem_cons_subset t _ _ (n + 1) _ List.mem_cons_self⟩
      · intro hbad
        by_cases hrel : a.rel = 0
        · have hnone : atomArgsPair? a.args = none := by
            cases hopt : atomArgsPair? a.args with
            | none => rfl
            | some q => exact False.elim (hbad ⟨hrel, by simp [hopt]⟩)
          simp only [hrel, ↓reduceIte, hnone]
          exact atomFoldl_mem_cons_subset t _ _ (n + 1) _ List.mem_cons_self
        · simp only [hrel, ↓reduceIte]
          exact atomFoldl_mem_cons_subset t _ _ (n + 1) _ List.mem_cons_self
    | succ idx' =>
      have hidx' : idx' < t.length := Nat.lt_of_succ_lt_succ hidx
      simp only [List.foldl_cons, List.getElem_cons_succ, atomFoldStep]
      have hrec := fun eqs' cons' ↦ ih eqs' cons' (n + 1) hidx'
      have hadd : n + (idx' + 1) = n + 1 + idx' := by omega
      rw [hadd]
      split_ifs
      · cases atomArgsPair? a.args with
        | none => exact hrec _ _
        | some q => exact hrec _ _
      · exact hrec _ _

/-- Soundness and completeness of `clauseToAbelianConstraint` (`\label{thm:finiteab}`):
a clause is satisfiable in `(G, abelianPredSpec G)` if and only if its compiled system is
satisfiable with `abelianConstraintFamily G` constraints. -/
theorem isSatisfiable_ab_iff_eqConstraint {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (c : GroupEqClause ι) :
    c.IsSatisfiable P (abelianPredSpec G) ↔
      P.EqConstraintSatisfiable (abelianConstraintFamily G) (clauseToAbelianConstraint c) := by
  classical
  constructor
  · rintro ⟨σ, heqs, hatoms⟩
    let σ' : ℕ → G := fun v ↦
      if v < c.varBound then σ v
      else match c.atoms[v - c.varBound]? with
      | none => 1
      | some a => match atomArgsPair? a.args with
        | none => 1
        | some p => GroupEqWord.eval P σ p.1 * (GroupEqWord.eval P σ p.2)⁻¹
    have hagree : ∀ v < c.varBound, σ' v = σ v := fun v hv ↦ by simp [σ', hv]
    refine ⟨σ', fun w hw ↦ ?_, fun p hp ↦ ?_⟩
    · dsimp only [clauseToAbelianConstraint] at hw
      rcases atomFoldl_eqs_mem_inv c.atoms c.eqs [] c.varBound hw with hmem | hnew
      · have hle : GroupEqWord.varBound w ≤ c.varBound := by
          rw [GroupEqClause.varBound_def]
          exact (le_foldr_max_nat (List.mem_map.mpr ⟨w, hmem, rfl⟩)).trans (le_max_left _ _)
        rw [← GroupEqWord.eval_def,
          GroupEqWord.eval_congr_lt P fun v hv ↦ hagree v (lt_of_lt_of_le hv hle)]
        exact heqs w hmem
      · obtain ⟨idx, hidx, u, v, hrel, hopt, rfl⟩ := hnew
        have ha_args : c.atoms[idx].args = [u, v] := atomArgsPair_eq_some_iff.mp hopt
        have hlt_u : ∀ x < u.varBound, σ' x = σ x := fun x hx ↦ hagree x <| by
          have hmem_a : c.atoms[idx] ∈ c.atoms := List.getElem_mem hidx
          have h1 : u.varBound ≤ c.atoms[idx].varBound := by
            rw [GroupRelAtom.varBound_def]
            exact le_foldr_max_nat (List.mem_map.mpr ⟨u, by simp [ha_args], rfl⟩)
          have h2 : c.atoms[idx].varBound ≤ c.varBound := by
            rw [GroupEqClause.varBound_def]
            exact (le_foldr_max_nat (List.mem_map.mpr ⟨_, hmem_a, rfl⟩)).trans (le_max_right _ _)
          exact lt_of_lt_of_le hx (h1.trans h2)
        have hlt_v : ∀ x < v.varBound, σ' x = σ x := fun x hx ↦ hagree x <| by
          have hmem_a : c.atoms[idx] ∈ c.atoms := List.getElem_mem hidx
          have h1 : v.varBound ≤ c.atoms[idx].varBound := by
            rw [GroupRelAtom.varBound_def]
            exact le_foldr_max_nat (List.mem_map.mpr ⟨v, by simp [ha_args], rfl⟩)
          have h2 : c.atoms[idx].varBound ≤ c.varBound := by
            rw [GroupEqClause.varBound_def]
            exact (le_foldr_max_nat (List.mem_map.mpr ⟨_, hmem_a, rfl⟩)).trans (le_max_right _ _)
          exact lt_of_lt_of_le hx (h1.trans h2)
        have hσ'_idx :
            σ' (c.varBound + idx) = GroupEqWord.eval P σ u * (GroupEqWord.eval P σ v)⁻¹ := by
          have hge : ¬ (c.varBound + idx < c.varBound) := by omega
          simp only [σ', hge, ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx,
            hopt]
        simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr]
        rw [← GroupEqWord.eval_def, ← GroupEqWord.eval_def, hσ'_idx,
          GroupEqWord.eval_congr_lt P hlt_u, GroupEqWord.eval_congr_lt P hlt_v, mul_inv_cancel]
    · dsimp only [clauseToAbelianConstraint] at hp
      rcases atomFoldl_cons_mem_inv c.atoms c.eqs [] c.varBound hp with
        hnil | ⟨hp2, idx, hidx, u, v, hrel, hopt, hp1⟩ | ⟨hp2, idx, hidx, hbad⟩
      · cases hnil
      · have hat := hatoms c.atoms[idx] (List.getElem_mem hidx)
        have ha_args : c.atoms[idx].args = [u, v] := atomArgsPair_eq_some_iff.mp hopt
        simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, hrel, List.getElem?_cons_zero,
          ha_args, List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
          Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ] at hat
        have hge : ¬ (c.varBound + idx < c.varBound) := by omega
        have hσ'_idx :
            σ' (c.varBound + idx) = GroupEqWord.eval P σ u * (GroupEqWord.eval P σ v)⁻¹ := by
          simp only [σ', hge, ↓reduceIte, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hidx,
            hopt]
        rw [hp1, hp2, abelianConstraintFamily_zero, Set.mem_preimage, Set.mem_singleton_iff,
          hσ'_idx, map_mul, map_inv, hat, mul_inv_cancel]
      · have hat := hatoms c.atoms[idx] (List.getElem_mem hidx)
        simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def] at hat
        by_cases hrel : c.atoms[idx].rel = 0
        · simp only [hrel, List.getElem?_cons_zero] at hat
          obtain ⟨hlen, _⟩ := hat
          rcases List.length_eq_two.mp hlen with ⟨u, v, huv⟩
          exact False.elim (hbad ⟨hrel, by simp [atomArgsPair_eq_some_iff.mpr huv]⟩)
        · have hge1 : 1 ≤ c.atoms[idx].rel := Nat.pos_of_ne_zero hrel
          rw [List.getElem?_eq_none (by simp [hge1])] at hat
          exact False.elim hat
  · rintro ⟨τ, heqs, hcons⟩
    dsimp only [clauseToAbelianConstraint] at heqs hcons
    refine ⟨τ, fun w hw ↦ ?_, ?_⟩
    · rw [GroupEqWord.eval_def]
      exact heqs w (atomFoldl_eqs_subset c.atoms c.eqs [] c.varBound w hw)
    · intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ha
      have hidx_res := atomFoldl_of_idx c.atoms c.eqs [] c.varBound hidx
      by_cases hgood : c.atoms[idx].rel = 0 ∧ (atomArgsPair? c.atoms[idx].args).isSome
      · obtain ⟨hrel, hsome⟩ := hgood
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
        have ha_args : c.atoms[idx].args = [p.1, p.2] := atomArgsPair_eq_some_iff.mp hp
        obtain ⟨heq_mem, hcon_mem⟩ := hidx_res.1 p.1 p.2 hrel hp
        have hev := heqs _ heq_mem
        have hcon := hcons _ hcon_mem
        simp only [abelianConstraintFamily_zero, Set.mem_preimage, Set.mem_singleton_iff] at hcon
        have hτ : τ (c.varBound + idx) =
            GroupEqWord.eval P τ p.1 * (GroupEqWord.eval P τ p.2)⁻¹ := by
          simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr] at hev
          rw [← GroupEqWord.eval_def, ← GroupEqWord.eval_def] at hev
          exact eq_of_mul_inv_eq_one hev
        rw [hτ, map_mul, map_inv, mul_inv_eq_one] at hcon
        simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, hrel, List.getElem?_cons_zero,
          ha_args, List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
          Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
        exact hcon
      · have hbad := hcons _ (hidx_res.2 hgood)
        simp only [abelianConstraintFamily_one, Set.mem_empty_iff_false] at hbad

/-- **Proposition `\label{thm:finiteab}`**: if `G` has finite abelianisation and the Diophantine
problem with recognisable constraints over `(G, P)` is decidable (specifically for
`abelianConstraintFamily G`), then `DP(G, ab)` is decidable (`IsDecidableDPAb P`). -/
theorem finiteAb_isDecidableDPAb_of_computablePred_eqConstraint {G ι : Type*} [Group G]
    [Primcodable ι] (P : Group.Generators G ι)
    (hdec : ComputablePred (P.EqConstraintSatisfiable (abelianConstraintFamily G))) :
    IsDecidableDPAb P :=
  ComputablePred.computable_of_manyOneReducible
    ⟨clauseToAbelianConstraint, primrec_clauseToAbelianConstraint.to_comp,
      fun c ↦ isSatisfiable_ab_iff_eqConstraint P c⟩
    hdec

/-- Corollary of Proposition `\label{thm:finiteab}`: if `G` has finite abelianisation and
satisfiability of finite systems of equations with arbitrary recognisable constraints over `(G, P)`
is decidable, then `DP(G, ab)` is decidable. -/
theorem finiteAb_isDecidableDPAb_of_forall_recognisable {G ι : Type*} [Group G]
    [Finite (Group.Abelianization G)] [Primcodable ι] (P : Group.Generators G ι)
    (hrec : ∀ {m : ℕ} (L : Fin m → Set G),
      (∀ j : Fin m, P.IsRecognisable (L j)) → ComputablePred (P.EqConstraintSatisfiable L)) :
    IsDecidableDPAb P :=
  finiteAb_isDecidableDPAb_of_computablePred_eqConstraint P
    (hrec (abelianConstraintFamily G) (isRecognisable_abelianConstraintFamily P))

end FiniteAbelianizationReduction

section HyperbolicFiniteAbelianization

/-- In a word-hyperbolic group (Definition 4.4), every recognisable subset over a finite
generating family is quasi-isometrically embeddable rational. -/
theorem recognisable_isQIEmbeddableRational_of_isWordHyperbolicGroup {G ι : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) [Finite ι] (P : Group.Generators G ι)
    {L : Set G} (hL : P.IsRecognisable L) :
    P.IsQIEmbeddableRational L :=
  hG.isQIEmbeddableRational_of_isRecognisable P hL

/-- **Theorem 4.3**: if `G` is word-hyperbolic with finite abelianisation,
then `DP(G, ab)` is decidable (`IsDecidableDPAb P`) for every finite `Primcodable` generating
family `P`. -/
theorem hyperbolic_finiteAb_isDecidableDPAb {G ι : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) [Finite (Group.Abelianization G)]
    [Finite ι] [Primcodable ι] (P : Group.Generators G ι) :
    IsDecidableDPAb P :=
  finiteAb_isDecidableDPAb_of_forall_recognisable P fun L hL ↦
    hG.computablePred_eqConstraintSatisfiable_recognisable P _ L hL

/-- Genuine non-degenerate witness for Theorem 4.3: the right-angled
Coxeter group on the `5`-cycle `SimpleGraph.cycleGraph 5` is nontrivial, word-hyperbolic, has
finite abelianisation, and has decidable `DP(W(C₅), ab)`. -/
theorem cycleGraph5_racg_isDecidableDPAb :
    Nontrivial (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup ∧
    TauCeti.IsWordHyperbolicGroup (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup ∧
    Finite (Group.Abelianization (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup) ∧
    ∃ n : ℕ, ∃ P : Group.Generators (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup (Fin n),
      IsDecidableDPAb P := by
  obtain ⟨hnt, hhyp⟩ := SimpleGraph.isWordHyperbolicGroup_racg_cycleGraph_five
  have hfin : Finite (Group.Abelianization (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup) :=
    PaperLib.SimpleGraph.RightAngledCoxeterGroup.finite_abelianization (SimpleGraph.cycleGraph 5)
  obtain ⟨n, ⟨P⟩⟩ :=
    PaperLib.SimpleGraph.RightAngledCoxeterGroup.exists_finite_generators (SimpleGraph.cycleGraph 5)
  exact ⟨hnt, hhyp, hfin, n, P, hyperbolic_finiteAb_isDecidableDPAb hhyp P⟩

end HyperbolicFiniteAbelianization

section GraphProductsAndRACGs

/-- Vertex groups of Example 4.5: `C₂, C₄, C₆, C₈`. -/
abbrev exVertexGroup (i : Fin 4) : Type := Multiplicative (ZMod (2 * (i.1 + 1)))

/-- Example 4.5: the graph product on the `4`-vertex path graph
`SimpleGraph.pathGraph 4` with cyclic vertex groups of orders `2, 4, 6, 8`. -/
abbrev exGraphProduct : Type := (SimpleGraph.pathGraph 4).GraphProduct exVertexGroup

/-- Canonical vertex generator `x_i` (`i : Fin 4`) of `exGraphProduct`. -/
def exGraphProductGen (i : Fin 4) : exGraphProduct :=
  SimpleGraph.GraphProduct.of (SimpleGraph.pathGraph 4) exVertexGroup i
    (Multiplicative.ofAdd (1 : ZMod (2 * (i.1 + 1))))

/-- Abelianisation of each cyclic vertex group `exVertexGroup i` is canonically isomorphic to
itself. -/
noncomputable def exVertexGroupAbelianizationEquiv (i : Fin 4) :
    Group.Abelianization (exVertexGroup i) ≃* exVertexGroup i :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift (MonoidHom.id _)) Group.Abelianization.of
    (by apply Group.Abelianization.hom_ext; ext x; simp)
    (by ext x; simp)

/-- Each vertex generator `exGraphProductGen i` has order `2 * (i.1 + 1)` (`2, 4, 6, 8`). -/
theorem exGraphProductGen_orderOf (i : Fin 4) :
    orderOf (exGraphProductGen i) = 2 * (i.1 + 1) := by
  have hpos : 0 < 2 * (i.1 + 1) := by omega
  refine (orderOf_eq_iff hpos).mpr ⟨?_, fun m hm hmp ↦ ?_⟩
  · dsimp only [exGraphProductGen]
    rw [← map_pow, ← ofAdd_nsmul]
    have hz : (2 * (i.1 + 1)) • (1 : ZMod (2 * (i.1 + 1))) = 0 := by
      fin_cases i <;> decide
    rw [hz, ofAdd_zero, map_one]
  · intro hpow
    let φ : exGraphProduct →* exVertexGroup i :=
      (exVertexGroupAbelianizationEquiv i).toMonoidHom.comp
        ((Pi.evalMonoidHom (fun j ↦ Group.Abelianization (exVertexGroup j)) i).comp
          ((PaperLib.SimpleGraph.GraphProduct.abelianizationEquivPi (SimpleGraph.pathGraph 4)
            exVertexGroup).toMonoidHom.comp Group.Abelianization.of))
    have h1 := congrArg φ hpow
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Pi.evalMonoidHom_apply,
      map_pow, map_one, exGraphProductGen,
      PaperLib.SimpleGraph.GraphProduct.abelianizationEquivPi_of_same] at h1
    have hev : exVertexGroupAbelianizationEquiv i
        (Group.Abelianization.of (Multiplicative.ofAdd (1 : ZMod (2 * (i.1 + 1))))) =
        Multiplicative.ofAdd (1 : ZMod (2 * (i.1 + 1))) := by
      simp [exVertexGroupAbelianizationEquiv]
    rw [hev] at h1
    change (Multiplicative.ofAdd (1 : ZMod (2 * (i.1 + 1)))) ^ m = 1 at h1
    rw [← ofAdd_nsmul] at h1
    have h0 : (m : ZMod (2 * (i.1 + 1))) = 0 := by
      simpa [nsmul_eq_mul] using Multiplicative.ofAdd.injective h1
    have hdiv : 2 * (i.1 + 1) ∣ m := (ZMod.natCast_eq_zero_iff m (2 * (i.1 + 1))).mp h0
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hmp hdiv) hm

/-- Adjacent generators along `SimpleGraph.pathGraph 4` commute in `exGraphProduct`
(Example 4.5). -/
theorem exGraphProduct_commute_adj :
    Commute (exGraphProductGen 0) (exGraphProductGen 1) ∧
    Commute (exGraphProductGen 1) (exGraphProductGen 2) ∧
    Commute (exGraphProductGen 2) (exGraphProductGen 3) :=
  ⟨SimpleGraph.GraphProduct.commute_of_adj (by simp [SimpleGraph.pathGraph_adj]) _ _,
   SimpleGraph.GraphProduct.commute_of_adj (by simp [SimpleGraph.pathGraph_adj]) _ _,
   SimpleGraph.GraphProduct.commute_of_adj (by simp [SimpleGraph.pathGraph_adj]) _ _⟩

/-- Abelianisation of `exGraphProduct` (Example 4.5):
`Abelianization exGraphProduct ≃* C₂ × C₄ × C₆ × C₈`. -/
noncomputable def exGraphProductAbelianizationEquiv :
    Group.Abelianization exGraphProduct ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 4) ×
        Multiplicative (ZMod 6) × Multiplicative (ZMod 8) :=
  let ePi := PaperLib.SimpleGraph.GraphProduct.abelianizationEquivPi
    (SimpleGraph.pathGraph 4) exVertexGroup
  let eVert : (∀ i : Fin 4, Group.Abelianization (exVertexGroup i)) ≃* (∀ i : Fin 4,
    exVertexGroup i) :=
    MulEquiv.piCongrRight exVertexGroupAbelianizationEquiv
  let eProd : (∀ i : Fin 4, exVertexGroup i) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 4) ×
        Multiplicative (ZMod 6) × Multiplicative (ZMod 8) :=
    { toFun := fun f ↦ (f 0, f 1, f 2, f 3)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ ↦ rfl
      map_mul' := fun f g ↦ rfl }
  (ePi.trans eVert).trans eProd

/-- **Theorem 4.6**: for every finite simple graph `Γ` and family `G` of
finite vertex groups, `DP(Γ.GraphProduct G, ab)` is decidable (`IsDecidableDPAb P`) for every
finite `Primcodable` generating family `P`. -/
theorem graphProduct_finite_isDecidableDPAb {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Γ.GraphProduct G) ι) :
    IsDecidableDPAb P := by
  have _ : Finite (Group.Abelianization (Γ.GraphProduct G)) :=
    PaperLib.SimpleGraph.GraphProduct.finite_abelianization Γ G
  exact finiteAb_isDecidableDPAb_of_forall_recognisable P fun L hL ↦
    PaperLib.SimpleGraph.GraphProduct.diekertLohrey_computablePred_exists_solution_recognisable
      Γ P L hL

/-- `DP(exGraphProduct, ab)` is decidable (Example 4.5, Theorem 4.6). -/
theorem exGraphProduct_isDecidableDPAb :
    IsDecidableDPAb
      (PaperLib.SimpleGraph.GraphProduct.finGenerators (SimpleGraph.pathGraph 4) exVertexGroup) :=
  graphProduct_finite_isDecidableDPAb (SimpleGraph.pathGraph 4)
    (PaperLib.SimpleGraph.GraphProduct.finGenerators (SimpleGraph.pathGraph 4) exVertexGroup)

/-- **Corollary 4.7**: for every finite simple graph `Γ` and every finite
`Primcodable` generating family `P` of `Γ.RightAngledCoxeterGroup`, `DP(W(Γ), ab)` is
decidable (`IsDecidableDPAb P`). -/
theorem racg_isDecidableDPAb {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators Γ.RightAngledCoxeterGroup ι) :
    IsDecidableDPAb P := by
  have _ : Finite (Group.Abelianization Γ.RightAngledCoxeterGroup) :=
    PaperLib.SimpleGraph.RightAngledCoxeterGroup.finite_abelianization Γ
  exact finiteAb_isDecidableDPAb_of_forall_recognisable P fun L hL ↦
    PaperLib.SimpleGraph.RightAngledCoxeterGroup.computablePred_exists_solution_recognisable
      Γ P L hL

end GraphProductsAndRACGs

section TheoremC

/-- **Theorem C (reduction part)**: if `G` has finite abelianisation and the Diophantine problem
with recognisable constraints over `(G, P)` is decidable, then `DP(G, ab)` is decidable. -/
theorem thmC_finiteAb_reducible {G ι : Type*} [Group G] [Finite (Group.Abelianization G)]
    [Primcodable ι] (P : Group.Generators G ι)
    (hrec : ∀ {m : ℕ} (L : Fin m → Set G),
      (∀ j : Fin m, P.IsRecognisable (L j)) → ComputablePred (P.EqConstraintSatisfiable L)) :
    IsDecidableDPAb P :=
  finiteAb_isDecidableDPAb_of_forall_recognisable P hrec

/-- **Theorem C (Item 1)**: `DP(G, ab)` is decidable for every word-hyperbolic group `G` with
finite abelianisation. -/
theorem thmC_hyperbolic_finiteAb {G ι : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) [Finite (Group.Abelianization G)]
    [Finite ι] [Primcodable ι] (P : Group.Generators G ι) :
    IsDecidableDPAb P :=
  hyperbolic_finiteAb_isDecidableDPAb hG P

/-- **Theorem C (Item 2, graph products)**: `DP(G, ab)` is decidable for every graph product of
finitely many finite groups. -/
theorem thmC_graphProduct_finite {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {G : V → Type*} [∀ v, Group (G v)] [∀ v, Finite (G v)]
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators (Γ.GraphProduct G) ι) :
    IsDecidableDPAb P :=
  graphProduct_finite_isDecidableDPAb Γ P

/-- **Theorem C (Item 2, right-angled Coxeter groups)**: `DP(W(Γ), ab)` is decidable for every
finite-graph right-angled Coxeter group. -/
theorem thmC_racg {V : Type*} [Finite V] (Γ : SimpleGraph V)
    {ι : Type*} [Finite ι] [Primcodable ι]
    (P : Group.Generators Γ.RightAngledCoxeterGroup ι) :
    IsDecidableDPAb P :=
  racg_isDecidableDPAb Γ P

end TheoremC

end Papers.arxiv_2204_13946.FiniteAbelianization
