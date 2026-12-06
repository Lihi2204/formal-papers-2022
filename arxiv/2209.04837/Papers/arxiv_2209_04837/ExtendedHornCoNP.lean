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

public import Papers.arxiv_2209_04837.ExtendedHornFiniteThm
public import CslibFrontier.Computability.Complexity.Fagin.Converse
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Corollary 7: `SO-EHORN^r` Captures `coNP` on Finite Structures

This module formalizes **Corollary 7** of Feng and Zhao (`arXiv:2209.04837v1`,
`revisedhorn.tex:1312-1314`):

* On finite structures over any finite relation-and-constant vocabulary (`RelConstVocabulary`,
  Section 2, `revisedhorn.tex:170-189`), `SO-EHORN^r` (and hence also its `Π²₁` fragment
  `Π²₁-EHORN^r`) expresses exactly the isomorphism-closed classes whose query language belongs to
  `coNP` (`cor7_soEhornR_captures_coNP` and `cor7_soEhornR_captures_coNP_of_isoClosed`). The
  direct relational specialization is also exposed as `cor7_soEhornR_captures_coNP_relational`.

The proof composes:
1. **Theorem 4** (`thm4_soEhornR_equiv_pi11_finite`) and **Corollary 8**
   (`cor8_soEhornR_collapses_pi21_finite`): `SO-EHORN^r` (and `Π²₁-EHORN^r`) agrees with `Π¹₁`
   on finite structures.
2. **Constant-to-unary-relation reduction** (`RelLang`, `pi11Definable_iff_pi11Definable_rel`):
   constants `c : L.Constants` are faithfully represented by singleton unary predicates
   `.const c`, preserving `Π¹₁` definability, isomorphism closure, and query languages.
3. **Negation duality** (`pi11Definable_iff_esoDefinable_compl`): a class `K` of finite relational
   structures is `Π¹₁`-definable iff its complement `Kᶜ` is existential second-order definable
   (`Cslib.Logic.ESO.Definable`).
4. **Query-language complementation** (`queryLanguage_compl_mem_NP_iff_queryLanguage_mem_coNP`):
   checking well-formedness via `Cslib.Logic.Vocabulary.computableInPolyTime_checkShape`,
   `v.queryLanguage K ∈ coNP encStructure ↔ v.queryLanguage (Kᶜ) ∈ NP encStructure`.
5. **Fagin's theorem** (`Cslib.Logic.ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP`).
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure CategoryTheory
open Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

universe u v w

/-! ### Definability Predicates for `SO-EHORN^r`, `Π²₁-EHORN^r`, and `Π¹₁` -/

/-- A class `K` of finite `L`-structures is definable in `Π¹₁` if some closed `Π¹₁` formula
characterizes membership in `K` on all finite `L`-structures. -/
@[expose]
def Pi11Definable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Ψ : Pi11Formula L 0, ∀ (M : Bundled.{w} L.Structure) [Finite M],
    M ∈ K ↔ @Pi11Formula.Realize L 0 M M.str Ψ Fin.elim0

/-- A class `K` of finite `L`-structures is definable in `SO-EHORN^r` if some closed
`SO-EHORN^r` formula characterizes membership in `K` on all finite `L`-structures. -/
@[expose]
def SOEHORNRDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : SOEHORNFormula L 0, Φ.IsEHORNR ∧
    ∀ (M : Bundled.{w} L.Structure) [Finite M],
      M ∈ K ↔ @SOEHORNFormula.Realize L 0 M M.str Φ Fin.elim0

/-- A class `K` of finite `L`-structures is definable in `Π²₁-EHORN^r` if some closed
`Π²₁-EHORN^r` formula characterizes membership in `K` on all finite `L`-structures. -/
@[expose]
def Pi21EHORNRDefinable {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ Φ : SOEHORNFormula L 0, Φ.IsEHORNR ∧ Φ.IsPi21 ∧
    ∀ (M : Bundled.{w} L.Structure) [Finite M],
      M ∈ K ↔ @SOEHORNFormula.Realize L 0 M M.str Φ Fin.elim0

theorem soEhornRDefinable_iff_pi11Definable {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    SOEHORNRDefinable K ↔ Pi11Definable K := by
  constructor
  · rintro ⟨Φ, hR, hK⟩
    obtain ⟨Ψ, hEq⟩ := (thm4_soEhornR_equiv_pi11_finite.{u, v, w}).1 Φ hR
    exact ⟨Ψ, fun M _ => (hK M).trans (hEq M Fin.elim0)⟩
  · rintro ⟨Ψ, hK⟩
    obtain ⟨Φ, hR, hEq⟩ := (thm4_soEhornR_equiv_pi11_finite.{u, v, w}).2 Ψ
    exact ⟨Φ, hR, fun M _ => (hK M).trans (hEq M Fin.elim0).symm⟩

theorem soEhornRDefinable_iff_pi21EHORNRDefinable {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    SOEHORNRDefinable K ↔ Pi21EHORNRDefinable K := by
  constructor
  · rintro ⟨Φ, hR, hK⟩
    obtain ⟨Φ', hR', hPi21, hEq⟩ := cor8_soEhornR_collapses_pi21_finite.{u, v, w} Φ hR
    exact ⟨Φ', hR', hPi21, fun M _ => (hK M).trans (hEq M Fin.elim0)⟩
  · rintro ⟨Φ, hR, _, hK⟩
    exact ⟨Φ, hR, hK⟩

/-! ### Duality between `Π¹₁` and Complement `ESO` (`Σ¹₁`) -/

section Pi11ESODuality

private def addRelsToSumLHom (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ) :
    addRels L ar →ᴸ L.sum (ESO.varLanguage ar) where
  onFunction _ f := .inl f
  onRelation _
    | .inl r => .inl r
    | .inr ⟨⟨i, hi⟩⟩ => .inr ⟨i, hi⟩

private lemma addRelsToSumLHom_isExpansionOn (L : Language.{u, v}) {n : ℕ} (ar : Fin n → ℕ)
    (M : Type w) [inst : L.Structure M] (R : RelInterp ar M) :
    @LHom.IsExpansionOn _ _ (addRelsToSumLHom L ar) M
      (@addRelsStruct L n ar M inst R)
      (@sumStructure L (ESO.varLanguage ar) M inst (ESO.varLanguage.structure R)) := by
  refine @LHom.IsExpansionOn.mk _ _ (addRelsToSumLHom L ar) M
    (@addRelsStruct L n ar M inst R)
    (@sumStructure L (ESO.varLanguage ar) M inst (ESO.varLanguage.structure R))
    (fun _ _ => rfl) (fun r xs => ?_)
  cases r with
  | inl r => rfl
  | inr i => cases i with | up val => cases val; rfl

private def sumToAddRelsLHom (L : Language.{u, v}) {Var : Type} {n : ℕ}
    {ar : Var → ℕ} (e : Fin n ≃ Var) :
    L.sum (ESO.varLanguage ar) →ᴸ addRels L (ar ∘ e) where
  onFunction _
    | .inl f => f
    | .inr g => isEmptyElim g
  onRelation _
    | .inl r => .inl r
    | .inr ⟨i, hi⟩ => .inr (ULift.up ⟨e.symm i, by simpa using hi⟩)

private lemma sumToAddRelsLHom_isExpansionOn (L : Language.{u, v}) {Var : Type} {n : ℕ}
    {ar : Var → ℕ} (e : Fin n ≃ Var) (M : Type w) [inst : L.Structure M]
    (R : RelInterp (ar ∘ e) M) :
    @LHom.IsExpansionOn _ _ (sumToAddRelsLHom L e) M
      (@sumStructure L (ESO.varLanguage ar) M inst
        (ESO.varLanguage.structure fun i =>
          {x : Fin (ar i) → M | x ∘ Fin.cast (by simp) ∈ R (e.symm i)}))
      (@addRelsStruct L n (ar ∘ e) M inst R) := by
  let _ := @sumStructure L (ESO.varLanguage ar) M inst
    (ESO.varLanguage.structure fun i =>
      {x : Fin (ar i) → M | x ∘ Fin.cast (by simp) ∈ R (e.symm i)})
  let _ := @addRelsStruct L n (ar ∘ e) M inst R
  refine ⟨fun f xs => by cases f with | inl f => rfl | inr g => exact isEmptyElim g,
    fun r xs => ?_⟩
  cases r with
  | inl r => rfl
  | inr i =>
    rcases i with ⟨i, hi⟩
    refine propext (iff_of_eq (congrArg (· ∈ R (e.symm i)) ?_))
    funext l
    rfl

private theorem pi11Definable_iff_esoDefinable_compl {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    Pi11Definable K ↔ ESO.Definable Kᶜ := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    let Φ : ESO.Sentence L :=
      { Var := Fin Ψ.numRel
        arity := Ψ.arity
        matrix := (addRelsToSumLHom L Ψ.arity).onFormula
          (∼ (Formula.relabel Fin.elim0 Ψ.matrix)) }
    refine ⟨Φ, fun M _ => ?_⟩
    rw [Set.mem_compl_iff, hΨ M]
    change (¬ ∀ R : RelInterp Ψ.arity M,
        @Formula.Realize (addRels L Ψ.arity) M (addRelsStruct M R) _ Ψ.matrix Fin.elim0) ↔
      ∃ R : ∀ i : Fin Ψ.numRel, Set (Fin (Ψ.arity i) → M),
        let _ := ESO.varLanguage.structure R
        M ⊨ Φ.matrix
    rw [not_forall]
    refine exists_congr fun R => ?_
    have _ := addRelsToSumLHom_isExpansionOn L Ψ.arity M.α R
    let _ := ESO.varLanguage.structure R
    let _ := @addRelsStruct L Ψ.numRel Ψ.arity M M.str R
    change (¬ Formula.Realize Ψ.matrix Fin.elim0) ↔
      Formula.Realize ((addRelsToSumLHom L Ψ.arity).onFormula
        (∼ (Formula.relabel Fin.elim0 Ψ.matrix))) default
    rw [LHom.realize_onFormula, Formula.realize_not, Formula.realize_relabel]
    exact not_congr (iff_of_eq (congrArg (Formula.Realize Ψ.matrix) (Subsingleton.elim _ _)))
  · rintro ⟨Φ, hΦ⟩
    classical
    let _ := Fintype.ofFinite Φ.Var
    let n := Fintype.card Φ.Var
    let e : Fin n ≃ Φ.Var := (Fintype.equivFin Φ.Var).symm
    let Ψ : Pi11Formula L 0 :=
      { numRel := n
        arity := Φ.arity ∘ e
        matrix := Formula.relabel Empty.elim ((sumToAddRelsLHom L e).onFormula (∼ Φ.matrix)) }
    refine ⟨Ψ, fun M _ => ?_⟩
    have hM := hΦ M
    rw [Set.mem_compl_iff] at hM
    rw [(not_iff_comm.mp hM).symm]
    constructor
    · intro hReal R
      let R' : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → M) := fun i =>
        {x | x ∘ Fin.cast (congrArg Φ.arity (e.apply_symm_apply i)) ∈ R (e.symm i)}
      have hNot := fun hSat => hReal ⟨R', hSat⟩
      let _ := ESO.varLanguage.structure R'
      let _ := @addRelsStruct L n (Φ.arity ∘ e) M M.str R
      have _ := sumToAddRelsLHom_isExpansionOn L e M.α R
      change (Formula.relabel Empty.elim ((sumToAddRelsLHom L e).onFormula (∼ Φ.matrix))).Realize
        Fin.elim0
      rw [Formula.realize_relabel, LHom.realize_onFormula, Formula.realize_not]
      intro hSat
      refine hNot ?_
      rw [FirstOrder.Language.Sentence.Realize,
        Subsingleton.elim (default : Empty → M) (Fin.elim0 ∘ Empty.elim)]
      exact hSat
    · rintro hAll ⟨R', hSat⟩
      let R : RelInterp (Φ.arity ∘ e) M := fun j => R' (e j)
      have hPsi := hAll R
      let _ := ESO.varLanguage.structure R'
      let _ := @addRelsStruct L n (Φ.arity ∘ e) M M.str R
      have _ : @LHom.IsExpansionOn _ _ (sumToAddRelsLHom L (ar := Φ.arity) e) M
          (@sumStructure L (ESO.varLanguage Φ.arity) M M.str (ESO.varLanguage.structure R'))
          (@addRelsStruct L n (Φ.arity ∘ e) M M.str R) := by
        refine ⟨fun f xs => by cases f with | inl f => rfl | inr g => exact isEmptyElim g,
          fun r xs => ?_⟩
        cases r with
        | inl r => rfl
        | inr i =>
          rcases i with ⟨i, hi⟩
          refine propext ?_
          have hmem : ∀ (j : Fin n) (_ : j = e.symm i) (h2 : Φ.arity (e j) = _)
              (h1 : Φ.arity i = _),
              xs ∘ Fin.cast h2 ∈ R' (e j) ↔ xs ∘ Fin.cast h1 ∈ R' i := by
            rintro j hj h2 h1
            have hej : e j = i := by simp [hj]
            subst hej
            rfl
          exact hmem (e.symm i) rfl _ hi
      change (Formula.relabel Empty.elim
        ((sumToAddRelsLHom L e).onFormula (∼ Φ.matrix))).Realize Fin.elim0 at hPsi
      rw [Formula.realize_relabel, LHom.realize_onFormula, Formula.realize_not] at hPsi
      refine hPsi ?_
      rw [FirstOrder.Language.Sentence.Realize,
        Subsingleton.elim (default : Empty → M) (Fin.elim0 ∘ Empty.elim)] at hSat
      exact hSat

end Pi11ESODuality

/-! ### Query-Language Complementation and Corollary 7 -/

section Corollary7

private theorem isoClosed_compl_iff {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} :
    IsoClosed Kᶜ ↔ IsoClosed K := by
  simp only [IsoClosed, Set.mem_compl_iff, not_iff_not]

private theorem queryLanguage_compl_mem_NP_iff_queryLanguage_mem_coNP {L : Language.{u, v}}
    [L.IsRelational] (v : Vocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    v.queryLanguage Kᶜ ∈ NP encStructure ↔ v.queryLanguage K ∈ coNP encStructure := by
  rw [mem_coNP]
  constructor
  · rintro ⟨p, V, hVpoly, hV⟩
    refine ⟨p, fun x => !v.checkShape x.1 || V x, ?_, fun a => ?_⟩
    · exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp
          (v.computableInPolyTime_checkShape.comp (ComputableInPolyTime.fst encStructure encBits)))
        hVpoly
    · rw [Set.mem_compl_iff, Vocabulary.mem_queryLanguage, not_and_or, ← not_iff_not.mpr
        (v.checkShape_eq_true_iff a), Bool.not_eq_true, ← Set.mem_compl_iff]
      by_cases hwf : v.WellFormed a
      · have hc : v.checkShape a = true := (v.checkShape_eq_true_iff a).2 hwf
        simp only [hc, Bool.not_true, Bool.false_or]
        have hEq := hV a
        rw [Vocabulary.mem_queryLanguage] at hEq
        simpa [hwf] using hEq
      · have hc : v.checkShape a = false :=
          Bool.eq_false_iff.mpr (mt (v.checkShape_eq_true_iff a).1 hwf)
        simp only [hc, Bool.not_false, Bool.true_or, true_or]
        exact ⟨fun _ => ⟨List.replicate (p.eval (encStructure a).length) false,
          List.length_replicate, trivial⟩, fun _ => trivial⟩
  · rintro ⟨p, V, hVpoly, hV⟩
    have hSet : v.queryLanguage Kᶜ =
        {a : EncodedStructure | v.checkShape a = true ∧ a ∈ (v.queryLanguage K)ᶜ} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Vocabulary.mem_queryLanguage,
        v.checkShape_eq_true_iff, not_and_or]
      tauto
    rw [hSet]
    exact ⟨p, fun x => v.checkShape x.1 && V x,
      ComputableInPolyTime.bool_and'
        (v.computableInPolyTime_checkShape.comp (ComputableInPolyTime.fst encStructure encBits))
        hVpoly,
      hV.guard⟩

/-- **Corollary 7 (relational specialization)** (`revisedhorn.tex:1312-1314`):
On finite structures over any finite relational vocabulary `v`, a class `K` of finite structures is
definable in `SO-EHORN^r` if and only if `K` is closed under isomorphism and its query language
belongs to `coNP`. -/
theorem cor7_soEhornR_captures_coNP_relational {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    SOEHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure := by
  rw [soEhornRDefinable_iff_pi11Definable, pi11Definable_iff_esoDefinable_compl,
    ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP v,
    isoClosed_compl_iff, queryLanguage_compl_mem_NP_iff_queryLanguage_mem_coNP]

/-- **Corollary 7 (relational specialization, isomorphism-closed)**: an isomorphism-closed class
`K` of finite relational structures is definable in `SO-EHORN^r` iff
`v.queryLanguage K ∈ coNP encStructure`. -/
theorem cor7_soEhornR_captures_coNP_of_isoClosed_relational {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    SOEHORNRDefinable K ↔ v.queryLanguage K ∈ coNP encStructure :=
  (cor7_soEhornR_captures_coNP_relational v K).trans ⟨And.right, fun h => ⟨hK, h⟩⟩

/-- Relational specialization of `Π²₁-EHORN^r` capturing `coNP`. -/
theorem pi21EHORNR_captures_coNP_relational {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Pi21EHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi21EHORNRDefinable.symm.trans
    (cor7_soEhornR_captures_coNP_relational v K)

/-- Relational specialization of `Π¹₁` capturing `coNP`. -/
theorem pi11_captures_coNP_relational {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    (K : Set (Bundled.{0} L.Structure)) :
    Pi11Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi11Definable.symm.trans
    (cor7_soEhornR_captures_coNP_relational v K)

end Corollary7

/-! ### Generalization to Relation-and-Constant Vocabularies (`[IsRelOrConst L]`) -/

section RelConstCorollary7

/-- Relation symbols of the relationalized language `RelLang L`: original relations of `L` plus
a unary relation symbol `.const c` representing the singleton `{c^M}` for each constant symbol
`c : L.Constants`. -/
inductive RelLangRel (L : Language.{u, v}) : ℕ → Type (max u v)
  | rel {n : ℕ} : L.Relations n → RelLangRel L n
  | const : L.Constants → RelLangRel L 1

/-- The purely relational language associated with a relation-and-constant language `L`, replacing
every constant symbol `c : L.Constants` by a unary relation symbol `.const c`. -/
abbrev RelLang (L : Language.{u, v}) : Language.{0, max u v} where
  Functions _ := Empty
  Relations := RelLangRel L

instance instIsRelationalRelLang (L : Language.{u, v}) : (RelLang L).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Equivalence between `(Σ n, RelLangRel L n)` and `(Σ n, L.Relations n) ⊕ L.Constants`. -/
@[expose]
def relLangRelEquiv (L : Language.{u, v}) :
    (Σ n, RelLangRel L n) ≃ (Σ n, L.Relations n) ⊕ L.Constants where
  toFun
    | ⟨_, .rel r⟩ => .inl ⟨_, r⟩
    | ⟨_, .const c⟩ => .inr c
  invFun
    | .inl ⟨_, r⟩ => ⟨_, .rel r⟩
    | .inr c => ⟨1, .const c⟩
  left_inv := by rintro ⟨n, r | c⟩ <;> rfl
  right_inv := by rintro (⟨n, r⟩ | c) <;> rfl

/-- A finite relation-and-constant vocabulary over `L`, matching Section 2
(`revisedhorn.tex:170-189`): a finite enumeration of relation symbols and a finite enumeration
of constant symbols. -/
structure RelConstVocabulary (L : Language.{u, v}) where
  /-- Number of relation symbols. -/
  relCount : ℕ
  /-- Enumeration of the relation symbols. -/
  relSymbol : Fin relCount ≃ Σ n, L.Relations n
  /-- Number of constant symbols. -/
  constCount : ℕ
  /-- Enumeration of the constant symbols. -/
  constSymbol : Fin constCount ≃ L.Constants

/-- Interpret any `L`-structure `M` as a `(RelLang L)`-structure by interpreting each unary symbol
`.const c` as the singleton `{c^M}`. -/
@[expose, instance_reducible]
def toRelStruct {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    (RelLang L).Structure M where
  funMap f := Empty.elim f
  RelMap
    | .rel r, x => RelMap r x
    | .const c, x => x 0 = funMap (L := L) c Fin.elim0

private def toRelStruct_iso {L : Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    @Language.Equiv (RelLang L) M N (toRelStruct M) (toRelStruct N) :=
  let _ : (RelLang L).Structure M := toRelStruct M
  let _ : (RelLang L).Structure N := toRelStruct N
  { toEquiv := e.toEquiv
    map_fun' := fun f => Empty.elim f
    map_rel' := fun {n} r x => by
      cases r with
      | rel r => exact e.map_rel r x
      | const c =>
        change e (x 0) = funMap c Fin.elim0 ↔ x 0 = funMap c Fin.elim0
        have hc : e (funMap c Fin.elim0) = funMap c Fin.elim0 := by
          have h := e.map_fun c Fin.elim0
          have h0 : (fun i : Fin 0 => e (Fin.elim0 i)) = Fin.elim0 := funext fun i => i.elim0
          rwa [show e ∘ Fin.elim0 = Fin.elim0 from h0] at h
        rw [← hc]
        exact e.toEquiv.apply_eq_iff_eq }

namespace RelConstVocabulary

variable {L : Language.{u, v}} (v : RelConstVocabulary L)

/-- The relational vocabulary over `RelLang L` induced by `v`, placing the `relCount` relation
tables first and the `constCount` singleton unary constant tables afterward. -/
@[expose]
def toRelVocabulary : Vocabulary (RelLang L) where
  count := v.relCount + v.constCount
  symbol :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr v.relSymbol v.constSymbol)).trans
      (relLangRelEquiv L).symm

/-- Embed a purely relational `Cslib.Logic.Vocabulary L` as a `RelConstVocabulary L` with
`constCount = 0`. -/
@[expose]
def ofVocabulary [L.IsRelational] (v₀ : Vocabulary L) : RelConstVocabulary L where
  relCount := v₀.count
  relSymbol := v₀.symbol
  constCount := 0
  constSymbol := (Equiv.equivEmpty (Fin 0)).trans (Equiv.equivEmpty L.Constants).symm

/-- An encoded input `a` is well formed for `v` when `v.toRelVocabulary.WellFormed a` holds and
each constant's unary table holds at a unique element of `Fin a.1`. -/
@[expose]
def WellFormed (a : EncodedStructure) : Prop :=
  v.toRelVocabulary.WellFormed a ∧
    ∀ c : Fin v.constCount,
      ∃! x : Fin a.1, (v.toRelVocabulary.decode a).RelMap (.const (v.constSymbol c)) ![x]

/-- Binary encoding of a finite `L`-structure along a numbering `e : M ≃ Fin n`. -/
noncomputable abbrev encode (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n) :
    EncodedStructure :=
  @Vocabulary.encode (RelLang L) v.toRelVocabulary M (toRelStruct M) n e

/-- The `L`-structure on `Fin a.1` decoded from a well-formed input `a`. -/
@[expose, instance_reducible]
noncomputable def decode [IsRelOrConst L] (a : EncodedStructure) (h : v.WellFormed a) :
    L.Structure (Fin a.1) where
  funMap {n} f _ :=
    match n, f with
    | 0, f => Classical.choose (h.2 (v.constSymbol.symm f)).exists
    | _ + 1, f => (IsRelOrConst.empty_fun _).elim f
  RelMap r x := (v.toRelVocabulary.decode a).RelMap (.rel r) x

/-- The bundled decoded `L`-structure for a well-formed input `a`. -/
@[expose]
noncomputable def decoded [IsRelOrConst L] (a : EncodedStructure) (h : v.WellFormed a) :
    Bundled.{0} L.Structure :=
  ⟨Fin a.1, v.decode a h⟩

/-- The query language of a class `K` of finite `L`-structures over a relation-and-constant
vocabulary `v`. -/
@[expose]
def queryLanguage [IsRelOrConst L] (K : Set (Bundled.{0} L.Structure)) : Set EncodedStructure :=
  {a | ∃ h : v.WellFormed a, v.decoded a h ∈ K}

theorem wellFormed_encode (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n) :
    v.WellFormed (v.encode M e) := by
  let _ : (RelLang L).Structure M := toRelStruct M
  refine ⟨Vocabulary.wellFormed_encode M e, fun c => ?_⟩
  refine ⟨e (funMap (v.constSymbol c) Fin.elim0), ?_, fun y hy => ?_⟩
  · exact (@Vocabulary.relMap_decode_encode (RelLang L) v.toRelVocabulary _ M (toRelStruct M) n e
      1 (.const (v.constSymbol c)) ![e (funMap (v.constSymbol c) Fin.elim0)]).mpr
      (by change e.symm (e (funMap (v.constSymbol c) Fin.elim0)) = _; simp)
  · have hy' := (@Vocabulary.relMap_decode_encode (RelLang L) v.toRelVocabulary _ M
      (toRelStruct M) n e 1 (.const (v.constSymbol c)) ![y]).mp hy
    change e.symm y = funMap (v.constSymbol c) Fin.elim0 at hy'
    exact e.symm.injective (hy'.trans (e.symm_apply_apply _).symm)

/-- Decoding an encoding of `M` along `e` yields an `L`-structure isomorphic to `M`. -/
noncomputable def decodeEncodeEquiv [IsRelOrConst L] (M : Type) [L.Structure M] {n : ℕ}
    (e : M ≃ Fin n) :
    @Language.Equiv L M (Fin (v.encode M e).1) _
      (v.decode (v.encode M e) (v.wellFormed_encode M e)) := by
  let hwf := v.wellFormed_encode M e
  let _ : L.Structure (Fin (v.encode M e).1) := v.decode (v.encode M e) hwf
  let _ : (RelLang L).Structure M := toRelStruct M
  refine
    { toEquiv := e
      map_fun' := fun {k} f xs => ?_
      map_rel' := fun r xs => ?_ }
  · cases k with
    | zero =>
      have hsub : xs = Fin.elim0 := funext fun i => i.elim0
      subst hsub
      have hspec := Classical.choose_spec (hwf.2 (v.constSymbol.symm f)).exists
      have he : (v.toRelVocabulary.decode (v.encode M e)).RelMap
          (.const (v.constSymbol (v.constSymbol.symm f))) ![e (funMap f Fin.elim0)] :=
        (@Vocabulary.relMap_decode_encode (RelLang L) v.toRelVocabulary _ M (toRelStruct M) n e 1
          (.const (v.constSymbol (v.constSymbol.symm f))) ![e (funMap f Fin.elim0)]).mpr
          (by
            rw [Equiv.apply_symm_apply]
            change e.symm (e (funMap f Fin.elim0)) = funMap f Fin.elim0
            simp)
      exact (hwf.2 (v.constSymbol.symm f)).unique he hspec
    | succ k => exact (IsRelOrConst.empty_fun k).elim f
  · exact (@Vocabulary.relMap_decode_encode (RelLang L) v.toRelVocabulary _ M (toRelStruct M) n e
      _ (.rel r) (e ∘ xs)).trans
      (by change RelMap r (e.symm ∘ (e ∘ xs)) ↔ RelMap r xs; simp [Function.comp_def])

theorem mem_queryLanguage_encode [IsRelOrConst L] {K : Set (Bundled.{0} L.Structure)}
    (hK : IsoClosed K) (M : Type) [L.Structure M] {n : ℕ} (e : M ≃ Fin n) :
    v.encode M e ∈ v.queryLanguage K ↔ (Bundled.of M : Bundled.{0} L.Structure) ∈ K := by
  have hfinM : Finite (Bundled.of M : Bundled.{0} L.Structure) := Finite.of_equiv (Fin n) e.symm
  refine ⟨fun ⟨hwf, hmem⟩ => ?_, fun hM => ⟨v.wellFormed_encode M e, ?_⟩⟩
  · have hEq : v.decode (v.encode M e) hwf = v.decode (v.encode M e) (v.wellFormed_encode M e) := by
      congr
    have hiso : @Language.Equiv L M (Fin (v.encode M e).1) _ (v.decode (v.encode M e) hwf) := by
      rw [hEq]
      exact v.decodeEncodeEquiv M e
    let _ : L.Structure (Fin (v.encode M e).1) := v.decode (v.encode M e) hwf
    have hfinDec : Finite (v.decoded (v.encode M e) hwf) := by
      dsimp only [decoded]
      infer_instance
    have hiso' : (v.decoded (v.encode M e) hwf) ≃[L] (Bundled.of M : Bundled.{0} L.Structure) :=
      hiso.symm
    exact (@hK (v.decoded (v.encode M e) hwf) (Bundled.of M) hfinDec hiso').mp hmem
  · have hiso : (Bundled.of M : Bundled.{0} L.Structure) ≃[L]
        (v.decoded (v.encode M e) (v.wellFormed_encode M e)) :=
      v.decodeEncodeEquiv M e
    exact (@hK (Bundled.of M) (v.decoded (v.encode M e) (v.wellFormed_encode M e))
      hfinM hiso).mp hM

theorem queryLanguage_ofVocabulary [L.IsRelational] (v₀ : Vocabulary L)
    (K : Set (Bundled.{0} L.Structure)) :
    (ofVocabulary v₀).queryLanguage K = v₀.queryLanguage K := by
  ext a
  have hcount : (ofVocabulary v₀).toRelVocabulary.count = v₀.count := Nat.add_zero _
  have har : ∀ (i : Fin v₀.count) (j : Fin (ofVocabulary v₀).toRelVocabulary.count),
      i.val = j.val → (ofVocabulary v₀).toRelVocabulary.arity j = v₀.arity i := by
    intro i j hij
    have hj : j = Fin.castAdd (ofVocabulary v₀).constCount
        (⟨i.val, i.isLt⟩ : Fin (ofVocabulary v₀).relCount) :=
      Fin.ext hij.symm
    subst hj
    dsimp only [Vocabulary.arity, toRelVocabulary, ofVocabulary, Equiv.trans_apply,
      finSumFinEquiv, Equiv.coe_fn_symm_mk]
    simp [Fin.addCases, i.isLt, Equiv.sumCongr_apply, relLangRelEquiv]
    rfl
  have hwf_iff : (ofVocabulary v₀).toRelVocabulary.WellFormed a ↔ v₀.WellFormed a := by
    simp only [Vocabulary.WellFormed]
    constructor
    · rintro ⟨hlen, htab⟩
      refine ⟨hlen.trans hcount, fun i => ?_⟩
      have h := htab ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hcount.symm⟩
      rw [har i ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hcount.symm⟩ rfl] at h
      exact h
    · rintro ⟨hlen, htab⟩
      refine ⟨hlen.trans hcount.symm, fun j => ?_⟩
      have hj : j.val < v₀.count := by simpa [hcount] using j.isLt
      have h := htab ⟨j.val, hj⟩
      rw [← har ⟨j.val, hj⟩ j rfl] at h
      exact h
  have hidx : ∀ {n : ℕ} (r : L.Relations n),
      (ofVocabulary v₀).toRelVocabulary.index ⟨n, .rel r⟩ = v₀.index ⟨n, r⟩ := by
    intro n r
    dsimp only [Vocabulary.index, toRelVocabulary, ofVocabulary]
    rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply]
    rfl
  constructor
  · rintro ⟨hwf, hmem⟩
    refine ⟨hwf_iff.mp hwf.1, ?_⟩
    have hdec : (ofVocabulary v₀).decoded a hwf = v₀.decoded a := by
      dsimp only [decoded, Vocabulary.decoded]
      congr 1
      ext n f xs
      · exact isEmptyElim f
      · change ((ofVocabulary v₀).toRelVocabulary.decode a).RelMap (.rel f) xs ↔
          (v₀.decode a).RelMap f xs
        simp only [Vocabulary.relMap_decode, Vocabulary.table, hidx]
    rwa [← hdec]
  · rintro ⟨hwf0, hmem⟩
    have hwf : (ofVocabulary v₀).WellFormed a :=
      ⟨hwf_iff.mpr hwf0, fun c => Fin.elim0 c⟩
    refine ⟨hwf, ?_⟩
    have hdec : (ofVocabulary v₀).decoded a hwf = v₀.decoded a := by
      dsimp only [decoded, Vocabulary.decoded]
      congr 1
      ext n f xs
      · exact isEmptyElim f
      · change ((ofVocabulary v₀).toRelVocabulary.decode a).RelMap (.rel f) xs ↔
          (v₀.decode a).RelMap f xs
        simp only [Vocabulary.relMap_decode, Vocabulary.table, hidx]
    rwa [hdec]

end RelConstVocabulary

@[instance_reducible]
private noncomputable def relLangToRelConstStruct {L : Language.{u, v}} [IsRelOrConst L]
    {M : Type w} (N : (RelLang L).Structure M)
    (hConst : ∀ c : L.Constants, ∃! x : M, N.RelMap (.const c) ![x]) :
    L.Structure M where
  funMap {n} f _ :=
    match n, f with
    | 0, f => Classical.choose (hConst f).exists
    | _ + 1, f => (IsRelOrConst.empty_fun _).elim f
  RelMap r x := N.RelMap (.rel r) x

private noncomputable def relLangToRelConst {L : Language.{u, v}} [IsRelOrConst L]
    (N : Bundled.{w} (RelLang L).Structure)
    (hConst : ∀ c : L.Constants, ∃! x : N, @RelMap (RelLang L) N.α N.str 1 (.const c) ![x]) :
    Bundled.{w} L.Structure :=
  ⟨N.α, relLangToRelConstStruct N.str hConst⟩

private noncomputable def classToRelClass {L : Language.{u, v}} [IsRelOrConst L]
    (K : Set (Bundled.{0} L.Structure)) : Set (Bundled.{0} (RelLang L).Structure) :=
  {N | ∃ hConst : ∀ c : L.Constants, ∃! x : N, @RelMap (RelLang L) N.α N.str 1 (.const c) ![x],
    relLangToRelConst N hConst ∈ K}

private theorem isoClosed_classToRelClass_iff {L : Language.{u, v}} [IsRelOrConst L]
    {K : Set (Bundled.{0} L.Structure)} :
    IsoClosed (classToRelClass K) ↔ IsoClosed K := by
  refine ⟨fun hRel => IsoClosed.of_forall_imp fun M₁ M₂ hfin e hM₁ => ?_,
    fun hK => IsoClosed.of_forall_imp fun N₁ N₂ hfin e ⟨hC1, hM1⟩ => ?_⟩
  · let _ := M₁.str
    let _ := M₂.str
    let M₁' : Bundled.{0} (RelLang L).Structure := ⟨M₁.α, toRelStruct M₁.α⟩
    let M₂' : Bundled.{0} (RelLang L).Structure := ⟨M₂.α, toRelStruct M₂.α⟩
    have hC1 : ∀ c : L.Constants,
        ∃! x : M₁.α, @RelMap (RelLang L) M₁.α (toRelStruct M₁.α) 1 (.const c) ![x] :=
      fun c => ⟨@funMap L M₁.α M₁.str 0 c Fin.elim0, rfl, fun _ hy => hy⟩
    have hEq1 : relLangToRelConst M₁' hC1 = M₁ := by
      rcases M₁ with ⟨α, str⟩
      dsimp only [relLangToRelConst, M₁']
      congr 1
      ext n f xs
      · cases n with
        | zero =>
          have hspec : Classical.choose (hC1 f).exists = funMap f Fin.elim0 :=
            Classical.choose_spec (hC1 f).exists
          have hxs : xs = Fin.elim0 := funext fun i => i.elim0
          rw [hxs]
          exact hspec
        | succ n => exact (IsRelOrConst.empty_fun n).elim f
      · rfl
    have hM1Rel : M₁' ∈ classToRelClass K := ⟨hC1, by rwa [hEq1]⟩
    have hiso : M₁' ≃[RelLang L] M₂' := toRelStruct_iso e
    obtain ⟨hC2, hM2⟩ := (@hRel M₁' M₂' hfin hiso).mp hM1Rel
    have hEq2 : relLangToRelConst M₂' hC2 = M₂ := by
      rcases M₂ with ⟨α, str⟩
      dsimp only [relLangToRelConst, M₂']
      congr 1
      ext n f xs
      · cases n with
        | zero =>
          have hspec : Classical.choose (hC2 f).exists = funMap f Fin.elim0 :=
            Classical.choose_spec (hC2 f).exists
          have hxs : xs = Fin.elim0 := funext fun i => i.elim0
          rw [hxs]
          exact hspec
        | succ n => exact (IsRelOrConst.empty_fun n).elim f
      · rfl
    rwa [← hEq2]
  · let _ := N₁.str
    let _ := N₂.str
    have hC2 : ∀ c : L.Constants,
        ∃! x : N₂.α, @RelMap (RelLang L) N₂.α N₂.str 1 (.const c) ![x] := by
      intro c
      obtain ⟨x, hx, huniq⟩ := hC1 c
      refine ⟨e x, ?_, fun y hy => ?_⟩
      · dsimp only
        have hcomp : e ∘ ![x] = ![e x] := funext fun i => by rw [Fin.eq_zero i]; rfl
        rw [← hcomp]
        exact (e.map_rel (RelLangRel.const c) ![x]).mpr hx
      · dsimp only at hy
        have hcomp : e.symm ∘ ![y] = ![e.symm y] := funext fun i => by rw [Fin.eq_zero i]; rfl
        have hesy : @RelMap (RelLang L) N₁.α N₁.str 1 (.const c) ![e.symm y] := by
          rw [← hcomp]
          exact (e.symm.map_rel (RelLangRel.const c) ![y]).mpr hy
        exact e.symm_apply_eq.mp (huniq (e.symm y) hesy)
    let eL : (relLangToRelConst N₁ hC1) ≃[L] (relLangToRelConst N₂ hC2) :=
      { toEquiv := e.toEquiv
        map_fun' := fun {n} f xs => by
          cases n with
          | zero =>
            have h1 := Classical.choose_spec (hC1 f).exists
            have hcomp : e ∘ ![Classical.choose (hC1 f).exists] =
                ![e (Classical.choose (hC1 f).exists)] :=
              funext fun i => by rw [Fin.eq_zero i]; rfl
            have h1' : @RelMap (RelLang L) N₂.α N₂.str 1 (.const f)
                ![e (Classical.choose (hC1 f).exists)] := by
              rw [← hcomp]
              exact (e.map_rel (RelLangRel.const f) ![Classical.choose (hC1 f).exists]).mpr h1
            dsimp only [relLangToRelConst, relLangToRelConstStruct]
            exact (hC2 f).unique h1' (Classical.choose_spec (hC2 f).exists)
          | succ n => exact (IsRelOrConst.empty_fun n).elim f
        map_rel' := fun r xs => e.map_rel (.rel r) xs }
    exact ⟨hC2, (@hK (relLangToRelConst N₁ hC1) (relLangToRelConst N₂ hC2) hfin eL).mp hM1⟩

private theorem relLangToRelConst_decoded_eq {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (a : EncodedStructure) (hwf : v.WellFormed a)
    (hConst : ∀ c : L.Constants, ∃! x : (v.toRelVocabulary.decoded a).α,
      (v.toRelVocabulary.decoded a).str.RelMap (.const c) ![x]) :
    relLangToRelConst (v.toRelVocabulary.decoded a) hConst = v.decoded a hwf := by
  have hConst' : ∀ c : L.Constants, ∃! x : Fin a.1,
      (v.toRelVocabulary.decode a).RelMap (.const c) ![x] := hConst
  change Bundled.mk (Fin a.1) (relLangToRelConstStruct (v.toRelVocabulary.decode a) hConst') =
    Bundled.mk (Fin a.1) (v.decode a hwf)
  congr 1
  ext n f xs
  · cases n with
    | zero =>
      have h1 := Classical.choose_spec (hConst' f).exists
      have h2 := Classical.choose_spec (hwf.2 (v.constSymbol.symm f)).exists
      have h2' : (v.toRelVocabulary.decode a).RelMap (.const f)
          ![Classical.choose (hwf.2 (v.constSymbol.symm f)).exists] := by
        simpa using h2
      exact congrArg Fin.val ((hConst' f).unique h1 h2')
    | succ n => exact (IsRelOrConst.empty_fun n).elim f
  · rfl

private theorem queryLanguage_eq_relQueryLanguage {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    v.queryLanguage K = v.toRelVocabulary.queryLanguage (classToRelClass K) := by
  ext a
  rw [Vocabulary.mem_queryLanguage]
  constructor
  · rintro ⟨hwf, hmem⟩
    have hConst : ∀ c : L.Constants,
        ∃! x : (v.toRelVocabulary.decoded a).α,
          (v.toRelVocabulary.decoded a).str.RelMap (.const c) ![x] := by
      intro c
      have h := hwf.2 (v.constSymbol.symm c)
      rw [Equiv.apply_symm_apply] at h
      exact h
    refine ⟨hwf.1, hConst, ?_⟩
    rwa [relLangToRelConst_decoded_eq v a hwf hConst]
  · rintro ⟨hwfRel, hConst, hmem⟩
    have hwf : v.WellFormed a := ⟨hwfRel, fun c => hConst (v.constSymbol c)⟩
    refine ⟨hwf, ?_⟩
    rwa [← relLangToRelConst_decoded_eq v a hwf hConst]

private def exs {L : Language.{u, v}} {α : Type} :
    (k : ℕ) → {n : ℕ} → L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | 0, _, φ => φ
  | k + 1, _, φ => exs k φ.ex

private theorem realize_exs {L : Language.{u, v}} {α : Type} {M : Type w} [L.Structure M] :
    (k : ℕ) → {n : ℕ} → (φ : L.BoundedFormula α (n + k)) → (v : α → M) → (xs : Fin n → M) →
      (exs k φ).Realize v xs ↔ ∃ u : Fin k → M, φ.Realize v (Fin.append xs u)
  | 0, _, φ, v, xs => by
    have happ : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by
      funext i
      simp
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      rwa [happ]
    · rintro ⟨u, hu⟩
      have hu0 : u = Fin.elim0 := funext fun i => i.elim0
      rwa [hu0, happ] at hu
  | k + 1, _, φ, v, xs => by
    rw [exs, realize_exs k]
    simp only [BoundedFormula.realize_ex]
    have hsnoc : ∀ (u' : Fin k → M) (x : M),
        Fin.append xs (Fin.snoc u' x) = Fin.snoc (Fin.append xs u') x := by
      intro u' x
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left]
        change _ = Fin.snoc (α := fun _ => M) (Fin.append xs u') x (Fin.castAdd k a).castSucc
        rw [Fin.snoc_castSucc, Fin.append_left]
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · rw [Fin.append_right, Fin.snoc_last]
          change x = Fin.snoc (α := fun _ => M) (Fin.append xs u') x (Fin.last (_ + k))
          rw [Fin.snoc_last]
        · rw [Fin.append_right, Fin.snoc_castSucc]
          change u' b' =
            Fin.snoc (α := fun _ => M) (Fin.append xs u') x (Fin.natAdd _ b').castSucc
          rw [Fin.snoc_castSucc, Fin.append_right]
    constructor
    · rintro ⟨u, x, hx⟩
      refine ⟨Fin.snoc u x, ?_⟩
      rwa [hsnoc u x]
    · rintro ⟨u, hu⟩
      refine ⟨Fin.init u, u (Fin.last k), ?_⟩
      rw [← hsnoc (Fin.init u) (u (Fin.last k)), Fin.snoc_init_self]
      exact hu

private def bigAndBF {L : Language.{u, v}} {α : Type} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊤
  | φ :: fs => φ ⊓ bigAndBF fs

private theorem realize_bigAndBF {L : Language.{u, v}} {α : Type} {n : ℕ}
    {M : Type w} [L.Structure M] (fs : List (L.BoundedFormula α n))
    (v : α → M) (xs : Fin n → M) :
    (bigAndBF fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [bigAndBF]
  | cons φ fs ih => simp [bigAndBF, ih]

private def addRelsFun0ToConst {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    (f : (addRels L ar).Functions 0) : L.Constants := f

private def addRelsRelToRelLang {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} {p : ℕ}
    (r : (addRels L ar).Relations p) : (addRels (RelLang L) ar).Relations p :=
  match r with
  | .inl r₀ => .inl (.rel r₀)
  | .inr ⟨i⟩ => .inr ⟨i⟩

private def addRelsConstRel {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    (c : L.Constants) : (addRels (RelLang L) ar).Relations 1 :=
  .inl (.const c)

private def addRelsRelInl {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} {p : ℕ}
    (r : L.Relations p) : (addRels L ar).Relations p :=
  .inl r

private def addRelsRelInr {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} {p : ℕ}
    (i : Fin m) (hi : ar i = p) : (addRels L ar).Relations p :=
  .inr ⟨⟨i, hi⟩⟩

private def addRelsConstFun {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    (c : L.Constants) : (addRels L ar).Functions 0 :=
  c

private theorem relMap_addRelsConstRel {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} (N : (RelLang L).Structure M) (R : RelInterp ar M) (c : L.Constants)
    (xs : Fin 1 → M) :
    @RelMap (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R) 1
      (addRelsConstRel c) xs ↔ N.RelMap (.const c) xs :=
  Iff.rfl

private theorem realize_bfRel {L' : Language.{u, v}} {α : Type} {n l : ℕ} {M : Type w}
    [L'.Structure M] (r : L'.Relations l) (ts : Fin l → L'.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.rel r ts).Realize v xs ↔
      Structure.RelMap r (fun i => (ts i).realize (Sum.elim v xs)) :=
  Iff.rfl

private theorem relMap_addRelsRelToRelLang {L : Language.{u, v}} [IsRelOrConst L]
    {m : ℕ} {ar : Fin m → ℕ} {M : Type w} (N : (RelLang L).Structure M)
    (hConst : ∀ c : L.Constants, ∃! x : M, N.RelMap (.const c) ![x])
    (R : RelInterp ar M) {p : ℕ} (r : (addRels L ar).Relations p) (u : Fin p → M) :
    @RelMap (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R) p
      (addRelsRelToRelLang r) u ↔
    @RelMap (addRels L ar) M
      (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) p r u := by
  cases r with
  | inl r₀ =>
    exact (@relMap_addRelsStruct_inl (RelLang L) m ar M N R p (RelLangRel.rel r₀) u).trans
      (@relMap_addRelsStruct_inl L m ar M (relLangToRelConstStruct N hConst) R p r₀ u).symm
  | inr i =>
    rcases i with ⟨⟨i, hi⟩⟩
    exact (@relMap_addRelsStruct_inr (RelLang L) m ar M N R p i hi u).trans
      (@relMap_addRelsStruct_inr L m ar M (relLangToRelConstStruct N hConst) R p i hi u).symm

private def termEqRel {L : Language.{u, v}} [IsRelOrConst L] {m : ℕ} {ar : Fin m → ℕ}
    {n k : ℕ} (t : (addRels L ar).Term (Fin 0 ⊕ Fin n)) (u : Fin (n + k)) :
    (addRels (RelLang L) ar).BoundedFormula (Fin 0) (n + k) :=
  match t with
  | .var (.inl i) => i.elim0
  | .var (.inr j) => .var (.inr u) =' .var (.inr (Fin.castAdd k j))
  | .func (l := 0) c _ => .rel (addRelsConstRel (addRelsFun0ToConst c)) ![.var (.inr u)]
  | .func (l := _ + 1) f _ => (IsRelOrConst.empty_fun _).elim f

private theorem realize_termEqRel {L : Language.{u, v}} [IsRelOrConst L] {m : ℕ}
    {ar : Fin m → ℕ} {M : Type w} (N : (RelLang L).Structure M)
    (hConst : ∀ c : L.Constants, ∃! x : M, N.RelMap (.const c) ![x])
    (R : RelInterp ar M) {n k : ℕ} (t : (addRels L ar).Term (Fin 0 ⊕ Fin n))
    (u : Fin (n + k)) (v : Fin 0 → M) (xs : Fin n → M) (ys : Fin k → M) :
    @BoundedFormula.Realize (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R)
      (Fin 0) (n + k) (termEqRel t u) v (Fin.append xs ys) ↔
      Fin.append xs ys u =
        @Term.realize (addRels L ar) M
          (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R)
          (Fin 0 ⊕ Fin n) (Sum.elim v xs) t := by
  cases t with
  | var x =>
    rcases x with i | j
    · exact i.elim0
    · simp [termEqRel, Fin.append_left]
  | @func l f ts =>
    cases l with
    | zero =>
      let _ : (addRels (RelLang L) ar).Structure M := addRelsStruct (M := M) (inst := N) R
      let _ : (addRels L ar).Structure M :=
        addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R
      let c : L.Constants := addRelsFun0ToConst f
      have hspec := Classical.choose_spec (hConst c).exists
      have hvec : (fun i : Fin 1 =>
          @Term.realize (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R) _
            (Sum.elim v (Fin.append xs ys)) (![Term.var (.inr u)] i)) =
          ![Fin.append xs ys u] := by
        funext i
        rw [Fin.eq_zero i]
        rfl
      dsimp only [termEqRel]
      rw [@realize_bfRel (addRels (RelLang L) ar) _ _ _ M (addRelsStruct (M := M) (inst := N) R),
        hvec, relMap_addRelsConstRel]
      constructor
      · intro h
        rw [Term.realize_func, funMap_addRelsStruct]
        change Fin.append xs ys u = Classical.choose (hConst c).exists
        exact (hConst c).unique h hspec
      · intro h
        rw [Term.realize_func, funMap_addRelsStruct] at h
        change Fin.append xs ys u = Classical.choose (hConst c).exists at h
        simpa [h] using hspec
    | succ l => exact (IsRelOrConst.empty_fun l).elim f

private def transFormula {L : Language.{u, v}} [IsRelOrConst L] {m : ℕ} {ar : Fin m → ℕ} :
    {n : ℕ} → (addRels L ar).BoundedFormula (Fin 0) n →
      (addRels (RelLang L) ar).BoundedFormula (Fin 0) n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    exs 1 (termEqRel t₁ (Fin.natAdd n 0) ⊓ termEqRel t₂ (Fin.natAdd n 0))
  | n, .rel (l := p) r ts =>
    let eqs := bigAndBF ((List.finRange p).map fun j => termEqRel (ts j) (Fin.natAdd n j))
    exs p (eqs ⊓ .rel (addRelsRelToRelLang r) (fun j => .var (.inr (Fin.natAdd n j))))
  | _, .imp φ ψ => .imp (transFormula φ) (transFormula ψ)
  | _, .all φ => .all (transFormula φ)

private theorem realize_transFormula {L : Language.{u, v}} [IsRelOrConst L] {m : ℕ}
    {ar : Fin m → ℕ} {M : Type w} (N : (RelLang L).Structure M)
    (hConst : ∀ c : L.Constants, ∃! x : M, N.RelMap (.const c) ![x])
    (R : RelInterp ar M) :
    ∀ {n : ℕ} (φ : (addRels L ar).BoundedFormula (Fin 0) n) (v : Fin 0 → M) (xs : Fin n → M),
      @BoundedFormula.Realize (addRels (RelLang L) ar) M
        (addRelsStruct (M := M) (inst := N) R) _ _ (transFormula φ) v xs ↔
      @BoundedFormula.Realize (addRels L ar) M
        (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _ _ φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | n, .equal t₁ t₂, v, xs => by
    dsimp only [transFormula]
    rw [@realize_exs (addRels (RelLang L) ar) _ M (addRelsStruct (M := M) (inst := N) R)]
    simp only [@BoundedFormula.realize_inf (addRels (RelLang L) ar) M
      (addRelsStruct (M := M) (inst := N) R), realize_termEqRel N hConst R]
    change _ ↔ @BoundedFormula.Realize (addRels L ar) M
      (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _ _ (t₁ =' t₂) v xs
    rw [@BoundedFormula.realize_bdEqual (addRels L ar) M
      (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R)]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact h1.symm.trans h2
    · intro h
      refine ⟨fun _ => @Term.realize (addRels L ar) M
        (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _
        (Sum.elim v xs) t₁, ?_, ?_⟩
      · simp
      · simp [h]
  | n, .rel (l := p) r ts, v, xs => by
    dsimp only [transFormula]
    rw [@realize_exs (addRels (RelLang L) ar) _ M (addRelsStruct (M := M) (inst := N) R)]
    simp only [@BoundedFormula.realize_inf (addRels (RelLang L) ar) M
      (addRelsStruct (M := M) (inst := N) R),
      @realize_bigAndBF (addRels (RelLang L) ar) _ _ M (addRelsStruct (M := M) (inst := N) R),
      List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      realize_termEqRel N hConst R, Fin.append_right]
    rw [@realize_bfRel (addRels L ar) _ _ _ M
      (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R)]
    constructor
    · rintro ⟨u, hu, hrel⟩
      rw [@realize_bfRel (addRels (RelLang L) ar) _ _ _ M
        (addRelsStruct (M := M) (inst := N) R)] at hrel
      have hvec : (fun j : Fin p => @Term.realize (addRels (RelLang L) ar) M
          (addRelsStruct (M := M) (inst := N) R) _ (Sum.elim v (Fin.append xs u))
          (.var (.inr (Fin.natAdd n j)))) = u := by
        funext j
        simp [Fin.append_right]
      rw [hvec, relMap_addRelsRelToRelLang N hConst R] at hrel
      have hu' : (fun j => @Term.realize (addRels L ar) M
          (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _
          (Sum.elim v xs) (ts j)) = u := by
        funext j
        exact (hu j).symm
      rwa [hu']
    · intro hrel
      refine ⟨fun j => @Term.realize (addRels L ar) M
        (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _
        (Sum.elim v xs) (ts j), fun _ => rfl, ?_⟩
      rw [@realize_bfRel (addRels (RelLang L) ar) _ _ _ M
        (addRelsStruct (M := M) (inst := N) R)]
      have hvec : (fun j : Fin p => @Term.realize (addRels (RelLang L) ar) M
          (addRelsStruct (M := M) (inst := N) R) _
          (Sum.elim v (Fin.append xs fun j => @Term.realize (addRels L ar) M
            (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _
            (Sum.elim v xs) (ts j)))
          (.var (.inr (Fin.natAdd n j)))) =
          (fun j => @Term.realize (addRels L ar) M
            (addRelsStruct (M := M) (inst := relLangToRelConstStruct N hConst) R) _
            (Sum.elim v xs) (ts j)) := by
        funext j
        simp [Fin.append_right]
      rw [hvec, relMap_addRelsRelToRelLang N hConst R]
      exact hrel
  | _, .imp φ ψ, v, xs => by
    simp only [transFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_transFormula N hConst R φ v xs)
      (realize_transFormula N hConst R ψ v xs)
  | _, .all φ, v, xs => by
    simp only [transFormula, BoundedFormula.realize_all]
    exact forall_congr' fun x => realize_transFormula N hConst R φ v (Fin.snoc xs x)

private def validConstFormula {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    (c : L.Constants) : (addRels (RelLang L) ar).Formula (Fin 0) :=
  .ex (.rel (addRelsConstRel c) ![.var (.inr 0)] ⊓
    .all (.rel (addRelsConstRel c) ![.var (.inr 1)] ⟹ .var (.inr 1) =' .var (.inr 0)))

private theorem realize_validConstFormula {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} (N : (RelLang L).Structure M) (R : RelInterp ar M) (c : L.Constants) :
    @Formula.Realize (addRels (RelLang L) ar) M
      (addRelsStruct (M := M) (inst := N) R) _ (validConstFormula c) Fin.elim0 ↔
      ∃! x : M, N.RelMap (.const c) ![x] := by
  let _ : (addRels (RelLang L) ar).Structure M := addRelsStruct (M := M) (inst := N) R
  simp only [validConstFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
  refine exists_congr fun x => and_congr ?_ (forall_congr' fun y => imp_congr ?_ ?_)
  · rw [realize_bfRel, relMap_addRelsConstRel]
    have hv : (fun i : Fin 1 =>
        @Term.realize (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R) _
          (Sum.elim Fin.elim0 (Fin.snoc (default : Fin 0 → M) x))
          (![Term.var (Sum.inr 0)] i)) =
        ![x] := by
      funext i; rw [Fin.eq_zero i]; rfl
    rw [hv]
  · rw [realize_bfRel, relMap_addRelsConstRel]
    have hv : (fun i : Fin 1 =>
        @Term.realize (addRels (RelLang L) ar) M (addRelsStruct (M := M) (inst := N) R) _
          (Sum.elim Fin.elim0 (Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y))
          (![Term.var (Sum.inr 1)] i)) =
        ![y] := by
      funext i; rw [Fin.eq_zero i]; rfl
    rw [hv]
  · simp [Fin.snoc]

private theorem relMap_addRelsRelInl {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) {p : ℕ} (r : L.Relations p)
    (xs : Fin p → M) :
    @RelMap (addRels L ar) M (addRelsStruct M R) p (addRelsRelInl r) xs ↔ RelMap r xs :=
  Iff.rfl

private theorem relMap_addRelsRelInr {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) {p : ℕ} (i : Fin m) (hi : ar i = p)
    (xs : Fin p → M) :
    @RelMap (addRels L ar) M (addRelsStruct M R) p (addRelsRelInr i hi) xs ↔
      xs ∘ Fin.cast hi ∈ R i :=
  Iff.rfl

private theorem funMap_addRelsConstFun {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) (c : L.Constants) (xs : Fin 0 → M) :
    @funMap (addRels L ar) M (addRelsStruct M R) 0 (addRelsConstFun c) xs = funMap c xs :=
  rfl

private def backTerm {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} {α : Type} :
    (addRels (RelLang L) ar).Term α → (addRels L ar).Term α
  | .var x => .var x
  | .func f _ => Empty.elim f

private theorem realize_backTerm {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} {α : Type}
    {M : Type w} [inst : L.Structure M] (R : RelInterp ar M)
    (t : (addRels (RelLang L) ar).Term α) (v : α → M) :
    @Term.realize (addRels L ar) M (addRelsStruct M R) _ v (backTerm t) =
      @Term.realize (addRels (RelLang L) ar) M (addRelsStruct (inst := toRelStruct M) M R)
        _ v t := by
  cases t with
  | var x => rfl
  | func f ts => exact Empty.elim f

private def backFormula {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ} :
    {n : ℕ} → (addRels (RelLang L) ar).BoundedFormula (Fin 0) n →
      (addRels L ar).BoundedFormula (Fin 0) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (backTerm t₁) (backTerm t₂)
  | _, .rel r ts =>
    match r with
    | .inl (.rel r₀) => .rel (addRelsRelInl r₀) (fun j => backTerm (ts j))
    | .inl (.const c) => .equal (backTerm (ts 0)) (.func (addRelsConstFun c) Fin.elim0)
    | .inr ⟨⟨i, hi⟩⟩ => .rel (addRelsRelInr i hi) (fun j => backTerm (ts j))
  | _, .imp φ ψ => .imp (backFormula φ) (backFormula ψ)
  | _, .all φ => .all (backFormula φ)

private theorem realize_backFormula {L : Language.{u, v}} {m : ℕ} {ar : Fin m → ℕ}
    {M : Type w} [inst : L.Structure M] (R : RelInterp ar M) :
    ∀ {n : ℕ} (φ : (addRels (RelLang L) ar).BoundedFormula (Fin 0) n)
      (v : Fin 0 → M) (xs : Fin n → M),
      @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ _ (backFormula φ) v xs ↔
      @BoundedFormula.Realize (addRels (RelLang L) ar) M
        (addRelsStruct (inst := toRelStruct M) M R) _ _ φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ _
        (backTerm t₁ =' backTerm t₂) v xs ↔
      @BoundedFormula.Realize (addRels (RelLang L) ar) M
        (addRelsStruct (inst := toRelStruct M) M R) _ _ (t₁ =' t₂) v xs
    rw [@BoundedFormula.realize_bdEqual (addRels L ar) M (addRelsStruct M R),
      @BoundedFormula.realize_bdEqual (addRels (RelLang L) ar) M
        (addRelsStruct (inst := toRelStruct M) M R),
      realize_backTerm, realize_backTerm]
  | _, .rel r ts, v, xs => by
    rw [@realize_bfRel (addRels (RelLang L) ar) _ _ _ M
      (addRelsStruct (inst := toRelStruct M) M R) r ts v xs]
    cases r with
    | inl r₀ =>
      cases r₀ with
      | rel r₁ =>
        dsimp only [backFormula]
        rw [@realize_bfRel (addRels L ar) _ _ _ M (addRelsStruct M R)]
        simp only [realize_backTerm]
        exact (relMap_addRelsRelInl R r₁ _).trans
          (@relMap_addRelsStruct_inl (RelLang L) _ _ M (toRelStruct M) R _
            (RelLangRel.rel r₁) _).symm
      | const c =>
        have hvec : (fun i : Fin 1 =>
            @Term.realize (addRels (RelLang L) ar) M (addRelsStruct (inst := toRelStruct M) M R) _
              (Sum.elim v xs) (ts i)) =
            ![@Term.realize (addRels (RelLang L) ar) M (addRelsStruct (inst := toRelStruct M) M R) _
              (Sum.elim v xs) (ts 0)] := by
          funext i
          rw [Fin.eq_zero i]
          rfl
        dsimp only [backFormula]
        change @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ _
            (backTerm (ts 0) =' .func (addRelsConstFun c) Fin.elim0) v xs ↔ _
        let _ : (addRels L ar).Structure M := addRelsStruct M R
        rw [@BoundedFormula.realize_bdEqual (addRels L ar) M (addRelsStruct M R),
          realize_backTerm, Term.realize_func, funMap_addRelsConstFun, hvec,
          @relMap_addRelsStruct_inl (RelLang L) _ _ M (toRelStruct M) R _ (RelLangRel.const c)]
        have h0 : (fun i : Fin 0 => @Term.realize (addRels L ar) M (addRelsStruct M R) _
            (Sum.elim v xs) (Fin.elim0 i)) = Fin.elim0 :=
          funext fun i => i.elim0
        rw [h0]
        rfl
    | inr i =>
      rcases i with ⟨⟨i, hi⟩⟩
      dsimp only [backFormula]
      rw [@realize_bfRel (addRels L ar) _ _ _ M (addRelsStruct M R)]
      simp only [realize_backTerm]
      exact (relMap_addRelsRelInr R i hi _).trans
        (@relMap_addRelsStruct_inr (RelLang L) _ _ M (toRelStruct M) R _ i hi _).symm
  | _, .imp φ ψ, v, xs => by
    simp only [backFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_backFormula R φ v xs) (realize_backFormula R ψ v xs)
  | _, .all φ, v, xs => by
    simp only [backFormula, BoundedFormula.realize_all]
    exact forall_congr' fun x => realize_backFormula R φ v (Fin.snoc xs x)

private theorem pi11Definable_iff_pi11Definable_rel {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Pi11Definable K ↔ Pi11Definable (classToRelClass K) := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    let validAll : (addRels (RelLang L) Ψ.arity).Formula (Fin 0) :=
      bigAndBF ((List.finRange v.constCount).map fun i => validConstFormula (v.constSymbol i))
    let Ψ' : Pi11Formula (RelLang L) 0 :=
      { numRel := Ψ.numRel
        arity := Ψ.arity
        matrix := validAll ⊓ transFormula Ψ.matrix }
    refine ⟨Ψ', fun N hfin => ?_⟩
    by_cases hConst : ∀ c : L.Constants, ∃! x : N.α, N.str.RelMap (.const c) ![x]
    · have hMem : N ∈ classToRelClass K ↔ relLangToRelConst N hConst ∈ K := by
        refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨hConst, h⟩⟩
      rw [hMem, @hΨ (relLangToRelConst N hConst) hfin]
      refine forall_congr' fun R => ?_
      let _ : (addRels (RelLang L) Ψ.arity).Structure N.α :=
        addRelsStruct (M := N.α) (inst := N.str) R
      have hV : @Formula.Realize (addRels (RelLang L) Ψ.arity) N.α
          (addRelsStruct (M := N.α) (inst := N.str) R) _ validAll Fin.elim0 := by
        simp only [validAll, Formula.Realize, realize_bigAndBF, List.mem_map, List.mem_finRange,
          true_and, forall_exists_index, forall_apply_eq_imp_iff]
        intro i
        exact (realize_validConstFormula N.str R (v.constSymbol i)).mpr (hConst (v.constSymbol i))
      dsimp only [Formula.Realize] at hV
      simp only [Ψ', Formula.Realize, BoundedFormula.realize_inf]
      rw [iff_true_intro hV, true_and]
      exact (realize_transFormula N.str hConst R Ψ.matrix Fin.elim0 default).symm
    · have hNotMem : N ∉ classToRelClass K := fun ⟨hC, _⟩ => hConst hC
      refine iff_of_false hNotMem ?_
      intro hReal
      have h0 := hReal (fun _ => ∅)
      simp only [Ψ', Formula.Realize, BoundedFormula.realize_inf, validAll, realize_bigAndBF,
        List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff] at h0
      refine hConst fun c => ?_
      have hi : @Formula.Realize (addRels (RelLang L) Ψ.arity) N.α
          (addRelsStruct (M := N.α) (inst := N.str) (fun _ => ∅)) _
          (validConstFormula (v.constSymbol (v.constSymbol.symm c))) Fin.elim0 :=
        h0.1 (v.constSymbol.symm c)
      rw [realize_validConstFormula] at hi
      simpa using hi
  · rintro ⟨Ψ', hΨ'⟩
    let Ψ : Pi11Formula L 0 :=
      { numRel := Ψ'.numRel
        arity := Ψ'.arity
        matrix := backFormula Ψ'.matrix }
    refine ⟨Ψ, fun M hfin => ?_⟩
    let _ := M.str
    let M' : Bundled.{0} (RelLang L).Structure := ⟨M.α, toRelStruct M.α⟩
    have hC : ∀ c : L.Constants,
        ∃! x : M.α, @RelMap (RelLang L) M.α (toRelStruct M.α) 1 (.const c) ![x] :=
      fun c => ⟨@funMap L M.α M.str 0 c Fin.elim0, rfl, fun _ hy => hy⟩
    have hEq : relLangToRelConst M' hC = M := by
      rcases M with ⟨α, str⟩
      dsimp only [relLangToRelConst, M']
      congr 1
      ext n f xs
      · cases n with
        | zero =>
          have hspec : Classical.choose (hC f).exists = funMap f Fin.elim0 :=
            Classical.choose_spec (hC f).exists
          have hxs : xs = Fin.elim0 := funext fun i => i.elim0
          rw [hxs]
          exact hspec
        | succ n => exact (IsRelOrConst.empty_fun n).elim f
      · rfl
    have hMem : M ∈ K ↔ M' ∈ classToRelClass K := by
      refine ⟨fun h => ⟨hC, by rwa [hEq]⟩, fun ⟨_, h⟩ => by rwa [← hEq]⟩
    rw [hMem, @hΨ' M' hfin]
    refine forall_congr' fun R => ?_
    exact (realize_backFormula R Ψ'.matrix Fin.elim0 default).symm

/-- **Corollary 7 (`cor7_soEhornR_captures_coNP`)** (`revisedhorn.tex:1312-1314`):
On finite structures over any finite relation-and-constant vocabulary `v` (Section 2,
`revisedhorn.tex:170-189`), a class `K` of finite structures is definable in `SO-EHORN^r` if and
only if `K` is closed under isomorphism and its query language belongs to `coNP`. -/
theorem cor7_soEhornR_captures_coNP {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    SOEHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure := by
  rw [soEhornRDefinable_iff_pi11Definable, pi11Definable_iff_pi11Definable_rel v,
    ← soEhornRDefinable_iff_pi11Definable,
    cor7_soEhornR_captures_coNP_relational v.toRelVocabulary (classToRelClass K),
    isoClosed_classToRelClass_iff, queryLanguage_eq_relQueryLanguage v K]

/-- **Corollary 7** (for isomorphism-closed classes over a finite relation-and-constant
vocabulary): an isomorphism-closed class `K` of finite `L`-structures is definable in `SO-EHORN^r`
iff `v.queryLanguage K ∈ coNP encStructure`. -/
theorem cor7_soEhornR_captures_coNP_of_isoClosed {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    SOEHORNRDefinable K ↔ v.queryLanguage K ∈ coNP encStructure :=
  (cor7_soEhornR_captures_coNP v K).trans ⟨And.right, fun h => ⟨hK, h⟩⟩

/-- Every `coNP` class of finite structures over a finite relation-and-constant vocabulary is
already definable in `Π²₁-EHORN^r`, and conversely (`SO-EHORN^r` = `Π²₁-EHORN^r` = `Π¹₁` = `coNP`).
-/
theorem pi21EHORNR_captures_coNP {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Pi21EHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi21EHORNRDefinable.symm.trans (cor7_soEhornR_captures_coNP v K)

/-- `Π¹₁` captures `coNP` on finite structures over any finite relation-and-constant vocabulary. -/
theorem pi11_captures_coNP {L : Language.{u, v}} [IsRelOrConst L]
    (v : RelConstVocabulary L) (K : Set (Bundled.{0} L.Structure)) :
    Pi11Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi11Definable.symm.trans (cor7_soEhornR_captures_coNP v K)

end RelConstCorollary7

/-! ### Non-Vacuity Witness on a Genuine Relation-and-Constant Vocabulary -/

section Witness

/-- A concrete language with one unary relation symbol `P` and one constant symbol `c`. -/
@[expose]
def relConstWitnessLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => Empty
  Relations
    | 1 => Unit
    | _ => Empty

instance : IsRelOrConst relConstWitnessLang where
  empty_fun _ := inferInstanceAs (IsEmpty Empty)

/-- Finite relation-and-constant vocabulary for `relConstWitnessLang`. -/
@[expose]
def relConstWitnessVocab : RelConstVocabulary relConstWitnessLang where
  relCount := 1
  relSymbol :=
    { toFun := fun _ => ⟨1, ()⟩
      invFun := fun
        | ⟨0, r⟩ => Empty.elim r
        | ⟨1, ()⟩ => 0
        | ⟨_ + 2, r⟩ => Empty.elim r
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun
        | ⟨0, r⟩ => Empty.elim r
        | ⟨1, ()⟩ => rfl
        | ⟨_ + 2, r⟩ => Empty.elim r }
  constCount := 1
  constSymbol :=
    { toFun := fun _ => ()
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun () => rfl }

/-- A two-element `relConstWitnessLang`-structure on `Fin 2` where `P(c)` holds. -/
@[expose, instance_reducible]
def relConstWitnessStruct : relConstWitnessLang.Structure (Fin 2) where
  funMap {n} f _ :=
    match n, f with
    | 0, () => (0 : Fin 2)
    | _ + 1, f => Empty.elim f
  RelMap {n} r x :=
    match n, r with
    | 0, r => Empty.elim r
    | 1, () => x 0 = 0
    | _ + 2, r => Empty.elim r

/-- Non-vacuity witness for `cor7_soEhornR_captures_coNP` on a genuine relation-and-constant
vocabulary with both relations and constants: the class `{M | P(c)}` is `SO-EHORN^r`-definable,
isomorphism-closed, and its query language belongs to `coNP`. -/
theorem relConstWitness_captures_coNP :
    let K : Set (Bundled.{0} relConstWitnessLang.Structure) :=
      {M | @RelMap relConstWitnessLang M.α M.str 1 ()
        ![@funMap relConstWitnessLang M.α M.str 0 () Fin.elim0]}
    (⟨Fin 2, relConstWitnessStruct⟩ : Bundled.{0} relConstWitnessLang.Structure) ∈ K ∧
    SOEHORNRDefinable K ∧
    IsoClosed K ∧
    relConstWitnessVocab.queryLanguage K ∈ coNP encStructure := by
  intro K
  have hMem :
      (⟨Fin 2, relConstWitnessStruct⟩ : Bundled.{0} relConstWitnessLang.Structure) ∈ K := rfl
  let pRel : relConstWitnessLang.Relations 1 := ()
  let cFun : relConstWitnessLang.Constants := ()
  let Ψ : Pi11Formula relConstWitnessLang 0 :=
    { numRel := 0
      arity := Fin.elim0
      matrix := .rel (addRelsRelInl pRel) ![.func (addRelsConstFun cFun) Fin.elim0] }
  have hPi11 : Pi11Definable K := by
    refine ⟨Ψ, fun M _ => ?_⟩
    rw [Pi11Formula.realize_def]
    let _ := M.str
    refine ⟨fun h R => ?_, fun h => ?_⟩
    · let instA : (addRels relConstWitnessLang Fin.elim0).Structure M.α :=
        addRelsStruct (M := M.α) (inst := M.str) R
      have hvec : (fun i : Fin 1 =>
          @Term.realize (addRels relConstWitnessLang Fin.elim0) M.α instA _
            (Sum.elim Fin.elim0 (default : Fin 0 → M.α))
            (![Term.func (addRelsConstFun cFun) Fin.elim0] i)) =
          ![@funMap relConstWitnessLang M.α M.str 0 cFun Fin.elim0] := by
        funext i
        rw [Fin.eq_zero i]
        change @Term.realize (addRels relConstWitnessLang Fin.elim0) M.α instA _
            (Sum.elim Fin.elim0 (default : Fin 0 → M.α))
            (.func (addRelsConstFun cFun) Fin.elim0) = _
        rw [@Term.realize_func (addRels relConstWitnessLang Fin.elim0) M.α instA,
          funMap_addRelsConstFun]
        exact congrArg (funMap cFun) (funext fun i => i.elim0)
      dsimp only [Ψ, Formula.Realize]
      rw [@realize_bfRel (addRels relConstWitnessLang Fin.elim0) _ _ _ M.α instA, hvec]
      exact (relMap_addRelsRelInl R pRel _).mpr h
    · let R₀ : RelInterp Fin.elim0 M.α := fun i => i.elim0
      have h0 := h R₀
      let instA : (addRels relConstWitnessLang Fin.elim0).Structure M.α :=
        addRelsStruct (M := M.α) (inst := M.str) R₀
      have hvec : (fun i : Fin 1 =>
          @Term.realize (addRels relConstWitnessLang Fin.elim0) M.α instA _
            (Sum.elim Fin.elim0 (default : Fin 0 → M.α))
            (![Term.func (addRelsConstFun cFun) Fin.elim0] i)) =
          ![@funMap relConstWitnessLang M.α M.str 0 cFun Fin.elim0] := by
        funext i
        rw [Fin.eq_zero i]
        change @Term.realize (addRels relConstWitnessLang Fin.elim0) M.α instA _
            (Sum.elim Fin.elim0 (default : Fin 0 → M.α))
            (.func (addRelsConstFun cFun) Fin.elim0) = _
        rw [@Term.realize_func (addRels relConstWitnessLang Fin.elim0) M.α instA,
          funMap_addRelsConstFun]
        exact congrArg (funMap cFun) (funext fun i => i.elim0)
      dsimp only [Ψ, Formula.Realize] at h0
      rw [@realize_bfRel (addRels relConstWitnessLang Fin.elim0) _ _ _ M.α instA, hvec] at h0
      exact (relMap_addRelsRelInl R₀ pRel _).mp h0
  have hSO : SOEHORNRDefinable K := soEhornRDefinable_iff_pi11Definable.mpr hPi11
  have hCoNP := (cor7_soEhornR_captures_coNP relConstWitnessVocab K).mp hSO
  exact ⟨hMem, hSO, hCoNP.1, hCoNP.2⟩

end Witness

end Papers.arxiv_2209_04837
