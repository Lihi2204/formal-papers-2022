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

This module formalizes **Corollary 7** of Feng and Zhao (`arXiv:2209.04837`,
`revisedhorn.tex:1316-1319`):

* On finite structures over any finite relational vocabulary, `SO-EHORN^r` (and hence also its
  `Π²₁` fragment `Π²₁-EHORN^r`) expresses exactly the isomorphism-closed classes whose query
  language belongs to `coNP` (`cor7_soEhornR_captures_coNP`).

The proof composes:
1. **Theorem 4** (`thm4_soEhornR_equiv_pi11_finite`) and **Corollary 8**
   (`cor8_soEhornR_collapses_pi21_finite`): `SO-EHORN^r` (and `Π²₁-EHORN^r`) agrees with `Π¹₁`
   on finite structures.
2. **Negation duality** (`pi11Definable_iff_esoDefinable_compl`): a class `K` of finite structures
   is `Π¹₁`-definable iff its complement `Kᶜ` is existential second-order definable
   (`Cslib.Logic.ESO.Definable`).
3. **Query-language complementation** (`queryLanguage_compl_mem_NP_iff_queryLanguage_mem_coNP`):
   checking well-formedness via `Cslib.Logic.Vocabulary.computableInPolyTime_checkShape`,
   `v.queryLanguage K ∈ coNP encStructure ↔ v.queryLanguage (Kᶜ) ∈ NP encStructure`.
4. **Fagin's theorem** (`Cslib.Logic.ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP`).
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

/-- **Corollary 7 (`cor7_soEhornR_captures_coNP`)** (`revisedhorn.tex:1316-1319`):
On finite structures over any finite relational vocabulary `v`, a class `K` of finite structures is
definable in `SO-EHORN^r` if and only if `K` is closed under isomorphism and its query language
belongs to `coNP`. -/
theorem cor7_soEhornR_captures_coNP {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    (K : Set (Bundled.{0} L.Structure)) :
    SOEHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure := by
  rw [soEhornRDefinable_iff_pi11Definable, pi11Definable_iff_esoDefinable_compl,
    ESO.definable_iff_isoClosed_and_queryLanguage_mem_NP v,
    isoClosed_compl_iff, queryLanguage_compl_mem_NP_iff_queryLanguage_mem_coNP]

/-- **Corollary 7** (for isomorphism-closed classes): an isomorphism-closed class `K` of finite
structures is definable in `SO-EHORN^r` iff `v.queryLanguage K ∈ coNP encStructure`. -/
theorem cor7_soEhornR_captures_coNP_of_isoClosed {L : Language.{u, v}} [L.IsRelational]
    (v : Vocabulary L) {K : Set (Bundled.{0} L.Structure)} (hK : IsoClosed K) :
    SOEHORNRDefinable K ↔ v.queryLanguage K ∈ coNP encStructure :=
  (cor7_soEhornR_captures_coNP v K).trans ⟨And.right, fun h => ⟨hK, h⟩⟩

/-- Every `coNP` class of finite structures is already definable in the `Π²₁` prefix fragment
`Π²₁-EHORN^r`, and conversely (`SO-EHORN^r` = `Π²₁-EHORN^r` = `Π¹₁` = `coNP`). -/
theorem pi21EHORNR_captures_coNP {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    (K : Set (Bundled.{0} L.Structure)) :
    Pi21EHORNRDefinable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi21EHORNRDefinable.symm.trans (cor7_soEhornR_captures_coNP v K)

/-- `Π¹₁` captures `coNP` on finite structures (`Π¹₁` dual of Fagin's theorem). -/
theorem pi11_captures_coNP {L : Language.{u, v}} [L.IsRelational] (v : Vocabulary L)
    (K : Set (Bundled.{0} L.Structure)) :
    Pi11Definable K ↔ IsoClosed K ∧ v.queryLanguage K ∈ coNP encStructure :=
  soEhornRDefinable_iff_pi11Definable.symm.trans (cor7_soEhornR_captures_coNP v K)

end Corollary7

end Papers.arxiv_2209_04837
