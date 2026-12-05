module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2207_04986.Strategy
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Main Theorems `th:main`, `th:mainCtwo`, and Non-Vacuity Witnesses (`arXiv:2207.04986`)

This module combines the linear-order construction and pebble-game strategies to prove
Theorem `th:main` (`<-inv FO² ⊆ FO` on bounded-degree classes, `main.tex:522-526`) and
Theorem `th:mainCtwo` (`<-inv C² ⊆ FO` on bounded-degree classes, `main.tex:1168-1173`) of
Julien Grange, *"Order-Invariance in the Two-Variable Fragment of First-Order Logic"*
(`arXiv:2207.04986`), together with concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality Cslib.Logic.FO.FiniteVariable

universe u v w w'

/-! ### Main Theorems: `th:main` (`<-inv FO² ⊆ FO`) and `th:mainCtwo` (`<-inv C² ⊆ FO`) -/

private theorem isOrderInvariantOn_of_isOrderInvariant {Q : Type} {L : Language.{u, v}}
    [∀ M : Type w, Quantifier Q M] {C : Set (FinStruct.{u, v, w} L)}
    {φ : ConstGenFormula Q (withOrder L) 2} (h : IsOrderInvariant.{u, v, w} φ) :
    IsOrderInvariantOn C φ := by
  rw [isOrderInvariant_iff, isOrderInvariantOn_iff] at h
  exact isOrderInvariantOn_iff.2 ⟨h.1, fun A _ => h.2 A (Set.mem_univ A)⟩

/-- On degree-`≤ d` finite structures, `RelFOEquiv` at depth `orderConstructionDepth L d k 1`
implies agreement on all `<-inv FO²`-sentences of quantifier rank at most `k` that are
order-invariant on `C`. -/
theorem orderInv_fo2_iff_of_relFOEquiv {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] {d k : ℕ}
    {C : Set (FinStruct.{u, v, w} L)} {A₀ A₁ : FinStruct.{u, v, w} L}
    (hA₀C : A₀ ∈ C) (hA₁C : A₁ ∈ C) (hA₀ : HasDegreeLe d A₀) (hA₁ : HasDegreeLe d A₁)
    (heq : RelFOEquiv (orderConstructionDepth L d k 1) A₀ A₁)
    {φ : FO2Formula (withOrder L)} (hinv : IsOrderInvariantOn C φ)
    (hrank : φ.quantifierRank ≤ k) :
    OrderInvRealize A₀ φ ↔ OrderInvRealize A₁ φ := by
  by_cases hfreq : (freqTypes k (pinCount d k 1) (scatterDist k) hA₀).Nonempty
  · obtain ⟨OC⟩ := exists_orderedPairConstruction (L := L) (d := d) (k := k) le_rfl hA₀ hA₁
      hfreq heq
    have hfo2 := (fo2Equiv_iff.1 (ordered_fo2Equiv OC le_rfl)) φ (isOrderInvariantOn_iff.1 hinv).1
      hrank
    rw [orderInvRealize_iff_exists hinv hA₀C, orderInvRealize_iff_exists hinv hA₁C]
    constructor
    · rintro ⟨lo, hlo⟩
      refine ⟨OC.lo₁, hfo2.1 ?_⟩
      exact ((isOrderInvariantOn_iff.1 hinv).2 A₀ hA₀C lo OC.lo₀).1 hlo
    · rintro ⟨lo, hlo⟩
      refine ⟨OC.lo₀, hfo2.2 ?_⟩
      exact ((isOrderInvariantOn_iff.1 hinv).2 A₁ hA₁C lo OC.lo₁).1 hlo
  · rw [Set.not_nonempty_iff_eq_empty] at hfreq
    have hdepth : freqThresholdBound L d k (pinCount d k 1) (scatterDist k) *
        Nat.card (NeighType L d k) + 1 ≤ orderConstructionDepth L d k 1 := by
      rw [orderConstructionDepth_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨e⟩ := equiv_of_freq_empty hL hA₀ hfreq (heq.mono hdepth)
    -- Transport order-invariant realization across L-isomorphism e!
    rw [orderInvRealize_iff_exists hinv hA₀C, orderInvRealize_iff_exists hinv hA₁C]
    constructor
    · rintro ⟨loA, hA⟩
      let loB : LinearOrder A₁.carrier := LinearOrder.lift' e.symm e.symm.injective
      refine ⟨loB, ?_⟩
      let _ := orderedStructure (L := L) loA
      let _ := orderedStructure (L := L) loB
      let eOrd : @FirstOrder.Language.Equiv (withOrder L) A₀.carrier A₁.carrier
          (orderedStructure loA) (orderedStructure loB) :=
        { toEquiv := e.toEquiv
          map_fun' := fun f x =>
            (congrArg e.toFun (orderedStructure_funMap (L := L) loA f x)).trans
              ((e.map_fun' f x).trans (orderedStructure_funMap (L := L) loB f (e.toFun ∘ x)).symm)
          map_rel' := by
            intro n R x
            cases R with
            | base R' =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) _
                (OrderRel.base R') (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) _ (OrderRel.base R') x
              rw [orderedStructure_relMap_base loB, orderedStructure_relMap_base loA]
              exact e.map_rel' R' x
            | lt =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) 2
                OrderRel.lt (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) 2 OrderRel.lt x
              rw [orderedStructure_relMap_lt loB, orderedStructure_relMap_lt loA]
              change loA.lt (e.symm (e (x 0))) (e.symm (e (x 1))) ↔ loA.lt (x 0) (x 1)
              simp }
      exact (ConstGenFormula.sentenceRealize_iff_of_equiv
        (fun q f pM pN h => by cases q; exact f.exists_congr h) eOrd φ).1 hA
    · rintro ⟨loB, hB⟩
      let loA : LinearOrder A₀.carrier := LinearOrder.lift' e e.injective
      refine ⟨loA, ?_⟩
      let _ := orderedStructure (L := L) loA
      let _ := orderedStructure (L := L) loB
      let eOrd : @FirstOrder.Language.Equiv (withOrder L) A₀.carrier A₁.carrier
          (orderedStructure loA) (orderedStructure loB) :=
        { toEquiv := e.toEquiv
          map_fun' := fun f x =>
            (congrArg e.toFun (orderedStructure_funMap (L := L) loA f x)).trans
              ((e.map_fun' f x).trans (orderedStructure_funMap (L := L) loB f (e.toFun ∘ x)).symm)
          map_rel' := by
            intro n R x
            cases R with
            | base R' =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) _
                (OrderRel.base R') (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) _ (OrderRel.base R') x
              rw [orderedStructure_relMap_base loB, orderedStructure_relMap_base loA]
              exact e.map_rel' R' x
            | lt =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) 2
                OrderRel.lt (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) 2 OrderRel.lt x
              rw [orderedStructure_relMap_lt loB, orderedStructure_relMap_lt loA]
              exact Iff.rfl }
      exact (ConstGenFormula.sentenceRealize_iff_of_equiv
        (fun q f pM pN h => by cases q; exact f.exists_congr h) eOrd φ).2 hB

/-- On degree-`≤ d` finite structures, `FOEquiv` at depth `orderConstructionDepth L d k 1` implies
`OIFO2Equiv k` (`main.tex:535`). -/
theorem oifo2Equiv_of_foEquiv {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] (d k : ℕ) :
    ∃ f : ℕ, ∀ {A₀ A₁ : FinStruct.{u, v, w} L}, HasDegreeLe d A₀ → HasDegreeLe d A₁ →
      FOEquiv f A₀ A₁ → OIFO2Equiv k A₀ A₁ := by
  refine ⟨orderConstructionDepth L d k 1, fun hA₀ hA₁ hfo => ?_⟩
  rw [oifo2Equiv_iff]
  intro φ hinv hrank
  exact orderInv_fo2_iff_of_relFOEquiv hL (Set.mem_univ _) (Set.mem_univ _) hA₀ hA₁
    (relFOEquiv_of_foEquiv hfo) (isOrderInvariant_iff.1 hinv) hrank

/-- **Theorem `th:main` (`main.tex:522-526`)**: Let `C` be a class of finite structures of bounded
degree over a finite relation-and-constant signature `L`. Then `<-inv FO² ⊆ FO` on `C`. -/
theorem oifo2_subset_fo {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)]
    {C : Set (FinStruct.{u, v, w} L)} (hC : HasBoundedDegree C)
    {P : Set (FinStruct.{u, v, w} L)} (hP : OIFO2DefinableOn C P) :
    FODefinableOn C P := by
  obtain ⟨d, hd⟩ := hasBoundedDegree_iff.1 hC
  obtain ⟨φ, hinv, hPeq⟩ := oifo2DefinableOn_iff.1 hP
  refine foDefinableOn_of_relFOEquiv_closed (r := orderConstructionDepth L d φ.quantifierRank 1)
    (fun A hA => by rw [hPeq] at hA; exact hA.1) fun A hAC B hBC hrel hAP => ?_
  rw [hPeq] at hAP ⊢
  exact ⟨hBC, (orderInv_fo2_iff_of_relFOEquiv hL hAC hBC (hd A hAC) (hd B hBC) hrel
    (isOrderInvariantOn_of_isOrderInvariant hinv) le_rfl).1 hAP.2⟩

/-- On degree-`≤ d` finite structures, `RelFOEquiv` at depth
`orderConstructionDepth L d k (max 1 m)` implies agreement on all `<-inv C²`-sentences of
quantifier rank `≤ k` and counting index `≤ m` that are order-invariant on `C`. -/
theorem orderInv_c2_iff_of_relFOEquiv {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] {d k m : ℕ}
    {C : Set (FinStruct.{u, v, w} L)} {A₀ A₁ : FinStruct.{u, v, w} L}
    (hA₀C : A₀ ∈ C) (hA₁C : A₁ ∈ C) (hA₀ : HasDegreeLe d A₀) (hA₁ : HasDegreeLe d A₁)
    (heq : RelFOEquiv (orderConstructionDepth L d k (max 1 m)) A₀ A₁)
    {φ : C2Formula (withOrder L)} (hinv : IsOrderInvariantOn C φ)
    (hrank : φ.quantifierRank ≤ k) (hidx : maxCountingIndex φ ≤ m) :
    OrderInvRealize A₀ φ ↔ OrderInvRealize A₁ φ := by
  let μ := max 1 m
  have hμ : 1 ≤ μ := le_max_left 1 m
  have hmμ : m ≤ μ := le_max_right 1 m
  by_cases hfreq : (freqTypes k (pinCount d k μ) (scatterDist k) hA₀).Nonempty
  · obtain ⟨OC⟩ := exists_orderedPairConstruction (L := L) (d := d) (k := k) hμ hA₀ hA₁ hfreq heq
    have hc2 := (c2Equiv_iff.1 (ordered_c2Equiv OC hμ hmμ)) φ (isOrderInvariantOn_iff.1 hinv).1
      hrank hidx
    rw [orderInvRealize_iff_exists hinv hA₀C, orderInvRealize_iff_exists hinv hA₁C]
    constructor
    · rintro ⟨lo, hlo⟩
      refine ⟨OC.lo₁, hc2.1 ?_⟩
      exact ((isOrderInvariantOn_iff.1 hinv).2 A₀ hA₀C lo OC.lo₀).1 hlo
    · rintro ⟨lo, hlo⟩
      refine ⟨OC.lo₀, hc2.2 ?_⟩
      exact ((isOrderInvariantOn_iff.1 hinv).2 A₁ hA₁C lo OC.lo₁).1 hlo
  · rw [Set.not_nonempty_iff_eq_empty] at hfreq
    have hdepth : freqThresholdBound L d k (pinCount d k μ) (scatterDist k) *
        Nat.card (NeighType L d k) + 1 ≤ orderConstructionDepth L d k μ := by
      rw [orderConstructionDepth_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨e⟩ := equiv_of_freq_empty hL hA₀ hfreq (heq.mono hdepth)
    rw [orderInvRealize_iff_exists hinv hA₀C, orderInvRealize_iff_exists hinv hA₁C]
    constructor
    · rintro ⟨loA, hA⟩
      let loB : LinearOrder A₁.carrier := LinearOrder.lift' e.symm e.symm.injective
      refine ⟨loB, ?_⟩
      let _ := orderedStructure (L := L) loA
      let _ := orderedStructure (L := L) loB
      let eOrd : @FirstOrder.Language.Equiv (withOrder L) A₀.carrier A₁.carrier
          (orderedStructure loA) (orderedStructure loB) :=
        { toEquiv := e.toEquiv
          map_fun' := fun f x =>
            (congrArg e.toFun (orderedStructure_funMap (L := L) loA f x)).trans
              ((e.map_fun' f x).trans (orderedStructure_funMap (L := L) loB f (e.toFun ∘ x)).symm)
          map_rel' := by
            intro n R x
            cases R with
            | base R' =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) _
                (OrderRel.base R') (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) _ (OrderRel.base R') x
              rw [orderedStructure_relMap_base loB, orderedStructure_relMap_base loA]
              exact e.map_rel' R' x
            | lt =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) 2
                OrderRel.lt (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) 2 OrderRel.lt x
              rw [orderedStructure_relMap_lt loB, orderedStructure_relMap_lt loA]
              change loA.lt (e.symm (e (x 0))) (e.symm (e (x 1))) ↔ loA.lt (x 0) (x 1)
              simp }
      exact (ConstGenFormula.sentenceRealize_iff_of_equiv
        (fun q f pM pN h => CountingQuant.eval_iff_of_equiv q f h) eOrd φ).1 hA
    · rintro ⟨loB, hB⟩
      let loA : LinearOrder A₀.carrier := LinearOrder.lift' e e.injective
      refine ⟨loA, ?_⟩
      let _ := orderedStructure (L := L) loA
      let _ := orderedStructure (L := L) loB
      let eOrd : @FirstOrder.Language.Equiv (withOrder L) A₀.carrier A₁.carrier
          (orderedStructure loA) (orderedStructure loB) :=
        { toEquiv := e.toEquiv
          map_fun' := fun f x =>
            (congrArg e.toFun (orderedStructure_funMap (L := L) loA f x)).trans
              ((e.map_fun' f x).trans (orderedStructure_funMap (L := L) loB f (e.toFun ∘ x)).symm)
          map_rel' := by
            intro n R x
            cases R with
            | base R' =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) _
                (OrderRel.base R') (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) _ (OrderRel.base R') x
              rw [orderedStructure_relMap_base loB, orderedStructure_relMap_base loA]
              exact e.map_rel' R' x
            | lt =>
              change @Structure.RelMap (withOrder L) A₁.carrier (orderedStructure loB) 2
                OrderRel.lt (e ∘ x) ↔ @Structure.RelMap (withOrder L) A₀.carrier
                (orderedStructure loA) 2 OrderRel.lt x
              rw [orderedStructure_relMap_lt loB, orderedStructure_relMap_lt loA]
              exact Iff.rfl }
      exact (ConstGenFormula.sentenceRealize_iff_of_equiv
        (fun q f pM pN h => CountingQuant.eval_iff_of_equiv q f h) eOrd φ).2 hB

/-- On degree-`≤ d` finite structures, `FOEquiv` at depth
`orderConstructionDepth L d k (max 1 m)` implies `OIC2Equiv k m` (`main.tex:1176`). -/
theorem oic2Equiv_of_foEquiv {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] (d k m : ℕ) :
    ∃ f : ℕ, ∀ {A₀ A₁ : FinStruct.{u, v, w} L}, HasDegreeLe d A₀ → HasDegreeLe d A₁ →
      FOEquiv f A₀ A₁ → OIC2Equiv k m A₀ A₁ := by
  refine ⟨orderConstructionDepth L d k (max 1 m), fun hA₀ hA₁ hfo => ?_⟩
  rw [oic2Equiv_iff]
  intro φ hinv hrank hidx
  exact orderInv_c2_iff_of_relFOEquiv hL (Set.mem_univ _) (Set.mem_univ _) hA₀ hA₁
    (relFOEquiv_of_foEquiv hfo) (isOrderInvariant_iff.1 hinv) hrank hidx

/-- **Theorem `th:mainCtwo` (`main.tex:1168-1173`)**: Let `C` be a class of finite structures of
bounded degree over a finite relation-and-constant signature `L`. Then `<-inv C² ⊆ FO` on `C`. -/
theorem oic2_subset_fo {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)]
    {C : Set (FinStruct.{u, v, w} L)} (hC : HasBoundedDegree C)
    {P : Set (FinStruct.{u, v, w} L)} (hP : OIC2DefinableOn C P) :
    FODefinableOn C P := by
  obtain ⟨d, hd⟩ := hasBoundedDegree_iff.1 hC
  obtain ⟨φ, hinv, hPeq⟩ := oic2DefinableOn_iff.1 hP
  refine foDefinableOn_of_relFOEquiv_closed
    (r := orderConstructionDepth L d φ.quantifierRank (max 1 (maxCountingIndex φ)))
    (fun A hA => by rw [hPeq] at hA; exact hA.1) fun A hAC B hBC hrel hAP => ?_
  rw [hPeq] at hAP ⊢
  exact ⟨hBC, (orderInv_c2_iff_of_relFOEquiv hL hAC hBC (hd A hAC) (hd B hBC) hrel
    (isOrderInvariantOn_of_isOrderInvariant hinv) le_rfl le_rfl).1 hAP.2⟩

/-! ### Concrete Non-Vacuity Witnesses (`main.tex:482`) -/

private def ltAtom (L : Language.{u, v}) (i j : Fin 2) : FO2Formula (withOrder L) :=
  .rel (L := withOrder L) (R := OrderRel.lt) (fun t : Fin 2 => .inl (if t = 0 then i else j))

private theorem freeVars_ltAtom (L : Language.{u, v}) (i j : Fin 2) :
    (ltAtom L i j).freeVars = Finset.univ.image (fun t : Fin 2 => if t = 0 then i else j) :=
  ConstGenFormula.freeVars_rel_inl (L := withOrder L) (R := OrderRel.lt)
    (fun t : Fin 2 => if t = 0 then i else j)

private theorem realize_ltAtom {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (lo : LinearOrder M) (i j : Fin 2) (a : Fin 2 → M) :
    (let _ := orderedStructure (L := L) lo; (ltAtom L i j).Realize a) ↔ lo.lt (a i) (a j) := by
  let _ := orderedStructure (L := L) lo
  refine (ConstGenFormula.realize_rel (L := withOrder L) (R := OrderRel.lt)
    (fun t : Fin 2 => .inl (if t = 0 then i else j)) a).trans ?_
  rw [orderedStructure_relMap_lt lo]
  simp [Function.comp_apply]

/-- The order-invariant `FO²`-sentence `∃ x ∃ y (x < y ∧ ∃ x (y < x))` from `main.tex:482`,
expressing that a finite structure has at least `3` elements. -/
def atLeastThreeFO2 (L : Language.{u, v}) : FO2Formula (withOrder L) :=
  .quant .ex 0 (.quant .ex 1
    (ConstGenFormula.not (ConstGenFormula.imp (ltAtom L 0 1)
      (ConstGenFormula.not (.quant .ex 0 (ltAtom L 1 0))))))

private theorem atLeastThreeFO2_isSentence (L : Language.{u, v}) :
    (atLeastThreeFO2 L).IsSentence := by
  rw [ConstGenFormula.isSentence_iff]
  simp only [atLeastThreeFO2, ConstGenFormula.freeVars_quant, ConstGenFormula.freeVars_not,
    ConstGenFormula.freeVars_imp, freeVars_ltAtom]
  decide

/-- On any nonempty finite `L`-structure `A`, `atLeastThreeFO2 L` holds in `(A, lo)` if and only
if `3 ≤ Nat.card A.carrier`. -/
theorem atLeastThreeFO2_realize_iff {L : Language.{u, v}} (A : FinStruct.{u, v, w} L)
    [hne : Nonempty A.carrier] (lo : LinearOrder A.carrier) :
    (let _ := orderedStructure (L := L) lo; (atLeastThreeFO2 L).SentenceRealize (M := A.carrier)) ↔
      3 ≤ Nat.card A.carrier := by
  classical
  let _ := orderedStructure (L := L) lo
  let _ := lo
  have hsent := atLeastThreeFO2_isSentence L
  constructor
  · intro h
    obtain ⟨a₀⟩ := hne
    rw [ConstGenFormula.sentenceRealize_iff_realize hsent (fun _ => a₀)] at h
    simp only [atLeastThreeFO2, ConstGenFormula.realize_quant, ExistentialQuant.eval_ex,
      ConstGenFormula.realize_not, ConstGenFormula.realize_imp, realize_ltAtom lo,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Classical.not_imp, not_not] at h
    obtain ⟨x, y, hxy, z, hyz⟩ := h
    have hxz : x < z := lt_trans hxy hyz
    let f : Fin 3 → A.carrier := ![x, y, z]
    have hfinj : Function.Injective f := by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hij (ne_of_lt hxy)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij.symm (ne_of_lt hxy)
      | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hij (ne_of_lt hxz)
      | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hij.symm (ne_of_lt hxz)
      | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hij (ne_of_lt hyz)
      | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hij.symm (ne_of_lt hyz)
    simpa using Nat.card_le_card_of_injective f hfinj
  · intro h3
    let _ : Fintype A.carrier := Fintype.ofFinite _
    have hcard : 3 ≤ Fintype.card A.carrier := by rwa [← Nat.card_eq_fintype_card]
    let iso : Fin (Fintype.card A.carrier) ≃o A.carrier :=
      Fintype.orderIsoFinOfCardEq A.carrier rfl
    let a₀ : A.carrier := iso ⟨0, by omega⟩
    let a₁ : A.carrier := iso ⟨1, by omega⟩
    let a₂ : A.carrier := iso ⟨2, by omega⟩
    rw [ConstGenFormula.sentenceRealize_iff_realize hsent (fun _ => a₀)]
    simp only [atLeastThreeFO2, ConstGenFormula.realize_quant, ExistentialQuant.eval_ex,
      ConstGenFormula.realize_not, ConstGenFormula.realize_imp, realize_ltAtom lo,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Classical.not_imp, not_not]
    refine ⟨a₀, a₁, iso.lt_iff_lt.2 (Fin.mk_lt_mk.2 (by omega)),
      a₂, iso.lt_iff_lt.2 (Fin.mk_lt_mk.2 (by omega))⟩

/-- `atLeastThreeFO2 L` is order-invariant on all finite `L`-structures (`main.tex:482`). -/
theorem atLeastThreeFO2_isOrderInvariant (L : Language.{u, v}) :
    IsOrderInvariant.{u, v, w} (atLeastThreeFO2 L) := by
  rw [isOrderInvariant_iff, isOrderInvariantOn_iff]
  refine ⟨atLeastThreeFO2_isSentence L, fun A _ lo₀ lo₁ => ?_⟩
  by_cases hne : Nonempty A.carrier
  · rw [atLeastThreeFO2_realize_iff A lo₀, atLeastThreeFO2_realize_iff A lo₁]
  · rw [not_nonempty_iff] at hne
    let eOrd : @FirstOrder.Language.Equiv (withOrder L) A.carrier A.carrier
        (orderedStructure lo₀) (orderedStructure lo₁) :=
      @FirstOrder.Language.Equiv.mk (withOrder L) A.carrier A.carrier
        (orderedStructure lo₀) (orderedStructure lo₁) (Equiv.refl _)
        (fun f x =>
          (orderedStructure_funMap (L := L) lo₀ f x).trans
            (orderedStructure_funMap (L := L) lo₁ f x).symm)
        (by
          intro n R x
          cases R with
          | base R' =>
            change @Structure.RelMap (withOrder L) A.carrier (orderedStructure lo₁) _
              (OrderRel.base R') x ↔ @Structure.RelMap (withOrder L) A.carrier
              (orderedStructure lo₀) _ (OrderRel.base R') x
            rw [orderedStructure_relMap_base lo₁, orderedStructure_relMap_base lo₀]
          | lt => exact isEmptyElim (x 0))
    exact @ConstGenFormula.sentenceRealize_iff_of_equiv ExistentialQuant (withOrder L) 2
      A.carrier A.carrier (orderedStructure lo₀) (orderedStructure lo₁) _ _
      (fun q f pM pN h => by cases q; exact f.exists_congr h) eOrd (atLeastThreeFO2 L)

/-- Non-vacuity witness for `oifo2_subset_fo` (`th:main`) and `oic2_subset_fo` (`th:mainCtwo`) on
the class of nonempty finite graphs of maximum degree at most `2` over `Language.graph`: the
property `P := {G ∈ C | 3 ≤ |G|}` is non-trivial (contains `pathSixGraph`, excludes the `2`-vertex
edgeless graph), is definable in `<-inv FO²` (and `<-inv C²`) via `atLeastThreeFO2`, and hence
is `FO`-definable on `C`. -/
theorem nonvacuity_oifo2_oic2_bounded_degree_graphs :
    let C : Set (FinStruct.{0, 0, 0} Language.graph) :=
      {A | Nonempty A.carrier ∧ HasDegreeLe 2 A}
    let P : Set (FinStruct.{0, 0, 0} Language.graph) := {A | A ∈ C ∧ 3 ≤ Nat.card A.carrier}
    IsRelConstLanguage Language.graph ∧
    HasBoundedDegree C ∧
    OIFO2DefinableOn C P ∧
    OIC2DefinableOn C P ∧
    FODefinableOn C P ∧
    (∃ A ∈ C, A ∈ P) ∧
    (∃ B ∈ C, B ∉ P) := by
  dsimp only
  let C : Set (FinStruct.{0, 0, 0} Language.graph) :=
    {A | Nonempty A.carrier ∧ HasDegreeLe 2 A}
  let P : Set (FinStruct.{0, 0, 0} Language.graph) := {A | A ∈ C ∧ 3 ≤ Nat.card A.carrier}
  have hL : IsRelConstLanguage Language.graph := by
    rw [isRelConstLanguage_iff]
    intro n
    exact ⟨fun f => f.elim⟩
  have _ : Finite (Σ l, Language.graph.Relations l) := by
    refine Finite.of_injective (fun _ : (Σ l, Language.graph.Relations l) => ()) fun a b _ => ?_
    rcases a with ⟨l₁, r₁⟩
    rcases b with ⟨l₂, r₂⟩
    cases r₁
    cases r₂
    rfl
  have hC : HasBoundedDegree C := hasBoundedDegree_iff.2 ⟨2, fun _ hA => hA.2⟩
  have hOIFO2 : OIFO2DefinableOn C P := by
    rw [oifo2DefinableOn_iff]
    refine ⟨atLeastThreeFO2 Language.graph,
      atLeastThreeFO2_isOrderInvariant.{0, 0, 0} Language.graph, ?_⟩
    ext A
    simp only [P, Set.mem_ofPred_eq, orderInvRealize_iff]
    constructor
    · rintro ⟨hA, h3⟩
      have _ : Nonempty A.carrier := hA.1
      exact ⟨hA, fun lo => (atLeastThreeFO2_realize_iff A lo).2 h3⟩
    · rintro ⟨hA, hall⟩
      have _ : Nonempty A.carrier := hA.1
      obtain ⟨lo⟩ := exists_linearOrder_of_finite A.carrier
      exact ⟨hA, (atLeastThreeFO2_realize_iff A lo).1 (hall lo)⟩
  have hOIC2 : OIC2DefinableOn C P := by
    rw [oic2DefinableOn_iff]
    obtain ⟨φ, hinv, hPeq⟩ := oifo2DefinableOn_iff.1 hOIFO2
    refine ⟨φ.toC2, ?_, ?_⟩
    · rw [isOrderInvariant_iff, isOrderInvariantOn_iff] at hinv ⊢
      refine ⟨by rw [ConstGenFormula.isSentence_iff, FO2Formula.freeVars_toC2]
                 exact (ConstGenFormula.isSentence_iff φ).1 hinv.1, fun A hA lo₀ lo₁ => ?_⟩
      dsimp only
      rw [@FO2Formula.sentenceRealize_toC2 _ _ (orderedStructure lo₀) φ,
        @FO2Formula.sentenceRealize_toC2 _ _ (orderedStructure lo₁) φ]
      exact hinv.2 A hA lo₀ lo₁
    · rw [hPeq]
      ext A
      simp only [Set.mem_ofPred_eq, orderInvRealize_iff]
      exact and_congr_right fun _ => forall_congr' fun lo => by
        let _ := orderedStructure (L := Language.graph) lo
        exact (FO2Formula.sentenceRealize_toC2 φ).symm
  have hFO : FODefinableOn C P := oifo2_subset_fo hL hC hOIFO2
  -- Witness A = pathSixGraph (6 vertices, degree ≤ 2) ∈ P
  let A_wit : FinStruct.{0, 0, 0} Language.graph :=
    { carrier := Fin 6
      finite := inferInstance
      str := pathSixGraph.structure }
  have hA_deg : HasDegreeLe 2 A_wit := by
    rw [hasDegreeLe_iff]
    let _ : Language.graph.Structure (Fin 6) := pathSixGraph.structure
    have hgaif : gaifmanGraph Language.graph A_wit.carrier = pathSixGraph :=
      gaifmanGraph_structure pathSixGraph
    rw [hgaif]
    exact delta_four_k_overlap_counterexample.1
  -- Witness B = edgeless 2-vertex graph (2 vertices, degree 0 ≤ 2) ∉ P
  let B_wit : FinStruct.{0, 0, 0} Language.graph :=
    { carrier := Fin 2
      finite := inferInstance
      str := (⊥ : SimpleGraph (Fin 2)).structure }
  have hB_deg : HasDegreeLe 2 B_wit := by
    rw [hasDegreeLe_iff]
    let _ : Language.graph.Structure (Fin 2) := (⊥ : SimpleGraph (Fin 2)).structure
    have hgaif : gaifmanGraph Language.graph B_wit.carrier = (⊥ : SimpleGraph (Fin 2)) :=
      gaifmanGraph_structure (⊥ : SimpleGraph (Fin 2))
    rw [hgaif]
    intro v
    have hempty : (⊥ : SimpleGraph (Fin 2)).neighborSet v = ∅ := by
      ext w; simp
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 2
  have hAC : A_wit ∈ C := ⟨⟨(0 : Fin 6)⟩, hA_deg⟩
  have hBC : B_wit ∈ C := ⟨⟨(0 : Fin 2)⟩, hB_deg⟩
  refine ⟨hL, hC, hOIFO2, hOIC2, hFO,
    ⟨A_wit, hAC, hAC, by simp [A_wit]⟩,
    ⟨B_wit, hBC, fun h => by simp [B_wit] at h⟩⟩

end Papers.arxiv_2207_04986

