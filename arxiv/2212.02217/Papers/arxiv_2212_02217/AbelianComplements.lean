module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, "The
   $\mathcal{X}$-series of a $p$-group and complements of abelian subgroups", arXiv:2212.02217,
   https://arxiv.org/abs/2212.02217, DOI: https://doi.org/10.1007/s00025-023-01927-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2212_02217.Defs

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Papers.arxiv_2212_02217.FrattiniComplements
import Papers.arxiv_2212_02217.GoodSeriesComplements
import Papers.arxiv_2212_02217.XSeriesProperties
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Complementation of Abelian Subgroups, Generalizations, and Structural Limits

This module formalizes the remaining main results and remarks of Section 1 and Section 3 from
Stefanos Aivazidis and Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of
abelian subgroups* (`arXiv:2212.02217v1`, *Results in Mathematics* 78, 161, 2023), in Lean with
standard axioms.

## Main declarations

- **Main complementation theorem**:
  `isPGroup_exists_isComplement'_of_inf_top_xSeries_eq_le_exponent`,
  `isPGroup_exists_isComplement'_of_inf_top_xSeries_eq`.
- **Hereditary normal-cyclic complement generalization and dihedral witnesses (Remark 3.4(1))**:
  `HasHereditaryNormalCyclicComplement`, `hasHereditaryNormalCyclicComplement_def`,
  `HasHereditaryNormalCyclicComplement.mono`,
  `hasHereditaryNormalCyclicComplement_of_isMulCommutative`,
  `isPGroup_exists_isComplement'_of_hasHereditaryNormalCyclicComplement`,
  `isPGroup_two_dihedralGroup_two_pow`, `hasHereditaryNormalCyclicComplement_top_dihedralGroup`,
  `not_isMulCommutative_dihedralGroup_two_pow`, `dihedralGroup_two_pow_remark_witness`.
- **Non-abelian counterexample on $C_4 \times \mathcal{G}$ (Remark 3.4(2))**:
  `remarkProdH`, `natCard_remarkProdH`, `isPGroup_two_remarkProdH`,
  `top_ohm_two_one_remarkSemidirectC4_eq_frattini`, `top_ohm_two_one_remarkProdH_eq_frattini`,
  `remarkProdDiagonalHom`, `remarkProdMaximal`, `index_remarkProdMaximal`,
  `isCoatom_remarkProdMaximal`, `forall_inf_top_xSeries_eq_remarkProdMaximal`,
  `frattini_map_subtype_remarkProdMaximal_eq_frattini`,
  `not_exists_isComplement'_remarkProdMaximal`,
  `exists_coatom_forall_inf_top_xSeries_eq_not_complemented_remarkProdH`.
- **Central subgroups and section decompositions**:
  `isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_le_center`,
  `isPGroup_exists_isLocalComplement_inf_top_xSeries` and
  `isPGroup_exists_isComplement'_subgroupOf_inf_top_xSeries` (Proposition 3.9),
  `normalConjAction`, `normalConjAction_def`, `coe_normalConjAction_apply`,
  `isLocalComplement_semidirectMulEquiv`,
  `isPGroup_xDecomposition_of_normal_of_inf_top_xSeries_eq`.
- **Elementary abelian characterization and $D_8$ limitations**:
  `isPGroup_forall_inf_top_xSeries_eq_iff_inf_frattini_eq_bot_of_isElemAbelian`,
  `isPGroup_inf_top_xSeries_one_ne_of_frattini_le_of_isElemAbelian`,
  `dihedralFourMaxElemA`, `dihedralFourMaxElemB`, `dihedralFourMaxElem_witnesses`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1, `\label{Thm:main}` (lines 237–245) and Section 3 `\begin{proofofmain}`
  (lines 982–1034): `isPGroup_exists_isComplement'_of_inf_top_xSeries_eq_le_exponent`,
  `isPGroup_exists_isComplement'_of_inf_top_xSeries_eq`.
- Section 3, Remark 3.4(1) (lines 1038–1049): `HasHereditaryNormalCyclicComplement`,
  `isPGroup_exists_isComplement'_of_hasHereditaryNormalCyclicComplement`,
  `dihedralGroup_two_pow_remark_witness`.
- Section 3, Remark 3.4(2) (lines 1051–1054): `remarkProdH`, `remarkProdMaximal`,
  `exists_coatom_forall_inf_top_xSeries_eq_not_complemented_remarkProdH`.
- Section 3, `\label{Cor:central}` (lines 1077–1090):
  `isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_le_center`.
- Section 3, Proposition 3.9 (lines 1142–1187):
  `isPGroup_exists_isLocalComplement_inf_top_xSeries`,
  `isPGroup_exists_isComplement'_subgroupOf_inf_top_xSeries`.
- Section 3, `\label{Cor:XDecomposition}` (lines 1189–1221):
  `normalConjAction`, `isLocalComplement_semidirectMulEquiv`,
  `isPGroup_xDecomposition_of_normal_of_inf_top_xSeries_eq`.
- Section 3, concluding remarks (lines 1223–1257):
  `isPGroup_forall_inf_top_xSeries_eq_iff_inf_frattini_eq_bot_of_isElemAbelian`,
  `isPGroup_inf_top_xSeries_one_ne_of_frattini_le_of_isElemAbelian`,
  `dihedralFourMaxElem_witnesses`.
-/

public section

namespace Papers.arxiv_2212_02217

open Subgroup
open scoped IsMulCommutative commutatorElement

/-! ### 1. Main Complementation Theorem for Abelian Subgroups -/

section MainTheorem

/-- **Main $\mathcal{X}$-series complementation theorem (bounded-exponent form)**: if `A` is an
abelian subgroup of a finite `p`-group `G` (`p` prime) satisfying
`A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A` for all `i : ℕ` with
`p ^ i ≤ Monoid.exponent ↥A`, then `A` admits a complement in `G`. -/
theorem isPGroup_exists_isComplement'_of_inf_top_xSeries_eq_le_exponent.{u} {p : ℕ}
    [Fact p.Prime] {G : Type u} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, p ^ i ≤ Monoid.exponent ↥A →
      A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) :
    ∃ H : Subgroup G, A.IsComplement' H := by
  refine isPGroup_exists_isComplement'_of_goodSeries_eq_le_exponent
    (isGoodBackingSeries_topBackingSeries p) hG fun i _ hi ↦ ?_
  simpa only [goodSeries_topBackingSeries] using hA i hi

/-- **Main $\mathcal{X}$-series complementation theorem**: if `A` is an abelian subgroup of a
finite `p`-group `G` (`p` prime) satisfying `A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A` for
all `i : ℕ`, then `A` admits a complement in `G`. -/
theorem isPGroup_exists_isComplement'_of_inf_top_xSeries_eq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) :
    ∃ H : Subgroup G, A.IsComplement' H :=
  isPGroup_exists_isComplement'_of_inf_top_xSeries_eq_le_exponent hG fun i _ ↦ hA i

end MainTheorem

/-! ### 2. Hereditary Normal Cyclic Complement Generalization and Dihedral Groups -/

section HereditaryGeneralization

/-- A subgroup `A ≤ G` satisfies the hereditary normal cyclic complement property if every
nontrivial subgroup `H ≤ A` contains a nontrivial cyclic subgroup `C ≤ H`, normal in `H`, that
admits a local complement in `H`. -/
def HasHereditaryNormalCyclicComplement {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  ∀ H : Subgroup G, H ≤ A → H ≠ ⊥ →
    ∃ C : Subgroup G, C ≤ H ∧ C ≠ ⊥ ∧ (C.subgroupOf H).Normal ∧ IsCyclic ↥C ∧
      ∃ D : Subgroup G, C.IsLocalComplement D H

/-- Definitional unfolding of `HasHereditaryNormalCyclicComplement`. -/
theorem hasHereditaryNormalCyclicComplement_def {G : Type*} [Group G] (A : Subgroup G) :
    HasHereditaryNormalCyclicComplement A =
      (∀ H : Subgroup G, H ≤ A → H ≠ ⊥ →
        ∃ C : Subgroup G, C ≤ H ∧ C ≠ ⊥ ∧ (C.subgroupOf H).Normal ∧ IsCyclic ↥C ∧
          ∃ D : Subgroup G, C.IsLocalComplement D H) := by rfl

/-- `HasHereditaryNormalCyclicComplement` is downward monotone under subgroup inclusion. -/
theorem HasHereditaryNormalCyclicComplement.mono {G : Type*} [Group G] {B A : Subgroup G}
    (hA : HasHereditaryNormalCyclicComplement A) (hBA : B ≤ A) :
    HasHereditaryNormalCyclicComplement B :=
  fun H hHB hHne ↦ hA H (hHB.trans hBA) hHne

/-- Every abelian subgroup of a finite `p`-group (`p` prime) satisfies
`HasHereditaryNormalCyclicComplement`. -/
theorem hasHereditaryNormalCyclicComplement_of_isMulCommutative {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    [IsMulCommutative ↥A] : HasHereditaryNormalCyclicComplement A := by
  intro H hHA hHne
  have hp : p.Prime := Fact.out
  have _ : IsMulCommutative ↥H :=
    ⟨⟨fun x y ↦ Subgroup.inclusion_injective hHA (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have hHp : IsPGroup p ↥H := hG.to_subgroup H
  obtain ⟨r, hr_exp⟩ := isPGroup_iff_exponent_eq_pow.mp hHp
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hr_exp
    refine hHne (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr ?_)
    have h1 : (⟨x, hx⟩ : ↥H) ^ Monoid.exponent ↥H = 1 := Monoid.pow_exponent_eq_one _
    rw [hr_exp, pow_one] at h1
    exact congrArg Subtype.val h1
  have hexp_exists : Monoid.ExponentExists ↥H :=
    ⟨p ^ r, pow_pos hp.pos r, fun x ↦ by rw [← hr_exp]; exact Monoid.pow_exponent_eq_one x⟩
  obtain ⟨c, hc_ord⟩ := Monoid.exists_orderOf_eq_exponent hexp_exists
  let C' : Subgroup ↥H := zpowers c
  have hC'_card : Nat.card ↥C' = p ^ r := by rw [Nat.card_zpowers, hc_ord, hr_exp]
  have hC'_inf : C' ⊓ xSeries p r (⊤ : Subgroup ↥H) = ⊥ := by
    refine le_bot_iff.mp (inf_le_right.trans ?_)
    rw [isPGroup_top_xSeries_eq_top_agemo_of_isMulCommutative hHp r]
    refine agemo_le_iff.mpr fun x _ ↦ mem_bot.mpr ?_
    simpa only [hr_exp] using Monoid.pow_exponent_eq_one x
  obtain ⟨D', hD'⟩ :=
    (isPGroup_exists_isComplement'_iff_inf_top_xSeries_eq_bot_of_isCyclic hHp hC'_card).mpr hC'_inf
  let C : Subgroup G := C'.map H.subtype
  let D : Subgroup G := D'.map H.subtype
  have hCH : C ≤ H := map_subtype_le C'
  have hCne : C ≠ ⊥ := fun hbot ↦ by
    have hcard : Nat.card ↥C = 1 := by rw [hbot, card_bot]
    rw [card_map_of_injective H.subtype_injective, hC'_card] at hcard
    have h1lt : 1 < p ^ r := Nat.one_lt_pow (Nat.ne_of_gt hr_pos) hp.one_lt
    omega
  have _ : IsMulCommutative ↥(C.subgroupOf H) :=
    ⟨⟨fun x y ↦ mul_comm' x y⟩⟩
  have _ : (C.subgroupOf H).Normal := Subgroup.normal_of_isMulCommutative (C.subgroupOf H)
  have hC_cyc : IsCyclic ↥C := isCyclic_of_surjective
    ((C'.equivMapOfInjective H.subtype H.subtype_injective).toMonoidHom)
    (C'.equivMapOfInjective H.subtype H.subtype_injective).surjective
  have hCD : C.IsLocalComplement D H := by
    refine (isLocalComplement_iff_isComplement'_subgroupOf hCH (map_subtype_le D')).mpr ?_
    simpa only [C, D, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective] using hD'
  exact ⟨C, hCH, hCne, inferInstance, hC_cyc, D, hCD⟩

private lemma isPGroup_exists_isComplement'_of_hereditary_aux.{u} {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], IsPGroup p G →
      ∀ (A : Subgroup G), Nat.card ↥A = n → HasHereditaryNormalCyclicComplement A →
      (∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) →
      ∃ H : Subgroup G, A.IsComplement' H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG A hn hher hA
    have hp : p.Prime := Fact.out
    rcases eq_or_ne A ⊥ with rfl | hAne
    · exact ⟨⊤, isComplement'_bot_top⟩
    · obtain ⟨C, hCA, hCne, hCnorm, hCcyc, D, hCD⟩ := hher A le_rfl hAne
      have hAp : IsPGroup p ↥A := hG.to_subgroup A
      have hCp : IsPGroup p ↥C := hG.to_subgroup C
      obtain ⟨r, hr⟩ := hCp.exists_card_eq
      have hD_mem : D ∈ indexPowSet p r A := by
        refine mem_indexPowSet_iff.mpr ⟨hCD.right_le, ?_⟩
        rw [relIndex, hCD.isComplement'_subgroupOf.index_eq_card,
          Nat.card_congr (C.subgroupOfEquivOfLe hCA).toEquiv, hr]
      have hC_inf : C ⊓ xSeries p r (⊤ : Subgroup G) = ⊥ := by
        refine le_bot_iff.mp ?_
        calc C ⊓ xSeries p r (⊤ : Subgroup G)
            = C ⊓ (A ⊓ xSeries p r (⊤ : Subgroup G)) := by
              rw [← inf_assoc, inf_eq_left.mpr hCA]
          _ = C ⊓ xSeries p r A := by rw [hA r]
          _ ≤ C ⊓ D := inf_le_inf_left C (xSeries_le_of_mem_indexPowSet hD_mem)
          _ = ⊥ := hCD.inf_eq_bot
      obtain ⟨H₀, hCH₀⟩ :=
        (isPGroup_exists_isComplement'_iff_inf_top_xSeries_eq_bot_of_isCyclic hG hr).mpr hC_inf
      let B : Subgroup G := A ⊓ H₀
      have hCB : C.IsLocalComplement B A := by
        simpa only [B, inf_comm A H₀] using hCH₀.isLocalComplement_inf hCA
      let B' : Subgroup ↥H₀ := B.subgroupOf H₀
      have hB_map : B'.map H₀.subtype = B := map_subgroupOf_eq_of_le inf_le_right
      have hB_card : Nat.card ↥B' = Nat.card ↥B := by
        rw [← hB_map, card_map_of_injective H₀.subtype_injective]
      have hC_gt : 1 < Nat.card ↥C := by
        by_contra! hle
        have : Subsingleton ↥C := Finite.card_le_one_iff_subsingleton.mp hle
        exact hCne (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr
          (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥C) 1)))
      have hCB_card : Nat.card ↥C * Nat.card ↥B = n := hn ▸ hCB.card_mul_card
      have hlt : Nat.card ↥B' < n := by
        have hB_pos : 0 < Nat.card ↥B := Nat.card_pos
        nlinarith
      have hH₀ : IsPGroup p ↥H₀ := hG.to_subgroup H₀
      have hB'_eq : ∀ i : ℕ, B' ⊓ xSeries p i (⊤ : Subgroup ↥H₀) = xSeries p i B' := by
        intro i
        have hB_inf_H₀ : B ⊓ xSeries p i H₀ = xSeries p i B := by
          refine le_antisymm ?_ (le_inf (xSeries_le_self B)
            (isPGroup_xSeries_mono hH₀ inf_le_right i))
          calc B ⊓ xSeries p i H₀
              ≤ B ⊓ xSeries p i (⊤ : Subgroup G) :=
                inf_le_inf_left B (isPGroup_xSeries_le_top_xSeries hG H₀ i)
            _ = B ⊓ (A ⊓ xSeries p i (⊤ : Subgroup G)) := by
                rw [← inf_assoc, inf_eq_left.mpr (inf_le_left : B ≤ A)]
            _ = B ⊓ xSeries p i A := by rw [hA i]
            _ = xSeries p i B := isPGroup_inf_xSeries_eq_of_isLocalComplement hAp hCB i
        have hmap_eq : (B' ⊓ xSeries p i (⊤ : Subgroup ↥H₀)).map H₀.subtype =
            (xSeries p i B').map H₀.subtype := by
          rw [Subgroup.map_inf _ _ H₀.subtype H₀.subtype_injective, hB_map,
            map_subtype_top_xSeries, hB_inf_H₀, map_xSeries_of_injective _ H₀.subtype_injective,
            hB_map]
        exact Subgroup.map_injective H₀.subtype_injective hmap_eq
      have hher_B' : HasHereditaryNormalCyclicComplement B' := by
        intro K' hK'B' hK'ne
        let K : Subgroup G := K'.map H₀.subtype
        have hKH₀ : K ≤ H₀ := map_subtype_le K'
        have hKB : K ≤ B := by simpa only [K, hB_map] using map_mono (f := H₀.subtype) hK'B'
        have hKne : K ≠ ⊥ := fun hbot ↦
          hK'ne ((map_eq_bot_iff_of_injective _ H₀.subtype_injective).mp hbot)
        obtain ⟨C₁, hC₁K, hC₁ne, hC₁norm, hC₁cyc, D₁, hC₁D₁⟩ := hher K (hKB.trans inf_le_left) hKne
        let C₁' : Subgroup ↥H₀ := C₁.subgroupOf H₀
        let D₁' : Subgroup ↥H₀ := D₁.subgroupOf H₀
        have hC₁_map : C₁'.map H₀.subtype = C₁ := map_subgroupOf_eq_of_le (hC₁K.trans hKH₀)
        have hD₁_map : D₁'.map H₀.subtype = D₁ :=
          map_subgroupOf_eq_of_le (hC₁D₁.right_le.trans hKH₀)
        have hC₁'_le : C₁' ≤ K' := by
          rw [← Subgroup.map_le_map_iff_of_injective H₀.subtype_injective, hC₁_map]
          exact hC₁K
        have hC₁'_ne : C₁' ≠ ⊥ := fun hbot ↦
          hC₁ne (by rw [← hC₁_map, hbot, Subgroup.map_bot])
        have hC₁'_norm : (C₁'.subgroupOf K').Normal := ⟨fun ⟨n, hnK'⟩ hnC ⟨g, hgK'⟩ ↦ by
          have hconj := hC₁norm.conj_mem
            ⟨(n : G), ⟨n, hnK', rfl⟩⟩ (mem_subgroupOf.mp hnC) ⟨(g : G), ⟨g, hgK', rfl⟩⟩
          exact mem_subgroupOf.mpr (mem_subgroupOf.mp hconj)⟩
        have hC₁'_cyc : IsCyclic ↥C₁' :=
          isCyclic_of_injective (C₁.subgroupOfEquivOfLe (hC₁K.trans hKH₀)).toMonoidHom
            (C₁.subgroupOfEquivOfLe (hC₁K.trans hKH₀)).injective
        have hC₁'D₁' : C₁'.IsLocalComplement D₁' K' := by
          refine isLocalComplement_iff.mpr ⟨Subgroup.map_injective H₀.subtype_injective ?_,
            Subgroup.map_injective H₀.subtype_injective ?_⟩
          · rw [Subgroup.map_inf _ _ H₀.subtype H₀.subtype_injective, hC₁_map, hD₁_map,
              Subgroup.map_bot, hC₁D₁.inf_eq_bot]
          · rw [Subgroup.map_sup, hC₁_map, hD₁_map, hC₁D₁.sup_eq]
        exact ⟨C₁', hC₁'_le, hC₁'_ne, hC₁'_norm, hC₁'_cyc, D₁', hC₁'D₁'⟩
      obtain ⟨K', hB'K'⟩ := ih (Nat.card ↥B') hlt ↥H₀ hH₀ B' rfl hher_B' hB'_eq
      let K : Subgroup G := K'.map H₀.subtype
      have hKH₀ : K ≤ H₀ := map_subtype_le K'
      have hAK_inf : A ⊓ K = ⊥ := by
        have hBK : B ⊓ K = ⊥ := by
          rw [← hB_map, ← Subgroup.map_inf _ _ H₀.subtype H₀.subtype_injective,
            disjoint_iff.mp hB'K'.disjoint, Subgroup.map_bot]
        rw [← inf_eq_right.mpr hKH₀, ← inf_assoc, hBK]
      have hAK_card : Nat.card ↥A * Nat.card ↥K = Nat.card G := by
        have hK_card : Nat.card ↥K = Nat.card ↥K' := card_map_of_injective H₀.subtype_injective
        calc Nat.card ↥A * Nat.card ↥K
            = (Nat.card ↥C * Nat.card ↥B) * Nat.card ↥K' := by
              rw [hCB.card_mul_card, hK_card]
          _ = Nat.card ↥C * (Nat.card ↥B' * Nat.card ↥K') := by rw [hB_card, mul_assoc]
          _ = Nat.card ↥C * Nat.card ↥H₀ := by rw [hB'K'.card_mul_card]
          _ = Nat.card G := hCH₀.card_mul_card
      exact ⟨K, isComplement'_iff_card_mul_and_disjoint.mpr ⟨hAK_card, disjoint_iff.mpr hAK_inf⟩⟩

/-- **Generalized $\mathcal{X}$-series complementation theorem**: if `A` is a subgroup of a finite
`p`-group `G` (`p` prime) satisfying `HasHereditaryNormalCyclicComplement A` and
`A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A` for all `i : ℕ`, then `A` admits a complement
in `G`. -/
theorem isPGroup_exists_isComplement'_of_hasHereditaryNormalCyclicComplement {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    (hher : HasHereditaryNormalCyclicComplement A)
    (hA : ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) :
    ∃ H : Subgroup G, A.IsComplement' H :=
  isPGroup_exists_isComplement'_of_hereditary_aux (Nat.card ↥A) G hG A rfl hher hA

/-- For every `k : ℕ`, `DihedralGroup (2 ^ k)` is a finite `2`-group. -/
theorem isPGroup_two_dihedralGroup_two_pow (k : ℕ) : IsPGroup 2 (DihedralGroup (2 ^ k)) :=
  IsPGroup.of_card (n := k + 1) (by rw [DihedralGroup.nat_card, pow_succ'])

/-- Every dihedral group `DihedralGroup m` satisfies `HasHereditaryNormalCyclicComplement` on
`(⊤ : Subgroup (DihedralGroup m))`. -/
theorem hasHereditaryNormalCyclicComplement_top_dihedralGroup (m : ℕ) :
    HasHereditaryNormalCyclicComplement (⊤ : Subgroup (DihedralGroup m)) := by
  intro H _ hHne
  let R : Subgroup (DihedralGroup m) := TauCeti.dihedralRotations m
  by_cases hHR : H ≤ R
  · have hH_cyc : IsCyclic ↥H := Subgroup.isCyclic_of_le hHR
    exact ⟨H, le_rfl, hHne, inferInstance, hH_cyc, ⊥, isLocalComplement_self_left.mpr rfl⟩
  · have hex_sr : ∃ j : ZMod m, DihedralGroup.sr j ∈ H := by
      by_contra! hall
      refine hHR fun x hx ↦ ?_
      cases x with
      | r i => exact TauCeti.r_mem_dihedralRotations i
      | sr j => exact absurd hx (hall j)
    obtain ⟨j, hj⟩ := hex_sr
    by_cases hbot : H ⊓ R = ⊥
    · have hH_eq : H = zpowers (DihedralGroup.sr j) := by
        refine le_antisymm ?_ (zpowers_le.mpr hj)
        intro x hx
        cases x with
        | r i =>
          have hi : DihedralGroup.r i ∈ H ⊓ R := ⟨hx, TauCeti.r_mem_dihedralRotations i⟩
          rw [hbot, mem_bot] at hi
          exact hi ▸ (zpowers (DihedralGroup.sr j)).one_mem
        | sr i =>
          have hprod : DihedralGroup.sr i * (DihedralGroup.sr j)⁻¹ ∈ H ⊓ R := by
            refine ⟨H.mul_mem hx (H.inv_mem hj), ?_⟩
            rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
            exact TauCeti.r_mem_dihedralRotations _
          rw [hbot, mem_bot] at hprod
          have hEq : DihedralGroup.sr i = DihedralGroup.sr j := eq_of_mul_inv_eq_one hprod
          exact hEq ▸ mem_zpowers _
      have hH_cyc : IsCyclic ↥H := hH_eq ▸ inferInstance
      exact ⟨H, le_rfl, hHne, inferInstance, hH_cyc, ⊥, isLocalComplement_self_left.mpr rfl⟩
    · let C : Subgroup (DihedralGroup m) := H ⊓ R
      let D : Subgroup (DihedralGroup m) := zpowers (DihedralGroup.sr j)
      have hC_cyc : IsCyclic ↥C := Subgroup.isCyclic_of_le (inf_le_right : C ≤ R)
      have hC_norm : (C.subgroupOf H).Normal := by
        have heq : C.subgroupOf H = R.subgroupOf H := by
          ext ⟨x, hx⟩; simp [C, mem_subgroupOf]
        rw [heq]
        infer_instance
      have hCD : C.IsLocalComplement D H := by
        refine isLocalComplement_iff.mpr ⟨eq_bot_iff.mpr ?_, le_antisymm
          (sup_le inf_le_left (zpowers_le.mpr hj)) fun x hx ↦ ?_⟩
        · rintro x ⟨⟨_, hxR⟩, hxD⟩
          exact mem_bot.mpr (TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr hxR hxD)
        · cases x with
          | r i => exact mem_sup_left ⟨hx, TauCeti.r_mem_dihedralRotations i⟩
          | sr i =>
            have hprod : DihedralGroup.sr i * DihedralGroup.sr j ∈ C := by
              refine ⟨H.mul_mem hx hj, ?_⟩
              rw [DihedralGroup.sr_mul_sr]
              exact TauCeti.r_mem_dihedralRotations _
            have hmul : DihedralGroup.sr i =
                (DihedralGroup.sr i * DihedralGroup.sr j) * DihedralGroup.sr j := by
              rw [mul_assoc, DihedralGroup.sr_mul_self, mul_one]
            rw [hmul]
            exact mul_mem (mem_sup_left hprod) (mem_sup_right (mem_zpowers _))
      exact ⟨C, inf_le_left, hbot, hC_norm, hC_cyc, D, hCD⟩

/-- For `n ≥ 3`, `DihedralGroup (2 ^ (n - 1))` (of order `2 ^ n`) is non-abelian. -/
theorem not_isMulCommutative_dihedralGroup_two_pow {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsMulCommutative (DihedralGroup (2 ^ (n - 1))) := by
  have h4 : 4 ≤ 2 ^ (n - 1) := by
    have : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact DihedralGroup.not_commutative (by omega) (by omega)

/-- For every `n ≥ 3`, the dihedral `2`-group `DihedralGroup (2 ^ (n - 1))` of order `2 ^ n` is
non-abelian yet satisfies `HasHereditaryNormalCyclicComplement`. -/
theorem dihedralGroup_two_pow_remark_witness {n : ℕ} (hn : 3 ≤ n) :
    IsPGroup 2 (DihedralGroup (2 ^ (n - 1))) ∧
      Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n ∧
      ¬ IsMulCommutative (DihedralGroup (2 ^ (n - 1))) ∧
      HasHereditaryNormalCyclicComplement (⊤ : Subgroup (DihedralGroup (2 ^ (n - 1)))) :=
  ⟨isPGroup_two_dihedralGroup_two_pow (n - 1),
    by rw [DihedralGroup.nat_card, ← pow_succ', Nat.sub_add_cancel (by omega)],
    not_isMulCommutative_dihedralGroup_two_pow hn,
    hasHereditaryNormalCyclicComplement_top_dihedralGroup (2 ^ (n - 1))⟩

end HereditaryGeneralization

/-! ### 3. Non-Abelian Counterexample on $C_4 \times \mathcal{G}$ -/

section RemarkProdHCounterexample

/-- The order-`64` group $\mathcal{H} = C_4 \times \mathcal{G}$ (`C_4 × (C_4 ⋊ C_4)`). -/
abbrev remarkProdH : Type := Multiplicative (ZMod 4) × remarkSemidirectC4

/-- `remarkProdH` has cardinality `64`. -/
theorem natCard_remarkProdH : Nat.card remarkProdH = 64 := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    natCard_remarkSemidirectC4]

/-- `remarkProdH` is a finite `2`-group. -/
theorem isPGroup_two_remarkProdH : IsPGroup 2 remarkProdH :=
  IsPGroup.of_card (n := 6) natCard_remarkProdH

private def remarkSemidirectMod2Hom :
    remarkSemidirectC4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd
    (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) g.left.toAdd,
     ZMod.castHom ⟨2, rfl⟩ (ZMod 2) g.right.toAdd)
  map_one' := rfl
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      map_add]
    congr 1
    rw [remarkSemidirectAction_apply, toAdd_ofAdd, map_mul, map_add, map_one, map_mul,
      show ZMod.castHom ⟨2, rfl⟩ (ZMod 2) (2 : ZMod 4) = 0 from rfl,
      zero_mul, add_zero, one_mul]

private lemma zmod2_prod_sq_eq_one (x : Multiplicative (ZMod 2 × ZMod 2)) : x ^ 2 = 1 := by
  revert x; decide

private lemma remarkSemidirect_sq_eq_one_of_mem_ker {x : remarkSemidirectC4}
    (hx : x ∈ remarkSemidirectMod2Hom.ker) : x ^ 2 = 1 := by
  revert x hx; decide

private lemma remarkSemidirect_mem_ker_of_sq_eq_one {x : remarkSemidirectC4} (hx : x ^ 2 = 1) :
    x ∈ remarkSemidirectMod2Hom.ker := by
  revert x hx; decide

private lemma remarkSemidirect_genA_sq_mem_ker :
    remarkGenA ^ 2 ∈ remarkSemidirectMod2Hom.ker := by decide

private lemma remarkSemidirect_genB_sq_mem_ker :
    remarkGenB ^ 2 ∈ remarkSemidirectMod2Hom.ker := by decide

private lemma remarkSemidirect_ker_cases {x : remarkSemidirectC4}
    (hx : x ∈ remarkSemidirectMod2Hom.ker) :
    x = 1 ∨ x = remarkGenA ^ 2 ∨ x = remarkGenB ^ 2 ∨ x = remarkGenA ^ 2 * remarkGenB ^ 2 := by
  revert x hx; decide

private lemma remarkSemidirect_genA_sq_eq_comm :
    remarkGenA ^ 2 = ⁅remarkGenB, remarkGenA⁆ := by decide

private lemma remarkSemidirect_top_ohm_le_ker :
    (⊤ : Subgroup remarkSemidirectC4).ohm 2 1 ≤ remarkSemidirectMod2Hom.ker :=
  ohm_le_iff.mpr fun _ _ hg ↦ remarkSemidirect_mem_ker_of_sq_eq_one (pow_one 2 ▸ hg)

/-- In `remarkSemidirectC4`, `(⊤).ohm 2 1 = frattini remarkSemidirectC4`. -/
theorem top_ohm_two_one_remarkSemidirectC4_eq_frattini :
    (⊤ : Subgroup remarkSemidirectC4).ohm 2 1 = frattini remarkSemidirectC4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG := isPGroup_two_remarkSemidirectC4
  have hfrat_le_ker : frattini remarkSemidirectC4 ≤ remarkSemidirectMod2Hom.ker := by
    rw [hG.frattini_eq_top_agemo_sup_commutator]
    refine sup_le (agemo_le_iff.mpr fun g _ ↦ ?_) ?_
    · rw [MonoidHom.mem_ker, map_pow, pow_one]
      exact zmod2_prod_sq_eq_one _
    · rw [_root_.commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  have hker_le_ohm : remarkSemidirectMod2Hom.ker ≤ (⊤ : Subgroup remarkSemidirectC4).ohm 2 1 :=
    fun g hg ↦ mem_ohm_of_pow_eq_one (mem_top g)
      ((pow_one 2).symm ▸ remarkSemidirect_sq_eq_one_of_mem_ker hg)
  have hohm_le_ker : (⊤ : Subgroup remarkSemidirectC4).ohm 2 1 ≤ remarkSemidirectMod2Hom.ker :=
    remarkSemidirect_top_ohm_le_ker
  have hker_eq : remarkSemidirectMod2Hom.ker =
      zpowers (remarkGenA ^ 2) ⊔ zpowers (remarkGenB ^ 2) := by
    refine le_antisymm (fun g hg ↦ ?_)
      (sup_le (zpowers_le.mpr remarkSemidirect_genA_sq_mem_ker)
        (zpowers_le.mpr remarkSemidirect_genB_sq_mem_ker))
    rcases remarkSemidirect_ker_cases hg with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact mem_sup_left (mem_zpowers _)
    · exact mem_sup_right (mem_zpowers _)
    · exact mul_mem (mem_sup_left (mem_zpowers _)) (mem_sup_right (mem_zpowers _))
  have ha2_frat : remarkGenA ^ 2 ∈ frattini remarkSemidirectC4 := by
    rw [hG.frattini_eq_top_agemo_sup_commutator, remarkSemidirect_genA_sq_eq_comm,
      _root_.commutator_def]
    exact mem_sup_right (commutator_mem_commutator (mem_top _) (mem_top _))
  have hb2_frat : remarkGenB ^ 2 ∈ frattini remarkSemidirectC4 := by
    have hmem : remarkGenB ^ (2 ^ 1) ∈ (⊤ : Subgroup remarkSemidirectC4).agemo 2 1 :=
      pow_mem_agemo (mem_top remarkGenB)
    rw [pow_one] at hmem
    exact hG.top_agemo_one_le_frattini hmem
  have hker_le_frat : remarkSemidirectMod2Hom.ker ≤ frattini remarkSemidirectC4 := by
    rw [hker_eq]
    exact sup_le (zpowers_le.mpr ha2_frat) (zpowers_le.mpr hb2_frat)
  exact le_antisymm (hohm_le_ker.trans hker_le_frat) (hfrat_le_ker.trans hker_le_ohm)

private lemma zmod4_sq_eq_one_cases {y : Multiplicative (ZMod 4)} (hy : y ^ 2 = 1) :
    y = 1 ∨ y = Multiplicative.ofAdd (2 : ZMod 4) := by
  revert y hy; decide

private lemma zmod4_two_pow_four_eq_one (x : Multiplicative (ZMod 4)) : x ^ 4 = 1 := by
  revert x; decide

/-- In `remarkProdH = C_4 × (C_4 ⋊ C_4)`, `(⊤).ohm 2 1 = frattini remarkProdH`. -/
theorem top_ohm_two_one_remarkProdH_eq_frattini :
    (⊤ : Subgroup remarkProdH).ohm 2 1 = frattini remarkProdH := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC4 : IsPGroup 2 (Multiplicative (ZMod 4)) :=
    IsPGroup.of_card (n := 2)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num)
  have hohm_c4 : (⊤ : Subgroup (Multiplicative (ZMod 4))).ohm 2 1 =
      frattini (Multiplicative (ZMod 4)) := by
    rw [frattini_multiplicative_zmod_four]
    refine le_antisymm (ohm_le_iff.mpr fun x _ hx ↦ ?_)
      (zpowers_le.mpr (mem_top_ohm_iff_pow_eq_one.mpr (by decide)))
    rcases zmod4_sq_eq_one_cases (pow_one 2 ▸ hx) with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  rw [top_ohm_prod, hohm_c4, top_ohm_two_one_remarkSemidirectC4_eq_frattini,
    ← isPGroup_top_xSeries_one_eq_frattini hC4,
    ← isPGroup_top_xSeries_one_eq_frattini isPGroup_two_remarkSemidirectC4,
    ← isPGroup_top_xSeries_prod hC4 isPGroup_two_remarkSemidirectC4 1,
    isPGroup_top_xSeries_one_eq_frattini isPGroup_two_remarkProdH]

/-- Diagonal index-`2` epimorphism `remarkProdH →* Multiplicative (ZMod 2)` sending
`(c, (a, b))` to `c + a (mod 2)`. -/
def remarkProdDiagonalHom : remarkProdH →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd
    (ZMod.castHom ⟨2, rfl⟩ (ZMod 2) p.1.toAdd +
     ZMod.castHom ⟨2, rfl⟩ (ZMod 2) p.2.left.toAdd)
  map_one' := rfl
  map_mul' p q := by
    have hmod := congrArg (fun z ↦ (Multiplicative.toAdd z).1)
      (remarkSemidirectMod2Hom.map_mul p.2 q.2)
    simp only [remarkSemidirectMod2Hom, MonoidHom.coe_mk, toAdd_mul, Prod.fst_add] at hmod
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, map_add]
    rw [show ZMod.castHom ⟨2, rfl⟩ (ZMod 2) (p.2 * q.2).left.toAdd =
        ZMod.castHom ⟨2, rfl⟩ (ZMod 2) p.2.left.toAdd +
          ZMod.castHom ⟨2, rfl⟩ (ZMod 2) q.2.left.toAdd from hmod]
    ring

/-- The diagonal index-`2` maximal subgroup `M = ker remarkProdDiagonalHom ≤ remarkProdH`. -/
def remarkProdMaximal : Subgroup remarkProdH := remarkProdDiagonalHom.ker

/-- `remarkProdMaximal` has index `2` in `remarkProdH`. -/
theorem index_remarkProdMaximal : remarkProdMaximal.index = 2 := by
  have hsurj : Function.Surjective remarkProdDiagonalHom := by
    intro y
    have hy : y = 1 ∨ y = Multiplicative.ofAdd 1 := by revert y; decide
    rcases hy with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨(Multiplicative.ofAdd 1, 1), rfl⟩
  rw [remarkProdMaximal, index_ker, MonoidHom.range_eq_top.mpr hsurj, card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `remarkProdMaximal` is a maximal subgroup (`IsCoatom`) of `remarkProdH`. -/
theorem isCoatom_remarkProdMaximal : IsCoatom remarkProdMaximal :=
  isCoatom_of_index_prime (index_remarkProdMaximal ▸ Nat.prime_two)

private lemma remarkProd_gen1_mem_maximal :
    ((1 : Multiplicative (ZMod 4)), remarkGenB) ∈ remarkProdMaximal := by
  rw [remarkProdMaximal, MonoidHom.mem_ker]; decide

private lemma remarkProd_gen2_mem_maximal :
    (Multiplicative.ofAdd (1 : ZMod 4), remarkGenA) ∈ remarkProdMaximal := by
  rw [remarkProdMaximal, MonoidHom.mem_ker]; decide

private lemma remarkProd_comm_eq :
    ((1 : Multiplicative (ZMod 4)), remarkGenA ^ 2) =
      ⁅((1 : Multiplicative (ZMod 4)), remarkGenB),
        (Multiplicative.ofAdd (1 : ZMod 4), remarkGenA)⁆ := by decide

private lemma remarkProd_gen2_sq_eq :
    (Multiplicative.ofAdd (2 : ZMod 4), remarkGenA ^ 2) =
      (Multiplicative.ofAdd (1 : ZMod 4), remarkGenA) ^ 2 := by decide

private lemma remarkProd_c2_eq :
    (Multiplicative.ofAdd (2 : ZMod 4), (1 : remarkSemidirectC4)) =
      (Multiplicative.ofAdd (2 : ZMod 4), remarkGenA ^ 2) *
        ((1 : Multiplicative (ZMod 4)), remarkGenA ^ 2)⁻¹ := by decide

/-- `remarkProdMaximal` satisfies `M ⊓ xSeries 2 i (⊤ : Subgroup remarkProdH) = xSeries 2 i M`
for all `i : ℕ`. -/
theorem forall_inf_top_xSeries_eq_remarkProdMaximal :
    ∀ i : ℕ, remarkProdMaximal ⊓ xSeries 2 i (⊤ : Subgroup remarkProdH) =
      xSeries 2 i remarkProdMaximal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC4 : IsPGroup 2 (Multiplicative (ZMod 4)) :=
    IsPGroup.of_card (n := 2)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num)
  have hP := isPGroup_two_remarkProdH
  have hX2_c4 : xSeries 2 2 (⊤ : Subgroup (Multiplicative (ZMod 4))) = ⊥ := by
    rw [isPGroup_top_xSeries_eq_top_agemo_of_isMulCommutative hC4 2]
    refine le_bot_iff.mp (agemo_le_iff.mpr fun x _ ↦ mem_bot.mpr ?_)
    exact show x ^ (2 ^ 2) = 1 from zmod4_two_pow_four_eq_one x
  have hX2_top : xSeries 2 2 (⊤ : Subgroup remarkProdH) = ⊥ := by
    rw [isPGroup_top_xSeries_prod hC4 isPGroup_two_remarkSemidirectC4 2, hX2_c4,
      top_xSeries_two_two_remarkSemidirectC4]
    exact le_bot_iff.mp fun p ⟨hp1, hp2⟩ ↦ Prod.ext hp1 hp2
  intro i
  rcases i with _ | _ | k
  · rw [xSeries_zero, xSeries_zero, inf_top_eq]
  · refine le_antisymm ?_ (le_inf (xSeries_le_self _) (isPGroup_xSeries_le_top_xSeries hP _ 1))
    rw [isPGroup_top_xSeries_one_eq_frattini hP, ← top_ohm_two_one_remarkProdH_eq_frattini,
      top_ohm_prod]
    have hM_frat :
        ((frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype) =
          xSeries 2 1 remarkProdMaximal := by
      rw [isPGroup_xSeries_one_eq_frattiniSeries_one (hP.to_subgroup remarkProdMaximal),
        frattiniSeries_one]
    rw [← hM_frat]
    let x₁ : remarkProdH := (1, remarkGenB)
    let x₂ : remarkProdH := (Multiplicative.ofAdd 1, remarkGenA)
    have hx₁ : x₁ ∈ remarkProdMaximal := remarkProd_gen1_mem_maximal
    have hx₂ : x₂ ∈ remarkProdMaximal := remarkProd_gen2_mem_maximal
    have hM_agemo : ∀ x : ↥remarkProdMaximal, x ^ 2 ∈ frattini ↥remarkProdMaximal := fun x ↦
      (hP.to_subgroup remarkProdMaximal).top_agemo_one_le_frattini
        (pow_one x ▸ pow_mem_agemo (p := 2) (k := 1) (mem_top x))
    have hx₁_sq : ((1 : Multiplicative (ZMod 4)), remarkGenB ^ 2) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype := by
      have heq : ((1 : Multiplicative (ZMod 4)), remarkGenB ^ 2) = x₁ ^ 2 :=
        Prod.ext (one_pow 2).symm rfl
      rw [heq, ← SubmonoidClass.coe_pow (⟨x₁, hx₁⟩ : ↥remarkProdMaximal) 2]
      exact mem_map_of_mem _ (hM_agemo ⟨x₁, hx₁⟩)
    have ha2_mem : ((1 : Multiplicative (ZMod 4)), remarkGenA ^ 2) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype := by
      rw [remarkProd_comm_eq]
      have hcomm : ⁅(⟨x₁, hx₁⟩ : ↥remarkProdMaximal), ⟨x₂, hx₂⟩⁆ ∈
          frattini ↥remarkProdMaximal :=
        (hP.to_subgroup remarkProdMaximal).commutator_le_frattini
          (_root_.commutator_def ↥remarkProdMaximal ▸ commutator_mem_commutator (mem_top _)
            (mem_top _))
      exact ⟨_, hcomm, rfl⟩
    have hx₂_sq : (Multiplicative.ofAdd (2 : ZMod 4), remarkGenA ^ 2) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype := by
      rw [remarkProd_gen2_sq_eq, ← SubmonoidClass.coe_pow (⟨x₂, hx₂⟩ : ↥remarkProdMaximal) 2]
      exact mem_map_of_mem _ (hM_agemo ⟨x₂, hx₂⟩)
    have hc2_mem : (Multiplicative.ofAdd (2 : ZMod 4), (1 : remarkSemidirectC4)) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype :=
      remarkProd_c2_eq ▸ Subgroup.mul_mem _ hx₂_sq (Subgroup.inv_mem _ ha2_mem)
    intro ⟨c, g⟩ ⟨_, ⟨hc, hg⟩⟩
    have hc_mem : (c, (1 : remarkSemidirectC4)) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype := by
      have hpow : c ^ 2 = 1 := pow_one 2 ▸ mem_top_ohm_iff_pow_eq_one.mp hc
      rcases zmod4_sq_eq_one_cases hpow with rfl | rfl
      · exact one_mem _
      · exact hc2_mem
    have hg_mem : ((1 : Multiplicative (ZMod 4)), g) ∈
        (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype := by
      rcases remarkSemidirect_ker_cases (remarkSemidirect_top_ohm_le_ker hg) with
          rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ha2_mem
      · exact hx₁_sq
      · exact (show ((1 : Multiplicative (ZMod 4)), remarkGenA ^ 2 * remarkGenB ^ 2) =
          (1, remarkGenA ^ 2) * (1, remarkGenB ^ 2) from Prod.ext (mul_one 1).symm rfl) ▸
            Subgroup.mul_mem _ ha2_mem hx₁_sq
    exact (show (c, g) = (c, (1 : remarkSemidirectC4)) * ((1 : Multiplicative (ZMod 4)), g) from
      Prod.ext (mul_one c).symm (one_mul g).symm) ▸ Subgroup.mul_mem _ hc_mem hg_mem
  · have hbot_top : xSeries 2 (k + 2) (⊤ : Subgroup remarkProdH) = ⊥ :=
      le_bot_iff.mp ((isPGroup_xSeries_antitone (hP.to_subgroup ⊤) (by omega : 2 ≤ k + 2)).trans_eq
        hX2_top)
    have hbot_M : xSeries 2 (k + 2) remarkProdMaximal = ⊥ :=
      le_bot_iff.mp ((isPGroup_xSeries_le_top_xSeries hP remarkProdMaximal (k + 2)).trans_eq
        hbot_top)
    rw [hbot_top, hbot_M, inf_bot_eq]

/-- In `remarkProdH`, `(frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype` equals
`frattini remarkProdH`. -/
theorem frattini_map_subtype_remarkProdMaximal_eq_frattini :
    (frattini ↥remarkProdMaximal).map remarkProdMaximal.subtype = frattini remarkProdH := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP := isPGroup_two_remarkProdH
  have h1 := forall_inf_top_xSeries_eq_remarkProdMaximal 1
  rw [isPGroup_top_xSeries_one_eq_frattini hP,
    isPGroup_xSeries_one_eq_frattiniSeries_one (hP.to_subgroup remarkProdMaximal),
    frattiniSeries_one, inf_eq_right.mpr (frattini_le_coatom isCoatom_remarkProdMaximal)] at h1
  exact h1.symm

/-- `remarkProdMaximal` admits no complement in `remarkProdH`. -/
theorem not_exists_isComplement'_remarkProdMaximal :
    ¬ ∃ K : Subgroup remarkProdH, remarkProdMaximal.IsComplement' K := by
  rintro ⟨K, hMK⟩
  have hK_card : Nat.card ↥K = 2 := hMK.symm.index_eq_card.symm.trans index_remarkProdMaximal
  have hK_ne : K ≠ ⊥ := fun hbot ↦ by rw [hbot, card_bot] at hK_card; omega
  have hK_le : K ≤ (⊤ : Subgroup remarkProdH).ohm 2 1 := fun k hk ↦
    mem_ohm_of_pow_eq_one (mem_top k) <| by
      rw [pow_one, ← hK_card]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨k, hk⟩ : ↥K)))
  have hK_le_M : K ≤ remarkProdMaximal :=
    hK_le.trans (top_ohm_two_one_remarkProdH_eq_frattini.symm ▸
      frattini_le_coatom isCoatom_remarkProdMaximal)
  exact hK_ne (le_bot_iff.mp ((le_inf hK_le_M le_rfl).trans_eq (disjoint_iff.mp hMK.disjoint)))

/-- **Non-abelian sharpness witness on $\mathcal{H} = C_4 \times (C_4 \rtimes C_4)$**: `remarkProdH`
is a finite `2`-group with `(⊤).ohm 2 1 = frattini remarkProdH`, and its maximal subgroup
`remarkProdMaximal` satisfies `M ⊓ xSeries 2 i ⊤ = xSeries 2 i M` for all `i : ℕ`, yet has no
complement in `remarkProdH`. -/
theorem exists_coatom_forall_inf_top_xSeries_eq_not_complemented_remarkProdH :
    IsPGroup 2 remarkProdH ∧ (⊤ : Subgroup remarkProdH).ohm 2 1 = frattini remarkProdH ∧
      ∃ M : Subgroup remarkProdH, IsCoatom M ∧
        (∀ i : ℕ, M ⊓ xSeries 2 i (⊤ : Subgroup remarkProdH) = xSeries 2 i M) ∧
        ¬ ∃ K : Subgroup remarkProdH, M.IsComplement' K :=
  ⟨isPGroup_two_remarkProdH, top_ohm_two_one_remarkProdH_eq_frattini, remarkProdMaximal,
    isCoatom_remarkProdMaximal, forall_inf_top_xSeries_eq_remarkProdMaximal,
    not_exists_isComplement'_remarkProdMaximal⟩

end RemarkProdHCounterexample

/-! ### 4. Central Subgroups and Intersection Complementation -/

section CentralAndIntersection

/-- **Central subgroup complementation criterion**: a central subgroup `A ≤ center G` of a finite
`p`-group `G` (`p` prime) admits a complement in `G` if and only if
`A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A` for all `i : ℕ`. -/
theorem isPGroup_exists_isComplement'_iff_forall_inf_top_xSeries_eq_of_le_center {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    (hA : A ≤ center G) :
    (∃ H : Subgroup G, A.IsComplement' H) ↔
      ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A := by
  have _ : IsMulCommutative ↥A := ⟨⟨fun a b ↦ Subtype.ext ((mem_center_iff.mp (hA a.2) b.1).symm)⟩⟩
  refine ⟨?_, isPGroup_exists_isComplement'_of_inf_top_xSeries_eq hG⟩
  rintro ⟨H, hAH⟩ i
  have hH_norm : H.Normal := ⟨fun h hh g ↦ by
    obtain ⟨⟨a, h'⟩, rfl, -⟩ := hAH.existsUnique g
    have ha : Commute (a : G) ((h' : G) * h * (h' : G)⁻¹) :=
      (mem_center_iff.mp (hA a.2) _).symm
    have heq : ((a : G) * (h' : G)) * h * ((a : G) * (h' : G))⁻¹ =
        (h' : G) * h * (h' : G)⁻¹ := by
      calc ((a : G) * (h' : G)) * h * ((a : G) * (h' : G))⁻¹
          = (a : G) * ((h' : G) * h * (h' : G)⁻¹) * (a : G)⁻¹ := by group
        _ = ((h' : G) * h * (h' : G)⁻¹) * (a : G) * (a : G)⁻¹ := by rw [ha.eq]
        _ = (h' : G) * h * (h' : G)⁻¹ := by group
    exact heq ▸ H.mul_mem (H.mul_mem h'.2 hh) (H.inv_mem h'.2)⟩
  exact isPGroup_inf_top_xSeries_eq_of_exists_normal_isComplement' hG ⟨H, hH_norm, hAH⟩ i

/-- **Section intersection complementation (`subgroupOf` form)**: if `A` is an abelian subgroup
of a finite `p`-group `G` (`p` prime) satisfying
`∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A`, then for every `i : ℕ`,
`(A ⊓ xSeries p i ⊤).subgroupOf (xSeries p i ⊤)` admits a complement in
`↥(xSeries p i (⊤ : Subgroup G))`. -/
theorem isPGroup_exists_isComplement'_subgroupOf_inf_top_xSeries {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) (i : ℕ) :
    ∃ K : Subgroup ↥(xSeries p i (⊤ : Subgroup G)),
      ((A ⊓ xSeries p i (⊤ : Subgroup G)).subgroupOf
        (xSeries p i (⊤ : Subgroup G))).IsComplement' K := by
  let X : Subgroup G := xSeries p i (⊤ : Subgroup G)
  have hX : IsPGroup p ↥X := hG.to_subgroup X
  let Aᵢ : Subgroup ↥X := (A ⊓ X).subgroupOf X
  have hAᵢ_map : Aᵢ.map X.subtype = A ⊓ X := map_subgroupOf_eq_of_le inf_le_right
  have _ : IsMulCommutative ↥Aᵢ := by
    let f' : ↥Aᵢ →* ↥A :=
      { toFun := fun x ↦ ⟨x.1.1, (hAᵢ_map ▸ mem_map_of_mem X.subtype x.2).1⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hf'_inj : Function.Injective f' := fun x y h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥A ↦ z.1) h))
    exact ⟨⟨fun x y ↦ hf'_inj (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  have hAᵢ_eq : ∀ t : ℕ, Aᵢ ⊓ xSeries p t (⊤ : Subgroup ↥X) = xSeries p t Aᵢ := by
    intro t
    have hmap : (Aᵢ ⊓ xSeries p t (⊤ : Subgroup ↥X)).map X.subtype =
        (xSeries p t Aᵢ).map X.subtype := by
      rw [Subgroup.map_inf _ _ X.subtype X.subtype_injective, hAᵢ_map, map_subtype_top_xSeries,
        map_xSeries_of_injective _ X.subtype_injective, hAᵢ_map]
      refine le_antisymm ?_
        (le_inf (le_inf ((xSeries_le_self _).trans inf_le_left)
            ((isPGroup_xSeries_mono hX inf_le_right t).trans (xSeries_le_self X)))
          (isPGroup_xSeries_mono hX inf_le_right t))
      calc (A ⊓ X) ⊓ xSeries p t X
          = A ⊓ xSeries p t X := by
            rw [inf_assoc, inf_eq_right.mpr (xSeries_le_self X)]
        _ ≤ A ⊓ xSeries p (t + i) (⊤ : Subgroup G) :=
            inf_le_inf_left A (isPGroup_top_xSeries_xSeries_le hG t i)
        _ = xSeries p (i + t) A := by rw [add_comm t i, hA (i + t)]
        _ = xSeries p t (xSeries p i A) :=
            (isPGroup_xSeries_xSeries_eq_add_of_isMulCommutative (hG.to_subgroup A) i t).symm
        _ = xSeries p t (A ⊓ X) := by rw [hA i]
    exact Subgroup.map_injective X.subtype_injective hmap
  exact isPGroup_exists_isComplement'_of_inf_top_xSeries_eq hX hAᵢ_eq

/-- **Section intersection complementation (local complement form)**: under the hypotheses of
`isPGroup_exists_isComplement'_subgroupOf_inf_top_xSeries`, `A ⊓ xSeries p i (⊤ : Subgroup G)`
admits a local complement inside `xSeries p i (⊤ : Subgroup G)`. -/
theorem isPGroup_exists_isLocalComplement_inf_top_xSeries {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [IsMulCommutative ↥A]
    (hA : ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) (i : ℕ) :
    ∃ K : Subgroup G,
      (A ⊓ xSeries p i (⊤ : Subgroup G)).IsLocalComplement K (xSeries p i (⊤ : Subgroup G)) := by
  let X : Subgroup G := xSeries p i (⊤ : Subgroup G)
  have hAᵢ_map : ((A ⊓ X).subgroupOf X).map X.subtype = A ⊓ X :=
    map_subgroupOf_eq_of_le inf_le_right
  obtain ⟨K', hK'⟩ := isPGroup_exists_isComplement'_subgroupOf_inf_top_xSeries hG hA i
  refine ⟨K'.map X.subtype, isLocalComplement_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hAᵢ_map, ← Subgroup.map_inf _ _ X.subtype X.subtype_injective,
      disjoint_iff.mp hK'.disjoint, Subgroup.map_bot]
  · rw [← hAᵢ_map, ← Subgroup.map_sup, hK'.sup_eq_top, ← MonoidHom.range_eq_map, X.range_subtype]

end CentralAndIntersection

/-! ### 5. Normal Abelian Semidirect Decomposition of $\mathcal{X}_i(G)$ -/

section XDecomposition

/-- Conjugation action of `H` on a normal subgroup `N ◁ G`. -/
def normalConjAction {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    ↥H →* MulAut ↥N where
  toFun h :=
    { toFun := fun n ↦ ⟨(h : G) * n * (h : G)⁻¹, (inferInstance : N.Normal).conj_mem n.1 n.2 h.1⟩
      invFun := fun n ↦ ⟨(h : G)⁻¹ * n * (h : G),
        by simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem n.1 n.2 (h : G)⁻¹⟩
      left_inv := fun n ↦ Subtype.ext (by group)
      right_inv := fun n ↦ Subtype.ext (by group)
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext n; simp
  map_mul' := fun h₁ h₂ ↦ by ext n; simp [mul_assoc]

/-- Definitional unfolding of `normalConjAction`. -/
theorem normalConjAction_def {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (h : ↥H)
    (n : ↥N) :
    (normalConjAction N H h n : G) = (h : G) * n * (h : G)⁻¹ := by rfl

@[simp]
theorem coe_normalConjAction_apply {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (h : ↥H)
    (n : ↥N) :
    ((normalConjAction N H h n : ↥N) : G) = (h : G) * n * (h : G)⁻¹ := by rfl

/-- Internal semidirect product isomorphism `↥N ⋊[normalConjAction N H] ↥H ≃* ↥L` when `N ◁ G`
and `N.IsLocalComplement H L`. -/
noncomputable def isLocalComplement_semidirectMulEquiv {G : Type*} [Group G] {N H L : Subgroup G}
    [N.Normal] (hLoc : N.IsLocalComplement H L) :
    ↥N ⋊[normalConjAction N H] ↥H ≃* ↥L :=
  let f : ↥N ⋊[normalConjAction N H] ↥H →* ↥L :=
    SemidirectProduct.lift (Subgroup.inclusion hLoc.left_le) (Subgroup.inclusion hLoc.right_le)
      fun h ↦ by ext n; simp
  have hf_eq : (f : ↥N ⋊[normalConjAction N H] ↥H → ↥L) =
      hLoc.equiv.symm ∘ SemidirectProduct.equivProd := by
    ext ⟨n, h⟩
    dsimp only [Function.comp_apply]
    change (f ⟨n, h⟩ : G) = (hLoc.equiv.symm (n, h) : G)
    rw [hLoc.coe_equiv_symm_apply, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
      SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    rfl
  MulEquiv.ofBijective f <| by
    rw [hf_eq]
    exact hLoc.equiv.symm.bijective.comp SemidirectProduct.equivProd.bijective

/-- **Normal abelian $\mathcal{X}$-series semidirect decomposition**: if `A ◁ G` is normal abelian
in a finite `p`-group `G` (`p` prime) with `∀ i, A ⊓ xSeries p i ⊤ = xSeries p i A`, then `A` has
a complement in `G`, every complement `H` satisfies `∀ i, H ⊓ xSeries p i ⊤ = xSeries p i H`, and
for every `i : ℕ`, `xSeries p i ⊤` is the internal semidirect product of `xSeries p i A` and
`xSeries p i H`. -/
theorem isPGroup_xDecomposition_of_normal_of_inf_top_xSeries_eq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G} [A.Normal]
    [IsMulCommutative ↥A] (hA : ∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) :
    (∃ H : Subgroup G, A.IsComplement' H) ∧
      ∀ H : Subgroup G, A.IsComplement' H → ∀ i : ℕ,
        H ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i H ∧
        (xSeries p i A).IsLocalComplement (xSeries p i H) (xSeries p i (⊤ : Subgroup G)) ∧
        ((xSeries p i A).subgroupOf (xSeries p i (⊤ : Subgroup G))).IsComplement'
          ((xSeries p i H).subgroupOf (xSeries p i (⊤ : Subgroup G))) ∧
        Nonempty (↥(xSeries p i A) ⋊[normalConjAction (xSeries p i A) (xSeries p i H)]
          ↥(xSeries p i H) ≃* ↥(xSeries p i (⊤ : Subgroup G))) := by
  refine ⟨isPGroup_exists_isComplement'_of_inf_top_xSeries_eq hG hA, fun H hAH i ↦ ?_⟩
  have hH_eq := isPGroup_inf_top_xSeries_eq_of_isComplement' hG hAH i
  have hLoc := hA i ▸ isPGroup_isLocalComplement_inf_top_xSeries_of_isComplement' hG hAH i
  exact ⟨hH_eq, hLoc, hLoc.isComplement'_subgroupOf, ⟨isLocalComplement_semidirectMulEquiv hLoc⟩⟩

end XDecomposition

/-! ### 6. Elementary Abelian Characterization and $D_8$ Limitations -/

section ConcludingRemarks

/-- **Elementary abelian $\mathcal{X}$-series criterion**: an elementary abelian `p`-subgroup `A` of
a finite `p`-group `G` (`p` prime) satisfies `∀ i, A ⊓ xSeries p i ⊤ = xSeries p i A` if and only
if `A ⊓ frattini G = ⊥`. -/
theorem isPGroup_forall_inf_top_xSeries_eq_iff_inf_frattini_eq_bot_of_isElemAbelian {p : ℕ}
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    (hA : A.IsElemAbelian p) :
    (∀ i : ℕ, A ⊓ xSeries p i (⊤ : Subgroup G) = xSeries p i A) ↔ A ⊓ frattini G = ⊥ := by
  have _ : IsMulCommutative ↥A := hA.isMulCommutative
  have hAp : IsPGroup p ↥A := hG.to_subgroup A
  have hx1_A : xSeries p 1 A = ⊥ := by
    rw [isPGroup_xSeries_eq_agemo_of_isMulCommutative hAp 1]
    exact le_bot_iff.mp (agemo_le_iff.mpr fun a ha ↦
      mem_bot.mpr (by rw [pow_one]; exact hA.pow_eq_one ha))
  refine ⟨fun hall ↦ ?_, fun hbot i ↦ ?_⟩
  · simpa only [isPGroup_top_xSeries_one_eq_frattini hG, hx1_A] using hall 1
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [xSeries_zero, xSeries_zero, inf_top_eq]
    · have hx_le_top : xSeries p i (⊤ : Subgroup G) ≤ frattini G :=
        (isPGroup_xSeries_antitone (hG.to_subgroup ⊤) hi).trans_eq
          (isPGroup_top_xSeries_one_eq_frattini hG)
      have hx_A : xSeries p i A = ⊥ :=
        le_bot_iff.mp ((isPGroup_xSeries_antitone hAp hi).trans_eq hx1_A)
      rw [le_bot_iff.mp ((inf_le_inf_left A hx_le_top).trans_eq hbot), hx_A]

/-- If `A` is an elementary abelian `p`-subgroup of a finite `p`-group `G` (`p` prime) with
`frattini G ≤ A` and `frattini G ≠ ⊥`, then `A ⊓ xSeries p 1 (⊤ : Subgroup G) ≠ xSeries p 1 A`. -/
theorem isPGroup_inf_top_xSeries_one_ne_of_frattini_le_of_isElemAbelian {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {A : Subgroup G}
    (hA : A.IsElemAbelian p) (hΦ : frattini G ≤ A) (hΦne : frattini G ≠ ⊥) :
    A ⊓ xSeries p 1 (⊤ : Subgroup G) ≠ xSeries p 1 A := by
  have _ : IsMulCommutative ↥A := hA.isMulCommutative
  have hx1_A : xSeries p 1 A = ⊥ := by
    rw [isPGroup_xSeries_eq_agemo_of_isMulCommutative (hG.to_subgroup A) 1]
    exact le_bot_iff.mp (agemo_le_iff.mpr fun a ha ↦
      mem_bot.mpr (by rw [pow_one]; exact hA.pow_eq_one ha))
  rw [isPGroup_top_xSeries_one_eq_frattini hG, inf_eq_right.mpr hΦ, hx1_A]
  exact hΦne

/-- First non-cyclic maximal elementary abelian subgroup `{1, r², s, r²s}` of `DihedralGroup 4`. -/
@[expose] def dihedralFourMaxElemA : Subgroup (DihedralGroup 4) where
  carrier := {1, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  inv_mem' {x} hx := by
    rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- Second non-cyclic maximal elementary abelian subgroup `{1, r², sr, r²sr}` of `DihedralGroup 4`.
-/
@[expose] def dihedralFourMaxElemB : Subgroup (DihedralGroup 4) where
  carrier := {1, DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 3}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  inv_mem' {x} hx := by
    rcases hx with rfl | rfl | rfl | rfl <;> decide

@[simp]
theorem mem_dihedralFourMaxElemA_iff {x : DihedralGroup 4} :
    x ∈ dihedralFourMaxElemA ↔
      x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
  rfl

@[simp]
theorem mem_dihedralFourMaxElemB_iff {x : DihedralGroup 4} :
    x ∈ dihedralFourMaxElemB ↔
      x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 1 ∨ x = DihedralGroup.sr 3 := by
  rfl

private lemma dihedralFourMaxElem_props (A : Subgroup (DihedralGroup 4))
    (hcard : Nat.card ↥A = 4) (hsq : ∀ x ∈ A, x ^ 2 = 1) (hr2 : DihedralGroup.r 2 ∈ A) :
    IsCoatom A ∧ ¬ IsCyclic ↥A ∧ A.IsElemAbelian 2 ∧ frattini (DihedralGroup 4) ≤ A ∧
      A ⊓ xSeries 2 1 (⊤ : Subgroup (DihedralGroup 4)) ≠ xSeries 2 1 A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 (DihedralGroup 4) := isPGroup_two_dihedralGroup_two_pow 2
  have hcoat : IsCoatom A := by
    refine isCoatom_of_index_prime ?_
    have hmul := A.card_mul_index
    rw [hcard, DihedralGroup.nat_card] at hmul
    have hidx : A.index = 2 := by omega
    rw [hidx]; exact Nat.prime_two
  have hnot_cyc : ¬ IsCyclic ↥A := by
    intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥A)
    have hpow : g ^ 2 = 1 := Subtype.ext (hsq g.1 g.2)
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    rw [hg, hcard] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have helem : A.IsElemAbelian 2 := by
    refine isElemAbelian_iff.mpr ⟨⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩, hsq⟩
    have hsq3 : ∀ a b : DihedralGroup 4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 → a * b = b * a :=
      fun a b ha hb hab ↦ by
        have hinv (x : DihedralGroup 4) (hx : x ^ 2 = 1) : x = x⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rwa [← sq])
        calc a * b = (a * b)⁻¹ := hinv (a * b) hab
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [← hinv b hb, ← hinv a ha]
    exact hsq3 x.1 y.1 (hsq x.1 x.2) (hsq y.1 y.2) (hsq _ (A.mul_mem x.2 y.2))
  have hΦ : frattini (DihedralGroup 4) ≤ A := by
    rw [frattini_dihedralGroup_four]
    exact zpowers_le.mpr hr2
  have hΦne : frattini (DihedralGroup 4) ≠ ⊥ := fun hbot ↦ by
    have hc := natCard_frattini_dihedralGroup_four
    rw [hbot, card_bot] at hc; omega
  exact ⟨hcoat, hnot_cyc, helem, hΦ,
    isPGroup_inf_top_xSeries_one_ne_of_frattini_le_of_isElemAbelian hG helem hΦ hΦne⟩

private lemma natCard_dihedralFourMaxElemA : Nat.card ↥dihedralFourMaxElemA = 4 := by
  let e : ↥dihedralFourMaxElemA ≃ Fin 4 :=
    { toFun := fun x ↦ match x.1 with
        | DihedralGroup.r i => match i.val with | 0 => 0 | _ => 1
        | DihedralGroup.sr i => match i.val with | 0 => 2 | _ => 3
      invFun := fun
        | 0 => ⟨1, mem_dihedralFourMaxElemA_iff.mpr (Or.inl rfl)⟩
        | 1 => ⟨DihedralGroup.r 2, mem_dihedralFourMaxElemA_iff.mpr (Or.inr (Or.inl rfl))⟩
        | 2 => ⟨DihedralGroup.sr 0,
            mem_dihedralFourMaxElemA_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | 3 => ⟨DihedralGroup.sr 2,
            mem_dihedralFourMaxElemA_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases mem_dihedralFourMaxElemA_iff.mp hx with rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma natCard_dihedralFourMaxElemB : Nat.card ↥dihedralFourMaxElemB = 4 := by
  let e : ↥dihedralFourMaxElemB ≃ Fin 4 :=
    { toFun := fun x ↦ match x.1 with
        | DihedralGroup.r i => match i.val with | 0 => 0 | _ => 1
        | DihedralGroup.sr i => match i.val with | 1 => 2 | _ => 3
      invFun := fun
        | 0 => ⟨1, mem_dihedralFourMaxElemB_iff.mpr (Or.inl rfl)⟩
        | 1 => ⟨DihedralGroup.r 2, mem_dihedralFourMaxElemB_iff.mpr (Or.inr (Or.inl rfl))⟩
        | 2 => ⟨DihedralGroup.sr 1,
            mem_dihedralFourMaxElemB_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | 3 => ⟨DihedralGroup.sr 3,
            mem_dihedralFourMaxElemB_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases mem_dihedralFourMaxElemB_iff.mp hx with rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- **$D_8$ witness**: `dihedralFourMaxElemA` and `dihedralFourMaxElemB` are two distinct
non-cyclic maximal elementary abelian subgroups of `DihedralGroup 4`, each complemented in
`DihedralGroup 4` while failing `A ⊓ xSeries 2 1 (⊤ : Subgroup (DihedralGroup 4)) = xSeries 2 1 A`.
-/
theorem dihedralFourMaxElem_witnesses :
    dihedralFourMaxElemA ≠ dihedralFourMaxElemB ∧
      IsCoatom dihedralFourMaxElemA ∧ ¬ IsCyclic ↥dihedralFourMaxElemA ∧
      dihedralFourMaxElemA.IsElemAbelian 2 ∧
      (∃ H : Subgroup (DihedralGroup 4), dihedralFourMaxElemA.IsComplement' H) ∧
      dihedralFourMaxElemA ⊓ xSeries 2 1 (⊤ : Subgroup (DihedralGroup 4)) ≠
        xSeries 2 1 dihedralFourMaxElemA ∧
      IsCoatom dihedralFourMaxElemB ∧ ¬ IsCyclic ↥dihedralFourMaxElemB ∧
      dihedralFourMaxElemB.IsElemAbelian 2 ∧
      (∃ H : Subgroup (DihedralGroup 4), dihedralFourMaxElemB.IsComplement' H) ∧
      dihedralFourMaxElemB ⊓ xSeries 2 1 (⊤ : Subgroup (DihedralGroup 4)) ≠
        xSeries 2 1 dihedralFourMaxElemB := by
  have hne : dihedralFourMaxElemA ≠ dihedralFourMaxElemB := fun heq ↦ by
    have hmem : DihedralGroup.sr 0 ∈ dihedralFourMaxElemB :=
      heq ▸ mem_dihedralFourMaxElemA_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    rw [mem_dihedralFourMaxElemB_iff] at hmem
    revert hmem; decide
  have hsqA : ∀ x ∈ dihedralFourMaxElemA, x ^ 2 = 1 := by
    rintro x hx; rcases mem_dihedralFourMaxElemA_iff.mp hx with rfl | rfl | rfl | rfl <;> decide
  have hsqB : ∀ x ∈ dihedralFourMaxElemB, x ^ 2 = 1 := by
    rintro x hx; rcases mem_dihedralFourMaxElemB_iff.mp hx with rfl | rfl | rfl | rfl <;> decide
  have hr2A : DihedralGroup.r 2 ∈ dihedralFourMaxElemA :=
    mem_dihedralFourMaxElemA_iff.mpr (Or.inr (Or.inl rfl))
  have hr2B : DihedralGroup.r 2 ∈ dihedralFourMaxElemB :=
    mem_dihedralFourMaxElemB_iff.mpr (Or.inr (Or.inl rfl))
  obtain ⟨hcoatA, hncA, helA, _, hneA⟩ :=
    dihedralFourMaxElem_props dihedralFourMaxElemA natCard_dihedralFourMaxElemA hsqA hr2A
  obtain ⟨hcoatB, hncB, helB, _, hneB⟩ :=
    dihedralFourMaxElem_props dihedralFourMaxElemB natCard_dihedralFourMaxElemB hsqB hr2B
  have hcompA : ∃ H : Subgroup (DihedralGroup 4), dihedralFourMaxElemA.IsComplement' H := by
    refine ⟨zpowers (DihedralGroup.sr 1), isComplement'_iff_card_mul_and_disjoint.mpr ⟨?_, ?_⟩⟩
    · rw [natCard_dihedralFourMaxElemA, Nat.card_zpowers, DihedralGroup.orderOf_sr,
        DihedralGroup.nat_card]
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxA, hxS⟩
      rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hxS with rfl | rfl
      · exact one_mem ⊥
      · rcases mem_dihedralFourMaxElemA_iff.mp hxA with h | h | h | h <;> exact absurd h (by decide)
  have hcompB : ∃ H : Subgroup (DihedralGroup 4), dihedralFourMaxElemB.IsComplement' H := by
    refine ⟨zpowers (DihedralGroup.sr 0), isComplement'_iff_card_mul_and_disjoint.mpr ⟨?_, ?_⟩⟩
    · rw [natCard_dihedralFourMaxElemB, Nat.card_zpowers, DihedralGroup.orderOf_sr,
        DihedralGroup.nat_card]
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxB, hxS⟩
      rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hxS with rfl | rfl
      · exact one_mem ⊥
      · rcases mem_dihedralFourMaxElemB_iff.mp hxB with h | h | h | h <;> exact absurd h (by decide)
  exact ⟨hne, hcoatA, hncA, helA, hcompA, hneA, hcoatB, hncB, helB, hcompB, hneB⟩

end ConcludingRemarks

end Papers.arxiv_2212_02217

end
