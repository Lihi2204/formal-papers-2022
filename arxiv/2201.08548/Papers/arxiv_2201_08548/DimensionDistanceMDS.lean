module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankan Shaw, Sanjit Bhowmick, Satya Bagchi,
   "Classification and count of binary linear complementary dual group codes", arXiv:2201.08548
   (v1), https://arxiv.org/abs/2201.08548. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08548.Basic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index

/-!
# Dimension, Minimum Distance, MDS Criteria, and Concrete Examples

This module formalizes Sections 5, 6, and 7 of Ankan Shaw, Sanjit Bhowmick, and Satya Bagchi,
*Classification and count of binary linear complementary dual group codes* (`arXiv:2201.08548v1`),
under standard Lean axioms.

## Main declarations

* `finrank_rightIdealGen_of_subgroup` and `hammingMinDist_rightIdealGen_of_subgroup` (Section 5,
  Theorem 5.1): when the support of the generating idempotent `e` is a subgroup `H ≤ G`, the
  binary LCD group code `rightIdealGen e` has dimension `H.index` and minimum Hamming distance
  `e.coeff.support.card`.
* `finrank_rightIdealGen_of_insert_one_subgroup` and
  `hammingMinDist_rightIdealGen_of_insert_one_subgroup` (Section 5, Theorem 5.2): when `1` is not in
  the support of `e` and inserting `1` produces a subgroup `H ≤ G`, `rightIdealGen e` has
  dimension `Fintype.card G - H.index` and (when nonzero) minimum Hamming distance `2`.
* `isCoatom_iff_isMDS_of_insert_one_subgroup` (Section 6, Theorem 6.1): under the adjoined-identity
  subgroup hypothesis, `rightIdealGen e` is maximal among proper right ideals if and only if its
  coordinate image is Maximum Distance Separable (`TauCeti.IsMDS`).
* `not_isMDS_of_even_card_insert_one_subgroup`, `not_isMDS_of_even_card_subgroup_of_ne_top`, and
  `counterexample_theorem_6_2_mod_two` (Section 6, Theorem 6.2 and sharp repair): non-existence of
  proper MDS binary LCD group codes in even-order groups under the two subgroup hypotheses,
  together with the trivial full-algebra `[2, 2, 1]` counterexample for `G = Multiplicative
  (ZMod 2)` and `H = ⊥`.
* `example_zmod_nine`, `example_perm_three_subgroup`, and `example_perm_three_non_mds` (Section 7,
  Examples 1–3): explicit constructions in `Multiplicative (ZMod 9)` and `Equiv.Perm (Fin 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2201_08548

/-! ### Auxiliary lemmas on indicators, right cosets, and augmentation ideals -/

private theorem finsupp_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx => simp [Finset.sum_insert hx]

section IndicatorDecidable

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private theorem isIdempotentElem_indicator_iff (S : Finset G) :
    IsIdempotentElem (indicator S) ↔
      ∀ g : G,
        (∑ h : G, (if h ∈ S then (1 : ZMod 2) else 0) * (if h⁻¹ * g ∈ S then 1 else 0)) =
          if g ∈ S then 1 else 0 := by
  change indicator S * indicator S = indicator S ↔ _
  rw [MonoidAlgebra.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [coeff_mul_eq_sum]
  simp only [coeff_indicator]

end IndicatorDecidable

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

section RightCosetRep

variable {G : Type*} [Group G]

/-- A fixed representative `rep q` of the right coset corresponding to `q : G ⧸ H` via `g ↦ g⁻¹`,
satisfying `QuotientGroup.mk (rep q)⁻¹ = q`. -/
private noncomputable def rightCosetRep (H : Subgroup G) (q : G ⧸ H) : G :=
  (Quotient.out q)⁻¹

private theorem mk_inv_rightCosetRep (H : Subgroup G) (q : G ⧸ H) :
    QuotientGroup.mk (rightCosetRep H q)⁻¹ = q := by
  simp [rightCosetRep]

private theorem mul_inv_rightCosetRep_mem_iff (H : Subgroup G) (q : G ⧸ H) (x : G) :
    x * (rightCosetRep H q)⁻¹ ∈ H ↔ QuotientGroup.mk x⁻¹ = q := by
  have h1 : x * (rightCosetRep H q)⁻¹ = (x⁻¹)⁻¹ * (rightCosetRep H q)⁻¹ := by simp
  rw [h1, ← QuotientGroup.eq, mk_inv_rightCosetRep]

end RightCosetRep

section RightCosetBasis

variable {G : Type*} [Group G] [Fintype G]

/-- The group-algebra indicator of the right coset corresponding to `q : G ⧸ H`. -/
private noncomputable def rightCosetInd (H : Subgroup G) [DecidablePred (· ∈ H)] (q : G ⧸ H) :
    MonoidAlgebra (ZMod 2) G :=
  indicator (Finset.univ.filter (· ∈ H)) * MonoidAlgebra.single (rightCosetRep H q) 1

private theorem coeff_rightCosetInd (H : Subgroup G) [DecidablePred (· ∈ H)] (q : G ⧸ H) (x : G) :
    (rightCosetInd H q).coeff x = if QuotientGroup.mk x⁻¹ = q then 1 else 0 := by
  classical
  rw [rightCosetInd, coeff_mul_eq_sum, Finset.sum_eq_single (x * (rightCosetRep H q)⁻¹)]
  · simp [coeff_indicator, mul_inv_rightCosetRep_mem_iff]
  · intro h _ hne
    have hneq : h⁻¹ * x ≠ rightCosetRep H q := by
      intro heq
      apply hne
      calc
        h = (h⁻¹)⁻¹ := (inv_inv h).symm
        _ = (rightCosetRep H q * x⁻¹)⁻¹ := by
          congr 1
          exact eq_mul_inv_of_mul_eq heq
        _ = x * (rightCosetRep H q)⁻¹ := by rw [mul_inv_rev, inv_inv]
    simp [MonoidAlgebra.coeff_single, hneq]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem mem_support_rightCosetInd_iff (H : Subgroup G) [DecidablePred (· ∈ H)]
    (q : G ⧸ H) (x : G) :
    x ∈ (rightCosetInd H q).coeff.support ↔ QuotientGroup.mk x⁻¹ = q := by
  classical
  rw [Finsupp.mem_support_iff, coeff_rightCosetInd]
  split_ifs with h <;> simp [h]

private theorem rightCosetInd_ne_zero (H : Subgroup G) [DecidablePred (· ∈ H)] (q : G ⧸ H) :
    rightCosetInd H q ≠ 0 := by
  intro h0
  have hmem : rightCosetRep H q ∈ (rightCosetInd H q).coeff.support :=
    (mem_support_rightCosetInd_iff H q (rightCosetRep H q)).mpr (mk_inv_rightCosetRep H q)
  rw [h0, MonoidAlgebra.coeff_zero] at hmem
  simp at hmem

private theorem rightCosetInd_mem_rightIdealGen (H : Subgroup G) [DecidablePred (· ∈ H)]
    (q : G ⧸ H) :
    rightCosetInd H q ∈ rightIdealGen (indicator (Finset.univ.filter (· ∈ H))) :=
  ⟨MonoidAlgebra.single (rightCosetRep H q) 1, rfl⟩

private theorem subgroup_indicator_mul_single_eq_rightCosetInd
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) :
    indicator (Finset.univ.filter (· ∈ H)) * MonoidAlgebra.single g 1 =
      rightCosetInd H (QuotientGroup.mk g⁻¹) := by
  classical
  ext x
  rw [coeff_rightCosetInd, coeff_mul_eq_sum, Finset.sum_eq_single (x * g⁻¹)]
  · have hiff : x * g⁻¹ ∈ H ↔ (QuotientGroup.mk x⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
      have h1 : x * g⁻¹ = (x⁻¹)⁻¹ * g⁻¹ := by simp
      rw [h1, ← QuotientGroup.eq]
    simp [coeff_indicator, hiff]
  · intro h _ hne
    have hneq : h⁻¹ * x ≠ g := by
      intro heq
      apply hne
      calc
        h = (h⁻¹)⁻¹ := (inv_inv h).symm
        _ = (g * x⁻¹)⁻¹ := by
          congr 1
          exact eq_mul_inv_of_mul_eq heq
        _ = x * g⁻¹ := by rw [mul_inv_rev, inv_inv]
    simp [MonoidAlgebra.coeff_single, hneq]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem card_support_rightCosetInd (H : Subgroup G) [DecidablePred (· ∈ H)] (q : G ⧸ H) :
    (rightCosetInd H q).coeff.support.card = Fintype.card H := by
  refine Finset.card_bij (fun x hx ↦ (⟨x * (rightCosetRep H q)⁻¹,
      (mul_inv_rightCosetRep_mem_iff H q x).mpr ((mem_support_rightCosetInd_iff H q x).mp hx)⟩ : H))
    ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h12
    have hval : x₁ * (rightCosetRep H q)⁻¹ = x₂ * (rightCosetRep H q)⁻¹ :=
      congrArg Subtype.val h12
    exact mul_right_cancel hval
  · rintro ⟨h, hh⟩ _
    refine ⟨h * rightCosetRep H q, ?_, ?_⟩
    · rw [mem_support_rightCosetInd_iff, ← mul_inv_rightCosetRep_mem_iff, mul_assoc,
        mul_inv_cancel, mul_one]
      exact hh
    · ext
      simp [mul_assoc]

private theorem linearIndependent_rightCosetInd (H : Subgroup G) [DecidablePred (· ∈ H)] :
    LinearIndependent (ZMod 2) (rightCosetInd H) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum q
  have h0 := congr_arg (fun a : MonoidAlgebra (ZMod 2) G ↦ a.coeff (rightCosetRep H q)) hsum
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, finsupp_sum_apply,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  have hsingle :
      (∑ q' : G ⧸ H, c q' * (rightCosetInd H q').coeff (rightCosetRep H q)) =
        c q * (rightCosetInd H q).coeff (rightCosetRep H q) := by
    refine Finset.sum_eq_single q (fun q' _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ q) hnot)
    have hnot_mem : rightCosetRep H q ∉ (rightCosetInd H q').coeff.support := by
      rw [mem_support_rightCosetInd_iff, mk_inv_rightCosetRep]
      exact Ne.symm hne
    rw [Finsupp.notMem_support_iff.mp hnot_mem, mul_zero]
  simpa [coeff_rightCosetInd, mk_inv_rightCosetRep] using h0

private theorem span_rightCosetInd (H : Subgroup G) [DecidablePred (· ∈ H)] :
    Submodule.span (ZMod 2) (Set.range (rightCosetInd H)) =
      rightIdealGen (indicator (Finset.univ.filter (· ∈ H))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact rightCosetInd_mem_rightIdealGen H q
  · rintro _ ⟨r, rfl⟩
    dsimp
    have hr_eq : r = ∑ g ∈ r.coeff.support, MonoidAlgebra.single g 1 :=
      (indicator_support_coeff r).symm
    rw [hr_eq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [subgroup_indicator_mul_single_eq_rightCosetInd]
    exact Submodule.subset_span ⟨QuotientGroup.mk g⁻¹, rfl⟩

private noncomputable def rightCosetBasis (H : Subgroup G) [DecidablePred (· ∈ H)] :
    Module.Basis (G ⧸ H) (ZMod 2) (rightIdealGen (indicator (Finset.univ.filter (· ∈ H)))) :=
  Module.Basis.mk
    (v := fun q ↦ (⟨rightCosetInd H q, rightCosetInd_mem_rightIdealGen H q⟩ :
      rightIdealGen (indicator (Finset.univ.filter (· ∈ H)))))
    ((linearIndependent_rightCosetInd H).of_comp
      (rightIdealGen (indicator (Finset.univ.filter (· ∈ H)))).subtype)
    (by
      intro ⟨x, hx⟩ _
      rw [Submodule.mem_span_range_iff_exists_fun]
      have hx_span : x ∈ Submodule.span (ZMod 2) (Set.range (rightCosetInd H)) := by
        rw [span_rightCosetInd]
        exact hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
      obtain ⟨c, hc⟩ := hx_span
      refine ⟨c, Subtype.ext ?_⟩
      simpa using hc)

private theorem sum_rightCosetInd_eq_indicator_univ (H : Subgroup G) [DecidablePred (· ∈ H)] :
    ∑ q : G ⧸ H, rightCosetInd H q = indicator (Finset.univ : Finset G) := by
  classical
  ext x
  rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp only [coeff_rightCosetInd, coeff_indicator, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (QuotientGroup.mk x⁻¹)]
  · simp
  · intro q _ hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem eq_one_sub_subgroup_indicator_of_insert_one
    {e : MonoidAlgebra (ZMod 2) G} (h1 : (1 : G) ∉ e.coeff.support)
    {H : Subgroup G} [DecidablePred (· ∈ H)]
    (hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1}) :
    e = 1 - indicator (Finset.univ.filter (· ∈ H)) := by
  classical
  ext g
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, coeff_indicator]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hg1 : g = 1
  · subst hg1
    have h0 : e.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
    simp [h0, H.one_mem]
  · have hgH : g ∈ H ↔ g ∈ e.coeff.support := by
      have hmem : g ∈ (H : Set G) ↔ g ∈ (e.coeff.support : Set G) ∪ {1} := by rw [hH]
      simpa [hg1] using hmem
    have hne1 : (1 : G) ≠ g := Ne.symm hg1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, zero_sub]
    by_cases hgs : g ∈ e.coeff.support
    · have hc1 : e.coeff g = 1 := by
        have hne0 : e.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hgs
        rcases zmod2_cases (e.coeff g) with h' | h'
        · exact absurd h' hne0
        · exact h'
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hgH.mpr hgs) hnot, hc1]
      decide
    · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd (hgH.mp hmem) hgs, neg_zero,
        Finsupp.notMem_support_iff.mp hgs]

private theorem isSelfAdjoint_subgroup_indicator (H : Subgroup G) [DecidablePred (· ∈ H)] :
    IsSelfAdjoint (indicator (Finset.univ.filter (· ∈ H))) := by
  classical
  rw [isSelfAdjoint_indicator_iff]
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact H.inv_mem hg

end RightCosetBasis

private theorem isIdempotentElem_one_sub_iff {G : Type*} [Group G]
    (e : MonoidAlgebra (ZMod 2) G) :
    IsIdempotentElem (1 - e) ↔ IsIdempotentElem e := by
  change (1 - e) * (1 - e) = 1 - e ↔ e * e = e
  have hmul : (1 - e) * (1 - e) = 1 - e - e + e * e := by
    calc
      (1 - e) * (1 - e) = 1 * (1 - e) - e * (1 - e) := sub_mul 1 e (1 - e)
      _ = (1 - e) - (e * 1 - e * e) := by rw [one_mul, mul_sub]
      _ = 1 - e - e + e * e := by rw [mul_one, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [hmul, MonoidAlgebra.ext_iff, MonoidAlgebra.ext_iff, Finsupp.ext_iff, Finsupp.ext_iff]
  refine forall_congr' fun g ↦ ?_
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply]
  generalize (1 : MonoidAlgebra (ZMod 2) G).coeff g = a
  generalize e.coeff g = b
  generalize (e * e).coeff g = c
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    decide

section AugIdeal

variable {G : Type*} [Group G] [Fintype G]

/-- The augmentation right ideal `{a : MonoidAlgebra (ZMod 2) G | ∑ g : G, a.coeff g = 0}`. -/
private def augIdeal : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) where
  carrier := {a | ∑ g : G, a.coeff g = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

private theorem isGroupCode_augIdeal :
    IsGroupCode (augIdeal : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G)) := by
  intro a ha r
  change ∑ g : G, (a * r).coeff g = 0
  change ∑ g : G, a.coeff g = 0 at ha
  simp_rw [coeff_mul_eq_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ h : G,
      (∑ g : G, a.coeff h * r.coeff (h⁻¹ * g)) = a.coeff h * ∑ k : G, r.coeff k := by
    intro h
    rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    refine congrArg (a.coeff h * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp
  simp_rw [hinner, ← Finset.sum_mul, ha, zero_mul]

end AugIdeal

/-! ### Dimension and minimum distance of binary LCD group codes (Section 5) -/

section Section5

variable {G : Type*} [Group G] [Fintype G]

/-- When the support of `e` is a subgroup `H ≤ G`, the principal right ideal `rightIdealGen e`
has `ZMod 2`-dimension equal to the index `H.index`. -/
theorem finrank_rightIdealGen_of_subgroup (H : Subgroup G) [DecidablePred (· ∈ H)]
    {e : MonoidAlgebra (ZMod 2) G}
    (he : e = indicator (Finset.univ.filter (· ∈ H))) :
    Module.finrank (ZMod 2) (rightIdealGen e) = H.index := by
  subst he
  rw [Module.finrank_eq_card_basis (rightCosetBasis H), Fintype.card_eq_nat_card]
  rfl

/-- When the support of `e` is a subgroup `H ≤ G`, the coordinate image of `rightIdealGen e` has
minimum Hamming distance equal to `e.coeff.support.card`. -/
theorem hammingMinDist_rightIdealGen_of_subgroup (H : Subgroup G) [DecidablePred (· ∈ H)]
    {e : MonoidAlgebra (ZMod 2) G}
    (he : e = indicator (Finset.univ.filter (· ∈ H)))
    (σ : Fin (Fintype.card G) ≃ G) :
    Set.hammingMinDist
        (((rightIdealGen e).map (coordEquiv σ).toLinearMap :
          Set (Fin (Fintype.card G) → ZMod 2))) = e.coeff.support.card := by
  subst he
  let eH := indicator (Finset.univ.filter (· ∈ H))
  let C : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G)) :=
    (rightIdealGen eH).map (coordEquiv σ).toLinearMap
  have he_ne : eH ≠ 0 := by
    classical
    intro h0
    have h1 := congr_arg (fun a : MonoidAlgebra (ZMod 2) G ↦ a.coeff 1) h0
    simp [eH, coeff_indicator, H.one_mem] at h1
  have hv_mem : coordEquiv σ eH ∈ C := ⟨eH, self_mem_rightIdealGen eH, rfl⟩
  have hv_ne : coordEquiv σ eH ≠ 0 :=
    fun h ↦ he_ne ((coordEquiv σ).injective (h.trans (map_zero _).symm))
  have hcard_eH : eH.coeff.support.card = Fintype.card H := by
    simp only [eH, support_coeff_indicator, Fintype.card_subtype]
  have hupper :
      Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) ≤ eH.coeff.support.card := by
    calc
      Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2))
          ≤ hammingNorm (coordEquiv σ eH) :=
        Set.hammingMinDist_le_hammingNorm C.zero_mem hv_mem hv_ne
      _ = eH.coeff.support.card := hammingNorm_coordEquiv σ eH
  have hlower :
      eH.coeff.support.card ≤ Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) := by
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hv_mem
      exact hv_ne hv_mem
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_add]
    rintro v ⟨y, hy, rfl⟩ hv0
    have hy0 : y ≠ 0 := fun h ↦ hv0 (by simp [h])
    have hcoeff_ne : y.coeff ≠ 0 := fun h0 ↦ hy0 (MonoidAlgebra.ext (by simpa using h0))
    change eH.coeff.support.card ≤ hammingNorm (coordEquiv σ y)
    rw [hammingNorm_coordEquiv, hcard_eH]
    obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.mpr hcoeff_ne
    let q₀ : G ⧸ H := QuotientGroup.mk g₀⁻¹
    have hsub : (rightCosetInd H q₀).coeff.support ⊆ y.coeff.support := by
      intro x hx
      rw [mem_support_rightCosetInd_iff] at hx
      let y' : rightIdealGen eH := ⟨y, hy⟩
      have hy_repr : y = ∑ q : G ⧸ H, (rightCosetBasis H).repr y' q • rightCosetInd H q := by
        have hb := (rightCosetBasis H).sum_repr y'
        have hval := congrArg Subtype.val hb
        simpa [rightCosetBasis, Module.Basis.mk_apply] using hval.symm
      have hc_eq : ∀ z : G, y.coeff z = (rightCosetBasis H).repr y' (QuotientGroup.mk z⁻¹) := by
        intro z
        rw [hy_repr, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
        rw [Finset.sum_eq_single (QuotientGroup.mk z⁻¹)]
        · simp [coeff_rightCosetInd]
        · intro q _ hne
          simp [coeff_rightCosetInd, hne.symm]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [Finsupp.mem_support_iff, hc_eq x, hx]
      have hg₀_coeff : (rightCosetBasis H).repr y' q₀ ≠ 0 := by
        rw [← hc_eq g₀]
        exact Finsupp.mem_support_iff.mp hg₀
      exact hg₀_coeff
    rw [← card_support_rightCosetInd H q₀]
    exact Finset.card_le_card hsub
  exact le_antisymm hupper hlower

/-- When `e` is an idempotent with `1 ∉ e.coeff.support` and `e.coeff.support ∪ {1}` is a
subgroup `H ≤ G`, the `ZMod 2`-dimension of `rightIdealGen e` is `Fintype.card G - H.index`. -/
theorem finrank_rightIdealGen_of_insert_one_subgroup
    {e : MonoidAlgebra (ZMod 2) G} (hidem : IsIdempotentElem e)
    (h1 : (1 : G) ∉ e.coeff.support)
    {H : Subgroup G} (hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1}) :
    Module.finrank (ZMod 2) (rightIdealGen e) = Fintype.card G - H.index := by
  classical
  let eH := indicator (Finset.univ.filter (· ∈ H))
  have he_eq : e = 1 - eH := eq_one_sub_subgroup_indicator_of_insert_one h1 hH
  have hadj_eH : IsSelfAdjoint eH := isSelfAdjoint_subgroup_indicator H
  have hadj_e : IsSelfAdjoint e := by
    rw [he_eq, isSelfAdjoint_iff, adjoint_sub, adjoint_one, hadj_eH]
  have hdual : groupDual (rightIdealGen e) = rightIdealGen eH := by
    rw [groupDual_rightIdealGen_eq hidem hadj_e, he_eq, sub_sub_cancel]
  have hfin_dual : Module.finrank (ZMod 2) (groupDual (rightIdealGen e)) = H.index := by
    rw [hdual]
    exact finrank_rightIdealGen_of_subgroup H rfl
  have hsum := finrank_add_finrank_groupDual (rightIdealGen e)
  omega

/-- When `e` is a nonzero idempotent with `1 ∉ e.coeff.support` and `e.coeff.support ∪ {1}` is a
subgroup `H ≤ G`, the coordinate image of `rightIdealGen e` has minimum Hamming distance `2`. -/
theorem hammingMinDist_rightIdealGen_of_insert_one_subgroup
    {e : MonoidAlgebra (ZMod 2) G} (hidem : IsIdempotentElem e)
    (h1 : (1 : G) ∉ e.coeff.support)
    {H : Subgroup G} (hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1})
    (hne : rightIdealGen e ≠ ⊥) (σ : Fin (Fintype.card G) ≃ G) :
    Set.hammingMinDist
        (((rightIdealGen e).map (coordEquiv σ).toLinearMap :
          Set (Fin (Fintype.card G) → ZMod 2))) = 2 := by
  classical
  let eH := indicator (Finset.univ.filter (· ∈ H))
  have he_eq : e = 1 - eH := eq_one_sub_subgroup_indicator_of_insert_one h1 hH
  let C : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G)) :=
    (rightIdealGen e).map (coordEquiv σ).toLinearMap
  have he_ne : e ≠ 0 := by
    intro h0
    apply hne
    rw [eq_bot_iff]
    rintro _ ⟨r, rfl⟩
    simp [h0]
  have hcoeff_ne : e.coeff ≠ 0 := by
    intro h0
    apply he_ne
    ext g
    exact DFunLike.congr_fun h0 g
  obtain ⟨h, hh_supp⟩ := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  have hh_ne1 : h ≠ 1 := fun h1' ↦ h1 (h1' ▸ hh_supp)
  have hh_memH : h ∈ H := by
    have hmem : h ∈ (H : Set G) := by
      rw [hH]
      exact Or.inl hh_supp
    exact hmem
  let x : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single (1 : G) 1 + MonoidAlgebra.single h 1
  have hx_mem : x ∈ rightIdealGen e := by
    refine ⟨x, ?_⟩
    have heH_mul : eH * x = 0 := by
      dsimp only [x, eH]
      rw [mul_add, subgroup_indicator_mul_single_eq_rightCosetInd H,
        subgroup_indicator_mul_single_eq_rightCosetInd H]
      have hq : QuotientGroup.mk h⁻¹ = (QuotientGroup.mk (1 : G)⁻¹ : G ⧸ H) := by
        rw [inv_one, QuotientGroup.eq]
        simpa using H.inv_mem hh_memH
      rw [hq]
      ext g
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
      exact CharTwo.add_self_eq_zero _
    calc
      e * x = (1 - eH) * x := by rw [he_eq]
      _ = x - eH * x := by rw [sub_mul, one_mul]
      _ = x := by rw [heH_mul, sub_zero]
  have hx_ne : x ≠ 0 := by
    intro h0
    have hc := congr_arg (fun a : MonoidAlgebra (ZMod 2) G ↦ a.coeff 1) h0
    simp [x, MonoidAlgebra.coeff_single, hh_ne1] at hc
  have hx_card : x.coeff.support.card = 2 := by
    have hsupp : x.coeff.support = ({1, h} : Finset G) := by
      ext g
      rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      simp only [x, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hg1 : g = 1
      · subst hg1
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot,
          ite_eq_right_iff.mpr fun h1' ↦ absurd h1' hh_ne1, add_zero]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
      · by_cases hgh : g = h
        · subst hgh
          rw [ite_eq_right_iff.mpr fun h1' ↦ absurd h1' (Ne.symm hg1),
            ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot, zero_add]
          exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ one_ne_zero⟩
        · have h1g : (1 : G) ≠ g := Ne.symm hg1
          have hhg : h ≠ g := Ne.symm hgh
          simp [hg1, hgh, h1g, hhg]
    rw [hsupp, Finset.card_pair hh_ne1.symm]
  have hv_mem : coordEquiv σ x ∈ C := ⟨x, hx_mem, rfl⟩
  have hv_ne : coordEquiv σ x ≠ 0 :=
    fun h0 ↦ hx_ne ((coordEquiv σ).injective (h0.trans (map_zero _).symm))
  have hupper : Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) ≤ 2 := by
    calc
      Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2))
          ≤ hammingNorm (coordEquiv σ x) :=
        Set.hammingMinDist_le_hammingNorm C.zero_mem hv_mem hv_ne
      _ = x.coeff.support.card := hammingNorm_coordEquiv σ x
      _ = 2 := hx_card
  have hlower : 2 ≤ Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) := by
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hv_mem
      exact hv_ne hv_mem
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_add]
    rintro v ⟨y, hy, rfl⟩ hv0
    have hy0 : y ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
    have hy_coeff_ne : y.coeff ≠ 0 := fun h0 ↦ hy0 (MonoidAlgebra.ext (by simpa using h0))
    change 2 ≤ hammingNorm (coordEquiv σ y)
    rw [hammingNorm_coordEquiv]
    by_contra hlt
    have hpos : 0 < y.coeff.support.card :=
      Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hy_coeff_ne)
    have hcard1 : y.coeff.support.card = 1 := by omega
    obtain ⟨g, hg_supp⟩ := Finset.card_eq_one.mp hcard1
    have hy_single : y = MonoidAlgebra.single g 1 := by
      have hsing : indicator ({g} : Finset G) = MonoidAlgebra.single g 1 := by
        ext z
        simp [coeff_indicator, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
      rw [← indicator_support_coeff y, hg_supp, hsing]
    obtain ⟨r, hr⟩ := hy
    dsimp at hr
    have hey : e * y = y := by
      rw [← hr, ← mul_assoc, hidem]
    have heHy : eH * y = 0 := by
      calc
        eH * y = (1 - e) * y := by rw [he_eq, sub_sub_cancel]
        _ = y - e * y := by rw [sub_mul, one_mul]
        _ = 0 := by rw [hey, sub_self]
    rw [hy_single, subgroup_indicator_mul_single_eq_rightCosetInd] at heHy
    exact rightCosetInd_ne_zero H (QuotientGroup.mk g⁻¹) heHy
  exact le_antisymm hupper hlower

end Section5

/-! ### MDS binary LCD group codes (Section 6) -/

section Section6

variable {G : Type*} [Group G] [Fintype G]

/-- Top element order structure on binary group codes. -/
noncomputable local instance instOrderTopGroupCode :
    OrderTop {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) // IsGroupCode C} where
  top := ⟨⊤, isGroupCode_top⟩
  le_top C := le_top (a := C.1)

/-- Under the adjoined-identity subgroup hypothesis for a nonzero idempotent `e`, the right ideal
`rightIdealGen e` is maximal among proper right ideals of `MonoidAlgebra (ZMod 2) G` if and only if
its coordinate image is Maximum Distance Separable (`TauCeti.IsMDS`). -/
theorem isCoatom_iff_isMDS_of_insert_one_subgroup
    {e : MonoidAlgebra (ZMod 2) G} (hidem : IsIdempotentElem e)
    (h1 : (1 : G) ∉ e.coeff.support)
    {H : Subgroup G} (hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1})
    (hne : rightIdealGen e ≠ ⊥) (σ : Fin (Fintype.card G) ≃ G) :
    IsCoatom
        (⟨rightIdealGen e, isGroupCode_rightIdealGen e⟩ :
          {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) // IsGroupCode C}) ↔
      TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) := by
  classical
  let eH := indicator (Finset.univ.filter (· ∈ H))
  have he_eq : e = 1 - eH := eq_one_sub_subgroup_indicator_of_insert_one h1 hH
  let C : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G)) :=
    (rightIdealGen e).map (coordEquiv σ).toLinearMap
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    apply hne
    exact Submodule.map_injective_of_injective (coordEquiv σ).injective
      (hbot.trans (Submodule.map_bot _).symm)
  have hfin : Module.finrank (ZMod 2) (rightIdealGen e) = Fintype.card G - H.index :=
    finrank_rightIdealGen_of_insert_one_subgroup hidem h1 hH
  have hfinC : Module.finrank (ZMod 2) C = Fintype.card G - H.index := by
    rw [LinearEquiv.finrank_map_eq (coordEquiv σ), hfin]
  have hdistC : Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) = 2 :=
    hammingMinDist_rightIdealGen_of_insert_one_subgroup hidem h1 hH hne σ
  have hindex_pos : 0 < H.index := Subgroup.index_pos
  have hindex_le : H.index ≤ Fintype.card G := by
    have hmul : H.index * Fintype.card H = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.index_mul_card H
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos
    nlinarith
  have hMDS_iff_top : TauCeti.IsMDS C ↔ H = ⊤ := by
    rw [TauCeti.isMDS_iff_of_ne_bot hC_ne, hfinC, hdistC, Fintype.card_fin,
      ← Subgroup.index_eq_one]
    omega
  rw [hMDS_iff_top]
  constructor
  · intro hcoatom
    have hle_aug : rightIdealGen e ≤ augIdeal := by
      rintro _ ⟨r, rfl⟩
      change ∑ g : G, (e * r).coeff g = 0
      have horth : ∀ q : G ⧸ H, groupInner (e * r) (rightCosetInd H q) = 0 := by
        intro q
        have hadj_eH : IsSelfAdjoint eH := isSelfAdjoint_subgroup_indicator H
        have hadj_e : IsSelfAdjoint e := by
          rw [he_eq, isSelfAdjoint_iff, adjoint_sub, adjoint_one, hadj_eH]
        have hdual : groupDual (rightIdealGen e) = rightIdealGen eH := by
          rw [groupDual_rightIdealGen_eq hidem hadj_e, he_eq, sub_sub_cancel]
        have hmem : rightCosetInd H q ∈ groupDual (rightIdealGen e) := by
          rw [hdual]
          exact rightCosetInd_mem_rightIdealGen H q
        exact hmem (e * r) ⟨r, rfl⟩
      have hsum_eq :
          (∑ g : G, (e * r).coeff g) = ∑ q : G ⧸ H, groupInner (e * r) (rightCosetInd H q) := by
        have hgroupInner_eq :
            ∀ u v : MonoidAlgebra (ZMod 2) G, groupInner u v = ∑ x : G, u.coeff x * v.coeff x :=
          fun _ _ ↦ rfl
        have hinner_univ :
            (∑ g : G, (e * r).coeff g) =
              groupInner (e * r) (indicator (Finset.univ : Finset G)) := by
          rw [hgroupInner_eq]
          simp [coeff_indicator]
        have hcoeff_sum :
            ∀ (s : Finset (G ⧸ H)) (x : G),
              (∑ q ∈ s, rightCosetInd H q).coeff x = ∑ q ∈ s, (rightCosetInd H q).coeff x := by
          intro s x
          rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
        rw [hinner_univ, ← sum_rightCosetInd_eq_indicator_univ H]
        simp only [hgroupInner_eq, hcoeff_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hsum_eq]
      exact Finset.sum_eq_zero fun q _ ↦ horth q
    have haug_ne_top :
        (⟨augIdeal, isGroupCode_augIdeal⟩ :
          {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) // IsGroupCode C}) ≠ ⊤ := by
      intro htop
      have h1_mem : (1 : MonoidAlgebra (ZMod 2) G) ∈ augIdeal := by
        have hval : augIdeal = ⊤ := congrArg Subtype.val htop
        rw [hval]
        exact Submodule.mem_top
      change ∑ g : G, (1 : MonoidAlgebra (ZMod 2) G).coeff g = 0 at h1_mem
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1_mem
    have heq_aug : rightIdealGen e = augIdeal := by
      by_contra hne_aug
      have hlt :
          (⟨rightIdealGen e, isGroupCode_rightIdealGen e⟩ :
            {C : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) G) // IsGroupCode C}) <
            ⟨augIdeal, isGroupCode_augIdeal⟩ :=
        lt_of_le_of_ne hle_aug fun h ↦ hne_aug (congrArg Subtype.val h)
      exact haug_ne_top (hcoatom.2 ⟨augIdeal, isGroupCode_augIdeal⟩ hlt)
    rw [eq_top_iff]
    intro g _
    by_cases hg1 : g = 1
    · subst hg1
      exact H.one_mem
    · let x : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single (1 : G) 1 + MonoidAlgebra.single g 1
      have hx_aug : x ∈ augIdeal := by
        change ∑ z : G, x.coeff z = 0
        simp only [x, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        decide
      rw [← heq_aug] at hx_aug
      obtain ⟨r, hr⟩ := hx_aug
      dsimp at hr
      have hex : e * x = x := by
        rw [← hr, ← mul_assoc, hidem]
      have heHx : eH * x = 0 := by
        calc
          eH * x = (1 - e) * x := by rw [he_eq, sub_sub_cancel]
          _ = x - e * x := by rw [sub_mul, one_mul]
          _ = 0 := by rw [hex, sub_self]
      have hc := congr_arg (fun a : MonoidAlgebra (ZMod 2) G ↦ a.coeff 1) heHx
      dsimp only [x, eH] at hc
      rw [mul_add, subgroup_indicator_mul_single_eq_rightCosetInd,
        subgroup_indicator_mul_single_eq_rightCosetInd] at hc
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_rightCosetInd, inv_one,
        ↓reduceIte, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      by_cases hmem : g ∈ H
      · exact hmem
      · have hq_ne : (QuotientGroup.mk g⁻¹ : G ⧸ H) ≠ QuotientGroup.mk 1 := by
          rw [ne_eq, QuotientGroup.eq]
          simpa using fun hinv ↦ hmem (by simpa using H.inv_mem hinv)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hq_ne), add_zero] at hc
        exact absurd hc one_ne_zero
  · intro htop
    have hH_index : H.index = 1 := Subgroup.index_eq_one.mpr htop
    have hcard_ge : 2 ≤ Fintype.card G := by
      have he_ne : e ≠ 0 := by
        intro h0
        apply hne
        rw [eq_bot_iff]
        rintro _ ⟨r, rfl⟩
        simp [h0]
      have hcoeff_ne : e.coeff ≠ 0 := by
        intro h0
        apply he_ne
        ext g
        exact DFunLike.congr_fun h0 g
      obtain ⟨h, hh⟩ := Finsupp.support_nonempty_iff.mpr hcoeff_ne
      have hh1 : h ≠ 1 := fun h1' ↦ h1 (h1' ▸ hh)
      exact Fintype.one_lt_card_iff.mpr ⟨h, 1, hh1⟩
    have hfin_eq : Module.finrank (ZMod 2) (rightIdealGen e) = Fintype.card G - 1 := by
      rw [hfin, hH_index]
    have hfin_amb : Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) G) = Fintype.card G := by
      rw [(coordEquiv (Fintype.equivFin G).symm).finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    refine ⟨?_, ?_⟩
    · intro htop_ideal
      have hfin_top : Module.finrank (ZMod 2) (rightIdealGen e) = Fintype.card G := by
        have hval : rightIdealGen e = ⊤ := congrArg Subtype.val htop_ideal
        rw [hval, finrank_top, hfin_amb]
      omega
    · rintro ⟨D, hD⟩ hlt
      have hlt_sub : rightIdealGen e < D := hlt
      have hfin_lt :
          Module.finrank (ZMod 2) (rightIdealGen e) < Module.finrank (ZMod 2) D :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hfin_le : Module.finrank (ZMod 2) D ≤ Fintype.card G := by
        simpa [hfin_amb] using Submodule.finrank_le D
      have hfin_D :
          Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) G) := by
        rw [hfin_amb]
        omega
      exact Subtype.ext (Submodule.eq_top_of_finrank_eq hfin_D)

/-- In an even-order group `G`, if `e` is an idempotent with `1 ∉ e.coeff.support` and
`e.coeff.support ∪ {1}` is a subgroup `H ≤ G`, then `rightIdealGen e` is never MDS. -/
theorem not_isMDS_of_even_card_insert_one_subgroup
    (heven : Even (Fintype.card G))
    {e : MonoidAlgebra (ZMod 2) G} (hidem : IsIdempotentElem e)
    (h1 : (1 : G) ∉ e.coeff.support)
    {H : Subgroup G} (hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1})
    (σ : Fin (Fintype.card G) ≃ G) :
    ¬ TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) := by
  classical
  intro hmds
  have hne : rightIdealGen e ≠ ⊥ := by
    intro hbot
    apply hmds.ne_bot
    rw [hbot, Submodule.map_bot]
  have hfin :
      Module.finrank (ZMod 2) ((rightIdealGen e).map (coordEquiv σ).toLinearMap) =
        Fintype.card G - H.index := by
    rw [LinearEquiv.finrank_map_eq (coordEquiv σ)]
    exact finrank_rightIdealGen_of_insert_one_subgroup hidem h1 hH
  have hdist :
      Set.hammingMinDist
          (((rightIdealGen e).map (coordEquiv σ).toLinearMap :
            Set (Fin (Fintype.card G) → ZMod 2))) = 2 :=
    hammingMinDist_rightIdealGen_of_insert_one_subgroup hidem h1 hH hne σ
  have hidx1 : H.index = 1 := by
    have hsum := hmds.finrank_add_hammingMinDist
    rw [hfin, hdist, Fintype.card_fin] at hsum
    have hpos : 0 < H.index := Subgroup.index_pos
    have hle : H.index ≤ Fintype.card G := by
      have hmul : H.index * Fintype.card H = Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact Subgroup.index_mul_card H
      have hH_pos : 0 < Fintype.card H := Fintype.card_pos
      nlinarith
    omega
  have htop : H = ⊤ := Subgroup.index_eq_one.mp hidx1
  let eH := indicator (Finset.univ.filter (· ∈ H))
  have he_eq : e = 1 - eH := eq_one_sub_subgroup_indicator_of_insert_one h1 hH
  have hidem_eH : IsIdempotentElem eH := by
    have heH_eq : eH = 1 - e := by rw [he_eq, sub_sub_cancel]
    rw [heH_eq]
    exact (isIdempotentElem_one_sub_iff e).mpr hidem
  have hlcd_eH : IsLCDGroupCode (rightIdealGen eH) :=
    isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem_eH
      (isSelfAdjoint_subgroup_indicator H)
  have hodd : Odd (Fintype.card H) := odd_card_of_isLCDGroupCode_subgroup H hlcd_eH
  have hcard_eq : Fintype.card H = Fintype.card G := by
    rw [htop]
    exact Fintype.card_congr (Subgroup.topEquiv.toEquiv)
  rw [hcard_eq] at hodd
  exact Nat.not_odd_iff_even.mpr heven hodd

/-- In an even-order group `G`, a proper binary LCD group code (`rightIdealGen e ≠ ⊤`) whose
generating idempotent has a subgroup `H ≤ G` as its support is never MDS. -/
theorem not_isMDS_of_even_card_subgroup_of_ne_top
    (heven : Even (Fintype.card G)) (H : Subgroup G) [DecidablePred (· ∈ H)]
    {e : MonoidAlgebra (ZMod 2) G}
    (he : e = indicator (Finset.univ.filter (· ∈ H)))
    (hlcd : IsLCDGroupCode (rightIdealGen e))
    (hne_top : rightIdealGen e ≠ ⊤)
    (σ : Fin (Fintype.card G) ≃ G) :
    ¬ TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) := by
  intro hmds
  let C : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G)) :=
    (rightIdealGen e).map (coordEquiv σ).toLinearMap
  have hfin : Module.finrank (ZMod 2) C = H.index := by
    rw [LinearEquiv.finrank_map_eq (coordEquiv σ)]
    exact finrank_rightIdealGen_of_subgroup H he
  have hdist : Set.hammingMinDist (C : Set (Fin (Fintype.card G) → ZMod 2)) = Fintype.card H := by
    rw [hammingMinDist_rightIdealGen_of_subgroup H he σ, he, support_coeff_indicator]
    simp [Fintype.card_subtype]
  have hsum : H.index + Fintype.card H = Fintype.card G + 1 := by
    have h := hmds.finrank_add_hammingMinDist
    rw [hfin, hdist, Fintype.card_fin] at h
    exact h
  have hmul : H.index * Fintype.card H = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.index_mul_card H
  have hcases : H.index = 1 ∨ Fintype.card H = 1 := by
    have hprod : (H.index - 1) * (Fintype.card H - 1) = 0 := by
      have hpos1 : 1 ≤ H.index := Subgroup.index_pos
      have hpos2 : 1 ≤ Fintype.card H := Fintype.card_pos
      zify [hpos1, hpos2] at hsum hmul ⊢
      nlinarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left
      have hpos1 : 1 ≤ H.index := Subgroup.index_pos
      omega
    · right
      have hpos2 : 1 ≤ Fintype.card H := Fintype.card_pos
      omega
  rcases hcases with hidx1 | hcard1
  · have hodd : Odd (Fintype.card H) := by
      rw [he] at hlcd
      exact odd_card_of_isLCDGroupCode_subgroup H hlcd
    have hcard_eq : Fintype.card H = Fintype.card G := by nlinarith
    rw [hcard_eq] at hodd
    exact Nat.not_odd_iff_even.mpr heven hodd
  · have hH_bot : H = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (Subsingleton.elim ⟨g, hg⟩ (1 : H))
    have he1 : e = 1 := by
      classical
      ext g
      rw [he, coeff_indicator, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp [hH_bot, eq_comm]
    apply hne_top
    rw [eq_top_iff]
    intro y _
    exact ⟨y, by simp [he1]⟩

/-- Counterexample showing that the `rightIdealGen e ≠ ⊤` hypothesis is necessary for the
subgroup branch of the even-order non-MDS theorem: for `G = Multiplicative (ZMod 2)` and
`H = ⊥`, `e = 1` generates the full `[2, 2, 1]` LCD group code, which is MDS. -/
theorem counterexample_theorem_6_2_mod_two :
    let G := Multiplicative (ZMod 2)
    let e : MonoidAlgebra (ZMod 2) G := indicator ({(1 : G)} : Finset G)
    let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
    Even (Fintype.card G) ∧
      (e.coeff.support : Set G) = ((⊥ : Subgroup G) : Set G) ∧
      IsLCDGroupCode (rightIdealGen e) ∧
      TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) := by
  intro G e σ
  have hidem : IsIdempotentElem e := by
    rw [isIdempotentElem_indicator_iff]
    decide
  have hadj : IsSelfAdjoint e := by
    rw [isSelfAdjoint_indicator_iff]
    decide
  refine ⟨by decide, ?_, isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj, ?_⟩
  · rw [support_coeff_indicator]
    ext g
    simp
  · have he1 : e = 1 := by
      ext g
      simp [e, coeff_indicator, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, eq_comm]
    have hideal_top : rightIdealGen e = ⊤ := by
      rw [eq_top_iff]
      intro y _
      exact ⟨y, by simp [he1]⟩
    have hmap_top :
        (rightIdealGen e).map (coordEquiv σ).toLinearMap =
          (⊤ : TauCeti.LinearCode (ZMod 2) (Fin (Fintype.card G))) := by
      rw [hideal_top, Submodule.map_top, LinearEquiv.range]
    rw [hmap_top]
    exact TauCeti.isMDS_top

end Section6

/-! ### Concrete examples (Section 7) -/

section Section7

/-- In `G = Multiplicative (ZMod 9)`, `|G| = 9` divides `2^3 + 1`, and each of the `7` nonempty
unions of the `3` cyclotomic cosets `C_0 = {0}`, `C_1 = {1, 2, 4, 5, 7, 8}`, and `C_3 = {3, 6}`
produces a self-adjoint idempotent generating an LCD group code. -/
theorem example_zmod_nine :
    let G := Multiplicative (ZMod 9)
    let C₀ : Finset G := ({0} : Finset (ZMod 9)).image Multiplicative.ofAdd
    let C₁ : Finset G := ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)).image Multiplicative.ofAdd
    let C₃ : Finset G := ({3, 6} : Finset (ZMod 9)).image Multiplicative.ofAdd
    let subsets : List (Finset G) :=
      [C₀, C₁, C₃, C₀ ∪ C₁, C₀ ∪ C₃, C₁ ∪ C₃, C₀ ∪ C₁ ∪ C₃]
    Fintype.card G = 9 ∧
      9 ∣ 2 ^ 3 + 1 ∧
      subsets.length = 7 ∧
      subsets.Nodup ∧
      ∀ S ∈ subsets,
        IsIdempotentElem (indicator S) ∧
          IsSelfAdjoint (indicator S) ∧
          IsLCDGroupCode (rightIdealGen (indicator S)) := by
  intro G C₀ C₁ C₃ subsets
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hdec :
      ∀ S ∈ subsets,
        IsIdempotentElem (indicator S) ∧ IsSelfAdjoint (indicator S) := by
    simp only [subsets, List.mem_cons, List.not_mem_nil, or_false]
    rintro S (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨(isIdempotentElem_indicator_iff _).mpr (by decide),
        (isSelfAdjoint_indicator_iff _).mpr (by decide)⟩
  intro S hS
  obtain ⟨hidem, hadj⟩ := hdec S hS
  exact ⟨hidem, hadj, isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj⟩

/-- In `G = Equiv.Perm (Fin 3)`, the indicator `e = 1 + (0 1 2) + (0 2 1)` of the alternating
subgroup `A_3` is a self-adjoint idempotent generating an LCD group code of dimension `2` with
explicit basis `f₁ = e` and `f₂ = e * (0 1)`. -/
theorem example_perm_three_subgroup :
    let G := Equiv.Perm (Fin 3)
    let c : G := c[0, 1, 2]
    let τ : G := c[0, 1]
    let e : MonoidAlgebra (ZMod 2) G :=
      (1 : MonoidAlgebra (ZMod 2) G) + MonoidAlgebra.single c 1 + MonoidAlgebra.single (c ^ 2) 1
    let f₁ : MonoidAlgebra (ZMod 2) G := e
    let f₂ : MonoidAlgebra (ZMod 2) G := e * MonoidAlgebra.single τ 1
    IsIdempotentElem e ∧
      IsSelfAdjoint e ∧
      IsLCDGroupCode (rightIdealGen e) ∧
      Module.finrank (ZMod 2) (rightIdealGen e) = 2 ∧
      LinearIndependent (ZMod 2) (![f₁, f₂] : Fin 2 → MonoidAlgebra (ZMod 2) G) ∧
      Submodule.span (ZMod 2) (Set.range (![f₁, f₂] : Fin 2 → MonoidAlgebra (ZMod 2) G)) =
        rightIdealGen e := by
  intro G c τ e f₁ f₂
  let S : Finset G := {1, c, c ^ 2}
  have he_ind : e = indicator S := by
    ext g
    simp only [e, MonoidAlgebra.coeff_add, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, coeff_indicator]
    revert g
    decide
  have hidem : IsIdempotentElem e := by
    rw [he_ind, isIdempotentElem_indicator_iff]
    decide
  have hadj : IsSelfAdjoint e := by
    rw [he_ind, isSelfAdjoint_indicator_iff]
    decide
  have hlcd : IsLCDGroupCode (rightIdealGen e) :=
    isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj
  let f : Fin 2 → MonoidAlgebra (ZMod 2) G := ![f₁, f₂]
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum
    have h0 := congr_arg (fun x : MonoidAlgebra (ZMod 2) G ↦ x.coeff 1) hsum
    have h1 := congr_arg (fun x : MonoidAlgebra (ZMod 2) G ↦ x.coeff τ) hsum
    have hc10 : f₁.coeff 1 = 1 := by
      dsimp only [f₁]
      rw [he_ind, coeff_indicator]
      decide
    have hc1τ : f₁.coeff τ = 0 := by
      dsimp only [f₁]
      rw [he_ind, coeff_indicator]
      decide
    have hc20 : f₂.coeff 1 = 0 := by
      dsimp only [f₂]
      rw [he_ind, coeff_mul_eq_sum]
      simp only [coeff_indicator, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      decide
    have hc2τ : f₂.coeff τ = 1 := by
      dsimp only [f₂]
      rw [he_ind, coeff_mul_eq_sum]
      simp only [coeff_indicator, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      decide
    simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, hc10, hc1τ, hc20, hc2τ, mul_one, mul_zero, add_zero, zero_add,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0 h1
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hspan : Submodule.span (ZMod 2) (Set.range f) = rightIdealGen e := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact self_mem_rightIdealGen e
      · exact ⟨MonoidAlgebra.single τ 1, rfl⟩
    · rintro _ ⟨r, rfl⟩
      dsimp
      have hr_eq : r = ∑ g ∈ r.coeff.support, MonoidAlgebra.single g 1 :=
        (indicator_support_coeff r).symm
      rw [hr_eq, Finset.mul_sum]
      refine Submodule.sum_mem _ fun g _ ↦ ?_
      have hg_cases : e * MonoidAlgebra.single g 1 = f₁ ∨ e * MonoidAlgebra.single g 1 = f₂ := by
        fin_cases g
        · left
          ext x
          simp only [f₁, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
        · right
          ext x
          simp only [f₂, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
        · right
          ext x
          simp only [f₂, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
        · left
          ext x
          simp only [f₁, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
        · right
          ext x
          simp only [f₂, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
        · left
          ext x
          simp only [f₁, he_ind, coeff_indicator, MonoidAlgebra.coeff_mul_single_apply, mul_one]
          revert x
          decide
      rcases hg_cases with hg1 | hg2
      · rw [hg1]
        exact Submodule.subset_span ⟨0, rfl⟩
      · rw [hg2]
        exact Submodule.subset_span ⟨1, rfl⟩
  have hfin : Module.finrank (ZMod 2) (rightIdealGen e) = 2 := by
    let fSub : Fin 2 → rightIdealGen e := fun i ↦
      ⟨f i, by
        rw [← hspan]
        exact Submodule.subset_span ⟨i, rfl⟩⟩
    have hliSub : LinearIndependent (ZMod 2) fSub :=
      hli.of_comp (rightIdealGen e).subtype
    have hspanSub : Submodule.span (ZMod 2) (Set.range fSub) = ⊤ := by
      apply Submodule.map_injective_of_injective (rightIdealGen e).injective_subtype
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact hspan
    let b : Module.Basis (Fin 2) (ZMod 2) (rightIdealGen e) :=
      Module.Basis.mk hliSub hspanSub.ge
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨hidem, hadj, hlcd, hfin, hli, hspan⟩

/-- In `G = Equiv.Perm (Fin 3)`, `e = (0 1 2) + (0 2 1)` has `1 ∉ e.coeff.support` with
`e.coeff.support ∪ {1} = A_3` a subgroup of `G`, generating a binary LCD group code of minimum
Hamming distance `2` that is not MDS. -/
theorem example_perm_three_non_mds :
    let G := Equiv.Perm (Fin 3)
    let c : G := c[0, 1, 2]
    let e : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single c 1 + MonoidAlgebra.single (c ^ 2) 1
    let σ : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
    IsIdempotentElem e ∧
      IsSelfAdjoint e ∧
      IsLCDGroupCode (rightIdealGen e) ∧
      Set.hammingMinDist
          (((rightIdealGen e).map (coordEquiv σ).toLinearMap :
            Set (Fin (Fintype.card G) → ZMod 2))) = 2 ∧
      ¬ TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) := by
  intro G c e σ
  let S : Finset G := {c, c ^ 2}
  have he_ind : e = indicator S := by
    ext g
    simp only [e, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply, coeff_indicator]
    revert g
    decide
  have hidem : IsIdempotentElem e := by
    rw [he_ind, isIdempotentElem_indicator_iff]
    decide
  have hadj : IsSelfAdjoint e := by
    rw [he_ind, isSelfAdjoint_indicator_iff]
    decide
  have hlcd : IsLCDGroupCode (rightIdealGen e) :=
    isLCDGroupCode_rightIdealGen_of_isIdempotent_isSelfAdjoint hidem hadj
  let H : Subgroup G := Subgroup.zpowers c
  have h1 : (1 : G) ∉ e.coeff.support := by
    rw [he_ind, support_coeff_indicator]
    decide
  have hc3 : c ^ (3 : ℕ) = 1 := by decide
  have hH : (H : Set G) = (e.coeff.support : Set G) ∪ {1} := by
    ext g
    simp only [SetLike.mem_coe, he_ind, support_coeff_indicator, Set.union_singleton,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hpow3 : (c ^ k) ^ (3 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc3, one_zpow]
      have h3 : ∀ y : G, y ^ (3 : ℕ) = 1 → y = 1 ∨ y ∈ ({c, c ^ 2} : Finset G) := by
        intro y
        revert y
        decide
      exact h3 (c ^ k) hpow3
    · rintro (rfl | hg)
      · exact H.one_mem
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact Subgroup.mem_zpowers c
        · exact H.pow_mem (Subgroup.mem_zpowers c) 2
  have hne : rightIdealGen e ≠ ⊥ := by
    intro hbot
    have he_mem : e ∈ rightIdealGen e := self_mem_rightIdealGen e
    rw [hbot, Submodule.mem_bot] at he_mem
    have hc : e.coeff c = 0 := by rw [he_mem]; rfl
    have hc1 : e.coeff c = 1 := by
      rw [he_ind, coeff_indicator]
      decide
    rw [hc1] at hc
    exact one_ne_zero hc
  have hdist :
      Set.hammingMinDist
          (((rightIdealGen e).map (coordEquiv σ).toLinearMap :
            Set (Fin (Fintype.card G) → ZMod 2))) = 2 :=
    hammingMinDist_rightIdealGen_of_insert_one_subgroup hidem h1 hH hne σ
  have heven : Even (Fintype.card G) := by decide
  have hnot_mds : ¬ TauCeti.IsMDS ((rightIdealGen e).map (coordEquiv σ).toLinearMap) :=
    not_isMDS_of_even_card_insert_one_subgroup heven hidem h1 hH σ
  exact ⟨hidem, hadj, hlcd, hdist, hnot_mds⟩

end Section7

end Papers.arxiv_2201_08548
