module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Hom.PatternAvoidance
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2212_13040.UnitIntervalPoset

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Forbidden-Pattern Necessity and Sorting Bridge for the Scott--Suppes Theorem

Formalizes the necessity direction and pattern-free sorting bridge of the Scott--Suppes theorem
for unit interval orders (`arXiv:2212.13040`, Section 2),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsUnitIntervalOrder.isPosetPatternFree_three_add_one`: every unit interval order is
  `(3 + 1)`-free (`Fin 3 ⊕ Fin 1`).
- `IsUnitIntervalOrder.isPosetPatternFree_two_add_two`: every unit interval order is
  `(2 + 2)`-free (`Fin 2 ⊕ Fin 2`).
- `exists_monotone_downCount_of_patternFree`: every finite `(3 + 1)`- and `(2 + 2)`-free poset
  admits a linear indexing `e : Fin (Fintype.card α) ≃ α` and monotone down-count function
  `d : Fin (Fintype.card α) → ℕ` with `d j ≤ j.1` and `e i < e j ↔ i.1 < d j`.
- `not_isUnitIntervalOrder_three_add_one`, `not_isUnitIntervalOrder_two_add_two`: negative
  non-unit-interval-order witnesses for `Fin 3 ⊕ Fin 1` and `Fin 2 ⊕ Fin 2`.

## Source correspondence

- `unit-interval-order.tex`:
  - Theorem `\label{unit-interval-order-chara}` (Scott--Suppes necessity and pattern-free sorting):
    `IsUnitIntervalOrder.isPosetPatternFree_three_add_one`,
    `IsUnitIntervalOrder.isPosetPatternFree_two_add_two`,
    `exists_monotone_downCount_of_patternFree`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

private lemma mem_iff_val_lt_card_of_downwardClosed {n : ℕ} (A : Finset (Fin n))
    (hclosed : ∀ {a b : Fin n}, a ≤ b → b ∈ A → a ∈ A) (i : Fin n) :
    i ∈ A ↔ i.1 < A.card := by
  constructor
  · intro hi
    have hcard := Finset.card_le_card (fun k hk ↦ hclosed (Finset.mem_Iic.mp hk) hi)
    rw [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hni
    have hsub : A ⊆ Finset.Iio i := by
      intro k hk
      rw [Finset.mem_Iio]
      by_contra hle
      exact hni (hclosed (not_lt.mp hle) hk)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

private def fin_three_add_one_emb {α : Type*} [PartialOrder α] {a b c w : α}
    (hab : a < b) (hbc : b < c) (hnaw : ¬ a ≤ w) (hnwc : ¬ w ≤ c) :
    Fin 3 ⊕ Fin 1 ↪o α := by
  let f : Fin 3 ⊕ Fin 1 → α
    | Sum.inl 0 => a
    | Sum.inl 1 => b
    | Sum.inl 2 => c
    | Sum.inr 0 => w
  have hac : a < c := hab.trans hbc
  have hnw_a : ¬ w ≤ a := fun h ↦ hnwc (h.trans hac.le)
  have hnw_b : ¬ w ≤ b := fun h ↦ hnwc (h.trans hbc.le)
  have hnbw : ¬ b ≤ w := fun h ↦ hnaw (hab.le.trans h)
  have hncw : ¬ c ≤ w := fun h ↦ hnaw (hac.le.trans h)
  refine OrderEmbedding.ofMapLEIff f fun u v ↦ ?_
  rcases u with u | u <;> rcases v with v | v
  · fin_cases u <;> fin_cases v <;>
      simp [f, hab.le, hac.le, hbc.le, hab.not_ge, hac.not_ge, hbc.not_ge]
  · fin_cases u <;> (fin_cases v; simp [f, hnaw, hnbw, hncw])
  · fin_cases u; fin_cases v <;> simp [f, hnw_a, hnw_b, hnwc]
  · fin_cases u; fin_cases v; simp [f]

private def fin_two_add_two_emb {α : Type*} [PartialOrder α] {a x b y : α}
    (hax : a < x) (hby : b < y) (hnay : ¬ a ≤ y) (hnbx : ¬ b ≤ x) :
    Fin 2 ⊕ Fin 2 ↪o α := by
  let f : Fin 2 ⊕ Fin 2 → α
    | Sum.inl 0 => a
    | Sum.inl 1 => x
    | Sum.inr 0 => b
    | Sum.inr 1 => y
  have hnab : ¬ a ≤ b := fun h ↦ hnay (h.trans hby.le)
  have hnba : ¬ b ≤ a := fun h ↦ hnbx (h.trans hax.le)
  have hnxb : ¬ x ≤ b := fun h ↦ hnay (hax.le.trans (h.trans hby.le))
  have hnxy : ¬ x ≤ y := fun h ↦ hnay (hax.le.trans h)
  have hnya : ¬ y ≤ a := fun h ↦ hnbx (hby.le.trans (h.trans hax.le))
  have hnyx : ¬ y ≤ x := fun h ↦ hnbx (hby.le.trans h)
  refine OrderEmbedding.ofMapLEIff f fun u v ↦ ?_
  rcases u with u | u <;> rcases v with v | v
  · fin_cases u <;> fin_cases v <;> simp [f, hax.le, hax.not_ge]
  · fin_cases u <;> fin_cases v <;> simp [f, hnab, hnay, hnxb, hnxy]
  · fin_cases u <;> fin_cases v <;> simp [f, hnba, hnbx, hnya, hnyx]
  · fin_cases u <;> fin_cases v <;> simp [f, hby.le, hby.not_ge]

/-- Every unit interval order is `(3 + 1)`-free (`Fin 3 ⊕ Fin 1`). -/
theorem IsUnitIntervalOrder.isPosetPatternFree_three_add_one {α : Type*} [PartialOrder α]
    (h : IsUnitIntervalOrder α) : IsPosetPatternFree (Fin 3 ⊕ Fin 1) α := by
  obtain ⟨n, x, _, ⟨e⟩⟩ := isUnitIntervalOrder_iff.mp h
  rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
  refine ⟨fun f ↦ ?_⟩
  let g : Fin 3 ⊕ Fin 1 ↪o StartingPoset x := f.trans e.toOrderEmbedding
  let s := (StartingPoset.toPoset x).symm
  have h01 : x (s (g (Sum.inl 0))) + 1 < x (s (g (Sum.inl 1))) :=
    startingPoset_lt_iff.mp (g.lt_iff_lt.mpr (Sum.inl_lt_inl_iff.mpr (by decide)))
  have h12 : x (s (g (Sum.inl 1))) + 1 < x (s (g (Sum.inl 2))) :=
    startingPoset_lt_iff.mp (g.lt_iff_lt.mpr (Sum.inl_lt_inl_iff.mpr (by decide)))
  have h0w : ¬ g (Sum.inl 0) ≤ g (Sum.inr 0) :=
    fun hle ↦ absurd (g.le_iff_le.mp hle) Sum.not_inl_le_inr
  have hw2 : ¬ g (Sum.inr 0) ≤ g (Sum.inl 2) :=
    fun hle ↦ absurd (g.le_iff_le.mp hle) Sum.not_inr_le_inl
  rw [startingPoset_le_iff] at h0w hw2
  push Not at h0w hw2
  linarith [h0w.2, hw2.2]

/-- Every unit interval order is `(2 + 2)`-free (`Fin 2 ⊕ Fin 2`). -/
theorem IsUnitIntervalOrder.isPosetPatternFree_two_add_two {α : Type*} [PartialOrder α]
    (h : IsUnitIntervalOrder α) : IsPosetPatternFree (Fin 2 ⊕ Fin 2) α := by
  obtain ⟨n, x, _, ⟨e⟩⟩ := isUnitIntervalOrder_iff.mp h
  rw [isPosetPatternFree_iff_isEmpty_orderEmbedding]
  refine ⟨fun f ↦ ?_⟩
  let g : Fin 2 ⊕ Fin 2 ↪o StartingPoset x := f.trans e.toOrderEmbedding
  let s := (StartingPoset.toPoset x).symm
  have ha : x (s (g (Sum.inl 0))) + 1 < x (s (g (Sum.inl 1))) :=
    startingPoset_lt_iff.mp (g.lt_iff_lt.mpr (Sum.inl_lt_inl_iff.mpr (by decide)))
  have hb : x (s (g (Sum.inr 0))) + 1 < x (s (g (Sum.inr 1))) :=
    startingPoset_lt_iff.mp (g.lt_iff_lt.mpr (Sum.inr_lt_inr_iff.mpr (by decide)))
  have hab : ¬ g (Sum.inl 0) ≤ g (Sum.inr 1) :=
    fun hle ↦ absurd (g.le_iff_le.mp hle) Sum.not_inl_le_inr
  have hba : ¬ g (Sum.inr 0) ≤ g (Sum.inl 1) :=
    fun hle ↦ absurd (g.le_iff_le.mp hle) Sum.not_inr_le_inl
  rw [startingPoset_le_iff] at hab hba
  push Not at hab hba
  linarith [hab.2, hba.2]

/-- Sorting bridge for finite `(3 + 1)`-free and `(2 + 2)`-free posets: any finite partial order
avoiding `Fin 3 ⊕ Fin 1` and `Fin 2 ⊕ Fin 2` admits a numbering `e : Fin (Fintype.card α) ≃ α`
and monotone down-count function `d : Fin (Fintype.card α) → ℕ` with `d j ≤ j.1` and
`e i < e j ↔ i.1 < d j`. -/
theorem exists_monotone_downCount_of_patternFree {α : Type*} [PartialOrder α] [Fintype α]
    (h31 : IsPosetPatternFree (Fin 3 ⊕ Fin 1) α)
    (h22 : IsPosetPatternFree (Fin 2 ⊕ Fin 2) α) :
    ∃ (e : Fin (Fintype.card α) ≃ α) (d : Fin (Fintype.card α) → ℕ),
      Monotone d ∧ (∀ j, d j ≤ j.1) ∧ ∀ i j, e i < e j ↔ i.1 < d j := by
  classical
  let D : α → Finset α := fun x ↦ Finset.univ.filter (· < x)
  let U : α → Finset α := fun x ↦ Finset.univ.filter (x < ·)
  have hD_total : ∀ x y : α, D x ⊆ D y ∨ D y ⊆ D x := by
    intro x y
    by_contra hnot
    push Not at hnot
    obtain ⟨a, ha⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨b, hb⟩ := Finset.not_subset.mp hnot.2
    have hax : a < x := (Finset.mem_filter.mp ha.1).2
    have hnay_lt : ¬ a < y := fun h ↦ ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hby : b < y := (Finset.mem_filter.mp hb.1).2
    have hnbx_lt : ¬ b < x := fun h ↦ hb.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnay : ¬ a ≤ y := fun h ↦
      h.eq_or_lt.elim (fun heq ↦ hnbx_lt (by subst heq; exact hby.trans hax)) hnay_lt
    have hnbx : ¬ b ≤ x := fun h ↦
      h.eq_or_lt.elim (fun heq ↦ hnay_lt (by subst heq; exact hax.trans hby)) hnbx_lt
    exact (isPosetPatternFree_iff_isEmpty_orderEmbedding.mp h22).false
      (fin_two_add_two_emb hax hby hnay hnbx)
  have hU_total : ∀ x y : α, U x ⊆ U y ∨ U y ⊆ U x := by
    intro x y
    by_contra hnot
    push Not at hnot
    obtain ⟨a, ha⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨b, hb⟩ := Finset.not_subset.mp hnot.2
    have hxa : x < a := (Finset.mem_filter.mp ha.1).2
    have hnya_lt : ¬ y < a := fun h ↦ ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hyb : y < b := (Finset.mem_filter.mp hb.1).2
    have hnxb_lt : ¬ x < b := fun h ↦ hb.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnxb : ¬ x ≤ b := fun h ↦
      h.eq_or_lt.elim (fun heq ↦ hnya_lt (by subst heq; exact hyb.trans hxa)) hnxb_lt
    have hnya : ¬ y ≤ a := fun h ↦
      h.eq_or_lt.elim (fun heq ↦ hnxb_lt (by subst heq; exact hxa.trans hyb)) hnya_lt
    exact (isPosetPatternFree_iff_isEmpty_orderEmbedding.mp h22).false
      (fin_two_add_two_emb hxa hyb hnxb hnya)
  let idx : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let Key := ℕ ×ₗ (ℕᵒᵈ ×ₗ Fin (Fintype.card α))
  let fullKey : α → Key := fun x ↦ toLex ((D x).card, toLex (OrderDual.toDual (U x).card, idx x))
  have hfullKey_inj : Function.Injective fullKey := by
    intro x y hxy
    have h2 : toLex (OrderDual.toDual (U x).card, idx x) =
        toLex (OrderDual.toDual (U y).card, idx y) :=
      (Prod.ext_iff.mp (ofLex.injective hxy)).2
    exact idx.injective (Prod.ext_iff.mp (ofLex.injective h2)).2
  let S : Finset Key := Finset.univ.image fullKey
  have hS_card : S.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hfullKey_inj, Finset.card_univ]
  let eKey : α ≃ S :=
    { toFun := fun x ↦ ⟨fullKey x, Finset.mem_image_of_mem fullKey (Finset.mem_univ x)⟩
      invFun := fun k ↦ (Finset.mem_image.mp k.2).choose
      left_inv := fun x ↦ by
        apply hfullKey_inj
        have hx := Finset.mem_image_of_mem fullKey (Finset.mem_univ x)
        exact (Finset.mem_image.mp hx).choose_spec.2
      right_inv := fun k ↦ Subtype.ext (Finset.mem_image.mp k.2).choose_spec.2 }
  let e : Fin (Fintype.card α) ≃ α := (S.orderIsoOfFin hS_card).toEquiv.trans eKey.symm
  have he_key : ∀ i, fullKey (e i) = (S.orderIsoOfFin hS_card i : Key) := fun i ↦
    (Finset.mem_image.mp (S.orderIsoOfFin hS_card i).2).choose_spec.2
  have hle_iff_key : ∀ i j, i ≤ j ↔ fullKey (e i) ≤ fullKey (e j) := by
    intro i j
    rw [he_key i, he_key j, Subtype.coe_le_coe, (S.orderIsoOfFin hS_card).le_iff_le]
  have hlt_iff_key : ∀ i j, i < j ↔ fullKey (e i) < fullKey (e j) := by
    intro i j
    rw [he_key i, he_key j, Subtype.coe_lt_coe, (S.orderIsoOfFin hS_card).lt_iff_lt]
  let d : Fin (Fintype.card α) → ℕ := fun j ↦ (D (e j)).card
  have hd_mono : Monotone d := fun i j hij ↦ Prod.Lex.monotone_fst _ _ ((hle_iff_key i j).mp hij)
  have hlt_imp_lt : ∀ i j, e i < e j → i < j := by
    intro i j hij
    rw [hlt_iff_key]
    have hsub : D (e i) ⊂ D (e j) := Finset.ssubset_iff_of_subset
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hij⟩)
      |>.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, by simp [D]⟩
    exact Prod.Lex.left _ _ (Finset.card_lt_card hsub)
  have hd_le_val : ∀ j, d j ≤ j.1 := by
    intro j
    have hsub : (D (e j)).image e.symm ⊆ Finset.Iio j := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Iio.mpr (hlt_imp_lt _ j (by simpa using (Finset.mem_filter.mp hx).2))
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ e.symm.injective, Fin.card_Iio] at hcard
  have hprefix : ∀ {i' i j : Fin (Fintype.card α)}, i' ≤ i → e i < e j → e i' < e j := by
    intro i' i j hi'i hij
    have hkey : fullKey (e i') ≤ fullKey (e i) := (hle_iff_key i' i).mp hi'i
    rcases (Prod.Lex.monotone_fst _ _ hkey).eq_or_lt with hD_eq | hD_lt
    · have hU_le : (U (e i)).card ≤ (U (e i')).card :=
        Prod.Lex.monotone_fst _ _ ((Prod.Lex.le_iff'.mp hkey).2 hD_eq)
      have hU_sub : U (e i) ⊆ U (e i') := (hU_total (e i) (e i')).elim id
        fun hsub ↦ by rw [Finset.eq_of_subset_of_card_le hsub hU_le]
      exact (Finset.mem_filter.mp (hU_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))).2
    · have hD_ssub : D (e i') ⊂ D (e i) := (hD_total (e i') (e i)).elim
        (fun hsub ↦ Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h ↦ hD_lt.ne (congrArg Finset.card h)⟩)
        (fun hsub ↦ absurd (Finset.card_le_card hsub) (not_le_of_gt hD_lt))
      obtain ⟨z, hz_in, hz_nin⟩ := Finset.exists_of_ssubset hD_ssub
      have hzx : z < e i := (Finset.mem_filter.mp hz_in).2
      have hnzx' : ¬ z < e i' := fun h ↦ hz_nin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_contra hnlt
      exact (isPosetPatternFree_iff_isEmpty_orderEmbedding.mp h31).false
        (fin_three_add_one_emb hzx hij
          (fun h ↦ h.eq_or_lt.elim (fun heq ↦ hnlt (by rw [← heq]; exact hzx.trans hij)) hnzx')
          (fun h ↦ h.eq_or_lt.elim (fun heq ↦ hnzx' (by rw [heq]; exact hzx.trans hij)) hnlt))
  refine ⟨e, d, hd_mono, hd_le_val, fun i j ↦ ?_⟩
  let A : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun k ↦ e k < e j
  have hclosed : ∀ {a b : Fin (Fintype.card α)}, a ≤ b → b ∈ A → a ∈ A := fun hab hb ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprefix hab (Finset.mem_filter.mp hb).2⟩
  have hA_card : A.card = d j := by
    dsimp [d, D]
    refine Finset.card_bij (fun k _ ↦ e k) (fun _ hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩) (fun _ _ _ _ h ↦ e.injective h) ?_
    intro x hx
    refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hx).2⟩, e.apply_symm_apply x⟩
  simpa [A, hA_card] using mem_iff_val_lt_card_of_downwardClosed A hclosed i

/-- Negative witness: `Fin 3 ⊕ Fin 1` is not a unit interval order. -/
theorem not_isUnitIntervalOrder_three_add_one : ¬ IsUnitIntervalOrder (Fin 3 ⊕ Fin 1) :=
  fun h ↦ h.isPosetPatternFree_three_add_one (HasPosetPattern.refl (Fin 3 ⊕ Fin 1))

/-- Negative witness: `Fin 2 ⊕ Fin 2` is not a unit interval order. -/
theorem not_isUnitIntervalOrder_two_add_two : ¬ IsUnitIntervalOrder (Fin 2 ⊕ Fin 2) :=
  fun h ↦ h.isPosetPatternFree_two_add_two (HasPosetPattern.refl (Fin 2 ⊕ Fin 2))

end

end Papers.arxiv_2212_13040
