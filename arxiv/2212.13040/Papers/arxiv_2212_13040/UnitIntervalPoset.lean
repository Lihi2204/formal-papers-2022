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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unit Interval Posets, Starting Sets, and Rigidity

Formalization of the foundational definitions and Section 2 preliminaries on unit interval posets
from Wenjie Fang, *Bijective proof of a conjecture on unit interval posets* (`arXiv:2212.13040`).

## Main declarations

- **Starting sets and induced posets**: `StartingPoset`, `StartingPoset.toPoset`,
  `startingPoset_le_iff`, `startingPoset_lt_iff`, and `exists_disjoint_shifted_realization`
  (scaling normalization ensuring $y_i + 1 \neq y_j$ for all $i, j$).
- **Canonical unit interval posets**: `UnitIntervalPoset`, `UnitIntervalPoset.Elem`,
  `UnitIntervalPoset.toElem`, `UnitIntervalPoset.ofElem`, `UnitIntervalPoset.le_iff`,
  `UnitIntervalPoset.lt_iff`, `UnitIntervalPoset.ofRealization`,
  `UnitIntervalPoset.orderIsoStartingPoset`, `UnitIntervalPoset.downCount`,
  `UnitIntervalPoset.monotone_downCount`, `UnitIntervalPoset.downCount_le_val`,
  `UnitIntervalPoset.lt_iff_lt_downCount`, `UnitIntervalPoset.orderIso_iff_eq` (poset rigidity),
  and `UnitIntervalPoset.exists_disjoint_realization`.
- **General unit interval orders**: `IsUnitIntervalOrder`, `isUnitIntervalOrder_def`,
  `isUnitIntervalOrder_iff`, `isUnitIntervalOrder_iff_of_orderIso`,
  `isUnitIntervalOrder_iff_exists_unitIntervalPoset`, `isUnitIntervalOrder_iff_of_fintype`,
  `UnitIntervalPoset.ofIsUnitIntervalOrder`,
  `UnitIntervalPoset.nonempty_orderIso_ofIsUnitIntervalOrder`, and
  `UnitIntervalPoset.existsUnique_orderIso_ofIsUnitIntervalOrder`.
- **Concrete witnesses**: `unitIntervalPosetZero`, `unitIntervalPosetOne`,
  `unitIntervalPosetTwoAntichain`, `unitIntervalPosetTwoChain`,
  `unitIntervalPosetThreeAntichain`, `unitIntervalPosetThreeOneEdge`, and
  `unitIntervalPosetThreeChain`.

## Source correspondence

- `unit-interval-order.tex`:
  - Starting sets and unit interval posets: `StartingPoset`, `UnitIntervalPoset`,
    `IsUnitIntervalOrder`, `UnitIntervalPoset.orderIso_iff_eq`,
    `exists_disjoint_shifted_realization` (used also in `\label{constr:pointdyck}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

section StartingPoset

/-- The induced unit interval poset on `Fin n` associated to a family `x : Fin n → ℝ` of unit
interval starting points, where `i < j` iff `x i + 1 < x j`. -/
@[expose] def StartingPoset {n : ℕ} (_x : Fin n → ℝ) : Type := Fin n

/-- Canonical equivalence from `Fin n` to `StartingPoset x`. -/
@[expose] def StartingPoset.toPoset {n : ℕ} (x : Fin n → ℝ) : Fin n ≃ StartingPoset x :=
  Equiv.refl _

/-- `Fintype` instance on `StartingPoset x` inherited from `Fin n`. -/
instance {n : ℕ} (x : Fin n → ℝ) : Fintype (StartingPoset x) :=
  inferInstanceAs (Fintype (Fin n))

/-- `DecidableEq` instance on `StartingPoset x` inherited from `Fin n`. -/
instance {n : ℕ} (x : Fin n → ℝ) : DecidableEq (StartingPoset x) :=
  inferInstanceAs (DecidableEq (Fin n))

@[simp]
lemma StartingPoset.card {n : ℕ} (x : Fin n → ℝ) : Fintype.card (StartingPoset x) = n :=
  Fintype.card_fin n

/-- Unit interval partial order on `StartingPoset x`: `a ≤ b` iff `a = b` or `x a + 1 < x b`. -/
instance {n : ℕ} (x : Fin n → ℝ) : PartialOrder (StartingPoset x) where
  le a b := a = b ∨ x ((StartingPoset.toPoset x).symm a) + 1 < x ((StartingPoset.toPoset x).symm b)
  lt a b := x ((StartingPoset.toPoset x).symm a) + 1 < x ((StartingPoset.toPoset x).symm b)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (by linarith)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · linarith
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, fun hba ↦ ?_⟩
      rcases hba with rfl | hba <;> linarith
    · rintro ⟨rfl | hab, hba⟩
      · exact absurd (Or.inl rfl) hba
      · exact hab

/-- Characterization of `≤` in `StartingPoset x`. -/
lemma startingPoset_le_iff {n : ℕ} {x : Fin n → ℝ} {a b : StartingPoset x} :
    a ≤ b ↔ a = b ∨ x ((StartingPoset.toPoset x).symm a) + 1 <
      x ((StartingPoset.toPoset x).symm b) :=
  Iff.rfl

/-- Characterization of `<` in `StartingPoset x`. -/
lemma startingPoset_lt_iff {n : ℕ} {x : Fin n → ℝ} {a b : StartingPoset x} :
    a < b ↔ x ((StartingPoset.toPoset x).symm a) + 1 < x ((StartingPoset.toPoset x).symm b) :=
  Iff.rfl

@[simp]
lemma StartingPoset.toPoset_le_iff {n : ℕ} {x : Fin n → ℝ} (i j : Fin n) :
    StartingPoset.toPoset x i ≤ StartingPoset.toPoset x j ↔ i = j ∨ x i + 1 < x j :=
  Iff.rfl

@[simp]
lemma StartingPoset.toPoset_lt_iff {n : ℕ} {x : Fin n → ℝ} (i j : Fin n) :
    StartingPoset.toPoset x i < StartingPoset.toPoset x j ↔ x i + 1 < x j :=
  Iff.rfl

/-- Scaling normalization of a strictly increasing starting set: every strictly increasing
`x : Fin n → ℝ` can be scaled to `y : Fin n → ℝ` inducing the exact same unit interval order
while satisfying `y i + 1 ≠ y j` for all `i, j : Fin n`. -/
theorem exists_disjoint_shifted_realization {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    ∃ y : Fin n → ℝ, StrictMono y ∧
      (∀ i j, y i + 1 < y j ↔ x i + 1 < x j) ∧ ∀ i j, y i + 1 ≠ y j := by
  classical
  let diffs : Finset ℝ :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ x p.1 + 1 < x p.2).image
      fun p ↦ x p.2 - x p.1
  let m : ℝ := if h : diffs.Nonempty then diffs.min' h else 2
  have hm_gt_one : 1 < m := by
    by_cases h : diffs.Nonempty
    · rw [show m = diffs.min' h by simp [m, h]]
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem diffs h)
      have hp_lt : x p.1 + 1 < x p.2 := (Finset.mem_filter.mp hp).2
      linarith
    · rw [show m = 2 by simp [m, h]]
      norm_num
  have hm_pos : 0 < m := lt_trans zero_lt_one hm_gt_one
  let c : ℝ := (1 + m⁻¹) / 2
  have hminv_lt_one : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt_one
  have hc_pos : 0 < c := by
    have hminv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
    dsimp [c]; linarith
  have hminv_lt_c : m⁻¹ < c := by dsimp [c]; linarith
  have hc_lt_one : c < 1 := by dsimp [c]; linarith
  have hscale_gt : ∀ {i j : Fin n}, x i + 1 < x j → c * x i + 1 < c * x j := by
    intro i j hxij
    have hij_mem : x j - x i ∈ diffs :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxij⟩, rfl⟩
    have hne : diffs.Nonempty := ⟨x j - x i, hij_mem⟩
    have hm_le : m ≤ x j - x i := by
      rw [show m = diffs.min' hne by simp [m, hne]]
      exact Finset.min'_le diffs (x j - x i) hij_mem
    have hone_lt_cm : 1 < c * m := by
      calc 1 = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
        _ < c * m := mul_lt_mul_of_pos_right hminv_lt_c hm_pos
    have hcm_le : c * m ≤ c * (x j - x i) := mul_le_mul_of_nonneg_left hm_le hc_pos.le
    linarith
  have hscale_le : ∀ {i j : Fin n}, ¬ x i + 1 < x j → c * x j < c * x i + 1 := by
    intro i j hnx
    have hmul : c * (x j - x i) ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : x j - x i ≤ 1) hc_pos.le
    linarith
  refine ⟨fun i ↦ c * x i, fun i j hij ↦ mul_lt_mul_of_pos_left (hx hij) hc_pos, ?_, ?_⟩
  · exact fun i j ↦
      ⟨fun hy ↦ by_contra fun hnx ↦ absurd (hscale_le hnx) (not_lt_of_gt hy), hscale_gt⟩
  · intro i j heq
    by_cases hxij : x i + 1 < x j
    · exact absurd heq (hscale_gt hxij).ne
    · exact absurd heq.symm (hscale_le hxij).ne

end StartingPoset

section CanonicalPoset

/-- A canonical unit interval poset on `Fin n`, represented by its relation `rel` together with
a witness that `rel` arises from a strictly increasing family of unit interval starting points. -/
@[ext]
structure UnitIntervalPoset (n : ℕ) where
  /-- The underlying order relation on `Fin n`. -/
  rel : Fin n → Fin n → Prop
  /-- Existence of a strictly increasing starting set realizing `rel`. -/
  exists_realization :
    ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i j : Fin n, rel i j ↔ i = j ∨ x i + 1 < x j

namespace UnitIntervalPoset

/-- The ground set of a canonical unit interval poset `P : UnitIntervalPoset n`, carrying the
partial order induced by `P.rel`. -/
@[expose] def Elem {n : ℕ} (_P : UnitIntervalPoset n) : Type := Fin n

/-- Canonical equivalence from `Fin n` to `P.Elem`. -/
@[expose] def toElem {n : ℕ} (P : UnitIntervalPoset n) : Fin n ≃ P.Elem := Equiv.refl _

/-- Canonical equivalence from `P.Elem` to `Fin n`. -/
@[expose] def ofElem {n : ℕ} (P : UnitIntervalPoset n) : P.Elem ≃ Fin n := Equiv.refl _

@[simp]
lemma toElem_ofElem {n : ℕ} (P : UnitIntervalPoset n) (a : P.Elem) :
    P.toElem (P.ofElem a) = a :=
  rfl

@[simp]
lemma ofElem_toElem {n : ℕ} (P : UnitIntervalPoset n) (i : Fin n) :
    P.ofElem (P.toElem i) = i :=
  rfl

/-- `Fintype` instance on `P.Elem` inherited from `Fin n`. -/
instance {n : ℕ} (P : UnitIntervalPoset n) : Fintype P.Elem :=
  inferInstanceAs (Fintype (Fin n))

/-- `DecidableEq` instance on `P.Elem` inherited from `Fin n`. -/
instance {n : ℕ} (P : UnitIntervalPoset n) : DecidableEq P.Elem :=
  inferInstanceAs (DecidableEq (Fin n))

@[simp]
lemma card_elem {n : ℕ} (P : UnitIntervalPoset n) : Fintype.card P.Elem = n :=
  Fintype.card_fin n

/-- Partial order on `P.Elem` induced by `P.rel`. -/
instance {n : ℕ} (P : UnitIntervalPoset n) : PartialOrder P.Elem where
  le a b := P.rel (P.ofElem a) (P.ofElem b)
  le_refl a := by
    obtain ⟨x, _, hx⟩ := P.exists_realization
    exact (hx (P.ofElem a) (P.ofElem a)).mpr (Or.inl rfl)
  le_trans a b c hab hbc := by
    obtain ⟨x, _, hx⟩ := P.exists_realization
    rw [hx (P.ofElem a) (P.ofElem b)] at hab
    rw [hx (P.ofElem b) (P.ofElem c)] at hbc
    rw [hx (P.ofElem a) (P.ofElem c)]
    rcases hab with hab | hab
    · exact (P.ofElem.injective hab) ▸ hbc
    · rcases hbc with hbc | hbc
      · exact (P.ofElem.injective hbc) ▸ Or.inr hab
      · exact Or.inr (by linarith)
  le_antisymm a b hab hba := by
    obtain ⟨x, _, hx⟩ := P.exists_realization
    rw [hx (P.ofElem a) (P.ofElem b)] at hab
    rw [hx (P.ofElem b) (P.ofElem a)] at hba
    rcases hab with hab | hab
    · exact P.ofElem.injective hab
    · rcases hba with hba | hba
      · exact (P.ofElem.injective hba).symm
      · linarith

/-- Characterization of `≤` on `P.Elem`. -/
lemma le_iff {n : ℕ} {P : UnitIntervalPoset n} {a b : P.Elem} :
    a ≤ b ↔ P.rel (P.ofElem a) (P.ofElem b) :=
  Iff.rfl

/-- Characterization of `<` on `P.Elem`. -/
lemma lt_iff {n : ℕ} {P : UnitIntervalPoset n} {a b : P.Elem} :
    a < b ↔ P.rel (P.ofElem a) (P.ofElem b) ∧ a ≠ b := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨hab, hba⟩
    exact ⟨hab, fun heq ↦ hba (heq ▸ le_rfl)⟩
  · rintro ⟨hab, hne⟩
    exact ⟨hab, fun hba ↦ hne (le_antisymm hab hba)⟩

@[simp]
lemma toElem_le_iff {n : ℕ} {P : UnitIntervalPoset n} (i j : Fin n) :
    P.toElem i ≤ P.toElem j ↔ P.rel i j :=
  Iff.rfl

@[simp]
lemma toElem_lt_iff {n : ℕ} {P : UnitIntervalPoset n} (i j : Fin n) :
    P.toElem i < P.toElem j ↔ P.rel i j ∧ i ≠ j :=
  lt_iff

/-- Construct a `UnitIntervalPoset n` from a strictly increasing starting set `x : Fin n → ℝ`. -/
@[expose] def ofRealization {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) : UnitIntervalPoset n where
  rel i j := i = j ∨ x i + 1 < x j
  exists_realization := ⟨x, hx, fun _ _ ↦ Iff.rfl⟩

@[simp]
lemma ofRealization_rel {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (i j : Fin n) :
    (ofRealization x hx).rel i j ↔ i = j ∨ x i + 1 < x j :=
  Iff.rfl

/-- Canonical order isomorphism identifying `(ofRealization x hx).Elem` with `StartingPoset x`. -/
@[expose] def orderIsoStartingPoset {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    (ofRealization x hx).Elem ≃o StartingPoset x where
  toEquiv := (ofRealization x hx).ofElem.trans (StartingPoset.toPoset x)
  map_rel_iff' := Iff.rfl

@[simp]
lemma orderIsoStartingPoset_apply {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (i : Fin n) :
    orderIsoStartingPoset x hx ((ofRealization x hx).toElem i) = StartingPoset.toPoset x i :=
  rfl

private lemma encode_injective {n : ℕ} :
    Function.Injective
      (fun (P : UnitIntervalPoset n) i j ↦ @decide (P.rel i j) (Classical.propDecidable _)) := by
  intro P Q h
  ext i j
  have hij := congrFun (congrFun h i) j
  dsimp only at hij
  constructor
  · intro hp
    have hdec : @decide (Q.rel i j) (Classical.propDecidable _) = true := by
      rw [← hij]
      exact @decide_eq_true (P.rel i j) (Classical.propDecidable _) hp
    exact @of_decide_eq_true (Q.rel i j) (Classical.propDecidable _) hdec
  · intro hq
    have hdec : @decide (P.rel i j) (Classical.propDecidable _) = true := by
      rw [hij]
      exact @decide_eq_true (Q.rel i j) (Classical.propDecidable _) hq
    exact @of_decide_eq_true (P.rel i j) (Classical.propDecidable _) hdec

/-- Noncomputable decidable equality on `UnitIntervalPoset n` via Boolean relation matrices. -/
@[no_expose]
noncomputable instance (n : ℕ) : DecidableEq (UnitIntervalPoset n) :=
  encode_injective.decidableEq

/-- Noncomputable `Fintype` instance on `UnitIntervalPoset n` via embedding into
`Fin n → Fin n → Bool`. -/
@[no_expose]
noncomputable instance (n : ℕ) : Fintype (UnitIntervalPoset n) :=
  Fintype.ofInjective
    (fun (P : UnitIntervalPoset n) i j ↦ @decide (P.rel i j) (Classical.propDecidable _))
    encode_injective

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

private lemma rel_and_ne_iff_lt_realization {n : ℕ} {P : UnitIntervalPoset n}
    {x : Fin n → ℝ} (hrel : ∀ i j : Fin n, P.rel i j ↔ i = j ∨ x i + 1 < x j)
    (i j : Fin n) : P.rel i j ∧ i ≠ j ↔ x i + 1 < x j := by
  rw [hrel i j]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, fun heq ↦ by subst heq; linarith⟩⟩

/-- The strict down-set cardinality of `j : Fin n` in `P : UnitIntervalPoset n`: the number of
indices `i : Fin n` strictly below `j` in `P`. -/
noncomputable def downCount {n : ℕ} (P : UnitIntervalPoset n) (j : Fin n) : ℕ :=
  (@Finset.filter (Fin n) (fun i : Fin n ↦ P.rel i j ∧ i ≠ j)
    (Classical.decPred _) Finset.univ).card

/-- Cardinality of the strict down-set `{i | P.rel i j ∧ i ≠ j}` for any decidable instance. -/
theorem downCount_eq_card_filter {n : ℕ} (P : UnitIntervalPoset n) (j : Fin n)
    [DecidablePred fun i : Fin n ↦ P.rel i j ∧ i ≠ j] :
    P.downCount j = (Finset.univ.filter fun i : Fin n ↦ P.rel i j ∧ i ≠ j).card := by
  unfold downCount
  congr 1
  apply Finset.filter_congr_decidable

/-- `P.downCount` is monotone in `j : Fin n`. -/
theorem monotone_downCount {n : ℕ} (P : UnitIntervalPoset n) : Monotone P.downCount := by
  classical
  intro j₁ j₂ hj
  obtain ⟨x, hx, hrel⟩ := P.exists_realization
  rw [P.downCount_eq_card_filter j₁, P.downCount_eq_card_filter j₂]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h1 := (rel_and_ne_iff_lt_realization hrel i j₁).mp hi.2
  exact (rel_and_ne_iff_lt_realization hrel i j₂).mpr (lt_of_lt_of_le h1 (hx.monotone hj))

/-- Every index strictly below `j` in `P` precedes `j` in `Fin n`, so `P.downCount j ≤ j.1`. -/
theorem downCount_le_val {n : ℕ} (P : UnitIntervalPoset n) (j : Fin n) : P.downCount j ≤ j.1 := by
  classical
  obtain ⟨x, hx, hrel⟩ := P.exists_realization
  rw [P.downCount_eq_card_filter j]
  have hsub : Finset.univ.filter (fun i : Fin n ↦ P.rel i j ∧ i ≠ j) ⊆ Finset.Iio j := by
    intro i hi
    rw [Finset.mem_Iio]
    have hxij := (rel_and_ne_iff_lt_realization hrel i j).mp (Finset.mem_filter.mp hi).2
    by_contra hji
    have hle : x j ≤ x i := hx.monotone (not_lt.mp hji)
    linarith
  have hcard := Finset.card_le_card hsub
  rwa [Fin.card_Iio] at hcard

/-- In a canonical unit interval poset `P`, `i` is strictly below `j` iff `i.1 < P.downCount j`. -/
theorem lt_iff_lt_downCount {n : ℕ} {P : UnitIntervalPoset n} {i j : Fin n} :
    P.rel i j ∧ i ≠ j ↔ i.1 < P.downCount j := by
  classical
  obtain ⟨x, hx, hrel⟩ := P.exists_realization
  rw [P.downCount_eq_card_filter j]
  let A : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ P.rel k j ∧ k ≠ j
  have hclosed : ∀ {a b : Fin n}, a ≤ b → b ∈ A → a ∈ A := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    have hxbj := (rel_and_ne_iff_lt_realization hrel b j).mp hb.2
    have hxab : x a ≤ x b := hx.monotone hab
    exact ⟨Finset.mem_univ _, (rel_and_ne_iff_lt_realization hrel a j).mpr (by linarith)⟩
  simpa [A] using mem_iff_val_lt_card_of_downwardClosed A hclosed i

private lemma monotone_le_of_comp_equiv {n : ℕ} {f g : Fin n → ℕ}
    (hf : Monotone f) (hg : Monotone g) (e : Fin n ≃ Fin n)
    (hcomp : ∀ i, f i = g (e i)) (j : Fin n) : g j ≤ f j := by
  by_contra hlt
  have hfg : f j < g j := not_le.mp hlt
  have hle_j : (Finset.Iic j).card ≤ (Finset.univ.filter fun i : Fin n ↦ f i ≤ f j).card :=
    Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf (Finset.mem_Iic.mp hi)⟩
  have hlt_j : (Finset.univ.filter fun k : Fin n ↦ g k ≤ f j).card ≤ (Finset.Iio j).card := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_Iio]; by_contra hjk
    have : g j ≤ g k := hg (not_lt.mp hjk)
    have : g k ≤ f j := (Finset.mem_filter.mp hk).2
    omega
  have heq_card :
      (Finset.univ.filter fun i : Fin n ↦ f i ≤ f j).card =
        (Finset.univ.filter fun k : Fin n ↦ g k ≤ f j).card := by
    refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by rw [← hcomp i]; exact hi.2⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
      rw [hcomp (e.symm k), e.apply_symm_apply]; exact hk.2
  rw [Fin.card_Iic] at hle_j; rw [Fin.card_Iio] at hlt_j; omega

/-- Poset rigidity: two canonical unit interval posets `P, Q : UnitIntervalPoset n` have
order-isomorphic underlying posets iff `P = Q`. -/
theorem orderIso_iff_eq {n : ℕ} {P Q : UnitIntervalPoset n} :
    Nonempty (P.Elem ≃o Q.Elem) ↔ P = Q := by
  constructor
  · rintro ⟨e⟩
    have hdown_eq : ∀ j : Fin n, P.downCount j = Q.downCount (Q.ofElem (e (P.toElem j))) := by
      classical
      intro j
      rw [P.downCount_eq_card_filter j, Q.downCount_eq_card_filter (Q.ofElem (e (P.toElem j)))]
      refine Finset.card_bij (fun i _ ↦ Q.ofElem (e (P.toElem i))) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Q.toElem_lt_iff]; simpa using e.lt_iff_lt.mpr ((P.toElem_lt_iff i j).mpr hi.2)
      · exact fun _ _ _ _ h ↦ P.toElem.injective (e.injective (Q.ofElem.injective h))
      · intro k hk
        rw [Finset.mem_filter] at hk
        refine ⟨P.ofElem (e.symm (Q.toElem k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by simp⟩
        rw [← P.toElem_lt_iff]
        simpa using e.symm.lt_iff_lt.mpr ((Q.toElem_lt_iff k _).mpr hk.2)
    let eqv : Fin n ≃ Fin n := P.toElem.trans (e.toEquiv.trans Q.ofElem)
    have hcomp : ∀ j, P.downCount j = Q.downCount (eqv j) := hdown_eq
    have hcomp' : ∀ j, Q.downCount j = P.downCount (eqv.symm j) := fun j ↦ by
      simpa using (hcomp (eqv.symm j)).symm
    have hdc : ∀ j, P.downCount j = Q.downCount j := fun j ↦
      le_antisymm
        (monotone_le_of_comp_equiv Q.monotone_downCount P.monotone_downCount eqv.symm hcomp' j)
        (monotone_le_of_comp_equiv P.monotone_downCount Q.monotone_downCount eqv hcomp j)
    ext i j
    by_cases hij : i = j
    · subst hij
      exact iff_of_true ((P.toElem_le_iff i i).mp le_rfl) ((Q.toElem_le_iff i i).mp le_rfl)
    · have hp : P.rel i j ↔ P.rel i j ∧ i ≠ j := ⟨fun h ↦ ⟨h, hij⟩, fun h ↦ h.1⟩
      have hq : Q.rel i j ↔ Q.rel i j ∧ i ≠ j := ⟨fun h ↦ ⟨h, hij⟩, fun h ↦ h.1⟩
      rw [hp, hq, P.lt_iff_lt_downCount, Q.lt_iff_lt_downCount, hdc j]
  · rintro rfl; exact ⟨OrderIso.refl _⟩

/-- Every `P : UnitIntervalPoset n` admits a strictly increasing realization `x : Fin n → ℝ`
whose shifted points `{x i + 1}` are disjoint from `{x i}`. -/
theorem exists_disjoint_realization {n : ℕ} (P : UnitIntervalPoset n) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i j, P.rel i j ↔ i = j ∨ x i + 1 < x j) ∧
      ∀ i j, x i + 1 ≠ x j := by
  obtain ⟨x₀, hx₀, hrel⟩ := P.exists_realization
  obtain ⟨y, hy, hy_iff, hy_disj⟩ := exists_disjoint_shifted_realization x₀ hx₀
  refine ⟨y, hy, fun i j ↦ ?_, hy_disj⟩
  rw [hrel i j, hy_iff i j]

end UnitIntervalPoset

end CanonicalPoset

section UnitIntervalOrderPredicate

/-- A partial order `α` is a unit interval order if it is order-isomorphic to `StartingPoset x`
for some `n : ℕ` and strictly increasing `x : Fin n → ℝ`. -/
def IsUnitIntervalOrder (α : Type*) [PartialOrder α] : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℝ), StrictMono x ∧ Nonempty (α ≃o StartingPoset x)

/-- Definitional unfolding of `IsUnitIntervalOrder`. -/
lemma isUnitIntervalOrder_def {α : Type*} [PartialOrder α] :
    IsUnitIntervalOrder α ↔
      ∃ (n : ℕ) (x : Fin n → ℝ), StrictMono x ∧ Nonempty (α ≃o StartingPoset x) :=
  Iff.rfl

@[grind =]
lemma isUnitIntervalOrder_iff {α : Type*} [PartialOrder α] :
    IsUnitIntervalOrder α ↔
      ∃ (n : ℕ) (x : Fin n → ℝ), StrictMono x ∧ Nonempty (α ≃o StartingPoset x) :=
  Iff.rfl

/-- Being a unit interval order is invariant under order isomorphism. -/
theorem isUnitIntervalOrder_iff_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : IsUnitIntervalOrder α ↔ IsUnitIntervalOrder β := by
  rw [isUnitIntervalOrder_iff, isUnitIntervalOrder_iff]
  constructor
  · rintro ⟨n, x, hx, ⟨f⟩⟩
    exact ⟨n, x, hx, ⟨e.symm.trans f⟩⟩
  · rintro ⟨n, x, hx, ⟨f⟩⟩
    exact ⟨n, x, hx, ⟨e.trans f⟩⟩

/-- A partial order `α` is a unit interval order iff it is order-isomorphic to `P.Elem` for
some canonical `P : UnitIntervalPoset n`. -/
theorem isUnitIntervalOrder_iff_exists_unitIntervalPoset {α : Type*} [PartialOrder α] :
    IsUnitIntervalOrder α ↔ ∃ (n : ℕ) (P : UnitIntervalPoset n), Nonempty (α ≃o P.Elem) := by
  rw [isUnitIntervalOrder_iff]
  constructor
  · rintro ⟨n, x, hx, ⟨e⟩⟩
    exact ⟨n, UnitIntervalPoset.ofRealization x hx,
      ⟨e.trans (UnitIntervalPoset.orderIsoStartingPoset x hx).symm⟩⟩
  · rintro ⟨n, P, ⟨e⟩⟩
    obtain ⟨x, hx, hrel⟩ := P.exists_realization
    let iso : P.Elem ≃o StartingPoset x :=
      { toEquiv := P.ofElem.trans (StartingPoset.toPoset x)
        map_rel_iff' := by
          intro a b
          simp only [Equiv.trans_apply, StartingPoset.toPoset_le_iff, UnitIntervalPoset.le_iff]
          exact (hrel (P.ofElem a) (P.ofElem b)).symm }
    exact ⟨n, x, hx, ⟨e.trans iso⟩⟩

/-- A finite partial order `α` is a unit interval order iff it is order-isomorphic to `P.Elem`
for some `P : UnitIntervalPoset (Fintype.card α)`. -/
theorem isUnitIntervalOrder_iff_of_fintype {α : Type*} [PartialOrder α] [Fintype α] :
    IsUnitIntervalOrder α ↔
      ∃ P : UnitIntervalPoset (Fintype.card α), Nonempty (α ≃o P.Elem) := by
  rw [isUnitIntervalOrder_iff_exists_unitIntervalPoset]
  constructor
  · rintro ⟨n, P, ⟨e⟩⟩
    have hn : n = Fintype.card α := by
      simpa using (Fintype.card_congr e.toEquiv).symm
    subst hn
    exact ⟨P, ⟨e⟩⟩
  · rintro ⟨P, hP⟩
    exact ⟨Fintype.card α, P, hP⟩

/-- The canonical `UnitIntervalPoset (Fintype.card α)` associated to a finite unit interval
order `α`. -/
noncomputable def UnitIntervalPoset.ofIsUnitIntervalOrder {α : Type*} [PartialOrder α] [Fintype α]
    (h : IsUnitIntervalOrder α) : UnitIntervalPoset (Fintype.card α) :=
  (isUnitIntervalOrder_iff_of_fintype.mp h).choose

/-- Every finite unit interval order `α` is order-isomorphic to the canonical poset
`(UnitIntervalPoset.ofIsUnitIntervalOrder h).Elem`. -/
theorem UnitIntervalPoset.nonempty_orderIso_ofIsUnitIntervalOrder {α : Type*} [PartialOrder α]
    [Fintype α] (h : IsUnitIntervalOrder α) :
    Nonempty (α ≃o (UnitIntervalPoset.ofIsUnitIntervalOrder h).Elem) :=
  (isUnitIntervalOrder_iff_of_fintype.mp h).choose_spec

/-- Uniqueness of the canonical `UnitIntervalPoset (Fintype.card α)` realizing a finite unit
interval order `α`. -/
theorem UnitIntervalPoset.existsUnique_orderIso_ofIsUnitIntervalOrder {α : Type*}
    [PartialOrder α] [Fintype α] (h : IsUnitIntervalOrder α) :
    ∃! P : UnitIntervalPoset (Fintype.card α), Nonempty (α ≃o P.Elem) := by
  refine ⟨ofIsUnitIntervalOrder h, nonempty_orderIso_ofIsUnitIntervalOrder h, fun Q ⟨eQ⟩ ↦ ?_⟩
  obtain ⟨eP⟩ := nonempty_orderIso_ofIsUnitIntervalOrder h
  exact orderIso_iff_eq.mp ⟨eQ.symm.trans eP⟩

end UnitIntervalOrderPredicate

section Witnesses

private lemma ofRealization_ne_of_rel {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {i j : Fin n} (hij : i ≠ j)
    (hx_lt : x i + 1 < x j) (hy_le : y j ≤ y i + 1) :
    UnitIntervalPoset.ofRealization x hx ≠ UnitIntervalPoset.ofRealization y hy := by
  intro heq
  have h := congrFun (congrFun (congrArg UnitIntervalPoset.rel heq) i) j
  rw [UnitIntervalPoset.ofRealization_rel, UnitIntervalPoset.ofRealization_rel] at h
  rcases h.mp (Or.inr hx_lt) with rfl | hlt
  · exact hij rfl
  · linarith

/-- The unique canonical unit interval poset on `0` elements. -/
noncomputable def unitIntervalPosetZero : UnitIntervalPoset 0 :=
  UnitIntervalPoset.ofRealization Fin.elim0 (fun i ↦ i.elim0)

/-- The unique canonical unit interval poset on `1` element. -/
noncomputable def unitIntervalPosetOne : UnitIntervalPoset 1 :=
  UnitIntervalPoset.ofRealization (fun _ ↦ 0) (fun i j hij ↦ by omega)

/-- The 2-element antichain as a `UnitIntervalPoset 2`, realized by `[0, 1/2]`. -/
noncomputable def unitIntervalPosetTwoAntichain : UnitIntervalPoset 2 :=
  UnitIntervalPoset.ofRealization (fun i ↦ (1 / 2 : ℝ) * (i : ℝ))
    fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

/-- The 2-element chain as a `UnitIntervalPoset 2`, realized by `[0, 2]`. -/
noncomputable def unitIntervalPosetTwoChain : UnitIntervalPoset 2 :=
  UnitIntervalPoset.ofRealization (fun i ↦ (2 : ℝ) * (i : ℝ))
    fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

/-- Separation witness on `UnitIntervalPoset 2`: the antichain and chain are distinct. -/
theorem unitIntervalPosetTwoAntichain_ne_chain :
    unitIntervalPosetTwoAntichain ≠ unitIntervalPosetTwoChain := by
  dsimp only [unitIntervalPosetTwoAntichain, unitIntervalPosetTwoChain]
  exact (ofRealization_ne_of_rel _ _ (by decide : (0 : Fin 2) ≠ 1)
    (by norm_num) (by norm_num)).symm

/-- The 3-element antichain as a `UnitIntervalPoset 3`, realized by `[0, 1/4, 1/2]`. -/
noncomputable def unitIntervalPosetThreeAntichain : UnitIntervalPoset 3 :=
  UnitIntervalPoset.ofRealization (fun i ↦ (1 / 4 : ℝ) * (i : ℝ))
    fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

/-- A 3-element unit interval poset with a single strict relation `0 < 2`, realized by
`[0, 3/4, 3/2]`. -/
noncomputable def unitIntervalPosetThreeOneEdge : UnitIntervalPoset 3 :=
  UnitIntervalPoset.ofRealization (fun i ↦ (3 / 4 : ℝ) * (i : ℝ))
    fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

@[simp]
theorem unitIntervalPosetThreeOneEdge_rel (i j : Fin 3) :
    unitIntervalPosetThreeOneEdge.rel i j ↔
      i = j ∨ (3 / 4 : ℝ) * (i : ℝ) + 1 < (3 / 4 : ℝ) * (j : ℝ) := by
  rw [unitIntervalPosetThreeOneEdge]
  rfl

/-- The 3-element chain as a `UnitIntervalPoset 3`, realized by `[0, 2, 4]`. -/
noncomputable def unitIntervalPosetThreeChain : UnitIntervalPoset 3 :=
  UnitIntervalPoset.ofRealization (fun i ↦ (2 : ℝ) * (i : ℝ))
    fun _ _ h ↦ mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by norm_num)

/-- Separation witness on `UnitIntervalPoset 3`: the antichain and one-edge poset differ. -/
theorem unitIntervalPosetThreeAntichain_ne_oneEdge :
    unitIntervalPosetThreeAntichain ≠ unitIntervalPosetThreeOneEdge := by
  dsimp only [unitIntervalPosetThreeAntichain, unitIntervalPosetThreeOneEdge]
  exact (ofRealization_ne_of_rel _ _ (by decide : (0 : Fin 3) ≠ 2)
    (by norm_num) (by norm_num)).symm

/-- Separation witness on `UnitIntervalPoset 3`: the one-edge poset and 3-chain differ. -/
theorem unitIntervalPosetThreeOneEdge_ne_chain :
    unitIntervalPosetThreeOneEdge ≠ unitIntervalPosetThreeChain := by
  dsimp only [unitIntervalPosetThreeOneEdge, unitIntervalPosetThreeChain]
  exact (ofRealization_ne_of_rel _ _ (by decide : (0 : Fin 3) ≠ 1)
    (by norm_num) (by norm_num)).symm

/-- Separation witness on `UnitIntervalPoset 3`: the antichain and 3-chain are distinct. -/
theorem unitIntervalPosetThreeAntichain_ne_chain :
    unitIntervalPosetThreeAntichain ≠ unitIntervalPosetThreeChain := by
  dsimp only [unitIntervalPosetThreeAntichain, unitIntervalPosetThreeChain]
  exact (ofRealization_ne_of_rel _ _ (by decide : (0 : Fin 3) ≠ 1)
    (by norm_num) (by norm_num)).symm

end Witnesses

end

end Papers.arxiv_2212_13040
