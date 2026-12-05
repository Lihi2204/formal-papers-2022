module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2211_16058.Tiling

import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Kronecker Density, Elementary Sets, and Alternating Lifting Lemmas

Kronecker positive-semigroup density, elementary subsets of `ℝ` and `AddCircle α`, and the
single-circle and double-circle alternating lifting lemmas for Etkind & Lev, *Functions tiling
simultaneously with two arithmetic progressions*.

## Main declarations

- Kronecker positive-semigroup density helpers:
  `Papers.arxiv_2211_16058.exists_nat_ge_coe_mul_mem_coe_Ioo`,
  `Papers.arxiv_2211_16058.exists_nat_lt_add_mul_coe_image_Icc_subset`.
- Elementary sets on `ℝ` and `AddCircle α`:
  `Papers.arxiv_2211_16058.IsElementaryReal`, `Papers.arxiv_2211_16058.IsElementaryCircle`
  with `_def`/`_iff`, compactness, closedness, measurability, open-subinterval extraction,
  `Papers.arxiv_2211_16058.measure_finite_addCircle`,
  `Papers.arxiv_2211_16058.coe_image_Icc_volume`,
  and positive/negative witnesses.
- Lifting & alternating-projection lemmas:
  `Papers.arxiv_2211_16058.interior_biUnion_Icc_eq`,
  `Papers.arxiv_2211_16058.eq_of_coe_Ioo_Icc`,
  `Papers.arxiv_2211_16058.automorphize_zero_of_notMem_coe_image`,
  `Papers.arxiv_2211_16058.lemFL1_1`, `Papers.arxiv_2211_16058.lemFL4_1`,
  `Papers.arxiv_2211_16058.lemFL1_2`.

## Source correspondence

- : `Papers.arxiv_2211_16058.lemFL1_1`
- : `Papers.arxiv_2211_16058.lemFL4_1`
- : `Papers.arxiv_2211_16058.lemFL1_2`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2211_16058

section KroneckerDensity

/-- **Kronecker positive-semigroup density**: for `0 < β` with `Irrational (α / β)`,
every nonempty open interval `(u, v)` contains a representative mod `βℤ` of `(m : ℝ) * α` for
arbitrarily large `m : ℕ` (`N ≤ m`). -/
theorem exists_nat_ge_coe_mul_mem_coe_Ioo {α β : ℝ} (hβ : 0 < β)
    (hirr : Irrational (α / β)) {u v : ℝ} (huv : u < v) (N : ℕ) :
    ∃ (m : ℕ) (t : ℝ), N ≤ m ∧ t ∈ Ioo u v ∧
      ((m : ℝ) * α : AddCircle β) = (t : AddCircle β) := by
  let n : ℕ := ⌊β / (v - u)⌋₊ + 1
  obtain ⟨k, hk0, -, hdir⟩ := Real.exists_nat_abs_mul_sub_round_le (α / β) (Nat.succ_pos _)
  let j : ℤ := round ((k : ℝ) * (α / β)); let step := (k : ℝ) * α - (j : ℝ) * β
  have hstep_abs : |step| < v - u := by
    have hdiv_lt : β / (v - u) < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (β / (v - u))
    have hβ_lt : β < ((n : ℝ) + 1) * (v - u) :=
      (div_lt_iff₀ (sub_pos.mpr huv)).mp (hdiv_lt.trans (lt_add_one (n : ℝ)))
    rw [show step = β * ((k : ℝ) * (α / β) - (j : ℝ)) by simp only [step, j]; field_simp,
      abs_mul, abs_of_pos hβ]
    calc β * |(k : ℝ) * (α / β) - (j : ℝ)| ≤ β * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdir hβ.le
      _ = β / ((n : ℝ) + 1) := by ring
      _ < v - u := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hstep_ne : step ≠ 0 := fun h0 ↦ hirr.ne_rational j k (by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    have heq : (k : ℝ) * α = (j : ℝ) * β := sub_eq_zero.mp h0
    field_simp [hβ.ne', hk_ne]; simpa [mul_comm] using heq)
  have hcoe_mk : ∀ (r : ℕ) (M : ℤ), (((N + r * k : ℕ) : ℝ) * α : AddCircle β) =
      ((N : ℝ) * α + (r : ℝ) * step - (M : ℝ) * β : AddCircle β) := fun r M ↦ by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; refine ⟨-((r : ℤ) * j + M), ?_⟩
    simp only [step, zsmul_eq_mul, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul]; ring
  rcases lt_or_gt_of_ne hstep_ne with hstep_neg | hstep_pos
  · let δ := -step; have hδ_pos : 0 < δ := neg_pos.mpr hstep_neg
    have hδ_lt : δ < v - u := by simpa [δ, abs_of_neg hstep_neg] using hstep_abs
    obtain ⟨M, hM⟩ := exists_int_lt (((N : ℝ) * α - v) / β)
    have hMv : v + (M : ℝ) * β < (N : ℝ) * α := by linarith [(lt_div_iff₀ hβ).mp hM]
    let r : ℕ := ⌊((N : ℝ) * α - (v + (M : ℝ) * β)) / δ⌋₊ + 1
    have h1 : (N : ℝ) * α - (v + (M : ℝ) * β) < (r : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp (by simpa [r] using Nat.lt_floor_add_one _)
    have h2 : ((r : ℝ) - 1) * δ ≤ (N : ℝ) * α - (v + (M : ℝ) * β) := (le_div_iff₀ hδ_pos).mp
      (by simpa [r] using Nat.floor_le (div_nonneg (sub_nonneg.mpr hMv.le) hδ_pos.le))
    have hrδ : (r : ℝ) * δ = -(r : ℝ) * step := by simp [δ]
    exact ⟨N + r * k, (N : ℝ) * α + (r : ℝ) * step - (M : ℝ) * β, Nat.le_add_right _ _,
      ⟨by linarith, by linarith⟩, hcoe_mk r M⟩
  · have hstep_lt : step < v - u := by simpa [abs_of_pos hstep_pos] using hstep_abs
    obtain ⟨M, hM⟩ := exists_int_gt (((N : ℝ) * α - u) / β)
    have hMu : (N : ℝ) * α < u + (M : ℝ) * β := by linarith [(div_lt_iff₀ hβ).mp hM]
    let r : ℕ := ⌊(u + (M : ℝ) * β - (N : ℝ) * α) / step⌋₊ + 1
    have h1 : u + (M : ℝ) * β - (N : ℝ) * α < (r : ℝ) * step :=
      (div_lt_iff₀ hstep_pos).mp (by simpa [r] using Nat.lt_floor_add_one _)
    have h2 : ((r : ℝ) - 1) * step ≤ u + (M : ℝ) * β - (N : ℝ) * α := (le_div_iff₀ hstep_pos).mp
      (by simpa [r] using Nat.floor_le (div_nonneg (sub_nonneg.mpr hMu.le) hstep_pos.le))
    exact ⟨N + r * k, (N : ℝ) * α + (r : ℝ) * step - (M : ℝ) * β, Nat.le_add_right _ _,
      ⟨by linarith, by linarith⟩, hcoe_mk r M⟩

/-- **Circle-interval shift helper**: for `0 < α`, `0 < β` with `Irrational (α / β)`, any
interval `[c, d]` shorter than `(u, v)` (`d - c < v - u`) can be shifted by `k * α` into
`(r, ∞)` so that its image on `AddCircle β` lies inside `((↑) '' Ioo u v)`. -/
theorem exists_nat_lt_add_mul_coe_image_Icc_subset {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) {c d u v : ℝ} (hlen : d - c < v - u) (r : ℝ) :
    ∃ k : ℕ, r < c + (k : ℝ) * α ∧
      ((↑) : ℝ → AddCircle β) '' Icc (c + (k : ℝ) * α) (d + (k : ℝ) * α) ⊆
        ((↑) : ℝ → AddCircle β) '' Ioo u v := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((r - c) / α)
  have hrN : r < c + (N : ℝ) * α := by linarith [(div_lt_iff₀ hα).mp hN]
  obtain ⟨k, s, hNk, hs, hcoe⟩ :=
    exists_nat_ge_coe_mul_mem_coe_Ioo hβ hirr (by linarith : u - c < v - (d - c) - c) N
  refine ⟨k, by have : (N : ℝ) ≤ k := Nat.cast_le.mpr hNk; nlinarith, fun _ ⟨x, hx, h⟩ ↦ h ▸
    ⟨x - (c + (k : ℝ) * α) + (c + s), ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩,
      by simp only [AddCircle.coe_add, AddCircle.coe_sub, hcoe]; abel⟩⟩

end KroneckerDensity

section ElementarySets

/-- An elementary subset of `ℝ`: a finite union of pairwise disjoint nonempty closed intervals. -/
def IsElementaryReal (S : Set ℝ) : Prop :=
  ∃ I : Finset (ℝ × ℝ),
    (∀ p ∈ I, p.1 ≤ p.2) ∧
    (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
    S = ⋃ p ∈ I, Icc p.1 p.2

theorem isElementaryReal_def (S : Set ℝ) :
    IsElementaryReal S = ∃ I : Finset (ℝ × ℝ), (∀ p ∈ I, p.1 ≤ p.2) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧ S = ⋃ p ∈ I, Icc p.1 p.2 := rfl

theorem isElementaryReal_iff (S : Set ℝ) :
    IsElementaryReal S ↔ ∃ I : Finset (ℝ × ℝ), (∀ p ∈ I, p.1 ≤ p.2) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      S = ⋃ p ∈ I, Icc p.1 p.2 := Iff.rfl

/-- Every `IsElementaryReal` set is compact. -/
theorem IsElementaryReal.isCompact {S : Set ℝ} (hS : IsElementaryReal S) : IsCompact S := by
  rcases hS with ⟨I, -, -, rfl⟩; exact I.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

/-- Every `IsElementaryReal` set is closed. -/
theorem IsElementaryReal.isClosed {S : Set ℝ} (hS : IsElementaryReal S) : IsClosed S :=
  hS.isCompact.isClosed

/-- Every `IsElementaryReal` set is Borel measurable. -/
theorem IsElementaryReal.measurableSet {S : Set ℝ} (hS : IsElementaryReal S) :
    MeasurableSet S := hS.isClosed.measurableSet

/-- Every `IsElementaryReal` set has finite Lebesgue measure. -/
theorem IsElementaryReal.measure_ne_top {S : Set ℝ} (hS : IsElementaryReal S) :
    volume S ≠ ⊤ := hS.isCompact.measure_lt_top.ne

/-- Every `IsElementaryReal` set is bounded above. -/
theorem IsElementaryReal.bddAbove {S : Set ℝ} (hS : IsElementaryReal S) : BddAbove S :=
  hS.isCompact.bddAbove

/-- The empty set is `IsElementaryReal`. -/
theorem isElementaryReal_empty : IsElementaryReal ∅ := ⟨∅, by simp, by simp, by simp⟩

/-- Any nonempty closed interval `Icc a b` (`a ≤ b`) is `IsElementaryReal`. -/
theorem isElementaryReal_Icc {a b : ℝ} (hab : a ≤ b) : IsElementaryReal (Icc a b) :=
  ⟨{(a, b)}, by simp [hab], by simp, by simp⟩

/-- Positive witness for `IsElementaryReal`: `[0, 1]` is elementary. -/
theorem isElementaryReal_Icc_zero_one : IsElementaryReal (Icc (0 : ℝ) 1) :=
  isElementaryReal_Icc zero_le_one

/-- Negative witness for `IsElementaryReal`: `(0, 1)` is not elementary. -/
theorem not_isElementaryReal_Ioo_zero_one : ¬ IsElementaryReal (Ioo (0 : ℝ) 1) := fun h ↦ by
  have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp; ring
  linarith [(h.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩)).1]

/-- An elementary subset of `AddCircle α`: a finite union of pairwise disjoint closed intervals of
length at most `α`. -/
def IsElementaryCircle (α : ℝ) (A : Set (AddCircle α)) : Prop :=
  ∃ I : Finset (ℝ × ℝ), (∀ p ∈ I, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ α) ∧
    (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∧
    A = ⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2

theorem isElementaryCircle_def (α : ℝ) (A : Set (AddCircle α)) :
    IsElementaryCircle α A = ∃ I : Finset (ℝ × ℝ), (∀ p ∈ I, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ α) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∧
      A = ⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2 := rfl

theorem isElementaryCircle_iff (α : ℝ) (A : Set (AddCircle α)) :
    IsElementaryCircle α A ↔ ∃ I : Finset (ℝ × ℝ), (∀ p ∈ I, p.1 ≤ p.2 ∧ p.2 - p.1 ≤ α) ∧
      (I : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∧
      A = ⋃ p ∈ I, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2 := Iff.rfl

/-- Every `IsElementaryCircle` set is compact. -/
theorem IsElementaryCircle.isCompact {α : ℝ} {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) : IsCompact A := by
  rcases hA with ⟨I, -, -, rfl⟩
  exact I.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc.image (AddCircle.continuous_mk' α)

/-- Every `IsElementaryCircle` set is closed. -/
theorem IsElementaryCircle.isClosed {α : ℝ} {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) : IsClosed A := hA.isCompact.isClosed

/-- Every `IsElementaryCircle` set is Borel measurable. -/
theorem IsElementaryCircle.measurableSet {α : ℝ} {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) : MeasurableSet A := hA.isClosed.measurableSet

/-- The empty subset of `AddCircle α` is `IsElementaryCircle`. -/
theorem isElementaryCircle_empty (α : ℝ) : IsElementaryCircle α ∅ := ⟨∅, by simp, by simp, by simp⟩

/-- For `0 < α`, the whole circle `Set.univ : Set (AddCircle α)` is `IsElementaryCircle`. -/
theorem isElementaryCircle_univ {α : ℝ} (hα : 0 < α) : IsElementaryCircle α Set.univ :=
  have : Fact (0 < α) := ⟨hα⟩
  ⟨{(0, α)}, by simp [hα.le], by simp, by simpa using (AddCircle.coe_image_Icc_eq α 0).symm⟩

/-- For `a ≤ b` with `b - a ≤ α`, the image of `Icc a b` in `AddCircle α` is elementary. -/
theorem isElementaryCircle_coe_image_Icc {α a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ α) :
    IsElementaryCircle α (((↑) : ℝ → AddCircle α) '' Icc a b) :=
  ⟨{(a, b)}, fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hab, hlen⟩,
    by simp, by simp⟩

private lemma measure_singleton_addCircle {α : ℝ} [hp : Fact (0 < α)] (θ : AddCircle α) :
    volume ({θ} : Set (AddCircle α)) = 0 := by
  rw [show ({θ} : Set (AddCircle α)) = Metric.closedBall θ 0 by simp,
    AddCircle.volume_closedBall, mul_zero, min_eq_right hp.out.le, ENNReal.ofReal_zero]

/-- Every finite subset of `AddCircle α` (`[Fact (0 < α)]`) has Lebesgue measure zero. -/
theorem measure_finite_addCircle {α : ℝ} [Fact (0 < α)] {S : Set (AddCircle α)}
    (hS : S.Finite) : volume S = 0 := by
  rw [show S = ⋃ θ : hS.toFinset, ({θ.1} : Set (AddCircle α)) by ext; simp]
  exact measure_iUnion_null fun θ ↦ measure_singleton_addCircle θ.1

/-- For `a ≤ b` with `b - a ≤ α` (`[Fact (0 < α)]`), the image of `Icc a b` in `AddCircle α` has
Lebesgue measure `ENNReal.ofReal (b - a)`. -/
theorem coe_image_Icc_volume {α a b : ℝ} [hα : Fact (0 < α)] (hab : a ≤ b) (hlen : b - a ≤ α) :
    volume (((↑) : ℝ → AddCircle α) '' Icc a b) = ENNReal.ofReal (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · have hIoo_eq : volume (((↑) : ℝ → AddCircle α) '' Ioo a b) = ENNReal.ofReal (b - a) := by
      simpa [Real.volume_Ioo] using
        (AddCircle.measure_coe_image_eq_iff measurableSet_Ioo.nullMeasurableSet
          (by simp [Real.volume_Ioo])).mpr (ae_restrict_of_forall_mem
            (AddCircle.measurableSet_coe_image measurableSet_Ioo) fun θ hθ ↦ by
          rcases hθ with ⟨x, hx, rfl⟩
          rw [AddCircle.automorphize_indicator_one_coe_eq_encard]
          have hset : {k : ℤ | x + (k : ℝ) * α ∈ Ioo a b} = {0} := by
            ext k; simp only [mem_ofPred_eq, mem_singleton_iff]
            refine ⟨fun hk ↦ ?_, by rintro rfl; simpa using hx⟩
            rcases lt_trichotomy k 0 with hneg | rfl | hpos
            · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
              nlinarith [hx.2, hk.1, hα.out]
            · rfl
            · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hpos
              nlinarith [hx.1, hk.2, hα.out]
          rw [hset, Set.encard_singleton, ENat.toENNReal_one])
    exact le_antisymm ((AddCircle.measure_coe_image_le _).trans_eq (by simp [Real.volume_Icc]))
      (hIoo_eq ▸ measure_mono (image_mono Ioo_subset_Icc_self))

/-- A positive-measure `IsElementaryCircle α A` (`0 < α`) contains a nonempty open circle interval
`((↑) : ℝ → AddCircle α) '' Ioo u v` with `v - u ≤ α`. -/
theorem IsElementaryCircle.exists_Ioo_subset {α : ℝ} [Fact (0 < α)] {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) (hpos : 0 < volume A) :
    ∃ u v : ℝ, u < v ∧ v - u ≤ α ∧ ((↑) : ℝ → AddCircle α) '' Ioo u v ⊆ A := by
  rcases hA with ⟨I, hlen, -, rfl⟩; by_contra hnot; push Not at hnot
  refine hpos.ne' (measure_finite_addCircle (I.finite_toSet.biUnion fun p hp ↦ ?_))
  simp [eq_of_le_of_not_lt (hlen p hp).1 fun hlt ↦ hnot p.1 p.2 hlt (hlen p hp).2
    ((image_mono Ioo_subset_Icc_self).trans (subset_biUnion_of_mem
      (u := fun q : ℝ × ℝ ↦ ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2) hp))]

/-- Positive witness for `IsElementaryCircle`: the image of `[0, 1/2]` in `AddCircle 1`. -/
theorem isElementaryCircle_Icc_zero_half :
    IsElementaryCircle (1 : ℝ) (((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (1 / 2)) :=
  isElementaryCircle_coe_image_Icc (by norm_num) (by norm_num)

/-- Negative witness for `IsElementaryCircle`: the image of `(0, 1/2)` in `AddCircle 1` is not
elementary. -/
theorem not_isElementaryCircle_Ioo_zero_half :
    ¬ IsElementaryCircle (1 : ℝ) (((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo 0 (1 / 2)) := fun h ↦ by
  have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
      fun n ↦ by simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]; ring
  have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 3) : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (0 : AddCircle (1 : ℝ))) := by
    simpa only [Function.comp_def, QuotientAddGroup.mk'_apply, map_zero] using
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hreal
  rcases h.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦
    ⟨1 / ((n : ℝ) + 3), ⟨by positivity, (div_lt_div_iff₀ (by positivity) two_pos).mpr
      (by linarith)⟩, rfl⟩) with ⟨x, hx, hx0⟩
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have heq : x = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1.le, by linarith [hx.2]⟩
    (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))).mp (by simpa using hx0)
  linarith [hx.1]

end ElementarySets

section LiftingLemmas

/-- The interior of a finite pairwise-disjoint union of closed intervals `Icc q.1 q.2` equals the
union of their open interiors `Ioo q.1 q.2`. -/
theorem interior_biUnion_Icc_eq {J : Finset (ℝ × ℝ)}
    (hdisj : (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ Icc q.1 q.2)) :
    interior (⋃ q ∈ J, Icc q.1 q.2) = ⋃ q ∈ J, Ioo q.1 q.2 := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_iUnion₂.mp (interior_subset hx) with ⟨p, hp, hxp⟩
    let V : Set ℝ := (⋃ q ∈ J.erase p, Icc q.1 q.2)ᶜ
    have hV_open : IsOpen V :=
      (J.erase p).finite_toSet.isClosed_biUnion (fun _ _ ↦ isClosed_Icc) |>.isOpen_compl
    have hx_int := (interior_maximal (fun y hy ↦ by
      rcases mem_iUnion₂.mp (interior_subset hy.1) with ⟨q, hq, hyq⟩
      exact if hqp : q = p then hqp ▸ hyq else
        False.elim (hy.2 (mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hyq⟩)))
      (isOpen_interior.inter hV_open)) ⟨hx, fun hmem ↦ by
        rcases mem_iUnion₂.mp hmem with ⟨q, hq, hxq⟩
        exact (hdisj hp (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1.symm).le_bot
          ⟨hxp, hxq⟩⟩
    rw [interior_Icc] at hx_int; exact mem_iUnion₂.mpr ⟨p, hp, hx_int⟩
  · rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact (interior_maximal (Ioo_subset_Icc_self.trans
      (subset_biUnion_of_mem (u := fun q : ℝ × ℝ ↦ Icc q.1 q.2) hp)) isOpen_Ioo) hxp

private lemma pairwise_lt_toFinset_pairwiseDisjoint {L : List (ℝ × ℝ)}
    (hL_lt : L.Pairwise (fun p q ↦ p.2 < q.1)) :
    (L.toFinset : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) := by
  have hsep : ∀ {L : List (ℝ × ℝ)}, L.Pairwise (fun p q ↦ p.2 < q.1) →
      ∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.2 < q.1 ∨ q.2 < p.1 := by
    intro L; induction L with
    | nil => simp
    | cons a t ih =>
      intro hL p hp q hq hpq; rw [List.pairwise_cons] at hL
      rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with rfl | hqt
      · exact absurd rfl hpq
      · exact Or.inl (hL.1 q hqt)
      · exact Or.inr (hL.1 p hpt)
      · exact ih hL.2 p hpt q hqt hpq
  intro p hp q hq hpq; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
  rcases hsep hL_lt p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hpq with h | h <;>
    linarith [hx1.1, hx1.2, hx2.1, hx2.2]

private noncomputable def subinterval {N : ℕ} (p : ℝ × ℝ) (k : Fin N) : ℝ × ℝ :=
  (p.1 + (k.1 : ℝ) * (p.2 - p.1) / N, p.1 + ((k.1 : ℝ) + 1) * (p.2 - p.1) / N)

private lemma subinterval_le {N : ℕ} (hN : 0 < N) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (k : Fin N) :
    (subinterval p k).1 ≤ (subinterval p k).2 := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp
  have : (k.1 : ℝ) ≤ (k.1 : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  dsimp [subinterval]; gcongr

private lemma subinterval_bounds {N : ℕ} (hN : 0 < N) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) (k : Fin N) :
    p.1 ≤ (subinterval p k).1 ∧ (subinterval p k).2 ≤ p.2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have h0 : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp
  have hkN : (k.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.2
  have : 0 ≤ (k.1 : ℝ) * (p.2 - p.1) / N := by positivity
  have : ((k.1 : ℝ) + 1) * (p.2 - p.1) / N ≤ p.2 - p.1 := by rw [div_le_iff₀ hN0]; nlinarith
  exact ⟨by dsimp [subinterval]; linarith, by dsimp [subinterval]; linarith⟩

private lemma subinterval_Ioo_disjoint {N : ℕ} (hN : 0 < N) {p : ℝ × ℝ} (hp : p.1 ≤ p.2)
    {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂) :
    Disjoint (Ioo (subinterval p k₁).1 (subinterval p k₁).2)
      (Ioo (subinterval p k₂).1 (subinterval p k₂).2) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have h0 : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp
  have hle : ∀ {a b : Fin N}, a < b → (subinterval p a).2 ≤ (subinterval p b).1 := by
    intro a b hab; have : (a.1 : ℝ) + 1 ≤ b.1 := by exact_mod_cast Nat.succ_le_of_lt hab
    have : ((a.1 : ℝ) + 1) * (p.2 - p.1) / N ≤ (b.1 : ℝ) * (p.2 - p.1) / N := by gcongr
    dsimp [subinterval]; linarith
  rw [Set.disjoint_left]; intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2, hle hlt]

private lemma iUnion_subinterval_Icc {N : ℕ} (hN : 0 < N) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (⋃ k : Fin N, Icc (subinterval p k).1 (subinterval p k).2) = Icc p.1 p.2 := by
  refine subset_antisymm (iUnion_subset fun k _ hx ↦
    ⟨(subinterval_bounds hN hp k).1.trans hx.1, hx.2.trans (subinterval_bounds hN hp k).2⟩)
    fun x ⟨hx1, hx2⟩ ↦ ?_
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; simp only [mem_iUnion, mem_Icc, subinterval]
  rcases eq_or_lt_of_le hp with heq | hlt
  · exact ⟨⟨0, hN⟩, by simp [heq]; linarith, by simp [heq]; linarith⟩
  · rcases eq_or_lt_of_le hx2 with rfl | hx_lt
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
      · have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        have : ((N - 1 : ℕ) : ℝ) * (p.2 - p.1) / N ≤ p.2 - p.1 := by
          rw [div_le_iff₀ hN0]; nlinarith [sub_pos.mpr hlt]
        linarith
      · rw [show ((N - 1 : ℕ) : ℝ) + 1 = N from by exact_mod_cast Nat.sub_add_cancel hN]
        field_simp [hN0.ne']; linarith
    · let y := (N : ℝ) * (x - p.1) / (p.2 - p.1)
      have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hN0.le (sub_nonneg.mpr hx1)) (sub_pos.mpr hlt).le
      have hy_lt : y < N := by rw [div_lt_iff₀ (sub_pos.mpr hlt)]; nlinarith
      refine ⟨⟨⌊y⌋₊, Nat.lt_of_not_le fun hge ↦
        by linarith [Nat.floor_le hy_nn, (Nat.cast_le (α := ℝ)).mpr hge]⟩, ?_, ?_⟩
      · have h1 := (le_div_iff₀ (sub_pos.mpr hlt)).mp (Nat.floor_le hy_nn)
        have h2 : (⌊y⌋₊ : ℝ) * (p.2 - p.1) / N ≤ x - p.1 := (div_le_iff₀ hN0).mpr (by linarith)
        linarith
      · have h1 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (Nat.lt_floor_add_one y)
        have h2 : x - p.1 < ((⌊y⌋₊ : ℝ) + 1) * (p.2 - p.1) / N :=
          (lt_div_iff₀ hN0).mpr (by linarith)
        linarith

private lemma placeIntervals_exists {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) {N : ℕ} (hN : 0 < N) {u v : ℝ}
    (L : List ((ℝ × ℝ) × Fin N))
    (hL : ∀ e ∈ L, e.1.1 ≤ e.1.2 ∧ (subinterval e.1 e.2).2 - (subinterval e.1 e.2).1 < v - u)
    (r : ℝ) :
    ∃ M : List (((ℝ × ℝ) × Fin N) × ℕ × (ℝ × ℝ)),
      M.map Prod.fst = L ∧ (∀ x ∈ M,
        x.2.2.1 = (subinterval x.1.1 x.1.2).1 + (x.2.1 : ℝ) * α ∧
        x.2.2.2 = (subinterval x.1.1 x.1.2).2 + (x.2.1 : ℝ) * α ∧
        r < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
        ((↑) : ℝ → AddCircle β) '' Icc x.2.2.1 x.2.2.2 ⊆ ((↑) : ℝ → AddCircle β) '' Ioo u v) ∧
      M.Pairwise (fun x y ↦ x.2.2.2 < y.2.2.1) := by
  induction L generalizing r with
  | nil => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | cons a t ih =>
    have ha := hL a (by simp)
    obtain ⟨m, hm_gt, hm_sub⟩ := exists_nat_lt_add_mul_coe_image_Icc_subset hα hβ hirr ha.2 r
    let d' := (subinterval a.1 a.2).2 + (m : ℝ) * α
    have hcd' : (subinterval a.1 a.2).1 + (m : ℝ) * α ≤ d' := by
      have := subinterval_le hN ha.1 a.2; linarith
    obtain ⟨Mt, hMt_map, hMt_prop, hMt_pair⟩ := ih (fun e he ↦ hL e (List.mem_cons_of_mem a he)) d'
    refine ⟨(a, m, (subinterval a.1 a.2).1 + (m : ℝ) * α, d') :: Mt, by simp [hMt_map],
      fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun y hy ↦ (hMt_prop y hy).2.2.1, hMt_pair⟩⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ⟨rfl, rfl, hm_gt, hcd', hm_sub⟩
    · obtain ⟨h1, h2, hgt, hle, hsub⟩ := hMt_prop x hxt; exact ⟨h1, h2, by linarith, hle, hsub⟩

/-- **Lifting Lemma (`IsElementaryCircle` to `IsElementaryReal`)**: for `0 < α, β` with
`Irrational (α / β)`, any elementary `A ⊆ AddCircle α`, nonempty open interval `(u, v)`, and
`r : ℝ`, there exists an elementary `U ⊆ (r, ∞)` projecting onto `A` mod `αℤ`, injective mod `αℤ`
on `interior U`, and projecting mod `βℤ` into `(u, v)`. -/
theorem lemFL1_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {A : Set (AddCircle α)} (hA : IsElementaryCircle α A) {u v : ℝ} (huv : u < v) (r : ℝ) :
    ∃ U : Set ℝ, IsElementaryReal U ∧ U ⊆ Ioi r ∧ ((↑) : ℝ → AddCircle α) '' U = A ∧
      Set.InjOn ((↑) : ℝ → AddCircle α) (interior U) ∧
      ((↑) : ℝ → AddCircle β) '' U ⊆ ((↑) : ℝ → AddCircle β) '' Ioo u v := by
  have : Fact (0 < α) := ⟨hα⟩; rcases hA with ⟨I, hI_len, hI_disj, rfl⟩
  let δ := min (v - u) α; have hδ_pos : 0 < δ := lt_min (sub_pos.mpr huv) hα
  let N : ℕ := ⌊α / δ⌋₊ + 1; have hN_pos : 0 < N := Nat.succ_pos _
  have hα_lt : α < (N : ℝ) * δ :=
    (div_lt_iff₀ hδ_pos).mp (by simpa [N] using Nat.lt_floor_add_one (α / δ))
  let L : List ((ℝ × ℝ) × Fin N) := I.toList.flatMap fun p ↦ (List.finRange N).map (p, ·)
  have hL_nodup : L.Nodup := List.nodup_flatMap.mpr ⟨fun _ _ ↦ (List.nodup_finRange N).map
    fun _ _ h ↦ (Prod.mk.inj h).2, I.nodup_toList.pairwise_of_forall_ne fun _ _ _ _ hpq ↦ by
      rw [Function.onFun, List.disjoint_iff_ne]; rintro x hx y hy rfl
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_map.mp hy with ⟨_, _, h2⟩
      exact hpq (Prod.mk.inj h2).1.symm⟩
  have hL_prop : ∀ e ∈ L,
      e.1.1 ≤ e.1.2 ∧ (subinterval e.1 e.2).2 - (subinterval e.1 e.2).1 < v - u := fun e he ↦ by
    rcases List.mem_flatMap.mp he with ⟨p, hpI, hpe⟩; rcases List.mem_map.mp hpe with ⟨k, _, rfl⟩
    have hp := I.mem_toList.mp hpI; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    refine ⟨(hI_len p hp).1, (show (subinterval p k).2 - (subinterval p k).1 = (p.2 - p.1) / N by
      simp only [subinterval]; field_simp [hN0]; ring) ▸ ((div_lt_iff₀
        (Nat.cast_pos.mpr hN_pos)).mpr ((hI_len p hp).2.trans_lt
          (by simpa [mul_comm] using hα_lt))).trans_le (min_le_left _ _)⟩
  obtain ⟨M, hM_map, hM_prop, hM_pair⟩ := placeIntervals_exists hα hβ hirr hN_pos L hL_prop r
  let J : Finset (ℝ × ℝ) := (M.map fun x ↦ x.2.2).toFinset
  have hJ_disj : (J : Set (ℝ × ℝ)).PairwiseDisjoint (fun q ↦ Icc q.1 q.2) :=
    pairwise_lt_toFinset_pairwiseDisjoint (List.pairwise_map.mpr (hM_pair.imp fun h ↦ h))
  have hM_mem_I : ∀ {e}, e ∈ M → e.1.1 ∈ I := fun {e} heM ↦ by
    rcases List.mem_flatMap.mp (hM_map ▸ List.mem_map_of_mem heM) with ⟨p', hp', hpe⟩
    rcases List.mem_map.mp hpe with ⟨_, _, hk'⟩; exact (Prod.mk.inj hk').1 ▸ I.mem_toList.mp hp'
  refine ⟨⋃ q ∈ J, Icc q.1 q.2, ⟨J, fun q hq ↦
      let ⟨x, hxM, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      hx ▸ (hM_prop x hxM).2.2.2.1, hJ_disj, rfl⟩,
    fun y hy ↦ let ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
      let ⟨x, hxM, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      lt_of_lt_of_le (hM_prop x hxM).2.2.1 (hx ▸ hyq).1, ?_, ?_,
    fun _ ⟨y, hyU, h⟩ ↦ h ▸ let ⟨q, hqJ, hyq⟩ := mem_iUnion₂.mp hyU
      let ⟨x, hxM, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp hqJ)
      (hM_prop x hxM).2.2.2.2 ⟨y, hx ▸ hyq, rfl⟩⟩
  · ext θ; simp only [mem_image, mem_iUnion, exists_prop]; constructor
    · rintro ⟨y, ⟨q, hqJ, hyq⟩, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hqJ) with ⟨x, hxM, rfl⟩
      have hp := hM_mem_I hxM; have h1 := (hM_prop x hxM).1; have h2 := (hM_prop x hxM).2.1
      have hb := subinterval_bounds hN_pos (hI_len _ hp).1 x.1.2
      exact ⟨x.1.1, hp, y - (x.2.1 : ℝ) * α, ⟨hb.1.trans (by linarith [hyq.1]),
        le_trans (by linarith [hyq.2]) hb.2⟩, by simp [← nsmul_eq_mul, AddCircle.coe_period]⟩
    · rintro ⟨p, hpI, y, hy_Icc, rfl⟩
      rw [← iUnion_subinterval_Icc hN_pos (hI_len p hpI).1] at hy_Icc
      rcases mem_iUnion.mp hy_Icc with ⟨k, hyk⟩
      have hpkL : (p, k) ∈ L := List.mem_flatMap.mpr
        ⟨p, I.mem_toList.mpr hpI, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
      rcases List.mem_map.mp (hM_map.symm ▸ hpkL) with ⟨x, hxM, hx1⟩
      have h1 : x.2.2.1 = (subinterval p k).1 + (x.2.1 : ℝ) * α := by
        have := (hM_prop x hxM).1; rwa [hx1] at this
      have h2 : x.2.2.2 = (subinterval p k).2 + (x.2.1 : ℝ) * α := by
        have := (hM_prop x hxM).2.1; rwa [hx1] at this
      refine ⟨y + (x.2.1 : ℝ) * α, ⟨x.2.2, List.mem_toFinset.mpr (List.mem_map_of_mem hxM),
        ⟨by linarith [hyk.1], by linarith [hyk.2]⟩⟩, ?_⟩
      rw [AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period,
        smul_zero, add_zero]
  · rw [interior_biUnion_Icc_eq hJ_disj]; intro x₁ hx₁ x₂ hx₂ hcoe
    rcases mem_iUnion₂.mp hx₁ with ⟨q₁, hq₁, hx₁q⟩; rcases mem_iUnion₂.mp hx₂ with ⟨q₂, hq₂, hx₂q⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hq₁) with ⟨e₁, he₁M, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hq₂) with ⟨e₂, he₂M, rfl⟩
    rcases e₁ with ⟨⟨p₁, k₁⟩, m₁, _, _⟩; rcases e₂ with ⟨⟨p₂, k₂⟩, m₂, _, _⟩
    have hp₁I := hM_mem_I he₁M; have hp₂I := hM_mem_I he₂M
    let y₁ := x₁ - (m₁ : ℝ) * α; let y₂ := x₂ - (m₂ : ℝ) * α
    have hy₁_sub : y₁ ∈ Ioo (subinterval p₁ k₁).1 (subinterval p₁ k₁).2 :=
      ⟨by linarith [hx₁q.1, (hM_prop _ he₁M).1], by linarith [hx₁q.2, (hM_prop _ he₁M).2.1]⟩
    have hy₂_sub : y₂ ∈ Ioo (subinterval p₂ k₂).1 (subinterval p₂ k₂).2 :=
      ⟨by linarith [hx₂q.1, (hM_prop _ he₂M).1], by linarith [hx₂q.2, (hM_prop _ he₂M).2.1]⟩
    have hb₁ := subinterval_bounds hN_pos (hI_len p₁ hp₁I).1 k₁
    have hb₂ := subinterval_bounds hN_pos (hI_len p₂ hp₂I).1 k₂
    have hy₁_Ioo : y₁ ∈ Ioo p₁.1 p₁.2 := ⟨hb₁.1.trans_lt hy₁_sub.1, hy₁_sub.2.trans_le hb₁.2⟩
    have hy₂_Ioo : y₂ ∈ Ioo p₂.1 p₂.2 := ⟨hb₂.1.trans_lt hy₂_sub.1, hy₂_sub.2.trans_le hb₂.2⟩
    have hy_coe : (y₁ : AddCircle α) = (y₂ : AddCircle α) := by
      simp [y₁, y₂, ← nsmul_eq_mul, AddCircle.coe_period, hcoe]
    have hp_eq : p₁ = p₂ := by_contra fun hne ↦ (hI_disj hp₁I hp₂I hne).le_bot
      ⟨⟨y₁, Ioo_subset_Icc_self hy₁_Ioo, rfl⟩, ⟨y₂, Ioo_subset_Icc_self hy₂_Ioo, hy_coe.symm⟩⟩
    subst hp_eq
    have hy_eq : y₁ = y₂ := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨hy₁_Ioo.1.le, lt_of_lt_of_le hy₁_Ioo.2 (by linarith [(hI_len p₁ hp₁I).2])⟩
      ⟨hy₂_Ioo.1.le, lt_of_lt_of_le hy₂_Ioo.2 (by linarith [(hI_len p₁ hp₁I).2])⟩).mp hy_coe
    have hk_eq : k₁ = k₂ := by_contra fun hne ↦
      (subinterval_Ioo_disjoint hN_pos (hI_len p₁ hp₁I).1 hne).le_bot ⟨hy₁_sub, hy_eq ▸ hy₂_sub⟩
    subst hk_eq; obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem he₁M
    obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem he₂M
    have hi_eq : i₁ = i₂ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
      (hM_map.symm ▸ hL_nodup)) (a₁ := ⟨i₁, by simpa using hi₁⟩)
      (a₂ := ⟨i₂, by simpa using hi₂⟩) (by simp only [List.getElem_map]; rw [hget₁, hget₂]))
    subst hi_eq; have hm_eq : m₁ = m₂ := congrArg (fun z ↦ z.2.1) (hget₁.symm.trans hget₂)
    subst hm_eq; linarith [hy_eq]

/-- **Single-circle lifting lemma**: for `0 < α, β` with `Irrational (α / β)`, any elementary
`A ⊆ AddCircle α`, measurable `φ : AddCircle α → ℂ`, nonempty open `(u, v)`, and `r : ℝ`, there
exist elementary `U ⊆ (r, ∞)` and measurable `f : ℝ → ℂ` supported in `U` with
`((↑) '' U) = A`, `((↑) '' U : Set (AddCircle β)) ⊆ ((↑) '' Ioo u v)`, `volume U = volume A`, and
`automorphize f = φ` a.e. on `A`. -/
theorem lemFL4_1 {α β : ℝ} [hα : Fact (0 < α)] (hβ : 0 < β) (hirr : Irrational (α / β))
    {A : Set (AddCircle α)} (hA : IsElementaryCircle α A) {φ : AddCircle α → ℂ}
    (hφ : Measurable φ) {u v : ℝ} (huv : u < v) (r : ℝ) :
    ∃ (U : Set ℝ) (f : ℝ → ℂ),
      IsElementaryReal U ∧ U ⊆ Ioi r ∧ Measurable f ∧ Function.support f ⊆ U ∧
      ((↑) : ℝ → AddCircle α) '' U = A ∧
      ((↑) : ℝ → AddCircle β) '' U ⊆ ((↑) : ℝ → AddCircle β) '' Ioo u v ∧
      volume U = volume A ∧ ∀ᵐ θ ∂volume.restrict A,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = φ θ := by
  obtain ⟨U, hU_elem, hU_sub, hU_img, hU_inj, hU_β⟩ := lemFL1_1 hα.out hβ hirr hA huv r
  let U₀ := interior U
  have hU_diff_fin : (U \ U₀).Finite := by
    rcases hU_elem with ⟨J, -, hJ_disj, hU_eq⟩
    rw [hU_eq, show U₀ = ⋃ q ∈ J, Ioo q.1 q.2 by
      dsimp only [U₀]; rw [hU_eq]; exact interior_biUnion_Icc_eq hJ_disj]
    refine (J.finite_toSet.biUnion fun q _ ↦ (Set.finite_singleton q.2).insert q.1).subset ?_
    rintro x ⟨hxU, hxU₀⟩; rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
    refine mem_iUnion₂.mpr ⟨q, hq, by_contra fun hnot ↦ ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hxU₀ (mem_iUnion₂.mpr ⟨q, hq, lt_of_le_of_ne hxq.1 (Ne.symm hnot.1),
      lt_of_le_of_ne hxq.2 hnot.2⟩)
  have hA_diff_null : volume (A \ (((↑) : ℝ → AddCircle α) '' U₀)) = 0 :=
    measure_mono_null (fun θ ⟨hθA, hθU₀⟩ ↦ let ⟨x, hxU, h⟩ := hU_img ▸ hθA
      h ▸ ⟨x, ⟨hxU, fun hx0 ↦ hθU₀ ⟨x, hx0, h⟩⟩, rfl⟩)
      (measure_finite_addCircle (hU_diff_fin.image ((↑) : ℝ → AddCircle α)))
  have hcoe_inj_U₀ : ∀ {x : ℝ} {k : ℤ}, x ∈ U₀ → x + (k : ℝ) * α ∈ U₀ → k = 0 :=
    fun {x k} hx hxk ↦ Int.cast_eq_zero.mp ((mul_eq_zero.mp (by
      have hcoe : ((x + (k : ℝ) * α : ℝ) : AddCircle α) = (x : AddCircle α) := by
        rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
          smul_zero, add_zero]
      linarith [hU_inj hxk hx hcoe])).resolve_right hα.out.ne')
  have hvol_U₀ : volume (((↑) : ℝ → AddCircle α) '' U₀) = volume U₀ :=
    (AddCircle.measure_coe_image_eq_iff isOpen_interior.nullMeasurableSet
      (ne_top_of_le_ne_top hU_elem.measure_ne_top (measure_mono interior_subset))).mpr
      (ae_restrict_of_forall_mem (AddCircle.measurableSet_coe_image isOpen_interior.measurableSet)
        fun _ ⟨x, hxU₀, h⟩ ↦ h ▸ by
          rw [AddCircle.automorphize_indicator_one_coe_eq_encard,
            show {k : ℤ | x + (k : ℝ) * α ∈ U₀} = {0} by
              ext k; simp only [mem_ofPred_eq, mem_singleton_iff]
              exact ⟨fun hk ↦ hcoe_inj_U₀ hxU₀ hk, by rintro rfl; simpa using hxU₀⟩,
            Set.encard_singleton, ENat.toENNReal_one])
  refine ⟨U, U₀.indicator (fun x ↦ φ (x : AddCircle α)), hU_elem, hU_sub,
    (hφ.comp AddCircle.measurable_mk').indicator isOpen_interior.measurableSet,
    Set.support_indicator_subset.trans interior_subset, hU_img, hU_β, ?_, ?_⟩
  · rw [show U = U₀ ∪ (U \ U₀) from (Set.union_sdiff_cancel interior_subset).symm,
      measure_union disjoint_sdiff_self_right
        (hU_elem.measurableSet.diff isOpen_interior.measurableSet),
      hU_diff_fin.measure_zero volume, add_zero, ← hvol_U₀,
      show A = (((↑) : ℝ → AddCircle α) '' U₀) ∪ (A \ (((↑) : ℝ → AddCircle α) '' U₀)) from
        (Set.union_sdiff_cancel (hU_img ▸ image_mono interior_subset)).symm,
      measure_union disjoint_sdiff_self_right (hA.measurableSet.diff
        (AddCircle.measurableSet_coe_image isOpen_interior.measurableSet)),
      hA_diff_null, add_zero]
  · have hae_mem : ∀ᵐ θ ∂volume.restrict A, θ ∈ ((↑) : ℝ → AddCircle α) '' U₀ := by
      rw [ae_iff, Measure.restrict_apply' hA.measurableSet]
      rwa [show {θ | θ ∉ ((↑) : ℝ → AddCircle α) '' U₀} ∩ A =
        A \ (((↑) : ℝ → AddCircle α) '' U₀) by ext; simp [and_comm]]
    filter_upwards [hae_mem] with θ ⟨x, hxU₀, hθ⟩
    rw [← hθ, AddCircle.automorphize_coe_eq_tsum_add_mul]
    exact (tsum_eq_single (0 : ℤ) fun k hk ↦ indicator_of_notMem
      (fun hmem ↦ hk (hcoe_inj_U₀ hxU₀ hmem)) _).trans (by simp [hxU₀])

/-- If `b - a ≤ α` (`[Fact (0 < α)]`), `x ∈ Ioo a b`, `y ∈ Icc a b`, and
`(x : AddCircle α) = (y : AddCircle α)`, then `x = y`. -/
theorem eq_of_coe_Ioo_Icc {α a b x y : ℝ} [Fact (0 < α)] (hlen : b - a ≤ α)
    (hx : x ∈ Ioo a b) (hy : y ∈ Icc a b) (hcoe : (x : AddCircle α) = (y : AddCircle α)) :
    x = y := by
  have hx_ico : x ∈ Ico a (a + α) := ⟨hx.1.le, lt_of_lt_of_le hx.2 (by linarith)⟩
  rcases eq_or_lt_of_le (le_trans hy.2 (by linarith : b ≤ a + α)) with heq | hlt
  · have hy_coe : (y : AddCircle α) = (a : AddCircle α) := by
      rw [heq, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx_ico ⟨le_rfl, by linarith [hx.1, hx.2]⟩).mp
      (hcoe.trans hy_coe)
    linarith [hx.1]
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx_ico ⟨hy.1, hlt⟩).mp hcoe

private lemma circleDecomp {α : ℝ} [Fact (0 < α)] {A : Set (AddCircle α)}
    (hA : IsElementaryCircle α A) (hpos : 0 < volume A) :
    ∃ (part : ℕ → Set (AddCircle α)) (holeU holeV : ℕ → ℝ),
      (∀ n, IsElementaryCircle α (part n)) ∧ (⋃ n, part n) = A ∧
      Pairwise (fun i j ↦ AEDisjoint volume (part i) (part j)) ∧
      (∀ n, holeU n < holeV n ∧ holeV n - holeU n ≤ α ∧
        ((↑) : ℝ → AddCircle α) '' Ioo (holeU n) (holeV n) ⊆ A ∧
        ∀ k < n, Disjoint (((↑) : ℝ → AddCircle α) '' Ioo (holeU n) (holeV n)) (part k)) := by
  rcases hA with ⟨I, hI_len, hI_disj, rfl⟩
  have hp₀ : ∃ p ∈ I, p.1 < p.2 := by_contra fun hnot ↦ by
    push Not at hnot; exact hpos.ne' (measure_finite_addCircle (I.finite_toSet.biUnion fun p hp ↦
      by simp [le_antisymm (hI_len p hp).1 (hnot p hp)]))
  rcases hp₀ with ⟨p₀, hp₀I, hp₀_lt⟩
  let a₀ := p₀.1; let b₀ := p₀.2; let c := a₀ + (b₀ - a₀) / 4
  have hlen₀ : b₀ - a₀ ≤ α := (hI_len p₀ hp₀I).2
  have hac : a₀ < c := by dsimp [c]; linarith
  have hcb : c < b₀ := by dsimp [c]; linarith
  have hdiv_mono : ∀ {m n : ℕ}, m ≤ n → (b₀ - c) / 2 ^ n ≤ (b₀ - c) / 2 ^ m := fun hmn ↦
    div_le_div_of_nonneg_left (sub_nonneg.mpr hcb.le) (by positivity)
      (pow_le_pow_right₀ one_le_two hmn)
  have hdiv_pow (m : ℕ) : (b₀ - c) / 2 ^ m ≤ b₀ - c := by simpa using hdiv_mono (Nat.zero_le m)
  let E : ℝ × ℝ → Set (AddCircle α) := fun q ↦ ((↑) : ℝ → AddCircle α) '' Icc q.1 q.2
  let part : ℕ → Set (AddCircle α)
    | 0 => (⋃ p ∈ I.erase p₀, ((↑) : ℝ → AddCircle α) '' Icc p.1 p.2) ∪
        ((↑) : ℝ → AddCircle α) '' Icc a₀ c
    | n + 1 => ((↑) : ℝ → AddCircle α) ''
        Icc (c + (b₀ - c) / 2 ^ (n + 1)) (c + (b₀ - c) / 2 ^ n)
  let holeU : ℕ → ℝ | 0 => a₀ | _ + 1 => c
  let holeV : ℕ → ℝ | 0 => b₀ | n + 1 => c + (b₀ - c) / 2 ^ n
  have hpart_elem : ∀ n, IsElementaryCircle α (part n) := by
    rintro (_ | n)
    · refine ⟨insert (a₀, c) (I.erase p₀), fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_,
        by simp [part, union_comm]⟩
      · rcases Finset.mem_insert.mp hp with rfl | hpe
        · exact ⟨hac.le, by linarith⟩
        · exact hI_len p (Finset.mem_of_mem_erase hpe)
      · have hsub : E (a₀, c) ⊆ E p₀ := image_mono fun _ hx ↦ ⟨hx.1, hx.2.trans hcb.le⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpe <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hqe
        · exact absurd rfl hpq
        · exact (hI_disj hp₀I (Finset.mem_of_mem_erase hqe)
            (Finset.ne_of_mem_erase hqe).symm).mono_left hsub
        · exact (hI_disj (Finset.mem_of_mem_erase hpe) hp₀I
            (Finset.ne_of_mem_erase hpe)).mono_right hsub
        · exact hI_disj (Finset.mem_of_mem_erase hpe) (Finset.mem_of_mem_erase hqe) hpq
    · have hle : (b₀ - c) / 2 ^ (n + 1) ≤ (b₀ - c) / 2 ^ n := hdiv_mono (Nat.le_succ n)
      have : 0 ≤ (b₀ - c) / 2 ^ (n + 1) := by positivity
      exact isElementaryCircle_coe_image_Icc (by linarith [hle]) (by linarith [hdiv_pow n])
  have hpart_uni : (⋃ n, part n) = ⋃ p ∈ I, E p := by
    refine subset_antisymm (iUnion_subset fun n ↦ ?_) fun θ hθ ↦ ?_
    · rcases n with _ | n
      · exact union_subset (iUnion₂_subset fun p hp ↦ subset_biUnion_of_mem (u := E)
          (Finset.mem_of_mem_erase hp)) ((image_mono (show Icc a₀ c ⊆ Icc p₀.1 p₀.2 from
          fun _ hx ↦ ⟨hx.1, hx.2.trans hcb.le⟩)).trans (subset_biUnion_of_mem (u := E) hp₀I))
      · have : 0 ≤ (b₀ - c) / 2 ^ (n + 1) := by positivity
        exact (image_mono (show Icc (c + (b₀ - c) / 2 ^ (n + 1)) (c + (b₀ - c) / 2 ^ n) ⊆
          Icc p₀.1 p₀.2 from fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hdiv_pow n]⟩)).trans
            (subset_biUnion_of_mem (u := E) hp₀I)
    · rcases mem_iUnion₂.mp hθ with ⟨p, hpI, x, hx, rfl⟩
      by_cases hpp₀ : p = p₀
      · subst hpp₀; rcases le_or_gt x c with hxc | hcx
        · exact mem_iUnion.mpr ⟨0, Or.inr ⟨x, ⟨hx.1, hxc⟩, rfl⟩⟩
        · have hex : ∃ m : ℕ, (b₀ - c) / 2 ^ m < x - c := by
            obtain ⟨N, hN⟩ := exists_nat_gt ((b₀ - c) / (x - c))
            have hN_lt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
            have h1 := (div_lt_iff₀ (sub_pos.mpr hcx)).mp hN
            exact ⟨N, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
          let m := Nat.find hex; have hm_spec : (b₀ - c) / 2 ^ m < x - c := Nat.find_spec hex
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
            have h0 := hm_spec; rw [hm0] at h0; simp at h0; linarith [hx.2]
          have hle_k : x - c ≤ (b₀ - c) / 2 ^ k := not_lt.mp (Nat.find_min hex (by omega : k < m))
          have hspec' : (b₀ - c) / 2 ^ (k + 1) < x - c := by rwa [hk] at hm_spec
          exact mem_iUnion.mpr ⟨k + 1, x, ⟨by linarith, by linarith⟩, rfl⟩
      · exact mem_iUnion.mpr ⟨0, Or.inl (mem_iUnion₂.mpr ⟨p, Finset.mem_erase.mpr ⟨hpp₀, hpI⟩,
          x, hx, rfl⟩)⟩
  have hpart_disj_lt : ∀ {i j : ℕ}, i < j → AEDisjoint volume (part i) (part j) := by
    rintro (_ | j₁) j hij
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      refine measure_mono_null (fun θ ⟨hθ0, hθk⟩ ↦ ?_)
        (measure_singleton_addCircle (a₀ : AddCircle α))
      rcases hθk with ⟨y, hy, rfl⟩; have : 0 < (b₀ - c) / 2 ^ (0 + k + 1) := by positivity
      have hy_Icc : y ∈ Icc a₀ b₀ := ⟨by linarith [hy.1], by linarith [hy.2, hdiv_pow (0 + k)]⟩
      rcases hθ0 with hθ_other | ⟨x, hx, hxy⟩
      · rcases mem_iUnion₂.mp hθ_other with ⟨p, hp, hθp⟩
        exact False.elim ((hI_disj hp₀I (Finset.mem_of_mem_erase hp)
          (Finset.ne_of_mem_erase hp).symm).le_bot ⟨⟨y, hy_Icc, rfl⟩, hθp⟩)
      · rcases eq_or_lt_of_le (le_trans hy_Icc.2 (by linarith : b₀ ≤ a₀ + α)) with heq | hlt
        · rw [mem_singleton_iff, heq, AddCircle.coe_add, AddCircle.coe_period, add_zero]
        · have hxy' := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
            ⟨hy_Icc.1, hlt⟩).mp hxy
          linarith [hx.2, hy.1, hxy']
    · obtain ⟨k', rfl, hle_k'⟩ : ∃ k', j = k' + 1 ∧ j₁ + 1 ≤ k' :=
        match j with | 0 => by omega | k' + 1 => ⟨k', rfl, by omega⟩
      refine measure_mono_null (fun θ ⟨hθ₁, hθ₂⟩ ↦ ?_)
        (measure_singleton_addCircle (((c + (b₀ - c) / 2 ^ (j₁ + 1) : ℝ) : AddCircle α)))
      rcases hθ₁ with ⟨x, hx, rfl⟩; rcases hθ₂ with ⟨y, hy, hyx⟩
      have hpow_le := hdiv_mono hle_k'; have : 0 < (b₀ - c) / 2 ^ (k' + 1) := by positivity
      have hpos_j₁ : 0 ≤ (b₀ - c) / 2 ^ (j₁ + 1) := by positivity
      have hstrict : (b₀ - c) / 2 ^ (j₁ + 1) < (b₀ - c) / 2 ^ j₁ := div_lt_div_of_pos_left
        (sub_pos.mpr hcb) (by positivity) (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self j₁))
      have heq := eq_of_coe_Ioo_Icc hlen₀
        ⟨by linarith [hy.1, hac], by linarith [hy.2, hpow_le, hstrict, hdiv_pow j₁]⟩
        ⟨by linarith [hx.1, hac, hpos_j₁], by linarith [hx.2, hdiv_pow j₁]⟩ hyx
      simp [show x = c + (b₀ - c) / 2 ^ (j₁ + 1) by linarith [hx.1, hy.2, hpow_le, heq]]
  refine ⟨part, holeU, holeV, hpart_elem, hpart_uni, fun i j hij ↦
    lt_or_gt_of_ne hij |>.elim hpart_disj_lt (fun h ↦ (hpart_disj_lt h).symm), fun n ↦ ?_⟩
  rcases n with _ | m
  · exact ⟨hp₀_lt, hlen₀, (image_mono Ioo_subset_Icc_self).trans (subset_biUnion_of_mem (u := E)
      hp₀I), fun _ hk ↦ by omega⟩
  · refine ⟨lt_add_of_pos_right c (by positivity), by linarith [hdiv_pow m],
      (image_mono (show Ioo c (c + (b₀ - c) / 2 ^ m) ⊆ Icc p₀.1 p₀.2 from
        fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, hdiv_pow m]⟩)).trans
        (subset_biUnion_of_mem (u := E) hp₀I), fun k hk ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hθk
    have hx_Ioo : x ∈ Ioo a₀ b₀ := ⟨by linarith [hx.1], by linarith [hx.2, hdiv_pow m]⟩
    rcases k with _ | j
    · rcases hθk with hθ_other | ⟨y, hy, hyx⟩
      · rcases mem_iUnion₂.mp hθ_other with ⟨p, hp, hθp⟩
        exact (hI_disj hp₀I (Finset.mem_of_mem_erase hp)
          (Finset.ne_of_mem_erase hp).symm).le_bot ⟨⟨x, Ioo_subset_Icc_self hx_Ioo, rfl⟩, hθp⟩
      · have heq := eq_of_coe_Ioo_Icc hlen₀ hx_Ioo ⟨hy.1, hy.2.trans hcb.le⟩ hyx.symm
        linarith [hx.1, hy.2, heq]
    · rcases hθk with ⟨y, hy, hyx⟩; have : 0 ≤ (b₀ - c) / 2 ^ (j + 1) := by positivity
      have heq := eq_of_coe_Ioo_Icc hlen₀ hx_Ioo
        ⟨by linarith [hy.1], by linarith [hy.2, hdiv_pow j]⟩ hyx.symm
      have := hdiv_mono (show j + 1 ≤ m by omega); linarith [hx.2, hy.1, heq]

/-- If `Function.support g ⊆ U` (`[Fact (0 < δ)]`) and `θ` lies outside
`((↑) : ℝ → AddCircle δ) '' U`, then `QuotientAddGroup.automorphize` of `g` vanishes at `θ`. -/
theorem automorphize_zero_of_notMem_coe_image {δ : ℝ} [Fact (0 < δ)] {g : ℝ → ℂ}
    {U : Set ℝ} {C : Set (AddCircle δ)} (hsupp : Function.support g ⊆ U)
    (himg : ((↑) : ℝ → AddCircle δ) '' U = C) {θ : AddCircle δ} (hθ : θ ∉ C) :
    QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples δ) g θ = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [AddCircle.automorphize_coe_eq_tsum_add_mul]
  refine (tsum_congr fun k : ℤ ↦ by_contra fun hk ↦ hθ ?_).trans tsum_zero
  exact himg ▸ ⟨x + (k : ℝ) * δ, hsupp hk, by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]⟩

private structure AltStep where (U : Set ℝ) (g : ℝ → ℂ) (M' : ℝ) (V : Set ℝ) (h : ℝ → ℂ) (M : ℝ)

private lemma ae_automorphize_series_restrict {γ : ℝ} [Fact (0 < γ)]
    {S : Set (AddCircle γ)} {part : ℕ → Set (AddCircle γ)} (hpart_uni : (⋃ n, part n) = S)
    (hpart_disj : Pairwise (fun i j ↦ AEDisjoint volume (part i) (part j)))
    (hpart_meas : ∀ n, MeasurableSet (part n)) {P Q : ℕ → Set ℝ} {p q : ℕ → ℝ → ℂ} {Ω : Set ℝ}
    {f : ℝ → ℂ} {φ : AddCircle γ → ℂ} (hΩ_fin : volume Ω ≠ ⊤)
    (hp_supp : ∀ n, Function.support (p n) ⊆ P n) (hq_supp : ∀ n, Function.support (q n) ⊆ Q n)
    (hP_sub : ∀ n, P n ⊆ Ω) (hQ_sub : ∀ n, Q n ⊆ Ω)
    (hf_on_P : ∀ n x, x ∈ P n → f x = p n x) (hf_on_Q : ∀ n x, x ∈ Q n → f x = q n x)
    (hf_out : ∀ x, x ∉ Ω → f x = 0) (hQ_disj : ∀ {i j}, i ≠ j → Disjoint (Q i) (Q j))
    (hPQ_disj : ∀ i j, Disjoint (P i) (Q j)) (hP_img : ∀ n, ((↑) : ℝ → AddCircle γ) '' P n = part n)
    (hΩ_sub : Ω ⊆ ⋃ n, (P n ∪ Q n)) (m : ℕ → ℕ)
    (hQ_avoid : ∀ n k, m n ≤ k → Disjoint (((↑) : ℝ → AddCircle γ) '' Q k) (part n))
    (hp_ae : ∀ n, ∀ᵐ θ ∂volume.restrict (part n),
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) (p n) θ =
        φ θ - ∑ k ∈ Finset.range (m n),
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) (q k) θ) :
    ∀ᵐ θ ∂volume.restrict S,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) f θ = φ θ := by
  have hfin : ∀ {g : ℝ → ℂ}, Function.support g ⊆ Ω → volume (Function.support g) ≠ ⊤ :=
    fun hg ↦ ne_top_of_le_ne_top hΩ_fin (measure_mono hg)
  have hadd_fin : ∀ {g₁ g₂ : ℝ → ℂ}, volume (Function.support g₁) ≠ ⊤ →
      volume (Function.support g₂) ≠ ⊤ → volume (Function.support (g₁ + g₂)) ≠ ⊤ :=
    fun h1 h2 ↦ ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
      ((measure_mono (Function.support_add _ _)).trans (measure_union_le _ _))
  have hae_uni : ∀ {R : AddCircle γ → Prop},
      (∀ᵐ θ ∂volume.restrict (⋃ n, part n), R θ) ↔
        ∀ n, ∀ᵐ θ ∂volume.restrict (part n), R θ := fun {R} ↦ by
    rw [ae_iff, Measure.restrict_apply' (MeasurableSet.iUnion hpart_meas), inter_iUnion,
      measure_iUnion_null_iff]
    exact forall_congr' fun n ↦ by rw [← Measure.restrict_apply' (hpart_meas n), ← ae_iff]
  rw [← hpart_uni, hae_uni]; intro n; let f_sumQ : ℝ → ℂ := ∑ k ∈ Finset.range (m n), q k
  let f_main := p n + f_sumQ; let f_rem := f - f_main
  have h_supp_sumQ : volume (Function.support f_sumQ) ≠ ⊤ := hfin fun x hx ↦ by_contra fun hxΩ ↦
    hx (by simp only [f_sumQ, Finset.sum_apply]; exact Finset.sum_eq_zero fun k _ ↦
      by_contra fun hne ↦ hxΩ (hQ_sub k (hq_supp k hne)))
  have h_supp_main := hadd_fin (hfin ((hp_supp n).trans (hP_sub n))) h_supp_sumQ
  have h_supp_rem : volume (Function.support f_rem) ≠ ⊤ := by
    dsimp only [f_rem]; rw [sub_eq_add_neg]
    exact hadd_fin (hfin fun x hx ↦ by_contra fun h ↦ hx (hf_out x h))
      (by simpa [Function.support_neg] using h_supp_main)
  have hae_split : QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) f =ᵐ[volume]
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) (p n) +
          (∑ k ∈ Finset.range (m n),
            QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) (q k)) +
          QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) f_rem := by
    filter_upwards [AddCircle.ae_automorphize_add_of_support_measure_ne_top (p := γ)
        h_supp_main h_supp_rem,
      AddCircle.ae_automorphize_add_of_support_measure_ne_top (p := γ)
        (hfin ((hp_supp n).trans (hP_sub n))) h_supp_sumQ,
      AddCircle.ae_automorphize_finset_sum_of_support_measure_ne_top (p := γ)
        (Finset.range (m n)) (fun k _ ↦ hfin ((hq_supp k).trans (hQ_sub k)))] with θ h1θ h2θ h3θ
    rw [show f = f_main + f_rem from funext fun x ↦ (add_sub_cancel _ _).symm,
      h1θ, Pi.add_apply, h2θ, Pi.add_apply, h3θ]; simp only [Pi.add_apply]
  have hrem_null : volume ((((↑) : ℝ → AddCircle γ) '' Function.support f_rem) ∩ part n) = 0 := by
    refine measure_mono_null (fun θ ⟨⟨x, hx_rem, hcoe⟩, hθn⟩ ↦ ?_)
      (measure_iUnion_null fun k : {k : ℕ // k ≠ n} ↦ hpart_disj k.2)
    rw [← hcoe] at hθn ⊢
    have hxΩ : x ∈ Ω := by_contra fun hnot ↦ hx_rem (by
      have hp0 : p n x = 0 := by_contra fun hne ↦ hnot (hP_sub n (hp_supp n hne))
      have hq0 : ∀ k ∈ Finset.range (m n), q k x = 0 := fun k _ ↦
        by_contra fun hne ↦ hnot (hQ_sub k (hq_supp k hne))
      simp [f_rem, f_main, f_sumQ, hf_out x hnot, hp0, Finset.sum_apply, Finset.sum_eq_zero hq0])
    rcases mem_iUnion.mp (hΩ_sub hxΩ) with ⟨k, hxk | hxk⟩
    · have hkn : k ≠ n := fun hkn_eq ↦ hx_rem (by
        have hq0 : ∀ j ∈ Finset.range (m n), q j x = 0 := fun j _ ↦
          by_contra fun hne ↦ (hPQ_disj k j).le_bot ⟨hxk, hq_supp j hne⟩
        simp [f_rem, f_main, f_sumQ, hf_on_P k x hxk, hkn_eq, Finset.sum_apply,
          Finset.sum_eq_zero hq0])
      exact mem_iUnion.mpr ⟨⟨k, hkn⟩, hP_img k ▸ ⟨x, hxk, rfl⟩, hθn⟩
    · have hmk : m n ≤ k := not_lt.mp fun hkm ↦ hx_rem (by
        have hp0 : p n x = 0 := by_contra fun hne ↦ (hPQ_disj n k).le_bot ⟨hp_supp n hne, hxk⟩
        have hq_eq : f_sumQ x = q k x := by
          dsimp only [f_sumQ]; rw [Finset.sum_apply]
          exact Finset.sum_eq_single k (fun j _ hjk ↦ by_contra fun hne ↦
            (hQ_disj hjk).le_bot ⟨hq_supp j hne, hxk⟩) fun h ↦
              False.elim (h (Finset.mem_range.mpr hkm))
        simp [f_rem, f_main, hf_on_Q k x hxk, hp0, hq_eq])
      exact False.elim ((hQ_avoid n k hmk).le_bot ⟨⟨x, hxk, rfl⟩, hθn⟩)
  have hrem_ae : ∀ᵐ θ ∂volume.restrict (part n),
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples γ) f_rem θ = 0 := by
    have hae_not : ∀ᵐ θ ∂volume.restrict (part n),
        θ ∉ ((↑) : ℝ → AddCircle γ) '' Function.support f_rem := by
      rw [ae_iff, Measure.restrict_apply' (hpart_meas n)]
      rwa [show {θ | ¬ θ ∉ ((↑) : ℝ → AddCircle γ) '' Function.support f_rem} ∩ part n =
        (((↑) : ℝ → AddCircle γ) '' Function.support f_rem) ∩ part n by ext; simp]
    filter_upwards [hae_not] with θ hθ
    exact automorphize_zero_of_notMem_coe_image subset_rfl rfl hθ
  filter_upwards [ae_restrict_of_ae hae_split, hp_ae n, hrem_ae] with θ h1 h2 h3
  simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 ⊢; rw [h1, h2, h3]; ring

/-- **Double-circle alternating lifting lemma**: for `0 < α, β` with `Irrational (α / β)`,
positive-measure elementary circle sets `A ⊆ AddCircle α` and `B ⊆ AddCircle β`, measurable
target functions `φ : AddCircle α → ℂ` and `ψ : AddCircle β → ℂ`, and `r : ℝ`, there exist a
closed measurable set `Ω ⊆ (r, ∞)` and measurable `f : ℝ → ℂ` supported in `Ω` with
`volume Ω = volume A + volume B`, projecting onto `A` (`automorphize_α f = φ` a.e. on `A`) and
onto `B` (`automorphize_β f = ψ` a.e. on `B`). -/
theorem lemFL1_2 {α β : ℝ} [hα : Fact (0 < α)] [hβ : Fact (0 < β)] (hirr : Irrational (α / β))
    {A : Set (AddCircle α)} {B : Set (AddCircle β)}
    (hA : IsElementaryCircle α A) (hB : IsElementaryCircle β B)
    (hA_pos : 0 < volume A) (hB_pos : 0 < volume B)
    {φ : AddCircle α → ℂ} {ψ : AddCircle β → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (r : ℝ) :
    ∃ (Ω : Set ℝ) (f : ℝ → ℂ),
      IsClosed Ω ∧ MeasurableSet Ω ∧ Ω ⊆ Ioi r ∧ Measurable f ∧ Function.support f ⊆ Ω ∧
      volume Ω = volume A + volume B ∧ ((↑) : ℝ → AddCircle α) '' Ω = A ∧
      (∀ᵐ θ ∂volume.restrict A,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) f θ = φ θ) ∧
      ((↑) : ℝ → AddCircle β) '' Ω = B ∧
      (∀ᵐ θ ∂volume.restrict B,
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) f θ = ψ θ) := by
  obtain ⟨partA, uA, vA, hpartA_elem, hpartA_uni, hpartA_disj, hholeA⟩ := circleDecomp hA hA_pos
  obtain ⟨partB, uB, vB, hpartB_elem, hpartB_uni, hpartB_disj, hholeB⟩ := circleDecomp hB hB_pos
  let StatePred (n : ℕ) (st : ℝ × (AddCircle α → ℂ) × (AddCircle β → ℂ)) : Prop :=
    r + (n : ℝ) ≤ st.1 ∧ Measurable st.2.1 ∧ Measurable st.2.2
  let StepOK (n : ℕ) (st : ℝ × (AddCircle α → ℂ) × (AddCircle β → ℂ)) (s : AltStep) : Prop :=
    (IsElementaryReal s.U ∧ s.U ⊆ Ioi st.1 ∧ (∀ x ∈ s.U, x < s.M') ∧ st.1 + 1 ≤ s.M' ∧
      Measurable s.g ∧ Function.support s.g ⊆ s.U ∧ ((↑) : ℝ → AddCircle α) '' s.U = partA n ∧
      ((↑) : ℝ → AddCircle β) '' s.U ⊆ ((↑) : ℝ → AddCircle β) '' Ioo (uB n) (vB n) ∧
      volume s.U = volume (partA n) ∧
      ∀ᵐ θ ∂volume.restrict (partA n),
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.g θ = φ θ - st.2.1 θ) ∧
    (IsElementaryReal s.V ∧ s.V ⊆ Ioi s.M' ∧ (∀ x ∈ s.V, x < s.M) ∧ s.M' + 1 ≤ s.M ∧
      Measurable s.h ∧ Function.support s.h ⊆ s.V ∧ ((↑) : ℝ → AddCircle β) '' s.V = partB n ∧
      ((↑) : ℝ → AddCircle α) '' s.V ⊆ ((↑) : ℝ → AddCircle α) '' Ioo (uA (n + 1)) (vA (n + 1)) ∧
      volume s.V = volume (partB n) ∧
      ∀ᵐ θ ∂volume.restrict (partB n),
        QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.h θ =
          ψ θ - (st.2.2 θ + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g θ)) ∧
    StatePred (n + 1)
      (s.M, st.2.1 + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.h,
        st.2.2 + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g)
  have step_exists : ∀ n st, StatePred n st → ∃ s, StepOK n st s := fun n st hst ↦ by
    obtain ⟨U, g, hU_elem, hU_sub, hg_meas, hg_supp, hU_img, hU_β, hU_vol, hg_ae⟩ :=
      lemFL4_1 hβ.out hirr (hpartA_elem n) (hφ.sub hst.2.1) (hholeB n).1 st.1
    obtain ⟨M₁, hM₁⟩ := hU_elem.bddAbove; let M' := max (st.1 + 1) (M₁ + 1)
    have hauto_g : Measurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) g) :=
      (AddCircle.stronglyMeasurable_automorphize hg_meas.stronglyMeasurable).measurable
    obtain ⟨V, h, hV_elem, hV_sub, hh_meas, hh_supp, hV_img, hV_α, hV_vol, hh_ae⟩ :=
      lemFL4_1 hα.out (inv_div α β ▸ hirr.inv : Irrational (β / α))
        (hpartB_elem n) (hψ.sub (hst.2.2.add hauto_g)) (hholeA (n + 1)).1 M'
    obtain ⟨M₂, hM₂⟩ := hV_elem.bddAbove; let M := max (M' + 1) (M₂ + 1)
    have hauto_h : Measurable (QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) h) :=
      (AddCircle.stronglyMeasurable_automorphize hh_meas.stronglyMeasurable).measurable
    have hst1 := hst.1
    exact ⟨⟨U, g, M', V, h, M⟩,
      ⟨hU_elem, hU_sub, fun x hx ↦ (hM₁ hx).trans_lt (lt_of_lt_of_le (lt_add_one M₁)
        (le_max_right _ _)), le_max_left _ _, hg_meas, hg_supp, hU_img, hU_β, hU_vol, hg_ae⟩,
      ⟨hV_elem, hV_sub, fun x hx ↦ (hM₂ hx).trans_lt (lt_of_lt_of_le (lt_add_one M₂)
        (le_max_right _ _)), le_max_left _ _, hh_meas, hh_supp, hV_img, hV_α, hV_vol, hh_ae⟩,
      ⟨by push_cast; linarith [le_max_left (st.1 + 1) (M₁ + 1), le_max_left (M' + 1) (M₂ + 1)],
        hst.2.1.add hauto_h, hst.2.2.add hauto_g⟩⟩
  let state : (n : ℕ) → { st : ℝ × (AddCircle α → ℂ) × (AddCircle β → ℂ) // StatePred n st } :=
    Nat.rec ⟨(r, 0, 0), by simp [StatePred, measurable_zero]⟩ fun n prev ↦
      let s := Classical.choose (step_exists n prev.1 prev.2)
      ⟨(s.M, prev.1.2.1 + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) s.h,
        prev.1.2.2 + QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) s.g),
        (Classical.choose_spec (step_exists n prev.1 prev.2)).2.2⟩
  let seq (n : ℕ) : AltStep := Classical.choose (step_exists n (state n).1 (state n).2)
  have hseqU (n : ℕ) := (Classical.choose_spec (step_exists n (state n).1 (state n).2)).1
  have hseqV (n : ℕ) := (Classical.choose_spec (step_exists n (state n).1 (state n).2)).2.1
  have hstate_sum : ∀ n : ℕ, (state n).1.2.1 = (∑ k ∈ Finset.range n,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples α) (seq k).h) ∧
      (state n).1.2.2 = ∑ k ∈ Finset.range n,
      QuotientAddGroup.automorphize (Γ := AddSubgroup.zmultiples β) (seq k).g := fun n ↦ by
    induction n with | zero => exact ⟨rfl, rfl⟩ | succ n ih => exact
      ⟨by change (state n).1.2.1 + _ = _; rw [Finset.sum_range_succ, ih.1],
       by change (state n).1.2.2 + _ = _; rw [Finset.sum_range_succ, ih.2]⟩
  have hstate_mono : ∀ {m n : ℕ}, m ≤ n → (state m).1.1 ≤ (state n).1.1 := fun hmn ↦ by
    induction hmn with | refl => exact le_rfl | @step k _ ih => exact ih.trans (le_of_lt (by
      change (state k).1.1 < (seq k).M; linarith [(hseqU k).2.2.2.1, (hseqV k).2.2.2.1]))
  have hUV_disj : ∀ n, Disjoint (seq n).U (seq n).V := fun n ↦ Set.disjoint_left.mpr fun x hxU hxV ↦
    by linarith [(hseqU n).2.2.1 x hxU, mem_Ioi.mp ((hseqV n).2.1 hxV)]
  have hUV_pair_disj : ∀ {m n : ℕ}, m ≠ n →
      Disjoint ((seq m).U ∪ (seq m).V) ((seq n).U ∪ (seq n).V) := by
    suffices hlt : ∀ {m n : ℕ}, m < n →
        Disjoint ((seq m).U ∪ (seq m).V) ((seq n).U ∪ (seq n).V) from
      fun _ _ hne ↦ lt_or_gt_of_ne hne |>.elim hlt (fun h ↦ (hlt h).symm)
    intro m n hmn; rw [Set.disjoint_left]; intro x hxm hxn
    have hx_lt : x < (state (m + 1)).1.1 := by
      change x < (seq m).M; exact hxm.elim
        (fun h ↦ by linarith [(hseqU m).2.2.1 x h, (hseqV m).2.2.2.1]) ((hseqV m).2.2.1 x)
    have hx_gt : (state n).1.1 < x := hxn.elim (fun h ↦ mem_Ioi.mp ((hseqU n).2.1 h))
      fun h ↦ by linarith [(hseqU n).2.2.2.1, mem_Ioi.mp ((hseqV n).2.1 h)]
    linarith [hstate_mono (Nat.succ_le_of_lt hmn)]
  let Ω := ⋃ n : ℕ, ((seq n).U ∪ (seq n).V)
  let f : ℝ → ℂ := fun x ↦ ∑' n : ℕ, ((seq n).g x + (seq n).h x)
  have hf_term_zero : ∀ {m x}, x ∉ (seq m).U ∪ (seq m).V → (seq m).g x + (seq m).h x = 0 :=
    fun {m x} hm ↦ by
      have hg0 : (seq m).g x = 0 := by_contra fun h ↦ hm (Or.inl ((hseqU m).2.2.2.2.2.1 h))
      have hh0 : (seq m).h x = 0 := by_contra fun h ↦ hm (Or.inr ((hseqV m).2.2.2.2.2.1 h))
      simp [hg0, hh0]
  have hf_at_U : ∀ n x, x ∈ (seq n).U → f x = (seq n).g x := fun n x hxU ↦
    (tsum_eq_single n fun m hm ↦ hf_term_zero fun hx ↦
      (hUV_pair_disj hm.symm).le_bot ⟨Or.inl hxU, hx⟩).trans (by
      have hh0 : (seq n).h x = 0 :=
        by_contra fun h ↦ (hUV_disj n).le_bot ⟨hxU, (hseqV n).2.2.2.2.2.1 h⟩
      simp [hh0])
  have hf_at_V : ∀ n x, x ∈ (seq n).V → f x = (seq n).h x := fun n x hxV ↦
    (tsum_eq_single n fun m hm ↦ hf_term_zero fun hx ↦
      (hUV_pair_disj hm.symm).le_bot ⟨Or.inr hxV, hx⟩).trans (by
      have hg0 : (seq n).g x = 0 :=
        by_contra fun h ↦ (hUV_disj n).le_bot ⟨(hseqU n).2.2.2.2.2.1 h, hxV⟩
      simp [hg0])
  have hf_out : ∀ x, x ∉ Ω → f x = 0 := fun x hxΩ ↦
    (tsum_congr fun n ↦ hf_term_zero fun hx ↦ hxΩ (mem_iUnion.mpr ⟨n, hx⟩)).trans tsum_zero
  have hsub_r : ∀ n, ((seq n).U ∪ (seq n).V) ⊆ Ioi (r + n) := fun n x hx ↦
    hx.elim (fun h ↦ lt_of_le_of_lt (state n).2.1 (mem_Ioi.mp ((hseqU n).2.1 h))) fun h ↦ by
      have hV := mem_Ioi.mp ((hseqV n).2.1 h)
      exact mem_Ioi.mpr (by linarith [(state n).2.1, (hseqU n).2.2.2.1])
  have hΩ_closed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]; intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (x - r); have hx_lt : x < r + (N : ℝ) := by linarith
    have hinter : Ω ∩ Iio (r + N) =
        (⋃ n ∈ Finset.range N, ((seq n).U ∪ (seq n).V)) ∩ Iio (r + N) := by
      ext y; simp only [Ω, mem_inter_iff, mem_iUnion, Finset.mem_range, mem_Iio, exists_prop]
      refine and_congr_left fun hy_lt ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n, by_contra fun hge ↦ ?_, hn⟩,
        fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
      have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr (not_lt.mp hge)
      linarith [mem_Ioi.mp (hsub_r n hn)]
    have hfin_cl : IsClosed (⋃ n ∈ Finset.range N, ((seq n).U ∪ (seq n).V)) :=
      (Finset.range N).finite_toSet.isClosed_biUnion fun n _ ↦
        (hseqU n).1.isClosed.union (hseqV n).1.isClosed
    have hx_mem_cl : x ∈ closure (⋃ n ∈ Finset.range N, ((seq n).U ∪ (seq n).V)) := by
      rw [mem_closure_iff_nhds]; intro t ht
      obtain ⟨y, hy_int, hyΩ⟩ := (mem_closure_iff_nhds.mp hx) (t ∩ Iio (r + N))
        (inter_mem ht (isOpen_Iio.mem_nhds hx_lt))
      have hy_sub : y ∈ Ω ∩ Iio (r + N) := ⟨hyΩ, hy_int.2⟩
      rw [hinter] at hy_sub; exact ⟨y, hy_int.1, hy_sub.1⟩
    rw [hfin_cl.closure_eq] at hx_mem_cl
    rcases mem_iUnion₂.mp hx_mem_cl with ⟨n, _, hn⟩; exact mem_iUnion.mpr ⟨n, hn⟩
  have hPQ_disj_all : ∀ i j, Disjoint (seq i).U (seq j).V := fun i j ↦
    if hij : i = j then hij ▸ hUV_disj i
    else (hUV_pair_disj hij).mono subset_union_left subset_union_right
  have hΩ_vol : volume Ω = volume A + volume B := by
    have hUV_all_disj : Disjoint (⋃ n, (seq n).U) (⋃ n, (seq n).V) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ let ⟨m, hm⟩ := mem_iUnion.mp h1
        let ⟨n, hn⟩ := mem_iUnion.mp h2; (hPQ_disj_all m n).le_bot ⟨hm, hn⟩
    rw [show Ω = (⋃ n, (seq n).U) ∪ (⋃ n, (seq n).V) from iUnion_union_distrib _ _,
      measure_union hUV_all_disj (MeasurableSet.iUnion fun n ↦ (hseqV n).1.measurableSet),
      measure_iUnion (fun _ _ h ↦ (hUV_pair_disj h).mono subset_union_left subset_union_left)
        (fun n ↦ (hseqU n).1.measurableSet),
      measure_iUnion (fun _ _ h ↦ (hUV_pair_disj h).mono subset_union_right subset_union_right)
        (fun n ↦ (hseqV n).1.measurableSet)]
    have hU_vol : ∀ n, volume (seq n).U = volume (partA n) := fun n ↦ (hseqU n).2.2.2.2.2.2.2.2.1
    have hV_vol : ∀ n, volume (seq n).V = volume (partB n) := fun n ↦ (hseqV n).2.2.2.2.2.2.2.2.1
    simp_rw [hU_vol, hV_vol]
    rw [← measure_iUnion₀ hpartA_disj (fun n ↦ (hpartA_elem n).measurableSet.nullMeasurableSet),
      ← measure_iUnion₀ hpartB_disj (fun n ↦ (hpartB_elem n).measurableSet.nullMeasurableSet),
      hpartA_uni, hpartB_uni]
  have hΩ_fin : volume Ω ≠ ⊤ := by
    have hfin : ∀ {γ : ℝ} [Fact (0 < γ)] (S : Set (AddCircle γ)), volume S ≠ ⊤ := fun S ↦
      ne_top_of_le_ne_top (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_ne_top)
        (measure_mono (subset_univ _))
    rw [hΩ_vol]; exact ENNReal.add_ne_top.mpr ⟨hfin A, hfin B⟩
  refine ⟨Ω, f, hΩ_closed, hΩ_closed.measurableSet, iUnion_subset fun n x hx ↦
      lt_of_le_of_lt (by linarith : r ≤ r + n) (mem_Ioi.mp (hsub_r n hx)),
    (StronglyMeasurable.tsum fun n ↦
      ((hseqU n).2.2.2.2.1.add (hseqV n).2.2.2.2.1).stronglyMeasurable).measurable,
    fun x hx ↦ by_contra fun hxΩ ↦ hx (hf_out x hxΩ), hΩ_vol,
    subset_antisymm ?_ (fun θ hθ ↦ ?_), ?_, subset_antisymm ?_ (fun θ hθ ↦ ?_), ?_⟩
  · rintro _ ⟨x, hxΩ, rfl⟩; rcases mem_iUnion.mp hxΩ with ⟨n, hxU | hxV⟩
    · exact hpartA_uni ▸ mem_iUnion.mpr ⟨n, (hseqU n).2.2.2.2.2.2.1 ▸ ⟨x, hxU, rfl⟩⟩
    · exact (hholeA (n + 1)).2.2.1 ((hseqV n).2.2.2.2.2.2.2.1 ⟨x, hxV, rfl⟩)
  · rcases mem_iUnion.mp (hpartA_uni.symm ▸ hθ) with ⟨n, hθn⟩
    rcases (hseqU n).2.2.2.2.2.2.1 ▸ hθn with ⟨x, hxU, rfl⟩
    exact ⟨x, mem_iUnion.mpr ⟨n, Or.inl hxU⟩, rfl⟩
  · exact ae_automorphize_series_restrict hpartA_uni hpartA_disj
      (fun n ↦ (hpartA_elem n).measurableSet) hΩ_fin
      (fun n ↦ (hseqU n).2.2.2.2.2.1) (fun n ↦ (hseqV n).2.2.2.2.2.1)
      (fun n ↦ subset_union_left.trans (subset_iUnion (fun k ↦ (seq k).U ∪ (seq k).V) n))
      (fun n ↦ subset_union_right.trans (subset_iUnion (fun k ↦ (seq k).U ∪ (seq k).V) n))
      hf_at_U hf_at_V hf_out (fun h ↦ (hUV_pair_disj h).mono subset_union_right subset_union_right)
      hPQ_disj_all (fun n ↦ (hseqU n).2.2.2.2.2.2.1) le_rfl id
      (fun n k hnk ↦ ((hholeA (k + 1)).2.2.2 n (Nat.lt_succ_of_le hnk)).mono_left
        (hseqV k).2.2.2.2.2.2.2.1)
      (fun n ↦ by
        have hg_n := (hseqU n).2.2.2.2.2.2.2.2.2
        rw [(hstate_sum n).1] at hg_n; simpa [Finset.sum_apply] using hg_n)
  · rintro _ ⟨x, hxΩ, rfl⟩; rcases mem_iUnion.mp hxΩ with ⟨n, hxU | hxV⟩
    · exact (hholeB n).2.2.1 ((hseqU n).2.2.2.2.2.2.2.1 ⟨x, hxU, rfl⟩)
    · exact hpartB_uni ▸ mem_iUnion.mpr ⟨n, (hseqV n).2.2.2.2.2.2.1 ▸ ⟨x, hxV, rfl⟩⟩
  · rcases mem_iUnion.mp (hpartB_uni.symm ▸ hθ) with ⟨n, hθn⟩
    rcases (hseqV n).2.2.2.2.2.2.1 ▸ hθn with ⟨x, hxV, rfl⟩
    exact ⟨x, mem_iUnion.mpr ⟨n, Or.inr hxV⟩, rfl⟩
  · exact ae_automorphize_series_restrict hpartB_uni hpartB_disj
      (fun n ↦ (hpartB_elem n).measurableSet) hΩ_fin
      (fun n ↦ (hseqV n).2.2.2.2.2.1) (fun n ↦ (hseqU n).2.2.2.2.2.1)
      (fun n ↦ subset_union_right.trans (subset_iUnion (fun k ↦ (seq k).U ∪ (seq k).V) n))
      (fun n ↦ subset_union_left.trans (subset_iUnion (fun k ↦ (seq k).U ∪ (seq k).V) n))
      hf_at_V hf_at_U hf_out (fun h ↦ (hUV_pair_disj h).mono subset_union_left subset_union_left)
      (fun i j ↦ (hPQ_disj_all j i).symm) (fun n ↦ (hseqV n).2.2.2.2.2.2.1)
      (iUnion_mono fun n ↦ union_comm _ _ ▸ le_rfl) Nat.succ
      (fun n k hnk ↦ ((hholeB k).2.2.2 n hnk).mono_left (hseqU k).2.2.2.2.2.2.2.1)
      (fun n ↦ by
        have hh_n := (hseqV n).2.2.2.2.2.2.2.2.2
        rw [(hstate_sum n).2] at hh_n; simpa [Finset.sum_range_succ, add_assoc] using hh_n)

end LiftingLemmas

end Papers.arxiv_2211_16058
end
