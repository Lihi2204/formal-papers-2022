module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Beideman, Karthekeyan
   Chandrasekaran, Weihang Wang, "Approximate minimum cuts and their enumeration",
   arXiv:2211.16747, https://arxiv.org/abs/2211.16747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16747.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uncrossing Lemma and Partition Edge-Counting Bound

This module formalizes Section 1.1 of Beideman, Chandrasekaran, and Wang (`arXiv:2211.16747`):

- The partition cut-counting functional `σ(Y₁, ..., Y_p, W, Z)` (`sigmaVal`),
- Inequality `\eqref{eq:sigma-lower-bound}`: `∑ i, d(Y_i) ≤ σ(Y₁, ..., Y_p, W, Z)`
  (`sum_cutVal_le_sigmaVal`),
- **Lemma 1.1** (, `uncrossing_lemma`), proved unconditionally under
  standard Lean axioms via multiplicity level-set edge counting.

## Main definitions

- `Papers.arxiv_2211_16747.IsUncrossingPartition`: partition of `V` into `p + 2` nonempty parts
  `(Y₁, ..., Y_p, W, Z)`.
- `Papers.arxiv_2211_16747.sigmaVal`: the edge-counting functional `σ(Y, W, Z)`.
- `Papers.arxiv_2211_16747.uncrossingZ`, `Papers.arxiv_2211_16747.uncrossingW`,
  `Papers.arxiv_2211_16747.uncrossingY`: the uncrossing partition sets `Z`, `W`, and `Y_i`.

## Main results

- `Papers.arxiv_2211_16747.sum_cutVal_le_sigmaVal`: Inequality `\eqref{eq:sigma-lower-bound}`.
- `Papers.arxiv_2211_16747.uncrossing_lemma`: Lemma 1.1.
- `Papers.arxiv_2211_16747.uncrossing_lemma_inf`: Lemma 1.1 written with explicit `Finset.inf'`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2211_16747

section SigmaDefinitions

variable {V : Type*}

/-- `(Y, W, Z)` is a partition of `V` into `p + 2` nonempty pairwise disjoint parts covering `V`.
-/
def IsUncrossingPartition {p : ℕ} (Y : Fin p → Finset V) (W Z : Finset V) : Prop :=
  (∀ i : Fin p, (Y i).Nonempty) ∧ W.Nonempty ∧ Z.Nonempty ∧
  Pairwise (fun i j : Fin p ↦ Disjoint (Y i) (Y j)) ∧
  (∀ i : Fin p, Disjoint (Y i) W) ∧
  (∀ i : Fin p, Disjoint (Y i) Z) ∧
  Disjoint W Z ∧
  ∀ v : V, (∃ i : Fin p, v ∈ Y i) ∨ v ∈ W ∨ v ∈ Z

/-- Characterization of `IsUncrossingPartition`. -/
theorem isUncrossingPartition_iff {p : ℕ} {Y : Fin p → Finset V} {W Z : Finset V} :
    IsUncrossingPartition Y W Z ↔
      (∀ i : Fin p, (Y i).Nonempty) ∧ W.Nonempty ∧ Z.Nonempty ∧
      Pairwise (fun i j : Fin p ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i : Fin p, Disjoint (Y i) W) ∧
      (∀ i : Fin p, Disjoint (Y i) Z) ∧
      Disjoint W Z ∧
      ∀ v : V, (∃ i : Fin p, v ∈ Y i) ∨ v ∈ W ∨ v ∈ Z := Iff.rfl

/-- Each part `Y i` of an uncrossing partition is a valid cut (`∅ ≠ Y i ⊂neq V`). -/
theorem IsUncrossingPartition.isCut_part [Fintype V] {p : ℕ} {Y : Fin p → Finset V}
    {W Z : Finset V} (hpart : IsUncrossingPartition Y W Z) (i : Fin p) : IsCut (Y i) := by
  refine isCut_iff.mpr ⟨hpart.1 i, fun huniv ↦ ?_⟩
  obtain ⟨w, hwW⟩ := hpart.2.1
  exact Finset.disjoint_left.mp (hpart.2.2.2.2.1 i) (huniv ▸ Finset.mem_univ w) hwW

/-- An unordered pair `e` connects distinct parts `Y i` and `Y j` (`i ≠ j`). -/
def IsBetweenY {p : ℕ} (Y : Fin p → Finset V) (e : Sym2 V) : Prop :=
  ∃ i j : Fin p, i ≠ j ∧ ∃ u ∈ e, ∃ v ∈ e, u ∈ Y i ∧ v ∈ Y j

/-- An unordered pair `e` has one endpoint in `W` and the other in `Z`. -/
def IsBetweenWZ (W Z : Finset V) (e : Sym2 V) : Prop :=
  (∃ u ∈ e, u ∈ W) ∧ ∃ v ∈ e, v ∈ Z

/-- An unordered pair `e` has one endpoint in `⋃ i, Y i` and the other in `W ∪ Z`. -/
def IsBetweenYAndWZ {p : ℕ} (Y : Fin p → Finset V) (W Z : Finset V) (e : Sym2 V) : Prop :=
  (∃ i : Fin p, ∃ u ∈ e, u ∈ Y i) ∧ ∃ v ∈ e, v ∈ W ∨ v ∈ Z

/-- The edge-counting functional `σ(Y₁, ..., Y_p, W, Z)` from Section 1.1:
`2 (∑_{u ∈ Y_i, v ∈ Y_j, i ≠ j} c(uv) + ∑_{u ∈ W, v ∈ Z} c(uv)) + ∑_{u ∈ ⋃ Y_i, v ∈ W ∪ Z} c(uv)`.
-/
noncomputable def sigmaVal [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {p : ℕ} (Y : Fin p → Finset V) (W Z : Finset V) : ℝ := by
  classical
  exact
    2 * ((∑ e ∈ Finset.univ.filter (fun e ↦ e ∈ G.edgeSet ∧ IsBetweenY Y e), c e) +
         (∑ e ∈ Finset.univ.filter (fun e ↦ e ∈ G.edgeSet ∧ IsBetweenWZ W Z e), c e)) +
    ∑ e ∈ Finset.univ.filter (fun e ↦ e ∈ G.edgeSet ∧ IsBetweenYAndWZ Y W Z e), c e

private noncomputable def ind (P : Prop) : ℕ := by
  classical exact if P then 1 else 0

private lemma ind_eq_one {P : Prop} (h : P) : ind P = 1 := by
  classical
  unfold ind
  simp [h]

private lemma ind_eq_zero {P : Prop} (h : ¬ P) : ind P = 0 := by
  classical
  unfold ind
  simp [h]

private lemma sigmaVal_eq_sum_ind [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    [DecidablePred (· ∈ G.edgeSet)] {p : ℕ} (Y : Fin p → Finset V) (W Z : Finset V) :
    sigmaVal G c Y W Z =
      ∑ e : Sym2 V,
        if e ∈ G.edgeSet then
          ((2 * ind (IsBetweenY Y e) + 2 * ind (IsBetweenWZ W Z e) +
            ind (IsBetweenYAndWZ Y W Z e) : ℕ) : ℝ) * c e
        else 0 := by
  classical
  unfold sigmaVal
  simp only [mul_add, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · simp only [he, true_and, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    by_cases h1 : IsBetweenY Y e <;> by_cases h2 : IsBetweenWZ W Z e <;>
      by_cases h3 : IsBetweenYAndWZ Y W Z e <;>
      simp [ind_eq_one, ind_eq_zero, h1, h2, h3] <;> ring
  · simp [he]

private lemma cutVal_eq_sum_ind [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    [DecidablePred (· ∈ G.edgeSet)] (U : Finset V) :
    cutVal G c U =
      ∑ e : Sym2 V,
        if e ∈ G.edgeSet then (ind (e.Crosses (U : Set V)) : ℝ) * c e else 0 := by
  classical
  rw [cutVal_eq_sum_cutEdges]
  have hsub : cutEdges G U = Finset.univ.filter (fun e ↦ e ∈ G.edgeSet ∧
    e.Crosses (U : Set V)) := by
    ext e; simp [mem_cutEdges_iff]
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · by_cases hcr : e.Crosses (U : Set V)
    · simp [he, hcr, ind_eq_one]
    · simp [he, hcr, ind_eq_zero]
  · simp [he]

private lemma isBetweenY_mk_iff {p : ℕ} {Y : Fin p → Finset V}
    (hdisj : Pairwise fun i j : Fin p ↦ Disjoint (Y i) (Y j)) {x y : V} :
    IsBetweenY Y s(x, y) ↔
      ∃ i j : Fin p, i ≠ j ∧ ((x ∈ Y i ∧ y ∈ Y j) ∨ (y ∈ Y i ∧ x ∈ Y j)) := by
  unfold IsBetweenY
  constructor
  · rintro ⟨i, j, hij, u, hu, v, hv, hui, hvj⟩
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd hvj (Finset.disjoint_left.mp (hdisj hij) hui)
    · exact ⟨i, j, hij, Or.inl ⟨hui, hvj⟩⟩
    · exact ⟨i, j, hij, Or.inr ⟨hui, hvj⟩⟩
    · exact absurd hvj (Finset.disjoint_left.mp (hdisj hij) hui)
  · rintro ⟨i, j, hij, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨i, j, hij, x, Sym2.mem_mk_left x y, y, Sym2.mem_mk_right x y, hx, hy⟩
    · exact ⟨i, j, hij, y, Sym2.mem_mk_right x y, x, Sym2.mem_mk_left x y, hy, hx⟩

private lemma isBetweenWZ_mk_iff {W Z : Finset V} {x y : V} :
    IsBetweenWZ W Z s(x, y) ↔ (x ∈ W ∧ y ∈ Z) ∨ (y ∈ W ∧ x ∈ Z) ∨ (x ∈ W ∧ x ∈ Z) ∨
      (y ∈ W ∧ y ∈ Z) := by
  unfold IsBetweenWZ
  simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  tauto

private lemma isBetweenYAndWZ_mk_iff {p : ℕ} {Y : Fin p → Finset V} {W Z : Finset V} {x y : V} :
    IsBetweenYAndWZ Y W Z s(x, y) ↔
      ((∃ i, x ∈ Y i) ∨ ∃ i, y ∈ Y i) ∧ ((x ∈ W ∨ x ∈ Z) ∨ (y ∈ W ∨ y ∈ Z)) := by
  unfold IsBetweenYAndWZ
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨⟨i, u, rfl | rfl, hui⟩, ⟨v, rfl | rfl, hv⟩⟩ <;> tauto
  · rintro ⟨⟨i, hx⟩ | ⟨i, hy⟩, hx' | hy'⟩
    · exact ⟨⟨i, x, Or.inl rfl, hx⟩, ⟨x, Or.inl rfl, hx'⟩⟩
    · exact ⟨⟨i, x, Or.inl rfl, hx⟩, ⟨y, Or.inr rfl, hy'⟩⟩
    · exact ⟨⟨i, y, Or.inr rfl, hy⟩, ⟨x, Or.inl rfl, hx'⟩⟩
    · exact ⟨⟨i, y, Or.inr rfl, hy⟩, ⟨y, Or.inr rfl, hy'⟩⟩

private lemma edgewise_sigma_ge_sum_cuts {p : ℕ} {Y : Fin p → Finset V} {W Z : Finset V}
    (hpart : IsUncrossingPartition Y W Z) (e : Sym2 V) :
    (∑ i : Fin p, ind (e.Crosses (Y i : Set V))) ≤
      2 * ind (IsBetweenY Y e) + 2 * ind (IsBetweenWZ W Z e) +
        ind (IsBetweenYAndWZ Y W Z e) := by
  classical
  rcases hpart with ⟨_, _, _, hYY, hYW, hYZ, hWZ, hcov⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hsum_card :
        (∑ i : Fin p, ind (s(x, y).Crosses (Y i : Set V))) =
          #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : s(x, y).Crosses (Y i : Set V) <;> simp [ind_eq_one, ind_eq_zero, h]
    rw [hsum_card]
    have hnot_YW : ∀ i v, v ∈ Y i → v ∉ W := fun i v hvi hvW ↦
      Finset.disjoint_left.mp (hYW i) hvi hvW
    have hnot_YZ : ∀ i v, v ∈ Y i → v ∉ Z := fun i v hvi hvZ ↦
      Finset.disjoint_left.mp (hYZ i) hvi hvZ
    have hnot_YY : ∀ i j v, i ≠ j → v ∈ Y i → v ∉ Y j := fun i j v hij hvi hvj ↦
      Finset.disjoint_left.mp (hYY hij) hvi hvj
    rcases hcov x with ⟨ix, hix⟩ | hxW | hxZ <;> rcases hcov y with ⟨iy, hiy⟩ | hyW | hyZ
    · by_cases hxy : ix = iy
      · subst hxy
        have hemp :
            (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ hcr
          rw [Sym2.crosses_mk_iff] at hcr
          rcases hcr with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · have : i = ix := by_contra fun hne ↦ hnot_YY i ix x hne hx hix
            exact hy (this ▸ hiy)
          · have : i = ix := by_contra fun hne ↦ hnot_YY i ix y hne hy hiy
            exact hx (this ▸ hix)
        rw [hemp, Finset.card_empty]; omega
      · have hsub :
            (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ⊆ {ix, iy} := by
          intro i hi
          rw [Finset.mem_filter, Sym2.crosses_mk_iff] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hi.2 with ⟨hx, _⟩ | ⟨hy, _⟩
          · left; exact by_contra fun hne ↦ hnot_YY i ix x hne hx hix
          · right; exact by_contra fun hne ↦ hnot_YY i iy y hne hy hiy
        have hle2 : #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ≤ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hbet : IsBetweenY Y s(x, y) :=
          (isBetweenY_mk_iff hYY).mpr ⟨ix, iy, hxy, Or.inl ⟨hix, hiy⟩⟩
        rw [ind_eq_one hbet]; omega
    · have hsub :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ⊆ {ix} := by
        intro i hi
        rw [Finset.mem_filter, Sym2.crosses_mk_iff] at hi
        rw [Finset.mem_singleton]
        rcases hi.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact by_contra fun hne ↦ hnot_YY i ix x hne hx hix
        · exact absurd hyW (hnot_YW i y hy)
      have hle1 : #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hbet : IsBetweenYAndWZ Y W Z s(x, y) :=
        isBetweenYAndWZ_mk_iff.mpr ⟨Or.inl ⟨ix, hix⟩, Or.inr (Or.inl hyW)⟩
      rw [ind_eq_one hbet]; omega
    · have hsub :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ⊆ {ix} := by
        intro i hi
        rw [Finset.mem_filter, Sym2.crosses_mk_iff] at hi
        rw [Finset.mem_singleton]
        rcases hi.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact by_contra fun hne ↦ hnot_YY i ix x hne hx hix
        · exact absurd hyZ (hnot_YZ i y hy)
      have hle1 : #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hbet : IsBetweenYAndWZ Y W Z s(x, y) :=
        isBetweenYAndWZ_mk_iff.mpr ⟨Or.inl ⟨ix, hix⟩, Or.inr (Or.inr hyZ)⟩
      rw [ind_eq_one hbet]; omega
    · have hsub :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ⊆ {iy} := by
        intro i hi
        rw [Finset.mem_filter, Sym2.crosses_mk_iff] at hi
        rw [Finset.mem_singleton]
        rcases hi.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact absurd hxW (hnot_YW i x hx)
        · exact by_contra fun hne ↦ hnot_YY i iy y hne hy hiy
      have hle1 : #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hbet : IsBetweenYAndWZ Y W Z s(x, y) :=
        isBetweenYAndWZ_mk_iff.mpr ⟨Or.inr ⟨iy, hiy⟩, Or.inl (Or.inl hxW)⟩
      rw [ind_eq_one hbet]; omega
    · have hemp :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hcr
        rw [Sym2.crosses_mk_iff] at hcr
        rcases hcr with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hnot_YW i x hx hxW
        · exact hnot_YW i y hy hyW
      rw [hemp, Finset.card_empty]; omega
    · have hemp :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hcr
        rw [Sym2.crosses_mk_iff] at hcr
        rcases hcr with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hnot_YW i x hx hxW
        · exact hnot_YZ i y hy hyZ
      rw [hemp, Finset.card_empty]; omega
    · have hsub :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ⊆ {iy} := by
        intro i hi
        rw [Finset.mem_filter, Sym2.crosses_mk_iff] at hi
        rw [Finset.mem_singleton]
        rcases hi.2 with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact absurd hxZ (hnot_YZ i x hx)
        · exact by_contra fun hne ↦ hnot_YY i iy y hne hy hiy
      have hle1 : #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hbet : IsBetweenYAndWZ Y W Z s(x, y) :=
        isBetweenYAndWZ_mk_iff.mpr ⟨Or.inr ⟨iy, hiy⟩, Or.inl (Or.inr hxZ)⟩
      rw [ind_eq_one hbet]; omega
    · have hemp :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hcr
        rw [Sym2.crosses_mk_iff] at hcr
        rcases hcr with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hnot_YZ i x hx hxZ
        · exact hnot_YW i y hy hyW
      rw [hemp, Finset.card_empty]; omega
    · have hemp :
          (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (Y i : Set V)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hcr
        rw [Sym2.crosses_mk_iff] at hcr
        rcases hcr with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hnot_YZ i x hx hxZ
        · exact hnot_YZ i y hy hyZ
      rw [hemp, Finset.card_empty]; omega

/-- **Inequality (1)** (`\eqref{eq:sigma-lower-bound}`): for any partition `(Y₁, ..., Y_p, W, Z)`
of `V` and nonnegative edge costs `c`, `∑ i, d(Y_i) ≤ σ(Y₁, ..., Y_p, W, Z)`. -/
theorem sum_cutVal_le_sigmaVal [Fintype V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {p : ℕ} {Y : Fin p → Finset V} {W Z : Finset V}
    (hpart : IsUncrossingPartition Y W Z) :
    ∑ i : Fin p, cutVal G c (Y i) ≤ sigmaVal G c Y W Z := by
  classical
  simp_rw [cutVal_eq_sum_ind]
  rw [Finset.sum_comm, sigmaVal_eq_sum_ind]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · simp only [he, ↓reduceIte, ← Finset.sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (edgewise_sigma_ge_sum_cuts hpart e)) (hc e he)
  · simp [he]

end SigmaDefinitions

section UncrossingLemma

variable {V : Type*}

/-- The zero-multiplicity set `Z := ⋂ i, (A i)ᶜ` of vertices outside all `A i`. -/
noncomputable def uncrossingZ [Fintype V] {p : ℕ} (A : Fin p → Finset V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∀ i : Fin p, v ∉ A i

/-- Membership characterization of `uncrossingZ A`. -/
theorem mem_uncrossingZ_iff [Fintype V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    v ∈ uncrossingZ A ↔ ∀ i : Fin p, v ∉ A i := by
  classical
  unfold uncrossingZ
  simp

/-- The overlap set `W := ⋃_{i < j} (A i ∩ A j)` of vertices in at least two sets `A i`. -/
def uncrossingW [DecidableEq V] {p : ℕ} (A : Fin p → Finset V) : Finset V :=
  (Finset.univ.filter fun q : Fin p × Fin p ↦ q.1 < q.2).biUnion fun q ↦ A q.1 ∩ A q.2

/-- Membership characterization of `uncrossingW A`. -/
theorem mem_uncrossingW_iff [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    v ∈ uncrossingW A ↔ ∃ i j : Fin p, i < j ∧ v ∈ A i ∧ v ∈ A j := by
  unfold uncrossingW
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    Prod.exists]

/-- Symmetric membership characterization of `uncrossingW A`: membership in two distinct `A i`. -/
theorem mem_uncrossingW_iff_ne [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    v ∈ uncrossingW A ↔ ∃ i j : Fin p, i ≠ j ∧ v ∈ A i ∧ v ∈ A j := by
  rw [mem_uncrossingW_iff]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩; exact ⟨i, j, ne_of_lt hij, hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hi, hj⟩
    · exact ⟨j, i, hgt, hj, hi⟩

/-- The exclusive part `Y i := A i \ W` for each `i : Fin p`. -/
def uncrossingY [DecidableEq V] {p : ℕ} (A : Fin p → Finset V) (i : Fin p) : Finset V :=
  A i \ uncrossingW A

/-- Membership characterization of `uncrossingY A i`. -/
theorem mem_uncrossingY_iff [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {i : Fin p} {v : V} :
    v ∈ uncrossingY A i ↔ v ∈ A i ∧ ∀ j : Fin p, j ≠ i → v ∉ A j := by
  unfold uncrossingY
  rw [Finset.mem_sdiff, mem_uncrossingW_iff_ne]
  constructor
  · rintro ⟨hvi, hnot⟩
    exact ⟨hvi, fun j hji hvj ↦ hnot ⟨i, j, hji.symm, hvi, hvj⟩⟩
  · rintro ⟨hvi, hall⟩
    refine ⟨hvi, fun ⟨a, b, hab, hva, hvb⟩ ↦ ?_⟩
    by_cases hai : a = i
    · exact hall b (hai ▸ hab.symm) hvb
    · exact hall a hai hva

private def mult [DecidableEq V] {p : ℕ} (A : Fin p → Finset V) (v : V) : ℕ :=
  #(Finset.univ.filter fun i : Fin p ↦ v ∈ A i)

private def levelSet [Fintype V] [DecidableEq V] {p : ℕ} (A : Fin p → Finset V) (r : ℕ) :
    Finset V :=
  Finset.univ.filter fun v ↦ r ≤ mult A v

private lemma mem_levelSet_iff [Fintype V] [DecidableEq V] {p : ℕ} {A : Fin p → Finset V}
    {r : ℕ} {v : V} : v ∈ levelSet A r ↔ r ≤ mult A v := by
  unfold levelSet
  simp

private lemma mult_eq_zero_iff [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    mult A v = 0 ↔ ∀ i : Fin p, v ∉ A i := by
  unfold mult
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private lemma two_le_mult_iff [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    2 ≤ mult A v ↔ v ∈ uncrossingW A := by
  unfold mult
  rw [Nat.succ_le_iff, Finset.one_lt_card, mem_uncrossingW_iff_ne]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    rw [Finset.mem_filter] at hi hj
    exact ⟨i, j, hij, hi.2, hj.2⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hij⟩

private lemma mult_eq_one_iff [DecidableEq V] {p : ℕ} {A : Fin p → Finset V} {v : V} :
    mult A v = 1 ↔ ∃ i : Fin p, v ∈ uncrossingY A i := by
  constructor
  · intro h1
    have hpos : 0 < #(Finset.univ.filter fun i : Fin p ↦ v ∈ A i) := by
      unfold mult at h1; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hi
    refine ⟨i, mem_uncrossingY_iff.mpr ⟨hi.2, fun j hji hvj ↦ ?_⟩⟩
    have h2 : 2 ≤ mult A v :=
      two_le_mult_iff.mpr (mem_uncrossingW_iff_ne.mpr ⟨i, j, hji.symm, hi.2, hvj⟩)
    omega
  · rintro ⟨i, hvi⟩
    rw [mem_uncrossingY_iff] at hvi
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ v ∈ A j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hvj ↦ by_contra fun hne ↦ hvi.2 j hne hvj, fun h ↦ h ▸ hvi.1⟩
    unfold mult
    rw [hfilt, Finset.card_singleton]

private lemma mult_le_p [DecidableEq V] {p : ℕ} (A : Fin p → Finset V) (v : V) :
    mult A v ≤ p := by
  unfold mult
  calc #(Finset.univ.filter fun i : Fin p ↦ v ∈ A i)
      ≤ #(Finset.univ : Finset (Fin p)) := Finset.card_filter_le _ _
    _ = p := Fintype.card_fin p

private lemma card_sdiff_ge_sub {α : Type*} [DecidableEq α] (s t : Finset α) :
    #s - #t ≤ #(s \ t) := by
  have h1 : #s ≤ #(s \ t ∪ t) := Finset.card_le_card fun x hx ↦
    if hxt : x ∈ t then Finset.mem_union_right _ hxt
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
  have h2 := h1.trans (Finset.card_union_le (s \ t) t)
  omega

private lemma sum_levelSet_crosses_eq [Fintype V] [DecidableEq V] {p : ℕ}
    (A : Fin p → Finset V) {x y : V} (hle : mult A y ≤ mult A x) :
    (∑ r ∈ Finset.Icc 3 p, ind (s(x, y).Crosses (levelSet A r : Set V))) =
      mult A x - max 2 (mult A y) := by
  classical
  have hsum :
      (∑ r ∈ Finset.Icc 3 p, ind (s(x, y).Crosses (levelSet A r : Set V))) =
        #((Finset.Icc 3 p).filter fun r ↦ s(x, y).Crosses (levelSet A r : Set V)) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : s(x, y).Crosses (levelSet A r : Set V) <;> simp [ind_eq_one, ind_eq_zero, h]
  have hfilt :
      ((Finset.Icc 3 p).filter fun r ↦ s(x, y).Crosses (levelSet A r : Set V)) =
        Finset.Icc (max 2 (mult A y) + 1) (mult A x) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Sym2.crosses_mk_iff, Finset.mem_coe,
      mem_levelSet_iff]
    have hxp : mult A x ≤ p := mult_le_p A x
    omega
  rw [hsum, hfilt, Nat.card_Icc]
  omega

private lemma edgewise_uncrossing_ordered [Fintype V] [DecidableEq V] {p : ℕ}
    (A : Fin p → Finset V) {x y : V} (hle : mult A y ≤ mult A x) :
    2 * ind (IsBetweenY (uncrossingY A) s(x, y)) +
      2 * ind (IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y)) +
      ind (IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y)) +
      (∑ r ∈ Finset.Icc 3 p, ind (s(x, y).Crosses (levelSet A r : Set V))) ≤
        ∑ i : Fin p, ind (s(x, y).Crosses (A i : Set V)) := by
  classical
  let Kx : Finset (Fin p) := Finset.univ.filter fun i ↦ x ∈ A i
  let Ky : Finset (Fin p) := Finset.univ.filter fun i ↦ y ∈ A i
  have hKx : #Kx = mult A x := by
    unfold mult Kx; congr 1
  have hKy : #Ky = mult A y := by
    unfold mult Ky; congr 1
  have hrhs_eq :
      (∑ i : Fin p, ind (s(x, y).Crosses (A i : Set V))) = #(Kx \ Ky) + #(Ky \ Kx) := by
    have hcard :
        (∑ i : Fin p, ind (s(x, y).Crosses (A i : Set V))) =
          #(Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (A i : Set V)) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : s(x, y).Crosses (A i : Set V) <;> simp [ind_eq_one, ind_eq_zero, h]
    have hunion :
        (Finset.univ.filter fun i : Fin p ↦ s(x, y).Crosses (A i : Set V)) =
          (Kx \ Ky) ∪ (Ky \ Kx) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.crosses_mk_iff,
        Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Kx, Ky]
    have hdisj : Disjoint (Kx \ Ky) (Ky \ Kx) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hcard, hunion, Finset.card_union_of_disjoint hdisj]
  rw [sum_levelSet_crosses_eq A hle, hrhs_eq]
  have hdiff_ge : mult A x - mult A y ≤ #(Kx \ Ky) := by
    rw [← hKx, ← hKy]
    exact card_sdiff_ge_sub Kx Ky
  -- Helper lemmas classifying `x` and `y` by their multiplicities
  have hZ_iff : ∀ v, v ∈ uncrossingZ A ↔ mult A v = 0 := fun v ↦
    mem_uncrossingZ_iff.trans mult_eq_zero_iff.symm
  have hW_iff : ∀ v, v ∈ uncrossingW A ↔ 2 ≤ mult A v := fun _ ↦ two_le_mult_iff.symm
  have hY_iff : ∀ v, (∃ i, v ∈ uncrossingY A i) ↔ mult A v = 1 := fun _ ↦ mult_eq_one_iff.symm
  have hY_disj : Pairwise fun i j : Fin p ↦ Disjoint (uncrossingY A i) (uncrossingY A j) :=
    fun i j hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦
      (mem_uncrossingY_iff.mp hvi).2 j hij.symm (mem_uncrossingY_iff.mp hvj).1
  by_cases hx0 : mult A x = 0
  · have hy0 : mult A y = 0 := by omega
    have h1 : ¬ IsBetweenY (uncrossingY A) s(x, y) := by
      rw [isBetweenY_mk_iff hY_disj]; rintro ⟨i, j, _, ⟨hx, _⟩ | ⟨hy, _⟩⟩
      · have := (hY_iff x).mp ⟨i, hx⟩; omega
      · have := (hY_iff y).mp ⟨i, hy⟩; omega
    have h2 : ¬ IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y) := by
      rw [isBetweenWZ_mk_iff]
      rintro (⟨hxW, _⟩ | ⟨hyW, _⟩ | ⟨hxW, _⟩ | ⟨hyW, _⟩)
      · have := (hW_iff x).mp hxW; omega
      · have := (hW_iff y).mp hyW; omega
      · have := (hW_iff x).mp hxW; omega
      · have := (hW_iff y).mp hyW; omega
    have h3 : ¬ IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) := by
      rw [isBetweenYAndWZ_mk_iff]; rintro ⟨hxY | hyY, _⟩
      · have := (hY_iff x).mp hxY; omega
      · have := (hY_iff y).mp hyY; omega
    rw [ind_eq_zero h1, ind_eq_zero h2, ind_eq_zero h3]; omega
  · by_cases hx1 : mult A x = 1
    · have h1notW : ∀ v, mult A v ≤ 1 → v ∉ uncrossingW A := fun v hv hvW ↦ by
        have := (hW_iff v).mp hvW; omega
      have h2 : ¬ IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y) := by
        rw [isBetweenWZ_mk_iff]
        rintro (⟨hxW, _⟩ | ⟨hyW, _⟩ | ⟨hxW, _⟩ | ⟨hyW, _⟩)
        · exact h1notW x (by omega) hxW
        · exact h1notW y (by omega) hyW
        · exact h1notW x (by omega) hxW
        · exact h1notW y (by omega) hyW
      by_cases hy0 : mult A y = 0
      · have h1 : ¬ IsBetweenY (uncrossingY A) s(x, y) := by
          rw [isBetweenY_mk_iff hY_disj]; rintro ⟨i, j, _, ⟨_, hy⟩ | ⟨hy, _⟩⟩
          · have := (hY_iff y).mp ⟨j, hy⟩; omega
          · have := (hY_iff y).mp ⟨i, hy⟩; omega
        have h3_le : ind (IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y))
            ≤ 1 := by
          by_cases h : IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) <;>
            simp [ind_eq_one, ind_eq_zero, h]
        rw [ind_eq_zero h1, ind_eq_zero h2]; omega
      · have hy1 : mult A y = 1 := by omega
        have h3 : ¬ IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) := by
          rw [isBetweenYAndWZ_mk_iff]
          rintro ⟨_, (hxW | hxZ) | (hyW | hyZ)⟩
          · exact h1notW x (by omega) hxW
          · have := (hZ_iff x).mp hxZ; omega
          · exact h1notW y (by omega) hyW
          · have := (hZ_iff y).mp hyZ; omega
        rw [ind_eq_zero h2, ind_eq_zero h3]
        obtain ⟨ix, hix⟩ := (hY_iff x).mpr hx1
        obtain ⟨iy, hiy⟩ := (hY_iff y).mpr hy1
        by_cases hixiy : ix = iy
        · subst hixiy
          have h1 : ¬ IsBetweenY (uncrossingY A) s(x, y) := by
            rw [isBetweenY_mk_iff hY_disj]; rintro ⟨i, j, hij, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
            · have hi : i = ix := by_contra fun hne ↦
                (mem_uncrossingY_iff.mp hix).2 i hne (mem_uncrossingY_iff.mp hx).1
              have hj : j = ix := by_contra fun hne ↦
                (mem_uncrossingY_iff.mp hiy).2 j hne (mem_uncrossingY_iff.mp hy).1
              exact hij (hi.trans hj.symm)
            · have hi : i = ix := by_contra fun hne ↦
                (mem_uncrossingY_iff.mp hiy).2 i hne (mem_uncrossingY_iff.mp hy).1
              have hj : j = ix := by_contra fun hne ↦
                (mem_uncrossingY_iff.mp hix).2 j hne (mem_uncrossingY_iff.mp hx).1
              exact hij (hi.trans hj.symm)
          rw [ind_eq_zero h1]; omega
        · have hix_mem : ix ∈ Kx \ Ky := by
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, (mem_uncrossingY_iff.mp hix).1⟩,
              fun h ↦ (mem_uncrossingY_iff.mp hiy).2 ix hixiy h.2⟩
          have hiy_mem : iy ∈ Ky \ Kx := by
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, (mem_uncrossingY_iff.mp hiy).1⟩,
              fun h ↦ (mem_uncrossingY_iff.mp hix).2 iy (Ne.symm hixiy) h.2⟩
          have h1_le : ind (IsBetweenY (uncrossingY A) s(x, y)) ≤ 1 := by
            by_cases h : IsBetweenY (uncrossingY A) s(x, y) <;>
              simp [ind_eq_one, ind_eq_zero, h]
          have hcx : 1 ≤ #(Kx \ Ky) := Finset.card_pos.mpr ⟨ix, hix_mem⟩
          have hcy : 1 ≤ #(Ky \ Kx) := Finset.card_pos.mpr ⟨iy, hiy_mem⟩
          omega
    · have hx2 : 2 ≤ mult A x := by omega
      have h1 : ¬ IsBetweenY (uncrossingY A) s(x, y) := by
        rw [isBetweenY_mk_iff hY_disj]; rintro ⟨i, j, _, ⟨hx, _⟩ | ⟨_, hx⟩⟩
        · have := (hY_iff x).mp ⟨i, hx⟩; omega
        · have := (hY_iff x).mp ⟨j, hx⟩; omega
      by_cases hy0 : mult A y = 0
      · have h3 : ¬ IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) := by
          rw [isBetweenYAndWZ_mk_iff]; rintro ⟨hxY | hyY, _⟩
          · have := (hY_iff x).mp hxY; omega
          · have := (hY_iff y).mp hyY; omega
        have h2_le : ind (IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y)) ≤ 1 := by
          by_cases h : IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y) <;>
            simp [ind_eq_one, ind_eq_zero, h]
        rw [ind_eq_zero h1, ind_eq_zero h3]; omega
      · by_cases hy1 : mult A y = 1
        · have h2 : ¬ IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y) := by
            rw [isBetweenWZ_mk_iff]
            rintro (⟨_, hyZ⟩ | ⟨_, hxZ⟩ | ⟨_, hxZ⟩ | ⟨_, hyZ⟩)
            · have := (hZ_iff y).mp hyZ; omega
            · have := (hZ_iff x).mp hxZ; omega
            · have := (hZ_iff x).mp hxZ; omega
            · have := (hZ_iff y).mp hyZ; omega
          have h3_le :
              ind (IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y)) ≤
                1 := by
            by_cases h : IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) <;>
              simp [ind_eq_one, ind_eq_zero, h]
          rw [ind_eq_zero h1, ind_eq_zero h2]; omega
        · have hy2 : 2 ≤ mult A y := by omega
          have h2 : ¬ IsBetweenWZ (uncrossingW A) (uncrossingZ A) s(x, y) := by
            rw [isBetweenWZ_mk_iff]
            rintro (⟨_, hyZ⟩ | ⟨_, hxZ⟩ | ⟨_, hxZ⟩ | ⟨_, hyZ⟩)
            · have := (hZ_iff y).mp hyZ; omega
            · have := (hZ_iff x).mp hxZ; omega
            · have := (hZ_iff x).mp hxZ; omega
            · have := (hZ_iff y).mp hyZ; omega
          have h3 : ¬ IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) s(x, y) := by
            rw [isBetweenYAndWZ_mk_iff]; rintro ⟨hxY | hyY, _⟩
            · have := (hY_iff x).mp hxY; omega
            · have := (hY_iff y).mp hyY; omega
          rw [ind_eq_zero h1, ind_eq_zero h2, ind_eq_zero h3]; omega

private lemma edgewise_uncrossing_ineq [Fintype V] [DecidableEq V] {p : ℕ}
    (A : Fin p → Finset V) (e : Sym2 V) :
    2 * ind (IsBetweenY (uncrossingY A) e) +
      2 * ind (IsBetweenWZ (uncrossingW A) (uncrossingZ A) e) +
      ind (IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) e) +
      (∑ r ∈ Finset.Icc 3 p, ind (e.Crosses (levelSet A r : Set V))) ≤
        ∑ i : Fin p, ind (e.Crosses (A i : Set V)) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases le_total (mult A y) (mult A x) with hle | hle
    · exact edgewise_uncrossing_ordered A hle
    · rw [Sym2.eq_swap]
      exact edgewise_uncrossing_ordered A hle

private lemma isUncrossingPartition_uncrossing [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {R U : Finset V} (hR_ne : R.Nonempty) (hUV : U ≠ Finset.univ)
    {u : Fin p → V} (hu_mem : ∀ i, u i ∈ U \ R)
    {A : Fin p → Finset V}
    (hAmin : ∀ i : Fin p, IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ)
    (huniq : ∀ i : Fin p, u i ∈ A i ∧ ∀ j : Fin p, j ≠ i → u i ∉ A j) :
    IsUncrossingPartition (uncrossingY A) (uncrossingW A) (uncrossingZ A) := by
  have hAmin' : ∀ i : Fin p, IsMinTerminalCut G c Uᶜ (((Finset.univ.image u) ∪ R) \ {u i}) (A i) :=
    fun i ↦ by simpa only [compl_compl] using (hAmin i).compl
  have hUc_sub : ∀ i : Fin p, Uᶜ ⊆ A i := fun i ↦ (hAmin' i).terminal.subset
  have hSR_disj : ∀ i : Fin p, Disjoint (A i) (((Finset.univ.image u) ∪ R) \ {u i}) :=
    fun i ↦ (hAmin' i).terminal.disjoint
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨u i, mem_uncrossingY_iff.mpr (huniq i)⟩
  · obtain ⟨v, hv⟩ : Uᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
      exact hUV
    exact ⟨v, mem_uncrossingW_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      hUc_sub ⟨0, by omega⟩ hv, hUc_sub ⟨1, by omega⟩ hv⟩⟩
  · obtain ⟨r, hrR⟩ := hR_ne
    refine ⟨r, mem_uncrossingZ_iff.mpr fun i hri ↦ ?_⟩
    have hr_ne : r ≠ u i := fun h ↦ (Finset.mem_sdiff.mp (hu_mem i)).2 (h ▸ hrR)
    have hr_mem : r ∈ ((Finset.univ.image u) ∪ R) \ {u i} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hrR,
        fun h ↦ hr_ne (Finset.mem_singleton.mp h)⟩
    exact Finset.disjoint_left.mp (hSR_disj i) hri hr_mem
  · intro i j hij
    exact Finset.disjoint_left.mpr fun v hvi hvj ↦
      (mem_uncrossingY_iff.mp hvi).2 j hij.symm (mem_uncrossingY_iff.mp hvj).1
  · intro i
    exact Finset.disjoint_left.mpr fun v hvi hvW ↦ (Finset.mem_sdiff.mp hvi).2 hvW
  · intro i
    exact Finset.disjoint_left.mpr fun v hvi hvZ ↦
      mem_uncrossingZ_iff.mp hvZ i (mem_uncrossingY_iff.mp hvi).1
  · exact Finset.disjoint_left.mpr fun v hvW hvZ ↦ by
      rcases mem_uncrossingW_iff.mp hvW with ⟨i, _, _, hvi, _⟩
      exact mem_uncrossingZ_iff.mp hvZ i hvi
  · intro v
    by_cases h0 : mult A v = 0
    · exact Or.inr (Or.inr (mem_uncrossingZ_iff.mpr (mult_eq_zero_iff.mp h0)))
    · by_cases h1 : mult A v = 1
      · exact Or.inl (mult_eq_one_iff.mp h1)
      · exact Or.inr (Or.inl (two_le_mult_iff.mp (by omega)))

private lemma cutVal_le_levelSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {p : ℕ} {R U : Finset V} {u : Fin p → V} (hu_mem : ∀ i, u i ∈ U \ R)
    {A : Fin p → Finset V}
    (hAmin : ∀ i : Fin p, IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ)
    (huniq : ∀ i : Fin p, u i ∈ A i ∧ ∀ j : Fin p, j ≠ i → u i ∉ A j)
    {r : ℕ} (hr2 : 2 ≤ r) (hrp : r ≤ p) (i : Fin p) :
    cutVal G c (A i) ≤ cutVal G c (levelSet A r) := by
  have hAmin' : ∀ j : Fin p, IsMinTerminalCut G c Uᶜ (((Finset.univ.image u) ∪ R) \ {u j}) (A j) :=
    fun j ↦ by simpa only [compl_compl] using (hAmin j).compl
  have hAi_min := hAmin' i
  refine hAi_min.le (isTerminalCut_iff.mpr
    ⟨hAi_min.terminal.source_nonempty, hAi_min.terminal.sink_nonempty, fun v hv ↦ ?_,
      Finset.disjoint_left.mpr fun v hvL hvSR ↦ ?_⟩)
  · rw [mem_levelSet_iff]
    have hall : ∀ j : Fin p, v ∈ A j := fun j ↦ (hAmin' j).terminal.subset hv
    have hmp : mult A v = p := by
      unfold mult
      rw [Finset.filter_true_of_mem fun j _ ↦ hall j, Finset.card_univ, Fintype.card_fin]
    omega
  · rw [mem_levelSet_iff] at hvL
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hvSR).1 with hvS | hvR
    · rcases Finset.mem_image.mp hvS with ⟨k, _, rfl⟩
      have hmk : mult A (u k) = 1 :=
        mult_eq_one_iff.mpr ⟨k, mem_uncrossingY_iff.mpr (huniq k)⟩
      omega
    · have hm0 : mult A v = 0 := mult_eq_zero_iff.mpr fun j hvj ↦ by
        have hv_ne : v ≠ u j := fun h ↦ (Finset.mem_sdiff.mp (hu_mem j)).2 (h ▸ hvR)
        have hmem : v ∈ ((Finset.univ.image u) ∪ R) \ {u j} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvR,
            fun h ↦ hv_ne (Finset.mem_singleton.mp h)⟩
        exact Finset.disjoint_left.mp (hAmin' j).terminal.disjoint hvj hmem
      omega

/-- **Lemma 1.1** (, Kamidoi–Yoshida–Nagamochi 2007 /
Chandrasekaran–Chekuri 2020): given `p ≥ 2` minimum `((S ∪ R) \ {u_i}, Uᶜ)`-terminal cuts
`((A i)ᶜ, A i)` with `u_i ∈ A_i \ ⋃_{j ≠ i} A_j`, the family `(Y₁, ..., Y_p, W, Z)` partitions `V`
into `p + 2` nonempty parts and satisfies `σ(Y₁, ..., Y_p, W, Z) ≤ d(A_i) + d(A_j)` for all
distinct `i, j ∈ Fin p`. -/
theorem uncrossing_lemma [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {p : ℕ} (hp : 2 ≤ p)
    {R U : Finset V} (hR_ne : R.Nonempty) (hUV : U ≠ Finset.univ)
    {u : Fin p → V} (hu_mem : ∀ i, u i ∈ U \ R)
    {A : Fin p → Finset V}
    (hAmin : ∀ i : Fin p, IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ)
    (huniq : ∀ i : Fin p, u i ∈ A i ∧ ∀ j : Fin p, j ≠ i → u i ∉ A j) :
    IsUncrossingPartition (uncrossingY A) (uncrossingW A) (uncrossingZ A) ∧
      ∀ i j : Fin p, i ≠ j →
        sigmaVal G c (uncrossingY A) (uncrossingW A) (uncrossingZ A) ≤
          cutVal G c (A i) + cutVal G c (A j) := by
  classical
  refine ⟨isUncrossingPartition_uncrossing hp hR_ne hUV hu_mem hAmin huniq, fun a b hab ↦ ?_⟩
  have hedge : ∀ e : Sym2 V,
      (if e ∈ G.edgeSet then
        ((2 * ind (IsBetweenY (uncrossingY A) e) +
          2 * ind (IsBetweenWZ (uncrossingW A) (uncrossingZ A) e) +
          ind (IsBetweenYAndWZ (uncrossingY A) (uncrossingW A) (uncrossingZ A) e) : ℕ) : ℝ) * c e
      else 0) +
      (∑ r ∈ Finset.Icc 3 p,
        if e ∈ G.edgeSet then (ind (e.Crosses (levelSet A r : Set V)) : ℝ) * c e else 0) ≤
      ∑ i : Fin p,
        if e ∈ G.edgeSet then (ind (e.Crosses (A i : Set V)) : ℝ) * c e else 0 := by
    intro e
    by_cases he : e ∈ G.edgeSet
    · simp only [he, ↓reduceIte, ← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (edgewise_uncrossing_ineq A e)) (hc e he)
    · simp [he]
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Sym2 V))) ↦ hedge e
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc 3 p),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin p)))] at hsum
  simp_rw [← sigmaVal_eq_sum_ind, ← cutVal_eq_sum_ind] at hsum
  have hL_ge :
      ∑ i ∈ (Finset.univ : Finset (Fin p)) \ {a, b}, cutVal G c (A i) ≤
        ∑ r ∈ Finset.Icc 3 p, cutVal G c (levelSet A r) := by
    have hab_sub : ({a, b} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_ab : #({a, b} : Finset (Fin p)) = 2 := Finset.card_pair hab
    by_cases hne : ((Finset.univ : Finset (Fin p)) \ {a, b}).Nonempty
    · let M := ((Finset.univ : Finset (Fin p)) \ {a, b}).sup' hne fun i ↦ cutVal G c (A i)
      have hcard_eq : #((Finset.univ : Finset (Fin p)) \ {a, b}) = #(Finset.Icc 3 p) := by
        rw [Finset.card_sdiff_of_subset hab_sub, Finset.card_univ, Fintype.card_fin, hcard_ab,
          Nat.card_Icc]
        omega
      have h1 :
          ∑ i ∈ (Finset.univ : Finset (Fin p)) \ {a, b}, cutVal G c (A i) ≤
            #((Finset.univ : Finset (Fin p)) \ {a, b}) • M :=
        Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ Finset.le_sup' (fun k ↦ cutVal G c (A k)) hi
      have h2 :
          #(Finset.Icc 3 p) • M ≤ ∑ r ∈ Finset.Icc 3 p, cutVal G c (levelSet A r) := by
        refine Finset.card_nsmul_le_sum _ _ _ fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        exact Finset.sup'_le hne _ fun i _ ↦
          cutVal_le_levelSet hu_mem hAmin huniq (by omega) hr.2 i
      exact h1.trans (hcard_eq ▸ h2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : #((Finset.univ : Finset (Fin p)) \ {a, b}) = 0 := by
        rw [hne, Finset.card_empty]
      rw [Finset.card_sdiff_of_subset hab_sub, Finset.card_univ, Fintype.card_fin,
        hcard_ab] at hcard0
      have hIcc0 : Finset.Icc 3 p = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hne, hIcc0]
  have hsplit :
      ∑ i : Fin p, cutVal G c (A i) =
        (∑ i ∈ (Finset.univ : Finset (Fin p)) \ {a, b}, cutVal G c (A i)) +
          (cutVal G c (A a) + cutVal G c (A b)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin p))),
      Finset.sum_pair hab, add_comm]
  linarith

/-- **Lemma 1.1** expressed with the explicit finite minimum
`min {d(A_i) + d(A_j) : i ≠ j}`. -/
theorem uncrossing_lemma_inf [Fintype V] [DecidableEq V] (G : SimpleGraph V) {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) {p : ℕ} (hp : 2 ≤ p)
    {R U : Finset V} (hR_ne : R.Nonempty) (hUV : U ≠ Finset.univ)
    {u : Fin p → V} (hu_mem : ∀ i, u i ∈ U \ R)
    {A : Fin p → Finset V}
    (hAmin : ∀ i : Fin p, IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ)
    (huniq : ∀ i : Fin p, u i ∈ A i ∧ ∀ j : Fin p, j ≠ i → u i ∉ A j) :
    IsUncrossingPartition (uncrossingY A) (uncrossingW A) (uncrossingZ A) ∧
      sigmaVal G c (uncrossingY A) (uncrossingW A) (uncrossingZ A) ≤
        ((Finset.univ : Finset (Fin p)).offDiag).inf'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
            Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
          (fun q ↦ cutVal G c (A q.1) + cutVal G c (A q.2)) := by
  obtain ⟨hpart, hle⟩ := uncrossing_lemma G hc hp hR_ne hUV hu_mem hAmin huniq
  refine ⟨hpart, Finset.le_inf' _ _ fun q hq ↦ ?_⟩
  exact hle q.1 q.2 (Finset.mem_offDiag.mp hq).2.2

end UncrossingLemma

end Papers.arxiv_2211_16747
