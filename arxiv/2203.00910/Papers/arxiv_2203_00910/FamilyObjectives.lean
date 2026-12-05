module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00910.Defs

/-!
# Indexed-Family Objectives and Mean Pairwise Distance

This module provides indexed-family variants (`a : Fin n → X`) of the classical, cutoff,
empty-option, and mean-pairwise-distance functionals for `arXiv:2203.00910v1`, bridging to the
`Finset X` formulations in `Defs.lean` when `Function.Injective a` and faithfully supporting
examples and lemmas in Sections 4, 5, and 7 where repeated point coordinates appear.

## Main declarations

* `Papers.arxiv_2203_00910.familyBarycenterObj`, `familyOptVal`, `familyOptSol`: classical
  barycenter objective and solution set on an indexed point family `a : Fin n → X`.
* `Papers.arxiv_2203_00910.familyCutoffObj`, `familyCutoffOptVal`, `familyCutoffOptSol`: cutoff
  objective and solution set on `a : Fin n → X`.
* `Papers.arxiv_2203_00910.familyEmptyObj`, `familyEmptyOptVal`, `familyEmptyOptSol`: extended
  empty-option objective and solution set on `a : Fin n → X`.
* `Papers.arxiv_2203_00910.familyMpd`, `familyMpdNorm`: mean pairwise cutoff distance on
  `a : Fin n → X`.
* `Papers.arxiv_2203_00910.familyBarycenterObj_of_injective`,
  `familyCutoffObj_of_injective`, `familyEmptyObj_of_injective`: exact equality with the
  `Finset X` objectives when all points in the family are pairwise distinct.

## Source correspondence

Corresponds to `MSS_Location_problems.tex` (`arXiv:2203.00910v1`):

* Section 4, Examples 1–2: repeated point
  coordinates in finite families `a₁, ..., aₙ`.
* Section 5, Definition 22 and Lemma 27: indexed family formulation
  of $\mpd(\mathcal{A})$ and repeated coordinates for $0 < \varepsilon < C / 2$.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Finset Metric Set

namespace Papers.arxiv_2203_00910

section FamilyObjectives

variable {X : Type*} [MetricSpace X]

/-- Classical barycenter objective on an indexed family `a : Fin n → X`:
$\sum_{i=1}^n d(x, a_i)^q$. -/
noncomputable def familyBarycenterObj {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) : ℝ :=
  ∑ i : Fin n, dist x (a i) ^ q

lemma familyBarycenterObj_def {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) :
    familyBarycenterObj q a x = ∑ i : Fin n, dist x (a i) ^ q := by
  rfl

lemma familyBarycenterObj_nonneg {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) :
    0 ≤ familyBarycenterObj q a x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg q

/-- Optimal value $\mathcal{Z}^*(a)$ of the classical barycenter problem on `a : Fin n → X`. -/
noncomputable def familyOptVal {n : ℕ} (q : ℝ) (a : Fin n → X) : ℝ :=
  ⨅ x : X, familyBarycenterObj q a x

lemma familyOptVal_def {n : ℕ} (q : ℝ) (a : Fin n → X) :
    familyOptVal q a = ⨅ x : X, familyBarycenterObj q a x := by
  rfl

/-- Optimal solution set $\mathcal{X}^*(a)$ of the classical barycenter problem on
`a : Fin n → X`. -/
def familyOptSol {n : ℕ} (q : ℝ) (a : Fin n → X) : Set X :=
  {x : X | ∀ y : X, familyBarycenterObj q a x ≤ familyBarycenterObj q a y}

@[simp]
lemma mem_familyOptSol_iff {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) :
    x ∈ familyOptSol q a ↔ ∀ y : X, familyBarycenterObj q a x ≤ familyBarycenterObj q a y := by
  rfl

/-- Cutoff barycenter objective on an indexed family `a : Fin n → X`:
$\sum_{i=1}^n \min\{d(x, a_i)^q, C\}$. -/
noncomputable def familyCutoffObj {n : ℕ} (q C : ℝ) (a : Fin n → X) (x : X) : ℝ :=
  ∑ i : Fin n, min (dist x (a i) ^ q) C

lemma familyCutoffObj_def {n : ℕ} (q C : ℝ) (a : Fin n → X) (x : X) :
    familyCutoffObj q C a x = ∑ i : Fin n, min (dist x (a i) ^ q) C := by
  rfl

lemma familyCutoffObj_nonneg {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (a : Fin n → X) (x : X) :
    0 ≤ familyCutoffObj q C a x :=
  Finset.sum_nonneg fun _ _ ↦ le_min (Real.rpow_nonneg dist_nonneg q) hC

lemma familyCutoffObj_le_familyBarycenterObj {n : ℕ} (q C : ℝ) (a : Fin n → X) (x : X) :
    familyCutoffObj q C a x ≤ familyBarycenterObj q a x :=
  Finset.sum_le_sum fun _ _ ↦ min_le_left _ _

/-- Optimal value $\mathcal{Z}_C^*(a)$ of the cutoff barycenter problem on `a : Fin n → X`. -/
noncomputable def familyCutoffOptVal {n : ℕ} (q C : ℝ) (a : Fin n → X) : ℝ :=
  ⨅ x : X, familyCutoffObj q C a x

lemma familyCutoffOptVal_def {n : ℕ} (q C : ℝ) (a : Fin n → X) :
    familyCutoffOptVal q C a = ⨅ x : X, familyCutoffObj q C a x := by
  rfl

/-- Optimal solution set $\mathcal{X}_C^*(a)$ of the cutoff barycenter problem on
`a : Fin n → X`. -/
def familyCutoffOptSol {n : ℕ} (q C : ℝ) (a : Fin n → X) : Set X :=
  {x : X | ∀ y : X, familyCutoffObj q C a x ≤ familyCutoffObj q C a y}

@[simp]
lemma mem_familyCutoffOptSol_iff {n : ℕ} (q C : ℝ) (a : Fin n → X) (x : X) :
    x ∈ familyCutoffOptSol q C a ↔
      ∀ y : X, familyCutoffObj q C a x ≤ familyCutoffObj q C a y := by
  rfl

/-- Extended empty-option objective $f_{C,\alpha}(x, a)$ on `Option X` for `a : Fin n → X`. -/
noncomputable def familyEmptyObj {n : ℕ} (q C α : ℝ) (a : Fin n → X) (x : Option X) : ℝ :=
  ∑ i : Fin n, emptyDistPow q C α x (some (a i))

lemma familyEmptyObj_def {n : ℕ} (q C α : ℝ) (a : Fin n → X) (x : Option X) :
    familyEmptyObj q C α a x = ∑ i : Fin n, emptyDistPow q C α x (some (a i)) := by
  rfl

@[simp]
lemma familyEmptyObj_none {n : ℕ} (q C α : ℝ) (a : Fin n → X) :
    familyEmptyObj q C α a none = (n : ℝ) * (α * C) := by
  simp [familyEmptyObj]

@[simp]
lemma familyEmptyObj_some {n : ℕ} (q C α : ℝ) (a : Fin n → X) (x : X) :
    familyEmptyObj q C α a (some x) = familyCutoffObj q C a x := by
  simp [familyEmptyObj, familyCutoffObj]

lemma familyEmptyObj_nonneg {n : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ)
    (a : Fin n → X) (x : Option X) :
    0 ≤ familyEmptyObj q C α a x := by
  cases x with
  | none =>
    rw [familyEmptyObj_none]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hα hC)
  | some x =>
    rw [familyEmptyObj_some]
    exact familyCutoffObj_nonneg hC q a x

/-- Optimal value $\mathcal{Z}_{C,\alpha}^*(a)$ on `a : Fin n → X`. -/
noncomputable def familyEmptyOptVal {n : ℕ} (q C α : ℝ) (a : Fin n → X) : ℝ :=
  ⨅ x : Option X, familyEmptyObj q C α a x

lemma familyEmptyOptVal_def {n : ℕ} (q C α : ℝ) (a : Fin n → X) :
    familyEmptyOptVal q C α a = ⨅ x : Option X, familyEmptyObj q C α a x := by
  rfl

/-- Optimal solution set $\mathcal{X}_{C,\alpha}^*(a)$ on `Option X` for `a : Fin n → X`. -/
def familyEmptyOptSol {n : ℕ} (q C α : ℝ) (a : Fin n → X) : Set (Option X) :=
  {x : Option X | ∀ y : Option X, familyEmptyObj q C α a x ≤ familyEmptyObj q C α a y}

@[simp]
lemma mem_familyEmptyOptSol_iff {n : ℕ} (q C α : ℝ) (a : Fin n → X) (x : Option X) :
    x ∈ familyEmptyOptSol q C α a ↔
      ∀ y : Option X, familyEmptyObj q C α a x ≤ familyEmptyObj q C α a y := by
  rfl

/-- Mean pairwise cutoff distance $\mpd(a) = \frac{1}{n(n-1)} \sum_{i,j} d_C^q(a_i, a_j)$ on an
indexed family `a : Fin n → X` (for $n \ge 2$). -/
noncomputable def familyMpd {n : ℕ} (q C : ℝ) (a : Fin n → X) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j)

lemma familyMpd_def {n : ℕ} (q C : ℝ) (a : Fin n → X) :
    familyMpd q C a =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j) := by
  rfl

/-- Normalized mean pairwise distance $\mpd_C(a) = \mpd(a) / C$. -/
noncomputable def familyMpdNorm {n : ℕ} (q C : ℝ) (a : Fin n → X) : ℝ :=
  familyMpd q C a / C

lemma familyMpdNorm_def {n : ℕ} (q C : ℝ) (a : Fin n → X) :
    familyMpdNorm q C a = familyMpd q C a / C := by
  rfl

lemma familyMpd_nonneg {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (a : Fin n → X) :
    0 ≤ familyMpd q C a := by
  rw [familyMpd_def]
  refine mul_nonneg (inv_nonneg.mpr ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ cutoffDistPow_nonneg hC q _ _

lemma familyMpd_le_cutoff {n : ℕ} (hn : 1 < n) {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (a : Fin n → X) :
    familyMpd q C a ≤ C := by
  rw [familyMpd_def]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_trans zero_lt_one hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn0 hn1
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j) ≤
        ((n : ℝ) * ((n : ℝ) - 1)) * C := by
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, cutoffDistPow q C (a i) (a j) ≤ ((n : ℝ) - 1) * C := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        cutoffDistPow_self hq hC, zero_add]
      calc
        ∑ j ∈ Finset.univ.erase i, cutoffDistPow q C (a i) (a j) ≤
            ∑ _j ∈ Finset.univ.erase i, C :=
          Finset.sum_le_sum fun _ _ ↦ cutoffDistPow_le_cutoff q C _ _
        _ = ((Finset.univ.erase i).card : ℝ) * C := by simp
        _ = ((n : ℝ) - 1) * C := by
          have hc : (Finset.univ.erase i).card + 1 = n := by
            simpa using Finset.card_erase_add_one (Finset.mem_univ i)
          have hcr : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 :=
            eq_sub_of_add_eq (by exact_mod_cast hc)
          rw [hcr]
    calc
      ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j) ≤
          ∑ _i : Fin n, ((n : ℝ) - 1) * C := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((n : ℝ) * ((n : ℝ) - 1)) * C := by simp [mul_assoc]
  calc
    ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, cutoffDistPow q C (a i) (a j) ≤
        ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * (((n : ℝ) * ((n : ℝ) - 1)) * C) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden.le)
    _ = C := by field_simp [hden.ne']

section InfBounds

private lemma bddBelow_familyBarycenterObj {n : ℕ} (q : ℝ) (a : Fin n → X) :
    BddBelow (range (familyBarycenterObj q a)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact familyBarycenterObj_nonneg q a x⟩

private lemma bddBelow_familyCutoffObj {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ) (a : Fin n → X) :
    BddBelow (range (familyCutoffObj q C a)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact familyCutoffObj_nonneg hC q a x⟩

private lemma bddBelow_familyEmptyObj {n : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (q : ℝ)
    (a : Fin n → X) :
    BddBelow (range (familyEmptyObj q C α a)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact familyEmptyObj_nonneg hC hα q a x⟩

lemma familyOptVal_le_familyBarycenterObj {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) :
    familyOptVal q a ≤ familyBarycenterObj q a x :=
  ciInf_le (bddBelow_familyBarycenterObj q a) x

lemma familyCutoffOptVal_le_familyCutoffObj {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    (a : Fin n → X) (x : X) :
    familyCutoffOptVal q C a ≤ familyCutoffObj q C a x :=
  ciInf_le (bddBelow_familyCutoffObj hC q a) x

lemma familyEmptyOptVal_le_familyEmptyObj {n : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (q : ℝ) (a : Fin n → X) (x : Option X) :
    familyEmptyOptVal q C α a ≤ familyEmptyObj q C α a x :=
  ciInf_le (bddBelow_familyEmptyObj hC hα q a) x

lemma mem_familyOptSol_iff_eq_familyOptVal {n : ℕ} (q : ℝ) (a : Fin n → X) (x : X) :
    x ∈ familyOptSol q a ↔ familyBarycenterObj q a x = familyOptVal q a := by
  have _ : Nonempty X := ⟨x⟩
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (familyOptVal_le_familyBarycenterObj q a x)
  · intro hx y
    rw [hx]
    exact familyOptVal_le_familyBarycenterObj q a y

lemma mem_familyCutoffOptSol_iff_eq_familyCutoffOptVal {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    (a : Fin n → X) (x : X) :
    x ∈ familyCutoffOptSol q C a ↔ familyCutoffObj q C a x = familyCutoffOptVal q C a := by
  have _ : Nonempty X := ⟨x⟩
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (familyCutoffOptVal_le_familyCutoffObj hC q a x)
  · intro hx y
    rw [hx]
    exact familyCutoffOptVal_le_familyCutoffObj hC q a y

lemma mem_familyEmptyOptSol_iff_eq_familyEmptyOptVal {n : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (q : ℝ) (a : Fin n → X) (x : Option X) :
    x ∈ familyEmptyOptSol q C α a ↔ familyEmptyObj q C α a x = familyEmptyOptVal q C α a := by
  constructor
  · intro hx
    exact le_antisymm (le_ciInf hx) (familyEmptyOptVal_le_familyEmptyObj hC hα q a x)
  · intro hx y
    rw [hx]
    exact familyEmptyOptVal_le_familyEmptyObj hC hα q a y

end InfBounds

section Bridges

variable [DecidableEq X]

lemma familyBarycenterObj_of_injective {n : ℕ} (q : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) (x : X) :
    familyBarycenterObj q a x = barycenterObj q (Finset.univ.image a) x := by
  classical
  rw [familyBarycenterObj_def, barycenterObj_def, Finset.sum_image (fun i _ j _ h ↦ ha h)]

lemma familyCutoffObj_of_injective {n : ℕ} (q C : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) (x : X) :
    familyCutoffObj q C a x = cutoffObj q C (Finset.univ.image a) x := by
  classical
  rw [familyCutoffObj_def, cutoffObj_def, Finset.sum_image (fun i _ j _ h ↦ ha h)]

lemma familyEmptyObj_of_injective {n : ℕ} (q C α : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) (x : Option X) :
    familyEmptyObj q C α a x = emptyObj q C α (Finset.univ.image a) x := by
  classical
  rw [familyEmptyObj_def, emptyObj_def, Finset.sum_image (fun i _ j _ h ↦ ha h)]

lemma familyOptVal_of_injective {n : ℕ} (q : ℝ) {a : Fin n → X} (ha : Function.Injective a) :
    familyOptVal q a = optVal q (Finset.univ.image a) := by
  rw [familyOptVal_def, optVal_def]
  congr 1
  ext x
  exact familyBarycenterObj_of_injective q ha x

lemma familyCutoffOptVal_of_injective {n : ℕ} (q C : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) :
    familyCutoffOptVal q C a = cutoffOptVal q C (Finset.univ.image a) := by
  rw [familyCutoffOptVal_def, cutoffOptVal_def]
  congr 1
  ext x
  exact familyCutoffObj_of_injective q C ha x

lemma familyEmptyOptVal_of_injective {n : ℕ} (q C α : ℝ) {a : Fin n → X}
    (ha : Function.Injective a) :
    familyEmptyOptVal q C α a = emptyOptVal q C α (Finset.univ.image a) := by
  rw [familyEmptyOptVal_def, emptyOptVal_def]
  congr 1
  ext x
  exact familyEmptyObj_of_injective q C α ha x

end Bridges

end FamilyObjectives

end Papers.arxiv_2203_00910
