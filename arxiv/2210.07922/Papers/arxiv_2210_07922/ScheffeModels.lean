module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haosheng Jiang, Jiali Chen, and Chongqi
   Zhang (listed in arXiv metadata as Hao-sheng Jiang, Jia-li Chen, Chong-qi Zhang), "Constructing
   K-optimal designs for different Scheffe models", arXiv:2210.07922 (template.tex),
   https://arxiv.org/abs/2210.07922. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated, adapted, and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import TauCeti.Analysis.Convex.StdSimplex
public import PaperLib.Statistics.OptimalDesign.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/-!
# Scheffé Mixture Models and Simplex Design Regions

Mixture design regions, canonical simplex point sets, and polynomial regression models from
Sections 1–2 of Haosheng Jiang, Jiali Chen, and Chongqi Zhang, *Constructing $K$-optimal designs
for different Scheffé models* (`arXiv:2210.07922v1`, `template.tex`,
lines 114–257).

## Main declarations

* `PairIdx`, `card_pairIdx`, `card_pairIdx_eq_choose`, `Scheffe2Idx`, `card_scheffe2Idx`,
  `card_scheffe2Idx_eq_choose`.
* `stdSimplexSet`, `mem_stdSimplexSet_iff`, `convex_stdSimplexSet`, `isCompact_stdSimplexSet`,
  `stdSimplexEquiv`, `simplexVertex`, `simplexMidpoint`, `simplexCentroid`, `scheffe2Lattice`,
  `scheffe2Point`, `scheffe2LatticeEquiv`, `simplexLattice`, `simplexLattice_one`,
  `simplexLattice_two`, `simplexLatticeEquiv`, `simplexCentroidPoint`, `simplexCentroidPoints`,
  `simplexCentroidPointsEquiv`, `card_simplexCentroidPoints`.
* `scheffe1Map`, `scheffe2Map`, `firstOrderPoly`, `firstOrderScheffe`,
  `firstOrderPoly_eq_firstOrderScheffe`, `sq_eq_sub_sum_ne`, `secondOrderPoly`,
  `secondOrderScheffe`, `secondOrderPoly_eq_secondOrderScheffe`,
  `secondOrderScheffe_paper_coeff_counterexample`, `simplexCentroidMap`, `simplexCentroidPoly`,
  `simplexCentroidPoly_eq_zero_on_simplexCentroidPoints_iff`,
  `infoMatrix_simplexCentroidMap_posDef_of_subset_support`.

## Source correspondence

- ,  (`template.tex` lines 120–132): `stdSimplexSet`,
  `mem_stdSimplexSet_iff`, `stdSimplexSet_eq_setOf_mem_Icc`, `convex_stdSimplexSet`,
  `stdSimplexEquiv`.
-  (`template.tex` lines 186–200, 248–256): `PairIdx`, `Scheffe2Idx`,
  `simplexVertex`, `simplexMidpoint`, `simplexCentroid`, `scheffe2Lattice`, `simplexLattice`,
  `simplexLattice_one`, `simplexLattice_two`, `ncard_simplexLattice_three_three`,
  `simplexCentroidPoint`, `simplexCentroidPoints`, `simplexCentroidPointsEquiv`,
  `card_simplexCentroidPoints`, `simplexCentroidMap`, `simplexCentroidPoly`,
  `infoMatrix_simplexCentroidMap_posDef_of_subset_support`.
- – (`template.tex` lines 215–246): `scheffe1Map`, `firstOrderPoly`,
  `firstOrderScheffe`, `firstOrderPoly_eq_firstOrderScheffe`, `sq_eq_sub_sum_ne`, `scheffe2Map`,
  `secondOrderPoly`, `secondOrderScheffe`, `secondOrderPoly_eq_secondOrderScheffe`,
  `secondOrderScheffe_paper_coeff_counterexample`.

## Formalization Notes

1. **Equation (7) (, `template.tex` lines 241–245)**: Line 242 repeats
   $+\sum_{i=1}^q \beta_i x_i$, and line 245 prints $\beta_0^* = \beta_0 + \beta_i + \beta_{ii}$
   (for $\beta_i^*$) and $\beta_{ij}^* = \beta_{ij} - 2\beta_{ii}$ instead of
   $\beta_{ij}^* = \beta_{ij} - \beta_{ii} - \beta_{jj}$ (`secondOrderPoly_eq_secondOrderScheffe`,
   `secondOrderScheffe_paper_coeff_counterexample`).
2. **Section 2 (`template.tex` lines 192–193)**: A $\{3,3\}$ simplex-lattice has
   $\binom{3+3-1}{3} = 10$ points (`ncard_simplexLattice_three_three`), whereas the $3$-component
   simplex-centroid design has $2^3 - 1 = 7$ points (`ncard_simplexCentroidPoints`).
-/

@[expose] public section

open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2210_07922

/-! ### 1. Ordered Pair and Second-Order Scheffé Parameter Indices -/

/-- Strict upper-triangular index pairs `(i, j)` with `i < j` in `Fin q`. -/
abbrev PairIdx (q : ℕ) : Type := {p : Fin q × Fin q // p.1 < p.2}
theorem pairIdx_def (q : ℕ) : PairIdx q = {p : Fin q × Fin q // p.1 < p.2} := rfl

private lemma pairIdx_eq_of_mem {q : ℕ} {p₁ p₂ : PairIdx q}
    (h1 : p₁.1.1 = p₂.1.1 ∨ p₁.1.1 = p₂.1.2) (h2 : p₁.1.2 = p₂.1.1 ∨ p₁.1.2 = p₂.1.2) :
    p₁ = p₂ := by
  have hp₁ : p₁.1.1 < p₁.1.2 := p₁.2
  have hp₂ : p₂.1.1 < p₂.1.2 := p₂.2
  exact Subtype.ext (Prod.ext (h1.elim id fun _ ↦ h2.elim (fun _ ↦ by omega) (fun _ ↦ by omega))
    (h2.elim (fun _ ↦ h1.elim (fun _ ↦ by omega) (fun _ ↦ by omega)) id))

private lemma two_mul_card_pairIdx (q : ℕ) : 2 * Fintype.card (PairIdx q) = q * (q - 1) := by
  let upper : Finset (Fin q × Fin q) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lower : Finset (Fin q × Fin q) := upper.image Prod.swap
  let diag : Finset (Fin q × Fin q) := Finset.univ.image fun i : Fin q ↦ (i, i)
  have hcard_u : Fintype.card (PairIdx q) = upper.card :=
    Fintype.card_of_subtype upper (by simp [upper])
  have hswap : lower.card = upper.card := Finset.card_image_of_injective upper Prod.swap_injective
  have hdiag : diag.card = q :=
    (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).trans (by simp)
  have hdisj_ul : Disjoint upper lower := Finset.disjoint_left.mpr fun p hu hl ↦ by
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hl
    exact lt_asymm (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hu).2
  have hdisj_ud : Disjoint (upper ∪ lower) diag := Finset.disjoint_left.mpr fun p hul hd ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    rcases Finset.mem_union.mp hul with hu | hl
    · exact lt_irrefl i (Finset.mem_filter.mp hu).2
    · obtain ⟨⟨a, b⟩, hp', hswap_eq⟩ := Finset.mem_image.mp hl
      cases hswap_eq; exact lt_irrefl _ (Finset.mem_filter.mp hp').2
  have hunion : (upper ∪ lower) ∪ diag = Finset.univ := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (Or.inl (by simp [upper, h]))) fun h ↦
      h.elim (fun e ↦ e ▸ Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        fun hgt ↦ Or.inl (Or.inr (Finset.mem_image.mpr ⟨(j, i), by simp [upper, hgt], rfl⟩))
  have htot : upper.card + lower.card + diag.card = q * q := by
    rw [← Finset.card_union_of_disjoint hdisj_ul, ← Finset.card_union_of_disjoint hdisj_ud, hunion]
    simp [Finset.card_univ, Fintype.card_prod]
  rw [hcard_u]; rw [hswap, hdiag] at htot
  cases q with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    omega

/-- There are `q * (q - 1) / 2` strict index pairs in `PairIdx q`. -/
theorem card_pairIdx (q : ℕ) : Fintype.card (PairIdx q) = q * (q - 1) / 2 := by
  rw [← two_mul_card_pairIdx q, Nat.mul_div_right _ zero_lt_two]

/-- The cardinality of `PairIdx q` equals `Nat.choose q 2`. -/
theorem card_pairIdx_eq_choose (q : ℕ) : Fintype.card (PairIdx q) = Nat.choose q 2 := by
  rw [card_pairIdx, Nat.choose_two_right]

/-- Combined parameter index type `Fin q ⊕ PairIdx q` of the second-order Scheffé model. -/
abbrev Scheffe2Idx (q : ℕ) : Type := Fin q ⊕ PairIdx q
theorem scheffe2Idx_def (q : ℕ) : Scheffe2Idx q = (Fin q ⊕ PairIdx q) := rfl

/-- The second-order Scheffé model in `q` mixture components has `q * (q + 1) / 2` parameters. -/
theorem card_scheffe2Idx (q : ℕ) : Fintype.card (Scheffe2Idx q) = q * (q + 1) / 2 := by
  have h2 : 2 * Fintype.card (Scheffe2Idx q) = q * (q + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.mul_add, two_mul_card_pairIdx]
    cases q with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel]; ring
  rw [← h2, Nat.mul_div_right _ zero_lt_two]

/-- The parameter count of `Scheffe2Idx q` equals `Nat.choose (q + 1) 2`. -/
theorem card_scheffe2Idx_eq_choose (q : ℕ) :
    Fintype.card (Scheffe2Idx q) = Nat.choose (q + 1) 2 := by
  rw [card_scheffe2Idx, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-! ### 2. Regular Simplex Carrier $S^{q-1}$ and Canonical Mixture Points -/

/-- The `(q - 1)`-dimensional regular mixture simplex `S^{q-1} ⊆ Fin q → ℝ`, realized as the set of
weight vectors of `Convexity.StdSimplex ℝ (Fin q)`. -/
def stdSimplexSet (q : ℕ) : Set (Fin q → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin q) ↦ ⇑t.weights
theorem stdSimplexSet_def (q : ℕ) :
    stdSimplexSet q = Set.range fun t : Convexity.StdSimplex ℝ (Fin q) ↦ ⇑t.weights := rfl
@[simp, grind =] theorem mem_stdSimplexSet_iff {q : ℕ} {x : Fin q → ℝ} :
    x ∈ stdSimplexSet q ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
theorem apply_nonneg_of_mem_stdSimplexSet {q : ℕ} {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q)
    (i : Fin q) : 0 ≤ x i := (mem_stdSimplexSet_iff.mp hx).1 i
theorem sum_eq_one_of_mem_stdSimplexSet {q : ℕ} {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q) :
    ∑ i, x i = 1 := (mem_stdSimplexSet_iff.mp hx).2
theorem apply_le_one_of_mem_stdSimplexSet {q : ℕ} {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q)
    (i : Fin q) : x i ≤ 1 :=
  sum_eq_one_of_mem_stdSimplexSet hx ▸
    Finset.single_le_sum (fun j _ ↦ apply_nonneg_of_mem_stdSimplexSet hx j) (Finset.mem_univ i)

/-- Equivalence between `stdSimplexSet q` and `{x ∈ [0, 1]^q | ∑ i, x i = 1}`. -/
theorem stdSimplexSet_eq_setOf_mem_Icc (q : ℕ) :
    stdSimplexSet q = {x : Fin q → ℝ | ∑ i, x i = 1 ∧ ∀ i, x i ∈ Set.Icc 0 1} := by
  ext x; simp only [mem_stdSimplexSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun hx ↦ ⟨hx.2, fun i ↦ ?_⟩, fun hx ↦ ⟨fun i ↦ (hx.2 i).1, hx.1⟩⟩
  exact ⟨hx.1 i, apply_le_one_of_mem_stdSimplexSet (mem_stdSimplexSet_iff.mpr hx) i⟩

theorem stdSimplexSet_coe_nonneg {q : ℕ} (x : ↥(stdSimplexSet q)) (i : Fin q) : 0 ≤ x.1 i :=
  apply_nonneg_of_mem_stdSimplexSet x.2 i
theorem stdSimplexSet_coe_le_one {q : ℕ} (x : ↥(stdSimplexSet q)) (i : Fin q) : x.1 i ≤ 1 :=
  apply_le_one_of_mem_stdSimplexSet x.2 i
@[simp] theorem stdSimplexSet_coe_sum {q : ℕ} (x : ↥(stdSimplexSet q)) : ∑ i, x.1 i = 1 :=
  sum_eq_one_of_mem_stdSimplexSet x.2

/-- The mixture simplex `stdSimplexSet q` is convex in `Fin q → ℝ`. -/
theorem convex_stdSimplexSet (q : ℕ) : Convex ℝ (stdSimplexSet q) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin q)
/-- The mixture simplex `stdSimplexSet q` is compact in `Fin q → ℝ`. -/
theorem isCompact_stdSimplexSet (q : ℕ) : IsCompact (stdSimplexSet q) :=
  isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin q)).continuous
@[simp] theorem stdSimplexSet_zero : stdSimplexSet 0 = ∅ := by ext x; simp
/-- Coordinate permutations preserve `stdSimplexSet q`. -/
theorem comp_perm_mem_stdSimplexSet_iff {q : ℕ} (σ : Equiv.Perm (Fin q)) {x : Fin q → ℝ} :
    x ∘ σ ∈ stdSimplexSet q ↔ x ∈ stdSimplexSet q := by
  simp only [mem_stdSimplexSet_iff, Function.comp_apply, Equiv.sum_comp]
  exact and_congr_left' ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Canonical equivalence between `Convexity.StdSimplex ℝ (Fin q)` and `↥(stdSimplexSet q)`. -/
noncomputable def stdSimplexEquiv (q : ℕ) :
    Convexity.StdSimplex ℝ (Fin q) ≃ ↥(stdSimplexSet q) where
  toFun t := ⟨⇑t.weights, ⟨t, rfl⟩⟩
  invFun x := { weights := Finsupp.equivFunOnFinite.symm x.1
                nonneg i := by simpa using stdSimplexSet_coe_nonneg x i
                total := by simp [Finsupp.sum_fintype] }
  left_inv t := by ext i; simp
  right_inv x := by ext i; simp
theorem stdSimplexEquiv_def (q : ℕ) (t : Convexity.StdSimplex ℝ (Fin q)) :
    (stdSimplexEquiv q t).1 = ⇑t.weights := rfl
@[simp, grind =] theorem stdSimplexEquiv_apply_coe (q : ℕ) (t : Convexity.StdSimplex ℝ (Fin q))
    (i : Fin q) : (stdSimplexEquiv q t).1 i = t.weights i := rfl
@[simp, grind =] theorem stdSimplexEquiv_symm_weights_apply (q : ℕ) (x : ↥(stdSimplexSet q))
    (i : Fin q) : ((stdSimplexEquiv q).symm x).weights i = x.1 i := by simp [stdSimplexEquiv]

theorem pi_single_mem_stdSimplexSet {q : ℕ} (i : Fin q) :
    (Pi.single i (1 : ℝ) : Fin q → ℝ) ∈ stdSimplexSet q :=
  mem_stdSimplexSet_iff.mpr ⟨fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*], by simp⟩
/-- The `i`-th pure-component vertex `Pi.single i 1` of the regular simplex `S^{q-1}`. -/
def simplexVertex (q : ℕ) (i : Fin q) : ↥(stdSimplexSet q) :=
  ⟨Pi.single i 1, pi_single_mem_stdSimplexSet i⟩
theorem simplexVertex_def (q : ℕ) (i : Fin q) : (simplexVertex q i).1 = Pi.single i 1 := rfl
@[simp, grind =] theorem simplexVertex_apply (q : ℕ) (i j : Fin q) :
    (simplexVertex q i).1 j = if j = i then 1 else 0 := by simp [simplexVertex_def, Pi.single_apply]
theorem simplexVertex_apply_self (q : ℕ) (i : Fin q) : (simplexVertex q i).1 i = 1 := by simp
theorem simplexVertex_apply_of_ne (q : ℕ) {i j : Fin q} (h : j ≠ i) :
    (simplexVertex q i).1 j = 0 := by simp [h]
/-- Distinct indices determine distinct vertices of `S^{q-1}`. -/
theorem simplexVertex_injective (q : ℕ) : Function.Injective (simplexVertex q) := fun i j hij ↦ by
  have h := congrFun (congrArg Subtype.val hij) i
  simp only [simplexVertex_apply, ↓reduceIte] at h; by_contra hne; simp [hne] at h

theorem midpoint_single_mem_stdSimplexSet {q : ℕ} (p : PairIdx q) :
    ((1 / 2 : ℝ) • (Pi.single p.1.1 (1 : ℝ) : Fin q → ℝ) +
      (1 / 2 : ℝ) • Pi.single p.1.2 (1 : ℝ)) ∈ stdSimplexSet q :=
  convex_stdSimplexSet q (pi_single_mem_stdSimplexSet p.1.1) (pi_single_mem_stdSimplexSet p.1.2)
    (by norm_num) (by norm_num) (by norm_num)
/-- Midpoint `(1/2) e_{p.1.1} + (1/2) e_{p.1.2}` of edge `p.1.1 < p.1.2` in `S^{q-1}`. -/
noncomputable def simplexMidpoint (q : ℕ) (p : PairIdx q) : ↥(stdSimplexSet q) :=
  ⟨(1 / 2 : ℝ) • Pi.single p.1.1 1 + (1 / 2 : ℝ) • Pi.single p.1.2 1,
    midpoint_single_mem_stdSimplexSet p⟩
theorem simplexMidpoint_def (q : ℕ) (p : PairIdx q) :
    (simplexMidpoint q p).1 =
      (1 / 2 : ℝ) • Pi.single p.1.1 1 + (1 / 2 : ℝ) • Pi.single p.1.2 1 := rfl
@[simp, grind =] theorem simplexMidpoint_apply (q : ℕ) (p : PairIdx q) (k : Fin q) :
    (simplexMidpoint q p).1 k = if k = p.1.1 ∨ k = p.1.2 then (1 / 2 : ℝ) else 0 := by
  rw [simplexMidpoint_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Pi.single_apply, Pi.single_apply]
  rcases eq_or_ne k p.1.1 with rfl | hk1
  · simp [p.2.ne]
  · rcases eq_or_ne k p.1.2 with rfl | hk2 <;> simp [*]
theorem simplexMidpoint_apply_fst (q : ℕ) (p : PairIdx q) :
    (simplexMidpoint q p).1 p.1.1 = 1 / 2 := by simp
theorem simplexMidpoint_apply_snd (q : ℕ) (p : PairIdx q) :
    (simplexMidpoint q p).1 p.1.2 = 1 / 2 := by simp
theorem simplexMidpoint_apply_of_ne (q : ℕ) (p : PairIdx q) {k : Fin q}
    (hk1 : k ≠ p.1.1) (hk2 : k ≠ p.1.2) : (simplexMidpoint q p).1 k = 0 := by simp [hk1, hk2]
/-- Edge midpoints `simplexMidpoint q p` are injective in the ordered pair `p : PairIdx q`. -/
theorem simplexMidpoint_injective (q : ℕ) : Function.Injective (simplexMidpoint q) :=
  fun p₁ p₂ h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) p₁.1.1
    have h2 := congrFun (congrArg Subtype.val h) p₁.1.2
    simp only [simplexMidpoint_apply, true_or, or_true, ↓reduceIte] at h1 h2
    exact pairIdx_eq_of_mem (by by_contra hc; simp [hc] at h1) (by by_contra hc; simp [hc] at h2)
/-- No vertex of `S^{q-1}` coincides with any edge midpoint of `S^{q-1}`. -/
theorem simplexVertex_ne_simplexMidpoint (q : ℕ) (i : Fin q) (p : PairIdx q) :
    simplexVertex q i ≠ simplexMidpoint q p := fun h ↦ by
  have hi := congrFun (congrArg Subtype.val h) i
  simp only [simplexVertex_apply, ↓reduceIte, simplexMidpoint_apply] at hi
  split_ifs at hi <;> norm_num at hi
/-- The vertex set and edge-midpoint set of `S^{q-1}` are disjoint. -/
theorem disjoint_range_simplexVertex_simplexMidpoint (q : ℕ) :
    Disjoint (Set.range (simplexVertex q)) (Set.range (simplexMidpoint q)) :=
  Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨p, hp⟩ ↦
    simplexVertex_ne_simplexMidpoint q i p (hi.trans hp.symm)
/-- The overall centroid `(q⁻¹, …, q⁻¹)` of `S^{q-1}` for `q ≥ 1`. -/
noncomputable def simplexCentroid (q : ℕ) [NeZero q] : ↥(stdSimplexSet q) :=
  ⟨fun _ ↦ (q : ℝ)⁻¹, mem_stdSimplexSet_iff.mpr
    ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg q), by simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]⟩⟩
theorem simplexCentroid_def (q : ℕ) [NeZero q] :
    (simplexCentroid q).1 = fun _ ↦ (q : ℝ)⁻¹ := rfl
@[simp, grind =] theorem simplexCentroid_apply (q : ℕ) [NeZero q] (i : Fin q) :
    (simplexCentroid q).1 i = (q : ℝ)⁻¹ := rfl
theorem stdSimplexEquiv_barycenter (q : ℕ) [NeZero q] :
    stdSimplexEquiv q Convexity.StdSimplex.barycenter = simplexCentroid q := by
  ext i; simp [Convexity.StdSimplex.weights_barycenter_apply]

/-! ### 3. Second-Order Lattice, $\{q, m\}$ Simplex-Lattice, and Simplex-Centroid Points -/

/-- Support candidate set `Set.range (simplexVertex q) ∪ Set.range (simplexMidpoint q)`. -/
noncomputable def scheffe2Lattice (q : ℕ) : Set ↥(stdSimplexSet q) :=
  Set.range (simplexVertex q) ∪ Set.range (simplexMidpoint q)
theorem scheffe2Lattice_def (q : ℕ) :
    scheffe2Lattice q = Set.range (simplexVertex q) ∪ Set.range (simplexMidpoint q) := rfl
@[simp, grind =] theorem mem_scheffe2Lattice_iff {q : ℕ} {x : ↥(stdSimplexSet q)} :
    x ∈ scheffe2Lattice q ↔ x ∈ Set.range (simplexVertex q) ∨ x ∈ Set.range (simplexMidpoint q) :=
  Iff.rfl
theorem simplexVertex_mem_scheffe2Lattice (q : ℕ) (i : Fin q) :
    simplexVertex q i ∈ scheffe2Lattice q := Or.inl ⟨i, rfl⟩
theorem simplexMidpoint_mem_scheffe2Lattice (q : ℕ) (p : PairIdx q) :
    simplexMidpoint q p ∈ scheffe2Lattice q := Or.inr ⟨p, rfl⟩

/-- Canonical enumeration `Scheffe2Idx q → ↥(stdSimplexSet q)` of vertices and edge midpoints. -/
noncomputable def scheffe2Point (q : ℕ) : Scheffe2Idx q → ↥(stdSimplexSet q) :=
  Sum.elim (simplexVertex q) (simplexMidpoint q)
theorem scheffe2Point_def (q : ℕ) :
    scheffe2Point q = Sum.elim (simplexVertex q) (simplexMidpoint q) := rfl
@[simp, grind =] theorem scheffe2Point_inl (q : ℕ) (i : Fin q) :
    scheffe2Point q (Sum.inl i) = simplexVertex q i := rfl
@[simp, grind =] theorem scheffe2Point_inr (q : ℕ) (p : PairIdx q) :
    scheffe2Point q (Sum.inr p) = simplexMidpoint q p := rfl

/-- The canonical enumeration `scheffe2Point q` of vertices and edge midpoints is injective. -/
theorem scheffe2Point_injective (q : ℕ) : Function.Injective (scheffe2Point q) := by
  rintro (i | p₁) (j | p₂) h
  · exact congrArg Sum.inl (simplexVertex_injective q h)
  · exact (simplexVertex_ne_simplexMidpoint q i p₂ h).elim
  · exact (simplexVertex_ne_simplexMidpoint q j p₁ h.symm).elim
  · exact congrArg Sum.inr (simplexMidpoint_injective q h)
@[simp] theorem range_scheffe2Point (q : ℕ) : Set.range (scheffe2Point q) = scheffe2Lattice q := by
  simp [scheffe2Point_def, scheffe2Lattice_def, Set.Sum.elim_range]

/-- Bijection between `Scheffe2Idx q` and `↥(scheffe2Lattice q)`. -/
noncomputable def scheffe2LatticeEquiv (q : ℕ) : Scheffe2Idx q ≃ ↥(scheffe2Lattice q) :=
  Equiv.ofBijective
    (fun idx ↦ ⟨scheffe2Point q idx, by rw [← range_scheffe2Point]; exact ⟨idx, rfl⟩⟩)
    ⟨fun _ _ h ↦ scheffe2Point_injective q (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
      rw [← range_scheffe2Point] at hx; obtain ⟨idx, rfl⟩ := hx; exact ⟨idx, rfl⟩⟩
@[simp, grind =] theorem scheffe2LatticeEquiv_apply_coe (q : ℕ) (idx : Scheffe2Idx q) :
    (scheffe2LatticeEquiv q idx : ↥(stdSimplexSet q)) = scheffe2Point q idx := rfl

/-- Finite-type structure on `↥(scheffe2Lattice q)` transported from `Scheffe2Idx q`. -/
noncomputable instance instFintypeScheffe2Lattice (q : ℕ) : Fintype ↥(scheffe2Lattice q) :=
  Fintype.ofEquiv (Scheffe2Idx q) (scheffe2LatticeEquiv q)

/-- `scheffe2Lattice q` contains `q * (q + 1) / 2` distinct points. -/
theorem card_scheffe2Lattice (q : ℕ) :
    Fintype.card ↥(scheffe2Lattice q) = q * (q + 1) / 2 := by
  rw [← Fintype.card_congr (scheffe2LatticeEquiv q), card_scheffe2Idx]

/-- Scheffé's `{q, m}` simplex-lattice in `↥(stdSimplexSet q)` (`m ≥ 1`), consisting of mixtures
with coordinates in `{0, 1/m, 2/m, …, 1}` (guarded by `0 < m`). -/
def simplexLattice (q m : ℕ) : Set ↥(stdSimplexSet q) :=
  {x | 0 < m ∧ ∀ i : Fin q, ∃ k : ℕ, k ≤ m ∧ x.1 i = (k : ℝ) / (m : ℝ)}
theorem simplexLattice_def (q m : ℕ) :
    simplexLattice q m =
      {x | 0 < m ∧ ∀ i : Fin q, ∃ k : ℕ, k ≤ m ∧ x.1 i = (k : ℝ) / (m : ℝ)} := rfl
@[simp, grind =] theorem mem_simplexLattice_iff {q m : ℕ} {x : ↥(stdSimplexSet q)} :
    x ∈ simplexLattice q m ↔
      0 < m ∧ ∀ i : Fin q, ∃ k : ℕ, k ≤ m ∧ x.1 i = (k : ℝ) / (m : ℝ) := Iff.rfl
theorem mem_simplexLattice_iff_of_pos {q m : ℕ} (hm : 0 < m) {x : ↥(stdSimplexSet q)} :
    x ∈ simplexLattice q m ↔ ∀ i : Fin q, ∃ k : ℕ, k ≤ m ∧ x.1 i = (k : ℝ) / (m : ℝ) := by
  simp [hm]
@[simp] theorem simplexLattice_zero_right (q : ℕ) : simplexLattice q 0 = ∅ := by ext x; simp
theorem simplexVertex_mem_simplexLattice {q m : ℕ} (hm : 0 < m) (i : Fin q) :
    simplexVertex q i ∈ simplexLattice q m := by
  rw [mem_simplexLattice_iff_of_pos hm]; intro j
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases eq_or_ne j i with rfl | hne
  · exact ⟨m, le_rfl, by simp [hm0]⟩
  · exact ⟨0, Nat.zero_le m, by simp [hne]⟩

/-- Bijection between weak `q`-compositions of `m > 0` and the `{q, m}` simplex-lattice. -/
noncomputable def simplexLatticeEquiv {q m : ℕ} (hm : 0 < m) :
    {k : Fin q → ℕ // ∑ i, k i = m} ≃ ↥(simplexLattice q m) :=
  Equiv.ofBijective
    (fun k ↦ ⟨⟨fun i ↦ (k.1 i : ℝ) / (m : ℝ), by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [mem_stdSimplexSet_iff]
        refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
        rw [← Finset.sum_div, ← Nat.cast_sum, k.2, div_self hm0]⟩,
      hm, fun i ↦ ⟨k.1 i,
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq k.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (funext fun i ↦ Nat.cast_injective
        ((div_left_inj₀ (Nat.cast_ne_zero.mpr hm.ne')).mp
          (congrFun (congrArg Subtype.val (congrArg Subtype.val h)) i))),
      fun z ↦ by
        classical
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        choose k _ hk_eq using z.2.2
        have hsum : (∑ i : Fin q, (k i : ℝ)) / (m : ℝ) = 1 := by rw [Finset.sum_div]; simp [← hk_eq]
        have hk_sum : ∑ i : Fin q, k i = m :=
          Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sum]; exact (div_eq_one_iff_eq hm0).mp hsum)
        exact ⟨⟨k, hk_sum⟩, Subtype.ext (Subtype.ext (funext fun i ↦ (hk_eq i).symm))⟩⟩
@[simp, grind =] theorem simplexLatticeEquiv_apply_val {q m : ℕ} (hm : 0 < m)
    (k : {k : Fin q → ℕ // ∑ i, k i = m}) (i : Fin q) :
    (simplexLatticeEquiv hm k).1.1 i = (k.1 i : ℝ) / (m : ℝ) := rfl

private lemma simplexVertex_eq_simplexLatticeEquiv_of_le {q m : ℕ} (hm : 0 < m)
    {k : Fin q → ℕ} (hk : ∑ l, k l = m) {i : Fin q} (hi : m ≤ k i) :
    simplexVertex q i = (simplexLatticeEquiv hm ⟨k, hk⟩).1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine Subtype.ext (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hji
  · have hki : k j = m := le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hk) hi
    simp [hki, hm0]
  · have hpair : k j + k i ≤ ∑ l : Fin q, k l := by
      simpa [Finset.sum_pair hji] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ {j, i}) (fun _ _ _ ↦ Nat.zero_le _)
    have hkj : k j = 0 := by omega
    simp [hkj, hji]

/-- The `{q, 1}` simplex-lattice is the vertex set `Set.range (simplexVertex q)`. -/
theorem simplexLattice_one (q : ℕ) : simplexLattice q 1 = Set.range (simplexVertex q) := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ simplexVertex_mem_simplexLattice zero_lt_one i⟩
  obtain ⟨⟨k, hk⟩, hkx⟩ := (simplexLatticeEquiv zero_lt_one).surjective ⟨x, hx⟩
  obtain ⟨i, -, hi_pos⟩ : ∃ i ∈ Finset.univ, 0 < k i := by
    by_contra h; push Not at h
    have h0 : ∑ j : Fin q, k j = 0 := Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (h j hj)
    omega
  exact ⟨i, (simplexVertex_eq_simplexLatticeEquiv_of_le zero_lt_one hk hi_pos).trans
    (congrArg Subtype.val hkx)⟩

/-- The `{q, 2}` simplex-lattice equals `scheffe2Lattice q` (vertices and edge midpoints). -/
theorem simplexLattice_two (q : ℕ) : simplexLattice q 2 = scheffe2Lattice q := by
  ext x; refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨k, hk⟩, hkx⟩ := (simplexLatticeEquiv zero_lt_two).surjective ⟨x, hx⟩
    have hx_eq : (simplexLatticeEquiv zero_lt_two ⟨k, hk⟩).1 = x := congrArg Subtype.val hkx
    by_cases hex2 : ∃ i : Fin q, 2 ≤ k i
    · obtain ⟨i, hi⟩ := hex2
      exact Or.inl ⟨i, (simplexVertex_eq_simplexLatticeEquiv_of_le zero_lt_two hk hi).trans hx_eq⟩
    · push Not at hex2
      let s : Finset (Fin q) := Finset.univ.filter fun i ↦ k i = 1
      have hk_split : ∀ i : Fin q, k i = if i ∈ s then 1 else 0 := fun i ↦ by
        rcases eq_or_ne (k i) 1 with h1 | h1
        · simp [s, h1]
        · have hlt : k i < 2 := hex2 i
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, h1, ↓reduceIte]; omega
      have hs_card : s.card = 2 := by
        have hsum_s : ∑ i : Fin q, k i = s.card := by
          conv_lhs => arg 2; ext i; rw [hk_split i]
          simp [s]
        omega
      obtain ⟨a, b, hab_ne, hs_eq⟩ := Finset.card_eq_two.mp hs_card
      have hmid (u v : Fin q) (huv : u < v) (huv_s : s = {u, v}) : x ∈ scheffe2Lattice q := by
        refine Or.inr ⟨⟨(u, v), huv⟩, (Subtype.ext (funext fun j ↦ ?_)).trans hx_eq⟩
        have hj : k j = if j = u ∨ j = v then 1 else 0 := by
          simpa [huv_s, Finset.mem_insert, Finset.mem_singleton] using hk_split j
        rw [simplexMidpoint_apply, simplexLatticeEquiv_apply_val]; dsimp only
        rw [hj]; split_ifs <;> norm_num
      exact (lt_or_gt_of_ne hab_ne).elim (fun hab ↦ hmid a b hab hs_eq)
        (fun hba ↦ hmid b a hba (by simpa [Finset.pair_comm] using hs_eq))
  · rintro (⟨i, rfl⟩ | ⟨p, rfl⟩)
    · exact simplexVertex_mem_simplexLattice zero_lt_two i
    · rw [mem_simplexLattice_iff_of_pos zero_lt_two]; intro j
      rcases eq_or_ne j p.1.1 with rfl | hj1
      · exact ⟨1, by omega, by simp⟩
      · rcases eq_or_ne j p.1.2 with rfl | hj2
        · exact ⟨1, by omega, by simp⟩
        · exact ⟨0, by omega, by simp [hj1, hj2]⟩

/-- The `{3, 3}` simplex-lattice has `10` points (`\binom{3 + 3 - 1}{3} = 10`). -/
theorem ncard_simplexLattice_three_three : (simplexLattice 3 3).ncard = 10 := by
  let comp3 : Type := {c : Fin 3 → Fin 4 // ∑ i : Fin 3, (c i).1 = 3}
  let e : comp3 ≃ {k : Fin 3 → ℕ // ∑ i : Fin 3, k i = 3} :=
    { toFun := fun c ↦ ⟨fun i ↦ (c.1 i).1, c.2⟩
      invFun := fun k ↦ ⟨fun i ↦ ⟨k.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq k.2)⟩, k.2⟩
      left_inv := fun c ↦ by ext i; rfl
      right_inv := fun k ↦ by ext i; rfl }
  let _ : Fintype ↥(simplexLattice 3 3) :=
    Fintype.ofEquiv comp3 (e.trans (simplexLatticeEquiv (by decide : 0 < 3)))
  rw [Set.ncard_eq_toFinset_card' (simplexLattice 3 3), Set.toFinset_card,
    ← Fintype.card_congr (e.trans (simplexLatticeEquiv (by decide : 0 < 3)))]
  decide

/-- Equal-proportion barycenter `(s.card⁻¹ on s, 0 off s)` of a nonempty subset `s ⊆ Fin q`. -/
noncomputable def simplexCentroidPoint (q : ℕ) (s : {s : Finset (Fin q) // s.Nonempty}) :
    ↥(stdSimplexSet q) :=
  ⟨fun i ↦ if i ∈ s.1 then (s.1.card : ℝ)⁻¹ else 0, by
    rw [mem_stdSimplexSet_iff]
    have hcard : (s.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr s.2).ne'
    exact ⟨fun i ↦ by split_ifs <;> positivity, by simp [Finset.sum_ite_mem, hcard]⟩⟩
theorem simplexCentroidPoint_def (q : ℕ) (s : {s : Finset (Fin q) // s.Nonempty}) :
    (simplexCentroidPoint q s).1 = fun i ↦ if i ∈ s.1 then (s.1.card : ℝ)⁻¹ else 0 := rfl
@[simp, grind =] theorem simplexCentroidPoint_apply (q : ℕ)
    (s : {s : Finset (Fin q) // s.Nonempty}) (i : Fin q) :
    (simplexCentroidPoint q s).1 i = if i ∈ s.1 then (s.1.card : ℝ)⁻¹ else 0 := rfl
theorem simplexCentroidPoint_singleton (q : ℕ) (i : Fin q) :
    simplexCentroidPoint q ⟨{i}, Finset.singleton_nonempty i⟩ = simplexVertex q i := by ext j; simp
theorem simplexCentroidPoint_pair (q : ℕ) (p : PairIdx q) :
    simplexCentroidPoint q ⟨{p.1.1, p.1.2}, ⟨p.1.1, by simp⟩⟩ = simplexMidpoint q p := by
  ext j; simp [Finset.card_pair p.2.ne, one_div]
theorem simplexCentroidPoint_univ (q : ℕ) [NeZero q] :
    simplexCentroidPoint q ⟨Finset.univ, Finset.univ_nonempty⟩ = simplexCentroid q := by ext j; simp

/-- Distinct nonempty subsets of `Fin q` determine distinct simplex-centroid points. -/
theorem simplexCentroidPoint_injective (q : ℕ) :
    Function.Injective (simplexCentroidPoint q) := fun s₁ s₂ h ↦ by
  apply Subtype.ext; ext i
  have hpos (t : {s : Finset (Fin q) // s.Nonempty}) :
      0 < (simplexCentroidPoint q t).1 i ↔ i ∈ t.1 := by
    have hc : (0 : ℝ) < t.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr t.2)
    simp only [simplexCentroidPoint_apply]; split_ifs with hi <;> simp [hi, inv_pos.mpr hc]
  rw [← hpos s₁, h, hpos s₂]

/-- Scheffé's `2^q - 1` simplex-centroid design points in `↥(stdSimplexSet q)`. -/
def simplexCentroidPoints (q : ℕ) : Set ↥(stdSimplexSet q) :=
  {x | ∃ s : Finset (Fin q), s.Nonempty ∧ x.1 = fun i ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0}
theorem simplexCentroidPoints_def (q : ℕ) :
    simplexCentroidPoints q =
      {x | ∃ s : Finset (Fin q), s.Nonempty ∧
        x.1 = fun i ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0} := rfl
@[simp, grind =] theorem mem_simplexCentroidPoints_iff {q : ℕ} {x : ↥(stdSimplexSet q)} :
    x ∈ simplexCentroidPoints q ↔
      ∃ s : Finset (Fin q), s.Nonempty ∧
        x.1 = fun i ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0 := Iff.rfl
@[simp] theorem range_simplexCentroidPoint (q : ℕ) :
    Set.range (simplexCentroidPoint q) = simplexCentroidPoints q := by
  ext x; exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.1, s.2, by rw [← hs]; rfl⟩,
    fun ⟨s, hs, hx⟩ ↦ ⟨⟨s, hs⟩, Subtype.ext hx.symm⟩⟩

/-- Canonical bijection between `{s : Finset (Fin q) // s.Nonempty}` and
`↥(simplexCentroidPoints q)`. -/
noncomputable def simplexCentroidPointsEquiv (q : ℕ) :
    {s : Finset (Fin q) // s.Nonempty} ≃ ↥(simplexCentroidPoints q) :=
  Equiv.ofBijective (fun s ↦ ⟨simplexCentroidPoint q s, ⟨s.1, s.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ simplexCentroidPoint_injective q (congrArg Subtype.val h),
      fun ⟨_, s, hs, hx⟩ ↦ ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext hx.symm)⟩⟩
@[simp, grind =] theorem simplexCentroidPointsEquiv_apply_coe (q : ℕ)
    (s : {s : Finset (Fin q) // s.Nonempty}) :
    (simplexCentroidPointsEquiv q s : ↥(stdSimplexSet q)) = simplexCentroidPoint q s := rfl
/-- Finite-type structure on `↥(simplexCentroidPoints q)`. -/
noncomputable instance instFintypeSimplexCentroidPoints (q : ℕ) :
    Fintype ↥(simplexCentroidPoints q) := Fintype.ofEquiv _ (simplexCentroidPointsEquiv q)
/-- The simplex-centroid design in `q` components consists of `2 ^ q - 1` points. -/
theorem card_simplexCentroidPoints (q : ℕ) :
    Fintype.card ↥(simplexCentroidPoints q) = 2 ^ q - 1 := by
  rw [← Fintype.card_congr (simplexCentroidPointsEquiv q)]
  let neSet : Finset (Finset (Fin q)) := Finset.univ.erase ∅
  rw [Fintype.card_of_subtype neSet fun s ↦ by simp [neSet, Finset.nonempty_iff_ne_empty],
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
theorem ncard_simplexCentroidPoints (q : ℕ) : (simplexCentroidPoints q).ncard = 2 ^ q - 1 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_simplexCentroidPoints]

/-! ### 4. Regression Maps and Section 2 Scheffé Polynomial Models -/

/-- First-order Scheffé regression vector map `x ↦ (x₁, …, x_q)`. -/
def scheffe1Map (q : ℕ) (x : Fin q → ℝ) : Fin q → ℝ := x
theorem scheffe1Map_def (q : ℕ) (x : Fin q → ℝ) : scheffe1Map q x = x := rfl
@[simp, grind =] theorem scheffe1Map_apply (q : ℕ) (x : Fin q → ℝ) (i : Fin q) :
    scheffe1Map q x i = x i := rfl
/-- Second-order Scheffé regression vector map `x ↦ (x₁, …, x_q, x₁ x₂, …, x_{q-1} x_q)`. -/
def scheffe2Map (q : ℕ) (x : Fin q → ℝ) : Scheffe2Idx q → ℝ :=
  Sum.elim x (fun p ↦ x p.1.1 * x p.1.2)
theorem scheffe2Map_def (q : ℕ) (x : Fin q → ℝ) :
    scheffe2Map q x = Sum.elim x (fun p ↦ x p.1.1 * x p.1.2) := rfl
@[simp, grind =] theorem scheffe2Map_inl (q : ℕ) (x : Fin q → ℝ) (i : Fin q) :
    scheffe2Map q x (Sum.inl i) = x i := rfl
@[simp, grind =] theorem scheffe2Map_inr (q : ℕ) (x : Fin q → ℝ) (p : PairIdx q) :
    scheffe2Map q x (Sum.inr p) = x p.1.1 * x p.1.2 := rfl
/-- At `simplexVertex q i`, all quadratic cross-terms of `scheffe2Map` vanish. -/
theorem scheffe2Map_simplexVertex (q : ℕ) (i : Fin q) :
    scheffe2Map q (simplexVertex q i).1 = Sum.elim (Pi.single i 1) 0 := by
  ext (j | p)
  · simp [Pi.single_apply]
  · simp only [scheffe2Map_inr, simplexVertex_apply, Sum.elim_inr, Pi.zero_apply]
    rcases eq_or_ne p.1.1 i with h1 | h1
    · simp [h1, show p.1.2 ≠ i by rw [← h1]; exact p.2.ne']
    · simp [h1]
/-- At `simplexMidpoint q p₁`, the `p₂`-th cross-product entry is `1 / 4` if `p₂ = p₁` else `0`. -/
theorem scheffe2Map_simplexMidpoint_inr (q : ℕ) (p₁ p₂ : PairIdx q) :
    scheffe2Map q (simplexMidpoint q p₁).1 (Sum.inr p₂) = if p₂ = p₁ then (1 / 4 : ℝ) else 0 := by
  rw [scheffe2Map_inr, simplexMidpoint_apply, simplexMidpoint_apply]
  rcases eq_or_ne p₂ p₁ with rfl | hne
  · simp; norm_num
  · simp only [hne, ↓reduceIte]
    by_cases h1 : p₂.1.1 = p₁.1.1 ∨ p₂.1.1 = p₁.1.2
    · by_cases h2 : p₂.1.2 = p₁.1.1 ∨ p₂.1.2 = p₁.1.2
      · exact (hne (pairIdx_eq_of_mem h1 h2)).elim
      · simp [h1, h2]
    · simp [h1]
/-- General first-degree polynomial `β₀ + ∑ i, β i * x i` in `q` mixture proportions. -/
def firstOrderPoly {q : ℕ} (β₀ : ℝ) (β : Fin q → ℝ) (x : Fin q → ℝ) : ℝ := β₀ + ∑ i, β i * x i
theorem firstOrderPoly_def {q : ℕ} (β₀ : ℝ) (β : Fin q → ℝ) (x : Fin q → ℝ) :
    firstOrderPoly β₀ β x = β₀ + ∑ i : Fin q, β i * x i := rfl
@[simp, grind =] theorem firstOrderPoly_apply {q : ℕ} (β₀ : ℝ) (β : Fin q → ℝ) (x : Fin q → ℝ) :
    firstOrderPoly β₀ β x = β₀ + ∑ i : Fin q, β i * x i := rfl
/-- First-order Scheffé canonical polynomial `∑ i, βStar i * x i` without intercept. -/
def firstOrderScheffe {q : ℕ} (βStar : Fin q → ℝ) (x : Fin q → ℝ) : ℝ := ∑ i : Fin q, βStar i * x i
theorem firstOrderScheffe_def {q : ℕ} (βStar : Fin q → ℝ) (x : Fin q → ℝ) :
    firstOrderScheffe βStar x = ∑ i : Fin q, βStar i * x i := rfl
@[simp, grind =] theorem firstOrderScheffe_apply {q : ℕ} (βStar : Fin q → ℝ) (x : Fin q → ℝ) :
    firstOrderScheffe βStar x = ∑ i : Fin q, βStar i * x i := rfl
theorem firstOrderScheffe_eq_dotProduct {q : ℕ} (βStar : Fin q → ℝ) (x : Fin q → ℝ) :
    firstOrderScheffe βStar x = scheffe1Map q x ⬝ᵥ βStar := by simp [dotProduct, mul_comm]
/-- On `stdSimplexSet q`, multiplying `β₀` by `∑ i, x i = 1` rewrites `firstOrderPoly β₀ β x` in
first-order Scheffé canonical form with `β_i^* = β₀ + β_i`. -/
theorem firstOrderPoly_eq_firstOrderScheffe {q : ℕ} (β₀ : ℝ) (β : Fin q → ℝ)
    {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q) :
    firstOrderPoly β₀ β x = firstOrderScheffe (fun i ↦ β₀ + β i) x := by
  calc
    firstOrderPoly β₀ β x = β₀ * (∑ i : Fin q, x i) + ∑ i : Fin q, β i * x i := by
      rw [firstOrderPoly_def, sum_eq_one_of_mem_stdSimplexSet hx, mul_one]
    _ = firstOrderScheffe (fun i ↦ β₀ + β i) x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, firstOrderScheffe_def]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pure-quadratic elimination identity on `stdSimplexSet q`:
`x i ^ 2 = x i - ∑ j with j ≠ i, x i * x j`. -/
theorem sq_eq_sub_sum_ne {q : ℕ} {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q) (i : Fin q) :
    x i ^ 2 = x i - ∑ j with j ≠ i, x i * x j := by
  have hsplit : x i + ∑ j with j ≠ i, x j = 1 := by
    rw [Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ i),
      sum_eq_one_of_mem_stdSimplexSet hx]
  have h1 : 1 - ∑ j with j ≠ i, x j = x i := by linarith
  rw [sq, ← h1, mul_sub, mul_one, Finset.mul_sum]

/-- Full second-degree polynomial in `q` mixture proportions with intercept `β₀`, linear terms `β`,
pure quadratic terms `β₂_diag`, and strict off-diagonal interaction terms `β₂_off`. -/
def secondOrderPoly {q : ℕ} (β₀ : ℝ) (β β₂_diag : Fin q → ℝ) (β₂_off : PairIdx q → ℝ)
    (x : Fin q → ℝ) : ℝ :=
  β₀ + (∑ i : Fin q, β i * x i) + (∑ i : Fin q, β₂_diag i * x i ^ 2) +
    ∑ p : PairIdx q, β₂_off p * (x p.1.1 * x p.1.2)
theorem secondOrderPoly_def {q : ℕ} (β₀ : ℝ) (β β₂_diag : Fin q → ℝ) (β₂_off : PairIdx q → ℝ)
    (x : Fin q → ℝ) : secondOrderPoly β₀ β β₂_diag β₂_off x =
      β₀ + (∑ i : Fin q, β i * x i) + (∑ i : Fin q, β₂_diag i * x i ^ 2) +
        ∑ p : PairIdx q, β₂_off p * (x p.1.1 * x p.1.2) := rfl
@[simp, grind =] theorem secondOrderPoly_apply {q : ℕ} (β₀ : ℝ) (β β₂_diag : Fin q → ℝ)
    (β₂_off : PairIdx q → ℝ) (x : Fin q → ℝ) : secondOrderPoly β₀ β β₂_diag β₂_off x =
      β₀ + (∑ i : Fin q, β i * x i) + (∑ i : Fin q, β₂_diag i * x i ^ 2) +
        ∑ p : PairIdx q, β₂_off p * (x p.1.1 * x p.1.2) := rfl
/-- Second-order Scheffé canonical polynomial
`∑ i, β₁Star i * x i + ∑ p : PairIdx q, β₂Star p * (x p.1.1 * x p.1.2)`. -/
def secondOrderScheffe {q : ℕ} (β₁Star : Fin q → ℝ) (β₂Star : PairIdx q → ℝ) (x : Fin q → ℝ) : ℝ :=
  (∑ i : Fin q, β₁Star i * x i) + ∑ p : PairIdx q, β₂Star p * (x p.1.1 * x p.1.2)
theorem secondOrderScheffe_def {q : ℕ} (β₁Star : Fin q → ℝ) (β₂Star : PairIdx q → ℝ)
    (x : Fin q → ℝ) : secondOrderScheffe β₁Star β₂Star x =
      (∑ i : Fin q, β₁Star i * x i) + ∑ p : PairIdx q, β₂Star p * (x p.1.1 * x p.1.2) := rfl
@[simp, grind =] theorem secondOrderScheffe_apply {q : ℕ} (β₁Star : Fin q → ℝ)
    (β₂Star : PairIdx q → ℝ) (x : Fin q → ℝ) : secondOrderScheffe β₁Star β₂Star x =
      (∑ i : Fin q, β₁Star i * x i) + ∑ p : PairIdx q, β₂Star p * (x p.1.1 * x p.1.2) := rfl
theorem secondOrderScheffe_eq_dotProduct {q : ℕ} (β₁Star : Fin q → ℝ) (β₂Star : PairIdx q → ℝ)
    (x : Fin q → ℝ) :
    secondOrderScheffe β₁Star β₂Star x = scheffe2Map q x ⬝ᵥ Sum.elim β₁Star β₂Star := by
  simp [dotProduct, Fintype.sum_sum_type, mul_comm]

private lemma sum_pairIdx_eq_double_sum {q : ℕ} (g : Fin q → Fin q → ℝ) :
    (∑ p : PairIdx q, g p.1.1 p.1.2) = ∑ i : Fin q, ∑ j : Fin q, if i < j then g i j else 0 := by
  calc
    (∑ p : PairIdx q, g p.1.1 p.1.2) =
        ∑ p : Fin q × Fin q, if p.1 < p.2 then g p.1 p.2 else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin q × Fin q ↦ p.1 < p.2)
        (fun p ↦ by simp) (fun p ↦ g p.1 p.2)).symm
    _ = ∑ i : Fin q, ∑ j : Fin q, if i < j then g i j else 0 := Fintype.sum_prod_type _

/-- Repaired second-order Scheffé reparametrization on `stdSimplexSet q`: `secondOrderPoly` equals
`secondOrderScheffe` with `β_i^* = β₀ + β i + β₂_diag i` and
`β_{ij}^* = β₂_off p - β₂_diag p.1.1 - β₂_diag p.1.2`. -/
theorem secondOrderPoly_eq_secondOrderScheffe {q : ℕ} (β₀ : ℝ) (β β₂_diag : Fin q → ℝ)
    (β₂_off : PairIdx q → ℝ) {x : Fin q → ℝ} (hx : x ∈ stdSimplexSet q) :
    secondOrderPoly β₀ β β₂_diag β₂_off x =
      secondOrderScheffe (fun i ↦ β₀ + β i + β₂_diag i)
        (fun p ↦ β₂_off p - β₂_diag p.1.1 - β₂_diag p.1.2) x := by
  have hdiag : (∑ i : Fin q, β₂_diag i * x i ^ 2) = (∑ i : Fin q, β₂_diag i * x i) -
      ∑ p : PairIdx q, (β₂_diag p.1.1 + β₂_diag p.1.2) * (x p.1.1 * x p.1.2) := by
    have hstep1 : (∑ i : Fin q, β₂_diag i * x i ^ 2) = (∑ i : Fin q, β₂_diag i * x i) -
        ∑ i : Fin q, ∑ j : Fin q, if j ≠ i then β₂_diag i * (x i * x j) else 0 := by
      trans ∑ i : Fin q, (β₂_diag i * x i - ∑ j with j ≠ i, β₂_diag i * (x i * x j))
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_eq_sub_sum_ne hx i, mul_sub, Finset.mul_sum]
      · rw [Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _)
    have hoff : (∑ i : Fin q, ∑ j : Fin q, if j ≠ i then β₂_diag i * (x i * x j) else 0) =
        (∑ i : Fin q, ∑ j : Fin q, if i < j then β₂_diag i * (x i * x j) else 0) +
          ∑ i : Fin q, ∑ j : Fin q, if j < i then β₂_diag i * (x i * x j) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne', asymm hij]
      · simp
      · simp [hji, hji.ne, asymm hji]
    have hcomm : (∑ i : Fin q, ∑ j : Fin q, if j < i then β₂_diag i * (x i * x j) else 0) =
        ∑ i : Fin q, ∑ j : Fin q, if i < j then β₂_diag j * (x i * x j) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hstep1, hoff, hcomm, ← sum_pairIdx_eq_double_sum, ← sum_pairIdx_eq_double_sum,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ by ring)
  rw [secondOrderPoly_def, secondOrderScheffe_def, hdiag]
  have hβ₀ : β₀ = ∑ i : Fin q, β₀ * x i := by
    rw [← Finset.mul_sum, sum_eq_one_of_mem_stdSimplexSet hx, mul_one]
  conv_lhs => enter [1, 1, 1]; rw [hβ₀]
  have hlin : (∑ i : Fin q, β₀ * x i) + (∑ i : Fin q, β i * x i) +
      (∑ i : Fin q, β₂_diag i * x i) = ∑ i : Fin q, (β₀ + β i + β₂_diag i) * x i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad : (∑ p : PairIdx q, β₂_off p * (x p.1.1 * x p.1.2)) -
      (∑ p : PairIdx q, (β₂_diag p.1.1 + β₂_diag p.1.2) * (x p.1.1 * x p.1.2)) =
        ∑ p : PairIdx q, (β₂_off p - β₂_diag p.1.1 - β₂_diag p.1.2) * (x p.1.1 * x p.1.2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  linarith

/-- Concrete `q = 2` witness on `stdSimplexSet 2` showing that `β_{ij}^* = β_{ij} - 2 * β_{ii}`
(`template.tex` line 245) disagrees with `secondOrderPoly` when `β_{11} ≠ β_{22}`: at `β₀ = 0`,
`β = 0`, `β₂_diag = ![1, 0]`, `β₂_off = 0`, and `x = ![1/2, 1/2] ∈ stdSimplexSet 2`,
`secondOrderPoly` and the repaired formula evaluate to `1/4`, whereas the printed interaction term
equals `-1/2` and `secondOrderScheffe` evaluates to `0`. -/
theorem secondOrderScheffe_paper_coeff_counterexample :
    let β₂_diag : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    x ∈ stdSimplexSet 2 ∧ secondOrderPoly 0 0 β₂_diag 0 x = 1 / 4 ∧
      (∑ p : PairIdx 2, ((0 : PairIdx 2 → ℝ) p - 2 * β₂_diag p.1.1) * (x p.1.1 * x p.1.2)) =
        -(1 / 2) ∧
      secondOrderScheffe (fun i ↦ 0 + (0 : Fin 2 → ℝ) i + β₂_diag i)
        (fun p ↦ (0 : PairIdx 2 → ℝ) p - 2 * β₂_diag p.1.1) x = 0 ∧
      secondOrderScheffe (fun i ↦ 0 + (0 : Fin 2 → ℝ) i + β₂_diag i)
        (fun p ↦ (0 : PairIdx 2 → ℝ) p - β₂_diag p.1.1 - β₂_diag p.1.2) x = 1 / 4 ∧
      secondOrderPoly 0 0 β₂_diag 0 x ≠
        secondOrderScheffe (fun i ↦ 0 + (0 : Fin 2 → ℝ) i + β₂_diag i)
          (fun p ↦ (0 : PairIdx 2 → ℝ) p - 2 * β₂_diag p.1.1) x := by
  dsimp only
  have hp_uniq : ∀ p : PairIdx 2, p = ⟨(0, 1), zero_lt_one⟩ := fun p ↦ by
    have hlt := p.2; have h2 := p.1.2.isLt
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp <;> omega
  have hpair_sum (f : PairIdx 2 → ℝ) : (∑ p : PairIdx 2, f p) = f ⟨(0, 1), zero_lt_one⟩ :=
    Finset.sum_eq_single ⟨(0, 1), zero_lt_one⟩ (fun p _ hp ↦ (hp (hp_uniq p)).elim) (by simp)
  have hx : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ stdSimplexSet 2 := by
    rw [mem_stdSimplexSet_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩
  have hpoly : secondOrderPoly 0 0 ![1, 0] 0 ![(1 / 2 : ℝ), 1 / 2] = 1 / 4 := by
    rw [secondOrderPoly_def, Fin.sum_univ_two, Fin.sum_univ_two, hpair_sum]; norm_num
  have hpaper : secondOrderScheffe (fun i ↦ 0 + (0 : Fin 2 → ℝ) i + (![1, 0] : Fin 2 → ℝ) i)
      (fun p ↦ (0 : PairIdx 2 → ℝ) p - 2 * (![1, 0] : Fin 2 → ℝ) p.1.1)
      ![(1 / 2 : ℝ), 1 / 2] = 0 := by
    rw [secondOrderScheffe_def, Fin.sum_univ_two, hpair_sum]; norm_num
  refine ⟨hx, hpoly, by rw [hpair_sum]; norm_num, hpaper, ?_, by rw [hpoly, hpaper]; norm_num⟩
  rw [← secondOrderPoly_eq_secondOrderScheffe _ _ _ _ hx, hpoly]

/-- Regression vector map `s ↦ ∏ i ∈ s.1, x i` for the simplex-centroid polynomial model. -/
def simplexCentroidMap (q : ℕ) (x : Fin q → ℝ)
    (s : {s : Finset (Fin q) // s.Nonempty}) : ℝ := ∏ i ∈ s.1, x i
theorem simplexCentroidMap_def (q : ℕ) (x : Fin q → ℝ)
    (s : {s : Finset (Fin q) // s.Nonempty}) : simplexCentroidMap q x s = ∏ i ∈ s.1, x i := rfl
@[simp, grind =] theorem simplexCentroidMap_apply (q : ℕ) (x : Fin q → ℝ)
    (s : {s : Finset (Fin q) // s.Nonempty}) : simplexCentroidMap q x s = ∏ i ∈ s.1, x i := rfl
/-- Scheffé's simplex-centroid polynomial model
`∑ s : {s : Finset (Fin q) // s.Nonempty}, β s * ∏ i ∈ s.1, x i`. -/
def simplexCentroidPoly {q : ℕ} (β : {s : Finset (Fin q) // s.Nonempty} → ℝ) (x : Fin q → ℝ) : ℝ :=
  ∑ s : {s : Finset (Fin q) // s.Nonempty}, β s * ∏ i ∈ s.1, x i
theorem simplexCentroidPoly_def {q : ℕ} (β : {s : Finset (Fin q) // s.Nonempty} → ℝ)
    (x : Fin q → ℝ) :
    simplexCentroidPoly β x = ∑ s : {s : Finset (Fin q) // s.Nonempty}, β s * ∏ i ∈ s.1, x i := rfl
@[simp, grind =] theorem simplexCentroidPoly_apply {q : ℕ}
    (β : {s : Finset (Fin q) // s.Nonempty} → ℝ) (x : Fin q → ℝ) :
    simplexCentroidPoly β x = ∑ s : {s : Finset (Fin q) // s.Nonempty}, β s * ∏ i ∈ s.1, x i := rfl
theorem simplexCentroidPoly_eq_dotProduct {q : ℕ}
    (β : {s : Finset (Fin q) // s.Nonempty} → ℝ) (x : Fin q → ℝ) :
    simplexCentroidPoly β x = simplexCentroidMap q x ⬝ᵥ β := by simp [dotProduct, mul_comm]
/-- Identifiability of `simplexCentroidPoly` on `simplexCentroidPoints q`: vanishing at all
`2^q - 1` simplex-centroid points forces `β = 0`. -/
theorem simplexCentroidPoly_eq_zero_on_simplexCentroidPoints_iff {q : ℕ}
    (β : {s : Finset (Fin q) // s.Nonempty} → ℝ) :
    (∀ x ∈ simplexCentroidPoints q, simplexCentroidPoly β x.1 = 0) ↔ β = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hβ x _ ↦ by simp [hβ]⟩
  suffices hall : ∀ (n : ℕ) (t : {s : Finset (Fin q) // s.Nonempty}), t.1.card = n → β t = 0 by
    funext t; exact hall t.1.card t rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t htn
    have htval := hzero (simplexCentroidPoint q t) ⟨t.1, t.2, rfl⟩
    rw [simplexCentroidPoly_def, Finset.sum_eq_single t (fun s _ hst ↦ ?_) (by simp)] at htval
    · exact (mul_eq_zero.mp htval).resolve_right (Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        simp [hi, Nat.cast_ne_zero.mpr (Finset.card_pos.mpr t.2).ne'])
    · by_cases hsub : s.1 ⊆ t.1
      · have hss : s.1 ⊂ t.1 := ssubset_of_subset_of_ne hsub (Subtype.coe_ne_coe.mpr hst)
        rw [ih s.1.card ((Finset.card_lt_card hss).trans_eq htn) s rfl, zero_mul]
      · obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hsub
        rw [Finset.prod_eq_zero his (by simp [hit]), mul_zero]
/-- Any discrete design `ξ` on `↥(stdSimplexSet q)` whose support contains all `2^q - 1`
simplex-centroid points has a positive-definite Fisher information matrix for
`simplexCentroidMap q`. -/
theorem infoMatrix_simplexCentroidMap_posDef_of_subset_support {q : ℕ}
    (ξ : DiscreteDesign ↥(stdSimplexSet q))
    (hsupp : simplexCentroidPoints q ⊆ (ξ.support : Set ↥(stdSimplexSet q))) :
    (infoMatrix (fun x : ↥(stdSimplexSet q) ↦ simplexCentroidMap q x.1) ξ).PosDef := by
  rw [infoMatrix_posDef_iff_span_eq_top]
  let f : ↥(stdSimplexSet q) → {s : Finset (Fin q) // s.Nonempty} → ℝ :=
    fun x ↦ simplexCentroidMap q x.1
  let e := WithLp.linearEquiv 2 ℝ ({s : Finset (Fin q) // s.Nonempty} → ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ {s : Finset (Fin q) // s.Nonempty}) :=
    Submodule.map e.symm.toLinearMap (Submodule.span ℝ (f '' (ξ.support : Set ↥(stdSimplexSet q))))
  suffices hS : S = ⊤ by
    rw [eq_top_iff]; intro v _
    obtain ⟨u, hu, huv⟩ := (hS ▸ Submodule.mem_top : e.symm v ∈ S)
    exact (e.symm.injective huv) ▸ hu
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro w hw
  refine WithLp.ofLp_injective 2 ((simplexCentroidPoly_eq_zero_on_simplexCentroidPoints_iff _).mp
    fun x hx ↦ ?_)
  have h0 := (Submodule.mem_orthogonal S w).mp hw (e.symm (f x))
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hsupp hx, rfl⟩))
  rw [simplexCentroidPoly_eq_dotProduct]
  simpa [e, f, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h0

end Papers.arxiv_2210_07922
