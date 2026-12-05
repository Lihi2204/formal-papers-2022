module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Waaij, "Necessary and sufficient
   conditions for identifiability in the admixture model", arXiv:2202.05540 (v1),
   https://arxiv.org/abs/2202.05540. Original paper copyright (c) 2022 Jan van Waaij, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Convex Sets, Unique Convex Combinations, and Minimal Generating Sets

This module formalizes Appendix A (`\section{Convex sets}`, `\label{sec:convexsets}`) of
Jan van Waaij, *Necessary and sufficient conditions for identifiability in the admixture model*
(`arXiv:2202.05540v1`).

We develop the theory of convex combinations, unique convex decompositions, open convex hulls,
minimal convex generating sets, and extreme points in arbitrary real vector spaces, together with
the concrete benchmark examples in $\mathbb{R}$ and $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2202_05540.IsConvexWeight`: nonnegative weights on a finite index type summing to
  $1$.
* `Papers.arxiv_2202_05540.mem_convexHull_iff_exists_fin_convexWeight`: characterization of
  `convexHull ℝ S` as finite convex combinations.
* `Papers.arxiv_2202_05540.HasUniqueConvexCombination`: uniqueness of convex weights representing a
  point $x \in \mathrm{co}(\{v_i\})$.
* `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_iff_linearIndependent`,
  `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_iff_affineIndependent`,
  `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_fin_iff_linearIndependent`:
  uniqueness of all convex combinations iff the differences $v_i - v_{\mathrm{last}}$ are linearly
  independent (equivalently, $v$ is affinely independent).
* `Papers.arxiv_2202_05540.infinite_isConvexWeight_of_ne`: two distinct convex combinations of $x$
  yield infinitely many convex combinations of $x$.
* `Papers.arxiv_2202_05540.IsOpenConvexWeight`, `Papers.arxiv_2202_05540.openConvexHull`: strictly
  positive convex weights and the open convex hull $C^\circ$ of a finite family of vectors.
* `Papers.arxiv_2202_05540.not_hasUniqueConvexCombination_tfae`,
  `Papers.arxiv_2202_05540.exists_ne_isConvexWeight_of_not_affineIndependent`: equivalence between
  existence of a point in $C$ with non-unique convex combination, non-uniqueness throughout
  $C^\circ$, and infinitely many convex combinations throughout $C^\circ$.
* `Papers.arxiv_2202_05540.IsMinimalConvexGenSet`: minimal generating sets $S$ satisfying
  $\mathrm{co}(S \setminus \{x\}) \neq \mathrm{co}(S)$ for all $x \in S$.
* `Papers.arxiv_2202_05540.IsMinimalConvexGenSet.eq_extremePoints_convexHull`,
  `Papers.arxiv_2202_05540.isMinimalConvexGenSet_iff_eq_extremePoints`: a generating set of a
  convex set $C$ is minimal iff it coincides with `C.extremePoints ℝ`.
* `Papers.arxiv_2202_05540.existsUnique_minimalConvexGenSet_of_finite`: every convex hull of a
  finite nonempty set has a unique minimal generating set.
* `Papers.arxiv_2202_05540.range_eq_extremePoints_of_forall_hasUniqueConvexCombination`,
  `Papers.arxiv_2202_05540.injective_and_extremePoints_and_minimal_of_linearIndependent`: unique
  convex decompositions force the generators to be distinct extreme points forming the minimal
  generating set.

## Source correspondence

* Eq. (2) (`\label{def:convexhull}`) —
  `Papers.arxiv_2202_05540.mem_convexHull_iff_exists_fin_convexWeight`,
  `Papers.arxiv_2202_05540.convexHull_eq_fin_convexWeight`
* Definition (`\label{def:uniqueconvexcombination}`) — `Papers.arxiv_2202_05540.IsConvexWeight`,
  `Papers.arxiv_2202_05540.HasUniqueConvexCombination`
* Lemma (`\label{lem:uniqueconvexcombinationintermsofindependentvectors}`) —
  `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_iff_linearIndependent`,
  `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_iff_affineIndependent`,
  `Papers.arxiv_2202_05540.forall_hasUniqueConvexCombination_fin_iff_linearIndependent`
* Lemma (`\label{lem:twoconvexcombinationsimpliesinfiniteconvexcombinations}`) —
  `Papers.arxiv_2202_05540.infinite_isConvexWeight_of_ne`,
  `Papers.arxiv_2202_05540.infinite_isConvexWeight_of_not_hasUniqueConvexCombination`
* Definitions (`\label{def:openconvexcombination}` and open convex set) & topological openness
  note — `Papers.arxiv_2202_05540.IsOpenConvexWeight`, `Papers.arxiv_2202_05540.openConvexHull`,
  `Papers.arxiv_2202_05540.openConvexHull_fin_one`,
  `Papers.arxiv_2202_05540.not_isOpen_openConvexHull_fin_one`,
  `Papers.arxiv_2202_05540.not_isOpen_openConvexHull_const`,
  `Papers.arxiv_2202_05540.isOpen_openConvexHull_iff_span_eq_top`
* Lemma (`\label{lem:propertiesopenconvexset}`) — `Papers.arxiv_2202_05540.convex_openConvexHull`,
  `Papers.arxiv_2202_05540.openConvexHull_nonempty`,
  `Papers.arxiv_2202_05540.openConvexHull_subset_convexHull`,
  `Papers.arxiv_2202_05540.openConvexHull_convex_and_nonempty_and_subset`
* Unlabelled equivalence lemma on $C^\circ$ —
  `Papers.arxiv_2202_05540.not_hasUniqueConvexCombination_tfae`,
  `Papers.arxiv_2202_05540.exists_ne_isConvexWeight_of_not_affineIndependent`
* Minimal generating set definition, $\mathbb{R}$ example, and Lemma
  (`\label{lem:finitegeneratedconvexsethasminimalset}`) —
  `Papers.arxiv_2202_05540.IsMinimalConvexGenSet`,
  `Papers.arxiv_2202_05540.not_exists_minimalConvexGenSet_real_univ`,
  `Papers.arxiv_2202_05540.exists_minimalConvexGenSet_of_finite`
* Definition (`\label{def:extremeset}`) & unit-square example —
  `Papers.arxiv_2202_05540.mem_extremePoints_iff_not_exists_convex_comb`,
  `Papers.arxiv_2202_05540.mem_extremePoints_of_mem_iff`, `Papers.arxiv_2202_05540.unitSquare`,
  `Papers.arxiv_2202_05540.extremePoints_unitSquare`
* Lemma (`\label{lem:theminimalsetisthesetofextrema}`), quarter-boundary disk example, Corollary
  (`\label{cor:atmostoneminimalset}`), Lemma (`\label{lem:extremegeneratingsetisminimal}`),
  Corollary (`\label{cor:characterisationofminimalsetsintermsofextremepointsandgenerating}`),
  finite unique-minimal-set corollary, and closed-unit-disk example —
  `Papers.arxiv_2202_05540.IsMinimalConvexGenSet.eq_extremePoints_convexHull`,
  `quarterBoundaryDisk`, `convex_quarterBoundaryDisk`,
  `Papers.arxiv_2202_05540.extremePoints_quarterBoundaryDisk`,
  `Papers.arxiv_2202_05540.convexHull_extremePoints_quarterBoundaryDisk_ne`,
  `Papers.arxiv_2202_05540.IsMinimalConvexGenSet.unique_of_convexHull_eq`,
  `Papers.arxiv_2202_05540.isMinimalConvexGenSet_extremePoints_of_convexHull_eq`,
  `Papers.arxiv_2202_05540.isMinimalConvexGenSet_iff_eq_extremePoints`,
  `Papers.arxiv_2202_05540.existsUnique_minimalConvexGenSet_of_finite`,
  `Papers.arxiv_2202_05540.closedUnitDisk2`, `Papers.arxiv_2202_05540.unitCircle2`,
  `Papers.arxiv_2202_05540.convexHull_unitCircle2`,
  `Papers.arxiv_2202_05540.isMinimalConvexGenSet_unitCircle2`,
  `Papers.arxiv_2202_05540.unitCircle2_nonunique_zero_decomposition`
* Lemma (`\label{lem:uniquedecompositionareextreme}`) & Corollary
  (`\label{rem:uniquedecompositionbygeneratorsimpliesthatthegeneratorsareextreme}`) —
  `Papers.arxiv_2202_05540.injective_of_forall_hasUniqueConvexCombination`,
  `Papers.arxiv_2202_05540.range_eq_extremePoints_of_forall_hasUniqueConvexCombination`,
  `Papers.arxiv_2202_05540.isMinimalConvexGenSet_range_of_forall_hasUniqueConvexCombination`,
  `Papers.arxiv_2202_05540.injective_and_extremePoints_and_minimal_of_linearIndependent`,
  `Papers.arxiv_2202_05540.injective_and_extremePoints_and_minimal_fin_of_linearIndependent`
-/

@[expose] public section

namespace Papers.arxiv_2202_05540

/-! ### Convex weights and finite convex combinations -/

/-- `IsConvexWeight ι w` states that `w : ι → ℝ` is a family of nonnegative weights summing to `1`.
-/
def IsConvexWeight (ι : Type*) [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

section ConvexWeights

variable {ι : Type*} [Fintype ι]

theorem isConvexWeight_def (w : ι → ℝ) :
    IsConvexWeight ι w = ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) := rfl

@[simp, grind =]
theorem isConvexWeight_iff {w : ι → ℝ} :
    IsConvexWeight ι w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Every coordinate of a convex weight is nonnegative. -/
theorem IsConvexWeight.nonneg {w : ι → ℝ} (hw : IsConvexWeight ι w) (i : ι) : 0 ≤ w i := hw.1 i

/-- The coordinates of a convex weight sum to `1`. -/
theorem IsConvexWeight.sum_eq_one {w : ι → ℝ} (hw : IsConvexWeight ι w) : ∑ i, w i = 1 := hw.2

/-- Every coordinate of a convex weight is at most `1`. -/
theorem IsConvexWeight.le_one {w : ι → ℝ} (hw : IsConvexWeight ι w) (i : ι) : w i ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)

/-- The index type of a convex weight is nonempty. -/
theorem IsConvexWeight.nonempty {w : ι → ℝ} (hw : IsConvexWeight ι w) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hsum : (∑ i : ι, w i) = 0 := Finset.sum_of_isEmpty _
  linarith [hw.2]

/-- Standard basis vector `Pi.single i 1` is a convex weight. -/
theorem IsConvexWeight.single [DecidableEq ι] (i : ι) :
    IsConvexWeight ι (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j ↦ ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hne <;> simp [*]

/-- A convex combination of two convex weights is a convex weight. -/
theorem IsConvexWeight.convex_comb {w₁ w₂ : ι → ℝ} (hw₁ : IsConvexWeight ι w₁)
    (hw₂ : IsConvexWeight ι w₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsConvexWeight ι (fun i ↦ a * w₁ i + b * w₂ i) := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]

end ConvexWeights

section ConvexHullDecompositions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- Characterization of `convexHull ℝ S` as the set of finite convex combinations
$\sum_{k=1}^N \lambda_k x_k$ with $\lambda_k \ge 0$, $\sum_{k=1}^N \lambda_k = 1$, and
$x_k \in S$. -/
theorem mem_convexHull_iff_exists_fin_convexWeight {S : Set V} {x : V} :
    x ∈ convexHull ℝ S ↔
      ∃ (N : ℕ) (w : Fin N → ℝ) (z : Fin N → V),
        IsConvexWeight (Fin N) w ∧ (∀ k, z k ∈ S) ∧ ∑ k, w k • z k = x := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨κ, hκ, w, z, hw₀, hw₁, hz, hx⟩
    let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    refine ⟨Fintype.card κ, w ∘ e, z ∘ e,
      ⟨fun k ↦ hw₀ (e k), (e.sum_comp w).trans hw₁⟩, fun k ↦ hz (e k), ?_⟩
    exact (e.sum_comp (fun i ↦ w i • z i)).trans hx
  · rintro ⟨N, w, z, ⟨hw₀, hw₁⟩, hz, hx⟩
    exact ⟨Fin N, inferInstance, w, z, hw₀, hw₁, hz, hx⟩

/-- Set-level formulation of the finite convex combination representation of `convexHull ℝ S`. -/
theorem convexHull_eq_fin_convexWeight (S : Set V) :
    convexHull ℝ S =
      {x : V | ∃ (N : ℕ) (w : Fin N → ℝ) (z : Fin N → V),
        (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, z k ∈ S) ∧ ∑ k, w k • z k = x} := by
  ext x
  simp [mem_convexHull_iff_exists_fin_convexWeight, and_assoc]

/-- A vector belongs to `convexHull ℝ (Set.range v)` for a finite family `v : ι → V` if and only if
it is a convex combination `∑ i, w i • v i` with `IsConvexWeight ι w`. -/
theorem mem_convexHull_range_iff_exists_isConvexWeight [Fintype ι] {v : ι → V} {x : V} :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, IsConvexWeight ι w ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hx
    refine ⟨(s : Set ι).indicator w, ⟨fun i ↦ ?_,
      (Finset.sum_indicator_subset w s.subset_univ).trans hw₁⟩, ?_⟩
    · by_cases hi : i ∈ s <;> simp [hi, hw₀]
    · rw [Finset.affineCombination_eq_linear_combination s v w hw₁,
        ← Finset.sum_indicator_subset (fun i ↦ w i • v i) s.subset_univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi]
  · rintro ⟨w, ⟨hw₀, hw₁⟩, hx⟩
    exact mem_convexHull_of_exists_fintype w v hw₀ hw₁ (fun i ↦ Set.mem_range_self i) hx

/-! ### Unique convex combinations and linear independence -/

/-- `HasUniqueConvexCombination v x` states that `x` lies in `convexHull ℝ (Set.range v)` and any
two convex weight vectors representing `x` along `v` are equal. -/
def HasUniqueConvexCombination [Fintype ι] (v : ι → V) (x : V) : Prop :=
  x ∈ convexHull ℝ (Set.range v) ∧
    ∀ ⦃w₁ w₂ : ι → ℝ⦄,
      IsConvexWeight ι w₁ → IsConvexWeight ι w₂ →
        ∑ i, w₁ i • v i = x → ∑ i, w₂ i • v i = x → w₁ = w₂

theorem hasUniqueConvexCombination_def [Fintype ι] (v : ι → V) (x : V) :
    HasUniqueConvexCombination v x =
      (x ∈ convexHull ℝ (Set.range v) ∧
        ∀ ⦃w₁ w₂ : ι → ℝ⦄,
          IsConvexWeight ι w₁ → IsConvexWeight ι w₂ →
            ∑ i, w₁ i • v i = x → ∑ i, w₂ i • v i = x → w₁ = w₂) := rfl

@[simp, grind =]
theorem hasUniqueConvexCombination_iff [Fintype ι] {v : ι → V} {x : V} :
    HasUniqueConvexCombination v x ↔
      x ∈ convexHull ℝ (Set.range v) ∧
        ∀ ⦃w₁ w₂ : ι → ℝ⦄,
          IsConvexWeight ι w₁ → IsConvexWeight ι w₂ →
            ∑ i, w₁ i • v i = x → ∑ i, w₂ i • v i = x → w₁ = w₂ := Iff.rfl

private lemma exists_ne_weight_of_not_affineIndependent [Fintype ι] {v : ι → V}
    (hv : ¬ AffineIndependent ℝ v) {w : ι → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    ∃ w' : ι → ℝ, IsConvexWeight ι w' ∧ w' ≠ w ∧ ∑ i, w' i • v i = ∑ i, w i • v i := by
  have : Nonempty ι := (IsConvexWeight.nonempty ⟨fun i ↦ (hw_pos i).le, hw_sum⟩)
  rw [affineIndependent_iff_of_fintype] at hv
  push Not at hv
  obtain ⟨d, hd_sum, hd_vsub, j, hdj⟩ := hv
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ d v hd_sum (0 : V),
    Finset.weightedVSubOfPoint_apply] at hd_vsub
  simp only [vsub_eq_sub, sub_zero] at hd_vsub
  let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hα_pos : 0 < α_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw_pos i
  have hα_le : ∀ i, α_min ≤ w i := fun i ↦ Finset.inf'_le w (Finset.mem_univ i)
  let M : ℝ := 1 + ∑ i, |d i|
  have hM_pos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (d i)
    linarith
  let ε : ℝ := α_min / M
  have hε_pos : 0 < ε := div_pos hα_pos hM_pos
  let w' : ι → ℝ := fun i ↦ w i + ε * d i
  refine ⟨w', ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · have habs_le : |d i| ≤ M := by
      have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (d k)) (Finset.mem_univ i)
      linarith
    have hmul_le : ε * |d i| ≤ α_min := by
      calc
        ε * |d i| = α_min * (|d i| / M) := by ring
        _ ≤ α_min * 1 := by gcongr; exact (div_le_one hM_pos).mpr habs_le
        _ = α_min := mul_one _
    have hlow : -α_min ≤ ε * d i := by
      calc
        -α_min ≤ -(ε * |d i|) := neg_le_neg hmul_le
        _ = ε * (-|d i|) := by ring
        _ ≤ ε * d i := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) hε_pos.le
    linarith [hα_le i]
  · simp_rw [w', Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hd_sum, mul_zero, add_zero]
  · intro heq
    have hval := congrFun heq j
    dsimp [w'] at hval
    exact (mul_ne_zero hε_pos.ne' hdj) (by linarith)
  · simp_rw [w', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hd_vsub,
      smul_zero, add_zero]

/-- Every point of `convexHull ℝ (Set.range v)` has a unique convex combination in terms of a
finite family `v : ι → V` if and only if `v` is affinely independent over `ℝ`. -/
theorem forall_hasUniqueConvexCombination_iff_affineIndependent [Fintype ι] (v : ι → V) :
    (∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) ↔
      AffineIndependent ℝ v := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ affineIndependent_of_subsingleton ℝ v, fun _ x hx ↦ ?_⟩
    simp [Set.range_eq_empty] at hx
  · constructor
    · intro huniq
      by_contra hdep
      have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      let w₀ : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
      have hw₀_sum : ∑ i, w₀ i = 1 := by simp [w₀, hcard_pos.ne']
      have hw₀ : IsConvexWeight ι w₀ := ⟨fun _ ↦ inv_nonneg.mpr hcard_pos.le, hw₀_sum⟩
      obtain ⟨w', hw', hne, hsum⟩ :=
        exists_ne_weight_of_not_affineIndependent hdep (fun _ ↦ inv_pos.mpr hcard_pos) hw₀_sum
      have hx : ∑ i, w₀ i • v i ∈ convexHull ℝ (Set.range v) :=
        mem_convexHull_range_iff_exists_isConvexWeight.mpr ⟨w₀, hw₀, rfl⟩
      exact hne ((huniq _ hx).2 hw' hw₀ hsum rfl)
    · intro haff x hx
      refine ⟨hx, fun w₁ w₂ hw₁ hw₂ hx₁ hx₂ ↦ ?_⟩
      have hcomb : Finset.univ.affineCombination ℝ v w₁ = Finset.univ.affineCombination ℝ v w₂ := by
        rw [Finset.affineCombination_eq_linear_combination Finset.univ v w₁ hw₁.2,
          Finset.affineCombination_eq_linear_combination Finset.univ v w₂ hw₂.2, hx₁, hx₂]
      simpa using (affineIndependent_iff_indicator_eq_of_affineCombination_eq ℝ v).mp haff
        Finset.univ Finset.univ w₁ w₂ hw₁.2 hw₂.2 hcomb

/-- Affine independence of `v : Fin (k + 1) → V` is equivalent to linear independence of the
differences `v i.castSucc - v (Fin.last k)` for `i : Fin k`. -/
theorem affineIndependent_fin_succ_iff_linearIndependent {k : ℕ} (v : Fin (k + 1) → V) :
    AffineIndependent ℝ v ↔
      LinearIndependent ℝ (fun i : Fin k ↦ v i.castSucc - v (Fin.last k)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v (Fin.last k)]
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ Fin.last k} :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun x ↦ x.1.castPred x.2
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2) }
  exact (linearIndependent_equiv e).symm

/-- Affine independence of `v : Fin K → V` for `1 ≤ K` is equivalent to linear independence of the
differences `v j - v (K - 1)` for `j : Fin (K - 1)`. -/
theorem affineIndependent_fin_iff_linearIndependent {K : ℕ} (hK : 1 ≤ K) (v : Fin K → V) :
    AffineIndependent ℝ v ↔
      LinearIndependent ℝ (fun j : Fin (K - 1) ↦ v ⟨j.val, by omega⟩ - v ⟨K - 1, by omega⟩) := by
  let lastK : Fin K := ⟨K - 1, by omega⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v lastK]
  let e : Fin (K - 1) ≃ {x : Fin K // x ≠ lastK} :=
    { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, fun h ↦ by
        have hval := congrArg Fin.val h; dsimp [lastK] at hval; omega⟩
      invFun := fun x ↦ ⟨x.1.val, by
        have hlt := x.1.isLt; have hne : x.1.val ≠ K - 1 := fun h ↦ x.2 (Fin.ext h); omega⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  exact (linearIndependent_equiv e).symm

/-- Every element of the convex hull of `v : Fin (k + 1) → V` has a unique convex combination if
and only if `v 0 - v k, ..., v (k - 1) - v k` are linearly independent. -/
theorem forall_hasUniqueConvexCombination_iff_linearIndependent {k : ℕ}
    (v : Fin (k + 1) → V) :
    (∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) ↔
      LinearIndependent ℝ (fun i : Fin k ↦ v i.castSucc - v (Fin.last k)) :=
  (forall_hasUniqueConvexCombination_iff_affineIndependent v).trans
    (affineIndependent_fin_succ_iff_linearIndependent v)

/-- `Fin K` version of the linear-independence criterion for unique convex combinations when
`1 ≤ K`. -/
theorem forall_hasUniqueConvexCombination_fin_iff_linearIndependent {K : ℕ} (hK : 1 ≤ K)
    (v : Fin K → V) :
    (∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) ↔
      LinearIndependent ℝ (fun j : Fin (K - 1) ↦ v ⟨j.val, by omega⟩ - v ⟨K - 1, by omega⟩) :=
  (forall_hasUniqueConvexCombination_iff_affineIndependent v).trans
    (affineIndependent_fin_iff_linearIndependent hK v)

/-- If a vector `x` admits two distinct convex weight representations along `v`, then it admits
infinitely many convex weight representations along `v`. -/
theorem infinite_isConvexWeight_of_ne [Fintype ι] {v : ι → V} {x : V} {w₁ w₂ : ι → ℝ}
    (hw₁ : IsConvexWeight ι w₁) (hw₂ : IsConvexWeight ι w₂) (hne : w₁ ≠ w₂)
    (hx₁ : ∑ i, w₁ i • v i = x) (hx₂ : ∑ i, w₂ i • v i = x) :
    {w : ι → ℝ | IsConvexWeight ι w ∧ ∑ i, w i • v i = x}.Infinite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
  let f : Set.Icc (0 : ℝ) 1 → ι → ℝ := fun α i ↦ α.val * w₁ i + (1 - α.val) * w₂ i
  refine Set.infinite_of_injective_forall_mem ?_ (f := f) ?_
  · intro α₁ α₂ hα
    have hval := congrFun hα i₀
    dsimp [f] at hval
    have hsub : (α₁.val - α₂.val) * (w₁ i₀ - w₂ i₀) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hα_eq | hw_eq
    · exact Subtype.ext (sub_eq_zero.mp hα_eq)
    · exact absurd (sub_eq_zero.mp hw_eq) hi₀
  · intro α
    refine ⟨hw₁.convex_comb hw₂ α.2.1 (sub_nonneg.mpr α.2.2) (add_sub_cancel _ _), ?_⟩
    simp_rw [f, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx₁, hx₂,
      ← add_smul, add_sub_cancel, one_smul]

/-- Any point in `convexHull ℝ (Set.range v)` without a unique convex combination has infinitely
many convex combinations. -/
theorem infinite_isConvexWeight_of_not_hasUniqueConvexCombination [Fintype ι] {v : ι → V}
    {x : V} (hx : x ∈ convexHull ℝ (Set.range v)) (hnot : ¬ HasUniqueConvexCombination v x) :
    {w : ι → ℝ | IsConvexWeight ι w ∧ ∑ i, w i • v i = x}.Infinite := by
  rw [hasUniqueConvexCombination_iff] at hnot
  push Not at hnot
  obtain ⟨w₁, w₂, hw₁, hw₂, hx₁, hx₂, hne⟩ := hnot hx
  exact infinite_isConvexWeight_of_ne hw₁ hw₂ hne hx₁ hx₂

end ConvexHullDecompositions

/-! ### Open convex combinations and open convex hulls -/

/-- `IsOpenConvexWeight ι w` states that `w : ι → ℝ` has strictly positive coordinates summing to
`1`. -/
def IsOpenConvexWeight (ι : Type*) [Fintype ι] (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∑ i, w i = 1

section OpenConvexHull

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

theorem isOpenConvexWeight_def (w : ι → ℝ) :
    IsOpenConvexWeight ι w = ((∀ i, 0 < w i) ∧ ∑ i, w i = 1) := rfl

@[simp, grind =]
theorem isOpenConvexWeight_iff {w : ι → ℝ} :
    IsOpenConvexWeight ι w ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- Every open convex weight is a convex weight. -/
theorem IsOpenConvexWeight.isConvexWeight {w : ι → ℝ} (hw : IsOpenConvexWeight ι w) :
    IsConvexWeight ι w :=
  ⟨fun i ↦ (hw.1 i).le, hw.2⟩

/-- `openConvexHull v` is the set of all open convex combinations of a finite family `v : ι → V`. -/
def openConvexHull (v : ι → V) : Set V :=
  {x | ∃ w : ι → ℝ, IsOpenConvexWeight ι w ∧ ∑ i, w i • v i = x}

theorem openConvexHull_def (v : ι → V) :
    openConvexHull v = {x | ∃ w : ι → ℝ, IsOpenConvexWeight ι w ∧ ∑ i, w i • v i = x} := rfl

@[simp, grind =]
theorem mem_openConvexHull_iff {v : ι → V} {x : V} :
    x ∈ openConvexHull v ↔ ∃ w : ι → ℝ, IsOpenConvexWeight ι w ∧ ∑ i, w i • v i = x := Iff.rfl

/-- The open convex hull of a single vector `v : Fin 1 → V` is the singleton `{v 0}`. -/
theorem openConvexHull_fin_one (v : Fin 1 → V) : openConvexHull v = {v 0} := by
  ext x
  simp only [mem_openConvexHull_iff, isOpenConvexWeight_iff, Set.mem_singleton_iff,
    Fin.sum_univ_one]
  constructor
  · rintro ⟨w, ⟨-, hw₁⟩, rfl⟩
    rw [hw₁, one_smul]
  · rintro rfl
    exact ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, rfl⟩, one_smul ℝ (v 0)⟩

/-- The open convex hull of a constant nonempty finite family `fun _ : Fin m ↦ c` is `{c}`. -/
theorem openConvexHull_const {m : ℕ} (hm : 1 ≤ m) (c : V) :
    openConvexHull (fun _ : Fin m ↦ c) = {c} := by
  ext x
  simp only [mem_openConvexHull_iff, isOpenConvexWeight_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨-, hw₁⟩, rfl⟩
    rw [← Finset.sum_smul, hw₁, one_smul]
  · rintro rfl
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨fun _ ↦ (m : ℝ)⁻¹, ⟨fun _ ↦ inv_pos.mpr hm_pos, ?_⟩, ?_⟩
    · simp [hm_pos.ne']
    · rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hm_pos.ne', one_smul]

/-- The open convex hull of any finite family `v : ι → V` is convex. -/
theorem convex_openConvexHull (v : ι → V) : Convex ℝ (openConvexHull v) := by
  rintro x ⟨w₁, hw₁, rfl⟩ y ⟨w₂, hw₂, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hw₂.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i).le)
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- For a nonempty finite index type, `openConvexHull v` is nonempty (witnessed by uniform weights
`1 / |ι|`). -/
theorem openConvexHull_nonempty [Nonempty ι] (v : ι → V) : (openConvexHull v).Nonempty := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨∑ i, (Fintype.card ι : ℝ)⁻¹ • v i, fun _ ↦ (Fintype.card ι : ℝ)⁻¹,
    ⟨fun _ ↦ inv_pos.mpr hcard, ?_⟩, rfl⟩
  simp [hcard.ne']

/-- The open convex hull is contained in the convex hull of the generators. -/
theorem openConvexHull_subset_convexHull (v : ι → V) :
    openConvexHull v ⊆ convexHull ℝ (Set.range v) := by
  rintro x ⟨w, hw, rfl⟩
  exact mem_convexHull_range_iff_exists_isConvexWeight.mpr ⟨w, hw.isConvexWeight, rfl⟩

/-- Combined statement of the convexity, nonemptiness, and inclusion properties of
`openConvexHull v` for a nonempty finite family `v`. -/
theorem openConvexHull_convex_and_nonempty_and_subset [Nonempty ι] (v : ι → V) :
    Convex ℝ (openConvexHull v) ∧
      (openConvexHull v).Nonempty ∧
      openConvexHull v ⊆ convexHull ℝ (Set.range v) :=
  ⟨convex_openConvexHull v, openConvexHull_nonempty v, openConvexHull_subset_convexHull v⟩

/-- If `v : ι → V` is not affinely independent and `w` is an open convex weight, then there exists a
second convex weight `w' ≠ w` representing the exact same convex combination along `v`. -/
theorem exists_ne_isConvexWeight_of_not_affineIndependent {v : ι → V}
    (hv : ¬ AffineIndependent ℝ v) {w : ι → ℝ} (hw : IsOpenConvexWeight ι w) :
    ∃ w' : ι → ℝ, IsConvexWeight ι w' ∧ w' ≠ w ∧ ∑ i, w' i • v i = ∑ i, w i • v i :=
  exists_ne_weight_of_not_affineIndependent hv hw.1 hw.2

/-- If `v 0 - v k, ..., v (k - 1) - v k` are linearly dependent and `w` is an open convex weight on
`Fin (k + 1)`, there exists a distinct convex weight `w' ≠ w` with the same combination along `v`.
-/
theorem exists_ne_isConvexWeight_of_not_linearIndependent {k : ℕ} {v : Fin (k + 1) → V}
    (hv : ¬ LinearIndependent ℝ (fun i : Fin k ↦ v i.castSucc - v (Fin.last k)))
    {w : Fin (k + 1) → ℝ} (hw : IsOpenConvexWeight (Fin (k + 1)) w) :
    ∃ w' : Fin (k + 1) → ℝ,
      IsConvexWeight (Fin (k + 1)) w' ∧ w' ≠ w ∧ ∑ i, w' i • v i = ∑ i, w i • v i :=
  exists_ne_isConvexWeight_of_not_affineIndependent
    (mt (affineIndependent_fin_succ_iff_linearIndependent v).mp hv) hw

/-- `Fin K` version of `exists_ne_isConvexWeight_of_not_linearIndependent` for `1 ≤ K`. -/
theorem exists_ne_isConvexWeight_fin_of_not_linearIndependent {K : ℕ} (hK : 1 ≤ K) {v : Fin K → V}
    (hv : ¬ LinearIndependent ℝ (fun j : Fin (K - 1) ↦ v ⟨j.val, by omega⟩ - v ⟨K - 1, by omega⟩))
    {w : Fin K → ℝ} (hw : IsOpenConvexWeight (Fin K) w) :
    ∃ w' : Fin K → ℝ,
      IsConvexWeight (Fin K) w' ∧ w' ≠ w ∧ ∑ i, w' i • v i = ∑ i, w i • v i :=
  exists_ne_isConvexWeight_of_not_affineIndependent
    (mt (affineIndependent_fin_iff_linearIndependent hK v).mp hv) hw

/-- Equivalence between existence of a non-uniquely decomposable point in
`convexHull ℝ (Set.range v)` and non-uniqueness throughout `openConvexHull v`. -/
theorem exists_not_hasUniqueConvexCombination_iff_forall_openConvexHull [Nonempty ι]
    (v : ι → V) :
    (∃ x ∈ convexHull ℝ (Set.range v), ¬ HasUniqueConvexCombination v x) ↔
      ∀ x ∈ openConvexHull v, ¬ HasUniqueConvexCombination v x := by
  constructor
  · rintro ⟨x₀, hx₀, hnot₀⟩ x ⟨w, hw, rfl⟩ huniq
    have hnot_aff : ¬ AffineIndependent ℝ v := fun haff ↦
      hnot₀ ((forall_hasUniqueConvexCombination_iff_affineIndependent v).mpr haff x₀ hx₀)
    obtain ⟨w', hw', hne, hsum⟩ := exists_ne_isConvexWeight_of_not_affineIndependent hnot_aff hw
    exact hne (huniq.2 hw' hw.isConvexWeight hsum rfl)
  · intro h
    obtain ⟨x, hx⟩ := openConvexHull_nonempty v
    exact ⟨x, openConvexHull_subset_convexHull v hx, h x hx⟩

/-- Equivalence between non-uniqueness throughout `openConvexHull v` and infinitely many convex
combinations throughout `openConvexHull v`. -/
theorem forall_openConvexHull_not_hasUniqueConvexCombination_iff_infinite
    (v : ι → V) :
    (∀ x ∈ openConvexHull v, ¬ HasUniqueConvexCombination v x) ↔
      ∀ x ∈ openConvexHull v,
        {w : ι → ℝ | IsConvexWeight ι w ∧ ∑ i, w i • v i = x}.Infinite := by
  constructor
  · intro h x hx
    exact infinite_isConvexWeight_of_not_hasUniqueConvexCombination
      (openConvexHull_subset_convexHull v hx) (h x hx)
  · intro h x hx huniq
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := (h x hx).nontrivial
    exact hne (huniq.2 hw₁.1 hw₂.1 hw₁.2 hw₂.2)

/-- Equivalence between existence of a non-uniquely decomposable point in
`convexHull ℝ (Set.range v)` and infinitely many convex combinations throughout
`openConvexHull v`. -/
theorem exists_not_hasUniqueConvexCombination_iff_forall_openConvexHull_infinite [Nonempty ι]
    (v : ι → V) :
    (∃ x ∈ convexHull ℝ (Set.range v), ¬ HasUniqueConvexCombination v x) ↔
      ∀ x ∈ openConvexHull v,
        {w : ι → ℝ | IsConvexWeight ι w ∧ ∑ i, w i • v i = x}.Infinite :=
  (exists_not_hasUniqueConvexCombination_iff_forall_openConvexHull v).trans
    (forall_openConvexHull_not_hasUniqueConvexCombination_iff_infinite v)

/-- For a nonempty finite family `v : ι → V`, the following are equivalent:
1. Some point in `convexHull ℝ (Set.range v)` fails to have a unique convex combination.
2. Every point in `openConvexHull v` fails to have a unique convex combination.
3. Every point in `openConvexHull v` admits infinitely many convex combinations. -/
theorem not_hasUniqueConvexCombination_tfae [Nonempty ι] (v : ι → V) :
    [ ∃ x ∈ convexHull ℝ (Set.range v), ¬ HasUniqueConvexCombination v x,
      ∀ x ∈ openConvexHull v, ¬ HasUniqueConvexCombination v x,
      ∀ x ∈ openConvexHull v,
        {w : ι → ℝ | IsConvexWeight ι w ∧ ∑ i, w i • v i = x}.Infinite ].TFAE := by
  tfae_have 1 ↔ 2 := exists_not_hasUniqueConvexCombination_iff_forall_openConvexHull v
  tfae_have 2 ↔ 3 := forall_openConvexHull_not_hasUniqueConvexCombination_iff_infinite v
  tfae_finish

end OpenConvexHull

/-! ### Topological openness of `openConvexHull` in $\mathbb{R}^n$ -/

section OpenConvexHullTopology

private lemma not_isOpen_singleton_pi {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) :
    ¬ IsOpen ({c} : Set (Fin n → ℝ)) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen c (Set.mem_singleton c)
  let y : Fin n → ℝ := fun i ↦ c i + ε / 2
  have hy_mem : y ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    dsimp [y]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have hy_eq : y = c := Set.mem_singleton_iff.mp (hball hy_mem)
  have hval := congrFun hy_eq ⟨0, by omega⟩
  dsimp [y] at hval
  linarith

/-- For `1 ≤ n` and `v : Fin 1 → (Fin n → ℝ)`, `openConvexHull v` is not topologically open in
`Fin n → ℝ`. -/
theorem not_isOpen_openConvexHull_fin_one {n : ℕ} (hn : 1 ≤ n) (v : Fin 1 → (Fin n → ℝ)) :
    ¬ IsOpen (openConvexHull v) := by
  rw [openConvexHull_fin_one v]
  exact not_isOpen_singleton_pi hn (v 0)

/-- For `1 ≤ n`, `1 ≤ m`, and any constant family `fun _ : Fin m ↦ c` in `Fin n → ℝ` (in particular
for `m = 3 > 2`), `openConvexHull` equals `{c}` and is not topologically open. -/
theorem not_isOpen_openConvexHull_const {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (c : Fin n → ℝ) :
    ¬ IsOpen (openConvexHull (fun _ : Fin m ↦ c)) := by
  rw [openConvexHull_const hm c]
  exact not_isOpen_singleton_pi hn c

/-- In `Fin n → ℝ`, the open convex hull of a finite family `v : ι → (Fin n → ℝ)` (with base index
`i₀ : ι`) is topologically open if and only if the differences `v i - v i₀` span `Fin n → ℝ`. -/
theorem isOpen_openConvexHull_iff_span_eq_top {ι : Type*} [Fintype ι] {n : ℕ} (i₀ : ι)
    (v : ι → (Fin n → ℝ)) :
    IsOpen (openConvexHull v) ↔
      Submodule.span ℝ (Set.range fun i ↦ v i - v i₀) = ⊤ := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range fun i ↦ v i - v i₀)
  constructor
  · intro hopen
    obtain ⟨x, w, hw, rfl⟩ := openConvexHull_nonempty v
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (∑ i, w i • v i) ⟨w, hw, rfl⟩
    have hmem_sub : ∀ y ∈ openConvexHull v, y - v i₀ ∈ S := by
      rintro y ⟨wy, hwy, rfl⟩
      have hrewrite : (∑ i, wy i • v i) - v i₀ = ∑ i, wy i • (v i - v i₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwy.2, one_smul]
      rw [hrewrite]
      exact Submodule.sum_mem S fun i _ ↦
        Submodule.smul_mem S (wy i) (Submodule.subset_span (Set.mem_range_self i))
    have hx_sub : (∑ i, w i • v i) - v i₀ ∈ S := hmem_sub _ ⟨w, hw, rfl⟩
    rw [eq_top_iff]
    intro z _
    let t : ℝ := ε / (2 * (1 + ‖z‖))
    have hdenom : 0 < 2 * (1 + ‖z‖) := by positivity
    have ht_pos : 0 < t := div_pos hε hdenom
    let y : Fin n → ℝ := (∑ i, w i • v i) + t • z
    have hy_ball : y ∈ Metric.ball (∑ i, w i • v i) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc
        t * ‖z‖ = ε * (‖z‖ / (2 * (1 + ‖z‖))) := by ring
        _ < ε * 1 := by
          gcongr
          rw [div_lt_one hdenom]
          linarith [norm_nonneg z]
        _ = ε := mul_one _
    have hy_sub : y - v i₀ ∈ S := hmem_sub y (hball hy_ball)
    have htz_mem : t • z ∈ S := by
      have heq : t • z = (y - v i₀) - ((∑ i, w i • v i) - v i₀) := by dsimp [y]; abel
      exact heq ▸ S.sub_mem hy_sub hx_sub
    simpa [ht_pos.ne'] using S.smul_mem t⁻¹ htz_mem
  · intro hspan
    let L : (ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Fintype.linearCombination ℝ (fun i ↦ v i - v i₀)
    have hsurj : Function.Surjective L :=
      LinearMap.range_eq_top.mp (by rw [Fintype.range_linearCombination, hspan])
    obtain ⟨R, hR⟩ := Module.projective_lifting_property L LinearMap.id hsurj
    have hR_cont : Continuous R := R.continuous_of_finiteDimensional
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨w, hw, rfl⟩
    let x₀ : Fin n → ℝ := ∑ i, w i • v i
    let W : (Fin n → ℝ) → ι → ℝ := fun y i ↦
      w i + R (y - x₀) i - if i = i₀ then ∑ j, R (y - x₀) j else 0
    let U : Set (Fin n → ℝ) := ⋂ i : ι, {y : Fin n → ℝ | 0 < W y i}
    have hU_open : IsOpen U := by
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hcont_i : Continuous (fun y ↦ W y i) := by
        by_cases hi : i = i₀ <;> simp only [W, hi, ↓reduceIte] <;> fun_prop
      exact isOpen_lt continuous_const hcont_i
    have hx_mem : x₀ ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, W, sub_self, map_zero, Pi.zero_apply,
        add_zero, Finset.sum_const_zero, ite_self, sub_zero]
      exact hw.1
    refine Filter.mem_of_superset (hU_open.mem_nhds hx_mem) fun y hy ↦ ?_
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hy
    refine ⟨W y, ⟨hy, ?_⟩, ?_⟩
    · simp_rw [W, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [hw.2]
    · have hL_apply : ∑ i, R (y - x₀) i • (v i - v i₀) = y - x₀ := by
        simpa [L, Fintype.linearCombination_apply] using LinearMap.congr_fun hR (y - x₀)
      calc
        ∑ i, W y i • v i
            = x₀ + (∑ i, R (y - x₀) i • v i) - (∑ j, R (y - x₀) j) • v i₀ := by
              simp_rw [W, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              simp [x₀]
        _ = x₀ + ∑ i, R (y - x₀) i • (v i - v i₀) := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]; abel
        _ = y := by rw [hL_apply, add_sub_cancel]

end OpenConvexHullTopology

/-! ### Minimal convex generating sets and extreme points -/

section MinimalAndExtreme

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `IsMinimalConvexGenSet S` states that removing any point `x ∈ S` strictly shrinks the convex
hull `convexHull ℝ S`. -/
def IsMinimalConvexGenSet (S : Set V) : Prop :=
  ∀ x ∈ S, convexHull ℝ (S \ {x}) ≠ convexHull ℝ S

theorem isMinimalConvexGenSet_def (S : Set V) :
    IsMinimalConvexGenSet S = (∀ x ∈ S, convexHull ℝ (S \ {x}) ≠ convexHull ℝ S) := rfl

@[simp, grind =]
theorem isMinimalConvexGenSet_iff {S : Set V} :
    IsMinimalConvexGenSet S ↔ ∀ x ∈ S, convexHull ℝ (S \ {x}) ≠ convexHull ℝ S := Iff.rfl

/-- A set `S` is a minimal convex generating set if and only if no `x ∈ S` lies in
`convexHull ℝ (S \ {x})`. -/
theorem isMinimalConvexGenSet_iff_notMem_convexHull_sdiff {S : Set V} :
    IsMinimalConvexGenSet S ↔ ∀ x ∈ S, x ∉ convexHull ℝ (S \ {x}) := by
  constructor
  · intro hS x hx hx_mem
    refine hS x hx (Set.Subset.antisymm (convexHull_mono Set.sdiff_subset) ?_)
    refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
    rcases eq_or_ne y x with rfl | hne
    · exact hx_mem
    · exact subset_convexHull ℝ (S \ {x}) ⟨hy, hne⟩
  · intro h x hx heq
    exact h x hx (heq.symm ▸ subset_convexHull ℝ S hx)

/-- The real line `ℝ` has no minimal convex generating set. -/
theorem not_exists_minimalConvexGenSet_real_univ :
    ¬ ∃ S : Set ℝ, convexHull ℝ S = Set.univ ∧ IsMinimalConvexGenSet S := by
  rintro ⟨S, hcov, hmin⟩
  have hne : S.Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), hcov]
    exact Set.univ_nonempty
  obtain ⟨y, hy⟩ := hne
  have hex_gt : ∃ z ∈ S, y < z := by
    by_contra! hle
    have hmem : y + 1 ∈ Set.Iic y :=
      convexHull_min (fun z hz ↦ Set.mem_Iic.mpr (hle z hz)) (convex_Iic y)
        (hcov ▸ Set.mem_univ (y + 1))
    simp at hmem; linarith
  have hex_lt : ∃ x ∈ S, x < y := by
    by_contra! hge
    have hmem : y - 1 ∈ Set.Ici y :=
      convexHull_min (fun x hx ↦ Set.mem_Ici.mpr (hge x hx)) (convex_Ici y)
        (hcov ▸ Set.mem_univ (y - 1))
    simp at hmem; linarith
  obtain ⟨z, hz, hyz⟩ := hex_gt
  obtain ⟨x, hx, hxy⟩ := hex_lt
  have hxz : 0 < z - x := by linarith
  have hy_seg : y ∈ segment ℝ x z := by
    refine ⟨(z - y) / (z - x), (y - x) / (z - x),
      div_nonneg (by linarith) hxz.le, div_nonneg (by linarith) hxz.le, ?_, ?_⟩
    · field_simp; ring
    · simp only [smul_eq_mul]; field_simp; ring
  have hy_hull : y ∈ convexHull ℝ (S \ {y}) :=
    (convex_convexHull ℝ (S \ {y})).segment_subset
      (subset_convexHull ℝ (S \ {y}) ⟨hx, hxy.ne⟩)
      (subset_convexHull ℝ (S \ {y}) ⟨hz, hyz.ne'⟩) hy_seg
  exact isMinimalConvexGenSet_iff_notMem_convexHull_sdiff.mp hmin y hy hy_hull

private lemma exists_minimalConvexGenSet_finset :
    ∀ (n : ℕ) (s : Finset V), s.card = n → s.Nonempty →
      ∃ t ⊆ s, t.Nonempty ∧
        convexHull ℝ (t : Set V) = convexHull ℝ (s : Set V) ∧
        IsMinimalConvexGenSet (t : Set V) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hcard hs_ne
    by_cases hmin : IsMinimalConvexGenSet (s : Set V)
    · exact ⟨s, Finset.Subset.refl s, hs_ne, rfl, hmin⟩
    · rw [isMinimalConvexGenSet_iff] at hmin
      push Not at hmin
      obtain ⟨x, hx_coe, hx_eq⟩ := hmin
      have hx : x ∈ s := Finset.mem_coe.mp hx_coe
      let s' : Finset V := s.erase x
      have hs'_card : s'.card < n := hcard ▸ Finset.card_erase_lt_of_mem hx
      have hs'_hull : convexHull ℝ (s' : Set V) = convexHull ℝ (s : Set V) := by
        simpa [s', Finset.coe_erase] using hx_eq
      have hs'_ne : s'.Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), hs'_hull,
          convexHull_nonempty_iff (𝕜 := ℝ), Finset.coe_nonempty]
        exact hs_ne
      obtain ⟨t, ht_sub, ht_ne, ht_hull, ht_min⟩ := ih s'.card hs'_card s' rfl hs'_ne
      exact ⟨t, ht_sub.trans (Finset.erase_subset x s), ht_ne, ht_hull.trans hs'_hull, ht_min⟩

/-- Every finite nonempty subset `S` of a real vector space contains a nonempty subset `T ⊆ S` that
generates the same convex hull and is minimal. -/
theorem exists_minimalConvexGenSet_of_finite {S : Set V} (hs : S.Finite) (hne : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ convexHull ℝ T = convexHull ℝ S ∧ IsMinimalConvexGenSet T := by
  obtain ⟨t, ht_sub, ht_ne, ht_hull, ht_min⟩ :=
    exists_minimalConvexGenSet_finset hs.toFinset.card hs.toFinset rfl
      ((Set.Finite.toFinset_nonempty hs).mpr hne)
  exact ⟨(t : Set V), fun x hx ↦ hs.mem_toFinset.mp (ht_sub hx),
    Finset.coe_nonempty.mpr ht_ne, by simpa [hs.coe_toFinset] using ht_hull, ht_min⟩

/-- Equivalence between `Set.extremePoints ℝ C` and the absence of distinct `y, z ∈ C` and
`α ∈ (0, 1)` with `x = α • y + (1 - α) • z`. -/
theorem mem_extremePoints_iff_not_exists_convex_comb {C : Set V} {x : V} :
    x ∈ C.extremePoints ℝ ↔
      x ∈ C ∧ ¬ ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧ ∃ α ∈ Set.Ioo (0 : ℝ) 1, x = α • y + (1 - α) • z := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h ⟨y, hy, z, hz, hyz, α, ⟨hα₀, hα₁⟩, hx_eq⟩
    obtain ⟨rfl, rfl⟩ :=
      h y hy z hz ⟨α, 1 - α, hα₀, sub_pos.mpr hα₁, add_sub_cancel _ _, hx_eq.symm⟩
    exact hyz rfl
  · rintro h y hy z hz ⟨a, b, ha, hb, hab, hx_eq⟩
    have hyz : y = z := by
      by_contra hne
      refine h ⟨y, hy, z, hz, hne, a, ⟨ha, by linarith⟩, ?_⟩
      rw [← hx_eq, show b = 1 - a by linarith]
    subst hyz
    have hzx : y = x := by rw [← hx_eq, ← add_smul, hab, one_smul]
    exact ⟨hzx, hzx⟩

/-- For `x ∈ C`, `x` is an extreme point of `C` if and only if there are no `y, z ∈ C` with `y ≠ z`
and `α ∈ (0, 1)` such that `x = α • y + (1 - α) • z`. -/
theorem mem_extremePoints_of_mem_iff {C : Set V} {x : V} (hx : x ∈ C) :
    x ∈ C.extremePoints ℝ ↔
      ¬ ∃ y ∈ C, ∃ z ∈ C, y ≠ z ∧ ∃ α ∈ Set.Ioo (0 : ℝ) 1, x = α • y + (1 - α) • z := by
  simpa [hx] using (mem_extremePoints_iff_not_exists_convex_comb (C := C) (x := x))

/-- If `S` is a minimal convex generating set, then `S` equals the set of all extreme points of
`convexHull ℝ S`. -/
theorem IsMinimalConvexGenSet.eq_extremePoints_convexHull {S : Set V}
    (hS : IsMinimalConvexGenSet S) :
    S = (convexHull ℝ S).extremePoints ℝ := by
  classical
  refine Set.Subset.antisymm ?_ extremePoints_convexHull_subset
  intro x hxS
  rw [mem_extremePoints_of_mem_iff (subset_convexHull ℝ S hxS)]
  rintro ⟨y, hyC, z, hzC, hyz, α, ⟨hα₀, hα₁⟩, hx_eq⟩
  rw [convexHull_eq_union_convexHull_finite_subsets] at hyC hzC
  simp only [Set.mem_iUnion] at hyC hzC
  obtain ⟨Fy, hFy_sub, hyF⟩ := hyC
  obtain ⟨Fz, hFz_sub, hzF⟩ := hzC
  let F : Finset V := Fy ∪ Fz
  have hF_sub : (F : Set V) ⊆ S := by
    rw [Finset.coe_union]; exact Set.union_subset hFy_sub hFz_sub
  obtain ⟨β, hβ₀, hβ₁, hy_sum⟩ := Finset.mem_convexHull'.mp
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hyF)
  obtain ⟨γ, hγ₀, hγ₁, hz_sum⟩ := Finset.mem_convexHull'.mp
    (convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right) hzF)
  let w : V → ℝ := fun u ↦ α * β u + (1 - α) * γ u
  have hw₀ : ∀ u ∈ F, 0 ≤ w u := fun u hu ↦
    add_nonneg (mul_nonneg hα₀.le (hβ₀ u hu)) (mul_nonneg (sub_nonneg.mpr hα₁.le) (hγ₀ u hu))
  have hw₁ : ∑ u ∈ F, w u = 1 := by
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ₁, hγ₁]
    ring
  have hx_sum : ∑ u ∈ F, w u • u = x := by
    calc
      ∑ u ∈ F, w u • u = α • (∑ u ∈ F, β u • u) + (1 - α) • (∑ u ∈ F, γ u • u) := by
        simp_rw [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      _ = x := by rw [hy_sum, hz_sum, hx_eq]
  have hnot_mem : x ∉ convexHull ℝ (S \ {x}) :=
    isMinimalConvexGenSet_iff_notMem_convexHull_sdiff.mp hS x hxS
  by_cases hxF : x ∈ F
  · have hwx_lt : w x < 1 := by
      have hβx_le : β x ≤ 1 := hβ₁ ▸ Finset.single_le_sum hβ₀ hxF
      have hγx_le : γ x ≤ 1 := hγ₁ ▸ Finset.single_le_sum hγ₀ hxF
      have hw_le : w x ≤ 1 := by dsimp [w]; nlinarith
      rcases hw_le.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hβx_eq : β x = 1 := by dsimp [w] at heq; nlinarith
        have hγx_eq : γ x = 1 := by dsimp [w] at heq; nlinarith
        have hβ_zero : ∀ u ∈ F.erase x, β u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ hβ₀ u (Finset.erase_subset x F hu)).mp
            (by linarith [Finset.add_sum_erase F β hxF])
        have hγ_zero : ∀ u ∈ F.erase x, γ u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ hγ₀ u (Finset.erase_subset x F hu)).mp
            (by linarith [Finset.add_sum_erase F γ hxF])
        have hy_eq_x : y = x := by
          rw [← hy_sum, ← Finset.add_sum_erase F (fun u ↦ β u • u) hxF, hβx_eq, one_smul,
            Finset.sum_eq_zero fun u hu ↦ by simp [hβ_zero u hu], add_zero]
        have hz_eq_x : z = x := by
          rw [← hz_sum, ← Finset.add_sum_erase F (fun u ↦ γ u • u) hxF, hγx_eq, one_smul,
            Finset.sum_eq_zero fun u hu ↦ by simp [hγ_zero u hu], add_zero]
        exact hyz (hy_eq_x.trans hz_eq_x.symm)
    have hdenom : 0 < 1 - w x := sub_pos.mpr hwx_lt
    have herase_sum : ∑ u ∈ F.erase x, (w u / (1 - w x)) = 1 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hsub : ∑ u ∈ F.erase x, w u = 1 - w x := by linarith [Finset.add_sum_erase F w hxF]
      rw [hsub, mul_inv_cancel₀ hdenom.ne']
    have herase_vec : ∑ u ∈ F.erase x, (w u / (1 - w x)) • u = x := by
      have hadd : w x • x + ∑ u ∈ F.erase x, w u • u = x :=
        (Finset.add_sum_erase F (fun u ↦ w u • u) hxF).trans hx_sum
      have hsub : ∑ u ∈ F.erase x, w u • u = (1 - w x) • x := by
        rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hadd
      calc
        ∑ u ∈ F.erase x, (w u / (1 - w x)) • u
            = (1 - w x)⁻¹ • ∑ u ∈ F.erase x, w u • u := by
              simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
        _ = x := by rw [hsub, inv_smul_smul₀ hdenom.ne' x]
    have hx_in_erase : x ∈ convexHull ℝ ((F.erase x : Finset V) : Set V) :=
      Finset.mem_convexHull'.mpr
        ⟨fun u ↦ w u / (1 - w x),
          fun u hu ↦ div_nonneg (hw₀ u (Finset.erase_subset x F hu)) hdenom.le,
          herase_sum, herase_vec⟩
    refine hnot_mem (convexHull_mono (fun u hu ↦ ?_) hx_in_erase)
    rw [Finset.mem_coe, Finset.mem_erase] at hu
    exact ⟨hF_sub hu.2, hu.1⟩
  · have hsub_sdiff : (F : Set V) ⊆ S \ {x} := fun u hu ↦
      ⟨hF_sub hu, fun hux ↦ hxF (Set.mem_singleton_iff.mp hux ▸ hu)⟩
    exact hnot_mem (convexHull_mono hsub_sdiff (Finset.mem_convexHull'.mpr ⟨w, hw₀, hw₁, hx_sum⟩))

/-- If `convexHull ℝ S = C` and `S` is minimal, then `S` is the set of extreme points of `C`. -/
theorem IsMinimalConvexGenSet.eq_extremePoints {S C : Set V} (hC : convexHull ℝ S = C)
    (hS : IsMinimalConvexGenSet S) : S = C.extremePoints ℝ :=
  hC ▸ hS.eq_extremePoints_convexHull

/-- A convex set `C` admits at most one minimal generating set. -/
theorem IsMinimalConvexGenSet.unique_of_convexHull_eq {S₁ S₂ C : Set V}
    (h₁ : convexHull ℝ S₁ = C) (h₂ : convexHull ℝ S₂ = C)
    (hm₁ : IsMinimalConvexGenSet S₁) (hm₂ : IsMinimalConvexGenSet S₂) : S₁ = S₂ :=
  (hm₁.eq_extremePoints h₁).trans (hm₂.eq_extremePoints h₂).symm

/-- If `C` is generated by its set of extreme points `C.extremePoints ℝ`, then `C.extremePoints ℝ`
is a minimal generating set. -/
theorem isMinimalConvexGenSet_extremePoints_of_convexHull_eq {C : Set V}
    (hC : convexHull ℝ (C.extremePoints ℝ) = C) :
    IsMinimalConvexGenSet (C.extremePoints ℝ) := by
  have hconv : Convex ℝ C := hC ▸ convex_convexHull ℝ (C.extremePoints ℝ)
  exact isMinimalConvexGenSet_iff_notMem_convexHull_sdiff.mpr
    (convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv.convexIndependent_extremePoints)

/-- For a set `S` generating `C` (`convexHull ℝ S = C`), `S` is minimal if and only if
`S = C.extremePoints ℝ`. -/
theorem isMinimalConvexGenSet_iff_eq_extremePoints {S C : Set V} (hC : convexHull ℝ S = C) :
    IsMinimalConvexGenSet S ↔ S = C.extremePoints ℝ :=
  ⟨fun hS ↦ hS.eq_extremePoints hC, fun hEq ↦
    hEq.symm ▸ isMinimalConvexGenSet_extremePoints_of_convexHull_eq (hEq ▸ hC)⟩

/-- `S` is a minimal convex generating set if and only if `S = (convexHull ℝ S).extremePoints ℝ`. -/
theorem isMinimalConvexGenSet_iff_eq_extremePoints_convexHull (S : Set V) :
    IsMinimalConvexGenSet S ↔ S = (convexHull ℝ S).extremePoints ℝ :=
  isMinimalConvexGenSet_iff_eq_extremePoints rfl

/-- For any finite nonempty subset `S` of a real vector space, `convexHull ℝ S` has a unique
minimal generating set. -/
theorem existsUnique_minimalConvexGenSet_of_finite {S : Set V} (hs : S.Finite) (hne : S.Nonempty) :
    ∃! T : Set V, convexHull ℝ T = convexHull ℝ S ∧ IsMinimalConvexGenSet T := by
  obtain ⟨T, -, -, hT_hull, hT_min⟩ := exists_minimalConvexGenSet_of_finite hs hne
  exact ⟨T, ⟨hT_hull, hT_min⟩, fun T' ⟨hT'_hull, hT'_min⟩ ↦
    hT'_min.unique_of_convexHull_eq hT'_hull hT_hull hT_min⟩

end MinimalAndExtreme

/-! ### Planar convex benchmark examples in $\mathbb{R}^2$ -/

section PlanarExamples

/-- The closed unit square $[0, 1] \times [0, 1] \subseteq \mathbb{R}^2$. -/
def unitSquare : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

theorem unitSquare_def :
    unitSquare = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitSquare_iff {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

private lemma extremePoints_Icc_zero_one :
    (Set.Icc (0 : ℝ) 1).extremePoints ℝ = {0, 1} := by
  ext t
  rw [mem_extremePoints_iff_not_exists_convex_comb]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨ht₀, ht₁⟩, hno⟩
    by_contra! hne
    refine hno ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, one_ne_zero,
      t, ⟨lt_of_le_of_ne ht₀ hne.1.symm, lt_of_le_of_ne ht₁ hne.2⟩, by simp⟩
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rintro ⟨y, ⟨hy₀, _⟩, z, ⟨hz₀, _⟩, hyz, α, ⟨hα₀, hα₁⟩, hsum⟩
      simp only [smul_eq_mul] at hsum
      exact hyz (by nlinarith)
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rintro ⟨y, ⟨_, hy₁⟩, z, ⟨_, hz₁⟩, hyz, α, ⟨hα₀, hα₁⟩, hsum⟩
      simp only [smul_eq_mul] at hsum
      exact hyz (by nlinarith)

/-- The extreme points of `unitSquare` are `(0, 0)`, `(0, 1)`, `(1, 0)`, and `(1, 1)`. -/
theorem extremePoints_unitSquare :
    unitSquare.extremePoints ℝ = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  have hprod : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp; tauto
  rw [hprod, extremePoints_prod, extremePoints_Icc_zero_one]
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

private lemma sq_norm2_convex_identity {p q : ℝ × ℝ} {a b : ℝ} (hab : a + b = 1) :
    (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 =
      a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
        a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma interior_disk_not_extreme {C : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hball : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 → q ∈ C) (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    p ∉ C.extremePoints ℝ := by
  rw [mem_extremePoints_iff_not_exists_convex_comb]
  rintro ⟨-, hno⟩
  let s : ℝ := p.1 ^ 2 + p.2 ^ 2
  let δ : ℝ := (1 - s) / 4
  have hs_lt : s < 1 := hp
  have hs_nonneg : 0 ≤ s := add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
  have hδ_eq : 4 * δ = 1 - s := by dsimp [δ]; ring
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ 1 / 4 := by linarith
  have hp1_sq : p.1 ^ 2 < 1 := by linarith [sq_nonneg p.2]
  have hp1_gt : -1 < p.1 := by nlinarith
  have hp1_lt : p.1 < 1 := by nlinarith
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
  let y : ℝ × ℝ := (p.1 - δ, p.2)
  let z : ℝ × ℝ := (p.1 + δ, p.2)
  have hy_lt : y.1 ^ 2 + y.2 ^ 2 < 1 := by
    have hexp : y.1 ^ 2 + y.2 ^ 2 = s - 2 * p.1 * δ + δ ^ 2 := by dsimp [y, s]; ring
    have hlin : -2 * p.1 * δ < 2 * δ := by nlinarith
    linarith
  have hz_lt : z.1 ^ 2 + z.2 ^ 2 < 1 := by
    have hexp : z.1 ^ 2 + z.2 ^ 2 = s + 2 * p.1 * δ + δ ^ 2 := by dsimp [z, s]; ring
    have hlin : 2 * p.1 * δ < 2 * δ := by nlinarith
    linarith
  refine hno ⟨y, hball y hy_lt, z, hball z hz_lt, ?_, 1 / 2, by norm_num, ?_⟩
  · intro heq
    have hfst := congrArg Prod.fst heq; dsimp [y, z] at hfst; linarith
  · ext <;> dsimp [y, z] <;> ring

private lemma boundary_circle_mem_extremePoints {C : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hpC : p ∈ C) (hp_eq : p.1 ^ 2 + p.2 ^ 2 = 1)
    (hC_le : ∀ q ∈ C, q.1 ^ 2 + q.2 ^ 2 ≤ 1) :
    p ∈ C.extremePoints ℝ := by
  rw [mem_extremePoints_of_mem_iff hpC]
  rintro ⟨y, hy, z, hz, hyz, α, ⟨hα₀, hα₁⟩, hp_comb⟩
  have hy_le := hC_le y hy
  have hz_le := hC_le z hz
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hid := sq_norm2_convex_identity (p := y) (q := z) (add_sub_cancel α 1)
  have hcomb1 : p.1 = α * y.1 + (1 - α) * z.1 := by simpa using congrArg Prod.fst hp_comb
  have hcomb2 : p.2 = α * y.2 + (1 - α) * z.2 := by simpa using congrArg Prod.snd hp_comb
  rw [← hcomb1, ← hcomb2, hp_eq] at hid
  have hprod_pos : 0 < α * (1 - α) := mul_pos hα₀ h1α
  have hsq_nonpos : (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 ≤ 0 := by nlinarith
  have hsq1 : (y.1 - z.1) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (y.2 - z.2)]) (sq_nonneg _)
  have hsq2 : (y.2 - z.2) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (y.1 - z.1)]) (sq_nonneg _)
  exact hyz (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)))

/-- The planar disk that includes the closed first-quadrant boundary arc and is open elsewhere:
`{(x, y) ∈ ℝ² | x² + y² ≤ 1 if x ≥ 0 ∧ y ≥ 0, else x² + y² < 1}`. -/
def quarterBoundaryDisk : Set (ℝ × ℝ) :=
  {p | if 0 ≤ p.1 ∧ 0 ≤ p.2 then p.1 ^ 2 + p.2 ^ 2 ≤ 1 else p.1 ^ 2 + p.2 ^ 2 < 1}

theorem quarterBoundaryDisk_def :
    quarterBoundaryDisk =
      {p : ℝ × ℝ | if 0 ≤ p.1 ∧ 0 ≤ p.2 then p.1 ^ 2 + p.2 ^ 2 ≤ 1 else p.1 ^ 2 + p.2 ^ 2 < 1} :=
  rfl

@[simp, grind =]
theorem mem_quarterBoundaryDisk_iff {p : ℝ × ℝ} :
    p ∈ quarterBoundaryDisk ↔
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then p.1 ^ 2 + p.2 ^ 2 ≤ 1 else p.1 ^ 2 + p.2 ^ 2 < 1 := Iff.rfl

private lemma norm2_le_one_of_mem_quarterBoundaryDisk {p : ℝ × ℝ}
    (hp : p ∈ quarterBoundaryDisk) : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
  rw [mem_quarterBoundaryDisk_iff] at hp
  split_ifs at hp <;> [exact hp; exact hp.le]

/-- `quarterBoundaryDisk` is a convex subset of `ℝ × ℝ`. -/
theorem convex_quarterBoundaryDisk : Convex ℝ quarterBoundaryDisk := by
  intro p hp q hq a b ha hb hab
  have hp_le := norm2_le_one_of_mem_quarterBoundaryDisk hp
  have hq_le := norm2_le_one_of_mem_quarterBoundaryDisk hq
  have hid := sq_norm2_convex_identity (p := p) (q := q) hab
  have hdiff_nonneg : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_le : (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1 := by nlinarith
  rw [mem_quarterBoundaryDisk_iff]
  change (if 0 ≤ a * p.1 + b * q.1 ∧ 0 ≤ a * p.2 + b * q.2 then
    (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
    else (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 < 1)
  split_ifs with hr_quad
  · exact hr_le
  · refine lt_of_le_of_ne hr_le fun hr_eq ↦ hr_quad ?_
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, one_mul, zero_add] at hr_eq ⊢
      rw [mem_quarterBoundaryDisk_iff] at hq
      split_ifs at hq with hq_quad
      · exact hq_quad
      · linarith
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp only [one_mul, zero_mul, add_zero] at hr_eq ⊢
        rw [mem_quarterBoundaryDisk_iff] at hp
        split_ifs at hp with hp_quad
        · exact hp_quad
        · linarith
      · have hp_eq : p.1 ^ 2 + p.2 ^ 2 = 1 := by nlinarith
        have hq_eq : q.1 ^ 2 + q.2 ^ 2 = 1 := by nlinarith
        have hp_quad : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
          rw [mem_quarterBoundaryDisk_iff] at hp; split_ifs at hp with h <;> [exact h; linarith]
        have hq_quad : 0 ≤ q.1 ∧ 0 ≤ q.2 := by
          rw [mem_quarterBoundaryDisk_iff] at hq; split_ifs at hq with h <;> [exact h; linarith]
        exact ⟨add_nonneg (mul_nonneg ha hp_quad.1) (mul_nonneg hb hq_quad.1),
          add_nonneg (mul_nonneg ha hp_quad.2) (mul_nonneg hb hq_quad.2)⟩

/-- The set of extreme points of `quarterBoundaryDisk` is the closed first-quadrant unit circle arc
`{(x, y) | x² + y² = 1 ∧ 0 ≤ x ∧ 0 ≤ y}`. -/
theorem extremePoints_quarterBoundaryDisk :
    quarterBoundaryDisk.extremePoints ℝ =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  ext p
  constructor
  · intro hp_ext
    have hp_mem : p ∈ quarterBoundaryDisk := extremePoints_subset hp_ext
    have hnot_lt : ¬ p.1 ^ 2 + p.2 ^ 2 < 1 := fun hlt ↦
      interior_disk_not_extreme
        (fun q hq ↦ by rw [mem_quarterBoundaryDisk_iff]; split_ifs <;> linarith) hlt hp_ext
    rw [mem_quarterBoundaryDisk_iff] at hp_mem
    split_ifs at hp_mem with hquad
    · exact ⟨le_antisymm hp_mem (not_lt.mp hnot_lt), hquad⟩
    · exact absurd hp_mem hnot_lt
  · rintro ⟨hp_eq, hp₁, hp₂⟩
    exact boundary_circle_mem_extremePoints (by simp [hp₁, hp₂, hp_eq]) hp_eq
      fun _ hq ↦ norm2_le_one_of_mem_quarterBoundaryDisk hq

/-- `quarterBoundaryDisk` is not generated by its set of extreme points. -/
theorem convexHull_extremePoints_quarterBoundaryDisk_ne :
    convexHull ℝ (quarterBoundaryDisk.extremePoints ℝ) ≠ quarterBoundaryDisk := by
  intro heq
  let Q₁ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  have hQ₁_conv : Convex ℝ Q₁ := fun p hp q hq a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
      add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
  have hsub : convexHull ℝ (quarterBoundaryDisk.extremePoints ℝ) ⊆ Q₁ := by
    rw [extremePoints_quarterBoundaryDisk]
    exact convexHull_min (fun p hp ↦ hp.2) hQ₁_conv
  have hneg_mem : ((-1 / 2 : ℝ), (0 : ℝ)) ∈ quarterBoundaryDisk := by
    rw [mem_quarterBoundaryDisk_iff]; norm_num
  rw [← heq] at hneg_mem
  have hneg_Q₁ : ((-1 / 2 : ℝ), (0 : ℝ)) ∈ Q₁ := hsub hneg_mem
  dsimp [Q₁] at hneg_Q₁
  linarith [hneg_Q₁.1]

/-- The closed unit disk `{(x, y) ∈ ℝ² | x² + y² ≤ 1}`. -/
def closedUnitDisk2 : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

theorem closedUnitDisk2_def :
    closedUnitDisk2 = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_closedUnitDisk2_iff {p : ℝ × ℝ} :
    p ∈ closedUnitDisk2 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := Iff.rfl

/-- The unit circle `{(x, y) ∈ ℝ² | x² + y² = 1}`. -/
def unitCircle2 : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1}

theorem unitCircle2_def :
    unitCircle2 = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := rfl

@[simp, grind =]
theorem mem_unitCircle2_iff {p : ℝ × ℝ} :
    p ∈ unitCircle2 ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := Iff.rfl

/-- `closedUnitDisk2` is convex. -/
theorem convex_closedUnitDisk2 : Convex ℝ closedUnitDisk2 := by
  intro p hp q hq a b ha hb hab
  rw [mem_closedUnitDisk2_iff] at hp hq ⊢
  change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
  have hid := sq_norm2_convex_identity (p := p) (q := q) hab
  have hdiff : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

/-- The extreme points of `closedUnitDisk2` are precisely `unitCircle2`. -/
theorem extremePoints_closedUnitDisk2 :
    closedUnitDisk2.extremePoints ℝ = unitCircle2 := by
  ext p
  constructor
  · intro hp_ext
    have hp_le : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := extremePoints_subset hp_ext
    have hnot_lt : ¬ p.1 ^ 2 + p.2 ^ 2 < 1 := fun hlt ↦
      interior_disk_not_extreme (fun _ hq ↦ hq.le) hlt hp_ext
    exact le_antisymm hp_le (not_lt.mp hnot_lt)
  · intro hp_eq
    rw [mem_unitCircle2_iff] at hp_eq
    exact boundary_circle_mem_extremePoints hp_eq.le hp_eq fun _ hq ↦ hq

/-- `unitCircle2` generates `closedUnitDisk2` as its convex hull. -/
theorem convexHull_unitCircle2 : convexHull ℝ unitCircle2 = closedUnitDisk2 := by
  refine Set.Subset.antisymm
    (convexHull_min (fun p hp ↦ (mem_unitCircle2_iff.mp hp).le) convex_closedUnitDisk2) ?_
  intro p hp
  rw [mem_closedUnitDisk2_iff] at hp
  have hs_nonneg : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)
  rcases hs_nonneg.eq_or_lt with hs_zero | hs_pos
  · have hp1 : p.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _))
    have hp2 : p.2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p.1]) (sq_nonneg _))
    have hp_eq : p = (0, 0) := Prod.ext hp1 hp2
    rw [hp_eq]
    have hmem1 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ unitCircle2 :=
      subset_convexHull ℝ unitCircle2 (by simp)
    have hmem2 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ unitCircle2 :=
      subset_convexHull ℝ unitCircle2 (by simp)
    refine (convex_convexHull ℝ unitCircle2).segment_subset hmem1 hmem2
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num
  · let r : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
    have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr hp
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hs_pos.le
    let u₁ : ℝ × ℝ := (p.1 / r, p.2 / r)
    let u₂ : ℝ × ℝ := (-p.1 / r, -p.2 / r)
    have hu₁ : u₁ ∈ convexHull ℝ unitCircle2 := subset_convexHull ℝ unitCircle2
      (by rw [mem_unitCircle2_iff]; dsimp [u₁]; field_simp; linarith)
    have hu₂ : u₂ ∈ convexHull ℝ unitCircle2 := subset_convexHull ℝ unitCircle2
      (by rw [mem_unitCircle2_iff]; dsimp [u₂]; field_simp; linarith)
    refine (convex_convexHull ℝ unitCircle2).segment_subset hu₁ hu₂
      ⟨(1 + r) / 2, (1 - r) / 2, by linarith, by linarith, by ring, ?_⟩
    ext <;> dsimp [u₁, u₂] <;> field_simp <;> ring

/-- `unitCircle2` is the minimal convex generating set of `closedUnitDisk2`. -/
theorem isMinimalConvexGenSet_unitCircle2 : IsMinimalConvexGenSet unitCircle2 := by
  rw [← extremePoints_closedUnitDisk2]
  exact isMinimalConvexGenSet_extremePoints_of_convexHull_eq
    (extremePoints_closedUnitDisk2.symm ▸ convexHull_unitCircle2)

/-- `(0, 0) ∈ closedUnitDisk2` admits two distinct midpoint convex decompositions in terms of the
minimal generating set `unitCircle2`: `(-1, 0), (1, 0)` and `(0, -1), (0, 1)`. -/
theorem unitCircle2_nonunique_zero_decomposition :
    ((-1 : ℝ), (0 : ℝ)) ∈ unitCircle2 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ unitCircle2 ∧
      ((0 : ℝ), (-1 : ℝ)) ∈ unitCircle2 ∧
      ((0 : ℝ), (1 : ℝ)) ∈ unitCircle2 ∧
      (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) = (0, 0) ∧
      (1 / 2 : ℝ) • ((0 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) = (0, 0) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;> (ext <;> norm_num)

end PlanarExamples

/-! ### Unique convex decomposition implies extreme and minimal generators -/

section UniqueImpliesExtreme

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section FintypeIndex

variable {ι : Type*} [Fintype ι]

/-- If every element of `convexHull ℝ (Set.range v)` has a unique convex combination in terms of
`v`, then `v` is injective. -/
theorem injective_of_forall_hasUniqueConvexCombination {v : ι → V}
    (h : ∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) :
    Function.Injective v := by
  classical
  intro i j hij
  have hx : v i ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ (Set.range v) (Set.mem_range_self i)
  have heq : Pi.single i (1 : ℝ) = Pi.single j (1 : ℝ) :=
    (h (v i) hx).2 (IsConvexWeight.single i) (IsConvexWeight.single j)
      (by simp) (by simp [hij])
  have hval := congrFun heq i
  by_contra hne
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval

/-- If every element of `convexHull ℝ (Set.range v)` has a unique convex combination in terms of
`v`, then `Set.range v` is the set of extreme points of `convexHull ℝ (Set.range v)`. -/
theorem range_eq_extremePoints_of_forall_hasUniqueConvexCombination {v : ι → V}
    (h : ∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) :
    Set.range v = (convexHull ℝ (Set.range v)).extremePoints ℝ := by
  classical
  refine Set.Subset.antisymm ?_ extremePoints_convexHull_subset
  rintro _ ⟨j, rfl⟩
  have hvj : v j ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ (Set.range v) (Set.mem_range_self j)
  rw [mem_extremePoints_iff_left]
  refine ⟨hvj, fun y hy z hz ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩
  obtain ⟨β, hβ, rfl⟩ := mem_convexHull_range_iff_exists_isConvexWeight.mp hy
  obtain ⟨γ, hγ, rfl⟩ := mem_convexHull_range_iff_exists_isConvexWeight.mp hz
  have hw : IsConvexWeight ι (fun i ↦ a * β i + b * γ i) :=
    hβ.convex_comb hγ ha.le hb.le hab
  have hw_sum : ∑ i, (a * β i + b * γ i) • v i = v j := by
    calc
      ∑ i, (a * β i + b * γ i) • v i
          = a • (∑ i, β i • v i) + b • (∑ i, γ i • v i) := by
            simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      _ = v j := hseg
  have heq : (fun i ↦ a * β i + b * γ i) = Pi.single j (1 : ℝ) :=
    (h (v j) hvj).2 hw (IsConvexWeight.single j) hw_sum (by simp)
  have hβ_zero : ∀ i ≠ j, β i = 0 := by
    intro i hij
    have hi := congrFun heq i
    simp only [Pi.single_eq_of_ne hij] at hi
    nlinarith [hβ.1 i, hγ.1 i]
  have hβj : β j = 1 := by
    have hsum := hβ.2
    rw [← Finset.add_sum_erase Finset.univ β (Finset.mem_univ j),
      Finset.sum_eq_zero fun i hi ↦ hβ_zero i (Finset.ne_of_mem_erase hi), add_zero] at hsum
    exact hsum
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ β i • v i) (Finset.mem_univ j),
    hβj, one_smul,
    Finset.sum_eq_zero fun i hi ↦ by simp [hβ_zero i (Finset.ne_of_mem_erase hi)], add_zero]

/-- If every element of `convexHull ℝ (Set.range v)` has a unique convex combination in terms of
`v`, then `Set.range v` is a minimal convex generating set. -/
theorem isMinimalConvexGenSet_range_of_forall_hasUniqueConvexCombination {v : ι → V}
    (h : ∀ x ∈ convexHull ℝ (Set.range v), HasUniqueConvexCombination v x) :
    IsMinimalConvexGenSet (Set.range v) :=
  (isMinimalConvexGenSet_iff_eq_extremePoints_convexHull (Set.range v)).mpr
    (range_eq_extremePoints_of_forall_hasUniqueConvexCombination h)

end FintypeIndex

/-- For an affinely independent finite family `v : ι → V`, `v` is injective, `Set.range v` equals
the extreme points of `convexHull ℝ (Set.range v)`, and `Set.range v` is minimal. -/
theorem injective_and_extremePoints_and_minimal_of_affineIndependent {ι : Type*} [Finite ι]
    {v : ι → V} (hv : AffineIndependent ℝ v) :
    Function.Injective v ∧
      Set.range v = (convexHull ℝ (Set.range v)).extremePoints ℝ ∧
      IsMinimalConvexGenSet (Set.range v) := by
  cases nonempty_fintype ι
  have huniq := (forall_hasUniqueConvexCombination_iff_affineIndependent v).mpr hv
  exact ⟨injective_of_forall_hasUniqueConvexCombination huniq,
    range_eq_extremePoints_of_forall_hasUniqueConvexCombination huniq,
    isMinimalConvexGenSet_range_of_forall_hasUniqueConvexCombination huniq⟩

/-- When `v 0 - v k, ..., v (k - 1) - v k` are linearly independent for `v : Fin (k + 1) → V`, the
generators `v_i` are distinct extreme points of `convexHull ℝ (Set.range v)` and `Set.range v` is
minimal. -/
theorem injective_and_extremePoints_and_minimal_of_linearIndependent {k : ℕ}
    {v : Fin (k + 1) → V}
    (hv : LinearIndependent ℝ (fun i : Fin k ↦ v i.castSucc - v (Fin.last k))) :
    Function.Injective v ∧
      Set.range v = (convexHull ℝ (Set.range v)).extremePoints ℝ ∧
      IsMinimalConvexGenSet (Set.range v) :=
  injective_and_extremePoints_and_minimal_of_affineIndependent
    ((affineIndependent_fin_succ_iff_linearIndependent v).mpr hv)

/-- `Fin K` version of `injective_and_extremePoints_and_minimal_of_linearIndependent` for
`1 ≤ K`. -/
theorem injective_and_extremePoints_and_minimal_fin_of_linearIndependent {K : ℕ} (hK : 1 ≤ K)
    {v : Fin K → V}
    (hv : LinearIndependent ℝ (fun j : Fin (K - 1) ↦ v ⟨j.val, by omega⟩ - v ⟨K - 1, by omega⟩)) :
    Function.Injective v ∧
      Set.range v = (convexHull ℝ (Set.range v)).extremePoints ℝ ∧
      IsMinimalConvexGenSet (Set.range v) :=
  injective_and_extremePoints_and_minimal_of_affineIndependent
    ((affineIndependent_fin_iff_linearIndependent hK v).mpr hv)

end UniqueImpliesExtreme

end Papers.arxiv_2202_05540
