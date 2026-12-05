module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04406.Capacity

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Radius Representations and Ball-to-Spherical Reduction

This module formalizes the geometric equivalences between multiple packing definitions, the
variational characterization and alternative algebraic representations of the average squared
radius (`\label{rk:motivation-avg-rad}`, `\label{thm:repr-rad}`), finiteness of bounded multiple
packings, and the ball-to-spherical code reduction (`\label{thm:reduction-ball-to-spherical}`) for
both Chebyshev and average-radius multiple packings, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.04406».isUnboundedMultiplePacking_iff_inter_closedBall_eq_empty`:
  equivalence with empty `L`-fold ball intersections (`\label{eqn:packing-ball-alternative}`).
- `Papers.«arxiv-2211.04406».mean_norm_sub_sq_eq_avgRadSq_add`: variational identity showing that
  the centroid minimizes the average squared distance (`\label{rk:motivation-avg-rad}`).
- `Papers.«arxiv-2211.04406».avgRadSq_le_chebRadSq` and
  `Papers.«arxiv-2211.04406».exists_center_chebRadSq`: comparison and attainment of the Chebyshev
  radius.
- `Papers.«arxiv-2211.04406».avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq`,
  `avgRadSq_eq_pairwise_inner`, `avgRadSq_eq_pairwise_dist_sq`, `avgRadSq_eq_of_spherical`,
  `avgRadSq_eq_pairwise_inner_of_spherical`: all representations in `\label{thm:repr-rad}`.
- `Papers.«arxiv-2211.04406».IsBoundedMultiplePacking.finite`: finiteness of any bounded multiple
  packing with positive noise `N > 0` in dimension `n ≥ 1`.
- `Papers.«arxiv-2211.04406».augmentToSphere`, `reduction_ball_to_spherical`,
  `reduction_ball_to_spherical_avgRad`: reduction from ball codes in `ℝⁿ` to spherical codes in
  `ℝ^{n+1}` with noise `n * N / (n + 1)` (`\label{thm:reduction-ball-to-spherical}`).

## Source correspondence

Corresponds to Section 9 (`\label{eqn:packing-ball-alternative}`, `\label{rk:motivation-avg-rad}`,
`\label{sec:comments-radius}`, `\label{thm:repr-rad}`, `\label{sec:reduction-ball-to-spherical}`,
`\label{thm:reduction-ball-to-spherical}`) of `arXiv:2211.04406`.

## Formalization Notes

In Theorem 13 (`\label{thm:reduction-ball-to-spherical}`, compiled statement), `nN / (N + 1)` is a
typographical error for `nN / (n + 1)` (as derived in the paper's proof), and the finite-`n` rate
of the augmented code in `ℝ^{n+1}` scales by `n / (n + 1)` (same cardinality); see
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_04406

open Metric Set Filter
open scoped RealInnerProductSpace

private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hEq : (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
      funext x
      rw [Finset.sup'_cons]
    rw [hEq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons.2 (Or.inr hi)))

public section

/-! ### Equivalent Formulations of Multiple Packing -/

/-- Equivalence between the `(N, L - 1)`-multiple packing condition and emptiness of all `L`-fold
intersections of closed balls of radius `√(n * N)` centered at distinct codewords
(`\label{eqn:packing-ball-alternative}`). -/
theorem isUnboundedMultiplePacking_iff_inter_closedBall_eq_empty {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedMultiplePacking n N L C ↔
      ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x → (∀ i : Fin L, x i ∈ C) →
        (⋂ i : Fin L, closedBall (x i) (Real.sqrt ((n : ℝ) * N))) = ∅ := by
  rw [isUnboundedMultiplePacking_iff]
  constructor
  · intro hC x hinj hx
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    have hsub : Set.range x ⊆ C ∩ closedBall y (Real.sqrt ((n : ℝ) * N)) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨hx i, ?_⟩
      simpa [mem_closedBall, dist_comm] using hy i
    have hcard_range : (Set.range x).encard = (L : ℕ∞) := by
      rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    have hle : (L : ℕ∞) ≤ (L - 1 : ℕ) := by
      rw [← hcard_range]
      exact (Set.encard_le_encard hsub).trans (hC y)
    have hnat : L ≤ L - 1 := by exact_mod_cast hle
    omega
  · intro h y
    by_contra hlt
    push Not at hlt
    have hge : (L : ℕ∞) ≤ (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))).encard := by
      have hsucc : ((L - 1 : ℕ) : ℕ∞) + 1 = (L : ℕ∞) := by
        exact_mod_cast Nat.sub_add_cancel hL
      rw [← hsucc]
      exact Order.add_one_le_of_lt hlt
    obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_encard_eq hge
    have hs_fin : s.Finite := Set.finite_of_encard_eq_coe hs_card
    let fs : Finset (EuclideanSpace ℝ (Fin n)) := hs_fin.toFinset
    have hncard : fs.card = L := by
      have h1 : (fs.card : ℕ∞) = (L : ℕ∞) := by
        rw [← hs_fin.encard_eq_coe_toFinset_card, hs_card]
      exact_mod_cast h1
    let e : Fin L ≃ fs :=
      (Fintype.equivFinOfCardEq (by simp [hncard])).symm
    let x : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i : EuclideanSpace ℝ (Fin n))
    have hinj : Function.Injective x := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hxmem : ∀ i, x i ∈ C ∩ closedBall y (Real.sqrt ((n : ℝ) * N)) := fun i ↦
      hs_sub (hs_fin.mem_toFinset.1 (e i).2)
    have hemp := h x hinj (fun i ↦ (hxmem i).1)
    have hy : y ∈ ⋂ i : Fin L, closedBall (x i) (Real.sqrt ((n : ℝ) * N)) := by
      rw [Set.mem_iInter]
      intro i
      simpa [mem_closedBall, dist_comm] using (hxmem i).2
    rw [hemp] at hy
    exact hy

/-! ### Variational Characterization and Attainment of Radii -/

/-- Exact parallel-axis / bias-variance identity for the average squared distance to any center
`y ∈ ℝⁿ` (`\label{rk:motivation-avg-rad}`). -/
theorem mean_norm_sub_sq_eq_avgRadSq_add {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - y‖ ^ 2 = avgRadSq x + ‖centroid x - y‖ ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum_zero : ∑ i : Fin L, (x i - centroid x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, centroid_def,
      ← Nat.cast_smul_eq_nsmul ℝ L, smul_smul, mul_inv_cancel₀ hL0, one_smul, sub_self]
  have hterm : ∀ i : Fin L,
      ‖x i - y‖ ^ 2 =
        ‖x i - centroid x‖ ^ 2 + 2 * ⟪x i - centroid x, centroid x - y⟫ + ‖centroid x - y‖ ^ 2 := by
    intro i
    have hsplit : x i - y = (x i - centroid x) + (centroid x - y) := by abel
    rw [hsplit, norm_add_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [avgRadSq_def]
  field_simp [hL0]

/-- The centroid minimizes the average squared distance over all `y ∈ ℝⁿ`. -/
theorem avgRadSq_le_mean_norm_sub_sq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    avgRadSq x ≤ ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - y‖ ^ 2 := by
  rw [mean_norm_sub_sq_eq_avgRadSq_add hL x y]
  linarith [sq_nonneg ‖centroid x - y‖]

/-- Variational formula `\ol\rad^2(x) = inf_{y ∈ ℝⁿ} L⁻¹ ∑ ‖x_i - y‖²`
(`\label{rk:motivation-avg-rad}`). -/
theorem avgRadSq_eq_sInf_mean_norm_sub_sq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x = sInf {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin n),
      r = ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - y‖ ^ 2} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨avgRadSq x, centroid x, avgRadSq_def x⟩
    · rintro _ ⟨y, rfl⟩
      exact avgRadSq_le_mean_norm_sub_sq hL x y
  · refine csInf_le ⟨0, ?_⟩ ⟨centroid x, avgRadSq_def x⟩
    rintro _ ⟨y, rfl⟩
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg L))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The average squared radius is at most the squared Chebyshev radius. -/
theorem avgRadSq_le_chebRadSq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x ≤ chebRadSq x := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [chebRadSq_def]
  refine le_csInf ?_ ?_
  · refine ⟨∑ i : Fin L, ‖x i‖ ^ 2, 0, fun i ↦ ?_⟩
    simpa using Finset.single_le_sum (f := fun j : Fin L ↦ ‖x j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · rintro r ⟨y, hy⟩
    calc avgRadSq x ≤ ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - y‖ ^ 2 :=
          avgRadSq_le_mean_norm_sub_sq hL x y
      _ ≤ ((L : ℝ)⁻¹) * ∑ _i : Fin L, r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hy i)
            (inv_nonneg.2 hLpos.le)
      _ = r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hL0]

/-- Attainment of the Chebyshev radius: for every nonempty `L`-tuple `x`, there exists a center
`y ∈ ℝⁿ` whose enclosing ball has squared radius `chebRadSq x`. -/
theorem exists_center_chebRadSq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n), ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ chebRadSq x := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ Finset.univ.sup' hne (fun i ↦ ‖x i - y‖ ^ 2)
  have hf_cont : Continuous f :=
    continuous_finset_sup'_real Finset.univ hne (fun i y ↦ ‖x i - y‖ ^ 2) fun i _ ↦
      ((continuous_const.sub continuous_id).norm).pow 2
  set R : ℝ := Real.sqrt (chebRadSq x + 1)
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall (x ⟨0, hL⟩) R
  have hK_compact : IsCompact K := isCompact_closedBall _ _
  have hK_nonempty : K.Nonempty := ⟨x ⟨0, hL⟩, mem_closedBall_self (Real.sqrt_nonneg _)⟩
  obtain ⟨y₀, _, hy₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
  refine ⟨y₀, fun i ↦ ?_⟩
  have hle_f : ‖x i - y₀‖ ^ 2 ≤ f y₀ := Finset.le_sup' (fun j ↦ ‖x j - y₀‖ ^ 2) (Finset.mem_univ i)
  refine hle_f.trans ?_
  have hfy₀_le : f y₀ ≤ chebRadSq x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    have hnonempty : {r : ℝ | ∃ y, ∀ j : Fin L, ‖x j - y‖ ^ 2 ≤ r}.Nonempty := by
      refine ⟨∑ j : Fin L, ‖x j‖ ^ 2, 0, fun j ↦ ?_⟩
      simpa using Finset.single_le_sum (f := fun k : Fin L ↦ ‖x k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    obtain ⟨r, ⟨y, hy⟩, hrlt⟩ := Real.lt_sInf_add_pos hnonempty hδ_pos
    rw [← chebRadSq_def] at hrlt
    have hyK : y ∈ K := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      have hsq : ‖x ⟨0, hL⟩ - y‖ ^ 2 ≤ chebRadSq x + 1 :=
        (hy ⟨0, hL⟩).trans (by linarith)
      exact Real.le_sqrt_of_sq_le hsq
    have hfy_le : f y ≤ r := Finset.sup'_le hne _ fun j _ ↦ hy j
    have hmin : f y₀ ≤ f y := hy₀_min hyK
    linarith
  exact hfy₀_le

/-- Equivalence between the `(N, L - 1)`-multiple packing condition and `n * N < chebRadSq x`
for every `L`-tuple of distinct codewords (`\label{sec:def}`). -/
theorem isUnboundedMultiplePacking_iff_forall_chebRadSq_gt {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnboundedMultiplePacking n N L C ↔
      ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x → (∀ i : Fin L, x i ∈ C) → (n : ℝ) * N < chebRadSq x := by
  rw [isUnboundedMultiplePacking_iff_inter_closedBall_eq_empty hL]
  have hnN : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
  constructor
  · intro h x hinj hx
    by_contra hle
    push Not at hle
    obtain ⟨y, hy⟩ := exists_center_chebRadSq hL x
    have hy_mem : y ∈ ⋂ i : Fin L, closedBall (x i) (Real.sqrt ((n : ℝ) * N)) := by
      rw [Set.mem_iInter]
      intro i
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact Real.le_sqrt_of_sq_le ((hy i).trans hle)
    rw [h x hinj hx] at hy_mem
    exact hy_mem
  · intro h x hinj hx
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    have hbound : chebRadSq x ≤ (n : ℝ) * N := by
      refine chebRadSq_le_of_forall_norm_sub_sq_le hL (y := y) fun i ↦ ?_
      have hi : ‖x i - y‖ ≤ Real.sqrt ((n : ℝ) * N) := by
        have hmem := hy i
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hmem
        exact hmem
      have hsq : ‖x i - y‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) * N)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hi 2
      rwa [Real.sq_sqrt hnN] at hsq
    exact (not_le_of_gt (h x hinj hx)) hbound

/-! ### Average-Radius Packings Imply Regular Multiple Packings -/

/-- Every unbounded `(N, L - 1)`-average-radius packing is an unbounded `(N, L - 1)`-multiple
packing (`1 ≤ L`, `0 ≤ N`). -/
theorem IsUnboundedAvgRadPacking.toMultiplePacking {n L : ℕ} (hL : 1 ≤ L)
    {N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsUnboundedAvgRadPacking n N L C) :
    IsUnboundedMultiplePacking n N L C := by
  rw [isUnboundedMultiplePacking_iff_forall_chebRadSq_gt hL hN]
  rw [isUnboundedAvgRadPacking_iff] at hC
  intro x hinj hx
  exact lt_of_lt_of_le (hC x hinj hx) (avgRadSq_le_chebRadSq hL x)

/-- Every bounded `(P, N, L - 1)`-average-radius packing is a bounded `(P, N, L - 1)`-multiple
packing (`1 ≤ L`, `0 ≤ N`). -/
theorem IsBoundedAvgRadPacking.toMultiplePacking {n L : ℕ} (hL : 1 ≤ L)
    {P N : ℝ} (hN : 0 ≤ N) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsBoundedAvgRadPacking n P N L C) :
    IsBoundedMultiplePacking n P N L C := by
  rw [isBoundedAvgRadPacking_iff] at hC
  rw [isBoundedMultiplePacking_iff]
  exact ⟨hC.1, hC.2.toMultiplePacking hL hN⟩

/-- Bounded average-radius capacity is at most bounded list-decoding capacity. -/
theorem boundedAvgRadCapacity_le_boundedCapacity {P N : ℝ} (hN : 0 ≤ N)
    {L : ℕ} (hL : 1 ≤ L) :
    boundedAvgRadCapacity P N L ≤ boundedCapacity P N L := by
  rw [boundedAvgRadCapacity_def, boundedCapacity_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.toMultiplePacking hL hN, rfl⟩

/-- Unbounded average-radius capacity is at most unbounded list-decoding capacity for any window
family `A`. -/
theorem unboundedAvgRadCapacityWith_le_unboundedCapacityWith
    (A : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n))) {N : ℝ} (hN : 0 ≤ N)
    {L : ℕ} (hL : 1 ≤ L) :
    unboundedAvgRadCapacityWith A N L ≤ unboundedCapacityWith A N L := by
  rw [unboundedAvgRadCapacityWith_def, unboundedCapacityWith_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ sSup_le ?_)
  rintro r ⟨C, hC, rfl⟩
  exact le_sSup ⟨C, hC.toMultiplePacking hL hN, rfl⟩

/-- Unbounded average-radius capacity with unit-ball windows is at most unbounded list-decoding
capacity. -/
theorem unboundedAvgRadCapacity_le_unboundedCapacity {N : ℝ} (hN : 0 ≤ N)
    {L : ℕ} (hL : 1 ≤ L) :
    unboundedAvgRadCapacity N L ≤ unboundedCapacity N L := by
  rw [unboundedAvgRadCapacity_def, unboundedCapacity_def]
  exact unboundedAvgRadCapacityWith_le_unboundedCapacityWith _ hN hL

/-! ### Alternative Representations of the Average Squared Radius (`\label{thm:repr-rad}`) -/

/-- Part 1 of `\label{thm:repr-rad}` (`\label{eqn:avg-rad-alternative}`):
`\ol\rad^2(x_1, ..., x_L) = L⁻¹ ∑ ‖x_i‖² - ‖centroid x‖²`. -/
theorem avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x = ((L : ℝ)⁻¹) * (∑ i : Fin L, ‖x i‖ ^ 2) - ‖centroid x‖ ^ 2 := by
  have h := mean_norm_sub_sq_eq_avgRadSq_add hL x 0
  simp only [sub_zero] at h
  linarith

/-- Part 2 of `\label{thm:repr-rad}` (`\label{eqn:avg-rad-formula-pw-corr}`):
`\ol\rad^2(x_1, ..., x_L) = ((L - 1) / L²) ∑ ‖x_i‖² - L⁻² ∑_{i ≠ j} ⟪x_i, x_j⟫`. -/
theorem avgRadSq_eq_pairwise_inner {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x =
      (((L : ℝ) - 1) / (L : ℝ) ^ 2) * (∑ i : Fin L, ‖x i‖ ^ 2) -
        (1 / (L : ℝ) ^ 2) * ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ⟪x p.1, x p.2⟫ := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq hL x]
  have hcent : ‖centroid x‖ ^ 2 =
      (1 / (L : ℝ) ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ⟪x p.1, x p.2⟫ := by
    rw [centroid_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg L)),
      mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, ← Finset.sum_product']
    ring
  have hsplit :
      ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ⟪x p.1, x p.2⟫ =
        (∑ i : Fin L, ‖x i‖ ^ 2) +
          ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ⟪x p.1, x p.2⟫ := by
    rw [← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin L))),
      Finset.sum_diag]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x i)
  rw [hcent, hsplit]
  field_simp [hL0]
  ring

/-- Part 3 of `\label{thm:repr-rad}` (`\label{eqn:avg-rad-pw-dist}`):
`\ol\rad^2(x_1, ..., x_L) = (2 L²)⁻¹ ∑_{i ≠ j} ‖x_i - x_j‖²`. -/
theorem avgRadSq_eq_pairwise_dist_sq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    avgRadSq x =
      (1 / (2 * (L : ℝ) ^ 2)) *
        ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [avgRadSq_eq_pairwise_inner hL x]
  have hsum_dist :
      ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 =
        (∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1‖ ^ 2) +
        (∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.2‖ ^ 2) -
        2 * ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ⟪x p.1, x p.2⟫ := by
    have hpt : ∀ p : Fin L × Fin L,
        ‖x p.1 - x p.2‖ ^ 2 = ‖x p.1‖ ^ 2 + ‖x p.2‖ ^ 2 - 2 * ⟪x p.1, x p.2⟫ := fun p ↦ by
      rw [norm_sub_sq_real]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfirst :
      ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1‖ ^ 2 =
        ((L : ℝ) - 1) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
    have hprod :
        ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ‖x p.1‖ ^ 2 =
          (∑ i : Fin L, ‖x i‖ ^ 2) +
            ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1‖ ^ 2 := by
      rw [← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin L))),
        Finset.sum_diag]
    have hprod_eval :
        ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ‖x p.1‖ ^ 2 =
          (L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
      rw [Finset.sum_product]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    linarith
  have hsecond :
      ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.2‖ ^ 2 =
        ((L : ℝ) - 1) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
    have hprod :
        ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ‖x p.2‖ ^ 2 =
          (∑ i : Fin L, ‖x i‖ ^ 2) +
            ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.2‖ ^ 2 := by
      rw [← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag (Finset.univ : Finset (Fin L))),
        Finset.sum_diag]
    have hprod_eval :
        ∑ p ∈ (Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L)), ‖x p.2‖ ^ 2 =
          (L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
      rw [Finset.sum_product_right]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    linarith
  rw [hsum_dist, hfirst, hsecond]
  field_simp [hL0]
  ring

/-- Spherical specialization of Part 1 (`\label{eqn:avg-rad-spherical-formula}`): if every point
lies on the sphere of radius `√(n * P)`, then `\ol\rad^2(x) = n * P - ‖centroid x‖²`. -/
theorem avgRadSq_eq_of_spherical {n L : ℕ} (hL : 1 ≤ L) {P : ℝ} (hP : 0 ≤ P)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin L, ‖x i‖ = Real.sqrt ((n : ℝ) * P)) :
    avgRadSq x = (n : ℝ) * P - ‖centroid x‖ ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnorm : ∀ i : Fin L, ‖x i‖ ^ 2 = (n : ℝ) * P := fun i ↦ by
    rw [hx i, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)]
  rw [avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq hL x]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hL0]

/-- Spherical specialization of Part 2 (`\label{eqn:avg-rad-spherical-formula-pw-corr}`). -/
theorem avgRadSq_eq_pairwise_inner_of_spherical {n L : ℕ} (hL : 1 ≤ L) {P : ℝ} (hP : 0 ≤ P)
    {x : Fin L → EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin L, ‖x i‖ = Real.sqrt ((n : ℝ) * P)) :
    avgRadSq x =
      (((L : ℝ) - 1) / (L : ℝ)) * ((n : ℝ) * P) -
        (1 / (L : ℝ) ^ 2) * ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ⟪x p.1, x p.2⟫ := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnorm : ∀ i : Fin L, ‖x i‖ ^ 2 = (n : ℝ) * P := fun i ↦ by
    rw [hx i, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)]
  rw [avgRadSq_eq_pairwise_inner hL x]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL0]

/-! ### Finiteness of Bounded Multiple Packings -/

/-- Every bounded `(P, N, L - 1)`-multiple packing in dimension `n ≥ 1` with positive noise
`N > 0` is finite. -/
theorem IsBoundedMultiplePacking.finite {n L : ℕ} (hn : 1 ≤ n) {P N : ℝ} (hN : 0 < N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L C) :
    C.Finite := by
  rw [isBoundedMultiplePacking_iff] at hC
  have hr : 0 < Real.sqrt ((n : ℝ) * N) :=
    Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hn) hN)
  have hcompact : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P))) :=
    isCompact_closedBall 0 _
  have hcover : closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)) ⊆
      ⋃ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * P)),
        ball y (Real.sqrt ((n : ℝ) * N)) :=
    fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self hr)
  obtain ⟨t, _, ht_fin, ht_cover⟩ := hcompact.elim_finite_subcover_image
    (fun y _ ↦ isOpen_ball) hcover
  have hC_sub : C ⊆ ⋃ y ∈ t, (C ∩ closedBall y (Real.sqrt ((n : ℝ) * N))) := by
    intro x hx
    have hxball := ht_cover (hC.1 hx)
    rw [Set.mem_iUnion₂] at hxball ⊢
    obtain ⟨y, hy, hxy⟩ := hxball
    exact ⟨y, hy, hx, ball_subset_closedBall hxy⟩
  have hpack := (isUnboundedMultiplePacking_iff.1 hC.2)
  refine (ht_fin.biUnion fun y _ ↦ ?_).subset hC_sub
  exact Set.finite_of_encard_le_coe (hpack y)

/-- Every bounded `(P, N, L - 1)`-average-radius packing in dimension `n ≥ 1` with `1 ≤ L` and
`0 < N` is finite. -/
theorem IsBoundedAvgRadPacking.finite {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {P N : ℝ} (hN : 0 < N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedAvgRadPacking n P N L C) :
    C.Finite :=
  (hC.toMultiplePacking hL hN.le).finite hn hN

/-! ### Reduction from Ball Codes to Spherical Codes (`\label{thm:reduction-ball-to-spherical}`) -/

/-- Augment a codeword `x ∈ ℝⁿ` with one additional coordinate `√((n + 1) * P - ‖x‖²)` to embed
`closedBall 0 √(n * P)` into `sphere 0 √((n + 1) * P)` in `ℝ^{n + 1}`. -/
noncomputable def augmentToSphere (n : ℕ) (P : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
    (Fin.snoc (WithLp.equiv 2 (Fin n → ℝ) x)
      (Real.sqrt (((n + 1 : ℕ) : ℝ) * P - ‖x‖ ^ 2)))

theorem augmentToSphere_castSucc {n : ℕ} (P : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    augmentToSphere n P x (Fin.castSucc i) = x i := by
  simp [augmentToSphere]

theorem augmentToSphere_last {n : ℕ} (P : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    augmentToSphere n P x (Fin.last n) = Real.sqrt (((n + 1 : ℕ) : ℝ) * P - ‖x‖ ^ 2) := by
  simp [augmentToSphere]

/-- `augmentToSphere n P` is injective on `EuclideanSpace ℝ (Fin n)`. -/
theorem augmentToSphere_injective (n : ℕ) (P : ℝ) :
    Function.Injective (augmentToSphere n P) := by
  intro x y hxy
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v (Fin.castSucc i)) hxy
  simpa [augmentToSphere_castSucc] using hi

/-- Squared norm of `augmentToSphere n P x` equals `(n + 1) * P` for `x ∈ Bⁿ(√(n * P))`. -/
theorem norm_sq_augmentToSphere {n : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 (Real.sqrt ((n : ℝ) * P))) :
    ‖augmentToSphere n P x‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * P := by
  have hxnorm : ‖x‖ ≤ Real.sqrt ((n : ℝ) * P) := by
    simpa [mem_closedBall, dist_eq_norm] using hx
  have hxsq : ‖x‖ ^ 2 ≤ (n : ℝ) * P := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hxnorm 2
    rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)] at h1
  have hrem : 0 ≤ ((n + 1 : ℕ) : ℝ) * P - ‖x‖ ^ 2 := by
    push_cast
    nlinarith
  have hxsum : ∑ i : Fin n, ‖x i‖ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp_rw [augmentToSphere_castSucc, augmentToSphere_last]
  rw [hxsum, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrem]
  ring

/-- `augmentToSphere n P` maps `closedBall 0 √(n * P)` into `sphere 0 √((n + 1) * P)`. -/
theorem augmentToSphere_mem_sphere {n : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall 0 (Real.sqrt ((n : ℝ) * P))) :
    augmentToSphere n P x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (Real.sqrt (((n + 1 : ℕ) : ℝ) * P)) := by
  rw [mem_sphere_zero_iff_norm]
  have hsq := norm_sq_augmentToSphere hP hx
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Dropping the last coordinate does not increase Euclidean distance. -/
theorem norm_sub_le_norm_augmentToSphere_sub {n : ℕ} (P : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - y‖ ^ 2 ≤ ‖augmentToSphere n P x - augmentToSphere n P y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp_rw [PiLp.sub_apply, augmentToSphere_castSucc, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (augmentToSphere n P x (Fin.last n) - augmentToSphere n P y (Fin.last n))]

/-- Repaired `\label{thm:reduction-ball-to-spherical}`: every `(P, N, L - 1)`-list-decodable ball
code `C ⊆ Bⁿ(√(nP))` lifts to a spherical `(P, nN/(n+1), L - 1)`-list-decodable code
`C' ⊆ Sⁿ(√((n+1)P))` of identical cardinality (hence rate scaled by `n / (n + 1)`). -/
theorem reduction_ball_to_spherical {n L : ℕ} (hL : 1 ≤ L) {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L C) :
    let C' := augmentToSphere n P '' C
    IsSphericalCode (n + 1) P C' ∧
      IsBoundedMultiplePacking (n + 1) P ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) L C' ∧
      C'.encard = C.encard := by
  rw [isBoundedMultiplePacking_iff] at hC
  intro C'
  have hsphere : IsSphericalCode (n + 1) P C' := by
    rw [isSphericalCode_iff]
    rintro _ ⟨x, hxC, rfl⟩
    exact augmentToSphere_mem_sphere hP (hC.1 hxC)
  have hball : C' ⊆ closedBall 0 (Real.sqrt (((n + 1 : ℕ) : ℝ) * P)) :=
    (isSphericalCode_iff.1 hsphere).trans sphere_subset_closedBall
  have hN' : 0 ≤ (n : ℝ) * N / ((n + 1 : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) hN) (Nat.cast_nonneg _)
  have hmul : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) = (n : ℝ) * N := by
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    exact mul_div_cancel₀ _ hpos
  have hpack : IsUnboundedMultiplePacking (n + 1) ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) L C' := by
    rw [isUnboundedMultiplePacking_iff_forall_chebRadSq_gt hL hN']
    intro z hinj hz
    choose x hxC hxz using hz
    have hxinj : Function.Injective x := fun i j hij ↦ by
      apply hinj
      rw [← hxz i, ← hxz j, hij]
    have hcheb_x : (n : ℝ) * N < chebRadSq x :=
      (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt hL hN).1 hC.2 x hxinj hxC
    obtain ⟨y, hy⟩ := exists_center_chebRadSq hL z
    let y' : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun k ↦ y (Fin.castSucc k))
    have hle : chebRadSq x ≤ chebRadSq z := by
      refine chebRadSq_le_of_forall_norm_sub_sq_le hL (y := y') fun i ↦ ?_
      have hcoord : ‖x i - y'‖ ^ 2 ≤ ‖z i - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hterm : ∀ k : Fin n, ‖(x i - y') k‖ ^ 2 = ‖(z i - y) (Fin.castSucc k)‖ ^ 2 := by
          intro k
          have hzi : z i (Fin.castSucc k) = x i k := by
            rw [← hxz i, augmentToSphere_castSucc]
          simp [PiLp.sub_apply, y', hzi]
        simp_rw [hterm]
        linarith [sq_nonneg ‖(z i - y) (Fin.last n)‖]
      exact hcoord.trans (hy i)
    rw [hmul]
    exact lt_of_lt_of_le hcheb_x hle
  exact ⟨hsphere, isBoundedMultiplePacking_iff.2 ⟨hball, hpack⟩,
    (augmentToSphere_injective n P).encard_image C⟩

/-- Average-radius counterpart of `\label{thm:reduction-ball-to-spherical}`: every
`(P, N, L - 1)`-average-radius ball code `C ⊆ Bⁿ(√(nP))` lifts to a spherical
`(P, nN/(n+1), L - 1)`-average-radius code `C' ⊆ Sⁿ(√((n+1)P))` of identical cardinality. -/
theorem reduction_ball_to_spherical_avgRad {n L : ℕ} (hL : 1 ≤ L) {P N : ℝ} (hP : 0 ≤ P)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedAvgRadPacking n P N L C) :
    let C' := augmentToSphere n P '' C
    IsSphericalCode (n + 1) P C' ∧
      IsBoundedAvgRadPacking (n + 1) P ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) L C' ∧
      C'.encard = C.encard := by
  rw [isBoundedAvgRadPacking_iff] at hC
  intro C'
  have hsphere : IsSphericalCode (n + 1) P C' := by
    rw [isSphericalCode_iff]
    rintro _ ⟨x, hxC, rfl⟩
    exact augmentToSphere_mem_sphere hP (hC.1 hxC)
  have hball : C' ⊆ closedBall 0 (Real.sqrt (((n + 1 : ℕ) : ℝ) * P)) :=
    (isSphericalCode_iff.1 hsphere).trans sphere_subset_closedBall
  have hmul : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) = (n : ℝ) * N := by
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    exact mul_div_cancel₀ _ hpos
  have hpack : IsUnboundedAvgRadPacking (n + 1) ((n : ℝ) * N / ((n + 1 : ℕ) : ℝ)) L C' := by
    rw [isUnboundedAvgRadPacking_iff]
    intro z hinj hz
    choose x hxC hxz using hz
    have hxinj : Function.Injective x := fun i j hij ↦ by
      apply hinj
      rw [← hxz i, ← hxz j, hij]
    have havg_x : (n : ℝ) * N < avgRadSq x :=
      (isUnboundedAvgRadPacking_iff.1 hC.2) x hxinj hxC
    have havg_le : avgRadSq x ≤ avgRadSq z := by
      rw [avgRadSq_eq_pairwise_dist_sq hL x, avgRadSq_eq_pairwise_dist_sq hL z]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_)
        (by positivity)
      rw [← hxz p.1, ← hxz p.2]
      exact norm_sub_le_norm_augmentToSphere_sub P (x p.1) (x p.2)
    rw [hmul]
    exact lt_of_lt_of_le havg_x havg_le
  exact ⟨hsphere, isBoundedAvgRadPacking_iff.2 ⟨hball, hpack⟩,
    (augmentToSphere_injective n P).encard_image C⟩

end

end Papers.arxiv_2211_04406
