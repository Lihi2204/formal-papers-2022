/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.WeightedHolderBounds
public import Papers.arxiv_2212_00413.MeridianSlice
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Banach-Algebra Estimates, Completeness of $C^{1+\alpha}(\overline{B})$, and Contraction Mapping

This module establishes the vector-space, Banach-algebra, completeness, and contraction fixed-point
infrastructure for closed-ball Hölder spaces $C^{k+\alpha}(\overline{B})$ and
$C^{1+\alpha}(\overline{B})$ ($\alpha \in (0, 1)$):

1. **Normed-space laws**: linearity, triangle inequalities, scalar homogeneity, and definite
   vanishing (`ckHolderNorm_eq_zero_iff`) on $\overline{B}$.
2. **Banach-algebra product and quadratic perturbation bounds in $C^{1+\alpha}(\overline{B})$**:
   $|u v|_{1+\alpha,\overline{B}} \le C_0 |u|_{1+\alpha,\overline{B}} |v|_{1+\alpha,\overline{B}}$
   and $|g^2 - 1|_{1+\alpha,\overline{B}} \le C_0 (|g - 1|_{1+\alpha,\overline{B}} + 2)
   |g - 1|_{1+\alpha,\overline{B}}$.
3. **Complete Banach space `C1AlphaClosedBall` and contraction fixed-point theorems**: completeness
   of $C^{1+\alpha}(\overline{B})$ via uniform convergence of functions and first partial
   derivatives, together with function-level Banach contraction fixed-point theorems on closed
   symmetry-invariant balls (`existsUnique_fixedPt_closed_ckHolderBall`, specialized to
   `IsEvenLast` and `IsAxiallySymmetric`).

## Main declarations

* `Papers.arxiv_2212_00413.ckHolderNorm_add_le`,
  `Papers.arxiv_2212_00413.ckHolderNorm_sub_le`,
  `Papers.arxiv_2212_00413.ckHolderNorm_smul`,
  `Papers.arxiv_2212_00413.ckHolderNorm_eq_zero_iff`.
* `Papers.arxiv_2212_00413.memCkHolderClosedBall_one_mul`,
  `Papers.arxiv_2212_00413.ckHolderNorm_one_mul_le`,
  `Papers.arxiv_2212_00413.exists_ckHolderNorm_one_mul_le`,
  `Papers.arxiv_2212_00413.exists_ckHolderNorm_sq_sub_one_le`.
* `Papers.arxiv_2212_00413.zeroExtClosedBall`,
  `Papers.arxiv_2212_00413.C1AlphaClosedBall`,
  `Papers.arxiv_2212_00413.instCompleteSpaceC1AlphaClosedBall`.
* `Papers.arxiv_2212_00413.existsUnique_fixedPt_closed_ckHolderBall`,
  `Papers.arxiv_2212_00413.existsUnique_fixedPt_closed_ckHolderBall_even`,
  `Papers.arxiv_2212_00413.existsUnique_fixedPt_closed_ckHolderBall_axiallySymmetric`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 1
(lines 246–271, closed symmetry subspaces of the Banach space $C^{k+\alpha}(\overline{B})$) and
Section 4.4 ,  (lines 1913–2005, Banach contraction
argument and quadratic boundary perturbation bound).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff NNReal

variable {N : ℕ}

/-! ### Vector-Space and Seminorm Laws on Closed Balls -/

private theorem holderOnWith_congr_on {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {α : ℝ≥0}
    {s : Set E} {u v : E → ℝ} (hH : HolderOnWith K α u s) (h : Set.EqOn u v s) :
    HolderOnWith K α v s := fun x hx y hy ↦ by
  rw [← h hx, ← h hy]; exact hH x hx y hy

/-- First-order closed-ball partial derivative along coordinate `i` equals `fderivWithin` evaluated
on `EuclideanSpace.single i 1`. -/
theorem multiDerivWithin_closedBall_single (i : Fin N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ 1 u (Metric.closedBall x₀ R))
    (hx : x ∈ Metric.closedBall x₀ R) :
    multiDerivWithin (Pi.single i 1) u (Metric.closedBall x₀ R) x =
      fderivWithin ℝ u (Metric.closedBall x₀ R) x (EuclideanSpace.single i 1) := by
  have h := multiDerivWithin_closedBall_add_single (0 : Fin N → ℕ) i hR
    (by simpa [multiOrder_zero] using hu) hx
  have h0 : multiDerivWithin (0 : Fin N → ℕ) u (Metric.closedBall x₀ R) = u :=
    funext fun z ↦ multiDerivWithin_zero u _ z
  simpa [zero_add, h0] using h

private theorem multiDerivWithin_const_closedBall (γ : Fin N → ℕ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    multiDerivWithin γ (fun _ ↦ c) (Metric.closedBall 0 1) x = if γ = 0 then c else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · simp only [hγ, ↓reduceIte]
    have hord_ne : multiOrder γ ≠ 0 := fun h0 ↦ hγ <| by
      simpa using mem_multiIndicesEq.mpr h0
    have hcd : ContDiffOn ℝ (multiOrder γ) (fun _ : EuclideanSpace ℝ (Fin N) ↦ c)
        (Metric.closedBall 0 1) := contDiffOn_const
    have hc1 := continuousOn_multiDerivWithin γ le_rfl one_pos hcd
    refine eqOn_closedBall_of_ball one_pos hc1 continuousOn_const (fun y hy ↦ ?_) hx
    dsimp only
    rw [multiDerivWithin_closedBall_eq_multiDeriv γ _ hy, multiDeriv_def,
      iteratedFDeriv_const_of_ne hord_ne c]
    rfl

/-- Constant functions belong to $C^{k+\alpha}(\overline{B})$ for every $k \in \mathbb{N}$ and
$\alpha \in [0, 1)$. -/
theorem memCkHolderClosedBall_const {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c : ℝ) :
    MemCkHolderClosedBall (N := N) 1 k α (fun _ ↦ c) := by
  refine (memCkHolderClosedBall_def 1 k α _).mpr ⟨hα0, hα1, contDiffOn_const, fun _ γ _ ↦ ?_⟩
  refine ⟨0, holderOnWith_congr_on (u := fun _ ↦ if γ = 0 then c else 0)
    (fun _ _ _ _ ↦ by simp) fun x hx ↦ (multiDerivWithin_const_closedBall γ c hx).symm⟩

/-- The zero function belongs to $C^{k+\alpha}(\overline{B})$ for every $k \in \mathbb{N}$ and
$\alpha \in [0, 1)$. -/
theorem memCkHolderClosedBall_zero_fn {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    MemCkHolderClosedBall (N := N) 1 k α (fun _ ↦ 0) :=
  memCkHolderClosedBall_const hα0 hα1 0

/-- The $C^{k+\alpha}(\overline{B})$ norm of a constant function $c$ equals $|c|$. -/
theorem ckHolderNorm_const (k : ℕ) (α : ℝ) (c : ℝ) :
    ckHolderNorm (N := N) 1 k α (fun _ ↦ c) = |c| := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  have hne : S.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  rw [ckHolderNorm_def]
  have hsup : ∑ γ ∈ multiIndicesLe N k, supNormOn S (multiDerivWithin γ (fun _ ↦ c) S) = |c| := by
    rw [Finset.sum_eq_single 0]
    · rw [supNormOn_congr fun x hx ↦ multiDerivWithin_const_closedBall 0 c hx]
      simpa using supNormOn_const hne c
    · intro γ _ hγ0
      rw [supNormOn_congr fun x hx ↦ multiDerivWithin_const_closedBall γ c hx]
      simp [hγ0]
    · intro h0; exact absurd (mem_multiIndicesLe.mpr (by simp [multiOrder_zero])) h0
  have hsemi : (if 0 < α then
      ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α S (multiDerivWithin γ (fun _ ↦ c) S)
      else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [holderSeminormOn_congr fun x hx ↦ multiDerivWithin_const_closedBall γ c hx]
      exact holderSeminormOn_const α S _
    · rfl
  rw [hsup, hsemi, add_zero]

/-- The $C^{k+\alpha}(\overline{B})$ norm of the zero function is $0$. -/
@[simp]
theorem ckHolderNorm_zero_fn (k : ℕ) (α : ℝ) :
    ckHolderNorm (N := N) 1 k α (fun _ ↦ 0) = 0 := by
  simpa using ckHolderNorm_const (N := N) k α 0

/-- Negation preserves $C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_neg {k : ℕ} {α : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) :
    MemCkHolderClosedBall 1 k α (fun x ↦ -u x) := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨hα0, hα1, hcd, hH⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  refine (memCkHolderClosedBall_def 1 k α _).mpr ⟨hα0, hα1, hcd.neg, fun hα γ hγ ↦ ?_⟩
  obtain ⟨K, hK⟩ := hH hα γ hγ
  have hneg : HolderOnWith (K : ℝ).toNNReal ⟨α, hα.le⟩ (fun x ↦ -multiDerivWithin γ u S x) S :=
    holderOnWith_of_forall_abs_sub_le K.coe_nonneg fun x hx y hy ↦ by
      rw [show -multiDerivWithin γ u S x - -multiDerivWithin γ u S y =
        -(multiDerivWithin γ u S x - multiDerivWithin γ u S y) by ring, abs_neg, ← Real.dist_eq]
      exact hK.dist_le hx hy
  exact ⟨_, holderOnWith_congr_on hneg fun x hx ↦
    (multiDerivWithin_neg γ u (uniqueDiffOn_closedBall one_pos) hx).symm⟩

/-- Negation preserves `ckHolderNorm` on $\overline{B}$. -/
@[simp]
theorem ckHolderNorm_neg (k : ℕ) (α : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ckHolderNorm 1 k α (fun x ↦ -u x) = ckHolderNorm 1 k α u := by
  have hS := uniqueDiffOn_closedBall (x₀ := (0 : EuclideanSpace ℝ (Fin N))) one_pos
  rw [ckHolderNorm_def, ckHolderNorm_def]
  congr 1
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ -u x) (Metric.closedBall 0 1))
        (fun x ↦ -multiDerivWithin γ u (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
      fun x hx ↦ multiDerivWithin_neg γ u hS hx
    rw [supNormOn_congr heq, supNormOn_neg]
  · split_ifs
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ -u x) (Metric.closedBall 0 1))
          (fun x ↦ -multiDerivWithin γ u (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
        fun x hx ↦ multiDerivWithin_neg γ u hS hx
      rw [holderSeminormOn_congr heq, holderSeminormOn_neg]
    · rfl

/-- Scalar multiplication preserves $C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_smul {k : ℕ} {α : ℝ} (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) :
    MemCkHolderClosedBall 1 k α (fun x ↦ c * u x) := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨hα0, hα1, hcd, hH⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  refine (memCkHolderClosedBall_def 1 k α _).mpr ⟨hα0, hα1, hcd.const_smul c, fun hα γ hγ ↦ ?_⟩
  obtain ⟨K, hK⟩ := hH hα γ hγ
  have hord : multiOrder γ = k := mem_multiIndicesEq.mp hγ
  have hsm : HolderOnWith (|c| * K).toNNReal ⟨α, hα.le⟩
      (fun x ↦ c * multiDerivWithin γ u S x) S :=
    holderOnWith_of_forall_abs_sub_le (mul_nonneg (abs_nonneg c) K.coe_nonneg) fun x hx y hy ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le hx hy)
        (abs_nonneg c)
  exact ⟨_, holderOnWith_congr_on hsm fun x hx ↦
    (multiDerivWithin_smul γ c (uniqueDiffOn_closedBall one_pos)
      (by rw [hord]; exact hcd) hx).symm⟩

/-- Scalar homogeneity of `ckHolderNorm` on $C^{k+\alpha}(\overline{B})$. -/
theorem ckHolderNorm_smul {k : ℕ} {α : ℝ} (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) :
    ckHolderNorm 1 k α (fun x ↦ c * u x) = |c| * ckHolderNorm 1 k α u := by
  have hS := uniqueDiffOn_closedBall (x₀ := (0 : EuclideanSpace ℝ (Fin N))) one_pos
  obtain ⟨_, _, hcd, hH⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  rw [ckHolderNorm_def, ckHolderNorm_def, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hcd_γ : ContDiffOn ℝ (multiOrder γ) u (Metric.closedBall 0 1) :=
      hcd.of_le (by exact_mod_cast mem_multiIndicesLe.mp hγ)
    have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ c * u x) (Metric.closedBall 0 1))
        (fun x ↦ c * multiDerivWithin γ u (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
      fun x hx ↦ multiDerivWithin_smul γ c hS hcd_γ hx
    rw [supNormOn_congr heq, supNormOn_smul]
  · split_ifs with hα
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hcd_γ : ContDiffOn ℝ (multiOrder γ) u (Metric.closedBall 0 1) := by
        rw [mem_multiIndicesEq.mp hγ]; exact hcd
      have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ c * u x) (Metric.closedBall 0 1))
          (fun x ↦ c * multiDerivWithin γ u (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
        fun x hx ↦ multiDerivWithin_smul γ c hS hcd_γ hx
      rw [holderSeminormOn_congr heq]
      exact holderSeminormOn_smul (α := ⟨α, hα.le⟩) hα c (hH hα γ hγ)
    · rw [mul_zero]

/-- Pointwise addition preserves $C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_add {k : ℕ} {α : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) (hv : MemCkHolderClosedBall 1 k α v) :
    MemCkHolderClosedBall 1 k α (fun x ↦ u x + v x) := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨hα0, hα1, hcd_u, hH_u⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  obtain ⟨_, _, hcd_v, hH_v⟩ := (memCkHolderClosedBall_def 1 k α v).mp hv
  refine (memCkHolderClosedBall_def 1 k α _).mpr
    ⟨hα0, hα1, hcd_u.add hcd_v, fun hα γ hγ ↦ ?_⟩
  obtain ⟨Ku, hKu⟩ := hH_u hα γ hγ
  obtain ⟨Kv, hKv⟩ := hH_v hα γ hγ
  have hord : multiOrder γ = k := mem_multiIndicesEq.mp hγ
  have hadd : HolderOnWith ((Ku : ℝ) + Kv).toNNReal ⟨α, hα.le⟩
      (fun x ↦ multiDerivWithin γ u S x + multiDerivWithin γ v S x) S :=
    holderOnWith_of_forall_abs_sub_le (add_nonneg Ku.coe_nonneg Kv.coe_nonneg) fun x hx y hy ↦ by
      rw [add_mul, show multiDerivWithin γ u S x + multiDerivWithin γ v S x -
        (multiDerivWithin γ u S y + multiDerivWithin γ v S y) =
        (multiDerivWithin γ u S x - multiDerivWithin γ u S y) +
          (multiDerivWithin γ v S x - multiDerivWithin γ v S y) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [Real.dist_eq] using hKu.dist_le hx hy
      · simpa [Real.dist_eq] using hKv.dist_le hx hy
  exact ⟨_, holderOnWith_congr_on hadd fun x hx ↦
    (multiDerivWithin_add γ (uniqueDiffOn_closedBall one_pos)
      (by rw [hord]; exact hcd_u) (by rw [hord]; exact hcd_v) hx).symm⟩

/-- Triangle inequality for `ckHolderNorm` on $C^{k+\alpha}(\overline{B})$. -/
theorem ckHolderNorm_add_le {k : ℕ} {α : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) (hv : MemCkHolderClosedBall 1 k α v) :
    ckHolderNorm 1 k α (fun x ↦ u x + v x) ≤
      ckHolderNorm 1 k α u + ckHolderNorm 1 k α v := by
  have hS := uniqueDiffOn_closedBall (x₀ := (0 : EuclideanSpace ℝ (Fin N))) one_pos
  obtain ⟨_, _, hcd_u, hH_u⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  obtain ⟨_, _, hcd_v, hH_v⟩ := (memCkHolderClosedBall_def 1 k α v).mp hv
  rw [ckHolderNorm_def, ckHolderNorm_def, ckHolderNorm_def]
  have hsup : ∑ γ ∈ multiIndicesLe N k,
        supNormOn (Metric.closedBall 0 1)
          (multiDerivWithin γ (fun x ↦ u x + v x) (Metric.closedBall 0 1)) ≤
      (∑ γ ∈ multiIndicesLe N k,
          supNormOn (Metric.closedBall 0 1) (multiDerivWithin γ u (Metric.closedBall 0 1))) +
        ∑ γ ∈ multiIndicesLe N k,
          supNormOn (Metric.closedBall 0 1) (multiDerivWithin γ v (Metric.closedBall 0 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hle : multiOrder γ ≤ k := mem_multiIndicesLe.mp hγ
    have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ u x + v x) (Metric.closedBall 0 1))
        (fun x ↦ multiDerivWithin γ u (Metric.closedBall 0 1) x +
          multiDerivWithin γ v (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
      fun x hx ↦ multiDerivWithin_add γ hS
        (hcd_u.of_le (by exact_mod_cast hle)) (hcd_v.of_le (by exact_mod_cast hle)) hx
    rw [supNormOn_congr heq]
    exact supNormOn_add_le
      (bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
        (continuousOn_multiDerivWithin γ hle one_pos hcd_u))
      (bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
        (continuousOn_multiDerivWithin γ hle one_pos hcd_v))
  have hsemi : (if 0 < α then ∑ γ ∈ multiIndicesEq N k,
        holderSeminormOn α (Metric.closedBall 0 1)
          (multiDerivWithin γ (fun x ↦ u x + v x) (Metric.closedBall 0 1)) else 0) ≤
      (if 0 < α then ∑ γ ∈ multiIndicesEq N k,
          holderSeminormOn α (Metric.closedBall 0 1)
            (multiDerivWithin γ u (Metric.closedBall 0 1)) else 0) +
      (if 0 < α then ∑ γ ∈ multiIndicesEq N k,
          holderSeminormOn α (Metric.closedBall 0 1)
            (multiDerivWithin γ v (Metric.closedBall 0 1)) else 0) := by
    split_ifs with hα
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hord : multiOrder γ = k := mem_multiIndicesEq.mp hγ
      have heq : Set.EqOn (multiDerivWithin γ (fun x ↦ u x + v x) (Metric.closedBall 0 1))
          (fun x ↦ multiDerivWithin γ u (Metric.closedBall 0 1) x +
            multiDerivWithin γ v (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
        fun x hx ↦ multiDerivWithin_add γ hS
          (by rw [hord]; exact hcd_u) (by rw [hord]; exact hcd_v) hx
      rw [holderSeminormOn_congr heq]
      exact holderSeminormOn_add_le (α := ⟨α, hα.le⟩) hα (hH_u hα γ hγ) (hH_v hα γ hγ)
    · simp
  linarith

/-- Pointwise subtraction preserves $C^{k+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_sub {k : ℕ} {α : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) (hv : MemCkHolderClosedBall 1 k α v) :
    MemCkHolderClosedBall 1 k α (fun x ↦ u x - v x) := by
  simpa only [sub_eq_add_neg] using memCkHolderClosedBall_add hu (memCkHolderClosedBall_neg hv)

/-- Subadditivity of `ckHolderNorm` under subtraction on $C^{k+\alpha}(\overline{B})$. -/
theorem ckHolderNorm_sub_le {k : ℕ} {α : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) (hv : MemCkHolderClosedBall 1 k α v) :
    ckHolderNorm 1 k α (fun x ↦ u x - v x) ≤
      ckHolderNorm 1 k α u + ckHolderNorm 1 k α v := by
  have h := ckHolderNorm_add_le hu (memCkHolderClosedBall_neg hv)
  simpa only [sub_eq_add_neg, ckHolderNorm_neg] using h

/-- For $u \in C^{k+\alpha}(\overline{B})$, the norm $|u|_{k+\alpha,\overline{B}}$ vanishes if and
only if $u$ vanishes identically on $\overline{B}$. -/
theorem ckHolderNorm_eq_zero_iff {k : ℕ} {α : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 k α u) :
    ckHolderNorm 1 k α u = 0 ↔ ∀ x ∈ Metric.closedBall 0 1, u x = 0 := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨_, _, hcd, _⟩ := (memCkHolderClosedBall_def 1 k α u).mp hu
  constructor
  · intro h0 x hx
    have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcd.continuousOn
    have hsup0 : supNormOn S u ≤ ckHolderNorm 1 k α u := by
      rw [ckHolderNorm_def]
      have hterm : supNormOn S (multiDerivWithin 0 u S) ≤
          ∑ γ ∈ multiIndicesLe N k, supNormOn S (multiDerivWithin γ u S) :=
        Finset.single_le_sum (f := fun γ ↦ supNormOn S (multiDerivWithin γ u S))
          (fun _ _ ↦ supNormOn_nonneg _ _)
          (mem_multiIndicesLe.mpr (by rw [multiOrder_zero]; exact Nat.zero_le k) :
            (0 : Fin N → ℕ) ∈ multiIndicesLe N k)
      have hsemi_nn : 0 ≤ (if 0 < α then
          ∑ γ ∈ multiIndicesEq N k, holderSeminormOn α S (multiDerivWithin γ u S) else 0) := by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ ↦ holderSeminormOn_nonneg _ _ _
        · exact le_rfl
      have heq : multiDerivWithin 0 u S = u := funext fun z ↦ multiDerivWithin_zero u S z
      rw [heq] at hterm
      exact hterm.trans (le_add_of_nonneg_right hsemi_nn)
    exact abs_nonpos_iff.mp ((abs_le_supNormOn hbdd hx).trans (hsup0.trans_eq h0))
  · intro hzero
    rw [ckHolderNorm_congr (u₂ := fun _ ↦ 0) hzero, ckHolderNorm_zero_fn]

/-! ### Banach-Algebra Product and Quadratic Bounds in $C^{1+\alpha}(\overline{B})$ -/

private theorem multiDerivWithin_closedBall_single_mul (i : Fin N)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.closedBall 0 1))
    (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    multiDerivWithin (Pi.single i 1) (fun y ↦ u y * v y) (Metric.closedBall 0 1) x =
      multiDerivWithin (Pi.single i 1) u (Metric.closedBall 0 1) x * v x +
        u x * multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x := by
  have hS := uniqueDiffOn_closedBall (x₀ := (0 : EuclideanSpace ℝ (Fin N))) one_pos x hx
  have hdu := (hu.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hdv := (hv.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  rw [multiDerivWithin_closedBall_single i one_pos (hu.mul hv) hx,
    multiDerivWithin_closedBall_single i one_pos hu hx,
    multiDerivWithin_closedBall_single i one_pos hv hx]
  have hmul := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    ((hdu.mul hdv).fderivWithin hS)
  change (fderivWithin ℝ (u * v) (Metric.closedBall 0 1) x) (EuclideanSpace.single i 1) = _
  simpa [add_comm, mul_comm] using hmul

private theorem holderOnWith_mul_closedBall {α : ℝ≥0} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∃ K : ℝ≥0, HolderOnWith K α u (Metric.closedBall 0 1))
    (hv : ∃ K : ℝ≥0, HolderOnWith K α v (Metric.closedBall 0 1)) (hα : 0 < (α : ℝ)) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ u x * v x) (Metric.closedBall 0 1) := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨Ku, hKu⟩ := hu
  obtain ⟨Kv, hKv⟩ := hv
  have hu_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) (hKu.continuousOn hα)
  have hv_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) (hKv.continuousOn hα)
  set C : ℝ := supNormOn S u * Kv + Ku * supNormOn S v
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [supNormOn_nonneg S u, supNormOn_nonneg S v, Ku.coe_nonneg, Kv.coe_nonneg]
  refine ⟨C.toNNReal, holderOnWith_of_forall_abs_sub_le hC fun x hx y hy ↦ ?_⟩
  rw [show u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  dsimp only [C]
  rw [add_mul, mul_assoc, mul_assoc]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (abs_le_supNormOn hu_b hx) (by simpa [Real.dist_eq] using hKv.dist_le hx hy)
      (abs_nonneg _) (supNormOn_nonneg S u)
  · rw [mul_comm (supNormOn S v), ← mul_assoc]
    exact mul_le_mul (by simpa [Real.dist_eq] using hKu.dist_le hx hy) (abs_le_supNormOn hv_b hy)
      (abs_nonneg _) (mul_nonneg Ku.coe_nonneg (Real.rpow_nonneg dist_nonneg _))

/-- Pointwise multiplication preserves $C^{1+\alpha}(\overline{B})$. -/
theorem memCkHolderClosedBall_one_mul {α : ℝ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 1 α u) (hv : MemCkHolderClosedBall 1 1 α v) :
    MemCkHolderClosedBall 1 1 α (fun x ↦ u x * v x) := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨hα0, hα1, hcd_u, hH_u⟩ := (memCkHolderClosedBall_def 1 1 α u).mp hu
  obtain ⟨_, _, hcd_v, hH_v⟩ := (memCkHolderClosedBall_def 1 1 α v).mp hv
  refine (memCkHolderClosedBall_def 1 1 α _).mpr
    ⟨hα0, hα1, hcd_u.mul hcd_v, fun hα γ hγ ↦ ?_⟩
  rw [multiIndicesEq_one_eq_image, Finset.mem_image] at hγ
  obtain ⟨i, _, rfl⟩ := hγ
  have hu0 := (memCkHolderClosedBall_zero_iff hα hα1).mp
    (memCkHolderClosedBall_of_succ_le (k₁ := 0) (k₂ := 1) le_rfl hα0 hα1 hu).1
  have hv0 := (memCkHolderClosedBall_zero_iff hα hα1).mp
    (memCkHolderClosedBall_of_succ_le (k₁ := 0) (k₂ := 1) le_rfl hα0 hα1 hv).1
  have hdu := hH_u hα (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
  have hdv := hH_v hα (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
  obtain ⟨K₁, hK₁⟩ := holderOnWith_mul_closedBall hdu hv0 hα
  obtain ⟨K₂, hK₂⟩ := holderOnWith_mul_closedBall hu0 hdv hα
  have hsum : HolderOnWith ((K₁ : ℝ) + K₂).toNNReal ⟨α, hα.le⟩
      (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x +
        u x * multiDerivWithin (Pi.single i 1) v S x) S :=
    holderOnWith_of_forall_abs_sub_le (add_nonneg K₁.coe_nonneg K₂.coe_nonneg) fun x hx y hy ↦ by
      rw [add_mul, show (multiDerivWithin (Pi.single i 1) u S x * v x +
          u x * multiDerivWithin (Pi.single i 1) v S x) -
        (multiDerivWithin (Pi.single i 1) u S y * v y +
          u y * multiDerivWithin (Pi.single i 1) v S y) =
        (multiDerivWithin (Pi.single i 1) u S x * v x -
          multiDerivWithin (Pi.single i 1) u S y * v y) +
        (u x * multiDerivWithin (Pi.single i 1) v S x -
          u y * multiDerivWithin (Pi.single i 1) v S y) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [Real.dist_eq] using hK₁.dist_le hx hy
      · simpa [Real.dist_eq] using hK₂.dist_le hx hy
  exact ⟨_, holderOnWith_congr_on hsum fun x hx ↦
    (multiDerivWithin_closedBall_single_mul i hcd_u hcd_v hx).symm⟩

/-- Explicit Banach-algebra product estimate on $C^{1+\alpha}(\overline{B})$ ($\alpha \in (0, 1)$):
$|u v|_{1+\alpha,\overline{B}} \le (3 + 2 \cdot 2^{1-\alpha} N)
|u|_{1+\alpha,\overline{B}} |v|_{1+\alpha,\overline{B}}$. -/
theorem ckHolderNorm_one_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 1 α u) (hv : MemCkHolderClosedBall 1 1 α v) :
    ckHolderNorm 1 1 α (fun x ↦ u x * v x) ≤
      (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) * ckHolderNorm 1 1 α u * ckHolderNorm 1 1 α v := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨_, _, hcd_u, hH_u⟩ := (memCkHolderClosedBall_def 1 1 α u).mp hu
  obtain ⟨_, _, hcd_v, hH_v⟩ := (memCkHolderClosedBall_def 1 1 α v).mp hv
  obtain ⟨hu0_mem, hu0_le⟩ := memCkHolderClosedBall_of_succ_le (k₁ := 0) (k₂ := 1)
    le_rfl hα0.le hα1 hu
  obtain ⟨hv0_mem, hv0_le⟩ := memCkHolderClosedBall_of_succ_le (k₁ := 0) (k₂ := 1)
    le_rfl hα0.le hα1 hv
  simp only [multiIndicesEq_zero, Finset.card_singleton, Nat.cast_one, one_mul,
    ckHolderNorm_zero_order_of_pos 1 hα0] at hu0_le hv0_le
  have hu0_H := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hu0_mem
  have hv0_H := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hv0_mem
  have hu_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcd_u.continuousOn
  have hv_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcd_v.continuousOn
  have hnorm_u := ckHolderNorm_one_order_of_pos 1 hα0 u
  have hnorm_v := ckHolderNorm_one_order_of_pos 1 hα0 v
  have hsup_u : supNormOn S u ≤ ckHolderNorm 1 1 α u := by
    rw [hnorm_u]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
  have hsup_v : supNormOn S v ≤ ckHolderNorm 1 1 α v := by
    rw [hnorm_v]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
  have hsum_du : ∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) u S) ≤
      ckHolderNorm 1 1 α u := by
    rw [hnorm_u]; exact le_add_of_nonneg_left (supNormOn_nonneg _ _)
  have hsum_dv : ∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) v S) ≤
      ckHolderNorm 1 1 α v := by
    rw [hnorm_v]; exact le_add_of_nonneg_left (supNormOn_nonneg _ _)
  have hsup_uv : supNormOn S (fun x ↦ u x * v x) ≤
      ckHolderNorm 1 1 α u * ckHolderNorm 1 1 α v :=
    (supNormOn_mul_le hu_b hv_b).trans
      (mul_le_mul hsup_u hsup_v (supNormOn_nonneg S v) (ckHolderNorm_nonneg 1 1 α u))
  have hterm_i : ∀ i : Fin N,
      holderNormOn α S (multiDerivWithin (Pi.single i 1) (fun x ↦ u x * v x) S) ≤
        holderNormOn α S (multiDerivWithin (Pi.single i 1) u S) * holderNormOn α S v +
          holderNormOn α S u * holderNormOn α S (multiDerivWithin (Pi.single i 1) v S) := by
    intro i
    have hdu_H := hH_u hα0 (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
    have hdv_H := hH_v hα0 (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
    have hdu_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (continuousOn_multiDerivWithin (Pi.single i 1) (by simp) one_pos hcd_u)
    have hdv_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (continuousOn_multiDerivWithin (Pi.single i 1) (by simp) one_pos hcd_v)
    obtain ⟨K₁, hK₁⟩ := holderOnWith_mul_closedBall hdu_H hv0_H hα0
    obtain ⟨K₂, hK₂⟩ := holderOnWith_mul_closedBall hu0_H hdv_H hα0
    have hp1_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (hK₁.continuousOn hα0)
    have hp2_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
      (hK₂.continuousOn hα0)
    rw [holderNormOn_congr fun x hx ↦ multiDerivWithin_closedBall_single_mul i hcd_u hcd_v hx,
      holderNormOn_def]
    have hs1 := supNormOn_add_le hp1_b hp2_b
    have hs2 : holderSeminormOn α S (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x +
          u x * multiDerivWithin (Pi.single i 1) v S x) ≤
        holderSeminormOn α S (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x) +
          holderSeminormOn α S (fun x ↦ u x * multiDerivWithin (Pi.single i 1) v S x) :=
      holderSeminormOn_add_le (α := ⟨α, hα0.le⟩) hα0 ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
    have hm1 : holderNormOn α S (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x) ≤
        holderNormOn α S (multiDerivWithin (Pi.single i 1) u S) * holderNormOn α S v :=
      holderNormOn_mul_le (α := ⟨α, hα0.le⟩) hα0 hdu_b hv_b hdu_H hv0_H
    have hm2 : holderNormOn α S (fun x ↦ u x * multiDerivWithin (Pi.single i 1) v S x) ≤
        holderNormOn α S u * holderNormOn α S (multiDerivWithin (Pi.single i 1) v S) :=
      holderNormOn_mul_le (α := ⟨α, hα0.le⟩) hα0 hu_b hdv_b hu0_H hdv_H
    have hm1' : supNormOn S (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x) +
          holderSeminormOn α S (fun x ↦ multiDerivWithin (Pi.single i 1) u S x * v x) ≤
        holderNormOn α S (multiDerivWithin (Pi.single i 1) u S) * holderNormOn α S v := by
      rwa [← holderNormOn_def]
    have hm2' : supNormOn S (fun x ↦ u x * multiDerivWithin (Pi.single i 1) v S x) +
          holderSeminormOn α S (fun x ↦ u x * multiDerivWithin (Pi.single i 1) v S x) ≤
        holderNormOn α S u * holderNormOn α S (multiDerivWithin (Pi.single i 1) v S) := by
      rwa [← holderNormOn_def]
    linarith [hs1, hs2, hm1', hm2']
  have hsum_d : ∑ i : Fin N,
        holderNormOn α S (multiDerivWithin (Pi.single i 1) (fun x ↦ u x * v x) S) ≤
      (2 + 2 * 2 ^ (1 - α) * (N : ℝ)) * ckHolderNorm 1 1 α u * ckHolderNorm 1 1 α v := by
    have h1 : ∑ i : Fin N,
          holderNormOn α S (multiDerivWithin (Pi.single i 1) (fun x ↦ u x * v x) S) ≤
        (∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) u S)) *
            holderNormOn α S v +
          holderNormOn α S u *
            (∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) v S)) := by
      simpa [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
    have hC_nn : 0 ≤ 1 + 2 ^ (1 - α) * (N : ℝ) := by positivity
    have h2 : (∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) u S)) *
          holderNormOn α S v ≤
        ckHolderNorm 1 1 α u * ((1 + 2 ^ (1 - α) * (N : ℝ)) * ckHolderNorm 1 1 α v) :=
      mul_le_mul hsum_du hv0_le (holderNormOn_nonneg α S v) (ckHolderNorm_nonneg 1 1 α u)
    have h3 : holderNormOn α S u *
          (∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) v S)) ≤
        ((1 + 2 ^ (1 - α) * (N : ℝ)) * ckHolderNorm 1 1 α u) * ckHolderNorm 1 1 α v :=
      mul_le_mul hu0_le hsum_dv
        (Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
        (mul_nonneg hC_nn (ckHolderNorm_nonneg 1 1 α u))
    linarith
  rw [ckHolderNorm_one_order_of_pos 1 hα0]
  change supNormOn S (fun x ↦ u x * v x) +
      ∑ i : Fin N, holderNormOn α S (multiDerivWithin (Pi.single i 1) (fun x ↦ u x * v x) S) ≤ _
  linarith

/-- Banach-algebra product estimate in $C^{1+\alpha}(\overline{B})$ ($\alpha \in (0, 1)$): there
exists $C_0 > 0$ depending only on $N$ and $\alpha$ such that $|u v|_{1+\alpha,\overline{B}}
\le C_0 |u|_{1+\alpha,\overline{B}} |v|_{1+\alpha,\overline{B}}$. -/
theorem exists_ckHolderNorm_one_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₀ > 0, ∀ u v : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 1 α u → MemCkHolderClosedBall 1 1 α v →
        MemCkHolderClosedBall 1 1 α (fun x ↦ u x * v x) ∧
          ckHolderNorm 1 1 α (fun x ↦ u x * v x) ≤
            C₀ * ckHolderNorm 1 1 α u * ckHolderNorm 1 1 α v :=
  ⟨3 + 2 * 2 ^ (1 - α) * (N : ℝ), by positivity, fun _ _ hu hv ↦
    ⟨memCkHolderClosedBall_one_mul hu hv, ckHolderNorm_one_mul_le hα0 hα1 hu hv⟩⟩

/-- **Quadratic boundary perturbation bound**: for $\alpha \in (0, 1)$, there exists $C_0 > 0$
depending only on $N$ and $\alpha$ such that for every $g \in C^{1+\alpha}(\overline{B})$,
$g^2 - 1 \in C^{1+\alpha}(\overline{B})$ and
$|g^2 - 1|_{1+\alpha,\overline{B}} \le C_0 (|g - 1|_{1+\alpha,\overline{B}} + 2)
|g - 1|_{1+\alpha,\overline{B}}$. -/
theorem exists_ckHolderNorm_sq_sub_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₀ > 0, ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 1 α g →
        MemCkHolderClosedBall 1 1 α (fun x ↦ g x ^ 2 - 1) ∧
          ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) ≤
            C₀ * (ckHolderNorm 1 1 α (fun x ↦ g x - 1) + 2) *
              ckHolderNorm 1 1 α (fun x ↦ g x - 1) := by
  obtain ⟨C₀, hC₀_pos, hmul⟩ := exists_ckHolderNorm_one_mul_le (N := N) hα0 hα1
  refine ⟨C₀, hC₀_pos, fun g hg ↦ ?_⟩
  have h1_mem : MemCkHolderClosedBall (N := N) 1 1 α (fun _ ↦ (1 : ℝ)) :=
    memCkHolderClosedBall_const hα0.le hα1 1
  have h2_mem : MemCkHolderClosedBall (N := N) 1 1 α (fun _ ↦ (2 : ℝ)) :=
    memCkHolderClosedBall_const hα0.le hα1 2
  have hgm1 : MemCkHolderClosedBall 1 1 α (fun x ↦ g x - 1) :=
    memCkHolderClosedBall_sub hg h1_mem
  have hgp1 : MemCkHolderClosedBall 1 1 α (fun x ↦ (g x - 1) + 2) :=
    memCkHolderClosedBall_add hgm1 h2_mem
  obtain ⟨hprod_mem, hprod_le⟩ := hmul (fun x ↦ (g x - 1) + 2) (fun x ↦ g x - 1) hgp1 hgm1
  have hfac : Set.EqOn (fun x ↦ ((g x - 1) + 2) * (g x - 1))
      (fun x ↦ g x ^ 2 - 1) (Metric.closedBall 0 1) := fun x _ ↦ by dsimp only; ring
  refine ⟨(memCkHolderClosedBall_congr hfac).mp hprod_mem, ?_⟩
  rw [← ckHolderNorm_congr hfac]
  have hgp1_le : ckHolderNorm 1 1 α (fun x ↦ (g x - 1) + 2) ≤
      ckHolderNorm 1 1 α (fun x ↦ g x - 1) + 2 :=
    (ckHolderNorm_add_le hgm1 h2_mem).trans_eq
      (by rw [ckHolderNorm_const 1 α 2]; norm_num)
  exact hprod_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgp1_le hC₀_pos.le) (ckHolderNorm_nonneg 1 1 α _))

/-- Smallness transfer for the quadratic perturbation: if $C_0 > 0$, $\delta \ge 0$, and
$0 \le t \le \sqrt{1 + \delta / C_0} - 1$, then $C_0 (t + 2) t \le \delta$. -/
theorem mul_add_two_le_of_le_sqrt_sub_one {C₀ δ t : ℝ} (hC₀ : 0 < C₀) (hδ : 0 ≤ δ)
    (ht0 : 0 ≤ t) (ht : t ≤ Real.sqrt (1 + δ / C₀) - 1) :
    C₀ * (t + 2) * t ≤ δ := by
  have hrad : 0 ≤ 1 + δ / C₀ := by positivity
  have hsq : (t + 1) ^ 2 ≤ 1 + δ / C₀ :=
    (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans_eq (Real.sq_sqrt hrad)
  have hprod : (t + 2) * t ≤ δ / C₀ := by nlinarith
  calc C₀ * (t + 2) * t = C₀ * ((t + 2) * t) := by ring
    _ ≤ C₀ * (δ / C₀) := mul_le_mul_of_nonneg_left hprod hC₀.le
    _ = δ := mul_div_cancel₀ δ hC₀.ne'

/-! ### Complete Banach Space `C1AlphaClosedBall` -/

/-- Extend a function on the closed unit ball $\overline{B} \subset \mathbb{R}^N$ by zero outside
$\overline{B}$. -/
def zeroExtClosedBall (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  @dite ℝ (x ∈ Metric.closedBall 0 1) (Classical.propDecidable _)
    (fun hx ↦ u ⟨x, hx⟩) (fun _ ↦ 0)

theorem zeroExtClosedBall_def (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    zeroExtClosedBall u x =
      @dite ℝ (x ∈ Metric.closedBall 0 1) (Classical.propDecidable _)
        (fun hx ↦ u ⟨x, hx⟩) (fun _ ↦ 0) := by rfl

theorem zeroExtClosedBall_of_mem (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    zeroExtClosedBall u x = u ⟨x, hx⟩ := by
  classical
  simp [zeroExtClosedBall_def, hx]

theorem zeroExtClosedBall_of_notMem (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ Metric.closedBall 0 1) :
    zeroExtClosedBall u x = 0 := by
  classical
  simp [zeroExtClosedBall_def, hx]

@[simp]
theorem zeroExtClosedBall_coe (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :
    zeroExtClosedBall u x.1 = u x :=
  zeroExtClosedBall_of_mem u x.2

theorem eqOn_zeroExtClosedBall_restrict (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    Set.EqOn (zeroExtClosedBall (fun x : Metric.closedBall 0 1 ↦ f x.1)) f
      (Metric.closedBall 0 1) :=
  fun _ hx ↦ zeroExtClosedBall_of_mem _ hx

/-- The Banach space $C^{1+\alpha}(\overline{B})$ of functions on the closed unit ball
$\overline{B} \subset \mathbb{R}^N$ whose zero-extension belongs to `MemCkHolderClosedBall 1 1 α`.
-/
def C1AlphaClosedBall (N : ℕ) (α : ℝ) : Type :=
  {u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ //
    MemCkHolderClosedBall 1 1 α (zeroExtClosedBall u)}

/-- Construct an element of `C1AlphaClosedBall N α` from a function on $\overline{B}$ and its
`MemCkHolderClosedBall` proof. -/
def C1AlphaClosedBall.mk {α : ℝ}
    (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (hu : MemCkHolderClosedBall 1 1 α (zeroExtClosedBall u)) : C1AlphaClosedBall N α :=
  show {v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ //
    MemCkHolderClosedBall 1 1 α (zeroExtClosedBall v)} from ⟨u, hu⟩

/-- Underlying function on $\overline{B}$ of an element of `C1AlphaClosedBall N α`. -/
def C1AlphaClosedBall.toFun {α : ℝ} (u : C1AlphaClosedBall N α) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
  Subtype.val (p := fun v ↦ MemCkHolderClosedBall 1 1 α (zeroExtClosedBall v)) u

/-- Membership of `zeroExtClosedBall u.toFun` in $C^{1+\alpha}(\overline{B})$. -/
theorem C1AlphaClosedBall.mem {α : ℝ} (u : C1AlphaClosedBall N α) :
    MemCkHolderClosedBall 1 1 α (zeroExtClosedBall u.toFun) :=
  Subtype.property (p := fun v ↦ MemCkHolderClosedBall 1 1 α (zeroExtClosedBall v)) u

@[simp]
theorem C1AlphaClosedBall.toFun_mk {α : ℝ}
    (u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ)
    (hu : MemCkHolderClosedBall 1 1 α (zeroExtClosedBall u)) :
    (C1AlphaClosedBall.mk u hu).toFun = u := by rfl

theorem C1AlphaClosedBall.toFun_injective {α : ℝ} :
    Function.Injective (C1AlphaClosedBall.toFun (N := N) (α := α)) :=
  Subtype.val_injective

@[ext]
theorem C1AlphaClosedBall.ext {α : ℝ} {u v : C1AlphaClosedBall N α}
    (h : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, u.toFun x = v.toFun x) :
    u = v :=
  C1AlphaClosedBall.toFun_injective (funext h)

/-- The $C^{1+\alpha}(\overline{B})$ norm on `C1AlphaClosedBall N α`. -/
instance instNormC1AlphaClosedBall {α : ℝ} : Norm (C1AlphaClosedBall N α) :=
  ⟨fun u ↦ ckHolderNorm 1 1 α (zeroExtClosedBall u.toFun)⟩

theorem C1AlphaClosedBall.norm_def {α : ℝ} (u : C1AlphaClosedBall N α) :
    ‖u‖ = ckHolderNorm 1 1 α (zeroExtClosedBall u.toFun) := by rfl

/-- Pointwise addition on `C1AlphaClosedBall N α`. -/
instance instAddC1AlphaClosedBall {α : ℝ} : Add (C1AlphaClosedBall N α) :=
  ⟨fun u v ↦ C1AlphaClosedBall.mk (u.toFun + v.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ zeroExtClosedBall u.toFun x +
      zeroExtClosedBall v.toFun x) fun x hx ↦ by
      change zeroExtClosedBall u.toFun x + zeroExtClosedBall v.toFun x =
        zeroExtClosedBall (u.toFun + v.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx,
        zeroExtClosedBall_of_mem _ hx, Pi.add_apply]).mp
      (memCkHolderClosedBall_add u.mem v.mem)⟩

/-- Pointwise negation on `C1AlphaClosedBall N α`. -/
instance instNegC1AlphaClosedBall {α : ℝ} : Neg (C1AlphaClosedBall N α) :=
  ⟨fun u ↦ C1AlphaClosedBall.mk (-u.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ -zeroExtClosedBall u.toFun x) fun x hx ↦ by
      change -zeroExtClosedBall u.toFun x = zeroExtClosedBall (-u.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx, Pi.neg_apply]).mp
      (memCkHolderClosedBall_neg u.mem)⟩

/-- Pointwise subtraction on `C1AlphaClosedBall N α`. -/
instance instSubC1AlphaClosedBall {α : ℝ} : Sub (C1AlphaClosedBall N α) :=
  ⟨fun u v ↦ C1AlphaClosedBall.mk (u.toFun - v.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ zeroExtClosedBall u.toFun x -
      zeroExtClosedBall v.toFun x) fun x hx ↦ by
      change zeroExtClosedBall u.toFun x - zeroExtClosedBall v.toFun x =
        zeroExtClosedBall (u.toFun - v.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx,
        zeroExtClosedBall_of_mem _ hx, Pi.sub_apply]).mp
      (memCkHolderClosedBall_sub u.mem v.mem)⟩

/-- Real scalar multiplication on `C1AlphaClosedBall N α`. -/
instance instSMulRealC1AlphaClosedBall {α : ℝ} : SMul ℝ (C1AlphaClosedBall N α) :=
  ⟨fun c u ↦ C1AlphaClosedBall.mk (c • u.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ c * zeroExtClosedBall u.toFun x) fun x hx ↦ by
      change c * zeroExtClosedBall u.toFun x = zeroExtClosedBall (c • u.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx, Pi.smul_apply,
        smul_eq_mul]).mp
      (memCkHolderClosedBall_smul c u.mem)⟩

/-- Natural-number scalar multiplication on `C1AlphaClosedBall N α`. -/
instance instSMulNatC1AlphaClosedBall {α : ℝ} : SMul ℕ (C1AlphaClosedBall N α) :=
  ⟨fun n u ↦ C1AlphaClosedBall.mk (n • u.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ (n : ℝ) * zeroExtClosedBall u.toFun x)
      fun x hx ↦ by
      change (n : ℝ) * zeroExtClosedBall u.toFun x = zeroExtClosedBall (n • u.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx, Pi.smul_apply,
        nsmul_eq_mul]).mp
      (memCkHolderClosedBall_smul (n : ℝ) u.mem)⟩

/-- Integer scalar multiplication on `C1AlphaClosedBall N α`. -/
instance instSMulIntC1AlphaClosedBall {α : ℝ} : SMul ℤ (C1AlphaClosedBall N α) :=
  ⟨fun n u ↦ C1AlphaClosedBall.mk (n • u.toFun) <|
    (memCkHolderClosedBall_congr (u₁ := fun x ↦ (n : ℝ) * zeroExtClosedBall u.toFun x)
      fun x hx ↦ by
      change (n : ℝ) * zeroExtClosedBall u.toFun x = zeroExtClosedBall (n • u.toFun) x
      rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx, Pi.smul_apply,
        zsmul_eq_mul]).mp
      (memCkHolderClosedBall_smul (n : ℝ) u.mem)⟩

@[simp]
theorem C1AlphaClosedBall.toFun_add {α : ℝ} (u v : C1AlphaClosedBall N α) :
    (u + v).toFun = u.toFun + v.toFun :=
  C1AlphaClosedBall.toFun_mk _ _

@[simp]
theorem C1AlphaClosedBall.toFun_neg {α : ℝ} (u : C1AlphaClosedBall N α) :
    (-u).toFun = -u.toFun :=
  C1AlphaClosedBall.toFun_mk _ _

@[simp]
theorem C1AlphaClosedBall.toFun_sub {α : ℝ} (u v : C1AlphaClosedBall N α) :
    (u - v).toFun = u.toFun - v.toFun :=
  C1AlphaClosedBall.toFun_mk _ _

@[simp]
theorem C1AlphaClosedBall.toFun_smul {α : ℝ} (c : ℝ) (u : C1AlphaClosedBall N α) :
    (c • u).toFun = c • u.toFun :=
  C1AlphaClosedBall.toFun_mk _ _

section BanachInstances

variable {α : ℝ} [Fact (0 < α)] [Fact (α < 1)]

/-- Zero element of `C1AlphaClosedBall N α`. -/
instance instZeroC1AlphaClosedBall : Zero (C1AlphaClosedBall N α) :=
  ⟨C1AlphaClosedBall.mk 0 <|
    (memCkHolderClosedBall_congr fun _ hx ↦ (zeroExtClosedBall_of_mem 0 hx).symm).mp
      (memCkHolderClosedBall_zero_fn (Fact.out : 0 < α).le Fact.out)⟩

@[simp]
theorem C1AlphaClosedBall.toFun_zero :
    (0 : C1AlphaClosedBall N α).toFun = 0 :=
  C1AlphaClosedBall.toFun_mk _ _

/-- Additive commutative group structure on `C1AlphaClosedBall N α`. -/
instance instAddCommGroupC1AlphaClosedBall : AddCommGroup (C1AlphaClosedBall N α) :=
  C1AlphaClosedBall.toFun_injective.addCommGroup _
    C1AlphaClosedBall.toFun_zero
    C1AlphaClosedBall.toFun_add
    C1AlphaClosedBall.toFun_neg
    C1AlphaClosedBall.toFun_sub
    (fun _ _ ↦ C1AlphaClosedBall.toFun_mk _ _)
    (fun _ _ ↦ C1AlphaClosedBall.toFun_mk _ _)

/-- Real vector-space structure on `C1AlphaClosedBall N α`. -/
instance instModuleRealC1AlphaClosedBall : Module ℝ (C1AlphaClosedBall N α) :=
  C1AlphaClosedBall.toFun_injective.module ℝ
    ⟨⟨C1AlphaClosedBall.toFun, C1AlphaClosedBall.toFun_zero⟩,
      C1AlphaClosedBall.toFun_add⟩
    C1AlphaClosedBall.toFun_smul

/-- Core normed-space axioms for `C1AlphaClosedBall N α`. -/
theorem c1AlphaNormedCore : NormedSpace.Core ℝ (C1AlphaClosedBall N α) where
  norm_nonneg u := ckHolderNorm_nonneg 1 1 α _
  norm_smul c u := by
    rw [C1AlphaClosedBall.norm_def, C1AlphaClosedBall.norm_def, Real.norm_eq_abs,
      ckHolderNorm_congr (u₂ := fun x ↦ c * zeroExtClosedBall u.toFun x) fun x hx ↦ by
        dsimp only
        rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx,
          C1AlphaClosedBall.toFun_smul, Pi.smul_apply, smul_eq_mul]]
    exact ckHolderNorm_smul c u.mem
  norm_triangle u v := by
    rw [C1AlphaClosedBall.norm_def, C1AlphaClosedBall.norm_def, C1AlphaClosedBall.norm_def,
      ckHolderNorm_congr (u₂ := fun x ↦ zeroExtClosedBall u.toFun x + zeroExtClosedBall v.toFun x)
        fun x hx ↦ by
          dsimp only
          rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx,
            zeroExtClosedBall_of_mem _ hx, C1AlphaClosedBall.toFun_add, Pi.add_apply]]
    exact ckHolderNorm_add_le u.mem v.mem
  norm_eq_zero_iff u := by
    rw [C1AlphaClosedBall.norm_def, ckHolderNorm_eq_zero_iff u.mem]
    refine ⟨fun h ↦ C1AlphaClosedBall.ext fun x ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [C1AlphaClosedBall.toFun_zero]
      simpa [zeroExtClosedBall_of_mem _ x.2] using h x.1 x.2
    · rw [h, C1AlphaClosedBall.toFun_zero, zeroExtClosedBall_of_mem _ hx]
      rfl

/-- Normed additive commutative group structure on `C1AlphaClosedBall N α`. -/
instance instNormedAddCommGroupC1AlphaClosedBall :
    NormedAddCommGroup (C1AlphaClosedBall N α) :=
  NormedAddCommGroup.ofCore c1AlphaNormedCore

/-- Real normed-space structure on `C1AlphaClosedBall N α`. -/
instance instNormedSpaceC1AlphaClosedBall :
    NormedSpace ℝ (C1AlphaClosedBall N α) :=
  NormedSpace.ofCore c1AlphaNormedCore

theorem C1AlphaClosedBall.dist_eq (u v : C1AlphaClosedBall N α) :
    dist u v = ckHolderNorm 1 1 α (zeroExtClosedBall (u.toFun - v.toFun)) := by
  rw [dist_eq_norm, C1AlphaClosedBall.norm_def, C1AlphaClosedBall.toFun_sub]

private theorem abs_sub_le_dist_c1AlphaClosedBall (u v : C1AlphaClosedBall N α)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    |zeroExtClosedBall u.toFun x - zeroExtClosedBall v.toFun x| ≤ dist u v := by
  have hmem := (u - v).mem
  obtain ⟨_, _, hcd, _⟩ := (memCkHolderClosedBall_def 1 1 α _).mp hmem
  have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcd.continuousOn
  have heq : zeroExtClosedBall u.toFun x - zeroExtClosedBall v.toFun x =
      zeroExtClosedBall (u - v).toFun x := by
    rw [zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx,
      zeroExtClosedBall_of_mem _ hx, C1AlphaClosedBall.toFun_sub, Pi.sub_apply]
  rw [heq, dist_eq_norm, C1AlphaClosedBall.norm_def,
    ckHolderNorm_one_order_of_pos 1 (Fact.out : 0 < α)]
  have hsum_nn : 0 ≤ ∑ i : Fin N, holderNormOn α (Metric.closedBall 0 1)
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun)
        (Metric.closedBall 0 1)) :=
    Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
  exact (abs_le_supNormOn hbdd hx).trans (le_add_of_nonneg_right hsum_nn)

private theorem partial_sub_le_dist_c1AlphaClosedBall (u v : C1AlphaClosedBall N α) (i : Fin N) :
    let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
    (∀ x ∈ S, |multiDerivWithin (Pi.single i 1) (zeroExtClosedBall u.toFun) S x -
        multiDerivWithin (Pi.single i 1) (zeroExtClosedBall v.toFun) S x| ≤ dist u v) ∧
      ∀ x ∈ S, ∀ y ∈ S,
        |(multiDerivWithin (Pi.single i 1) (zeroExtClosedBall u.toFun) S x -
            multiDerivWithin (Pi.single i 1) (zeroExtClosedBall v.toFun) S x) -
          (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall u.toFun) S y -
            multiDerivWithin (Pi.single i 1) (zeroExtClosedBall v.toFun) S y)| ≤
          dist u v * dist x y ^ α := by
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  have hα0 : 0 < α := Fact.out
  obtain ⟨_, _, hcd_u, _⟩ := (memCkHolderClosedBall_def 1 1 α _).mp u.mem
  obtain ⟨_, _, hcd_v, _⟩ := (memCkHolderClosedBall_def 1 1 α _).mp v.mem
  obtain ⟨_, _, hcd_uv, hH_uv⟩ := (memCkHolderClosedBall_def 1 1 α _).mp (u - v).mem
  have hmd_eq : ∀ x ∈ S,
      multiDerivWithin (Pi.single i 1) (zeroExtClosedBall u.toFun) S x -
        multiDerivWithin (Pi.single i 1) (zeroExtClosedBall v.toFun) S x =
      multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S x := fun x hx ↦ by
    have h1 := multiDerivWithin_congr (Pi.single i 1) (s := S)
      (u₁ := zeroExtClosedBall (u - v).toFun)
      (u₂ := zeroExtClosedBall u.toFun - zeroExtClosedBall v.toFun)
      (fun z hz ↦ by
        rw [zeroExtClosedBall_of_mem _ hz, Pi.sub_apply,
          zeroExtClosedBall_of_mem _ hz, zeroExtClosedBall_of_mem _ hz,
          C1AlphaClosedBall.toFun_sub, Pi.sub_apply]) hx
    rw [h1, multiDerivWithin_sub (Pi.single i 1) (uniqueDiffOn_closedBall one_pos)
      (by simpa using hcd_u) (by simpa using hcd_v) hx]
  have hn_le : holderNormOn α S
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S) ≤ dist u v := by
    rw [dist_eq_norm, C1AlphaClosedBall.norm_def, ckHolderNorm_one_order_of_pos 1 hα0]
    have hsup_nn : 0 ≤ supNormOn S (zeroExtClosedBall (u - v).toFun) := supNormOn_nonneg _ _
    have hterm : holderNormOn α S
        (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S) ≤
        ∑ j : Fin N, holderNormOn α S
          (multiDerivWithin (Pi.single j 1) (zeroExtClosedBall (u - v).toFun) S) :=
      Finset.single_le_sum (f := fun j : Fin N ↦
          holderNormOn α S (multiDerivWithin (Pi.single j 1) (zeroExtClosedBall (u - v).toFun) S))
        (fun _ _ ↦ holderNormOn_nonneg _ _ _) (Finset.mem_univ i)
    exact hterm.trans (le_add_of_nonneg_left hsup_nn)
  have hbdd_i := bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1)
    (continuousOn_multiDerivWithin (Pi.single i 1) (by simp) one_pos hcd_uv)
  have hH_i := hH_uv hα0 (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
  have hsup_le : supNormOn S
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S) ≤ dist u v := by
    rw [holderNormOn_def] at hn_le
    linarith [holderSeminormOn_nonneg α S
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S)]
  have hsemi_le : holderSeminormOn α S
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S) ≤ dist u v := by
    rw [holderNormOn_def] at hn_le
    linarith [supNormOn_nonneg S
      (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u - v).toFun) S)]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hmd_eq x hx]
    exact (abs_le_supNormOn hbdd_i hx).trans hsup_le
  · rw [hmd_eq x hx, hmd_eq y hy]
    exact (abs_sub_le_holderSeminormOn (α := ⟨α, hα0.le⟩) hα0 hH_i hx hy).trans
      (mul_le_mul_of_nonneg_right hsemi_le (Real.rpow_nonneg dist_nonneg _))

/-- **Completeness of $C^{1+\alpha}(\overline{B})$**: for $\alpha \in (0, 1)$,
`C1AlphaClosedBall N α` is a complete Banach space. -/
instance instCompleteSpaceC1AlphaClosedBall : CompleteSpace (C1AlphaClosedBall N α) := by
  have hα0 : 0 < α := Fact.out
  have hα1 : α < 1 := Fact.out
  set E := EuclideanSpace ℝ (Fin N)
  set S : Set E := Metric.closedBall 0 1
  refine Metric.complete_of_cauchySeq_tendsto fun u hu_cau ↦ ?_
  let F : ℕ → E → ℝ := fun n ↦ zeroExtClosedBall (u n).toFun
  let D : ℕ → Fin N → E → ℝ := fun n i ↦ multiDerivWithin (Pi.single i 1) (F n) S
  have hcau_F : ∀ x ∈ S, CauchySeq (fun n ↦ F n x) := fun x hx ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_cau ε hε
      exact ⟨N₀, fun n hn m hm ↦ (Real.dist_eq _ _).trans_lt
        ((abs_sub_le_dist_c1AlphaClosedBall (u n) (u m) hx).trans_lt (hN₀ n hn m hm))⟩
  have hcau_D : ∀ i : Fin N, ∀ x ∈ S, CauchySeq (fun n ↦ D n i x) := fun i x hx ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_cau ε hε
      exact ⟨N₀, fun n hn m hm ↦ (Real.dist_eq _ _).trans_lt
        (((partial_sub_le_dist_c1AlphaClosedBall (u n) (u m) i).1 x hx).trans_lt
          (hN₀ n hn m hm))⟩
  let u_lim : S → ℝ := fun x ↦ limUnder atTop fun n ↦ F n x.1
  let f_lim : E → ℝ := zeroExtClosedBall u_lim
  let d_lim : Fin N → E → ℝ := fun i x ↦ limUnder atTop fun n ↦ D n i x
  have htend_F : ∀ x ∈ S, Tendsto (fun n ↦ F n x) atTop (𝓝 (f_lim x)) := fun x hx ↦ by
    rw [show f_lim x = u_lim ⟨x, hx⟩ from zeroExtClosedBall_of_mem u_lim hx]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcau_F x hx))
  have htend_D : ∀ i : Fin N, ∀ x ∈ S, Tendsto (fun n ↦ D n i x) atTop (𝓝 (d_lim i x)) :=
    fun i x hx ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcau_D i x hx))
  have hbound_pass : ∀ {n : ℕ} {C : ℝ}, 0 ≤ C → (∀ᶠ m in atTop, dist (u n) (u m) ≤ C) →
      (∀ x ∈ S, |F n x - f_lim x| ≤ C) ∧
        (∀ i : Fin N, ∀ x ∈ S, |D n i x - d_lim i x| ≤ C) ∧
        (∀ i : Fin N, ∀ x ∈ S, ∀ y ∈ S,
          |(D n i x - d_lim i x) - (D n i y - d_lim i y)| ≤ C * dist x y ^ α) := by
    intro n C _ hC
    refine ⟨fun x hx ↦ ?_, fun i x hx ↦ ?_, fun i x hx y hy ↦ ?_⟩
    · exact le_of_tendsto (tendsto_const_nhds.sub (htend_F x hx)).abs
        (hC.mono fun m hm ↦ (abs_sub_le_dist_c1AlphaClosedBall (u n) (u m) hx).trans hm)
    · exact le_of_tendsto (tendsto_const_nhds.sub (htend_D i x hx)).abs
        (hC.mono fun m hm ↦
          ((partial_sub_le_dist_c1AlphaClosedBall (u n) (u m) i).1 x hx).trans hm)
    · refine le_of_tendsto
        (((tendsto_const_nhds.sub (htend_D i x hx)).sub
          (tendsto_const_nhds.sub (htend_D i y hy)))).abs
        (hC.mono fun m hm ↦ ?_)
      exact ((partial_sub_le_dist_c1AlphaClosedBall (u n) (u m) i).2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg dist_nonneg _))
  have hunif_F : TendstoUniformlyOn F f_lim atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_cau (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn x hx ↦ ?_⟩
    have hpass := (hbound_pass (half_pos hε).le
      (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ (hN₀ n hn m hm).le⟩)).1 x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact hpass.trans_lt (half_lt_self hε)
  have hunif_D : ∀ i : Fin N, TendstoUniformlyOn (fun n ↦ D n i) (d_lim i) atTop S := fun i ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_cau (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn x hx ↦ ?_⟩
    have hpass := (hbound_pass (half_pos hε).le
      (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ (hN₀ n hn m hm).le⟩)).2.1 i x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact hpass.trans_lt (half_lt_self hε)
  have hf_cont : ContinuousOn f_lim S :=
    hunif_F.continuousOn <| Filter.Frequently.of_forall fun n ↦
      ((memCkHolderClosedBall_def 1 1 α _).mp (u n).mem).2.2.1.continuousOn
  have hd_holder : ∀ i : Fin N, ∃ K : ℝ≥0, HolderOnWith K ⟨α, hα0.le⟩ (d_lim i) S := fun i ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu_cau 1 one_pos
    set B : ℝ := dist (u 0) (u N₁) + 1
    have hB : 0 ≤ B := by positivity [dist_nonneg (x := u 0) (y := u N₁)]
    have hev : ∀ᶠ m in atTop, dist (u 0) (u m) ≤ B :=
      Filter.eventually_atTop.mpr ⟨N₁, fun m hm ↦ by
        linarith [dist_triangle (u 0) (u N₁) (u m), hN₁ N₁ le_rfl m hm]⟩
    have hdiff_H := (hbound_pass hB hev).2.2 i
    obtain ⟨_, _, _, hH₀⟩ := (memCkHolderClosedBall_def 1 1 α _).mp (u 0).mem
    obtain ⟨K₀, hK₀⟩ := hH₀ hα0 (Pi.single i 1) (mem_multiIndicesEq.mpr (multiOrder_single i 1))
    refine ⟨((K₀ : ℝ) + B).toNNReal, holderOnWith_of_forall_abs_sub_le (by positivity)
      fun x hx y hy ↦ ?_⟩
    rw [add_mul, show d_lim i x - d_lim i y =
      (D 0 i x - D 0 i y) - ((D 0 i x - d_lim i x) - (D 0 i y - d_lim i y)) by ring]
    exact (abs_sub _ _).trans (add_le_add (by simpa [Real.dist_eq] using hK₀.dist_le hx hy)
      (hdiff_H x hx y hy))
  have hd_cont : ∀ i : Fin N, ContinuousOn (d_lim i) S := fun i ↦ by
    obtain ⟨K, hK⟩ := hd_holder i
    exact hK.continuousOn hα0
  let L_n : ℕ → E → (E →L[ℝ] ℝ) := fun n x ↦
    ∑ i : Fin N, D n i x • PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
  let L : E → (E →L[ℝ] ℝ) := fun x ↦
    ∑ i : Fin N, d_lim i x • PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
  have hLn_fderiv : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : E) 1, HasFDerivAt (F n) (L_n n y) y := by
    intro n y hy
    obtain ⟨_, _, hcd_n, _⟩ := (memCkHolderClosedBall_def 1 1 α _).mp (u n).mem
    have hdiff_y : DifferentiableAt ℝ (F n) y :=
      (hcd_n.differentiableOn one_ne_zero y (ball_subset_closedBall hy)).differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)
    have heq_L : fderiv ℝ (F n) y = L_n n y := by
      ext v
      have hv_sum : v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
        refine PiLp.ext fun j ↦ ?_
        change v j = (∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ)) j
        simp [Pi.single_apply]
      conv_lhs => rw [hv_sum, map_sum]
      simp only [L_n, sum_apply, smul_apply, smul_eq_mul, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.proj_apply, mul_comm, show D n i y = fderiv ℝ (F n) y (EuclideanSpace.single i 1) by
        dsimp only [D]
        rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy, multiDeriv_single]]
    rw [← heq_L]
    exact hdiff_y.hasFDerivAt
  have hunif_L : TendstoUniformlyOn L_n L atTop (Metric.ball (0 : E) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set δ : ℝ := ε / (2 * ((N : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hN_ev : ∀ i : Fin N, ∀ᶠ n in atTop, ∀ x ∈ S, |D n i x - d_lim i x| < δ := fun i ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using Metric.tendstoUniformlyOn_iff.mp (hunif_D i) δ hδ
    filter_upwards [Filter.eventually_all.mpr hN_ev] with n hn y hy
    rw [dist_eq_norm]
    have hnorm_le : ‖L y - L_n n y‖ ≤ ∑ i : Fin N, |D n i y - d_lim i y| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        fun v ↦ ?_
      simp only [L, L_n, sub_apply, sum_apply,
        smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
      refine ((Real.norm_eq_abs _).trans_le ?_).trans_eq (Finset.sum_mul _ _ _).symm
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [PiLp.proj_apply,
        show d_lim i y * v i - D n i y * v i = -(D n i y - d_lim i y) * v i by ring,
        abs_mul, abs_neg, ← Real.norm_eq_abs (v i)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (abs_nonneg _)
    have hsum_lt : ∑ i : Fin N, |D n i y - d_lim i y| ≤ (N : ℝ) * δ := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ δ
        fun i _ ↦ (hn i y (ball_subset_closedBall hy)).le
    have hlt : (N : ℝ) * δ < ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact (hnorm_le.trans hsum_lt).trans_lt hlt
  have hf_open : ∀ y ∈ Metric.ball (0 : E) 1, HasFDerivAt f_lim (L y) y := fun y hy ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hunif_L hLn_fderiv
      (fun z hz ↦ htend_F z (ball_subset_closedBall hz)) hy
  have hL_cont : ContinuousOn L S :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hd_cont i).smul continuousOn_const
  have hcl : closure (Metric.ball (0 : E) 1) = S := closure_ball 0 one_ne_zero
  have hfd_S : ∀ x ∈ S, HasFDerivWithinAt f_lim (L x) S x := fun x hx ↦ by
    rw [← hcl]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy ↦ (hf_open y hy).differentiableAt.differentiableWithinAt)
      (convex_ball 0 1) isOpen_ball
      (fun y hy ↦ (hf_cont y (hcl ▸ hy)).mono ball_subset_closedBall) ?_
    exact ((hL_cont x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hf_open y hy).fderiv.symm)
  have hfderiv_S : ∀ x ∈ S, fderivWithin ℝ f_lim S x = L x := fun x hx ↦
    (hfd_S x hx).fderivWithin (uniqueDiffOn_closedBall one_pos x hx)
  have hf_cd : ContDiffOn ℝ 1 f_lim S := by
    simpa using contDiffOn_succ_of_fderivWithin (n := (0 : ℕ))
      (fun x hx ↦ (hfd_S x hx).differentiableWithinAt) (by simp)
      (contDiffOn_zero.mpr (hL_cont.congr fun x hx ↦ hfderiv_S x hx))
  have hmd_lim : ∀ i : Fin N, ∀ x ∈ S,
      multiDerivWithin (Pi.single i 1) f_lim S x = d_lim i x := fun i x hx ↦ by
    rw [multiDerivWithin_closedBall_single i one_pos hf_cd hx, hfderiv_S x hx]
    simp only [L, sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [PiLp.proj_apply]; simp
    · intro j _ hji
      rw [PiLp.proj_apply]
      simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hf_mem : MemCkHolderClosedBall 1 1 α f_lim := by
    refine (memCkHolderClosedBall_def 1 1 α f_lim).mpr ⟨hα0.le, hα1, hf_cd, fun _ γ hγ ↦ ?_⟩
    rw [multiIndicesEq_one_eq_image, Finset.mem_image] at hγ
    obtain ⟨i, _, rfl⟩ := hγ
    obtain ⟨K, hK⟩ := hd_holder i
    exact ⟨K, holderOnWith_congr_on hK fun x hx ↦ (hmd_lim i x hx).symm⟩
  let a : C1AlphaClosedBall N α := C1AlphaClosedBall.mk u_lim hf_mem
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := ε / (2 * (1 + 2 * (N : ℝ)))
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_cau δ hδ
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hpass := hbound_pass hδ.le
    (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ (hN₀ n hn m hm).le⟩)
  rw [dist_eq_norm, C1AlphaClosedBall.norm_def, ckHolderNorm_one_order_of_pos 1 hα0]
  have hsub_eq : Set.EqOn (zeroExtClosedBall (u n - a).toFun)
      (fun x ↦ F n x - f_lim x) S := fun x hx ↦ by
    rw [zeroExtClosedBall_of_mem _ hx, C1AlphaClosedBall.toFun_sub, Pi.sub_apply,
      C1AlphaClosedBall.toFun_mk, ← zeroExtClosedBall_of_mem (u n).toFun hx,
      ← zeroExtClosedBall_of_mem u_lim hx]
  have hsup_le : supNormOn S (zeroExtClosedBall (u n - a).toFun) ≤ δ := by
    rw [supNormOn_congr hsub_eq]
    exact supNormOn_le_of_forall hδ.le hpass.1
  have hsum_le : ∑ i : Fin N,
      holderNormOn α S (multiDerivWithin (Pi.single i 1)
        (zeroExtClosedBall (u n - a).toFun) S) ≤ (N : ℝ) * (2 * δ) := by
    have hpt : ∀ i : Fin N, holderNormOn α S
        (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u n - a).toFun) S) ≤ 2 * δ := by
      intro i
      obtain ⟨_, _, hcd_n, _⟩ := (memCkHolderClosedBall_def 1 1 α _).mp (u n).mem
      have hmd_sub : Set.EqOn
          (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u n - a).toFun) S)
          (fun x ↦ D n i x - d_lim i x) S := fun x hx ↦ by
        rw [multiDerivWithin_congr (Pi.single i 1) hsub_eq hx]
        have hsub' := multiDerivWithin_sub (Pi.single i 1) (uniqueDiffOn_closedBall one_pos)
          (by simpa using hcd_n) (by simpa using hf_cd) hx
        dsimp only [D]
        rw [← hmd_lim i x hx]
        exact hsub'
      rw [holderNormOn_congr hmd_sub, holderNormOn_def, two_mul]
      exact add_le_add (supNormOn_le_of_forall hδ.le (hpass.2.1 i))
        (holderSeminormOn_le_of_forall hδ.le fun x hx y hy hxy ↦ by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _)]
          exact hpass.2.2 i x hx y hy)
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ (2 * δ) fun i _ ↦ hpt i
  have htot : δ + (N : ℝ) * (2 * δ) = ε / 2 := by
    dsimp only [δ]
    have hden : (1 + 2 * (N : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
  change supNormOn S (zeroExtClosedBall (u n - a).toFun) +
      ∑ i : Fin N, holderNormOn α S
        (multiDerivWithin (Pi.single i 1) (zeroExtClosedBall (u n - a).toFun) S) < ε
  linarith [half_lt_self hε]

end BanachInstances

/-! ### Closed Symmetry Subspaces and Banach Contraction Fixed-Point Theorems -/

/-- Constant functions on $\overline{B}$ are even in $x_N$. -/
theorem isEvenLast_const (hN : 1 ≤ N) (c : ℝ) :
    IsEvenLast hN (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) := by
  rw [isEvenLast_def]
  exact fun _ _ ↦ rfl

/-- The zero function on $\overline{B}$ is even in $x_N$. -/
theorem isEvenLast_zero (hN : 1 ≤ N) :
    IsEvenLast hN (fun _ : EuclideanSpace ℝ (Fin N) ↦ 0) :=
  isEvenLast_const hN 0

/-- Congruence of `IsEvenLast` under `Set.EqOn` on $\overline{B}$. -/
theorem isEvenLast_congr (hN : 1 ≤ N) {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn u₁ u₂ (Metric.closedBall 0 1)) (hu₁ : IsEvenLast hN u₁) :
    IsEvenLast hN u₂ := by
  rw [isEvenLast_def] at hu₁ ⊢
  intro x hx
  rw [← h ((reflectLast_mem_closedBall_iff hN).mpr hx), ← h hx]
  exact hu₁ x hx

/-- Pointwise limits on $\overline{B}$ preserve `IsEvenLast`. -/
theorem isEvenLast_of_tendsto (hN : 1 ≤ N) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ n, IsEvenLast hN (f n))
    (hg : ∀ x ∈ Metric.closedBall 0 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    IsEvenLast hN g := by
  rw [isEvenLast_def]
  intro x hx
  exact tendsto_nhds_unique (hg _ ((reflectLast_mem_closedBall_iff hN).mpr hx))
    ((hg x hx).congr fun n ↦ ((isEvenLast_def hN (f n)).mp (hf n) x hx).symm)

/-- Addition preserves `IsEvenLast`. -/
theorem isEvenLast_add (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsEvenLast hN u) (hv : IsEvenLast hN v) :
    IsEvenLast hN (fun x ↦ u x + v x) := by
  rw [isEvenLast_def] at hu hv ⊢
  intro x hx; rw [hu x hx, hv x hx]

/-- Subtraction preserves `IsEvenLast`. -/
theorem isEvenLast_sub (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsEvenLast hN u) (hv : IsEvenLast hN v) :
    IsEvenLast hN (fun x ↦ u x - v x) := by
  rw [isEvenLast_def] at hu hv ⊢
  intro x hx; rw [hu x hx, hv x hx]

/-- Negation preserves `IsEvenLast`. -/
theorem isEvenLast_neg (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsEvenLast hN u) :
    IsEvenLast hN (fun x ↦ -u x) := by
  rw [isEvenLast_def] at hu ⊢
  intro x hx; rw [hu x hx]

/-- Scalar multiplication preserves `IsEvenLast`. -/
theorem isEvenLast_smul (hN : 1 ≤ N) (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsEvenLast hN u) :
    IsEvenLast hN (fun x ↦ c * u x) := by
  rw [isEvenLast_def] at hu ⊢
  intro x hx; rw [hu x hx]

/-- Pointwise multiplication preserves `IsEvenLast`. -/
theorem isEvenLast_mul (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsEvenLast hN u) (hv : IsEvenLast hN v) :
    IsEvenLast hN (fun x ↦ u x * v x) := by
  rw [isEvenLast_def] at hu hv ⊢
  intro x hx; rw [hu x hx, hv x hx]

/-- Constant functions on $\overline{B}$ are axially symmetric around the $x_N$-axis. -/
theorem isAxiallySymmetric_const (hN : 2 ≤ N) (c : ℝ) :
    IsAxiallySymmetric hN (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) := by
  rw [isAxiallySymmetric_def]
  exact fun _ _ ↦ rfl

/-- The zero function on $\overline{B}$ is axially symmetric around the $x_N$-axis. -/
theorem isAxiallySymmetric_zero (hN : 2 ≤ N) :
    IsAxiallySymmetric hN (fun _ : EuclideanSpace ℝ (Fin N) ↦ 0) :=
  isAxiallySymmetric_const hN 0

/-- Congruence of `IsAxiallySymmetric` under `Set.EqOn` on $\overline{B}$. -/
theorem isAxiallySymmetric_congr (hN : 2 ≤ N) {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn u₁ u₂ (Metric.closedBall 0 1)) (hu₁ : IsAxiallySymmetric hN u₁) :
    IsAxiallySymmetric hN u₂ := by
  rw [isAxiallySymmetric_def] at hu₁ ⊢
  intro x hx
  rw [← h hx, ← h ((axialProj_mem_closedBall_iff hN).mpr hx)]
  exact hu₁ x hx

/-- Pointwise limits on $\overline{B}$ preserve `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_of_tendsto (hN : 2 ≤ N) {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ∀ n, IsAxiallySymmetric hN (f n))
    (hg : ∀ x ∈ Metric.closedBall 0 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    IsAxiallySymmetric hN g := by
  rw [isAxiallySymmetric_def]
  intro x hx
  exact tendsto_nhds_unique (hg x hx) ((hg _ ((axialProj_mem_closedBall_iff hN).mpr hx)).congr
    fun n ↦ ((isAxiallySymmetric_def hN (f n)).mp (hf n) x hx).symm)

/-- Addition preserves `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_add (hN : 2 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsAxiallySymmetric hN u) (hv : IsAxiallySymmetric hN v) :
    IsAxiallySymmetric hN (fun x ↦ u x + v x) := by
  rw [isAxiallySymmetric_def] at hu hv ⊢
  intro x hx; rw [← hu x hx, ← hv x hx]

/-- Subtraction preserves `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_sub (hN : 2 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsAxiallySymmetric hN u) (hv : IsAxiallySymmetric hN v) :
    IsAxiallySymmetric hN (fun x ↦ u x - v x) := by
  rw [isAxiallySymmetric_def] at hu hv ⊢
  intro x hx; rw [← hu x hx, ← hv x hx]

/-- Negation preserves `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_neg (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsAxiallySymmetric hN u) :
    IsAxiallySymmetric hN (fun x ↦ -u x) := by
  rw [isAxiallySymmetric_def] at hu ⊢
  intro x hx; rw [← hu x hx]

/-- Scalar multiplication preserves `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_smul (hN : 2 ≤ N) (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsAxiallySymmetric hN u) :
    IsAxiallySymmetric hN (fun x ↦ c * u x) := by
  rw [isAxiallySymmetric_def] at hu ⊢
  intro x hx; rw [← hu x hx]

/-- Pointwise multiplication preserves `IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_mul (hN : 2 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsAxiallySymmetric hN u) (hv : IsAxiallySymmetric hN v) :
    IsAxiallySymmetric hN (fun x ↦ u x * v x) := by
  rw [isAxiallySymmetric_def] at hu hv ⊢
  intro x hx; rw [← hu x hx, ← hv x hx]

/-- **Banach contraction fixed-point theorem on closed balls of $C^{1+\alpha}(\overline{B})$**: if
$P$ is a non-empty (`P 0`), `EqOn`-invariant, pointwise-closed property on $\overline{B}$ and $\Phi$
is an `EqOn`-respecting self-map of $\{u \in C^{1+\alpha}(\overline{B}) \mid P\,u \land
|u|_{1+\alpha,\overline{B}} \le R\}$ with contraction factor $K \in [0, 1)$, then $\Phi$ admits a
fixed point on $\overline{B}$ in that ball, unique up to equality on $\overline{B}$. -/
theorem existsUnique_fixedPt_closed_ckHolderBall {α R K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) (hK0 : 0 ≤ K) (hK1 : K < 1)
    {P : (EuclideanSpace ℝ (Fin N) → ℝ) → Prop}
    (hP_zero : P (fun _ ↦ 0))
    (hP_congr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) → P u₁ → P u₂)
    (hP_closed : ∀ (f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, P (f n)) →
        (∀ x ∈ Metric.closedBall 0 1, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → P g)
    {Φ : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ_congr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) →
      Set.EqOn (Φ u₁) (Φ u₂) (Metric.closedBall 0 1))
    (hΦ_maps : ∀ u, MemCkHolderClosedBall 1 1 α u → P u → ckHolderNorm 1 1 α u ≤ R →
      MemCkHolderClosedBall 1 1 α (Φ u) ∧ P (Φ u) ∧ ckHolderNorm 1 1 α (Φ u) ≤ R)
    (hΦ_lip : ∀ u₁ u₂,
      MemCkHolderClosedBall 1 1 α u₁ → P u₁ → ckHolderNorm 1 1 α u₁ ≤ R →
      MemCkHolderClosedBall 1 1 α u₂ → P u₂ → ckHolderNorm 1 1 α u₂ ≤ R →
        ckHolderNorm 1 1 α (fun x ↦ Φ u₁ x - Φ u₂ x) ≤
          K * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 1 α φ ∧ P φ ∧ ckHolderNorm 1 1 α φ ≤ R ∧
        Set.EqOn (Φ φ) φ (Metric.closedBall 0 1) ∧
        ∀ φ' : EuclideanSpace ℝ (Fin N) → ℝ,
          MemCkHolderClosedBall 1 1 α φ' → P φ' → ckHolderNorm 1 1 α φ' ≤ R →
            Set.EqOn (Φ φ') φ' (Metric.closedBall 0 1) →
            Set.EqOn φ' φ (Metric.closedBall 0 1) := by
  have hF0 : Fact (0 < α) := ⟨hα0⟩
  have hF1 : Fact (α < 1) := ⟨hα1⟩
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  let M : Set (C1AlphaClosedBall N α) := {w | P (zeroExtClosedBall w.toFun) ∧ ‖w‖ ≤ R}
  have h0_mem : (0 : C1AlphaClosedBall N α) ∈ M := by
    refine ⟨hP_congr (fun _ ↦ 0) _ (fun x hx ↦ ?_) hP_zero, ?_⟩
    · rw [C1AlphaClosedBall.toFun_zero, zeroExtClosedBall_of_mem 0 hx]; rfl
    · rw [norm_zero]; exact hR
  have hM_closed : IsClosed M := IsSeqClosed.isClosed fun w_seq w_lim hw_mem hw_tend ↦ by
    have hnorm_tend : Tendsto (fun n ↦ ‖w_seq n‖) atTop (𝓝 ‖w_lim‖) :=
      (continuous_norm.tendsto w_lim).comp hw_tend
    refine ⟨hP_closed (fun n ↦ zeroExtClosedBall (w_seq n).toFun) (zeroExtClosedBall w_lim.toFun)
      (fun n ↦ (hw_mem n).1) fun x hx ↦ ?_,
      le_of_tendsto' hnorm_tend fun n ↦ (hw_mem n).2⟩
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw_tend ε hε
    exact ⟨N₀, fun n hn ↦ (Real.dist_eq _ _).trans_lt
      ((abs_sub_le_dist_c1AlphaClosedBall (w_seq n) w_lim hx).trans_lt (hN₀ n hn))⟩
  have hM_compl : CompleteSpace ↥M := hM_closed.isComplete.completeSpace_coe
  have hM_ne : Nonempty ↥M := ⟨⟨0, h0_mem⟩⟩
  let F : ↥M → ↥M := fun w ↦ by
    have hw_norm : ckHolderNorm 1 1 α (zeroExtClosedBall w.1.toFun) ≤ R := by
      rw [← C1AlphaClosedBall.norm_def]; exact w.2.2
    have hm := hΦ_maps (zeroExtClosedBall w.1.toFun) w.1.mem w.2.1 hw_norm
    let v : S → ℝ := fun x ↦ Φ (zeroExtClosedBall w.1.toFun) x.1
    have heq := eqOn_zeroExtClosedBall_restrict (Φ (zeroExtClosedBall w.1.toFun))
    exact ⟨C1AlphaClosedBall.mk v ((memCkHolderClosedBall_congr heq).mpr hm.1),
      hP_congr _ _ (by simpa using heq.symm) hm.2.1,
      by rw [C1AlphaClosedBall.norm_def, C1AlphaClosedBall.toFun_mk, ckHolderNorm_congr heq]
         exact hm.2.2⟩
  have hK_lt : K.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal K hK0, NNReal.coe_one]
    exact hK1
  have hF_contr : ContractingWith K.toNNReal F := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [Real.coe_toNNReal K hK0, Subtype.dist_eq, Subtype.dist_eq,
      C1AlphaClosedBall.dist_eq, C1AlphaClosedBall.dist_eq]
    have heq_lhs : Set.EqOn (zeroExtClosedBall ((F w₁).1.toFun - (F w₂).1.toFun))
        (fun x ↦ Φ (zeroExtClosedBall w₁.1.toFun) x - Φ (zeroExtClosedBall w₂.1.toFun) x) S :=
      fun x hx ↦ by
        rw [zeroExtClosedBall_of_mem _ hx, Pi.sub_apply]
        simp [F]
    have heq_rhs : Set.EqOn (zeroExtClosedBall (w₁.1.toFun - w₂.1.toFun))
        (fun x ↦ zeroExtClosedBall w₁.1.toFun x - zeroExtClosedBall w₂.1.toFun x) S :=
      fun x hx ↦ by
        dsimp only
        rw [zeroExtClosedBall_of_mem _ hx, Pi.sub_apply,
          zeroExtClosedBall_of_mem _ hx, zeroExtClosedBall_of_mem _ hx]
    rw [ckHolderNorm_congr heq_lhs, ckHolderNorm_congr heq_rhs]
    have hw₁_n : ckHolderNorm 1 1 α (zeroExtClosedBall w₁.1.toFun) ≤ R := by
      rw [← C1AlphaClosedBall.norm_def]; exact w₁.2.2
    have hw₂_n : ckHolderNorm 1 1 α (zeroExtClosedBall w₂.1.toFun) ≤ R := by
      rw [← C1AlphaClosedBall.norm_def]; exact w₂.2.2
    exact hΦ_lip _ _ w₁.1.mem w₁.2.1 hw₁_n w₂.1.mem w₂.2.1 hw₂_n
  let w_star : ↥M := ContractingWith.fixedPoint F hF_contr
  have hw_fix : F w_star = w_star := hF_contr.fixedPoint_isFixedPt
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := zeroExtClosedBall w_star.1.toFun
  have hφ_norm : ckHolderNorm 1 1 α φ ≤ R := by
    rw [← C1AlphaClosedBall.norm_def]; exact w_star.2.2
  have hφ_eq : Set.EqOn (Φ φ) φ S := fun x hx ↦ by
    have hval := congrArg (fun z : ↥M ↦ z.1.toFun ⟨x, hx⟩) hw_fix
    simpa [F, φ, zeroExtClosedBall_of_mem _ hx] using hval
  refine ⟨φ, w_star.1.mem, w_star.2.1, hφ_norm, hφ_eq,
    fun φ' hφ'_mem hφ'_P hφ'_norm hφ'_fix ↦ ?_⟩
  let v' : S → ℝ := fun x ↦ φ' x.1
  have hv'_eq : Set.EqOn (zeroExtClosedBall v') φ' S := eqOn_zeroExtClosedBall_restrict φ'
  let w' : ↥M := ⟨C1AlphaClosedBall.mk v' ((memCkHolderClosedBall_congr hv'_eq).mpr hφ'_mem),
    hP_congr _ _ (by simpa using hv'_eq.symm) hφ'_P,
    by rw [C1AlphaClosedBall.norm_def, C1AlphaClosedBall.toFun_mk, ckHolderNorm_congr hv'_eq]
       exact hφ'_norm⟩
  have hw'_fix : Function.IsFixedPt F w' := Subtype.ext <| C1AlphaClosedBall.ext fun x ↦ by
    simp only [F, w', C1AlphaClosedBall.toFun_mk]
    exact (hΦ_congr _ _ hv'_eq x.2).trans (hφ'_fix x.2)
  have hw'_eq : w' = w_star := hF_contr.fixedPoint_unique hw'_fix
  intro x hx
  have hpt := congrArg (fun z : ↥M ↦ z.1.toFun ⟨x, hx⟩) hw'_eq
  simpa [w', φ, zeroExtClosedBall_of_mem _ hx] using hpt

/-- Specialization of `existsUnique_fixedPt_closed_ckHolderBall` to the closed subspace
$C^{1+\alpha}_{\mathrm{even}}(\overline{B})$ (`IsEvenLast hN`). -/
theorem existsUnique_fixedPt_closed_ckHolderBall_even (hN : 1 ≤ N) {α R K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) (hK0 : 0 ≤ K) (hK1 : K < 1)
    {Φ : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ_congr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) →
      Set.EqOn (Φ u₁) (Φ u₂) (Metric.closedBall 0 1))
    (hΦ_maps : ∀ u, MemCkHolderClosedBall 1 1 α u → IsEvenLast hN u → ckHolderNorm 1 1 α u ≤ R →
      MemCkHolderClosedBall 1 1 α (Φ u) ∧ IsEvenLast hN (Φ u) ∧ ckHolderNorm 1 1 α (Φ u) ≤ R)
    (hΦ_lip : ∀ u₁ u₂,
      MemCkHolderClosedBall 1 1 α u₁ → IsEvenLast hN u₁ → ckHolderNorm 1 1 α u₁ ≤ R →
      MemCkHolderClosedBall 1 1 α u₂ → IsEvenLast hN u₂ → ckHolderNorm 1 1 α u₂ ≤ R →
        ckHolderNorm 1 1 α (fun x ↦ Φ u₁ x - Φ u₂ x) ≤
          K * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 1 α φ ∧ IsEvenLast hN φ ∧ ckHolderNorm 1 1 α φ ≤ R ∧
        Set.EqOn (Φ φ) φ (Metric.closedBall 0 1) ∧
        ∀ φ' : EuclideanSpace ℝ (Fin N) → ℝ,
          MemCkHolderClosedBall 1 1 α φ' → IsEvenLast hN φ' → ckHolderNorm 1 1 α φ' ≤ R →
            Set.EqOn (Φ φ') φ' (Metric.closedBall 0 1) →
            Set.EqOn φ' φ (Metric.closedBall 0 1) :=
  existsUnique_fixedPt_closed_ckHolderBall hα0 hα1 hR hK0 hK1 (isEvenLast_zero hN)
    (fun _ _ h hu ↦ isEvenLast_congr hN h hu)
    (fun _ _ hf hg ↦ isEvenLast_of_tendsto hN hf hg)
    hΦ_congr hΦ_maps hΦ_lip

/-- Specialization of `existsUnique_fixedPt_closed_ckHolderBall` to the closed subspace
$C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ (`IsAxiallySymmetric hN`). -/
theorem existsUnique_fixedPt_closed_ckHolderBall_axiallySymmetric (hN : 2 ≤ N) {α R K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 ≤ R) (hK0 : 0 ≤ K) (hK1 : K < 1)
    {Φ : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ_congr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) →
      Set.EqOn (Φ u₁) (Φ u₂) (Metric.closedBall 0 1))
    (hΦ_maps : ∀ u, MemCkHolderClosedBall 1 1 α u → IsAxiallySymmetric hN u →
      ckHolderNorm 1 1 α u ≤ R →
        MemCkHolderClosedBall 1 1 α (Φ u) ∧ IsAxiallySymmetric hN (Φ u) ∧
          ckHolderNorm 1 1 α (Φ u) ≤ R)
    (hΦ_lip : ∀ u₁ u₂,
      MemCkHolderClosedBall 1 1 α u₁ → IsAxiallySymmetric hN u₁ → ckHolderNorm 1 1 α u₁ ≤ R →
      MemCkHolderClosedBall 1 1 α u₂ → IsAxiallySymmetric hN u₂ → ckHolderNorm 1 1 α u₂ ≤ R →
        ckHolderNorm 1 1 α (fun x ↦ Φ u₁ x - Φ u₂ x) ≤
          K * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :
    ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 1 α φ ∧ IsAxiallySymmetric hN φ ∧ ckHolderNorm 1 1 α φ ≤ R ∧
        Set.EqOn (Φ φ) φ (Metric.closedBall 0 1) ∧
        ∀ φ' : EuclideanSpace ℝ (Fin N) → ℝ,
          MemCkHolderClosedBall 1 1 α φ' → IsAxiallySymmetric hN φ' →
            ckHolderNorm 1 1 α φ' ≤ R →
            Set.EqOn (Φ φ') φ' (Metric.closedBall 0 1) →
            Set.EqOn φ' φ (Metric.closedBall 0 1) :=
  existsUnique_fixedPt_closed_ckHolderBall hα0 hα1 hR hK0 hK1 (isAxiallySymmetric_zero hN)
    (fun _ _ h hu ↦ isAxiallySymmetric_congr hN h hu)
    (fun _ _ hf hg ↦ isAxiallySymmetric_of_tendsto hN hf hg)
    hΦ_congr hΦ_maps hΦ_lip

end Papers.arxiv_2212_00413
