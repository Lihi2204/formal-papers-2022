module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changpeng Yang, Jintao You, Xiaoming Yuan,
   Pengxiang Zhao, "Network Bandwidth Allocation Problem For Cloud Computing", arXiv:2203.06725
   (v1), https://arxiv.org/abs/2203.06725. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06725.BandwidthModel
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import Mathlib.Tactic.NormNum

/-!
# Cloud-WAN Bandwidth Allocation and Total Unimodularity

This module formalizes under standard Lean axioms the Cloud Wide Area Network Bandwidth
Allocation (`Cloud-WAN-BA`) model, the total-unimodularity characterization of integer basic
solutions, its application to the `Cloud-WAN-BA` constraint system, and a multi-PoP multi-client
traffic-redirection benchmark from Changpeng Yang, Jintao You, Xiaoming Yuan, and Pengxiang Zhao,
*Network Bandwidth Allocation Problem For Cloud Computing* (`arXiv:2203.06725v1`):

1. **Cloud-WAN-BA formulation (`cloudWanPopEgress`, `cloudWanTotalCost`, `IsCloudWanFeasible`,
   `IsCloudWanOptimal`)**:
   PoP egress bandwidth distributions, 95th-percentile billing cost across PoPs, positive-integer
   demand-fulfillment and PoP-capacity feasibility, nonnegative shifted reformulation
   `IsCloudWanNonnegFeasible`, unconditional finiteness of the feasible region, finite attainment
   `exists_isCloudWanOptimal_of_feasible`, aggregate feasibility bounds, and the exact necessary
   and sufficient feasibility characterization `exists_isCloudWanFeasible_iff`.
2. **Total unimodularity and integer basic solutions**:
   the explicit `{0, 1, -1}` square-submatrix determinant characterization
   `isTotallyUnimodular_int_iff_det_submatrix`, general and square-basis linear-programming basic
   solutions `IsBasicSolution` and `IsBasisBasicSolution`, the integrality theorem
   `mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular` together with its square-basis
   corollary, and the `Fin 2` sharpness counterexample `2 • I`.
3. **Cloud-WAN-BA constraint matrices and integrality**:
   the bipartite demand-capacity matrix `cloudWanConstraintMatrix` and slack standard-form matrix
   `cloudWanSlackMatrix`, total unimodularity via the Heller–Tompkins row-bipartition criterion,
   integrality of every basic solution of the slack linear system, extreme-point integrality of the
   single-slot `Cloud-WAN-BA` LP relaxation polytope `cloudWanRelaxationPolytope`, and
   integer-hull exactness.
4. **Multi-PoP, multi-client, multi-slot benchmark**:
   a `2`-PoP, `2`-client, `2`-slot `Cloud-WAN-BA` instance demonstrating that redirecting traffic
   across PoPs strictly reduces total 95th-percentile billing cost (`12 < 16`) and achieves
   provable global optimality `IsCloudWanOptimal`.

## Main declarations

- `Papers.arxiv_2203_06725.cloudWanPopEgress`,
  `Papers.arxiv_2203_06725.cloudWanTotalCost`,
  `Papers.arxiv_2203_06725.IsCloudWanFeasible`,
  `Papers.arxiv_2203_06725.IsCloudWanNonnegFeasible`,
  `Papers.arxiv_2203_06725.isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one`,
  `Papers.arxiv_2203_06725.IsCloudWanOptimal`,
  `Papers.arxiv_2203_06725.exists_isCloudWanOptimal_of_feasible`,
  `Papers.arxiv_2203_06725.sum_demand_le_sum_capacity_of_isCloudWanFeasible`,
  `Papers.arxiv_2203_06725.exists_isCloudWanFeasible_iff`
- `Papers.arxiv_2203_06725.isTotallyUnimodular_int_iff_det_submatrix`,
  `Papers.arxiv_2203_06725.IsBasicSolution`,
  `Papers.arxiv_2203_06725.IsBasisBasicSolution`,
  `Papers.arxiv_2203_06725.IsBasisBasicSolution.isBasicSolution`,
  `Papers.arxiv_2203_06725.mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular`,
  `Papers.arxiv_2203_06725.mem_intPoints_of_isBasisBasicSolution_of_isTotallyUnimodular`,
  `Papers.arxiv_2203_06725.not_mem_intPoints_basicSolution_two_smul_id`
- `Papers.arxiv_2203_06725.cloudWanConstraintMatrix`,
  `Papers.arxiv_2203_06725.cloudWanSlackMatrix`,
  `Papers.arxiv_2203_06725.isTotallyUnimodular_cloudWanConstraintMatrix`,
  `Papers.arxiv_2203_06725.isTotallyUnimodular_cloudWanSlackMatrix`,
  `Papers.arxiv_2203_06725.cloudWanSlackSystem_basicSolution_mem_intPoints`,
  `Papers.arxiv_2203_06725.cloudWanRelaxationPolytope`,
  `Papers.arxiv_2203_06725.extremePoints_cloudWanRelaxationPolytope_subset_intPoints`,
  `Papers.arxiv_2203_06725.integerHull_cloudWanRelaxationPolytope_eq`
- `Papers.arxiv_2203_06725.cloudWanTotalCost_cwanBenchBalancedPlan_lt_nearest`,
  `Papers.arxiv_2203_06725.isCloudWanOptimal_cwanBenchBalancedPlan`

## Source correspondence

- `main.tex` (`arXiv:2203.06725v1`), Section 4.4 (`main.tex:649–737`):
  - Demand/capacity constraints and surrounding formulation (`main.tex:677–728`):
    `cloudWanPopEgress`, `cloudWanTotalCost`, `IsCloudWanFeasible`,
    `IsCloudWanNonnegFeasible`, `IsCloudWanOptimal`, `exists_isCloudWanOptimal_of_feasible`,
    `exists_isCloudWanFeasible_iff`.
  - Proposition 3 (Schrijver 1998, `main.tex:730–736`):
    `isTotallyUnimodular_int_iff_det_submatrix`, `IsBasicSolution`, `IsBasisBasicSolution`,
    `mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular`,
    `mem_intPoints_of_isBasisBasicSolution_of_isTotallyUnimodular`,
    `isTotallyUnimodular_cloudWanConstraintMatrix`, `isTotallyUnimodular_cloudWanSlackMatrix`,
    `cloudWanSlackSystem_basicSolution_mem_intPoints`,
    `extremePoints_cloudWanRelaxationPolytope_subset_intPoints`.

## Formalization Notes

- `IsCloudWanFeasible` models `f^{(t)}_{ij} ∈ ℤ⁺` (`1 ≤ f t i j`) as stated in
  `main.tex:695, 727`, while `isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one` and
  `cloudWanRelaxationPolytope ℓ d c` also accommodate the shifted nonnegative domain (`ℓ = 0`)
  alongside `ℓ = 1`.
-/

public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2203_06725

/-! ### 1. Cloud-WAN Bandwidth Allocation (`Cloud-WAN-BA`) -/

section CloudWanModel

/-- Egress bandwidth of PoP `i : Vd` in time slot `t : Fin p` under Cloud-WAN traffic assignment
`f : Fin p → Vd → Vr → ℤ`, summing traffic sent from PoP `i` across all clients `j : Vr`. -/
@[expose]
def cloudWanPopEgress {Vd Vr : Type*} [Fintype Vr] {p : ℕ} (f : Fin p → Vd → Vr → ℤ)
    (i : Vd) (t : Fin p) : ℝ :=
  ∑ j : Vr, (f t i j : ℝ)

/-- Definitional unfolding of `cloudWanPopEgress`. -/
lemma cloudWanPopEgress_def {Vd Vr : Type*} [Fintype Vr] {p : ℕ} (f : Fin p → Vd → Vr → ℤ)
    (i : Vd) (t : Fin p) :
    cloudWanPopEgress f i t = ∑ j : Vr, (f t i j : ℝ) := rfl

/-- Pointwise formula for `cloudWanPopEgress`. -/
@[simp, grind =]
theorem cloudWanPopEgress_apply {Vd Vr : Type*} [Fintype Vr] {p : ℕ} (f : Fin p → Vd → Vr → ℤ)
    (i : Vd) (t : Fin p) :
    cloudWanPopEgress f i t = ∑ j : Vr, (f t i j : ℝ) := rfl

/-- PoP egress bandwidth is nonnegative whenever all traffic assignments are nonnegative. -/
theorem cloudWanPopEgress_nonneg {Vd Vr : Type*} [Fintype Vr] {p : ℕ}
    {f : Fin p → Vd → Vr → ℤ} (hf : ∀ t i j, 0 ≤ f t i j) (i : Vd) (t : Fin p) :
    0 ≤ cloudWanPopEgress f i t := by
  rw [cloudWanPopEgress_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact_mod_cast hf t i j

/-- Coordinatewise monotonicity of `cloudWanPopEgress`. -/
theorem cloudWanPopEgress_le_of_le {Vd Vr : Type*} [Fintype Vr] {p : ℕ}
    {f f' : Fin p → Vd → Vr → ℤ} (hle : ∀ t i j, f' t i j ≤ f t i j) (i : Vd) (t : Fin p) :
    cloudWanPopEgress f' i t ≤ cloudWanPopEgress f i t := by
  simp only [cloudWanPopEgress_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact_mod_cast hle t i j

/-- Total 95th-percentile bandwidth cost across all PoPs `i : Vd` with unit prices `u : Vd → ℝ`
under Cloud-WAN traffic assignment `f`. -/
@[expose]
noncomputable def cloudWanTotalCost {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    (u : Vd → ℝ) (f : Fin p → Vd → Vr → ℤ) : ℝ :=
  ∑ i : Vd, u i * percentile95 (cloudWanPopEgress f i)

/-- Definitional unfolding of `cloudWanTotalCost`. -/
lemma cloudWanTotalCost_def {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    (u : Vd → ℝ) (f : Fin p → Vd → Vr → ℤ) :
    cloudWanTotalCost u f = ∑ i : Vd, u i * percentile95 (cloudWanPopEgress f i) := rfl

/-- Pointwise sum formula for `cloudWanTotalCost`. -/
@[simp, grind =]
theorem cloudWanTotalCost_apply {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    (u : Vd → ℝ) (f : Fin p → Vd → Vr → ℤ) :
    cloudWanTotalCost u f = ∑ i : Vd, u i * percentile95 (cloudWanPopEgress f i) := rfl

/-- Total Cloud-WAN bandwidth cost is nonnegative when unit prices and traffic flows are
nonnegative. -/
theorem cloudWanTotalCost_nonneg {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    {u : Vd → ℝ} {f : Fin p → Vd → Vr → ℤ} (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ t i j, 0 ≤ f t i j) :
    0 ≤ cloudWanTotalCost u f := by
  rw [cloudWanTotalCost_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hu i) (percentile95_nonneg fun t ↦ cloudWanPopEgress_nonneg hf i t)

/-- Coordinatewise monotonicity of `cloudWanTotalCost` under nonnegative unit prices. -/
theorem cloudWanTotalCost_le_of_le {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    {u : Vd → ℝ} {f f' : Fin p → Vd → Vr → ℤ} (hle : ∀ t i j, f' t i j ≤ f t i j)
    (hu : ∀ i, 0 ≤ u i) :
    cloudWanTotalCost u f' ≤ cloudWanTotalCost u f := by
  rw [cloudWanTotalCost_apply, cloudWanTotalCost_apply]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left
      (percentile95_le_percentile95 fun t ↦ cloudWanPopEgress_le_of_le hle i t) (hu i)

/-- Feasibility predicate for the Cloud-WAN-BA integer program: in every time slot `t`, total
traffic delivered to each client `j` equals demand `d t j`, total egress from each PoP `i` is at
most capacity `c i`, and every edge assignment `f t i j` is a positive integer (`1 ≤ f t i j`). -/
@[expose]
def IsCloudWanFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) : Prop :=
  (∀ t j, ∑ i : Vd, f t i j = d t j) ∧
    (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
    (∀ t i j, 1 ≤ f t i j)

/-- Definitional unfolding of `IsCloudWanFeasible`. -/
lemma isCloudWanFeasible_def {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) :
    IsCloudWanFeasible d c f =
      ((∀ t j, ∑ i : Vd, f t i j = d t j) ∧
        (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
        (∀ t i j, 1 ≤ f t i j)) := rfl

/-- Characterization of `IsCloudWanFeasible`. -/
@[simp, grind =]
theorem isCloudWanFeasible_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ} :
    IsCloudWanFeasible d c f ↔
      (∀ t j, ∑ i : Vd, f t i j = d t j) ∧
        (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
        (∀ t i j, 1 ≤ f t i j) := .rfl

/-- Client demand-fulfillment equality extracted from `IsCloudWanFeasible`. -/
theorem IsCloudWanFeasible.demand_eq {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanFeasible d c f) (t : Fin p) (j : Vr) :
    ∑ i : Vd, f t i j = d t j := hf.1 t j

/-- PoP egress capacity bound extracted from `IsCloudWanFeasible`. -/
theorem IsCloudWanFeasible.capacity_le {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanFeasible d c f) (t : Fin p) (i : Vd) :
    ∑ j : Vr, f t i j ≤ c i := hf.2.1 t i

/-- Positive-integer edge-flow lower bound extracted from `IsCloudWanFeasible`. -/
theorem IsCloudWanFeasible.one_le {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanFeasible d c f) (t : Fin p) (i : Vd) (j : Vr) :
    1 ≤ f t i j := hf.2.2 t i j

/-- Nonnegative-integer Cloud-WAN feasibility predicate, replacing `1 ≤ f t i j` with
`0 ≤ f t i j`. -/
@[expose]
def IsCloudWanNonnegFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) : Prop :=
  (∀ t j, ∑ i : Vd, f t i j = d t j) ∧
    (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
    (∀ t i j, 0 ≤ f t i j)

/-- Definitional unfolding of `IsCloudWanNonnegFeasible`. -/
lemma isCloudWanNonnegFeasible_def {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) :
    IsCloudWanNonnegFeasible d c f =
      ((∀ t j, ∑ i : Vd, f t i j = d t j) ∧
        (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
        (∀ t i j, 0 ≤ f t i j)) := rfl

/-- Characterization of `IsCloudWanNonnegFeasible`. -/
@[simp, grind =]
theorem isCloudWanNonnegFeasible_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ} :
    IsCloudWanNonnegFeasible d c f ↔
      (∀ t j, ∑ i : Vd, f t i j = d t j) ∧
        (∀ t i, ∑ j : Vr, f t i j ≤ c i) ∧
        (∀ t i j, 0 ≤ f t i j) := .rfl

/-- Client demand-fulfillment equality extracted from `IsCloudWanNonnegFeasible`. -/
theorem IsCloudWanNonnegFeasible.demand_eq {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanNonnegFeasible d c f) (t : Fin p) (j : Vr) :
    ∑ i : Vd, f t i j = d t j := hf.1 t j

/-- PoP egress capacity bound extracted from `IsCloudWanNonnegFeasible`. -/
theorem IsCloudWanNonnegFeasible.capacity_le {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanNonnegFeasible d c f) (t : Fin p) (i : Vd) :
    ∑ j : Vr, f t i j ≤ c i := hf.2.1 t i

/-- Nonnegativity bound extracted from `IsCloudWanNonnegFeasible`. -/
theorem IsCloudWanNonnegFeasible.nonneg {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanNonnegFeasible d c f) (t : Fin p) (i : Vd) (j : Vr) :
    0 ≤ f t i j := hf.2.2 t i j

/-- Exact variable-shift bijection between positive-integer Cloud-WAN feasibility (`1 ≤ f t i j`)
and nonnegative-integer Cloud-WAN feasibility (`0 ≤ g t i j`) via `g t i j = f t i j - 1`. -/
theorem isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one
    {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ} :
    IsCloudWanFeasible d c f ↔
      IsCloudWanNonnegFeasible (fun t j ↦ d t j - Fintype.card Vd)
        (fun i ↦ c i - Fintype.card Vr) (fun t i j ↦ f t i j - 1) := by
  have hsum_d (t : Fin p) (j : Vr) :
      ∑ i : Vd, (f t i j - 1) = (∑ i : Vd, f t i j) - Fintype.card Vd := by
    simp [Finset.sum_sub_distrib]
  have hsum_c (t : Fin p) (i : Vd) :
      ∑ j : Vr, (f t i j - 1) = (∑ j : Vr, f t i j) - Fintype.card Vr := by
    simp [Finset.sum_sub_distrib]
  simp only [isCloudWanFeasible_iff, isCloudWanNonnegFeasible_iff, hsum_d, hsum_c]
  refine and_congr (forall₂_congr fun t j ↦ ?_) (and_congr (forall₂_congr fun t i ↦ ?_) ?_)
  · omega
  · omega
  · refine forall₃_congr fun t i j ↦ ?_
    omega

/-- Inverse variable-shift bijection from nonnegative-integer Cloud-WAN feasibility to
positive-integer Cloud-WAN feasibility via `f t i j = g t i j + 1`. -/
theorem isCloudWanNonnegFeasible_iff_isCloudWanFeasible_add_one
    {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {g : Fin p → Vd → Vr → ℤ} :
    IsCloudWanNonnegFeasible d c g ↔
      IsCloudWanFeasible (fun t j ↦ d t j + Fintype.card Vd)
        (fun i ↦ c i + Fintype.card Vr) (fun t i j ↦ g t i j + 1) := by
  have h := isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one
    (d := fun t j ↦ d t j + Fintype.card Vd) (c := fun i ↦ c i + Fintype.card Vr)
    (f := fun t i j ↦ g t i j + 1)
  simpa [add_sub_cancel_right] using h.symm

/-- Optimality predicate for the Cloud-WAN-BA problem: `f` is Cloud-WAN-feasible and achieves
minimum `cloudWanTotalCost u` among all Cloud-WAN-feasible assignments. -/
@[expose]
def IsCloudWanOptimal {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    (u : Vd → ℝ) (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) : Prop :=
  IsCloudWanFeasible d c f ∧
    ∀ f', IsCloudWanFeasible d c f' → cloudWanTotalCost u f ≤ cloudWanTotalCost u f'

/-- Definitional unfolding of `IsCloudWanOptimal`. -/
lemma isCloudWanOptimal_def {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    (u : Vd → ℝ) (d : Fin p → Vr → ℤ) (c : Vd → ℤ) (f : Fin p → Vd → Vr → ℤ) :
    IsCloudWanOptimal u d c f =
      (IsCloudWanFeasible d c f ∧
        ∀ f', IsCloudWanFeasible d c f' → cloudWanTotalCost u f ≤ cloudWanTotalCost u f') := rfl

/-- Characterization of `IsCloudWanOptimal`. -/
@[simp, grind =]
theorem isCloudWanOptimal_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ} [NeZero p]
    {u : Vd → ℝ} {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ} :
    IsCloudWanOptimal u d c f ↔
      IsCloudWanFeasible d c f ∧
        ∀ f', IsCloudWanFeasible d c f' → cloudWanTotalCost u f ≤ cloudWanTotalCost u f' := .rfl

/-- Every Cloud-WAN-optimal assignment is Cloud-WAN-feasible. -/
theorem IsCloudWanOptimal.isCloudWanFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} [NeZero p] {u : Vd → ℝ} {d : Fin p → Vr → ℤ} {c : Vd → ℤ}
    {f : Fin p → Vd → Vr → ℤ} (hf : IsCloudWanOptimal u d c f) :
    IsCloudWanFeasible d c f := hf.1

/-- Total cost optimality bound extracted from `IsCloudWanOptimal`. -/
theorem IsCloudWanOptimal.totalCost_le {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} [NeZero p] {u : Vd → ℝ} {d : Fin p → Vr → ℤ} {c : Vd → ℤ}
    {f f' : Fin p → Vd → Vr → ℤ} (hf : IsCloudWanOptimal u d c f)
    (hf' : IsCloudWanFeasible d c f') :
    cloudWanTotalCost u f ≤ cloudWanTotalCost u f' := hf.2 f' hf'

/-- On finite PoP and client types, the set of nonnegative-integer Cloud-WAN-feasible assignments
is unconditionally finite. -/
theorem finite_setOf_isCloudWanNonnegFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} (d : Fin p → Vr → ℤ) (c : Vd → ℤ) :
    {f : Fin p → Vd → Vr → ℤ | IsCloudWanNonnegFeasible d c f}.Finite := by
  let S : Set (Fin p × Vd × Vr → ℤ) :=
    {g | ∀ k : Fin p × Vd × Vr, g k ∈ Set.Icc (0 : ℤ) (c k.2.1)}
  have hS_fin : S.Finite :=
    Set.Finite.pi' fun (k : Fin p × Vd × Vr) ↦ Set.finite_Icc (0 : ℤ) (c k.2.1)
  let uncurry : (Fin p × Vd × Vr → ℤ) → (Fin p → Vd → Vr → ℤ) :=
    fun g t i j ↦ g (t, i, j)
  refine (hS_fin.image uncurry).subset fun f hf ↦ ?_
  refine ⟨fun k ↦ f k.1 k.2.1 k.2.2, ?_, rfl⟩
  intro ⟨t, i, j⟩
  refine ⟨hf.nonneg t i j, ?_⟩
  have hle : f t i j ≤ ∑ j' : Vr, f t i j' :=
    Finset.single_le_sum (fun j' _ ↦ hf.nonneg t i j') (Finset.mem_univ j)
  exact hle.trans (hf.capacity_le t i)

/-- On finite PoP and client types, the set of Cloud-WAN-feasible assignments is unconditionally
finite. -/
theorem finite_setOf_isCloudWanFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} (d : Fin p → Vr → ℤ) (c : Vd → ℤ) :
    {f : Fin p → Vd → Vr → ℤ | IsCloudWanFeasible d c f}.Finite := by
  let shift : (Fin p → Vd → Vr → ℤ) → (Fin p → Vd → Vr → ℤ) :=
    fun g t i j ↦ g t i j + 1
  have hfin := finite_setOf_isCloudWanNonnegFeasible
    (fun t j ↦ d t j - Fintype.card Vd) (fun i ↦ c i - Fintype.card Vr)
  refine (hfin.image shift).subset fun f hf ↦ ?_
  refine ⟨fun t i j ↦ f t i j - 1,
    isCloudWanFeasible_iff_isCloudWanNonnegFeasible_sub_one.mp hf, ?_⟩
  ext t i j
  simp [shift]

/-- Unconditional finite attainment for Cloud-WAN-BA: whenever at least one feasible assignment
exists, an optimal assignment exists. -/
theorem exists_isCloudWanOptimal_of_feasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} [NeZero p] (u : Vd → ℝ) (d : Fin p → Vr → ℤ) (c : Vd → ℤ)
    (hfeas : ∃ f, IsCloudWanFeasible d c f) :
    ∃ f, IsCloudWanOptimal u d c f := by
  have hfin := finite_setOf_isCloudWanFeasible d c
  obtain ⟨f₀, hf₀⟩ := hfeas
  have hne : hfin.toFinset.Nonempty := ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  obtain ⟨f, hf_mem, hf_min⟩ := hfin.toFinset.exists_min_image (cloudWanTotalCost u) hne
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

/-- Aggregate demand-capacity bound: in any Cloud-WAN-feasible assignment, total client demand
in each slot `t` is at most total PoP egress capacity. -/
theorem sum_demand_le_sum_capacity_of_isCloudWanFeasible {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {p : ℕ} {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanFeasible d c f) (t : Fin p) :
    ∑ j : Vr, d t j ≤ ∑ i : Vd, c i := by
  calc
    ∑ j : Vr, d t j = ∑ j : Vr, ∑ i : Vd, f t i j :=
      Finset.sum_congr rfl fun j _ ↦ (hf.demand_eq t j).symm
    _ = ∑ i : Vd, ∑ j : Vr, f t i j := Finset.sum_comm
    _ ≤ ∑ i : Vd, c i := Finset.sum_le_sum fun i _ ↦ hf.capacity_le t i

/-- Aggregate positive-flow demand lower bound: in any Cloud-WAN-feasible assignment, total client
demand in each slot `t` is at least `|Vd| * |Vr|`. -/
theorem card_mul_card_le_sum_demand_of_isCloudWanFeasible {Vd Vr : Type*} [Fintype Vd]
    [Fintype Vr] {p : ℕ} {d : Fin p → Vr → ℤ} {c : Vd → ℤ} {f : Fin p → Vd → Vr → ℤ}
    (hf : IsCloudWanFeasible d c f) (t : Fin p) :
    (Fintype.card Vd : ℤ) * Fintype.card Vr ≤ ∑ j : Vr, d t j := by
  calc
    (Fintype.card Vd : ℤ) * Fintype.card Vr = ∑ j : Vr, ∑ i : Vd, (1 : ℤ) := by
      simp [mul_comm]
    _ ≤ ∑ j : Vr, ∑ i : Vd, f t i j :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hf.one_le t i j
    _ = ∑ j : Vr, d t j := Finset.sum_congr rfl fun j _ ↦ hf.demand_eq t j

private lemma exists_nonneg_le_sum_eq {Vd : Type*} (s : Finset Vd)
    (c' : Vd → ℤ) (hc' : ∀ i ∈ s, 0 ≤ c' i) {target : ℤ} (ht0 : 0 ≤ target)
    (htle : target ≤ ∑ i ∈ s, c' i) :
    ∃ a : Vd → ℤ, (∀ i, 0 ≤ a i) ∧ (∀ i ∈ s, a i ≤ c' i) ∧
      (∀ i ∉ s, a i = 0) ∧ ∑ i ∈ s, a i = target := by
  classical
  induction s using Finset.induction_on generalizing target with
  | empty =>
    have h0 : target = 0 := by simp at htle; omega
    exact ⟨0, fun _ ↦ le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ ↦ rfl,
      by simp [h0]⟩
  | @insert i₀ s hi₀ ih =>
    have hc0 : 0 ≤ c' i₀ := hc' i₀ (Finset.mem_insert_self i₀ s)
    rw [Finset.sum_insert hi₀] at htle
    let x₀ : ℤ := min target (c' i₀)
    have hx₀_nonneg : 0 ≤ x₀ := le_min ht0 hc0
    have hx₀_le_c : x₀ ≤ c' i₀ := min_le_right target (c' i₀)
    have hx₀_le_t : x₀ ≤ target := min_le_left target (c' i₀)
    have hrem_le : target - x₀ ≤ ∑ i ∈ s, c' i := by
      rcases le_total target (c' i₀) with htc | hct
      · rw [show x₀ = target from min_eq_left htc, sub_self]
        exact Finset.sum_nonneg fun i hi ↦ hc' i (Finset.mem_insert_of_mem hi)
      · rw [show x₀ = c' i₀ from min_eq_right hct]
        omega
    obtain ⟨a, ha0, hale, haout, hasum⟩ :=
      ih (fun i hi ↦ hc' i (Finset.mem_insert_of_mem hi)) (sub_nonneg.mpr hx₀_le_t) hrem_le
    refine ⟨fun i ↦ if i = i₀ then x₀ else a i,
      fun i ↦ by dsimp only; split_ifs; exacts [hx₀_nonneg, ha0 i],
      fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hx₀_le_c]
      · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ his)
        simp [hne, hale i his]
    · have hne : i ≠ i₀ := fun h ↦ hi (h ▸ Finset.mem_insert_self i₀ s)
      simp [hne, haout i (fun h ↦ hi (Finset.mem_insert_of_mem h))]
    · rw [Finset.sum_insert hi₀]
      simp only [↓reduceIte]
      have hsub : ∑ i ∈ s, (if i = i₀ then x₀ else a i) = ∑ i ∈ s, a i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi₀ (h ▸ hi)).elim
      rw [hsub, hasum]
      omega

private lemma exists_nonneg_matrix_of_sum_le {Vd Vr : Type*} [Fintype Vd]
    (tSet : Finset Vr) (d' : Vr → ℤ) (c' : Vd → ℤ)
    (hd' : ∀ j ∈ tSet, 0 ≤ d' j) (hc' : ∀ i, 0 ≤ c' i)
    (hle : ∑ j ∈ tSet, d' j ≤ ∑ i : Vd, c' i) :
    ∃ g : Vd → Vr → ℤ, (∀ i j, 0 ≤ g i j) ∧ (∀ j ∈ tSet, ∑ i : Vd, g i j = d' j) ∧
      (∀ j ∉ tSet, ∀ i, g i j = 0) ∧ (∀ i : Vd, ∑ j ∈ tSet, g i j ≤ c' i) := by
  classical
  induction tSet using Finset.induction_on generalizing c' with
  | empty =>
    exact ⟨0, fun _ _ ↦ le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ _ _ ↦ rfl, fun i ↦ by simp [hc' i]⟩
  | @insert j₀ s hj₀ ih =>
    have hd0 : 0 ≤ d' j₀ := hd' j₀ (Finset.mem_insert_self j₀ s)
    have hs_nonneg : 0 ≤ ∑ j ∈ s, d' j :=
      Finset.sum_nonneg fun j hj ↦ hd' j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hj₀] at hle
    have hd0_le : d' j₀ ≤ ∑ i ∈ Finset.univ, c' i := by
      simpa using (le_add_of_nonneg_right hs_nonneg).trans hle
    obtain ⟨a, ha0, hale, _, hasum⟩ :=
      exists_nonneg_le_sum_eq Finset.univ c' (fun i _ ↦ hc' i) hd0 hd0_le
    let c'' : Vd → ℤ := fun i ↦ c' i - a i
    have hc'' : ∀ i, 0 ≤ c'' i := fun i ↦ sub_nonneg.mpr (hale i (Finset.mem_univ i))
    have hrem : ∑ j ∈ s, d' j ≤ ∑ i : Vd, c'' i := by
      have hsum_c'' : ∑ i : Vd, c'' i = (∑ i : Vd, c' i) - ∑ i : Vd, a i := by
        simp [c'', Finset.sum_sub_distrib]
      have hasum' : ∑ i : Vd, a i = d' j₀ := by simpa using hasum
      omega
    obtain ⟨g, hg0, hgsum, hgout, hgcap⟩ :=
      ih c'' (fun j hj ↦ hd' j (Finset.mem_insert_of_mem hj)) hc'' hrem
    refine ⟨fun i j ↦ if j = j₀ then a i else g i j, fun i j ↦ by
      dsimp only; split_ifs; exacts [ha0 i, hg0 i j], fun j hj ↦ ?_, fun j hj i ↦ ?_, fun i ↦ ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa using hasum
      · have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjs)
        simpa [hne] using hgsum j hjs
    · have hne : j ≠ j₀ := fun h ↦ hj (h ▸ Finset.mem_insert_self j₀ s)
      simp [hne, hgout j (fun h ↦ hj (Finset.mem_insert_of_mem h)) i]
    · rw [Finset.sum_insert hj₀]
      simp only [↓reduceIte]
      have hsub : ∑ j ∈ s, (if j = j₀ then a i else g i j) = ∑ j ∈ s, g i j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj₀ (h ▸ hj)).elim
      rw [hsub]
      have hi := hgcap i
      dsimp [c''] at hi
      omega

/-- Exact necessary and sufficient feasibility condition for Cloud-WAN-BA across arbitrary finite
PoP and client types: a positive-integer feasible traffic assignment exists if and only if each
client's demand in every slot is at least `|Vd|`, each PoP's capacity is at least `|Vr|` whenever
there is at least one slot, and total demand in every slot does not exceed total PoP capacity. -/
theorem exists_isCloudWanFeasible_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] {p : ℕ}
    (d : Fin p → Vr → ℤ) (c : Vd → ℤ) :
    (∃ f, IsCloudWanFeasible d c f) ↔
      (∀ t j, (Fintype.card Vd : ℤ) ≤ d t j) ∧
        (∀ (_ : Fin p) (i : Vd), (Fintype.card Vr : ℤ) ≤ c i) ∧
        (∀ t, ∑ j : Vr, d t j ≤ ∑ i : Vd, c i) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun t j ↦ ?_, fun t i ↦ ?_,
      fun t ↦ sum_demand_le_sum_capacity_of_isCloudWanFeasible hf t⟩
    · calc
        (Fintype.card Vd : ℤ) = ∑ _ : Vd, (1 : ℤ) := by simp
        _ ≤ ∑ i : Vd, f t i j := Finset.sum_le_sum fun i _ ↦ hf.one_le t i j
        _ = d t j := hf.demand_eq t j
    · calc
        (Fintype.card Vr : ℤ) = ∑ _ : Vr, (1 : ℤ) := by simp
        _ ≤ ∑ j : Vr, f t i j := Finset.sum_le_sum fun j _ ↦ hf.one_le t i j
        _ ≤ c i := hf.capacity_le t i
  · rintro ⟨hd_lb, hc_lb, hsum⟩
    classical
    by_cases hVd : Nonempty Vd
    · have hex (t : Fin p) : ∃ g : Vd → Vr → ℤ,
          (∀ i j, 0 ≤ g i j) ∧ (∀ j, ∑ i : Vd, g i j = d t j - Fintype.card Vd) ∧
            (∀ i, ∑ j : Vr, g i j ≤ c i - Fintype.card Vr) := by
        have hsum_shift : ∑ j ∈ (Finset.univ : Finset Vr), (d t j - Fintype.card Vd) ≤
            ∑ i : Vd, (c i - Fintype.card Vr) := by
          have h1 : ∑ j : Vr, (d t j - Fintype.card Vd) =
              (∑ j : Vr, d t j) - (Fintype.card Vr : ℤ) * Fintype.card Vd := by
            simp [Finset.sum_sub_distrib]
          have h2 : ∑ i : Vd, (c i - Fintype.card Vr) =
              (∑ i : Vd, c i) - (Fintype.card Vd : ℤ) * Fintype.card Vr := by
            simp [Finset.sum_sub_distrib]
          simpa [h1, h2, mul_comm] using
            sub_le_sub_right (hsum t) ((Fintype.card Vd : ℤ) * Fintype.card Vr)
        obtain ⟨g, hg0, hgsum, _, hgcap⟩ :=
          exists_nonneg_matrix_of_sum_le Finset.univ (fun j ↦ d t j - Fintype.card Vd)
            (fun i ↦ c i - Fintype.card Vr) (fun j _ ↦ sub_nonneg.mpr (hd_lb t j))
            (fun i ↦ sub_nonneg.mpr (hc_lb t i)) hsum_shift
        exact ⟨g, hg0, fun j ↦ hgsum j (Finset.mem_univ j), hgcap⟩
      choose g hg0 hgsum hgcap using hex
      refine ⟨fun t i j ↦ g t i j + 1, fun t j ↦ ?_, fun t i ↦ ?_, fun t i j ↦ ?_⟩
      · simp [Finset.sum_add_distrib, hgsum t j]
      · have hcap := hgcap t i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]
        omega
      · dsimp only
        have := hg0 t i j
        omega
    · have hempty : IsEmpty Vd := not_nonempty_iff.mp hVd
      refine ⟨fun _ i ↦ IsEmpty.elim hempty i, fun t j ↦ ?_, fun _ i ↦ IsEmpty.elim hempty i,
        fun _ i ↦ IsEmpty.elim hempty i⟩
      have hd0 : ∀ j : Vr, 0 ≤ d t j := fun j ↦ by
        simpa [Fintype.card_eq_zero] using hd_lb t j
      have hsum0 : ∑ j : Vr, d t j = 0 := by
        have hle0 : ∑ j : Vr, d t j ≤ 0 := by simpa using hsum t
        have hge0 : 0 ≤ ∑ j : Vr, d t j := Finset.sum_nonneg fun j _ ↦ hd0 j
        omega
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd0 j).mp hsum0
      simpa using (hall0 j (Finset.mem_univ j)).symm

end CloudWanModel

/-! ### 2. Total Unimodularity and Integrality of Basic Solutions -/

section BasicSolutions

/-- Explicit `{0, 1, -1}` square-submatrix determinant characterization of total unimodularity
for integer matrices. -/
theorem isTotallyUnimodular_int_iff_det_submatrix {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
        (A.submatrix r c).det = 0 ∨ (A.submatrix r c).det = 1 ∨ (A.submatrix r c).det = -1 := by
  rw [Matrix.isTotallyUnimodular_iff]
  refine forall₃_congr fun k r c ↦ ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases s <;> simp [← hs]
  · rcases h with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩

/-- A vector `x : n → ℝ` is a basic solution of the linear system `A *ᵥ x = b` when `A *ᵥ x = b`
and the columns of `A` indexed by the support `{j : n // x j ≠ 0}` are linearly independent over
`ℝ`. -/
@[expose]
def IsBasicSolution {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.1)

/-- Definitional unfolding of `IsBasicSolution`. -/
lemma isBasicSolution_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsBasicSolution A b x =
      (A *ᵥ x = b ∧ LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.1)) :=
  rfl

/-- Characterization of `IsBasicSolution`. -/
@[simp, grind =]
theorem isBasicSolution_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} :
    IsBasicSolution A b x ↔
      A *ᵥ x = b ∧ LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.1) :=
  .rfl

/-- Linear system equation extracted from `IsBasicSolution`. -/
theorem IsBasicSolution.mulVec_eq {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (hx : IsBasicSolution A b x) :
    A *ᵥ x = b := hx.1

/-- Linear independence of support columns extracted from `IsBasicSolution`. -/
theorem IsBasicSolution.linearIndependent {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {x : n → ℝ} (hx : IsBasicSolution A b x) :
    LinearIndependent ℝ (fun j : {j : n // x j ≠ 0} ↦ fun i : m ↦ A i j.1) := hx.2

/-- Square-basis basic solution of `A *ᵥ x = b`: `A *ᵥ x = b` and there exists a subset `B : Set n`
indexed by an equivalence `e : m ≃ B` such that the square submatrix on columns `B` has unit
determinant and every variable outside `B` vanishes. -/
@[expose]
def IsBasisBasicSolution {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧
    ∃ (B : Set n) (e : m ≃ B), IsUnit (A.submatrix id (Subtype.val ∘ e)).det ∧
      ∀ j : n, j ∉ B → x j = 0

/-- Definitional unfolding of `IsBasisBasicSolution`. -/
lemma isBasisBasicSolution_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsBasisBasicSolution A b x =
      (A *ᵥ x = b ∧
        ∃ (B : Set n) (e : m ≃ B), IsUnit (A.submatrix id (Subtype.val ∘ e)).det ∧
          ∀ j : n, j ∉ B → x j = 0) := rfl

/-- Characterization of `IsBasisBasicSolution`. -/
@[simp, grind =]
theorem isBasisBasicSolution_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsBasisBasicSolution A b x ↔
      A *ᵥ x = b ∧
        ∃ (B : Set n) (e : m ≃ B), IsUnit (A.submatrix id (Subtype.val ∘ e)).det ∧
          ∀ j : n, j ∉ B → x j = 0 := .rfl

/-- Linear system equation extracted from `IsBasisBasicSolution`. -/
theorem IsBasisBasicSolution.mulVec_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} (hx : IsBasisBasicSolution A b x) :
    A *ᵥ x = b := hx.1

/-- Every square-basis basic solution is a basic solution in the support-column sense. -/
theorem IsBasisBasicSolution.isBasicSolution {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} (hx : IsBasisBasicSolution A b x) :
    IsBasicSolution A b x := by
  classical
  obtain ⟨hAx, B, e, hdet, hzero⟩ := hx
  refine ⟨hAx, ?_⟩
  let M : Matrix m m ℝ := A.submatrix id (Subtype.val ∘ e)
  have hM_li : LinearIndependent ℝ (fun k : m ↦ fun i : m ↦ M i k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hMc : M *ᵥ c = 0 := by
      ext i
      have hci := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hci
    have hc0 : c = 0 := by
      calc
        c = (1 : Matrix m m ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (M⁻¹ * M) *ᵥ c := by rw [Matrix.nonsing_inv_mul M hdet]
        _ = M⁻¹ *ᵥ (M *ᵥ c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
        _ = M⁻¹ *ᵥ 0 := by rw [hMc]
        _ = 0 := Matrix.mulVec_zero M⁻¹
    exact congrFun hc0 k
  have hB_li : LinearIndependent ℝ (fun j : B ↦ fun i : m ↦ A i j.1) := by
    have hcomp : (fun j : B ↦ fun i : m ↦ A i j.1) =
        (fun k : m ↦ fun i : m ↦ M i k) ∘ e.symm := by
      ext j i
      simp [M]
    rw [hcomp]
    exact hM_li.comp e.symm e.symm.injective
  let ι : {j : n // x j ≠ 0} → B := fun j ↦
    ⟨j.1, by by_contra hnot; exact j.2 (hzero j.1 hnot)⟩
  have hι_inj : Function.Injective ι := fun j₁ j₂ hj ↦
    Subtype.ext (congrArg (Subtype.val : B → n) hj)
  exact hB_li.comp ι hι_inj

/-- **Integrality of basic solutions for totally unimodular linear systems.** If
`A : Matrix m n ℤ` is totally unimodular and `b : m → ℤ` is an integer vector, then every basic
solution `x : n → ℝ` of `(A.map Int.cast) *ᵥ x = b` lies in `intPoints n`. -/
theorem mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular)
    {b : m → ℤ} {x : n → ℝ}
    (hx : IsBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x) :
    x ∈ intPoints n := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  let S := {j : n // x j ≠ 0}
  let M : Matrix m S ℤ := A.submatrix id Subtype.val
  let M_R : Matrix m S ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMx : M_R *ᵥ (x ∘ Subtype.val) = b_ℝ := by
    ext i
    have hAi := congrFun hx.mulVec_eq i
    calc
      (M_R *ᵥ (x ∘ Subtype.val)) i
          = ∑ s : S, A_ℝ i s.1 * x s.1 := by simp [M_R, M, A_ℝ, Matrix.mulVec, dotProduct]
      _ = ∑ j : n, (if x j ≠ 0 then A_ℝ i j * x j else 0) := by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype (Finset.univ.filter fun j : n ↦ x j ≠ 0)
            (fun _ ↦ by simp) (fun j ↦ A_ℝ i j * x j)).symm
      _ = ∑ j : n, A_ℝ i j * x j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : x j ≠ 0
          · simp [hj]
          · have hj0 : x j = 0 := not_not.mp hj
            simp [hj0]
      _ = b_ℝ i := hAi
  have hinj_mulVec : Function.Injective M_R.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hli := hx.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    ext s
    refine hli v ?_ s
    ext i
    have hvi := congrFun hv i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M_R, M, Matrix.map_apply,
      Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hvi
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, A_ℝ] using hvi
  have hspan : Submodule.span ℝ (Set.range (fun i : m ↦ M_R i)) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : S → ℝ := fun s ↦ φ (Pi.single s 1)
    have hdot (u : S → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hMw : M_R.mulVecLin w = M_R.mulVecLin 0 := by
      rw [map_zero]
      ext i
      change M_R i ⬝ᵥ w = 0
      rw [hdot (M_R i)]
      have hmem : M_R i ∈ Submodule.span ℝ (Set.range (fun i : m ↦ M_R i)) :=
        Submodule.subset_span ⟨i, rfl⟩
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
    have hw_zero : w = 0 := hinj_mulVec hMw
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ (fun i : m ↦ M_R i)
  rw [hspan] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (S → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card S = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ S), Module.finrank_eq_card_basis b_κ]
  let e : S ≃ κ := Fintype.equivOfCardEq hcard
  let b_S : Module.Basis S ℝ (S → ℝ) := b_κ.reindex e.symm
  let r : S → m := fun s ↦ a (e s)
  have hb_S_apply (s : S) : b_S s = M_R (r s) := by
    simp [b_S, b_κ, r]
  let B : Matrix S S ℤ := A.submatrix r Subtype.val
  let B_ℝ : Matrix S S ℝ := B.map (Int.cast : ℤ → ℝ)
  let C : Matrix S S ℝ := Matrix.of fun s₁ s₂ ↦ b_S.repr (Pi.single s₁ 1) s₂
  have hCB : C * B_ℝ = 1 := by
    refine Matrix.ext fun s₁ s₂ ↦ ?_
    have hsum := congrFun (b_S.sum_repr (Pi.single s₁ 1)) s₂
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_S_apply, M_R, M,
      Matrix.map_apply, Matrix.submatrix_apply, id_eq, Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, B_ℝ, B, Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply,
      eq_comm] using hsum
  have hdet_ne : B.det ≠ 0 := by
    intro hdet0
    have hdet_real : B_ℝ.det = (B.det : ℝ) := by
      simpa [B_ℝ] using ((Int.castRingHom ℝ).map_det B).symm
    have h1 : (1 : ℝ) = C.det * B_ℝ.det := by
      rw [← Matrix.det_one (n := S), ← hCB, Matrix.det_mul]
    rw [hdet_real, hdet0, Int.cast_zero, mul_zero] at h1
    exact one_ne_zero h1
  have hB_tu : B.IsTotallyUnimodular := hA.submatrix r Subtype.val
  obtain ⟨sg, hsg⟩ := (Matrix.isTotallyUnimodular_iff_fintype B).mp hB_tu S id id
  rw [Matrix.submatrix_id_id] at hsg
  have hdet_sq : B.det * B.det = 1 := by
    rw [← hsg]
    cases sg with
    | zero => exact False.elim (hdet_ne hsg.symm)
    | pos => rfl
    | neg => rfl
  let z : S → ℤ := B.det • (B.adjugate *ᵥ fun s ↦ b (r s))
  have hBz : B *ᵥ z = fun s ↦ b (r s) := by
    simp only [z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hdet_sq, one_smul]
  have hB_eq : B_ℝ *ᵥ (fun s ↦ (z s : ℝ)) = B_ℝ *ᵥ (x ∘ Subtype.val) := by
    ext s
    have hs := congrFun hBz s
    have hMxs := congrFun hMx (r s)
    calc
      (B_ℝ *ᵥ fun s' ↦ (z s' : ℝ)) s = ((B *ᵥ z) s : ℝ) := by
        simp [B_ℝ, Matrix.mulVec, dotProduct]
      _ = b_ℝ (r s) := by rw [hs]
      _ = (M_R *ᵥ (x ∘ Subtype.val)) (r s) := hMxs.symm
      _ = (B_ℝ *ᵥ (x ∘ Subtype.val)) s := by
        simp [B_ℝ, B, M_R, M, Matrix.mulVec, dotProduct]
  have hx_S : (x ∘ Subtype.val) = fun s ↦ (z s : ℝ) := by
    calc
      (x ∘ Subtype.val) = (1 : Matrix S S ℝ) *ᵥ (x ∘ Subtype.val) :=
        (Matrix.one_mulVec _).symm
      _ = (C * B_ℝ) *ᵥ (x ∘ Subtype.val) := by rw [hCB]
      _ = C *ᵥ (B_ℝ *ᵥ (x ∘ Subtype.val)) := (Matrix.mulVec_mulVec _ C B_ℝ).symm
      _ = C *ᵥ (B_ℝ *ᵥ fun s ↦ (z s : ℝ)) := by rw [hB_eq]
      _ = (C * B_ℝ) *ᵥ fun s ↦ (z s : ℝ) := Matrix.mulVec_mulVec _ C B_ℝ
      _ = (1 : Matrix S S ℝ) *ᵥ fun s ↦ (z s : ℝ) := by rw [hCB]
      _ = fun s ↦ (z s : ℝ) := Matrix.one_mulVec _
  rw [mem_intPoints_iff]
  intro j
  by_cases hj : x j = 0
  · exact ⟨0, by simp [hj]⟩
  · refine ⟨z ⟨j, hj⟩, ?_⟩
    exact (congrFun hx_S ⟨j, hj⟩).symm

/-- Componentwise integrality corollary for basic solutions of totally unimodular systems. -/
theorem exists_intCast_of_isBasicSolution_of_isTotallyUnimodular
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular)
    {b : m → ℤ} {x : n → ℝ}
    (hx : IsBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x) :
    ∀ j : n, ∃ z : ℤ, x j = (z : ℝ) := by
  intro j
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp
    (mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular hA hx) j
  exact ⟨z, hz.symm⟩

/-- Every square-basis basic solution of `(A.map Int.cast) *ᵥ x = b` for a totally unimodular
integer matrix `A` and integer vector `b` lies in `intPoints n`. -/
theorem mem_intPoints_of_isBasisBasicSolution_of_isTotallyUnimodular
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {b : m → ℤ} {x : n → ℝ}
    (hx : IsBasisBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x) :
    x ∈ intPoints n :=
  mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular hA hx.isBasicSolution

/-- Sharpness counterexample on `Fin 2`: the non-totally-unimodular matrix `2 • 1` has
determinant `4`, and `x = (1 / 2, 1 / 2)` is a basic solution of `(2 • 1) *ᵥ x = (1, 1)` that is
not an integer point. -/
theorem not_mem_intPoints_basicSolution_two_smul_id :
    let A : Matrix (Fin 2) (Fin 2) ℤ := (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
    let b : Fin 2 → ℤ := fun _ ↦ 1
    let x : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    A.det = 4 ∧ ¬ A.IsTotallyUnimodular ∧
      IsBasisBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x ∧
      IsBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x ∧
      x ∉ intPoints (Fin 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
  let b : Fin 2 → ℤ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hdet : A.det = 4 := by decide
  have hnotTU : ¬ A.IsTotallyUnimodular := by
    intro htu
    have h4 := (isTotallyUnimodular_int_iff_det_submatrix A).mp htu 2 id id
    rw [Matrix.submatrix_id_id, hdet] at h4
    omega
  have hbasis : IsBasisBasicSolution (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x := by
    refine ⟨?_, Set.univ, (Equiv.Set.univ (Fin 2)).symm, ?_, fun j hj ↦ ?_⟩
    · ext i
      fin_cases i <;>
        simp only [A, b, x, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue] <;>
        norm_num
    · have hsub : ((A.map (Int.cast : ℤ → ℝ)).submatrix id
          (Subtype.val ∘ (Equiv.Set.univ (Fin 2)).symm)) =
          (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [A, Matrix.submatrix_apply, id_eq, Function.comp_apply,
            Equiv.Set.univ_symm_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul] <;>
          norm_num
      rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      norm_num
    · exact False.elim (hj (Set.mem_univ j))
  exact ⟨hdet, hnotTU, hbasis, hbasis.isBasicSolution, half_notMem_intPoints_fin_two⟩

end BasicSolutions

/-! ### 3. Total Unimodularity of Cloud-WAN-BA Constraint Matrices -/

section CloudWanUnimodularity

/-- Constraint matrix of the single-slot Cloud-WAN-BA demand and capacity system over PoPs `Vd` and
clients `Vr`: rows `Sum.inl j` encode client demand equalities and rows `Sum.inr i` encode PoP
egress capacity inequalities. -/
@[expose]
def cloudWanConstraintMatrix {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    Matrix (Vr ⊕ Vd) (Vd × Vr) ℤ :=
  Matrix.of fun r e ↦
    match r with
    | Sum.inl j => if e.2 = j then 1 else 0
    | Sum.inr i => if e.1 = i then 1 else 0

/-- Definitional unfolding of `cloudWanConstraintMatrix`. -/
lemma cloudWanConstraintMatrix_def {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    (cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)) =
      Matrix.of fun r e ↦
        match r with
        | Sum.inl j => if e.2 = j then 1 else 0
        | Sum.inr i => if e.1 = i then 1 else 0 := rfl

/-- Entrywise evaluation of `cloudWanConstraintMatrix` on demand rows `Sum.inl j`. -/
@[simp, grind =]
theorem cloudWanConstraintMatrix_apply_inl {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (j : Vr) (e : Vd × Vr) :
    cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) e =
      if e.2 = j then 1 else 0 := rfl

/-- Entrywise evaluation of `cloudWanConstraintMatrix` on capacity rows `Sum.inr i`. -/
@[simp, grind =]
theorem cloudWanConstraintMatrix_apply_inr {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (i : Vd) (e : Vd × Vr) :
    cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) e =
      if e.1 = i then 1 else 0 := rfl

/-- Standard-form Cloud-WAN-BA constraint matrix appending one `+1` slack column per PoP `i : Vd`
to turn the capacity inequalities into equations. -/
@[expose]
def cloudWanSlackMatrix {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    Matrix (Vr ⊕ Vd) ((Vd × Vr) ⊕ Vd) ℤ :=
  Matrix.of fun r k ↦
    match k with
    | Sum.inl e => cloudWanConstraintMatrix r e
    | Sum.inr i₀ =>
      match r with
      | Sum.inl _ => 0
      | Sum.inr i => if i = i₀ then 1 else 0

/-- Definitional unfolding of `cloudWanSlackMatrix`. -/
lemma cloudWanSlackMatrix_def {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    (cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)) =
      Matrix.of fun r k ↦
        match k with
        | Sum.inl e => cloudWanConstraintMatrix r e
        | Sum.inr i₀ =>
          match r with
          | Sum.inl _ => 0
          | Sum.inr i => if i = i₀ then 1 else 0 := rfl

/-- Entrywise evaluation of `cloudWanSlackMatrix` on `(Sum.inl j, Sum.inl e)`. -/
@[simp, grind =]
theorem cloudWanSlackMatrix_apply_inl_inl {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (j : Vr) (e : Vd × Vr) :
    cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) (Sum.inl e) =
      if e.2 = j then 1 else 0 := rfl

/-- Entrywise evaluation of `cloudWanSlackMatrix` on `(Sum.inr i, Sum.inl e)`. -/
@[simp, grind =]
theorem cloudWanSlackMatrix_apply_inr_inl {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (i : Vd) (e : Vd × Vr) :
    cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (Sum.inl e) =
      if e.1 = i then 1 else 0 := rfl

/-- Entrywise evaluation of `cloudWanSlackMatrix` on `(Sum.inl j, Sum.inr i₀)`. -/
@[simp, grind =]
theorem cloudWanSlackMatrix_apply_inl_inr {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (j : Vr) (i₀ : Vd) :
    cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) (Sum.inr i₀) = 0 := rfl

/-- Entrywise evaluation of `cloudWanSlackMatrix` on `(Sum.inr i, Sum.inr i₀)`. -/
@[simp, grind =]
theorem cloudWanSlackMatrix_apply_inr_inr {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr]
    (i i₀ : Vd) :
    cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (Sum.inr i₀) =
      if i = i₀ then 1 else 0 := rfl

/-- Restricting `cloudWanSlackMatrix` to traffic-edge columns `Sum.inl` recovers
`cloudWanConstraintMatrix`. -/
@[simp]
theorem cloudWanSlackMatrix_submatrix_inl {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    (cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).submatrix id Sum.inl =
      cloudWanConstraintMatrix := by
  ext r e
  rfl

/-- Evaluates `(cloudWanConstraintMatrix.map Int.cast) *ᵥ x` at client demand row `Sum.inl j`. -/
theorem cloudWanConstraintMatrix_map_mulVec_inl {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    [DecidableEq Vd] [DecidableEq Vr] (x : Vd × Vr → ℝ) (j : Vr) :
    ((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ) *ᵥ x)
      (Sum.inl j) = ∑ i : Vd, x (i, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  calc
    ∑ i : Vd, ∑ j' : Vr,
        ((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) (i, j') : ℤ) : ℝ) *
          x (i, j')
      = ∑ i : Vd, ∑ j' : Vr, (if j' = j then x (i, j') else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [cloudWanConstraintMatrix_apply_inl]
        split_ifs <;> simp
    _ = ∑ i : Vd, x (i, j) := by simp

/-- Evaluates `(cloudWanConstraintMatrix.map Int.cast) *ᵥ x` at PoP capacity row `Sum.inr i`. -/
theorem cloudWanConstraintMatrix_map_mulVec_inr {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    [DecidableEq Vd] [DecidableEq Vr] (x : Vd × Vr → ℝ) (i : Vd) :
    ((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ) *ᵥ x)
      (Sum.inr i) = ∑ j : Vr, x (i, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  calc
    ∑ i' : Vd, ∑ j : Vr,
        ((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (i', j) : ℤ) : ℝ) *
          x (i', j)
      = ∑ i' : Vd, ∑ j : Vr, (if i' = i then x (i', j) else 0) := by
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [cloudWanConstraintMatrix_apply_inr]
        split_ifs <;> simp
    _ = ∑ i' : Vd, (if i' = i then ∑ j : Vr, x (i', j) else 0) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ j : Vr, x (i, j) := by simp

/-- Equivalence between the slack linear system
`(cloudWanSlackMatrix.map Int.cast) *ᵥ y = Sum.elim d c` and explicit client-demand and
PoP-capacity equations with slack variables. -/
theorem cloudWanSlackMatrix_map_mulVec_eq_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    [DecidableEq Vd] [DecidableEq Vr] (y : (Vd × Vr) ⊕ Vd → ℝ) (d : Vr → ℝ) (c : Vd → ℝ) :
    ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ) *ᵥ y =
        Sum.elim d c) ↔
      (∀ j : Vr, ∑ i : Vd, y (Sum.inl (i, j)) = d j) ∧
        (∀ i : Vd, (∑ j : Vr, y (Sum.inl (i, j))) + y (Sum.inr i) = c i) := by
  have heval_inl (j : Vr) :
      ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inl j) =
        ∑ i : Vd, y (Sum.inl (i, j)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.map_apply]
    have hleft :
        ∑ e : Vd × Vr,
          ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) (Sum.inl e) : ℤ) : ℝ) *
            y (Sum.inl e) = ∑ i : Vd, y (Sum.inl (i, j)) := by
      simpa [Matrix.mulVec, dotProduct] using
        cloudWanConstraintMatrix_map_mulVec_inl (fun e ↦ y (Sum.inl e)) j
    have hright :
        ∑ i₀ : Vd,
          ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inl j) (Sum.inr i₀) : ℤ) : ℝ) *
            y (Sum.inr i₀) = 0 := by
      simp
    rw [hleft, hright, add_zero]
  have heval_inr (i : Vd) :
      ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ) *ᵥ y) (Sum.inr i) =
        (∑ j : Vr, y (Sum.inl (i, j))) + y (Sum.inr i) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.map_apply]
    have hleft :
        ∑ e : Vd × Vr,
          ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (Sum.inl e) : ℤ) : ℝ) *
            y (Sum.inl e) = ∑ j : Vr, y (Sum.inl (i, j)) := by
      simpa [Matrix.mulVec, dotProduct] using
        cloudWanConstraintMatrix_map_mulVec_inr (fun e ↦ y (Sum.inl e)) i
    have hright :
        ∑ i₀ : Vd,
          ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (Sum.inr i₀) : ℤ) : ℝ) *
            y (Sum.inr i₀) = y (Sum.inr i) := by
      calc
        ∑ i₀ : Vd,
            ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr) (Sum.inr i) (Sum.inr i₀) : ℤ) : ℝ) *
              y (Sum.inr i₀)
          = ∑ i₀ : Vd, (if i = i₀ then y (Sum.inr i₀) else 0) := by
            refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
            simp only [cloudWanSlackMatrix_apply_inr_inr]
            split_ifs <;> simp
        _ = y (Sum.inr i) := by simp
    rw [hleft, hright]
  rw [funext_iff, Sum.forall]
  simp only [heval_inl, heval_inr, Sum.elim_inl, Sum.elim_inr]

/-- Total unimodularity of the standard-form Cloud-WAN-BA slack constraint matrix
`cloudWanSlackMatrix`, proved directly by the Heller–Tompkins row-bipartition criterion on
`Set.range Sum.inl` (client rows vs. PoP rows). -/
theorem isTotallyUnimodular_cloudWanSlackMatrix {Vd Vr : Type*}
    [DecidableEq Vd] [DecidableEq Vr] :
    (cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).IsTotallyUnimodular := by
  have hmem_inl {r : Vr ⊕ Vd} {i₀ : Vd} {j₀ : Vr}
      (hr : cloudWanSlackMatrix r (Sum.inl (i₀, j₀)) ≠ 0) :
      r = Sum.inl j₀ ∨ r = Sum.inr i₀ := by
    rcases r with j | i
    · simp only [cloudWanSlackMatrix_apply_inl_inl, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hr
      exact .inl (by subst hr; rfl)
    · simp only [cloudWanSlackMatrix_apply_inr_inl, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hr
      exact .inr (by subst hr; rfl)
  have heq_inr {r : Vr ⊕ Vd} {i₀ : Vd}
      (hr : cloudWanSlackMatrix r (Sum.inr i₀) ≠ 0) : r = Sum.inr i₀ := by
    rcases r with j | i
    · simp at hr
    · simp only [cloudWanSlackMatrix_apply_inr_inr, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hr
      subst hr
      rfl
  refine Matrix.isTotallyUnimodular_of_row_bipartition
    (S := Set.range (Sum.inl : Vr → Vr ⊕ Vd)) ?_ ?_ ?_ ?_
  · intro r k
    rcases r with j | i <;> rcases k with ⟨i', j'⟩ | i₀
    · simp only [cloudWanSlackMatrix_apply_inl_inl]
      split_ifs <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
    · exact ⟨0, rfl⟩
    · simp only [cloudWanSlackMatrix_apply_inr_inl]
      split_ifs <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
    · simp only [cloudWanSlackMatrix_apply_inr_inr]
      split_ifs <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  · intro k r₁ r₂ r₃ h1 h2 h3
    rcases k with ⟨i₀, j₀⟩ | i₀
    · rcases hmem_inl h1 with rfl | rfl <;> rcases hmem_inl h2 with h₂ | h₂ <;>
        rcases hmem_inl h3 with h₃ | h₃ <;> simp_all
    · rw [heq_inr h1, heq_inr h2]
      exact .inl rfl
  · intro k r₁ r₂ hne h1 heq
    have h2 : cloudWanSlackMatrix r₂ k ≠ 0 := heq ▸ h1
    rcases k with ⟨i₀, j₀⟩ | i₀
    · rcases hmem_inl h1 with rfl | rfl <;> rcases hmem_inl h2 with h₂ | h₂
      · exact False.elim (hne h₂.symm)
      · rw [h₂]; simp
      · rw [h₂]; simp
      · exact False.elim (hne h₂.symm)
    · exact False.elim (hne ((heq_inr h1).trans (heq_inr h2).symm))
  · intro k r₁ r₂ _ _ hopp
    have hnonneg (r : Vr ⊕ Vd) (k' : (Vd × Vr) ⊕ Vd) : 0 ≤ cloudWanSlackMatrix r k' := by
      rcases r with j | i <;> rcases k' with e | i₀
      · simp only [cloudWanSlackMatrix_apply_inl_inl]; split_ifs <;> decide
      · simp
      · simp only [cloudWanSlackMatrix_apply_inr_inl]; split_ifs <;> decide
      · simp only [cloudWanSlackMatrix_apply_inr_inr]; split_ifs <;> decide
    have h1_pos := hnonneg r₁ k
    have h2_pos := hnonneg r₂ k
    omega

/-- Total unimodularity of the Cloud-WAN-BA demand-capacity constraint matrix
`cloudWanConstraintMatrix`. -/
theorem isTotallyUnimodular_cloudWanConstraintMatrix {Vd Vr : Type*}
    [DecidableEq Vd] [DecidableEq Vr] :
    (cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)).IsTotallyUnimodular := by
  rw [← cloudWanSlackMatrix_submatrix_inl]
  exact isTotallyUnimodular_cloudWanSlackMatrix.submatrix id Sum.inl

/-- Integrality of basic solutions for the Cloud-WAN-BA slack constraint system: for any integer
demands `d : Vr → ℤ` and integer capacities `c : Vd → ℤ`, every basic solution of the slack system
is integer-valued in both edge-flow variables and PoP capacity slacks. -/
theorem cloudWanSlackSystem_basicSolution_mem_intPoints {Vd Vr : Type*}
    [Fintype Vd] [Fintype Vr] [DecidableEq Vd] [DecidableEq Vr]
    (d : Vr → ℤ) (c : Vd → ℤ) {y : (Vd × Vr) ⊕ Vd → ℝ}
    (hy : IsBasicSolution
      ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ))
      (Sum.elim (fun j ↦ (d j : ℝ)) (fun i ↦ (c i : ℝ))) y) :
    y ∈ intPoints ((Vd × Vr) ⊕ Vd) := by
  have hrhs : Sum.elim (fun j ↦ (d j : ℝ)) (fun i ↦ (c i : ℝ)) =
      fun r ↦ ((Sum.elim d c r : ℤ) : ℝ) := by
    ext r
    cases r <;> rfl
  rw [hrhs] at hy
  exact mem_intPoints_of_isBasicSolution_of_isTotallyUnimodular
    isTotallyUnimodular_cloudWanSlackMatrix hy

/-- Componentwise integrality for Cloud-WAN-BA slack system basic solutions. -/
theorem cloudWanSlackSystem_basicSolution_exists_intCast {Vd Vr : Type*}
    [Fintype Vd] [Fintype Vr] [DecidableEq Vd] [DecidableEq Vr]
    (d : Vr → ℤ) (c : Vd → ℤ) {y : (Vd × Vr) ⊕ Vd → ℝ}
    (hy : IsBasicSolution
      ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ))
      (Sum.elim (fun j ↦ (d j : ℝ)) (fun i ↦ (c i : ℝ))) y) :
    (∀ e : Vd × Vr, ∃ z : ℤ, y (Sum.inl e) = (z : ℝ)) ∧
      (∀ i : Vd, ∃ s : ℤ, y (Sum.inr i) = (s : ℝ)) := by
  have hint := mem_intPoints_iff.mp (cloudWanSlackSystem_basicSolution_mem_intPoints d c hy)
  refine ⟨fun e ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hint (Sum.inl e)
    exact ⟨z, hz.symm⟩
  · obtain ⟨s, hs⟩ := hint (Sum.inr i)
    exact ⟨s, hs.symm⟩

/-- Integrality of square-basis basic solutions for the Cloud-WAN-BA slack constraint system. -/
theorem cloudWanSlackSystem_basisBasicSolution_mem_intPoints {Vd Vr : Type*}
    [Fintype Vd] [Fintype Vr] [DecidableEq Vd] [DecidableEq Vr]
    (d : Vr → ℤ) (c : Vd → ℤ) {y : (Vd × Vr) ⊕ Vd → ℝ}
    (hy : IsBasisBasicSolution
      ((cloudWanSlackMatrix (Vd := Vd) (Vr := Vr)).map (Int.cast : ℤ → ℝ))
      (Sum.elim (fun j ↦ (d j : ℝ)) (fun i ↦ (c i : ℝ))) y) :
    y ∈ intPoints ((Vd × Vr) ⊕ Vd) :=
  cloudWanSlackSystem_basicSolution_mem_intPoints d c hy.isBasicSolution

/-- Single-slot Cloud-WAN-BA linear-programming relaxation polytope with integer lower bound
`ℓ : ℤ`, client demands `d : Vr → ℤ`, and PoP capacities `c : Vd → ℤ`. Setting `ℓ = 1` gives the
continuous relaxation of the positive-integer formulation, and `ℓ = 0` gives the nonnegative
variant. -/
@[expose]
def cloudWanRelaxationPolytope {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) : Set (Vd × Vr → ℝ) :=
  {x | (∀ e, (ℓ : ℝ) ≤ x e) ∧ (∀ j, ∑ i : Vd, x (i, j) = (d j : ℝ)) ∧
    (∀ i, ∑ j : Vr, x (i, j) ≤ (c i : ℝ))}

/-- Definitional unfolding of `cloudWanRelaxationPolytope`. -/
lemma cloudWanRelaxationPolytope_def {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) :
    cloudWanRelaxationPolytope ℓ d c =
      {x : Vd × Vr → ℝ | (∀ e, (ℓ : ℝ) ≤ x e) ∧ (∀ j, ∑ i : Vd, x (i, j) = (d j : ℝ)) ∧
        (∀ i, ∑ j : Vr, x (i, j) ≤ (c i : ℝ))} := rfl

/-- Membership characterization for `cloudWanRelaxationPolytope`. -/
@[simp, grind =]
theorem mem_cloudWanRelaxationPolytope_iff {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    {ℓ : ℤ} {d : Vr → ℤ} {c : Vd → ℤ} {x : Vd × Vr → ℝ} :
    x ∈ cloudWanRelaxationPolytope ℓ d c ↔
      (∀ e, (ℓ : ℝ) ≤ x e) ∧ (∀ j, ∑ i : Vd, x (i, j) = (d j : ℝ)) ∧
        (∀ i, ∑ j : Vr, x (i, j) ≤ (c i : ℝ)) := .rfl

private lemma cloudWanRelaxationPolytope_eq_halfspacePolyhedron
    {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] [DecidableEq Vd] [DecidableEq Vr]
    (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) :
    cloudWanRelaxationPolytope ℓ d c =
      ((Matrix.fromRows
        (Matrix.fromRows (cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr))
          (-((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)).submatrix Sum.inl id)))
        (-(1 : Matrix (Vd × Vr) (Vd × Vr) ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r ↦
          ((Sum.elim (Sum.elim (Sum.elim d c) (-d))
            (fun _ : Vd × Vr ↦ -ℓ) r : ℤ) : ℝ)) := by
  let A := cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)
  let M := Matrix.fromRows (Matrix.fromRows A (-(A.submatrix Sum.inl id)))
    (-(1 : Matrix (Vd × Vr) (Vd × Vr) ℤ))
  have h1 (x : Vd × Vr → ℝ) (j : Vr) :
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inl (Sum.inl j))) =
        ∑ i : Vd, x (i, j) := by
    simpa [M, A, Matrix.mulVec, dotProduct] using cloudWanConstraintMatrix_map_mulVec_inl x j
  have h2 (x : Vd × Vr → ℝ) (i : Vd) :
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inl (Sum.inr i))) =
        ∑ j : Vr, x (i, j) := by
    simpa [M, A, Matrix.mulVec, dotProduct] using cloudWanConstraintMatrix_map_mulVec_inr x i
  have h3 (x : Vd × Vr → ℝ) (j : Vr) :
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inr j)) = -(∑ i : Vd, x (i, j)) := by
    rw [← cloudWanConstraintMatrix_map_mulVec_inl x j]
    simp [M, A, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have h4 (x : Vd × Vr → ℝ) (e : Vd × Vr) :
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr e) = -x e := by
    simp [M, Matrix.mulVec, dotProduct, Matrix.one_apply]
  ext x
  rw [mem_cloudWanRelaxationPolytope_iff, Matrix.mem_halfspacePolyhedron_iff]
  have hle_iff :
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) ≤
        (fun r ↦ ((Sum.elim (Sum.elim (Sum.elim d c) (-d))
          (fun _ : Vd × Vr ↦ -ℓ) r : ℤ) : ℝ)) ↔
      (∀ e, (ℓ : ℝ) ≤ x e) ∧ (∀ j, ∑ i : Vd, x (i, j) = (d j : ℝ)) ∧
        (∀ i, ∑ j : Vr, x (i, j) ≤ (c i : ℝ)) := by
    rw [Pi.le_def]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, h1, h2, h3, h4, Pi.neg_apply, Int.cast_neg,
      neg_le_neg_iff]
    constructor
    · rintro ⟨⟨⟨hd_le, hc⟩, hd_ge⟩, hℓ⟩
      exact ⟨hℓ, fun j ↦ le_antisymm (hd_le j) (hd_ge j), hc⟩
    · rintro ⟨hℓ, hd, hc⟩
      exact ⟨⟨⟨fun j ↦ (hd j).le, hc⟩, fun j ↦ (hd j).ge⟩, hℓ⟩
  exact hle_iff.symm

private lemma isTotallyUnimodular_cloudWanFullHalfspaceMatrix
    {Vd Vr : Type*} [DecidableEq Vd] [DecidableEq Vr] :
    (Matrix.fromRows
      (Matrix.fromRows (cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr))
        (-((cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)).submatrix Sum.inl id)))
      (-(1 : Matrix (Vd × Vr) (Vd × Vr) ℤ))).IsTotallyUnimodular := by
  let A := cloudWanConstraintMatrix (Vd := Vd) (Vr := Vr)
  have htwo : (Matrix.fromRows A (-A)).IsTotallyUnimodular :=
    isTotallyUnimodular_cloudWanConstraintMatrix.fromRows_neg_self
  have hsub_eq : Matrix.fromRows A (-(A.submatrix Sum.inl id)) =
      (Matrix.fromRows A (-A)).submatrix (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) id := by
    ext r e
    rcases r with r | j <;> rfl
  have htop : (Matrix.fromRows A (-(A.submatrix Sum.inl id))).IsTotallyUnimodular := by
    rw [hsub_eq]
    exact htwo.submatrix _ id
  exact htop.fromRows_neg_one

/-- Every extreme point of the single-slot Cloud-WAN-BA LP relaxation polytope
`cloudWanRelaxationPolytope ℓ d c` is an integer vector in `intPoints (Vd × Vr)`. -/
theorem extremePoints_cloudWanRelaxationPolytope_subset_intPoints
    {Vd Vr : Type*} [Fintype Vd] [Fintype Vr] (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) :
    Set.extremePoints ℝ (cloudWanRelaxationPolytope ℓ d c) ⊆ intPoints (Vd × Vr) := by
  classical
  rw [cloudWanRelaxationPolytope_eq_halfspacePolyhedron]
  exact Matrix.IsTotallyUnimodular.extremePoints_halfspacePolyhedron_subset_intPoints
    isTotallyUnimodular_cloudWanFullHalfspaceMatrix _

/-- The single-slot Cloud-WAN-BA LP relaxation polytope is unconditionally bounded. -/
theorem isBounded_cloudWanRelaxationPolytope {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) :
    Bornology.IsBounded (cloudWanRelaxationPolytope ℓ d c) := by
  classical
  by_cases hVr : Nonempty Vr
  · let u : Vd × Vr → ℝ := fun e ↦ (c e.1 : ℝ) - ((Fintype.card Vr : ℝ) - 1) * (ℓ : ℝ)
    have hsub : cloudWanRelaxationPolytope ℓ d c ⊆
        Set.pi Set.univ fun e : Vd × Vr ↦ Set.Icc (ℓ : ℝ) (u e) := by
      rintro x ⟨hℓ, _, hc⟩ ⟨i, j⟩ _
      refine ⟨hℓ (i, j), ?_⟩
      have hsum_erase :
          ∑ j' ∈ Finset.univ.erase j, (ℓ : ℝ) ≤ ∑ j' ∈ Finset.univ.erase j, x (i, j') :=
        Finset.sum_le_sum fun j' _ ↦ hℓ (i, j')
      have hcard_erase : (Finset.univ.erase j : Finset Vr).card = Fintype.card Vr - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      have hconst : ∑ _ ∈ Finset.univ.erase j, (ℓ : ℝ) =
          ((Fintype.card Vr : ℝ) - 1) * (ℓ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
        have hpos : 1 ≤ Fintype.card Vr := Fintype.card_pos
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have hsplit : x (i, j) + ∑ j' ∈ Finset.univ.erase j, x (i, j') = ∑ j' : Vr, x (i, j') :=
        Finset.add_sum_erase Finset.univ (fun j' ↦ x (i, j')) (Finset.mem_univ j)
      have hci := hc i
      dsimp [u]
      linarith [hconst, hsum_erase, hsplit, hci]
    exact (isCompact_univ_pi fun e ↦ isCompact_Icc).isBounded.subset hsub
  · have hempty : IsEmpty Vr := not_nonempty_iff.mp hVr
    have hsub : cloudWanRelaxationPolytope ℓ d c ⊆
        Set.pi Set.univ fun _ : Vd × Vr ↦ Set.Icc (0 : ℝ) 0 := by
      intro x _ e _
      exact IsEmpty.elim hempty e.2
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.subset hsub

/-- Exact integer-hull coincidence for the single-slot Cloud-WAN-BA LP relaxation polytope. -/
theorem integerHull_cloudWanRelaxationPolytope_eq {Vd Vr : Type*} [Fintype Vd] [Fintype Vr]
    (ℓ : ℤ) (d : Vr → ℤ) (c : Vd → ℤ) :
    integerHull (cloudWanRelaxationPolytope ℓ d c) = cloudWanRelaxationPolytope ℓ d c := by
  classical
  have hbdd := isBounded_cloudWanRelaxationPolytope ℓ d c
  rw [cloudWanRelaxationPolytope_eq_halfspacePolyhedron] at hbdd ⊢
  exact isTotallyUnimodular_cloudWanFullHalfspaceMatrix.integerHull_halfspacePolyhedron_eq _ hbdd

end CloudWanUnimodularity

/-! ### 4. Multi-PoP, Multi-Client, Multi-Slot Traffic Redirection Benchmark -/

section Benchmark

/-- Uniform positive PoP unit prices `u 0 = 1, u 1 = 1` on `Fin 2`. -/
@[expose]
def cwanBenchPrice : Fin 2 → ℝ := fun _ ↦ 1

/-- Client demands over `2` time slots and `2` clients: in slot `0`, client `0` demands `8` and
client `1` demands `4`; in slot `1`, client `0` demands `4` and client `1` demands `8`. -/
@[expose]
def cwanBenchDemand : Fin 2 → Fin 2 → ℤ
  | 0, 0 => 8
  | 0, 1 => 4
  | 1, 0 => 4
  | 1, 1 => 8

/-- Uniform positive PoP egress bandwidth capacity `10` on `Fin 2`. -/
@[expose]
def cwanBenchCap : Fin 2 → ℤ := fun _ ↦ 10

/-- Unbalanced nearest-PoP assignment serving most of client `0`'s demand from PoP `0` and most
of client `1`'s demand from PoP `1` while keeping `1 ≤ f t i j` on every link. -/
@[expose]
def cwanBenchNearestPlan : Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, 0, 0 => 7
  | 0, 1, 0 => 1
  | 0, 0, 1 => 1
  | 0, 1, 1 => 3
  | 1, 0, 0 => 3
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 1, 1, 1 => 7

/-- Load-balanced PoP-redirected assignment splitting excess demand across PoPs so that both PoPs
carry egress `6` in both time slots while satisfying `1 ≤ f t i j`. -/
@[expose]
def cwanBenchBalancedPlan : Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, 0, 0 => 5
  | 0, 1, 0 => 3
  | 0, 0, 1 => 1
  | 0, 1, 1 => 3
  | 1, 0, 0 => 3
  | 1, 1, 0 => 1
  | 1, 0, 1 => 3
  | 1, 1, 1 => 5

/-- Every parameter of the benchmark (`u > 0`, `d > 0`, `c > 0`) is strictly positive. -/
theorem cwanBench_params_pos :
    (∀ i, 0 < cwanBenchPrice i) ∧ (∀ t j, 0 < cwanBenchDemand t j) ∧
      (∀ i, 0 < cwanBenchCap i) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [cwanBenchPrice],
    fun t j ↦ by fin_cases t <;> fin_cases j <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩

/-- The unbalanced nearest-PoP assignment `cwanBenchNearestPlan` is Cloud-WAN-feasible. -/
theorem isCloudWanFeasible_cwanBenchNearestPlan :
    IsCloudWanFeasible cwanBenchDemand cwanBenchCap cwanBenchNearestPlan := by
  refine ⟨fun t j ↦ ?_, fun t i ↦ ?_, fun t i j ↦ ?_⟩
  · fin_cases t <;> fin_cases j <;> decide
  · fin_cases t <;> fin_cases i <;> decide
  · fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

/-- The load-balanced PoP-redirected assignment `cwanBenchBalancedPlan` is Cloud-WAN-feasible. -/
theorem isCloudWanFeasible_cwanBenchBalancedPlan :
    IsCloudWanFeasible cwanBenchDemand cwanBenchCap cwanBenchBalancedPlan := by
  refine ⟨fun t j ↦ ?_, fun t i ↦ ?_, fun t i j ↦ ?_⟩
  · fin_cases t <;> fin_cases j <;> decide
  · fin_cases t <;> fin_cases i <;> decide
  · fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

private lemma cloudWanPopEgress_cwanBenchNearestPlan :
    cloudWanPopEgress cwanBenchNearestPlan 0 = (fun t ↦ if t = 0 then (8 : ℝ) else 4) ∧
      cloudWanPopEgress cwanBenchNearestPlan 1 = (fun t ↦ if t = 0 then (4 : ℝ) else 8) := by
  constructor <;> (ext t; fin_cases t <;> simp [cloudWanPopEgress_apply, cwanBenchNearestPlan] <;>
    norm_num)

private lemma cloudWanPopEgress_cwanBenchBalancedPlan :
    cloudWanPopEgress cwanBenchBalancedPlan 0 = (fun _ ↦ (6 : ℝ)) ∧
      cloudWanPopEgress cwanBenchBalancedPlan 1 = (fun _ ↦ (6 : ℝ)) := by
  constructor <;> (ext t; fin_cases t <;> simp [cloudWanPopEgress_apply, cwanBenchBalancedPlan] <;>
    norm_num)

/-- Total 95th-percentile billing cost of `cwanBenchNearestPlan` equals `16`. -/
theorem cloudWanTotalCost_cwanBenchNearestPlan :
    cloudWanTotalCost cwanBenchPrice cwanBenchNearestPlan = 16 := by
  have he := cloudWanPopEgress_cwanBenchNearestPlan
  have hp0 : percentile95 (cloudWanPopEgress cwanBenchNearestPlan 0) = 8 := by
    rw [he.1, percentile95_eq_sup_of_lt_twenty (by decide)]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun t _ ↦ by fin_cases t <;> norm_num
    · exact Finset.le_sup' (fun t : Fin 2 ↦ if t = 0 then (8 : ℝ) else 4) (Finset.mem_univ 0)
  have hp1 : percentile95 (cloudWanPopEgress cwanBenchNearestPlan 1) = 8 := by
    rw [he.2, percentile95_eq_sup_of_lt_twenty (by decide)]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun t _ ↦ by fin_cases t <;> norm_num
    · exact Finset.le_sup' (fun t : Fin 2 ↦ if t = 0 then (4 : ℝ) else 8) (Finset.mem_univ 1)
  rw [cloudWanTotalCost_apply, Fin.sum_univ_two, hp0, hp1]
  simp only [cwanBenchPrice]
  norm_num

/-- Total 95th-percentile billing cost of `cwanBenchBalancedPlan` equals `12`. -/
theorem cloudWanTotalCost_cwanBenchBalancedPlan :
    cloudWanTotalCost cwanBenchPrice cwanBenchBalancedPlan = 12 := by
  have he := cloudWanPopEgress_cwanBenchBalancedPlan
  rw [cloudWanTotalCost_apply, Fin.sum_univ_two, he.1, he.2, percentile95_const]
  simp only [cwanBenchPrice]
  norm_num

/-- Redirecting traffic across PoPs strictly lowers total 95th-percentile billing cost
(`12 < 16`) relative to the unbalanced nearest-PoP assignment. -/
theorem cloudWanTotalCost_cwanBenchBalancedPlan_lt_nearest :
    cloudWanTotalCost cwanBenchPrice cwanBenchBalancedPlan <
      cloudWanTotalCost cwanBenchPrice cwanBenchNearestPlan := by
  rw [cloudWanTotalCost_cwanBenchBalancedPlan, cloudWanTotalCost_cwanBenchNearestPlan]
  norm_num

/-- `cwanBenchBalancedPlan` is globally optimal for the benchmark Cloud-WAN-BA instance. -/
theorem isCloudWanOptimal_cwanBenchBalancedPlan :
    IsCloudWanOptimal cwanBenchPrice cwanBenchDemand cwanBenchCap cwanBenchBalancedPlan := by
  refine ⟨isCloudWanFeasible_cwanBenchBalancedPlan, fun f' hf' ↦ ?_⟩
  rw [cloudWanTotalCost_cwanBenchBalancedPlan]
  have hsum0 : cloudWanPopEgress f' 0 0 + cloudWanPopEgress f' 1 0 = 12 := by
    have hd0 : f' 0 0 0 + f' 0 1 0 = 8 := by
      simpa [Fin.sum_univ_two, cwanBenchDemand] using hf'.demand_eq 0 0
    have hd1 : f' 0 0 1 + f' 0 1 1 = 4 := by
      simpa [Fin.sum_univ_two, cwanBenchDemand] using hf'.demand_eq 0 1
    simp only [cloudWanPopEgress_apply, Fin.sum_univ_two]
    exact_mod_cast (by omega : f' 0 0 0 + f' 0 0 1 + (f' 0 1 0 + f' 0 1 1) = 12)
  have h0_le : cloudWanPopEgress f' 0 0 ≤ percentile95 (cloudWanPopEgress f' 0) := by
    rw [percentile95_eq_sup_of_lt_twenty (by decide)]
    exact Finset.le_sup' (cloudWanPopEgress f' 0) (Finset.mem_univ 0)
  have h1_le : cloudWanPopEgress f' 1 0 ≤ percentile95 (cloudWanPopEgress f' 1) := by
    rw [percentile95_eq_sup_of_lt_twenty (by decide)]
    exact Finset.le_sup' (cloudWanPopEgress f' 1) (Finset.mem_univ 0)
  rw [cloudWanTotalCost_apply, Fin.sum_univ_two]
  simp only [cwanBenchPrice, one_mul]
  linarith [hsum0, h0_le, h1_le]

end Benchmark

end Papers.arxiv_2203_06725
