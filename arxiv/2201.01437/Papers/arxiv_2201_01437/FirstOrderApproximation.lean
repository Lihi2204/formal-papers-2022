module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2201_01437.FlowFormulation

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Simulation-Based First-Order Approximation and Matrix Epigraph Reformulation

This module formalizes the three-component marginal travel-time decomposition (`queuingBehindCost`,
`onboardStationCost`, `marginalTravelTime`), the first-order linearized system travel time
`linearizedSystemTime`, path-share substitution `linearizedShareTime`, and the block-incidence
matrix epigraph reformulation over valid path shares from Baichuan Mo, Haris N. Koutsopoulos, Max
Zuo-Jun Shen, and Jinhua Zhao, *Robust Path Recommendations During Public Transit Disruptions Under
Demand Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Simulation-based first-order approximation** (`Papers.arxiv_2201_01437`):
  `queuingBehindCost`, `onboardStationCost`, `marginalTravelTime`, `queuingBehindCost_nonneg`,
  `onboardStationCost_nonneg`, `marginalTravelTime_nonneg`,
  `queuingBehindCost_eq_zero_of_uncongested`, `onboardStationCost_eq_zero_of_uncongested`,
  `marginalTravelTime_eq_avgTime_of_uncongested`, `queuingBehindCost_eq_card_mul_of_saturated`,
  `queuingBehindCost_eq_two_mul_of_card_two`, `onboardStationCost_eq_card_mul_of_saturated`,
  `linearizedSystemTime`, `linearizedSystemTime_self`, `linearizedSystemTime_add_single`,
  `linearizedSystemTime_add_single_sub`, `linearizedSystemTimeAffineMap`,
  `convexOn_linearizedSystemTime`.
- **Path-share substitution and matrix epigraph reformulation** (`Papers.arxiv_2201_01437`):
  `demandPathMatrix`, `demandPathMatrix_mulVec`, `linearizedShareTime`,
  `linearizedSystemTime_flowOfShares`, `convexOn_validPathShares_linearizedShareTime`,
  `exists_isMinOn_linearizedShareTime`, `epigraphRHS`, `isMinOn_epigraph_snd_iff`,
  `epigraph_feasible_and_isMinOn_iff`, `dotProduct_demandPathMatrix_mulVec`,
  `dotProduct_demandPathMatrix_mulVec_eq_nested_sum`, `linearizedShareTime_eq_dotProduct_sub`,
  `linearizedShareTime_le_iff_dotProduct_le`, `matrixEpigraph_feasible_and_isMinOn_iff`.

## Source correspondence

- `main.tex`, Section 3.3 (Simulation-based linearization of the objective function, lines 314–354):
  - Lines 320–323 (Eq. (4), unit-perturbation finite-difference gradient identity):
    `linearizedSystemTime_add_single_sub`.
  - Lines 326–346 (marginal travel-time decomposition
    $T_{hkr}^{\mathrm{A}} + T_{hkr}^{\mathrm{Q}} + T_{hkr}^{\mathrm{O}}$ and two-station
    full-vehicle specialization $2W$): `queuingBehindCost`,
    `queuingBehindCost_eq_card_mul_of_saturated`, `queuingBehindCost_eq_two_mul_of_card_two`,
    `onboardStationCost`, `onboardStationCost_eq_card_mul_of_saturated`, `marginalTravelTime`.
  - Lines 349–353 (Eq. (6), linearized objective $\hat{Z}(\boldsymbol{f})$):
    `linearizedSystemTime`, `linearizedSystemTimeAffineMap`, `convexOn_linearizedSystemTime`.
- `main.tex`, Section 3.4 (Demand uncertainty, lines 365–399):
  - Lines 365–370 (path-share substitution $\hat{Z}(\boldsymbol{p})$): `linearizedShareTime`,
    `linearizedSystemTime_flowOfShares`, `convexOn_validPathShares_linearizedShareTime`,
    `exists_isMinOn_linearizedShareTime`.
  - Lines 372–399 (epigraph reformulation $\boldsymbol{a}^T \boldsymbol{p} \le b$, Eqs. (8)–(9),
    and block-incidence matrix $\boldsymbol{A}$ on line 399):
    `demandPathMatrix`, `demandPathMatrix_mulVec`, `dotProduct_demandPathMatrix_mulVec`,
    `dotProduct_demandPathMatrix_mulVec_eq_nested_sum`, `epigraphRHS`,
    `linearizedShareTime_eq_dotProduct_sub`, `linearizedShareTime_le_iff_dotProduct_le`,
    `epigraph_feasible_and_isMinOn_iff`, `matrixEpigraph_feasible_and_isMinOn_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Simulation-based first-order approximation of system travel time -/

section FirstOrderApproximation

section MarginalCosts

variable {Station Veh : Type*}

/-- Queuing-behind marginal system travel time `T^Q_{hkr}`: expected additional waiting time imposed
on passengers queuing behind flow `(h, k, r)` at its boarding stations `B`. -/
noncomputable def queuingBehindCost (B : Finset Station) (V : Station → Finset Veh)
    (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) : ℝ :=
  ∑ b ∈ B, ∑ v ∈ V b, ((if isFull v b then headway v b else 0) / ((V b).card : ℝ))

theorem queuingBehindCost_def (B : Finset Station) (V : Station → Finset Veh)
    (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) :
    queuingBehindCost B V isFull headway =
      ∑ b ∈ B, ∑ v ∈ V b, ((if isFull v b then headway v b else 0) / ((V b).card : ℝ)) := by rfl

/-- On-board station marginal system travel time `T^O_{hkr}`: expected additional waiting time
imposed on passengers waiting at downstream on-board stations `O v` where vehicles depart full. -/
noncomputable def onboardStationCost (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) : ℝ :=
  ∑ b ∈ B, ∑ v ∈ V b,
    ((1 / ((V b).card : ℝ)) * ∑ a ∈ O v, if isFull v a then headway v a else 0)

theorem onboardStationCost_def (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) :
    onboardStationCost B V O isFull headway =
      ∑ b ∈ B, ∑ v ∈ V b,
        ((1 / ((V b).card : ℝ)) * ∑ a ∈ O v, if isFull v a then headway v a else 0) := by rfl

/-- Total marginal system travel time `Z(f̃ + e_{hkr}) - Z(f̃) = T^A + T^Q + T^O`. -/
noncomputable def marginalTravelTime (avgTime : ℝ) (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) : ℝ :=
  avgTime + queuingBehindCost B V isFull headway + onboardStationCost B V O isFull headway

theorem marginalTravelTime_def (avgTime : ℝ) (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) :
    marginalTravelTime avgTime B V O isFull headway =
      avgTime + queuingBehindCost B V isFull headway + onboardStationCost B V O isFull headway := by
  rfl

/-- `queuingBehindCost` is nonnegative whenever all vehicle headways are nonnegative. -/
theorem queuingBehindCost_nonneg (B : Finset Station) (V : Station → Finset Veh)
    (isFull : Veh → Station → Bool) {headway : Veh → Station → ℝ} (hW : ∀ v s, 0 ≤ headway v s) :
    0 ≤ queuingBehindCost B V isFull headway :=
  Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun v _ ↦
    div_nonneg (by split_ifs; exacts [hW v b, le_rfl]) (Nat.cast_nonneg _)

/-- `onboardStationCost` is nonnegative whenever all vehicle headways are nonnegative. -/
theorem onboardStationCost_nonneg (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) {headway : Veh → Station → ℝ}
    (hW : ∀ v s, 0 ≤ headway v s) : 0 ≤ onboardStationCost B V O isFull headway :=
  Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [hW v a, le_rfl])

/-- `marginalTravelTime` is nonnegative when `0 ≤ avgTime` and all headways are nonnegative. -/
theorem marginalTravelTime_nonneg {avgTime : ℝ} (havg : 0 ≤ avgTime) (B : Finset Station)
    (V : Station → Finset Veh) (O : Veh → Finset Station) (isFull : Veh → Station → Bool)
    {headway : Veh → Station → ℝ} (hW : ∀ v s, 0 ≤ headway v s) :
    0 ≤ marginalTravelTime avgTime B V O isFull headway :=
  add_nonneg (add_nonneg havg (queuingBehindCost_nonneg B V isFull hW))
    (onboardStationCost_nonneg B V O isFull hW)

/-- When no vehicle departs full (`isFull v s = false` everywhere), `queuingBehindCost = 0`. -/
theorem queuingBehindCost_eq_zero_of_uncongested (B : Finset Station) (V : Station → Finset Veh)
    {isFull : Veh → Station → Bool} (huncong : ∀ v s, isFull v s = false)
    (headway : Veh → Station → ℝ) : queuingBehindCost B V isFull headway = 0 := by
  simp [queuingBehindCost, huncong]

/-- When no vehicle departs full (`isFull v s = false` everywhere), `onboardStationCost = 0`. -/
theorem onboardStationCost_eq_zero_of_uncongested (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) {isFull : Veh → Station → Bool}
    (huncong : ∀ v s, isFull v s = false) (headway : Veh → Station → ℝ) :
    onboardStationCost B V O isFull headway = 0 := by simp [onboardStationCost, huncong]

/-- In an uncongested network (`isFull v s = false` everywhere), `marginalTravelTime = avgTime`. -/
theorem marginalTravelTime_eq_avgTime_of_uncongested (avgTime : ℝ) (B : Finset Station)
    (V : Station → Finset Veh) (O : Veh → Finset Station) {isFull : Veh → Station → Bool}
    (huncong : ∀ v s, isFull v s = false) (headway : Veh → Station → ℝ) :
    marginalTravelTime avgTime B V O isFull headway = avgTime := by
  rw [marginalTravelTime, queuingBehindCost_eq_zero_of_uncongested B V huncong,
    onboardStationCost_eq_zero_of_uncongested B V O huncong, add_zero, add_zero]

/-- When every boarding station `b ∈ B` has `(V b).Nonempty` and every `v ∈ V b` departs `b` full
with uniform headway `W`, `queuingBehindCost` equals `|B| * W`. -/
theorem queuingBehindCost_eq_card_mul_of_saturated (B : Finset Station) (V : Station → Finset Veh)
    (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ) (W : ℝ)
    (hsat : ∀ b ∈ B, (V b).Nonempty ∧ ∀ v ∈ V b, isFull v b = true ∧ headway v b = W) :
    queuingBehindCost B V isFull headway = (B.card : ℝ) * W := by
  rw [queuingBehindCost]
  have hinner : ∀ b ∈ B,
      (∑ v ∈ V b, (if isFull v b then headway v b else 0) / ((V b).card : ℝ)) = W := fun b hb ↦ by
    rcases hsat b hb with ⟨hne, hv⟩
    have hcard_ne : ((V b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hcongr : ∑ v ∈ V b, (if isFull v b then headway v b else 0) / ((V b).card : ℝ) =
        ∑ _ ∈ V b, W / ((V b).card : ℝ) :=
      Finset.sum_congr rfl fun v hvb ↦ by simp [(hv v hvb).1, (hv v hvb).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ W hcard_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-- Two-boarding-station specialization (`B.card = 2`): when all candidate vehicles depart full with
headway `W`, `queuingBehindCost` equals `2 * W`. -/
theorem queuingBehindCost_eq_two_mul_of_card_two {B : Finset Station} (hB : B.card = 2)
    (V : Station → Finset Veh) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ)
    (W : ℝ) (hsat : ∀ b ∈ B, (V b).Nonempty ∧ ∀ v ∈ V b, isFull v b = true ∧ headway v b = W) :
    queuingBehindCost B V isFull headway = 2 * W := by
  rw [queuingBehindCost_eq_card_mul_of_saturated B V isFull headway W hsat, hB]; norm_num

/-- When every boarding station `b ∈ B` has `(V b).Nonempty` and every `v ∈ V b` traverses `m`
on-board stations in `O v`, all departing full with headway `W`, `onboardStationCost` equals
`|B| * (m * W)`. -/
theorem onboardStationCost_eq_card_mul_of_saturated (B : Finset Station) (V : Station → Finset Veh)
    (O : Veh → Finset Station) (isFull : Veh → Station → Bool) (headway : Veh → Station → ℝ)
    (m : ℕ) (W : ℝ) (hsat : ∀ b ∈ B, (V b).Nonempty ∧
      ∀ v ∈ V b, (O v).card = m ∧ ∀ a ∈ O v, isFull v a = true ∧ headway v a = W) :
    onboardStationCost B V O isFull headway = (B.card : ℝ) * ((m : ℝ) * W) := by
  rw [onboardStationCost]
  have hinner : ∀ b ∈ B, (∑ v ∈ V b, (1 / ((V b).card : ℝ)) *
      ∑ a ∈ O v, if isFull v a then headway v a else 0) = (m : ℝ) * W := fun b hb ↦ by
    rcases hsat b hb with ⟨hne, hv⟩
    have hcard_ne : ((V b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hv_eq : ∀ v ∈ V b,
        (1 / ((V b).card : ℝ)) * (∑ a ∈ O v, if isFull v a then headway v a else 0) =
          (1 / ((V b).card : ℝ)) * ((m : ℝ) * W) := fun v hvb ↦ by
      rcases hv v hvb with ⟨hOcard, ha⟩
      have hsum_a : (∑ a ∈ O v, if isFull v a then headway v a else 0) = ∑ _ ∈ O v, W :=
        Finset.sum_congr rfl fun a haO ↦ by simp [(ha a haO).1, (ha a haO).2]
      rw [hsum_a, Finset.sum_const, hOcard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hv_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      one_div, mul_inv_cancel₀ hcard_ne, one_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

end MarginalCosts

section LinearizedSystem

variable {H_idx K_idx : Type*} {R : K_idx → Type*}
  [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)]

/-- First-order linearized system travel time `Ẑ(f) = Z(f̃) + β(f̃)ᵀ (f - f̃)` around reference
flow `f_ref` with reference simulation value `Z_ref` and marginal travel-time vector `β`. -/
def linearizedSystemTime (Z_ref : ℝ) (f_ref β f : PathIndex H_idx K_idx R → ℝ) : ℝ :=
  Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * (f idx - f_ref idx)

theorem linearizedSystemTime_def (Z_ref : ℝ) (f_ref β f : PathIndex H_idx K_idx R → ℝ) :
    linearizedSystemTime Z_ref f_ref β f =
      Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * (f idx - f_ref idx) := by rfl

/-- At the reference flow `f_ref`, `linearizedSystemTime` evaluates to `Z_ref`. -/
@[simp, grind =] theorem linearizedSystemTime_self (Z_ref : ℝ)
    (f_ref β : PathIndex H_idx K_idx R → ℝ) :
    linearizedSystemTime Z_ref f_ref β f_ref = Z_ref := by simp [linearizedSystemTime]

/-- Perturbing flow `f` along coordinate `idx` by `δ` shifts `linearizedSystemTime` by
`β idx * δ`. -/
theorem linearizedSystemTime_add_single [DecidableEq H_idx] [DecidableEq K_idx]
    [∀ k, DecidableEq (R k)] (Z_ref : ℝ) (f_ref β f : PathIndex H_idx K_idx R → ℝ)
    (idx : PathIndex H_idx K_idx R) (δ : ℝ) :
    linearizedSystemTime Z_ref f_ref β (f + Pi.single idx δ) =
      linearizedSystemTime Z_ref f_ref β f + β idx * δ := by
  let e : PathIndex H_idx K_idx R → ℝ := Pi.single idx δ
  change linearizedSystemTime Z_ref f_ref β (f + e) = _
  simp only [linearizedSystemTime, Pi.add_apply]
  have hsplit : ∀ j : PathIndex H_idx K_idx R,
      β j * (f j + e j - f_ref j) = β j * (f j - f_ref j) + β j * e j := fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, add_assoc]; congr 2
  rw [Fintype.sum_eq_single idx fun j hj ↦ by simp [e, Pi.single_eq_of_ne hj]]; simp [e]

/-- Unit-perturbation finite-difference identity: adding `Pi.single idx 1` to `f_ref` changes
`linearizedSystemTime` by `β idx`. -/
@[grind =] theorem linearizedSystemTime_add_single_sub [DecidableEq H_idx] [DecidableEq K_idx]
    [∀ k, DecidableEq (R k)] (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    (idx : PathIndex H_idx K_idx R) :
    linearizedSystemTime Z_ref f_ref β (f_ref + Pi.single idx 1) -
        linearizedSystemTime Z_ref f_ref β f_ref = β idx := by
  rw [linearizedSystemTime_add_single, mul_one, add_sub_cancel_left]

/-- Bundled `ℝ`-affine map realization of `linearizedSystemTime Z_ref f_ref β`. -/
def linearizedSystemTimeAffineMap (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ) :
    (PathIndex H_idx K_idx R → ℝ) →ᵃ[ℝ] ℝ where
  toFun := linearizedSystemTime Z_ref f_ref β
  linear := ∑ idx : PathIndex H_idx K_idx R, β idx • LinearMap.proj idx
  map_vadd' f v := by
    simp only [linearizedSystemTime, vadd_eq_add, Pi.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    have hvadd : ∀ idx : PathIndex H_idx K_idx R,
        β idx * (v idx + f idx - f_ref idx) =
          β idx * v idx + β idx * (f idx - f_ref idx) := fun _ ↦ by ring
    simp_rw [hvadd, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem linearizedSystemTimeAffineMap_apply (Z_ref : ℝ)
    (f_ref β f : PathIndex H_idx K_idx R → ℝ) :
    linearizedSystemTimeAffineMap Z_ref f_ref β f = linearizedSystemTime Z_ref f_ref β f := by rfl

/-- `linearizedSystemTime Z_ref f_ref β` is convex on every convex subset of flow space. -/
theorem convexOn_linearizedSystemTime (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    {s : Set (PathIndex H_idx K_idx R → ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (linearizedSystemTime Z_ref f_ref β) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [linearizedSystemTime, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ idx : PathIndex H_idx K_idx R, β idx * (a * x idx + b * y idx - f_ref idx) =
      a * (β idx * (x idx - f_ref idx)) + b * (β idx * (y idx - f_ref idx)) := fun idx ↦ by
    linear_combination -β idx * f_ref idx * hab.symm
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (show Z_ref + (a * ∑ u, β u * (x u - f_ref u) + b * ∑ u, β u * (y u - f_ref u)) =
      a * (Z_ref + ∑ u, β u * (x u - f_ref u)) + b * (Z_ref + ∑ u, β u * (y u - f_ref u)) by
    linear_combination Z_ref * hab.symm).le

end LinearizedSystem
end FirstOrderApproximation

/-! ### 2. Path-share substitution and matrix epigraph reformulation -/

section EpigraphReformulation
open scoped Matrix
variable {H_idx K_idx : Type*} {R : K_idx → Type*}

/-- Block-incidence matrix `A ∈ ℝ^{|F| × |H × K|}` with entry `A_{(h,k,r), (h',k')} = β_{hkr}` if
`(h, k) = (h', k')` and `0` otherwise. -/
def demandPathMatrix [DecidableEq H_idx] [DecidableEq K_idx] (β : PathIndex H_idx K_idx R → ℝ) :
    Matrix (PathIndex H_idx K_idx R) (H_idx × K_idx) ℝ :=
  Matrix.of fun idx hk' ↦ if idx.1 = hk' then β idx else 0

theorem demandPathMatrix_def [DecidableEq H_idx] [DecidableEq K_idx]
    (β : PathIndex H_idx K_idx R → ℝ) :
    demandPathMatrix β = Matrix.of fun idx hk' ↦ if idx.1 = hk' then β idx else 0 := by rfl

@[simp, grind =] theorem demandPathMatrix_apply [DecidableEq H_idx] [DecidableEq K_idx]
    (β : PathIndex H_idx K_idx R → ℝ) (idx : PathIndex H_idx K_idx R) (hk' : H_idx × K_idx) :
    demandPathMatrix β idx hk' = if idx.1 = hk' then β idx else 0 := by rfl

/-- Multiplying `demandPathMatrix β` by `d` produces `a_{hkr} = β_{hkr} * d_{hk}`. -/
@[simp, grind =] theorem demandPathMatrix_mulVec [Fintype H_idx] [Fintype K_idx]
    [DecidableEq H_idx] [DecidableEq K_idx] (β : PathIndex H_idx K_idx R → ℝ)
    (d : H_idx × K_idx → ℝ) (idx : PathIndex H_idx K_idx R) :
    (demandPathMatrix β *ᵥ d) idx = β idx * d idx.1 := by simp [Matrix.mulVec, dotProduct]

section FiniteEpigraph
variable [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)]
section ShareEpigraph
variable (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)

/-- First-order linearized system travel time `Ẑ(p)` in terms of OD demand `d` and shares `p`. -/
def linearizedShareTime (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) : ℝ :=
  Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * (d idx.1 * p idx - f_ref idx)

theorem linearizedShareTime_def (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) :
    linearizedShareTime Z_ref f_ref β d p =
      Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * (d idx.1 * p idx - f_ref idx) := by rfl

/-- Substituting `f = flowOfShares d p` into `linearizedSystemTime` yields `linearizedShareTime`. -/
@[simp, grind =] theorem linearizedSystemTime_flowOfShares (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) :
    linearizedSystemTime Z_ref f_ref β (flowOfShares d p) = linearizedShareTime Z_ref f_ref β d p :=
  by simp only [linearizedSystemTime, linearizedShareTime, flowOfShares_apply]

/-- `linearizedShareTime Z_ref f_ref β d` is convex on the set of valid path shares. -/
theorem convexOn_validPathShares_linearizedShareTime (d : H_idx × K_idx → ℝ) :
    ConvexOn ℝ {p : PathIndex H_idx K_idx R → ℝ | ValidPathShares R p}
      (linearizedShareTime Z_ref f_ref β d) := by
  refine ⟨convex_setOf_validPathShares, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  have hflow : flowOfShares d (a • p₁ + b • p₂) =
      a • flowOfShares d p₁ + b • flowOfShares d p₂ := by
    ext idx; simp only [flowOfShares_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [← linearizedSystemTime_flowOfShares, smul_eq_mul]
  rw [show flowOfShares d (a • p₁ + b • p₂) = a • flowOfShares d p₁ + b • flowOfShares d p₂ from
    hflow]
  exact (convexOn_linearizedSystemTime Z_ref f_ref β convex_univ).2 trivial trivial (by positivity)
    (by positivity) hab

/-- When valid path shares exist, `linearizedShareTime` attains its global minimum on
`{p | ValidPathShares R p}`. -/
theorem exists_isMinOn_linearizedShareTime (d : H_idx × K_idx → ℝ)
    (hne : IsEmpty H_idx ∨ ∀ k : K_idx, Nonempty (R k)) :
    ∃ p : PathIndex H_idx K_idx R → ℝ, ValidPathShares R p ∧
      IsMinOn (linearizedShareTime Z_ref f_ref β d) {q | ValidPathShares R q} p := by
  have hcont : Continuous (linearizedShareTime Z_ref f_ref β d) := by
    rw [funext (linearizedShareTime_def Z_ref f_ref β d)]
    fun_prop
  exact isCompact_setOf_validPathShares.exists_isMinOn (exists_validPathShares_iff.mpr hne)
    hcont.continuousOn

/-- Scalar right-hand side `b = t - Z(f̃) + ∑_{idx ∈ F} β_{idx} f̃_{idx}` of `aᵀ p ≤ b`. -/
def epigraphRHS (t : ℝ) : ℝ := t - Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * f_ref idx

theorem epigraphRHS_def (t : ℝ) :
    epigraphRHS Z_ref f_ref β t =
      t - Z_ref + ∑ idx : PathIndex H_idx K_idx R, β idx * f_ref idx := by rfl

/-- At `t = Ẑ(p)`, `(p, t)` minimizes `Prod.snd` over the epigraph set iff `p` minimizes `Ẑ` over
valid path shares. -/
theorem isMinOn_epigraph_snd_iff (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) :
    IsMinOn Prod.snd
        {pt : (PathIndex H_idx K_idx R → ℝ) × ℝ |
          ValidPathShares R pt.1 ∧ linearizedShareTime Z_ref f_ref β d pt.1 ≤ pt.2}
        (p, linearizedShareTime Z_ref f_ref β d p) ↔
      IsMinOn (linearizedShareTime Z_ref f_ref β d) {q | ValidPathShares R q} p := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, Prod.forall]
  exact ⟨fun hmin q hq ↦ hmin q (linearizedShareTime Z_ref f_ref β d q) ⟨hq, le_rfl⟩,
    fun hmin q s ⟨hq, hs⟩ ↦ (hmin q hq).trans hs⟩

/-- Full epigraph minimization equivalence: `(p, t)` is epigraph-feasible and minimizes `t` iff `p`
is a valid path-share vector minimizing `Ẑ` and `t = Ẑ(p)`. -/
theorem epigraph_feasible_and_isMinOn_iff (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (t : ℝ) :
    ((ValidPathShares R p ∧ linearizedShareTime Z_ref f_ref β d p ≤ t) ∧
       IsMinOn Prod.snd
        {pt : (PathIndex H_idx K_idx R → ℝ) × ℝ |
          ValidPathShares R pt.1 ∧ linearizedShareTime Z_ref f_ref β d pt.1 ≤ pt.2} (p, t)) ↔
      (ValidPathShares R p ∧
        IsMinOn (linearizedShareTime Z_ref f_ref β d) {q | ValidPathShares R q} p ∧
        t = linearizedShareTime Z_ref f_ref β d p) := by
  constructor
  · rintro ⟨⟨hp, hle⟩, hmin⟩
    have ht_le : t ≤ linearizedShareTime Z_ref f_ref β d p :=
      isMinOn_iff.mp hmin (p, linearizedShareTime Z_ref f_ref β d p) ⟨hp, le_rfl⟩
    obtain rfl : t = linearizedShareTime Z_ref f_ref β d p := le_antisymm ht_le hle
    exact ⟨hp, (isMinOn_epigraph_snd_iff Z_ref f_ref β d p).mp hmin, rfl⟩
  · rintro ⟨hp, hmin, rfl⟩
    exact ⟨⟨hp, le_rfl⟩, (isMinOn_epigraph_snd_iff Z_ref f_ref β d p).mpr hmin⟩

end ShareEpigraph

section MatrixEpigraph

variable [DecidableEq H_idx] [DecidableEq K_idx]

/-- Inner product `(A d)ᵀ p` equals `∑_{idx ∈ F} β_{idx} * d_{idx.1} * p_{idx}`. -/
theorem dotProduct_demandPathMatrix_mulVec (β : PathIndex H_idx K_idx R → ℝ)
    (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) :
    (demandPathMatrix β *ᵥ d) ⬝ᵥ p = ∑ idx : PathIndex H_idx K_idx R, β idx * d idx.1 * p idx := by
  simp [dotProduct]

/-- Nested triple-sum expansion `(A d)ᵀ p = ∑_h ∑_k ∑_{r ∈ R_k} β_{hkr} d_{hk} p_{hkr}`. -/
theorem dotProduct_demandPathMatrix_mulVec_eq_nested_sum (β : PathIndex H_idx K_idx R → ℝ)
    (d : H_idx × K_idx → ℝ) (p : PathIndex H_idx K_idx R → ℝ) :
    (demandPathMatrix β *ᵥ d) ⬝ᵥ p =
      ∑ h : H_idx, ∑ k : K_idx, ∑ r : R k, β ⟨(h, k), r⟩ * d (h, k) * p ⟨(h, k), r⟩ := by
  rw [dotProduct_demandPathMatrix_mulVec, sum_pathIndex]

variable (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)

/-- Decomposition of `linearizedShareTime` via `(A d)ᵀ p` and `∑ β_{idx} f̃_{idx}`. -/
theorem linearizedShareTime_eq_dotProduct_sub (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) :
    linearizedShareTime Z_ref f_ref β d p =
      Z_ref + (demandPathMatrix β *ᵥ d) ⬝ᵥ p -
        ∑ idx : PathIndex H_idx K_idx R, β idx * f_ref idx := by
  rw [linearizedShareTime, dotProduct_demandPathMatrix_mulVec]
  have hsub : ∀ idx : PathIndex H_idx K_idx R,
      β idx * (d idx.1 * p idx - f_ref idx) =
        β idx * d idx.1 * p idx - β idx * f_ref idx := fun _ ↦ by ring
  simp_rw [hsub, Finset.sum_sub_distrib]; ring

/-- Equivalence between `Ẑ(p) ≤ t` and the matrix epigraph inequality `(A d)ᵀ p ≤ b`. -/
theorem linearizedShareTime_le_iff_dotProduct_le (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (t : ℝ) :
    linearizedShareTime Z_ref f_ref β d p ≤ t ↔
      (demandPathMatrix β *ᵥ d) ⬝ᵥ p ≤ epigraphRHS Z_ref f_ref β t := by
  rw [linearizedShareTime_eq_dotProduct_sub, epigraphRHS]
  constructor <;> intro h <;> linarith

/-- Matrix-form epigraph minimization equivalence using `(demandPathMatrix β *ᵥ d) ⬝ᵥ p ≤
epigraphRHS Z_ref f_ref β t`. -/
theorem matrixEpigraph_feasible_and_isMinOn_iff (d : H_idx × K_idx → ℝ)
    (p : PathIndex H_idx K_idx R → ℝ) (t : ℝ) :
    ((ValidPathShares R p ∧
        (demandPathMatrix β *ᵥ d) ⬝ᵥ p ≤ epigraphRHS Z_ref f_ref β t) ∧
      IsMinOn Prod.snd
        {pt : (PathIndex H_idx K_idx R → ℝ) × ℝ |
          ValidPathShares R pt.1 ∧
            (demandPathMatrix β *ᵥ d) ⬝ᵥ pt.1 ≤ epigraphRHS Z_ref f_ref β pt.2} (p, t)) ↔
      (ValidPathShares R p ∧
        IsMinOn (linearizedShareTime Z_ref f_ref β d) {q | ValidPathShares R q} p ∧
        t = linearizedShareTime Z_ref f_ref β d p) := by
  have hset :
      {pt : (PathIndex H_idx K_idx R → ℝ) × ℝ |
          ValidPathShares R pt.1 ∧
            (demandPathMatrix β *ᵥ d) ⬝ᵥ pt.1 ≤ epigraphRHS Z_ref f_ref β pt.2} =
        {pt : (PathIndex H_idx K_idx R → ℝ) × ℝ |
          ValidPathShares R pt.1 ∧ linearizedShareTime Z_ref f_ref β d pt.1 ≤ pt.2} := by
    ext ⟨q, s⟩; simp only [Set.mem_ofPred_eq, linearizedShareTime_le_iff_dotProduct_le]
  rw [hset, ← linearizedShareTime_le_iff_dotProduct_le, epigraph_feasible_and_isMinOn_iff]

end MatrixEpigraph

end FiniteEpigraph

end EpigraphReformulation

end Papers.arxiv_2201_01437
