module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvin Drent, Poulad Moradi, Joachim Arts,
   "Efficient Emission Reduction Through Dynamic Supply Mode Selection", arXiv:2207.11099,
   https://arxiv.org/abs/2207.11099, DOI: https://doi.org/10.1016/j.ejor.2023.06.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dynamic Supply Mode Selection: Dual-Index Inventory Model and NTM Emissions

Formalizes the multi-product dual-mode inventory control model, Network for Transport Measures
(NTM) unit carbon emission formulas, and discrete-time dual-index sample-path identities from
Section 3 and Appendix A of Melvin Drent, Poulad Moradi, and Joachim Arts, "Efficient Emission
Reduction Through Dynamic Supply Mode Selection" (`arXiv:2207.11099`).

## Main declarations
- `TransportMode`, `ProductSpec`, `AssortmentSpec`: available transport modes `{fast, slow}`,
  product cost/lead-time/holding/backorder/emission parameters, and multi-product assortment
  specifications with an assortment-wide carbon cap.
- `ntmUnitEmission`, `seaUnitEmission`, `airUnitEmission`, `roadUnitEmission`,
  `IsAssortmentType1`, `IsAssortmentType2`, `IsAssortmentType3`: NTM unit carbon emission
  structure and the three industry assortment regimes.
- `dualIndexStep`, `fastOrderFromState`, `slowOrderFromState`, `dualIndexOrbit`,
  `sum_dualIndexStep_eq`, `cesaro_slowOrder_eq`, `cesaro_fastOrder_add_slowOrder_eq`:
  Markovian reduced pipeline transition, conservation of base-stock difference `Δ`, and
  finite-horizon Cesàro order identities.
- `netInventorySeq`, `fastInvPos`, `slowInvPos`, `overshootSeq`, `fastOrderSeq`, `slowOrderSeq`,
  `netInventorySeq_eq_sub`, `overshoot_add_slowOrders_eq_diff`, `overshoot_indep_baseStockFast`,
  `fastOrder_indep_baseStockFast`, `slowOrder_indep_baseStockFast`: full discrete-time inventory
  trajectory, net-inventory representation in terms of lagged overshoot, and sample-path
  invariance with respect to `S_f`.
- `GeneralSlowRule`: general information-state slow-mode ordering policies preserving sample-path
  invariance in `S_f`.

## Source correspondence
- `main.tex`, Section 3, Section 3.1: `TransportMode`, `ProductSpec`, `AssortmentSpec`.
- `main.tex`, Equation (1) and Appendix A (Equations (5)–(7)):
  `ntmUnitEmission`, `seaUnitEmission`, `airUnitEmission`, `roadUnitEmission`.
- `main.tex`, Section 3.2, Equation (3),
  Equation (4), Lemma 1 (sample-path part),
  and general slow-mode rules (lines 499–501): `dualIndexStep`, `netInventorySeq_eq_sub`,
  `sum_dualIndexStep_eq`, `overshoot_add_slowOrders_eq_diff`, `overshoot_indep_baseStockFast`,
  `fastOrder_indep_baseStockFast`, `slowOrder_indep_baseStockFast`, `cesaro_slowOrder_eq`,
  `cesaro_fastOrder_add_slowOrder_eq`, `GeneralSlowRule`.

## Formalization Notes
- `ProductSpec` requires `leadFast < leadSlow` so that the lead-time difference
  `l_j = l_{j,s} - l_{j,f} ≥ 1` is strictly positive, as implicitly required by division by `l_j`
  in `main.tex` (line 494) and by the distinct fast/slow mode assumption (line 288).
- In `GeneralSlowRule.step` and `GeneralSlowRule.fastOrderSeq` (`main.tex`, lines 499–501),
  when `l = 1`, there are no past slow orders in the state vector `(O^t_j)`, so the slow order
  entering the fast inventory position in period `t + 1` is `rule.slowOrder x` rather than
  `x (lastStateIdx l)`.
-/

namespace Papers.arxiv_2207_11099

public section

/-! ### Section 3.1: Transport Modes, Product Specifications, and Assortments -/

/-- The two available transport modes `M = {f, s}`: fast (`fast`) and slow (`slow`). -/
inductive TransportMode where
  | fast
  | slow
  deriving DecidableEq, Repr

instance : Fintype TransportMode where
  elems := {.fast, .slow}
  complete
    | .fast => by simp
    | .slow => by simp

@[simp] theorem card_transportMode : Fintype.card TransportMode = 2 := rfl

@[simp] theorem sum_transportMode (f : TransportMode → ℝ) :
    ∑ m : TransportMode, f m = f .fast + f .slow := by
  rw [show (Finset.univ : Finset TransportMode) = {.fast, .slow} from rfl]
  simp

/-- Single-product operational and environmental parameters. -/
structure ProductSpec where
  /-- Unit ordering/transport cost `c_{j,f} ≥ 0` on the fast transport mode. -/
  costFast : ℝ
  /-- Unit ordering/transport cost `c_{j,s} ≥ 0` on the slow transport mode. -/
  costSlow : ℝ
  costFast_nonneg : 0 ≤ costFast
  costSlow_nonneg : 0 ≤ costSlow
  /-- Deterministic replenishment lead time `l_{j,f} ∈ ℕ` on the fast mode. -/
  leadFast : ℕ
  /-- Deterministic replenishment lead time `l_{j,s} ∈ ℕ` on the slow mode. -/
  leadSlow : ℕ
  leadFast_lt_leadSlow : leadFast < leadSlow
  /-- Per-unit holding cost `h_j > 0` per period. -/
  holdingCost : ℝ
  holdingCost_pos : 0 < holdingCost
  /-- Per-unit backorder penalty cost `p_j > 0` per period. -/
  penaltyCost : ℝ
  penaltyCost_pos : 0 < penaltyCost
  /-- Unit carbon emission `e_{j,f} ≥ 0` on the fast mode. -/
  emissionFast : ℝ
  /-- Unit carbon emission `e_{j,s} ≥ 0` on the slow mode. -/
  emissionSlow : ℝ
  emissionFast_nonneg : 0 ≤ emissionFast
  emissionSlow_nonneg : 0 ≤ emissionSlow

/-- Lead-time difference `l_j = l_{j,s} - l_{j,f}` between slow and fast modes. -/
def ProductSpec.leadDiff (p : ProductSpec) : ℕ := p.leadSlow - p.leadFast

theorem ProductSpec.leadDiff_def (p : ProductSpec) :
    p.leadDiff = p.leadSlow - p.leadFast := ProductSpec.leadDiff.eq_1 p

theorem ProductSpec.one_le_leadDiff (p : ProductSpec) : 1 ≤ p.leadDiff := by
  rw [ProductSpec.leadDiff_def]; exact Nat.sub_pos_of_lt p.leadFast_lt_leadSlow

theorem ProductSpec.leadDiff_pos (p : ProductSpec) : 0 < p.leadDiff := p.one_le_leadDiff

instance (p : ProductSpec) : NeZero p.leadDiff := ⟨Nat.ne_of_gt p.leadDiff_pos⟩

theorem ProductSpec.leadFast_add_leadDiff (p : ProductSpec) :
    p.leadFast + p.leadDiff = p.leadSlow := by
  rw [ProductSpec.leadDiff_def]; exact Nat.add_sub_of_le (Nat.le_of_lt p.leadFast_lt_leadSlow)

/-- Unit transport cost `c_{j,m}` indexed by `TransportMode`. -/
def ProductSpec.cost (p : ProductSpec) : TransportMode → ℝ
  | .fast => p.costFast
  | .slow => p.costSlow

@[simp] theorem ProductSpec.cost_fast (p : ProductSpec) :
    p.cost .fast = p.costFast := ProductSpec.cost.eq_1 p

@[simp] theorem ProductSpec.cost_slow (p : ProductSpec) :
    p.cost .slow = p.costSlow := ProductSpec.cost.eq_2 p

theorem ProductSpec.cost_nonneg (p : ProductSpec) : ∀ m : TransportMode, 0 ≤ p.cost m :=
  fun | .fast => p.costFast_nonneg | .slow => p.costSlow_nonneg

/-- Deterministic lead time `l_{j,m}` indexed by `TransportMode`. -/
def ProductSpec.leadTime (p : ProductSpec) : TransportMode → ℕ
  | .fast => p.leadFast
  | .slow => p.leadSlow

@[simp] theorem ProductSpec.leadTime_fast (p : ProductSpec) :
    p.leadTime .fast = p.leadFast := ProductSpec.leadTime.eq_1 p

@[simp] theorem ProductSpec.leadTime_slow (p : ProductSpec) :
    p.leadTime .slow = p.leadSlow := ProductSpec.leadTime.eq_2 p

/-- Unit carbon emission `e_{j,m}` indexed by `TransportMode`. -/
def ProductSpec.emission (p : ProductSpec) : TransportMode → ℝ
  | .fast => p.emissionFast
  | .slow => p.emissionSlow

@[simp] theorem ProductSpec.emission_fast (p : ProductSpec) :
    p.emission .fast = p.emissionFast := ProductSpec.emission.eq_1 p

@[simp] theorem ProductSpec.emission_slow (p : ProductSpec) :
    p.emission .slow = p.emissionSlow := ProductSpec.emission.eq_2 p

theorem ProductSpec.emission_nonneg (p : ProductSpec) : ∀ m : TransportMode, 0 ≤ p.emission m :=
  fun | .fast => p.emissionFast_nonneg | .slow => p.emissionSlow_nonneg

/-- Multi-product assortment specification with assortment-wide carbon cap `E^{max} ≥ 0`. -/
structure AssortmentSpec (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J] where
  /-- Product parameters for each item `j ∈ J`. -/
  product : J → ProductSpec
  /-- Maximum allowable long-run average carbon emissions `E^{max} ≥ 0`. -/
  emissionCap : ℝ
  emissionCap_nonneg : 0 ≤ emissionCap

/-! ### Equation (1) & Appendix A: NTM Unit Carbon Emissions and Assortment Types -/

/-- NTM unit carbon emission formula `e_{j,m} = w_j (a_m + d_{j,m} b_m)`. -/
def ntmUnitEmission (weight fixedConst varConst distance : ℝ) : ℝ :=
  weight * (fixedConst + distance * varConst)

theorem ntmUnitEmission_def (weight fixedConst varConst distance : ℝ) :
    ntmUnitEmission weight fixedConst varConst distance =
      weight * (fixedConst + distance * varConst) := by unfold ntmUnitEmission; rfl

@[simp] theorem ntmUnitEmission_apply (weight fixedConst varConst distance : ℝ) :
    ntmUnitEmission weight fixedConst varConst distance =
      weight * (fixedConst + distance * varConst) := by unfold ntmUnitEmission; rfl

theorem ntmUnitEmission_nonneg {weight fixedConst varConst distance : ℝ}
    (hw : 0 ≤ weight) (ha : 0 ≤ fixedConst) (hb : 0 ≤ varConst) (hd : 0 ≤ distance) :
    0 ≤ ntmUnitEmission weight fixedConst varConst distance := by
  rw [ntmUnitEmission_def]; exact mul_nonneg hw (add_nonneg ha (mul_nonneg hd hb))

theorem ntmUnitEmission_pos {weight fixedConst varConst distance : ℝ}
    (hw : 0 < weight) (ha : 0 ≤ fixedConst) (hb : 0 < varConst) (hd : 0 < distance) :
    0 < ntmUnitEmission weight fixedConst varConst distance := by
  rw [ntmUnitEmission_def]; exact mul_pos hw (add_pos_of_nonneg_of_pos ha (mul_pos hd hb))

theorem ntmUnitEmission_mono_weight {w₁ w₂ fixedConst varConst distance : ℝ}
    (hw : w₁ ≤ w₂) (ha : 0 ≤ fixedConst) (hb : 0 ≤ varConst) (hd : 0 ≤ distance) :
    ntmUnitEmission w₁ fixedConst varConst distance ≤
      ntmUnitEmission w₂ fixedConst varConst distance := by
  rw [ntmUnitEmission_def, ntmUnitEmission_def]
  exact mul_le_mul_of_nonneg_right hw (add_nonneg ha (mul_nonneg hd hb))

theorem ntmUnitEmission_mono_distance {weight fixedConst varConst d₁ d₂ : ℝ}
    (hw : 0 ≤ weight) (hb : 0 ≤ varConst) (hd : d₁ ≤ d₂) :
    ntmUnitEmission weight fixedConst varConst d₁ ≤
      ntmUnitEmission weight fixedConst varConst d₂ := by
  rw [ntmUnitEmission_def, ntmUnitEmission_def]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hd hb) fixedConst) hw

/-- Container ship NTM emission `e_{sea} = w (1.996 × 10^{-5} d)`. -/
def seaUnitEmission (weight distance : ℝ) : ℝ :=
  ntmUnitEmission weight 0 1.996e-5 distance

theorem seaUnitEmission_def (weight distance : ℝ) :
    seaUnitEmission weight distance = ntmUnitEmission weight 0 1.996e-5 distance := by
  unfold seaUnitEmission; rfl

@[simp] theorem seaUnitEmission_apply (weight distance : ℝ) :
    seaUnitEmission weight distance = weight * (1.996e-5 * distance) := by
  rw [seaUnitEmission_def, ntmUnitEmission_def]; ring

theorem seaUnitEmission_pos {weight distance : ℝ} (hw : 0 < weight) (hd : 0 < distance) :
    0 < seaUnitEmission weight distance := by rw [seaUnitEmission_apply]; positivity

/-- Air cargo NTM emission `e_{air} = w (1.525 × 10^{-1} + 4.938 × 10^{-4} d)`. -/
def airUnitEmission (weight distance : ℝ) : ℝ :=
  ntmUnitEmission weight 1.525e-1 4.938e-4 distance

theorem airUnitEmission_def (weight distance : ℝ) :
    airUnitEmission weight distance = ntmUnitEmission weight 1.525e-1 4.938e-4 distance := by
  unfold airUnitEmission; rfl

@[simp] theorem airUnitEmission_apply (weight distance : ℝ) :
    airUnitEmission weight distance = weight * (1.525e-1 + distance * 4.938e-4) := by
  rw [airUnitEmission_def, ntmUnitEmission_def]

theorem airUnitEmission_pos {weight distance : ℝ} (hw : 0 < weight) (hd : 0 < distance) :
    0 < airUnitEmission weight distance :=
  ntmUnitEmission_pos hw (by norm_num) (by norm_num) hd

/-- Road truck NTM emission `e_{road} = w (3.214 × 10^{-4} + 4.836 × 10^{-5} d)`. -/
def roadUnitEmission (weight distance : ℝ) : ℝ :=
  ntmUnitEmission weight 3.214e-4 4.836e-5 distance

theorem roadUnitEmission_def (weight distance : ℝ) :
    roadUnitEmission weight distance = ntmUnitEmission weight 3.214e-4 4.836e-5 distance := by
  unfold roadUnitEmission; rfl

@[simp] theorem roadUnitEmission_apply (weight distance : ℝ) :
    roadUnitEmission weight distance = weight * (3.214e-4 + distance * 4.836e-5) := by
  rw [roadUnitEmission_def, ntmUnitEmission_def]

theorem roadUnitEmission_pos {weight distance : ℝ} (hw : 0 < weight) (hd : 0 < distance) :
    0 < roadUnitEmission weight distance :=
  ntmUnitEmission_pos hw (by norm_num) (by norm_num) hd

/-- On the Vietnam–Rotterdam apparel lane (`17,798 km` sea vs `10,073 km` air), sea emits strictly
less per unit weight than air. -/
theorem seaUnitEmission_lt_airUnitEmission_vietnam_rotterdam {w : ℝ} (hw : 0 < w) :
    seaUnitEmission w 17798 < airUnitEmission w 10073 := by
  rw [seaUnitEmission_apply, airUnitEmission_apply]; nlinarith

/-- On the industrial lanes (`633 km` Stuttgart road vs `19,492 km` Shanghai sea), road emits
strictly less per unit weight than sea. -/
theorem roadUnitEmission_lt_seaUnitEmission_stuttgart_shanghai {w : ℝ} (hw : 0 < w) :
    roadUnitEmission w 633 < seaUnitEmission w 19492 := by
  rw [roadUnitEmission_apply, seaUnitEmission_apply]; nlinarith

/-- Assortment type 1: for every product, the slow mode emits at most as much as the fast mode. -/
def IsAssortmentType1 {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) : Prop :=
  ∀ j : J, (A.product j).emissionSlow ≤ (A.product j).emissionFast

theorem IsAssortmentType1_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType1 A =
      ∀ j : J, (A.product j).emissionSlow ≤ (A.product j).emissionFast :=
  IsAssortmentType1.eq_1 A

@[simp] theorem IsAssortmentType1_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType1 A ↔ ∀ j : J, (A.product j).emissionSlow ≤ (A.product j).emissionFast := by
  rw [IsAssortmentType1_def A]

/-- Assortment type 2: for every product, the fast mode emits at most as much as the slow mode. -/
def IsAssortmentType2 {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) : Prop :=
  ∀ j : J, (A.product j).emissionFast ≤ (A.product j).emissionSlow

theorem IsAssortmentType2_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType2 A =
      ∀ j : J, (A.product j).emissionFast ≤ (A.product j).emissionSlow :=
  IsAssortmentType2.eq_1 A

@[simp] theorem IsAssortmentType2_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType2 A ↔ ∀ j : J, (A.product j).emissionFast ≤ (A.product j).emissionSlow := by
  rw [IsAssortmentType2_def A]

/-- Assortment type 3: mixed assortment containing both a product with `e_{j,s} < e_{j,f}` and a
product with `e_{j,f} < e_{j,s}`. -/
def IsAssortmentType3 {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) : Prop :=
  (∃ j : J, (A.product j).emissionSlow < (A.product j).emissionFast) ∧
    (∃ j : J, (A.product j).emissionFast < (A.product j).emissionSlow)

theorem IsAssortmentType3_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType3 A =
      ((∃ j : J, (A.product j).emissionSlow < (A.product j).emissionFast) ∧
        (∃ j : J, (A.product j).emissionFast < (A.product j).emissionSlow)) :=
  IsAssortmentType3.eq_1 A

@[simp] theorem IsAssortmentType3_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : AssortmentSpec J) :
    IsAssortmentType3 A ↔
      ((∃ j : J, (A.product j).emissionSlow < (A.product j).emissionFast) ∧
        (∃ j : J, (A.product j).emissionFast < (A.product j).emissionSlow)) := by
  rw [IsAssortmentType3_def A]

theorem not_isAssortmentType1_of_isAssortmentType3 {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {A : AssortmentSpec J} (h3 : IsAssortmentType3 A) :
    ¬ IsAssortmentType1 A := by
  intro h1; rcases h3.2 with ⟨j, hj⟩; exact not_lt_of_ge (h1 j) hj

theorem not_isAssortmentType2_of_isAssortmentType3 {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {A : AssortmentSpec J} (h3 : IsAssortmentType3 A) :
    ¬ IsAssortmentType2 A := by
  intro h2; rcases h3.1 with ⟨j, hj⟩; exact not_lt_of_ge (h2 j) hj

/-- Canonical benchmark apparel product (`l_f = 0`, `l_s = 3`, Vietnam–Rotterdam NTM emissions). -/
@[expose] def apparelBenchmarkProduct : ProductSpec where
  costFast := 6.75
  costSlow := 0
  costFast_nonneg := by norm_num
  costSlow_nonneg := le_rfl
  leadFast := 0
  leadSlow := 3
  leadFast_lt_leadSlow := by decide
  holdingCost := 1
  holdingCost_pos := zero_lt_one
  penaltyCost := 9
  penaltyCost_pos := by norm_num
  emissionFast := airUnitEmission 1 10073
  emissionSlow := seaUnitEmission 1 17798
  emissionFast_nonneg := le_of_lt (airUnitEmission_pos zero_lt_one (by norm_num))
  emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num))

/-- Canonical benchmark industrial product (`l_f = 0`, `l_s = 3`, Stuttgart/Shanghai NTM). -/
@[expose] def industrialBenchmarkProduct : ProductSpec where
  costFast := 6.75
  costSlow := 0
  costFast_nonneg := by norm_num
  costSlow_nonneg := le_rfl
  leadFast := 0
  leadSlow := 3
  leadFast_lt_leadSlow := by decide
  holdingCost := 1
  holdingCost_pos := zero_lt_one
  penaltyCost := 9
  penaltyCost_pos := by norm_num
  emissionFast := roadUnitEmission 1 633
  emissionSlow := seaUnitEmission 1 19492
  emissionFast_nonneg := le_of_lt (roadUnitEmission_pos zero_lt_one (by norm_num))
  emissionSlow_nonneg := le_of_lt (seaUnitEmission_pos zero_lt_one (by norm_num))

/-- Non-degenerate two-product Type 3 assortment combining apparel and industrial products. -/
@[expose] def mixedBenchmarkAssortment : AssortmentSpec (Fin 2) where
  product := ![apparelBenchmarkProduct, industrialBenchmarkProduct]
  emissionCap := 100
  emissionCap_nonneg := by norm_num

theorem isAssortmentType3_mixedBenchmarkAssortment :
    IsAssortmentType3 mixedBenchmarkAssortment := by
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
  · exact seaUnitEmission_lt_airUnitEmission_vietnam_rotterdam zero_lt_one
  · exact roadUnitEmission_lt_seaUnitEmission_stuttgart_shanghai zero_lt_one

/-! ### Section 3.2: Reduced Pipeline State, Dual-Index Transition, and Cesàro Identities -/

/-- Final index `l - 1` of `Fin l` when `l ≥ 1` (`[NeZero l]`). -/
def lastStateIdx (l : ℕ) [NeZero l] : Fin l :=
  ⟨l - 1, Nat.sub_lt (NeZero.pos l) Nat.one_pos⟩

theorem lastStateIdx_def (l : ℕ) [NeZero l] :
    lastStateIdx l = ⟨l - 1, Nat.sub_lt (NeZero.pos l) Nat.one_pos⟩ := by
  unfold lastStateIdx; rfl

@[simp] theorem val_lastStateIdx (l : ℕ) [NeZero l] : (lastStateIdx l).val = l - 1 := by
  rw [lastStateIdx_def]

@[simp] theorem lastStateIdx_succ (m : ℕ) : lastStateIdx (m + 1) = Fin.last m := by
  ext; simp

/-- Fast-mode order quantity `(d - y_0 - y_{l-1})^+` from reduced pipeline state `y : Fin l → ℝ`. -/
def fastOrderFromState {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) : ℝ :=
  max 0 (d - y 0 - y (lastStateIdx l))

theorem fastOrderFromState_def {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    fastOrderFromState d y = max 0 (d - y 0 - y (lastStateIdx l)) := by
  unfold fastOrderFromState; rfl

@[simp] theorem fastOrderFromState_apply {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    fastOrderFromState d y = max 0 (d - y 0 - y (lastStateIdx l)) := by
  rw [fastOrderFromState_def]

theorem fastOrderFromState_nonneg {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    0 ≤ fastOrderFromState d y :=
  le_max_left 0 _

/-- Slow-mode order quantity `min(d, y_0 + y_{l-1})` from reduced pipeline state `y : Fin l → ℝ`. -/
def slowOrderFromState {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) : ℝ :=
  min d (y 0 + y (lastStateIdx l))

theorem slowOrderFromState_def {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    slowOrderFromState d y = min d (y 0 + y (lastStateIdx l)) := by
  unfold slowOrderFromState; rfl

@[simp] theorem slowOrderFromState_apply {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    slowOrderFromState d y = min d (y 0 + y (lastStateIdx l)) := by
  rw [slowOrderFromState_def]

theorem slowOrderFromState_nonneg {l : ℕ} [NeZero l] {d : ℝ} {y : Fin l → ℝ}
    (hd : 0 ≤ d) (hy : 0 ≤ y 0 + y (lastStateIdx l)) :
    0 ≤ slowOrderFromState d y :=
  le_min hd hy

/-- Total order placed in a period under the dual-index policy equals realized demand `d`. -/
theorem fastOrderFromState_add_slowOrderFromState {l : ℕ} [NeZero l] (d : ℝ) (y : Fin l → ℝ) :
    fastOrderFromState d y + slowOrderFromState d y = d := by
  rw [fastOrderFromState_apply, slowOrderFromState_apply]
  rcases le_total d (y 0 + y (lastStateIdx l)) with hle | hge
  · have hmax : max 0 (d - y 0 - y (lastStateIdx l)) = 0 := max_eq_left (by linarith)
    have hmin : min d (y 0 + y (lastStateIdx l)) = d := min_eq_left hle
    linarith
  · have hmax : max 0 (d - y 0 - y (lastStateIdx l)) = d - y 0 - y (lastStateIdx l) :=
      max_eq_right (by linarith)
    have hmin : min d (y 0 + y (lastStateIdx l)) = y 0 + y (lastStateIdx l) := min_eq_right hge
    linarith

/-- One-step Markovian update of the reduced dual-index pipeline state
`y = (O^t, Q_s^t, Q_s^{t-1}, ..., Q_s^{t-l+2}) ∈ ℝ^l` under demand `d`. -/
def dualIndexStep {l : ℕ} [NeZero l] (_Δ d : ℝ) (y : Fin l → ℝ) : Fin l → ℝ :=
  fun r ↦
    if hr0 : r.val = 0 then
      if _hl1 : l = 1 then y 0
      else max 0 (y 0 - d + y (lastStateIdx l))
    else if _hr1 : r.val = 1 then
      min d (y 0 + y (lastStateIdx l))
    else
      y ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩

theorem dualIndexStep_def {l : ℕ} [NeZero l] (Δ d : ℝ) (y : Fin l → ℝ) :
    dualIndexStep Δ d y = fun r ↦
      if hr0 : r.val = 0 then
        if _hl1 : l = 1 then y 0
        else max 0 (y 0 - d + y (lastStateIdx l))
      else if _hr1 : r.val = 1 then
        min d (y 0 + y (lastStateIdx l))
      else
        y ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩ := by
  unfold dualIndexStep; rfl

@[simp] theorem dualIndexStep_zero_of_two_le {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    (Δ d : ℝ) (y : Fin l → ℝ) :
    dualIndexStep Δ d y 0 = max 0 (y 0 - d + y (lastStateIdx l)) := by
  have hl1 : l ≠ 1 := by omega
  simp [dualIndexStep_def, hl1]

@[simp] theorem dualIndexStep_one {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    (Δ d : ℝ) (y : Fin l → ℝ) :
    dualIndexStep Δ d y ⟨1, hl⟩ = min d (y 0 + y (lastStateIdx l)) := by
  simp [dualIndexStep_def]

@[simp] theorem dualIndexStep_succ {l : ℕ} [NeZero l] (Δ d : ℝ) (y : Fin l → ℝ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrl : r + 1 < l) :
    dualIndexStep Δ d y ⟨r + 1, hrl⟩ = y ⟨r, Nat.lt_of_succ_lt hrl⟩ := by
  have h0 : r + 1 ≠ 0 := by omega
  have h1 : r + 1 ≠ 1 := by omega
  simp only [dualIndexStep_def, h0, ↓reduceDIte, h1, Nat.add_sub_cancel]

private theorem max_add_min_shift (a b d : ℝ) :
    max 0 (a - d + b) + min d (a + b) = a + b := by
  rcases le_total d (a + b) with hle | hge
  · rw [max_eq_right (by linarith), min_eq_left hle]
    ring
  · rw [max_eq_left (by linarith), min_eq_right hge]
    ring

/-- **Equation (4)**: the reduced pipeline state sum
`O^t + ∑_{k=0}^{l_j - 1} Q_s^{t-k} = Δ` is preserved by `dualIndexStep`. -/
theorem sum_dualIndexStep_eq {l : ℕ} [NeZero l] (Δ d : ℝ) (y : Fin l → ℝ)
    (hsum : ∑ r, y r = Δ) :
    ∑ r, dualIndexStep Δ d y r = Δ := by
  rcases Nat.eq_zero_or_pos (l - 1) with h0 | hpos
  · have hl1 : l = 1 := by have := NeZero.pos l; omega
    subst hl1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dualIndexStep_def,
      ↓reduceDIte] at hsum ⊢
    exact hsum
  · have hl2 : 2 ≤ l := by omega
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hlast_eq : lastStateIdx (m + 2) = (Fin.last m).succ := by
      ext; simp
    have h0 : dualIndexStep Δ d y 0 = max 0 (y 0 - d + y (lastStateIdx (m + 2))) :=
      dualIndexStep_zero_of_two_le hl2 Δ d y
    have h1 : dualIndexStep Δ d y (0 : Fin (m + 1)).succ =
        min d (y 0 + y (lastStateIdx (m + 2))) :=
      dualIndexStep_one hl2 Δ d y
    have htail : ∀ i : Fin m, dualIndexStep Δ d y i.succ.succ = y i.castSucc.succ := by
      intro i
      exact dualIndexStep_succ Δ d y (by omega) (by omega)
    rw [h0, h1]
    simp_rw [htail]
    have hsum' : y 0 + (∑ i : Fin m, y i.castSucc.succ) + y (Fin.last m).succ = Δ := by
      rw [← hsum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      ring
    rw [hlast_eq]
    linarith [max_add_min_shift (y 0) (y (Fin.last m).succ) d]

/-- Componentwise nonnegativity is preserved by `dualIndexStep` under nonnegative demand. -/
theorem dualIndexStep_nonneg {l : ℕ} [NeZero l] {Δ d : ℝ} (hd : 0 ≤ d)
    {y : Fin l → ℝ} (hy : ∀ r, 0 ≤ y r) (r : Fin l) :
    0 ≤ dualIndexStep Δ d y r := by
  rw [dualIndexStep_def]; dsimp only; split_ifs with hr0 hl1 hr1
  · exact hy 0
  · exact le_max_left 0 _
  · exact le_min hd (add_nonneg (hy 0) (hy (lastStateIdx l)))
  · exact hy _

/-- Every coordinate of `dualIndexStep Δ d y` is bounded above by `Δ`. -/
theorem dualIndexStep_le {l : ℕ} [NeZero l] {Δ d : ℝ} (hd : 0 ≤ d)
    {y : Fin l → ℝ} (hy : ∀ r, 0 ≤ y r) (hsum : ∑ r, y r = Δ) (r : Fin l) :
    dualIndexStep Δ d y r ≤ Δ := by
  have hnonneg : ∀ s, 0 ≤ dualIndexStep Δ d y s := dualIndexStep_nonneg hd hy
  calc
    dualIndexStep Δ d y r ≤ ∑ s, dualIndexStep Δ d y s :=
      Finset.single_le_sum (fun s _ ↦ hnonneg s) (Finset.mem_univ r)
    _ = Δ := sum_dualIndexStep_eq Δ d y hsum

/-- Sample-path orbit `t ↦ y^{(t)}` generated by iterating `dualIndexStep`. -/
def dualIndexOrbit {l : ℕ} [NeZero l] (Δ : ℝ) (d : ℕ → ℝ) (y₀ : Fin l → ℝ) :
    ℕ → Fin l → ℝ
  | 0 => y₀
  | t + 1 => dualIndexStep Δ (d t) (dualIndexOrbit Δ d y₀ t)

@[simp] theorem dualIndexOrbit_zero {l : ℕ} [NeZero l] (Δ : ℝ) (d : ℕ → ℝ) (y₀ : Fin l → ℝ) :
    dualIndexOrbit Δ d y₀ 0 = y₀ := by simp [dualIndexOrbit]

@[simp] theorem dualIndexOrbit_succ {l : ℕ} [NeZero l] (Δ : ℝ) (d : ℕ → ℝ) (y₀ : Fin l → ℝ)
    (t : ℕ) :
    dualIndexOrbit Δ d y₀ (t + 1) = dualIndexStep Δ (d t) (dualIndexOrbit Δ d y₀ t) := by
  simp [dualIndexOrbit]

theorem sum_dualIndexOrbit_eq {l : ℕ} [NeZero l] (Δ : ℝ) (d : ℕ → ℝ) {y₀ : Fin l → ℝ}
    (hsum : ∑ r, y₀ r = Δ) (t : ℕ) : ∑ r, dualIndexOrbit Δ d y₀ t r = Δ := by
  induction t with
  | zero => exact hsum
  | succ t ih => exact sum_dualIndexStep_eq Δ (d t) (dualIndexOrbit Δ d y₀ t) ih

theorem dualIndexOrbit_nonneg {l : ℕ} [NeZero l] (Δ : ℝ) {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    {y₀ : Fin l → ℝ} (hy₀ : ∀ r, 0 ≤ y₀ r) (t : ℕ) (r : Fin l) :
    0 ≤ dualIndexOrbit Δ d y₀ t r := by
  induction t generalizing r with
  | zero => exact hy₀ r
  | succ t ih => exact dualIndexStep_nonneg (hd t) ih r

theorem dualIndexOrbit_le {l : ℕ} [NeZero l] (Δ : ℝ) {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    {y₀ : Fin l → ℝ} (hy₀ : ∀ r, 0 ≤ y₀ r) (hsum : ∑ r, y₀ r = Δ) (t : ℕ) (r : Fin l) :
    dualIndexOrbit Δ d y₀ t r ≤ Δ := by
  cases t with
  | zero => exact (Finset.single_le_sum (fun s _ ↦ hy₀ s) (Finset.mem_univ r)).trans_eq hsum
  | succ t =>
    exact dualIndexStep_le (hd t) (dualIndexOrbit_nonneg Δ hd hy₀ t)
      (sum_dualIndexOrbit_eq Δ d hsum t) r

/-- Weighted pipeline potential `Φ(y) = ∑_{r=1}^{l-1} (l - r) y_r` used to telescope
slow-mode orders in finite-horizon Cesàro averages. -/
def pipelinePotential {l : ℕ} (y : Fin l → ℝ) : ℝ :=
  ∑ r : Fin l, if r.val = 0 then 0 else ((l - r.val : ℕ) : ℝ) * y r

theorem pipelinePotential_def {l : ℕ} (y : Fin l → ℝ) :
    pipelinePotential y =
      ∑ r : Fin l, if r.val = 0 then 0 else ((l - r.val : ℕ) : ℝ) * y r := by
  unfold pipelinePotential; rfl

theorem pipelinePotential_nonneg {l : ℕ} {y : Fin l → ℝ} (hy : ∀ r, 0 ≤ y r) :
    0 ≤ pipelinePotential y := by
  rw [pipelinePotential_def]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (hy r)

theorem pipelinePotential_le {l : ℕ} {Δ : ℝ} {y : Fin l → ℝ}
    (hy : ∀ r, 0 ≤ y r) (hsum : ∑ r, y r = Δ) :
    pipelinePotential y ≤ ((l - 1 : ℕ) : ℝ) * Δ := by
  rw [pipelinePotential_def, ← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (hy r)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hy r)

/-- One-step telescoping identity `(l - 1) Q_s^{t+1} = Δ - O^t + Φ(y') - Φ(y)` for `l ≥ 2`. -/
theorem pipelinePotential_step_sub {l : ℕ} [NeZero l] (hl : 2 ≤ l) (Δ d : ℝ) (y : Fin l → ℝ)
    (hsum : ∑ r, y r = Δ) :
    ((l - 1 : ℕ) : ℝ) * slowOrderFromState d y =
      Δ - y 0 + (pipelinePotential (dualIndexStep Δ d y) - pipelinePotential y) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rw [pipelinePotential_def, pipelinePotential_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h1 : dualIndexStep Δ d y (0 : Fin (m + 1)).succ = slowOrderFromState d y :=
    dualIndexStep_one hl Δ d y
  have htail : ∀ i : Fin m, dualIndexStep Δ d y i.succ.succ = y i.castSucc.succ := fun i ↦
    dualIndexStep_succ Δ d y (by omega) (by omega)
  rw [h1]
  simp_rw [htail]
  have hsum' : y 0 + (∑ i : Fin m, y i.castSucc.succ) + y (Fin.last m).succ = Δ := by
    rw [← hsum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]; ring
  simp only [Fin.succ_last, Nat.succ_eq_add_one, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one,
    slowOrderFromState_apply, lastStateIdx_succ, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
    Fin.succ_zero_eq_one, Nat.one_mod, one_ne_zero, Fin.val_succ, Nat.add_eq_zero_iff, and_false,
    and_self, Nat.reduceSubDiff, Fin.is_le', Nat.cast_sub, zero_add, Fin.val_castSucc,
    Fin.val_last, add_tsub_cancel_left, one_mul] at hsum' ⊢
  have hcoeff : ∀ i : Fin m, ((m + 1 - i.val : ℕ) : ℝ) * y i.castSucc.succ =
      ((m - i.val : ℕ) : ℝ) * y i.castSucc.succ + y i.castSucc.succ := by
    intro i; have hle := Nat.le_of_lt i.isLt
    rw [show m + 1 - i.val = (m - i.val) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  have hsub' : ∀ x : Fin m, ((m - x.val : ℕ) : ℝ) = (m : ℝ) - (x.val : ℝ) :=
    fun x ↦ Nat.cast_sub (Nat.le_of_lt x.isLt)
  simp_rw [hcoeff, hsub']
  rw [Finset.sum_add_distrib, ← hsum']; ring

/-- Finite-horizon Cesàro identity for slow-mode orders over `T ≥ 1` periods (`l_j = l - 1 ≥ 1`). -/
theorem cesaro_slowOrder_eq {l : ℕ} [NeZero l] (hl : 2 ≤ l) (Δ : ℝ) (d : ℕ → ℝ) (y₀ : Fin l → ℝ)
    (hsum : ∑ r, y₀ r = Δ) {T : ℕ} (hT : 1 ≤ T) :
    ((l - 1 : ℕ) : ℝ) *
        ((∑ t ∈ Finset.range T, slowOrderFromState (d t) (dualIndexOrbit Δ d y₀ t)) / T) =
      Δ - (∑ t ∈ Finset.range T, dualIndexOrbit Δ d y₀ t 0) / T +
        (pipelinePotential (dualIndexOrbit Δ d y₀ T) - pipelinePotential y₀) / T := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_step : ((l - 1 : ℕ) : ℝ) *
        (∑ t ∈ Finset.range T, slowOrderFromState (d t) (dualIndexOrbit Δ d y₀ t)) =
      (T : ℝ) * Δ - (∑ t ∈ Finset.range T, dualIndexOrbit Δ d y₀ t 0) +
        (pipelinePotential (dualIndexOrbit Δ d y₀ T) - pipelinePotential y₀) := by
    rw [Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.range T,
        ((l - 1 : ℕ) : ℝ) * slowOrderFromState (d t) (dualIndexOrbit Δ d y₀ t) =
          Δ - dualIndexOrbit Δ d y₀ t 0 + (pipelinePotential (dualIndexOrbit Δ d y₀ (t + 1)) -
            pipelinePotential (dualIndexOrbit Δ d y₀ t)) := fun t _ ↦
      pipelinePotential_step_sub hl Δ (d t) (dualIndexOrbit Δ d y₀ t)
        (sum_dualIndexOrbit_eq Δ d hsum t)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun t ↦ pipelinePotential (dualIndexOrbit Δ d y₀ t)) T]
    simp [nsmul_eq_mul]
  rw [← mul_div_assoc, div_eq_iff hT_ne, add_mul, sub_mul, div_mul_cancel₀ _ hT_ne,
    div_mul_cancel₀ _ hT_ne, mul_comm Δ (T : ℝ)]; exact hsum_step

/-- Finite-horizon Cesàro conservation: average fast orders plus average slow orders equals
average demand over any horizon `T`. -/
theorem cesaro_fastOrder_add_slowOrder_eq {l : ℕ} [NeZero l] (Δ : ℝ) (d : ℕ → ℝ)
    (y₀ : Fin l → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, fastOrderFromState (d t) (dualIndexOrbit Δ d y₀ t)) / T +
      (∑ t ∈ Finset.range T, slowOrderFromState (d t) (dualIndexOrbit Δ d y₀ t)) / T =
      (∑ t ∈ Finset.range T, d t) / T := by
  rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦
    fastOrderFromState_add_slowOrderFromState (d t) (dualIndexOrbit Δ d y₀ t)

/-! ### Section 3.2: Full Discrete-Time Inventory Trajectory & Sample-Path Identities -/

private def preFastArrivalAt (p : ProductSpec) (initFast : Fin p.leadFast → ℝ)
    (fastHist : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : k < p.leadFast then initFast ⟨k, h⟩
  else if p.leadFast = 0 then 0
  else fastHist (k - p.leadFast)

private def slowArrivalAt (p : ProductSpec) (initSlow : Fin p.leadSlow → ℝ)
    (slowHist : ℕ → ℝ) (k : ℕ) : ℝ :=
  if h : k < p.leadSlow then initSlow ⟨k, h⟩ else slowHist (k - p.leadSlow)

private def fastInvPosFromState (p : ProductSpec) (initFast : Fin p.leadFast → ℝ)
    (initSlow : Fin p.leadSlow → ℝ) (preInv : ℝ) (fastHist slowHist : ℕ → ℝ) (t : ℕ) : ℝ :=
  preInv +
    (∑ k ∈ Finset.Ico (t + 1) (t + p.leadFast), preFastArrivalAt p initFast fastHist k) +
    (∑ k ∈ Finset.Icc (t + 1) (t + p.leadFast), slowArrivalAt p initSlow slowHist k)

private def slowInvPosFromState (p : ProductSpec) (initFast : Fin p.leadFast → ℝ)
    (initSlow : Fin p.leadSlow → ℝ) (preInv : ℝ) (fastHist slowHist : ℕ → ℝ)
    (qFast : ℝ) (t : ℕ) : ℝ :=
  fastInvPosFromState p initFast initSlow preInv fastHist slowHist t + qFast +
    ∑ k ∈ Finset.Icc (t + p.leadFast + 1) (t + p.leadSlow - 1),
      slowArrivalAt p initSlow slowHist k

private def dualIndexTraj (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) :
    ℕ → ℝ × (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (initPreInv, fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 =>
    let st := dualIndexTraj p S_f Δ d initPreInv initFast initSlow t
    let ipF := fastInvPosFromState p initFast initSlow st.1 st.2.1 st.2.2 t
    let qF := max 0 (S_f - ipF)
    let ipS := slowInvPosFromState p initFast initSlow st.1 st.2.1 st.2.2 qF t
    let qS := (S_f + Δ) - ipS
    let fastHist' := Function.update st.2.1 t qF
    let slowHist' := Function.update st.2.2 t qS
    let netInv := if p.leadFast = 0 then st.1 + qF else st.1
    let preInv' := netInv - d t + preFastArrivalAt p initFast fastHist' (t + 1) +
      slowArrivalAt p initSlow slowHist' (t + 1)
    (preInv', fastHist', slowHist')

private theorem dualIndexTraj_fastHist_eq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t s : ℕ} (hs : s < t) :
    (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.1 s =
      (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (s + 1)).2.1 s := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simp only [dualIndexTraj, Function.update_of_ne (Nat.ne_of_lt hlt)]; exact ih hlt
    · rfl

private theorem dualIndexTraj_slowHist_eq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t s : ℕ} (hs : s < t) :
    (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.2 s =
      (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (s + 1)).2.2 s := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
    · simp only [dualIndexTraj, Function.update_of_ne (Nat.ne_of_lt hlt)]; exact ih hlt
    · rfl

private theorem sum_ico_shift (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    f a + ∑ k ∈ Finset.Ico (a + 1) (b + 1), f k = (∑ k ∈ Finset.Ico a b, f k) + f b := by
  have h1 : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hs1 := Finset.sum_insert (a := a) (s := Finset.Ico (a + 1) (b + 1)) (f := f) (by simp)
  have hs2 := Finset.sum_insert (a := b) (s := Finset.Ico a b) (f := f) (by simp)
  rw [← h1] at hs1; rw [← h2] at hs2; linarith

private theorem sum_icc_shift (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    f a + ∑ k ∈ Finset.Icc (a + 1) (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have h1 : Finset.Icc a (b + 1) = insert a (Finset.Icc (a + 1) (b + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hs1 := Finset.sum_insert (a := a) (s := Finset.Icc (a + 1) (b + 1)) (f := f) (by simp)
  have hs2 := Finset.sum_insert (a := b + 1) (s := Finset.Icc a b) (f := f) (by simp)
  rw [← h1] at hs1; rw [← h2] at hs2; linarith

/-- Fast inventory position `IP^t_{j,f}` in period `t` before ordering. -/
def fastInvPos (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  let st := dualIndexTraj p S_f Δ d initPreInv initFast initSlow t
  fastInvPosFromState p initFast initSlow st.1 st.2.1 st.2.2 t

/-- Fast-mode order quantity `Q^t_{j,f} = (S_{j,f} - IP^t_{j,f})^+` placed in period `t`. -/
def fastOrderSeq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  max 0 (S_f - fastInvPos p S_f Δ d initPreInv initFast initSlow t)

/-- Overshoot `O^t_j = (IP^t_{j,f} - S_{j,f})^+` in period `t`. -/
def overshootSeq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  max 0 (fastInvPos p S_f Δ d initPreInv initFast initSlow t - S_f)

/-- Slow inventory position `IP^t_{j,s}` in period `t` after placing the fast order. -/
def slowInvPos (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  let st := dualIndexTraj p S_f Δ d initPreInv initFast initSlow t
  slowInvPosFromState p initFast initSlow st.1 st.2.1 st.2.2
    (fastOrderSeq p S_f Δ d initPreInv initFast initSlow t) t

/-- Slow-mode order quantity `Q^t_{j,s} = (S_{j,f} + Δ) - IP^t_{j,s}` placed in period `t`. -/
def slowOrderSeq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  (S_f + Δ) - slowInvPos p S_f Δ d initPreInv initFast initSlow t

/-- Post-order net inventory level `I^t_j` in period `t` before demand `d_t` is realized. -/
def netInventorySeq (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) : ℝ :=
  let st := dualIndexTraj p S_f Δ d initPreInv initFast initSlow t
  if p.leadFast = 0 then st.1 + fastOrderSeq p S_f Δ d initPreInv initFast initSlow t else st.1

theorem fastInvPos_zero (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) :
    fastInvPos p S_f Δ d initPreInv initFast initSlow 0 =
      initPreInv +
        (∑ k : Fin p.leadFast, if k.val = 0 then 0 else initFast k) +
        (∑ k : Fin p.leadSlow, if 1 ≤ k.val ∧ k.val ≤ p.leadFast then initSlow k else 0) := by
  have hfast : ∑ k ∈ Finset.Ico 1 p.leadFast, preFastArrivalAt p initFast
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.1 k =
      ∑ k : Fin p.leadFast, if k.val = 0 then 0 else initFast k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; symm
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ (fun a _ b _ h ↦ Fin.ext h) ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk, k.isLt⟩
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, h2⟩, by simp [Nat.ne_of_gt h1], rfl⟩
    · intro k _; simp [preFastArrivalAt, k.isLt]
  have hslow : ∑ k ∈ Finset.Icc 1 p.leadFast, slowArrivalAt p initSlow
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.2 k =
      ∑ k : Fin p.leadSlow, if 1 ≤ k.val ∧ k.val ≤ p.leadFast then initSlow k else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; symm
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ (fun a _ b _ h ↦ Fin.ext h) ?_ ?_
    · intro k hk; simpa using hk
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact ⟨⟨k, lt_of_le_of_lt h2 p.leadFast_lt_leadSlow⟩, by simp [h1, h2], rfl⟩
    · intro k _; simp [slowArrivalAt, k.isLt]
  unfold fastInvPos fastInvPosFromState
  simp only [zero_add] at hfast hslow ⊢; rw [hfast, hslow]; rfl

@[simp] theorem fastInvPos_zero_of_leadFast_eq_zero (p : ProductSpec) (hlf : p.leadFast = 0)
    (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) :
    fastInvPos p S_f Δ d initPreInv initFast initSlow 0 = initPreInv := by
  rw [fastInvPos_zero]
  have hf : (∑ k : Fin p.leadFast, if k.val = 0 then 0 else initFast k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [rfl; (have := k.isLt; omega)]
  have hs : (∑ k : Fin p.leadSlow,
      if 1 ≤ k.val ∧ k.val ≤ p.leadFast then initSlow k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> [omega; rfl]
  rw [hf, hs, add_zero, add_zero]

theorem fastInvPos_zero_of_initSlow_zero (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    (hzero : ∀ i, initSlow i = 0) :
    fastInvPos p S_f Δ d initPreInv initFast initSlow 0 =
      initPreInv + ∑ k : Fin p.leadFast, if k.val = 0 then 0 else initFast k := by
  rw [fastInvPos_zero]
  have hs : (∑ k : Fin p.leadSlow,
      if 1 ≤ k.val ∧ k.val ≤ p.leadFast then initSlow k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [hzero]
  rw [hs, add_zero]

theorem slowInvPos_zero (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) :
    slowInvPos p S_f Δ d initPreInv initFast initSlow 0 =
      fastInvPos p S_f Δ d initPreInv initFast initSlow 0 +
        fastOrderSeq p S_f Δ d initPreInv initFast initSlow 0 +
        ∑ k : Fin p.leadSlow, if p.leadFast < k.val then initSlow k else 0 := by
  have hslow : ∑ k ∈ Finset.Icc (0 + p.leadFast + 1) (0 + p.leadSlow - 1),
        slowArrivalAt p initSlow
          (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.2 k =
      ∑ k : Fin p.leadSlow, if p.leadFast < k.val then initSlow k else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; symm
    refine Finset.sum_bij (fun k _ ↦ k.val) ?_ (fun a _ b _ h ↦ Fin.ext h) ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Icc]; have := k.isLt; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨⟨k, by have := p.leadFast_lt_leadSlow; omega⟩, by simp; omega, rfl⟩
    · intro k _; simp [slowArrivalAt, k.isLt]
  unfold slowInvPos slowInvPosFromState fastInvPos; dsimp only; rw [hslow]

theorem netInventorySeq_zero (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) :
    netInventorySeq p S_f Δ d initPreInv initFast initSlow 0 =
      if p.leadFast = 0 then
        initPreInv + fastOrderSeq p S_f Δ d initPreInv initFast initSlow 0
      else initPreInv := by
  unfold netInventorySeq dualIndexTraj
  exact (rfl : (if p.leadFast = 0 then _ else initPreInv) = _)

theorem fastOrderSeq_apply (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    fastOrderSeq p S_f Δ d initPreInv initFast initSlow t =
      max 0 (S_f - fastInvPos p S_f Δ d initPreInv initFast initSlow t) :=
  fastOrderSeq.eq_1 p S_f Δ d initPreInv initFast initSlow t

theorem overshootSeq_apply (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    overshootSeq p S_f Δ d initPreInv initFast initSlow t =
      max 0 (fastInvPos p S_f Δ d initPreInv initFast initSlow t - S_f) :=
  overshootSeq.eq_1 p S_f Δ d initPreInv initFast initSlow t

theorem slowOrderSeq_apply (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    slowOrderSeq p S_f Δ d initPreInv initFast initSlow t =
      (S_f + Δ) - slowInvPos p S_f Δ d initPreInv initFast initSlow t :=
  slowOrderSeq.eq_1 p S_f Δ d initPreInv initFast initSlow t

private theorem fastInvPos_add_fastOrder_eq (ip S_f : ℝ) :
    ip + max 0 (S_f - ip) = S_f + max 0 (ip - S_f) := by
  rcases le_total ip S_f with hle | hge
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

private theorem fastHist_succ_self (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (t + 1)).2.1 t =
      fastOrderSeq p S_f Δ d initPreInv initFast initSlow t := by
  simp [dualIndexTraj, fastOrderSeq, fastInvPos]

private theorem slowHist_succ_self (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (t + 1)).2.2 t =
      slowOrderSeq p S_f Δ d initPreInv initFast initSlow t := by
  simp [dualIndexTraj, slowOrderSeq, slowInvPos, fastOrderSeq, fastInvPos]

private theorem preFastArrival_eq_fastOrder (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t k : ℕ} (hlf : 1 ≤ p.leadFast) (hk1 : p.leadFast ≤ k) (hk2 : k < t + p.leadFast) :
    preFastArrivalAt p initFast
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.1 k =
      fastOrderSeq p S_f Δ d initPreInv initFast initSlow (k - p.leadFast) := by
  have hnot : ¬ k < p.leadFast := Nat.not_lt.mpr hk1
  have hne : p.leadFast ≠ 0 := by omega
  have hlt : k - p.leadFast < t := by omega
  simp only [preFastArrivalAt, hnot, ↓reduceDIte, hne, ↓reduceIte]
  rw [dualIndexTraj_fastHist_eq p S_f Δ d initPreInv initFast initSlow hlt, fastHist_succ_self]

private theorem slowArrival_eq_slowOrder (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t k : ℕ} (hk1 : p.leadSlow ≤ k) (hk2 : k < t + p.leadSlow) :
    slowArrivalAt p initSlow
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.2 k =
      slowOrderSeq p S_f Δ d initPreInv initFast initSlow (k - p.leadSlow) := by
  have hnot : ¬ k < p.leadSlow := Nat.not_lt.mpr hk1
  have hlt : k - p.leadSlow < t := by omega
  simp only [slowArrivalAt, hnot, ↓reduceDIte]
  rw [dualIndexTraj_slowHist_eq p S_f Δ d initPreInv initFast initSlow hlt, slowHist_succ_self]

/-- **Equation (4) on the full trajectory**: for `t + 1 ≥ l_j`,
`S_{j,s} = S_{j,f} + O^t_j + ∑_{k=0}^{l_j - 1} Q^{t-k}_{j,s}`. -/
theorem overshoot_add_slowOrders_eq_diff (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ)
    (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t : ℕ} (ht : p.leadDiff ≤ t + 1) :
    S_f + Δ = S_f + overshootSeq p S_f Δ d initPreInv initFast initSlow t +
      ∑ k ∈ Finset.range p.leadDiff,
        slowOrderSeq p S_f Δ d initPreInv initFast initSlow (t - k) := by
  have hqs := slowOrderSeq_apply p S_f Δ d initPreInv initFast initSlow t
  have hips : slowInvPos p S_f Δ d initPreInv initFast initSlow t =
      fastInvPos p S_f Δ d initPreInv initFast initSlow t +
        fastOrderSeq p S_f Δ d initPreInv initFast initSlow t +
        ∑ k ∈ Finset.Icc (t + p.leadFast + 1) (t + p.leadSlow - 1),
          slowArrivalAt p initSlow
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.2 k := by
    unfold slowInvPos slowInvPosFromState fastInvPos; rfl
  have hipf_add := fastInvPos_add_fastOrder_eq
    (fastInvPos p S_f Δ d initPreInv initFast initSlow t) S_f
  have hrange :
      ∑ k ∈ Finset.range p.leadDiff,
        slowOrderSeq p S_f Δ d initPreInv initFast initSlow (t - k) =
      slowOrderSeq p S_f Δ d initPreInv initFast initSlow t +
        ∑ k ∈ Finset.Icc (t + p.leadFast + 1) (t + p.leadSlow - 1),
          slowArrivalAt p initSlow
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.2 k := by
    have hld := p.one_le_leadDiff
    have hlf_ld := p.leadFast_add_leadDiff
    obtain ⟨m, hm⟩ : ∃ m, p.leadDiff = m + 1 := ⟨p.leadDiff - 1, by omega⟩
    rw [hm, Finset.sum_range_succ']; simp only [Nat.sub_zero]; rw [add_comm]; congr 1
    refine Finset.sum_bij (fun r _ ↦ t + p.leadSlow - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_range] at hr₁ hr₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨t + p.leadSlow - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr; simp only [Finset.mem_range] at hr
      have hsa := slowArrival_eq_slowOrder p S_f Δ d initPreInv initFast initSlow
        (t := t) (k := t + p.leadSlow - 1 - r) (by omega) (by omega)
      rw [show t + p.leadSlow - 1 - r - p.leadSlow = t - (r + 1) by omega] at hsa; exact hsa.symm
  rw [← fastOrderSeq_apply, ← overshootSeq_apply] at hipf_add; linarith

private theorem fastInvPos_succ (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    fastInvPos p S_f Δ d initPreInv initFast initSlow (t + 1) =
      S_f + overshootSeq p S_f Δ d initPreInv initFast initSlow t - d t +
        slowArrivalAt p initSlow
          (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (t + 1)).2.2
          (t + 1 + p.leadFast) := by
  rcases Nat.eq_zero_or_pos p.leadFast with hlf0 | hlf_pos
  · have hip0 : fastInvPos p S_f Δ d initPreInv initFast initSlow t =
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).1 := by
      simp [fastInvPos, fastInvPosFromState, hlf0]
    have hip1 : fastInvPos p S_f Δ d initPreInv initFast initSlow (t + 1) =
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (t + 1)).1 := by
      simp [fastInvPos, fastInvPosFromState, hlf0]
    rw [hip1]
    simp only [dualIndexTraj, hlf0, ↓reduceIte, preFastArrivalAt, Nat.not_lt_zero, ↓reduceDIte,
      add_zero]
    have hq : max 0 (S_f - fastInvPosFromState p initFast initSlow
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).1
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.1
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).2.2 t) =
        max 0 (S_f - (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).1) := by
      simp [fastInvPosFromState, hlf0]
    rw [hq, overshootSeq_apply, hip0]
    linarith [fastInvPos_add_fastOrder_eq
      (dualIndexTraj p S_f Δ d initPreInv initFast initSlow t).1 S_f]
  · have hne : p.leadFast ≠ 0 := by omega
    set tr := dualIndexTraj p S_f Δ d initPreInv initFast initSlow
    have hfast_sh := sum_ico_shift (preFastArrivalAt p initFast (tr (t + 1)).2.1)
      (t + 1) (t + p.leadFast) (by omega)
    rw [show t + p.leadFast + 1 = t + 1 + p.leadFast by omega] at hfast_sh
    have hfast_top : preFastArrivalAt p initFast (tr (t + 1)).2.1 (t + p.leadFast) =
        fastOrderSeq p S_f Δ d initPreInv initFast initSlow t := by
      simpa using preFastArrival_eq_fastOrder p S_f Δ d initPreInv initFast initSlow
        (t := t + 1) (k := t + p.leadFast) hlf_pos (by omega) (by omega)
    have hfast_congr : ∑ k ∈ Finset.Ico (t + 1) (t + p.leadFast),
          preFastArrivalAt p initFast (tr (t + 1)).2.1 k =
        ∑ k ∈ Finset.Ico (t + 1) (t + p.leadFast),
          preFastArrivalAt p initFast (tr t).2.1 k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Ico] at hk; unfold preFastArrivalAt; split_ifs with hlt
      · rfl
      · have hlt_f : k - p.leadFast < t := by omega
        rw [dualIndexTraj_fastHist_eq p S_f Δ d initPreInv initFast initSlow (by omega),
          dualIndexTraj_fastHist_eq p S_f Δ d initPreInv initFast initSlow hlt_f]
    have hslow_sh := sum_icc_shift (slowArrivalAt p initSlow (tr (t + 1)).2.2)
      (t + 1) (t + p.leadFast) (by omega)
    rw [show t + p.leadFast + 1 = t + 1 + p.leadFast by omega] at hslow_sh
    have hslow_congr : ∑ k ∈ Finset.Icc (t + 1) (t + p.leadFast),
          slowArrivalAt p initSlow (tr (t + 1)).2.2 k =
        ∑ k ∈ Finset.Icc (t + 1) (t + p.leadFast),
          slowArrivalAt p initSlow (tr t).2.2 k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk; unfold slowArrivalAt; split_ifs with hlt
      · rfl
      · have hlt_sl : k - p.leadSlow < t := by have := p.leadFast_lt_leadSlow; omega
        rw [dualIndexTraj_slowHist_eq p S_f Δ d initPreInv initFast initSlow (by omega),
          dualIndexTraj_slowHist_eq p S_f Δ d initPreInv initFast initSlow hlt_sl]
    have hip1 : fastInvPos p S_f Δ d initPreInv initFast initSlow (t + 1) =
        (tr t).1 - d t + preFastArrivalAt p initFast (tr (t + 1)).2.1 (t + 1) +
          slowArrivalAt p initSlow (tr (t + 1)).2.2 (t + 1) +
          (∑ k ∈ Finset.Ico (t + 2) (t + 1 + p.leadFast),
            preFastArrivalAt p initFast (tr (t + 1)).2.1 k) +
          (∑ k ∈ Finset.Icc (t + 2) (t + 1 + p.leadFast),
            slowArrivalAt p initSlow (tr (t + 1)).2.2 k) := by
      simp [fastInvPos, fastInvPosFromState, tr, dualIndexTraj, hne]
    have hip0_def : fastInvPos p S_f Δ d initPreInv initFast initSlow t =
        (tr t).1 + (∑ k ∈ Finset.Ico (t + 1) (t + p.leadFast),
            preFastArrivalAt p initFast (tr t).2.1 k) +
          (∑ k ∈ Finset.Icc (t + 1) (t + p.leadFast),
            slowArrivalAt p initSlow (tr t).2.2 k) := by
      unfold fastInvPos fastInvPosFromState; rfl
    have h_add := fastInvPos_add_fastOrder_eq
      (fastInvPos p S_f Δ d initPreInv initFast initSlow t) S_f
    rw [← fastOrderSeq_apply, ← overshootSeq_apply] at h_add; linarith

/-- **Equation (3)**: for every period `t ≥ l_{j,f}`, the net
inventory level satisfies `I^t_j = S_{j,f} - (∑_{k=t-l_{j,f}}^{t-1} D^k_j - O^{t-l_{j,f}}_j)`. -/
theorem netInventorySeq_eq_sub (p : ProductSpec) (S_f Δ : ℝ) (d : ℕ → ℝ) (initPreInv : ℝ)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ)
    {t : ℕ} (ht : p.leadFast ≤ t) :
    netInventorySeq p S_f Δ d initPreInv initFast initSlow t =
      S_f - ((∑ k ∈ Finset.Ico (t - p.leadFast) t, d k) -
        overshootSeq p S_f Δ d initPreInv initFast initSlow (t - p.leadFast)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = p.leadFast + m := ⟨t - p.leadFast, (Nat.add_sub_of_le ht).symm⟩
  clear ht; rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    simp only [add_zero, Nat.Ico_zero_eq_range]
    rcases Nat.eq_zero_or_pos p.leadFast with hlf0 | hlf_pos
    · have hip0 : fastInvPos p S_f Δ d initPreInv initFast initSlow 0 = initPreInv :=
        fastInvPos_zero_of_leadFast_eq_zero p hlf0 S_f Δ d initPreInv initFast initSlow
      simp only [netInventorySeq, dualIndexTraj, hlf0, ↓reduceIte, Finset.range_zero,
        Finset.sum_empty, zero_sub, sub_neg_eq_add, fastOrderSeq_apply, overshootSeq_apply, hip0]
      exact fastInvPos_add_fastOrder_eq initPreInv S_f
    · have hne : p.leadFast ≠ 0 := by omega
      set tr := dualIndexTraj p S_f Δ d initPreInv initFast initSlow
      have htele : ∀ r : ℕ, r ≤ p.leadFast → (tr r).1 = initPreInv - (∑ k ∈ Finset.range r, d k) +
          (∑ k ∈ Finset.Icc 1 r, preFastArrivalAt p initFast (tr p.leadFast).2.1 k) +
          (∑ k ∈ Finset.Icc 1 r, slowArrivalAt p initSlow (tr p.leadFast).2.2 k) := by
        intro r hr
        induction r with
        | zero => simp [tr, dualIndexTraj]
        | succ r ihr =>
          have hstep : (tr (r + 1)).1 = (tr r).1 - d r +
              preFastArrivalAt p initFast (tr (r + 1)).2.1 (r + 1) +
              slowArrivalAt p initSlow (tr (r + 1)).2.2 (r + 1) := by
            simp [tr, dualIndexTraj, hne]
          have hfa : preFastArrivalAt p initFast (tr (r + 1)).2.1 (r + 1) =
              preFastArrivalAt p initFast (tr p.leadFast).2.1 (r + 1) := by
            unfold preFastArrivalAt; split_ifs with hlt
            · rfl
            · have heq : r + 1 = p.leadFast := by omega
              simp [heq]
          have hsa : slowArrivalAt p initSlow (tr (r + 1)).2.2 (r + 1) =
              slowArrivalAt p initSlow (tr p.leadFast).2.2 (r + 1) := by
            unfold slowArrivalAt
            have hlt_sl : r + 1 < p.leadSlow := by have := p.leadFast_lt_leadSlow; omega
            simp [hlt_sl]
          have hicc_ins : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hstep, ihr (Nat.le_of_succ_le hr), hfa, hsa, Finset.sum_range_succ,
            hicc_ins, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
      have hnet : netInventorySeq p S_f Δ d initPreInv initFast initSlow p.leadFast =
          (dualIndexTraj p S_f Δ d initPreInv initFast initSlow p.leadFast).1 := by
        simp [netInventorySeq, hne]
      have hIcc_fast : Finset.Icc 1 p.leadFast = insert p.leadFast (Finset.Ico 1 p.leadFast) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
      have hsum_fast : ∑ k ∈ Finset.Icc 1 p.leadFast, preFastArrivalAt p initFast
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow p.leadFast).2.1 k =
          fastOrderSeq p S_f Δ d initPreInv initFast initSlow 0 +
          ∑ k ∈ Finset.Ico 1 p.leadFast, preFastArrivalAt p initFast
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.1 k := by
        rw [hIcc_fast, Finset.sum_insert (by simp)]; congr 1
        · simpa using preFastArrival_eq_fastOrder p S_f Δ d initPreInv initFast initSlow
            (t := p.leadFast) (k := p.leadFast) hlf_pos le_rfl (by omega)
        · exact Finset.sum_congr rfl fun k hk ↦ by
            simp only [Finset.mem_Ico] at hk; simp [preFastArrivalAt, hk.2]
      have hsum_slow : ∑ k ∈ Finset.Icc 1 p.leadFast, slowArrivalAt p initSlow
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow p.leadFast).2.2 k =
          ∑ k ∈ Finset.Icc 1 p.leadFast, slowArrivalAt p initSlow
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.2 k :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          simp [slowArrivalAt, lt_of_le_of_lt hk.2 p.leadFast_lt_leadSlow]
      have hip0 : fastInvPos p S_f Δ d initPreInv initFast initSlow 0 = initPreInv +
          (∑ k ∈ Finset.Ico 1 p.leadFast, preFastArrivalAt p initFast
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.1 k) +
          (∑ k ∈ Finset.Icc 1 p.leadFast, slowArrivalAt p initSlow
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow 0).2.2 k) := by
        simp [fastInvPos, fastInvPosFromState, dualIndexTraj]
      rw [hnet, htele p.leadFast le_rfl, hsum_fast, hsum_slow, fastOrderSeq_apply,
        overshootSeq_apply]
      linarith [fastInvPos_add_fastOrder_eq
        (fastInvPos p S_f Δ d initPreInv initFast initSlow 0) S_f]
  | succ m ihm =>
    rcases Nat.eq_zero_or_pos p.leadFast with hlf0 | hlf_pos
    · have hip : fastInvPos p S_f Δ d initPreInv initFast initSlow (m + 1) =
          (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (m + 1)).1 := by
        simp [fastInvPos, fastInvPosFromState, hlf0]
      simp only [hlf0, zero_add, Finset.Ico_self, Finset.sum_empty, zero_sub,
        sub_neg_eq_add, netInventorySeq, ↓reduceIte, fastOrderSeq_apply, overshootSeq_apply, hip]
      exact fastInvPos_add_fastOrder_eq
        (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (m + 1)).1 S_f
    · have hne : p.leadFast ≠ 0 := by omega
      have hstep_net :
          netInventorySeq p S_f Δ d initPreInv initFast initSlow (p.leadFast + (m + 1)) =
            netInventorySeq p S_f Δ d initPreInv initFast initSlow (p.leadFast + m) -
              d (p.leadFast + m) + fastOrderSeq p S_f Δ d initPreInv initFast initSlow (m + 1) +
              slowArrivalAt p initSlow (dualIndexTraj p S_f Δ d initPreInv initFast initSlow
                (p.leadFast + (m + 1))).2.2 (p.leadFast + (m + 1)) := by
        have hnet1 : netInventorySeq p S_f Δ d initPreInv initFast initSlow (p.leadFast + (m + 1)) =
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (p.leadFast + (m + 1))).1 := by
          simp [netInventorySeq, hne]
        have hnet0 : netInventorySeq p S_f Δ d initPreInv initFast initSlow (p.leadFast + m) =
            (dualIndexTraj p S_f Δ d initPreInv initFast initSlow (p.leadFast + m)).1 := by
          simp [netInventorySeq, hne]
        have hfa := preFastArrival_eq_fastOrder p S_f Δ d initPreInv initFast initSlow
          (t := (p.leadFast + m) + 1) (k := (p.leadFast + m) + 1) hlf_pos (by omega) (by omega)
        rw [show p.leadFast + m + 1 - p.leadFast = m + 1 by omega] at hfa
        rw [hnet1, hnet0, show p.leadFast + (m + 1) = (p.leadFast + m) + 1 by omega]
        dsimp only [dualIndexTraj]; simp only [hne, ↓reduceIte]; congr 2
      have hqf : fastOrderSeq p S_f Δ d initPreInv initFast initSlow (m + 1) =
          overshootSeq p S_f Δ d initPreInv initFast initSlow (m + 1) -
            (overshootSeq p S_f Δ d initPreInv initFast initSlow m - d m +
              slowArrivalAt p initSlow (dualIndexTraj p S_f Δ d initPreInv initFast initSlow
                (m + 1)).2.2 (m + 1 + p.leadFast)) := by
        rw [fastOrderSeq_apply, overshootSeq_apply]
        have h1 := fastInvPos_add_fastOrder_eq
          (fastInvPos p S_f Δ d initPreInv initFast initSlow (m + 1)) S_f
        have h2 := fastInvPos_succ p S_f Δ d initPreInv initFast initSlow m; linarith
      have hsa_eq : slowArrivalAt p initSlow (dualIndexTraj p S_f Δ d initPreInv initFast initSlow
            (p.leadFast + (m + 1))).2.2 (p.leadFast + (m + 1)) =
          slowArrivalAt p initSlow (dualIndexTraj p S_f Δ d initPreInv initFast initSlow
            (m + 1)).2.2 (m + 1 + p.leadFast) := by
        rw [show p.leadFast + (m + 1) = m + 1 + p.leadFast by omega]; unfold slowArrivalAt
        split_ifs with hlt
        · rfl
        · have hlt_sl : m + 1 + p.leadFast - p.leadSlow < m + 1 := by
            have := p.leadFast_lt_leadSlow; omega
          rw [dualIndexTraj_slowHist_eq p S_f Δ d initPreInv initFast initSlow (by omega),
            dualIndexTraj_slowHist_eq p S_f Δ d initPreInv initFast initSlow hlt_sl]
      have hsum_ico := sum_ico_shift d m (p.leadFast + m) (by omega)
      rw [show p.leadFast + m + 1 = p.leadFast + (m + 1) by omega] at hsum_ico
      rw [hstep_net, ihm, hqf, hsa_eq]; linarith

private theorem dualIndexTraj_shift_invariance (p : ProductSpec) (S_f₁ S_f₂ Δ : ℝ) (d : ℕ → ℝ)
    {initPreInv₁ initPreInv₂ : ℝ} (hinit : initPreInv₂ - S_f₂ = initPreInv₁ - S_f₁)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    ((dualIndexTraj p S_f₂ Δ d initPreInv₂ initFast initSlow t).1 - S_f₂ =
      (dualIndexTraj p S_f₁ Δ d initPreInv₁ initFast initSlow t).1 - S_f₁) ∧
    ((dualIndexTraj p S_f₂ Δ d initPreInv₂ initFast initSlow t).2.1 =
      (dualIndexTraj p S_f₁ Δ d initPreInv₁ initFast initSlow t).2.1) ∧
    ((dualIndexTraj p S_f₂ Δ d initPreInv₂ initFast initSlow t).2.2 =
      (dualIndexTraj p S_f₁ Δ d initPreInv₁ initFast initSlow t).2.2) := by
  induction t with
  | zero => exact ⟨hinit, rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨hpre, hfast, hslow⟩
    set st₂ := dualIndexTraj p S_f₂ Δ d initPreInv₂ initFast initSlow t
    set st₁ := dualIndexTraj p S_f₁ Δ d initPreInv₁ initFast initSlow t
    have hipF : fastInvPosFromState p initFast initSlow st₂.1 st₁.2.1 st₁.2.2 t - S_f₂ =
        fastInvPosFromState p initFast initSlow st₁.1 st₁.2.1 st₁.2.2 t - S_f₁ := by
      simp only [fastInvPosFromState]; linarith
    have hqF : max 0 (S_f₂ - fastInvPosFromState p initFast initSlow st₂.1 st₂.2.1 st₂.2.2 t) =
        max 0 (S_f₁ - fastInvPosFromState p initFast initSlow st₁.1 st₁.2.1 st₁.2.2 t) := by
      rw [hfast, hslow]; congr 1; linarith
    have hqS : (S_f₂ + Δ) - slowInvPosFromState p initFast initSlow st₂.1 st₂.2.1 st₂.2.2
          (max 0 (S_f₂ - fastInvPosFromState p initFast initSlow st₂.1 st₂.2.1 st₂.2.2 t)) t =
        (S_f₁ + Δ) - slowInvPosFromState p initFast initSlow st₁.1 st₁.2.1 st₁.2.2
          (max 0 (S_f₁ - fastInvPosFromState p initFast initSlow st₁.1 st₁.2.1 st₁.2.2 t)) t := by
      rw [hqF, hfast, hslow]; simp only [slowInvPosFromState]; linarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [dualIndexTraj]; rw [hqS, hqF, hfast, hslow]; split_ifs <;> linarith
    · dsimp only [dualIndexTraj]; rw [hqF, hfast]
    · dsimp only [dualIndexTraj]; rw [hqS, hslow]

/-- **Lemma 1 (sample-path overshoot invariance)**: shifting `S_{j,f}`
together with initial inventory position leaves the entire overshoot sample path unchanged. -/
theorem overshoot_indep_baseStockFast (p : ProductSpec) (S_f₁ S_f₂ Δ : ℝ) (d : ℕ → ℝ)
    {initPreInv₁ initPreInv₂ : ℝ} (hinit : initPreInv₂ - S_f₂ = initPreInv₁ - S_f₁)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    overshootSeq p S_f₂ Δ d initPreInv₂ initFast initSlow t =
      overshootSeq p S_f₁ Δ d initPreInv₁ initFast initSlow t := by
  rcases dualIndexTraj_shift_invariance p S_f₁ S_f₂ Δ d hinit initFast initSlow t with
    ⟨hpre, hfast, hslow⟩
  simp only [overshootSeq, fastInvPos, fastInvPosFromState, hfast, hslow]; congr 1; linarith

/-- **Lemma 1 (sample-path fast-order invariance)**: shifting `S_{j,f}`
leaves the entire fast-mode order sequence unchanged. -/
theorem fastOrder_indep_baseStockFast (p : ProductSpec) (S_f₁ S_f₂ Δ : ℝ) (d : ℕ → ℝ)
    {initPreInv₁ initPreInv₂ : ℝ} (hinit : initPreInv₂ - S_f₂ = initPreInv₁ - S_f₁)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    fastOrderSeq p S_f₂ Δ d initPreInv₂ initFast initSlow t =
      fastOrderSeq p S_f₁ Δ d initPreInv₁ initFast initSlow t := by
  rcases dualIndexTraj_shift_invariance p S_f₁ S_f₂ Δ d hinit initFast initSlow t with
    ⟨hpre, hfast, hslow⟩
  simp only [fastOrderSeq, fastInvPos, fastInvPosFromState, hfast, hslow]; congr 1; linarith

/-- **Lemma 1 (sample-path slow-order invariance)**: shifting `S_{j,f}`
leaves the entire slow-mode order sequence unchanged. -/
theorem slowOrder_indep_baseStockFast (p : ProductSpec) (S_f₁ S_f₂ Δ : ℝ) (d : ℕ → ℝ)
    {initPreInv₁ initPreInv₂ : ℝ} (hinit : initPreInv₂ - S_f₂ = initPreInv₁ - S_f₁)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    slowOrderSeq p S_f₂ Δ d initPreInv₂ initFast initSlow t =
      slowOrderSeq p S_f₁ Δ d initPreInv₁ initFast initSlow t := by
  rcases dualIndexTraj_shift_invariance p S_f₁ S_f₂ Δ d hinit initFast initSlow t with
    ⟨hpre, hfast, hslow⟩
  have hq := fastOrder_indep_baseStockFast p S_f₁ S_f₂ Δ d hinit initFast initSlow t
  simp only [slowOrderSeq, slowInvPos, slowInvPosFromState, fastInvPosFromState, hq, hfast, hslow]
  linarith

/-- Net inventory shifts additively by `S_{f,2} - S_{f,1}` when `S_{j,f}` is shifted. -/
theorem netInventorySeq_sub_indep_baseStockFast (p : ProductSpec) (S_f₁ S_f₂ Δ : ℝ) (d : ℕ → ℝ)
    {initPreInv₁ initPreInv₂ : ℝ} (hinit : initPreInv₂ - S_f₂ = initPreInv₁ - S_f₁)
    (initFast : Fin p.leadFast → ℝ) (initSlow : Fin p.leadSlow → ℝ) (t : ℕ) :
    netInventorySeq p S_f₂ Δ d initPreInv₂ initFast initSlow t - S_f₂ =
      netInventorySeq p S_f₁ Δ d initPreInv₁ initFast initSlow t - S_f₁ := by
  rcases dualIndexTraj_shift_invariance p S_f₁ S_f₂ Δ d hinit initFast initSlow t with ⟨hpre, _, _⟩
  have hq := fastOrder_indep_baseStockFast p S_f₁ S_f₂ Δ d hinit initFast initSlow t
  simp only [netInventorySeq, hq]; split_ifs <;> linarith

/-- Under `Δ = 0`, nonnegative demand `0 ≤ d t`, empty initial slow pipeline (`initSlow = 0`),
and initial fast inventory position at most `S_f`, the full dual-index trajectory has zero
overshoot `O^t = 0` and zero slow-mode orders `Q^t_s = 0` for all `t`, and fast-mode orders
`Q^{t+1}_f = d t` for all `t`. -/
theorem zero_diff_traj_overshoot_eq_zero (p : ProductSpec) (S_f : ℝ) {d : ℕ → ℝ}
    (hd : ∀ t, 0 ≤ d t) (initPreInv : ℝ) (initFast : Fin p.leadFast → ℝ)
    (initSlow : Fin p.leadSlow → ℝ) (hzero : ∀ i, initSlow i = 0)
    (hip₀ : fastInvPos p S_f 0 d initPreInv initFast initSlow 0 ≤ S_f) :
    (∀ t, overshootSeq p S_f 0 d initPreInv initFast initSlow t = 0) ∧
      (∀ t, slowOrderSeq p S_f 0 d initPreInv initFast initSlow t = 0) ∧
      (∀ t, fastOrderSeq p S_f 0 d initPreInv initFast initSlow (t + 1) = d t) := by
  have hsa_of_ih : ∀ t k : ℕ, (∀ s < t, slowOrderSeq p S_f 0 d initPreInv initFast initSlow s = 0) →
      k < t + p.leadSlow →
      slowArrivalAt p initSlow
        (dualIndexTraj p S_f 0 d initPreInv initFast initSlow t).2.2 k = 0 := by
    intro t k hih hk2
    by_cases hlt : k < p.leadSlow
    · simp [slowArrivalAt, hlt, hzero]
    · rw [slowArrival_eq_slowOrder p S_f 0 d initPreInv initFast initSlow (Nat.not_lt.mp hlt) hk2]
      exact hih (k - p.leadSlow) (by omega)
  have hmain : ∀ t : ℕ, overshootSeq p S_f 0 d initPreInv initFast initSlow t = 0 ∧
      slowOrderSeq p S_f 0 d initPreInv initFast initSlow t = 0 ∧
      fastInvPos p S_f 0 d initPreInv initFast initSlow t ≤ S_f := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hip_le : fastInvPos p S_f 0 d initPreInv initFast initSlow t ≤ S_f := by
        cases t with
        | zero => exact hip₀
        | succ m =>
          rw [fastInvPos_succ]
          have hsa := hsa_of_ih (m + 1) (m + 1 + p.leadFast) (fun s hs ↦ (ih s hs).2.1)
            (by have := p.leadFast_lt_leadSlow; omega)
          rw [(ih m (Nat.lt_succ_self m)).1, hsa]; linarith [hd m]
      have ho : overshootSeq p S_f 0 d initPreInv initFast initSlow t = 0 := by
        rw [overshootSeq_apply]; exact max_eq_left (sub_nonpos.mpr hip_le)
      have hqs : slowOrderSeq p S_f 0 d initPreInv initFast initSlow t = 0 := by
        rw [slowOrderSeq_apply, add_zero]
        have hips : slowInvPos p S_f 0 d initPreInv initFast initSlow t =
            fastInvPos p S_f 0 d initPreInv initFast initSlow t +
              fastOrderSeq p S_f 0 d initPreInv initFast initSlow t +
              ∑ k ∈ Finset.Icc (t + p.leadFast + 1) (t + p.leadSlow - 1), slowArrivalAt p initSlow
                (dualIndexTraj p S_f 0 d initPreInv initFast initSlow t).2.2 k := by
          unfold slowInvPos slowInvPosFromState fastInvPos; rfl
        have hsum_zero : ∑ k ∈ Finset.Icc (t + p.leadFast + 1) (t + p.leadSlow - 1),
            slowArrivalAt p initSlow
              (dualIndexTraj p S_f 0 d initPreInv initFast initSlow t).2.2 k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hsa_of_ih t k (fun s hs ↦ (ih s hs).2.1)
            (by simp only [Finset.mem_Icc] at hk; have := p.leadFast_lt_leadSlow; omega)
        have hadd := fastInvPos_add_fastOrder_eq
          (fastInvPos p S_f 0 d initPreInv initFast initSlow t) S_f
        rw [← fastOrderSeq_apply, ← overshootSeq_apply, ho, add_zero] at hadd; linarith
      exact ⟨ho, hqs, hip_le⟩
  refine ⟨fun t ↦ (hmain t).1, fun t ↦ (hmain t).2.1, fun t ↦ ?_⟩
  rw [fastOrderSeq_apply, fastInvPos_succ]
  have hsa := hsa_of_ih (t + 1) (t + 1 + p.leadFast) (fun s _ ↦ (hmain s).2.1)
    (by have := p.leadFast_lt_leadSlow; omega)
  rw [(hmain t).1, hsa, add_zero, add_zero, show S_f - (S_f - d t) = d t by ring]
  exact max_eq_right (hd t)

/-! ### Section 3.2 (Lines 499–501): General Slow-Mode Policy Rules -/

/-- General slow-mode ordering rule depending solely on the information state
`(O^t_j, Q^{t-1}_{j,s}, ..., Q^{t-l_j+1}_{j,s})` (lines 499–501 of `main.tex`). -/
structure GeneralSlowRule (l : ℕ) [NeZero l] where
  /-- Slow-mode order quantity chosen from the current information state `x : Fin l → ℝ`. -/
  slowOrder : (Fin l → ℝ) → ℝ
  slowOrder_nonneg : ∀ x : Fin l → ℝ, (∀ r, 0 ≤ x r) → 0 ≤ slowOrder x

/-- One-period transition of the information state `x : Fin l → ℝ` under `rule : GeneralSlowRule l`
and realized demand `d`. When `l = 1`, there are no past slow orders in `x`, so the slow order
entering the fast inventory position at `t + 1` is `rule.slowOrder x`. -/
def GeneralSlowRule.step {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℝ)
    (x : Fin l → ℝ) : Fin l → ℝ :=
  fun r ↦
    if hr0 : r.val = 0 then
      max 0 (x 0 - d + if l = 1 then rule.slowOrder x else x (lastStateIdx l))
    else if _hr1 : r.val = 1 then rule.slowOrder x
    else x ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩

theorem GeneralSlowRule.step_def {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℝ)
    (x : Fin l → ℝ) :
    rule.step d x = fun r ↦
      if hr0 : r.val = 0 then
        max 0 (x 0 - d + if l = 1 then rule.slowOrder x else x (lastStateIdx l))
      else if _hr1 : r.val = 1 then rule.slowOrder x
      else x ⟨r.val - 1,
        Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) r.isLt⟩ :=
  funext (GeneralSlowRule.step.eq_1 rule d x)

@[simp] theorem GeneralSlowRule.step_zero {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℝ) (x : Fin l → ℝ) :
    rule.step d x 0 =
      max 0 (x 0 - d + if l = 1 then rule.slowOrder x else x (lastStateIdx l)) := by
  simp [GeneralSlowRule.step_def rule]

theorem GeneralSlowRule.step_zero_one (rule : GeneralSlowRule 1) (d : ℝ) (x : Fin 1 → ℝ) :
    rule.step d x 0 = max 0 (x 0 - d + rule.slowOrder x) := by simp [GeneralSlowRule.step_zero rule]

theorem GeneralSlowRule.step_zero_of_two_le {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    (rule : GeneralSlowRule l) (d : ℝ) (x : Fin l → ℝ) :
    rule.step d x 0 = max 0 (x 0 - d + x (lastStateIdx l)) := by
  have hl1 : l ≠ 1 := by omega
  simp [GeneralSlowRule.step_zero rule, hl1]

@[simp] theorem GeneralSlowRule.step_one {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    (rule : GeneralSlowRule l) (d : ℝ) (x : Fin l → ℝ) :
    rule.step d x ⟨1, hl⟩ = rule.slowOrder x := by simp [GeneralSlowRule.step_def rule]

theorem GeneralSlowRule.step_nonneg {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℝ) {x : Fin l → ℝ} (hx : ∀ r, 0 ≤ x r) (r : Fin l) : 0 ≤ rule.step d x r := by
  rw [GeneralSlowRule.step_def]; dsimp only
  split_ifs <;> [exact le_max_left 0 _; exact le_max_left 0 _;
    exact rule.slowOrder_nonneg x hx; exact hx _]

/-- Information-state trajectory generated by `rule : GeneralSlowRule l` on demand path `d`. -/
def GeneralSlowRule.orbit {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℕ → ℝ)
    (x₀ : Fin l → ℝ) : ℕ → Fin l → ℝ
  | 0 => x₀
  | t + 1 => rule.step (d t) (rule.orbit d x₀ t)

@[simp] theorem GeneralSlowRule.orbit_zero {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) :
    rule.orbit d x₀ 0 = x₀ := GeneralSlowRule.orbit.eq_1 rule d x₀

@[simp] theorem GeneralSlowRule.orbit_succ {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    rule.orbit d x₀ (t + 1) =
      rule.step (d t) (rule.orbit d x₀ t) := GeneralSlowRule.orbit.eq_2 rule d x₀ t

theorem GeneralSlowRule.orbit_nonneg {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) {x₀ : Fin l → ℝ} (hx₀ : ∀ r, 0 ≤ x₀ r) (t : ℕ) (r : Fin l) :
    0 ≤ rule.orbit d x₀ t r := by
  induction t generalizing r with
  | zero => exact hx₀ r
  | succ t ih => exact rule.step_nonneg (d t) ih r

/-- Overshoot sequence `t ↦ O^t_j` induced by `rule : GeneralSlowRule l`
(independent of `S_{j,f}`). -/
def GeneralSlowRule.overshootSeq {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℕ → ℝ)
    (x₀ : Fin l → ℝ) (t : ℕ) : ℝ := rule.orbit d x₀ t 0

@[simp] theorem GeneralSlowRule.overshootSeq_apply {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    rule.overshootSeq d x₀ t = rule.orbit d x₀ t 0 := GeneralSlowRule.overshootSeq.eq_1 rule d x₀ t

/-- Slow-mode order sequence `t ↦ Q^t_{j,s}` induced by `rule : GeneralSlowRule l`
(independent of `S_{j,f}`). -/
def GeneralSlowRule.slowOrderSeq {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℕ → ℝ)
    (x₀ : Fin l → ℝ) (t : ℕ) : ℝ := rule.slowOrder (rule.orbit d x₀ t)

@[simp] theorem GeneralSlowRule.slowOrderSeq_apply {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    rule.slowOrderSeq d x₀ t =
      rule.slowOrder (rule.orbit d x₀ t) := GeneralSlowRule.slowOrderSeq.eq_1 rule d x₀ t

/-- Fast-mode order sequence `t ↦ Q^{t+1}_{j,f}` induced by `rule : GeneralSlowRule l`
(independent of `S_{j,f}`). When `l = 1`, the slow order entering the fast inventory position is
`rule.slowOrder x` rather than `x (lastStateIdx l)`. -/
def GeneralSlowRule.fastOrderSeq {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (d : ℕ → ℝ)
    (x₀ : Fin l → ℝ) (t : ℕ) : ℝ :=
  let x := rule.orbit d x₀ t
  max 0 (d t - x 0 - if l = 1 then rule.slowOrder x else x (lastStateIdx l))

theorem GeneralSlowRule.fastOrderSeq_def {l : ℕ} [NeZero l] (rule : GeneralSlowRule l)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    rule.fastOrderSeq d x₀ t =
      let x := rule.orbit d x₀ t
      max 0 (d t - x 0 - if l = 1 then rule.slowOrder x else x (lastStateIdx l)) :=
  GeneralSlowRule.fastOrderSeq.eq_1 rule d x₀ t

@[simp] theorem GeneralSlowRule.fastOrderSeq_one (rule : GeneralSlowRule 1) (d : ℕ → ℝ)
    (x₀ : Fin 1 → ℝ) (t : ℕ) :
    rule.fastOrderSeq d x₀ t = max 0 (d t - rule.orbit d x₀ t 0 -
      rule.slowOrder (rule.orbit d x₀ t)) := by simp [GeneralSlowRule.fastOrderSeq_def rule]

@[simp] theorem GeneralSlowRule.fastOrderSeq_of_two_le {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    (rule : GeneralSlowRule l) (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    rule.fastOrderSeq d x₀ t = fastOrderFromState (d t) (rule.orbit d x₀ t) := by
  have hl1 : l ≠ 1 := by omega
  simp [GeneralSlowRule.fastOrderSeq_def rule, fastOrderFromState_apply, hl1]

/-- Net inventory level induced by `S_{j,f}` and an overshoot sequence via Equation (3). -/
def GeneralSlowRule.netInventoryFromOvershoot (p : ProductSpec) (S_f : ℝ) (d : ℕ → ℝ)
    (overshoot : ℕ → ℝ) (t : ℕ) : ℝ :=
  S_f - ((∑ k ∈ Finset.Ico (t - p.leadFast) t, d k) - overshoot (t - p.leadFast))

theorem GeneralSlowRule.netInventoryFromOvershoot_def (p : ProductSpec) (S_f : ℝ) (d : ℕ → ℝ)
    (overshoot : ℕ → ℝ) (t : ℕ) :
    GeneralSlowRule.netInventoryFromOvershoot p S_f d overshoot t = S_f -
      ((∑ k ∈ Finset.Ico (t - p.leadFast) t, d k) - overshoot (t - p.leadFast)) :=
  GeneralSlowRule.netInventoryFromOvershoot.eq_1 p S_f d overshoot t

/-- Sample-path `S_{j,f}`-invariance for any `GeneralSlowRule`: the net inventory shifts
additively by `S_{f,2} - S_{f,1}`, while overshoot, fast orders, and slow orders are invariant
(lines 499–501 of `main.tex`). -/
theorem GeneralSlowRule.netInventoryFromOvershoot_sub_indep_baseStockFast
    {l : ℕ} [NeZero l] (rule : GeneralSlowRule l) (p : ProductSpec) (S_f₁ S_f₂ : ℝ)
    (d : ℕ → ℝ) (x₀ : Fin l → ℝ) (t : ℕ) :
    GeneralSlowRule.netInventoryFromOvershoot p S_f₂ d (rule.overshootSeq d x₀) t - S_f₂ =
      GeneralSlowRule.netInventoryFromOvershoot p S_f₁ d (rule.overshootSeq d x₀) t - S_f₁ := by
  simp only [GeneralSlowRule.netInventoryFromOvershoot_def p,
    GeneralSlowRule.overshootSeq_apply rule]
  ring

/-- Dual-index slow-mode policy rule `x ↦ max(0, Δ - ∑ r, x r)` viewed as a `GeneralSlowRule`. -/
def GeneralSlowRule.ofDualIndex (l : ℕ) [NeZero l] (Δ : ℝ) : GeneralSlowRule l where
  slowOrder x := max 0 (Δ - ∑ r, x r)
  slowOrder_nonneg _ _ := le_max_left 0 _

@[simp] theorem GeneralSlowRule.ofDualIndex_slowOrder (l : ℕ) [NeZero l] (Δ : ℝ) (x : Fin l → ℝ) :
    (GeneralSlowRule.ofDualIndex l Δ).slowOrder x = max 0 (Δ - ∑ r, x r) := by
  unfold GeneralSlowRule.ofDualIndex; rfl

theorem GeneralSlowRule.ofDualIndex_one_step {Δ d : ℝ} {x : Fin 1 → ℝ} (hx : x 0 ≤ Δ) :
    (GeneralSlowRule.ofDualIndex 1 Δ).step d x 0 = max 0 (Δ - d) := by
  simp only [GeneralSlowRule.step_zero_one, GeneralSlowRule.ofDualIndex_slowOrder,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    max_eq_right (sub_nonneg.mpr hx)]; ring_nf

theorem GeneralSlowRule.ofDualIndex_one_fastOrderSeq {Δ : ℝ} (d : ℕ → ℝ) (x₀ : Fin 1 → ℝ)
    (t : ℕ) : (GeneralSlowRule.ofDualIndex 1 Δ).fastOrderSeq d x₀ t =
      max 0 (d t - max Δ ((GeneralSlowRule.ofDualIndex 1 Δ).orbit d x₀ t 0)) := by
  rw [GeneralSlowRule.fastOrderSeq_one, GeneralSlowRule.ofDualIndex_slowOrder]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rcases le_total ((GeneralSlowRule.ofDualIndex 1 Δ).orbit d x₀ t 0) Δ with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h]; ring_nf
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h, sub_zero]

end

end Papers.arxiv_2207_11099
