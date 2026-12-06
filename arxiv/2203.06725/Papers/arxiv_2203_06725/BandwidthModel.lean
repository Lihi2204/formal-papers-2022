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

public import PaperLib.Combinatorics.Digraph.Eulerian
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Tactic.NormNum

/-!
# 95th-Percentile Billing and Network Bandwidth Allocation Formulations

This module formalizes under standard Lean axioms the 95th-percentile ISP billing operator and
the foundational optimization formulations of the Network Bandwidth Allocation (NBA) problem for
cloud computing from Changpeng Yang, Jintao You, Xiaoming Yuan, and Pengxiang Zhao, *Network
Bandwidth Allocation Problem For Cloud Computing* (`arXiv:2203.06725v1`):

1. **95th-percentile billing calculus (`percentile95Idx`, `percentile95`)**:
   the order-statistic index `p - 1 - p / 20` dropping the top `p / 20` peak traffic slots (such as
   the top `36` hours of a `720`-hour monthly billing cycle), the 95th-percentile operator built on
   `TauCeti.orderStatistic`, counting characterizations, coordinatewise monotonicity, permutation
   invariance, nonnegative homogeneous scaling, peak-bursting zero-cost thresholds, sharpness on
   short horizons `p < 20`, and non-convexity on `Fin p → ℝ` whenever `20 ≤ p`.
2. **Binary routing plans, egress/ingress profiles, and billing objective**:
   the binary edge-indicator constraint `IsBinaryPlan`, node egress and ingress bandwidth profiles
   `nbaEgress` and `nbaIngress`, node billing cost `nbaNodeCost`, and network-wide total cost
   `nbaTotalCost`, together with equivalence to source- and arc-filtered sums and coordinatewise
   subplan monotonicity.
3. **NBA problem and integer programming formulations**:
   feasibility and optimality predicates `IsNbaFeasible` and `IsNbaOptimal` (allowing at least one
   incoming routing arc per destination) and integer-programming feasibility and optimality
   predicates `IsNbaIpFeasible` and `IsNbaIpOptimal` (requiring a single incoming routing arc per
   destination), together with finiteness of the binary plan space and existence of optimal plans
   whenever a feasible plan exists.
4. **Active transmission digraphs and multicast replication benchmark**:
   the spanning per-source, per-slot plan digraph `nbaPlanDigraph` and active induced digraph
   `nbaActiveDigraph` on non-isolated vertices, degree-sum identities, source/destination activity,
   and a concrete four-node multicast benchmark demonstrating strict cost savings (`14 < 22`) and
   strictly amplified relay egress (`1 < 2`) from intermediary data replication.

## Main declarations

- `Papers.arxiv_2203_06725.percentile95Idx`, `Papers.arxiv_2203_06725.percentile95`,
  `Papers.arxiv_2203_06725.percentile95_mono`,
  `Papers.arxiv_2203_06725.percentile95_le_of_card_gt_le`,
  `Papers.arxiv_2203_06725.percentile95_eq_zero_of_card_pos_le`,
  `Papers.arxiv_2203_06725.not_convexOn_percentile95`
- `Papers.arxiv_2203_06725.IsBinaryPlan`, `Papers.arxiv_2203_06725.nbaEgress`,
  `Papers.arxiv_2203_06725.nbaIngress`, `Papers.arxiv_2203_06725.nbaNodeCost`,
  `Papers.arxiv_2203_06725.nbaTotalCost`, `Papers.arxiv_2203_06725.nbaTotalCost_le_of_le`
- `Papers.arxiv_2203_06725.IsNbaFeasible`, `Papers.arxiv_2203_06725.IsNbaOptimal`,
  `Papers.arxiv_2203_06725.IsNbaIpFeasible`, `Papers.arxiv_2203_06725.IsNbaIpOptimal`,
  `Papers.arxiv_2203_06725.exists_isNbaOptimal_of_feasible`,
  `Papers.arxiv_2203_06725.exists_isNbaIpOptimal_of_feasible`
- `Papers.arxiv_2203_06725.nbaPlanDigraph`, `Papers.arxiv_2203_06725.nbaActiveDigraph`,
  `Papers.arxiv_2203_06725.inDegree_nbaPlanDigraph_eq_sum`,
  `Papers.arxiv_2203_06725.outDegree_nbaPlanDigraph_eq_sum`,
  `Papers.arxiv_2203_06725.nbaTotalCost_multicastRelayPlan_lt_unicastDirectPlan`

## Source correspondence

- `main.tex` (`arXiv:2203.06725v1`):
  - Section 1 (`main.tex:84–112`) and Section 2 (`main.tex:127–131`):
    95th-percentile billing (`720`-hour monthly horizon dropping the top `36` peak hours),
    non-convexity `not_convexOn_percentile95`, and intermediary multicast cost reduction
    `nbaTotalCost_multicastRelayPlan_lt_unicastDirectPlan`.
  - Section 3.1 (`main.tex:156–287`, Eqs. (3)–(14)): `IsBinaryPlan`, `nbaEgress`, `nbaIngress`,
    `nbaNodeCost`, `nbaTotalCost`, `IsNbaFeasible`, `IsNbaOptimal`,
    `percentile95_le_percentile95`, and `nbaTotalCost_le_of_le`.
  - Section 3.2 (`main.tex:293–309`): `IsNbaIpFeasible`, `IsNbaIpOptimal`, `nbaPlanDigraph`, and
    `nbaActiveDigraph`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2203_06725

/-! ### 1. 95th-Percentile Billing Calculus -/

section Percentile95

/-- Zero-based order-statistic index for 95th-percentile billing over `p` sampling slots, dropping
the top `p / 20` peak traffic samples and selecting sorted position `p - 1 - p / 20`. -/
@[expose] def percentile95Idx (p : ℕ) [NeZero p] : Fin p :=
  ⟨p - 1 - p / 20, by have := NeZero.pos p; omega⟩

/-- Definitional unfolding of `percentile95Idx`. -/
lemma percentile95Idx_def (p : ℕ) [NeZero p] :
    percentile95Idx p = ⟨p - 1 - p / 20, by have := NeZero.pos p; omega⟩ := rfl

/-- Underlying natural-number value of `percentile95Idx p`. -/
@[simp, grind =]
theorem coe_percentile95Idx (p : ℕ) [NeZero p] :
    (percentile95Idx p : ℕ) = p - 1 - p / 20 := rfl

/-- Over `p` sampling slots, `percentile95Idx p` leaves exactly `p / 20` higher indices. -/
theorem coe_percentile95Idx_add_div_twenty_add_one (p : ℕ) [NeZero p] :
    (percentile95Idx p : ℕ) + p / 20 + 1 = p := by
  have := NeZero.pos p
  simp only [coe_percentile95Idx]
  omega

/-- On a 1-slot horizon, `percentile95Idx 1` selects index `0`. -/
@[simp]
theorem percentile95Idx_one : percentile95Idx 1 = 0 := rfl

/-- On a 20-slot horizon, `percentile95Idx 20` drops the top slot and selects index `18`. -/
@[simp]
theorem percentile95Idx_twenty : percentile95Idx 20 = 18 := rfl

/-- On a 100-slot horizon, `percentile95Idx 100` drops the top 5 slots and selects index `94`. -/
@[simp]
theorem percentile95Idx_hundred : percentile95Idx 100 = 94 := rfl

/-- On a 720-hour monthly billing horizon, `percentile95Idx 720` selects 0-based index `683`
(the 684th smallest hourly sample). -/
@[simp]
theorem percentile95Idx_720 : percentile95Idx 720 = 683 := rfl

/-- On a 720-hour monthly billing horizon, exactly `36` peak hours lie strictly above
`percentile95Idx 720`. -/
theorem drop_count_percentile95Idx_720 : 720 - (percentile95Idx 720 : ℕ) - 1 = 36 := by
  decide

/-- The 95th-percentile billing operator on a finite bandwidth profile `x : Fin p → ℝ`, defined as
the order statistic of `x` at index `percentile95Idx p`. -/
@[expose]
noncomputable def percentile95 {p : ℕ} [NeZero p] (x : Fin p → ℝ) : ℝ :=
  TauCeti.orderStatistic (percentile95Idx p) x

/-- Definitional unfolding of `percentile95`. -/
lemma percentile95_def {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    percentile95 x = TauCeti.orderStatistic (percentile95Idx p) x := rfl

/-- Counting characterization of upper bounds on `percentile95 x`: the 95th percentile is at most
`r` if and only if strictly more than `percentile95Idx p` time slots satisfy `x t ≤ r`. -/
@[simp]
theorem percentile95_le_iff {p : ℕ} [NeZero p] (x : Fin p → ℝ) (r : ℝ) :
    percentile95 x ≤ r ↔
      (percentile95Idx p : ℕ) < (Finset.univ.filter fun t : Fin p ↦ x t ≤ r).card :=
  TauCeti.orderStatistic_le_iff (percentile95Idx p) x r

/-- Counting characterization of strict lower bounds on `percentile95 x`: `r < percentile95 x`
holds if and only if at most `percentile95Idx p` time slots satisfy `x t ≤ r`. -/
theorem lt_percentile95_iff {p : ℕ} [NeZero p] (x : Fin p → ℝ) (r : ℝ) :
    r < percentile95 x ↔
      (Finset.univ.filter fun t : Fin p ↦ x t ≤ r).card ≤ (percentile95Idx p : ℕ) := by
  rw [← not_le, percentile95_le_iff, not_lt]

/-- Pointwise monotonicity of the 95th-percentile billing operator. -/
@[gcongr, mono]
theorem percentile95_mono {p : ℕ} [NeZero p] : Monotone (percentile95 (p := p)) := by
  intro x y hxy
  rw [percentile95_le_iff]
  have hy :
      (percentile95Idx p : ℕ) <
        (Finset.univ.filter fun t : Fin p ↦ y t ≤ percentile95 y).card :=
    (percentile95_le_iff y (percentile95 y)).mp le_rfl
  refine hy.trans_le (Finset.card_le_card fun t ht ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  exact (hxy t).trans ht

/-- Explicit coordinatewise comparison for `percentile95`: if `x t ≤ y t` in every time slot `t`,
then `percentile95 x ≤ percentile95 y`. -/
theorem percentile95_le_percentile95 {p : ℕ} [NeZero p] {x y : Fin p → ℝ}
    (h : ∀ t, x t ≤ y t) : percentile95 x ≤ percentile95 y :=
  percentile95_mono h

/-- Decreasing a bandwidth profile in a single time slot `t` by a nonnegative amount `δ` cannot
increase its 95th-percentile charge. -/
theorem percentile95_update_sub_le {p : ℕ} [NeZero p] [DecidableEq (Fin p)]
    (x : Fin p → ℝ) (t : Fin p) {δ : ℝ} (hδ : 0 ≤ δ) :
    percentile95 (Function.update x t (x t - δ)) ≤ percentile95 x := by
  refine percentile95_le_percentile95 fun s ↦ ?_
  by_cases hst : s = t
  · subst hst
    simp [hδ]
  · simp [hst]

/-- Permuting the sampling slots leaves `percentile95` unchanged. -/
@[simp]
theorem percentile95_comp_perm {p : ℕ} [NeZero p] (x : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    percentile95 (x ∘ σ) = percentile95 x :=
  TauCeti.orderStatistic_comp_perm (percentile95Idx p) x σ

/-- The 95th percentile of a constant bandwidth profile equals that constant. -/
@[simp]
theorem percentile95_const {p : ℕ} [NeZero p] (c : ℝ) :
    percentile95 (fun _ : Fin p ↦ c) = c := by
  rw [percentile95_def, TauCeti.orderStatistic_def]

/-- Scaling every slot of a bandwidth profile by a nonnegative factor `c` scales `percentile95`
by `c`. -/
theorem percentile95_smul_nonneg {p : ℕ} [NeZero p] {c : ℝ} (hc : 0 ≤ c) (x : Fin p → ℝ) :
    percentile95 (fun t ↦ c * x t) = c * percentile95 x :=
  TauCeti.orderStatistic_comp_of_monotone (fun r ↦ c * r)
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) (percentile95Idx p) x

/-- Nonnegative bandwidth profiles have nonnegative 95th percentile. -/
theorem percentile95_nonneg {p : ℕ} [NeZero p] {x : Fin p → ℝ} (hx : ∀ t, 0 ≤ x t) :
    0 ≤ percentile95 x := by
  simpa only [percentile95_const] using percentile95_le_percentile95 hx

/-- The 95th percentile never exceeds the maximum slot bandwidth. -/
theorem percentile95_le_sup {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    percentile95 x ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  rw [percentile95_def, TauCeti.orderStatistic_def]
  exact Finset.le_sup' x (Finset.mem_univ _)

/-- The 95th percentile is at least the minimum slot bandwidth. -/
theorem inf_le_percentile95 {p : ℕ} [NeZero p] (x : Fin p → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ percentile95 x := by
  rw [percentile95_def, TauCeti.orderStatistic_def]
  exact Finset.inf'_le x (Finset.mem_univ _)

/-- On a single sampling slot `Fin 1`, `percentile95` evaluates the unique slot `0`. -/
@[simp]
theorem percentile95_fin_one (x : Fin 1 → ℝ) : percentile95 x = x 0 := by
  rw [percentile95_def, TauCeti.orderStatistic_def,
    Subsingleton.elim (Tuple.sort x (percentile95Idx 1)) 0]

/-- On horizons with fewer than `20` slots (`p / 20 = 0`), no peak slot is dropped and
`percentile95` coincides with the maximum slot bandwidth. -/
theorem percentile95_eq_sup_of_lt_twenty {p : ℕ} [NeZero p] (hp : p < 20) (x : Fin p → ℝ) :
    percentile95 x = Finset.univ.sup' Finset.univ_nonempty x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  have hidx : percentile95Idx (m + 1) = Fin.last m := by
    ext
    simp only [coe_percentile95Idx, Fin.val_last]
    omega
  rw [percentile95_def, hidx, TauCeti.orderStatistic_last]

/-- Peak-bursting bound: if at most `p / 20` sampling slots strictly exceed `b`, then
`percentile95 x ≤ b`. -/
theorem percentile95_le_of_card_gt_le {p : ℕ} [NeZero p] {x : Fin p → ℝ} {b : ℝ}
    (h : (Finset.univ.filter fun t : Fin p ↦ b < x t).card ≤ p / 20) :
    percentile95 x ≤ b := by
  classical
  rw [percentile95_le_iff, coe_percentile95Idx]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (fun t : Fin p ↦ x t ≤ b)
  have hneg :
      (Finset.univ.filter fun t : Fin p ↦ ¬ x t ≤ b) =
        Finset.univ.filter fun t : Fin p ↦ b < x t := by
    ext t
    simp [not_le]
  rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
  have hp := NeZero.pos p
  omega

/-- Free peak-bursting zero-cost threshold: a nonnegative bandwidth profile that is positive in at
most `p / 20` slots incurs zero 95th-percentile charge. -/
theorem percentile95_eq_zero_of_card_pos_le {p : ℕ} [NeZero p] {x : Fin p → ℝ}
    (hx : ∀ t, 0 ≤ x t)
    (hpos : (Finset.univ.filter fun t : Fin p ↦ 0 < x t).card ≤ p / 20) :
    percentile95 x = 0 :=
  le_antisymm (percentile95_le_of_card_gt_le hpos) (percentile95_nonneg hx)

/-- Non-convexity of 95th-percentile billing: whenever `20 ≤ p` (so `1 ≤ p / 20 < p`), the
operator `percentile95` on `Fin p → ℝ` is not convex on `Set.univ`. -/
theorem not_convexOn_percentile95 {p : ℕ} [NeZero p] (hp : 20 ≤ p) :
    ¬ ConvexOn ℝ Set.univ (percentile95 (p := p)) := by
  classical
  intro hconv
  let k : ℕ := p / 20
  have hk_pos : 0 < k := by omega
  have hk_lt : k + 1 ≤ p := by omega
  let x : Fin p → ℝ := fun t ↦ if (t : ℕ) < k then 1 else 0
  let y : Fin p → ℝ := fun t ↦ if 1 ≤ (t : ℕ) ∧ (t : ℕ) < k + 1 then 1 else 0
  have hx_nonneg : ∀ t, 0 ≤ x t := fun t ↦ by dsimp [x]; split_ifs <;> norm_num
  have hy_nonneg : ∀ t, 0 ≤ y t := fun t ↦ by dsimp [y]; split_ifs <;> norm_num
  have hx_card : (Finset.univ.filter fun t : Fin p ↦ 0 < x t).card ≤ k := by
    let embX : Fin k → Fin p := fun i ↦ ⟨i.1, by omega⟩
    have hsub :
        (Finset.univ.filter fun t : Fin p ↦ 0 < x t) ⊆
          (Finset.univ : Finset (Fin k)).image embX := by
      intro t ht
      simp only [x, mem_filter, mem_univ, true_and] at ht
      split_ifs at ht with htk
      · exact Finset.mem_image.mpr ⟨⟨t.1, htk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · exact (lt_irrefl (0 : ℝ) ht).elim
    calc
      (Finset.univ.filter fun t : Fin p ↦ 0 < x t).card
        ≤ ((Finset.univ : Finset (Fin k)).image embX).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hy_card : (Finset.univ.filter fun t : Fin p ↦ 0 < y t).card ≤ k := by
    let embY : Fin k → Fin p := fun i ↦ ⟨i.1 + 1, by omega⟩
    have hsub :
        (Finset.univ.filter fun t : Fin p ↦ 0 < y t) ⊆
          (Finset.univ : Finset (Fin k)).image embY := by
      intro t ht
      simp only [y, mem_filter, mem_univ, true_and] at ht
      split_ifs at ht with htk
      · refine Finset.mem_image.mpr ⟨⟨t.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp [embY]
        omega
      · exact (lt_irrefl (0 : ℝ) ht).elim
    calc
      (Finset.univ.filter fun t : Fin p ↦ 0 < y t).card
        ≤ ((Finset.univ : Finset (Fin k)).image embY).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hx0 : percentile95 x = 0 := percentile95_eq_zero_of_card_pos_le hx_nonneg hx_card
  have hy0 : percentile95 y = 0 := percentile95_eq_zero_of_card_pos_le hy_nonneg hy_card
  let z : Fin p → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz_le : percentile95 z ≤ 0 := by
    have hmid :=
      hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [z, hx0, hy0] using hmid
  have hz_pos : 0 < percentile95 z := by
    rw [lt_percentile95_iff, coe_percentile95Idx]
    let emb : Fin (k + 1) → Fin p := fun i ↦ ⟨i.1, by omega⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      ext
      exact congrArg (fun x : Fin p ↦ x.1) hij
    have himg_sub :
        (Finset.univ : Finset (Fin (k + 1))).image emb ⊆
          Finset.univ.filter fun t : Fin p ↦ ¬ z t ≤ 0 := by
      intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      simp only [mem_filter, mem_univ, true_and, not_le]
      change 0 < (1 / 2 : ℝ) * x (emb i) + (1 / 2 : ℝ) * y (emb i)
      by_cases hi0 : (i : ℕ) = 0
      · have hx1 : x (emb i) = 1 := by simp [x, emb, hi0, hk_pos]
        have hy_nn : 0 ≤ y (emb i) := hy_nonneg (emb i)
        linarith
      · have hy1 : y (emb i) = 1 := by
          have hi1 : 1 ≤ (i : ℕ) := by omega
          have hik : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
          simp [y, emb, hi1, hik]
        have hx_nn : 0 ≤ x (emb i) := hx_nonneg (emb i)
        linarith
    have hnot_card : k + 1 ≤ (Finset.univ.filter fun t : Fin p ↦ ¬ z t ≤ 0).card := by
      calc
        k + 1 = ((Finset.univ : Finset (Fin (k + 1))).image emb).card := by
          rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Finset.univ.filter fun t : Fin p ↦ ¬ z t ≤ 0).card := Finset.card_le_card himg_sub
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
        (fun t : Fin p ↦ z t ≤ 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  exact not_lt_of_ge hz_le hz_pos

end Percentile95

/-! ### 2. NBA Decision Plans, Bandwidth Distributions, and Billing Objective -/

section PlansAndObjective

section BinaryPlan

variable {V : Type*} {p : ℕ}

/-- A routing plan `f : Fin p → V → V → V → ℕ` is a binary bandwidth allocation plan relative to
per-slot available digraphs `avail` and source sets `sources` if every indicator `f t s i j` lies in
`{0, 1}` and can be nonzero only when `s ∈ sources t` and `(i, j)` is an available arc of
`avail t`. -/
@[expose]
def IsBinaryPlan (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  (∀ t s i j, f t s i j ≤ 1) ∧
    (∀ t s i j, f t s i j ≠ 0 → s ∈ sources t ∧ (avail t).Adj i j)

/-- Definitional unfolding of `IsBinaryPlan`. -/
lemma isBinaryPlan_def (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (f : Fin p → V → V → V → ℕ) :
    IsBinaryPlan avail sources f =
      ((∀ t s i j, f t s i j ≤ 1) ∧
        (∀ t s i j, f t s i j ≠ 0 → s ∈ sources t ∧ (avail t).Adj i j)) := rfl

/-- Characterization of `IsBinaryPlan` by upper bound `1` and support on active sources and
available arcs. -/
@[simp, grind =]
theorem isBinaryPlan_iff {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} :
    IsBinaryPlan avail sources f ↔
      (∀ t s i j, f t s i j ≤ 1) ∧
        (∀ t s i j, f t s i j ≠ 0 → s ∈ sources t ∧ (avail t).Adj i j) := .rfl

/-- Every entry of a binary plan is at most `1`. -/
theorem IsBinaryPlan.le_one {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p) (s i j : V) :
    f t s i j ≤ 1 := hf.1 t s i j

/-- Every entry of a binary plan equals either `0` or `1`. -/
theorem IsBinaryPlan.eq_zero_or_eq_one {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p) (s i j : V) :
    f t s i j = 0 ∨ f t s i j = 1 := by
  have := hf.le_one t s i j; omega

/-- Nonzero routing indicators only occur for active sources `s ∈ sources t`. -/
theorem IsBinaryPlan.mem_sources_of_ne_zero {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p} {s i j : V}
    (hne : f t s i j ≠ 0) : s ∈ sources t := (hf.2 t s i j hne).1

/-- Nonzero routing indicators only occur on available arcs `(avail t).Adj i j`. -/
theorem IsBinaryPlan.adj_of_ne_zero {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p} {s i j : V}
    (hne : f t s i j ≠ 0) : (avail t).Adj i j := (hf.2 t s i j hne).2

/-- Routing indicators vanish whenever `s ∉ sources t`. -/
theorem IsBinaryPlan.eq_zero_of_notMem_sources {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    {t : Fin p} {s : V} (hs : s ∉ sources t) (i j : V) : f t s i j = 0 := by
  by_contra hne; exact hs (hf.mem_sources_of_ne_zero hne)

/-- Routing indicators vanish whenever `(i, j)` is not an available arc in `avail t`. -/
theorem IsBinaryPlan.eq_zero_of_not_adj {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p} (s : V)
    {i j : V} (hadj : ¬ (avail t).Adj i j) : f t s i j = 0 := by
  by_contra hne; exact hadj (hf.adj_of_ne_zero hne)

/-- On a loopless available network `avail t`, all diagonal indicators `f t s i i` vanish. -/
theorem IsBinaryPlan.eq_zero_diag {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p}
    (hloop : (avail t).IsLoopless) (s i : V) : f t s i i = 0 :=
  hf.eq_zero_of_not_adj s (hloop i)

/-- Downward closure (subplan monotonicity) of `IsBinaryPlan` under coordinatewise domination. -/
theorem IsBinaryPlan.mono {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f f' : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (hle : ∀ t s i j, f' t s i j ≤ f t s i j) : IsBinaryPlan avail sources f' :=
  ⟨fun t s i j ↦ (hle t s i j).trans (hf.le_one t s i j),
    fun t s i j hne ↦ hf.2 t s i j (by have := hle t s i j; omega)⟩

end BinaryPlan

section EgressIngress

variable {V : Type*} [Fintype V] {p : ℕ}

/-- Egress bandwidth of node `i` in time slot `t` under per-source stream weights `w` and routing
plan `f`. -/
@[expose]
def nbaEgress (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) (i : V) (t : Fin p) : ℝ :=
  ∑ s : V, w t s * (∑ j : V, (f t s i j : ℝ))

/-- Definitional unfolding of `nbaEgress`. -/
lemma nbaEgress_def (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) :
    nbaEgress w f = fun i t ↦ ∑ s : V, w t s * (∑ j : V, (f t s i j : ℝ)) := rfl

/-- Pointwise evaluation of `nbaEgress`. -/
@[simp, grind =]
theorem nbaEgress_apply (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) (i : V) (t : Fin p) :
    nbaEgress w f i t = ∑ s : V, w t s * (∑ j : V, (f t s i j : ℝ)) := rfl

/-- Ingress bandwidth of node `i` in time slot `t` under per-source stream weights `w` and routing
plan `f`. -/
@[expose]
def nbaIngress (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) (i : V) (t : Fin p) : ℝ :=
  ∑ s : V, w t s * (∑ h : V, (f t s h i : ℝ))

/-- Definitional unfolding of `nbaIngress`. -/
lemma nbaIngress_def (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) :
    nbaIngress w f = fun i t ↦ ∑ s : V, w t s * (∑ h : V, (f t s h i : ℝ)) := rfl

/-- Pointwise evaluation of `nbaIngress`. -/
@[simp, grind =]
theorem nbaIngress_apply (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) (i : V) (t : Fin p) :
    nbaIngress w f i t = ∑ s : V, w t s * (∑ h : V, (f t s h i : ℝ)) := rfl

/-- 95th-percentile billing cost incurred at node `i`, charging unit price `u i` times the maximum
of its 95th-percentile egress and 95th-percentile ingress bandwidths. -/
@[expose]
noncomputable def nbaNodeCost [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ)
    (f : Fin p → V → V → V → ℕ) (i : V) : ℝ :=
  u i * max (percentile95 (nbaEgress w f i)) (percentile95 (nbaIngress w f i))

/-- Definitional unfolding of `nbaNodeCost`. -/
lemma nbaNodeCost_def [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) :
    nbaNodeCost u w f =
      fun i ↦ u i * max (percentile95 (nbaEgress w f i)) (percentile95 (nbaIngress w f i)) := rfl

/-- Pointwise evaluation of `nbaNodeCost`. -/
@[simp, grind =]
theorem nbaNodeCost_apply [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ)
    (f : Fin p → V → V → V → ℕ) (i : V) :
    nbaNodeCost u w f i =
      u i * max (percentile95 (nbaEgress w f i)) (percentile95 (nbaIngress w f i)) := rfl

/-- Network-wide total bandwidth cost over a billing cycle, summing `nbaNodeCost` across all nodes
`i : V`. -/
@[expose]
noncomputable def nbaTotalCost [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ)
    (f : Fin p → V → V → V → ℕ) : ℝ :=
  ∑ i : V, nbaNodeCost u w f i

/-- Definitional unfolding of `nbaTotalCost`. -/
lemma nbaTotalCost_def [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ) (f : Fin p → V → V → V → ℕ) :
    nbaTotalCost u w f = ∑ i : V, nbaNodeCost u w f i := rfl

/-- Pointwise sum formula for `nbaTotalCost`. -/
@[simp, grind =]
theorem nbaTotalCost_apply [NeZero p] (u : V → ℝ) (w : Fin p → V → ℝ)
    (f : Fin p → V → V → V → ℕ) :
    nbaTotalCost u w f = ∑ i : V, nbaNodeCost u w f i := rfl

/-- Under `IsBinaryPlan`, summing outgoing indicators over all `j : V` agrees with summing over
available out-neighbors `(avail t).Adj i j`. -/
theorem IsBinaryPlan.sum_out_filter_adj_eq {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p)
    [DecidableRel (avail t).Adj] (s i : V) :
    (Finset.univ.filter fun j : V ↦ (avail t).Adj i j).sum (fun j ↦ f t s i j) =
      ∑ j : V, f t s i j :=
  Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hj ↦
    hf.eq_zero_of_not_adj s (by simpa using hj)

/-- Under `IsBinaryPlan`, summing incoming indicators over all `h : V` agrees with summing over
available in-neighbors `(avail t).Adj h j`. -/
theorem IsBinaryPlan.sum_in_filter_adj_eq {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p)
    [DecidableRel (avail t).Adj] (s j : V) :
    (Finset.univ.filter fun h : V ↦ (avail t).Adj h j).sum (fun h ↦ f t s h j) =
      ∑ h : V, f t s h j :=
  Finset.sum_subset (Finset.filter_subset _ _) fun _ _ hh ↦
    hf.eq_zero_of_not_adj s (by simpa using hh)

/-- Under `IsBinaryPlan`, `nbaEgress` coincides with the double sum restricted to active sources
`s ∈ sources t` and available outgoing arcs `(avail t).Adj i j`. -/
theorem IsBinaryPlan.nbaEgress_eq_sum_filter {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (w : Fin p → V → ℝ) (i : V) (t : Fin p)
    [DecidablePred (· ∈ sources t)] [DecidableRel (avail t).Adj] :
    nbaEgress w f i t =
      ∑ s ∈ Finset.univ.filter (· ∈ sources t),
        w t s * ∑ j ∈ Finset.univ.filter (fun j ↦ (avail t).Adj i j), (f t s i j : ℝ) := by
  rw [nbaEgress_apply]; symm
  calc
    (∑ s ∈ Finset.univ.filter (· ∈ sources t),
        w t s * ∑ j ∈ Finset.univ.filter (fun j ↦ (avail t).Adj i j), (f t s i j : ℝ))
      = ∑ s ∈ Finset.univ.filter (· ∈ sources t), w t s * ∑ j : V, (f t s i j : ℝ) :=
        Finset.sum_congr rfl fun s _ ↦ by
          congr 1; exact_mod_cast hf.sum_out_filter_adj_eq t s i
    _ = ∑ s : V, w t s * ∑ j : V, (f t s i j : ℝ) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ by
          simp [hf.eq_zero_of_notMem_sources (by simpa using hs)]

/-- Under `IsBinaryPlan`, `nbaIngress` coincides with the double sum restricted to active sources
`s ∈ sources t` and available incoming arcs `(avail t).Adj h i`. -/
theorem IsBinaryPlan.nbaIngress_eq_sum_filter {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (w : Fin p → V → ℝ) (i : V) (t : Fin p)
    [DecidablePred (· ∈ sources t)] [DecidableRel (avail t).Adj] :
    nbaIngress w f i t =
      ∑ s ∈ Finset.univ.filter (· ∈ sources t),
        w t s * ∑ h ∈ Finset.univ.filter (fun h ↦ (avail t).Adj h i), (f t s h i : ℝ) := by
  rw [nbaIngress_apply]; symm
  calc
    (∑ s ∈ Finset.univ.filter (· ∈ sources t),
        w t s * ∑ h ∈ Finset.univ.filter (fun h ↦ (avail t).Adj h i), (f t s h i : ℝ))
      = ∑ s ∈ Finset.univ.filter (· ∈ sources t), w t s * ∑ h : V, (f t s h i : ℝ) :=
        Finset.sum_congr rfl fun s _ ↦ by
          congr 1; exact_mod_cast hf.sum_in_filter_adj_eq t s i
    _ = ∑ s : V, w t s * ∑ h : V, (f t s h i : ℝ) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ by
          simp [hf.eq_zero_of_notMem_sources (by simpa using hs)]

/-- Egress bandwidth is nonnegative whenever `f` is a binary plan and active source weights are
nonnegative. -/
theorem nbaEgress_nonneg {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {w : Fin p → V → ℝ} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    {t : Fin p} (hw : ∀ s ∈ sources t, 0 ≤ w t s) (i : V) :
    0 ≤ nbaEgress w f i t := by
  rw [nbaEgress_apply]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  by_cases hs : s ∈ sources t
  · exact mul_nonneg (hw s hs) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · simp [hf.eq_zero_of_notMem_sources hs]

/-- Ingress bandwidth is nonnegative whenever `f` is a binary plan and active source weights are
nonnegative. -/
theorem nbaIngress_nonneg {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {w : Fin p → V → ℝ} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    {t : Fin p} (hw : ∀ s ∈ sources t, 0 ≤ w t s) (i : V) :
    0 ≤ nbaIngress w f i t := by
  rw [nbaIngress_apply]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  by_cases hs : s ∈ sources t
  · exact mul_nonneg (hw s hs) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · simp [hf.eq_zero_of_notMem_sources hs]

/-- Node billing cost is nonnegative under nonnegative unit price and nonnegative active source
weights. -/
theorem nbaNodeCost_nonneg [NeZero p] {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {u : V → ℝ} {w : Fin p → V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) {i : V} (hu : 0 ≤ u i)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) :
    0 ≤ nbaNodeCost u w f i :=
  mul_nonneg hu (le_max_of_le_left (percentile95_nonneg fun t ↦ nbaEgress_nonneg hf (hw t) i))

/-- Total network billing cost is nonnegative under nonnegative unit prices and nonnegative active
source weights. -/
theorem nbaTotalCost_nonneg [NeZero p] {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {u : V → ℝ} {w : Fin p → V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (hu : ∀ i, 0 ≤ u i)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) :
    0 ≤ nbaTotalCost u w f :=
  Finset.sum_nonneg fun i _ ↦ nbaNodeCost_nonneg hf (hu i) hw

/-- Subplan monotonicity for `nbaEgress`: deleting arcs from a binary plan `f` cannot increase any
node's egress bandwidth when active source weights are nonnegative. -/
theorem nbaEgress_le_of_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {w : Fin p → V → ℝ} {f f' : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (hle : ∀ t s i j, f' t s i j ≤ f t s i j) (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s)
    (i : V) (t : Fin p) :
    nbaEgress w f' i t ≤ nbaEgress w f i t := by
  have hf' : IsBinaryPlan avail sources f' := hf.mono hle
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ sources t
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (hw t s hs)
    exact_mod_cast hle t s i j
  · simp [hf.eq_zero_of_notMem_sources hs, hf'.eq_zero_of_notMem_sources hs]

/-- Subplan monotonicity for `nbaIngress`: deleting arcs from a binary plan `f` cannot increase any
node's ingress bandwidth when active source weights are nonnegative. -/
theorem nbaIngress_le_of_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {w : Fin p → V → ℝ} {f f' : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (hle : ∀ t s i j, f' t s i j ≤ f t s i j) (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s)
    (i : V) (t : Fin p) :
    nbaIngress w f' i t ≤ nbaIngress w f i t := by
  have hf' : IsBinaryPlan avail sources f' := hf.mono hle
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ sources t
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) (hw t s hs)
    exact_mod_cast hle t s h i
  · simp [hf.eq_zero_of_notMem_sources hs, hf'.eq_zero_of_notMem_sources hs]

/-- Subplan monotonicity for `nbaNodeCost`: deleting arcs from a binary plan `f` cannot increase
the 95th-percentile billing cost at node `i` when active source weights and unit prices are
nonnegative. -/
theorem nbaNodeCost_le_of_le [NeZero p] {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {u : V → ℝ} {w : Fin p → V → ℝ} {f f' : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (hle : ∀ t s i j, f' t s i j ≤ f t s i j)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) (i : V) :
    nbaNodeCost u w f' i ≤ nbaNodeCost u w f i :=
  mul_le_mul_of_nonneg_left
    (max_le_max (percentile95_le_percentile95 (nbaEgress_le_of_le hf hle hw i))
      (percentile95_le_percentile95 (nbaIngress_le_of_le hf hle hw i)))
    (hu i)

/-- Subplan monotonicity for `nbaTotalCost`: deleting arcs from a binary plan `f` cannot increase
total network billing cost when active source weights and unit prices are nonnegative. -/
theorem nbaTotalCost_le_of_le [NeZero p] {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {u : V → ℝ} {w : Fin p → V → ℝ} {f f' : Fin p → V → V → V → ℕ}
    (hf : IsBinaryPlan avail sources f) (hle : ∀ t s i j, f' t s i j ≤ f t s i j)
    (hw : ∀ t, ∀ s ∈ sources t, 0 ≤ w t s) (hu : ∀ i, 0 ≤ u i) :
    nbaTotalCost u w f' ≤ nbaTotalCost u w f :=
  Finset.sum_le_sum fun i _ ↦ nbaNodeCost_le_of_le hf hle hw hu i

end EgressIngress

end PlansAndObjective

/-! ### 3. Initial NBA Formulation and Integer Programming Formulation -/

section Formulations

section Feasibility

variable {V : Type*} [Fintype V] {p : ℕ}

/-- Initial feasibility predicate for the Network Bandwidth Allocation (NBA) problem: `f` is a
binary routing plan on `avail` and `sources` such that in every time slot `t`, every source
transmits out along at least one arc, every destination receives along at least one arc, egress and
ingress capacities `cOut` and `cIn` are respected at every node, and every non-destination node has
per-source incoming arc count at most its outgoing arc count (permitting data replication). -/
@[expose]
def IsNbaFeasible (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  IsBinaryPlan avail sources f ∧
    (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
    (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, 1 ≤ ∑ i : V, f t s i j) ∧
    (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
    (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
    (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s → ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k)

/-- Definitional unfolding of `IsNbaFeasible`. -/
lemma isNbaFeasible_def (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) :
    IsNbaFeasible avail sources dests w cIn cOut f =
      (IsBinaryPlan avail sources f ∧
        (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, 1 ≤ ∑ i : V, f t s i j) ∧
        (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
        (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s →
          ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k)) := rfl

/-- Characterization of `IsNbaFeasible`. -/
@[simp, grind =]
theorem isNbaFeasible_iff {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} :
    IsNbaFeasible avail sources dests w cIn cOut f ↔
      IsBinaryPlan avail sources f ∧
        (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, 1 ≤ ∑ i : V, f t s i j) ∧
        (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
        (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s →
          ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k) := .rfl

/-- Every NBA-feasible plan is a binary routing plan. -/
theorem IsNbaFeasible.isBinaryPlan {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f) :
    IsBinaryPlan avail sources f := hf.1

/-- Source transmission constraint extracted from `IsNbaFeasible`. -/
theorem IsNbaFeasible.source_out {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) : 1 ≤ ∑ j : V, f t s s j := hf.2.1 t s hs

/-- Destination reception constraint extracted from `IsNbaFeasible`. -/
theorem IsNbaFeasible.dest_in {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) {j : V} (hj : j ∈ dests t s) :
    1 ≤ ∑ i : V, f t s i j := hf.2.2.1 t s hs j hj

/-- Node egress capacity constraint extracted from `IsNbaFeasible`. -/
theorem IsNbaFeasible.egress_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (t : Fin p) (i : V) : nbaEgress w f i t ≤ cOut i := hf.2.2.2.1 t i

/-- Node ingress capacity constraint extracted from `IsNbaFeasible`. -/
theorem IsNbaFeasible.ingress_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (t : Fin p) (i : V) : nbaIngress w f i t ≤ cIn i := hf.2.2.2.2.1 t i

/-- Non-destination data-replication flow inequality extracted from `IsNbaFeasible`. -/
theorem IsNbaFeasible.flow_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) {j : V} (hj : j ∉ dests t s) :
    ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k := hf.2.2.2.2.2 t s hs j hj

/-- Optimality predicate for the initial NBA formulation: `f` is NBA-feasible and achieves minimum
`nbaTotalCost u w` among all NBA-feasible plans. -/
@[expose]
def IsNbaOptimal [NeZero p] (u : V → ℝ) (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  IsNbaFeasible avail sources dests w cIn cOut f ∧
    ∀ f', IsNbaFeasible avail sources dests w cIn cOut f' →
      nbaTotalCost u w f ≤ nbaTotalCost u w f'

/-- Definitional unfolding of `IsNbaOptimal`. -/
lemma isNbaOptimal_def [NeZero p] (u : V → ℝ) (avail : Fin p → Digraph V)
    (sources : Fin p → Set V) (dests : Fin p → V → Set V) (w : Fin p → V → ℝ)
    (cIn cOut : V → ℝ) (f : Fin p → V → V → V → ℕ) :
    IsNbaOptimal u avail sources dests w cIn cOut f =
      (IsNbaFeasible avail sources dests w cIn cOut f ∧
        ∀ f', IsNbaFeasible avail sources dests w cIn cOut f' →
          nbaTotalCost u w f ≤ nbaTotalCost u w f') := rfl

/-- Characterization of `IsNbaOptimal`. -/
@[simp, grind =]
theorem isNbaOptimal_iff [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ} :
    IsNbaOptimal u avail sources dests w cIn cOut f ↔
      IsNbaFeasible avail sources dests w cIn cOut f ∧
        ∀ f', IsNbaFeasible avail sources dests w cIn cOut f' →
          nbaTotalCost u w f ≤ nbaTotalCost u w f' := .rfl

/-- Every NBA-optimal plan is NBA-feasible. -/
theorem IsNbaOptimal.isNbaFeasible [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaOptimal u avail sources dests w cIn cOut f) :
    IsNbaFeasible avail sources dests w cIn cOut f := hf.1

/-- Total cost optimality bound extracted from `IsNbaOptimal`. -/
theorem IsNbaOptimal.totalCost_le [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f f' : Fin p → V → V → V → ℕ}
    (hf : IsNbaOptimal u avail sources dests w cIn cOut f)
    (hf' : IsNbaFeasible avail sources dests w cIn cOut f') :
    nbaTotalCost u w f ≤ nbaTotalCost u w f' := hf.2 f' hf'

/-- Integer programming (IP) feasibility predicate for the NBA problem, tightening the destination
reception inequality `1 ≤ ∑ i, f t s i j` to the exact single-incoming-arc constraint
`∑ i, f t s i j = 1` for every `s ∈ sources t` and `j ∈ dests t s`. -/
@[expose]
def IsNbaIpFeasible (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  IsBinaryPlan avail sources f ∧
    (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
    (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, ∑ i : V, f t s i j = 1) ∧
    (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
    (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
    (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s → ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k)

/-- Definitional unfolding of `IsNbaIpFeasible`. -/
lemma isNbaIpFeasible_def (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) :
    IsNbaIpFeasible avail sources dests w cIn cOut f =
      (IsBinaryPlan avail sources f ∧
        (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, ∑ i : V, f t s i j = 1) ∧
        (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
        (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s →
          ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k)) := rfl

/-- Characterization of `IsNbaIpFeasible`. -/
@[simp, grind =]
theorem isNbaIpFeasible_iff {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} :
    IsNbaIpFeasible avail sources dests w cIn cOut f ↔
      IsBinaryPlan avail sources f ∧
        (∀ t, ∀ s ∈ sources t, 1 ≤ ∑ j : V, f t s s j) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j ∈ dests t s, ∑ i : V, f t s i j = 1) ∧
        (∀ t i, nbaEgress w f i t ≤ cOut i) ∧
        (∀ t i, nbaIngress w f i t ≤ cIn i) ∧
        (∀ t, ∀ s ∈ sources t, ∀ j, j ∉ dests t s →
          ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k) := .rfl

/-- Every IP-feasible NBA plan is a binary routing plan. -/
theorem IsNbaIpFeasible.isBinaryPlan {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f) :
    IsBinaryPlan avail sources f := hf.1

/-- Source transmission constraint extracted from `IsNbaIpFeasible`. -/
theorem IsNbaIpFeasible.source_out {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) : 1 ≤ ∑ j : V, f t s s j := hf.2.1 t s hs

/-- Exact unit incoming-arc destination constraint extracted from `IsNbaIpFeasible`. -/
theorem IsNbaIpFeasible.dest_in_eq_one {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) {j : V} (hj : j ∈ dests t s) :
    ∑ i : V, f t s i j = 1 := hf.2.2.1 t s hs j hj

/-- Node egress capacity constraint extracted from `IsNbaIpFeasible`. -/
theorem IsNbaIpFeasible.egress_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (t : Fin p) (i : V) : nbaEgress w f i t ≤ cOut i := hf.2.2.2.1 t i

/-- Node ingress capacity constraint extracted from `IsNbaIpFeasible`. -/
theorem IsNbaIpFeasible.ingress_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (t : Fin p) (i : V) : nbaIngress w f i t ≤ cIn i := hf.2.2.2.2.1 t i

/-- Non-destination data-replication flow inequality extracted from `IsNbaIpFeasible`. -/
theorem IsNbaIpFeasible.flow_le {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f)
    (t : Fin p) {s : V} (hs : s ∈ sources t) {j : V} (hj : j ∉ dests t s) :
    ∑ i : V, f t s i j ≤ ∑ k : V, f t s j k := hf.2.2.2.2.2 t s hs j hj

/-- Every IP-feasible NBA plan satisfies the initial NBA feasibility predicate `IsNbaFeasible`. -/
theorem IsNbaIpFeasible.isNbaFeasible {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {dests : Fin p → V → Set V} {w : Fin p → V → ℝ} {cIn cOut : V → ℝ}
    {f : Fin p → V → V → V → ℕ} (hf : IsNbaIpFeasible avail sources dests w cIn cOut f) :
    IsNbaFeasible avail sources dests w cIn cOut f :=
  ⟨hf.isBinaryPlan, hf.source_out, fun t _ hs _ hj ↦ (hf.dest_in_eq_one t hs hj).ge,
    hf.egress_le, hf.ingress_le, hf.flow_le⟩

/-- Optimality predicate for the NBA integer programming formulation: `f` is IP-feasible and
minimizes `nbaTotalCost u w` over all IP-feasible NBA plans. -/
@[expose]
def IsNbaIpOptimal [NeZero p] (u : V → ℝ) (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (f : Fin p → V → V → V → ℕ) : Prop :=
  IsNbaIpFeasible avail sources dests w cIn cOut f ∧
    ∀ f', IsNbaIpFeasible avail sources dests w cIn cOut f' →
      nbaTotalCost u w f ≤ nbaTotalCost u w f'

/-- Definitional unfolding of `IsNbaIpOptimal`. -/
lemma isNbaIpOptimal_def [NeZero p] (u : V → ℝ) (avail : Fin p → Digraph V)
    (sources : Fin p → Set V) (dests : Fin p → V → Set V) (w : Fin p → V → ℝ)
    (cIn cOut : V → ℝ) (f : Fin p → V → V → V → ℕ) :
    IsNbaIpOptimal u avail sources dests w cIn cOut f =
      (IsNbaIpFeasible avail sources dests w cIn cOut f ∧
        ∀ f', IsNbaIpFeasible avail sources dests w cIn cOut f' →
          nbaTotalCost u w f ≤ nbaTotalCost u w f') := rfl

/-- Characterization of `IsNbaIpOptimal`. -/
@[simp, grind =]
theorem isNbaIpOptimal_iff [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ} :
    IsNbaIpOptimal u avail sources dests w cIn cOut f ↔
      IsNbaIpFeasible avail sources dests w cIn cOut f ∧
        ∀ f', IsNbaIpFeasible avail sources dests w cIn cOut f' →
          nbaTotalCost u w f ≤ nbaTotalCost u w f' := .rfl

/-- Every IP-optimal NBA plan is IP-feasible. -/
theorem IsNbaIpOptimal.isNbaIpFeasible [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaIpOptimal u avail sources dests w cIn cOut f) :
    IsNbaIpFeasible avail sources dests w cIn cOut f := hf.1

/-- Total cost optimality bound extracted from `IsNbaIpOptimal`. -/
theorem IsNbaIpOptimal.totalCost_le [NeZero p] {u : V → ℝ} {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f f' : Fin p → V → V → V → ℕ}
    (hf : IsNbaIpOptimal u avail sources dests w cIn cOut f)
    (hf' : IsNbaIpFeasible avail sources dests w cIn cOut f') :
    nbaTotalCost u w f ≤ nbaTotalCost u w f' := hf.2 f' hf'

end Feasibility

/-- On a finite node set `V`, the set of binary routing plans `IsBinaryPlan avail sources` is
finite. -/
theorem finite_setOf_isBinaryPlan {V : Type*} [Finite V] {p : ℕ}
    (avail : Fin p → Digraph V) (sources : Fin p → Set V) :
    {f : Fin p → V → V → V → ℕ | IsBinaryPlan avail sources f}.Finite := by
  let toNatPlan : (Fin p → V → V → V → Fin 2) → (Fin p → V → V → V → ℕ) :=
    fun g t s i j ↦ (g t s i j : ℕ)
  refine (Set.finite_range toNatPlan).subset fun f hf ↦ ?_
  refine ⟨fun t s i j ↦ ⟨f t s i j, by have := hf.le_one t s i j; omega⟩, ?_⟩
  ext t s i j; rfl

/-- On a finite node set `V`, the set of NBA-feasible plans is finite. -/
theorem finite_setOf_isNbaFeasible {V : Type*} [Fintype V] {p : ℕ}
    (avail : Fin p → Digraph V) (sources : Fin p → Set V) (dests : Fin p → V → Set V)
    (w : Fin p → V → ℝ) (cIn cOut : V → ℝ) :
    {f : Fin p → V → V → V → ℕ | IsNbaFeasible avail sources dests w cIn cOut f}.Finite :=
  (finite_setOf_isBinaryPlan avail sources).subset fun _ hf ↦ hf.isBinaryPlan

/-- On a finite node set `V`, the set of IP-feasible NBA plans is finite. -/
theorem finite_setOf_isNbaIpFeasible {V : Type*} [Fintype V] {p : ℕ}
    (avail : Fin p → Digraph V) (sources : Fin p → Set V) (dests : Fin p → V → Set V)
    (w : Fin p → V → ℝ) (cIn cOut : V → ℝ) :
    {f : Fin p → V → V → V → ℕ | IsNbaIpFeasible avail sources dests w cIn cOut f}.Finite :=
  (finite_setOf_isBinaryPlan avail sources).subset fun _ hf ↦ hf.isBinaryPlan

/-- Finite attainment for the initial NBA problem: whenever at least one NBA-feasible plan exists,
an NBA-optimal plan exists. -/
theorem exists_isNbaOptimal_of_feasible {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    (u : V → ℝ) (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (hfeas : ∃ f, IsNbaFeasible avail sources dests w cIn cOut f) :
    ∃ f, IsNbaOptimal u avail sources dests w cIn cOut f := by
  have hfin := finite_setOf_isNbaFeasible avail sources dests w cIn cOut
  obtain ⟨f₀, hf₀⟩ := hfeas
  have hne : hfin.toFinset.Nonempty := ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  obtain ⟨f, hf_mem, hf_min⟩ := hfin.toFinset.exists_min_image (nbaTotalCost u w) hne
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

/-- Finite attainment for the NBA integer programming model: whenever at least one IP-feasible NBA
plan exists, an IP-optimal NBA plan exists. -/
theorem exists_isNbaIpOptimal_of_feasible {V : Type*} [Fintype V] {p : ℕ} [NeZero p]
    (u : V → ℝ) (avail : Fin p → Digraph V) (sources : Fin p → Set V)
    (dests : Fin p → V → Set V) (w : Fin p → V → ℝ) (cIn cOut : V → ℝ)
    (hfeas : ∃ f, IsNbaIpFeasible avail sources dests w cIn cOut f) :
    ∃ f, IsNbaIpOptimal u avail sources dests w cIn cOut f := by
  have hfin := finite_setOf_isNbaIpFeasible avail sources dests w cIn cOut
  obtain ⟨f₀, hf₀⟩ := hfeas
  have hne : hfin.toFinset.Nonempty := ⟨f₀, hfin.mem_toFinset.mpr hf₀⟩
  obtain ⟨f, hf_mem, hf_min⟩ := hfin.toFinset.exists_min_image (nbaTotalCost u w) hne
  exact ⟨f, hfin.mem_toFinset.mp hf_mem, fun f' hf' ↦ hf_min f' (hfin.mem_toFinset.mpr hf')⟩

end Formulations

/-! ### 4. Active Transmission Digraphs and Multicast Replication Benchmark -/

section ActiveDigraphs

variable {V : Type*} {p : ℕ}

/-- Spanning transmission digraph on `V` for data originating at source `s` in time slot `t` under
plan `f`, containing directed arc `(i, j)` precisely when `f t s i j = 1`. -/
@[expose]
def nbaPlanDigraph (f : Fin p → V → V → V → ℕ) (t : Fin p) (s : V) : Digraph V where
  Adj i j := f t s i j = 1

/-- Definitional unfolding of `nbaPlanDigraph`. -/
lemma nbaPlanDigraph_def (f : Fin p → V → V → V → ℕ) (t : Fin p) (s : V) :
    nbaPlanDigraph f t s = ⟨fun i j ↦ f t s i j = 1⟩ := rfl

/-- Adjacency characterization for `nbaPlanDigraph`. -/
@[simp, grind =]
theorem nbaPlanDigraph_adj (f : Fin p → V → V → V → ℕ) (t : Fin p) (s i j : V) :
    (nbaPlanDigraph f t s).Adj i j ↔ f t s i j = 1 := .rfl

/-- Active transmission digraph `G_s^{(t)}` induced by `nbaPlanDigraph f t s` on the subtype of
non-isolated (`Digraph.IsActive`) vertices. -/
@[expose]
def nbaActiveDigraph (f : Fin p → V → V → V → ℕ) (t : Fin p) (s : V) :
    Digraph {v : V // (nbaPlanDigraph f t s).IsActive v} :=
  (nbaPlanDigraph f t s).induce {v : V | (nbaPlanDigraph f t s).IsActive v}

/-- Definitional unfolding of `nbaActiveDigraph`. -/
lemma nbaActiveDigraph_def (f : Fin p → V → V → V → ℕ) (t : Fin p) (s : V) :
    nbaActiveDigraph f t s =
      (nbaPlanDigraph f t s).induce {v : V | (nbaPlanDigraph f t s).IsActive v} := rfl

/-- Adjacency characterization for `nbaActiveDigraph`. -/
@[simp, grind =]
theorem nbaActiveDigraph_adj (f : Fin p → V → V → V → ℕ) (t : Fin p) (s : V)
    (u v : {v : V // (nbaPlanDigraph f t s).IsActive v}) :
    (nbaActiveDigraph f t s).Adj u v ↔ f t s u.1 v.1 = 1 := by
  simp [nbaActiveDigraph]

/-- Every arc of `nbaPlanDigraph f t s` for a binary plan `f` belongs to `avail t`. -/
theorem IsBinaryPlan.nbaPlanDigraph_le_avail {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p) (s : V) :
    nbaPlanDigraph f t s ≤ avail t :=
  fun _ _ hadj ↦
    hf.adj_of_ne_zero (by rw [nbaPlanDigraph_adj] at hadj; rw [hadj]; exact one_ne_zero)

/-- When `avail t` is loopless and `f` is a binary plan, `nbaPlanDigraph f t s` is loopless. -/
theorem isLoopless_nbaPlanDigraph {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p}
    (hloop : (avail t).IsLoopless) (s : V) :
    (nbaPlanDigraph f t s).IsLoopless :=
  hloop.anti (hf.nbaPlanDigraph_le_avail t s)

/-- When `avail t` is loopless and `f` is a binary plan, `nbaActiveDigraph f t s` is loopless. -/
theorem isLoopless_nbaActiveDigraph {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) {t : Fin p}
    (hloop : (avail t).IsLoopless) (s : V) :
    (nbaActiveDigraph f t s).IsLoopless :=
  (isLoopless_nbaPlanDigraph hf hloop s).induce _

/-- Vertex activity characterization in `nbaPlanDigraph` under `IsBinaryPlan`: a node `i` belongs
to the active vertex set `V_s^{(t)}` if and only if `∃ j, 1 ≤ f t s i j ∨ f t s j i = 1`. -/
theorem isActive_nbaPlanDigraph_iff {avail : Fin p → Digraph V} {sources : Fin p → Set V}
    {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f) (t : Fin p) (s i : V) :
    (nbaPlanDigraph f t s).IsActive i ↔ ∃ j : V, 1 ≤ f t s i j ∨ f t s j i = 1 := by
  rw [Digraph.isActive_iff]
  refine exists_congr fun j ↦ ?_
  have := hf.le_one t s i j
  simp only [nbaPlanDigraph_adj]; omega

/-- Under `IsBinaryPlan`, the digraph indegree of `j` in `nbaPlanDigraph f t s` equals the incoming
indicator sum `∑ i, f t s i j`. -/
theorem inDegree_nbaPlanDigraph_eq_sum [Fintype V] {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (t : Fin p) (s j : V) :
    (nbaPlanDigraph f t s).inDegree j = ∑ i : V, f t s i j := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hf.eq_zero_or_eq_one t s i j with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Under `IsBinaryPlan`, the digraph outdegree of `i` in `nbaPlanDigraph f t s` equals the
outgoing indicator sum `∑ j, f t s i j`. -/
theorem outDegree_nbaPlanDigraph_eq_sum [Fintype V] {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {f : Fin p → V → V → V → ℕ} (hf : IsBinaryPlan avail sources f)
    (t : Fin p) (s i : V) :
    (nbaPlanDigraph f t s).outDegree i = ∑ j : V, f t s i j := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hf.eq_zero_or_eq_one t s i j with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Every active source `s ∈ sources t` of an NBA-feasible plan has at least one outgoing routing
arc and is therefore active in `nbaPlanDigraph f t s`. -/
theorem isActive_source_of_isNbaFeasible [Fintype V] {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaFeasible avail sources dests w cIn cOut f) {t : Fin p} {s : V}
    (hs : s ∈ sources t) :
    (nbaPlanDigraph f t s).IsActive s := by
  have hpos : ∑ j : V, f t s s j ≠ 0 := by have := hf.source_out t hs; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hj1 : f t s s j = 1 := by have := hf.isBinaryPlan.le_one t s s j; omega
  exact Digraph.IsActive.of_adj_left hj1

/-- Every destination `j ∈ dests t s` of an active source `s ∈ sources t` under an NBA-feasible
plan has at least one incoming routing arc and is therefore active in `nbaPlanDigraph f t s`. -/
theorem isActive_dest_of_isNbaFeasible [Fintype V] {avail : Fin p → Digraph V}
    {sources : Fin p → Set V} {dests : Fin p → V → Set V} {w : Fin p → V → ℝ}
    {cIn cOut : V → ℝ} {f : Fin p → V → V → V → ℕ}
    (hf : IsNbaFeasible avail sources dests w cIn cOut f) {t : Fin p} {s : V}
    (hs : s ∈ sources t) {j : V} (hj : j ∈ dests t s) :
    (nbaPlanDigraph f t s).IsActive j := by
  have hpos : ∑ i : V, f t s i j ≠ 0 := by have := hf.dest_in t hs hj; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hi1 : f t s i j = 1 := by have := hf.isBinaryPlan.le_one t s i j; omega
  exact Digraph.IsActive.of_adj_right hi1

end ActiveDigraphs

section MulticastBenchmark

/-- Unit bandwidth prices on `Fin 4` for the multicast benchmark: source `0` has high unit price
`10`, while intermediary relay `1` and destinations `2, 3` each have unit price `1`. -/
@[expose]
def benchmarkUnitPrice : Fin 4 → ℝ
  | 0 => 10
  | _ => 1

/-- Complete loopless available link topology on `Fin 4` in every sampling slot. -/
@[expose]
def benchmarkAvail (p : ℕ) : Fin p → Digraph (Fin 4) :=
  fun _ ↦ (⊤ : Digraph (Fin 4)).loopless

/-- Single active source `{0}` in every sampling slot. -/
@[expose]
def benchmarkSources (p : ℕ) : Fin p → Set (Fin 4) :=
  fun _ ↦ ({0} : Set (Fin 4))

/-- Destination set `{2, 3}` for source `0` (and empty otherwise) in every sampling slot. -/
@[expose]
def benchmarkDests (p : ℕ) : Fin p → Fin 4 → Set (Fin 4) :=
  fun _ s ↦ if s = 0 then ({2, 3} : Set (Fin 4)) else ∅

/-- Unit required stream bandwidth `1` across all sampling slots and nodes. -/
@[expose]
def benchmarkWeight (p : ℕ) : Fin p → Fin 4 → ℝ :=
  fun _ _ ↦ 1

/-- Uniform positive node bandwidth capacity `10` on `Fin 4`. -/
@[expose]
def benchmarkCap : Fin 4 → ℝ :=
  fun _ ↦ 10

/-- Relay multicast routing tree `0 → 1 → {2, 3}` replicating source `0`'s stream at intermediary
node `1` across every sampling slot. -/
@[expose]
def multicastRelayPlan (p : ℕ) : Fin p → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  fun _ s i j ↦
    if s = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 2 ∨ j = 3))) then 1 else 0

/-- Direct unicast routing plan `0 → {2, 3}` sending separate copies from expensive source `0`
directly to destinations `2` and `3`. -/
@[expose]
def unicastDirectPlan (p : ℕ) : Fin p → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  fun _ s i j ↦
    if s = 0 ∧ i = 0 ∧ (j = 2 ∨ j = 3) then 1 else 0

private lemma nbaEgress_multicastRelayPlan_eq (p : ℕ) (t : Fin p) :
    nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 0 t = 1 ∧
      nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 1 t = 2 ∧
      nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 2 t = 0 ∧
      nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 3 t = 0 := by
  simp only [nbaEgress_apply, benchmarkWeight, multicastRelayPlan, Fin.sum_univ_four]; norm_num

private lemma nbaIngress_multicastRelayPlan_eq (p : ℕ) (t : Fin p) :
    nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 0 t = 0 ∧
      nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 1 t = 1 ∧
      nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 2 t = 1 ∧
      nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 3 t = 1 := by
  simp only [nbaIngress_apply, benchmarkWeight, multicastRelayPlan, Fin.sum_univ_four]; norm_num

private lemma nbaEgress_unicastDirectPlan_eq (p : ℕ) (t : Fin p) :
    nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 0 t = 2 ∧
      nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 1 t = 0 ∧
      nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 2 t = 0 ∧
      nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 3 t = 0 := by
  simp only [nbaEgress_apply, benchmarkWeight, unicastDirectPlan, Fin.sum_univ_four]; norm_num

private lemma nbaIngress_unicastDirectPlan_eq (p : ℕ) (t : Fin p) :
    nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 0 t = 0 ∧
      nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 1 t = 0 ∧
      nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 2 t = 1 ∧
      nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 3 t = 1 := by
  simp only [nbaIngress_apply, benchmarkWeight, unicastDirectPlan, Fin.sum_univ_four]; norm_num

/-- At intermediary relay node `1`, `multicastRelayPlan` has ingress bandwidth `1` strictly smaller
than egress bandwidth `2` due to in-network data replication. -/
theorem ingress_lt_egress_multicastRelayPlan {p : ℕ} (t : Fin p) :
    nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 1 t <
      nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 1 t := by
  rw [(nbaIngress_multicastRelayPlan_eq p t).2.1, (nbaEgress_multicastRelayPlan_eq p t).2.1]
  norm_num

/-- The relay multicast tree `0 → 1 → {2, 3}` satisfies all NBA integer programming constraints. -/
theorem isNbaIpFeasible_multicastRelayPlan (p : ℕ) :
    IsNbaIpFeasible (benchmarkAvail p) (benchmarkSources p) (benchmarkDests p)
      (benchmarkWeight p) benchmarkCap benchmarkCap (multicastRelayPlan p) := by
  refine ⟨⟨fun _ _ _ _ ↦ by dsimp [multicastRelayPlan]; split_ifs <;> omega, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t s i j hne
    dsimp [multicastRelayPlan] at hne
    split_ifs at hne with h
    · refine ⟨h.1, ?_⟩
      simp only [benchmarkAvail, Digraph.loopless_adj, Digraph.top_adj, true_and]
      rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
    · exact (hne rfl).elim
  · intro t s hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    rw [Fin.sum_univ_four]; simp [multicastRelayPlan]
  · intro t s hs j hj
    rcases Set.mem_singleton_iff.mp hs with rfl
    simp only [benchmarkDests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl <;> (rw [Fin.sum_univ_four]; simp [multicastRelayPlan])
  · intro t i
    have he := nbaEgress_multicastRelayPlan_eq p t
    rcases i with ⟨_ | _ | _ | _ | _, _⟩
    · change nbaEgress _ _ 0 t ≤ benchmarkCap 0; rw [he.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 1 t ≤ benchmarkCap 1; rw [he.2.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 2 t ≤ benchmarkCap 2; rw [he.2.2.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 3 t ≤ benchmarkCap 3; rw [he.2.2.2, benchmarkCap]; norm_num
    · omega
  · intro t i
    have hi := nbaIngress_multicastRelayPlan_eq p t
    rcases i with ⟨_ | _ | _ | _ | _, _⟩
    · change nbaIngress _ _ 0 t ≤ benchmarkCap 0; rw [hi.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 1 t ≤ benchmarkCap 1; rw [hi.2.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 2 t ≤ benchmarkCap 2; rw [hi.2.2.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 3 t ≤ benchmarkCap 3; rw [hi.2.2.2, benchmarkCap]; norm_num
    · omega
  · intro t s hs j hj
    rcases Set.mem_singleton_iff.mp hs with rfl
    simp only [benchmarkDests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases j with ⟨_ | _ | _ | _ | _, _⟩
    · change ∑ i, multicastRelayPlan p t 0 i 0 ≤ ∑ k, multicastRelayPlan p t 0 0 k
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [multicastRelayPlan]
    · change ∑ i, multicastRelayPlan p t 0 i 1 ≤ ∑ k, multicastRelayPlan p t 0 1 k
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [multicastRelayPlan]
    · exact (hj (.inl rfl)).elim
    · exact (hj (.inr rfl)).elim
    · omega

/-- The direct unicast plan `0 → {2, 3}` satisfies all NBA integer programming constraints. -/
theorem isNbaIpFeasible_unicastDirectPlan (p : ℕ) :
    IsNbaIpFeasible (benchmarkAvail p) (benchmarkSources p) (benchmarkDests p)
      (benchmarkWeight p) benchmarkCap benchmarkCap (unicastDirectPlan p) := by
  refine ⟨⟨fun _ _ _ _ ↦ by dsimp [unicastDirectPlan]; split_ifs <;> omega, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t s i j hne
    dsimp [unicastDirectPlan] at hne
    split_ifs at hne with h
    · refine ⟨h.1, ?_⟩
      simp only [benchmarkAvail, Digraph.loopless_adj, Digraph.top_adj, true_and]
      rcases h with ⟨_, rfl, rfl | rfl⟩ <;> decide
    · exact (hne rfl).elim
  · intro t s hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    rw [Fin.sum_univ_four]; simp [unicastDirectPlan]
  · intro t s hs j hj
    rcases Set.mem_singleton_iff.mp hs with rfl
    simp only [benchmarkDests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl <;> (rw [Fin.sum_univ_four]; simp [unicastDirectPlan])
  · intro t i
    have he := nbaEgress_unicastDirectPlan_eq p t
    rcases i with ⟨_ | _ | _ | _ | _, _⟩
    · change nbaEgress _ _ 0 t ≤ benchmarkCap 0; rw [he.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 1 t ≤ benchmarkCap 1; rw [he.2.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 2 t ≤ benchmarkCap 2; rw [he.2.2.1, benchmarkCap]; norm_num
    · change nbaEgress _ _ 3 t ≤ benchmarkCap 3; rw [he.2.2.2, benchmarkCap]; norm_num
    · omega
  · intro t i
    have hi := nbaIngress_unicastDirectPlan_eq p t
    rcases i with ⟨_ | _ | _ | _ | _, _⟩
    · change nbaIngress _ _ 0 t ≤ benchmarkCap 0; rw [hi.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 1 t ≤ benchmarkCap 1; rw [hi.2.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 2 t ≤ benchmarkCap 2; rw [hi.2.2.1, benchmarkCap]; norm_num
    · change nbaIngress _ _ 3 t ≤ benchmarkCap 3; rw [hi.2.2.2, benchmarkCap]; norm_num
    · omega
  · intro t s hs j hj
    rcases Set.mem_singleton_iff.mp hs with rfl
    simp only [benchmarkDests, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases j with ⟨_ | _ | _ | _ | _, _⟩
    · change ∑ i, unicastDirectPlan p t 0 i 0 ≤ ∑ k, unicastDirectPlan p t 0 0 k
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [unicastDirectPlan]
    · change ∑ i, unicastDirectPlan p t 0 i 1 ≤ ∑ k, unicastDirectPlan p t 0 1 k
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [unicastDirectPlan]
    · exact (hj (.inl rfl)).elim
    · exact (hj (.inr rfl)).elim
    · omega

/-- Total billing cost of the relay multicast tree `0 → 1 → {2, 3}` equals `14` (`10 + 2 + 1 + 1`).
-/
theorem nbaTotalCost_multicastRelayPlan {p : ℕ} [NeZero p] :
    nbaTotalCost benchmarkUnitPrice (benchmarkWeight p) (multicastRelayPlan p) = 14 := by
  have he0 : nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 0 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaEgress_multicastRelayPlan_eq p t).1
  have he1 : nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 1 = fun _ ↦ 2 :=
    funext fun t ↦ (nbaEgress_multicastRelayPlan_eq p t).2.1
  have he2 : nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 2 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaEgress_multicastRelayPlan_eq p t).2.2.1
  have he3 : nbaEgress (benchmarkWeight p) (multicastRelayPlan p) 3 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaEgress_multicastRelayPlan_eq p t).2.2.2
  have hi0 : nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 0 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaIngress_multicastRelayPlan_eq p t).1
  have hi1 : nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 1 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaIngress_multicastRelayPlan_eq p t).2.1
  have hi2 : nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 2 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaIngress_multicastRelayPlan_eq p t).2.2.1
  have hi3 : nbaIngress (benchmarkWeight p) (multicastRelayPlan p) 3 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaIngress_multicastRelayPlan_eq p t).2.2.2
  rw [nbaTotalCost_apply, Fin.sum_univ_four]
  simp only [nbaNodeCost_apply, benchmarkUnitPrice, he0, he1, he2, he3, hi0, hi1, hi2, hi3,
    percentile95_const]
  norm_num

/-- Total billing cost of the direct unicast plan `0 → {2, 3}` equals `22` (`20 + 0 + 1 + 1`). -/
theorem nbaTotalCost_unicastDirectPlan {p : ℕ} [NeZero p] :
    nbaTotalCost benchmarkUnitPrice (benchmarkWeight p) (unicastDirectPlan p) = 22 := by
  have he0 : nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 0 = fun _ ↦ 2 :=
    funext fun t ↦ (nbaEgress_unicastDirectPlan_eq p t).1
  have he1 : nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 1 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaEgress_unicastDirectPlan_eq p t).2.1
  have he2 : nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 2 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaEgress_unicastDirectPlan_eq p t).2.2.1
  have he3 : nbaEgress (benchmarkWeight p) (unicastDirectPlan p) 3 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaEgress_unicastDirectPlan_eq p t).2.2.2
  have hi0 : nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 0 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaIngress_unicastDirectPlan_eq p t).1
  have hi1 : nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 1 = fun _ ↦ 0 :=
    funext fun t ↦ (nbaIngress_unicastDirectPlan_eq p t).2.1
  have hi2 : nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 2 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaIngress_unicastDirectPlan_eq p t).2.2.1
  have hi3 : nbaIngress (benchmarkWeight p) (unicastDirectPlan p) 3 = fun _ ↦ 1 :=
    funext fun t ↦ (nbaIngress_unicastDirectPlan_eq p t).2.2.2
  rw [nbaTotalCost_apply, Fin.sum_univ_four]
  simp only [nbaNodeCost_apply, benchmarkUnitPrice, he0, he1, he2, he3, hi0, hi1, hi2, hi3,
    percentile95_const]
  norm_num

/-- Intermediary data replication strictly reduces total 95th-percentile billing cost (`14 < 22`)
relative to direct unicast transmission from an expensive source. -/
theorem nbaTotalCost_multicastRelayPlan_lt_unicastDirectPlan {p : ℕ} [NeZero p] :
    nbaTotalCost benchmarkUnitPrice (benchmarkWeight p) (multicastRelayPlan p) <
      nbaTotalCost benchmarkUnitPrice (benchmarkWeight p) (unicastDirectPlan p) := by
  rw [nbaTotalCost_multicastRelayPlan, nbaTotalCost_unicastDirectPlan]; norm_num

end MulticastBenchmark

end Papers.arxiv_2203_06725
