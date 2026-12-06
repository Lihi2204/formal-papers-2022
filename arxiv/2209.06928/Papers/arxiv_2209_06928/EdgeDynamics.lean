module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Snedeker, "Limit Cycles of AdaBoost",
   arXiv:2209.06928 (v1), https://arxiv.org/abs/2209.06928. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Interval.FareyMap
public import Papers.arxiv_2209_06928.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Continued-Fraction Edge Dynamics and the Three-Weight Update

Formalizes Sections 3 and 4 of Conor Snedeker, "Limit Cycles of AdaBoost" (`arXiv:2209.06928v1`):

1. **Gauss map and Farey map cycles (`main.tex` Section 3)**:
   fixed point $\varphi^{-1} = (\sqrt{5} - 1) / 2$ of `GenContFract.gaussMap`, the Farey map
   `fareyMap` and inverse branches `fareyLeft`, `fareyRight` (recalled from
   `PaperLib.Dynamics.Interval.FareyMap`), agreement with `GenContFract.gaussMap` on
   $(1/2, 1]$, fixed-point and $2$-cycle properties, derivative contraction and attraction of
   `fareyRight` iterates to $\varphi^{-1}$, attraction of `Dynamics.fareyLeft` iterates to $0$,
   quadratic irrationality of periodic points of `fareyMap` in $(0, 1]$, the definition
   `IsFareyMapCycle` of a cycle on the Farey map inverses, and the proof that every edge in a
   Farey-map cycle is a periodic point of `Dynamics.fareyMap` in $(0, 1)$, hence a real
   quadratic irrational (`Real.IsQuadraticIrrational`).
2. **Four-term edge formula (`prop:fourterm`)**:
   expansion of `edge (weightUpdate w_prev η_prev r_prev) η_curr` over `IPlus`, `IMinus`,
   `JPlus`, `JMinus`.
3. **Three-weight edge update (`thm:3wgt`) and Farey branch specializations**:
   `HasSimplifiedEdgeUpdate`, forward proof under `JMinus = ∅` / `NablaStep`, positive-weight
   if-and-only-if equivalences (stepwise, trajectory-level, and for `IsOptimalAdaBoostRun`),
   and characterizations of `r_curr = Dynamics.fareyRight r_prev` and
   `r_curr = Dynamics.fareyLeft r_prev`.

## Main declarations

- `gaussMap_goldenRatio_inv`, `gaussMap_sub_one_div_two`, `tendsto_iterate_fareyLeft`.
- `fareyMap`, `fareyLeft`, `fareyRight`, `fareyMap_eq_gaussMap_of_half_lt`,
  `fareyMap_goldenRatio_inv`, `fareyMap_sub_one_div_two`, `fareyMap_inv_sqrt_two`,
  `fareyMap_sqrt_two_sub_one`, `minimalPeriod_fareyMap_inv_sqrt_two`, `fareyMap_fareyLeft`,
  `fareyMap_fareyRight`, `fareyLeft_fareyMap`, `fareyRight_fareyMap`, `fareyRight_goldenRatio_inv`,
  `fareyRight_sub_one_div_two`, `fareyRight_fixedPt_iff`, `hasDerivAt_fareyRight`,
  `abs_deriv_fareyRight_lt_one`, `tendsto_iterate_fareyRight`, `fareyLeft_zero`,
  `isQuadraticIrrational_of_isPeriodicPt_fareyMap`.
- `IsFareyMapCycle`, `IsFareyMapCycle.isPeriodicPt`, `IsFareyMapCycle.isQuadraticIrrational`,
  `IsFareyMapCycle.irrational`, `IsFareyMapCycle.irrational_div_one_sub`.
- `edge_eq_sum_mul_weightUpdate`, `edge_eq_four_term_sum`, `edge_succ_eq_four_term_sum`.
- `HasSimplifiedEdgeUpdate`, `edge_update_of_JMinus_eq_empty`,
  `JMinus_eq_empty_iff_edge_update`, `nablaStep_iff_edge_update`,
  `hasPeriodicLearningConditionFrom_iff_forall_edge_update`,
  `IsOptimalAdaBoostRun.hasPeriodicLearningCondition_iff_edge_update`.
- `edge_eq_fareyRight_iff`, `edge_eq_fareyLeft_iff`.

## Source correspondence

- `main.tex`:
  - Section 3 Proposition (L232–243): `gaussMap_goldenRatio_inv`, `gaussMap_sub_one_div_two`.
  - Section 3 Farey map, Gauss agreement, $2$-cycle, and periodic quadratic irrationality
    (L245–270): `fareyMap`, `fareyMap_eq_gaussMap_of_half_lt`, `fareyMap_goldenRatio_inv`,
    `fareyMap_sub_one_div_two`, `isQuadraticIrrational_of_isPeriodicPt_fareyMap`,
    `fareyMap_inv_sqrt_two`, `fareyMap_sqrt_two_sub_one`, `minimalPeriod_fareyMap_inv_sqrt_two`.
  - Section 3 Farey map inverses, fixed points, derivative contraction, and attraction
    (L274–322, L367): `fareyLeft`, `fareyRight`, `fareyMap_fareyLeft`, `fareyMap_fareyRight`,
    `fareyLeft_fareyMap`, `fareyRight_fareyMap`, `fareyRight_goldenRatio_inv`,
    `fareyRight_sub_one_div_two`, `fareyRight_fixedPt_iff`, `hasDerivAt_fareyRight`,
    `abs_deriv_fareyRight_lt_one`, `tendsto_iterate_fareyRight`, `fareyLeft_zero`,
    `tendsto_iterate_fareyLeft`.
  - Cycle on the Farey map inverses (L326): `IsFareyMapCycle` and its periodicity and quadratic
    irrationality consequences.
  - `prop:fourterm` / `eq:inverse` (L334–349): `edge_eq_sum_mul_weightUpdate`,
    `edge_eq_four_term_sum`, `edge_succ_eq_four_term_sum`.
  - Edge update definition & `thm:3wgt` / `eqn:edgeupdate` (L353–363, L458–483):
    `HasSimplifiedEdgeUpdate`, `JMinus_eq_empty_iff_edge_update`, `nablaStep_iff_edge_update`,
    `hasPeriodicLearningConditionFrom_iff_forall_edge_update`,
    `IsOptimalAdaBoostRun.hasPeriodicLearningCondition_iff_edge_update`.
  - Farey inverse specializations (L367–370): `edge_eq_fareyRight_iff`, `edge_eq_fareyLeft_iff`.

## Formalization notes

- For Theorem 13 (`thm:3wgt`, `main.tex:357–363`), the converse direction requires strictly
  positive weights (`∀ i, 0 < w_prev i`), which holds automatically along any
  `IsOptimalAdaBoostRun` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_06928

open Filter Finset Function Set Topology

/-! ### Section 3: Gauss Map Fixed Point, Left-Branch Attraction, and Farey Map Cycles -/

section ContinuedFractionMaps

/-- The golden-ratio reciprocal `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is a fixed point of the
Gauss continued-fraction map `GenContFract.gaussMap` (`main.tex` L232–243). -/
theorem gaussMap_goldenRatio_inv :
    GenContFract.gaussMap Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ := by
  rw [GenContFract.gaussMap_eq_fract_inv, inv_inv]
  have hgt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlt : Real.goldenRatio < 2 := by
    rw [Real.goldenRatio]
    have hsqrt : √5 < 3 := by
      have h5 : (5 : ℝ) < 3 ^ 2 := by norm_num
      have hs := Real.sqrt_lt_sqrt (by norm_num) h5
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at hs
    linarith
  have hfl : ⌊Real.goldenRatio⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num [hgt.le], by norm_num [hlt]⟩
  rw [Int.fract, hfl, Int.cast_one]
  rw [Real.inv_goldenRatio, Real.goldenConj]
  rw [Real.goldenRatio]
  ring

/-- Explicit `(√5 - 1) / 2` form of `gaussMap_goldenRatio_inv`. -/
theorem gaussMap_sub_one_div_two :
    GenContFract.gaussMap ((√5 - 1) / 2) = (√5 - 1) / 2 := by
  have hphi : (√5 - 1) / 2 = Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    ring
  rw [hphi]
  exact gaussMap_goldenRatio_inv

/-- The Farey interval map `F(x) = x / (1 - x)` for `x < 1 / 2` and `(1 - x) / x` for
`1 / 2 ≤ x` (`main.tex` L247–256). -/
abbrev fareyMap {K : Type*} [Field K] [LinearOrder K] (x : K) : K :=
  Dynamics.fareyMap x

/-- The left Farey inverse branch `L(x) = x / (x + 1)` (`main.tex` L274–280, `eqn:inverses`). -/
abbrev fareyLeft {K : Type*} [Field K] (x : K) : K :=
  Dynamics.fareyLeft x

/-- The right Farey inverse branch `R(x) = 1 / (x + 1)` (`main.tex` L274–280, `eqn:inverses`). -/
abbrev fareyRight {K : Type*} [Field K] (x : K) : K :=
  Dynamics.fareyRight x

/-- On `(1 / 2, 1]`, the Farey map `fareyMap` agrees identically with `GenContFract.gaussMap`
(`main.tex:245`; see `README.md` `## Formalization Notes` for the endpoint `x = 1 / 2`). -/
theorem fareyMap_eq_gaussMap_of_half_lt {x : ℝ} (hx : x ∈ Ioc (1 / 2 : ℝ) 1) :
    fareyMap x = GenContFract.gaussMap x :=
  Dynamics.fareyMap_eq_gaussMap_of_half_lt hx

/-- The golden-ratio reciprocal `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is a fixed point of
`fareyMap` (`main.tex` L247–256). -/
theorem fareyMap_goldenRatio_inv :
    fareyMap Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ :=
  Dynamics.fareyMap_goldenRatio_inv

/-- Explicit `(√5 - 1) / 2` form of `fareyMap_goldenRatio_inv` (`main.tex` L255). -/
theorem fareyMap_sub_one_div_two :
    fareyMap ((√5 - 1) / 2) = (√5 - 1) / 2 := by
  have hphi : (√5 - 1) / 2 = Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    ring
  rw [hphi]
  exact fareyMap_goldenRatio_inv

/-- Evaluating `fareyMap` at `1 / √2` yields `√2 - 1` (`main.tex` L264–270). -/
theorem fareyMap_inv_sqrt_two : fareyMap (1 / √2) = √2 - 1 :=
  Dynamics.fareyMap_inv_sqrt_two

/-- Evaluating `fareyMap` at `√2 - 1` yields `1 / √2` (`main.tex` L264–270). -/
theorem fareyMap_sqrt_two_sub_one : fareyMap (√2 - 1) = 1 / √2 :=
  Dynamics.fareyMap_sqrt_two_sub_one

/-- `{1 / √2, √2 - 1}` forms a minimal period-`2` cycle of `fareyMap` (`main.tex` L264–270). -/
theorem minimalPeriod_fareyMap_inv_sqrt_two :
    IsPeriodicPt (fareyMap : ℝ → ℝ) 2 (1 / √2) ∧
      minimalPeriod (fareyMap : ℝ → ℝ) (1 / √2) = 2 :=
  Dynamics.minimalPeriod_fareyMap_inv_sqrt_two

/-- `fareyLeft` is a right inverse to `fareyMap` on `[0, 1]`
(`main.tex` L274–280, `eqn:inverses`). -/
theorem fareyMap_fareyLeft {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fareyMap (fareyLeft x) = x :=
  Dynamics.fareyMap_fareyLeft hx

/-- `fareyRight` is a right inverse to `fareyMap` on `[0, 1]`
(`main.tex` L274–280, `eqn:inverses`). -/
theorem fareyMap_fareyRight {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fareyMap (fareyRight x) = x :=
  Dynamics.fareyMap_fareyRight hx

/-- `fareyLeft` is a left inverse to `fareyMap` on `[0, 1 / 2)`
(`main.tex` L274–280, `eqn:inverses`). -/
theorem fareyLeft_fareyMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2)) :
    fareyLeft (fareyMap x) = x := by
  have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
  rw [fareyLeft, fareyMap, Dynamics.fareyMap_of_lt_half hx.2, Dynamics.fareyLeft_def]
  field_simp [h1mx]
  ring

/-- `fareyRight` is a left inverse to `fareyMap` on `[1 / 2, 1]`
(`main.tex` L274–280, `eqn:inverses`). -/
theorem fareyRight_fareyMap {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    fareyRight (fareyMap x) = x := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  rw [fareyRight, fareyMap, Dynamics.fareyMap_of_half_le hx.1, Dynamics.fareyRight_def]
  field_simp [hx0]
  ring

/-- The golden-ratio reciprocal `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is a fixed point of
`fareyRight` (`main.tex` L313). -/
theorem fareyRight_goldenRatio_inv :
    fareyRight Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ :=
  Dynamics.fareyRight_goldenRatio_inv

/-- Explicit `(√5 - 1) / 2` form of `fareyRight_goldenRatio_inv` (`main.tex` L313). -/
theorem fareyRight_sub_one_div_two :
    fareyRight ((√5 - 1) / 2) = (√5 - 1) / 2 :=
  Dynamics.fareyRight_sub_one_div_two

/-- On `[0, ∞)`, `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is the unique fixed point of `fareyRight`
(`main.tex` L367). -/
theorem fareyRight_fixedPt_iff {x : ℝ} (hx : 0 ≤ x) :
    fareyRight x = x ↔ x = Real.goldenRatio⁻¹ := by
  constructor
  · intro hfix
    have hconst : (fun s : ℕ ↦ (fareyRight : ℝ → ℝ)^[s] x) = Function.const ℕ x := by
      funext s
      exact Function.IsFixedPt.iterate hfix s
    have htend := Dynamics.tendsto_iterate_fareyRight hx
    rw [show (fun s ↦ Dynamics.fareyRight^[s] x) = Function.const ℕ x from hconst] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  · rintro rfl
    exact fareyRight_goldenRatio_inv

/-- Derivative of `fareyRight` at any `x ≠ -1`: `deriv fareyRight x = -((x + 1) ^ 2)⁻¹`
(`main.tex` L313). -/
theorem hasDerivAt_fareyRight {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt (fareyRight : ℝ → ℝ) (-((x + 1) ^ 2)⁻¹) x :=
  Dynamics.hasDerivAt_fareyRight hx

/-- For every `x > 0` (in particular `x ∈ (0, 1]`), `|deriv fareyRight x| < 1`
(`main.tex` L313). -/
theorem abs_deriv_fareyRight_lt_one {x : ℝ} (hx : 0 < x) :
    |deriv (fareyRight : ℝ → ℝ) x| < 1 :=
  Dynamics.abs_deriv_fareyRight_lt_one hx

/-- For every `x ≥ 0` (in particular `x ∈ [0, 1]`), iterates `fareyRight^[s] x` converge to
`Real.goldenRatio⁻¹ = (√5 - 1) / 2` (`main.tex` L320–322). -/
theorem tendsto_iterate_fareyRight {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s ↦ (fareyRight : ℝ → ℝ)^[s] x) atTop (𝓝 Real.goldenRatio⁻¹) :=
  Dynamics.tendsto_iterate_fareyRight hx

/-- Evaluating `fareyLeft` at `0` yields `0` (`main.tex` L313). -/
theorem fareyLeft_zero : fareyLeft (0 : ℝ) = 0 :=
  Dynamics.fareyLeft_zero

/-- Every periodic point of `fareyMap` in `(0, 1]` of positive period is a real quadratic
irrational (`main.tex` L258). -/
theorem isQuadraticIrrational_of_isPeriodicPt_fareyMap {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {k : ℕ} (hk : 0 < k) (hper : IsPeriodicPt (fareyMap : ℝ → ℝ) k x) :
    Real.IsQuadraticIrrational x :=
  Dynamics.isQuadraticIrrational_of_isPeriodicPt_fareyMap hx0 hx1 hk hper

/-- Explicit iterate formula for `Dynamics.fareyLeft`:
`fareyLeft^[s] x = x / ((s : ℝ) * x + 1)` for `x ≥ 0`. -/
theorem fareyLeft_iterate_eq {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    Dynamics.fareyLeft^[s] x = x / ((s : ℝ) * x + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Dynamics.fareyLeft_def]
    have hden : (0 : ℝ) < (s : ℝ) * x + 1 := by positivity
    rw [div_add_one hden.ne', div_div_div_cancel_right₀ hden.ne']
    push_cast
    ring_nf

/-- For every `x ≥ 0`, iterates `Dynamics.fareyLeft^[s] x` converge to the attracting fixed point
`0` (`main.tex` L313). -/
theorem tendsto_iterate_fareyLeft {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s ↦ Dynamics.fareyLeft^[s] x) atTop (𝓝 0) := by
  have hbound : ∀ s : ℕ, 0 ≤ Dynamics.fareyLeft^[s] x ∧
      Dynamics.fareyLeft^[s] x ≤ x / ((s : ℝ) * x + 1) := by
    intro s
    rw [fareyLeft_iterate_eq hx s]
    exact ⟨div_nonneg hx (by positivity), le_rfl⟩
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hconst : (fun s ↦ Dynamics.fareyLeft^[s] (0 : ℝ)) = Function.const ℕ 0 := by
      funext s
      rw [fareyLeft_iterate_eq le_rfl s]
      simp
    rw [hconst]
    exact tendsto_const_nhds
  · have hden : Tendsto (fun s : ℕ ↦ (s : ℝ) * x + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hxpos).atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun s : ℕ ↦ x / ((s : ℝ) * x + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have heq : (fun s : ℕ ↦ Dynamics.fareyLeft^[s] x) =
        fun s : ℕ ↦ x / ((s : ℝ) * x + 1) := by
      funext s
      exact fareyLeft_iterate_eq hx s
    rwa [heq]

/-- A sequence of AdaBoost edges `r : ℕ → ℝ` forms a **cycle on the Farey map inverses** (or
**cycle on the Farey map**) of period `k > 0` starting from iteration `l` (`main.tex` L326) if for
all `m ≥ l`, `r m ∈ Ioc 0 1`, `r (m + 1)` equals `Dynamics.fareyLeft (r m)` or
`Dynamics.fareyRight (r m)`, `r (m + k) = r m`, and `r l, ..., r (l + k - 1)` are pairwise
distinct. -/
def IsFareyMapCycle (r : ℕ → ℝ) (l k : ℕ) : Prop :=
  0 < k ∧
    (∀ m, l ≤ m → r m ∈ Ioc (0 : ℝ) 1) ∧
      (∀ m, l ≤ m →
        r (m + 1) = Dynamics.fareyLeft (r m) ∨ r (m + 1) = Dynamics.fareyRight (r m)) ∧
        (∀ m, l ≤ m → r (m + k) = r m) ∧
          ∀ i j, i < k → j < k → i ≠ j → r (l + i) ≠ r (l + j)

/-- Definitional characterization of `IsFareyMapCycle`. -/
theorem isFareyMapCycle_iff {r : ℕ → ℝ} {l k : ℕ} :
    IsFareyMapCycle r l k ↔
      0 < k ∧
        (∀ m, l ≤ m → r m ∈ Ioc (0 : ℝ) 1) ∧
          (∀ m, l ≤ m →
            r (m + 1) = Dynamics.fareyLeft (r m) ∨ r (m + 1) = Dynamics.fareyRight (r m)) ∧
            (∀ m, l ≤ m → r (m + k) = r m) ∧
              ∀ i j, i < k → j < k → i ≠ j → r (l + i) ≠ r (l + j) := by
  rfl

namespace IsFareyMapCycle

variable {r : ℕ → ℝ} {l k : ℕ}

/-- Every step of a Farey-map cycle satisfies `Dynamics.fareyMap (r (m + 1)) = r m`. -/
theorem fareyMap_succ (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    Dynamics.fareyMap (r (m + 1)) = r m := by
  have hmem := hcyc.2.1 m hm
  have hIcc : r m ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2⟩
  rcases hcyc.2.2.1 m hm with hL | hR
  · rw [hL]
    exact Dynamics.fareyMap_fareyLeft hIcc
  · rw [hR]
    exact Dynamics.fareyMap_fareyRight hIcc

/-- Iterating `Dynamics.fareyMap` backward `n` times along a Farey-map cycle recovers `r m` from
`r (m + n)`. -/
theorem fareyMap_iterate (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) (n : ℕ) :
    Dynamics.fareyMap^[n] (r (m + n)) = r m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, show m + (n + 1) = (m + n) + 1 by omega,
      hcyc.fareyMap_succ (by omega), ih hm]

/-- Periodicity over integer multiples `c * k` (`r (m + c * k) = r m`, `main.tex` L326). -/
theorem periodic_add_mul (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) (c : ℕ) :
    r (m + c * k) = r m := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← add_assoc, hcyc.2.2.2.1 (m + c * k) (by omega), ih]

/-- Every edge in a Farey-map cycle is a periodic point of `Dynamics.fareyMap` of period `k`. -/
theorem isPeriodicPt (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    IsPeriodicPt Dynamics.fareyMap k (r m) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  have hiter := hcyc.fareyMap_iterate hm k
  rwa [hcyc.2.2.2.1 m hm] at hiter

/-- Every edge in a Farey-map cycle is a real quadratic irrational (`main.tex` L258, L525). -/
theorem isQuadraticIrrational (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    Real.IsQuadraticIrrational (r m) := by
  have hmem := hcyc.2.1 m hm
  exact Dynamics.isQuadraticIrrational_of_isPeriodicPt_fareyMap
    hmem.1 hmem.2 hcyc.1 (hcyc.isPeriodicPt hm)

/-- Every edge in a Farey-map cycle is irrational. -/
theorem irrational (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    Irrational (r m) :=
  (hcyc.isQuadraticIrrational hm).irrational

/-- Every edge in a Farey-map cycle satisfies `0 < r m < 1`. -/
theorem mem_Ioo (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    r m ∈ Ioo (0 : ℝ) 1 := by
  have hmem := hcyc.2.1 m hm
  have hne : r m ≠ 1 := by
    intro heq
    have hirr := hcyc.irrational hm
    exact hirr ⟨1, by simpa using heq.symm⟩
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

/-- For every edge `r m` in a Farey-map cycle, `r m / (1 - r m)` is irrational (`main.tex` L524). -/
theorem irrational_div_one_sub (hcyc : IsFareyMapCycle r l k) {m : ℕ} (hm : l ≤ m) :
    Irrational (r m / (1 - r m)) := by
  intro ⟨q, hq⟩
  have hmem := hcyc.mem_Ioo hm
  have h1mr : 1 - r m ≠ 0 := sub_ne_zero.mpr hmem.2.ne'
  have hirr := hcyc.irrational hm
  have hq_add : (q : ℝ) + 1 ≠ 0 := by
    have hpos : 0 < r m / (1 - r m) := div_pos hmem.1 (sub_pos.mpr hmem.2)
    have hq_pos : (0 : ℝ) < q := hq ▸ hpos
    linarith
  have heq : r m = ((q / (q + 1) : ℚ) : ℝ) := by
    push_cast
    have hmul : r m = (q : ℝ) * (1 - r m) := (div_eq_iff h1mr).mp hq.symm
    field_simp [hq_add]
    linarith
  exact hirr ⟨q / (q + 1), heq.symm⟩

end IsFareyMapCycle

end ContinuedFractionMaps

/-! ### Section 4: Four-Term Edge Formula and Three-Weight Edge Update -/

section FourTermAndThreeWeight

variable {ι : Type*} [Fintype ι]

private lemma sum_fourPartition {η_prev η_curr : ι → ℤ}
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr) (f : ι → ℝ) :
    ∑ i ∈ IPlus η_prev η_curr, f i + ∑ i ∈ IMinus η_prev η_curr, f i +
        ∑ j ∈ JPlus η_prev η_curr, f j + ∑ j ∈ JMinus η_prev η_curr, f j =
      ∑ i, f i := by
  rw [sum_IPlus_add_sum_IMinus h_prev, add_assoc, sum_JPlus_add_sum_JMinus h_prev,
    sum_Iset_add_sum_Jset h_curr]

/-- Intermediate identity in the proof of Proposition `prop:fourterm` (`main.tex` L346):
`edge (weightUpdate w_prev η_prev r_prev) η_curr =
∑ i, (η_curr i : ℝ) * (w_prev i / (1 + (η_prev i : ℝ) * r_prev))`. -/
theorem edge_eq_sum_mul_weightUpdate {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev : ℝ} (h_curr : IsMistakeDichotomy η_curr)
    (hw : w_curr = weightUpdate w_prev η_prev r_prev) :
    edge w_curr η_curr = ∑ i, (η_curr i : ℝ) * (w_prev i / (1 + (η_prev i : ℝ) * r_prev)) := by
  rw [edge_eq_sum_mul _ h_curr, hw]
  simp_rw [weightUpdate_apply, mul_comm]

/-- **Four-term edge formula** (`prop:fourterm`, `eq:inverse`, `main.tex` L334–349):
when `w_curr = weightUpdate w_prev η_prev r_prev`, the edge `edge w_curr η_curr` decomposes into
a four-term sum over `IPlus`, `JPlus`, `IMinus`, and `JMinus`. -/
theorem edge_eq_four_term_sum {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev : ℝ}
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hw : w_curr = weightUpdate w_prev η_prev r_prev) :
    edge w_curr η_curr =
      ∑ i ∈ IPlus η_prev η_curr, w_prev i / (1 + r_prev) -
        ∑ j ∈ JPlus η_prev η_curr, w_prev j / (1 + r_prev) +
          ∑ i ∈ IMinus η_prev η_curr, w_prev i / (1 - r_prev) -
            ∑ j ∈ JMinus η_prev η_curr, w_prev j / (1 - r_prev) := by
  rw [edge_eq_sum_mul _ h_curr,
    ← sum_fourPartition h_prev h_curr (fun i ↦ w_curr i * (η_curr i : ℝ))]
  have hIPlus : ∑ i ∈ IPlus η_prev η_curr, w_curr i * (η_curr i : ℝ) =
      ∑ i ∈ IPlus η_prev η_curr, w_prev i / (1 + r_prev) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_IPlus] at hi
    rw [hw, weightUpdate_apply, hi.1, hi.2]
    norm_num
  have hIMinus : ∑ i ∈ IMinus η_prev η_curr, w_curr i * (η_curr i : ℝ) =
      ∑ i ∈ IMinus η_prev η_curr, w_prev i / (1 - r_prev) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_IMinus] at hi
    rw [hw, weightUpdate_apply, hi.1, hi.2]
    norm_num [sub_eq_add_neg]
  have hJPlus : ∑ j ∈ JPlus η_prev η_curr, w_curr j * (η_curr j : ℝ) =
      -∑ j ∈ JPlus η_prev η_curr, w_prev j / (1 + r_prev) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_JPlus] at hj
    rw [hw, weightUpdate_apply, hj.1, hj.2]
    norm_num
  have hJMinus : ∑ j ∈ JMinus η_prev η_curr, w_curr j * (η_curr j : ℝ) =
      -∑ j ∈ JMinus η_prev η_curr, w_prev j / (1 - r_prev) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_JMinus] at hj
    rw [hw, weightUpdate_apply, hj.1, hj.2]
    norm_num [sub_eq_add_neg]
  rw [hIPlus, hIMinus, hJPlus, hJMinus]
  ring

/-- Trajectory-indexed version of Proposition `prop:fourterm`. -/
theorem edge_succ_eq_four_term_sum {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l t : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hlt : l ≤ t) :
    r (t + 1) =
      ∑ i ∈ IPlus (η t) (η (t + 1)), w t i / (1 + r t) -
        ∑ j ∈ JPlus (η t) (η (t + 1)), w t j / (1 + r t) +
          ∑ i ∈ IMinus (η t) (η (t + 1)), w t i / (1 - r t) -
            ∑ j ∈ JMinus (η t) (η (t + 1)), w t j / (1 - r t) := by
  have ht := isAdaBoostTrajectoryFrom_iff.mp htraj t hlt
  have ht1 := isAdaBoostTrajectoryFrom_iff.mp htraj (t + 1) (by omega)
  rw [ht1.2.2.1]
  exact edge_eq_four_term_sum ht.2.1 ht1.2.1 ht.2.2.2.2

/-- The simplified **three-weight edge update** (`eqn:edgeupdate`, `main.tex` L353–361):
`r_curr = (1 + r_prev - 2 * ∑ j ∈ JPlus η_prev η_curr, w_prev j) / (1 + r_prev)`. -/
def HasSimplifiedEdgeUpdate (w_prev : ι → ℝ) (η_prev η_curr : ι → ℤ)
    (r_prev r_curr : ℝ) : Prop :=
  r_curr = (1 + r_prev - 2 * ∑ j ∈ JPlus η_prev η_curr, w_prev j) / (1 + r_prev)

/-- Definitional characterization of `HasSimplifiedEdgeUpdate`. -/
theorem hasSimplifiedEdgeUpdate_iff {w_prev : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} :
    HasSimplifiedEdgeUpdate w_prev η_prev η_curr r_prev r_curr ↔
      r_curr = (1 + r_prev - 2 * ∑ j ∈ JPlus η_prev η_curr, w_prev j) / (1 + r_prev) := by
  rfl

private lemma sum_JPlus_weightUpdate {w_prev : ι → ℝ} {η_prev η_curr : ι → ℤ} {r_prev : ℝ} :
    ∑ j ∈ JPlus η_prev η_curr, weightUpdate w_prev η_prev r_prev j =
      (∑ j ∈ JPlus η_prev η_curr, w_prev j) / (1 + r_prev) := by
  have hcongr : ∑ j ∈ JPlus η_prev η_curr, weightUpdate w_prev η_prev r_prev j =
      ∑ j ∈ JPlus η_prev η_curr, w_prev j * (1 + r_prev)⁻¹ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [weightUpdate_apply, (mem_JPlus.mp hj).2]
    simp [div_eq_mul_inv]
  rw [hcongr, ← Finset.sum_mul, div_eq_mul_inv]

/-- Forward direction of Theorem `thm:3wgt` (`main.tex` L357–363, L458–475):
whenever `JMinus η_prev η_curr = ∅`, the edge update simplifies to `HasSimplifiedEdgeUpdate`. -/
theorem edge_update_of_JMinus_eq_empty {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} (hw_mem : w_prev ∈ ProbSimplex ι)
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hr_prev : r_prev = edge w_prev η_prev) (hr_abs : |r_prev| < 1)
    (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev) (hr_curr : r_curr = edge w_curr η_curr)
    (hempty : JMinus η_prev η_curr = ∅) :
    HasSimplifiedEdgeUpdate w_prev η_prev η_curr r_prev r_curr := by
  have hw_curr_mem : w_curr ∈ ProbSimplex ι := by
    rw [hw_upd, hr_prev]
    exact weightUpdate_mem_probSimplex hw_mem h_prev (by rwa [← hr_prev])
  have h1pr : 1 + r_prev ≠ 0 := by linarith [(abs_lt.mp hr_abs).1]
  rw [hasSimplifiedEdgeUpdate_iff, hr_curr, edge_eq_one_sub_two_mul_sum_Jset hw_curr_mem h_curr,
    Jset_eq_JPlus_of_JMinus_eq_empty h_prev hempty, hw_upd, sum_JPlus_weightUpdate]
  field_simp [h1pr]

/-- Stepwise positive-weight equivalence for Theorem `thm:3wgt` (`main.tex` L357–363, L458–483):
when `w_prev` has strictly positive components, `JMinus η_prev η_curr = ∅` holds if and only if
the simplified edge update formula holds. -/
theorem JMinus_eq_empty_iff_edge_update {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} (hw_mem : w_prev ∈ ProbSimplex ι) (hw_pos : ∀ i, 0 < w_prev i)
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hr_prev : r_prev = edge w_prev η_prev) (hr_abs : |r_prev| < 1)
    (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev) (hr_curr : r_curr = edge w_curr η_curr) :
    JMinus η_prev η_curr = ∅ ↔ HasSimplifiedEdgeUpdate w_prev η_prev η_curr r_prev r_curr := by
  refine ⟨edge_update_of_JMinus_eq_empty hw_mem h_prev h_curr hr_prev hr_abs hw_upd hr_curr, ?_⟩
  intro hsimp
  have hw_curr_mem : w_curr ∈ ProbSimplex ι := by
    rw [hw_upd, hr_prev]
    exact weightUpdate_mem_probSimplex hw_mem h_prev (by rwa [← hr_prev])
  have h1pr : 1 + r_prev ≠ 0 := by linarith [(abs_lt.mp hr_abs).1]
  have hedge : r_curr = 1 - 2 * (∑ j ∈ JPlus η_prev η_curr, w_curr j +
      ∑ j ∈ JMinus η_prev η_curr, w_curr j) := by
    rw [hr_curr, edge_eq_one_sub_two_mul_sum_Jset hw_curr_mem h_curr,
      ← sum_JPlus_add_sum_JMinus h_prev]
  have hsimp' : r_curr = 1 - 2 * ∑ j ∈ JPlus η_prev η_curr, w_curr j := by
    rw [hasSimplifiedEdgeUpdate_iff] at hsimp
    rw [hsimp, hw_upd, sum_JPlus_weightUpdate]
    field_simp [h1pr]
  have hsum_zero : ∑ j ∈ JMinus η_prev η_curr, w_curr j = 0 := by linarith
  have hw_curr_pos : ∀ i, 0 < w_curr i := by
    intro i
    rw [hw_upd]
    exact weightUpdate_pos hw_pos h_prev hr_abs i
  have hmem_zero : ∀ j ∈ JMinus η_prev η_curr, w_curr j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (by intro k; simp [(hw_curr_pos k).le])).mp hsum_zero
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  exact (hw_curr_pos j).ne' (hmem_zero j hj)

/-- Stepwise characterization of `NablaStep` in terms of `HasSimplifiedEdgeUpdate` along an
AdaBoost trajectory with strictly positive weights at iteration `t`. -/
theorem nablaStep_iff_edge_update {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l t : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hlt : l ≤ t) (hw_pos : ∀ i, 0 < w t i) :
    NablaStep η t ↔ HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1)) := by
  have ht := isAdaBoostTrajectoryFrom_iff.mp htraj t hlt
  have ht1 := isAdaBoostTrajectoryFrom_iff.mp htraj (t + 1) (by omega)
  rw [nablaStep_iff_JMinus_eq_empty η t ht1.2.1]
  exact JMinus_eq_empty_iff_edge_update ht.1 hw_pos ht.2.1 ht1.2.1 ht.2.2.1 ht.2.2.2.1
    ht.2.2.2.2 ht1.2.2.1

/-- Strictly positive weights at iteration `l` propagate to all iterations `t ≥ l` along an
`IsAdaBoostTrajectoryFrom`. -/
theorem IsAdaBoostTrajectoryFrom.pos_of_le {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hwl : ∀ i, 0 < w l i) {t : ℕ} (hlt : l ≤ t)
    (i : ι) : 0 < w t i := by
  have hall : ∀ m : ℕ, ∀ j : ι, 0 < w (m + l) j := by
    intro m
    induction m with
    | zero => simpa using hwl
    | succ m ih =>
      intro j
      have hm := isAdaBoostTrajectoryFrom_iff.mp htraj (m + l) (by omega)
      rw [show m + 1 + l = (m + l) + 1 by omega, hm.2.2.2.2]
      exact weightUpdate_pos ih hm.2.1 hm.2.2.2.1 j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hlt
  exact hall m i

/-- **Theorem `thm:3wgt` (`main.tex` L357–363)**: along any `IsAdaBoostTrajectoryFrom w η r l`
whose weights at iteration `l` are strictly positive, the periodic learning condition `∇` from `l`
holds if and only if the simplified three-weight edge update holds at every iteration `t ≥ l`. -/
theorem hasPeriodicLearningConditionFrom_iff_forall_edge_update
    {w : ℕ → ι → ℝ} {η : ℕ → ι → ℤ} {r : ℕ → ℝ} {l : ℕ}
    (htraj : IsAdaBoostTrajectoryFrom w η r l) (hwl : ∀ i, 0 < w l i) :
    HasPeriodicLearningConditionFrom η l ↔
      ∀ t, l ≤ t → HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1)) := by
  constructor
  · intro hnabla t hlt
    exact (nablaStep_iff_edge_update htraj hlt (htraj.pos_of_le hwl hlt)).mp
      (hasPeriodicLearningConditionFrom_iff.mp hnabla t hlt)
  · intro hupd
    rw [hasPeriodicLearningConditionFrom_iff]
    intro t hlt
    exact (nablaStep_iff_edge_update htraj hlt (htraj.pos_of_le hwl hlt)).mpr (hupd t hlt)

/-- **Theorem `thm:3wgt` for `IsOptimalAdaBoostRun`**: along any Optimal AdaBoost run (where
uniform initialization automatically guarantees strictly positive weights at every step), the
global periodic learning condition `HasPeriodicLearningCondition η` holds if and only if the
simplified three-weight edge update holds at every iteration `t : ℕ`. -/
theorem IsOptimalAdaBoostRun.hasPeriodicLearningCondition_iff_edge_update {X : Type*}
    {x : ι → X} {y : ι → ℤ} {H : Set (X → ℤ)} {hseq : ℕ → X → ℤ} {w : ℕ → ι → ℝ}
    {η : ℕ → ι → ℤ} {r : ℕ → ℝ} (hrun : IsOptimalAdaBoostRun x y H hseq w η r) :
    HasPeriodicLearningCondition η ↔
      ∀ t, HasSimplifiedEdgeUpdate (w t) (η t) (η (t + 1)) (r t) (r (t + 1)) := by
  obtain ⟨htraj, hw_pos⟩ := hrun.toTrajectory
  have h := hasPeriodicLearningConditionFrom_iff_forall_edge_update htraj (hw_pos 0)
  rw [hasPeriodicLearningConditionFrom_iff] at h
  rw [hasPeriodicLearningCondition_iff]
  simpa using h

/-- Characterization of the right Farey inverse branch `r_curr = Dynamics.fareyRight r_prev`
under `JMinus η_prev η_curr = ∅` (`main.tex` L367):
`r_curr = Dynamics.fareyRight r_prev ↔ ∑ j ∈ JPlus η_prev η_curr, w_prev j = r_prev / 2`. -/
theorem edge_eq_fareyRight_iff {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} (hw_mem : w_prev ∈ ProbSimplex ι)
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hr_prev : r_prev = edge w_prev η_prev) (hr_abs : |r_prev| < 1)
    (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev) (hr_curr : r_curr = edge w_curr η_curr)
    (hempty : JMinus η_prev η_curr = ∅) :
    r_curr = Dynamics.fareyRight r_prev ↔
      ∑ j ∈ JPlus η_prev η_curr, w_prev j = r_prev / 2 := by
  have hupd := edge_update_of_JMinus_eq_empty hw_mem h_prev h_curr hr_prev hr_abs
    hw_upd hr_curr hempty
  rw [hasSimplifiedEdgeUpdate_iff] at hupd
  have h1pr : 1 + r_prev ≠ 0 := by linarith [(abs_lt.mp hr_abs).1]
  rw [hupd, Dynamics.fareyRight_def, add_comm r_prev 1]
  constructor
  · intro heq
    have hmul : 1 + r_prev - 2 * ∑ j ∈ JPlus η_prev η_curr, w_prev j = 1 := by
      have h' := congrArg (· * (1 + r_prev)) heq
      rwa [div_mul_cancel₀ _ h1pr, div_mul_cancel₀ _ h1pr] at h'
    linarith
  · intro hsum
    rw [hsum]
    ring

/-- Characterization of the left Farey inverse branch `r_curr = Dynamics.fareyLeft r_prev`
under `JMinus η_prev η_curr = ∅` (`main.tex` L370):
`r_curr = Dynamics.fareyLeft r_prev ↔ ∑ j ∈ JPlus η_prev η_curr, w_prev j = 1 / 2`. -/
theorem edge_eq_fareyLeft_iff {w_prev w_curr : ι → ℝ} {η_prev η_curr : ι → ℤ}
    {r_prev r_curr : ℝ} (hw_mem : w_prev ∈ ProbSimplex ι)
    (h_prev : IsMistakeDichotomy η_prev) (h_curr : IsMistakeDichotomy η_curr)
    (hr_prev : r_prev = edge w_prev η_prev) (hr_abs : |r_prev| < 1)
    (hw_upd : w_curr = weightUpdate w_prev η_prev r_prev) (hr_curr : r_curr = edge w_curr η_curr)
    (hempty : JMinus η_prev η_curr = ∅) :
    r_curr = Dynamics.fareyLeft r_prev ↔
      ∑ j ∈ JPlus η_prev η_curr, w_prev j = 1 / 2 := by
  have hupd := edge_update_of_JMinus_eq_empty hw_mem h_prev h_curr hr_prev hr_abs
    hw_upd hr_curr hempty
  rw [hasSimplifiedEdgeUpdate_iff] at hupd
  have h1pr : 1 + r_prev ≠ 0 := by linarith [(abs_lt.mp hr_abs).1]
  rw [hupd, Dynamics.fareyLeft_def, add_comm r_prev 1]
  constructor
  · intro heq
    have hmul : 1 + r_prev - 2 * ∑ j ∈ JPlus η_prev η_curr, w_prev j = r_prev := by
      have h' := congrArg (· * (1 + r_prev)) heq
      rwa [div_mul_cancel₀ _ h1pr, div_mul_cancel₀ _ h1pr] at h'
    linarith
  · intro hsum
    rw [hsum]
    ring

end FourTermAndThreeWeight

end Papers.arxiv_2209_06928
