module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensated Sequential Summation: Exact Error Recurrences and Second-Order Bounds

This module formalizes the deterministic finite-precision model, exact error recurrences, and
second-order forward-error expansion for Kahan compensated sequential summation under standard Lean
axioms (the backward-perturbation representation, deterministic bounds, and sharpness of
$3u$ continue in `Papers.arxiv_2203_15928.CompensatedBounds`).

Given real floating-point inputs $x_1, \dots, x_n$ (indexed in 0-based `Fin n` so `i : Fin n`
corresponds to $k = i + 1$), we model the finite-precision execution of compensated summation with
stepwise relative rounding perturbations $\eta_k, \sigma_k, \delta_k, \beta_k$ (incorporating the
exact initial subtraction $\eta_2 = 0$), define single-dot forward errors and double-dot
child-errors, derive the exact child-error recurrences, and establish the explicit second-order
forward-error expansion with an all-orders $O(u^3)$ remainder bound.

## Main declarations

- `Papers.arxiv_2203_15928.CompRoundoff`, `CompRoundoff.BoundedBy`, `compEffEta`,
  `compPrefixSum`: rounding schedule, unit-roundoff predicate, effective subtraction perturbation
  ($\eta_2 = 0$), and exact prefix partial sums $s_k = \sum_{j \le k} x_j$.
- `Papers.arxiv_2203_15928.compYHat`, `compSHat`, `compZHat`, `compCHat`, `compComputedSum`,
  `compForwardError`: finite-precision iterates and total forward error $e_n = \widehat{s}_n - s_n$.
- `Papers.arxiv_2203_15928.compYDot`, `compSDot`, `compZDot`, `compCDot`, `compYDDot`,
  `compSDDot`, `compZDDot`, `compCDDot`, `compYDot_eq`, `compSDot_eq`, `compZDot_eq`,
  `compCDot_eq`: forward errors, child-errors, and one-step forward-error recurrences.
- `Papers.arxiv_2203_15928.compYDDot_one`, `compSDDot_one`, `compZDDot_one`, `compCDDot_one`,
  `compYDDot_rec`, `compSDDot_rec`, `compZDDot_rec`, `compCDDot_rec`: exact child-error base cases
  and recurrences.
- `Papers.arxiv_2203_15928.compMu`, `compMuSucc`, `compSecondOrderApprox`, `compCubicRemConst`,
  `abs_compForwardError_sub_secondOrderApprox_le`, `isBigO_compForwardError_sub_secondOrderApprox`:
  second-order forward-error expansion and cubic remainder bounds.

## Source correspondence

- `Compensated.tex`:
  - Algorithm  and model : `CompRoundoff`,
    `compEffEta`, `compYHat`, `compSHat`, `compZHat`, `compCHat`, `compComputedSum`.
  - Forward errors  and child-errors :
    `compYDot`, `compSDot`, `compZDot`, `compCDot`, `compYDDot`, `compSDDot`, `compZDDot`,
    `compCDDot`.
  - One-step recurrences –:
    `compYDot_eq`, `compSDot_eq`, `compZDot_eq`, `compCDot_eq`.
  - Exact child-error recurrences  (,
    –): `compYDDot_one`, `compSDDot_one`, `compZDDot_one`,
    `compCDDot_one`, `compYDDot_rec`, `compSDDot_rec`, `compZDDot_rec`, `compCDDot_rec`.
  - Second-order expansion  (forward expansion part):
    `compMu`, `compSecondOrderApprox`, `abs_compForwardError_sub_secondOrderApprox_le`,
    `isBigO_compForwardError_sub_secondOrderApprox`.

## Formalization Notes

None in the sections formalized in this module.
-/

public section

open Filter Topology

namespace Papers.arxiv_2203_15928

/-! ### Prefix sums and finite-precision model of compensated summation -/

/-- Exact prefix partial sum $s_k = \sum_{j \le k} x_j$ for 0-based index `i : Fin n`
(corresponding to 1-based index $k = i + 1$). -/
def compPrefixSum {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n with j ≤ i, x j

/-- Definitional unfolding of `compPrefixSum`. -/
theorem compPrefixSum_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    compPrefixSum x i = ∑ j : Fin n with j ≤ i, x j := by rfl

/-- At index `0` ($k = 1$), the prefix partial sum equals $x_1$. -/
@[simp, grind =] theorem compPrefixSum_zero {n : ℕ} (x : Fin n → ℝ) (h : 0 < n) :
    compPrefixSum x ⟨0, h⟩ = x ⟨0, h⟩ := by
  rw [compPrefixSum_def]
  have hset : ({j : Fin n | j ≤ ⟨0, h⟩} : Finset (Fin n)) = {⟨0, h⟩} := by
    ext j
    simp [Fin.le_iff_val_le_val, Fin.ext_iff]
  change ∑ j ∈ ({j : Fin n | j ≤ ⟨0, h⟩} : Finset (Fin n)), x j = x ⟨0, h⟩
  rw [hset, Finset.sum_singleton]

/-- One-step recurrence $s_k = s_{k-1} + x_k$ for `1 ≤ i.val`. -/
theorem compPrefixSum_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (hi : 1 ≤ i.val) :
    compPrefixSum x i = compPrefixSum x ⟨i.val - 1, by omega⟩ + x i := by
  rw [compPrefixSum_def, compPrefixSum_def]
  set p : Fin n := ⟨i.val - 1, by omega⟩
  have hsplit : ({j : Fin n | j ≤ i} : Finset (Fin n)) =
      insert i ({j : Fin n | j ≤ p} : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff, p]
    omega
  have hnotmem : i ∉ ({j : Fin n | j ≤ p} : Finset (Fin n)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, p]
    omega
  change ∑ j ∈ ({j : Fin n | j ≤ i} : Finset (Fin n)), x j =
    (∑ j ∈ ({j : Fin n | j ≤ p} : Finset (Fin n)), x j) + x i
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

/-- At the final index `n - 1` ($k = n$), `compPrefixSum` equals the full sum $\sum_j x_j$. -/
@[simp, grind =] theorem compPrefixSum_last {n : ℕ} (x : Fin n → ℝ) (hn : 1 ≤ n) :
    compPrefixSum x ⟨n - 1, by omega⟩ = ∑ j : Fin n, x j := by
  rw [compPrefixSum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  exfalso
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
  omega

/-- Triangle inequality for `compPrefixSum`: $|s_k| \le \sum_{j=1}^n |x_j|$. -/
theorem abs_compPrefixSum_le_sum_abs {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |compPrefixSum x i| ≤ ∑ j : Fin n, |x j| := by
  rw [compPrefixSum_def]
  calc |∑ j : Fin n with j ≤ i, x j|
      ≤ ∑ j : Fin n with j ≤ i, |x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |x j| :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (x j)

/-- Stepwise relative rounding perturbations $(\eta_k, \sigma_k, \delta_k, \beta_k)$ for compensated
sequential summation over `n` inputs. -/
@[ext] structure CompRoundoff (n : ℕ) where
  /-- Relative error in $\widehat{y}_k = (x_k - \widehat{c}_{k-1})(1 + \eta_k)$. -/
  eta : Fin n → ℝ
  /-- Relative error in $\widehat{s}_k = (\widehat{s}_{k-1} + \widehat{y}_k)(1 + \sigma_k)$. -/
  sigma : Fin n → ℝ
  /-- Relative error in $\widehat{z}_k = (\widehat{s}_k - \widehat{s}_{k-1})(1 + \delta_k)$. -/
  delta : Fin n → ℝ
  /-- Relative error in $\widehat{c}_k = (\widehat{z}_k - \widehat{y}_k)(1 + \beta_k)$. -/
  beta : Fin n → ℝ

instance {n : ℕ} : Zero (CompRoundoff n) where
  zero := ⟨0, 0, 0, 0⟩

@[simp, grind =] theorem CompRoundoff.zero_eta {n : ℕ} : (0 : CompRoundoff n).eta = 0 := by rfl
@[simp, grind =] theorem CompRoundoff.zero_sigma {n : ℕ} : (0 : CompRoundoff n).sigma = 0 := by rfl
@[simp, grind =] theorem CompRoundoff.zero_delta {n : ℕ} : (0 : CompRoundoff n).delta = 0 := by rfl
@[simp, grind =] theorem CompRoundoff.zero_beta {n : ℕ} : (0 : CompRoundoff n).beta = 0 := by rfl

/-- Unit-roundoff bound predicate: all rounding perturbations in `r` are bounded in magnitude by
`u`. -/
def CompRoundoff.BoundedBy {n : ℕ} (r : CompRoundoff n) (u : ℝ) : Prop :=
  ∀ i : Fin n, |r.eta i| ≤ u ∧ |r.sigma i| ≤ u ∧ |r.delta i| ≤ u ∧ |r.beta i| ≤ u

/-- Definitional unfolding of `CompRoundoff.BoundedBy`. -/
theorem CompRoundoff.boundedBy_def {n : ℕ} (r : CompRoundoff n) (u : ℝ) :
    r.BoundedBy u =
      (∀ i : Fin n, |r.eta i| ≤ u ∧ |r.sigma i| ≤ u ∧ |r.delta i| ≤ u ∧ |r.beta i| ≤ u) := by rfl

/-- Characterization of `CompRoundoff.BoundedBy`. -/
@[simp, grind =] theorem CompRoundoff.boundedBy_iff {n : ℕ} (r : CompRoundoff n) (u : ℝ) :
    r.BoundedBy u ↔
      ∀ i : Fin n, |r.eta i| ≤ u ∧ |r.sigma i| ≤ u ∧ |r.delta i| ≤ u ∧ |r.beta i| ≤ u := by rfl

/-- Zero perturbations satisfy `BoundedBy u` for every `0 ≤ u`. -/
theorem CompRoundoff.boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (0 : CompRoundoff n).BoundedBy u :=
  fun _ ↦ ⟨by simpa using hu, by simpa using hu, by simpa using hu, by simpa using hu⟩

/-- Effective subtraction perturbation $\eta^{\mathrm{eff}}_k$, enforcing $\eta_2 = 0$ (since
$\widehat{c}_1 = 0$ makes $x_2 - \widehat{c}_1 = x_2$ exact) while coinciding with `r.eta i` for all
$k \ge 3$ (`2 ≤ i.val`). -/
def compEffEta {n : ℕ} (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if i.val ≤ 1 then 0 else r.eta i

/-- Definitional unfolding of `compEffEta`. -/
theorem compEffEta_def {n : ℕ} (r : CompRoundoff n) (i : Fin n) :
    compEffEta r i = if i.val ≤ 1 then 0 else r.eta i := by rfl

@[simp, grind =] theorem compEffEta_of_le_one {n : ℕ} (r : CompRoundoff n) (i : Fin n)
    (hi : i.val ≤ 1) : compEffEta r i = 0 := by
  rw [compEffEta_def]
  split_ifs
  rfl

@[simp, grind =] theorem compEffEta_of_two_le {n : ℕ} (r : CompRoundoff n) (i : Fin n)
    (hi : 2 ≤ i.val) : compEffEta r i = r.eta i := by
  rw [compEffEta_def]
  split_ifs with h
  · omega
  · rfl

@[simp, grind =] theorem compEffEta_zero_roundoff {n : ℕ} (i : Fin n) :
    compEffEta (0 : CompRoundoff n) i = 0 := by
  simp [compEffEta_def]

/-- Whenever `r.eta ⟨1, _⟩ = 0`, `compEffEta r i = r.eta i` for all `1 ≤ i.val`. -/
theorem compEffEta_eq_eta_of_eta_one_eq_zero {n : ℕ} (r : CompRoundoff n)
    (hη : ∀ h1 : 1 < n, r.eta ⟨1, h1⟩ = 0) (i : Fin n) (hi : 1 ≤ i.val) :
    compEffEta r i = r.eta i := by
  rcases i with ⟨m, hm⟩
  simp only at hi
  by_cases h2 : 2 ≤ m
  · exact compEffEta_of_two_le r ⟨m, hm⟩ h2
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [compEffEta_of_le_one r ⟨1, hm⟩ (by norm_num), hη hm]

/-- Magnitude bound `|compEffEta r i| ≤ u` from `r.BoundedBy u` and `0 ≤ u`. -/
theorem abs_compEffEta_le {n : ℕ} {r : CompRoundoff n} {u : ℝ} (hu : 0 ≤ u)
    (hr : r.BoundedBy u) (i : Fin n) : |compEffEta r i| ≤ u := by
  rw [compEffEta_def]
  split_ifs
  · simpa using hu
  · exact (hr i).1

/-- Simultaneous 4-tuple recursion $(\widehat{y}_k, \widehat{s}_k, \widehat{z}_k, \widehat{c}_k)$
for compensated summation. -/
private def compState {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    (k : ℕ) → k < n → ℝ × ℝ × ℝ × ℝ
  | 0, h0 => (x ⟨0, h0⟩, x ⟨0, h0⟩, x ⟨0, h0⟩, 0)
  | m + 1, hm =>
      let prev := compState x r m (Nat.lt_of_succ_lt hm)
      let sPrev := prev.2.1
      let cPrev := prev.2.2.2
      let idx : Fin n := ⟨m + 1, hm⟩
      let y := (x idx - cPrev) * (1 + compEffEta r idx)
      let s := (sPrev + y) * (1 + r.sigma idx)
      let z := (s - sPrev) * (1 + r.delta idx)
      let c := (z - y) * (1 + r.beta idx)
      (y, s, z, c)

/-- Computed corrected summand $\widehat{y}_k$ in compensated summation. -/
def compYHat {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  (compState x r i.val i.isLt).1

/-- Computed running partial sum $\widehat{s}_k$ in compensated summation. -/
def compSHat {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  (compState x r i.val i.isLt).2.1

/-- Computed step difference $\widehat{z}_k$ in compensated summation. -/
def compZHat {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  (compState x r i.val i.isLt).2.2.1

/-- Computed compensation term $\widehat{c}_k$ in compensated summation. -/
def compCHat {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  (compState x r i.val i.isLt).2.2.2

@[simp, grind =] theorem compYHat_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compYHat x r ⟨0, h0⟩ = x ⟨0, h0⟩ := by rfl

@[simp, grind =] theorem compSHat_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compSHat x r ⟨0, h0⟩ = x ⟨0, h0⟩ := by rfl

@[simp, grind =] theorem compZHat_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compZHat x r ⟨0, h0⟩ = x ⟨0, h0⟩ := by rfl

@[simp, grind =] theorem compCHat_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compCHat x r ⟨0, h0⟩ = 0 := by rfl

/-- Model equation $\widehat{y}_k = (x_k - \widehat{c}_{k-1})(1 + \eta^{\mathrm{eff}}_k)$ for
`1 ≤ i.val`. -/
theorem compYHat_succ {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compYHat x r i = (x i - compCHat x r ⟨i.val - 1, by omega⟩) * (1 + compEffEta r i) := by
  rcases i with ⟨_ | m, hm⟩
  · simp at hi
  · rfl

/-- Unfolded subtraction equation $\widehat{y}_k = (x_k - \widehat{c}_{k-1})(1 + \eta_k)$ whenever
`r.eta ⟨1, _⟩ = 0`. -/
theorem compYHat_succ_of_eta_one_eq_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n)
    (hη : ∀ h1 : 1 < n, r.eta ⟨1, h1⟩ = 0) (i : Fin n) (hi : 1 ≤ i.val) :
    compYHat x r i = (x i - compCHat x r ⟨i.val - 1, by omega⟩) * (1 + r.eta i) := by
  rw [compYHat_succ x r i hi, compEffEta_eq_eta_of_eta_one_eq_zero r hη i hi]

/-- Model equation $\widehat{s}_k = (\widehat{s}_{k-1} + \widehat{y}_k)(1 + \sigma_k)$ for
`1 ≤ i.val`. -/
theorem compSHat_succ {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compSHat x r i = (compSHat x r ⟨i.val - 1, by omega⟩ + compYHat x r i) * (1 + r.sigma i) := by
  rcases i with ⟨_ | m, hm⟩
  · simp at hi
  · rfl

/-- Model equation $\widehat{z}_k = (\widehat{s}_k - \widehat{s}_{k-1})(1 + \delta_k)$ for
`1 ≤ i.val`. -/
theorem compZHat_succ {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compZHat x r i = (compSHat x r i - compSHat x r ⟨i.val - 1, by omega⟩) * (1 + r.delta i) := by
  rcases i with ⟨_ | m, hm⟩
  · simp at hi
  · rfl

/-- Model equation $\widehat{c}_k = (\widehat{z}_k - \widehat{y}_k)(1 + \beta_k)$ for
`1 ≤ i.val`. -/
theorem compCHat_succ {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compCHat x r i = (compZHat x r i - compYHat x r i) * (1 + r.beta i) := by
  rcases i with ⟨_ | m, hm⟩
  · simp at hi
  · rfl

/-- Final computed sum $\widehat{s}_n$ returned by compensated summation (returning `0` when
`n = 0`). -/
def compComputedSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  if hn : 1 ≤ n then compSHat x r ⟨n - 1, by omega⟩ else 0

theorem compComputedSum_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    compComputedSum x r = if hn : 1 ≤ n then compSHat x r ⟨n - 1, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem compComputedSum_zero_n (x : Fin 0 → ℝ) (r : CompRoundoff 0) :
    compComputedSum x r = 0 := by simp [compComputedSum]

/-- Definitional unfolding of `compComputedSum` for `1 ≤ n`. -/
@[simp, grind =] theorem compComputedSum_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n)
    (hn : 1 ≤ n) : compComputedSum x r = compSHat x r ⟨n - 1, by omega⟩ := by
  simp [compComputedSum, hn]

/-- Total forward summation error $e_n = \widehat{s}_n - \sum_{k=1}^n x_k$. -/
def compForwardError {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  compComputedSum x r - ∑ i : Fin n, x i

/-- Definitional unfolding of `compForwardError`. -/
theorem compForwardError_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    compForwardError x r = compComputedSum x r - ∑ i : Fin n, x i := by rfl

private theorem compState_zero_roundoff {n : ℕ} (x : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n),
      compState x 0 k hk = (x ⟨k, hk⟩, compPrefixSum x ⟨k, hk⟩, x ⟨k, hk⟩, 0)
  | 0, h0 => by simp [compState]
  | m + 1, hm => by
      have ih := compState_zero_roundoff x m (Nat.lt_of_succ_lt hm)
      have hps := compPrefixSum_succ x ⟨m + 1, hm⟩ (by simp)
      simp only [compState, ih, CompRoundoff.zero_sigma, CompRoundoff.zero_delta,
        CompRoundoff.zero_beta, Pi.zero_apply, compEffEta_zero_roundoff, add_zero, mul_one,
        sub_zero]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact hps.symm
      · linarith
      · linarith

@[simp, grind =] theorem compSHat_zero_roundoff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    compSHat x 0 i = compPrefixSum x i := by
  simpa [compSHat] using congrArg (fun t ↦ t.2.1) (compState_zero_roundoff x i.val i.isLt)

@[simp, grind =] theorem compCHat_zero_roundoff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    compCHat x 0 i = 0 := by
  simpa [compCHat] using congrArg (fun t ↦ t.2.2.2) (compState_zero_roundoff x i.val i.isLt)

/-- With zero rounding perturbations, compensated summation computes the exact sum. -/
@[simp, grind =] theorem compComputedSum_zero_roundoff {n : ℕ} (x : Fin n → ℝ) :
    compComputedSum x 0 = ∑ i : Fin n, x i := by
  by_cases hn : 1 ≤ n
  · simp [compComputedSum, hn]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp [compComputedSum]

/-- With zero rounding perturbations, the forward error vanishes. -/
@[simp, grind =] theorem compForwardError_zero_roundoff {n : ℕ} (x : Fin n → ℝ) :
    compForwardError x 0 = 0 := by
  simp [compForwardError_def]

/-! ### Forward errors, child-errors, and one-step recurrences -/

/-- Individual forward error $\dot{y}_k = \widehat{y}_k - x_k$. -/
def compYDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  compYHat x r i - x i

/-- Individual forward error $\dot{s}_k = \widehat{s}_k - s_k$. -/
def compSDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  compSHat x r i - compPrefixSum x i

/-- Individual forward error $\dot{z}_k = \widehat{z}_k - x_k$. -/
def compZDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  compZHat x r i - x i

/-- Individual forward error $\dot{c}_k = \widehat{c}_k$. -/
def compCDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  compCHat x r i

theorem compYDot_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compYDot x r i = compYHat x r i - x i := by rfl

theorem compSDot_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compSDot x r i = compSHat x r i - compPrefixSum x i := by rfl

theorem compZDot_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compZDot x r i = compZHat x r i - x i := by rfl

theorem compCDot_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compCDot x r i = compCHat x r i := by rfl

@[simp, grind =] theorem compSDot_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compSDot x r ⟨0, h0⟩ = 0 := by
  simp [compSDot_def]

@[simp, grind =] theorem compCDot_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h0 : 0 < n) :
    compCDot x r ⟨0, h0⟩ = 0 := by
  simp [compCDot_def]

/-- For `1 ≤ n`, the total forward error $e_n$ equals $\dot{s}_n$. -/
theorem compForwardError_eq_compSDot_last {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n)
    (hn : 1 ≤ n) : compForwardError x r = compSDot x r ⟨n - 1, by omega⟩ := by
  simp [compForwardError_def, compSDot_def, hn]

/-- Child-error $\ddot{y}_k = -\dot{c}_{k-1}$ for `1 ≤ i.val` (`0` at `i.val = 0`). -/
def compYDDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if _h : 1 ≤ i.val then -compCDot x r ⟨i.val - 1, by omega⟩ else 0

/-- Child-error $\ddot{s}_k = \dot{s}_{k-1} + \dot{y}_k$ for `1 ≤ i.val` (`0` at `i.val = 0`). -/
def compSDDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if _h : 1 ≤ i.val then compSDot x r ⟨i.val - 1, by omega⟩ + compYDot x r i else 0

/-- Child-error $\ddot{z}_k = \dot{s}_k - \dot{s}_{k-1}$ for `1 ≤ i.val` (`0` at `i.val = 0`). -/
def compZDDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if _h : 1 ≤ i.val then compSDot x r i - compSDot x r ⟨i.val - 1, by omega⟩ else 0

/-- Child-error $\ddot{c}_k = \dot{z}_k - \dot{y}_k$ for `1 ≤ i.val` (`0` at `i.val = 0`). -/
def compCDDot {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if _h : 1 ≤ i.val then compZDot x r i - compYDot x r i else 0

theorem compYDDot_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) : compYDDot x r i = -compCDot x r ⟨i.val - 1, by omega⟩ := by
  simp [compYDDot, hi]

theorem compSDDot_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) : compSDDot x r i = compSDot x r ⟨i.val - 1, by omega⟩ + compYDot x r i := by
  simp [compSDDot, hi]

theorem compZDDot_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) : compZDDot x r i = compSDot x r i - compSDot x r ⟨i.val - 1, by omega⟩ := by
  simp [compZDDot, hi]

theorem compCDDot_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) : compCDDot x r i = compZDot x r i - compYDot x r i := by
  simp [compCDDot, hi]

/-- Forward-error recursion $\dot{y}_k = (x_k + \ddot{y}_k)\eta^{\mathrm{eff}}_k + \ddot{y}_k$ for
all `1 ≤ i.val`. -/
theorem compYDot_eq {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compYDot x r i = (x i + compYDDot x r i) * compEffEta r i + compYDDot x r i := by
  rw [compYDot_def, compYHat_succ x r i hi, compYDDot_of_one_le x r i hi, compCDot_def]
  ring

/-- Unfolded forward-error recursion $\dot{y}_k = (x_k + \ddot{y}_k)\eta_k + \ddot{y}_k$ whenever
`r.eta ⟨1, _⟩ = 0`. -/
theorem compYDot_eq_of_eta_one_eq_zero {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n)
    (hη : ∀ h1 : 1 < n, r.eta ⟨1, h1⟩ = 0) (i : Fin n) (hi : 1 ≤ i.val) :
    compYDot x r i = (x i + compYDDot x r i) * r.eta i + compYDDot x r i := by
  rw [compYDot_eq x r i hi, compEffEta_eq_eta_of_eta_one_eq_zero r hη i hi]

/-- Forward-error recursion $\dot{s}_k = (s_k + \ddot{s}_k)\sigma_k + \ddot{s}_k$ for all
`1 ≤ i.val`. -/
theorem compSDot_eq {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compSDot x r i = (compPrefixSum x i + compSDDot x r i) * r.sigma i + compSDDot x r i := by
  rw [compSDot_def, compSHat_succ x r i hi, compSDDot_of_one_le x r i hi, compSDot_def,
    compYDot_def, compPrefixSum_succ x i hi]
  ring

/-- Forward-error recursion $\dot{z}_k = (x_k + \ddot{z}_k)\delta_k + \ddot{z}_k$ for all
`1 ≤ i.val`. -/
theorem compZDot_eq {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compZDot x r i = (x i + compZDDot x r i) * r.delta i + compZDDot x r i := by
  rw [compZDot_def, compZHat_succ x r i hi, compZDDot_of_one_le x r i hi, compSDot_def,
    compSDot_def, compPrefixSum_succ x i hi]
  ring

/-- Forward-error recursion $\dot{c}_k = \ddot{c}_k \beta_k + \ddot{c}_k$ for all `1 ≤ i.val`. -/
theorem compCDot_eq {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 1 ≤ i.val) :
    compCDot x r i = compCDDot x r i * r.beta i + compCDDot x r i := by
  rw [compCDot_def, compCHat_succ x r i hi, compCDDot_of_one_le x r i hi, compZDot_def,
    compYDot_def]
  ring

/-! ### Exact child-error base cases and recurrences -/

/-- Base case $\ddot{y}_2 = 0$ at `i = ⟨1, h⟩`. -/
@[simp, grind =] theorem compYDDot_one {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h : 1 < n) :
    compYDDot x r ⟨1, h⟩ = 0 := by
  rw [compYDDot_of_one_le x r ⟨1, h⟩ (by norm_num)]
  simp

/-- Base case $\ddot{s}_2 = 0$ at `i = ⟨1, h⟩`. -/
@[simp, grind =] theorem compSDDot_one {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h : 1 < n) :
    compSDDot x r ⟨1, h⟩ = 0 := by
  rw [compSDDot_of_one_le x r ⟨1, h⟩ (by norm_num), compYDot_eq x r ⟨1, h⟩ (by norm_num)]
  simp

/-- Child-error formula $\ddot{c}_k = (x_k + \ddot{z}_k)\delta_k + (s_k + \ddot{s}_k)\sigma_k$,
valid for all `1 ≤ i.val` ($2 \le k \le n$). -/
theorem compCDDot_eq_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) :
    compCDDot x r i =
      (x i + compZDDot x r i) * r.delta i + (compPrefixSum x i + compSDDot x r i) * r.sigma i := by
  have hcdd := compCDDot_of_one_le x r i hi
  have hzdot := compZDot_eq x r i hi
  have hzdd := compZDDot_of_one_le x r i hi
  have hsdot := compSDot_eq x r i hi
  have hsdd := compSDDot_of_one_le x r i hi
  linarith

/-- Base case $\ddot{z}_2 = s_2 \sigma_2$ at `i = ⟨1, h⟩`. -/
theorem compZDDot_one {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h : 1 < n) :
    compZDDot x r ⟨1, h⟩ = compPrefixSum x ⟨1, h⟩ * r.sigma ⟨1, h⟩ := by
  rw [compZDDot_of_one_le x r ⟨1, h⟩ (by norm_num), compSDot_eq x r ⟨1, h⟩ (by norm_num),
    compSDDot_one]
  simp

/-- Base case $\ddot{c}_2 = (x_2 + \ddot{z}_2)\delta_2 + s_2 \sigma_2$ at `i = ⟨1, h⟩`. -/
theorem compCDDot_one {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (h : 1 < n) :
    compCDDot x r ⟨1, h⟩ =
      (x ⟨1, h⟩ + compZDDot x r ⟨1, h⟩) * r.delta ⟨1, h⟩ +
        compPrefixSum x ⟨1, h⟩ * r.sigma ⟨1, h⟩ := by
  rw [compCDDot_eq_of_one_le x r ⟨1, h⟩ (by norm_num), compSDDot_one, add_zero]

/-- Child-error recurrence $\ddot{y}_k = -\ddot{c}_{k-1}(1 + \beta_{k-1})$ for $3 \le k \le n$
(`2 ≤ i.val`). -/
theorem compYDDot_rec {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) :
    compYDDot x r i =
      -compCDDot x r ⟨i.val - 1, by omega⟩ * (1 + r.beta ⟨i.val - 1, by omega⟩) := by
  have hip : 1 ≤ (⟨i.val - 1, by omega⟩ : Fin n).val := by simp; omega
  rw [compYDDot_of_one_le x r i (by omega), compCDot_eq x r ⟨i.val - 1, by omega⟩ hip]
  ring

/-- One-step difference recurrence for $\ddot{s}_k$ when $3 \le k \le n$ (`2 ≤ i.val`). -/
theorem compSDDot_step {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) :
    compSDDot x r i =
      compSDDot x r ⟨i.val - 1, by omega⟩ +
        ((x i + compYDDot x r i) * r.eta i -
          compCDDot x r ⟨i.val - 1, by omega⟩ * r.beta ⟨i.val - 1, by omega⟩ -
          (x ⟨i.val - 1, by omega⟩ + compZDDot x r ⟨i.val - 1, by omega⟩) *
            r.delta ⟨i.val - 1, by omega⟩) := by
  set p : Fin n := ⟨i.val - 1, by omega⟩
  have hp : 1 ≤ p.val := by simp [p]; omega
  have hsdd := compSDDot_of_one_le x r i (by omega)
  have hsdot := compSDot_eq x r p hp
  have hydot := compYDot_eq x r i (by omega)
  rw [compEffEta_of_two_le r i hi] at hydot
  have hydd := compYDDot_rec x r i hi
  have hcdd := compCDDot_eq_of_one_le x r p hp
  change compSDDot x r i =
    compSDDot x r p +
      ((x i + compYDDot x r i) * r.eta i - compCDDot x r p * r.beta p -
        (x p + compZDDot x r p) * r.delta p)
  have hydd' : compYDDot x r i = -compCDDot x r p * (1 + r.beta p) := hydd
  have hsdd' : compSDDot x r i = compSDot x r p + compYDot x r i := hsdd
  linarith

/-- Unraveled child-error recurrence for $\ddot{s}_k$ when $3 \le k \le n$ (`2 ≤ i.val`):
$\ddot{s}_k = \sum_{j=3}^k \bigl((x_j + \ddot{y}_j)\eta_j - \ddot{c}_{j-1}\beta_{j-1} -
(x_{j-1} + \ddot{z}_{j-1})\delta_{j-1}\bigr)$. -/
theorem compSDDot_rec {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) :
    compSDDot x r i =
      ∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ i.val,
        ((x j + compYDDot x r j) * r.eta j -
          compCDDot x r ⟨j.val - 1, by omega⟩ * r.beta ⟨j.val - 1, by omega⟩ -
          (x ⟨j.val - 1, by omega⟩ + compZDDot x r ⟨j.val - 1, by omega⟩) *
            r.delta ⟨j.val - 1, by omega⟩) := by
  let term : Fin n → ℝ := fun j ↦
    if hj : 1 ≤ j.val then
      (x j + compYDDot x r j) * r.eta j -
        compCDDot x r ⟨j.val - 1, by omega⟩ * r.beta ⟨j.val - 1, by omega⟩ -
        (x ⟨j.val - 1, by omega⟩ + compZDDot x r ⟨j.val - 1, by omega⟩) *
          r.delta ⟨j.val - 1, by omega⟩
    else 0
  suffices hmain : ∀ (m : ℕ) (hm : m < n), 2 ≤ m →
      compSDDot x r ⟨m, hm⟩ = ∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ m, term j by
    rw [hmain i.val i.isLt hi]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj1 : 1 ≤ j.val := by omega
    simp [term, hj1]
  intro m
  induction m with
  | zero => intro _ hm2; omega
  | succ k ih =>
      intro hm hm2
      by_cases hk1 : k = 1
      · subst hk1
        have hstep := compSDDot_step x r ⟨2, hm⟩ (by norm_num)
        have hprev : (⟨(⟨2, hm⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
        rw [hprev, compSDDot_one, zero_add] at hstep
        have hset : ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ 2} : Finset (Fin n)) = {⟨2, hm⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        change compSDDot x r ⟨2, hm⟩ =
          ∑ j ∈ ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ 2} : Finset (Fin n)), term j
        rw [hset, Finset.sum_singleton]
        simpa [term] using hstep
      · have hk2 : 2 ≤ k := by omega
        have hklt : k < n := Nat.lt_of_succ_lt hm
        have hstep := compSDDot_step x r ⟨k + 1, hm⟩ (by simp; omega)
        have hprev : (⟨(⟨k + 1, hm⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨k, hklt⟩ := rfl
        rw [hprev] at hstep
        have ihk := ih hklt hk2
        have hsplit : ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ k + 1} : Finset (Fin n)) =
            insert ⟨k + 1, hm⟩ ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ k} : Finset (Fin n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨k + 1, hm⟩ : Fin n) ∉ ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ k} : Finset (Fin n)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        change compSDDot x r ⟨k + 1, hm⟩ =
          ∑ j ∈ ({j : Fin n | 2 ≤ j.val ∧ j.val ≤ k + 1} : Finset (Fin n)), term j
        rw [hsplit, Finset.sum_insert hnotmem]
        change compSDDot x r ⟨k + 1, hm⟩ =
          term ⟨k + 1, hm⟩ + ∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ k, term j
        rw [← ihk]
        have hterm : term ⟨k + 1, hm⟩ =
            (x ⟨k + 1, hm⟩ + compYDDot x r ⟨k + 1, hm⟩) * r.eta ⟨k + 1, hm⟩ -
              compCDDot x r ⟨k, hklt⟩ * r.beta ⟨k, hklt⟩ -
              (x ⟨k, hklt⟩ + compZDDot x r ⟨k, hklt⟩) * r.delta ⟨k, hklt⟩ := by
          simp [term]
        linarith

/-- Child-error recurrence $\ddot{z}_k = (s_k + \ddot{s}_k)\sigma_k + (x_k + \ddot{y}_k)\eta_k +
\ddot{y}_k$ for $3 \le k \le n$ (`2 ≤ i.val`). -/
theorem compZDDot_rec {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) :
    compZDDot x r i =
      (compPrefixSum x i + compSDDot x r i) * r.sigma i +
        (x i + compYDDot x r i) * r.eta i + compYDDot x r i := by
  have hzdd := compZDDot_of_one_le x r i (by omega)
  have hsdot := compSDot_eq x r i (by omega)
  have hsdd := compSDDot_of_one_le x r i (by omega)
  have hydot := compYDot_eq x r i (by omega)
  rw [compEffEta_of_two_le r i hi] at hydot
  linarith

/-- Child-error recurrence $\ddot{c}_k = (x_k + \ddot{z}_k)\delta_k + (s_k + \ddot{s}_k)\sigma_k$
for $3 \le k \le n$ (`2 ≤ i.val`). -/
theorem compCDDot_rec {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) (hi : 2 ≤ i.val) :
    compCDDot x r i =
      (x i + compZDDot x r i) * r.delta i + (compPrefixSum x i + compSDDot x r i) * r.sigma i :=
  compCDDot_eq_of_one_le x r i (by omega)

/-- Unified formula for $\ddot{z}_k$ valid for all `1 ≤ i.val` ($2 \le k \le n$). -/
theorem compZDDot_eq_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n)
    (hi : 1 ≤ i.val) :
    compZDDot x r i =
      (compPrefixSum x i + compSDDot x r i) * r.sigma i +
        (x i + compYDDot x r i) * compEffEta r i + compYDDot x r i := by
  rcases i with ⟨m, hm⟩
  simp only at hi
  by_cases hm2 : 2 ≤ m
  · rw [compZDDot_rec x r ⟨m, hm⟩ hm2, compEffEta_of_two_le r ⟨m, hm⟩ hm2]
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [compZDDot_one x r hm, compSDDot_one, compYDDot_one,
      compEffEta_of_le_one r ⟨1, hm⟩ (by norm_num)]
    ring

/-! ### Second-order forward-error expansion and cubic remainder bounds -/

/-- Effective correction perturbation $\mu_k$: $\eta^{\mathrm{eff}}_k - \delta_k$ for
$2 \le k \le n - 1$ (`1 ≤ i.val` and `i.val + 1 < n`), $\eta^{\mathrm{eff}}_n$ at $k = n$
(`i.val + 1 = n` with `1 ≤ i.val`), and `0` at $k = 1$ (`i.val = 0`). -/
def compMu {n : ℕ} (r : CompRoundoff n) (i : Fin n) : ℝ :=
  if i.val = 0 then 0
  else if i.val + 1 = n then compEffEta r i
  else compEffEta r i - r.delta i

theorem compMu_def {n : ℕ} (r : CompRoundoff n) (i : Fin n) :
    compMu r i =
      if i.val = 0 then 0
      else if i.val + 1 = n then compEffEta r i
      else compEffEta r i - r.delta i := by rfl

theorem compMu_of_lt_last {n : ℕ} (r : CompRoundoff n) (i : Fin n) (hi1 : 1 ≤ i.val)
    (hi2 : i.val + 1 < n) : compMu r i = compEffEta r i - r.delta i := by
  rcases i with ⟨m, hm⟩
  simp only at hi1 hi2
  rw [compMu_def]
  split_ifs with h1 h2
  · simp only at h1; omega
  · simp only at h2; omega
  · rfl

theorem compMu_last {n : ℕ} (r : CompRoundoff n) (hn : 2 ≤ n) :
    compMu r ⟨n - 1, by omega⟩ = compEffEta r ⟨n - 1, by omega⟩ := by
  rw [compMu_def]
  split_ifs with h1 h2
  · simp only at h1; omega
  · rfl
  · simp only at h2; omega

theorem abs_compMu_le {n : ℕ} {r : CompRoundoff n} {u : ℝ} (hu : 0 ≤ u) (hr : r.BoundedBy u)
    (i : Fin n) : |compMu r i| ≤ 2 * u := by
  rw [compMu_def]
  split_ifs
  · simp; linarith
  · linarith [abs_compEffEta_le hu hr i]
  · calc |compEffEta r i - r.delta i|
        ≤ |compEffEta r i| + |r.delta i| := abs_sub _ _
      _ ≤ u + u := add_le_add (abs_compEffEta_le hu hr i) (hr i).2.2.1
      _ = 2 * u := by ring

theorem abs_compMu_last_le {n : ℕ} {r : CompRoundoff n} {u : ℝ} (hu : 0 ≤ u) (hr : r.BoundedBy u)
    (hn : 2 ≤ n) : |compMu r ⟨n - 1, by omega⟩| ≤ u := by
  rw [compMu_last r hn]
  exact abs_compEffEta_le hu hr _

/-- Shifted perturbation $\mu_{k+1}$ (`compMu r ⟨k.val + 1, _⟩` when `k.val + 1 < n`, else `0`). -/
def compMuSucc {n : ℕ} (r : CompRoundoff n) (k : Fin n) : ℝ :=
  if hk : k.val + 1 < n then compMu r ⟨k.val + 1, hk⟩ else 0

theorem compMuSucc_of_lt {n : ℕ} (r : CompRoundoff n) (k : Fin n) (hk : k.val + 1 < n) :
    compMuSucc r k = compMu r ⟨k.val + 1, hk⟩ := by
  simp [compMuSucc, hk]

theorem abs_compMuSucc_le {n : ℕ} {r : CompRoundoff n} {u : ℝ} (hu : 0 ≤ u)
    (hr : r.BoundedBy u) (k : Fin n) : |compMuSucc r k| ≤ 2 * u := by
  unfold compMuSucc
  split_ifs with hk
  · exact abs_compMu_le hu hr ⟨k.val + 1, hk⟩
  · simp; linarith

/-- Explicit second-order approximation to the forward error $e_n = \widehat{s}_n - s_n$:
$s_n \sigma_n + (1 + \sigma_n)\sum_{k=2}^n x_k \mu_k -
\sum_{k=2}^{n-1} s_k \sigma_k (\mu_{k+1} + \beta_k + \delta_k) -
\sum_{k=2}^{n-1} x_k \delta_k (\mu_{k+1} + \beta_k + \eta^{\mathrm{eff}}_k)$. -/
def compSecondOrderApprox {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  if hn : 1 ≤ n then
    let last : Fin n := ⟨n - 1, by omega⟩
    compPrefixSum x last * r.sigma last +
      (1 + r.sigma last) * (∑ k : Fin n with 1 ≤ k.val, x k * compMu r k) -
      (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
        compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)) -
      (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
        x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k))
  else 0

theorem compSecondOrderApprox_of_one_le {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (hn : 1 ≤ n) :
    compSecondOrderApprox x r =
      compPrefixSum x ⟨n - 1, by omega⟩ * r.sigma ⟨n - 1, by omega⟩ +
        (1 + r.sigma ⟨n - 1, by omega⟩) * (∑ k : Fin n with 1 ≤ k.val, x k * compMu r k) -
        (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
          compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)) -
        (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
          x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k)) := by
  simp [compSecondOrderApprox, hn]

/-- Quadratic remainder sum appearing in `compForwardError - compSecondOrderApprox`. -/
def compQuadSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  -(∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)) -
    ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
      x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k)

theorem compQuadSum_def {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) :
    compQuadSum x r =
      -(∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
          compPrefixSum x k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k)) -
        ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
          x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k) := by rfl

private def compCubicSum {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) : ℝ :=
  ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
    (-compCDDot x r k * r.beta k * compMuSucc r k -
      compSDDot x r k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k) -
      compZDDot x r k * r.delta k * (compMuSucc r k + r.beta k) -
      compYDDot x r k * compEffEta r k * r.delta k)

private def shiftSucc {n : ℕ} (g : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.val + 1 < n then g ⟨k.val + 1, hk⟩ else 0

private theorem shiftSucc_of_lt {n : ℕ} (g : Fin n → ℝ) (k : Fin n) (hk : k.val + 1 < n) :
    shiftSucc g k = g ⟨k.val + 1, hk⟩ := by
  simp [shiftSucc, hk]

private theorem sum_two_le_eq_sum_shiftSucc {n : ℕ} (g : Fin n → ℝ) :
    (∑ j : Fin n with 2 ≤ j.val, g j) =
      ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, shiftSucc g k := by
  symm
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k.val + 1, (Finset.mem_filter.mp hk).2.2⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · have h := (Finset.mem_filter.mp hk).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rcases k₁ with ⟨m₁, hm₁⟩
    rcases k₂ with ⟨m₂, hm₂⟩
    simp only [Fin.ext_iff] at h ⊢
    omega
  · rcases j with ⟨m, hm⟩
    have hm2 : 2 ≤ m := (Finset.mem_filter.mp hj).2
    refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext; simp; omega
  · exact shiftSucc_of_lt g k (Finset.mem_filter.mp hk).2.2

private theorem sum_shiftSucc_eta_sub_delta_eq_sum_compMu {n : ℕ} (a : Fin n → ℝ)
    (r : CompRoundoff n) (hn : 2 ≤ n) :
    (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
        (shiftSucc (fun j ↦ a j * r.eta j) k - a k * r.delta k)) =
      ∑ j : Fin n with 1 ≤ j.val, a j * compMu r j := by
  rw [Finset.sum_sub_distrib, ← sum_two_le_eq_sum_shiftSucc (fun j ↦ a j * r.eta j)]
  have heff : (∑ j : Fin n with 2 ≤ j.val, a j * r.eta j) =
      ∑ j : Fin n with 2 ≤ j.val, a j * compEffEta r j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [compEffEta_of_two_le r j (Finset.mem_filter.mp hj).2]
  rw [heff]
  have hsplitA : ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) =
      insert ⟨1, by omega⟩ ({j : Fin n | 2 ≤ j.val} : Finset (Fin n)) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotA : (⟨1, by omega⟩ : Fin n) ∉ ({j : Fin n | 2 ≤ j.val} : Finset (Fin n)) := by simp
  have heta1 : (∑ j : Fin n with 2 ≤ j.val, a j * compEffEta r j) =
      ∑ j : Fin n with 1 ≤ j.val, a j * compEffEta r j := by
    rw [hsplitA, Finset.sum_insert hnotA, compEffEta_of_le_one r ⟨1, by omega⟩ (by norm_num)]
    ring
  rw [heta1]
  set last : Fin n := ⟨n - 1, by omega⟩
  have hsplitB : ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) =
      insert last ({j : Fin n | 1 ≤ j.val ∧ j.val + 1 < n} : Finset (Fin n)) := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, last]
    omega
  have hnotB : last ∉ ({j : Fin n | 1 ≤ j.val ∧ j.val + 1 < n} : Finset (Fin n)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]
    omega
  have hL : (∑ j : Fin n with 1 ≤ j.val, a j * compEffEta r j) =
      a last * compEffEta r last +
        ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, a k * compEffEta r k := by
    rw [hsplitB, Finset.sum_insert hnotB]
  have hR : (∑ j : Fin n with 1 ≤ j.val, a j * compMu r j) =
      a last * compMu r last +
        ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, a k * compMu r k := by
    rw [hsplitB, Finset.sum_insert hnotB]
  rw [hL, hR, compMu_last r hn]
  have hmid : (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, a k * compEffEta r k) -
      (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, a k * r.delta k) =
      ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, a k * compMu r k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := (Finset.mem_filter.mp hk).2
    rw [compMu_of_lt_last r k hk'.1 hk'.2]
    ring
  linarith

private theorem compSDDot_last_eq {n : ℕ} (x : Fin n → ℝ) (r : CompRoundoff n) (hn : 2 ≤ n) :
    compSDDot x r ⟨n - 1, by omega⟩ =
      (∑ k : Fin n with 1 ≤ k.val, x k * compMu r k) + compQuadSum x r + compCubicSum x r := by
  by_cases hn2 : n = 2
  · subst hn2
    have h1 : ({k : Fin 2 | 1 ≤ k.val} : Finset (Fin 2)) = {⟨1, by decide⟩} := by
      ext k; fin_cases k <;> simp
    have h0 : ({k : Fin 2 | 1 ≤ k.val ∧ k.val + 1 < 2} : Finset (Fin 2)) = ∅ := by
      ext k; fin_cases k <;> simp
    have hs1 : compSDDot x r ⟨1, by decide⟩ = 0 := compSDDot_one x r (by decide)
    have hmu1 : (∑ k : Fin 2 with 1 ≤ k.val, x k * compMu r k) = 0 := by
      rw [h1, Finset.sum_singleton, compMu_last r (by decide),
        compEffEta_of_le_one r ⟨1, by decide⟩ (by norm_num), mul_zero]
    have hq1 : compQuadSum x r = 0 := by
      unfold compQuadSum
      rw [h0]
      simp
    have hc1 : compCubicSum x r = 0 := by
      unfold compCubicSum
      rw [h0]
      simp
    change compSDDot x r ⟨1, by decide⟩ = _
    linarith
  · have hn3 : 3 ≤ n := by omega
    set last : Fin n := ⟨n - 1, by omega⟩
    have hlast2 : 2 ≤ last.val := by simp [last]; omega
    rw [compSDDot_rec x r last hlast2]
    let g : Fin n → ℝ := fun j ↦
      if hj : 1 ≤ j.val then
        (x j + compYDDot x r j) * r.eta j -
          compCDDot x r ⟨j.val - 1, by omega⟩ * r.beta ⟨j.val - 1, by omega⟩ -
          (x ⟨j.val - 1, by omega⟩ + compZDDot x r ⟨j.val - 1, by omega⟩) *
            r.delta ⟨j.val - 1, by omega⟩
      else 0
    have hg : (∑ j : Fin n with 2 ≤ j.val ∧ j.val ≤ last.val,
        ((x j + compYDDot x r j) * r.eta j -
          compCDDot x r ⟨j.val - 1, by omega⟩ * r.beta ⟨j.val - 1, by omega⟩ -
          (x ⟨j.val - 1, by omega⟩ + compZDDot x r ⟨j.val - 1, by omega⟩) *
            r.delta ⟨j.val - 1, by omega⟩)) =
        ∑ j : Fin n with 2 ≤ j.val, g j := by
      refine Finset.sum_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun j hj ↦ ⟨j, ?_, rfl⟩) (fun j hj ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
      · rcases j with ⟨m, hm⟩
        have hm2 : 2 ≤ m := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, ?_⟩
        simp only [last]
        omega
      · have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2.1
        have hj1 : 1 ≤ j.val := by omega
        simp [g, hj1]
    rw [hg, sum_two_le_eq_sum_shiftSucc g]
    have hrew : (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n, shiftSucc g k) =
        (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            (shiftSucc (fun j ↦ x j * r.eta j) k - x k * r.delta k)) +
          (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            (shiftSucc (fun j ↦ compYDDot x r j * r.eta j) k -
              compYDDot x r k * r.delta k)) +
          (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            (-compCDDot x r k * r.beta k -
              ((compPrefixSum x k + compSDDot x r k) * r.sigma k +
                (x k + compYDDot x r k) * compEffEta r k) * r.delta k)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases k with ⟨m, hm⟩
      have hk' := (Finset.mem_filter.mp hk).2
      simp only at hk'
      have hlt : m + 1 < n := hk'.2
      rw [shiftSucc_of_lt g ⟨m, hm⟩ hlt,
        shiftSucc_of_lt (fun j ↦ x j * r.eta j) ⟨m, hm⟩ hlt,
        shiftSucc_of_lt (fun j ↦ compYDDot x r j * r.eta j) ⟨m, hm⟩ hlt]
      have hg_eval : g ⟨m + 1, hlt⟩ =
          (x ⟨m + 1, hlt⟩ + compYDDot x r ⟨m + 1, hlt⟩) * r.eta ⟨m + 1, hlt⟩ -
            compCDDot x r ⟨m, hm⟩ * r.beta ⟨m, hm⟩ -
            (x ⟨m, hm⟩ + compZDDot x r ⟨m, hm⟩) * r.delta ⟨m, hm⟩ := by
        simp [g]
      rw [hg_eval, compZDDot_eq_of_one_le x r ⟨m, hm⟩ hk'.1]
      ring
    rw [hrew, sum_shiftSucc_eta_sub_delta_eq_sum_compMu x r hn,
      sum_shiftSucc_eta_sub_delta_eq_sum_compMu (compYDDot x r) r hn]
    have hyMu : (∑ j : Fin n with 1 ≤ j.val, compYDDot x r j * compMu r j) =
        ∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
          shiftSucc (fun j ↦ compYDDot x r j * compMu r j) k := by
      have hsplitA : ({j : Fin n | 1 ≤ j.val} : Finset (Fin n)) =
          insert ⟨1, by omega⟩ ({j : Fin n | 2 ≤ j.val} : Finset (Fin n)) := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotA : (⟨1, by omega⟩ : Fin n) ∉ ({j : Fin n | 2 ≤ j.val} : Finset (Fin n)) := by simp
      rw [hsplitA, Finset.sum_insert hnotA, compYDDot_one, zero_mul, zero_add]
      exact sum_two_le_eq_sum_shiftSucc (fun j ↦ compYDDot x r j * compMu r j)
    rw [hyMu]
    have hquadcub :
        (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            shiftSucc (fun j ↦ compYDDot x r j * compMu r j) k) +
          (∑ k : Fin n with 1 ≤ k.val ∧ k.val + 1 < n,
            (-compCDDot x r k * r.beta k -
              ((compPrefixSum x k + compSDDot x r k) * r.sigma k +
                (x k + compYDDot x r k) * compEffEta r k) * r.delta k)) =
          compQuadSum x r + compCubicSum x r := by
      simp only [compQuadSum, compCubicSum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases k with ⟨m, hm⟩
      have hk' := (Finset.mem_filter.mp hk).2
      simp only at hk'
      have hlt : m + 1 < n := hk'.2
      rw [shiftSucc_of_lt (fun j ↦ compYDDot x r j * compMu r j) ⟨m, hm⟩ hlt,
        compMuSucc_of_lt r ⟨m, hm⟩ hlt]
      have hyk := compYDDot_rec x r ⟨m + 1, hlt⟩ (by simp; omega)
      have hprev : (⟨(⟨m + 1, hlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := rfl
      rw [hprev] at hyk
      have hc := compCDDot_eq_of_one_le x r ⟨m, hm⟩ hk'.1
      rw [hyk]
      calc (-compCDDot x r ⟨m, hm⟩ * (1 + r.beta ⟨m, hm⟩)) * compMu r ⟨m + 1, hlt⟩ +
            (-compCDDot x r ⟨m, hm⟩ * r.beta ⟨m, hm⟩ -
              ((compPrefixSum x ⟨m, hm⟩ + compSDDot x r ⟨m, hm⟩) * r.sigma ⟨m, hm⟩ +
                (x ⟨m, hm⟩ + compYDDot x r ⟨m, hm⟩) * compEffEta r ⟨m, hm⟩) * r.delta ⟨m, hm⟩)
          = -compCDDot x r ⟨m, hm⟩ * r.beta ⟨m, hm⟩ * compMu r ⟨m + 1, hlt⟩ -
              compCDDot x r ⟨m, hm⟩ * (compMu r ⟨m + 1, hlt⟩ + r.beta ⟨m, hm⟩) -
              ((compPrefixSum x ⟨m, hm⟩ + compSDDot x r ⟨m, hm⟩) * r.sigma ⟨m, hm⟩ +
                (x ⟨m, hm⟩ + compYDDot x r ⟨m, hm⟩) * compEffEta r ⟨m, hm⟩) * r.delta ⟨m, hm⟩ := by
              ring
        _ = _ := by
              nth_rw 2 [hc]
              ring
    linarith

private theorem compForwardError_sub_secondOrderApprox_eq {n : ℕ} (x : Fin n → ℝ)
    (r : CompRoundoff n) (hn : 2 ≤ n) :
    compForwardError x r - compSecondOrderApprox x r =
      r.sigma ⟨n - 1, by omega⟩ * compQuadSum x r +
        (1 + r.sigma ⟨n - 1, by omega⟩) * compCubicSum x r := by
  have hn1 : 1 ≤ n := by omega
  set last : Fin n := ⟨n - 1, by omega⟩
  rw [compForwardError_eq_compSDot_last x r hn1, compSDot_eq x r last (by simp [last]; omega),
    compSDDot_last_eq x r hn, compSecondOrderApprox_of_one_le x r hn1]
  simp only [compQuadSum, last]
  ring

/-- Recursive dimensionless constant envelope bounding all child-errors on `0 ≤ u ≤ 1`. -/
def compChildErrCoeff : ℕ → ℝ
  | 0 => 0
  | m + 1 => 14 * compChildErrCoeff m + 8

theorem compChildErrCoeff_nonneg : ∀ m : ℕ, 0 ≤ compChildErrCoeff m
  | 0 => le_rfl
  | m + 1 => by
      have hm := compChildErrCoeff_nonneg m
      simp only [compChildErrCoeff]
      linarith

theorem compChildErrCoeff_mono {a b : ℕ} (hab : a ≤ b) :
    compChildErrCoeff a ≤ compChildErrCoeff b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hm := compChildErrCoeff_nonneg m
      simp only [compChildErrCoeff]
      linarith

private theorem abs_add_mul_le_of_le {a b C₁ C₂ M u : ℝ} (hM : 0 ≤ M) (hu1 : u ≤ 1)
    (hC₂ : 0 ≤ C₂) (ha : |a| ≤ C₁ * M) (hb : |b| ≤ C₂ * M * u) :
    |a + b| ≤ (C₁ + C₂) * M := by
  have hbu : C₂ * M * u ≤ C₂ * M := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hC₂ hM); linarith
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ C₁ * M + C₂ * M := add_le_add ha (le_trans hb hbu)
    _ = (C₁ + C₂) * M := by ring

private theorem abs_mul_le_mul {a b X Y : ℝ} (hX : 0 ≤ X) (ha : |a| ≤ X) (hb : |b| ≤ Y) :
    |a * b| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) hX

/-- Uniform $O(u)$ envelope for all four child-errors on `0 ≤ u ≤ 1`. -/
theorem abs_compChildErrors_le {n : ℕ} (x : Fin n → ℝ) {r : CompRoundoff n} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : r.BoundedBy u) :
    ∀ (m : ℕ) (hm : m < n),
      |compYDDot x r ⟨m, hm⟩| ≤ compChildErrCoeff m * (∑ j : Fin n, |x j|) * u ∧
      |compSDDot x r ⟨m, hm⟩| ≤ compChildErrCoeff m * (∑ j : Fin n, |x j|) * u ∧
      |compZDDot x r ⟨m, hm⟩| ≤ compChildErrCoeff m * (∑ j : Fin n, |x j|) * u ∧
      |compCDDot x r ⟨m, hm⟩| ≤ compChildErrCoeff m * (∑ j : Fin n, |x j|) * u
  | 0, _ => by simp [compYDDot, compSDDot, compZDDot, compCDDot, compChildErrCoeff]
  | m + 1, hm => by
      set M : ℝ := ∑ j : Fin n, |x j|
      have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)
      have hMu : 0 ≤ M * u := mul_nonneg hM hu0
      have hx_le : ∀ i : Fin n, |x i| ≤ 1 * M := fun i ↦ by
        rw [one_mul]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
      have hps_le : ∀ i : Fin n, |compPrefixSum x i| ≤ 1 * M := fun i ↦ by
        rw [one_mul]; exact abs_compPrefixSum_le_sum_abs x i
      by_cases hm0 : m = 0
      · subst hm0
        simp only [compChildErrCoeff, mul_zero, zero_add]
        have hz1 : |compZDDot x r ⟨1, hm⟩| ≤ 1 * M * u := by
          rw [compZDDot_one x r hm]
          exact abs_mul_le_mul (by positivity) (hps_le ⟨1, hm⟩) (hr ⟨1, hm⟩).2.1
        have hc1 : |compCDDot x r ⟨1, hm⟩| ≤ 8 * M * u := by
          rw [compCDDot_one x r hm]
          have hxz := abs_add_mul_le_of_le hM hu1 (by norm_num) (hx_le ⟨1, hm⟩) hz1
          have ht1 := abs_mul_le_mul (by positivity) hxz (hr ⟨1, hm⟩).2.2.1
          have ht2 : |compPrefixSum x ⟨1, hm⟩ * r.sigma ⟨1, hm⟩| ≤ 1 * M * u := by
            rwa [← compZDDot_one x r hm]
          have htri := abs_add_le ((x ⟨1, hm⟩ + compZDDot x r ⟨1, hm⟩) * r.delta ⟨1, hm⟩)
            (compPrefixSum x ⟨1, hm⟩ * r.sigma ⟨1, hm⟩)
          linarith
        exact ⟨by simp; linarith, by simp; linarith, by linarith, hc1⟩
      · have hmlt : m < n := Nat.lt_of_succ_lt hm
        rcases abs_compChildErrors_le x hu0 hu1 hr m hmlt with ⟨_, ihs, ihz, ihc⟩
        set A : ℝ := compChildErrCoeff m
        have hA : 0 ≤ A := compChildErrCoeff_nonneg m
        have hAMu : 0 ≤ A * M * u := mul_nonneg (mul_nonneg hA hM) hu0
        set idx : Fin n := ⟨m + 1, hm⟩
        set p : Fin n := ⟨m, hmlt⟩
        have hidx2 : 2 ≤ idx.val := by simp [idx]; omega
        have hp_eq : (⟨idx.val - 1, by omega⟩ : Fin n) = p := rfl
        have hy : |compYDDot x r idx| ≤ (2 * A) * M * u := by
          rw [compYDDot_rec x r idx hidx2, hp_eq, neg_mul, abs_neg]
          have h1β : |1 + r.beta p| ≤ 2 := by
            have t := abs_add_le 1 (r.beta p); rw [abs_one] at t; linarith [(hr p).2.2.2]
          linarith [abs_mul_le_mul hAMu ihc h1β]
        have hs : |compSDDot x r idx| ≤ (5 * A + 2) * M * u := by
          rw [compSDDot_step x r idx hidx2, hp_eq]
          have ht1 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 (by positivity) (hx_le idx) hy) (hr idx).1
          have ht2 := abs_mul_le_mul hAMu ihc (le_trans (hr p).2.2.2 hu1)
          have ht3 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 hA (hx_le p) ihz) (hr p).2.2.1
          have t1 := abs_add_le (compSDDot x r p)
            ((x idx + compYDDot x r idx) * r.eta idx - compCDDot x r p * r.beta p -
              (x p + compZDDot x r p) * r.delta p)
          have t2 := abs_sub ((x idx + compYDDot x r idx) * r.eta idx - compCDDot x r p * r.beta p)
            ((x p + compZDDot x r p) * r.delta p)
          have t3 := abs_sub ((x idx + compYDDot x r idx) * r.eta idx) (compCDDot x r p * r.beta p)
          linarith
        have hz : |compZDDot x r idx| ≤ (9 * A + 4) * M * u := by
          rw [compZDDot_rec x r idx hidx2]
          have ht1 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 (by positivity) (hps_le idx) hs) (hr idx).2.1
          have ht2 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 (by positivity) (hx_le idx) hy) (hr idx).1
          have t1 := abs_add_le ((compPrefixSum x idx + compSDDot x r idx) * r.sigma idx +
            (x idx + compYDDot x r idx) * r.eta idx) (compYDDot x r idx)
          have t2 := abs_add_le ((compPrefixSum x idx + compSDDot x r idx) * r.sigma idx)
            ((x idx + compYDDot x r idx) * r.eta idx)
          linarith
        have hc : |compCDDot x r idx| ≤ (14 * A + 8) * M * u := by
          rw [compCDDot_rec x r idx hidx2]
          have ht1 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 (by positivity) (hx_le idx) hz) (hr idx).2.2.1
          have ht2 := abs_mul_le_mul (by positivity)
            (abs_add_mul_le_of_le hM hu1 (by positivity) (hps_le idx) hs) (hr idx).2.1
          have t1 := abs_add_le ((x idx + compZDDot x r idx) * r.delta idx)
            ((compPrefixSum x idx + compSDDot x r idx) * r.sigma idx)
          linarith
        have hstep_le : ∀ c : ℝ, c ≤ 14 * A + 8 → c * M * u ≤ (14 * A + 8) * M * u := fun _ hc' ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hM) hu0
        simp only [compChildErrCoeff]
        exact ⟨le_trans hy (hstep_le _ (by linarith)), le_trans hs (hstep_le _ (by linarith)),
          le_trans hz (hstep_le _ (by linarith)), hc⟩

/-- Explicit cubic-remainder constant $C_n$ such that
`|compForwardError x r - compSecondOrderApprox x r| ≤ compCubicRemConst n * (∑ j, |x j|) * u^3`
for all `0 ≤ u ≤ 1` when `2 ≤ n` and `r.BoundedBy u`. -/
def compCubicRemConst (n : ℕ) : ℝ :=
  (n : ℝ) * (8 + 20 * compChildErrCoeff n)

theorem compCubicRemConst_nonneg (n : ℕ) : 0 ≤ compCubicRemConst n := by
  unfold compCubicRemConst; have := compChildErrCoeff_nonneg n; positivity

theorem abs_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) (hcard : s.card ≤ n) (hf : ∀ k ∈ s, |f k| ≤ B) :
    |∑ k ∈ s, f k| ≤ (n : ℝ) * B := by
  calc |∑ k ∈ s, f k| ≤ ∑ k ∈ s, |f k| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _k ∈ s, B := Finset.sum_le_sum hf
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB

/-- All-orders cubic remainder bound for the second-order forward-error expansion on `0 ≤ u ≤ 1`. -/
theorem abs_compForwardError_sub_secondOrderApprox_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    {r : CompRoundoff n} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : r.BoundedBy u) :
    |compForwardError x r - compSecondOrderApprox x r| ≤
      compCubicRemConst n * (∑ j : Fin n, |x j|) * u ^ 3 := by
  rw [compForwardError_sub_secondOrderApprox_eq x r hn]
  set M : ℝ := ∑ j : Fin n, |x j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)
  set A : ℝ := compChildErrCoeff n
  have hA : 0 ≤ A := compChildErrCoeff_nonneg n
  set S : Finset (Fin n) := {k : Fin n | 1 ≤ k.val ∧ k.val + 1 < n}
  have hScard : S.card ≤ n := le_trans (Finset.card_le_univ S) (by simp)
  have h3a : ∀ k : Fin n, |compMuSucc r k + r.beta k + r.delta k| ≤ 4 * u := fun k ↦ by
    have t1 := abs_add_le (compMuSucc r k + r.beta k) (r.delta k)
    have t2 := abs_add_le (compMuSucc r k) (r.beta k)
    linarith [abs_compMuSucc_le hu0 hr k, (hr k).2.2.2, (hr k).2.2.1]
  have h3b : ∀ k : Fin n, |compMuSucc r k + r.beta k + compEffEta r k| ≤ 4 * u := fun k ↦ by
    have t1 := abs_add_le (compMuSucc r k + r.beta k) (compEffEta r k)
    have t2 := abs_add_le (compMuSucc r k) (r.beta k)
    linarith [abs_compMuSucc_le hu0 hr k, (hr k).2.2.2, abs_compEffEta_le hu0 hr k]
  have hquad : |compQuadSum x r| ≤ (n : ℝ) * (8 * M * u ^ 2) := by
    unfold compQuadSum
    have hq1 : |∑ k ∈ S, compPrefixSum x k * r.sigma k *
        (compMuSucc r k + r.beta k + r.delta k)| ≤ (n : ℝ) * (4 * M * u ^ 2) := by
      refine abs_sum_le_card_mul S _ (by positivity) n hScard fun k _ ↦ ?_
      have hp1 := abs_mul_le_mul hM (abs_compPrefixSum_le_sum_abs x k) (hr k).2.1
      have hp2 := abs_mul_le_mul (by positivity) hp1 (h3a k)
      linarith [show (M * u) * (4 * u) = 4 * M * u ^ 2 by ring]
    have hq2 : |∑ k ∈ S, x k * r.delta k *
        (compMuSucc r k + r.beta k + compEffEta r k)| ≤ (n : ℝ) * (4 * M * u ^ 2) := by
      refine abs_sum_le_card_mul S _ (by positivity) n hScard fun k _ ↦ ?_
      have hx := Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ k)
      have hp1 := abs_mul_le_mul hM hx (hr k).2.2.1
      have hp2 := abs_mul_le_mul (by positivity) hp1 (h3b k)
      linarith [show (M * u) * (4 * u) = 4 * M * u ^ 2 by ring]
    change |-(∑ k ∈ S, _) - (∑ k ∈ S, _)| ≤ _
    have htri := abs_sub (-(∑ k ∈ S, compPrefixSum x k * r.sigma k *
        (compMuSucc r k + r.beta k + r.delta k)))
      (∑ k ∈ S, x k * r.delta k * (compMuSucc r k + r.beta k + compEffEta r k))
    rw [abs_neg] at htri; linarith
  have hcub : |compCubicSum x r| ≤ (n : ℝ) * (10 * A * M * u ^ 3) := by
    unfold compCubicSum; change |∑ k ∈ S, _| ≤ _
    refine abs_sum_le_card_mul S _ (by positivity) n hScard fun k _ ↦ ?_
    rcases abs_compChildErrors_le x hu0 hu1 hr k.val k.isLt with ⟨hyk, hsk, hzk, hck⟩
    have hAMu : compChildErrCoeff k.val * M * u ≤ A * M * u :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (compChildErrCoeff_mono (le_of_lt k.isLt)) hM) hu0
    have hc1 : |-compCDDot x r k * r.beta k * compMuSucc r k| ≤ 2 * A * M * u ^ 3 := by
      rw [neg_mul, neg_mul, abs_neg]
      have p1 := abs_mul_le_mul (by positivity) (le_trans hck hAMu) (hr k).2.2.2
      have p2 := abs_mul_le_mul (by positivity) p1 (abs_compMuSucc_le hu0 hr k)
      linarith [show ((A * M * u) * u) * (2 * u) = 2 * A * M * u ^ 3 by ring]
    have hc2 : |compSDDot x r k * r.sigma k *
        (compMuSucc r k + r.beta k + r.delta k)| ≤ 4 * A * M * u ^ 3 := by
      have p1 := abs_mul_le_mul (by positivity) (le_trans hsk hAMu) (hr k).2.1
      have p2 := abs_mul_le_mul (by positivity) p1 (h3a k)
      linarith [show ((A * M * u) * u) * (4 * u) = 4 * A * M * u ^ 3 by ring]
    have hc3 : |compZDDot x r k * r.delta k * (compMuSucc r k + r.beta k)| ≤ 3 * A * M * u ^ 3 := by
      have h2' : |compMuSucc r k + r.beta k| ≤ 3 * u := by
        linarith [abs_add_le (compMuSucc r k) (r.beta k), abs_compMuSucc_le hu0 hr k,
          (hr k).2.2.2]
      have p1 := abs_mul_le_mul (by positivity) (le_trans hzk hAMu) (hr k).2.2.1
      have p2 := abs_mul_le_mul (by positivity) p1 h2'
      linarith [show ((A * M * u) * u) * (3 * u) = 3 * A * M * u ^ 3 by ring]
    have hc4 : |compYDDot x r k * compEffEta r k * r.delta k| ≤ A * M * u ^ 3 := by
      have p1 := abs_mul_le_mul (by positivity) (le_trans hyk hAMu) (abs_compEffEta_le hu0 hr k)
      have p2 := abs_mul_le_mul (by positivity) p1 (hr k).2.2.1
      linarith [show ((A * M * u) * u) * u = A * M * u ^ 3 by ring]
    have t1 := abs_sub (-compCDDot x r k * r.beta k * compMuSucc r k -
        compSDDot x r k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k) -
        compZDDot x r k * r.delta k * (compMuSucc r k + r.beta k))
      (compYDDot x r k * compEffEta r k * r.delta k)
    have t2 := abs_sub (-compCDDot x r k * r.beta k * compMuSucc r k -
        compSDDot x r k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k))
      (compZDDot x r k * r.delta k * (compMuSucc r k + r.beta k))
    have t3 := abs_sub (-compCDDot x r k * r.beta k * compMuSucc r k)
      (compSDDot x r k * r.sigma k * (compMuSucc r k + r.beta k + r.delta k))
    linarith
  set last : Fin n := ⟨n - 1, by omega⟩
  have h1σlast : |1 + r.sigma last| ≤ 2 := by
    have t := abs_add_le 1 (r.sigma last); rw [abs_one] at t; linarith [(hr last).2.1]
  have hp1 := abs_mul_le_mul hu0 (hr last).2.1 hquad
  have hp2 := abs_mul_le_mul (by norm_num) h1σlast hcub
  have htri := abs_add_le (r.sigma last * compQuadSum x r) ((1 + r.sigma last) * compCubicSum x r)
  simp only [compCubicRemConst]
  linarith [show u * ((n : ℝ) * (8 * M * u ^ 2)) = (n : ℝ) * 8 * M * u ^ 3 by ring,
    show 2 * ((n : ℝ) * (10 * A * M * u ^ 3)) = (n : ℝ) * (20 * A) * M * u ^ 3 by ring,
    show (n : ℝ) * (8 + 20 * A) * M * u ^ 3 =
      (n : ℝ) * 8 * M * u ^ 3 + (n : ℝ) * (20 * A) * M * u ^ 3 by ring]

theorem isBigO_pow_of_le_on_unit {f : ℝ → ℝ} {C : ℝ} (d : ℕ)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |f u| ≤ C * u ^ d) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ d := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu.1 d)]
  exact hf u hu.1 hu.2

/-- Asymptotic $O(u^3)$ accuracy of `compSecondOrderApprox` as `u → 0⁺` for any family of
roundoff schedules `(r u).BoundedBy u`. -/
theorem isBigO_compForwardError_sub_secondOrderApprox {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (r : ℝ → CompRoundoff n) (hr : ∀ u : ℝ, 0 ≤ u → (r u).BoundedBy u) :
    (fun u ↦ compForwardError x (r u) - compSecondOrderApprox x (r u)) =O[𝓝[≥] (0 : ℝ)]
      fun u ↦ u ^ 3 :=
  isBigO_pow_of_le_on_unit 3 fun u hu0 hu1 ↦
    abs_compForwardError_sub_secondOrderApprox_le hn x hu0 hu1 (hr u hu0)

private theorem compState_add {n : ℕ} (x y : Fin n → ℝ) (r : CompRoundoff n) :
    ∀ (m : ℕ) (hm : m < n),
      compState (fun i ↦ x i + y i) r m hm =
        ((compState x r m hm).1 + (compState y r m hm).1,
          (compState x r m hm).2.1 + (compState y r m hm).2.1,
          (compState x r m hm).2.2.1 + (compState y r m hm).2.2.1,
          (compState x r m hm).2.2.2 + (compState y r m hm).2.2.2)
  | 0, h0 => by simp [compState]
  | m + 1, hm => by
      have ih := compState_add x y r m (Nat.lt_of_succ_lt hm)
      simp only [compState, ih]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem compState_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (r : CompRoundoff n) :
    ∀ (m : ℕ) (hm : m < n),
      compState (fun i ↦ c * x i) r m hm =
        (c * (compState x r m hm).1, c * (compState x r m hm).2.1,
          c * (compState x r m hm).2.2.1, c * (compState x r m hm).2.2.2)
  | 0, h0 => by simp [compState]
  | m + 1, hm => by
      have ih := compState_smul c x r m (Nat.lt_of_succ_lt hm)
      simp only [compState, ih]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem compState_zero_input {n : ℕ} (r : CompRoundoff n) :
    ∀ (m : ℕ) (hm : m < n), compState 0 r m hm = (0, 0, 0, 0) := fun m hm ↦ by
  have h := compState_smul 0 0 r m hm
  have h0 : (fun i : Fin n ↦ (0 : ℝ) * (0 : Fin n → ℝ) i) = 0 := by ext; simp
  rw [h0] at h; simpa using h

theorem compSHat_add {n : ℕ} (x y : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compSHat (fun j ↦ x j + y j) r i = compSHat x r i + compSHat y r i := by
  simp [compSHat, compState_add]

theorem compCHat_add {n : ℕ} (x y : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compCHat (fun j ↦ x j + y j) r i = compCHat x r i + compCHat y r i := by
  simp [compCHat, compState_add]

theorem compSHat_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compSHat (fun j ↦ c * x j) r i = c * compSHat x r i := by
  simp [compSHat, compState_smul]

theorem compCHat_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (r : CompRoundoff n) (i : Fin n) :
    compCHat (fun j ↦ c * x j) r i = c * compCHat x r i := by
  simp [compCHat, compState_smul]

theorem compSHat_zero_input {n : ℕ} (r : CompRoundoff n) (i : Fin n) :
    compSHat 0 r i = 0 := by
  simp [compSHat, compState_zero_input]

theorem compCHat_zero_input {n : ℕ} (r : CompRoundoff n) (i : Fin n) :
    compCHat 0 r i = 0 := by
  simp [compCHat, compState_zero_input]

end Papers.arxiv_2203_15928
