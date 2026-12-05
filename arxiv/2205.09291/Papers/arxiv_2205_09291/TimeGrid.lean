module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Harmonic Time Grid and Asymptotics for Reinforced Chains

This file defines the harmonic time interpolation grid used in the variational representation of
reinforced chains on finite spaces, together with its floor map, step-weight density, piecewise
integration identities, the Euler–Mascheroni harmonic bounds, and the backward-time scaling
asymptotics of the grid index and step weight.

## Main declarations

- `Papers.arxiv_2205_09291.timeNode`: the harmonic time nodes
  `t_k = ∑_{j=0}^{k-1} (j + 2)⁻¹ = H_{k+1} - 1`.
- `Papers.arxiv_2205_09291.timeIndex`: the grid index `m(s) = sup {k : t_k ≤ s}` (with
  `m(s) = 0` for `s < 0`).
- `Papers.arxiv_2205_09291.timeFloor`: the grid floor `a(s) = t_{m(s)}`.
- `Papers.arxiv_2205_09291.stepWeight`: the piecewise-constant step weight
  `ψ_e(s) = m(s) + 2`.
- `Papers.arxiv_2205_09291.integral_stepWeight_mul_piecewise`: integral identity
  `∫ s in t_l..t_m, ψ_e(s) * f (m(s)) = ∑ k ∈ Ico l m, f k`.
- `Papers.arxiv_2205_09291.harmonic_sub_log_bounds`: the Euler–Mascheroni estimate
  `γ + (2 (n + 1))⁻¹ < H_n - log n < γ + (2 (n - 1))⁻¹` for `n ≥ 2`.
- `Papers.arxiv_2205_09291.tendsto_inv_mul_timeIndex_sub`: pointwise limit
  `n⁻¹ * m(t_n - t) → exp (-t)` as `n → ∞` for `t ≥ 0`.
- `Papers.arxiv_2205_09291.tendsto_sup_abs_inv_mul_stepWeight_sub`: uniform convergence
  `sup_{s ∈ [0, t]} |n⁻¹ * ψ_e(t_n - s) - exp (-s)| → 0` as `n → ∞` for `t ≥ 0`.

## Source correspondence

Formalizes the time-grid constructions (`t_k`, `m(s)`, `a(s)`, `ψ_e(s)`, and
`n⁻¹ ∫_0^{t_n} ψ_e(s) ds = 1`), the Euler–Mascheroni harmonic estimate (`eq:eulermaschestimate`),
and the asymptotic scaling lemma (`lem:mtpsieasymptotics`, `eq:532to0`) from Section
`sec:prelimresults1` of `ldppath.tex` (`arXiv:2205.09291v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_09291

/-! ### Harmonic time nodes `t_k` -/

/-- The `k`-th harmonic time interpolation node `t_k = ∑_{j=0}^{k-1} (j + 2)⁻¹`. -/
noncomputable def timeNode (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((j + 2 : ℕ) : ℝ)⁻¹

/-- Unfolding formula for `timeNode`. -/
theorem timeNode_def (k : ℕ) :
    timeNode k = ∑ j ∈ Finset.range k, ((j + 2 : ℕ) : ℝ)⁻¹ :=
  rfl

/-- The initial time node is `0`. -/
@[simp]
theorem timeNode_zero : timeNode 0 = 0 := by
  simp [timeNode]

/-- Recurrence relation for consecutive time nodes. -/
theorem timeNode_succ (k : ℕ) :
    timeNode (k + 1) = timeNode k + ((k + 2 : ℕ) : ℝ)⁻¹ := by
  simp [timeNode, Finset.sum_range_succ]

/-- Gap between consecutive time nodes. -/
theorem timeNode_sub_timeNode (k : ℕ) :
    timeNode (k + 1) - timeNode k = ((k + 2 : ℕ) : ℝ)⁻¹ := by
  rw [timeNode_succ, add_sub_cancel_left]

/-- Every time node equals `H_{k+1} - 1`. -/
theorem timeNode_eq_harmonic_sub_one (k : ℕ) :
    timeNode k = (harmonic (k + 1) : ℝ) - 1 := by
  induction k with
  | zero =>
    simp [timeNode, harmonic]
  | succ k ih =>
    rw [timeNode_succ, ih]
    have hharm : harmonic (k + 1 + 1) = harmonic (k + 1) + ((k + 1 + 1 : ℕ) : ℚ)⁻¹ :=
      harmonic_succ (k + 1)
    rw [hharm]
    push_cast
    ring

/-- Time nodes are nonnegative. -/
theorem timeNode_nonneg (k : ℕ) : 0 ≤ timeNode k := by
  rw [timeNode_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The sequence of harmonic time nodes is strictly increasing. -/
theorem strictMono_timeNode : StrictMono timeNode := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [timeNode_succ]
  have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-- The harmonic time nodes diverge to `+∞`. -/
theorem tendsto_timeNode_atTop : Tendsto timeNode atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hdiff : Tendsto (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hharm : Tendsto (fun k : ℕ ↦ (harmonic (k + 1) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hlog.eventually_ge_atTop (b - Real.eulerMascheroniConstant + 1))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff 1 zero_lt_one
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt] at hn2
    linarith
  have hsub : Tendsto (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) hharm
  refine hsub.congr fun k ↦ ?_
  rw [timeNode_eq_harmonic_sub_one]

/-! ### Grid index `m(s)` and grid floor `a(s)` -/

/-- The harmonic time-grid index `m(s) = sup {k : t_k ≤ s}`, taking value `0` for `s < 0`. -/
noncomputable def timeIndex (s : ℝ) : ℕ :=
  sSup {k : ℕ | timeNode k ≤ s}

/-- Unfolding formula for `timeIndex`. -/
theorem timeIndex_def (s : ℝ) :
    timeIndex s = sSup {k : ℕ | timeNode k ≤ s} :=
  rfl

private lemma bddAbove_timeNode_le (s : ℝ) : BddAbove {k : ℕ | timeNode k ≤ s} := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_timeNode_atTop.eventually_gt_atTop s)
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact (hN k hlt.le).not_ge hk

/-- For negative times, the grid index vanishes. -/
theorem timeIndex_of_neg {s : ℝ} (hs : s < 0) : timeIndex s = 0 := by
  have hempty : {k : ℕ | timeNode k ≤ s} = ∅ := by
    ext k
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (timeNode_nonneg k)
  rw [timeIndex_def, hempty, csSup_empty, Nat.bot_eq_zero]

/-- For `s ≥ 0`, the time node at `timeIndex s` does not exceed `s`. -/
theorem timeNode_timeIndex_le {s : ℝ} (hs : 0 ≤ s) :
    timeNode (timeIndex s) ≤ s := by
  have hne : {k : ℕ | timeNode k ≤ s}.Nonempty := ⟨0, by simpa using hs⟩
  exact Nat.sSup_mem hne (bddAbove_timeNode_le s)

/-- For `s ≥ 0`, `s` is strictly below the next time node `timeNode (timeIndex s + 1)`. -/
theorem lt_timeNode_timeIndex_succ {s : ℝ} (_hs : 0 ≤ s) :
    s < timeNode (timeIndex s + 1) := by
  by_contra hle
  push Not at hle
  have hmem : timeIndex s + 1 ∈ {k : ℕ | timeNode k ≤ s} := hle
  have hle' : timeIndex s + 1 ≤ timeIndex s := le_csSup (bddAbove_timeNode_le s) hmem
  omega

/-- For `s ≥ 0`, `k ≤ timeIndex s` if and only if `timeNode k ≤ s`. -/
theorem le_timeIndex_iff {s : ℝ} (hs : 0 ≤ s) {k : ℕ} :
    k ≤ timeIndex s ↔ timeNode k ≤ s := by
  constructor
  · intro hk
    exact (strictMono_timeNode.monotone hk).trans (timeNode_timeIndex_le hs)
  · intro hle
    exact le_csSup (bddAbove_timeNode_le s) hle

/-- For `s ≥ 0`, `timeIndex s ≤ k` if and only if `s < timeNode (k + 1)`. -/
theorem timeIndex_le_iff {s : ℝ} (hs : 0 ≤ s) {k : ℕ} :
    timeIndex s ≤ k ↔ s < timeNode (k + 1) := by
  constructor
  · intro hk
    exact (lt_timeNode_timeIndex_succ hs).trans_le
      (strictMono_timeNode.monotone (Nat.add_le_add_right hk 1))
  · intro hlt
    by_contra hgt
    push Not at hgt
    have hle : timeNode (k + 1) ≤ s := (le_timeIndex_iff hs).mp hgt
    exact hlt.not_ge hle

/-- On the half-open cell `[t_k, t_{k+1})`, the grid index equals `k`. -/
theorem timeIndex_eq_of_mem_Ico {k : ℕ} {s : ℝ}
    (hlo : timeNode k ≤ s) (hhi : s < timeNode (k + 1)) :
    timeIndex s = k := by
  have hs : 0 ≤ s := (timeNode_nonneg k).trans hlo
  exact le_antisymm ((timeIndex_le_iff hs).mpr hhi) ((le_timeIndex_iff hs).mpr hlo)

/-- The grid index at the `k`-th time node is `k`. -/
@[simp]
theorem timeIndex_timeNode (k : ℕ) : timeIndex (timeNode k) = k :=
  timeIndex_eq_of_mem_Ico le_rfl (strictMono_timeNode (Nat.lt_succ_self k))

/-- The grid index `timeIndex` is monotone on `ℝ`. -/
theorem monotone_timeIndex : Monotone timeIndex := by
  intro s₁ s₂ hle
  by_cases hs₁ : s₁ < 0
  · rw [timeIndex_of_neg hs₁]
    exact Nat.zero_le _
  · push Not at hs₁
    have hs₂ : 0 ≤ s₂ := hs₁.trans hle
    exact (le_timeIndex_iff hs₂).mpr ((timeNode_timeIndex_le hs₁).trans hle)

/-- The grid index `timeIndex` is measurable. -/
theorem measurable_timeIndex : Measurable timeIndex :=
  monotone_timeIndex.measurable

/-- The grid floor `a(s) = t_{m(s)}`. -/
noncomputable def timeFloor (s : ℝ) : ℝ :=
  timeNode (timeIndex s)

/-- Unfolding formula for `timeFloor`. -/
theorem timeFloor_def (s : ℝ) : timeFloor s = timeNode (timeIndex s) :=
  rfl

/-- For `s ≥ 0`, the grid floor satisfies `a(s) ≤ s`. -/
theorem timeFloor_le {s : ℝ} (hs : 0 ≤ s) : timeFloor s ≤ s :=
  timeNode_timeIndex_le hs

/-- The grid floor is everywhere nonnegative. -/
theorem timeFloor_nonneg (s : ℝ) : 0 ≤ timeFloor s :=
  timeNode_nonneg (timeIndex s)

/-- On `[t_k, t_{k+1})`, the grid floor equals `t_k`. -/
theorem timeFloor_eq_of_mem_Ico {k : ℕ} {s : ℝ}
    (hlo : timeNode k ≤ s) (hhi : s < timeNode (k + 1)) :
    timeFloor s = timeNode k := by
  rw [timeFloor_def, timeIndex_eq_of_mem_Ico hlo hhi]

/-- For `s ≥ 0`, the distance `s - a(s)` is bounded by `(m(s) + 2)⁻¹`. -/
theorem sub_timeFloor_le {s : ℝ} (hs : 0 ≤ s) :
    s - timeFloor s ≤ ((timeIndex s + 2 : ℕ) : ℝ)⁻¹ := by
  have hlt := lt_timeNode_timeIndex_succ hs
  rw [timeFloor_def, ← timeNode_sub_timeNode (timeIndex s)]
  linarith

/-- The grid floor `timeFloor` is measurable. -/
theorem measurable_timeFloor : Measurable timeFloor :=
  (measurable_from_nat (f := timeNode)).comp measurable_timeIndex

/-! ### Step weight `ψ_e(s)` and piecewise integration identities -/

/-- The piecewise-constant step weight `ψ_e(s) = m(s) + 2`. -/
noncomputable def stepWeight (s : ℝ) : ℝ :=
  (timeIndex s + 2 : ℝ)

/-- Unfolding formula for `stepWeight`. -/
theorem stepWeight_def (s : ℝ) : stepWeight s = (timeIndex s + 2 : ℝ) :=
  rfl

/-- On `[t_k, t_{k+1})`, the step weight equals `k + 2`. -/
theorem stepWeight_eq_of_mem_Ico {k : ℕ} {s : ℝ}
    (hlo : timeNode k ≤ s) (hhi : s < timeNode (k + 1)) :
    stepWeight s = (k + 2 : ℝ) := by
  rw [stepWeight_def, timeIndex_eq_of_mem_Ico hlo hhi]

/-- The step weight is everywhere strictly positive. -/
theorem stepWeight_pos (s : ℝ) : 0 < stepWeight s := by
  rw [stepWeight_def]
  positivity

/-- The step weight is everywhere nonnegative. -/
theorem stepWeight_nonneg (s : ℝ) : 0 ≤ stepWeight s :=
  (stepWeight_pos s).le

/-- The step weight `stepWeight` is measurable. -/
theorem measurable_stepWeight : Measurable stepWeight :=
  ((measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp measurable_timeIndex).add measurable_const

private lemma ae_mem_Ico_of_uIoc (k : ℕ) :
    ∀ᵐ s ∂volume, s ∈ uIoc (timeNode k) (timeNode (k + 1)) →
      timeNode k ≤ s ∧ s < timeNode (k + 1) := by
  have hle : timeNode k ≤ timeNode (k + 1) := (strictMono_timeNode (Nat.lt_succ_self k)).le
  rw [uIoc_of_le hle]
  have hne : ∀ᵐ s ∂volume, s ≠ timeNode (k + 1) := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ s ≠ timeNode (k + 1)} = {timeNode (k + 1)} := by
      ext s
      simp
    rw [hset]
    exact measure_singleton (timeNode (k + 1))
  filter_upwards [hne] with s hs hmem
  exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩

private lemma intervalIntegral_stepWeight_mul_single (f : ℕ → ℝ) (k : ℕ) :
    ∫ s in timeNode k..timeNode (k + 1), stepWeight s * f (timeIndex s) = f k := by
  have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc (timeNode k) (timeNode (k + 1)) →
      stepWeight s * f (timeIndex s) = ((k + 2 : ℕ) : ℝ) * f k := by
    filter_upwards [ae_mem_Ico_of_uIoc k] with s hs hmem
    obtain ⟨hlo, hhi⟩ := hs hmem
    have hidx : timeIndex s = k := timeIndex_eq_of_mem_Ico hlo hhi
    rw [stepWeight_def, hidx]
    push_cast
    rfl
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
    smul_eq_mul, timeNode_sub_timeNode]
  have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma intervalIntegrable_stepWeight_mul_single (f : ℕ → ℝ) (k : ℕ) :
    IntervalIntegrable (fun s ↦ stepWeight s * f (timeIndex s)) volume
      (timeNode k) (timeNode (k + 1)) := by
  refine (intervalIntegrable_const (c := ((k + 2 : ℕ) : ℝ) * f k)).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_mem_Ico_of_uIoc k] with s hs hmem
  obtain ⟨hlo, hhi⟩ := hs hmem
  have hidx : timeIndex s = k := timeIndex_eq_of_mem_Ico hlo hhi
  rw [stepWeight_def, hidx]
  push_cast
  rfl

/-- Integrating `stepWeight s * f (timeIndex s)` over `[t_l, t_m]` recovers the discrete sum
`∑ k ∈ Finset.Ico l m, f k`. -/
theorem integral_stepWeight_mul_piecewise (f : ℕ → ℝ) {l m : ℕ} (hlm : l ≤ m) :
    ∫ s in timeNode l..timeNode m, stepWeight s * f (timeIndex s) =
      ∑ k ∈ Finset.Ico l m, f k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
  clear hlm
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hsplit : IntervalIntegrable (fun s ↦ stepWeight s * f (timeIndex s)) volume
        (timeNode l) (timeNode (l + d)) := by
      clear ih
      induction d with
      | zero => exact IntervalIntegrable.refl
      | succ d ihd =>
        exact ihd.trans (intervalIntegrable_stepWeight_mul_single f (l + d))
    have hnext := intervalIntegrable_stepWeight_mul_single f (l + d)
    have hadd : l + (d + 1) = (l + d) + 1 := by omega
    rw [hadd, ← intervalIntegral.integral_add_adjacent_intervals hsplit hnext, ih,
      intervalIntegral_stepWeight_mul_single, Finset.sum_Ico_succ_top (Nat.le_add_right l d)]

/-- The integral of `stepWeight` over a single grid cell `[t_k, t_{k+1}]` equals `1`. -/
theorem integral_stepWeight_timeNode_interval (k : ℕ) :
    ∫ s in timeNode k..timeNode (k + 1), stepWeight s = 1 := by
  simpa using integral_stepWeight_mul_piecewise (fun _ ↦ (1 : ℝ)) (Nat.le_succ k)

/-- The integral of `stepWeight` over `[0, t_n]` equals `n`. -/
theorem integral_stepWeight_zero_timeNode (n : ℕ) :
    ∫ s in (0 : ℝ)..timeNode n, stepWeight s = (n : ℝ) := by
  have h := integral_stepWeight_mul_piecewise (fun _ ↦ (1 : ℝ)) (Nat.zero_le n)
  simpa [timeNode_zero] using h

/-- For `n ≥ 1`, the normalized weight `n⁻¹ * stepWeight` integrates to `1` on `[0, t_n]`. -/
theorem inv_mul_integral_stepWeight_zero_timeNode {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..timeNode n, stepWeight s = 1 := by
  rw [integral_stepWeight_zero_timeNode]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_mul_cancel₀ hn0

/-! ### Euler–Mascheroni harmonic bounds (`eq:eulermaschestimate`) -/

private lemma two_mul_lt_log_div_of_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u < Real.log ((1 + u) / (1 - u)) := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t)
        (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2, hu1]
    have hx3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hu1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      simpa [neg_div, one_div] using hsub.log hx2
    have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    field_simp [hx1, hx2, hx3]
    ring
  have hmono : StrictMonoOn (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t)
      (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx0 : 0 < x := hx.1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.2, hu1]
      positivity
  have hlt := hmono (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0
  have hpos1 : (0 : ℝ) < 1 + u := by linarith
  have hpos2 : (0 : ℝ) < 1 - u := by linarith
  rw [Real.log_div hpos1.ne' hpos2.ne']
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hlt
  linarith

private lemma log_div_lt_two_mul_div_of_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t)))
        (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hx2 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2, hu1]
    have hx3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2, hu1]
    have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
      ring
    have hd_frac : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - t ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-2 * x)) / (1 - x ^ 2) ^ 2) x :=
      hd_num.div hd_den hx3
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log hx1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - x)⁻¹) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      simpa [neg_div, one_div] using hsub.log hx2
    convert hd_frac.sub (hd1.sub hd2) using 1
    field_simp [hx1, hx2, hx3]
    ring
  have hmono : StrictMonoOn
      (fun t : ℝ ↦ 2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t))) (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hx0 : 0 < x := hx.1
      have hden : 0 < (1 - x ^ 2) ^ 2 := by
        have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.2, hu1]
        positivity
      positivity
  have hlt := hmono (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0
  have hpos1 : (0 : ℝ) < 1 + u := by linarith
  have hpos2 : (0 : ℝ) < 1 - u := by linarith
  rw [Real.log_div hpos1.ne' hpos2.ne']
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div, add_zero,
    Real.log_one] at hlt
  linarith

private lemma strictAnti_harmonic_sub_log_lower :
    StrictAnti (fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) - (2 * ((k + 2 : ℕ) : ℝ))⁻¹) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  set n : ℕ := k + 1
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hu0 : (0 : ℝ) < (2 * (n : ℝ) + 1)⁻¹ := by positivity
  have hu1 : (2 * (n : ℝ) + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hratio : (1 + (2 * (n : ℝ) + 1)⁻¹) / (1 - (2 * (n : ℝ) + 1)⁻¹) =
      ((n : ℝ) + 1) / (n : ℝ) := by
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (n : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hlog : 2 * (2 * (n : ℝ) + 1)⁻¹ < Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← hratio]
    exact two_mul_lt_log_div_of_mem_Ioo hu0 hu1
  have halg : ((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) + 1))⁻¹ - (2 * ((n : ℝ) + 2))⁻¹ <
      2 * (2 * (n : ℝ) + 1)⁻¹ := by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← sub_pos]
    have heq : 2 * (2 * (n : ℝ) + 1)⁻¹ -
        (((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) + 1))⁻¹ - (2 * ((n : ℝ) + 2))⁻¹) =
        3 / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      field_simp [h1, h2, h3]
      ring
    rw [heq]
    positivity
  have hlog_sub : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) (by positivity)
  have hstep : ((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) + 1))⁻¹ - (2 * ((n : ℝ) + 2))⁻¹ <
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    halg.trans (hlog_sub ▸ hlog)
  change (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - (2 * ((n + 2 : ℕ) : ℝ))⁻¹ <
    (harmonic n : ℝ) - Real.log (n : ℝ) - (2 * ((n + 1 : ℕ) : ℝ))⁻¹
  rw [harmonic_succ]
  push_cast
  linarith

private lemma strictMono_harmonic_sub_log_upper :
    StrictMono (fun k : ℕ ↦
      (harmonic (k + 2) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ))⁻¹) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  set n : ℕ := k + 2
  have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hu0 : (0 : ℝ) < (2 * (n : ℝ) + 1)⁻¹ := by positivity
  have hu1 : (2 * (n : ℝ) + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hratio : (1 + (2 * (n : ℝ) + 1)⁻¹) / (1 - (2 * (n : ℝ) + 1)⁻¹) =
      ((n : ℝ) + 1) / (n : ℝ) := by
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (n : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) <
      2 * (2 * (n : ℝ) + 1)⁻¹ / (1 - ((2 * (n : ℝ) + 1)⁻¹) ^ 2) := by
    rw [← hratio]
    exact log_div_lt_two_mul_div_of_mem_Ioo hu0 hu1
  have halg : 2 * (2 * (n : ℝ) + 1)⁻¹ / (1 - ((2 * (n : ℝ) + 1)⁻¹) ^ 2) <
      ((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) - 1))⁻¹ - (2 * (n : ℝ))⁻¹ := by
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h4 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (1 : ℝ) - ((2 * (n : ℝ) + 1)⁻¹) ^ 2 ≠ 0 := by
      have : ((2 * (n : ℝ) + 1)⁻¹) ^ 2 < 1 := by nlinarith [hu0, hu1]
      linarith
    have hfrac : 2 * (2 * (n : ℝ) + 1)⁻¹ / (1 - ((2 * (n : ℝ) + 1)⁻¹) ^ 2) =
        (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [div_eq_div_iff h5 (by positivity)]
      field_simp [h1, h2, h4]
      ring
    rw [hfrac, ← sub_pos]
    have heq : (((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) - 1))⁻¹ - (2 * (n : ℝ))⁻¹) -
        (2 * (n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 1)) =
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1))⁻¹ := by
      field_simp [h1, h2, h3]
      ring
    rw [heq]
    have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) := by
      have hnm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    positivity
  have hlog_sub : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) (by positivity)
  have hstep : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) <
      ((n : ℝ) + 1)⁻¹ + (2 * ((n : ℝ) - 1))⁻¹ - (2 * (n : ℝ))⁻¹ :=
    (hlog_sub ▸ hlog).trans halg
  have hk1 : ((k + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    change ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1
    push_cast
    ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = (n : ℝ) := rfl
  have hk3 : ((k + 3 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    change ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1
    push_cast
    ring
  have hmain : (harmonic n : ℝ) - Real.log (n : ℝ) - (2 * ((n : ℝ) - 1))⁻¹ <
      (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) - (2 * (n : ℝ))⁻¹ := by
    have hharm_succ : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹ := by
      rw [harmonic_succ]
      push_cast
      ring
    linarith [hstep, hharm_succ]
  change (harmonic (k + 2) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ))⁻¹ <
    (harmonic (k + 3) : ℝ) - Real.log ((k + 3 : ℕ) : ℝ) - (2 * ((k + 2 : ℕ) : ℝ))⁻¹
  rw [hk1, hk2, hk3, show (harmonic (k + 2) : ℝ) = (harmonic n : ℝ) from rfl,
    show (harmonic (k + 3) : ℝ) = (harmonic (n + 1) : ℝ) from rfl]
  exact hmain

/-- The Euler–Mascheroni harmonic bounds (`eq:eulermaschestimate`): for all `n ≥ 2`,
`γ + (2 (n + 1))⁻¹ < H_n - log n < γ + (2 (n - 1))⁻¹`. -/
theorem harmonic_sub_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.eulerMascheroniConstant + (2 * (n + 1 : ℝ))⁻¹ <
        (harmonic n : ℝ) - Real.log (n : ℝ) ∧
      (harmonic n : ℝ) - Real.log (n : ℝ) <
        Real.eulerMascheroniConstant + (2 * (n - 1 : ℝ))⁻¹ := by
  have hinv_zero : ∀ c : ℕ, Tendsto (fun k : ℕ ↦ (2 * ((k + c : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    intro c
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat c)
      |>.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlim_lower : Tendsto (fun k : ℕ ↦
      (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) - (2 * ((k + 2 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub (hinv_zero 2)
  have hlim_upper : Tendsto (fun k : ℕ ↦
      (harmonic (k + 2) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 2)).sub (hinv_zero 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · have hlt : Real.eulerMascheroniConstant <
        (harmonic (k + 2) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) - (2 * ((k + 3 : ℕ) : ℝ))⁻¹ := by
      have hge := strictAnti_harmonic_sub_log_lower.antitone.le_of_tendsto hlim_lower (k + 2)
      have hsucc := strictAnti_harmonic_sub_log_lower (show k + 1 < k + 2 by omega)
      exact lt_of_le_of_lt hge hsucc
    have hcast : ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlt
    linarith
  · have hlt : (harmonic (k + 2) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) - (2 * ((k + 1 : ℕ) : ℝ))⁻¹ <
        Real.eulerMascheroniConstant := by
      have hle := strictMono_harmonic_sub_log_upper.monotone.ge_of_tendsto hlim_upper (k + 1)
      have hsucc := strictMono_harmonic_sub_log_upper (show k < k + 1 by omega)
      exact lt_of_lt_of_le hsucc hle
    have hcast : ((k + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [hcast] at hlt
    linarith

/-! ### Backward-time scaling asymptotics (`lem:mtpsieasymptotics`, `eq:532to0`) -/

/-- For every `t ≥ 0`, the shifted grid index `m(t_n - t)` diverges to `+∞` in `ℕ`. -/
theorem tendsto_timeIndex_sub_atTop_nat {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ timeIndex (timeNode n - t)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_timeNode_atTop.eventually_ge_atTop (timeNode K + t))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : timeNode K ≤ timeNode n - t := by linarith [hN n hn]
  have hs : 0 ≤ timeNode n - t := (timeNode_nonneg K).trans hle
  exact (le_timeIndex_iff hs).mpr hle

/-- For every `t ≥ 0`, the real-valued shifted grid index `m(t_n - t)` diverges to `+∞`. -/
theorem tendsto_timeIndex_sub_atTop {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (timeIndex (timeNode n - t) : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_timeIndex_sub_atTop_nat ht)

private lemma timeNode_lt_and_gt_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant - 1 + Real.log ((n : ℝ) + 1) < timeNode n ∧
      timeNode n < Real.eulerMascheroniConstant - 1 + Real.log ((n : ℝ) + 1) + (2 * (n : ℝ))⁻¹ := by
  have hb := harmonic_sub_log_bounds (show 2 ≤ n + 1 by omega)
  have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast1] at hb
  have h1 : Real.eulerMascheroniConstant + (2 * ((n : ℝ) + 1 + 1))⁻¹ <
      (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) := hb.1
  have h2 : (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1) <
      Real.eulerMascheroniConstant + (2 * (n : ℝ))⁻¹ := by
    have htmp := hb.2
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring] at htmp
    exact htmp
  have hpos : (0 : ℝ) < (2 * ((n : ℝ) + 1 + 1))⁻¹ := by positivity
  rw [timeNode_eq_harmonic_sub_one]
  exact ⟨by linarith, by linarith⟩

private lemma uniform_stepWeight_bound {t : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hnt : timeNode 1 ≤ timeNode n - t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)| ≤
      max (1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹))
        ((((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) + (n : ℝ)⁻¹) := by
  have hs_nonneg : 0 ≤ timeNode n - s := by
    have := timeNode_nonneg 1
    linarith [hs.2]
  have hm_ge_t : timeIndex (timeNode n - t) ≤ timeIndex (timeNode n - s) :=
    monotone_timeIndex (by linarith [hs.2])
  have hm_ge_one : 1 ≤ timeIndex (timeNode n - s) := by
    have h1 : timeNode 1 ≤ timeNode n - s := by linarith [hs.2]
    exact (le_timeIndex_iff hs_nonneg).mpr h1
  set m : ℕ := timeIndex (timeNode n - s)
  obtain ⟨htn_lo, htn_hi⟩ := timeNode_lt_and_gt_of_pos hn1
  obtain ⟨htm_lo, _⟩ := timeNode_lt_and_gt_of_pos hm_ge_one
  obtain ⟨_, htm1_hi_raw⟩ := timeNode_lt_and_gt_of_pos (show 1 ≤ m + 1 by omega)
  have htm1_hi : timeNode (m + 1) <
      Real.eulerMascheroniConstant - 1 + Real.log ((m : ℝ) + 2) + (2 * ((m : ℝ) + 1))⁻¹ := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast] at htm1_hi_raw
    have hcast2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hcast2] at htm1_hi_raw
    exact htm1_hi_raw
  have hlo_cell : timeNode m ≤ timeNode n - s := timeNode_timeIndex_le hs_nonneg
  have hhi_cell : timeNode n - s < timeNode (m + 1) := lt_timeNode_timeIndex_succ hs_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hexp_le_one : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hlower : Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) * Real.exp (-s) ≤
      (n : ℝ)⁻¹ * stepWeight (timeNode n - s) := by
    have hlog_ineq : Real.log ((n : ℝ) + 1) - s - (2 * ((m : ℝ) + 1))⁻¹ <
        Real.log ((m : ℝ) + 2) := by
      linarith
    have hexp_ineq := Real.exp_lt_exp.mpr hlog_ineq
    rw [Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ) + 2),
      sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hexp_ineq
    have hmono_inv : (2 * ((m : ℝ) + 1))⁻¹ ≤
        (2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹ := by
      have hcast : (timeIndex (timeNode n - t) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_t
      have hpos : (0 : ℝ) < 2 * ((timeIndex (timeNode n - t) : ℝ) + 1) := by positivity
      exact inv_anti₀ hpos (by linarith)
    have hexp_mono : Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) ≤
        Real.exp (-(2 * ((m : ℝ) + 1))⁻¹) :=
      Real.exp_le_exp.mpr (by linarith)
    have hstep1 : (n : ℝ) * Real.exp (-s) *
        Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) ≤
        ((n : ℝ) + 1) * Real.exp (-s) * Real.exp (-(2 * ((m : ℝ) + 1))⁻¹) := by
      have h1 : (n : ℝ) * Real.exp (-s) ≤ ((n : ℝ) + 1) * Real.exp (-s) := by nlinarith
      have h2 : 0 ≤ ((n : ℝ) + 1) * Real.exp (-s) := by positivity
      calc (n : ℝ) * Real.exp (-s) *
              Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)
          ≤ ((n : ℝ) + 1) * Real.exp (-s) *
              Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ ((n : ℝ) + 1) * Real.exp (-s) * Real.exp (-(2 * ((m : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_mono h2
    have hstep2 : (n : ℝ) * (Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) *
        Real.exp (-s)) ≤ (m : ℝ) + 2 := by
      linarith [hstep1, hexp_ineq]
    rw [stepWeight_def]
    have hdiv := mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hdiv
  have hupper : (n : ℝ)⁻¹ * stepWeight (timeNode n - s) ≤
      ((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) * Real.exp (-s) + (n : ℝ)⁻¹ := by
    have hlog_ineq : Real.log ((m : ℝ) + 1) <
        Real.log ((n : ℝ) + 1) + (2 * (n : ℝ))⁻¹ + (-s) := by
      linarith
    have hexp_ineq := Real.exp_lt_exp.mpr hlog_ineq
    rw [Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hexp_ineq
    have hstep : (m : ℝ) + 2 ≤
        ((n : ℝ) + 1) * Real.exp ((2 * (n : ℝ))⁻¹) * Real.exp (-s) + 1 := by
      linarith
    rw [stepWeight_def]
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hn_pos.le)
    calc (n : ℝ)⁻¹ * ((m : ℝ) + 2)
        ≤ (n : ℝ)⁻¹ * (((n : ℝ) + 1) * Real.exp ((2 * (n : ℝ))⁻¹) * Real.exp (-s) + 1) := hdiv
      _ = ((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) * Real.exp (-s) + (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne']
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ 1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) := by
      have : Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : (0 : ℝ) ≤ (2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹ := by positivity
          linarith)
      linarith
    have h2 : (1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)) * Real.exp (-s) ≤
        1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹) := by
      nlinarith
    have h3 : -(1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)) ≤
        (n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s) := by
      linarith
    linarith [le_max_left (1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹))
      ((((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) + (n : ℝ)⁻¹)]
  · have h1 : 0 ≤ ((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1 := by
      have hge1 : 1 ≤ ((n : ℝ) + 1) / (n : ℝ) := by
        rw [one_le_div hn_pos]
        linarith
      have hge2 : 1 ≤ Real.exp ((2 * (n : ℝ))⁻¹) :=
        Real.one_le_exp (by positivity)
      nlinarith
    have h2 : (((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) * Real.exp (-s) ≤
        ((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1 := by
      nlinarith
    have h3 : (n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s) ≤
        (((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) + (n : ℝ)⁻¹ := by
      linarith
    exact h3.trans (le_max_right _ _)

private lemma tendsto_uniform_stepWeight_error {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
      max (1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹))
        ((((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) + (n : ℝ)⁻¹))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦
      1 - Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((timeIndex (timeNode n - t) : ℝ) + 1)) atTop atTop :=
      ((tendsto_timeIndex_sub_atTop ht).atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)
    have hinv : Tendsto (fun n : ℕ ↦ -(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hden).neg
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (-(2 * ((timeIndex (timeNode n - t) : ℝ) + 1))⁻¹)) atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp hinv
      simpa [Function.comp_def] using hcomp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have h2 : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) / (n : ℝ) * Real.exp ((2 * (n : ℝ))⁻¹) - 1) + (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hcongr : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hadd : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_n
      exact hadd.congr' hcongr.symm
    have hinv_2n : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((2 * (n : ℝ))⁻¹)) atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp hinv_2n
      simpa [Function.comp_def] using hcomp
    simpa using (((hratio.mul hexp).sub (tendsto_const_nhds (x := (1 : ℝ)))).add hinv_n)
  simpa using h1.max h2

/-- Uniform convergence of the scaled step weight (`lem:mtpsieasymptotics`, `eq:532to0`): for every
`t ≥ 0`, `sup_{s ∈ [0, t]} |n⁻¹ * ψ_e(t_n - s) - exp (-s)| → 0` as `n → ∞`. -/
theorem tendsto_sup_abs_inv_mul_stepWeight_sub {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
      sSup ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) '' Icc 0 t))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_uniform_stepWeight_error ht).eventually (gt_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (tendsto_timeNode_atTop.eventually_ge_atTop (timeNode 1 + t))
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnt_n : timeNode 1 ≤ timeNode n - t := by
    linarith [hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))]
  have hδ : _ < ε := hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hne : ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) ''
      Icc 0 t).Nonempty := ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove
      ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) '' Icc 0 t) :=
    ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact uniform_stepWeight_bound hn1 hnt_n hs⟩
  have hnonneg : 0 ≤ sSup
      ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) '' Icc 0 t) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
  have hle : sSup
      ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) '' Icc 0 t) ≤ _ :=
    csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact uniform_stepWeight_bound hn1 hnt_n hs)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt hδ

/-- Pointwise uniform error bound for the scaled step weight (`lem:mtpsieasymptotics`): for every
`t ≥ 0` and `ε > 0`, eventually `|n⁻¹ * ψ_e(t_n - s) - exp (-s)| < ε` for all `s ∈ [0, t]`. -/
theorem eventually_forall_abs_inv_mul_stepWeight_sub_lt {t : ℝ} (ht : 0 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 t,
      |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)| < ε := by
  have hsup := (tendsto_sup_abs_inv_mul_stepWeight_sub ht).eventually (gt_mem_nhds hε)
  have herr := (tendsto_uniform_stepWeight_error ht).eventually (gt_mem_nhds hε)
  have hnt : ∀ᶠ n : ℕ in atTop, timeNode 1 ≤ timeNode n - t := by
    filter_upwards [tendsto_timeNode_atTop.eventually_ge_atTop (timeNode 1 + t)] with n hn
    linarith
  filter_upwards [eventually_ge_atTop 1, hnt, herr, hsup] with n hn1 hnt_n herr_n hsup_n s hs
  have hbdd : BddAbove
      ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) '' Icc 0 t) :=
    ⟨ε, by rintro _ ⟨s', hs', rfl⟩; exact (uniform_stepWeight_bound hn1 hnt_n hs').trans herr_n.le⟩
  exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans_lt hsup_n

/-- Shifted uniform error bound for the scaled step weight on `[0, T]`: for every `T ≥ 0` and
`ε > 0`, eventually `|n⁻¹ * ψ_e(t_n - T + s) - exp (-(T - s))| < ε` for all `s ∈ [0, T]`. -/
theorem eventually_forall_abs_inv_mul_stepWeight_shift_lt {T : ℝ} (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 T,
      |(n : ℝ)⁻¹ * stepWeight (timeNode n - T + s) - Real.exp (-(T - s))| < ε := by
  filter_upwards [eventually_forall_abs_inv_mul_stepWeight_sub_lt hT hε] with n hn s hs
  have hmem : T - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrew : timeNode n - T + s = timeNode n - (T - s) := by ring
  rw [hrew]
  exact hn (T - s) hmem

/-- Pointwise asymptotic scaling of the grid index (`lem:mtpsieasymptotics`): for every `t ≥ 0`,
`n⁻¹ * m(t_n - t) → exp (-t)` as `n → ∞`. -/
theorem tendsto_inv_mul_timeIndex_sub {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (timeIndex (timeNode n - t) : ℝ))
      atTop (𝓝 (Real.exp (-t))) := by
  have hpsi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - t))
      atTop (𝓝 (Real.exp (-t))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_forall_abs_inv_mul_stepWeight_sub_lt ht hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact hN n hn t ⟨ht, le_rfl⟩
  have hshift : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - t) - 2 * (n : ℝ)⁻¹)
      atTop (𝓝 (Real.exp (-t))) := by
    simpa using hpsi.sub hshift
  refine hdiff.congr fun n ↦ ?_
  rw [stepWeight_def]
  ring

end Papers.arxiv_2205_09291
