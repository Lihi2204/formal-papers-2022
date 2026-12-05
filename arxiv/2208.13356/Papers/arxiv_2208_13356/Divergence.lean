module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Bounds on Irrationality
   Measures and the Flint-Hills Series", arXiv:2208.13356 (v1),
   https://arxiv.org/abs/2208.13356. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ContinuedFractionLimit
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2208_13356.Defs

import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Divergence at the Critical Irrationality Exponent

This module formalizes Section 3 (`\label{thm:canDiv}` and Conjecture 3.2) of Alex Meiburg,
*Bounds on Irrationality Measures and the Flint-Hills Series* (`arXiv:2208.13356`), proved under
standard Lean axioms:

1. **Lower-bound boundary (`u < v`)**: Because every irrational real number satisfies
   `2 ≤ irrationalityMeasure α`, no irrational period `α` can realize
   `irrationalityMeasure α = ENNReal.ofReal (1 + u / v)` when `0 < u < v`
   (`not_exists_irrational_irrationalityMeasure_eq_of_lt`, instantiated at `(u, v) = (1, 2)` in
   `not_exists_irrational_irrationalityMeasure_one_two`), refuting the literal universal statement
   of Theorem 3.1 (`not_forall_exists_irrational_irrationalityMeasure_eq`).
2. **Recursive continued-fraction period (`divergentPartialQuotients`, `divergentPeriod`)**: For
   `0 < v` and `v ≤ u`, we construct an infinite regular continued fraction `[0; a 0, a 1, …]`
   with `a 0 = 1` and `a (m + 1) = max 1 ⌈(m + 2) * q_{m+1} ^ (u / v - 1)⌉`, whose reciprocal
   `divergentPeriod u v` is positive, irrational, and satisfies
   `irrationalityMeasure (divergentPeriod u v) = ENNReal.ofReal (1 + u / v)`.
3. **Divergence at the critical exponent (`exists_irrational_irrationalityMeasure_eq_divergent`)**:
   For every sine-like function `P` with period `divergentPeriod u v`, the generalized
   Flint–Hills terms exceed any bound `M : ℝ` along infinitely many continuant denominators
   (`frequently_gt_flintHillsTerm_divergentPeriod`), so the sequence of terms has no finite limit,
   the series is not summable, and the partial sums have no finite limit (witnessed unconditionally
   at `(u, v) = (3, 2)` by `divergentPeriod_three_two_witness`).
4. **Conjecture on convergence at the critical exponent
   (`ConvergenceAtCriticalExponentConjecture`)**: Formal statement of the complementary conjecture
   that for every `0 < v` with `1 < u / v`, some irrational period `α` with
   `irrationalityMeasure α = ENNReal.ofReal (1 + u / v)` makes the generalized Flint–Hills series
   summable for every `α`-periodic sine-like function `P`, together with its equivalence to
   partial-sum convergence and vanishing of terms
   (`convergenceAtCriticalExponentConjecture_iff_tendsto`).

## Main declarations

- `Papers.arxiv_2208_13356.not_exists_irrational_irrationalityMeasure_eq_of_lt`
- `Papers.arxiv_2208_13356.not_exists_irrational_irrationalityMeasure_one_two`
- `Papers.arxiv_2208_13356.not_forall_exists_irrational_irrationalityMeasure_eq`
- `Papers.arxiv_2208_13356.divergentPartialQuotients`
- `Papers.arxiv_2208_13356.divergentPeriod`
- `Papers.arxiv_2208_13356.divergentPartialQuotients_pos`
- `Papers.arxiv_2208_13356.divergentPeriod_pos`
- `Papers.arxiv_2208_13356.divergentPeriod_irrational`
- `Papers.arxiv_2208_13356.irrationalityMeasure_divergentPeriod`
- `Papers.arxiv_2208_13356.frequently_gt_flintHillsTerm_divergentPeriod`
- `Papers.arxiv_2208_13356.frequently_one_lt_flintHillsTerm_divergentPeriod`
- `Papers.arxiv_2208_13356.not_exists_tendsto_flintHillsTerm_divergentPeriod`
- `Papers.arxiv_2208_13356.not_tendsto_flintHillsTerm_divergentPeriod`
- `Papers.arxiv_2208_13356.not_summable_flintHillsTerm_divergentPeriod`
- `Papers.arxiv_2208_13356.not_exists_tendsto_flintHillsPartialSum_divergentPeriod`
- `Papers.arxiv_2208_13356.exists_irrational_irrationalityMeasure_eq_divergent`
- `Papers.arxiv_2208_13356.exists_isSineLike_divergentPeriod`
- `Papers.arxiv_2208_13356.divergentPeriod_three_two_witness`
- `Papers.arxiv_2208_13356.ConvergenceAtCriticalExponentConjecture`
- `Papers.arxiv_2208_13356.convergenceAtCriticalExponentConjecture_iff_tendsto`

## Formalization notes

- Theorem 3.1 states the existence of an irrational `α` with
  `μ(α) = 1 + u / v` for all `u, v > 0`. When `0 < u < v`, `1 + u / v < 2`, contradicting
  Dirichlet's theorem `μ(α) ≥ 2` for every irrational `α` (witnessed at `(u, v) = (1, 2)` by
  `not_exists_irrational_irrationalityMeasure_one_two` and refuted as a universal statement by
  `not_forall_exists_irrational_irrationalityMeasure_eq`). The repaired theorem requires `v ≤ u`
  (equivalently `1 + u / v ≥ 2`).
-/

public section

namespace Papers.arxiv_2208_13356

open Filter Set
open scoped ENNReal Topology

/-! ### Boundary counterexample for `0 < u < v` -/

/-- When `0 < u` and `u < v`, we have `1 + u / v < 2`, so no irrational real number `α` can have
irrationality measure equal to `ENNReal.ofReal (1 + u / v)`. -/
theorem not_exists_irrational_irrationalityMeasure_eq_of_lt {u v : ℝ}
    (hu : 0 < u) (huv : u < v) :
    ¬∃ α : ℝ, Irrational α ∧ irrationalityMeasure α = ENNReal.ofReal (1 + u / v) := by
  rintro ⟨α, hα, hμ⟩
  have hv : 0 < v := hu.trans huv
  have hnonneg : 0 ≤ 1 + u / v := by positivity
  have htwo : (2 : ℝ≥0∞) ≤ irrationalityMeasure α := two_le_irrationalityMeasure hα
  rw [hμ] at htwo
  have htwo_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [htwo_eq, ENNReal.ofReal_le_ofReal_iff hnonneg] at htwo
  have hdiv : 1 ≤ u / v := by linarith
  exact huv.not_ge ((one_le_div hv).mp hdiv)

/-- Concrete witness at `(u, v) = (1, 2)` (`1 + u / v = 3 / 2 < 2`): no irrational `α` has
irrationality measure `ENNReal.ofReal (1 + 1 / 2)`. -/
theorem not_exists_irrational_irrationalityMeasure_one_two :
    ¬∃ α : ℝ, Irrational α ∧
      irrationalityMeasure α = ENNReal.ofReal (1 + (1 : ℝ) / 2) :=
  not_exists_irrational_irrationalityMeasure_eq_of_lt zero_lt_one one_lt_two

/-- Disproof of the literal universal statement of Theorem 3.1 (`\label{thm:canDiv}` of
`arXiv:2208.13356`): instantiating at `(u, v) = (1, 2)` contradicts
`not_exists_irrational_irrationalityMeasure_one_two`. -/
theorem not_forall_exists_irrational_irrationalityMeasure_eq :
    ¬∀ u v : ℝ, 0 < u → 0 < v →
      ∃ α : ℝ, Irrational α ∧ irrationalityMeasure α = ENNReal.ofReal (1 + u / v) :=
  fun h ↦ not_exists_irrational_irrationalityMeasure_one_two (h 1 2 zero_lt_one zero_lt_two)

/-- Disproof of the literal full statement of Theorem 3.1 (`\label{thm:canDiv}` of
`arXiv:2208.13356`) including all periodicity and divergence conclusions. -/
theorem not_theorem_canDiv_literal :
    ¬∀ u v : ℝ, 0 < u → 0 < v →
      ∃ α : ℝ, 0 < α ∧ Irrational α ∧
        irrationalityMeasure α = ENNReal.ofReal (1 + u / v) ∧
        ∀ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P α B₁ B₂ →
          (¬∃ L : ℝ, Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 L)) ∧
          ¬Summable (flintHillsTerm P u v) ∧
          ¬∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) :=
  fun h ↦ not_forall_exists_irrational_irrationalityMeasure_eq fun u v hu hv ↦
    let ⟨α, _, hα, hμ, _⟩ := h u v hu hv
    ⟨α, hα, hμ⟩

/-! ### Recursive construction of the continued-fraction period -/

/-- One-step recursion body defining the partial quotients `a n` from `a 0, …, a (n - 1)` via
the continuant denominator `q_n = Real.contDen a n`. -/
private noncomputable def divergentPartialQuotientsStep (u v : ℝ) (n : ℕ)
    (ih : ∀ k < n, ℕ) : ℕ :=
  match n with
  | 0 => 1
  | m + 1 =>
    let prefixSeq : ℕ → ℕ := fun k ↦ if h : k < m + 1 then ih k h else 1
    let q : ℕ := Real.contDen prefixSeq (m + 1)
    max 1 (Nat.ceil (((m + 1 : ℕ) + 1 : ℝ) * (q : ℝ) ^ (u / v - 1)))

/-- The partial quotient sequence `a : ℕ → ℕ` of `[0; a 0, a 1, …]` constructed recursively by
`a 0 = 1` and `a n = max 1 ⌈(n + 1) * q_n ^ (u / v - 1)⌉` for `n ≥ 1`, where
`q_n = Real.contDen a n`. -/
noncomputable def divergentPartialQuotients (u v : ℝ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf (divergentPartialQuotientsStep u v)

/-- Base value `divergentPartialQuotients u v 0 = 1`. -/
@[simp]
theorem divergentPartialQuotients_zero (u v : ℝ) :
    divergentPartialQuotients u v 0 = 1 := by
  rw [divergentPartialQuotients, WellFounded.fix_eq]
  rfl

/-- Recursive step equation for `divergentPartialQuotients u v (m + 1)` in terms of
`Real.contDen (divergentPartialQuotients u v) (m + 1)`. -/
theorem divergentPartialQuotients_succ (u v : ℝ) (m : ℕ) :
    divergentPartialQuotients u v (m + 1) =
      max 1 (Nat.ceil (((m + 1 : ℕ) + 1 : ℝ) *
        (Real.contDen (divergentPartialQuotients u v) (m + 1) : ℝ) ^ (u / v - 1))) := by
  conv_lhs => rw [divergentPartialQuotients, WellFounded.fix_eq]
  dsimp only [divergentPartialQuotientsStep]
  congr 5
  exact Real.contDen_congr fun k hk ↦ by split_ifs; rfl

/-- Every partial quotient in `divergentPartialQuotients u v` is at least `1`. -/
theorem divergentPartialQuotients_pos (u v : ℝ) (k : ℕ) :
    1 ≤ divergentPartialQuotients u v k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [divergentPartialQuotients_succ]
    exact le_max_left _ _

/-- The period `α = [0; a 0, a 1, …]⁻¹` constructed from `divergentPartialQuotients u v`. -/
noncomputable def divergentPeriod (u v : ℝ) : ℝ :=
  (Real.ofContFract 0 (divergentPartialQuotients u v))⁻¹

/-- Definitional unfolding of `divergentPeriod`. -/
theorem divergentPeriod_def (u v : ℝ) :
    divergentPeriod u v = (Real.ofContFract 0 (divergentPartialQuotients u v))⁻¹ := by
  simp [divergentPeriod]

/-- The constructed period `divergentPeriod u v` is strictly positive. -/
theorem divergentPeriod_pos (u v : ℝ) : 0 < divergentPeriod u v := by
  rw [divergentPeriod_def, inv_pos]
  have hmem := (Real.ofContFract_mem_Ioo 0 (divergentPartialQuotients_pos u v)).1
  simpa using hmem

/-- The constructed period `divergentPeriod u v` is irrational. -/
theorem divergentPeriod_irrational (u v : ℝ) : Irrational (divergentPeriod u v) := by
  rw [divergentPeriod_def]
  exact (Real.irrational_ofContFract 0 (divergentPartialQuotients_pos u v)).inv

/-! ### Irrationality measure of `divergentPeriod u v` -/

/-- Auxiliary ratio bound `(Real.log 2 + Real.log (k + 1)) / Real.log q_k → 0` for any sequence
`a` with `∀ j, 1 ≤ a j`. -/
private lemma tendsto_log_two_add_log_succ_div_log_contDen {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ a j) :
    Tendsto
      (fun k : ℕ ↦ (Real.log 2 + Real.log ((k : ℝ) + 1)) / Real.log (Real.contDen a k))
      atTop (𝓝 0) := by
  have hsqrt_div : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      have hsub : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) + 1) / (k : ℝ) ^ 2 = (k : ℝ)⁻¹ + ((k : ℝ) ^ 2)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [tendsto_congr' hsub, ← add_zero (0 : ℝ)]
      refine Tendsto.add ?_ ?_
      · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      · exact tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 1) / (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ) ^ 2)
          atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using h0
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hk_pos.le]
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsqrt_div.const_mul 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
      exact div_nonneg hlog_nn hk_pos.le
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hlog_le : Real.log ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
        have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
        calc Real.log ((k : ℝ) + 1)
            = Real.log (Real.sqrt ((k : ℝ) + 1) ^ 2) := by rw [hsq]
          _ = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
              rw [Real.log_pow]; norm_num
          _ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - 1) := by
              gcongr
              exact Real.log_le_sub_one_of_pos hs_pos
          _ ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by linarith
      calc Real.log ((k : ℝ) + 1) / (k : ℝ)
          ≤ (2 * Real.sqrt ((k : ℝ) + 1)) / (k : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hk_pos.le
        _ = 2 * (Real.sqrt ((k : ℝ) + 1) / (k : ℝ)) := by ring
  have hnum :
      Tendsto (fun k : ℕ ↦ (Real.log 2 + Real.log ((k : ℝ) + 1)) / (k : ℝ)) atTop (𝓝 0) := by
    have hsplit : (fun k : ℕ ↦ (Real.log 2 + Real.log ((k : ℝ) + 1)) / (k : ℝ)) =
        fun k : ℕ ↦ Real.log 2 * (k : ℝ)⁻¹ + Real.log ((k : ℝ) + 1) / (k : ℝ) := by
      ext k; ring
    rw [hsplit, ← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ hlog_div
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2)
  have hc : 0 < Real.log 2 / 3 := by positivity [Real.log_pos one_lt_two]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hnum.const_mul (3 / Real.log 2)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hq2 : (2 : ℝ) ≤ (Real.contDen a k : ℝ) := by
      have hpow : 2 ^ 1 ≤ Real.contDen a k :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k / 2)).trans
          (Real.two_pow_div_two_le_contDen ha k)
      exact_mod_cast hpow
    have hlogq : 0 < Real.log (Real.contDen a k) := Real.log_pos (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlogk : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact div_nonneg (add_nonneg hlog2 hlogk) hlogq.le
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow_le : (2 : ℝ) ^ (k / 2) ≤ (Real.contDen a k : ℝ) := by
      exact_mod_cast Real.two_pow_div_two_le_contDen ha k
    have hlog_pow : ((k / 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.contDen a k) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hk_le_half : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 3 * (k / 2))
    have hden_lb : (Real.log 2 / 3) * (k : ℝ) ≤ Real.log (Real.contDen a k) := by
      calc (Real.log 2 / 3) * (k : ℝ)
          ≤ (Real.log 2 / 3) * (3 * ((k / 2 : ℕ) : ℝ)) := by gcongr
        _ = ((k / 2 : ℕ) : ℝ) * Real.log 2 := by ring
        _ ≤ Real.log (Real.contDen a k) := hlog_pow
    have hden_pos : 0 < (Real.log 2 / 3) * (k : ℝ) := mul_pos hc hk_pos
    have hnum_nn : 0 ≤ Real.log 2 + Real.log ((k : ℝ) + 1) :=
      add_nonneg hlog2_pos.le (Real.log_nonneg (by linarith))
    calc (Real.log 2 + Real.log ((k : ℝ) + 1)) / Real.log (Real.contDen a k)
        ≤ (Real.log 2 + Real.log ((k : ℝ) + 1)) / ((Real.log 2 / 3) * (k : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_lb
      _ = (3 / Real.log 2) * ((Real.log 2 + Real.log ((k : ℝ) + 1)) / (k : ℝ)) := by
          field_simp

/-- The irrationality measure of `divergentPeriod u v` equals `ENNReal.ofReal (1 + u / v)`
whenever `0 < v` and `v ≤ u`. -/
theorem irrationalityMeasure_divergentPeriod {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    irrationalityMeasure (divergentPeriod u v) = ENNReal.ofReal (1 + u / v) := by
  set a := divergentPartialQuotients u v
  have ha : ∀ k : ℕ, 1 ≤ a k := divergentPartialQuotients_pos u v
  set γ : ℝ := u / v - 1
  have hγ : 0 ≤ γ := sub_nonneg.mpr ((one_le_div hv).mpr hvu)
  let r : ℕ → ℝ := fun k ↦ Real.log (a k) / Real.log (Real.contDen a k)
  let err : ℕ → ℝ := fun k ↦
    (Real.log 2 + Real.log ((k : ℝ) + 1)) / Real.log (Real.contDen a k)
  have herr_tendsto : Tendsto err atTop (𝓝 0) :=
    tendsto_log_two_add_log_succ_div_log_contDen ha
  have hr_tendsto : Tendsto r atTop (𝓝 γ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add herr_tendsto) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hq2 : (2 : ℝ) ≤ (Real.contDen a (m + 1) : ℝ) := by
        have hpow : 2 ^ 1 ≤ Real.contDen a (m + 1) :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ (m + 1) / 2)).trans
            (Real.two_pow_div_two_le_contDen ha (m + 1))
        exact_mod_cast hpow
      have hq_pos : (0 : ℝ) < (Real.contDen a (m + 1) : ℝ) := by linarith
      have hlogq : 0 < Real.log (Real.contDen a (m + 1)) := Real.log_pos (by linarith)
      have hqγ : (1 : ℝ) ≤ (Real.contDen a (m + 1) : ℝ) ^ γ := Real.one_le_rpow (by linarith) hγ
      set x : ℝ := (((m + 1 : ℕ) + 1 : ℝ)) * (Real.contDen a (m + 1) : ℝ) ^ γ
      have hx1 : 1 < x := by
        have hm1 : (1 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        nlinarith
      have hxa : x ≤ (a (m + 1) : ℝ) := by
        have ha_eq : a (m + 1) = max 1 (Nat.ceil x) := divergentPartialQuotients_succ u v m
        calc x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
          _ ≤ (max 1 (Nat.ceil x) : ℕ) := by exact_mod_cast le_max_right 1 (Nat.ceil x)
          _ = (a (m + 1) : ℝ) := by rw [ha_eq]
      have hlogx : Real.log x =
          Real.log (((m + 1 : ℕ) + 1 : ℝ)) + γ * Real.log (Real.contDen a (m + 1)) := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
        rw [Real.log_mul hm_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
          Real.log_rpow hq_pos]
      have hlog_le : γ * Real.log (Real.contDen a (m + 1)) ≤ Real.log (a (m + 1)) := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        have hlogm : 0 ≤ Real.log (((m + 1 : ℕ) + 1 : ℝ)) := Real.log_nonneg hm1
        linarith [Real.log_le_log (zero_lt_one.trans hx1) hxa]
      dsimp only [r]
      exact (le_div_iff₀ hlogq).mpr hlog_le
    · filter_upwards [eventually_ge_atTop 2] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      have hq2 : (2 : ℝ) ≤ (Real.contDen a (m + 1) : ℝ) := by
        have hpow : 2 ^ 1 ≤ Real.contDen a (m + 1) :=
          (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ (m + 1) / 2)).trans
            (Real.two_pow_div_two_le_contDen ha (m + 1))
        exact_mod_cast hpow
      have hq_pos : (0 : ℝ) < (Real.contDen a (m + 1) : ℝ) := by linarith
      have hlogq : 0 < Real.log (Real.contDen a (m + 1)) := Real.log_pos (by linarith)
      have hqγ : (1 : ℝ) ≤ (Real.contDen a (m + 1) : ℝ) ^ γ := Real.one_le_rpow (by linarith) hγ
      set x : ℝ := (((m + 1 : ℕ) + 1 : ℝ)) * (Real.contDen a (m + 1) : ℝ) ^ γ
      have hx1 : 1 < x := by
        have hm1 : (1 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
        nlinarith
      have ha_le : (a (m + 1) : ℝ) ≤ 2 * x := by
        have ha_eq : a (m + 1) = max 1 (Nat.ceil x) := divergentPartialQuotients_succ u v m
        have hceil1 : 1 ≤ Nat.ceil x :=
          Nat.succ_le_of_lt (Nat.ceil_pos.mpr (zero_lt_one.trans hx1))
        rw [ha_eq, max_eq_right hceil1]
        have hlt := Nat.ceil_lt_add_one (zero_lt_one.trans hx1).le
        linarith
      have ha_pos : (0 : ℝ) < (a (m + 1) : ℝ) := Nat.cast_pos.mpr (ha (m + 1))
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
      have hlog_ub : Real.log (a (m + 1)) ≤
          Real.log 2 + Real.log (((m + 1 : ℕ) + 1 : ℝ)) +
            γ * Real.log (Real.contDen a (m + 1)) := by
        calc Real.log (a (m + 1))
            ≤ Real.log (2 * x) := Real.log_le_log ha_pos ha_le
          _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (zero_lt_one.trans hx1).ne'
          _ = Real.log 2 + Real.log (((m + 1 : ℕ) + 1 : ℝ)) +
                γ * Real.log (Real.contDen a (m + 1)) := by
              rw [Real.log_mul hm_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
                Real.log_rpow hq_pos, add_assoc]
      dsimp only [r, err]
      rw [div_le_iff₀ hlogq]
      have hmul_rhs :
          (γ + (Real.log 2 + Real.log ((↑(m + 1) : ℝ) + 1)) / Real.log (Real.contDen a (m + 1))) *
            Real.log (Real.contDen a (m + 1)) =
            Real.log 2 + Real.log (((m + 1 : ℕ) + 1 : ℝ)) +
              γ * Real.log (Real.contDen a (m + 1)) := by
        have hcast : ((↑(m + 1) : ℝ) + 1) = (((m + 1 : ℕ) + 1 : ℝ)) := by push_cast; ring
        rw [hcast, add_mul, div_mul_cancel₀ _ hlogq.ne']
        ring
      linarith
  have henn :
      limsup (fun k : ℕ ↦ ENNReal.ofReal (r k)) atTop = ENNReal.ofReal γ :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).limsup_eq
  rw [divergentPeriod_def, irrationalityMeasure_inv, irrationalityMeasure_def,
    Real.irrationalityExponent_ofContFract 0 ha, henn]
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [htwo, ← ENNReal.ofReal_add (by norm_num) hγ]
  congr 1
  dsimp only [γ]
  ring

/-! ### Divergence of generalized Flint–Hills series at the critical exponent -/

/-- For every sine-like function `P` with period `divergentPeriod u v` (`0 < v`) and every real
bound `M : ℝ`, infinitely many continuant denominators `q_k` satisfy
`M < flintHillsTerm P u v q_k`. -/
theorem frequently_gt_flintHillsTerm_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) (M : ℝ) :
    ∃ᶠ k in Filter.atTop,
      M < flintHillsTerm P u v (Real.contDen (divergentPartialQuotients u v) k) := by
  set a := divergentPartialQuotients u v
  have ha : ∀ k : ℕ, 1 ≤ a k := divergentPartialQuotients_pos u v
  set α : ℝ := divergentPeriod u v
  set β : ℝ := Real.ofContFract 0 a
  have hα_pos : 0 < α := divergentPeriod_pos u v
  have hα_irr : Irrational α := divergentPeriod_irrational u v
  have hβ_eq : 1 / α = β := by
    rw [one_div, show α = β⁻¹ from divergentPeriod_def u v, inv_inv]
  obtain ⟨_, _, _, hper, hsand⟩ := isSineLike_iff.mp hP
  set C : ℝ := max 1 M
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 M)
  have hev_bound : ∀ᶠ k : ℕ in atTop, α * B₂ * C ^ (1 / v) < (k : ℝ) + 1 := by
    have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact ht.eventually_gt_atTop (α * B₂ * C ^ (1 / v))
  refine ((eventually_ge_atTop 2).and hev_bound).frequently.mono fun k hk ↦ ?_
  obtain ⟨hk2, hk_gt⟩ := hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  set q : ℕ := Real.contDen a (m + 1)
  set p : ℤ := Real.contNum 0 a (m + 1)
  have hq_pos_nat : 0 < q := Real.contDen_pos ha (m + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hq_ge_two : (2 : ℝ) ≤ (q : ℝ) := by
    have hle : m + 1 ≤ q := Real.le_contDen ha (m + 1)
    exact_mod_cast (by omega : 2 ≤ q)
  have ha_pos : (0 : ℝ) < (a (m + 1) : ℝ) := Nat.cast_pos.mpr (ha (m + 1))
  have hconv_err : |1 / α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((a (m + 1) : ℝ) * (q : ℝ) ^ 2) := by
    have hconv_cast : (β.convergent (m + 1) : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [Rat.cast_def, Real.num_convergent_ofContFract 0 ha (m + 1),
        Real.den_convergent_ofContFract 0 ha (m + 1)]
    have herr := Real.abs_sub_convergent_le β (m + 1)
    rw [hconv_cast, Real.den_convergent_ofContFract 0 ha (m + 1),
      Real.den_convergent_ofContFract 0 ha (m + 2)] at herr
    have hden_mul : (a (m + 1) : ℝ) * (q : ℝ) ≤ (Real.contDen a (m + 2) : ℝ) := by
      exact_mod_cast Real.mul_contDen_le_contDen_succ a (m + 1)
    rw [hβ_eq]
    refine herr.trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (a (m + 1) : ℝ) * (q : ℝ) ^ 2
        = (q : ℝ) * ((a (m + 1) : ℝ) * (q : ℝ)) := by ring
      _ ≤ (q : ℝ) * (Real.contDen a (m + 2) : ℝ) := by gcongr
  have hdist_le : |(q : ℝ) - α * (p : ℝ)| ≤ α / ((a (m + 1) : ℝ) * (q : ℝ)) := by
    have hrel : (q : ℝ) - α * (p : ℝ) = α * (q : ℝ) * (1 / α - (p : ℝ) / (q : ℝ)) := by
      field_simp
    rw [hrel, abs_mul, abs_of_pos (mul_pos hα_pos hq_pos)]
    calc α * (q : ℝ) * |1 / α - (p : ℝ) / (q : ℝ)|
        ≤ α * (q : ℝ) * (1 / ((a (m + 1) : ℝ) * (q : ℝ) ^ 2)) := by gcongr
      _ = α / ((a (m + 1) : ℝ) * (q : ℝ)) := by field_simp
  have hdist_half : |(q : ℝ) - α * (p : ℝ)| ≤ α / 2 := by
    refine hdist_le.trans ?_
    refine div_le_div_of_nonneg_left hα_pos.le zero_lt_two ?_
    have ha1 : (1 : ℝ) ≤ (a (m + 1) : ℝ) := by exact_mod_cast ha (m + 1)
    nlinarith
  have hP_shift : P (q : ℝ) = P ((q : ℝ) - α * (p : ℝ)) := by
    have h1 := hper ((q : ℝ) - α * (p : ℝ)) p
    have h2 : (q : ℝ) - α * (p : ℝ) + (p : ℝ) * α = (q : ℝ) := by ring
    rwa [h2] at h1
  have hP_pos : 0 < P (q : ℝ) := hP.pos_nat hα_irr (Real.one_le_contDen ha (m + 1))
  have hP_le : P (q : ℝ) ≤ (α * B₂) / ((a (m + 1) : ℝ) * (q : ℝ)) := by
    rw [hP_shift]
    calc P ((q : ℝ) - α * (p : ℝ))
        ≤ B₂ * |(q : ℝ) - α * (p : ℝ)| := (hsand _ hdist_half).2
      _ ≤ B₂ * (α / ((a (m + 1) : ℝ) * (q : ℝ))) := by gcongr
      _ = (α * B₂) / ((a (m + 1) : ℝ) * (q : ℝ)) := by ring
  have ha_lb : (((m + 1 : ℕ) + 1 : ℝ)) * (q : ℝ) ^ (u / v - 1) ≤ (a (m + 1) : ℝ) := by
    have ha_eq : a (m + 1) = max 1 (Nat.ceil (((m + 1 : ℕ) + 1 : ℝ) * (q : ℝ) ^ (u / v - 1))) :=
      divergentPartialQuotients_succ u v m
    calc (((m + 1 : ℕ) + 1 : ℝ)) * (q : ℝ) ^ (u / v - 1)
        ≤ (Nat.ceil (((m + 1 : ℕ) + 1 : ℝ) * (q : ℝ) ^ (u / v - 1)) : ℝ) := Nat.le_ceil _
      _ ≤ (max 1 (Nat.ceil (((m + 1 : ℕ) + 1 : ℝ) * (q : ℝ) ^ (u / v - 1))) : ℕ) := by
          exact_mod_cast le_max_right 1 _
      _ = (a (m + 1) : ℝ) := by rw [ha_eq]
  have hq_rpow_pos : 0 < (q : ℝ) ^ (u / v - 1) := Real.rpow_pos_of_pos hq_pos _
  have haq_gt : (α * B₂ * C ^ (1 / v)) * (q : ℝ) ^ (u / v) < (a (m + 1) : ℝ) * (q : ℝ) := by
    have hstep1 : (α * B₂ * C ^ (1 / v)) * (q : ℝ) ^ (u / v - 1) < (a (m + 1) : ℝ) :=
      (mul_lt_mul_of_pos_right hk_gt hq_rpow_pos).trans_le ha_lb
    have hpow_split : (q : ℝ) ^ (u / v) = (q : ℝ) ^ (u / v - 1) * (q : ℝ) := by
      rw [Real.rpow_sub_one hq_pos.ne' (u / v), div_mul_cancel₀ _ hq_pos.ne']
    calc (α * B₂ * C ^ (1 / v)) * (q : ℝ) ^ (u / v)
        = ((α * B₂ * C ^ (1 / v)) * (q : ℝ) ^ (u / v - 1)) * (q : ℝ) := by
          rw [hpow_split]; ring
      _ < (a (m + 1) : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_right hstep1 hq_pos
  have hP_lt_rpow : P (q : ℝ) < C ^ (-1 / v) * (q : ℝ) ^ (-u / v) := by
    have hmul_le : P (q : ℝ) * ((a (m + 1) : ℝ) * (q : ℝ)) ≤ α * B₂ :=
      (le_div_iff₀ (mul_pos ha_pos hq_pos)).mp hP_le
    have hCrpow_pos : 0 < C ^ (1 / v) := Real.rpow_pos_of_pos hC_pos (1 / v)
    have hqrpow_pos : 0 < (q : ℝ) ^ (u / v) := Real.rpow_pos_of_pos hq_pos (u / v)
    have hprod_lt :
        (P (q : ℝ) * C ^ (1 / v) * (q : ℝ) ^ (u / v)) * ((a (m + 1) : ℝ) * (q : ℝ)) <
          1 * ((a (m + 1) : ℝ) * (q : ℝ)) := by
      calc (P (q : ℝ) * C ^ (1 / v) * (q : ℝ) ^ (u / v)) * ((a (m + 1) : ℝ) * (q : ℝ))
          = (P (q : ℝ) * ((a (m + 1) : ℝ) * (q : ℝ))) * (C ^ (1 / v) * (q : ℝ) ^ (u / v)) := by
            ring
        _ ≤ (α * B₂) * (C ^ (1 / v) * (q : ℝ) ^ (u / v)) :=
            mul_le_mul_of_nonneg_right hmul_le (mul_pos hCrpow_pos hqrpow_pos).le
        _ = (α * B₂ * C ^ (1 / v)) * (q : ℝ) ^ (u / v) := by ring
        _ < (a (m + 1) : ℝ) * (q : ℝ) := haq_gt
        _ = 1 * ((a (m + 1) : ℝ) * (q : ℝ)) := (one_mul _).symm
    have hprod_lt_one : P (q : ℝ) * C ^ (1 / v) * (q : ℝ) ^ (u / v) < 1 :=
      lt_of_mul_lt_mul_right hprod_lt (mul_pos ha_pos hq_pos).le
    have hCpow_neg : C ^ (-1 / v) = (C ^ (1 / v))⁻¹ := by
      rw [neg_div, Real.rpow_neg hC_pos.le]
    have hqpow_neg : (q : ℝ) ^ (-u / v) = ((q : ℝ) ^ (u / v))⁻¹ := by
      rw [neg_div, Real.rpow_neg hq_pos.le]
    rw [hCpow_neg, hqpow_neg]
    calc P (q : ℝ)
        = (P (q : ℝ) * C ^ (1 / v) * (q : ℝ) ^ (u / v)) *
            ((C ^ (1 / v))⁻¹ * ((q : ℝ) ^ (u / v))⁻¹) := by
          field_simp [hCrpow_pos.ne', hqrpow_pos.ne']
      _ < 1 * ((C ^ (1 / v))⁻¹ * ((q : ℝ) ^ (u / v))⁻¹) :=
          mul_lt_mul_of_pos_right hprod_lt_one
            (mul_pos (inv_pos.mpr hCrpow_pos) (inv_pos.mpr hqrpow_pos))
      _ = (C ^ (1 / v))⁻¹ * ((q : ℝ) ^ (u / v))⁻¹ := one_mul _
  have hPv_gt : C * (q : ℝ) ^ u < (P (q : ℝ)) ^ (-v) := by
    have hv_neg : -v < 0 := neg_lt_zero.mpr hv
    have hpow := Real.rpow_lt_rpow_of_neg hP_pos hP_lt_rpow hv_neg
    have hexp : (C ^ (-1 / v) * (q : ℝ) ^ (-u / v)) ^ (-v) = C * (q : ℝ) ^ u := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) (Real.rpow_nonneg hq_pos.le _),
        ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hq_pos.le]
      have hC_exp : (-1 / v) * (-v) = 1 := by field_simp
      have hq_exp : (-u / v) * (-v) = u := by field_simp
      rw [hC_exp, Real.rpow_one, hq_exp]
    rwa [hexp] at hpow
  rw [flintHillsTerm_of_ne_zero P u v hq_pos_nat.ne']
  calc M
      ≤ C := le_max_right 1 M
    _ = C * ((q : ℝ) ^ (-u) * (q : ℝ) ^ u) := by
        rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = (q : ℝ) ^ (-u) * (C * (q : ℝ) ^ u) := by ring
    _ < (q : ℝ) ^ (-u) * (P (q : ℝ)) ^ (-v) :=
        mul_lt_mul_of_pos_left hPv_gt (Real.rpow_pos_of_pos hq_pos _)

/-- For every sine-like function `P` with period `divergentPeriod u v` (`0 < v`), infinitely many
continuant denominators `q_k` satisfy `1 < flintHillsTerm P u v q_k`. -/
theorem frequently_one_lt_flintHillsTerm_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) :
    ∃ᶠ k in Filter.atTop,
      1 < flintHillsTerm P u v (Real.contDen (divergentPartialQuotients u v) k) :=
  frequently_gt_flintHillsTerm_divergentPeriod hv hP 1

/-- The terms `flintHillsTerm P u v` do not converge to any finite limit `L : ℝ` at infinity for
any sine-like function `P` with period `divergentPeriod u v` (`0 < v`). -/
theorem not_exists_tendsto_flintHillsTerm_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) :
    ¬∃ L : ℝ, Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 L) := by
  rintro ⟨L, ht⟩
  have ha : ∀ k : ℕ, 1 ≤ divergentPartialQuotients u v k := divergentPartialQuotients_pos u v
  have ht_sub :
      Tendsto (fun k : ℕ ↦
        flintHillsTerm P u v (Real.contDen (divergentPartialQuotients u v) k)) atTop (𝓝 L) :=
    ht.comp (Real.tendsto_contDen ha)
  have hev_lt : ∀ᶠ k : ℕ in atTop,
      flintHillsTerm P u v (Real.contDen (divergentPartialQuotients u v) k) < L + 1 :=
    (tendsto_order.mp ht_sub).2 (L + 1) (by linarith)
  obtain ⟨k, hlt, hgt⟩ :=
    (hev_lt.and_frequently (frequently_gt_flintHillsTerm_divergentPeriod hv hP (L + 1))).exists
  linarith

/-- The terms `flintHillsTerm P u v` do not tend to `0` at infinity for any sine-like function `P`
with period `divergentPeriod u v` (`0 < v`). -/
theorem not_tendsto_flintHillsTerm_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) :
    ¬Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 0) :=
  fun ht ↦ not_exists_tendsto_flintHillsTerm_divergentPeriod hv hP ⟨0, ht⟩

/-- The sequence `flintHillsTerm P u v` is not summable for any sine-like function `P` with
period `divergentPeriod u v` (`0 < v`). -/
theorem not_summable_flintHillsTerm_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) :
    ¬Summable (flintHillsTerm P u v) :=
  fun hs ↦ not_tendsto_flintHillsTerm_divergentPeriod hv hP hs.tendsto_atTop_zero

/-- The partial sums `flintHillsPartialSum P u v` do not converge to any finite limit `S : ℝ`
for any sine-like function `P` with period `divergentPeriod u v` (`0 < v`). -/
theorem not_exists_tendsto_flintHillsPartialSum_divergentPeriod {u v : ℝ} (hv : 0 < v)
    {P : ℝ → ℝ} {B₁ B₂ : ℝ} (hP : IsSineLike P (divergentPeriod u v) B₁ B₂) :
    ¬∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hS_succ :
      Tendsto (fun N : ℕ ↦ flintHillsPartialSum P u v (N + 1)) atTop (𝓝 S) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hdiff :
      Tendsto (fun N : ℕ ↦ flintHillsPartialSum P u v (N + 1) - flintHillsPartialSum P u v N)
        atTop (𝓝 (S - S)) :=
    hS_succ.sub hS
  rw [sub_self] at hdiff
  have hterm_succ :
      Tendsto (fun N : ℕ ↦ flintHillsTerm P u v (N + 1)) atTop (𝓝 0) := by
    refine hdiff.congr fun N ↦ ?_
    rw [flintHillsPartialSum_def, flintHillsPartialSum_def,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    ring
  exact not_tendsto_flintHillsTerm_divergentPeriod hv hP
    ((tendsto_add_atTop_iff_nat 1).mp hterm_succ)

/-- **Repaired Theorem 3.1 (`\label{thm:canDiv}` of `arXiv:2208.13356`)**: for any `0 < v` and
`v ≤ u` (so that `1 + u / v ≥ 2`), there exists an irrational `α > 0` with
`irrationalityMeasure α = ENNReal.ofReal (1 + u / v)` (namely `α = divergentPeriod u v`) such that
for every sine-like function `P` with period `α`, the generalized Flint–Hills terms do not
converge to any finite limit, the series is not summable, and the partial sums have no finite
limit. -/
theorem exists_irrational_irrationalityMeasure_eq_divergent {u v : ℝ} (hv : 0 < v)
    (hvu : v ≤ u) :
    ∃ α : ℝ, 0 < α ∧ Irrational α ∧
      irrationalityMeasure α = ENNReal.ofReal (1 + u / v) ∧
      ∀ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P α B₁ B₂ →
        (¬∃ L : ℝ, Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 L)) ∧
        ¬Summable (flintHillsTerm P u v) ∧
        ¬∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S) :=
  ⟨divergentPeriod u v,
    divergentPeriod_pos u v,
    divergentPeriod_irrational u v,
    irrationalityMeasure_divergentPeriod hv hvu,
    fun _ _ _ hP ↦
      ⟨not_exists_tendsto_flintHillsTerm_divergentPeriod hv hP,
       not_summable_flintHillsTerm_divergentPeriod hv hP,
       not_exists_tendsto_flintHillsPartialSum_divergentPeriod hv hP⟩⟩

/-- For every `u, v : ℝ`, there exist a function `P : ℝ → ℝ` and constants `B₁, B₂ : ℝ` such
that `P` is sine-like with period `divergentPeriod u v`. -/
theorem exists_isSineLike_divergentPeriod (u v : ℝ) :
    ∃ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P (divergentPeriod u v) B₁ B₂ :=
  ⟨_, _, _, isSineLike_abs_sin_scaled (divergentPeriod_pos u v)⟩

/-- Unconditional non-vacuity witness for repaired Theorem 3.1 at `(u, v) = (3, 2)`:
`α = divergentPeriod 3 2` is positive and irrational with `μ(α) = 5 / 2`, and the rescaled sine
function `x ↦ |Real.sin (Real.pi * x / α)|` is sine-like with period `α` and produces a
divergent generalized Flint–Hills series. -/
theorem divergentPeriod_three_two_witness :
    0 < divergentPeriod 3 2 ∧ Irrational (divergentPeriod 3 2) ∧
      irrationalityMeasure (divergentPeriod 3 2) = ENNReal.ofReal (5 / 2) ∧
      ∃ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P (divergentPeriod 3 2) B₁ B₂ ∧
        (¬∃ L : ℝ, Filter.Tendsto (flintHillsTerm P 3 2) Filter.atTop (𝓝 L)) ∧
        ¬Summable (flintHillsTerm P 3 2) ∧
        ¬∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P 3 2) Filter.atTop (𝓝 S) := by
  have hv : (0 : ℝ) < 2 := by norm_num
  have hvu : (2 : ℝ) ≤ 3 := by norm_num
  have hμ : irrationalityMeasure (divergentPeriod 3 2) = ENNReal.ofReal (5 / 2) := by
    rw [irrationalityMeasure_divergentPeriod hv hvu]
    norm_num
  obtain ⟨P, B₁, B₂, hP⟩ := exists_isSineLike_divergentPeriod 3 2
  exact ⟨divergentPeriod_pos 3 2,
    divergentPeriod_irrational 3 2,
    hμ,
    P, B₁, B₂, hP,
    not_exists_tendsto_flintHillsTerm_divergentPeriod hv hP,
    not_summable_flintHillsTerm_divergentPeriod hv hP,
    not_exists_tendsto_flintHillsPartialSum_divergentPeriod hv hP⟩

/-! ### Conjecture 3.2: Convergence at the critical exponent -/

/-- **Conjecture 3.2 of `arXiv:2208.13356`**: for every `u, v : ℝ` with `0 < v` and `1 < u / v`
(i.e. `1 + u / v > 2`), there exists an irrational `α > 0` with
`irrationalityMeasure α = ENNReal.ofReal (1 + u / v)` such that for every sine-like function `P`
with period `α`, the generalized Flint–Hills series `flintHillsTerm P u v` is summable. -/
def ConvergenceAtCriticalExponentConjecture : Prop :=
  ∀ u v : ℝ, 0 < v → 1 < u / v →
    ∃ α : ℝ, 0 < α ∧ Irrational α ∧
      irrationalityMeasure α = ENNReal.ofReal (1 + u / v) ∧
      ∀ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P α B₁ B₂ →
        Summable (flintHillsTerm P u v)

/-- Definitional characterization of `ConvergenceAtCriticalExponentConjecture`. -/
theorem convergenceAtCriticalExponentConjecture_def :
    ConvergenceAtCriticalExponentConjecture ↔
      ∀ u v : ℝ, 0 < v → 1 < u / v →
        ∃ α : ℝ, 0 < α ∧ Irrational α ∧
          irrationalityMeasure α = ENNReal.ofReal (1 + u / v) ∧
          ∀ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P α B₁ B₂ →
            Summable (flintHillsTerm P u v) := by
  simp [ConvergenceAtCriticalExponentConjecture]

/-- Nonnegativity of `flintHillsTerm P u v n` whenever `P` is sine-like with irrational period. -/
private lemma flintHillsTerm_nonneg_of_isSineLike {P : ℝ → ℝ} {α B₁ B₂ : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (u v : ℝ) (n : ℕ) :
    0 ≤ flintHillsTerm P u v n := by
  refine flintHillsTerm_nonneg (fun k ↦ ?_) u v n
  cases k with
  | zero =>
    obtain ⟨hα_pos, _, _, _, hsand⟩ := isSineLike_iff.mp hP
    have h0 : |(0 : ℝ)| ≤ α / 2 := by simpa using (half_pos hα_pos).le
    have hle := (hsand 0 h0).1
    simpa using hle
  | succ m =>
    exact (hP.pos_nat hα (by omega : 1 ≤ m + 1)).le

/-- Identity relating `Finset.range (N + 1)` sums of `flintHillsTerm` to `flintHillsPartialSum`. -/
private lemma sum_range_succ_flintHillsTerm (P : ℝ → ℝ) (u v : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), flintHillsTerm P u v i = flintHillsPartialSum P u v N := by
  induction N with
  | zero =>
    simp [flintHillsPartialSum_def]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, flintHillsPartialSum_def, flintHillsPartialSum_def,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- For a sine-like function `P` with irrational period `α`, summability of `flintHillsTerm P u v`
is equivalent to convergence of `flintHillsPartialSum P u v` together with vanishing of
`flintHillsTerm P u v`. -/
private lemma summable_flintHillsTerm_iff_tendsto {P : ℝ → ℝ} {α B₁ B₂ : ℝ}
    (hP : IsSineLike P α B₁ B₂) (hα : Irrational α) (u v : ℝ) :
    Summable (flintHillsTerm P u v) ↔
      (∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S)) ∧
        Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 0) := by
  have hnn : ∀ n : ℕ, 0 ≤ flintHillsTerm P u v n :=
    flintHillsTerm_nonneg_of_isSineLike hP hα u v
  constructor
  · intro hs
    refine ⟨⟨∑' i, flintHillsTerm P u v i, ?_⟩, hs.tendsto_atTop_zero⟩
    have hsum : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), flintHillsTerm P u v i)
        atTop (𝓝 (∑' i, flintHillsTerm P u v i)) :=
      hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact hsum.congr fun N ↦ sum_range_succ_flintHillsTerm P u v N
  · rintro ⟨⟨S, hS⟩, _⟩
    have hmono : Monotone (flintHillsPartialSum P u v) := by
      intro M N hMN
      rw [flintHillsPartialSum_def, flintHillsPartialSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
        fun i _ _ ↦ hnn i
    refine summable_of_sum_range_le (c := S) hnn fun N ↦ ?_
    calc ∑ i ∈ Finset.range N, flintHillsTerm P u v i
        ≤ ∑ i ∈ Finset.range (N + 1), flintHillsTerm P u v i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
            fun i _ _ ↦ hnn i
      _ = flintHillsPartialSum P u v N := sum_range_succ_flintHillsTerm P u v N
      _ ≤ S := hmono.ge_of_tendsto hS N

/-- Equivalence between `ConvergenceAtCriticalExponentConjecture` and convergence of the
partial sums `flintHillsPartialSum P u v` together with vanishing of the terms
`flintHillsTerm P u v` for all `u, v > 0` with `1 + u / v > 2`. -/
theorem convergenceAtCriticalExponentConjecture_iff_tendsto :
    ConvergenceAtCriticalExponentConjecture ↔
      ∀ u v : ℝ, 0 < u → 0 < v → 2 < 1 + u / v →
        ∃ α : ℝ, 0 < α ∧ Irrational α ∧
          irrationalityMeasure α = ENNReal.ofReal (1 + u / v) ∧
          ∀ (P : ℝ → ℝ) (B₁ B₂ : ℝ), IsSineLike P α B₁ B₂ →
            (∃ S : ℝ, Filter.Tendsto (flintHillsPartialSum P u v) Filter.atTop (𝓝 S)) ∧
            Filter.Tendsto (flintHillsTerm P u v) Filter.atTop (𝓝 0) := by
  constructor
  · intro hconj u v _ hv hgt
    have huv : 1 < u / v := by linarith
    obtain ⟨α, hα_pos, hα_irr, hμ, hsum⟩ := hconj u v hv huv
    refine ⟨α, hα_pos, hα_irr, hμ, fun P B₁ B₂ hP ↦ ?_⟩
    exact (summable_flintHillsTerm_iff_tendsto hP hα_irr u v).mp (hsum P B₁ B₂ hP)
  · intro hconv u v hv huv
    have hu : 0 < u := by
      have h1 : v < u := (one_lt_div hv).mp huv
      linarith
    have hgt : 2 < 1 + u / v := by linarith
    obtain ⟨α, hα_pos, hα_irr, hμ, ht⟩ := hconv u v hu hv hgt
    refine ⟨α, hα_pos, hα_irr, hμ, fun P B₁ B₂ hP ↦ ?_⟩
    exact (summable_flintHillsTerm_iff_tendsto hP hα_irr u v).mpr (ht P B₁ B₂ hP)

end Papers.arxiv_2208_13356
