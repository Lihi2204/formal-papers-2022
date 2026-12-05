module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15932.PhaseTransition

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root Recursive Distributional Equation Mean Bound and Subcritical Sharpness

Proves the automatic finite-mean `≤ 2` theorem for arbitrary probability-measure solutions of the
recursive distributional equation `X =^{(d)} (X_1 - 1)_+ + (X_2 - 1)_+ + A` (`\label{eq:recursive}`
of Section 1), and establishes sharpness of the subcritical inequalities `p_∘ > 1 / 2`,
`E[X] + E[A] < 1`, and `E[F] + E[A] < 1 / 2` via an explicit family satisfying `(⋆)`.

## Main declarations

* `Papers.arxiv_2205_15932.integrable_and_integral_le_two_of_rde`,
  `not_two_lt_integral_of_rde`: every probability-measure solution `ν` on `ℕ` of the root
  parking recursive distributional equation automatically has finite first moment
  `∫ k, (k : ℝ) ∂ν ≤ 2 * (1 - ν.real {0}) ≤ 2`, finite arrival mean under `μ`, and exact balance
  `E[X] + E[A] = 2 * (1 - ν.real {0})`.
* `Papers.arxiv_2205_15932.exists_subcritical_bounds_sharp`: for every `δ > 0`, there exists a
  subcritical `(⋆)` probability law `μ` with `μ({0}) + μ({1}) < 1`, `voidProb μ ∈ (1/2, 1/2 + δ)`,
  `expectedVisits μ + expectedArrival μ ∈ (1 - δ, 1)`, and
  `expectedFlux μ + expectedArrival μ ∈ (1 / 2 - δ, 1 / 2)`.

## Source correspondence

`ParkingBinary.tex` (`arXiv:2205.15932`): Section 1
(`\label{eq:recursive}`, lines 268–272) and Section 5.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15932

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Automatic Finite Mean `≤ 2` for Solutions of the Root RDE -/

private lemma integrable_pow_of_mem_Ioo {P : Measure ℕ} [IsProbabilityMeasure P] {s : ℝ}
    (hs : s ∈ Ioo 0 1) (f : ℕ → ℕ) : Integrable (fun k : ℕ ↦ s ^ f k) P :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 <|
    Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_le_one₀ hs.1.le hs.2.le

private lemma integral_pow_mem_Icc {P : Measure ℕ} [IsProbabilityMeasure P] {s : ℝ}
    (hs : s ∈ Ioo 0 1) (f : ℕ → ℕ) : ∫ k : ℕ, s ^ f k ∂P ∈ Icc 0 1 :=
  ⟨integral_nonneg fun _ ↦ pow_nonneg hs.1.le _, by
    calc ∫ k : ℕ, s ^ f k ∂P
        ≤ ∫ _ : ℕ, (1 : ℝ) ∂P :=
          integral_mono (integrable_pow_of_mem_Ioo hs f) (integrable_const 1)
            fun _ ↦ pow_le_one₀ hs.1.le hs.2.le
      _ = 1 := by simp [measureReal_def]⟩

private lemma tendsto_integral_pow_nhdsLT {P : Measure ℕ} [IsProbabilityMeasure P] (f : ℕ → ℕ) :
    Tendsto (fun s : ℝ ↦ ∫ k : ℕ, s ^ f k ∂P) (𝓝[<] 1) (𝓝 1) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[<] (1 : ℝ))
    (F := fun s k ↦ s ^ f k) (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      filter_upwards with k
      rw [Real.norm_of_nonneg (pow_nonneg hs.1.le _)]
      exact pow_le_one₀ hs.1.le hs.2.le)
    (integrable_const 1)
    (Eventually.of_forall fun k ↦ by
      have hc : Tendsto (fun s : ℝ ↦ s ^ f k) (𝓝 1) (𝓝 ((1 : ℝ) ^ f k)) :=
        ((continuous_pow (f k)).tendsto 1)
      rw [one_pow] at hc
      exact hc.mono_left nhdsWithin_le_nhds)
  simpa [measureReal_def] using hlim

private lemma integrable_and_integral_of_nonneg_summable {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {h : ℕ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hs : Summable fun k : ℕ ↦ h k * ν.real {k}) :
    Integrable h ν ∧ ∫ k : ℕ, h k ∂ν = ∑' k : ℕ, h k * ν.real {k} := by
  have hl : ∫⁻ k : ℕ, ENNReal.ofReal (h k) ∂ν = ENNReal.ofReal (∑' k : ℕ, h k * ν.real {k}) := by
    rw [lintegral_countable', ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (h0 k) measureReal_nonneg) hs]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_mul (h0 k), ofReal_measureReal]
  have hint : Integrable h ν := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun k ↦ ‖h k‖ₑ) = fun k ↦ ENNReal.ofReal (h k) :=
      funext fun k ↦ Real.eNorm_of_nonneg (h0 k)
    rw [heq, hl]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
      Measurable.of_discrete.aestronglyMeasurable,
    hl, ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ mul_nonneg (h0 k) measureReal_nonneg)]

private lemma rde_pgf_ineq {μ ν : Measure ℕ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrde : ν = (μ.prod (ν.prod ν)).map
      fun x : ℕ × ℕ × ℕ ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1)
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let a := ∫ k : ℕ, s ^ k ∂μ
    let f := ∫ k : ℕ, s ^ (k - 1) ∂ν
    let g := ∫ k : ℕ, s ^ k ∂ν
    (a * (1 + f) - s) * ((1 - g) / (1 - s)) ≤ a * (1 + f) * (1 - ν.real {0}) := by
  intro a f g
  have hprod : g = a * f ^ 2 := by
    let φ : ℕ × ℕ × ℕ → ℕ := fun x ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1
    calc g
        = ∫ k : ℕ, s ^ k ∂((μ.prod (ν.prod ν)).map φ) := by rw [← hrde]
      _ = ∫ x : ℕ × ℕ × ℕ, s ^ φ x ∂(μ.prod (ν.prod ν)) :=
          integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable
      _ = ∫ x : ℕ × ℕ × ℕ, s ^ x.1 * (s ^ (x.2.1 - 1) * s ^ (x.2.2 - 1)) ∂(μ.prod (ν.prod ν)) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp [φ]; rw [pow_add, pow_add]; ring
      _ = a * ∫ y : ℕ × ℕ, s ^ (y.1 - 1) * s ^ (y.2 - 1) ∂(ν.prod ν) :=
          integral_prod_mul (fun x : ℕ ↦ s ^ x) (fun y : ℕ × ℕ ↦ s ^ (y.1 - 1) * s ^ (y.2 - 1))
      _ = a * f ^ 2 := by
          rw [integral_prod_mul (fun k ↦ s ^ (k - 1)) (fun k ↦ s ^ (k - 1)), ← sq]
  have hshift : s * (1 - f) = (1 - g) - (1 - s) * (1 - ν.real {0}) := by
    have hpt : (fun k : ℕ ↦ s * s ^ (k - 1)) =
        fun k : ℕ ↦ s ^ k + ({0} : Set ℕ).indicator (fun _ ↦ s - 1) k := by
      ext k; cases k with
      | zero => simp
      | succ m => simp [pow_succ']
    have hint_ind : Integrable (({0} : Set ℕ).indicator (fun _ ↦ s - 1 : ℕ → ℝ)) ν :=
      (integrable_indicator_iff (measurableSet_singleton 0)).mpr integrableOn_const
    have hsf : s * f = g + ν.real {0} * (s - 1) := by
      calc s * f
          = ∫ k : ℕ, s * s ^ (k - 1) ∂ν := (integral_const_mul s _).symm
        _ = ∫ k : ℕ, s ^ k + ({0} : Set ℕ).indicator (fun _ ↦ s - 1) k ∂ν := by rw [hpt]
        _ = g + ∫ k : ℕ, ({0} : Set ℕ).indicator (fun _ ↦ s - 1) k ∂ν :=
            integral_add (integrable_pow_of_mem_Ioo hs fun k ↦ k) hint_ind
        _ = g + ν.real {0} * (s - 1) := by
            rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul]
    linarith
  have haI := integral_pow_mem_Icc hs (P := μ) (fun k ↦ k)
  have hnonneg1 : 0 ≤ s * (1 - a) := mul_nonneg hs.1.le (by linarith [haI.2])
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hdiff :
      s * (1 - a) =
        a * (1 + f) * (1 - s) * (1 - ν.real {0}) - (a * (1 + f) - s) * (1 - g) := by
    calc s * (1 - a)
        = s * (1 - g) - s * (a * (1 - f ^ 2)) := by rw [hprod]; ring
      _ = s * (1 - g) - a * (1 + f) * (s * (1 - f)) := by ring
      _ = s * (1 - g) - a * (1 + f) * ((1 - g) - (1 - s) * (1 - ν.real {0})) := by rw [hshift]
      _ = a * (1 + f) * (1 - s) * (1 - ν.real {0}) - (a * (1 + f) - s) * (1 - g) := by ring
  have hmul : (a * (1 + f) - s) * (1 - g) ≤ a * (1 + f) * (1 - s) * (1 - ν.real {0}) := by
    linarith
  rw [mul_div_assoc', div_le_iff₀ h1s]
  linarith

private lemma sum_range_geom_le_one_sub_integral_div {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {s : ℝ} (hs : s ∈ Ioo 0 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, s ^ j) * ν.real {k} ≤
      (1 - ∫ k : ℕ, s ^ k ∂ν) / (1 - s) := by
  have hpt_ind (m : ℕ) :
      ((Finset.range N : Set ℕ).indicator fun k : ℕ ↦ 1 - s ^ k) m =
        ∑ k ∈ Finset.range N, ({k} : Set ℕ).indicator (fun _ ↦ 1 - s ^ k) m := by
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Finset.mem_coe]
    rw [show (∑ k ∈ Finset.range N, if m = k then 1 - s ^ k else 0) =
        ∑ k ∈ Finset.range N, if k = m then 1 - s ^ m else 0 from
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : m = k
        · subst h; simp
        · simp [h, Ne.symm h]]
    rw [Finset.sum_ite_eq']
  have h1g : 1 - ∫ k : ℕ, s ^ k ∂ν = ∫ k : ℕ, (1 - s ^ k) ∂ν := by
    rw [integral_sub (integrable_const 1) (integrable_pow_of_mem_Ioo hs fun k ↦ k)]
    simp [measureReal_def]
  have hint_sub : Integrable (fun k : ℕ ↦ 1 - s ^ k) ν :=
    (integrable_const 1).sub (integrable_pow_of_mem_Ioo hs fun k ↦ k)
  have hint_ind : Integrable ((Finset.range N : Set ℕ).indicator fun k : ℕ ↦ 1 - s ^ k) ν :=
    (integrable_indicator_iff (Finset.measurableSet _)).mpr hint_sub.integrableOn
  have hmono : ∫ k : ℕ, ((Finset.range N : Set ℕ).indicator fun k : ℕ ↦ 1 - s ^ k) k ∂ν ≤
      1 - ∫ k : ℕ, s ^ k ∂ν := by
    rw [h1g]
    refine integral_mono hint_ind hint_sub fun k ↦ ?_
    by_cases hk : k ∈ (Finset.range N : Set ℕ)
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk]
      linarith [pow_le_one₀ hs.1.le hs.2.le (n := k)]
  have hsum_eq :
      ∫ k : ℕ, ((Finset.range N : Set ℕ).indicator fun k : ℕ ↦ 1 - s ^ k) k ∂ν =
        ∑ k ∈ Finset.range N, (1 - s ^ k) * ν.real {k} := by
    simp_rw [hpt_ind]
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_const (1 - s ^ k)).indicator (measurableSet_singleton k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (measurableSet_singleton k), setIntegral_const, smul_eq_mul, mul_comm]
  have h1s : 0 < 1 - s := by linarith [hs.2]
  rw [le_div_iff₀ h1s, Finset.sum_mul]
  calc ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, s ^ j) * ν.real {k} * (1 - s)
      = ∑ k ∈ Finset.range N, ((∑ j ∈ Finset.range k, s ^ j) * (1 - s)) * ν.real {k} :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k ∈ Finset.range N, (1 - s ^ k) * ν.real {k} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [geom_sum_eq hs.2.ne]
        congr 1; field_simp [show s - 1 ≠ 0 by linarith [hs.2]]; ring
    _ ≤ 1 - ∫ k : ℕ, s ^ k ∂ν := by linarith

private lemma sum_range_mul_le_of_rde {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hrde : ν = (μ.prod (ν.prod ν)).map
      fun x : ℕ × ℕ × ℕ ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * ν.real {k} ≤ 2 * (1 - ν.real {0}) := by
  let a (s : ℝ) : ℝ := ∫ k : ℕ, s ^ k ∂μ
  let f (s : ℝ) : ℝ := ∫ k : ℕ, s ^ (k - 1) ∂ν
  let g (s : ℝ) : ℝ := ∫ k : ℕ, s ^ k ∂ν
  let D (s : ℝ) : ℝ := a s * (1 + f s) - s
  let RHS (s : ℝ) : ℝ := a s * (1 + f s) * (1 - ν.real {0}) / D s
  let LHS (s : ℝ) : ℝ := ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range k, s ^ j) * ν.real {k}
  have ha_lim : Tendsto a (𝓝[<] 1) (𝓝 1) := tendsto_integral_pow_nhdsLT fun k ↦ k
  have hf_lim : Tendsto f (𝓝[<] 1) (𝓝 1) := tendsto_integral_pow_nhdsLT (· - 1)
  have hD_lim : Tendsto D (𝓝[<] 1) (𝓝 1) := by
    have hs_lim : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) :=
      continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds
    simpa [D] using (ha_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hf_lim)).sub hs_lim
  have hRHS_lim : Tendsto RHS (𝓝[<] 1) (𝓝 (2 * (1 - ν.real {0}))) := by
    have h1f : Tendsto (fun s : ℝ ↦ 1 + f s) (𝓝[<] 1) (𝓝 (1 + 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hf_lim
    have hnum : Tendsto (fun s : ℝ ↦ a s * (1 + f s) * (1 - ν.real {0})) (𝓝[<] 1)
        (𝓝 (1 * (1 + 1) * (1 - ν.real {0}))) :=
      (ha_lim.mul h1f).mul (tendsto_const_nhds (x := 1 - ν.real {0}))
    have hdiv := hnum.div hD_lim one_ne_zero
    norm_num at hdiv
    exact hdiv
  have hLHS_lim : Tendsto LHS (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, (k : ℝ) * ν.real {k})) := by
    have hcont : Continuous LHS := by dsimp [LHS]; fun_prop
    simpa [LHS] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), LHS s ≤ RHS s := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
      hD_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hDs
    have hm := (mul_le_mul_of_nonneg_left
      (sum_range_geom_le_one_sub_integral_div hs N) hDs.le).trans (rde_pgf_ineq hrde hs)
    exact (le_div_iff₀ hDs).mpr (by simpa [LHS, D, mul_comm] using hm)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hev

/-- Every probability-measure solution `ν` on `ℕ` of the root parking recursive distributional
equation `X =^{(d)} (X_1 - 1)_+ + (X_2 - 1)_+ + A` automatically has finite first moment
`∫ k, (k : ℝ) ∂ν ≤ 2 * (1 - ν.real {0}) ≤ 2`, `A` has finite first moment under `μ`, and
`(∫ k, (k : ℝ) ∂ν) + (∫ a, (a : ℝ) ∂μ) = 2 * (1 - ν.real {0})`. -/
theorem integrable_and_integral_le_two_of_rde {μ ν : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hrde : ν = (μ.prod (ν.prod ν)).map
      fun x : ℕ × ℕ × ℕ ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) ν ∧ Integrable (fun a : ℕ ↦ (a : ℝ)) μ ∧
      ∫ k : ℕ, (k : ℝ) ∂ν ≤ 2 * (1 - ν.real {0}) ∧ ∫ k : ℕ, (k : ℝ) ∂ν ≤ 2 ∧
      (∫ k : ℕ, (k : ℝ) ∂ν) + (∫ a : ℕ, (a : ℝ) ∂μ) = 2 * (1 - ν.real {0}) := by
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * ν.real {k} :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
      (sum_range_mul_le_of_rde hrde)
  have htsum : ∑' k : ℕ, (k : ℝ) * ν.real {k} ≤ 2 * (1 - ν.real {0}) :=
    hs.tsum_le_of_sum_range_le (sum_range_mul_le_of_rde hrde)
  obtain ⟨hν_int, hν_eq⟩ :=
    integrable_and_integral_of_nonneg_summable (fun k ↦ Nat.cast_nonneg k) hs
  have hν_le : ∫ k : ℕ, (k : ℝ) ∂ν ≤ 2 * (1 - ν.real {0}) := hν_eq ▸ htsum
  have hν_le2 : ∫ k : ℕ, (k : ℝ) ∂ν ≤ 2 := by
    have h0 : 0 ≤ ν.real {0} := measureReal_nonneg
    linarith
  let φ : ℕ × ℕ × ℕ → ℕ := fun x ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1
  have hφ_int : Integrable (fun x : ℕ × ℕ × ℕ ↦ (φ x : ℝ)) (μ.prod (ν.prod ν)) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mp (hrde ▸ hν_int)
  have hx1_int_prod : Integrable (fun x : ℕ × ℕ × ℕ ↦ (x.1 : ℝ)) (μ.prod (ν.prod ν)) :=
    hφ_int.mono' Measurable.of_discrete.aestronglyMeasurable <| Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.le_add_left x.1 _)
  have hmap_fst : (μ.prod (ν.prod ν)).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hμ_int : Integrable (fun a : ℕ ↦ (a : ℝ)) μ := by
    rw [← hmap_fst, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      measurable_fst.aemeasurable]
    exact hx1_int_prod
  have hsub_int : Integrable (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ)) ν :=
    hν_int.mono' Measurable.of_discrete.aestronglyMeasurable <| Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.sub_le k 1)
  have hx21_int : Integrable (fun x : ℕ × ℕ × ℕ ↦ ((x.2.1 - 1 : ℕ) : ℝ)) (μ.prod (ν.prod ν)) :=
    (hsub_int.comp_fst (ν := ν)).comp_snd (μ := μ)
  have hx22_int : Integrable (fun x : ℕ × ℕ × ℕ ↦ ((x.2.2 - 1 : ℕ) : ℝ)) (μ.prod (ν.prod ν)) :=
    (hsub_int.comp_snd (μ := ν)).comp_snd (μ := μ)
  have hx2_sum :
      Integrable (fun x : ℕ × ℕ × ℕ ↦ ((x.2.1 - 1 : ℕ) : ℝ) + ((x.2.2 - 1 : ℕ) : ℝ))
        (μ.prod (ν.prod ν)) := hx21_int.add hx22_int
  have hmap_snd : (μ.prod (ν.prod ν)).map Prod.snd = ν.prod ν := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hint_x1 : ∫ x : ℕ × ℕ × ℕ, (x.1 : ℝ) ∂(μ.prod (ν.prod ν)) = ∫ a : ℕ, (a : ℝ) ∂μ := by
    calc ∫ x : ℕ × ℕ × ℕ, (x.1 : ℝ) ∂(μ.prod (ν.prod ν))
        = ∫ a : ℕ, (a : ℝ) ∂((μ.prod (ν.prod ν)).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable).symm
      _ = ∫ a : ℕ, (a : ℝ) ∂μ := by rw [hmap_fst]
  have hint_x21 :
      ∫ x : ℕ × ℕ × ℕ, ((x.2.1 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν)) =
        ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν := by
    let f₁ : ℕ → ℝ := fun k ↦ ((k - 1 : ℕ) : ℝ)
    let f₂ : ℕ × ℕ → ℝ := fun y ↦ ((y.1 - 1 : ℕ) : ℝ)
    have hm1 : AEStronglyMeasurable f₁ ((ν.prod ν).map Prod.fst) :=
      (measurable_of_countable f₁).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable f₂ ((μ.prod (ν.prod ν)).map Prod.snd) :=
      (measurable_of_countable f₂).aestronglyMeasurable
    calc ∫ x : ℕ × ℕ × ℕ, ((x.2.1 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν))
        = ∫ y : ℕ × ℕ, f₂ y ∂((μ.prod (ν.prod ν)).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hm2).symm
      _ = ∫ y : ℕ × ℕ, f₂ y ∂(ν.prod ν) := by rw [hmap_snd]
      _ = ∫ k : ℕ, f₁ k ∂((ν.prod ν).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable hm1).symm
      _ = ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hint_x22 :
      ∫ x : ℕ × ℕ × ℕ, ((x.2.2 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν)) =
        ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν := by
    let f₁ : ℕ → ℝ := fun k ↦ ((k - 1 : ℕ) : ℝ)
    let f₂ : ℕ × ℕ → ℝ := fun y ↦ ((y.2 - 1 : ℕ) : ℝ)
    have hm1 : AEStronglyMeasurable f₁ ((ν.prod ν).map Prod.snd) :=
      (measurable_of_countable f₁).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable f₂ ((μ.prod (ν.prod ν)).map Prod.snd) :=
      (measurable_of_countable f₂).aestronglyMeasurable
    calc ∫ x : ℕ × ℕ × ℕ, ((x.2.2 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν))
        = ∫ y : ℕ × ℕ, f₂ y ∂((μ.prod (ν.prod ν)).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hm2).symm
      _ = ∫ y : ℕ × ℕ, f₂ y ∂(ν.prod ν) := by rw [hmap_snd]
      _ = ∫ k : ℕ, f₁ k ∂((ν.prod ν).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable hm1).symm
      _ = ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hbal1 : ∫ k : ℕ, (k : ℝ) ∂ν =
      2 * ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν + ∫ a : ℕ, (a : ℝ) ∂μ := by
    calc ∫ k : ℕ, (k : ℝ) ∂ν
        = ∫ k : ℕ, (k : ℝ) ∂((μ.prod (ν.prod ν)).map φ) := by rw [← hrde]
      _ = ∫ x : ℕ × ℕ × ℕ, (φ x : ℝ) ∂(μ.prod (ν.prod ν)) :=
          integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable
      _ = ∫ x : ℕ × ℕ × ℕ, (((x.2.1 - 1 : ℕ) : ℝ) + ((x.2.2 - 1 : ℕ) : ℝ)) + (x.1 : ℝ)
            ∂(μ.prod (ν.prod ν)) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp [φ]; push_cast; rfl
      _ = (∫ x : ℕ × ℕ × ℕ, (((x.2.1 - 1 : ℕ) : ℝ) + ((x.2.2 - 1 : ℕ) : ℝ))
              ∂(μ.prod (ν.prod ν))) +
            ∫ x : ℕ × ℕ × ℕ, (x.1 : ℝ) ∂(μ.prod (ν.prod ν)) :=
          integral_add hx2_sum hx1_int_prod
      _ = (∫ x : ℕ × ℕ × ℕ, ((x.2.1 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν)) +
            ∫ x : ℕ × ℕ × ℕ, ((x.2.2 - 1 : ℕ) : ℝ) ∂(μ.prod (ν.prod ν))) +
            ∫ x : ℕ × ℕ × ℕ, (x.1 : ℝ) ∂(μ.prod (ν.prod ν)) := by
          rw [integral_add hx21_int hx22_int]
      _ = 2 * ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν + ∫ a : ℕ, (a : ℝ) ∂μ := by
          rw [hint_x21, hint_x22, hint_x1]; ring
  have hbal2 : ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν = ∫ k : ℕ, (k : ℝ) ∂ν - (1 - ν.real {0}) := by
    have hpt : (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) + (1 - ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k)) =
        fun k : ℕ ↦ (k : ℝ) := by
      ext k; cases k with
      | zero => simp
      | succ m => simp
    have hind : Integrable (fun k : ℕ ↦ 1 - ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) ν :=
      (integrable_const 1).sub
        ((integrable_indicator_iff (measurableSet_singleton 0)).mpr integrableOn_const)
    have hsum_int : ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂ν +
        ∫ k : ℕ, (1 - ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) ∂ν = ∫ k : ℕ, (k : ℝ) ∂ν := by
      rw [← integral_add hsub_int hind, hpt]
    have h1_int :
        ∫ k : ℕ, (1 - ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) ∂ν = 1 - ν.real {0} := by
      rw [integral_sub (integrable_const 1)
          ((integrable_indicator_iff (measurableSet_singleton 0)).mpr integrableOn_const),
        integral_indicator (measurableSet_singleton 0), setIntegral_const]
      simp [measureReal_def]
    linarith
  exact ⟨hν_int, hμ_int, hν_le, hν_le2, by linarith⟩

/-- There is no probability-measure solution `ν` on `ℕ` to the root parking recursive
distributional equation whose mean exceeds `2`. -/
theorem not_two_lt_integral_of_rde {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hrde : ν = (μ.prod (ν.prod ν)).map
      fun x : ℕ × ℕ × ℕ ↦ (x.2.1 - 1) + (x.2.2 - 1) + x.1) :
    ¬(2 < ∫ k : ℕ, (k : ℝ) ∂ν) :=
  not_lt_of_ge (integrable_and_integral_le_two_of_rde hrde).2.2.2.1

/-! ### 2. Sharpness of Subcritical Bounds `p_∘ > 1 / 2`, `E[X] + E[A] < 1` -/

private noncomputable def sharpMeasure (ε : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 / 2 + ε) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2 - ε - ε ^ 4) • Measure.dirac 1 +
    ENNReal.ofReal (ε ^ 4) • Measure.dirac 2

private lemma sharpMeasure_isProb {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 10 : ℝ)) :
    IsProbabilityMeasure (sharpMeasure ε) := by
  have hw0 : 0 ≤ 1 / 2 + ε := by linarith [hε.1]
  have hw2 : 0 ≤ ε ^ 4 := pow_nonneg hε.1.le 4
  have hw1 : 0 ≤ 1 / 2 - ε - ε ^ 4 := by
    have : ε ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hε.1.le hε.2 4
    linarith [hε.2]
  constructor
  simp only [sharpMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hw0 hw1, ← ENNReal.ofReal_add (add_nonneg hw0 hw1) hw2]
  ring_nf
  exact ENNReal.ofReal_one

private lemma sharpMeasure_real_singleton {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 10 : ℝ)) (k : ℕ) :
    (sharpMeasure ε).real {k} =
      (if k = 0 then 1 / 2 + ε else 0) + (if k = 1 then 1 / 2 - ε - ε ^ 4 else 0) +
        (if k = 2 then ε ^ 4 else 0) := by
  have hw0 : 0 ≤ 1 / 2 + ε := by linarith [hε.1]
  have hw2 : 0 ≤ ε ^ 4 := pow_nonneg hε.1.le 4
  have hw1 : 0 ≤ 1 / 2 - ε - ε ^ 4 := by
    have : ε ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hε.1.le hε.2 4
    linarith [hε.2]
  rw [measureReal_def, sharpMeasure]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  rcases k with _ | _ | _ | k
  · simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2⁻¹ + ε)]
  · simp [ENNReal.toReal_ofReal (by linarith [hw1] : 0 ≤ 2⁻¹ - ε - ε ^ 4)]
  · simp [ENNReal.toReal_ofReal hw2]
  · simp

private lemma sharpMeasure_radius_eq_top {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 10 : ℝ)) :
    (pgfSeries (sharpMeasure ε)).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_radius_of_summable r.coe_nonneg <|
    summable_of_ne_finset_zero (s := {0, 1, 2}) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [coeff_pgfSeries, sharpMeasure_real_singleton hε m]
      simp [hm.1, hm.2.1, hm.2.2]

private lemma sharpMeasure_evals {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 10 : ℝ)) (y : ℝ) :
    HasSecondDerivSeriesAt (sharpMeasure ε) y ∧
      pgfVal (sharpMeasure ε) y = (1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2 ∧
      pgfDerivVal (sharpMeasure ε) y = (1 / 2 - ε - ε ^ 4) + 2 * ε ^ 4 * y ∧
      pgfSecondDerivVal (sharpMeasure ε) y = 2 * ε ^ 4 := by
  have hs2 : HasSecondDerivSeriesAt (sharpMeasure ε) y := by
    rw [hasSecondDerivSeriesAt_def]
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    rw [coeff_pgfSecondDerivSeries, sharpMeasure_real_singleton hε (m + 2)]
    simp [hm]
  have h0 : (sharpMeasure ε).real {0} = 1 / 2 + ε := by
    rw [sharpMeasure_real_singleton hε 0]; simp
  have h1 : (sharpMeasure ε).real {1} = 1 / 2 - ε - ε ^ 4 := by
    rw [sharpMeasure_real_singleton hε 1]; simp
  have h2 : (sharpMeasure ε).real {2} = ε ^ 4 := by
    rw [sharpMeasure_real_singleton hε 2]; simp
  refine ⟨hs2, ?_, ?_, ?_⟩
  · rw [pgfVal_eq_tsum, tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [sharpMeasure_real_singleton hε m]
      simp only [hm.1, hm.2.1, hm.2.2, ↓reduceIte, add_zero, zero_mul]]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      h0, h1, h2, pow_zero, pow_one]
    ring
  · rw [pgfDerivVal_eq_tsum, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [sharpMeasure_real_singleton hε (m + 1)]
      simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, show m + 1 ≠ 2 by omega,
        ↓reduceIte, add_zero, zero_mul]]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      zero_add, one_add_one_eq_two, h1, h2, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one]
    ring
  · rw [pgfSecondDerivVal_eq_tsum, tsum_eq_sum (s := ({0} : Finset ℕ)) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm
      rw [sharpMeasure_real_singleton hε (m + 2)]
      simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, show m + 2 ≠ 2 by omega,
        ↓reduceIte, add_zero, zero_mul]]
    simp only [Finset.sum_singleton, zero_add, h2, Nat.cast_zero, pow_zero]
    ring

private lemma sharpMeasure_kern_and_param {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 10 : ℝ)) :
    HasSubcriticalKernel (sharpMeasure ε) (1 / ε) ∧
      1 ≤ subcritParam (sharpMeasure ε) (1 / ε) := by
  have hε_pos : 0 < ε := hε.1
  have hT_pos : 0 < 1 / ε := div_pos one_pos hε_pos
  have he4 : ε ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hε.1.le hε.2 4
  have hw1 : 0 ≤ 1 / 2 - ε - ε ^ 4 := by linarith [hε.2]
  have hkern : HasSubcriticalKernel (sharpMeasure ε) (1 / ε) := by
    refine (hasSubcriticalKernel_def _ _).mpr ⟨hT_pos, ?_, (sharpMeasure_evals hε (1 / ε)).1, ?_⟩
    · rw [sharpMeasure_real_singleton hε 0]; simp; linarith
    · intro y hy
      obtain ⟨_, hG, hG', hG''⟩ := sharpMeasure_evals hε y
      have hyε : y * ε ≤ 1 := by
        calc y * ε ≤ (1 / ε) * ε := mul_le_mul_of_nonneg_right hy.2.le hε_pos.le
          _ = 1 := div_mul_cancel₀ 1 hε_pos.ne'
      have hu : 1 / 2 ≤ pgfVal (sharpMeasure ε) y - y * pgfDerivVal (sharpMeasure ε) y := by
        rw [hG, hG']
        have hsq : ε ^ 4 * y ^ 2 ≤ ε ^ 2 := by
          calc ε ^ 4 * y ^ 2 = ε ^ 2 * (y * ε) ^ 2 := by ring
            _ ≤ ε ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (mul_nonneg hy.1 hε_pos.le) hyε 2) (sq_nonneg ε)
            _ = ε ^ 2 := by ring
        nlinarith [sq_nonneg ε, hε.2]
      have hyG : ε * (y * ε) * pgfVal (sharpMeasure ε) y ≤ 1 := by
        rw [hG]
        have h1 : (1 / 2 - ε - ε ^ 4) * (y * ε) ≤ 1 / 2 - ε - ε ^ 4 :=
          mul_le_of_le_one_right hw1 hyε
        have h2 : ε ^ 4 * y ^ 2 ≤ ε ^ 2 := by
          calc ε ^ 4 * y ^ 2 = ε ^ 2 * (y * ε) ^ 2 := by ring
            _ ≤ ε ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (mul_nonneg hy.1 hε_pos.le) hyε 2) (sq_nonneg ε)
            _ = ε ^ 2 := by ring
        have hG_le :
            ε * ((1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2) ≤
              1 / 2 + ε * (1 / 2 + ε + ε ^ 2) := by
          have :
              ε * ((1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2) =
                ε * (1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * (y * ε) + ε * (ε ^ 4 * y ^ 2) := by ring
          nlinarith [h1, h2]
        have hlt : 1 / 2 + ε * (1 / 2 + ε + ε ^ 2) ≤ 1 := by nlinarith [hε.2]
        have hG_nn : 0 ≤ (1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2 := by
          nlinarith [hy.1, hw1, pow_nonneg hε_pos.le 4]
        calc ε * (y * ε) * ((1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2)
            = (y * ε) * (ε * ((1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * y + ε ^ 4 * y ^ 2)) := by
              ring
          _ ≤ 1 * 1 := mul_le_mul hyε (hG_le.trans hlt) (mul_nonneg hε_pos.le hG_nn) zero_le_one
          _ = 1 := one_mul 1
      rw [starDisc_def, hG'']
      have hterm : y ^ 2 * pgfVal (sharpMeasure ε) y * (2 * ε ^ 4) ≤ 2 * ε := by
        have hid : y ^ 2 * pgfVal (sharpMeasure ε) y * (2 * ε ^ 4) =
            (2 * ε) * ((ε * (y * ε) * pgfVal (sharpMeasure ε) y) * (y * ε)) := by ring
        rw [hid]
        have hmul1 : (ε * (y * ε) * pgfVal (sharpMeasure ε) y) * (y * ε) ≤ 1 * 1 :=
          mul_le_mul hyG hyε (mul_nonneg hy.1 hε_pos.le) zero_le_one
        nlinarith [hε_pos]
      nlinarith [hu, hterm, hε.2]
  refine ⟨hkern, (subcritParam_ge_one_iff hkern ⟨hT_pos.le, le_rfl⟩).mpr ?_⟩
  obtain ⟨_, hG, hG', _⟩ := sharpMeasure_evals hε (1 / ε)
  rw [hG, hG']
  have hdiff :
      ((1 / ε - 2) * ((1 / 2 + ε) + (1 / 2 - ε - ε ^ 4) * (1 / ε) + ε ^ 4 * (1 / ε) ^ 2)) -
        (1 / ε) * (1 / ε - 1) * ((1 / 2 - ε - ε ^ 4) + 2 * ε ^ 4 * (1 / ε)) =
        1 - 3 * ε + ε ^ 3 := by
    field_simp [hε_pos.ne']
    ring
  nlinarith [hε.2, pow_nonneg hε_pos.le 3]

/-- **Sharpness of subcritical bounds**: for every `δ > 0`, there exists a subcritical probability
measure `μ` on `ℕ` satisfying `μ({0}) + μ({1}) < 1` and `(⋆)` (`HasCriticalTime μ tc`) such that
`voidProb μ ∈ (1 / 2, 1 / 2 + δ)`, `expectedVisits μ + expectedArrival μ ∈ (1 - δ, 1)`, and
`expectedFlux μ + expectedArrival μ ∈ (1 / 2 - δ, 1 / 2)`. -/
theorem exists_subcritical_bounds_sharp {δ : ℝ} (hδ : 0 < δ) :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (tc : ℝ),
      μ.real {0} + μ.real {1} < 1 ∧ HasCriticalTime μ tc ∧ IsSubcritical μ ∧
        voidProb μ ∈ Ioo (1 / 2) (1 / 2 + δ) ∧
        expectedVisits μ + expectedArrival μ ∈ Ioo (1 - δ) 1 ∧
        expectedFlux μ + expectedArrival μ ∈ Ioo (1 / 2 - δ) (1 / 2) := by
  let ε := min (1 / 10 : ℝ) (δ / 3)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hε : ε ∈ Ioc 0 (1 / 10 : ℝ) := ⟨hε_pos, min_le_left _ _⟩
  have hε_lt : ε < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  let μ := sharpMeasure ε
  have hprob : IsProbabilityMeasure μ := sharpMeasure_isProb hε
  have hμ0_pos : 0 < μ.real {0} := by
    rw [sharpMeasure_real_singleton hε 0]
    simp; linarith
  have hstand : μ.real {0} + μ.real {1} < 1 := by
    rw [sharpMeasure_real_singleton hε 0, sharpMeasure_real_singleton hε 1]
    simp; linarith [pow_pos hε_pos 4]
  obtain ⟨tc, hstar⟩ :=
    exists_hasCriticalTime_of_radius_eq_top hμ0_pos hstand (sharpMeasure_radius_eq_top hε)
  obtain ⟨hkern, hpar⟩ := sharpMeasure_kern_and_param hε
  have hp0_gt : 1 / 2 < voidProb μ := half_lt_voidProb_of_hasSubcriticalKernel hstand hkern hpar
  have hsub : IsSubcritical μ := by
    refine isSubcritical_of_prob_lt_top (lt_of_lt_of_le (by linarith : (0 : ℝ) < voidProb μ) ?_)
    rw [voidProb_def, visitProb_def]
    exact measureReal_mono fun ω (hω : parkingVisits ω [] = 0) ↦ by
      rw [Set.mem_ofPred_eq, hω]; exact ENat.natCast_lt_top 0
  have hp0_le : voidProb μ ≤ 1 / 2 + ε := by
    have hμ0_eq : μ.real {0} = 1 / 2 + ε := by
      rw [sharpMeasure_real_singleton hε 0]; simp
    have hμ0_real : (parkingMeasure μ).real {ω : List Bool → ℕ | ω [] = 0} = μ.real {0} := by
      conv_rhs => rw [← (measurePreserving_eval_parkingMeasure μ []).map_eq]
      simp only [measureReal_def,
        Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton 0)]
      rfl
    rw [← hμ0_eq, ← hμ0_real, voidProb_def, visitProb_def]
    refine measureReal_mono fun ω (hω : parkingVisits ω [] = 0) ↦ ?_
    have hle : (ω [] : ℕ∞) ≤ parkingVisits ω [] := by
      rw [parkingVisits_def, ← parkingVisitsTrunc_nil_zero ω]
      exact le_iSup (fun n ↦ (parkingVisitsTrunc n ω [] : ℕ∞)) 0
    rw [hω] at hle
    simpa using hle
  have hp0_lt : voidProb μ < 1 / 2 + δ := by linarith
  have hV_eq := expectedVisits_add_expectedArrival hsub
  have hF_eq := expectedFlux_add_expectedArrival hsub
  refine ⟨μ, hprob, tc, hstand, hstar, hsub, ⟨hp0_gt, hp0_lt⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2205_15932
