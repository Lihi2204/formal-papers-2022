module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.CorrelatedSleeperDefs
public import Papers.arxiv_2202_04103.CorrelatedSleeperExtractor

import PaperLib.MeasureTheory.Measure.Atomless
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic Approximation for the Correlated Sleeper Problem

Formalizes Appendix A and Proposition `prop:det app` from `arXiv:2202.04103v1`: deterministic
threshold approximation without the uniform-marginal constraint (`lem:sc approx no marg`),
atomlessness of `sourceMeasure` and exact-marginal deterministic approximation (`lem:sc approx with
marg`), the $\ell_1$-product metric `sleeperMetricSpace` on `PMF (Fin 2 × Fin 2) × PMF (Fin 2 ×
Fin 2)`, density of `sleeperDetFeasible` in `sleeperStochasticFeasible`, continuity of
`sleeperScore`, and `pStar = pStarDet` (`prop:det app`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_04103.thresholdBit`: threshold-discretized deterministic bit family.
- `Papers.arxiv_2202_04103.sleeper_det_approx_no_marg`: deterministic approximation without the
  marginal constraint (`lem:sc approx no marg`).
- `Papers.arxiv_2202_04103.nullSingletonClass_sourceMeasure`: singleton-null property of
  `sourceMeasure S`.
- `Papers.arxiv_2202_04103.sleeper_det_approx_with_marg`: deterministic approximation preserving
  the exact uniform marginal (`lem:sc approx with marg`).
- `Papers.arxiv_2202_04103.sleeperDist`, `Papers.arxiv_2202_04103.sleeperMetricSpace`:
  average $\ell_1$ distance and non-orphan `MetricSpace` on distribution pairs.
- `Papers.arxiv_2202_04103.closure_sleeperDetFeasible_eq`,
  `Papers.arxiv_2202_04103.continuous_sleeperScore`,
  `Papers.arxiv_2202_04103.pStar_eq_pStarDet`: `prop:det app`.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- : `thresholdBit`, `isMeasurableFiber_thresholdBit`,
  `sleeper_det_approx_no_marg`.
- : `nullSingletonClass_sourceMeasure`,
  `sleeper_det_approx_with_marg`.
- : `sleeperDist`, `sleeperMetricSpace`, `closure_sleeperDetFeasible_eq`,
  `continuous_sleeperScore`, `pStar_eq_pStarDet`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

section DeterministicApproxNoMarginal

/-- Threshold-discretized deterministic bit strategy outputting `0` when `(i : ℝ) / n < g₀ x`
and `1` otherwise. -/
def thresholdBit (g₀ : SourceSpace 2 → ℝ) (n : ℕ) (i : Fin n) (x : SourceSpace 2) : Fin 2 :=
  if (i : ℝ) / n < g₀ x then 0 else 1

/-- Definitional unfolding of `thresholdBit`. -/
theorem thresholdBit_def (g₀ : SourceSpace 2 → ℝ) (n : ℕ) (i : Fin n) :
    thresholdBit g₀ n i = fun x ↦ if (i : ℝ) / n < g₀ x then 0 else 1 := by rfl

/-- Pointwise evaluation of `thresholdBit`. -/
@[simp, grind =] theorem thresholdBit_apply (g₀ : SourceSpace 2 → ℝ) (n : ℕ) (i : Fin n)
    (x : SourceSpace 2) :
    thresholdBit g₀ n i x = if (i : ℝ) / n < g₀ x then 0 else 1 := by rfl

/-- Fiber-measurability of `thresholdBit g₀ n i` when `g₀` is strictly measurable. -/
theorem isMeasurableFiber_thresholdBit {g₀ : SourceSpace 2 → ℝ} (hg₀ : Measurable g₀)
    (n : ℕ) (i : Fin n) : IsMeasurableFiber (thresholdBit g₀ n i) := by
  rw [isMeasurableFiber_iff]
  intro b
  by_cases hb : b = 0
  · subst hb
    have hset : {x : SourceSpace 2 | thresholdBit g₀ n i x = 0} =
        g₀ ⁻¹' Set.Ioi ((i : ℝ) / n) := by
      ext x; by_cases h : (i : ℝ) / n < g₀ x <;> simp [h]
    exact hset ▸ hg₀ measurableSet_Ioi
  · have hb1 : b = 1 := by omega
    subst hb1
    have hset : {x : SourceSpace 2 | thresholdBit g₀ n i x = 1} =
        g₀ ⁻¹' Set.Iic ((i : ℝ) / n) := by
      ext x; by_cases h : (i : ℝ) / n < g₀ x <;> simp [h, not_lt.mp]
    exact hset ▸ hg₀ measurableSet_Iic

private lemma threshold_avg_approx (n : ℕ) (hn : 0 < n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (b : Fin 2) :
    0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
        (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = b then (1 : ℝ) else 0) ∧
    (1 / (n : ℝ)) * ∑ i : Fin n,
        (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = b then (1 : ℝ) else 0) ≤ 1 ∧
    |(1 / (n : ℝ)) * ∑ i : Fin n,
        (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = b then (1 : ℝ) else 0) -
        (if b = 0 then r else 1 - r)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum0 : ∑ i : Fin n,
      (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = 0 then (1 : ℝ) else 0) =
      (Nat.ceil ((n : ℝ) * r) : ℝ) := by
    have hite : ∀ i : Fin n,
        (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = 0 then (1 : ℝ) else 0) =
          if (i : ℝ) / n < r then 1 else 0 := fun i ↦ by
      by_cases h : (i : ℝ) / n < r <;> simp [h]
    simp_rw [hite, Finset.sum_boole]
    congr 1
    have hceil_le : Nat.ceil ((n : ℝ) * r) ≤ n := Nat.ceil_le.mpr (by nlinarith)
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h)
      ?_).trans (Finset.card_range _)
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range, Nat.lt_ceil, mul_comm]
      exact (div_lt_iff₀ hn_pos).mp hi.2
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨j, lt_of_lt_of_le hj hceil_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (div_lt_iff₀ hn_pos).mpr (mul_comm (n : ℝ) r ▸ Nat.lt_ceil.mp hj)
  have havg0_lo : r ≤ (1 / (n : ℝ)) * (Nat.ceil ((n : ℝ) * r) : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm r (n : ℝ)]
    exact Nat.le_ceil _
  have havg0_hi : (1 / (n : ℝ)) * (Nat.ceil ((n : ℝ) * r) : ℝ) ≤ r + 1 / (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos, add_mul, inv_mul_cancel₀ hn_pos.ne',
      mul_comm r (n : ℝ)]
    exact (Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hr0)).le
  have havg0_le1 : (1 / (n : ℝ)) * (Nat.ceil ((n : ℝ) * r) : ℝ) ≤ 1 := by
    rw [one_div, inv_mul_eq_div, div_le_one hn_pos]
    exact_mod_cast Nat.ceil_le.mpr (by nlinarith)
  by_cases hb : b = 0
  · subst hb
    rw [hsum0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact ⟨le_trans hr0 havg0_lo, havg0_le1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hb1 : b = 1 := by omega
    subst hb1
    have hsum1 : ∑ i : Fin n,
        (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = 1 then (1 : ℝ) else 0) =
        (n : ℝ) - (Nat.ceil ((n : ℝ) * r) : ℝ) := by
      have hite : ∀ i : Fin n,
          (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = 1 then (1 : ℝ) else 0) =
            1 - (if (if (i : ℝ) / n < r then (0 : Fin 2) else 1) = 0 then (1 : ℝ) else 0) :=
        fun i ↦ by by_cases h : (i : ℝ) / n < r <;> simp [h]
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum0]
    rw [hsum1, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have heq : (1 / (n : ℝ)) * ((n : ℝ) - (Nat.ceil ((n : ℝ) * r) : ℝ)) =
        1 - (1 / (n : ℝ)) * (Nat.ceil ((n : ℝ) * r) : ℝ) := by
      field_simp [hn_pos.ne']
    rw [heq]
    exact ⟨sub_nonneg.mpr havg0_le1, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma integrable_finset_sum_src {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_src {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    rw [integral_add hf_a (integrable_finset_sum_src μ s hf_s), ih hf_s]

private lemma measurePreserving_pair_det {i j : Fin 3} (hij : i ≠ j) :
    MeasurePreserving (fun x : SourceSpace 3 ↦ ![x i, x j])
      (sourceMeasure 3) (sourceMeasure 2) := by
  let e : Fin 2 ↪ Fin 3 :=
    ⟨![i, j], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  rw [sourceMeasure_def, sourceMeasure_def]
  convert TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin 3 ↦ (volume : Measure unitInterval)) e using 1
  ext x k; fin_cases k <;> rfl

private lemma pmfL1Dist_det_approx_of_proj {pA : SourceSpace 2 → PMF (Fin 2)}
    {g₀ : SourceSpace 2 → ℝ} (hg₀_meas : Measurable g₀)
    (hg₀_range : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ 1)
    (hg₀_ae : g₀ =ᵐ[sourceMeasure 2] fun x ↦ (pA x 0).toReal)
    {n : ℕ} (hn : 0 < n) {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (hmp₁ : MeasurePreserving π₁ (sourceMeasure 3) (sourceMeasure 2))
    (hmp₂ : MeasurePreserving π₂ (sourceMeasure 3) (sourceMeasure 2))
    (qP qD : PMF (Fin 2 × Fin 2))
    (hqP : ∀ b₁ b₂ : Fin 2, (qP (b₁, b₂)).toReal =
      ∫ y : SourceSpace 3, (pA (π₁ y) b₁).toReal * (pA (π₂ y) b₂).toReal ∂(sourceMeasure 3))
    (hqD : ∀ b₁ b₂ : Fin 2, (qD (b₁, b₂)).toReal =
      (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n × Fin n,
        ∫ y : SourceSpace 3,
          (if thresholdBit g₀ n u.1 (π₁ y) = b₁ then (1 : ℝ) else 0) *
            (if thresholdBit g₀ n u.2 (π₂ y) = b₂ then (1 : ℝ) else 0) ∂(sourceMeasure 3)) :
    InformationTheory.pmfL1Dist qP qD ≤ 8 / (n : ℝ) := by
  have hae_rep : ∀ b : Fin 2,
      (fun x : SourceSpace 2 ↦ (pA x b).toReal) =ᵐ[sourceMeasure 2]
        fun x ↦ if b = 0 then g₀ x else 1 - g₀ x := by
    intro b
    filter_upwards [hg₀_ae] with x hx
    fin_cases b
    · simpa using hx.symm
    · have hsum := (pA x).sum_toReal_eq_one
      rw [Fin.sum_univ_two] at hsum
      simp [← hx, ← hsum]
  have hbit_meas : ∀ (i : Fin n) (π : SourceSpace 3 → SourceSpace 2), Measurable π →
      ∀ b : Fin 2, Measurable (fun y : SourceSpace 3 ↦
        if thresholdBit g₀ n i (π y) = b then (1 : ℝ) else 0) := fun i π hπ b ↦ by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact hπ ((isMeasurableFiber_iff _).mp (isMeasurableFiber_thresholdBit hg₀_meas n i) b)
  have hpoint : ∀ b₁ b₂ : Fin 2, |(qP (b₁, b₂)).toReal - (qD (b₁, b₂)).toReal| ≤ 2 / (n : ℝ) := by
    intro b₁ b₂
    let f₁ : SourceSpace 3 → ℝ := fun y ↦ if b₁ = 0 then g₀ (π₁ y) else 1 - g₀ (π₁ y)
    let f₂ : SourceSpace 3 → ℝ := fun y ↦ if b₂ = 0 then g₀ (π₂ y) else 1 - g₀ (π₂ y)
    let d₁ : SourceSpace 3 → ℝ := fun y ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, (if thresholdBit g₀ n i (π₁ y) = b₁ then (1 : ℝ) else 0)
    let d₂ : SourceSpace 3 → ℝ := fun y ↦
      (1 / (n : ℝ)) * ∑ j : Fin n, (if thresholdBit g₀ n j (π₂ y) = b₂ then (1 : ℝ) else 0)
    have hqP_eq : (qP (b₁, b₂)).toReal = ∫ y : SourceSpace 3, f₁ y * f₂ y ∂(sourceMeasure 3) := by
      rw [hqP]
      refine integral_congr_ae ?_
      filter_upwards [hmp₁.quasiMeasurePreserving.ae (hae_rep b₁),
        hmp₂.quasiMeasurePreserving.ae (hae_rep b₂)] with y hy₁ hy₂
      dsimp only [f₁, f₂]
      rw [hy₁, hy₂]
    have hqD_eq : (qD (b₁, b₂)).toReal = ∫ y : SourceSpace 3, d₁ y * d₂ y ∂(sourceMeasure 3) := by
      rw [hqD]
      have hint_u : ∀ u ∈ (Finset.univ : Finset (Fin n × Fin n)), Integrable
          (fun y : SourceSpace 3 ↦
            (if thresholdBit g₀ n u.1 (π₁ y) = b₁ then (1 : ℝ) else 0) *
              (if thresholdBit g₀ n u.2 (π₂ y) = b₂ then (1 : ℝ) else 0)) (sourceMeasure 3) := by
        intro u _
        refine Integrable.of_bound
          (((hbit_meas u.1 π₁ hmp₁.measurable b₁).mul
            (hbit_meas u.2 π₂ hmp₂.measurable b₂)).aestronglyMeasurable)
          1 (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs]
        split_ifs <;> norm_num
      rw [← integral_finset_sum_src (sourceMeasure 3) Finset.univ hint_u, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [d₁, d₂]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [mul_mul_mul_comm, ← sq, div_pow, one_pow, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hfb : ∀ (b : Fin 2) (π : SourceSpace 3 → SourceSpace 2) (y : SourceSpace 3),
        0 ≤ (if b = 0 then g₀ (π y) else 1 - g₀ (π y)) ∧
          (if b = 0 then g₀ (π y) else 1 - g₀ (π y)) ≤ 1 := fun b π y ↦ by
      have hr := hg₀_range (π y)
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hint_f : Integrable (fun y : SourceSpace 3 ↦ f₁ y * f₂ y) (sourceMeasure 3) := by
      have hf1m : Measurable f₁ := by
        dsimp only [f₁]; split_ifs
        · exact hg₀_meas.comp hmp₁.measurable
        · exact measurable_const.sub (hg₀_meas.comp hmp₁.measurable)
      have hf2m : Measurable f₂ := by
        dsimp only [f₂]; split_ifs
        · exact hg₀_meas.comp hmp₂.measurable
        · exact measurable_const.sub (hg₀_meas.comp hmp₂.measurable)
      refine Integrable.of_bound (hf1m.mul hf2m).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
      have h1 := hfb b₁ π₁ y
      have h2 := hfb b₂ π₂ y
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
    have hint_d : Integrable (fun y : SourceSpace 3 ↦ d₁ y * d₂ y) (sourceMeasure 3) := by
      have hd1m : Measurable d₁ := measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦ hbit_meas i π₁ hmp₁.measurable b₁)
      have hd2m : Measurable d₂ := measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ hbit_meas j π₂ hmp₂.measurable b₂)
      refine Integrable.of_bound (hd1m.mul hd2m).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
      have h1 := threshold_avg_approx n hn (hg₀_range (π₁ y)).1 (hg₀_range (π₁ y)).2 b₁
      have h2 := threshold_avg_approx n hn (hg₀_range (π₂ y)).1 (hg₀_range (π₂ y)).2 b₂
      dsimp only [d₁, d₂]; simp only [thresholdBit_apply]
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact (mul_le_mul h1.2.1 h2.2.1 h2.1 zero_le_one).trans_eq (one_mul 1)
    rw [hqP_eq, hqD_eq, ← integral_sub hint_f hint_d]
    calc |∫ y : SourceSpace 3, (f₁ y * f₂ y - d₁ y * d₂ y) ∂(sourceMeasure 3)|
        ≤ ∫ y : SourceSpace 3, |f₁ y * f₂ y - d₁ y * d₂ y| ∂(sourceMeasure 3) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : SourceSpace 3, (2 / (n : ℝ)) ∂(sourceMeasure 3) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun y ↦ ?_)
          have h1 := threshold_avg_approx n hn (hg₀_range (π₁ y)).1 (hg₀_range (π₁ y)).2 b₁
          have h2 := threshold_avg_approx n hn (hg₀_range (π₂ y)).1 (hg₀_range (π₂ y)).2 b₂
          have hf1_bd := hfb b₁ π₁ y
          have hd1_err : |f₁ y - d₁ y| ≤ 1 / (n : ℝ) := by
            dsimp only [f₁, d₁]; simp only [thresholdBit_apply]; rw [abs_sub_comm]; exact h1.2.2
          have hd2_err : |f₂ y - d₂ y| ≤ 1 / (n : ℝ) := by
            dsimp only [f₂, d₂]; simp only [thresholdBit_apply]; rw [abs_sub_comm]; exact h2.2.2
          have hd2_nn : 0 ≤ d₂ y := by
            dsimp only [d₂]; simp only [thresholdBit_apply]; exact h2.1
          have hd2_le1 : d₂ y ≤ 1 := by
            dsimp only [d₂]; simp only [thresholdBit_apply]; exact h2.2.1
          calc |f₁ y * f₂ y - d₁ y * d₂ y|
              = |f₁ y * (f₂ y - d₂ y) + (f₁ y - d₁ y) * d₂ y| := by ring_nf
            _ ≤ |f₁ y * (f₂ y - d₂ y)| + |(f₁ y - d₁ y) * d₂ y| := abs_add_le _ _
            _ = |f₁ y| * |f₂ y - d₂ y| + |f₁ y - d₁ y| * |d₂ y| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * (1 / (n : ℝ)) + (1 / (n : ℝ)) * 1 := by
                rw [abs_of_nonneg hf1_bd.1, abs_of_nonneg hd2_nn]
                exact add_le_add (mul_le_mul hf1_bd.2 hd2_err (abs_nonneg _) zero_le_one)
                  (mul_le_mul hd1_err hd2_le1 hd2_nn (by positivity))
            _ = 2 / (n : ℝ) := by ring
      _ = 2 / (n : ℝ) := by simp
  rw [InformationTheory.pmfL1Dist_def, Fintype.sum_prod_type]
  calc ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, |(qP (b₁, b₂)).toReal - (qD (b₁, b₂)).toReal|
      ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (2 / (n : ℝ)) :=
        Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ hpoint b₁ b₂
    _ = 8 / (n : ℝ) := by simp; ring

/-- **Lemma `lem:sc approx no marg`**: any measurable stochastic strategy `pA` can be
approximated arbitrarily well in $\ell_1$ simultaneously in both `sleeperDist1` and `sleeperDist2`
by a fiber-measurable deterministic strategy `f`. -/
theorem sleeper_det_approx_no_marg (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : SourceSpace 2 → Fin 2) (hf : IsMeasurableFiber f),
      InformationTheory.pmfL1Dist (sleeperDist1 pA hpA)
          (sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ ε ∧
      InformationTheory.pmfL1Dist (sleeperDist2 pA hpA)
          (sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 8)
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hn_eps : 8 / (n : ℝ) ≤ ε := by
    calc 8 / (n : ℝ) = 8 * (1 / ((m : ℝ) + 1)) := by simp [n]; ring
      _ ≤ 8 * (ε / 8) := by gcongr
      _ = ε := by ring
  have hpA0 : AEMeasurable (fun x : SourceSpace 2 ↦ (pA x 0).toReal) (sourceMeasure 2) :=
    ((isMeasurableSleeperStrategy_iff pA).mp hpA 0).ennreal_toReal
  let g : SourceSpace 2 → ℝ := hpA0.mk (fun x ↦ (pA x 0).toReal)
  let g₀ : SourceSpace 2 → ℝ := fun x ↦ max 0 (min 1 (g x))
  have hg₀_meas : Measurable g₀ :=
    measurable_const.max (measurable_const.min hpA0.measurable_mk)
  have hg₀_range : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg₀_ae : g₀ =ᵐ[sourceMeasure 2] fun x ↦ (pA x 0).toReal := by
    filter_upwards [hpA0.ae_eq_mk] with x hx
    have hp0 : 0 ≤ (pA x 0).toReal := ENNReal.toReal_nonneg
    have hp1 : (pA x 0).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (pA x).coe_le_one 0)
    dsimp only [g₀, g]
    rw [← hx, min_eq_right hp1, max_eq_right hp0]
  let a₁ : Fin n → SourceSpace 2 → Fin 2 := fun i x ↦ thresholdBit g₀ n i x
  have ha₁ : ∀ i : Fin n, IsMeasurableFiber (a₁ i) :=
    fun i ↦ isMeasurableFiber_thresholdBit hg₀_meas n i
  refine ⟨extractedSleeperStrategy n hn a₁, isMeasurableFiber_extractedSleeperStrategy n hn a₁ ha₁,
    ?_, ?_⟩
  · refine (pmfL1Dist_det_approx_of_proj hg₀_meas hg₀_range hg₀_ae hn
      (measurePreserving_pair_det (by decide)) (measurePreserving_pair_det (by decide)) _ _
      (fun b₁ b₂ ↦ toReal_sleeperDist1_apply pA hpA (b₁, b₂))
      (fun b₁ b₂ ↦ sleeperDist1_det_comp_extractor n hn a₁ ha₁ b₁ b₂)).trans hn_eps
  · refine (pmfL1Dist_det_approx_of_proj hg₀_meas hg₀_range hg₀_ae hn
      (measurePreserving_pair_det (by decide)) (measurePreserving_pair_det (by decide)) _ _
      (fun b₁ b₂ ↦ toReal_sleeperDist2_apply pA hpA (b₁, b₂))
      (fun b₁ b₂ ↦ sleeperDist2_det_comp_extractor n hn a₁ ha₁ b₁ b₂)).trans hn_eps

end DeterministicApproxNoMarginal

section AtomlessSourceAndMarginalApprox

/-- Singletons have measure zero under `sourceMeasure S` for `0 < S`. -/
theorem nullSingletonClass_sourceMeasure (S : ℕ) (hS : 0 < S) :
    NullSingletonClass (sourceMeasure S) := by
  refine ⟨fun x ↦ ?_⟩
  have hpi : ({x} : Set (SourceSpace S)) = Set.univ.pi fun i ↦ {x i} := by
    ext y; simp [funext_iff]
  rw [hpi, sourceMeasure_def, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hS⟩) ?_
  rw [unitInterval.volume_apply, Set.image_singleton, Real.volume_singleton]

private lemma isAtomless_sourceMeasure (S : ℕ) (hS : 0 < S) :
    MeasureTheory.IsAtomless (sourceMeasure S) := by
  have _ : NullSingletonClass (sourceMeasure S) := nullSingletonClass_sourceMeasure S hS
  exact isAtomless_iff_nullSingletonClass.mpr ‹_›

private lemma pmfL1Dist_pure_flip_le {f₁ : SourceSpace 2 → Fin 2} (hf₁ : IsMeasurableFiber f₁)
    {Y : Set (SourceSpace 2)} (hY : MeasurableSet Y)
    {f : SourceSpace 2 → Fin 2} (hf_eq : ∀ x, x ∉ Y → f x = f₁ x)
    (hf : IsMeasurableFiber f) {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (hmp₁ : MeasurePreserving π₁ (sourceMeasure 3) (sourceMeasure 2))
    (hmp₂ : MeasurePreserving π₂ (sourceMeasure 3) (sourceMeasure 2))
    (q₁ q : PMF (Fin 2 × Fin 2))
    (hq₁ : ∀ a, q₁ a = sourceMeasure 3 {x | f₁ (π₁ x) = a.1 ∧ f₁ (π₂ x) = a.2})
    (hq : ∀ a, q a = sourceMeasure 3 {x | f (π₁ x) = a.1 ∧ f (π₂ x) = a.2}) :
    InformationTheory.pmfL1Dist q₁ q ≤ 4 * (sourceMeasure 2 Y).toReal := by
  let A₁ : Fin 2 × Fin 2 → Set (SourceSpace 3) :=
    fun a ↦ {x | f₁ (π₁ x) = a.1 ∧ f₁ (π₂ x) = a.2}
  let A : Fin 2 × Fin 2 → Set (SourceSpace 3) :=
    fun a ↦ {x | f (π₁ x) = a.1 ∧ f (π₂ x) = a.2}
  let E : Set (SourceSpace 3) := π₁ ⁻¹' Y ∪ π₂ ⁻¹' Y
  have hA₁m : ∀ a, MeasurableSet (A₁ a) := fun a ↦
    (hmp₁.measurable ((isMeasurableFiber_iff f₁).mp hf₁ a.1)).inter
      (hmp₂.measurable ((isMeasurableFiber_iff f₁).mp hf₁ a.2))
  have hAm : ∀ a, MeasurableSet (A a) := fun a ↦
    (hmp₁.measurable ((isMeasurableFiber_iff f).mp hf a.1)).inter
      (hmp₂.measurable ((isMeasurableFiber_iff f).mp hf a.2))
  have hEm : MeasurableSet E := (hmp₁.measurable hY).union (hmp₂.measurable hY)
  have hE_le : sourceMeasure 3 E ≤ 2 * sourceMeasure 2 Y :=
    (measure_union_le _ _).trans_eq <| by
      rw [hmp₁.measure_preimage hY.nullMeasurableSet, hmp₂.measure_preimage hY.nullMeasurableSet,
        two_mul]
  have hdiff1 : ∀ a, A₁ a \ A a ⊆ A₁ a ∩ E := fun a x ⟨hx₁, hx⟩ ↦ ⟨hx₁, by_contra fun hxE ↦ by
    simp only [E, Set.mem_union, Set.mem_preimage, not_or] at hxE
    exact hx ⟨(hf_eq _ hxE.1).trans hx₁.1, (hf_eq _ hxE.2).trans hx₁.2⟩⟩
  have hdiff2 : ∀ a, A a \ A₁ a ⊆ A a ∩ E := fun a x ⟨hx, hx₁⟩ ↦ ⟨hx, by_contra fun hxE ↦ by
    simp only [E, Set.mem_union, Set.mem_preimage, not_or] at hxE
    exact hx₁ ⟨(hf_eq _ hxE.1).symm.trans hx.1, (hf_eq _ hxE.2).symm.trans hx.2⟩⟩
  have hsum_disj : ∀ (B : Fin 2 × Fin 2 → Set (SourceSpace 3)),
      (∀ a, MeasurableSet (B a)) → (∀ a b, a ≠ b → Disjoint (B a) (B b)) →
      ∑ a : Fin 2 × Fin 2, (sourceMeasure 3 (B a ∩ E)).toReal ≤ 2 * (sourceMeasure 2 Y).toReal := by
    intro B hBm hBdisj
    have hdisj_inter :
        (↑(Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint
          (fun a ↦ B a ∩ E) := fun a _ b _ hab ↦
      (hBdisj a b hab).mono Set.inter_subset_left Set.inter_subset_left
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ← measure_biUnion_finset hdisj_inter fun a _ ↦ (hBm a).inter hEm]
    calc (sourceMeasure 3 (⋃ a ∈ Finset.univ, B a ∩ E)).toReal
        ≤ (sourceMeasure 3 E).toReal := ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right))
      _ ≤ (2 * sourceMeasure 2 Y).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hE_le
      _ = 2 * (sourceMeasure 2 Y).toReal := by rw [ENNReal.toReal_mul]; norm_num
  have hB₁_disj : ∀ a b, a ≠ b → Disjoint (A₁ a) (A₁ b) := fun a b hab ↦
    Set.disjoint_left.mpr fun x ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
      hab (Prod.ext (ha1.symm.trans hb1) (ha2.symm.trans hb2))
  have hB_disj : ∀ a b, a ≠ b → Disjoint (A a) (A b) := fun a b hab ↦
    Set.disjoint_left.mpr fun x ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
      hab (Prod.ext (ha1.symm.trans hb1) (ha2.symm.trans hb2))
  have hdiff_le : ∀ (U V : Set (SourceSpace 3)), U \ V ⊆ U ∩ E →
      (sourceMeasure 3 U).toReal - (sourceMeasure 3 V).toReal ≤
        (sourceMeasure 3 (U ∩ E)).toReal := fun U V hUV ↦ by
    have hle : sourceMeasure 3 U ≤ sourceMeasure 3 V + sourceMeasure 3 (U \ V) :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ V <;> simp [h, hx]).trans (measure_union_le _ _)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (sourceMeasure 3) _, measure_ne_top (sourceMeasure 3) _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top (sourceMeasure 3) _)
      (measure_ne_top (sourceMeasure 3) _)] at h1
    linarith [ENNReal.toReal_mono (measure_ne_top (sourceMeasure 3) _) (measure_mono hUV)]
  have hterm : ∀ a, |(q₁ a).toReal - (q a).toReal| ≤
      (sourceMeasure 3 (A₁ a ∩ E)).toReal + (sourceMeasure 3 (A a ∩ E)).toReal := fun a ↦ by
    rw [hq₁ a, hq a]
    exact abs_le.mpr
      ⟨by linarith [hdiff_le (A a) (A₁ a) (hdiff2 a),
          ENNReal.toReal_nonneg (a := sourceMeasure 3 (A₁ a ∩ E))],
       by linarith [hdiff_le (A₁ a) (A a) (hdiff1 a),
          ENNReal.toReal_nonneg (a := sourceMeasure 3 (A a ∩ E))]⟩
  rw [InformationTheory.pmfL1Dist_def]
  calc ∑ a : Fin 2 × Fin 2, |(q₁ a).toReal - (q a).toReal|
      ≤ ∑ a : Fin 2 × Fin 2,
          ((sourceMeasure 3 (A₁ a ∩ E)).toReal + (sourceMeasure 3 (A a ∩ E)).toReal) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : Fin 2 × Fin 2, (sourceMeasure 3 (A₁ a ∩ E)).toReal) +
          (∑ a : Fin 2 × Fin 2, (sourceMeasure 3 (A a ∩ E)).toReal) := Finset.sum_add_distrib
    _ ≤ 2 * (sourceMeasure 2 Y).toReal + 2 * (sourceMeasure 2 Y).toReal :=
        add_le_add (hsum_disj A₁ hA₁m hB₁_disj) (hsum_disj A hAm hB_disj)
    _ = 4 * (sourceMeasure 2 Y).toReal := by ring

private lemma flip_marginal_eq_uniform {f₁ : SourceSpace 2 → Fin 2} (hf₁ : IsMeasurableFiber f₁)
    (b₀ : Fin 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_half : (sleeperMarginal (fun x ↦ PMF.pure (f₁ x))
      hf₁.isMeasurableSleeperStrategy b₀).toReal - t = 1 / 2) :
    ∃ (f : SourceSpace 2 → Fin 2) (hf : IsMeasurableFiber f),
      sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy =
        PMF.uniformFintype (Fin 2) ∧
      InformationTheory.pmfL1Dist
          (sleeperDist1 (fun x ↦ PMF.pure (f₁ x)) hf₁.isMeasurableSleeperStrategy)
          (sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ 4 * t ∧
      InformationTheory.pmfL1Dist
          (sleeperDist2 (fun x ↦ PMF.pure (f₁ x)) hf₁.isMeasurableSleeperStrategy)
          (sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ 4 * t := by
  classical
  let _ : MeasureTheory.IsAtomless (sourceMeasure 2) := isAtomless_sourceMeasure 2 (by decide)
  let b₁ : Fin 2 := 1 - b₀
  have hb_ne : b₁ ≠ b₀ := by fin_cases b₀ <;> decide
  have hm_eq : sourceMeasure 2 {x | f₁ x = b₀} =
      sleeperMarginal (fun x ↦ PMF.pure (f₁ x)) hf₁.isMeasurableSleeperStrategy b₀ :=
    (sleeperMarginal_pure hf₁ b₀).symm
  have ht_le : ENNReal.ofReal t ≤ sourceMeasure 2 {x | f₁ x = b₀} := by
    rw [hm_eq, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Y, hY_meas, hY_sub, hY_eq⟩ := MeasureTheory.IsAtomless.exists_subset_measure_eq
    ((isMeasurableFiber_iff f₁).mp hf₁ b₀) ht_le
  let f : SourceSpace 2 → Fin 2 := fun x ↦ if x ∈ Y then b₁ else f₁ x
  have hf_eq : ∀ x, x ∉ Y → f x = f₁ x := fun x hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hf : IsMeasurableFiber f := by
    rw [isMeasurableFiber_iff]
    intro a
    have hset : {x : SourceSpace 2 | f x = a} =
        (Y ∩ {x | b₁ = a}) ∪ (Yᶜ ∩ {x | f₁ x = a}) := by
      ext x; by_cases hx : x ∈ Y <;> simp [f, hx]
    rw [hset]
    refine (hY_meas.inter ?_).union (hY_meas.compl.inter ((isMeasurableFiber_iff f₁).mp hf₁ a))
    by_cases ha : b₁ = a <;> simp [ha]
  have hmarg : sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy =
      PMF.uniformFintype (Fin 2) := by
    have hb0_set : {x : SourceSpace 2 | f x = b₀} = {x | f₁ x = b₀} \ Y := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, f]
      by_cases hx : x ∈ Y
      · simp [hx, hb_ne]
      · simp [hx]
    have hb0_val : sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy b₀ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [sleeperMarginal_pure hf b₀, hb0_set,
        measure_sdiff hY_sub hY_meas.nullMeasurableSet (measure_ne_top _ _), hm_eq, hY_eq,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← ENNReal.ofReal_sub _ ht0, ht_half,
        one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hsum1 : sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy b₀ +
        sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy b₁ = 1 := by
      have htot := (tsum_fintype (sleeperMarginal (fun x ↦ PMF.pure (f x))
        hf.isMeasurableSleeperStrategy)).symm.trans
          (sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy).tsum_coe
      fin_cases b₀ <;> [simpa [b₁, Fin.sum_univ_two] using htot;
        simpa [b₁, Fin.sum_univ_two, add_comm] using htot]
    have hb1_val : sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy b₁ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [hb0_val] at hsum1
      rw [← ENNReal.inv_two_add_inv_two] at hsum1
      exact (ENNReal.add_right_inj (by norm_num)).mp hsum1
    ext a
    rw [PMF.uniformFintype_apply, Fintype.card_fin]
    have ha : a = b₀ ∨ a = b₁ := by fin_cases b₀ <;> fin_cases a <;> simp [b₁]
    rcases ha with rfl | rfl
    · exact hb0_val
    · exact hb1_val
  have hY_toReal : (sourceMeasure 2 Y).toReal = t := by
    rw [hY_eq, ENNReal.toReal_ofReal ht0]
  refine ⟨f, hf, hmarg, ?_, ?_⟩
  · have hle := pmfL1Dist_pure_flip_le hf₁ hY_meas hf_eq hf
      (measurePreserving_pair_det (by decide)) (measurePreserving_pair_det (by decide))
      _ _ (sleeperDist1_pure hf₁) (sleeperDist1_pure hf)
    simpa [hY_toReal] using hle
  · have hle := pmfL1Dist_pure_flip_le hf₁ hY_meas hf_eq hf
      (measurePreserving_pair_det (by decide)) (measurePreserving_pair_det (by decide))
      _ _ (sleeperDist2_pure hf₁) (sleeperDist2_pure hf)
    simpa [hY_toReal] using hle

/-- **Lemma `lem:sc approx with marg`**: any feasible pair `(p₁, p₂) ∈ sleeperStochasticFeasible`
can be approximated arbitrarily closely in the average $\ell_1$ metric by a pair
`(q₁, q₂) ∈ sleeperDetFeasible` satisfying the exact uniform-marginal constraint. -/
theorem sleeper_det_approx_with_marg {p₁ p₂ : PMF (Fin 2 × Fin 2)}
    (hp : (p₁, p₂) ∈ sleeperStochasticFeasible) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q₁ q₂ : PMF (Fin 2 × Fin 2)), (q₁, q₂) ∈ sleeperDetFeasible ∧
      (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p₁ q₁ +
        (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p₂ q₂ ≤ ε := by
  rw [mem_sleeperStochasticFeasible_iff] at hp
  rcases hp with ⟨pA, hpA, hp1, hp2, hm⟩
  dsimp only at hp1 hp2
  obtain ⟨f₁, hf₁, h1_no, h2_no⟩ := sleeper_det_approx_no_marg pA hpA (by linarith : 0 < ε / 3)
  let m₁ := sleeperMarginal (fun x ↦ PMF.pure (f₁ x)) hf₁.isMeasurableSleeperStrategy
  have hmarg_dist : InformationTheory.pmfL1Dist m₁ (PMF.uniformFintype (Fin 2)) ≤ ε / 3 := by
    have hle := pmfL1Dist_map_fst_le
      (sleeperDist1 (fun x ↦ PMF.pure (f₁ x)) hf₁.isMeasurableSleeperStrategy)
      (sleeperDist1 pA hpA)
    rw [map_fst_sleeperDist1, map_fst_sleeperDist1, hm] at hle
    exact hle.trans (by rw [InformationTheory.pmfL1Dist_comm]; exact h1_no)
  let ν : ℝ := (m₁ 0).toReal - 1 / 2
  have hm1_val : (m₁ 1).toReal = 1 / 2 - ν := by
    have hsum : (m₁ 0).toReal + (m₁ 1).toReal = 1 := by
      have htot := (tsum_fintype m₁).symm.trans m₁.tsum_coe
      have htr := congrArg ENNReal.toReal htot
      rw [Fin.sum_univ_two, ENNReal.toReal_add (m₁.apply_ne_top 0) (m₁.apply_ne_top 1),
        ENNReal.toReal_one] at htr
      exact htr
    dsimp [ν]; linarith
  have hnu_bound : |ν| ≤ ε / 6 := by
    have hexp : InformationTheory.pmfL1Dist m₁ (PMF.uniformFintype (Fin 2)) = 2 * |ν| := by
      rw [InformationTheory.pmfL1Dist_def, Fin.sum_univ_two, PMF.uniformFintype_apply,
        PMF.uniformFintype_apply, Fintype.card_fin]
      have hhalf : (((2 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
      have hm0 : (m₁ 0).toReal - (1 / 2 : ℝ) = ν := rfl
      have hm1 : (m₁ 1).toReal - (1 / 2 : ℝ) = -ν := by linarith [hm1_val]
      rw [hhalf, hm0, hm1, abs_neg, two_mul]
    linarith [hexp, hmarg_dist]
  have hfinish : ∀ (b₀ : Fin 2) (t : ℝ), 0 ≤ t → t ≤ ε / 6 → (m₁ b₀).toReal - t = 1 / 2 →
      ∃ (q₁ q₂ : PMF (Fin 2 × Fin 2)), (q₁, q₂) ∈ sleeperDetFeasible ∧
        (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p₁ q₁ +
          (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p₂ q₂ ≤ ε := by
    intro b₀ t ht0 ht_le ht_half
    obtain ⟨f, hf, hmarg, h1_fl, h2_fl⟩ := flip_marginal_eq_uniform hf₁ b₀ ht0 ht_half
    refine ⟨sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy,
      sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy,
      (mem_sleeperDetFeasible_iff _).mpr ⟨f, hf, rfl, rfl, hmarg⟩, ?_⟩
    have hd1 : InformationTheory.pmfL1Dist p₁
        (sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ ε := by
      rw [← hp1]
      exact (InformationTheory.pmfL1Dist_triangle _ _ _).trans (by linarith [h1_no, h1_fl, ht_le])
    have hd2 : InformationTheory.pmfL1Dist p₂
        (sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy) ≤ ε := by
      rw [← hp2]
      exact (InformationTheory.pmfL1Dist_triangle _ _ _).trans (by linarith [h2_no, h2_fl, ht_le])
    linarith
  rcases le_or_gt 0 ν with hν | hν
  · exact hfinish 0 ν hν (by simpa [abs_of_nonneg hν] using hnu_bound) (by dsimp [ν]; ring)
  · exact hfinish 1 (-ν) (by linarith) (by simpa [abs_of_neg hν] using hnu_bound)
      (by linarith [hm1_val])

end AtomlessSourceAndMarginalApprox

section MetricAndPropDetApp

/-- Average $\ell_1$ metric on pairs of two-round outcome distributions
`PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)`. -/
def sleeperDist (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.1 q.1 +
    (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.2 q.2

/-- Definitional unfolding of `sleeperDist`. -/
theorem sleeperDist_def (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    sleeperDist p q = (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.1 q.1 +
      (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.2 q.2 := by rfl

/-- Pointwise formula for `sleeperDist`. -/
@[simp, grind =] theorem sleeperDist_apply
    (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    sleeperDist p q = (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.1 q.1 +
      (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.2 q.2 := by rfl

/-- Reflexivity of `sleeperDist`. -/
theorem sleeperDist_self (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    sleeperDist p p = 0 := by simp

/-- Symmetry of `sleeperDist`. -/
theorem sleeperDist_comm (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    sleeperDist p q = sleeperDist q p := by
  simp [InformationTheory.pmfL1Dist_comm]

/-- Nonnegativity of `sleeperDist`. -/
theorem sleeperDist_nonneg (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    0 ≤ sleeperDist p q := by
  rw [sleeperDist_def]
  exact add_nonneg (mul_nonneg (by norm_num) (InformationTheory.pmfL1Dist_nonneg _ _))
    (mul_nonneg (by norm_num) (InformationTheory.pmfL1Dist_nonneg _ _))

/-- Triangle inequality for `sleeperDist`. -/
theorem sleeperDist_triangle (p q r : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    sleeperDist p r ≤ sleeperDist p q + sleeperDist q r := by
  simp only [sleeperDist_def]
  linarith [InformationTheory.pmfL1Dist_triangle p.1 q.1 r.1,
    InformationTheory.pmfL1Dist_triangle p.2 q.2 r.2]

/-- Identity of indiscernibles for `sleeperDist`. -/
theorem eq_of_sleeperDist_eq_zero {p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)}
    (h : sleeperDist p q = 0) : p = q := by
  rw [sleeperDist_def] at h
  have h1 := InformationTheory.pmfL1Dist_nonneg p.1 q.1
  have h2 := InformationTheory.pmfL1Dist_nonneg p.2 q.2
  have hz1 : InformationTheory.pmfL1Dist p.1 q.1 = 0 := by linarith
  have hz2 : InformationTheory.pmfL1Dist p.2 q.2 = 0 := by linarith
  exact Prod.ext (InformationTheory.pmfL1Dist_eq_zero_iff.mp hz1)
    (InformationTheory.pmfL1Dist_eq_zero_iff.mp hz2)

/-- Non-orphan `MetricSpace` structure on `PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)` induced by
`sleeperDist`. -/
@[instance_reducible]
def sleeperMetricSpace : MetricSpace (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) where
  dist := sleeperDist
  dist_self := sleeperDist_self
  dist_comm := sleeperDist_comm
  dist_triangle := sleeperDist_triangle
  toUniformSpace :=
    UniformSpace.ofDist sleeperDist sleeperDist_self sleeperDist_comm sleeperDist_triangle
  toBornology :=
    Bornology.ofDist sleeperDist sleeperDist_comm sleeperDist_triangle
  eq_of_dist_eq_zero := @eq_of_sleeperDist_eq_zero

/-- Distance under `sleeperMetricSpace` equals `sleeperDist`. -/
@[simp, grind =] theorem sleeperMetricSpace_dist
    (p q : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    @dist _ sleeperMetricSpace.toDist p q = sleeperDist p q := by rfl

/-- Closure identity $\overline{\mathcal{R}} = \overline{\mathcal{L}}$ under
`sleeperMetricSpace`. -/
theorem closure_sleeperDetFeasible_eq :
    @closure _ sleeperMetricSpace.toUniformSpace.toTopologicalSpace sleeperStochasticFeasible =
      @closure _ sleeperMetricSpace.toUniformSpace.toTopologicalSpace sleeperDetFeasible := by
  let _ : MetricSpace (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) := sleeperMetricSpace
  refine subset_antisymm (closure_minimal (fun p hp ↦ ?_) isClosed_closure)
    (closure_mono sleeperDetFeasible_subset_stochastic)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q₁, q₂, hq, hdist⟩ := sleeper_det_approx_with_marg hp (half_pos hε)
  refine ⟨(q₁, q₂), hq, ?_⟩
  rw [sleeperMetricSpace_dist, sleeperDist_def]
  exact hdist.trans_lt (half_lt_self hε)

/-- Continuity of `sleeperScore` with respect to `sleeperMetricSpace`. -/
theorem continuous_sleeperScore :
    @Continuous _ _ sleeperMetricSpace.toUniformSpace.toTopologicalSpace inferInstance
      (fun p ↦ sleeperScore p.1 p.2) := by
  let _ : MetricSpace (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) := sleeperMetricSpace
  rw [Metric.continuous_iff]
  intro q ε hε
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  rw [Real.dist_eq]
  rw [sleeperMetricSpace_dist, sleeperDist_def] at hp
  have hdiag : ∀ r s : PMF (Fin 2 × Fin 2),
      |(r (0, 0)).toReal - (s (0, 0)).toReal| + |(r (1, 1)).toReal - (s (1, 1)).toReal| ≤
        InformationTheory.pmfL1Dist r s := fun r s ↦ by
    rw [InformationTheory.pmfL1Dist_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    linarith [abs_nonneg ((r (0, 1)).toReal - (s (0, 1)).toReal),
      abs_nonneg ((r (1, 0)).toReal - (s (1, 0)).toReal)]
  have hdiff : sleeperScore p.1 p.2 - sleeperScore q.1 q.2 =
      (1 / 2 : ℝ) * (((p.1 (0, 0)).toReal - (q.1 (0, 0)).toReal) +
          ((p.1 (1, 1)).toReal - (q.1 (1, 1)).toReal)) +
        (1 / 2 : ℝ) * (((p.2 (0, 0)).toReal - (q.2 (0, 0)).toReal) +
          ((p.2 (1, 1)).toReal - (q.2 (1, 1)).toReal)) := by
    rw [sleeperScore_def, sleeperScore_def, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have hhalf : ∀ a b : ℝ, |(1 / 2 : ℝ) * (a + b)| ≤ (1 / 2 : ℝ) * (|a| + |b|) := fun a b ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have hscore : |sleeperScore p.1 p.2 - sleeperScore q.1 q.2| ≤
      (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.1 q.1 +
        (1 / 2 : ℝ) * InformationTheory.pmfL1Dist p.2 q.2 := by
    rw [hdiff]
    refine (abs_add_le _ _).trans (add_le_add ((hhalf _ _).trans ?_) ((hhalf _ _).trans ?_)) <;>
      exact mul_le_mul_of_nonneg_left (hdiag _ _) (by norm_num)
  exact hscore.trans_lt hp

private lemma csSup_closure_eq {S : Set ℝ} (hS : S.Nonempty) (hBdd : BddAbove S) :
    sSup (closure S) = sSup S := by
  have hBdd_cl : BddAbove (closure S) := by rwa [BddAbove, upperBounds_closure]
  refine le_antisymm ?_ (csSup_le_csSup hBdd_cl hS subset_closure)
  refine csSup_le hS.closure fun x hx ↦ ?_
  have hsub : closure S ⊆ Set.Iic (sSup S) :=
    closure_minimal (fun y hy ↦ le_csSup hBdd hy) isClosed_Iic
  exact hsub hx

/-- **Proposition `prop:det app`**: the stochastic optimal Correlated Sleeper value `pStar` equals
the deterministic optimal value `pStarDet`. -/
theorem pStar_eq_pStarDet : pStar = pStarDet := by
  let _ : MetricSpace (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) := sleeperMetricSpace
  let φ : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) → ℝ := fun p ↦ sleeperScore p.1 p.2
  have hdet_ne : (φ '' sleeperDetFeasible).Nonempty :=
    ⟨_, ⟨_, exampleSleeperPair_mem_detFeasible, rfl⟩⟩
  have hstoch_ne : (φ '' sleeperStochasticFeasible).Nonempty :=
    hdet_ne.mono (Set.image_mono sleeperDetFeasible_subset_stochastic)
  have hcl_eq : closure (φ '' sleeperStochasticFeasible) = closure (φ '' sleeperDetFeasible) := by
    rw [closure_image_closure_eq sleeperStochasticFeasible continuous_sleeperScore,
      closure_sleeperDetFeasible_eq,
      ← closure_image_closure_eq sleeperDetFeasible continuous_sleeperScore]
  rw [pStar_def, pStarDet_def, ← csSup_closure_eq hstoch_ne bddAbove_sleeperScore,
    ← csSup_closure_eq hdet_ne bddAbove_sleeperScore_det]
  exact congrArg sSup hcl_eq

end MetricAndPropDetApp

end Papers.arxiv_2202_04103
