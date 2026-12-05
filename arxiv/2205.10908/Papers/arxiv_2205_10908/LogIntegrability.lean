module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, "A note on the
   probabilistic stability of randomized Taylor schemes", arXiv:2205.10908,
   https://arxiv.org/abs/2205.10908, DOI: https://doi.org/10.1553/etna_vol58s101. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10908.Scheme

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrability and Continuity of Stability Functionals

Formalizes Appendix A of Tomasz Bochacik, *A note on the probabilistic stability of randomized
Taylor schemes* (`arXiv:2205.10908`), together with the continuity of $F_r$ and $G_r$.

## Main declarations

- `intervalIntegrable_log_sq_zero_one`, `intervalIntegrable_log_abs_sub_sq`,
  `intervalIntegrable_log_sq_affinePow`, `intervalIntegrable_log_affinePow`:
  square-integrability and integrability of $\ln |z_1 t^k + z_2|$ on $[0, 1]$.
- `memLp_two_log_norm_ampFactor`, `integrable_log_norm_ampFactor`:
  square-integrability of $\ln |f_{r,z}(\tau)|$ under $\tau \sim U([0, 1])$ (Lemma 1).
- `continuous_F`: continuity of $F_r$ on $\mathbb{C}$ (Lemma 2).
- `exists_delta_setIntegral_abs_log_pow_sub_lt`: uniform small-neighborhood control of
  $\int_{A_\delta} |\ln |t^k - z|| \, dt$ (Lemma 3).
- `hMap`, `H`, `G_eq_log_add_H`, `continuous_H`, `continuous_G`: continuity of $H_r$ and $G_r$ on
  $\mathbb{C}$ (Lemma 4).

## Source correspondence

- `AAM.tex` (`\label{sec:appendix}`):
  - `\label{lemma:R_AS}`, `\eqref{eq:finiteint}`: `intervalIntegrable_log_sq_affinePow`,
    `memLp_two_log_norm_ampFactor`, `integrable_log_norm_ampFactor`.
  - `\label{lemma_F}`: `continuous_F`.
  - `\label{lemma:aux}`: `exists_delta_setIntegral_abs_log_pow_sub_lt`.
  - `\label{A-cont}`, `\eqref{eq:G2}`, `\eqref{eq:h}`, `\eqref{eq:H}`: `hMap`, `H`,
    `G_eq_log_add_H`, `continuous_H`, `continuous_G`.

## Formalization notes

None in the mathematical claims of Appendix A (in `\eqref{eq:finiteint}`, line 494, the integrand
is written `\ln^2 |z_1 t^k + z_2|^2`, whereas line 498 and the rest of the proof use
`\ln^2 |z_1 t^k + z_2|`; since $\ln(|w|^2) = 2\ln|w|$, the two expressions differ only by a
constant factor of $4$).
-/

@[expose] public section

namespace Papers.arxiv_2205_10908

open MeasureTheory Filter Complex
open scoped Topology Interval

/-! ### 1. Square-Integrability of Logarithmic Factors (Lemma 1) -/

private lemma log_sq_le_sixteen_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Real.log t) ^ 2 ≤ 16 * t ^ (-(1 / 2 : ℝ)) := by
  have hlog_neg : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have hlog_inv : -Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) := by
    have ht_inv_pos : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht0 _
    have hinv_eq : -Real.log (t ^ (1 / 4 : ℝ)) = Real.log (t ^ (-(1 / 4 : ℝ))) := by
      rw [Real.rpow_neg ht0.le, Real.log_inv]
    rw [hinv_eq]
    exact (Real.log_le_sub_one_of_pos ht_inv_pos).trans (by linarith)
  have hquarter : -Real.log (t ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * (-Real.log t) := by
    rw [Real.log_rpow ht0]
    ring
  have hbound : -Real.log t ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by nlinarith [hquarter, hlog_inv]
  have hsq : (Real.log t) ^ 2 = (-Real.log t) ^ 2 := by ring
  rw [hsq]
  calc (-Real.log t) ^ 2
      ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ hlog_neg hbound 2
    _ = 16 * (t ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
    _ = 16 * t ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul ht0.le]
        norm_num

/-- `t ↦ (Real.log t) ^ 2` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_log_sq_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ 2) volume 0 1 := by
  have hint_rpow :
      IntervalIntegrable (fun t : ℝ ↦ (16 : ℝ) * t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul
      16
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hint_rpow ⊢
  refine hint_rpow.mono' (((Real.continuousOn_log.mono ?_).pow 2).aestronglyMeasurable
    measurableSet_Ioc) ?_
  · intro t ht; exact ht.1.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact log_sq_le_sixteen_rpow_neg_half ht.1 ht.2

/-- `t ↦ (Real.log |t - β|) ^ 2` is interval integrable on `[a, b]` for all `a, b, β : ℝ`. -/
theorem intervalIntegrable_log_abs_sub_sq (a b β : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log |t - β|) ^ 2) volume a b := by
  have h01 : IntervalIntegrable (fun u : ℝ ↦ (Real.log |u|) ^ 2) volume 0 1 := by
    refine intervalIntegrable_log_sq_zero_one.congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    rw [abs_of_pos hu.1]
  have hext : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun u : ℝ ↦ (Real.log |u|) ^ 2) volume 0 c := by
    intro c hc
    by_cases hc1 : c ≤ 1
    · refine h01.mono_set ?_
      rw [Set.uIcc_of_le hc, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc_right hc1
    · have hc1' : 1 ≤ c := le_of_not_ge hc1
      have h1c : IntervalIntegrable (fun u : ℝ ↦ (Real.log |u|) ^ 2) volume 1 c := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hc1']
        exact (ContinuousOn.log continuous_abs.continuousOn
          fun u hu ↦ abs_ne_zero.mpr (by linarith [hu.1])).pow 2
      exact h01.trans h1c
  have hall : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ (Real.log |u|) ^ 2) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hext c hc
    · have hpos : IntervalIntegrable (fun u : ℝ ↦ (Real.log |-u|) ^ 2) volume (-0) (-(-c)) :=
        (IntervalIntegrable.iff_comp_neg).mp (hext (-c) (neg_nonneg.mpr hc))
      rw [neg_zero, neg_neg] at hpos
      refine hpos.congr fun u _ ↦ ?_
      simp only [abs_neg]
  have hshift := (hall (a - β)).symm.trans (hall (b - β))
  simpa [sub_eq_add_neg] using hshift.comp_sub_right β

private lemma intervalIntegrable_log_abs_sq (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log |t|) ^ 2) volume a b := by
  simpa using intervalIntegrable_log_abs_sub_sq a b 0

private lemma sub_mul_geom_sum_eq (t β : ℝ) (k : ℕ) :
    (t - β) * ∑ j ∈ Finset.range k, t ^ j * β ^ (k - 1 - j) = t ^ k - β ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, t ^ j * β ^ (k + 1 - 1 - j) =
        β * ∑ j ∈ Finset.range k, t ^ j * β ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at hsplit ⊢
    rw [mul_add, hsplit, ← mul_assoc, mul_comm (t - β) β, mul_assoc, ih]
    ring

/-- For `k ≥ 1` and `(z₁, z₂) ≠ (0, 0)`, `t ↦ (Real.log ‖z₁ * t^k + z₂‖)^2` is
interval integrable on `[0, 1]` (`eq:finiteint` in Lemma 1). -/
theorem intervalIntegrable_log_sq_affinePow {k : ℕ} (hk : 1 ≤ k) {z₁ z₂ : ℂ}
    (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖) ^ 2) volume 0 1 := by
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    have hz₂ : z₂ ≠ 0 := hz.resolve_left (fun h ↦ h rfl)
    simp only [zero_mul, zero_add]
    exact intervalIntegrable_const
  · have hpos_z₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    let q : ℂ := -(z₂ / z₁)
    have hfactor (t : ℝ) :
        ‖z₁ * (t : ℂ) ^ k + z₂‖ = ‖z₁‖ * ‖((t ^ k : ℝ) : ℂ) - q‖ := by
      have hid : z₁ * (t : ℂ) ^ k + z₂ = z₁ * (((t ^ k : ℝ) : ℂ) - q) := by
        simp only [q, Complex.ofReal_pow]
        field_simp [hz₁]
        ring
      rw [hid, norm_mul]
    by_cases hq_mem : q.im = 0 ∧ 0 ≤ q.re ∧ q.re ≤ 1
    · rcases hq_mem with ⟨hq_im, hq0, hq1⟩
      let α : ℝ := q.re
      have hq_eq : q = (α : ℂ) := Complex.ext rfl hq_im
      have hsub_eq (t : ℝ) : ‖((t ^ k : ℝ) : ℂ) - q‖ = |t ^ k - α| := by
        rw [hq_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      by_cases hα0 : α = 0
      · have h1 : IntervalIntegrable (fun _ : ℝ ↦ (Real.log ‖z₁‖) ^ 2) volume 0 1 :=
          intervalIntegrable_const
        have h2 : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * Real.log |t|) volume 0 1 := by
          refine (intervalIntegral.intervalIntegrable_log'.congr fun t ht ↦ ?_).const_mul (k : ℝ)
          rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          rw [abs_of_pos ht.1]
        have h3 : IntervalIntegrable (fun t : ℝ ↦ (Real.log |t|) ^ 2) volume 0 1 :=
          intervalIntegrable_log_abs_sq 0 1
        have hcomb :
            IntervalIntegrable (fun t : ℝ ↦
              (Real.log ‖z₁‖) ^ 2 + 2 * Real.log ‖z₁‖ * ((k : ℝ) * Real.log |t|) +
                (k : ℝ) ^ 2 * (Real.log |t|) ^ 2) volume 0 1 :=
          (h1.add (h2.const_mul _)).add (h3.const_mul _)
        refine hcomb.congr fun t ht ↦ ?_
        rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        have ht_pos : 0 < |t| := abs_pos.mpr ht.1.ne'
        rw [hfactor t, hsub_eq t, hα0, sub_zero, abs_pow,
          Real.log_mul hpos_z₁.ne' (pow_ne_zero k ht_pos.ne'), Real.log_pow]
        ring
      · have hα_pos : 0 < α := lt_of_le_of_ne hq0 (Ne.symm hα0)
        let β : ℝ := α ^ ((k : ℝ)⁻¹)
        have hβ_pow : β ^ k = α := by
          dsimp [β]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
          rw [inv_mul_cancel₀ hk_ne, Real.rpow_one]
        let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range k, t ^ j * β ^ (k - 1 - j)
        have hS_cont : Continuous S := by unfold S; fun_prop
        have hS_pos (t : ℝ) (ht : 0 ≤ t) : 0 < S t := by
          unfold S
          have hβ_pos : 0 < β := Real.rpow_pos_of_pos hα_pos _
          have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
          have hterm : 0 < t ^ 0 * β ^ (k - 1 - 0) := by positivity
          have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ t ^ j * β ^ (k - 1 - j) := fun j _ ↦ by
            positivity
          exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)
        have hS_eq (t : ℝ) : t ^ k - α = (t - β) * S t := by
          rw [← hβ_pow]; exact (sub_mul_geom_sum_eq t β k).symm
        have hbound (t : ℝ) (ht0 : 0 ≤ t) :
            (Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖) ^ 2 ≤
              4 * (Real.log ‖z₁‖) ^ 2 + 4 * (Real.log |t - β|) ^ 2 +
                4 * (Real.log (S t)) ^ 2 := by
          rw [hfactor t, hsub_eq t, hS_eq t, abs_mul, abs_of_pos (hS_pos t ht0)]
          by_cases htβ : t = β
          · subst htβ
            simp only [sub_self, abs_zero, mul_zero, Real.log_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
            positivity
          · have hpos1 : 0 < |t - β| := abs_pos.mpr (sub_ne_zero.mpr htβ)
            have hpos2 : 0 < S t := hS_pos t ht0
            rw [Real.log_mul hpos_z₁.ne' (mul_pos hpos1 hpos2).ne',
              Real.log_mul hpos1.ne' hpos2.ne']
            nlinarith [sq_nonneg (Real.log ‖z₁‖ - (Real.log |t - β| + Real.log (S t))),
              sq_nonneg (Real.log |t - β| - Real.log (S t))]
        have hdom : IntervalIntegrable (fun t : ℝ ↦
            4 * (Real.log ‖z₁‖) ^ 2 + 4 * (Real.log |t - β|) ^ 2 +
              4 * (Real.log (S t)) ^ 2) volume 0 1 := by
          have hS_int : IntervalIntegrable (fun t : ℝ ↦ (Real.log (S t)) ^ 2) volume 0 1 := by
            refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            refine (ContinuousOn.log hS_cont.continuousOn fun t ht ↦ ?_).pow 2
            exact (hS_pos t ht.1).ne'
          exact (((intervalIntegrable_const).add
            ((intervalIntegrable_log_abs_sub_sq 0 1 β).const_mul 4)).add
            (hS_int.const_mul 4))
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ ↦ (Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖) ^ 2)
            (volume.restrict (Set.Ioc 0 1)) := by
          have hcont : Continuous (fun t : ℝ ↦ ‖z₁ * (t : ℂ) ^ k + z₂‖) := by fun_prop
          exact (hcont.measurable.log.pow_const 2).aestronglyMeasurable.restrict
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hdom ⊢
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hbound t ht.1.le
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hcont : Continuous (fun t : ℝ ↦ ‖z₁ * (t : ℂ) ^ k + z₂‖) := by fun_prop
      refine (ContinuousOn.log hcont.continuousOn fun t ht ↦ ?_).pow 2
      rw [hfactor t]
      refine mul_ne_zero hpos_z₁.ne' (norm_ne_zero_iff.mpr ?_)
      intro hzero
      have hqt : q = ((t ^ k : ℝ) : ℂ) := (sub_eq_zero.mp hzero).symm
      apply hq_mem
      refine ⟨?_, ?_, ?_⟩
      · rw [hqt, Complex.ofReal_im]
      · rw [hqt, Complex.ofReal_re]; exact pow_nonneg ht.1 k
      · rw [hqt, Complex.ofReal_re]; exact pow_le_one₀ ht.1 ht.2

/-- For `k ≥ 1` and `(z₁, z₂) ≠ (0, 0)`, `t ↦ Real.log ‖z₁ * t^k + z₂‖` is interval integrable on
`[0, 1]`. -/
theorem intervalIntegrable_log_affinePow {k : ℕ} (hk : 1 ≤ k) {z₁ z₂ : ℂ}
    (hz : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖) volume 0 1 := by
  have hsq := intervalIntegrable_log_sq_affinePow hk hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hsq ⊢
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖)
      (volume.restrict (Set.Ioc 0 1)) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖z₁ * (t : ℂ) ^ k + z₂‖) := by fun_prop
    exact hcont.measurable.log.aestronglyMeasurable.restrict
  have hdom : IntegrableOn (fun t : ℝ ↦ 1 + (Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖) ^ 2)
      (Set.Ioc 0 1) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hsq
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖| - 1),
    sq_abs (Real.log ‖z₁ * (t : ℂ) ^ k + z₂‖)]

/-- Lemma 1 (`lemma:R_AS`): for every `r : ℕ`, `z : ℂ`, and `τ` uniformly distributed on `[0, 1]`,
`ω ↦ Real.log ‖ampFactor r z (τ ω)‖` belongs to `L^2(P)`. -/
theorem memLp_two_log_norm_ampFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z : ℂ) :
    MemLp (fun ω ↦ Real.log ‖ampFactor r z (τ ω)‖) 2 P := by
  have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖)
      unitUniformMeasure :=
    ((continuous_ampFactor r z).norm.measurable.log).aestronglyMeasurable
  have hsq : IntervalIntegrable (fun t : ℝ ↦ (Real.log ‖ampFactor r z t‖) ^ 2) volume 0 1 := by
    by_cases hz : z = 0
    · subst hz
      simp only [ampFactor_zero, norm_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact intervalIntegrable_const
    · have hz2 : z ^ (r + 2) / ((r + 1).factorial : ℂ) ≠ 0 := by
        refine div_ne_zero (pow_ne_zero _ hz) ?_
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hint := intervalIntegrable_log_sq_affinePow (k := r + 1) (Nat.succ_pos r)
        (Or.inl hz2) (z₂ := Dahlquist.expTaylorPoly (r + 1) z)
      refine hint.congr fun t _ ↦ ?_
      rw [ampFactor_def]
      have hcomm : (z ^ (r + 2) / ((r + 1).factorial : ℂ)) * (t : ℂ) ^ (r + 1) +
          Dahlquist.expTaylorPoly (r + 1) z =
          Dahlquist.expTaylorPoly (r + 1) z +
            ((t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ)) * z ^ (r + 2) := by
        ring
      rw [hcomm]
  have hmap : P.map τ = unitUniformMeasure := hτ.map_eq
  have hg_mem : MemLp (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) 2 unitUniformMeasure := by
    have hint_sq :
        Integrable (fun t : ℝ ↦ ‖Real.log ‖ampFactor r z t‖‖ ^ 2) unitUniformMeasure := by
      rw [unitUniformMeasure_eq_restrict]
      simp_rw [Real.norm_eq_abs, sq_abs]
      change IntegrableOn (fun t : ℝ ↦ (Real.log ‖ampFactor r z t‖) ^ 2) (Set.Icc 0 1) volume
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact hsq
    exact (memLp_two_iff_integrable_sq_norm hmeas_g).mpr hint_sq
  exact (memLp_map_measure_iff (hmap.symm ▸ hmeas_g) hτ.aemeasurable).mp (hmap.symm ▸ hg_mem)

/-- Corollary of Lemma 1: for every `r : ℕ`, `z : ℂ`, and `τ ~ U([0, 1])`,
`ω ↦ Real.log ‖ampFactor r z (τ ω)‖` is `Integrable` with respect to `P`. -/
theorem integrable_log_norm_ampFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℝ} (hτ : pdf.IsUniform τ (Set.Icc (0 : ℝ) 1) P)
    (r : ℕ) (z : ℂ) :
    Integrable (fun ω ↦ Real.log ‖ampFactor r z (τ ω)‖) P := by
  have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖)
      unitUniformMeasure :=
    ((continuous_ampFactor r z).norm.measurable.log).aestronglyMeasurable
  have hg_int_01 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) volume 0 1 := by
    by_cases hz : z = 0
    · subst hz
      simp only [ampFactor_zero, norm_one, Real.log_one]
      exact intervalIntegrable_const
    · have hz2 : z ^ (r + 2) / ((r + 1).factorial : ℂ) ≠ 0 :=
        div_ne_zero (pow_ne_zero _ hz) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      refine (intervalIntegrable_log_affinePow (k := r + 1) (Nat.succ_pos r)
        (Or.inl hz2) (z₂ := Dahlquist.expTaylorPoly (r + 1) z)).congr fun t _ ↦ ?_
      rw [ampFactor_def]
      congr 2
      ring
  have hg_int : Integrable (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) unitUniformMeasure := by
    rw [unitUniformMeasure_eq_restrict]
    change IntegrableOn (fun t : ℝ ↦ Real.log ‖ampFactor r z t‖) (Set.Icc 0 1) volume
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hg_int_01
  have hmap : P.map τ = unitUniformMeasure := hτ.map_eq
  exact (integrable_map_measure (hmap.symm ▸ hmeas_g) hτ.aemeasurable).mp (hmap.symm ▸ hg_int)

/-! ### 2. Continuity of `F_r` (Lemma 2) -/

/-- Lemma 2 (`lemma_F`): for each `r : ℕ`, the function `F r : ℂ → ℝ` is continuous. -/
theorem continuous_F (r : ℕ) : Continuous (F r) := by
  have heq : F r = fun z : ℂ ↦
      ‖Dahlquist.expTaylorPoly (r + 1) z‖ ^ 2 +
        2 * ((Dahlquist.expTaylorPoly (r + 1) z *
          star (z ^ (r + 2) / ((r + 1).factorial : ℂ))).re) / ((r : ℝ) + 2) +
        ‖z ^ (r + 2) / ((r + 1).factorial : ℂ)‖ ^ 2 / (2 * (r : ℝ) + 3) :=
    funext (F_eq_closedForm r)
  rw [heq]
  have hpoly : Continuous (Dahlquist.expTaylorPoly (r + 1)) := by
    induction (r + 1) with
    | zero =>
      change Continuous fun z ↦ Dahlquist.expTaylorPoly 0 z
      simp only [Dahlquist.expTaylorPoly_zero]
      exact continuous_const
    | succ k ih =>
      have hterm : Continuous (fun z : ℂ ↦ z ^ (k + 1) / (((k + 1).factorial : ℂ))) := by fun_prop
      have hadd : Continuous (fun z : ℂ ↦
          Dahlquist.expTaylorPoly k z + z ^ (k + 1) / (((k + 1).factorial : ℂ))) := ih.add hterm
      simpa only [← Dahlquist.expTaylorPoly_succ] using hadd
  have hterm2 : Continuous (fun z : ℂ ↦ z ^ (r + 2) / ((r + 1).factorial : ℂ)) := by fun_prop
  have hre : Continuous (fun z : ℂ ↦
      (Dahlquist.expTaylorPoly (r + 1) z * star (z ^ (r + 2) / ((r + 1).factorial : ℂ))).re) :=
    Complex.continuous_re.comp (hpoly.mul (continuous_star.comp hterm2))
  exact ((hpoly.norm.pow 2).add ((hre.const_mul 2).div_const _)).add
    ((hterm2.norm.pow 2).div_const _)

/-! ### 3. Auxiliary Logarithmic Singularity Bound (Lemma 3) -/

private lemma integral_log_abs_from_zero (c : ℝ) :
    ∫ s in (0 : ℝ)..c, Real.log |s| = c * Real.log |c| - c := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcongr : ∫ s in (0 : ℝ)..c, Real.log |s| = ∫ s in (0 : ℝ)..c, Real.log s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_ge hc.le] at hs
      rw [abs_of_nonpos hs.2, Real.log_neg_eq_log]
    rw [hcongr, integral_log]
    simp only [zero_mul, sub_zero, add_zero, abs_of_neg hc, Real.log_neg_eq_log]
  · simp
  · have hcongr : ∫ s in (0 : ℝ)..c, Real.log |s| = ∫ s in (0 : ℝ)..c, Real.log s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le hc.le] at hs
      rw [abs_of_pos hs.1]
    rw [hcongr, integral_log]
    simp only [zero_mul, sub_zero, add_zero, abs_of_pos hc]

private lemma intervalIntegrable_log_abs (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.log |s|) volume a b := by
  have h0 (c : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Real.log |s|) volume 0 c := by
    refine intervalIntegral.intervalIntegrable_log'.congr fun s hs ↦ ?_
    rcases le_total 0 c with h | h
    · rw [Set.uIoc_of_le h] at hs; rw [abs_of_pos hs.1]
    · rw [Set.uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, Real.log_neg_eq_log]
  exact (h0 a).symm.trans (h0 b)

private lemma intervalIntegrable_log_abs_sub (a b y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log |t - y|) volume a b := by
  simpa [sub_eq_add_neg] using (intervalIntegrable_log_abs (a - y) (b - y)).comp_sub_right y

private lemma sub_mul_log_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    u * (1 - Real.log u) ≤ v * (1 - Real.log v) := by
  by_cases hu : u = 0
  · subst hu
    simp only [zero_mul]
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < v := lt_of_le_of_ne (hu0.trans huv) (Ne.symm hv)
      have hlog : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv1
      exact mul_nonneg hv_pos.le (by linarith)
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    by_cases huv_eq : u = v
    · subst huv_eq; exact le_rfl
    · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
      have hcont : ContinuousOn (fun t : ℝ ↦ t - t * Real.log t) (Set.Icc u v) :=
        (continuous_id.sub Real.continuous_mul_log).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo u v,
          HasDerivAt (fun s : ℝ ↦ s - s * Real.log s) (-Real.log t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hu_pos ht.1
        exact ((hasDerivAt_id t).sub (Real.hasDerivAt_mul_log ht_pos.ne')).congr_deriv (by ring)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t - t * Real.log t)
        (fun t : ℝ ↦ -Real.log t) huv_lt hcont hderiv
      have hξ_pos : 0 < ξ := lt_trans hu_pos hξ.1
      have hξ_le : ξ ≤ 1 := hξ.2.le.trans hv1
      have hnonneg : 0 ≤ -Real.log ξ := neg_nonneg.mpr (Real.log_nonpos hξ_pos.le hξ_le)
      have hdiff : 0 ≤ (v - v * Real.log v) - (u - u * Real.log u) := by
        have := (eq_div_iff (sub_ne_zero.mpr huv_lt.ne')).mp hslope
        linarith [mul_nonneg hnonneg (sub_nonneg.mpr huv_lt.le)]
      linarith

private lemma neg_integral_log_abs_sub_le_of_le_zero_side {a b y : ℝ}
    (hab : a ≤ b) (hya : y ≤ a) (hL : b - a ≤ 1) :
    -∫ t in a..b, Real.log |t - y| ≤ (b - a) * (1 - Real.log (b - a)) := by
  by_cases h1 : 1 ≤ a - y
  · have hnonneg : 0 ≤ ∫ t in a..b, Real.log |t - y| := by
      refine intervalIntegral.integral_nonneg hab fun t ht ↦ Real.log_nonneg ?_
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    have hLlog : 0 ≤ (b - a) * (1 - Real.log (b - a)) := by
      by_cases heq : a = b
      · subst heq; simp
      · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
        exact mul_nonneg hpos.le (by linarith [Real.log_nonpos hpos.le hL])
    linarith
  · let b₁ : ℝ := min b (y + 1)
    have ha_le_b1 : a ≤ b₁ := le_min hab (by linarith)
    have hcomp_mono : -∫ t in a..b, Real.log |t - y| ≤ -∫ t in a..b₁, Real.log |t - y| := by
      by_cases hb1 : b ≤ y + 1
      · simp [b₁, hb1]
      · have hb1_eq : b₁ = y + 1 := min_eq_right (le_of_not_ge hb1)
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.log |t - y|) volume a b₁ :=
          intervalIntegrable_log_abs_sub a b₁ y
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log |t - y|) volume b₁ b :=
          intervalIntegrable_log_abs_sub b₁ b y
        have hge0 : 0 ≤ ∫ t in b₁..b, Real.log |t - y| := by
          refine intervalIntegral.integral_nonneg (by rw [hb1_eq]; linarith) fun t ht ↦
            Real.log_nonneg ?_
          rw [hb1_eq] at ht
          rw [abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.1]
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        linarith
    have hshift : -∫ t in a..b₁, Real.log |t - y| ≤ -∫ s in (0 : ℝ)..(b₁ - a), Real.log |s| := by
      have hc1 : ∫ t in a..b₁, Real.log |t - y| =
          ∫ s in (0 : ℝ)..(b₁ - a), Real.log |s + (a - y)| := by
        have htmp := intervalIntegral.integral_comp_add_right (fun s ↦ Real.log |s - y|) a
          (a := 0) (b := b₁ - a)
        simp only [zero_add, sub_add_cancel] at htmp
        rw [← htmp]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring_nf
      rw [hc1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
      have hi_l : IntervalIntegrable (fun s : ℝ ↦ -Real.log |s + (a - y)|) volume 0 (b₁ - a) := by
        refine (intervalIntegrable_log_abs_sub (0 : ℝ) (b₁ - a) (y - a)).neg.congr fun s _ ↦ ?_
        simp only [Pi.neg_apply, neg_inj]
        ring_nf
      have hi_r : IntervalIntegrable (fun s : ℝ ↦ -Real.log |s|) volume 0 (b₁ - a) :=
        (intervalIntegrable_log_abs 0 (b₁ - a)).neg
      refine intervalIntegral.integral_mono_on_of_le_Ioo (sub_nonneg.mpr ha_le_b1) hi_l hi_r
        fun s hs ↦ ?_
      have hpos1 : 0 < s := hs.1
      have hpos2 : 0 < s + (a - y) := by linarith [hya]
      rw [neg_le_neg_iff, abs_of_pos hpos1, abs_of_pos hpos2]
      exact Real.log_le_log hpos1 (by linarith [hya])
    have hval : -∫ s in (0 : ℝ)..(b₁ - a), Real.log |s| =
        (b₁ - a) * (1 - Real.log (b₁ - a)) := by
      rw [integral_log_abs_from_zero]
      by_cases h0 : b₁ - a = 0
      · simp [h0]
      · have hpos : 0 < b₁ - a := lt_of_le_of_ne (sub_nonneg.mpr ha_le_b1) (Ne.symm h0)
        rw [abs_of_pos hpos]
        ring
    have hb1_le : b₁ - a ≤ b - a := by gcongr; exact min_le_left _ _
    have hmono : (b₁ - a) * (1 - Real.log (b₁ - a)) ≤ (b - a) * (1 - Real.log (b - a)) :=
      sub_mul_log_mono (sub_nonneg.mpr ha_le_b1) hb1_le hL
    linarith

private lemma integral_log_abs_sub_comp_neg (a b y : ℝ) :
    ∫ t in a..b, Real.log |t - y| = ∫ s in (-b)..(-a), Real.log |s - (-y)| := by
  have h1 := intervalIntegral.integral_comp_neg (fun s ↦ Real.log |s - (-y)|) (a := a) (b := b)
  have h2 : ∫ t in a..b, Real.log |t - y| = ∫ t in a..b, Real.log |-t - -y| := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have habs : |-t - -y| = |t - y| := by
      rw [← abs_neg (-t - -y)]
      ring_nf
    rw [habs]
  rw [h2]
  exact h1

private lemma neg_integral_log_abs_sub_le {a b y : ℝ} (hab : a ≤ b) (hL : b - a ≤ 1) :
    -∫ t in a..b, Real.log |t - y| ≤ 2 * (b - a) * (1 - Real.log (b - a)) := by
  have hnonneg : 0 ≤ (b - a) * (1 - Real.log (b - a)) := by
    by_cases heq : a = b
    · subst heq; simp
    · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      exact mul_nonneg hpos.le (by linarith [Real.log_nonpos hpos.le hL])
  by_cases hya : y ≤ a
  · have h1 := neg_integral_log_abs_sub_le_of_le_zero_side hab hya hL
    linarith
  · by_cases hby : b ≤ y
    · rw [integral_log_abs_sub_comp_neg a b y]
      have hneg_le := neg_integral_log_abs_sub_le_of_le_zero_side (a := -b) (b := -a) (y := -y)
        (by linarith) (by linarith) (by linarith)
      have hsub : -a - -b = b - a := by ring
      rw [hsub] at hneg_le
      linarith
    · push Not at hya hby
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.log |t - y|) volume a y :=
        intervalIntegrable_log_abs_sub a y y
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log |t - y|) volume y b :=
        intervalIntegrable_log_abs_sub y b y
      have hsplit : -∫ t in a..b, Real.log |t - y| =
          (-∫ t in a..y, Real.log |t - y|) + (-∫ t in y..b, Real.log |t - y|) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        ring
      have hright : -∫ t in y..b, Real.log |t - y| ≤ (b - y) * (1 - Real.log (b - y)) :=
        neg_integral_log_abs_sub_le_of_le_zero_side hby.le le_rfl (by linarith)
      have hleft : -∫ t in a..y, Real.log |t - y| ≤ (y - a) * (1 - Real.log (y - a)) := by
        rw [integral_log_abs_sub_comp_neg a y y]
        simpa [sub_neg_eq_add, neg_add_eq_sub] using
          neg_integral_log_abs_sub_le_of_le_zero_side (a := -y) (b := -a) (y := -y)
            (by linarith) le_rfl (by linarith)
      have hml : (y - a) * (1 - Real.log (y - a)) ≤ (b - a) * (1 - Real.log (b - a)) :=
        sub_mul_log_mono (by linarith) (by linarith) hL
      have hmr : (b - y) * (1 - Real.log (b - y)) ≤ (b - a) * (1 - Real.log (b - a)) :=
        sub_mul_log_mono (by linarith) (by linarith) hL
      linarith

private lemma intervalIntegrable_log_abs_pow_sub (k : ℕ) (hk : 1 ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (c : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ k - c‖) volume a b := by
  have h01 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ k - c‖) volume 0 1 := by
    refine (intervalIntegrable_log_affinePow hk (z₁ := (1 : ℂ)) (z₂ := -c)
      (Or.inl one_ne_zero)).congr fun t _ ↦ ?_
    simp only [one_mul, ← sub_eq_add_neg]
  exact h01.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact fun t ht ↦ ⟨ha0.trans ht.1, ht.2.trans hb1⟩)

private lemma setIntegral_log_pow_ge_of_nonpos {k : ℕ} (hk : 1 ≤ k) {a b x : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hx : x ≤ 0) :
    (k : ℝ) * ∫ t in a..b, Real.log t ≤ ∫ t in a..b, Real.log |t ^ k - x| := by
  have hi_l : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * Real.log t) volume a b :=
    intervalIntegral.intervalIntegrable_log'.const_mul (k : ℝ)
  have hi_r : IntervalIntegrable (fun t : ℝ ↦ Real.log |t ^ k - x|) volume a b := by
    refine (intervalIntegrable_log_abs_pow_sub k hk ha0 hab hb1 (x : ℂ)).congr fun t _ ↦ ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab hi_l hi_r fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_lt ha0 ht.1
  rw [← Real.log_pow]
  refine Real.log_le_log (pow_pos ht_pos k) ?_
  have hnonneg : 0 ≤ t ^ k - x := by linarith [pow_nonneg ht_pos.le k]
  rw [abs_of_nonneg hnonneg]
  linarith

/-- Lemma 3 (`lemma:aux`): for `k ≥ 1`, `α ∈ [0, 1]`, and `ε > 0`, there exists `δ > 0` such that
for all `z : ℂ` with `‖z - α‖ < δ`, the integral of `|Real.log ‖t^k - z‖|` over
`A_δ = {t ∈ [0, 1] | |t^k - α| ≤ δ}` is strictly less than `ε`. -/
theorem exists_delta_setIntegral_abs_log_pow_sub_lt {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z - (α : ℂ)‖ < δ →
      ∫ t in {t ∈ Set.Icc (0 : ℝ) 1 | |t ^ k - α| ≤ δ}, |Real.log ‖(t : ℂ) ^ k - z‖| < ε := by
  let u : ℝ → ℝ := fun δ ↦ min 1 ((α + δ) ^ ((k : ℝ)⁻¹))
  let l : ℝ → ℝ := fun δ ↦ if α ≤ δ then 0 else (α - δ) ^ ((k : ℝ)⁻¹)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 (α ^ ((k : ℝ)⁻¹))) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (α + δ) ^ ((k : ℝ)⁻¹)) (𝓝[>] 0)
        (𝓝 ((α + 0) ^ ((k : ℝ)⁻¹))) :=
      (Continuous.tendsto (continuous_const.add continuous_id |>.rpow_const
        (fun _ ↦ Or.inr (by positivity))) 0).mono_left nhdsWithin_le_nhds
    simp only [add_zero] at h1
    have hmin : Tendsto (fun δ : ℝ ↦ min 1 ((α + δ) ^ ((k : ℝ)⁻¹))) (𝓝[>] 0)
        (𝓝 (min 1 (α ^ ((k : ℝ)⁻¹)))) := tendsto_const_nhds.min h1
    have hle1 : α ^ ((k : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hα0 hα1 (by positivity)
    simpa [u, min_eq_right hle1] using hmin
  have hl_tendsto : Tendsto l (𝓝[>] 0) (𝓝 (α ^ ((k : ℝ)⁻¹))) := by
    by_cases hα : α = 0
    · subst hα
      have hev : l =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp [l, hδ.le]
      rw [Real.zero_rpow (inv_ne_zero hk_pos.ne')]
      exact tendsto_const_nhds.congr' hev.symm
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
      have hev : l =ᶠ[𝓝[>] (0 : ℝ)] fun δ ↦ (α - δ) ^ ((k : ℝ)⁻¹) := by
        filter_upwards [Ioo_mem_nhdsGT hα_pos] with δ hδ
        simp [l, not_le.mpr hδ.2]
      refine Tendsto.congr' hev.symm ?_
      have h1 : Tendsto (fun δ : ℝ ↦ (α - δ) ^ ((k : ℝ)⁻¹)) (𝓝[>] 0)
          (𝓝 ((α - 0) ^ ((k : ℝ)⁻¹))) :=
        (Continuous.tendsto (continuous_const.sub continuous_id |>.rpow_const
          (fun _ ↦ Or.inr (by positivity))) 0).mono_left nhdsWithin_le_nhds
      simpa using h1
  have hL_tendsto : Tendsto (fun δ : ℝ ↦ u δ - l δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hu_tendsto.sub hl_tendsto
  have hbound_tendsto :
      Tendsto (fun δ : ℝ ↦ (2 * (k : ℝ)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))))
        (𝓝[>] 0) (𝓝 0) := by
    have hmul_log : Tendsto (fun L : ℝ ↦ L * (1 - Real.log L)) (𝓝[≥] 0) (𝓝 0) := by
      have hcont : Continuous (fun L : ℝ ↦ L - L * Real.log L) :=
        continuous_id.sub Real.continuous_mul_log
      have hid : Tendsto (fun L : ℝ ↦ L - L * Real.log L) (𝓝[≥] (0 : ℝ))
          (𝓝 ((0 : ℝ) - (0 : ℝ) * Real.log 0)) :=
        hcont.continuousWithinAt.tendsto
      simp only [zero_mul, sub_zero] at hid
      have heq : (fun L : ℝ ↦ L - L * Real.log L) = fun L : ℝ ↦ L * (1 - Real.log L) := by
        ext L; ring
      rwa [← heq]
    have hu_ge_l : ∀ δ : ℝ, 0 < δ → l δ ≤ u δ := by
      intro δ hδ
      dsimp [u, l]
      split_ifs with hαδ
      · exact le_min zero_le_one (Real.rpow_nonneg (by linarith) _)
      · have hle1 : (α - δ) ^ ((k : ℝ)⁻¹) ≤ 1 :=
          Real.rpow_le_one (by linarith) (by linarith) (by positivity)
        have hle2 : (α - δ) ^ ((k : ℝ)⁻¹) ≤ (α + δ) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
        exact le_min hle1 hle2
    have ht_nhds : Tendsto (fun δ : ℝ ↦ u δ - l δ) (𝓝[>] 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact sub_nonneg.mpr (hu_ge_l δ hδ)
    simpa using ((hmul_log.comp ht_nhds).const_mul (2 * (k : ℝ)))
  have hev_lt : ∀ᶠ δ in 𝓝[>] 0,
      δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        (2 * (k : ℝ)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))) < ε ∧
        u δ - l δ ≤ 1 :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      (Filter.Eventually.and (hbound_tendsto (Iio_mem_nhds hε))
        (hL_tendsto (Iic_mem_nhds zero_lt_one))))
  obtain ⟨δ, ⟨hδ_pos, hδ_half⟩, hδ_eps, hδ_le1⟩ := hev_lt.exists
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | |t ^ k - α| ≤ δ}
  have hl0 : 0 ≤ l δ := by
    dsimp [l]
    split_ifs with hαδ
    · exact le_rfl
    · exact Real.rpow_nonneg (by linarith) _
  have hu1 : u δ ≤ 1 := min_le_left _ _
  have hlu : l δ ≤ u δ := by
    dsimp [u, l]
    split_ifs with hαδ
    · exact le_min zero_le_one (Real.rpow_nonneg (by linarith) _)
    · exact le_min (Real.rpow_le_one (by linarith) (by linarith) (by positivity))
        (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
  have hA_eq : A = Set.Icc (l δ) (u δ) := by
    ext t
    simp only [A, Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, h1, h2⟩
      refine ⟨?_, ?_⟩
      · dsimp [l]
        split_ifs with hαδ
        · exact ht0
        · have hα_pos : α - δ ≤ t ^ k := by linarith
          calc (α - δ) ^ ((k : ℝ)⁻¹)
              ≤ (t ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by linarith) hα_pos (by positivity)
            _ = t := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
                simp [hk_pos.ne']
      · refine le_min ht1 ?_
        have ht_le : t ^ k ≤ α + δ := by linarith
        calc t = (t ^ k) ^ ((k : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
              simp [hk_pos.ne']
          _ ≤ (α + δ) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ht0 k) ht_le (by positivity)
    · rintro ⟨htl, htu⟩
      have ht0 : 0 ≤ t := hl0.trans htl
      have ht1 : t ≤ 1 := htu.trans hu1
      refine ⟨⟨ht0, ht1⟩, ?_, ?_⟩
      · have ht_pow : t ^ k ≤ α + δ := by
          have htu' : t ≤ (α + δ) ^ ((k : ℝ)⁻¹) := htu.trans (min_le_right _ _)
          calc t ^ k ≤ ((α + δ) ^ ((k : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ ht0 htu' k
            _ = α + δ := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
                simp [hk_pos.ne']
        linarith
      · have htl_pow : α - δ ≤ t ^ k := by
          dsimp [l] at htl
          split_ifs at htl with hαδ
          · linarith [pow_nonneg ht0 k]
          · have hsub_nonneg : 0 ≤ α - δ := by linarith
            calc α - δ = ((α - δ) ^ ((k : ℝ)⁻¹)) ^ k := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hsub_nonneg]
                  simp [hk_pos.ne']
              _ ≤ t ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hsub_nonneg _) htl k
        linarith
  have hnorm_lt1 : ∀ t ∈ A, ‖(t : ℂ) ^ k - z‖ < 1 := by
    intro t ht
    have htri : ‖(t : ℂ) ^ k - z‖ ≤ ‖((t ^ k - α : ℝ) : ℂ)‖ + ‖(α : ℂ) - z‖ := by
      have heq : (t : ℂ) ^ k - z = ((t ^ k - α : ℝ) : ℂ) + ((α : ℂ) - z) := by
        push_cast; ring
      rw [heq]
      exact norm_add_le _ _
    have h1 : ‖((t ^ k - α : ℝ) : ℂ)‖ = |t ^ k - α| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(α : ℂ) - z‖ < δ := by rw [norm_sub_rev]; exact hz
    have ht_le : |t ^ k - α| ≤ δ := ht.2
    linarith
  have hint_A : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ k - z‖) volume (l δ) (u δ) :=
    intervalIntegrable_log_abs_pow_sub k hk hl0 hlu hu1 z
  have hset_eq :
      ∫ t in A, |Real.log ‖(t : ℂ) ^ k - z‖| =
        -∫ t in (l δ)..(u δ), Real.log ‖(t : ℂ) ^ k - z‖ := by
    rw [hA_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hlu, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hlu] at ht
    have ht_mem : t ∈ A := hA_eq ▸ ht
    have hlog_neg : Real.log ‖(t : ℂ) ^ k - z‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg _) (hnorm_lt1 t ht_mem).le
    exact abs_of_nonpos hlog_neg
  have hre_mono :
      -∫ t in (l δ)..(u δ), Real.log ‖(t : ℂ) ^ k - z‖ ≤
        -∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re| := by
    have hint_re : IntervalIntegrable (fun t : ℝ ↦ Real.log |t ^ k - z.re|) volume (l δ) (u δ) := by
      refine (intervalIntegrable_log_abs_pow_sub k hk hl0 hlu hu1 (z.re : ℂ)).congr fun t _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc (l δ) (u δ))), t ^ k - z.re ≠ 0 := by
      let α₀ : ℝ := |z.re| ^ ((k : ℝ)⁻¹)
      have hk_pos_nat : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hsub : {t : ℝ | ¬ t ^ k - z.re ≠ 0} ⊆ {α₀, -α₀} := by
        intro t ht
        simp only [Set.mem_ofPred_eq, not_not, sub_eq_zero] at ht
        have habs : |t| = α₀ := by
          dsimp [α₀]
          calc |t| = (|t| ^ k) ^ ((k : ℝ)⁻¹) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t),
                  mul_inv_cancel₀ hk_pos_nat.ne', Real.rpow_one]
            _ = |z.re| ^ ((k : ℝ)⁻¹) := by rw [← abs_pow, ht]
        exact (abs_eq (abs_nonneg t |>.trans_eq habs)).mp habs
      have hnull : volume {t : ℝ | ¬ t ^ k - z.re ≠ 0} = 0 :=
        measure_mono_null hsub ((Set.toFinite ({α₀, -α₀} : Set ℝ)).measure_zero volume)
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null Set.inter_subset_left hnull
    refine intervalIntegral.integral_mono_ae_restrict hlu hint_A.neg hint_re.neg ?_
    filter_upwards [hae_ne] with t hzero
    have hre_le : |t ^ k - z.re| ≤ ‖(t : ℂ) ^ k - z‖ := by
      have hre : ((t : ℂ) ^ k - z).re = t ^ k - z.re := by simp [← Complex.ofReal_pow]
      rw [← hre]
      exact Complex.abs_re_le_norm _
    rw [neg_le_neg_iff]
    exact Real.log_le_log (abs_pos.mpr hzero) hre_le
  have hfinal_bound :
      -∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re| ≤
        (2 * (k : ℝ)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))) := by
    rcases le_or_gt z.re 0 with hx | hx
    · have hle := setIntegral_log_pow_ge_of_nonpos hk hl0 hlu hu1 hx
      have h1 : -∫ t in (l δ)..(u δ), Real.log t ≤
          2 * (u δ - l δ) * (1 - Real.log (u δ - l δ)) := by
        have hcongr : ∫ t in (l δ)..(u δ), Real.log t = ∫ t in (l δ)..(u δ), Real.log |t - 0| := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht
          rw [Set.uIoc_of_le hlu] at ht
          have ht_pos : 0 < t := lt_of_le_of_lt hl0 ht.1
          rw [sub_zero, abs_of_pos ht_pos]
        rw [hcongr]
        exact neg_integral_log_abs_sub_le hlu hδ_le1
      have hneg : -∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re| ≤
          (k : ℝ) * (-∫ t in (l δ)..(u δ), Real.log t) := by linarith
      calc -∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re|
          ≤ (k : ℝ) * (-∫ t in (l δ)..(u δ), Real.log t) := hneg
        _ ≤ (k : ℝ) * (2 * (u δ - l δ) * (1 - Real.log (u δ - l δ))) := by gcongr
        _ = (2 * (k : ℝ)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))) := by ring
    · let y : ℝ := z.re ^ ((k : ℝ)⁻¹)
      have hy_pos : 0 < y := Real.rpow_pos_of_pos hx _
      have hy_pow : y ^ k = z.re := by
        dsimp [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        simp [hk_pos.ne']
      let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range k, t ^ j * y ^ (k - 1 - j)
      have hS_eq (t : ℝ) : t ^ k - z.re = (t - y) * S t := by
        rw [← hy_pow]; exact (sub_mul_geom_sum_eq t y k).symm
      have hS_ge (t : ℝ) (ht : 0 < t) : t ^ (k - 1) ≤ S t := by
        dsimp [S]
        have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (Nat.sub_lt hk one_pos)
        have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ t ^ j * y ^ (k - 1 - j) := fun j _ ↦ by
          positivity
        simpa [Nat.sub_self] using Finset.single_le_sum hnonneg hmem
      have hS_pos (t : ℝ) (ht : 0 ≤ t) : 0 < S t := by
        dsimp [S]
        have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
        have hterm : 0 < t ^ 0 * y ^ (k - 1 - 0) := by positivity
        have hnonneg : ∀ j ∈ Finset.range k, 0 ≤ t ^ j * y ^ (k - 1 - j) := fun j _ ↦ by
          positivity
        exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg hmem)
      have hS_cont : Continuous S := by unfold S; fun_prop
      have hS_int : IntervalIntegrable (fun t : ℝ ↦ Real.log (S t)) volume (l δ) (u δ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hlu]
        exact ContinuousOn.log hS_cont.continuousOn fun t ht ↦ (hS_pos t (hl0.trans ht.1)).ne'
      have hsplit : ∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re| =
          (∫ t in (l δ)..(u δ), Real.log |t - y|) + (∫ t in (l δ)..(u δ), Real.log (S t)) := by
        have hne_y : ∀ᵐ t ∂(volume.restrict (Ι (l δ) (u δ))), t ≠ y := by
          rw [ae_iff]
          have hsub : {t : ℝ | ¬ t ≠ y} ⊆ ({y} : Set ℝ) := fun t ht ↦ by simpa using ht
          have hnull_y : (volume.restrict (Ι (l δ) (u δ))) ({y} : Set ℝ) = 0 := by
            rw [Measure.restrict_apply' measurableSet_uIoc]
            exact measure_mono_null Set.inter_subset_left (measure_singleton y)
          exact measure_mono_null hsub hnull_y
        have hcongr : ∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re| =
            ∫ t in (l δ)..(u δ), (Real.log |t - y| + Real.log (S t)) := by
          refine intervalIntegral.integral_congr_ae ?_
          have h_ae : ∀ᵐ t ∂(volume.restrict (Ι (l δ) (u δ))),
              Real.log |t ^ k - z.re| = Real.log |t - y| + Real.log (S t) := by
            filter_upwards [hne_y, ae_restrict_mem measurableSet_uIoc] with t hne ht
            rw [Set.uIoc_of_le hlu] at ht
            have ht_nonneg : 0 ≤ t := hl0.trans ht.1.le
            rw [hS_eq t, abs_mul, abs_of_pos (hS_pos t ht_nonneg)]
            exact Real.log_mul (abs_pos.mpr (sub_ne_zero.mpr hne)).ne' (hS_pos t ht_nonneg).ne'
          exact ae_imp_of_ae_restrict h_ae
        rw [hcongr,
          intervalIntegral.integral_add (intervalIntegrable_log_abs_sub (l δ) (u δ) y) hS_int]
      have hlogS_ge : ((k - 1 : ℕ) : ℝ) * ∫ t in (l δ)..(u δ), Real.log t ≤
          ∫ t in (l δ)..(u δ), Real.log (S t) := by
        have hi_t : IntervalIntegrable (fun t : ℝ ↦ ((k - 1 : ℕ) : ℝ) * Real.log t)
            volume (l δ) (u δ) :=
          intervalIntegral.intervalIntegrable_log'.const_mul _
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on_of_le_Ioo hlu hi_t hS_int fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_le_of_lt hl0 ht.1
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos ht_pos _) (hS_ge t ht_pos)
      have h1 : -∫ t in (l δ)..(u δ), Real.log |t - y| ≤
          2 * (u δ - l δ) * (1 - Real.log (u δ - l δ)) :=
        neg_integral_log_abs_sub_le hlu hδ_le1
      have h2 : -∫ t in (l δ)..(u δ), Real.log t ≤
          2 * (u δ - l δ) * (1 - Real.log (u δ - l δ)) := by
        have hcongr : ∫ t in (l δ)..(u δ), Real.log t = ∫ t in (l δ)..(u δ), Real.log |t - 0| := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with t ht
          rw [Set.uIoc_of_le hlu] at ht
          have ht_pos : 0 < t := lt_of_le_of_lt hl0 ht.1
          rw [sub_zero, abs_of_pos ht_pos]
        rw [hcongr]
        exact neg_integral_log_abs_sub_le hlu hδ_le1
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        exact_mod_cast this
      calc -∫ t in (l δ)..(u δ), Real.log |t ^ k - z.re|
          = (-∫ t in (l δ)..(u δ), Real.log |t - y|) + (-∫ t in (l δ)..(u δ), Real.log (S t)) := by
              rw [hsplit]; ring
        _ ≤ 2 * (u δ - l δ) * (1 - Real.log (u δ - l δ)) +
              ((k - 1 : ℕ) : ℝ) * (-∫ t in (l δ)..(u δ), Real.log t) := by
              linarith [h1, hlogS_ge]
        _ ≤ 2 * (u δ - l δ) * (1 - Real.log (u δ - l δ)) +
              ((k - 1 : ℕ) : ℝ) * (2 * (u δ - l δ) * (1 - Real.log (u δ - l δ))) := by
              gcongr
        _ = (2 * (((k - 1 : ℕ) : ℝ) + 1)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))) := by ring
        _ = (2 * (k : ℝ)) * ((u δ - l δ) * (1 - Real.log (u δ - l δ))) := by rw [hk_cast]
  linarith

/-! ### 4. Decomposition and Continuity of `H_r` and `G_r` (Lemma 4) -/

/-- The auxiliary rational map `h_r(z) = -∑_{j=0}^{r+1} (r+1)! / (j! * z^{r+2-j})` (`eq:h`). -/
noncomputable def hMap (r : ℕ) (z : ℂ) : ℂ :=
  -∑ j ∈ Finset.range (r + 2), ((r + 1).factorial : ℂ) / ((j.factorial : ℂ) * z ^ (r + 2 - j))

lemma hMap_def (r : ℕ) (z : ℂ) :
    hMap r z =
      -∑ j ∈ Finset.range (r + 2),
        ((r + 1).factorial : ℂ) / ((j.factorial : ℂ) * z ^ (r + 2 - j)) :=
  rfl

lemma continuousOn_hMap (r : ℕ) : ContinuousOn (hMap r) ({0}ᶜ : Set ℂ) := by
  unfold hMap
  refine ContinuousOn.neg ?_
  exact continuousOn_finsetSum _ fun j _ ↦
    ContinuousOn.div continuousOn_const (ContinuousOn.mul continuousOn_const
      (continuous_pow (r + 2 - j)).continuousOn) fun z hz ↦
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
          (pow_ne_zero _ (by simpa using hz))

/-- The auxiliary logarithmic integral `H_r(z) = ∫_0^1 ln |t^{r+1} - z| dt` (`eq:H`). -/
noncomputable def H (r : ℕ) (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.log ‖(t : ℂ) ^ (r + 1) - z‖

lemma H_def (r : ℕ) (z : ℂ) :
    H r z = ∫ t in (0 : ℝ)..1, Real.log ‖(t : ℂ) ^ (r + 1) - z‖ :=
  rfl

/-- Decomposition formula `G_r(z) = ln(|z|^{r+2} / (r+1)!) + H_r(h_r(z))` for `z ≠ 0`
(`eq:G2` in Lemma 4). -/
theorem G_eq_log_add_H (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    G r z = Real.log (‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)) + H r (hMap r z) := by
  have hcoeff_pos : 0 < ‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ) := by positivity
  have hfac (t : ℝ) :
      ampFactor r z t =
        (z ^ (r + 2) / ((r + 1).factorial : ℂ)) * ((t : ℂ) ^ (r + 1) - hMap r z) := by
    rw [ampFactor_eq_sum, hMap_def]
    have hsum_eq :
        (z ^ (r + 2) / ((r + 1).factorial : ℂ)) *
          ∑ j ∈ Finset.range (r + 2),
            ((r + 1).factorial : ℂ) / ((j.factorial : ℂ) * z ^ (r + 2 - j)) =
          ∑ j ∈ Finset.range (r + 2), z ^ j / (j.factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < r + 2 := Finset.mem_range.mp hj
      have hfac1 : ((r + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow : z ^ (r + 2) = z ^ j * z ^ (r + 2 - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hz_pow : z ^ (r + 2 - j) ≠ 0 := pow_ne_zero _ hz
      field_simp [hfac1, hfac2, hz_pow]
    rw [mul_sub, mul_neg, sub_neg_eq_add, hsum_eq]
    ring
  have hnorm_fac (t : ℝ) :
      ‖ampFactor r z t‖ =
        (‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)) * ‖(t : ℂ) ^ (r + 1) - hMap r z‖ := by
    rw [hfac t, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hint_H :
      IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - hMap r z‖) volume 0 1 :=
    intervalIntegrable_log_abs_pow_sub (r + 1) (Nat.succ_pos r) le_rfl zero_le_one le_rfl
      (hMap r z)
  have hae_ne : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)),
      ‖(t : ℂ) ^ (r + 1) - hMap r z‖ ≠ 0 := by
    let α : ℝ := ‖hMap r z‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹)
    have hsub : {t : ℝ | ‖(t : ℂ) ^ (r + 1) - hMap r z‖ = 0} ⊆ {α, -α} := by
      intro t ht
      rw [Set.mem_ofPred_eq, norm_eq_zero, sub_eq_zero] at ht
      have hnorm : |t| ^ (r + 1) = ‖hMap r z‖ := by
        have := congrArg norm ht
        simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs] using this
      have habs : |t| = α := by
        dsimp [α]
        calc |t| = (|t| ^ (r + 1)) ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
              have hinv : (((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹) = 1 :=
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
              rw [hinv, Real.rpow_one]
          _ = ‖hMap r z‖ ^ (((r + 1 : ℕ) : ℝ)⁻¹) := by rw [hnorm]
      rcases (abs_eq (abs_nonneg t |>.trans_eq habs)).mp habs with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hnull : volume {t : ℝ | ‖(t : ℂ) ^ (r + 1) - hMap r z‖ = 0} = 0 :=
      measure_mono_null hsub ((Set.toFinite ({α, -α} : Set ℝ)).measure_zero volume)
    have hnull_res : (volume.restrict (Set.uIoc (0 : ℝ) 1))
        {t : ℝ | ‖(t : ℂ) ^ (r + 1) - hMap r z‖ = 0} = 0 := by
      rw [Measure.restrict_apply']
      · exact measure_mono_null Set.inter_subset_left hnull
      · exact measurableSet_uIoc
    rw [ae_iff]
    convert hnull_res using 2
    ext t
    simp
  have hcongr :
      ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor r z t‖ =
        ∫ t in (0 : ℝ)..1,
          (Real.log (‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)) +
            Real.log ‖(t : ℂ) ^ (r + 1) - hMap r z‖) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)),
        Real.log ‖ampFactor r z t‖ =
          Real.log (‖z‖ ^ (r + 2) / ((r + 1).factorial : ℝ)) +
            Real.log ‖(t : ℂ) ^ (r + 1) - hMap r z‖ := by
      filter_upwards [hae_ne] with t hzero
      rw [hnorm_fac t]
      exact Real.log_mul hcoeff_pos.ne' hzero
    exact ae_imp_of_ae_restrict h_ae
  rw [G_def, H_def, hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_H,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

private lemma abs_log_sub_log_le_of_lt {δ x y : ℝ} (hδ : 0 < δ) (hx : δ / 2 < x)
    (hy : δ / 2 < y) :
    |Real.log x - Real.log y| ≤ (2 / δ) * |x - y| := by
  have hx_pos : 0 < x := lt_trans (by positivity) hx
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun s ↦ s⁻¹) hxy
      (Real.continuousOn_log.mono fun s hs ↦ (lt_of_lt_of_le hx_pos hs.1).ne')
      fun s hs ↦ Real.hasDerivAt_log (lt_trans hx_pos hs.1).ne'
    have hξ_gt : δ / 2 < ξ := hx.trans hξ.1
    have hinv : ξ⁻¹ ≤ 2 / δ := by
      have h1 : 1 / ξ ≤ 1 / (δ / 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hξ_gt.le
      linarith [show (1 / ξ : ℝ) = ξ⁻¹ from one_div ξ, show (1 / (δ / 2) : ℝ) = 2 / δ by ring]
    have hdiff : Real.log y - Real.log x = ξ⁻¹ * (y - x) := by
      rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope
      linarith
    rw [abs_sub_comm (Real.log x), abs_of_pos (sub_pos.mpr (Real.log_lt_log hx_pos hxy)),
      hdiff, abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hxy.le)
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun s ↦ s⁻¹) hyx
      (Real.continuousOn_log.mono fun s hs ↦ (lt_of_lt_of_le hy_pos hs.1).ne')
      fun s hs ↦ Real.hasDerivAt_log (lt_trans hy_pos hs.1).ne'
    have hξ_gt : δ / 2 < ξ := hy.trans hξ.1
    have hinv : ξ⁻¹ ≤ 2 / δ := by
      have h1 : 1 / ξ ≤ 1 / (δ / 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hξ_gt.le
      linarith [show (1 / ξ : ℝ) = ξ⁻¹ from one_div ξ, show (1 / (δ / 2) : ℝ) = 2 / δ by ring]
    have hdiff : Real.log x - Real.log y = ξ⁻¹ * (x - y) := by
      rw [eq_div_iff (sub_ne_zero.mpr hyx.ne')] at hslope
      linarith
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hy_pos hyx)),
      hdiff, abs_of_pos (sub_pos.mpr hyx)]
    exact mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hyx.le)

/-- Continuity of `H_r : ℂ → ℝ` on all of `ℂ` (Lemma 4). -/
theorem continuous_H (r : ℕ) : Continuous (H r) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hz_mem : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1
  · rcases hz_mem with ⟨hz_im, hz0, hz1⟩
    let α : ℝ := z.re
    have hz_eq : z = (α : ℂ) := Complex.ext rfl hz_im
    obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
      exists_delta_setIntegral_abs_log_pow_sub_lt (k := r + 1) (Nat.succ_pos r) hz0 hz1
        (by positivity : 0 < ε / 3)
    let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | |t ^ (r + 1) - α| ≤ δ}
    let B : Set ℝ := Set.Icc (0 : ℝ) 1 \ A
    have hA_meas : MeasurableSet A :=
      measurableSet_Icc.inter (measurableSet_le
        (((continuous_pow (r + 1)).sub continuous_const).abs.measurable) measurable_const)
    have hB_meas : MeasurableSet B := measurableSet_Icc.diff hA_meas
    let δ₀ : ℝ := min (δ / 2) ((δ * ε) / 6)
    have hδ₀_pos : 0 < δ₀ := by positivity
    refine ⟨δ₀, hδ₀_pos, fun w hw ↦ ?_⟩
    have hw_norm : ‖w - z‖ < δ₀ := by simpa [Complex.dist_eq] using hw
    have hw_lt : ‖w - (α : ℂ)‖ < δ := by
      rw [← hz_eq]
      exact hw_norm.trans_le ((min_le_left _ _).trans (by linarith))
    have hw_half : ‖w - z‖ < δ / 2 := hw_norm.trans_le (min_le_left _ _)
    have hw_eps : ‖w - z‖ < (δ * ε) / 6 := hw_norm.trans_le (min_le_right _ _)
    have hint_w : IntegrableOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - w‖) (Set.Icc 0 1) := by
      have hi := intervalIntegrable_log_abs_pow_sub (r + 1) (Nat.succ_pos r) le_rfl zero_le_one
        le_rfl w
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hi
    have hint_z : IntegrableOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - z‖) (Set.Icc 0 1) := by
      have hi := intervalIntegrable_log_abs_pow_sub (r + 1) (Nat.succ_pos r) le_rfl zero_le_one
        le_rfl z
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hi
    have hdiff_eq : H r w - H r z =
        ((∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
          (∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖)) +
        ((∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
          (∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - z‖)) := by
      rw [H_def, H_def, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ht.1
      have hIcc_union : Set.Icc (0 : ℝ) 1 = A ∪ B := (Set.union_sdiff_cancel hA_sub).symm
      have hdisj : Disjoint A B := disjoint_sdiff_self_right
      rw [hIcc_union, setIntegral_union hdisj hB_meas (hint_w.mono_set hA_sub)
          (hint_w.mono_set Set.sdiff_subset),
        setIntegral_union hdisj hB_meas (hint_z.mono_set hA_sub)
          (hint_z.mono_set Set.sdiff_subset)]
      ring
    have hA_w : |∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖| < ε / 3 :=
      (abs_integral_le_integral_abs).trans_lt (hδ_bound w hw_lt)
    have hA_z : |∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖| < ε / 3 := by
      have hz_lt : ‖z - (α : ℂ)‖ < δ := by simpa [hz_eq] using hδ_pos
      exact (abs_integral_le_integral_abs).trans_lt (hδ_bound z hz_lt)
    have hB_bound :
        |((∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
          (∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - z‖))| < ε / 3 := by
      rw [← integral_sub (hint_w.mono_set Set.sdiff_subset) (hint_z.mono_set Set.sdiff_subset)]
      have hpt : ∀ t ∈ B, |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖| ≤
          (2 / δ) * ‖w - z‖ := by
        intro t ht
        have htz_ge : δ < ‖(t : ℂ) ^ (r + 1) - z‖ := by
          have hnot : ¬ (t ∈ Set.Icc (0 : ℝ) 1 ∧ |t ^ (r + 1) - α| ≤ δ) := ht.2
          have hgt : δ < |t ^ (r + 1) - α| := by
            by_contra hle; exact hnot ⟨ht.1, le_of_not_gt hle⟩
          have heq : ‖(t : ℂ) ^ (r + 1) - z‖ = |t ^ (r + 1) - α| := by
            rw [hz_eq, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs]
          linarith
        have htw_gt : δ / 2 < ‖(t : ℂ) ^ (r + 1) - w‖ := by
          have htri := norm_add_le ((t : ℂ) ^ (r + 1) - w) (w - z)
          have heq : ((t : ℂ) ^ (r + 1) - w) + (w - z) = (t : ℂ) ^ (r + 1) - z := by ring
          rw [heq] at htri
          linarith
        have hnorm_diff : |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖| ≤ ‖w - z‖ := by
          calc |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖|
              ≤ ‖((t : ℂ) ^ (r + 1) - w) - ((t : ℂ) ^ (r + 1) - z)‖ := abs_norm_sub_norm_le _ _
            _ = ‖z - w‖ := by ring_nf
            _ = ‖w - z‖ := norm_sub_rev z w
        calc |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖|
            ≤ (2 / δ) * |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖| :=
              abs_log_sub_log_le_of_lt hδ_pos htw_gt (by linarith)
          _ ≤ (2 / δ) * ‖w - z‖ := mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
      have h_int_abs : |∫ t in B, (Real.log ‖(t : ℂ) ^ (r + 1) - w‖ -
            Real.log ‖(t : ℂ) ^ (r + 1) - z‖)| ≤
          ((2 / δ) * ‖w - z‖) * (volume.real B) := by
        calc |∫ t in B, (Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖)|
            ≤ ∫ t in B, |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in B, ((2 / δ) * ‖w - z‖) := by
              refine setIntegral_mono_on ?_ ?_ hB_meas hpt
              · exact (hint_w.mono_set Set.sdiff_subset |>.sub
                  (hint_z.mono_set Set.sdiff_subset)).abs
              · exact integrableOn_const (hs :=
                  (isCompact_Icc.isBounded.subset Set.sdiff_subset).measure_lt_top.ne)
          _ = ((2 / δ) * ‖w - z‖) * (volume.real B) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hvol : volume.real B ≤ 1 := by
        have hle := measureReal_mono (μ := volume) (Set.sdiff_subset : B ⊆ Set.Icc (0 : ℝ) 1)
          isCompact_Icc.isBounded.measure_lt_top.ne
        simpa [Real.volume_real_Icc] using hle
      have hprod : ((2 / δ) * ‖w - z‖) * (volume.real B) < ε / 3 := by
        have h1 : ((2 / δ) * ‖w - z‖) * (volume.real B) ≤ (2 / δ) * ‖w - z‖ :=
          mul_le_of_le_one_right (by positivity) hvol
        have h2 : (2 / δ) * ‖w - z‖ < (2 / δ) * ((δ * ε) / 6) := by gcongr
        have h3 : (2 / δ) * ((δ * ε) / 6) = ε / 3 := by field_simp [hδ_pos.ne']; ring
        linarith
      exact h_int_abs.trans_lt hprod
    rw [Real.dist_eq, hdiff_eq]
    have htri :
        |((∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
            (∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖)) +
          ((∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
            (∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - z‖))| ≤
          |∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖| +
          |∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖| +
          |((∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
            (∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - z‖))| := by
      have h1 := abs_add_le
        ((∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
          (∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖))
        ((∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - w‖) -
          (∫ t in B, Real.log ‖(t : ℂ) ^ (r + 1) - z‖))
      have h2 := abs_sub
        (∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - w‖)
        (∫ t in A, Real.log ‖(t : ℂ) ^ (r + 1) - z‖)
      linarith
    linarith
  · have hpos_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖(t : ℂ) ^ (r + 1) - z‖ := by
      intro t ht
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      apply hz_mem
      refine ⟨?_, ?_, ?_⟩
      · rw [← heq, ← Complex.ofReal_pow, Complex.ofReal_im]
      · rw [← heq, ← Complex.ofReal_pow, Complex.ofReal_re]; exact pow_nonneg ht.1 _
      · rw [← heq, ← Complex.ofReal_pow, Complex.ofReal_re]; exact pow_le_one₀ ht.1 ht.2
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (r + 1) - z‖) (Set.Icc 0 1) := by fun_prop
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hcont
    let δ : ℝ := ‖(t₀ : ℂ) ^ (r + 1) - z‖
    have hδ_pos : 0 < δ := hpos_on t₀ ht₀_mem
    let δ₀ : ℝ := min (δ / 2) ((δ * ε) / 3)
    have hδ₀_pos : 0 < δ₀ := by positivity
    refine ⟨δ₀, hδ₀_pos, fun w hw ↦ ?_⟩
    have hw_norm : ‖w - z‖ < δ₀ := by simpa [Complex.dist_eq] using hw
    have hw_half : ‖w - z‖ < δ / 2 := hw_norm.trans_le (min_le_left _ _)
    have hw_eps : ‖w - z‖ < (δ * ε) / 3 := hw_norm.trans_le (min_le_right _ _)
    have hcont_w : ContinuousOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - w‖) (Set.Icc 0 1) := by
      refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
      have htz : δ ≤ ‖(t : ℂ) ^ (r + 1) - z‖ := ht₀_min ht
      have htri := norm_add_le ((t : ℂ) ^ (r + 1) - w) (w - z)
      have heq : ((t : ℂ) ^ (r + 1) - w) + (w - z) = (t : ℂ) ^ (r + 1) - z := by ring
      rw [heq] at htri
      linarith
    have hcont_z : ContinuousOn (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - z‖) (Set.Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun t ht ↦ (hpos_on t ht).ne'
    have hint_w : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - w‖) volume 0 1 :=
      hcont_w.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    have hint_z : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) ^ (r + 1) - z‖) volume 0 1 :=
      hcont_z.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    rw [Real.dist_eq, H_def, H_def, ← intervalIntegral.integral_sub hint_w hint_z]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖| ≤
          (2 / δ) * ‖w - z‖ := by
      intro t ht
      have htz : δ ≤ ‖(t : ℂ) ^ (r + 1) - z‖ := ht₀_min ht
      have htw : δ / 2 < ‖(t : ℂ) ^ (r + 1) - w‖ := by
        have htri := norm_add_le ((t : ℂ) ^ (r + 1) - w) (w - z)
        have heq : ((t : ℂ) ^ (r + 1) - w) + (w - z) = (t : ℂ) ^ (r + 1) - z := by ring
        rw [heq] at htri
        linarith
      have hnorm_diff : |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖| ≤ ‖w - z‖ := by
        calc |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖|
            ≤ ‖((t : ℂ) ^ (r + 1) - w) - ((t : ℂ) ^ (r + 1) - z)‖ := abs_norm_sub_norm_le _ _
          _ = ‖z - w‖ := by ring_nf
          _ = ‖w - z‖ := norm_sub_rev z w
      calc |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖|
          ≤ (2 / δ) * |‖(t : ℂ) ^ (r + 1) - w‖ - ‖(t : ℂ) ^ (r + 1) - z‖| :=
            abs_log_sub_log_le_of_lt hδ_pos htw (by linarith)
        _ ≤ (2 / δ) * ‖w - z‖ := mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
    have h_int_abs : |∫ t in (0 : ℝ)..1,
          (Real.log ‖(t : ℂ) ^ (r + 1) - w‖ - Real.log ‖(t : ℂ) ^ (r + 1) - z‖)| ≤
        (2 / δ) * ‖w - z‖ := by
      calc |∫ t in (0 : ℝ)..1, (Real.log ‖(t : ℂ) ^ (r + 1) - w‖ -
              Real.log ‖(t : ℂ) ^ (r + 1) - z‖)|
          ≤ ∫ t in (0 : ℝ)..1, |Real.log ‖(t : ℂ) ^ (r + 1) - w‖ -
              Real.log ‖(t : ℂ) ^ (r + 1) - z‖| :=
            intervalIntegral.abs_integral_le_integral_abs (zero_le_one : (0 : ℝ) ≤ 1)
        _ ≤ ∫ _ in (0 : ℝ)..1, ((2 / δ) * ‖w - z‖) := by
            refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              ((hint_w.sub hint_z).abs) intervalIntegrable_const hpt
        _ = (2 / δ) * ‖w - z‖ := by simp
    have hprod : (2 / δ) * ‖w - z‖ < ε := by
      have h1 : (2 / δ) * ‖w - z‖ < (2 / δ) * ((δ * ε) / 3) := by gcongr
      have h2 : (2 / δ) * ((δ * ε) / 3) = (2 / 3) * ε := by field_simp [hδ_pos.ne']
      linarith
    exact h_int_abs.trans_lt hprod

/-- Lemma 4 (`A-cont`): for each `r : ℕ`, the function `G r : ℂ → ℝ` is continuous on `ℂ`. -/
theorem continuous_G (r : ℕ) : Continuous (G r) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    let R : ℝ → ℝ := fun s ↦ (∑ j ∈ Finset.range (r + 2), s ^ j / (j.factorial : ℝ)) +
      s ^ (r + 2) / ((r + 1).factorial : ℝ) - 1
    have hR_cont : Continuous R := by
      have hs : Continuous (fun s : ℝ ↦ ∑ j ∈ Finset.range (r + 2), s ^ j / (j.factorial : ℝ)) :=
        continuous_finsetSum _ fun j _ ↦ (continuous_pow j).div_const _
      exact (hs.add ((continuous_pow (r + 2)).div_const _)).sub continuous_const
    have hR0 : R 0 = 0 := by
      dsimp [R]; rw [Finset.sum_range_succ']; simp [Finset.sum_eq_zero]
    have htend0 : Tendsto (fun w : ℂ ↦ R ‖w‖) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ ↦ R ‖w‖) 0 :=
        (hR_cont.comp continuous_norm).continuousAt
      simpa [hR0] using hc.tendsto
    have htend_log_sub : Tendsto (fun w : ℂ ↦ Real.log (1 - R ‖w‖)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ 1 - R ‖w‖) (𝓝 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend0
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1 |>.trans (by simp [Real.log_one])
    have htend_log_add : Tendsto (fun w : ℂ ↦ Real.log (1 + R ‖w‖)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ ↦ 1 + R ‖w‖) (𝓝 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add htend0
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1 |>.trans (by simp [Real.log_one])
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ),
        R ‖w‖ < 1 / 2 ∧ -Real.log (1 - R ‖w‖) < ε ∧ Real.log (1 + R ‖w‖) < ε :=
      Filter.Eventually.and (htend0 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        (Filter.Eventually.and (htend_log_sub.neg (Iio_mem_nhds (by simpa using hε)))
          (htend_log_add (Iio_mem_nhds hε)))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
    obtain ⟨hRw, hlow, hhigh⟩ := hδ hw
    have h1sub_pos : 0 < 1 - R ‖w‖ := by linarith
    have h1add_pos : 0 < 1 + R ‖w‖ := by
      have hR_nonneg : 0 ≤ R ‖w‖ := by
        dsimp [R]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        have : 0 ≤ (∑ x ∈ Finset.range (r + 1), ‖w‖ ^ (x + 1) / ((x + 1).factorial : ℝ)) +
            ‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ) := by positivity
        linarith
      linarith
    have hbounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 - R ‖w‖ ≤ ‖ampFactor r w t‖ ∧ ‖ampFactor r w t‖ ≤ 1 + R ‖w‖ := by
      intro t ht
      have hupper : ‖ampFactor r w t‖ ≤ 1 + R ‖w‖ := by
        have h := norm_ampFactor_le r w ht.1 ht.2
        have heq : (∑ j ∈ Finset.range (r + 2), ‖w‖ ^ j / (j.factorial : ℝ)) +
            ‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ) = 1 + R ‖w‖ := by
          dsimp [R]; ring
        linarith
      have hlower : 1 - R ‖w‖ ≤ ‖ampFactor r w t‖ := by
        have hnorm_sub : ‖ampFactor r w t - 1‖ ≤ R ‖w‖ := by
          rw [ampFactor_eq_sum, Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
          have hrew :
              (∑ k ∈ Finset.range (r + 1), w ^ (k + 1) / ((k + 1).factorial : ℂ)) + 1 +
                (t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ) * w ^ (r + 2) - 1 =
              (∑ x ∈ Finset.range (r + 1), w ^ (x + 1) / ((x + 1).factorial : ℂ)) +
                (t : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ) * w ^ (r + 2) := by
            ring
          have hR_eq : R ‖w‖ =
              (∑ x ∈ Finset.range (r + 1), ‖w‖ ^ (x + 1) / ((x + 1).factorial : ℝ)) +
                ‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ) := by
            dsimp [R]
            rw [Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            ring
          rw [hrew, hR_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_sum_le _ _).trans ?_
            have hs : (∑ x ∈ Finset.range (r + 1), ‖w ^ (x + 1) / ((x + 1).factorial : ℂ)‖) =
                ∑ x ∈ Finset.range (r + 1), ‖w‖ ^ (x + 1) / ((x + 1).factorial : ℝ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [norm_div, norm_pow, Complex.norm_natCast]
            exact hs.le
          · rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg ht.1, Complex.norm_natCast]
            have hpow : t ^ (r + 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
            have h1 : t ^ (r + 1) / ((r + 1).factorial : ℝ) * ‖w‖ ^ (r + 2) ≤
                1 / ((r + 1).factorial : ℝ) * ‖w‖ ^ (r + 2) := by gcongr
            linarith [show 1 / ((r + 1).factorial : ℝ) * ‖w‖ ^ (r + 2) =
              ‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ) by ring]
        have htri := norm_add_le (ampFactor r w t) (1 - ampFactor r w t)
        have h_eq : ampFactor r w t + (1 - ampFactor r w t) = (1 : ℂ) := by ring
        rw [h_eq, norm_one, norm_sub_rev] at htri
        linarith
      exact ⟨hlower, hupper⟩
    have hint_w : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖ampFactor r w t‖) volume 0 1 := by
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.log ‖ampFactor r w t‖) (Set.Icc 0 1) := by
        refine ContinuousOn.log (continuous_ampFactor r w).norm.continuousOn fun t ht ↦ ?_
        linarith [(hbounds t ht).1]
      exact hcont.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    have hlow_int : Real.log (1 - R ‖w‖) ≤ G r w := by
      rw [G_def]
      calc Real.log (1 - R ‖w‖) = ∫ _ in (0 : ℝ)..1, Real.log (1 - R ‖w‖) := by simp
        _ ≤ ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor r w t‖ := by
            refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              intervalIntegrable_const hint_w fun t ht ↦ ?_
            exact Real.log_le_log h1sub_pos (hbounds t ht).1
    have hhigh_int : G r w ≤ Real.log (1 + R ‖w‖) := by
      rw [G_def]
      calc ∫ t in (0 : ℝ)..1, Real.log ‖ampFactor r w t‖
          ≤ ∫ _ in (0 : ℝ)..1, Real.log (1 + R ‖w‖) := by
            refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              hint_w intervalIntegrable_const fun t ht ↦ ?_
            have hpos_f : 0 < ‖ampFactor r w t‖ := lt_of_lt_of_le h1sub_pos (hbounds t ht).1
            exact Real.log_le_log hpos_f (hbounds t ht).2
        _ = Real.log (1 + R ‖w‖) := by simp
    rw [Real.dist_eq, G_zero, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hcont_log :
        ContinuousAt (fun w : ℂ ↦ Real.log (‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ))) z :=
      (Real.continuousAt_log (by positivity)).comp
        (((continuous_norm.pow (r + 2)).div_const _).continuousAt)
    have hcont_H : ContinuousAt (fun w : ℂ ↦ H r (hMap r w)) z :=
      (continuous_H r).continuousAt.comp ((continuousOn_hMap r).continuousAt
        (isOpen_compl_singleton.mem_nhds hz))
    have hev_eq :
        (fun w : ℂ ↦ Real.log (‖w‖ ^ (r + 2) / ((r + 1).factorial : ℝ)) + H r (hMap r w))
          =ᶠ[𝓝 z] G r := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact (G_eq_log_add_H r hw).symm
    exact (hcont_log.add hcont_H).congr hev_eq

end Papers.arxiv_2205_10908
