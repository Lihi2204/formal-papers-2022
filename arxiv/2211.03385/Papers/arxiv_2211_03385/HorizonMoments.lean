module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Badreau, Frédéric Proïa, "Consistency
   and asymptotic normality in a class of nearly unstable processes", arXiv:2211.03385,
   https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.HorizonIsol

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Proportional-Horizon Martingale Cross-Term Negligibility

This module proves convergence in probability to zero of the normalized martingale cross-term
`(m n)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n)` along proportional horizons `m n / n → α > 0`,
extending `tendsto_measureReal_inv_smul_varMartTerm` (`\label{Lem_MartTerm}`) from Section 3.2 of
Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly
unstable processes* (`arXiv:2211.03385v2`) to general horizon sequences `m n`.

## Main declarations

* `tendsto_measureReal_inv_smul_varMartTermHorizon`: convergence in `P.real`-probability of
  `(m n)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n)` to `0` whenever `m n / n → α > 0` and
  `(1 - r n)⁻¹ / m n → 0`.

## Source correspondence

* Section 3.2–3.3 (`\label{Lem_MartTerm}`, `\label{CvgSnRenorm}`):
  `tendsto_measureReal_inv_smul_varMartTermHorizon`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

section HorizonMartingale

/-- Proportional-horizon martingale cross-term negligibility (`\label{Lem_MartTerm}` at horizon
`m n`): under `IsNearlyUnstableNoise`, exponential matrix-power decay `‖A n ^ k‖ ≤ C * r n ^ k`,
and `m n / n → α > 0` with `(1 - r n)⁻¹ / m n → 0`,
`(m n)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) → 0` in `P.real`-probability. -/
theorem tendsto_measureReal_inv_smul_varMartTermHorizon {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    {r : ℕ → ℝ}
    (hbound : ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₀, 0 ≤ r n ∧ r n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * r n ^ k)
    {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hr_lim : Tendsto (fun n : ℕ ↦ (1 - r n)⁻¹ / (m n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖})
      atTop (𝓝 0) := by
  obtain ⟨n₀, C, hC_pos, hC⟩ := hbound
  have hm_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
    filter_upwards [eventually_ge_atTop 1, hm.eventually (lt_mem_nhds (half_lt_self hα))] with
      n hn hmn
    have hpos_r : 0 < (m n : ℝ) / (n : ℝ) := (half_pos hα).trans hmn
    have hm_pos : 0 < (m n : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hpos_r
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hratio_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (m n : ℝ)) atTop (𝓝 α⁻¹) := by
    have hinv := hm.inv₀ hα.ne'
    refine hinv.congr fun n ↦ ?_
    rw [inv_div]
  have h_init_o_m :
      Tendsto (fun n : ℕ ↦ (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ))
        atTop (𝓝 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ) =
          ((n : ℝ) / (m n : ℝ)) * ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp [hn_ne]
    simpa only [mul_zero] using (hratio_lim.mul h.init_second_moment_o_n).congr'
      (hev.mono fun _ h ↦ h.symm)
  have hint_sq_le : ∀ n > n₀, 1 ≤ m n →
      Integrable (fun ω ↦ ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) P ∧
      ∫ ω, ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 ∂P ≤
        2 * (σSq * (C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P)) +
          2 * (σSq ^ 2 * ((m n : ℝ) * (C ^ 2 * (1 - r n)⁻¹))) := by
    intro n hn hm1
    obtain ⟨hr0, hr1, hpow⟩ := hC n hn
    let Z1 : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦
      ∑ k ∈ Finset.range (m n),
        Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω) ((A n ^ k).mulVec (Φ₀ n ω))
    let Z2 : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦
      ∑ k ∈ Finset.range (m n),
        Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
          (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
    have hmart_range : ∀ ω, varMartTermHorizon A Φ₀ ε n (m n) ω =
        ∑ k ∈ Finset.range (m n),
          Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (arNoiseVec p ε (k + 1) ω) := fun ω ↦ by
      rw [varMartTermHorizon_def]
      refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro k _; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
    have hsplit : ∀ ω, varMartTermHorizon A Φ₀ ε n (m n) ω = (Z1 ω)ᵀ + (Z2 ω)ᵀ := fun ω ↦ by
      rw [hmart_range]
      ext i j
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.vecMulVec_apply, arNoiseVec_apply, Z1, Z2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [varStateArray_eq_pow_add_sum]
      simp only [Pi.add_apply]
      by_cases hj : j = 0
      · subst hj; simp; ring
      · simp [hj]
    have hU_mem (k : ℕ) : MemLp (fun ω ↦ (WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω)) :
        EuclideanSpace ℝ (Fin p))) 2 P := by
      have hcont_lin : Continuous (fun v : Fin p → ℝ ↦
          (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun l _ ↦
            continuous_const.mul (continuous_apply l))
      refine (memLp_two_iff_integrable_sq_norm
        (hcont_lin.aestronglyMeasurable.comp_measurable (h.measurable_init n))).mpr ?_
      have hsq0 : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
        simpa using (h.memLp_init n).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      refine Integrable.mono' (hsq0.const_mul (‖A n ^ k‖ ^ 2))
        ((hcont_lin.aestronglyMeasurable.comp_measurable (h.measurable_init n)).norm.pow 2)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_toLp_mulVec_le (A n ^ k) (Φ₀ n ω)
      nlinarith [norm_nonneg (WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))), norm_nonneg (A n ^ k),
        norm_nonneg (WithLp.toLp 2 (Φ₀ n ω))]
    have hZ1_int : Integrable (fun ω ↦ ‖Z1 ω‖ ^ 2) P := by
      have hterm_mem (k : ℕ) :
          MemLp (fun ω ↦ (WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
            ((A n ^ k).mulVec (Φ₀ n ω))).vec : EuclideanSpace ℝ (Fin p × Fin p))) 2 P := by
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · refine ((PiLp.continuous_toLp 2 _).measurable.comp
            (measurable_pi_iff.mpr fun ij ↦ ?_)).aestronglyMeasurable
          simp only [Matrix.vec]
          have hm1' : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω ij.2) := by
            by_cases hj : ij.2 = 0
            · simp [hj, h.measurable_noise k]
            · simp [hj]
          have hm2' : Measurable (fun ω ↦ ((A n ^ k).mulVec (Φ₀ n ω)) ij.1) := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.measurable_sum _ fun l _ ↦
              measurable_const.mul ((measurable_pi_apply l).comp (h.measurable_init n))
          exact hm1'.mul hm2'
        · have hnorm_eq :
              (fun ω ↦ ‖WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
                ((A n ^ k).mulVec (Φ₀ n ω))).vec‖ ^ 2) =
                fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 *
                  (ε (k + 1) ω) ^ 2 := by
            ext ω
            rw [norm_toLp_vec_eq_frobenius, frobenius_norm_vecMulVec, norm_toLp_arNoiseVec,
              mul_pow, sq_abs, mul_comm]
          rw [hnorm_eq]
          have hc : Continuous (fun v : Fin p → ℝ ↦
              ‖WithLp.toLp 2 ((A n ^ k).mulVec v)‖ ^ 2) :=
            (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum Finset.univ fun l _ ↦
                continuous_const.mul (continuous_apply l))).norm).pow 2
          have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2)
              (fun ω ↦ (ε (k + 1) ω) ^ 2) P :=
            (h.indep_init n).comp hc.measurable ((measurable_pi_apply k).pow_const 2)
          have hsq_k : Integrable (fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2) P := by
            simpa using (hU_mem k).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
          exact IndepFun.integrable_mul hind hsq_k (h.integrable_sq_noise_succ k)
      have hsum_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (Z1 ω).vec :
          EuclideanSpace ℝ (Fin p × Fin p))) 2 P := by
        have heq : (fun ω ↦ (WithLp.toLp 2 (Z1 ω).vec : EuclideanSpace ℝ (Fin p × Fin p))) =
            ∑ k ∈ Finset.range (m n), fun ω ↦
              WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
                ((A n ^ k).mulVec (Φ₀ n ω))).vec := by
          ext ω ij
          have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p × Fin p)),
              (∑ k ∈ s, f k).ofLp ij = ∑ k ∈ s, (f k).ofLp ij := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ih => simp [Finset.sum_insert has, ih]
          rw [Finset.sum_apply, hofLp]
          simp [Z1, Matrix.vec, Matrix.sum_apply]
        rw [heq]; exact memLp_finsetSum' (Finset.range (m n)) fun k _ ↦ hterm_mem k
      have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Z1 ω).vec‖ ^ 2) P := by
        simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [norm_toLp_vec_eq_frobenius]
    have hZ2_int : Integrable (fun ω ↦ ‖Z2 ω‖ ^ 2) P := by
      have hterm_mem (k : ℕ) :
          MemLp (fun ω ↦ (WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
            (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))).vec :
            EuclideanSpace ℝ (Fin p × Fin p))) 2 P := by
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · refine ((PiLp.continuous_toLp 2 _).measurable.comp
            (measurable_pi_iff.mpr fun ij ↦ ?_)).aestronglyMeasurable
          simp only [Matrix.vec]
          have hm1' : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω ij.2) := by
            by_cases hj : ij.2 = 0
            · simp [hj, h.measurable_noise k]
            · simp [hj]
          have hm2' : Measurable (fun ω ↦
              (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) ij.1) := by
            simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
            refine Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun l _ ↦
              measurable_const.mul ?_
            by_cases hl : l = 0
            · subst hl
              have hkpos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
              simpa [Nat.sub_add_cancel hkpos] using h.measurable_noise (k - j - 1)
            · simp [hl]
          exact hm1'.mul hm2'
        · let V : Ω → Fin p → ℝ := fun ω ↦
            ∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)
          have hnorm_eq :
              (fun ω ↦ ‖WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
                (V ω)).vec‖ ^ 2) =
                fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2 * (ε (k + 1) ω) ^ 2 := by
            ext ω
            rw [norm_toLp_vec_eq_frobenius, frobenius_norm_vecMulVec, norm_toLp_arNoiseVec,
              mul_pow, sq_abs, mul_comm]
          rw [hnorm_eq]
          have hV_eq : (fun ω ↦ WithLp.toLp 2 (V ω)) =
              (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) -
                fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω)) := by
            ext ω i; simp [V, varStateArray_eq_pow_add_sum]
          have hV_sm : StronglyMeasurable[arFiltration Φ₀ ε n k]
              (fun ω ↦ WithLp.toLp 2 (V ω)) := by
            rw [hV_eq]
            have h0 : StronglyMeasurable[arFiltration Φ₀ ε n k]
                (fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))) := by
              have hc : Continuous (fun v : Fin p → ℝ ↦
                  (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
                (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
                  simp only [Matrix.mulVec, dotProduct]
                  exact continuous_finsetSum Finset.univ fun l _ ↦
                    continuous_const.mul (continuous_apply l))
              have hΦ₀ : Measurable[arFiltration Φ₀ ε n k] (Φ₀ n) := by
                rw [arFiltration_apply_of_measurable (h.measurable_init n)
                  fun j _ ↦ h.measurable_noise j]
                exact measurable_fst.comp (comap_measurable _)
              exact hc.stronglyMeasurable.comp_measurable hΦ₀
            exact (h.stronglyMeasurable_toLp_varStateArray A n k).sub h0
          have hm_ar : arFiltration Φ₀ ε n k =
              MeasurableSpace.comap
                (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance :=
            arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
          have hm_sq : Measurable[MeasurableSpace.comap
              (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance]
              (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) := by
            rw [← hm_ar]; exact ((hV_sm.norm).pow 2).measurable
          have hsq_le : MeasurableSpace.comap (fun ω ↦ (ε (k + 1) ω) ^ 2) Real.measurableSpace ≤
              MeasurableSpace.comap (ε (k + 1)) Real.measurableSpace := by
            rw [show (fun ω ↦ (ε (k + 1) ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε (k + 1) from rfl,
              ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le
          have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2)
              (fun ω ↦ (ε (k + 1) ω) ^ 2) P :=
            indep_of_indep_of_le (h.indepFun_init_prefix_noise_succ n k) hm_sq.comap_le hsq_le
          have hmem_j (j : ℕ) (hj : j ∈ Finset.range k) :
              MemLp (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) :
                EuclideanSpace ℝ (Fin p))) 2 P := by
            have hk_pos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
            have h_sq : Integrable (fun ω ↦ (ε (k - j) ω) ^ 2) P := by
              simpa [Nat.sub_add_cancel hk_pos] using h.integrable_sq_noise_succ (k - j - 1)
            have h_meas : Measurable (ε (k - j)) := by
              simpa [Nat.sub_add_cancel hk_pos] using h.measurable_noise (k - j - 1)
            have heq : (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) :
                EuclideanSpace ℝ (Fin p))) =
                fun ω ↦ ε (k - j) ω • WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) := by
              ext ω i
              simp only [arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
                Pi.single_apply]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
            rw [heq]
            refine (memLp_two_iff_integrable_sq_norm
              (h_meas.aestronglyMeasurable.smul aestronglyMeasurable_const)).mpr ?_
            have hnorm_sq : (fun ω ↦ ‖(ε (k - j) • fun _ : Ω ↦
                (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                  EuclideanSpace ℝ (Fin p))) ω‖ ^ 2) =
                fun ω ↦ ‖(WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                  EuclideanSpace ℝ (Fin p))‖ ^ 2 * (ε (k - j) ω) ^ 2 := by
              ext ω
              change ‖ε (k - j) ω •
                (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                  EuclideanSpace ℝ (Fin p))‖ ^ 2 = _
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
            rw [hnorm_sq]; exact h_sq.const_mul _
          have hV_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (V ω) : EuclideanSpace ℝ (Fin p))) 2 P := by
            have heq : (fun ω ↦ (WithLp.toLp 2 (V ω) : EuclideanSpace ℝ (Fin p))) =
                ∑ j ∈ Finset.range k, fun ω ↦
                  WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) := by
              ext ω i
              have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
                  (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
                intro s f
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s has ih => simp [Finset.sum_insert has, ih]
              rw [Finset.sum_apply, hofLp]; simp [V]
            rw [heq]; exact memLp_finsetSum' (Finset.range k) hmem_j
          have hV_sq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) P := by
            simpa using hV_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
          exact IndepFun.integrable_mul hind hV_sq (h.integrable_sq_noise_succ k)
      have hsum_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (Z2 ω).vec :
          EuclideanSpace ℝ (Fin p × Fin p))) 2 P := by
        have heq : (fun ω ↦ (WithLp.toLp 2 (Z2 ω).vec : EuclideanSpace ℝ (Fin p × Fin p))) =
            ∑ k ∈ Finset.range (m n), fun ω ↦
              WithLp.toLp 2 (Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω)
                (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))).vec := by
          ext ω ij
          have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p × Fin p)),
              (∑ k ∈ s, f k).ofLp ij = ∑ k ∈ s, (f k).ofLp ij := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ih => simp [Finset.sum_insert has, ih]
          rw [Finset.sum_apply, hofLp]
          simp [Z2, Matrix.vec, Matrix.sum_apply]
        rw [heq]; exact memLp_finsetSum' (Finset.range (m n)) fun k _ ↦ hterm_mem k
      have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Z2 ω).vec‖ ^ 2) P := by
        simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [norm_toLp_vec_eq_frobenius]
    have hZ1_le : ∫ ω, ‖Z1 ω‖ ^ 2 ∂P ≤
        σSq * (C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) := by
      let U : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun k ω ↦
        WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))
      have hexp1 : ∀ ω, ‖Z1 ω‖ ^ 2 = ∑ k ∈ Finset.range (m n), ∑ l ∈ Finset.range (m n),
          ⟪U k ω, U l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω) := by
        intro ω
        let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦
          Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω) ((A n ^ k).mulVec (Φ₀ n ω))
        have hsum_in : ⟪∑ k ∈ Finset.range (m n), M k, ∑ l ∈ Finset.range (m n), M l⟫ =
            ∑ k ∈ Finset.range (m n), ∑ l ∈ Finset.range (m n), ⟪M k, M l⟫ := by
          simp only [sum_inner, inner_sum]; rw [Finset.sum_comm]
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ k ∈ Finset.range (m n), M k, ∑ l ∈ Finset.range (m n), M l⟫ = _
        rw [hsum_in]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [M, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.vecMulVec_apply,
          arNoiseVec_apply]
        have hi0 :
            (∑ i : Fin p, ∑ j : Fin p,
              ((if i = 0 then ε (k + 1) ω else 0) * ((A n ^ k).mulVec (Φ₀ n ω)) j) *
              ((if i = 0 then ε (l + 1) ω else 0) * ((A n ^ l).mulVec (Φ₀ n ω)) j)) =
              (∑ j : Fin p, ((A n ^ k).mulVec (Φ₀ n ω)) j * ((A n ^ l).mulVec (Φ₀ n ω)) j) *
                (ε (k + 1) ω * ε (l + 1) ω) := by
          rw [Finset.sum_eq_single (0 : Fin p)]
          · simp only [↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          · intro i _ hi; simp [hi]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        rw [hi0, PiLp.inner_apply]
        simp only [U, RCLike.inner_apply, conj_trivial]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hU_ind (k l : ℕ) : IndepFun (fun ω ↦ ⟪U k ω, U l ω⟫)
          (fun ω ↦ ε (k + 1) ω * ε (l + 1) ω) P := by
        have hc1 : Continuous (fun v : Fin p → ℝ ↦
            (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum Finset.univ fun m' _ ↦
              continuous_const.mul (continuous_apply m'))
        have hc2 : Continuous (fun v : Fin p → ℝ ↦
            (WithLp.toLp 2 ((A n ^ l).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum Finset.univ fun m' _ ↦
              continuous_const.mul (continuous_apply m'))
        exact (h.indep_init n).comp (hc1.inner hc2).measurable
          ((measurable_pi_apply k).mul (measurable_pi_apply l))
      have hp_int (k l : ℕ) : Integrable (fun ω ↦
          ⟪U k ω, U l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω)) P :=
        IndepFun.integrable_mul (hU_ind k l)
          (integrable_inner_of_memLp_two (hU_mem k) (hU_mem l))
          ((h.memLp_noise_succ k).integrable_mul (h.memLp_noise_succ l))
      simp_rw [hexp1]
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hp_int k l]
      have h_eq1 :
          (∑ k ∈ Finset.range (m n), ∫ ω, ∑ l ∈ Finset.range (m n),
            ⟪U k ω, U l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P) =
          σSq * ∑ k ∈ Finset.range (m n), ∫ ω, ‖U k ω‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finsetSum _ fun l _ ↦ hp_int k l, Finset.sum_eq_single k]
        · rw [(hU_ind k k).integral_fun_mul_eq_mul_integral
            (integrable_inner_of_memLp_two (hU_mem k) (hU_mem k)).aestronglyMeasurable
            ((h.memLp_noise_succ k).integrable_mul (h.memLp_noise_succ k)).aestronglyMeasurable]
          simp only [real_inner_self_eq_norm_sq, ← sq, h.integral_sq_noise_succ k, mul_comm]
        · intro l _ hlk
          rw [(hU_ind k l).integral_fun_mul_eq_mul_integral
            (integrable_inner_of_memLp_two (hU_mem k) (hU_mem l)).aestronglyMeasurable
            ((h.memLp_noise_succ k).integrable_mul (h.memLp_noise_succ l)).aestronglyMeasurable,
            (h.indep_noise.indepFun hlk.symm).integral_fun_mul_eq_mul_integral
              (h.integrable_noise_succ k).aestronglyMeasurable
              (h.integrable_noise_succ l).aestronglyMeasurable,
            h.integral_noise_succ k, zero_mul, mul_zero]
        · intro hmem; exact (hmem hk).elim
      rw [h_eq1]
      refine mul_le_mul_of_nonneg_left ?_ h.σSq_pos.le
      calc
        ∑ k ∈ Finset.range (m n), ∫ ω, ‖U k ω‖ ^ 2 ∂P
          ≤ ∑ k ∈ Finset.range (m n),
              C ^ 2 * ((r n) ^ 2) ^ k * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hsq0 : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
                simpa using (h.memLp_init n).integrable_norm_rpow
                  (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
              have hsqk : Integrable (fun ω ↦ ‖U k ω‖ ^ 2) P := by
                simpa using (hU_mem k).integrable_norm_rpow
                  (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
              calc
                ∫ ω, ‖U k ω‖ ^ 2 ∂P
                  ≤ ∫ ω, (C ^ 2 * ((r n) ^ 2) ^ k) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
                      refine integral_mono hsqk (hsq0.const_mul _) fun ω ↦ ?_
                      have h1 : ‖U k ω‖ ≤ C * r n ^ k * ‖WithLp.toLp 2 (Φ₀ n ω)‖ :=
                        (norm_toLp_mulVec_le (A n ^ k) (Φ₀ n ω)).trans
                          (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))
                      have h2 : ‖U k ω‖ ^ 2 ≤ (C * r n ^ k * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) h1 2
                      calc
                        ‖U k ω‖ ^ 2 ≤ (C * r n ^ k * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 := h2
                        _ = (C ^ 2 * ((r n) ^ 2) ^ k) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by ring
                _ = (C ^ 2 * ((r n) ^ 2) ^ k) * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
                      integral_const_mul _ _
        _ = C ^ 2 * (∑ k ∈ Finset.range (m n), ((r n) ^ 2) ^ k) *
              ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 (m n))
                  (sq_nonneg C))
                (integral_nonneg fun _ ↦ sq_nonneg _)
    have hZ2_le : ∫ ω, ‖Z2 ω‖ ^ 2 ∂P ≤
        σSq ^ 2 * ((m n : ℝ) * (C ^ 2 * (1 - r n)⁻¹)) := by
      let V : ℕ → Ω → Fin p → ℝ := fun k ω ↦
        ∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)
      let VLp : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun k ω ↦ WithLp.toLp 2 (V k ω)
      have hexp2 : ∀ ω, ‖Z2 ω‖ ^ 2 = ∑ k ∈ Finset.range (m n), ∑ l ∈ Finset.range (m n),
          ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω) := by
        intro ω
        let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦
          Matrix.vecMulVec (arNoiseVec p ε (k + 1) ω) (V k ω)
        have hsum_in : ⟪∑ k ∈ Finset.range (m n), M k, ∑ l ∈ Finset.range (m n), M l⟫ =
            ∑ k ∈ Finset.range (m n), ∑ l ∈ Finset.range (m n), ⟪M k, M l⟫ := by
          simp only [sum_inner, inner_sum]; rw [Finset.sum_comm]
        rw [← real_inner_self_eq_norm_sq]
        change ⟪∑ k ∈ Finset.range (m n), M k, ∑ l ∈ Finset.range (m n), M l⟫ = _
        rw [hsum_in]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [M, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.vecMulVec_apply,
          arNoiseVec_apply]
        have hi0 :
            (∑ i : Fin p, ∑ j : Fin p,
              ((if i = 0 then ε (k + 1) ω else 0) * V k ω j) *
              ((if i = 0 then ε (l + 1) ω else 0) * V l ω j)) =
              (∑ j : Fin p, V k ω j * V l ω j) * (ε (k + 1) ω * ε (l + 1) ω) := by
          rw [Finset.sum_eq_single (0 : Fin p)]
          · simp only [↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          · intro i _ hi; simp [hi]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        rw [hi0, PiLp.inner_apply]
        simp only [VLp, RCLike.inner_apply, conj_trivial]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hV_mem (k : ℕ) : MemLp (VLp k) 2 P := by
        have hmem_j (j : ℕ) (hj : j ∈ Finset.range k) :
            MemLp (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) :
              EuclideanSpace ℝ (Fin p))) 2 P := by
          have hk_pos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
          have h_sq : Integrable (fun ω ↦ (ε (k - j) ω) ^ 2) P := by
            simpa [Nat.sub_add_cancel hk_pos] using h.integrable_sq_noise_succ (k - j - 1)
          have h_meas : Measurable (ε (k - j)) := by
            simpa [Nat.sub_add_cancel hk_pos] using h.measurable_noise (k - j - 1)
          have heq : (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) :
              EuclideanSpace ℝ (Fin p))) =
              fun ω ↦ ε (k - j) ω • WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) := by
            ext ω i
            simp only [arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Pi.single_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
          rw [heq]
          refine (memLp_two_iff_integrable_sq_norm
            (h_meas.aestronglyMeasurable.smul aestronglyMeasurable_const)).mpr ?_
          have hnorm_sq : (fun ω ↦ ‖(ε (k - j) • fun _ : Ω ↦
              (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                EuclideanSpace ℝ (Fin p))) ω‖ ^ 2) =
              fun ω ↦ ‖(WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                EuclideanSpace ℝ (Fin p))‖ ^ 2 * (ε (k - j) ω) ^ 2 := by
            ext ω
            change ‖ε (k - j) ω •
              (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                EuclideanSpace ℝ (Fin p))‖ ^ 2 = _
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
          rw [hnorm_sq]; exact h_sq.const_mul _
        have heq : VLp k =
            ∑ j ∈ Finset.range k, fun ω ↦
              WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) := by
          ext ω i
          have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
              (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ih => simp [Finset.sum_insert has, ih]
          rw [Finset.sum_apply, hofLp]; simp [VLp, V]
        rw [heq]; exact memLp_finsetSum' (Finset.range k) hmem_j
      have hV_sm (k : ℕ) : StronglyMeasurable[arFiltration Φ₀ ε n k] (VLp k) := by
        have hV_eq : VLp k =
            (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) -
              fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω)) := by
          ext ω i; simp [VLp, V, varStateArray_eq_pow_add_sum]
        rw [hV_eq]
        have h0 : StronglyMeasurable[arFiltration Φ₀ ε n k]
            (fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))) := by
          have hc : Continuous (fun v : Fin p → ℝ ↦
              (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
            (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
              simp only [Matrix.mulVec, dotProduct]
              exact continuous_finsetSum Finset.univ fun l _ ↦
                continuous_const.mul (continuous_apply l))
          have hΦ₀ : Measurable[arFiltration Φ₀ ε n k] (Φ₀ n) := by
            rw [arFiltration_apply_of_measurable (h.measurable_init n)
              fun j _ ↦ h.measurable_noise j]
            exact measurable_fst.comp (comap_measurable _)
          exact hc.stronglyMeasurable.comp_measurable hΦ₀
        exact (h.stronglyMeasurable_toLp_varStateArray A n k).sub h0
      have hV_ind_diag (k : ℕ) :
          IndepFun (fun ω ↦ ‖VLp k ω‖ ^ 2) (fun ω ↦ (ε (k + 1) ω) ^ 2) P := by
        have hm_ar : arFiltration Φ₀ ε n k =
            MeasurableSpace.comap
              (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance :=
          arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
        have hm1 : Measurable[MeasurableSpace.comap
            (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance]
            (fun ω ↦ ‖VLp k ω‖ ^ 2) := by
          rw [← hm_ar]; exact (((hV_sm k).norm).pow 2).measurable
        have hsq_le : MeasurableSpace.comap (fun ω ↦ (ε (k + 1) ω) ^ 2) Real.measurableSpace ≤
            MeasurableSpace.comap (ε (k + 1)) Real.measurableSpace := by
          rw [show (fun ω ↦ (ε (k + 1) ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε (k + 1) from rfl,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le
        exact indep_of_indep_of_le (h.indepFun_init_prefix_noise_succ n k) hm1.comap_le hsq_le
      have hcross_ind (k l : ℕ) (hkl : k < l) :
          IndepFun (fun ω ↦ ⟪VLp k ω, VLp l ω⟫ * ε (k + 1) ω)
            (ε (l + 1)) P := by
        have hm_ar : arFiltration Φ₀ ε n l =
            MeasurableSpace.comap
              (fun ω ↦ (Φ₀ n ω, fun i : Fin l ↦ ε (i.val + 1) ω)) inferInstance :=
          arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
        have hk_sm : StronglyMeasurable[arFiltration Φ₀ ε n l] (VLp k) :=
          (hV_sm k).mono ((arFiltration Φ₀ ε n).mono hkl.le)
        have heps_sm : Measurable[arFiltration Φ₀ ε n l] (ε (k + 1)) := by
          rw [hm_ar]
          let π : (Fin p → ℝ) × (Fin l → ℝ) → ℝ := fun q ↦ q.2 ⟨k, hkl⟩
          have hπ : Measurable π := (measurable_pi_apply (⟨k, hkl⟩ : Fin l)).comp measurable_snd
          exact hπ.comp (comap_measurable _)
        have hm1 : Measurable[MeasurableSpace.comap
            (fun ω ↦ (Φ₀ n ω, fun i : Fin l ↦ ε (i.val + 1) ω)) inferInstance]
            (fun ω ↦ ⟪VLp k ω, VLp l ω⟫ * ε (k + 1) ω) := by
          rw [← hm_ar]
          exact (((hk_sm.inner (hV_sm l)).mono le_rfl).measurable).mul heps_sm
        exact indep_of_indep_of_le_left (h.indepFun_init_prefix_noise_succ n l) hm1.comap_le
      have hdiag_int (m' : ℕ) :
          Integrable (fun ω ↦ ‖VLp m' ω‖ ^ 2 * (ε (m' + 1) ω) ^ 2) P := by
        have hV_sq_int : Integrable (fun ω ↦ ‖VLp m' ω‖ ^ 2) P := by
          simpa using (hV_mem m').integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
        have hm := (hV_ind_diag m').integrable_mul hV_sq_int (h.integrable_sq_noise_succ m')
        exact hm
      have hm_smul (m' : ℕ) : MemLp (fun ω ↦ ε (m' + 1) ω • VLp m' ω) 2 P := by
        refine (memLp_two_iff_integrable_sq_norm
          ((h.measurable_noise m').aestronglyMeasurable.smul
            (hV_mem m').aestronglyMeasurable)).mpr ?_
        have heq : (fun ω ↦ ‖(ε (m' + 1) • VLp m') ω‖ ^ 2) =
            fun ω ↦ ‖VLp m' ω‖ ^ 2 * (ε (m' + 1) ω) ^ 2 := by
          ext ω; change ‖ε (m' + 1) ω • VLp m' ω‖ ^ 2 = _
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
        rw [heq]; exact hdiag_int m'
      have hp_int (k l : ℕ) : Integrable (fun ω ↦
          ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω)) P := by
        refine (integrable_inner_of_memLp_two (hm_smul k) (hm_smul l)).congr
          (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
      have hcross_lt (k l : ℕ) (hkl : k < l) :
          ∫ ω, ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P = 0 := by
        have heq :
            (fun ω ↦ ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω)) =
              fun ω ↦ (⟪VLp k ω, VLp l ω⟫ * ε (k + 1) ω) * ε (l + 1) ω := by ext ω; ring
        have hint_l : Integrable (fun ω ↦ ⟪VLp k ω, VLp l ω⟫ * ε (k + 1) ω) P := by
          refine (integrable_inner_of_memLp_two (hm_smul k) (hV_mem l)).congr
            (Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [inner_smul_left, conj_trivial]; ring
        rw [heq, (hcross_ind k l hkl).integral_fun_mul_eq_mul_integral hint_l.aestronglyMeasurable
          (h.integrable_noise_succ l).aestronglyMeasurable, h.integral_noise_succ l, mul_zero]
      simp_rw [hexp2]
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hp_int k l]
      have h_eq2 :
          (∑ k ∈ Finset.range (m n), ∫ ω, ∑ l ∈ Finset.range (m n),
            ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P) =
          σSq * ∑ k ∈ Finset.range (m n), ∫ ω, ‖VLp k ω‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finsetSum _ fun l _ ↦ hp_int k l, Finset.sum_eq_single k]
        · have heq : (fun ω ↦ ⟪VLp k ω, VLp k ω⟫ * (ε (k + 1) ω * ε (k + 1) ω)) =
              fun ω ↦ ‖VLp k ω‖ ^ 2 * (ε (k + 1) ω) ^ 2 := by
            ext ω; rw [real_inner_self_eq_norm_sq, ← sq]
          have hV_sq_m : AEStronglyMeasurable (fun ω ↦ ‖VLp k ω‖ ^ 2) P :=
            (((hV_sm k).mono ((arFiltration Φ₀ ε n).le k)).norm.pow 2).aestronglyMeasurable
          rw [heq, (hV_ind_diag k).integral_fun_mul_eq_mul_integral hV_sq_m
            (h.integrable_sq_noise_succ k).aestronglyMeasurable, h.integral_sq_noise_succ k,
            mul_comm]
        · intro l _ hlk
          rcases lt_trichotomy k l with hlt | rfl | hgt
          · exact hcross_lt k l hlt
          · exact (hlk rfl).elim
          · have heq_s : (fun ω ↦ ⟪VLp k ω, VLp l ω⟫ * (ε (k + 1) ω * ε (l + 1) ω)) =
                fun ω ↦ ⟪VLp l ω, VLp k ω⟫ * (ε (l + 1) ω * ε (k + 1) ω) := by
              ext ω; rw [real_inner_comm, mul_comm (ε (k + 1) ω) (ε (l + 1) ω)]
            rw [heq_s]; exact hcross_lt l k hgt
        · intro hmem; exact (hmem hk).elim
      rw [h_eq2]
      have hVk_le (k : ℕ) : ∫ ω, ‖VLp k ω‖ ^ 2 ∂P ≤ σSq * (C ^ 2 * (1 - r n)⁻¹) := by
        let w : ℕ → EuclideanSpace ℝ (Fin p) := fun j ↦
          WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))
        have hexp_v : ∀ ω, ‖VLp k ω‖ ^ 2 =
            ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k,
              ⟪w j, w l⟫ * (ε (k - j) ω * ε (k - l) ω) := by
          intro ω
          rw [← real_inner_self_eq_norm_sq]
          have hvec (j : ℕ) :
              (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) :
                EuclideanSpace ℝ (Fin p)) = ε (k - j) ω • w j := by
            ext i
            simp only [w, arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Pi.single_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
          have hsum_lp : VLp k ω = ∑ j ∈ Finset.range k, ε (k - j) ω • w j := by
            ext i
            have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
                (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s has ih => simp [Finset.sum_insert has, ih]
            rw [hofLp]
            simp only [VLp, V, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hvj := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp i) (hvec j)
            simpa only [WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul] using hvj
          rw [hsum_lp, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
        have hpi (j l : ℕ) (hj : j ∈ Finset.range k) (hl : l ∈ Finset.range k) :
            Integrable (fun ω ↦ ⟪w j, w l⟫ * (ε (k - j) ω * ε (k - l) ω)) P := by
          have hj_pos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
          have hl_pos : 1 ≤ k - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
          have hm1' : MemLp (ε (k - j)) 2 P := by
            simpa [Nat.sub_add_cancel hj_pos] using h.memLp_noise_succ (k - j - 1)
          have hm2' : MemLp (ε (k - l)) 2 P := by
            simpa [Nat.sub_add_cancel hl_pos] using h.memLp_noise_succ (k - l - 1)
          exact (hm1'.integrable_mul hm2').const_mul _
        simp_rw [hexp_v]
        rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun l hl ↦ hpi j l hj hl]
        have hdiag_v :
            (∑ j ∈ Finset.range k, ∫ ω, ∑ l ∈ Finset.range k,
              ⟪w j, w l⟫ * (ε (k - j) ω * ε (k - l) ω) ∂P) =
            σSq * ∑ j ∈ Finset.range k, ‖w j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [integral_finsetSum _ fun l hl ↦ hpi j l hj hl, Finset.sum_eq_single j]
          · simp only [real_inner_self_eq_norm_sq, integral_const_mul, ← sq]
            have hj_pos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
            have hvar : ∫ ω, (ε (k - j) ω) ^ 2 ∂P = σSq := by
              simpa [Nat.sub_add_cancel hj_pos] using h.integral_sq_noise_succ (k - j - 1)
            rw [hvar, mul_comm]
          · intro l hl hlj
            have hj_pos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
            have hl_pos : 1 ≤ k - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
            have hne_sub : k - j - 1 ≠ k - l - 1 := by
              have := Finset.mem_range.mp hj
              have := Finset.mem_range.mp hl
              omega
            rw [integral_const_mul]
            have hind := h.indep_noise.indepFun hne_sub
            have hmul0 : ∫ ω, ε (k - j) ω * ε (k - l) ω ∂P = 0 := by
              have heq_f : (fun ω ↦ ε (k - j) ω * ε (k - l) ω) =
                  fun ω ↦ ε ((k - j - 1) + 1) ω * ε ((k - l - 1) + 1) ω := by
                ext ω; rw [Nat.sub_add_cancel hj_pos, Nat.sub_add_cancel hl_pos]
              rw [heq_f, hind.integral_fun_mul_eq_mul_integral
                (h.integrable_noise_succ _).aestronglyMeasurable
                (h.integrable_noise_succ _).aestronglyMeasurable,
                h.integral_noise_succ _, zero_mul]
            rw [hmul0, mul_zero]
          · intro hmem; exact (hmem hj).elim
        rw [hdiag_v]
        refine mul_le_mul_of_nonneg_left ?_ h.σSq_pos.le
        calc
          ∑ j ∈ Finset.range k, ‖w j‖ ^ 2
            ≤ ∑ j ∈ Finset.range k, (C * r n ^ j) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                refine (norm_toLp_mulVec_le (A n ^ j) (Pi.single 0 1)).trans ?_
                rw [norm_toLp_single_zero, abs_one, mul_one]; exact hpow j
          _ = C ^ 2 * ∑ j ∈ Finset.range k, ((r n) ^ 2) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ C ^ 2 * (1 - r n)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 k)
                  (sq_nonneg C)
      calc
        σSq * ∑ k ∈ Finset.range (m n), ∫ ω, ‖VLp k ω‖ ^ 2 ∂P
          ≤ σSq * ∑ _ ∈ Finset.range (m n), (σSq * (C ^ 2 * (1 - r n)⁻¹)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hVk_le k) h.σSq_pos.le
        _ = σSq ^ 2 * ((m n : ℝ) * (C ^ 2 * (1 - r n)⁻¹)) := by simp; ring
    have hZ_norm_meas : Measurable (fun ω ↦ ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) := by
      have heq_f : (fun ω ↦ ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) =
          fun ω ↦ ∑ i : Fin p, ∑ j : Fin p, (varMartTermHorizon A Φ₀ ε n (m n) ω i j) ^ 2 := by
        ext ω
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [heq_f]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      have hentry_m : Measurable (fun ω ↦ varMartTermHorizon A Φ₀ ε n (m n) ω i j) := by
        simp_rw [hmart_range, Matrix.sum_apply]
        refine Finset.measurable_sum _ fun k _ ↦ ?_
        simp only [Matrix.vecMulVec_apply]
        have hm1' : Measurable (fun ω ↦ varStateArray A Φ₀ ε n k ω i) :=
          (measurable_pi_apply i).comp
            ((h.stronglyMeasurable_varStateArray A n k).mono
              ((arFiltration Φ₀ ε n).le k)).measurable
        have hm2' : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω j) := by
          by_cases hj : j = 0
          · subst hj; simpa using h.measurable_noise k
          · simp [hj]
        exact hm1'.mul hm2'
      exact hentry_m.pow_const 2
    have hZ_int : Integrable (fun ω ↦ ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) P := by
      refine ((hZ1_int.const_mul 2).add (hZ2_int.const_mul 2)).mono'
        hZ_norm_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), hsplit]
      have htri : ‖(Z1 ω)ᵀ + (Z2 ω)ᵀ‖ ≤ ‖Z1 ω‖ + ‖Z2 ω‖ := by
        simpa only [Matrix.frobenius_norm_transpose] using norm_add_le (Z1 ω)ᵀ (Z2 ω)ᵀ
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Z1 ω‖ - ‖Z2 ω‖)]
    refine ⟨hZ_int, ?_⟩
    have hZ_le_sum : ∫ ω, ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 ∂P ≤
        ∫ ω, (2 * ‖Z1 ω‖ ^ 2 + 2 * ‖Z2 ω‖ ^ 2) ∂P := by
      refine integral_mono hZ_int ((hZ1_int.const_mul 2).add (hZ2_int.const_mul 2)) fun ω ↦ ?_
      rw [hsplit]
      have htri : ‖(Z1 ω)ᵀ + (Z2 ω)ᵀ‖ ≤ ‖Z1 ω‖ + ‖Z2 ω‖ := by
        simpa only [Matrix.frobenius_norm_transpose] using norm_add_le (Z1 ω)ᵀ (Z2 ω)ᵀ
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖Z1 ω‖ - ‖Z2 ω‖)]
    rw [integral_add (hZ1_int.const_mul 2) (hZ2_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hZ_le_sum
    nlinarith [h.σSq_pos]
  have hlim_sq : Tendsto (fun n : ℕ ↦
      ∫ ω, ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦
        integral_nonneg fun _ ↦ sq_nonneg _) ?_
      (by
        have h1 : Tendsto (fun n : ℕ ↦ (2 * σSq * C ^ 2) *
            (((1 - r n)⁻¹ / (m n : ℝ)) *
              ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ)))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (hr_lim.mul h_init_o_m).const_mul (2 * σSq * C ^ 2)
        have h2 : Tendsto (fun n : ℕ ↦ (2 * σSq ^ 2 * C ^ 2) * ((1 - r n)⁻¹ / (m n : ℝ)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using hr_lim.const_mul (2 * σSq ^ 2 * C ^ 2)
        simpa only [add_zero] using h1.add h2 :
        Tendsto (fun n : ℕ ↦
          (2 * σSq * C ^ 2) *
              (((1 - r n)⁻¹ / (m n : ℝ)) *
                ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ))) +
            (2 * σSq ^ 2 * C ^ 2) * ((1 - r n)⁻¹ / (m n : ℝ))) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop n₀, hm_ge] with n hn hm1
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
    have heq : (fun ω ↦ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) =
        fun ω ↦ ((m n : ℝ) ^ 2)⁻¹ * ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 := by
      ext ω; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
        mul_pow, inv_pow]
    rw [heq, integral_const_mul]
    calc
      ((m n : ℝ) ^ 2)⁻¹ * ∫ ω, ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 ∂P
        ≤ ((m n : ℝ) ^ 2)⁻¹ *
            (2 * (σSq * (C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P)) +
              2 * (σSq ^ 2 * ((m n : ℝ) * (C ^ 2 * (1 - r n)⁻¹)))) :=
            mul_le_mul_of_nonneg_left (hint_sq_le n hn hm1).2 (by positivity)
      _ = (2 * σSq * C ^ 2) *
            (((1 - r n)⁻¹ / (m n : ℝ)) *
              ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ))) +
          (2 * σSq ^ 2 * C ^ 2) * ((1 - r n)⁻¹ / (m n : ℝ)) := by
            field_simp [hm_pos.ne']
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [zero_div] using hlim_sq.div_const (δ ^ 2))
  filter_upwards [eventually_gt_atTop n₀, hm_ge] with n hn hm1
  have hint_n : Integrable (fun ω ↦ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) P := by
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
    have heq : (fun ω ↦ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2) =
        fun ω ↦ ((m n : ℝ) ^ 2)⁻¹ * ‖varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 := by
      ext ω; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le),
        mul_pow, inv_pow]
    rw [heq]
    exact (hint_sq_le n hn hm1).1.const_mul _
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_n (δ ^ 2)
  have hsub : {ω | δ ≤ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖} ⊆
      {ω | δ ^ 2 ≤ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2} :=
    fun ω hω ↦ pow_le_pow_left₀ hδ.le hω 2
  calc
    P.real {ω | δ ≤ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖}
      ≤ P.real {ω | δ ^ 2 ≤ ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2} :=
          measureReal_mono hsub
    _ ≤ (∫ ω, ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ ^ 2 ∂P) / δ ^ 2 := by
          rw [measureReal_def]
          exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hmark

end HorizonMartingale

end Papers.arxiv_2211_03385
