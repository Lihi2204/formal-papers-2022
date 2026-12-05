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

public import Papers.arxiv_2211_03385.AnisotropicRate

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Proportional-Horizon Boundary Term Negligibility

This module proves convergence in probability to zero of the normalized boundary term
`(m n)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n)` along proportional horizons `m n / n → α > 0`,
extending `tendsto_measureReal_inv_smul_varIsolTerm` (`\label{Lem_IsolTerm}`) from Section 3.2 of
Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly
unstable processes* (`arXiv:2211.03385v2`) to general horizon sequences `m n`.

## Main declarations

* `tendsto_measureReal_inv_smul_varIsolTermHorizon`: convergence in `P.real`-probability of
  `(m n)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n)` to `0` whenever `m n / n → α > 0` and
  `(1 - r n)⁻¹ / m n → 0`.

## Source correspondence

* Section 3.2–3.3 (`\label{Lem_IsolTerm}`, `\label{CvgSnRenorm}`):
  `tendsto_measureReal_inv_smul_varIsolTermHorizon`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

section HorizonBoundary

/-- Proportional-horizon boundary term negligibility (`\label{Lem_IsolTerm}` at horizon `m n`):
under `IsNearlyUnstableNoise`, exponential matrix-power decay `‖A n ^ k‖ ≤ C * r n ^ k`, and
`m n / n → α > 0` with `(1 - r n)⁻¹ / m n → 0`, `(m n)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) → 0`
in `P.real`-probability. -/
theorem tendsto_measureReal_inv_smul_varIsolTermHorizon {p : ℕ} [NeZero p]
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
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(m n : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) ω‖})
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
  have h_state_prob :
      Tendsto (fun n : ℕ ↦ P.real {ω | δ / 2 ≤
        ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
          (varStateArray A Φ₀ ε n (m n) ω)‖}) atTop (𝓝 0) := by
    have hδ4 : 0 < δ / 4 := by linarith
    have h_init_part :
        Tendsto (fun n : ℕ ↦ P.real {ω | δ / 4 ≤
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2)})
          atTop (𝓝 0) := by
      have hint : ∀ n, Integrable (fun ω ↦
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2)) P := fun n ↦ by
        have hcont_lin : Continuous (fun v : Fin p → ℝ ↦
            (WithLp.toLp 2 ((A n ^ m n).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finsetSum Finset.univ fun l _ ↦
              continuous_const.mul (continuous_apply l))
        have hsq0 : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
          simpa using (h.memLp_init n).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
        have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2) P := by
          refine Integrable.mono' (hsq0.const_mul (‖A n ^ m n‖ ^ 2))
            ((hcont_lin.aestronglyMeasurable.comp_measurable (h.measurable_init n)).norm.pow 2)
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := norm_toLp_mulVec_le (A n ^ m n) (Φ₀ n ω)
          nlinarith [norm_nonneg (WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))),
            norm_nonneg (A n ^ m n), norm_nonneg (WithLp.toLp 2 (Φ₀ n ω))]
        exact (hsq.const_mul 2).const_mul _
      have hlim : Tendsto (fun n : ℕ ↦
          ∫ ω, (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2) ∂P)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n ↦
            integral_nonneg fun ω ↦ by positivity) ?_
          (by simpa only [mul_zero] using h_init_o_m.const_mul (2 * C ^ 2) :
            Tendsto (fun n : ℕ ↦ (2 * C ^ 2) *
              ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ))) atTop (𝓝 0))
        filter_upwards [eventually_gt_atTop n₀] with n hn
        obtain ⟨hr0, hr1, hpow⟩ := hC n hn
        have hr_pow_le : r n ^ m n ≤ 1 := pow_le_one₀ hr0 hr1.le
        have hle_ω : ∀ ω,
            (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2) ≤
              (2 * C ^ 2 * (m n : ℝ)⁻¹) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := fun ω ↦ by
          have hn1 : ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ≤
              C * ‖WithLp.toLp 2 (Φ₀ n ω)‖ := by
            refine (norm_toLp_mulVec_le (A n ^ m n) (Φ₀ n ω)).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (hpow (m n)).trans (mul_le_of_le_one_right hC_pos.le hr_pow_le)
          have hsq : ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2 ≤
              C ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
            nlinarith [norm_nonneg (WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))),
              norm_nonneg (WithLp.toLp 2 (Φ₀ n ω))]
          have hm_nonneg : 0 ≤ (m n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          calc
            (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2)
              ≤ (m n : ℝ)⁻¹ * (2 * (C ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) hm_nonneg
            _ = (2 * C ^ 2 * (m n : ℝ)⁻¹) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by ring
        have hint_rhs : Integrable (fun ω ↦
            (2 * C ^ 2 * (m n : ℝ)⁻¹) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
          have hsq0 : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
            simpa using (h.memLp_init n).integrable_norm_rpow
              (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
          exact hsq0.const_mul _
        calc
          ∫ ω, (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2) ∂P
            ≤ ∫ ω, (2 * C ^ 2 * (m n : ℝ)⁻¹) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
                integral_mono (hint n) hint_rhs hle_ω
          _ = (2 * C ^ 2) * ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ)) := by
                rw [integral_const_mul]; ring
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ ?_) (by simpa only [zero_div] using hlim.div_const (δ / 4))
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ by positivity) (hint n) (δ / 4)
      rw [measureReal_def]
      exact (le_div_iff₀' hδ4).mpr hmark
    have h_tail_part :
        Tendsto (fun n : ℕ ↦ P.real {ω | δ / 4 ≤
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2)})
          atTop (𝓝 0) := by
      have htail_int : ∀ n > n₀,
          ∫ ω, ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2 ∂P ≤
          σSq * (C ^ 2 * (1 - r n)⁻¹) := by
        intro n hn
        obtain ⟨hr0, hr1, hpow⟩ := hC n hn
        let u : ℕ → EuclideanSpace ℝ (Fin p) := fun j ↦
          WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))
        have hexp : ∀ ω,
            ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
              (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2 =
            ∑ j ∈ Finset.range (m n), ∑ l ∈ Finset.range (m n),
              ⟪u j, u l⟫ * (ε (m n - j) ω * ε (m n - l) ω) := by
          intro ω
          rw [← real_inner_self_eq_norm_sq]
          have hvec (j : ℕ) :
              (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
                EuclideanSpace ℝ (Fin p)) = ε (m n - j) ω • u j := by
            ext i
            simp only [u, arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Pi.single_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs <;> ring
          have hsum_lp :
              (WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
                (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
                EuclideanSpace ℝ (Fin p)) =
              ∑ j ∈ Finset.range (m n), ε (m n - j) ω • u j := by
            ext i
            have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
                (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s has ih => simp [Finset.sum_insert has, ih]
            rw [hofLp]
            simp only [Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i) (hvec j)
          rw [hsum_lp, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [inner_smul_left, inner_smul_right, conj_trivial]
          ring
        have hprod_int (j l : ℕ) (hj : j ∈ Finset.range (m n)) (hl : l ∈ Finset.range (m n)) :
            Integrable (fun ω ↦
              ⟪u j, u l⟫ * (ε (m n - j) ω * ε (m n - l) ω)) P := by
          have hj_pos : 1 ≤ m n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
          have hl_pos : 1 ≤ m n - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
          have hm1 : MemLp (ε (m n - j)) 2 P := by
            simpa [Nat.sub_add_cancel hj_pos] using h.memLp_noise_succ (m n - j - 1)
          have hm2 : MemLp (ε (m n - l)) 2 P := by
            simpa [Nat.sub_add_cancel hl_pos] using h.memLp_noise_succ (m n - l - 1)
          exact (hm1.integrable_mul hm2).const_mul _
        simp_rw [hexp]
        rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun l hl ↦ hprod_int j l hj hl]
        have hdiag_sum :
            (∑ j ∈ Finset.range (m n), ∫ ω, ∑ l ∈ Finset.range (m n),
              ⟪u j, u l⟫ * (ε (m n - j) ω * ε (m n - l) ω) ∂P) =
            σSq * ∑ j ∈ Finset.range (m n), ‖u j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [integral_finsetSum _ fun l hl ↦ hprod_int j l hj hl, Finset.sum_eq_single j]
          · simp only [real_inner_self_eq_norm_sq, integral_const_mul, ← sq]
            have hj_pos : 1 ≤ m n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
            have hvar : ∫ ω, (ε (m n - j) ω) ^ 2 ∂P = σSq := by
              simpa [Nat.sub_add_cancel hj_pos] using h.integral_sq_noise_succ (m n - j - 1)
            rw [hvar, mul_comm]
          · intro l hl hlj
            have hj_pos : 1 ≤ m n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
            have hl_pos : 1 ≤ m n - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
            have hne_sub : m n - j - 1 ≠ m n - l - 1 := by
              have := Finset.mem_range.mp hj
              have := Finset.mem_range.mp hl
              omega
            rw [integral_const_mul]
            have hind := h.indep_noise.indepFun hne_sub
            have hmul0 : ∫ ω, ε (m n - j) ω * ε (m n - l) ω ∂P = 0 := by
              have heq_f : (fun ω ↦ ε (m n - j) ω * ε (m n - l) ω) =
                  fun ω ↦ ε ((m n - j - 1) + 1) ω * ε ((m n - l - 1) + 1) ω := by
                ext ω; rw [Nat.sub_add_cancel hj_pos, Nat.sub_add_cancel hl_pos]
              rw [heq_f, IndepFun.integral_fun_mul_eq_mul_integral hind
                (h.integrable_noise_succ _).aestronglyMeasurable
                (h.integrable_noise_succ _).aestronglyMeasurable,
                h.integral_noise_succ _, zero_mul]
            rw [hmul0, mul_zero]
          · intro hmem; exact (hmem hj).elim
        rw [hdiag_sum]
        refine mul_le_mul_of_nonneg_left ?_ h.σSq_pos.le
        calc
          ∑ j ∈ Finset.range (m n), ‖u j‖ ^ 2
            ≤ ∑ j ∈ Finset.range (m n), (C * r n ^ j) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                refine (norm_toLp_mulVec_le (A n ^ j) (Pi.single 0 1)).trans ?_
                rw [norm_toLp_single_zero, abs_one, mul_one]; exact hpow j
          _ = C ^ 2 * ∑ j ∈ Finset.range (m n), ((r n) ^ 2) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ C ^ 2 * (1 - r n)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 (m n))
                  (sq_nonneg C)
      have hint_t : ∀ n, Integrable (fun ω ↦
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2)) P := fun n ↦ by
        have hmem_j (j : ℕ) (hj : j ∈ Finset.range (m n)) :
            MemLp (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
              EuclideanSpace ℝ (Fin p))) 2 P := by
          have hj_pos : 1 ≤ m n - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
          have h_sq : Integrable (fun ω ↦ (ε (m n - j) ω) ^ 2) P := by
            simpa [Nat.sub_add_cancel hj_pos] using h.integrable_sq_noise_succ (m n - j - 1)
          have h_meas : Measurable (ε (m n - j)) := by
            simpa [Nat.sub_add_cancel hj_pos] using h.measurable_noise (m n - j - 1)
          have heq : (fun ω ↦ (WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
              EuclideanSpace ℝ (Fin p))) =
              fun ω ↦ ε (m n - j) ω • WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) := by
            ext ω i
            simp only [arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Pi.single_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
          rw [heq]
          refine (memLp_two_iff_integrable_sq_norm
            (h_meas.aestronglyMeasurable.smul aestronglyMeasurable_const)).mpr ?_
          have hnorm_sq : (fun ω ↦ ‖(ε (m n - j) • fun _ : Ω ↦
              (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                EuclideanSpace ℝ (Fin p))) ω‖ ^ 2) =
              fun ω ↦ ‖(WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) :
                EuclideanSpace ℝ (Fin p))‖ ^ 2 * (ε (m n - j) ω) ^ 2 := by
            ext ω
            change ‖ε (m n - j) ω •
              (WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1)) : EuclideanSpace ℝ (Fin p))‖ ^ 2 = _
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
          rw [hnorm_sq]; exact h_sq.const_mul _
        have hsum_mem : MemLp (fun ω ↦ (WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
            EuclideanSpace ℝ (Fin p))) 2 P := by
          have heq : (fun ω ↦ (WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
              (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) :
              EuclideanSpace ℝ (Fin p))) =
              ∑ j ∈ Finset.range (m n), fun ω ↦
                WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) := by
            ext ω i
            have hofLp : ∀ (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
                (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s has ih => simp [Finset.sum_insert has, ih]
            rw [Finset.sum_apply, hofLp]; simp
          rw [heq]; exact memLp_finsetSum' (Finset.range (m n)) hmem_j
        have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2) P := by
          simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
        exact (hsq.const_mul 2).const_mul _
      have hlim_t : Tendsto (fun n : ℕ ↦
          ∫ ω, (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2) ∂P)
          atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n ↦
            integral_nonneg fun ω ↦ by positivity) ?_
          (by simpa only [mul_zero] using hr_lim.const_mul (2 * σSq * C ^ 2) :
            Tendsto (fun n : ℕ ↦ (2 * σSq * C ^ 2) * ((1 - r n)⁻¹ / (m n : ℝ)))
              atTop (𝓝 0))
        filter_upwards [eventually_gt_atTop n₀] with n hn
        rw [integral_const_mul, integral_const_mul]
        calc
          (m n : ℝ)⁻¹ * (2 * ∫ ω, ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
              (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2 ∂P)
            ≤ (m n : ℝ)⁻¹ * (2 * (σSq * (C ^ 2 * (1 - r n)⁻¹))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (htail_int n hn) (by norm_num))
                  (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = (2 * σSq * C ^ 2) * ((1 - r n)⁻¹ / (m n : ℝ)) := by ring
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ ?_) (by simpa only [zero_div] using hlim_t.div_const (δ / 4))
      have hmark := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ by positivity) (hint_t n) (δ / 4)
      rw [measureReal_def]
      exact (le_div_iff₀' hδ4).mpr hmark
    have hsum_st : Tendsto (fun n : ℕ ↦
        P.real {ω | δ / 4 ≤
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2)} +
        P.real {ω | δ / 4 ≤
          (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2)}) atTop (𝓝 0) := by
      simpa only [add_zero] using h_init_part.add h_tail_part
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_st
    let S₁ : Set Ω := {ω | δ / 4 ≤
      (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2)}
    let S₂ : Set Ω := {ω | δ / 4 ≤
      (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
        (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2)}
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    dsimp only [S₁, S₂, Set.mem_ofPred_eq] at hnot
    have h1 := lt_of_not_ge (fun hle ↦ hnot.1 hle)
    have h2 := lt_of_not_ge (fun hle ↦ hnot.2 hle)
    have hnorm_st :
        ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
          (varStateArray A Φ₀ ε n (m n) ω)‖ ≤
        (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2) +
        (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
          (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        frobenius_norm_vecMulVec, ← sq]
      have hvec_sp : WithLp.toLp 2 (varStateArray A Φ₀ ε n (m n) ω) =
          WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω)) +
            WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
              (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)) := by
        ext i; simp [varStateArray_eq_pow_add_sum]
      have hsq_le : ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n (m n) ω)‖ ^ 2 ≤
          2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2 +
            2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
              (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2 := by
        rw [hvec_sp]
        have htri := norm_add_le
          (WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω)))
          (WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω)))
        have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [sq_nonneg (‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ -
          ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
            (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖)]
      calc
        (m n : ℝ)⁻¹ * ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n (m n) ω)‖ ^ 2
          ≤ (m n : ℝ)⁻¹ * (2 * ‖WithLp.toLp 2 ((A n ^ m n).mulVec (Φ₀ n ω))‖ ^ 2 +
              2 * ‖WithLp.toLp 2 (∑ j ∈ Finset.range (m n),
                (A n ^ j).mulVec (arNoiseVec p ε (m n - j) ω))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = _ := by ring
    exact not_le_of_gt (by linarith :
      ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
        (varStateArray A Φ₀ ε n (m n) ω)‖ < δ / 2) hω
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have h_init0_prob :
      Tendsto (fun n : ℕ ↦ P.real {ω | δ / 2 ≤
        ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa only [zero_div] using h_init_o_m.div_const (δ / 2))
    have hint0 : Integrable (fun ω ↦ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) P := by
      have heq : (fun ω ↦ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) =
          fun ω ↦ (m n : ℝ)⁻¹ * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          frobenius_norm_vecMulVec, sq]
      rw [heq]
      have hsq0 : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2) P := by
        simpa using (h.memLp_init n).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      exact hsq0.const_mul _
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hint0 (δ / 2)
    have hint_eq : ∫ ω, ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ ∂P =
        (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (m n : ℝ) := by
      have heq : (fun ω ↦ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) =
          fun ω ↦ (m n : ℝ)⁻¹ * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
          frobenius_norm_vecMulVec, sq]
      rw [heq, integral_const_mul, div_eq_inv_mul]
    rw [measureReal_def, ← hint_eq]
    exact (le_div_iff₀' hδ2).mpr hmark
  have hsum_all : Tendsto (fun n : ℕ ↦
      P.real {ω | δ / 2 ≤ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖} +
      P.real {ω | δ / 2 ≤ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
        (varStateArray A Φ₀ ε n (m n) ω)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using h_init0_prob.add h_state_prob
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_all
  let S₁ : Set Ω := {ω | δ / 2 ≤ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤ ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
    (varStateArray A Φ₀ ε n (m n) ω)‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  dsimp only [S₁, S₂, Set.mem_ofPred_eq] at hnot
  have h1 := lt_of_not_ge (fun hle ↦ hnot.1 hle)
  have h2 := lt_of_not_ge (fun hle ↦ hnot.2 hle)
  have hnorm : ‖(m n : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) ω‖ ≤
      ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ +
        ‖(m n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n (m n) ω)
          (varStateArray A Φ₀ ε n (m n) ω)‖ := by
    rw [varIsolTermHorizon_def, smul_sub]; exact norm_sub_le _ _
  exact not_le_of_gt (by linarith :
    ‖(m n : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) ω‖ < δ) hω

end HorizonBoundary

end Papers.arxiv_2211_03385
