/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma and Ajay K. Sharma,
   "Compact and order bounded sum of weighted differentiation composition operators",
   arXiv:2211.08845v1, https://arxiv.org/abs/2211.08845. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08845.OrderBoundedness

/-!
# Counterexamples and Joint Non-Vacuity Witnesses (`arXiv:2211.08845v1`)

This module formalizes counterexamples to printed misstatements in `Sum_of_WCO.tex`
(`arXiv:2211.08845v1`) together with a joint non-vacuity witness across Theorems 1, 2, and 3
under standard Lean axioms:

1. `disproof_def_order_bounded_quantifier_order`: refutes the reversed-quantifier definition
   of order boundedness (`Sum_of_WCO.tex:98`).
2. `disproof_lemma_1_growth_sign`: refutes the printed exponent sign
   `‖p_m‖_{A^{-α}} ≍ m^α` in Lemma 1 (, `Sum_of_WCO.tex:121`).
3. `disproof_theorem_1A_e_missing_zero`: refutes the literal `m^γ` condition in
   Theorem 1(A)(e) (, `Sum_of_WCO.tex:155`) when `m = 0` is omitted.
4. `disproof_theorem_3A_v_missing_zero`: refutes the literal `m^γ` condition in
   Theorem 3(A)(v) (, `Sum_of_WCO.tex:496`) when `m = 0` is omitted.
5. `disproof_theorem_2A_iv_hInfty`: refutes condition `(iv)` of Theorem 2(A) (,
   `Sum_of_WCO.tex:329`) for $X = H^\infty(\mathbb{D})$.
6. `disproof_theorem_3A_ii_sup_outside_integral`: refutes the spurious $\sup_{z \in \mathbb{D}}$
   outside the $L^q(\mu)$ condition in Theorem 3(A)(ii)–(iii) (,
   `Sum_of_WCO.tex:491–494`).
7. `nonvacuity_joint_theorems_1_2_3`: joint non-vacuity witness for Theorems 1, 2 (and Lemma 4),
   and 3 across $H^\infty$, $A^{-1}$, $A_0^2$, and $H^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08845

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

private lemma lintegral_sum_range_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (M : ℕ) (f : ℕ → α → ℝ≥0∞) (hf : ∀ m : ℕ, Measurable (f m)) :
    (∫⁻ x, ∑ m ∈ Finset.range M, f m x ∂μ) = ∑ m ∈ Finset.range M, ∫⁻ x, f m x ∂μ := by
  induction M with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [lintegral_add_left (Finset.measurable_sum _ fun m _ ↦ hf m), ih]

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ d ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc 1 - ((d + 1 : ℕ) : ℝ) * x
        ≤ (1 - (d : ℝ) * x) * (1 - x) := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg x)]
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (d + 1) := (pow_succ (1 - x) d).symm

private lemma harmonic_dyadic_ge (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / ((m : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hsplit, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + m : ℕ) : ℝ) + 1) := by
      have hterm : ∀ m ∈ Finset.range (2 ^ k),
          (1 : ℝ) / (2 * (2 ^ k : ℝ)) ≤ (1 : ℝ) / (((2 ^ k + m : ℕ) : ℝ) + 1) := by
        intro m hm
        have hm' : m < 2 ^ k := Finset.mem_range.mp hm
        have hle : ((2 ^ k + m : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ k : ℝ) := by
          have : 2 ^ k + m + 1 ≤ 2 * 2 ^ k := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by positivity) hle
      calc (1 : ℝ) / 2
          = (2 ^ k : ℝ) * ((1 : ℝ) / (2 * (2 ^ k : ℝ))) := by
            have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
            field_simp [h2k.ne']
        _ = ∑ _m ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * (2 ^ k : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + m : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    push_cast at htail ⊢
    linarith

private lemma exists_op_of_hasBoundedDiskWeightSum {X : Type*} [Norm X] [FunLike X ℂ ℂ]
    {ν : ℂ → ℝ} [IsDiskWeight ν] {u : ℕ → ℂ → ℂ} {τ : ℂ → ℂ} {n : ℕ}
    (hu : ∀ k ≤ n, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1))
    (hτ : IsHolomorphicSelfMapOnDisk τ) (γ : ℝ)
    (hX_holo : ∀ f : X, DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hX_norm_nn : ∀ f : X, 0 ≤ ‖f‖)
    (hderiv : ∃ C : ℝ, 0 < C ∧ ∀ (f : X) (k : ℕ), k ≤ n →
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖iteratedDeriv k f z‖ ≤ C * ‖f‖ * (1 - ‖z‖ ^ 2) ^ (-((k : ℝ) + γ)))
    (hb : HasBoundedDiskWeightSum ν u τ γ n) :
    ∃ T : X → DiskWeightedBanachSpace ν,
      ∀ (f : X) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z := by
  obtain ⟨C, hC0, hderiv⟩ := hderiv
  obtain ⟨M, _, hM⟩ := hb
  have hbound : ∀ (f : X) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      ν z * ‖sumWeightedDiffComp u τ n f z‖ ≤ C * M * ‖f‖ := by
    intro f z hz
    have hν_nn : 0 ≤ ν z := (IsDiskWeight.pos hz).le
    rw [sumWeightedDiffComp_apply_of_mem u τ n f hz]
    calc ν z * ‖∑ k ∈ Finset.range (n + 1), u k z * iteratedDeriv k f (τ z)‖
        ≤ ν z * ∑ k ∈ Finset.range (n + 1), ‖u k z * iteratedDeriv k f (τ z)‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n + 1), ν z * (‖u k z‖ * ‖iteratedDeriv k f (τ z)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ν z * (‖u k z‖ * (C * ‖f‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hdk := hderiv f k hk_le (τ z) (hτ.mapsTo hz)
          gcongr
      _ = C * ‖f‖ * ∑ k ∈ Finset.range (n + 1), diskWeightQuotient ν u τ γ k z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [diskWeightQuotient_def]; ring
      _ ≤ C * ‖f‖ * M := by
          gcongr
          · exact mul_nonneg hC0.le (hX_norm_nn f)
          · exact hM z hz
      _ = C * M * ‖f‖ := by ring
  let T : X → DiskWeightedBanachSpace ν := fun f ↦
    sumWeightedDiffCompWeighted u τ n ν hu hτ f (hX_holo f) (hbound f)
  refine ⟨T, fun f z ↦ ?_⟩
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact sumWeightedDiffCompWeighted_apply_of_mem u τ n ν hu hτ f (hX_holo f) (hbound f) hz
  · rw [sumWeightedDiffCompWeighted_apply_of_notMem u τ n ν hu hτ f (hX_holo f) (hbound f) hz,
      sumWeightedDiffComp_apply_of_notMem u τ n f hz]

/-- Refutes the reversed-quantifier definition of order boundedness (`Sum_of_WCO.tex:98`) on
$X = A_0^1(\mathbb{D})$, $n = 0$, $\tau(z) = z$, $u_0(z) = 1$, $q = 1$, $\mu = dA_0$. -/
theorem disproof_def_order_bounded_quantifier_order :
    let u : ℕ → ℂ → ℂ := fun _ _ ↦ 1
    let τ : ℂ → ℂ := id
    let μ : Measure ℂ := normalizedWeightedDiskAreaMeasure 0
    (∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    (∀ f : NormalizedWeightedBergmanSpace 1 0, ‖f‖ ≤ 1 →
      ∃ h : ℂ → ℝ, InDiskLq h 1 μ ∧ ∀ᵐ z ∂μ, ‖sumWeightedDiffComp u τ 0 f z‖ ≤ h z) ∧
    ¬ IsOrderBoundedDiskOperator
      (fun f : NormalizedWeightedBergmanSpace 1 0 ↦ sumWeightedDiffComp u τ 0 f) 1 μ := by
  intro u τ μ
  have hu : ∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1) := fun _ _ ↦ differentiableOn_const _
  have hτ : IsHolomorphicSelfMapOnDisk τ :=
    (isHolomorphicSelfMapOnDisk_iff τ).mpr ⟨differentiableOn_id, mapsTo_id _⟩
  refine ⟨hu, hτ, fun f _ ↦ ?_, fun hOB ↦ ?_⟩
  · refine ⟨fun z ↦ ‖f z‖, ?_, Eventually.of_forall fun z ↦ ?_⟩
    · rw [inDiskLq_def]
      refine ⟨f.measurable.norm, fun _ ↦ norm_nonneg _, ?_⟩
      have hl : ∫⁻ z, ‖f z‖ₑ ^ (1 : ℝ) ∂μ < ⊤ := by
        simpa only [guardedEnormRpow_of_pos zero_lt_one] using f.lintegral_lt_top
      have hcongr : (fun z : ℂ ↦ ENNReal.ofReal ‖f z‖ ^ (1 : ℝ)) =
          fun z : ℂ ↦ ‖f z‖ₑ ^ (1 : ℝ) := by
        ext z
        rw [ofReal_norm]
      rwa [hcongr]
    · by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [sumWeightedDiffComp_apply_of_mem, u, τ, hz]
      · simp [sumWeightedDiffComp_apply_of_notMem, hz, f.eq_zero_of_notMem hz]
  · have hq_lq : InDiskLq (diskUnweightedQuotient u τ 2 0) 1 μ := by
      have h3 := theorem_3B_bergman zero_lt_one (by norm_num : (-1 : ℝ) < 0) hu hτ zero_lt_one μ
      have hq3 : HasLqDiskUnweightedQuotient u τ ((0 + 2) / 1) 0 1 μ := (h3.out 1 3).mp hOB
      simpa [div_one, zero_add] using hq3 0 le_rfl
    rw [inDiskLq_def] at hq_lq
    have hlt : ∫⁻ z, ENNReal.ofReal (diskUnweightedQuotient u τ 2 0 z) ∂μ < ⊤ := by
      simpa only [ENNReal.rpow_one] using hq_lq.2.2
    have hpolar := Complex.lintegral_normalizedWeightedDiskAreaMeasure
      (α := 0) (by norm_num : (-1 : ℝ) < 0)
      (hg := (measurable_diskUnweightedQuotient (hu 0 le_rfl) hτ 2).ennreal_ofReal)
    rw [hpolar] at hlt
    have heq_int : (∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
            ∫⁻ ψ : AddCircle (1 : ℝ),
              ENNReal.ofReal (diskUnweightedQuotient u τ 2 0
                ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
              ∂PolydiscHardyCore.unitCircleMeasure) =
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hr.1
      have hr1 : r < 1 := hr.2
      have hcirc : ∀ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (diskUnweightedQuotient u τ 2 0
            ((r : ℂ) * PolydiscHardyCore.circleChar ψ)) =
          ENNReal.ofReal ((1 - r ^ 2) ^ (-2 : ℝ)) := by
        intro ψ
        have hz : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact hr1
        rw [diskUnweightedQuotient_apply_of_mem u τ 2 0 hz]
        simp only [u, τ, id_eq, norm_one, one_mul, Nat.cast_zero, zero_add]
        have hnorm : ‖(r : ℂ) * PolydiscHardyCore.circleChar ψ‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
        rw [hnorm]
      simp_rw [hcirc, lintegral_const, measure_univ, mul_one]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [zero_add, mul_one, Real.rpow_zero]
    rw [heq_int] at hlt
    have hbound : ∀ M : ℕ, (M : ℝ≥0∞) ≤
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (-2 : ℝ)) := by
      intro M
      have hterm_le : ∀ r ∈ Ioo (0 : ℝ) 1,
          ∑ m ∈ Finset.range M, ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m) ≤
            ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (-2 : ℝ)) := by
        intro r hr
        have hrsq0 : 0 ≤ r ^ 2 := sq_nonneg r
        have hrsq1 : r ^ 2 < 1 := by
          have hr0 : 0 < r := hr.1
          have hr1 : r < 1 := hr.2
          nlinarith
        have hsum := Complex.hasSum_one_sub_mul_rpow_real hrsq0 hrsq1 2
        have hle_sum : ∑ m ∈ Finset.range M, risingCoeff 2 m * (r ^ 2) ^ m ≤
            (1 - r ^ 2) ^ (-2 : ℝ) := by
          rw [← hsum.tsum_eq]
          exact hsum.summable.sum_le_tsum (Finset.range M) fun m _ ↦
            mul_nonneg (Complex.risingCoeff_nonneg (by norm_num) m) (pow_nonneg hrsq0 m)
        have hle_mul : ∑ m ∈ Finset.range M, 2 * r * (r ^ 2) ^ m * risingCoeff 2 m ≤
            2 * r * (1 - r ^ 2) ^ (-2 : ℝ) := by
          have hr0 : 0 ≤ r := hr.1.le
          have := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 2 * r)
          refine (le_of_eq ?_).trans this
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by
          have hr0 : 0 ≤ r := hr.1.le
          exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hrsq0 m))
            (Complex.risingCoeff_nonneg (by norm_num) m)]
        exact ENNReal.ofReal_le_ofReal hle_mul
      have hmono : ∑ m ∈ Finset.range M,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m) ≤
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ (-2 : ℝ)) := by
        rw [← lintegral_sum_range_eq (volume.restrict (Ioo (0 : ℝ) 1)) M
          (fun m r ↦ ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m))
          fun m ↦ by fun_prop]
        exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hterm_le)
      have hsum_eq : ∑ m ∈ Finset.range M,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m) =
          (M : ℝ≥0∞) := by
        have hterm_eq : ∀ m ∈ Finset.range M,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m) = 1 := by
          intro m _
          have hrc_pos : 0 < risingCoeff 2 m := by
            rw [Complex.risingCoeff_def]
            refine div_pos (Finset.prod_pos fun i _ ↦ by positivity) (by positivity)
          have hrad := Complex.lintegral_radial_pow_mul_one_sub_sq_rpow
            (α := 0) (by norm_num : (-1 : ℝ) < 0) m
          have hmul_eq : (fun r : ℝ ↦ ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m)) =
              fun r : ℝ ↦ ENNReal.ofReal (risingCoeff 2 m) *
                ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ) * (r ^ 2) ^ m) := by
            ext r
            rw [← ENNReal.ofReal_mul hrc_pos.le]
            congr 1
            simp only [zero_add, mul_one, Real.rpow_zero]
            ring
          rw [hmul_eq, lintegral_const_mul _ (by fun_prop), hrad,
            ← ENNReal.ofReal_mul hrc_pos.le, zero_add, mul_inv_cancel₀ hrc_pos.ne',
            ENNReal.ofReal_one]
        calc ∑ m ∈ Finset.range M,
              ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m * risingCoeff 2 m)
            = ∑ _m ∈ Finset.range M, (1 : ℝ≥0∞) := Finset.sum_congr rfl hterm_eq
          _ = (M : ℝ≥0∞) := by simp
      exact hsum_eq ▸ hmono
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
    exact absurd (hbound M) (not_le_of_gt hM)

/-- Refutes the printed exponent sign `‖p_m‖_{A^{-α}} ≍ m^α` in Lemma 1 (,
`Sum_of_WCO.tex:121`) for every `α > 0`. -/
theorem disproof_lemma_1_growth_sign {α : ℝ} (hα : 0 < α) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ α ≤ ‖DiskGrowthSpace.monomial α hα.le m‖ := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((2 / c) ^ (1 / α)))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
    exact_mod_cast this.le
  have hm2 : (2 / c) ^ (1 / α) < m := (le_max_right _ _).trans_lt hm
  have h1 : 2 < c * (m : ℝ) ^ α := by
    have hpow : 2 / c < (m : ℝ) ^ α := by
      calc 2 / c = ((2 / c) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        _ < (m : ℝ) ^ α := Real.rpow_lt_rpow (by positivity) hm2 hα
    calc 2 = c * (2 / c) := by field_simp [hc.ne']
      _ < c * (m : ℝ) ^ α := mul_lt_mul_of_pos_left hpow hc
  have hnorm := DiskGrowthSpace.norm_monomial_le_one α hα.le m
  linarith [hle m hm1]

/-- Refutes the literal `m^γ` condition in Theorem 1(A)(e) (,
`Sum_of_WCO.tex:155`) for $X = A^{-1}(\mathbb{D})$, $n = 0$, $\nu(z) = 1$, $\tau(z) = 0$,
$u_0(z) = (1 - z)^{-1}$. -/
theorem disproof_theorem_1A_e_missing_zero :
    let u : ℕ → ℂ → ℂ := fun _ z ↦ (1 - z)⁻¹
    let τ : ℂ → ℂ := fun _ ↦ 0
    let ν : ℂ → ℝ := fun _ ↦ 1
    (∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
      ν z * ((m : ℝ) ^ (1 : ℝ) * ‖sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z‖) ≤ M) ∧
    ¬ MapsIntoWeightedBanachBounded (X := DiskGrowthSpace 1) u τ 0 ν := by
  intro u τ ν
  have hu : ∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1) := by
    intro _ _
    refine (differentiableOn_const 1 |>.sub differentiableOn_id).inv fun z hz ↦ ?_
    intro h0
    have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hτ : IsHolomorphicSelfMapOnDisk τ :=
    (isHolomorphicSelfMapOnDisk_iff τ).mpr
      ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  refine ⟨hu, hτ, ⟨0, le_rfl, fun m z hz ↦ ?_⟩, fun hbdd ↦ ?_⟩
  · by_cases hm : m = 0
    · subst hm
      simp
    · have h0 : sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z = 0 := by
        rw [sumWeightedDiffComp_apply_of_mem _ _ _ _ hz]
        simp [u, τ, zero_pow hm]
      simp [h0]
  · have hq_all : ∀ k ≤ 0, HasBoundedDiskWeightQuotient ν u τ 1 k :=
      ((theorem_1A_growth (ν := ν) zero_lt_one hu hτ).out 1 3).mp hbdd
    have hq : HasBoundedDiskWeightQuotient ν u τ 1 0 := hq_all 0 le_rfl
    obtain ⟨M, hM0, hM⟩ := hq
    set R : ℝ := M + 2
    have hR_pos : 0 < R := by positivity
    set r : ℝ := 1 - 1 / R
    have hr0 : 0 ≤ r := by
      have : 1 / R ≤ 1 := div_le_one_of_le₀ (by linarith) hR_pos.le
      linarith
    have hr1 : r < 1 := by
      have : 0 < 1 / R := by positivity
      linarith
    have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr1
    have hval := hM (r : ℂ) hmem
    rw [diskWeightQuotient_def] at hval
    have h1r : (1 : ℂ) - (r : ℂ) = ((1 / R : ℝ) : ℂ) := by
      push_cast [r]; ring
    simp only [ν, one_mul, u, τ, norm_zero, sq, zero_mul, sub_zero, Nat.cast_zero, zero_add,
      Real.rpow_neg_one, inv_one, mul_one] at hval
    rw [norm_inv, h1r, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
      inv_inv] at hval
    linarith

/-- Refutes the literal `m^γ` condition in Theorem 3(A)(v) (,
`Sum_of_WCO.tex:496`) for $X = A^{-1}(\mathbb{D})$, $n = 0$, $q = 1$, $\mu = dA_0$,
$\tau(z) = 0$, $u_0(z) = ((1 - z)^2)^{-1}$. -/
theorem disproof_theorem_3A_v_missing_zero :
    let u : ℕ → ℂ → ℂ := fun _ z ↦ ((1 - z) ^ 2)⁻¹
    let τ : ℂ → ℂ := fun _ ↦ 0
    let μ : Measure ℂ := normalizedWeightedDiskAreaMeasure 0
    (∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    InDiskLq (fun z : ℂ ↦
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then
          ⨆ m : ℕ, (m : ℝ) ^ (1 : ℝ) * ‖sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z‖
        else 0) 1 μ ∧
    ¬ IsOrderBoundedDiskOperator
      (fun f : DiskGrowthSpace 1 ↦ sumWeightedDiffComp u τ 0 f) 1 μ := by
  intro u τ μ
  have hu : ∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1) := by
    intro _ _
    refine ((differentiableOn_const 1 |>.sub differentiableOn_id).pow 2).inv fun z hz ↦ ?_
    intro h0
    have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz1 : z = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h0)).symm
    rw [hz1, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hτ : IsHolomorphicSelfMapOnDisk τ :=
    (isHolomorphicSelfMapOnDisk_iff τ).mpr
      ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  have hzero_sup : (fun z : ℂ ↦
      by classical exact
        if z ∈ ball (0 : ℂ) 1 then
          ⨆ m : ℕ, (m : ℝ) ^ (1 : ℝ) * ‖sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z‖
        else 0) = 0 := by
    ext z
    classical
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, ↓reduceIte]
      have hterm : ∀ m : ℕ,
          (m : ℝ) ^ (1 : ℝ) * ‖sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z‖ = 0 := by
        intro m
        by_cases hm : m = 0
        · subst hm; simp
        · have h0 : sumWeightedDiffComp u τ 0 (fun w : ℂ ↦ w ^ m) z = 0 := by
            rw [sumWeightedDiffComp_apply_of_mem _ _ _ _ hz]
            simp [u, τ, zero_pow hm]
          simp [h0]
      simp_rw [hterm]
      simp
    · simp [hz]
  refine ⟨hu, hτ, ?_, fun hOB ↦ ?_⟩
  · rw [hzero_sup, inDiskLq_def]
    exact ⟨measurable_zero, fun _ ↦ le_rfl, by simp⟩
  · have hq_lq : InDiskLq (diskUnweightedQuotient u τ 1 0) 1 μ := by
      have h3 := theorem_3A_growth zero_lt_one hu hτ zero_lt_one μ
      have hq3 : HasLqDiskUnweightedQuotient u τ 1 0 1 μ := (h3.out 1 3).mp hOB
      exact hq3 0 le_rfl
    rw [inDiskLq_def] at hq_lq
    have hlt : ∫⁻ z, ENNReal.ofReal (diskUnweightedQuotient u τ 1 0 z) ∂μ < ⊤ := by
      simpa only [ENNReal.rpow_one] using hq_lq.2.2
    have hpolar := Complex.lintegral_normalizedWeightedDiskAreaMeasure
      (α := 0) (by norm_num : (-1 : ℝ) < 0)
      (hg := (measurable_diskUnweightedQuotient (hu 0 le_rfl) hτ 1).ennreal_ofReal)
    rw [hpolar] at hlt
    have hlow : ∀ M : ℕ, ENNReal.ofReal (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) ≤
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
            ∫⁻ ψ : AddCircle (1 : ℝ),
              ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
              ∂PolydiscHardyCore.unitCircleMeasure := by
      intro M
      have hterm_le : ∀ r ∈ Ioo (0 : ℝ) 1,
          ∑ m ∈ Finset.range M, ENNReal.ofReal (2 * r * (r ^ 2) ^ m) ≤
            ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
              ∫⁻ ψ : AddCircle (1 : ℝ),
                ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                  ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
                ∂PolydiscHardyCore.unitCircleMeasure := by
        intro r hr
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2
        let f : AddCircle (1 : ℝ) → ℂ := fun ψ ↦
          (1 - (r : ℂ) * PolydiscHardyCore.circleChar ψ)⁻¹
        have hf_sum : ∀ ψ : AddCircle (1 : ℝ),
            HasSum (fun m : ℕ ↦ (r : ℂ) ^ m * PolydiscHardyCore.circleChar ψ ^ m) (f ψ) := by
          intro ψ
          have hnorm_lt : ‖(r : ℂ) * PolydiscHardyCore.circleChar ψ‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
            exact hr1
          simpa [f, mul_pow] using hasSum_geometric_of_norm_lt_one hnorm_lt
        have hb_sum : Summable fun m : ℕ ↦ ‖(r : ℂ) ^ m‖ := by
          have : (fun m : ℕ ↦ ‖(r : ℂ) ^ m‖) = fun m : ℕ ↦ r ^ m := by
            ext m; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          rw [this]
          exact summable_geometric_of_lt_one hr0.le hr1
        have hparseval := Complex.hasSum_norm_sq_unitCircle hb_sum hf_sum
        have hpartial : ∑ m ∈ Finset.range M, (r ^ 2) ^ m ≤
            ∫ ψ : AddCircle (1 : ℝ), ‖f ψ‖ ^ 2 ∂PolydiscHardyCore.unitCircleMeasure := by
          have hsq : ∀ m : ℕ, ‖(r : ℂ) ^ m‖ ^ 2 = (r ^ 2) ^ m := by
            intro m
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← pow_mul, mul_comm,
              pow_mul]
          simp_rw [← hsq]
          rw [← hparseval.tsum_eq]
          exact hparseval.summable.sum_le_tsum (Finset.range M) fun m _ ↦ sq_nonneg _
        have hcont_f : Continuous f := by
          refine Continuous.inv₀ (continuous_const.sub (continuous_const.mul
            PolydiscHardyCore.continuous_circleChar)) fun ψ h0 ↦ ?_
          have hnorm : ‖(r : ℂ) * PolydiscHardyCore.circleChar ψ‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
          have : (r : ℂ) * PolydiscHardyCore.circleChar ψ = 1 := (sub_eq_zero.mp h0).symm
          rw [this, norm_one] at hnorm
          linarith
        have hint_f : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ ‖f ψ‖ ^ 2)
            PolydiscHardyCore.unitCircleMeasure :=
          (hcont_f.norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hlint_eq : (∫⁻ ψ : AddCircle (1 : ℝ),
              ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
              ∂PolydiscHardyCore.unitCircleMeasure) =
            ENNReal.ofReal (∫ ψ : AddCircle (1 : ℝ), ‖f ψ‖ ^ 2
              ∂PolydiscHardyCore.unitCircleMeasure) := by
          have hfn : (fun ψ : AddCircle (1 : ℝ) ↦
                ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                  ((r : ℂ) * PolydiscHardyCore.circleChar ψ))) =
              fun ψ : AddCircle (1 : ℝ) ↦ ENNReal.ofReal (‖f ψ‖ ^ 2) := by
            ext ψ
            have hz : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
                PolydiscHardyCore.norm_circleChar, mul_one]
              exact hr1
            rw [diskUnweightedQuotient_apply_of_mem u τ 1 0 hz]
            simp only [u, τ, norm_inv, norm_pow, norm_zero, zero_pow two_ne_zero, sub_zero,
              Nat.cast_zero, zero_add, Real.rpow_neg_one, inv_one, mul_one]
            congr 1
            simp only [f, norm_inv, inv_pow]
          rw [hfn, ← ofReal_integral_eq_lintegral_ofReal hint_f
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        rw [hlint_eq, ← ENNReal.ofReal_mul (by positivity)]
        have hr_pow : ENNReal.ofReal (∑ m ∈ Finset.range M, 2 * r * (r ^ 2) ^ m) =
            ∑ m ∈ Finset.range M, ENNReal.ofReal (2 * r * (r ^ 2) ^ m) :=
          ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity
        rw [← hr_pow]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoef : 2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ) = 2 * r := by simp
        rw [hcoef, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hpartial (by positivity)
      have hmono : ∑ m ∈ Finset.range M,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m) ≤
          ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
              ∫⁻ ψ : AddCircle (1 : ℝ),
                ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                  ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
                ∂PolydiscHardyCore.unitCircleMeasure := by
        rw [← lintegral_sum_range_eq (volume.restrict (Ioo (0 : ℝ) 1)) M
          (fun m r ↦ ENNReal.ofReal (2 * r * (r ^ 2) ^ m))
          fun m ↦ by fun_prop]
        exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hterm_le)
      have hsum_eq : ∑ m ∈ Finset.range M,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m) =
          ENNReal.ofReal (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) := by
        have hterm_eq : ∀ m : ℕ,
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (r ^ 2) ^ m) =
              ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
          intro m
          have hrad := Complex.lintegral_radial_pow_mul_one_sub_sq_rpow
            (α := 0) (by norm_num : (-1 : ℝ) < 0) m
          have hrc : risingCoeff (0 + 2) m = (m : ℝ) + 1 := by
            clear hrad
            induction m with
            | zero => simp [Complex.risingCoeff_zero]
            | succ k ih =>
              rw [Complex.risingCoeff_succ, ih]
              have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
              push_cast
              field_simp [hk1]
              ring
          have heq : (fun r : ℝ ↦ ENNReal.ofReal (2 * r * (r ^ 2) ^ m)) =
              fun r : ℝ ↦
                ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ) * (r ^ 2) ^ m) := by
            ext r; simp
          rw [heq, hrad, hrc, one_div]
        simp_rw [hterm_eq]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
      exact hsum_eq ▸ hmono
    set I : ℝ := (∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
        ∫⁻ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
            ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
          ∂PolydiscHardyCore.unitCircleMeasure).toReal
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (I + 1))
    have hM : I + 1 ≤ ∑ m ∈ Finset.range (2 ^ k), 1 / ((m : ℝ) + 1) :=
      le_trans (by linarith) (harmonic_dyadic_ge k)
    set M : ℕ := 2 ^ k
    have h1 := hlow M
    have h2 : ENNReal.ofReal ((∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
          ∫⁻ ψ : AddCircle (1 : ℝ),
            ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
              ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
            ∂PolydiscHardyCore.unitCircleMeasure).toReal + 1) ≤
        ENNReal.ofReal (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1)) :=
      ENNReal.ofReal_le_ofReal hM
    have h3 : ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
          ∫⁻ ψ : AddCircle (1 : ℝ),
            ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
              ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
            ∂PolydiscHardyCore.unitCircleMeasure <
        ENNReal.ofReal ((∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
            ∫⁻ ψ : AddCircle (1 : ℝ),
              ENNReal.ofReal (diskUnweightedQuotient u τ 1 0
                ((r : ℂ) * PolydiscHardyCore.circleChar ψ))
              ∂PolydiscHardyCore.unitCircleMeasure).toReal + 1) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hlt.ne,
        ENNReal.ofReal_one]
      exact ENNReal.lt_add_right hlt.ne one_ne_zero
    exact absurd (h3.trans_le (h2.trans h1)) (lt_irrefl _)

/-- Refutes condition `(iv)` of Theorem 2(A) (, `Sum_of_WCO.tex:329`) for
$X = H^\infty(\mathbb{D})$ ($\gamma = 0$), for every $n : \mathbb{N}$ and every $k \le n$. -/
theorem disproof_theorem_2A_iv_hInfty (n : ℕ) :
    let u : ℕ → ℂ → ℂ := fun j _ ↦ if j = 0 then 1 else 0
    let τ : ℂ → ℂ := fun _ ↦ 0
    let ν : ℂ → ℝ := fun _ ↦ 1
    (∀ j ≤ n, DifferentiableOn ℂ (u j) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    (∃ T : DiskHInftySpace → DiskWeightedBanachSpace ν,
      (∀ (f : DiskHInftySpace) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z) ∧
      IsCompactDiskOperator T) ∧
    HasVanishingDiskWeightSum ν u τ 0 n ∧
    HasVanishingMonomialWeightedNorm ν u τ 0 n ∧
    ∀ k ≤ n, ¬ (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ a : ℂ, a ∈ ball (0 : ℂ) 1 → r < ‖a‖ →
        ∀ z ∈ ball (0 : ℂ) 1,
          ν z * ‖sumWeightedDiffComp u τ n (diskKernelMoebiusPow 0 k a) z‖ < ε) := by
  intro u τ ν
  have hu : ∀ j ≤ n, DifferentiableOn ℂ (u j) (ball (0 : ℂ) 1) := by
    intro j _
    by_cases hj : j = 0 <;> simp [u, hj, differentiableOn_const]
  have hτ : IsHolomorphicSelfMapOnDisk τ :=
    (isHolomorphicSelfMapOnDisk_iff τ).mpr
      ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  have hvan_sum : HasVanishingDiskWeightSum ν u τ 0 n := by
    intro ε hε
    refine ⟨1 / 2, by norm_num, by norm_num, fun z _ hτz ↦ ?_⟩
    simp only [τ, norm_zero] at hτz
    linarith
  have hS_eq : ∀ (f : ℂ → ℂ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      sumWeightedDiffComp u τ n f z = f 0 := by
    intro f z hz
    rw [sumWeightedDiffComp_apply_of_mem u τ n f hz, Finset.sum_eq_single 0]
    · simp [u, τ, iteratedDeriv_zero]
    · intro j _ hj0
      simp [u, hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  let T : DiskHInftySpace → DiskWeightedBanachSpace ν := fun f ↦
    DiskWeightedBanachSpace.mkOfDifferentiableOn ν (sumWeightedDiffComp u τ n f)
      (differentiableOn_sumWeightedDiffComp hu hτ f.differentiableOn)
      (C := ‖f‖) fun z hz ↦ by
        simp only [ν, one_mul, hS_eq f hz]
        have h0 := DiskWeightedBanachSpace.mul_norm_apply_le_norm f (mem_ball_self zero_lt_one)
        simpa using h0
  have hT_apply : ∀ (f : DiskHInftySpace) (z : ℂ), T f z = sumWeightedDiffComp u τ n f z := by
    intro f z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_mem ν _ _ _ hz
    · rw [show T f z = DiskWeightedBanachSpace.mkOfDifferentiableOn ν
          (sumWeightedDiffComp u τ n f)
          (differentiableOn_sumWeightedDiffComp hu hτ f.differentiableOn)
          (C := ‖f‖) _ z from rfl,
        DiskWeightedBanachSpace.mkOfDifferentiableOn_apply_of_notMem ν _ _ _ hz,
        sumWeightedDiffComp_apply_of_notMem u τ n f hz]
  have h2A := theorem_2A_hInfty hu hτ T hT_apply
  have hcomp : IsCompactDiskOperator T := (h2A.out 2 1).mp hvan_sum
  have hvan_mon : HasVanishingMonomialWeightedNorm ν u τ 0 n := (h2A.out 1 4).mp hcomp
  refine ⟨hu, hτ, ⟨T, hT_apply, hcomp⟩, hvan_sum, hvan_mon, fun k _ hnot ↦ ?_⟩
  obtain ⟨r, hr0, hr1, hr⟩ := hnot (1 / 2) (by norm_num)
  set s : ℝ := max ((r + 1) / 2) (1 - 1 / (2 * ((k : ℝ) + 1)))
  have hs_gt_r : r < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs0 : 0 < s := hr0.trans hs_gt_r
  have hs1 : s < 1 := max_lt (by linarith) (by
    have : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    linarith)
  have ha_mem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact hs1
  have ha_norm : r < ‖(s : ℂ)‖ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hbound := hr (s : ℂ) ha_mem ha_norm 0 (mem_ball_self zero_lt_one)
  have hval : sumWeightedDiffComp u τ n (diskKernelMoebiusPow 0 k (s : ℂ)) 0 = (s : ℂ) ^ k := by
    rw [hS_eq _ (mem_ball_self zero_lt_one), diskKernelMoebiusPow_def, diskKernelPower_zero,
      one_mul, diskMoebius_apply_zero]
  rw [hval, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le] at hbound
  simp only [ν, one_mul] at hbound
  have hs_bern : 1 - (k : ℝ) / (2 * ((k : ℝ) + 1)) ≤ s ^ k := by
    have h1 : 1 - 1 / (2 * ((k : ℝ) + 1)) ≤ s := le_max_right _ _
    have hδ1 : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 := one_sub_mul_le_pow_real hδ1 k
    have h3 : (1 - 1 / (2 * ((k : ℝ) + 1))) ^ k ≤ s ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hδ1) h1 k
    have heq : 1 - (k : ℝ) * (1 / (2 * ((k : ℝ) + 1))) = 1 - (k : ℝ) / (2 * ((k : ℝ) + 1)) := by
      ring
    linarith
  have hk_half : (1 / 2 : ℝ) < 1 - (k : ℝ) / (2 * ((k : ℝ) + 1)) := by
    have : (k : ℝ) / (2 * ((k : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

/-- Refutes the spurious $\sup_{z \in \mathbb{D}}$ outside the $L^q(\mu)$ condition in
Theorem 3(A)(ii)–(iii) (, `Sum_of_WCO.tex:491–494`) for $X = H^\infty(\mathbb{D})$,
$n = 0$, $q = 1$, $\mu = dA_0$, $\tau(z) = 0$, $u_0(z) = (1 - z)^{-1/2}$. -/
theorem disproof_theorem_3A_ii_sup_outside_integral :
    let u : ℕ → ℂ → ℂ := fun _ z ↦ (1 - z) ^ (-(1 / 2 : ℂ))
    let τ : ℂ → ℂ := fun _ ↦ 0
    let μ : Measure ℂ := normalizedWeightedDiskAreaMeasure 0
    (∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    IsOrderBoundedDiskOperator
      (fun f : DiskHInftySpace ↦ sumWeightedDiffComp u τ 0 f) 1 μ ∧
    HasLqDiskUnweightedQuotientSum u τ 0 0 1 μ ∧
    ¬ ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, diskUnweightedQuotient u τ 0 0 z ≤ M := by
  intro u τ μ
  have hslit : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hu : ∀ k ≤ 0, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1) := by
    intro _ _ z hz
    exact ((differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id).cpow
      (differentiableAt_const _) (hslit z hz)).differentiableWithinAt
  have hτ : IsHolomorphicSelfMapOnDisk τ :=
    (isHolomorphicSelfMapOnDisk_iff τ).mpr
      ⟨differentiableOn_const 0, fun _ _ ↦ mem_ball_self zero_lt_one⟩
  have hq_lq : InDiskLq (diskUnweightedQuotient u τ 0 0) 1 μ := by
    classical
    rw [inDiskLq_def]
    refine ⟨measurable_diskUnweightedQuotient (hu 0 le_rfl) hτ 0,
      diskUnweightedQuotient_nonneg u hτ 0 0, ?_⟩
    have hdom : ∀ z : ℂ,
        ENNReal.ofReal (diskUnweightedQuotient u τ 0 0 z) ^ (1 : ℝ) ≤
          ENNReal.ofReal (if z ∈ ball (0 : ℂ) 1 then
            (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) else 0) := by
      intro z
      rw [ENNReal.rpow_one]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp only [hz, ↓reduceIte]
        rw [diskUnweightedQuotient_apply_of_mem u τ 0 0 hz]
        simp only [u, τ, norm_zero, zero_pow two_ne_zero, sub_zero, Nat.cast_zero, add_zero,
          neg_zero, Real.rpow_zero, mul_one]
        have hnorm_cpow : ‖(1 - z) ^ (-(1 / 2 : ℂ))‖ = ‖1 - z‖ ^ (-(1 / 2 : ℝ)) := by
          rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
            Complex.norm_cpow_real]
        have h1z_pos : 0 < 1 - ‖z‖ := by
          have := mem_ball_zero_iff.mp hz; linarith
        have h1z_le : 1 - ‖z‖ ≤ ‖1 - z‖ := by
          calc 1 - ‖z‖ = ‖(1 : ℂ)‖ - ‖z‖ := by rw [norm_one]
            _ ≤ ‖1 - z‖ := norm_sub_norm_le 1 z
        have h1sq_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg z]
        have hinv1 : ‖1 - z‖ ^ (-(1 / 2 : ℝ)) ≤ (1 - ‖z‖) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg h1z_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1z_pos _)
            (Real.rpow_le_rpow h1z_pos.le h1z_le (by norm_num))
        have hinv2 : (1 - ‖z‖) ^ (-(1 / 2 : ℝ)) ≤
            (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
          have h1sq_pos : 0 < 1 - ‖z‖ ^ 2 := by
            have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
            nlinarith [norm_nonneg z]
          have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - ‖z‖) ^ (-(1 / 2 : ℝ)) ≤
              (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.mul_rpow (by norm_num) h1z_pos.le,
              Real.rpow_neg (by positivity), Real.rpow_neg h1sq_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos h1sq_pos _)
              (Real.rpow_le_rpow h1sq_pos.le h1sq_le (by norm_num))
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hpow
          calc (1 - ‖z‖) ^ (-(1 / 2 : ℝ))
              = (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
                  (1 - ‖z‖) ^ (-(1 / 2 : ℝ)) := by
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
                field_simp [h2pos.ne']
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) *
                  (((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (1 - ‖z‖) ^ (-(1 / 2 : ℝ))) := by ring
            _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
                gcongr
        exact hnorm_cpow ▸ hinv1.trans hinv2
      · simp [hz]
    let g : ℂ → ℝ≥0∞ := fun z ↦
      ENNReal.ofReal (if z ∈ ball (0 : ℂ) 1 then
        (2 : ℝ) ^ (1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) else 0)
    have hg_meas : Measurable g := by
      refine Measurable.ennreal_ofReal ?_
      refine Measurable.ite measurableSet_ball ?_ measurable_const
      refine measurable_const.mul
        ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const _)
    have hpolar := Complex.lintegral_normalizedWeightedDiskAreaMeasure
      (α := 0) (by norm_num : (-1 : ℝ) < 0) hg_meas
    have hg_int : ∫⁻ z, g z ∂μ < ⊤ := by
      rw [hpolar]
      have heq : (∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 * (0 + 1) * r * (1 - r ^ 2) ^ (0 : ℝ)) *
              ∫⁻ ψ : AddCircle (1 : ℝ),
                g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
                ∂PolydiscHardyCore.unitCircleMeasure) =
          ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (2 * (-(1 / 2 : ℝ) + 1) * r * (1 - r ^ 2) ^ (-(1 / 2 : ℝ)) *
                (r ^ 2) ^ 0) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2
        have hcirc : ∀ ψ : AddCircle (1 : ℝ),
            g ((r : ℂ) * PolydiscHardyCore.circleChar ψ) =
              ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 - r ^ 2) ^ (-(1 / 2 : ℝ))) := by
          intro ψ
          have hz : (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
            exact hr1
          have hnorm : ‖(r : ℂ) * PolydiscHardyCore.circleChar ψ‖ = r := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              PolydiscHardyCore.norm_circleChar, mul_one]
          simp only [g, hz, ↓reduceIte, hnorm]
        simp_rw [hcirc, lintegral_const, measure_univ, mul_one]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [zero_add, mul_one, Real.rpow_zero, pow_zero]
        ring
      rw [heq, Complex.lintegral_radial_pow_mul_one_sub_sq_rpow (α := -(1 / 2 : ℝ))
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (lintegral_mono hdom) hg_int
  have hsum_lq : HasLqDiskUnweightedQuotientSum u τ 0 0 1 μ := by
    have hq_all : ∀ k ≤ 0, InDiskLq (diskUnweightedQuotient u τ 0 k) 1 μ := fun k hk ↦ by
      cases Nat.eq_zero_of_le_zero hk
      exact hq_lq
    exact (inDiskLq_sum_iff_forall hu hτ 0 zero_lt_one μ).mpr hq_all
  have hOB : IsOrderBoundedDiskOperator
      (fun f : DiskHInftySpace ↦ sumWeightedDiffComp u τ 0 f) 1 μ :=
    ((theorem_3A_hInfty hu hτ zero_lt_one μ).out 2 1).mp hsum_lq
  refine ⟨hu, hτ, hOB, hsum_lq, fun ⟨M, hM⟩ ↦ ?_⟩
  set K : ℝ := max M 1 + 2
  have hK_pos : 0 < K := by positivity
  set r : ℝ := 1 - 1 / K ^ 2
  have hr0 : 0 ≤ r := by
    have : 1 / K ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [le_max_right M 1]
    linarith
  have hr1 : r < 1 := by
    have : 0 < 1 / K ^ 2 := by positivity
    linarith
  have hmem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hval : diskUnweightedQuotient u τ 0 0 (r : ℂ) = K := by
    rw [diskUnweightedQuotient_apply_of_mem u τ 0 0 hmem]
    simp only [u, τ, norm_zero, sq, zero_mul, sub_zero, Nat.cast_zero, add_zero, neg_zero,
      Real.rpow_zero, mul_one]
    have h1r : (1 : ℂ) - (r : ℂ) = ((1 / K ^ 2 : ℝ) : ℂ) := by
      push_cast [r]; ring
    rw [h1r, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [one_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv]
    rw [show (K ^ 2) ^ (1 / 2 : ℝ) = K from by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num]
  have hle := hM (r : ℂ) hmem
  rw [hval] at hle
  linarith [le_max_left M 1]

/-- Joint non-vacuity witness for $n = 1$, $u_0(z) = 1$, $u_1(z) = z$, $\tau(z) = z / 2$,
$\nu(z) = 1$, $\mu = dA_0$, $q = 2$, covering Theorems 1, 2 (and Lemma 4), and 3 across
$H^\infty(\mathbb{D})$, $A^{-1}(\mathbb{D})$, $A_0^2(\mathbb{D})$, and $H^2(\mathbb{D})$. -/
theorem nonvacuity_joint_theorems_1_2_3 :
    let u : ℕ → ℂ → ℂ := fun k z ↦ if k = 0 then 1 else z
    let τ : ℂ → ℂ := fun z ↦ z / 2
    let ν : ℂ → ℝ := fun _ ↦ 1
    let μ : Measure ℂ := normalizedWeightedDiskAreaMeasure 0
    have : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    (∀ k ≤ 1, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1)) ∧
    IsHolomorphicSelfMapOnDisk τ ∧
    MapsIntoWeightedBanachBounded (X := DiskHInftySpace) u τ 1 ν ∧
    MapsIntoWeightedBanachBounded (X := DiskGrowthSpace 1) u τ 1 ν ∧
    MapsIntoWeightedBanachBounded (X := NormalizedWeightedBergmanSpace 2 0) u τ 1 ν ∧
    MapsIntoWeightedBanachBounded (X := UnitDiscHardySpace 2) u τ 1 ν ∧
    (∃ T : DiskHInftySpace → DiskWeightedBanachSpace ν,
      (∀ f z, T f z = sumWeightedDiffComp u τ 1 f z) ∧ IsCompactDiskOperator T) ∧
    (∃ T : DiskGrowthSpace 1 → DiskWeightedBanachSpace ν,
      (∀ f z, T f z = sumWeightedDiffComp u τ 1 f z) ∧ IsCompactDiskOperator T) ∧
    (∃ T : NormalizedWeightedBergmanSpace 2 0 → DiskWeightedBanachSpace ν,
      (∀ f z, T f z = sumWeightedDiffComp u τ 1 f z) ∧ IsCompactDiskOperator T) ∧
    (∃ T : UnitDiscHardySpace 2 → DiskWeightedBanachSpace ν,
      (∀ f z, T f z = sumWeightedDiffComp u τ 1 f z) ∧ IsCompactDiskOperator T) ∧
    IsOrderBoundedDiskOperator
      (fun f : DiskHInftySpace ↦ sumWeightedDiffComp u τ 1 f) 2 μ ∧
    IsOrderBoundedDiskOperator
      (fun f : DiskGrowthSpace 1 ↦ sumWeightedDiffComp u τ 1 f) 2 μ ∧
    IsOrderBoundedDiskOperator
      (fun f : NormalizedWeightedBergmanSpace 2 0 ↦ sumWeightedDiffComp u τ 1 f) 2 μ ∧
    IsOrderBoundedDiskOperator
      (fun f : UnitDiscHardySpace 2 ↦ sumWeightedDiffComp u τ 1 f) 2 μ := by
  intro u τ ν μ
  have : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
  have hu : ∀ k ≤ 1, DifferentiableOn ℂ (u k) (ball (0 : ℂ) 1) := by
    intro k _
    by_cases hk : k = 0
    · simp only [u, hk, ↓reduceIte]; exact differentiableOn_const 1
    · simp only [u, hk, ↓reduceIte]; exact differentiableOn_id
  have hτ : IsHolomorphicSelfMapOnDisk τ := by
    rw [isHolomorphicSelfMapOnDisk_iff]
    refine ⟨differentiableOn_id.div_const 2, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz ⊢
    simp only [τ, norm_div, Complex.norm_ofNat]
    linarith
  have hquot_le : ∀ {γ : ℝ} (_hγ : 0 ≤ γ) (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      diskUnweightedQuotient u τ γ k z ≤ (3 / 4 : ℝ) ^ (-((k : ℝ) + γ)) := by
    intro γ hγ k z hz
    rw [diskUnweightedQuotient_apply_of_mem u τ γ k hz]
    have hτz : ‖τ z‖ < 1 / 2 := by
      have := mem_ball_zero_iff.mp hz
      simp only [τ, norm_div, Complex.norm_ofNat]
      linarith
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - ‖τ z‖ ^ 2 := by nlinarith [norm_nonneg (τ z)]
    have hu_le : ‖u k z‖ ≤ 1 := by
      by_cases hk : k = 0
      · simp [u, hk]
      · simp only [u, hk, ↓reduceIte]
        exact (mem_ball_zero_iff.mp hz).le
    have hrpow_le : (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ)) ≤ (3 / 4 : ℝ) ^ (-((k : ℝ) + γ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num) hden_ge (by positivity))
    calc ‖u k z‖ * (1 - ‖τ z‖ ^ 2) ^ (-((k : ℝ) + γ))
        ≤ 1 * (3 / 4 : ℝ) ^ (-((k : ℝ) + γ)) := by gcongr
      _ = (3 / 4 : ℝ) ^ (-((k : ℝ) + γ)) := one_mul _
  have hbdd_sum : ∀ {γ : ℝ}, 0 ≤ γ → HasBoundedDiskWeightSum ν u τ γ 1 := by
    intro γ hγ
    refine ⟨∑ k ∈ Finset.range 2, (3 / 4 : ℝ) ^ (-((k : ℝ) + γ)),
      Finset.sum_nonneg fun _ _ ↦ by positivity, fun z hz ↦ ?_⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [diskWeightQuotient_def, mul_assoc, ← diskUnweightedQuotient_apply_of_mem u τ γ k hz]
    simp only [ν, one_mul]
    exact hquot_le hγ k hz
  have hvan_sum : ∀ γ : ℝ, HasVanishingDiskWeightSum ν u τ γ 1 := by
    intro γ ε hε
    refine ⟨1 / 2, by norm_num, by norm_num, fun z hz hτz ↦ ?_⟩
    have := mem_ball_zero_iff.mp hz
    simp only [τ, norm_div, Complex.norm_ofNat] at hτz
    linarith
  have hlq_sum : ∀ {γ : ℝ}, 0 ≤ γ → HasLqDiskUnweightedQuotientSum u τ γ 1 2 μ := by
    intro γ hγ
    set M : ℝ := ∑ k ∈ Finset.range 2, (3 / 4 : ℝ) ^ (-((k : ℝ) + γ))
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
    change InDiskLq _ 2 μ
    rw [inDiskLq_def]
    refine ⟨?_, fun z ↦ Finset.sum_nonneg fun k _ ↦ diskUnweightedQuotient_nonneg u hτ γ k z, ?_⟩
    · exact Finset.measurable_sum _ fun k hk ↦
        measurable_diskUnweightedQuotient
          (hu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hτ γ
    · have hdom : ∀ z : ℂ,
          ENNReal.ofReal (∑ k ∈ Finset.range 2, diskUnweightedQuotient u τ γ k z) ^ (2 : ℝ) ≤
            ENNReal.ofReal M ^ (2 : ℝ) := by
        intro z
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) zero_le_two
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · exact Finset.sum_le_sum fun k _ ↦ hquot_le hγ k hz
        · simp [diskUnweightedQuotient_apply_of_notMem, hz, hM_nn]
      calc ∫⁻ z, ENNReal.ofReal
              (∑ k ∈ Finset.range 2, diskUnweightedQuotient u τ γ k z) ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ _z, ENNReal.ofReal M ^ (2 : ℝ) ∂μ := lintegral_mono hdom
        _ = ENNReal.ofReal M ^ (2 : ℝ) := by
            rw [lintegral_const, Complex.normalizedWeightedDiskAreaMeasure_univ
              (α := 0) (by norm_num : (-1 : ℝ) < 0), mul_one]
        _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top
  have hb_hInfty : MapsIntoWeightedBanachBounded (X := DiskHInftySpace) u τ 1 ν :=
    ((theorem_1A_hInfty hu hτ).out 2 1).mp (hbdd_sum le_rfl)
  have hb_growth : MapsIntoWeightedBanachBounded (X := DiskGrowthSpace 1) u τ 1 ν :=
    ((theorem_1A_growth zero_lt_one hu hτ).out 2 1).mp (hbdd_sum zero_le_one)
  have hb_bergman :
      MapsIntoWeightedBanachBounded (X := NormalizedWeightedBergmanSpace 2 0) u τ 1 ν :=
    ((theorem_1B_bergman zero_lt_two (by norm_num : (-1 : ℝ) < 0) hu hτ).out 2 1).mp
      (hbdd_sum (by norm_num))
  have hb_hardy : MapsIntoWeightedBanachBounded (X := UnitDiscHardySpace 2) u τ 1 ν :=
    ((theorem_1B_hardy zero_lt_two hu hτ).out 2 1).mp (hbdd_sum (by norm_num))
  obtain ⟨T_hInfty, hT_hInfty⟩ := exists_op_of_hasBoundedDiskWeightSum
    (X := DiskHInftySpace) hu hτ 0 (fun f ↦ f.differentiableOn) (fun f ↦ norm_nonneg f)
    (lemma_2_deriv_bound_hInfty 1) (hbdd_sum le_rfl)
  obtain ⟨T_growth, hT_growth⟩ := exists_op_of_hasBoundedDiskWeightSum
    (X := DiskGrowthSpace 1) hu hτ 1 (fun f ↦ f.differentiableOn) (fun f ↦ norm_nonneg f)
    (lemma_2_deriv_bound_growth zero_le_one 1) (hbdd_sum zero_le_one)
  obtain ⟨T_bergman, hT_bergman⟩ := exists_op_of_hasBoundedDiskWeightSum
    (X := NormalizedWeightedBergmanSpace 2 0) hu hτ ((0 + 2) / 2) (fun f ↦ f.differentiableOn)
    (fun f ↦ NormalizedWeightedBergmanSpace.norm_nonneg f)
    (lemma_2_deriv_bound_bergman zero_lt_two (by norm_num : (-1 : ℝ) < 0) 1)
    (hbdd_sum (by norm_num))
  obtain ⟨T_hardy, hT_hardy⟩ := exists_op_of_hasBoundedDiskWeightSum
    (X := UnitDiscHardySpace 2) hu hτ (1 / 2) (fun f ↦ f.differentiableOn)
    (fun f ↦ UnitDiscHardySpace.norm_nonneg f)
    (lemma_2_deriv_bound_hardy zero_lt_two 1) (hbdd_sum (by norm_num))
  refine ⟨hu, hτ, hb_hInfty, hb_growth, hb_bergman, hb_hardy,
    ⟨T_hInfty, hT_hInfty, ((theorem_2A_hInfty hu hτ T_hInfty hT_hInfty).out 2 1).mp (hvan_sum 0)⟩,
    ⟨T_growth, hT_growth,
      ((theorem_2A_growth zero_lt_one hu hτ T_growth hT_growth).out 2 1).mp (hvan_sum 1)⟩,
    ⟨T_bergman, hT_bergman,
      ((theorem_2B_bergman zero_lt_two (by norm_num : (-1 : ℝ) < 0) hu hτ T_bergman
        hT_bergman).out 2 1).mp (hvan_sum ((0 + 2) / 2))⟩,
    ⟨T_hardy, hT_hardy,
      ((theorem_2B_hardy zero_lt_two hu hτ T_hardy hT_hardy).out 2 1).mp (hvan_sum (1 / 2))⟩,
    ((theorem_3A_hInfty hu hτ zero_lt_two μ).out 2 1).mp (hlq_sum le_rfl),
    ((theorem_3A_growth zero_lt_one hu hτ zero_lt_two μ).out 2 1).mp (hlq_sum zero_le_one),
    ((theorem_3B_bergman zero_lt_two (by norm_num : (-1 : ℝ) < 0) hu hτ zero_lt_two μ).out 2 1).mp
      (hlq_sum (by norm_num)),
    ((theorem_3B_hardy zero_lt_two hu hτ zero_lt_two μ).out 2 1).mp (hlq_sum (by norm_num))⟩

end Papers.arxiv_2211_08845
