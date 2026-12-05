module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.MixedSobolevCube
public import Papers.arxiv_2204_04436.SplineAndBesovUnitInterval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Source Paper Statement Discrepancies (Part 3)

Explicit standard-Lean-axiom counterexamples refuting Section 4 and Appendix A literal statement
discrepancies in Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy
Samples in Domain Adaptation* (`arXiv:2204.04436v1`). See also `ErrataCounterexamples.lean` and
`ErrataCounterexamples2.lean`.

## Main declarations

* `Papers.arxiv_2204_04436.erratum_line809_line878_missing_abs` (lines 809, 878)
* `Papers.arxiv_2204_04436.erratum_line822_legendre_missing_sq` (`\eqref{eq:legbound}`, line 822)
* `Papers.arxiv_2204_04436.erratum_line877_b2Cut_not_XS3` (`B₂^cut ∈ X² \ X³`, line 877)
* `Papers.arxiv_2204_04436.erratum_line987_hc_missing_sq` (line 987)
* `Papers.arxiv_2204_04436.erratum_lines1904_1905_coszeros` (`\ref{lemma:coszeros}`, 1904–1905)
* `Papers.arxiv_2204_04436.erratum_line1025_d5_oscillation` (`d = 5` oscillation, line 1025)
* `Papers.arxiv_2204_04436.erratum_line1032_d5_oversampling_12250` (lines 1030, 1032)
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology Real
open scoped ENNReal InnerProductSpace

local instance instFactOneLeTwoENNRealErr3 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance instIsProbabilityMeasureUnitIntervalErr3 :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one]⟩

private lemma exists_orthonormal_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {b : ℕ → H} (hb : Orthonormal ℝ b)
    {c : ℕ → ℝ} (hc : Summable fun k : ℕ ↦ c k ^ 2) : ∃ f : H, ∀ k : ℕ, ⟪b k, f⟫_ℝ = c k := by
  let S : ℕ → H := fun n ↦ ∑ k ∈ Finset.range n, c k • b k
  have hnorm_sq : ∀ s : Finset ℕ, ‖∑ k ∈ s, c k • b k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hb k]
    simp [hk, sq]
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    have hdiff : ∀ {p q : ℕ}, p ≤ q → N ≤ p → dist (S p) (S q) < ε := fun {p q} hpq hpN ↦ by
      have hsub : S q - S p = ∑ k ∈ Finset.Ico p q, c k • b k := by
        dsimp only [S]; rw [← Finset.sum_range_add_sum_Ico _ hpq, add_sub_cancel_left]
      have hsub_sq : (∑ k ∈ Finset.range q, c k ^ 2) - ∑ k ∈ Finset.range p, c k ^ 2 =
          ∑ k ∈ Finset.Ico p q, c k ^ 2 := by
        rw [← Finset.sum_range_add_sum_Ico (fun k ↦ c k ^ 2) hpq, add_sub_cancel_left]
      have hlt : dist (S p) (S q) ^ 2 < ε ^ 2 := by
        rw [dist_comm, dist_eq_norm, hsub, hnorm_sq, ← hsub_sq]
        exact (le_abs_self _).trans_lt ((Real.dist_eq _ _).symm ▸ hN q (hpN.trans hpq) p hpN)
      nlinarith [dist_nonneg (x := S p) (y := S q), hε]
    exact ⟨N, fun m hm n hn ↦
      (le_total m n).elim (fun h ↦ hdiff h hm) (fun h ↦ dist_comm (S m) (S n) ▸ hdiff h hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨f, fun k ↦ ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦ ⟪b k, S n⟫_ℝ) atTop (𝓝 ⟪b k, f⟫_ℝ) :=
    ((innerSL ℝ (b k)).continuous.tendsto f).comp hf
  have h2 : Tendsto (fun n : ℕ ↦ ⟪b k, S n⟫_ℝ) atTop (𝓝 (c k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    dsimp only [S]; rw [inner_sum]
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp hb k]
    simp [Finset.mem_range.mpr hn]
  exact tendsto_nhds_unique h1 h2

private lemma summable_neg_inv_succ_sq : Summable (fun k : ℕ ↦ (-((k : ℝ) + 1)⁻¹) ^ 2) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))).congr
    fun k ↦ by push_cast; rw [neg_sq, inv_pow]

private lemma not_inv_succ_le_mul_rpow_neg_two (C : ℝ) :
    ¬ (∀ k : ℕ, |(-((k : ℝ) + 1)⁻¹)| ≤ C * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
  intro hbd; obtain ⟨N, hN⟩ := exists_nat_gt C; have hN1 := hbd N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [abs_neg, abs_of_pos (inv_pos.mpr hpos), Real.rpow_neg hpos.le,
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq] at hN1
  have hmul := mul_le_mul_of_nonneg_right hN1 (sq_nonneg ((N : ℝ) + 1))
  field_simp [hpos.ne'] at hmul; linarith

/-! ### Lines 809 and 878: Omitted `|·|` in `H^s` Fourier Decay Characterization -/

/-- Counterexamples to lines 809 and 878 (`arXiv:2204.04436v1`): omitting `|·|` around the inner
product `⟨f, η_k⟩` allows non-`H¹` and non-`H²` functions `f₁, f₂ ∈ L₂((0, 1))` with
`⟪η_k, f_i⟫ = -(k + 1)⁻¹ ≤ C (k + 1)^{-2}` (and `≤ C k^{-2}` for all `k ≥ 1`). -/
theorem erratum_line809_line878_missing_abs :
    (∃ f₁ : Lp ℝ 2 unitIntervalMeasure,
      (∀ C : ℝ, 0 ≤ C → ∀ k : ℕ, 1 ≤ k → ⟪etaH1Lp k, f₁⟫_ℝ ≤ C * (k : ℝ) ^ (-2 : ℝ)) ∧
      (∀ C : ℝ, 0 ≤ C → ∀ k : ℕ, ⟪etaH1Lp k, f₁⟫_ℝ ≤ C * ((k : ℝ) + 1) ^ (-2 : ℝ)) ∧
      ¬ MemFracSobolevH1 2 f₁) ∧
    (∃ f₂ : Lp ℝ 2 unitIntervalMeasure,
      (∀ C : ℝ, 0 ≤ C → ∀ k : ℕ, 1 ≤ k → ⟪etaH2Lp k, f₂⟫_ℝ ≤ C * (k : ℝ) ^ (-2 : ℝ)) ∧
      (∀ C : ℝ, 0 ≤ C → ∀ k : ℕ, ⟪etaH2Lp k, f₂⟫_ℝ ≤ C * ((k : ℝ) + 1) ^ (-2 : ℝ)) ∧
      ¬ MemFracSobolevH2 2 f₂) := by
  obtain ⟨f₁, hf₁⟩ := exists_orthonormal_inner_eq orthonormal_etaH1Lp summable_neg_inv_succ_sq
  obtain ⟨f₂, hf₂⟩ := exists_orthonormal_inner_eq orthonormal_etaH2Lp summable_neg_inv_succ_sq
  have hneg : ∀ k : ℕ, -((k : ℝ) + 1)⁻¹ ≤ 0 := fun _ ↦
    neg_nonpos.mpr (inv_nonneg.mpr (by positivity))
  refine ⟨⟨f₁, fun C hC k _ ↦ ?_, fun C hC k ↦ ?_, ?_⟩,
    ⟨f₂, fun C hC k _ ↦ ?_, fun C hC k ↦ ?_, ?_⟩⟩
  · exact (hf₁ k ▸ hneg k).trans (mul_nonneg hC (by positivity))
  · exact (hf₁ k ▸ hneg k).trans (mul_nonneg hC (by positivity))
  · rw [memFracSobolevH1_iff]; rintro ⟨C, _, hbd⟩
    exact not_inv_succ_le_mul_rpow_neg_two C fun k ↦ by simpa only [hf₁ k] using hbd k
  · exact (hf₂ k ▸ hneg k).trans (mul_nonneg hC (by positivity))
  · exact (hf₂ k ▸ hneg k).trans (mul_nonneg hC (by positivity))
  · rw [memFracSobolevH2_iff]; rintro ⟨C, _, hbd⟩
    exact not_inv_succ_le_mul_rpow_neg_two C fun k ↦ by simpa only [hf₂ k] using hbd k

/-! ### Line 822: Legendre Projection Bound `\eqref{eq:legbound}` Missing `V²` -/

/-- Counterexample to `\eqref{eq:legbound}` (line 822, `arXiv:2204.04436v1`): for `s = 0`, `m = 1`,
and `f = 100 · 1_{(1/2, 1]}`, `V = 100` and the squared `L₂` error is `2500 > 400 / π`. -/
theorem erratum_line822_legendre_missing_sq :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then 0 else 100
    let V : ℝ := (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal
    MemXSDeriv 0 f f ∧ V = 100 ∧
      (∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj 1 f x) ^ 2) = 2500 ∧
      2 * V / (Real.pi * ((0 : ℕ) + 1 / 2) * (((1 : ℕ) - (0 : ℕ) : ℕ) : ℝ) ^ (2 * 0 + 1)) <
        ∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj 1 f x) ^ 2 := by
  intro f V
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := fun _ _ _ _ _ ↦ by
    dsimp only [f]; split_ifs <;> linarith
  have hevar_eq : eVariationOn f (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 100 := by
    have h1 := hmono.eVariationOn_eq (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      ⟨zero_le_one, le_rfl⟩
    have h01 : f 1 - f 0 = 100 := by
      dsimp only [f]; rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num)]
      norm_num
    rwa [Set.inter_self, h01] at h1
  have hV_eq : V = 100 := by dsimp only [V]; rw [hevar_eq, ENNReal.toReal_ofReal (by norm_num)]
  have hmem : MemXSDeriv 0 f f :=
    (memXSDeriv_zero_iff f f).mpr ⟨fun _ _ ↦ rfl, by rw [BoundedVariationOn, hevar_eq]; simp⟩
  have hf_int : IntervalIntegrable f volume 0 1 :=
    hmem.boundedVariationOn.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one])
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h).trans (by simp)
  have hright : ∫ x in (1 / 2 : ℝ)..1, f x = 50 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx.1)).trans (by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num)
  have hcoeff0 : Polynomial.legendreCoeff f 0 = 50 := by
    rw [Polynomial.legendreCoeff_def]
    simp only [Polynomial.shiftedLegendreOrthonormal_zero, mul_one]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl (by norm_num)))
      (hf_int.mono_set (by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc (by norm_num) le_rfl))
    rw [← hsplit, hleft, hright, zero_add]
  have hproj_eq : ∀ x : ℝ, Polynomial.legendreProj 1 f x = 50 := fun x ↦ by
    rw [Polynomial.legendreProj_succ, Polynomial.legendreProj_zero, zero_add, hcoeff0,
      Polynomial.shiftedLegendreOrthonormal_zero, mul_one]
  have herr_eq : (∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj 1 f x) ^ 2) = 2500 := by
    simp_rw [show ∀ x : ℝ, (f x - Polynomial.legendreProj 1 f x) ^ 2 = 2500 from fun x ↦ by
      rw [hproj_eq x]; dsimp only [f]; split_ifs <;> norm_num,
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hlt : 2 * V / (Real.pi * ((0 : ℕ) + 1 / 2) *
      (((1 : ℕ) - (0 : ℕ) : ℕ) : ℝ) ^ (2 * 0 + 1)) <
      ∫ x in (0 : ℝ)..1, (f x - Polynomial.legendreProj 1 f x) ^ 2 := by
    rw [herr_eq, hV_eq]
    have hnum : 2 * (100 : ℝ) / (Real.pi * ((0 : ℕ) + 1 / 2) *
        (((1 : ℕ) - (0 : ℕ) : ℕ) : ℝ) ^ (2 * 0 + 1)) = 400 / Real.pi := by simp; ring
    rw [hnum, div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  exact ⟨hmem, hV_eq, herr_eq, hlt⟩

/-! ### Line 877: `B₂^cut ∈ X² \ X³` -/

/-- Counterexample to line 877 (`arXiv:2204.04436v1`): `b2Cut ∈ X²([0, 1])` yet
`b2Cut ∉ X³([0, 1])`. -/
theorem erratum_line877_b2Cut_not_XS3 : MemXS 2 b2Cut ∧ ¬ MemXS 3 b2Cut :=
  ⟨b2Cut_memXS_two, b2Cut_not_memXS_three⟩

/-! ### Line 987: Hyperbolic Cross Bound Missing Square on `e(f, V_m, L₂)` -/

private lemma hasDerivAt_etaH1_one (x : ℝ) : HasDerivAt (etaH1 1) (deriv (etaH1 1) x) x := by
  have heq : etaH1 1 = fun y : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * y) := by
    ext y; rw [etaH1_of_ne_zero one_ne_zero]; simp
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * y))
      (Real.sqrt 2 * (-Real.sin (Real.pi * x) * Real.pi)) x := by
    simpa only [Function.comp_def] using ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.sqrt 2)
  rw [← heq] at h2; convert h2 using 1
  rw [deriv_etaH1, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]; simp; ring

private lemma norm_sq_etaH1Sobolev_one : ‖etaH1Sobolev 1‖ ^ 2 = 1 + Real.pi ^ 2 := by
  have h1 := congrArg (⟪·, etaH1Sobolev 1⟫_ℝ) (sobolevH1GramOp_etaH1Sobolev 1)
  rw [sobolevH1GramOp_inner, real_inner_smul_left, sobolevH1ToL2_etaH1Sobolev,
    orthonormal_iff_ite.mp orthonormal_etaH1Lp 1 1] at h1
  simp only [↓reduceIte, σH1Sq_apply, Nat.cast_one, mul_one] at h1
  rw [← real_inner_self_eq_norm_sq]
  have hpos : (0 : ℝ) < 1 + Real.pi ^ 2 := by positivity
  field_simp [hpos.ne'] at h1; linarith

private lemma inner_self_etaH1DerivLp_one : ⟪etaH1DerivLp 1, etaH1DerivLp 1⟫_ℝ = Real.pi ^ 2 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(etaH1DerivLp 1 : ℝ → ℝ) x, (etaH1DerivLp 1 : ℝ → ℝ) x⟫_ℝ)
      =ᵐ[unitIntervalMeasure] fun x ↦ 2 * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 := by
    filter_upwards [etaH1DerivLp_coeFn 1] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, deriv_etaH1]
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc -Real.sqrt 2 * Real.pi * Real.sin (Real.pi * x) *
          (-Real.sqrt 2 * Real.pi * Real.sin (Real.pi * x))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 := by ring
      _ = 2 * Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 := by rw [h2]
  rw [integral_congr_ae hae, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (Real.sin (Real.pi * x) ^ 2) x := fun x _ ↦ by
    have hd := ((hasDerivAt_id x).div_const (2 : ℝ)).sub
      (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi))).div_const (4 * Real.pi))
    refine hd.congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.sin_sq]; ring
    rw [hcos]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Continuous.pow (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)) 2).intervalIntegrable 0 1)
  rw [hint]; simp; ring

private lemma etaH1_one_mem_sobolevH1Mix :
    (WithLp.toLp 2 (fun α : Fin 1 → Bool ↦ if α 0 then
      (TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1DerivLp 1) : Lp ℝ 2 (unitCubeMeasure 1)) else
      (TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1Lp 1) : Lp ℝ 2 (unitCubeMeasure 1))) :
      PiLp 2 (fun _ : Fin 1 → Bool ↦ Lp ℝ 2 (unitCubeMeasure 1))) ∈ sobolevH1MixSubmodule 1 := by
  rw [mem_sobolevH1MixSubmodule_iff]
  intro α j hj; obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [hj, ↓reduceIte, Bool.false_eq_true, Function.update_self]
  let F : (Fin 1 → ℝ) → ℝ := fun x ↦ etaH1 1 (x 0)
  let F' : (Fin 1 → ℝ) → ℝ := fun x ↦ deriv (etaH1 1) (x 0)
  have hF_cont : Continuous F := by
    rw [show F = fun x ↦ Real.sqrt 2 * Real.cos (Real.pi * x 0) from
      funext fun x ↦ by dsimp only [F]; rw [etaH1_of_ne_zero one_ne_zero]; simp]
    fun_prop
  have hF'_cont : Continuous F' := by
    rw [show F' = fun x ↦ -Real.sqrt 2 * Real.pi * Real.sin (Real.pi * x 0) from funext fun x ↦
      by simp only [F', deriv_etaH1, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]]
    fun_prop
  have hw : TauCeti.HasWeakLineDerivOn volume (unitOpenCube 1) F F' (Pi.single 0 1) :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hF_cont.locallyIntegrable.locallyIntegrableOn _)
      (hF'_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦
        ((hasDerivAt_etaH1_one (x 0)).hasFDerivAt.comp x
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
            |>.hasLineDerivAt (Pi.single 0 1)).congr_deriv (by simp [F'])
  have hlift : ∀ {g : ℝ → ℝ} {gLp : Lp ℝ 2 unitIntervalMeasure},
      ((gLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] g) →
      (fun x : Fin 1 → ℝ ↦ g (x 0)) =ᵐ[volume.restrict (unitOpenCube 1 : Set (Fin 1 → ℝ))]
        ((TauCeti.L2piMul (fun _ : Fin 1 ↦ gLp) : Lp ℝ 2 (unitCubeMeasure 1)) :
          (Fin 1 → ℝ) → ℝ) := fun {g gLp} hg ↦ by
    rw [← unitCubeMeasure_eq_restrict]
    have hq := (Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 ↦ unitIntervalMeasure) 0).ae
      hg.symm
    filter_upwards [hq, TauCeti.coeFn_L2piMul (fun _ : Fin 1 ↦ gLp)] with x hx1 hx2
    rw [hx2, Fin.prod_univ_one]; exact hx1
  exact (hw.congr_ae (hlift (etaH1Lp_coeFn 1))).congr_ae_deriv (hlift (etaH1DerivLp_coeFn 1))

private lemma dist_smul_span_singleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e₀ e₁ : H} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (horth : ⟪e₀, e₁⟫_ℝ = 0)
    (S : Submodule ℝ H) (hS : S = Submodule.span ℝ {e₀}) :
    (⨅ v : S, ‖(1 / 10 : ℝ) • e₁ - (v : H)‖) = 1 / 10 := by
  have hge : ∀ v : S, (1 / 10 : ℝ) ≤ ‖(1 / 10 : ℝ) • e₁ - (v : H)‖ := fun v ↦ by
    have hv_mem : (v : H) ∈ Submodule.span ℝ {e₀} := by rw [← hS]; exact v.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
    rw [← hc]
    have hsq : ‖(1 / 10 : ℝ) • e₁ - c • e₀‖ ^ 2 = (1 / 10 : ℝ) ^ 2 + c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm e₀ e₁, horth,
        real_inner_self_eq_norm_sq, h0, h1]
      ring
    exact le_of_sq_le_sq (by rw [hsq]; linarith [sq_nonneg c]) (norm_nonneg _)
  have hle : (⨅ v : S, ‖(1 / 10 : ℝ) • e₁ - (v : H)‖) ≤ 1 / 10 :=
    (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ (0 : S)).trans_eq
      (by simp [sub_zero, norm_smul, h1])
  exact le_antisymm hle (le_ciInf hge)

/-- Counterexample to line 987 (`arXiv:2204.04436v1`): for `d = 1`, `s = 1`, `R = 1 / 2`, and
`f = (1 / 10) • η₁` (both in `SobolevH1Unit` and in `SobolevH1MixUnit 1`), `e(f, V_m, L₂) = 1 / 10`
exceeds `R ‖f‖² = (1 + π²) / 200`. -/
theorem erratum_line987_hc_missing_sq :
    let R : ℝ := 1 / 2
    let f1D : SobolevH1Unit := (1 / 10 : ℝ) • etaH1Sobolev 1
    let V1D : Submodule ℝ (Lp ℝ 2 unitIntervalMeasure) :=
      Submodule.span ℝ {etaH1Lp k | (k : ℕ) (_ : R ≤ σH1Sq k)}
    let etaMixLp : (Fin 1 → ℕ) → Lp ℝ 2 (unitCubeMeasure 1) :=
      fun k ↦ TauCeti.L2piMul (fun j ↦ etaH1Lp (k j))
    let VMix : Submodule ℝ (Lp ℝ 2 (unitCubeMeasure 1)) :=
      Submodule.span ℝ {etaMixLp k | (k : Fin 1 → ℕ) (_ : R ≤ ∏ j : Fin 1, σH1Sq (k j))}
    R ≤ σH1Sq 0 ∧ (∀ k : ℕ, 1 ≤ k → σH1Sq k < R) ∧
      (⨅ v : V1D, ‖sobolevH1ToL2 f1D - (v : Lp ℝ 2 unitIntervalMeasure)‖) = 1 / 10 ∧
      R * ‖f1D‖ ^ 2 < ⨅ v : V1D, ‖sobolevH1ToL2 f1D - (v : Lp ℝ 2 unitIntervalMeasure)‖ ∧
      ∃ fMix : SobolevH1MixUnit 1,
        (∀ α : Fin 1 → Bool, fMix.1 α = (1 / 10 : ℝ) • if α 0 then
          TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1DerivLp 1) else
          TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1Lp 1)) ∧
        (⨅ v : VMix, ‖sobolevH1MixToL2 1 fMix - (v : Lp ℝ 2 (unitCubeMeasure 1))‖) = 1 / 10 ∧
        R * ‖fMix‖ ^ 2 <
          ⨅ v : VMix, ‖sobolevH1MixToL2 1 fMix - (v : Lp ℝ 2 (unitCubeMeasure 1))‖ := by
  intro R f1D V1D etaMixLp VMix
  have hσ0 : R ≤ σH1Sq 0 := by rw [σH1Sq_apply]; norm_num [R]
  have hσk : ∀ k : ℕ, 1 ≤ k → σH1Sq k < R := fun k hk ↦ by
    rw [σH1Sq_apply, show R = 1 / 2 from rfl]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmul : (3 : ℝ) < Real.pi * k := by nlinarith [Real.pi_gt_three]
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  have hset1 : {etaH1Lp k | (k : ℕ) (_ : R ≤ σH1Sq k)} = {etaH1Lp 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨0, hσ0, h.symm⟩⟩
    rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rfl
    · exact absurd hk (not_le.mpr (hσk k hkpos))
  have hinf1 : (⨅ v : V1D, ‖sobolevH1ToL2 f1D - (v : Lp ℝ 2 unitIntervalMeasure)‖) = 1 / 10 := by
    rw [show f1D = (1 / 10 : ℝ) • etaH1Sobolev 1 from rfl, map_smul, sobolevH1ToL2_etaH1Sobolev]
    exact dist_smul_span_singleton (orthonormal_etaH1Lp.1 0) (orthonormal_etaH1Lp.1 1)
      (orthonormal_etaH1Lp.2 (by decide)) V1D (by dsimp only [V1D]; rw [hset1])
  have hf1_norm_lt : R * ‖f1D‖ ^ 2 < 1 / 10 := by
    rw [show f1D = (1 / 10 : ℝ) • etaH1Sobolev 1 from rfl, norm_smul, mul_pow,
      Real.norm_of_nonneg (by norm_num), norm_sq_etaH1Sobolev_one]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  let uMix : SobolevH1MixUnit 1 := ⟨WithLp.toLp 2 (fun α : Fin 1 → Bool ↦ if α 0 then
    TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1DerivLp 1) else
    TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1Lp 1)), etaH1_one_mem_sobolevH1Mix⟩
  let fMix : SobolevH1MixUnit 1 := (1 / 10 : ℝ) • uMix
  have horthMix : Orthonormal ℝ etaMixLp :=
    TauCeti.orthonormal_L2piMul fun _ : Fin 1 ↦ orthonormal_etaH1Lp
  have hsetMix : {etaMixLp k | (k : Fin 1 → ℕ) (_ : R ≤ ∏ j : Fin 1, σH1Sq (k j))} =
      {etaMixLp (fun _ ↦ 0)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.prod_univ_one]
    refine ⟨?_, fun h ↦ ⟨fun _ ↦ 0, hσ0, h.symm⟩⟩
    rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos (k 0) with hk0 | hkpos
    · rw [show k = fun _ ↦ 0 from funext fun j ↦ by rw [Subsingleton.elim j 0, hk0]]
    · exact absurd hk (not_le.mpr (hσk (k 0) hkpos))
  have hinfMix :
      (⨅ v : VMix, ‖sobolevH1MixToL2 1 fMix - (v : Lp ℝ 2 (unitCubeMeasure 1))‖) = 1 / 10 := by
    rw [show sobolevH1MixToL2 1 fMix = (1 / 10 : ℝ) • etaMixLp (fun _ ↦ 1) from by
      rw [show fMix = (1 / 10 : ℝ) • uMix from rfl, map_smul, sobolevH1MixToL2_apply]; rfl]
    exact dist_smul_span_singleton (horthMix.1 _) (horthMix.1 _)
      (horthMix.2 (fun h : (fun _ : Fin 1 ↦ (0 : ℕ)) = fun _ ↦ 1 ↦
        absurd (congrFun h 0) (by norm_num)))
      VMix (by dsimp only [VMix]; rw [hsetMix])
  have hfMix_norm_lt : R * ‖fMix‖ ^ 2 < 1 / 10 := by
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
      decide
    have hu_sq : ‖uMix‖ ^ 2 = 1 + Real.pi ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sobolevH1MixUnit_inner_eq, huniv,
        Finset.sum_pair (by decide)]
      change ⟪TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1Lp 1),
          TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1Lp 1)⟫_ℝ +
        ⟪TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1DerivLp 1),
          TauCeti.L2piMul (fun _ : Fin 1 ↦ etaH1DerivLp 1)⟫_ℝ = _
      rw [TauCeti.inner_L2piMul, TauCeti.inner_L2piMul, Fin.prod_univ_one, Fin.prod_univ_one,
        orthonormal_iff_ite.mp orthonormal_etaH1Lp 1 1, inner_self_etaH1DerivLp_one]; simp
    rw [show fMix = (1 / 10 : ℝ) • uMix from rfl, norm_smul, mul_pow,
      Real.norm_of_nonneg (by norm_num), hu_sq]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  exact ⟨hσ0, hσk, hinf1, hinf1 ▸ hf1_norm_lt, fMix, fun _ ↦ rfl, hinfMix,
    hinfMix ▸ hfMix_norm_lt⟩

/-! ### Lines 1904–1905: Lemma `\ref{lemma:coszeros}` Root Threshold at `k = 2` -/

/-- Counterexample at `k = 2` to Lemma `\ref{lemma:coszeros}` (lines 1904–1905,
`arXiv:2204.04436v1`): `ε = π exp(-2π)` satisfies `k ≥ log(π / ε) / π = 2`, yet
`ε < |t̃₂ - t₂|`. -/
theorem erratum_lines1904_1905_coszeros :
    let ε : ℝ := Real.pi * Real.exp (-2 * Real.pi)
    0 < tH2 2 ∧ Real.cosh (tH2 2) * Real.cos (tH2 2) = 1 ∧ 3 * Real.pi / 2 < tH2 2 ∧
      0 < ε ∧ Real.log (Real.pi / ε) / Real.pi ≤ (2 : ℝ) ∧ ε < |tH2Approx 2 - tH2 2| := by
  intro ε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have ht2_gt : 3 * Real.pi / 2 < tH2 2 := three_mul_pi_div_two_lt_tH2_two
  have hroot : Real.cosh (tH2 2) * Real.cos (tH2 2) = 1 := tH2_cosh_mul_cos le_rfl
  have hlog : Real.log (Real.pi / ε) / Real.pi ≤ (2 : ℝ) := by
    have hdiv : Real.pi / ε = Real.exp (2 * Real.pi) := by
      dsimp only [ε]; rw [div_mul_eq_div_div, div_self hpi_pos.ne', one_div,
        show (-2 * Real.pi) = -(2 * Real.pi) by ring, Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp, mul_div_cancel_right₀ _ hpi_pos.ne']
  let u : ℝ := tH2 2 - 3 * Real.pi / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hcos_eq : Real.cos (tH2 2) = Real.sin u := by
    rw [show tH2 2 = 3 * Real.pi / 2 + u by dsimp only [u]; ring, Real.cos_add,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hexp4 : (53 : ℝ) < Real.exp 4 := by
    have h := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have ht2_upper : tH2 2 < 3 * Real.pi / 2 + 1 / 10 := by
    by_contra! hge
    have ht2_lt2pi : tH2 2 < 2 * Real.pi := by simpa using (tH2_mem_Ioo (k := 2) le_rfl).2
    have hsin_ge : 2 / Real.pi * (1 / 10) ≤ Real.sin u :=
      (Real.mul_le_sin (by norm_num) (by linarith)).trans
        (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by dsimp only [u]; linarith⟩ (by dsimp only [u]; linarith))
    have hcos_gt : (1 / 16 : ℝ) < Real.cos (tH2 2) := by
      rw [hcos_eq]
      have hdiv : (1 / 16 : ℝ) < 2 / Real.pi * (1 / 10) := by
        rw [div_mul_div_comm, mul_one, lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hexp_half : (1.6 : ℝ) < Real.exp (1 / 2) := by
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos (1 / 2),
        show Real.exp (1 / 2) ^ 2 = Real.exp 1 by rw [sq, ← Real.exp_add, add_halves]]
    have hexp45 : (84 : ℝ) < Real.exp (4.5 : ℝ) := by
      rw [show (4.5 : ℝ) = 4 + 1 / 2 by norm_num, Real.exp_add]; nlinarith
    have hexp_t : (84 : ℝ) < Real.exp (tH2 2) := hexp45.trans (Real.exp_lt_exp.mpr (by linarith))
    have hcosh_gt : (42 : ℝ) < Real.cosh (tH2 2) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-tH2 2)]
    nlinarith
  have hexp_lt_u : Real.exp (-tH2 2) < u := by
    have hch : Real.cosh (tH2 2) < Real.exp (tH2 2) := by
      rw [Real.cosh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -tH2 2 < tH2 2)]
    have h1 : Real.exp (-tH2 2) < 1 / Real.cosh (tH2 2) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.cosh_pos _) hch
    have h2 : 1 / Real.cosh (tH2 2) = Real.sin u := by
      rw [← hcos_eq, div_eq_iff (Real.cosh_pos _).ne']; linarith [hroot]
    exact h1.trans (h2 ▸ Real.sin_lt hu_pos)
  have hpi_lt_exp : Real.pi < Real.exp (2 * Real.pi - tH2 2) := by
    have hexp43 : (3.15 : ℝ) < Real.exp (4 / 3 : ℝ) := by
      have hpow : (3.15 : ℝ) ^ 3 < (Real.exp (4 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num at *; linarith
      exact lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le hpow
    exact hpi_lt.trans (hexp43.trans (Real.exp_lt_exp.mpr (by linarith)))
  have hε_lt : ε < |tH2Approx 2 - tH2 2| := by
    have hmul : ε < Real.exp (-tH2 2) := by
      dsimp only [ε]
      calc Real.pi * Real.exp (-2 * Real.pi)
          < Real.exp (2 * Real.pi - tH2 2) * Real.exp (-2 * Real.pi) :=
            mul_lt_mul_of_pos_right hpi_lt_exp (Real.exp_pos _)
        _ = Real.exp (-tH2 2) := by rw [← Real.exp_add]; congr 1; ring
    have habs : |tH2Approx 2 - tH2 2| = u := by
      rw [show tH2Approx 2 = 3 * Real.pi / 2 by simp [tH2Approx_apply]; ring,
        abs_sub_comm, abs_of_pos hu_pos]
    exact hmul.trans (habs ▸ hexp_lt_u)
  exact ⟨lt_trans (by positivity) ht2_gt, hroot, ht2_gt, mul_pos hpi_pos (Real.exp_pos _), hlog,
    hε_lt⟩

/-! ### Line 1025: `d = 5` Tensorized `B₂^cut` Oscillation `7775 / 32768 ≠ 5 / 8` -/

/-- Counterexample to line 1025 (`arXiv:2204.04436v1`): `∏ j : Fin 5, b2Cut (x j)` on `[0, 1]⁵`
has oscillation `7775 / 32768 ≠ 5 / 8`. -/
theorem erratum_line1025_d5_oscillation :
    let K : Set (Fin 5 → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
    let f : (Fin 5 → ℝ) → ℝ := fun x ↦ ∏ j : Fin 5, b2Cut (x j)
    sSup (f '' K) - sInf (f '' K) = 7775 / 32768 ∧ sSup (f '' K) - sInf (f '' K) ≠ 5 / 8 := by
  intro K f
  have h0_mem : (0 : Fin 5 → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have h1_mem : (fun _ : Fin 5 ↦ (1 : ℝ)) ∈ K := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hne : (f '' K).Nonempty := ⟨f 0, 0, h0_mem, rfl⟩
  have hbd : ∀ x ∈ K, (1 / 32768 : ℝ) ≤ f x ∧ f x ≤ 243 / 1024 := fun x hx ↦ by
    have hlo : (∏ _ : Fin 5, (1 / 8 : ℝ)) ≤ f x := Finset.prod_le_prod₀
      (fun _ _ ↦ by norm_num) fun j _ ↦ (b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).1
    have hhi : f x ≤ ∏ _ : Fin 5, (3 / 4 : ℝ) := Finset.prod_le_prod₀
      (fun j _ ↦ by linarith [(b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).1])
      fun j _ ↦ (b2Cut_bounds_on_Icc (hx j (Set.mem_univ j))).2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hlo hhi
    exact ⟨by norm_num at hlo; exact hlo, by norm_num at hhi; exact hhi⟩
  have hsup : sSup (f '' K) = 243 / 1024 := le_antisymm
    (csSup_le hne fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (hbd _ hx).2)
    (le_csSup ⟨243 / 1024, fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (hbd _ hx).2⟩
      ⟨0, h0_mem, by simp [f]; norm_num⟩)
  have hinf : sInf (f '' K) = 1 / 32768 := le_antisymm
    (csInf_le ⟨1 / 32768, fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (hbd _ hx).1⟩
      ⟨fun _ ↦ 1, h1_mem, by simp [f]; norm_num⟩)
    (le_csInf hne fun _ ⟨_, hx, hxeq⟩ ↦ hxeq ▸ (hbd _ hx).1)
  have hdiff : sSup (f '' K) - sInf (f '' K) = 7775 / 32768 := by rw [hsup, hinf]; norm_num
  exact ⟨hdiff, by rw [hdiff]; norm_num⟩

/-! ### Lines 1030 and 1032: `d = 5` Christoffel Ratio and Oversampling Violation -/

private noncomputable def etaH2ComplexLp (k : ℕ) : Lp ℂ 2 unitIntervalMeasure :=
  (MemLp.of_bound
    (Complex.continuous_ofReal.comp (continuous_etaH2 k)).aestronglyMeasurable
    (Real.sqrt 6) (by
      rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
      have hxc := Set.Ioo_subset_Icc_self hx
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · obtain rfl : k = 0 := by omega
        exact (abs_etaH2_zero_le x).trans (Real.one_le_sqrt.mpr (by norm_num))
      · exact (abs_etaH2_one_le hxc).trans (Real.sqrt_le_sqrt (by norm_num))
      · exact abs_etaH2_le_sqrt_six hk2 hxc)).toLp (fun x ↦ (etaH2 k x : ℂ))

private lemma etaH2ComplexLp_coeFn (k : ℕ) :
    (etaH2ComplexLp k : ℝ → ℂ) =ᵐ[unitIntervalMeasure] fun x ↦ (etaH2 k x : ℂ) :=
  MemLp.coeFn_toLp _

private lemma orthonormal_etaH2ComplexLp : Orthonormal ℂ etaH2ComplexLp := by
  rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(etaH2ComplexLp k : ℝ → ℂ) x, (etaH2ComplexLp l : ℝ → ℂ) x⟫_ℂ) =ᵐ[
      unitIntervalMeasure] fun x ↦ ((etaH2 k x * etaH2 l x : ℝ) : ℂ) := by
    filter_upwards [etaH2ComplexLp_coeFn k, etaH2ComplexLp_coeFn l] with x hxk hxl
    rw [hxk, hxl, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal, unitIntervalMeasure_def,
    setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, etaH2_orthonormal_L2]
  split_ifs <;> simp

/-- Counterexamples to lines 1030 and 1032 (`arXiv:2204.04436v1`) for `d = 5`:
`N(V₁, 0) / 1 = 243 > 6`, `N(I₁(H²_mix), 0) / 32 = 32 > 6`, `10 · 6⁵ m (log m + 6) > 10⁶` for
all `m ≥ 2`, and `10 · 6 · 12250 · (log 12250 + 6) > 10⁶`. -/
theorem erratum_line1032_d5_oversampling_12250 :
    let μ : Measure (Fin 5 → ℝ) := unitCubeMeasure 5
    let η₀ : (Fin 5 → ℝ) → ℂ := fun x ↦ ((∏ j : Fin 5, etaH2 1 (x j) : ℝ) : ℂ)
    let e32 : Fin 32 ≃ (Fin 5 → Fin 2) :=
      (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 5 → Fin 2) = 32)).symm
    let ηHC : Fin 32 → (Fin 5 → ℝ) → ℂ :=
      fun i x ↦ ((∏ j : Fin 5, etaH2 (e32 i j).1 (x j) : ℝ) : ℂ)
    (∃ (h0mem : MemLp η₀ 2 μ), Orthonormal ℂ (fun _ : Fin 1 ↦ h0mem.toLp η₀) ∧
      ((h0mem.toLp η₀ : (Fin 5 → ℝ) → ℂ) =ᵐ[μ] η₀) ∧
      christoffel (fun _ : Fin 1 ↦ η₀) 0 / 1 = 243 ∧ 6 < christoffel (fun _ : Fin 1 ↦ η₀) 0 / 1) ∧
    (∃ (hHCmem : ∀ i : Fin 32, MemLp (ηHC i) 2 μ),
      Orthonormal ℂ (fun i : Fin 32 ↦ (hHCmem i).toLp (ηHC i)) ∧
      (∀ i, ((hHCmem i).toLp (ηHC i) : (Fin 5 → ℝ) → ℂ) =ᵐ[μ] ηHC i) ∧
      christoffel ηHC 0 / 32 = 32 ∧ 6 < christoffel ηHC 0 / 32) ∧
    (∀ m : ℕ, 2 ≤ m → (1000000 : ℝ) < 10 * (6 ^ 5 : ℝ) * (m : ℝ) * (Real.log m + 6)) ∧
    ((1000000 : ℝ) < 10 * 6 * (12250 : ℝ) * (Real.log (12250 : ℕ) + 6)) := by
  intro μ η₀ e32 ηHC
  have h5_orth : Orthonormal ℂ
      (fun k : Fin 5 → ℕ ↦ (TauCeti.L2piMul (fun j ↦ etaH2ComplexLp (k j)) : Lp ℂ 2 μ)) :=
    TauCeti.orthonormal_L2piMul (fun _ : Fin 5 ↦ orthonormal_etaH2ComplexLp)
  have hae_tensor : ∀ k : Fin 5 → ℕ,
      (TauCeti.L2piMul (fun j ↦ etaH2ComplexLp (k j)) : (Fin 5 → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ ((∏ j : Fin 5, etaH2 (k j) (x j) : ℝ) : ℂ) := fun k ↦ by
    have hq := ae_all_iff.mpr fun j : Fin 5 ↦
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 5 ↦ unitIntervalMeasure) j).ae
        (etaH2ComplexLp_coeFn (k j))
    filter_upwards [TauCeti.coeFn_L2piMul (fun j ↦ etaH2ComplexLp (k j)), hq] with x hx hxall
    rw [hx, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ hxall j
  have h0mem : MemLp η₀ 2 μ := (Lp.memLp _).ae_eq (hae_tensor (fun _ ↦ 1))
  have h0_eq : h0mem.toLp η₀ =
      (TauCeti.L2piMul (fun _ : Fin 5 ↦ etaH2ComplexLp 1) : Lp ℂ 2 μ) :=
    Lp.ext (h0mem.coeFn_toLp.trans (hae_tensor (fun _ ↦ 1)).symm)
  have h0_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ h0mem.toLp η₀) := by
    rw [orthonormal_iff_ite]; intro i j; obtain rfl := Subsingleton.elim i j
    simp only [↓reduceIte, h0_eq]
    exact (orthonormal_iff_ite.mp h5_orth (fun _ ↦ 1) (fun _ ↦ 1)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  have h0_chris : christoffel (fun _ : Fin 1 ↦ η₀) 0 / 1 = 243 := by
    rw [div_one, christoffel_apply, Fin.sum_univ_one]
    simp only [η₀, Pi.zero_apply, etaH2_one, mul_zero, zero_sub, Complex.norm_real,
      Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [abs_pow, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 3), ← pow_mul,
      show 5 * 2 = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hHC_mem : ∀ i : Fin 32, MemLp (ηHC i) 2 μ := fun i ↦
    (Lp.memLp _).ae_eq (hae_tensor fun j ↦ (e32 i j).1)
  have hHC_orth : Orthonormal ℂ (fun i : Fin 32 ↦ (hHC_mem i).toLp (ηHC i)) := by
    have hHC_eq : ∀ i : Fin 32, (hHC_mem i).toLp (ηHC i) =
        (TauCeti.L2piMul (fun j ↦ etaH2ComplexLp (e32 i j).1) : Lp ℂ 2 μ) := fun i ↦
      Lp.ext ((hHC_mem i).coeFn_toLp.trans (hae_tensor fun j ↦ (e32 i j).1).symm)
    rw [orthonormal_iff_ite]; intro i l; rw [hHC_eq i, hHC_eq l]
    refine (orthonormal_iff_ite.mp h5_orth (fun j ↦ (e32 i j).1)
      (fun j ↦ (e32 l j).1)).trans ?_
    by_cases hil : i = l
    · subst hil; simp
    · have hne : (fun j : Fin 5 ↦ (e32 i j).1) ≠ fun j : Fin 5 ↦ (e32 l j).1 := fun h ↦ hil <|
        e32.injective (funext fun j ↦ Fin.ext (congrFun h j))
      simp [hil, hne]
  have hHC_chris : christoffel ηHC 0 / 32 = 32 := by
    have hsum : christoffel ηHC 0 = 1024 := by
      rw [christoffel_apply]
      calc ∑ i : Fin 32, ‖ηHC i 0‖ ^ 2
          = ∑ k : Fin 5 → Fin 2,
              ‖((∏ j : Fin 5, etaH2 (k j).1 ((0 : Fin 5 → ℝ) j) : ℝ) : ℂ)‖ ^ 2 :=
            Equiv.sum_comp e32 (fun k : Fin 5 → Fin 2 ↦
              ‖((∏ j : Fin 5, etaH2 (k j).1 ((0 : Fin 5 → ℝ) j) : ℝ) : ℂ)‖ ^ 2)
        _ = ∑ k : Fin 5 → Fin 2, ∏ j : Fin 5, (etaH2 (k j).1 0) ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]; simp
        _ = ∏ _ : Fin 5, ∑ a : Fin 2, (etaH2 a.1 0) ^ 2 :=
            (Fintype.prod_sum (fun (_ : Fin 5) (a : Fin 2) ↦ (etaH2 a.1 0) ^ 2)).symm
        _ = 1024 := by
            have hpair : (∑ a : Fin 2, (etaH2 a.1 0) ^ 2) = 4 := by
              rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, etaH2_zero, etaH2_one,
                mul_zero, zero_sub, one_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
              norm_num
            simp [hpair]; norm_num
    rw [hsum]; norm_num
  have hbos_ge2 : ∀ m : ℕ, 2 ≤ m →
      (1000000 : ℝ) < 10 * (6 ^ 5 : ℝ) * (m : ℝ) * (Real.log m + 6) := by
    intro m hm
    have hexp2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos 2) hexp2
      rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
    have hlog_ge : (2 / 3 : ℝ) < Real.log m :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
    have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hbos_12250 : (1000000 : ℝ) < 10 * 6 * (12250 : ℝ) * (Real.log (12250 : ℕ) + 6) :=
    by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (12250 : ℕ) by norm_num)]
  exact ⟨⟨h0mem, h0_orth, h0mem.coeFn_toLp, h0_chris, by linarith⟩,
    ⟨hHC_mem, hHC_orth, fun i ↦ (hHC_mem i).coeFn_toLp, hHC_chris, by linarith⟩,
    hbos_ge2, hbos_12250⟩

end Papers.arxiv_2204_04436
