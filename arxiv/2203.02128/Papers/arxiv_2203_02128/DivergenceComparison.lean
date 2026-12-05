module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.DivergenceExamples
public import Papers.arxiv_2203_02128.RKHSConfidence
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Divergence-to-TV Comparison Bounds, Zero-Radius Collapse, and Section 4.1 Ablations

Total-variation inclusion bounds for $\varphi$-divergence DRO ambiguity balls, Vajda's
$\chi^2$-to-TV inequality, the Bretagnolle–Huber KL-to-TV inequality (together with a concrete
`Bool` counterexample refuting the paper's stated bound $\Gamma_{\mathrm{KL}}(b) = 1 - e^{-b}$),
zero-radius collapse ($\varepsilon = 0$), and the Section 4.1 structural ablation results for
*Distributionally Robust Bayesian Optimization with $\varphi$-divergences* (`arXiv:2203.02128v1`),
proved under standard Lean axioms.

## Main declarations

* **General DRO ball TV inclusion**: `phiDroBall_subset_phiDroBall_phiTV`,
  `tvDist_le_gammaTV_of_mem_phiDroBall`.
* **Vajda $\chi^2$-to-TV bound**: `tvDist_le_gammaChiSq`, `phiDroBall_phiChiSq_subset_tv`,
  `tvDist_le_gammaChiSq_of_mem_phiDroBall`.
* **Bretagnolle–Huber KL-to-TV bound and `gammaKL` counterexample**:
  `tvDist_le_gammaKLRepaired`, `phiDroBall_phiKL_subset_tv`,
  `tvDist_le_gammaKLRepaired_of_mem_phiDroBall`, `counterexample_gammaKL_bool`.
* **Zero-radius collapse (`ε = 0`)**: `phiDroBall_zero_of_eq_zero_iff`, `phiDroBall_phiTV_zero`,
  `phiDroBall_phiChiSq_zero`, `phiDroBall_phiKL_zero`, `worstCasePhiExpect_zero_of_eq_zero_iff`,
  `drboObjective_zero_of_eq_zero_iff`, `drboObjective_phiTV_zero`, `drboObjective_phiChiSq_zero`,
  `drboObjective_phiKL_zero`.
* **Section 4.1 structural ablations**: `worstCasePhiExpect_const_add`,
  `tvRangePenalty_const_add`, `chiSqMeanVarPenalty_const_add`, `klDualTerm_const_add`,
  `isMaxOn_stochastic_iff_worstCasePhiExpect_of_separable`,
  `ablation_setting2_additively_separable_coincide`, `ablation_setting1_distinct_optima_bool`.

## Source correspondence

* Section 3 (`content/theory.tex:188-197`) and Appendix B (`content/appendix_August.tex:252-272,
  305`): `phiDroBall_subset_phiDroBall_phiTV`, `tvDist_le_gammaChiSq`,
  `phiDroBall_phiChiSq_subset_tv`, `tvDist_le_gammaKLRepaired`, `phiDroBall_phiKL_subset_tv`.
* Section 4.1 (`content/experiments.tex:33-41`): `drboObjective_phiTV_zero`,
  `drboObjective_phiChiSq_zero`, `drboObjective_phiKL_zero`,
  `ablation_setting2_additively_separable_coincide`, `ablation_setting1_distinct_optima_bool`.

## Formalization Notes

* `content/theory.tex:196` and `content/appendix_August.tex:305` (`arXiv:2203.02128v1`): the
  stated KL-to-TV comparison function $\Gamma_{\mathrm{KL}}(b) = 1 - \exp(-b)$ (`gammaKL`) is
  too small for both the total-variation convention `tvDist q p` and the half-TV convention
  `tvDist q p / 2`, failing on `p = (1/2, 1/2)` and `q = (3/4, 1/4)`
  (`counterexample_gammaKL_bool`).
  The valid replacement is the Bretagnolle–Huber bound
  $\Gamma_{\mathrm{KL}}^{\mathrm{BH}}(b) = 2\sqrt{1 - \exp(-b)}$ (`gammaKLRepaired`, proved in
  `tvDist_le_gammaKLRepaired` and `phiDroBall_phiKL_subset_tv`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. General DRO Ball Comparison and Total Variation Inclusion -/

section BallComparison

/-- If a monotone comparison function `Γ` on `[0, ∞)` bounds `tvDist q p ≤ Γ (phiDiv φ q p).toReal`
whenever `q ≪ p` and `phiDiv φ q p < ⊤`, then every `φ`-divergence DRO ball of radius `0 ≤ ε`
is contained in the TV DRO ball of radius `Γ ε`. -/
theorem phiDroBall_subset_phiDroBall_phiTV {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p : Measure C} [IsProbabilityMeasure p] {Γ : ℝ → ℝ}
    (hmono : MonotoneOn Γ (Set.Ici 0))
    (htv : ∀ (q : Measure C) [IsProbabilityMeasure q],
      q ≪ p → phiDiv φ q p < ⊤ → tvDist q p ≤ Γ (phiDiv φ q p).toReal)
    {ε : ℝ} (hε : 0 ≤ ε) :
    phiDroBall φ p ε ⊆ phiDroBall phiTV p (Γ ε) := by
  intro q hq
  rw [mem_phiDroBall_iff] at hq ⊢
  rcases hq with ⟨hq_prob, hdiv_le⟩
  have hfin : phiDiv φ q p < ⊤ := hdiv_le.trans_lt ENNReal.ofReal_lt_top
  have hq_ac : q ≪ p := by
    by_contra hnac
    have htop := hdiv_le
    rw [phiDiv_of_not_ac φ hnac] at htop
    exact absurd htop (not_le_of_gt ENNReal.ofReal_lt_top)
  have hreal_le : (phiDiv φ q p).toReal ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv_le).trans_eq (ENNReal.toReal_ofReal hε)
  have htv_le : tvDist q p ≤ Γ ε :=
    (htv q hq_ac hfin).trans (hmono ENNReal.toReal_nonneg hε hreal_le)
  refine ⟨hq_prob, ?_⟩
  rw [phiDiv_phiTV_of_ac hq_ac]
  exact ENNReal.ofReal_le_ofReal htv_le

/-- Every measure `q` in the Total Variation DRO ball `phiDroBall phiTV p ε` (`0 ≤ ε`) satisfies
`tvDist q p ≤ gammaTV ε`. -/
theorem tvDist_le_gammaTV_of_mem_phiDroBall {C : Type*} [MeasurableSpace C] {p q : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) (hq : q ∈ phiDroBall phiTV p ε) :
    tvDist q p ≤ gammaTV ε := by
  rw [mem_phiDroBall_iff] at hq
  have : IsProbabilityMeasure q := hq.1
  have hq_ac : q ≪ p := by
    by_contra hnac
    have htop := hq.2
    rw [phiDiv_of_not_ac phiTV hnac] at htop
    exact absurd htop (not_le_of_gt ENNReal.ofReal_lt_top)
  have hle := hq.2
  rw [phiDiv_phiTV_of_ac hq_ac] at hle
  rw [gammaTV_def]
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hle

end BallComparison

/-! ### 2. Vajda $\chi^2$-to-TV Inequality (`Γ_{χ²}`) -/

section ChiSqToTV

/-- **Vajda's $\chi^2$-to-TV inequality**: for probability measures `q, p` with `chiSqDiv q p < ⊤`,
`tvDist q p ≤ gammaChiSq (chiSqDiv q p).toReal = 2 √(χ² / (1 + χ²))`. -/
theorem tvDist_le_gammaChiSq {C : Type*} [MeasurableSpace C] {q p : Measure C}
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] (hfin : chiSqDiv q p < ⊤) :
    tvDist q p ≤ gammaChiSq (chiSqDiv q p).toReal := by
  set χ : ℝ := (chiSqDiv q p).toReal
  have hχ_nn : 0 ≤ χ := ENNReal.toReal_nonneg
  have h1χ_pos : 0 < 1 + χ := by linarith
  have hkl_lt : klDiv q p < ⊤ := (klDiv_le_chiSqDiv q p).trans_lt hfin
  have hkl_ne : klDiv q p ≠ ∞ := hkl_lt.ne
  have hkl_log := klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hfin.ne
  have hlog_nn : 0 ≤ Real.log (1 + χ) := Real.log_nonneg (by linarith)
  have hkl_real : (klDiv q p).toReal ≤ Real.log (1 + χ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_log).trans_eq (ENNReal.toReal_ofReal hlog_nn)
  have hexp_ge : (1 + χ)⁻¹ ≤ Real.exp (-(klDiv q p).toReal) := by
    calc (1 + χ)⁻¹ = Real.exp (-Real.log (1 + χ)) := by
          rw [Real.exp_neg, Real.exp_log h1χ_pos]
      _ ≤ Real.exp (-(klDiv q p).toReal) := Real.exp_le_exp.mpr (neg_le_neg hkl_real)
  have hfrac_eq : 1 - (1 + χ)⁻¹ = χ / (1 + χ) := by
    field_simp [h1χ_pos.ne']
    ring
  have htv_sq : tvDist q p ^ 2 ≤ 4 * (χ / (1 + χ)) := by
    have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hkl_ne
    linarith
  have hgamma_sq : gammaChiSq χ ^ 2 = 4 * (χ / (1 + χ)) := by
    rw [gammaChiSq_def, mul_pow, Real.sq_sqrt (div_nonneg hχ_nn h1χ_pos.le)]
    ring
  exact le_of_sq_le_sq (htv_sq.trans_eq hgamma_sq.symm)
    (by rw [gammaChiSq_def]; positivity)

/-- Every $\chi^2$-divergence DRO ball of radius `0 ≤ ε` is contained in the TV DRO ball of
radius `gammaChiSq ε`. -/
theorem phiDroBall_phiChiSq_subset_tv {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) :
    phiDroBall phiChiSq p ε ⊆ phiDroBall phiTV p (gammaChiSq ε) :=
  phiDroBall_subset_phiDroBall_phiTV strictMonoOn_gammaChiSq.monotoneOn
    (fun q _ _ hfin ↦ by
      rw [phiDiv_phiChiSq] at hfin ⊢
      exact tvDist_le_gammaChiSq hfin)
    hε

/-- Every probability measure `q ∈ phiDroBall phiChiSq p ε` (`0 ≤ ε`) satisfies
`tvDist q p ≤ gammaChiSq ε`. -/
theorem tvDist_le_gammaChiSq_of_mem_phiDroBall {C : Type*} [MeasurableSpace C] {p q : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) (hq : q ∈ phiDroBall phiChiSq p ε) :
    tvDist q p ≤ gammaChiSq ε :=
  (tvDist_le_gammaTV_of_mem_phiDroBall
    (by rw [gammaChiSq_def]; positivity) (phiDroBall_phiChiSq_subset_tv hε hq)).trans_eq
    (gammaTV_def _)

end ChiSqToTV

/-! ### 3. Bretagnolle–Huber KL-to-TV Inequality (`Γ_KL^BH`) and `gammaKL` Counterexample -/

section KLToTV

/-- **Bretagnolle–Huber KL-to-TV inequality**: for probability measures `q, p` with
`klDiv q p < ⊤`, `tvDist q p ≤ gammaKLRepaired (klDiv q p).toReal`. -/
theorem tvDist_le_gammaKLRepaired {C : Type*} [MeasurableSpace C] {q p : Measure C}
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] (hfin : klDiv q p < ⊤) :
    tvDist q p ≤ gammaKLRepaired (klDiv q p).toReal := by
  have hsub_nn : 0 ≤ 1 - Real.exp (-(klDiv q p).toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin.ne
  have hgamma_sq : gammaKLRepaired (klDiv q p).toReal ^ 2 =
      4 * (1 - Real.exp (-(klDiv q p).toReal)) := by
    rw [gammaKLRepaired_def, mul_pow, Real.sq_sqrt hsub_nn]
    ring
  exact le_of_sq_le_sq (hbh.trans_eq hgamma_sq.symm)
    (by rw [gammaKLRepaired_def]; positivity)

/-- Every KL-divergence DRO ball of radius `0 ≤ ε` is contained in the TV DRO ball of radius
`gammaKLRepaired ε`. -/
theorem phiDroBall_phiKL_subset_tv {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) :
    phiDroBall phiKL p ε ⊆ phiDroBall phiTV p (gammaKLRepaired ε) :=
  phiDroBall_subset_phiDroBall_phiTV strictMonoOn_gammaKLRepaired.monotoneOn
    (fun q _ _ hfin ↦ by
      rw [phiDiv_phiKL] at hfin ⊢
      exact tvDist_le_gammaKLRepaired hfin)
    hε

/-- Every probability measure `q ∈ phiDroBall phiKL p ε` (`0 ≤ ε`) satisfies
`tvDist q p ≤ gammaKLRepaired ε`. -/
theorem tvDist_le_gammaKLRepaired_of_mem_phiDroBall {C : Type*} [MeasurableSpace C]
    {p q : Measure C} [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε)
    (hq : q ∈ phiDroBall phiKL p ε) :
    tvDist q p ≤ gammaKLRepaired ε :=
  (tvDist_le_gammaTV_of_mem_phiDroBall
    (by rw [gammaKLRepaired_def]; positivity) (phiDroBall_phiKL_subset_tv hε hq)).trans_eq
    (gammaTV_def _)

private lemma empiricalContextMeasure_bool_two_apply (b : Bool) :
    empiricalContextMeasure ![true, false] {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [empiricalContextMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma empiricalContextMeasure_bool_four_apply (b : Bool) :
    empiricalContextMeasure ![true, true, true, false] {b} =
      if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := by
  let c : Fin 4 → Bool := ![true, true, true, false]
  have hc0 : c 0 = true := rfl
  have hc1 : c 1 = true := rfl
  have hc2 : c 2 = true := rfl
  have hc3 : c 3 = false := rfl
  rw [empiricalContextMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four, FunLike.coe_add, FunLike.coe_add, FunLike.coe_add,
    Pi.add_apply, Pi.add_apply, Pi.add_apply]
  change (4 : ℝ≥0∞)⁻¹ *
      (Measure.dirac (c 0) {b} + Measure.dirac (c 1) {b} +
        Measure.dirac (c 2) {b} + Measure.dirac (c 3) {b}) = _
  rw [hc0, hc1, hc2, hc3]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,
      Measure.dirac_apply' _ (measurableSet_singleton false), Set.mem_singleton_iff,
      Bool.true_eq_false, not_false_eq_true, Set.indicator_of_notMem, Set.indicator_of_mem,
      Pi.one_apply, zero_add, mul_one]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  · simp only [↓reduceIte, Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, Bool.false_eq_true,
      not_false_eq_true, Set.indicator_of_notMem, add_zero]
    rw [show (1 + 1 + 1 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num

/-- **Counterexample to the paper's `gammaKL` bound**: on `Bool` with `p = (1/2, 1/2)` and
`q = (3/4, 1/4)`, `gammaKL (klDiv q p).toReal < tvDist q p / 2 < tvDist q p`, refuting the
stated KL-to-TV comparison function `gammaKL b = 1 - exp (-b)` under both the full-TV and
half-TV conventions, and violating the KL-to-TV ball inclusion at `ε = 1 / 4`. -/
theorem counterexample_gammaKL_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false]
    let q : Measure Bool := empiricalContextMeasure ![true, true, true, false]
    tvDist q p = 1 / 2 ∧
      chiSqDiv q p = ENNReal.ofReal (1 / 4) ∧
      (klDiv q p).toReal ≤ 1 / 4 ∧
      gammaKL (klDiv q p).toReal < tvDist q p / 2 ∧
      gammaKL (klDiv q p).toReal < tvDist q p ∧
      ∃ ε > 0, q ∈ phiDroBall phiKL p ε ∧ q ∉ phiDroBall phiTV p (gammaKL ε) := by
  intro p q
  let d : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal (3 / 2) else ENNReal.ofReal (1 / 2)
  have hd_meas : Measurable d := measurable_of_finite d
  have hq_eq : q = p.withDensity d := by
    rw [Measure.ext_iff_singleton]
    intro b
    rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' _ hd_meas, empiricalContextMeasure_bool_two_apply,
      empiricalContextMeasure_bool_four_apply, smul_eq_mul,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, d]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · simp only [↓reduceIte, d]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
  have hq_ac : q ≪ p := by
    rw [hq_eq]
    exact withDensity_absolutelyContinuous p d
  have hrn_ae : (q.rnDeriv p) =ᵐ[p] d := by
    rw [hq_eq]
    exact Measure.rnDeriv_withDensity p hd_meas
  have htv : tvDist q p = 1 / 2 := by
    rw [tvDist_eq_integral_abs_rnDeriv_of_ac hq_ac]
    have hae : (fun b ↦ |1 - (q.rnDeriv p b).toReal|) =ᵐ[p] fun b ↦ |1 - (d b).toReal| :=
      hrn_ae.mono fun b hb ↦ by dsimp only; rw [hb]
    rw [integral_congr_ae hae,
      integral_empiricalContextMeasure ![true, false] (measurable_of_finite _),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hχ : chiSqDiv q p = ENNReal.ofReal (1 / 4) := by
    rw [chiSqDiv_of_ac hq_ac]
    have hae : (fun b ↦ ENNReal.ofReal (((q.rnDeriv p b).toReal - 1) ^ 2)) =ᵐ[p]
        fun _ ↦ ENNReal.ofReal (1 / 4) := by
      filter_upwards [hrn_ae] with b hb
      rw [hb]
      cases b <;> norm_num [d]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hkl_le_ofReal : klDiv q p ≤ ENNReal.ofReal (1 / 4) :=
    (klDiv_le_chiSqDiv q p).trans_eq hχ
  have hkl_real : (klDiv q p).toReal ≤ 1 / 4 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le_ofReal).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hexp_lt : 1 - Real.exp (-1 / 4) < 1 / 4 := by
    have h := Real.add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)
    linarith
  have hgamma_le : gammaKL (klDiv q p).toReal ≤ 1 - Real.exp (-1 / 4) := by
    rw [gammaKL_def]
    linarith [Real.exp_le_exp.mpr (show (-1 / 4 : ℝ) ≤ -(klDiv q p).toReal by linarith)]
  have hlt_half : gammaKL (klDiv q p).toReal < tvDist q p / 2 := by
    rw [htv]
    linarith
  have hlt_full : gammaKL (klDiv q p).toReal < tvDist q p := by
    rw [htv] at hlt_half ⊢
    linarith
  refine ⟨htv, hχ, hkl_real, hlt_half, hlt_full, 1 / 4, by norm_num, ?_, ?_⟩
  · rw [mem_phiDroBall_iff, phiDiv_phiKL]
    exact ⟨inferInstance, hkl_le_ofReal⟩
  · intro hmem
    rw [mem_phiDroBall_iff, phiDiv_phiTV_of_ac hq_ac, htv] at hmem
    have hgamma_lt : gammaKL (1 / 4) < 1 / 2 := by
      rw [gammaKL_def]
      linarith
    have hlt_enn : ENNReal.ofReal (gammaKL (1 / 4)) < ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hgamma_lt
    exact (not_le_of_gt hlt_enn) hmem.2

end KLToTV

/-! ### 4. Zero-Radius Collapse (`ε = 0`) -/

section ZeroRadius

/-- Whenever `φ 1 = 0` and `phiDiv φ q p = 0 → q = p` for probability measures, the zero-radius
DRO ambiguity ball collapses to `{p}`. -/
theorem phiDroBall_zero_of_eq_zero_iff {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    (heq : ∀ (q : Measure C) [IsProbabilityMeasure q], phiDiv φ q p = 0 → q = p) :
    phiDroBall φ p 0 = {p} := by
  ext q
  rw [mem_phiDroBall_iff, Set.mem_singleton_iff, ENNReal.ofReal_zero, le_zero_iff]
  refine ⟨fun ⟨hq_prob, hdiv0⟩ ↦ @heq q hq_prob hdiv0, fun hqp ↦ ?_⟩
  rw [hqp]
  exact ⟨inferInstance, phiDiv_self h1 p⟩

/-- Zero-radius collapse of the Total Variation DRO ball: `phiDroBall phiTV p 0 = {p}`. -/
theorem phiDroBall_phiTV_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] :
    phiDroBall phiTV p 0 = {p} :=
  phiDroBall_zero_of_eq_zero_iff phiTV_one fun q _ hdiv ↦ by
    have hq_ac : q ≪ p := by
      by_contra hnac
      rw [phiDiv_of_not_ac phiTV hnac] at hdiv
      exact ENNReal.top_ne_zero hdiv
    rw [phiDiv_phiTV_of_ac hq_ac, ENNReal.ofReal_eq_zero] at hdiv
    exact tvDist_eq_zero_iff.mp (le_antisymm hdiv tvDist_nonneg)

/-- Zero-radius collapse of the $\chi^2$-divergence DRO ball: `phiDroBall phiChiSq p 0 = {p}`. -/
theorem phiDroBall_phiChiSq_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] :
    phiDroBall phiChiSq p 0 = {p} :=
  phiDroBall_zero_of_eq_zero_iff phiChiSq_one fun q _ hdiv ↦ by
    rw [phiDiv_phiChiSq] at hdiv
    exact chiSqDiv_eq_zero_iff.mp hdiv

/-- Zero-radius collapse of the KL-divergence DRO ball: `phiDroBall phiKL p 0 = {p}`. -/
theorem phiDroBall_phiKL_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] :
    phiDroBall phiKL p 0 = {p} :=
  phiDroBall_zero_of_eq_zero_iff phiKL_one fun q _ hdiv ↦ by
    rw [phiDiv_phiKL] at hdiv
    exact klDiv_eq_zero_iff.mp hdiv

/-- At radius `ε = 0`, `worstCasePhiExpect φ p 0 g = ∫ c, g c ∂p` whenever `phiDiv φ · p`
separates probability measures. -/
theorem worstCasePhiExpect_zero_of_eq_zero_iff {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    (heq : ∀ (q : Measure C) [IsProbabilityMeasure q], phiDiv φ q p = 0 → q = p)
    (g : C → ℝ) :
    worstCasePhiExpect φ p 0 g = ∫ c, g c ∂p := by
  rw [worstCasePhiExpect_def, phiDroBall_zero_of_eq_zero_iff h1 heq, Set.image_singleton,
    csInf_singleton]

/-- Zero-radius expectation collapse for Total Variation. -/
theorem worstCasePhiExpect_phiTV_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (g : C → ℝ) :
    worstCasePhiExpect phiTV p 0 g = ∫ c, g c ∂p := by
  rw [worstCasePhiExpect_def, phiDroBall_phiTV_zero, Set.image_singleton, csInf_singleton]

/-- Zero-radius expectation collapse for $\chi^2$-divergence. -/
theorem worstCasePhiExpect_phiChiSq_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (g : C → ℝ) :
    worstCasePhiExpect phiChiSq p 0 g = ∫ c, g c ∂p := by
  rw [worstCasePhiExpect_def, phiDroBall_phiChiSq_zero, Set.image_singleton, csInf_singleton]

/-- Zero-radius expectation collapse for KL-divergence. -/
theorem worstCasePhiExpect_phiKL_zero {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (g : C → ℝ) :
    worstCasePhiExpect phiKL p 0 g = ∫ c, g c ∂p := by
  rw [worstCasePhiExpect_def, phiDroBall_phiKL_zero, Set.image_singleton, csInf_singleton]

/-- At radius `ε = 0`, `drboObjective φ p 0 f = contextualBOObjective f p` whenever `phiDiv φ · p`
separates probability measures. -/
theorem drboObjective_zero_of_eq_zero_iff {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    (heq : ∀ (q : Measure C) [IsProbabilityMeasure q], phiDiv φ q p = 0 → q = p)
    (f : X → C → ℝ) :
    drboObjective φ p 0 f = contextualBOObjective f p := by
  rw [drboObjective_def, contextualBOObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_zero_of_eq_zero_iff h1 heq (f x)

/-- At `ε = 0`, TV-DRBO coincides with standard contextual BO (`contextualBOObjective`). -/
theorem drboObjective_phiTV_zero {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (f : X → C → ℝ) :
    drboObjective phiTV p 0 f = contextualBOObjective f p := by
  rw [drboObjective_def, contextualBOObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiTV_zero (f x)

/-- At `ε = 0`, $\chi^2$-DRBO coincides with standard contextual BO (`contextualBOObjective`). -/
theorem drboObjective_phiChiSq_zero {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (f : X → C → ℝ) :
    drboObjective phiChiSq p 0 f = contextualBOObjective f p := by
  rw [drboObjective_def, contextualBOObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiChiSq_zero (f x)

/-- At `ε = 0`, KL-DRBO coincides with standard contextual BO (`contextualBOObjective`). -/
theorem drboObjective_phiKL_zero {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (f : X → C → ℝ) :
    drboObjective phiKL p 0 f = contextualBOObjective f p := by
  rw [drboObjective_def, contextualBOObjective_def]
  exact iSup_congr fun x ↦ worstCasePhiExpect_phiKL_zero (f x)

end ZeroRadius

/-! ### 5. Section 4.1 Structural Ablation Studies (Settings 1 and 2) -/

section Ablations

private lemma integrable_of_bdd_meas' {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma nonempty_of_prob {C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] : Nonempty C := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : p Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr hne, measure_empty]
  exact one_ne_zero (measure_univ.symm.trans h0)

private lemma csInf_const_add_image {T : Set ℝ} (hne : T.Nonempty) (hbdd : BddBelow T) (a : ℝ) :
    sInf ((fun t ↦ a + t) '' T) = a + sInf T := by
  have hne' : ((fun t ↦ a + t) '' T).Nonempty := hne.image _
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun t ↦ a + t) '' T) := ⟨a + m, by
    rintro _ ⟨t, ht, rfl⟩
    exact add_le_add_right (hm ht) a⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun t ↦ a + t) '' T) - a ≤ sInf T := by
      refine le_csInf hne fun t ht ↦ ?_
      have h1 := csInf_le hbdd' ⟨t, ht, rfl⟩
      dsimp only at h1
      linarith
    linarith
  · refine le_csInf hne' ?_
    rintro _ ⟨t, ht, rfl⟩
    exact add_le_add_right (csInf_le ⟨m, hm⟩ ht) a

/-- Additive shift equivariance of `worstCasePhiExpect`: for any generator `φ` with `φ 1 = 0`
and measurable bounded `h`, shifting `h` by a constant `a` shifts `worstCasePhiExpect` by `a`. -/
theorem worstCasePhiExpect_const_add {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p] (ε a : ℝ) {h : C → ℝ}
    (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) :
    worstCasePhiExpect φ p ε (fun c ↦ a + h c) = a + worstCasePhiExpect φ p ε h := by
  let S := phiDroBall φ p ε
  let T : Set ℝ := (fun q ↦ ∫ c, h c ∂q) '' S
  have hne_S : S.Nonempty := ⟨p, self_mem_phiDroBall h1 p ε⟩
  have hne_T : T.Nonempty := hne_S.image _
  have hbdd_T : BddBelow T := ⟨m, by
    rintro _ ⟨q, hq, rfl⟩
    dsimp only [S] at hq
    rw [mem_phiDroBall_iff] at hq
    have : IsProbabilityMeasure q := hq.1
    calc m = ∫ _ : C, m ∂q := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, h c ∂q :=
          integral_mono (integrable_const m) (integrable_of_bdd_meas' q hm hle hge) hle⟩
  have himg : ((fun q ↦ ∫ c, a + h c ∂q) '' S) = (fun t ↦ a + t) '' T := by
    ext v
    simp only [Set.mem_image, T]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨∫ c, h c ∂q, ⟨q, hq, rfl⟩, ?_⟩
      dsimp only [S] at hq
      rw [mem_phiDroBall_iff] at hq
      have : IsProbabilityMeasure q := hq.1
      rw [integral_add (integrable_const a) (integrable_of_bdd_meas' q hm hle hge),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    · rintro ⟨t, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      dsimp only [S] at hq
      rw [mem_phiDroBall_iff] at hq
      have : IsProbabilityMeasure q := hq.1
      rw [integral_add (integrable_const a) (integrable_of_bdd_meas' q hm hle hge),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [worstCasePhiExpect_def, worstCasePhiExpect_def, himg, csInf_const_add_image hne_T hbdd_T a]

/-- Additive shift equivariance of `tvRangePenalty` for measurable bounded `h`. -/
theorem tvRangePenalty_const_add {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (ε a : ℝ) {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) :
    tvRangePenalty p ε (fun c ↦ a + h c) = a + tvRangePenalty p ε h := by
  have : Nonempty C := nonempty_of_prob p
  have hbb : BddBelow (Set.range h) := ⟨m, by rintro _ ⟨c, rfl⟩; exact hle c⟩
  have hba : BddAbove (Set.range h) := ⟨M, by rintro _ ⟨c, rfl⟩; exact hge c⟩
  have hbb' : BddBelow (Set.range fun c ↦ a + h c) := ⟨a + m, by
    rintro _ ⟨c, rfl⟩; exact add_le_add_right (hle c) a⟩
  have hba' : BddAbove (Set.range fun c ↦ a + h c) := ⟨a + M, by
    rintro _ ⟨c, rfl⟩; exact add_le_add_right (hge c) a⟩
  have hsup : (⨆ c, a + h c) = a + ⨆ c, h c := by
    refine le_antisymm (ciSup_le fun c ↦ add_le_add_right (le_ciSup hba c) a) ?_
    exact le_sub_iff_add_le'.mp (ciSup_le fun c ↦ le_sub_iff_add_le'.mpr (le_ciSup hba' c))
  have hinf : (⨅ c, a + h c) = a + ⨅ c, h c := by
    refine le_antisymm ?_ (le_ciInf fun c ↦ add_le_add_right (ciInf_le hbb c) a)
    exact sub_le_iff_le_add'.mp (le_ciInf fun c ↦ sub_le_iff_le_add'.mpr (ciInf_le hbb' c))
  have hint : ∫ c, (a + h c) ∂p = a + ∫ c, h c ∂p := by
    rw [integral_add (integrable_const a) (integrable_of_bdd_meas' p hm hle hge),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [tvRangePenalty_def, tvRangePenalty_def, hint, hsup, hinf]
  ring

/-- Additive shift equivariance of `chiSqMeanVarPenalty` for measurable bounded `h`. -/
theorem chiSqMeanVarPenalty_const_add {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (ε a : ℝ) {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) :
    chiSqMeanVarPenalty p ε (fun c ↦ a + h c) = a + chiSqMeanVarPenalty p ε h := by
  have hint : ∫ c, (a + h c) ∂p = a + ∫ c, h c ∂p := by
    rw [integral_add (integrable_const a) (integrable_of_bdd_meas' p hm hle hge),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [chiSqMeanVarPenalty_def, chiSqMeanVarPenalty_def, hint,
    ProbabilityTheory.variance_const_add hm.aestronglyMeasurable a]
  ring

/-- Additive shift equivariance of `klDualTerm` for `0 < lam` and measurable bounded `h`. -/
theorem klDualTerm_const_add {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] (ε a : ℝ) {lam : ℝ} (hlam : 0 < lam) {h : C → ℝ}
    (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) :
    klDualTerm p ε (fun c ↦ a + h c) lam = a + klDualTerm p ε h lam := by
  have hlo : ∀ c, Real.exp (-M / lam) ≤ Real.exp (-h c / lam) := fun c ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hge c)) hlam.le)
  have hhi : ∀ c, Real.exp (-h c / lam) ≤ Real.exp (-m / lam) := fun c ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hle c)) hlam.le)
  have hexp_int : Integrable (fun c ↦ Real.exp (-h c / lam)) p :=
    integrable_of_bdd_meas' p (Real.continuous_exp.measurable.comp (hm.neg.div_const lam)) hlo hhi
  have hZ_pos : 0 < ∫ c, Real.exp (-h c / lam) ∂p := by
    calc 0 < Real.exp (-M / lam) := Real.exp_pos _
      _ = ∫ _ : C, Real.exp (-M / lam) ∂p := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, Real.exp (-h c / lam) ∂p := integral_mono (integrable_const _) hexp_int hlo
  have hsplit : (fun c ↦ Real.exp (-(a + h c) / lam)) =
      fun c ↦ Real.exp (-a / lam) * Real.exp (-h c / lam) := by
    ext c
    rw [← Real.exp_add]
    congr 1
    ring
  rw [klDualTerm_def, klDualTerm_def, hsplit, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hl : lam * (-a / lam) = -a := by field_simp [hlam.ne']
  linarith

private lemma isMaxOn_add_const_iff {X : Type*} {f₀ : X → ℝ} (c : ℝ) (S : Set X) (x₀ : X) :
    IsMaxOn (fun x ↦ f₀ x + c) S x₀ ↔ IsMaxOn f₀ S x₀ := by
  simp only [isMaxOn_iff, add_le_add_iff_right]

/-- For an additively separable objective `f x c = f₀ x + h c` with measurable bounded `h` and any
`φ`-divergence satisfying `φ 1 = 0`, the stochastic maximizers and `φ`-DRBO maximizers on any
feasible set `S` coincide. -/
theorem isMaxOn_stochastic_iff_worstCasePhiExpect_of_separable {X C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p] {f : X → C → ℝ}
    {f₀ : X → ℝ} {h : C → ℝ} (hsep : ∀ x c, f x c = f₀ x + h c) (hm : Measurable h)
    {m M : ℝ} (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) (ε : ℝ) (S : Set X) (x₀ : X) :
    IsMaxOn (fun x ↦ ∫ c, f x c ∂p) S x₀ ↔
      IsMaxOn (fun x ↦ worstCasePhiExpect φ p ε (f x)) S x₀ := by
  have hint : (fun x ↦ ∫ c, f x c ∂p) = fun x ↦ f₀ x + ∫ c, h c ∂p := by
    ext x
    simp_rw [hsep x]
    rw [integral_add (integrable_const _) (integrable_of_bdd_meas' p hm hle hge),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hwc : (fun x ↦ worstCasePhiExpect φ p ε (f x)) =
      fun x ↦ f₀ x + worstCasePhiExpect φ p ε h := by
    ext x
    rw [show f x = fun c ↦ f₀ x + h c from funext (hsep x)]
    exact worstCasePhiExpect_const_add h1 ε (f₀ x) hm hle hge
  rw [hint, hwc, isMaxOn_add_const_iff, isMaxOn_add_const_iff]

/-- **Section 4.1 Setting 2 (additively separable objectives)**: when `f x c = f₀ x + h c` with
measurable bounded `h`, the stochastic expectation, `tvRangePenalty`, `chiSqMeanVarPenalty`,
`klDualTerm`, and `worstCasePhiExpect φ p ε` (for any `φ` with `φ 1 = 0`, including `phiTV`,
`phiChiSq`, `phiKL`) all equal `f₀ x + const(ε, h)`, so the stochastic and DRBO maximizers on any
set `S` coincide identically. -/
theorem ablation_setting2_additively_separable_coincide {X C : Type*} [MeasurableSpace C]
    {p : Measure C} [IsProbabilityMeasure p] {f : X → C → ℝ} {f₀ : X → ℝ} {h : C → ℝ}
    (hsep : ∀ x c, f x c = f₀ x + h c) (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c)
    (hge : ∀ c, h c ≤ M) (ε : ℝ) (S : Set X) (x₀ : X) :
    (∀ x, ∫ c, f x c ∂p = f₀ x + ∫ c, h c ∂p) ∧
    (∀ x, worstCasePhiExpect phiTV p ε (f x) = f₀ x + worstCasePhiExpect phiTV p ε h) ∧
    (∀ x, tvRangePenalty p ε (f x) = f₀ x + tvRangePenalty p ε h) ∧
    (∀ x, worstCasePhiExpect phiChiSq p ε (f x) = f₀ x + worstCasePhiExpect phiChiSq p ε h) ∧
    (∀ x, chiSqMeanVarPenalty p ε (f x) = f₀ x + chiSqMeanVarPenalty p ε h) ∧
    (∀ x, worstCasePhiExpect phiKL p ε (f x) = f₀ x + worstCasePhiExpect phiKL p ε h) ∧
    (∀ x lam, 0 < lam → klDualTerm p ε (f x) lam = f₀ x + klDualTerm p ε h lam) ∧
    (∀ {φ : ℝ → ℝ}, φ 1 = 0 →
      (∀ x, worstCasePhiExpect φ p ε (f x) = f₀ x + worstCasePhiExpect φ p ε h) ∧
      (IsMaxOn (fun x ↦ ∫ c, f x c ∂p) S x₀ ↔
        IsMaxOn (fun x ↦ worstCasePhiExpect φ p ε (f x)) S x₀)) ∧
    (IsMaxOn (fun x ↦ ∫ c, f x c ∂p) S x₀ ↔
      IsMaxOn (fun x ↦ tvRangePenalty p ε (f x)) S x₀) ∧
    (IsMaxOn (fun x ↦ ∫ c, f x c ∂p) S x₀ ↔
      IsMaxOn (fun x ↦ chiSqMeanVarPenalty p ε (f x)) S x₀) := by
  have hint_eq : ∀ x, ∫ c, f x c ∂p = f₀ x + ∫ c, h c ∂p := fun x ↦ by
    simp_rw [hsep x]
    rw [integral_add (integrable_const _) (integrable_of_bdd_meas' p hm hle hge),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hfn_sep : ∀ x, f x = fun c ↦ f₀ x + h c := fun x ↦ funext (hsep x)
  have htv_pen : ∀ x, tvRangePenalty p ε (f x) = f₀ x + tvRangePenalty p ε h := fun x ↦ by
    rw [hfn_sep x]; exact tvRangePenalty_const_add ε (f₀ x) hm hle hge
  have hchi_pen : ∀ x, chiSqMeanVarPenalty p ε (f x) = f₀ x + chiSqMeanVarPenalty p ε h :=
    fun x ↦ by rw [hfn_sep x]; exact chiSqMeanVarPenalty_const_add ε (f₀ x) hm hle hge
  refine ⟨hint_eq,
    fun x ↦ by rw [hfn_sep x]; exact worstCasePhiExpect_const_add phiTV_one ε (f₀ x) hm hle hge,
    htv_pen,
    fun x ↦ by rw [hfn_sep x]; exact worstCasePhiExpect_const_add phiChiSq_one ε (f₀ x) hm hle hge,
    hchi_pen,
    fun x ↦ by rw [hfn_sep x]; exact worstCasePhiExpect_const_add phiKL_one ε (f₀ x) hm hle hge,
    fun x lam hlam ↦ by rw [hfn_sep x]; exact klDualTerm_const_add ε (f₀ x) hlam hm hle hge,
    fun {φ} h1 ↦
      ⟨fun x ↦ by rw [hfn_sep x]; exact worstCasePhiExpect_const_add h1 ε (f₀ x) hm hle hge,
        isMaxOn_stochastic_iff_worstCasePhiExpect_of_separable h1 hsep hm hle hge ε S x₀⟩,
    ?_, ?_⟩
  · rw [show (fun x ↦ ∫ c, f x c ∂p) = fun x ↦ f₀ x + ∫ c, h c ∂p from funext hint_eq,
      show (fun x ↦ tvRangePenalty p ε (f x)) =
        fun x ↦ f₀ x + tvRangePenalty p ε h from funext htv_pen,
      isMaxOn_add_const_iff, isMaxOn_add_const_iff]
  · rw [show (fun x ↦ ∫ c, f x c ∂p) = fun x ↦ f₀ x + ∫ c, h c ∂p from funext hint_eq,
      show (fun x ↦ chiSqMeanVarPenalty p ε (f x)) =
        fun x ↦ f₀ x + chiSqMeanVarPenalty p ε h from funext hchi_pen,
      isMaxOn_add_const_iff, isMaxOn_add_const_iff]

/-- **Section 4.1 Setting 1 (distinct stochastic and DRBO optima)**: on `X = Bool`, `C = Bool`,
with `p = empiricalContextMeasure ![true, false]` and `ε = 1`, the objective
`f true c = if c then 3 else -1`, `f false c = 1 / 2` has unique stochastic maximizer
`x_stoch = true` (`contextualBOObjective f p = 1`) and unique DRBO maximizer `x_drbo = false`
(`drboObjective φ p 1 f = 1 / 2`) across Total Variation, $\chi^2$-divergence, and
KL-divergence, with `x_stoch ≠ x_drbo`. -/
theorem ablation_setting1_distinct_optima_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false]
    let f : Bool → Bool → ℝ := fun x c ↦ if x then (if c then 3 else -1) else (1 / 2 : ℝ)
    let x_stoch : Bool := true
    let x_drbo : Bool := false
    x_stoch ≠ x_drbo ∧
      contextualBOObjective f p = 1 ∧
      IsMaxOn (fun x ↦ ∫ c, f x c ∂p) Set.univ x_stoch ∧
      ¬ IsMaxOn (fun x ↦ ∫ c, f x c ∂p) Set.univ x_drbo ∧
      drboObjective phiTV p 1 f = 1 / 2 ∧
      IsMaxOn (fun x ↦ worstCasePhiExpect phiTV p 1 (f x)) Set.univ x_drbo ∧
      ¬ IsMaxOn (fun x ↦ worstCasePhiExpect phiTV p 1 (f x)) Set.univ x_stoch ∧
      drboObjective phiChiSq p 1 f = 1 / 2 ∧
      IsMaxOn (fun x ↦ worstCasePhiExpect phiChiSq p 1 (f x)) Set.univ x_drbo ∧
      ¬ IsMaxOn (fun x ↦ worstCasePhiExpect phiChiSq p 1 (f x)) Set.univ x_stoch ∧
      drboObjective phiKL p 1 f = 1 / 2 ∧
      IsMaxOn (fun x ↦ worstCasePhiExpect phiKL p 1 (f x)) Set.univ x_drbo ∧
      ¬ IsMaxOn (fun x ↦ worstCasePhiExpect phiKL p 1 (f x)) Set.univ x_stoch := by
  intro p f x_stoch x_drbo
  have hmean_t : ∫ c, f true c ∂p = 1 := by
    rw [integral_empiricalContextMeasure ![true, false] (measurable_of_finite _),
      Fin.sum_univ_two]
    norm_num [f]
  have hmean_f : ∫ c, f false c ∂p = 1 / 2 := by
    rw [integral_empiricalContextMeasure ![true, false] (measurable_of_finite _),
      Fin.sum_univ_two]
    norm_num [f]
  have hcbo : contextualBOObjective f p = 1 := by
    rw [contextualBOObjective_def]
    refine le_antisymm (ciSup_le fun x ↦ by cases x <;> linarith) ?_
    have hbdd : BddAbove (Set.range fun x ↦ ∫ c, f x c ∂p) :=
      ⟨1, by rintro _ ⟨x, rfl⟩; cases x <;> linarith⟩
    simpa [hmean_t] using le_ciSup hbdd true
  have hmax_stoch : IsMaxOn (fun x ↦ ∫ c, f x c ∂p) Set.univ x_stoch := by
    rw [isMaxOn_iff]
    intro x _
    cases x <;> dsimp only [x_stoch] <;> linarith
  have hnmax_stoch : ¬ IsMaxOn (fun x ↦ ∫ c, f x c ∂p) Set.univ x_drbo := by
    rw [isMaxOn_iff]
    intro hmax
    have h1 := hmax true (Set.mem_univ true)
    dsimp only [x_drbo] at h1
    linarith
  have hconst_wc : ∀ {φ : ℝ → ℝ}, φ 1 = 0 → worstCasePhiExpect φ p 1 (f false) = 1 / 2 := by
    intro φ h1
    rw [worstCasePhiExpect_def]
    have himg : ((fun q ↦ ∫ c, f false c ∂q) '' phiDroBall φ p 1) = {1 / 2} := by
      ext v
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hv ↦ ?_⟩
      · rintro ⟨q, hq, rfl⟩
        rw [mem_phiDroBall_iff] at hq
        have : IsProbabilityMeasure q := hq.1
        change (∫ _, (1 / 2 : ℝ) ∂q) = 1 / 2
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      · refine ⟨p, self_mem_phiDroBall h1 p 1, ?_⟩
        rw [hv]
        change (∫ _, (1 / 2 : ℝ) ∂p) = 1 / 2
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [himg, csInf_singleton]
  have htv_t : worstCasePhiExpect phiTV p 1 (f true) = -1 := by
    have hbb : BddBelow (Set.range (f true)) :=
      ⟨-1, by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [f]⟩
    have hba : BddAbove (Set.range (f true)) :=
      ⟨3, by rintro _ ⟨b, rfl⟩; cases b <;> norm_num [f]⟩
    have hsup : (⨆ c, f true c) = 3 := by
      refine le_antisymm (ciSup_le fun b ↦ by cases b <;> norm_num [f]) ?_
      simpa [f] using le_ciSup hba true
    have hinf : (⨅ c, f true c) = -1 := by
      refine le_antisymm ?_ (le_ciInf fun b ↦ by cases b <;> norm_num [f])
      simpa [f] using ciInf_le hbb false
    have hmax_set : {c : Bool | f true c = ⨆ c', f true c'} = {true} := by
      ext c
      rw [hsup]
      cases c <;> simp [f]; norm_num
    have hmin_set : {c : Bool | f true c = ⨅ c', f true c'} = {false} := by
      ext c
      rw [hinf]
      cases c <;> simp [f]; norm_num
    have hmass_max : (1 / 2 : ℝ) ≤ p.real {c : Bool | f true c = ⨆ c', f true c'} := by
      rw [hmax_set, ← integral_indicator_one (measurableSet_singleton true),
        integral_empiricalContextMeasure ![true, false] (measurable_of_finite _), Fin.sum_univ_two]
      norm_num
    have hmass_min : 0 < p.real {c : Bool | f true c = ⨅ c', f true c'} := by
      rw [hmin_set, ← integral_indicator_one (measurableSet_singleton false),
        integral_empiricalContextMeasure ![true, false] (measurable_of_finite _), Fin.sum_univ_two]
      norm_num
    rw [worstCasePhiExpect_phiTV_eq zero_le_one (measurable_of_finite _) hbb hba
      (Or.inr ⟨hmass_max, hmass_min⟩), tvRangePenalty_def, hmean_t, hsup, hinf]
    norm_num
  have htv_f : worstCasePhiExpect phiTV p 1 (f false) = 1 / 2 := hconst_wc phiTV_one
  have hchi_t : worstCasePhiExpect phiChiSq p 1 (f true) = -1 := by
    have hvar : ProbabilityTheory.variance (f true) p = 4 := by
      rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite _).aemeasurable, hmean_t,
        integral_empiricalContextMeasure ![true, false] (measurable_of_finite _), Fin.sum_univ_two]
      norm_num [f]
    have hrad : (1 : ℝ) * (3 - ∫ c, f true c ∂p) ^ 2 ≤ ProbabilityTheory.variance (f true) p := by
      rw [hmean_t, hvar]
      norm_num
    rw [worstCasePhiExpect_phiChiSq_eq zero_le_one (measurable_of_finite _)
      (m := -1) (M := 3) (fun b ↦ by cases b <;> norm_num [f])
      (fun b ↦ by cases b <;> norm_num [f]) hrad, chiSqMeanVarPenalty_def, hmean_t, hvar,
      show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have hchi_f : worstCasePhiExpect phiChiSq p 1 (f false) = 1 / 2 := hconst_wc phiChiSq_one
  have hkl_t : worstCasePhiExpect phiKL p 1 (f true) = -1 := by
    rw [worstCasePhiExpect_def]
    have hbdd : BddBelow ((fun q ↦ ∫ c, f true c ∂q) '' phiDroBall phiKL p 1) := ⟨-1, by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_phiDroBall_iff] at hq
      have : IsProbabilityMeasure q := hq.1
      calc (-1 : ℝ) = ∫ _ : Bool, (-1 : ℝ) ∂q := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ c, f true c ∂q :=
            integral_mono (integrable_const _) (integrable_of_bdd_meas' q (measurable_of_finite _)
              (m := -1) (M := 3) (fun b ↦ by cases b <;> norm_num [f])
              (fun b ↦ by cases b <;> norm_num [f]))
              (fun b ↦ by cases b <;> norm_num [f])⟩
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨p, self_mem_phiDroBall phiKL_one p 1, rfl⟩⟩ ?_)
    · let d₀ : Bool → ℝ≥0∞ := fun b ↦ if b then 0 else 2
      let q₀ : Measure Bool := Measure.dirac false
      have hq₀_eq : q₀ = p.withDensity d₀ := by
        rw [Measure.ext_iff_singleton]
        intro b
        rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
          lintegral_smul_measure, lintegral_dirac' _ (measurable_of_finite _),
          empiricalContextMeasure_bool_two_apply,
          Measure.dirac_apply' _ (measurableSet_singleton b)]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, d₀, Set.mem_singleton_iff,
            Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
          rw [mul_comm, ENNReal.mul_inv_cancel two_ne_zero (by simp)]
        · simp [d₀]
      have hq₀_ac : q₀ ≪ p := by
        rw [hq₀_eq]
        exact withDensity_absolutelyContinuous p d₀
      have hrn_ae : (q₀.rnDeriv p) =ᵐ[p] d₀ := by
        rw [hq₀_eq]
        exact Measure.rnDeriv_withDensity p (measurable_of_finite _)
      have hχ₀ : chiSqDiv q₀ p = ENNReal.ofReal 1 := by
        rw [chiSqDiv_of_ac hq₀_ac]
        have hae : (fun b ↦ ENNReal.ofReal (((q₀.rnDeriv p b).toReal - 1) ^ 2)) =ᵐ[p]
            fun _ ↦ ENNReal.ofReal 1 := by
          filter_upwards [hrn_ae] with b hb
          rw [hb]
          cases b <;> norm_num [d₀]
        rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
      have hq₀_mem : q₀ ∈ phiDroBall phiKL p 1 := by
        rw [mem_phiDroBall_iff, phiDiv_phiKL]
        exact ⟨inferInstance, (klDiv_le_chiSqDiv q₀ p).trans_eq hχ₀⟩
      have hq₀_int : ∫ c, f true c ∂q₀ = -1 := by
        dsimp only [q₀]
        rw [integral_dirac' _ false (measurable_of_finite _).stronglyMeasurable]
        norm_num [f]
      rw [← hq₀_int]
      exact csInf_le hbdd ⟨q₀, hq₀_mem, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_phiDroBall_iff] at hq
      have : IsProbabilityMeasure q := hq.1
      calc (-1 : ℝ) = ∫ _ : Bool, (-1 : ℝ) ∂q := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ c, f true c ∂q :=
            integral_mono (integrable_const _) (integrable_of_bdd_meas' q (measurable_of_finite _)
              (m := -1) (M := 3) (fun b ↦ by cases b <;> norm_num [f])
              (fun b ↦ by cases b <;> norm_num [f]))
              (fun b ↦ by cases b <;> norm_num [f])
  have hkl_f : worstCasePhiExpect phiKL p 1 (f false) = 1 / 2 := hconst_wc phiKL_one
  refine ⟨by decide, hcbo, hmax_stoch, hnmax_stoch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [drboObjective_def]
    refine le_antisymm (ciSup_le fun x ↦ by cases x <;> linarith) ?_
    have hbdd : BddAbove (Set.range fun x ↦ worstCasePhiExpect phiTV p 1 (f x)) :=
      ⟨1 / 2, by rintro _ ⟨x, rfl⟩; cases x <;> linarith⟩
    simpa [htv_f] using le_ciSup hbdd false
  · rw [isMaxOn_iff]
    intro x _
    cases x <;> dsimp only [x_drbo] <;> linarith
  · rw [isMaxOn_iff]
    intro hmax
    have h1 := hmax false (Set.mem_univ false)
    dsimp only [x_stoch] at h1
    linarith
  · rw [drboObjective_def]
    refine le_antisymm (ciSup_le fun x ↦ by cases x <;> linarith) ?_
    have hbdd : BddAbove (Set.range fun x ↦ worstCasePhiExpect phiChiSq p 1 (f x)) :=
      ⟨1 / 2, by rintro _ ⟨x, rfl⟩; cases x <;> linarith⟩
    simpa [hchi_f] using le_ciSup hbdd false
  · rw [isMaxOn_iff]
    intro x _
    cases x <;> dsimp only [x_drbo] <;> linarith
  · rw [isMaxOn_iff]
    intro hmax
    have h1 := hmax false (Set.mem_univ false)
    dsimp only [x_stoch] at h1
    linarith
  · rw [drboObjective_def]
    refine le_antisymm (ciSup_le fun x ↦ by cases x <;> linarith) ?_
    have hbdd : BddAbove (Set.range fun x ↦ worstCasePhiExpect phiKL p 1 (f x)) :=
      ⟨1 / 2, by rintro _ ⟨x, rfl⟩; cases x <;> linarith⟩
    simpa [hkl_f] using le_ciSup hbdd false
  · rw [isMaxOn_iff]
    intro x _
    cases x <;> dsimp only [x_drbo] <;> linarith
  · rw [isMaxOn_iff]
    intro hmax
    have h1 := hmax false (Set.mem_univ false)
    dsimp only [x_stoch] at h1
    linarith

end Ablations

end Papers.arxiv_2203_02128

end
