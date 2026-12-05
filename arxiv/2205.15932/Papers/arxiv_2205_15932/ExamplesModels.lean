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

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2205_15932.KernelEnumeration

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Parametric Arrival Models and Kernel-Enumeration Computations

Explicit car-arrival models and Bousquet-Mélou–Jehanne kernel-enumeration computations under
standard Lean axioms (`ParkingBinary.tex`, `arXiv:2205.15932`):
binary `0/k`, Poisson, geometric, non-generic critical, and dense subcritical arrival laws.
-/

public section
open scoped BigOperators ENNReal NNReal PowerSeries Topology unitInterval
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2205_15932

/-! ### Shared Kernel-Positivity, Derivative, and Threshold Helpers -/
private lemma onOpenDisc_le {f : ℝ⟦X⟧} {R : ℝ} (hrad : ENNReal.ofReal R ≤ f.radius) :
    f.OnOpenDisc R := PowerSeries.onOpenDisc_iff.mpr fun _ hr0 hrR ↦
  PowerSeries.isRestricted_of_lt_radius <| Real.eNorm_eq_ofReal hr0.le ▸
    ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR)).mpr hrR).trans_le hrad
private lemma exists_gt_le_rad {r : ℝ} (hr : 0 ≤ r) {rad : ℝ≥0∞} (hlt : ENNReal.ofReal r < rad) :
    ∃ R : ℝ, r < R ∧ ENNReal.ofReal R ≤ rad := by
  rcases eq_or_ne rad ⊤ with htop | hne; · exact ⟨r + 1, by linarith, by simp [htop]⟩
  have htr := (ENNReal.ofReal_lt_iff_lt_toReal hr hne).mp hlt
  have hle := ENNReal.ofReal_le_ofReal (by linarith : (r + rad.toReal) / 2 ≤ rad.toReal)
  rw [ENNReal.ofReal_toReal hne] at hle; exact ⟨(r + rad.toReal) / 2, by linarith, hle⟩
private lemma le_rad_of_Ioo {μ : Measure ℕ} {R : ℝ} (hs : ∀ r ∈ Ioo 0 R, Summable fun k : ℕ ↦
    μ.real {k} * r ^ k) : ENNReal.ofReal R ≤ (pgfSeries μ).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun w hw ↦ ?_; rcases eq_or_ne w 0 with rfl | hw0; · simp
  have hwt := ne_top_of_lt hw; have hwp : 0 < w.toReal := ENNReal.toReal_pos hw0 hwt
  simpa [ENNReal.ofReal_toReal hwt] using ofReal_le_radius_of_summable hwp.le <|
    (hs w.toReal ⟨hwp, ENNReal.toReal_lt_of_lt_ofReal hw⟩).congr fun k ↦ by rw [coeff_pgfSeries]
private lemma ser2_of_lt_rad {μ : Measure ℕ} {t : ℝ} (ht : 0 ≤ t) (hlt : ENNReal.ofReal t <
    (pgfSeries μ).radius) : HasSecondDerivSeriesAt μ t :=
  let ⟨_, htR, hRr⟩ := exists_gt_le_rad ht hlt
  (hasSecondDerivSeriesAt_def μ t).mpr <| pgfSecondDerivSeries_def μ ▸ pgfDerivSeries_def μ ▸
    ((onOpenDisc_le hRr).derivative.derivative.summable_norm_coeff_mul_pow (t := t)
      (by rw [abs_of_nonneg ht]; exact htR)).congr fun k ↦ by
        rw [Real.norm_of_nonneg (PowerSeries.coeff_nonneg _ k)]
private lemma ser0_of_ser2 {μ : Measure ℕ} {T : ℝ} (h0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ T)
    : Summable fun k : ℕ ↦ PowerSeries.coeff k (pgfSeries μ) * T ^ k := by
  rw [hasSecondDerivSeriesAt_def, pgfSecondDerivSeries_def] at hT
  have h1 := summable_of_summable_derivative h0 hT; rw [pgfDerivSeries_def] at h1
  exact summable_of_summable_derivative h0 h1
private lemma le_rad_of_ser2 {μ : Measure ℕ} {T : ℝ} (h0 : 0 ≤ T) (hT : HasSecondDerivSeriesAt μ
    T) : ENNReal.ofReal T ≤ (pgfSeries μ).radius :=
  ofReal_le_radius_of_summable h0 (ser0_of_ser2 h0 hT)
private lemma pgfDeriv_Ioo {μ : Measure ℕ} {R t d : ℝ} (hR : 0 < R) (hrad : ENNReal.ofReal R ≤
    (pgfSeries μ).radius) (ht : t ∈ Ioo (-R) R) {g : ℝ → ℝ} (hg : ∀ z ∈ Ioo (-R) R, pgfVal μ z =
    g z) (hd : HasDerivAt g d t) : pgfDerivVal μ t = d :=
  (hasDerivAt_pgfVal hR hrad ht).unique <| hd.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using hg z hz
private lemma pgfDeriv2_Ioo {μ : Measure ℕ} {R t d : ℝ} (hR : 0 < R) (hrad : ENNReal.ofReal R ≤
    (pgfSeries μ).radius) (ht : t ∈ Ioo (-R) R) {g' : ℝ → ℝ} (hg' : ∀ z ∈ Ioo (-R) R, pgfDerivVal
    μ z = g' z) (hd : HasDerivAt g' d t) : pgfSecondDerivVal μ t = d :=
  (hasDerivAt_pgfDerivVal hR hrad ht).unique <| hd.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using hg' z hz
private lemma pgfDeriv_entire {μ : Measure ℕ} (hr : (pgfSeries μ).radius = ⊤) {g : ℝ → ℝ} {d : ℝ}
    (hg : ∀ z, pgfVal μ z = g z) (t : ℝ) (hd : HasDerivAt g d t) : pgfDerivVal μ t = d :=
  pgfDeriv_Ioo (R := |t| + 1) (by positivity) (by simp [hr]) ⟨by linarith [neg_abs_le t], by
    linarith [le_abs_self t]⟩ (fun z _ ↦ hg z) hd
private lemma pgfDeriv2_entire {μ : Measure ℕ} (hr : (pgfSeries μ).radius = ⊤) {g' : ℝ → ℝ} {d :
    ℝ} (hg' : ∀ z, pgfDerivVal μ z = g' z) (t : ℝ) (hd : HasDerivAt g' d t) : pgfSecondDerivVal μ
    t = d :=
  pgfDeriv2_Ioo (R := |t| + 1) (by positivity) (by simp [hr]) ⟨by linarith [neg_abs_le t], by
    linarith [le_abs_self t]⟩ (fun z _ ↦ hg' z) hd
private lemma tsum_mono_pos {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) {m : ℕ} (hm : 0 < c m) {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hlt : y₁ < y₂) (hs₁ : Summable fun k ↦ c k * y₁ ^ k) (hs₂ : Summable fun k ↦
    c k * y₂ ^ k) : 0 ≤ ∑' k, c k * y₁ ^ k ∧ ∑' k, c k * y₁ ^ k ≤ ∑' k, c k * y₂ ^ k ∧ 0 < ∑' k,
    c k * y₂ ^ k :=
  ⟨tsum_nonneg fun k ↦ mul_nonneg (hc k) (pow_nonneg hy₁ k), hs₁.tsum_le_tsum (fun k ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₁ hlt.le k) (hc k)) hs₂, lt_of_lt_of_le
    (mul_pos hm (pow_pos (hy₁.trans_lt hlt) m)) (hs₂.le_tsum m fun k _ ↦ mul_nonneg (hc k)
    (pow_nonneg (hy₁.trans hlt.le) k))⟩
private lemma strictAnti_starDisc {μ : Measure ℕ} {T : ℝ} (hT : 0 < T) (hμ0 : 0 < μ.real {0})
    (hμ2 : ∃ k : ℕ, 0 < μ.real {k + 2}) (hser : HasSecondDerivSeriesAt μ T) (huT : 0 ≤ pgfVal μ T
    - T * pgfDerivVal μ T) : StrictAntiOn (starDisc μ) (Icc 0 T) := by
  have hrad := le_rad_of_ser2 hT.le hser
  let u : ℝ → ℝ := fun z ↦ pgfVal μ z - z * pgfDerivVal μ z
  have hcu : ContinuousOn u (Icc 0 T) := (by
    have := hser.continuousOn_pgfVal hT.le; have := hser.continuousOn_pgfDerivVal hT.le; fun_prop)
  have hdu : ∀ z ∈ Ioo 0 T, HasDerivAt u (-z * pgfSecondDerivVal μ z) z := fun z hz ↦
    ((hasDerivAt_pgfVal hT hrad ⟨by linarith [hz.1, hT], hz.2⟩).fun_sub ((hasDerivAt_id'
    z).fun_mul (hasDerivAt_pgfDerivVal hT hrad ⟨by linarith [hz.1, hT], hz.2⟩))).congr_deriv (by
    ring)
  have hanti : AntitoneOn u (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcu ?_ ?_ <;> rw [interior_Icc]
    · exact fun z hz ↦ (hdu z hz).differentiableAt.differentiableWithinAt
    · intro z hz; rw [(hdu z hz).deriv]; have : 0 ≤ pgfSecondDerivVal μ z :=
        pgfSecondDerivVal_eq_tsum μ z ▸ tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (mul_nonneg
          measureReal_nonneg (by positivity)) (by positivity)) (pow_nonneg hz.1.le k)
      nlinarith [hz.1]
  intro y₁ hy₁ y₂ hy₂ hlt
  have hu_sq := pow_le_pow_left₀ (huT.trans (hanti hy₂ ⟨hT.le, le_rfl⟩ hy₂.2)) (hanti hy₁ hy₂
    hlt.le) 2
  obtain ⟨_, hG_le, hG₂_pos⟩ := tsum_mono_pos (fun _ ↦ measureReal_nonneg) hμ0 hy₁.1 hlt
    ((ser0_of_ser2 hy₁.1 (hser.mono hy₁.1 hy₁.2)).congr fun k ↦ by rw [coeff_pgfSeries])
    ((ser0_of_ser2 hy₂.1 (hser.mono hy₂.1 hy₂.2)).congr fun k ↦ by rw [coeff_pgfSeries])
  rw [← pgfVal_eq_tsum, ← pgfVal_eq_tsum] at hG_le; rw [← pgfVal_eq_tsum] at hG₂_pos
  obtain ⟨k₀, hk₀⟩ := hμ2
  obtain ⟨hG2₁_nn, hG2_le, hG2₂_pos⟩ := tsum_mono_pos
    (c := fun k : ℕ ↦ μ.real {k + 2} * ((k : ℝ) + 2) * ((k : ℝ) + 1))
    (fun k ↦ mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (by positivity))
    (m := k₀) (by positivity) hy₁.1 hlt
    (((hasSecondDerivSeriesAt_def μ y₁).mp (hser.mono hy₁.1 hy₁.2)).congr fun k ↦ by
      rw [coeff_pgfSecondDerivSeries])
    (((hasSecondDerivSeriesAt_def μ y₂).mp (hser.mono hy₂.1 hy₂.2)).congr fun k ↦ by
      rw [coeff_pgfSecondDerivSeries])
  rw [← pgfSecondDerivVal_eq_tsum, ← pgfSecondDerivVal_eq_tsum] at hG2_le
  rw [← pgfSecondDerivVal_eq_tsum] at hG2₁_nn hG2₂_pos
  have hprod_le := mul_le_mul (mul_le_mul_of_nonneg_left hG_le (sq_nonneg y₁)) hG2_le hG2₁_nn (by
    positivity)
  have hy_sq : y₁ ^ 2 < y₂ ^ 2 := (by nlinarith [hy₁.1]); dsimp only [u] at hu_sq
  rw [starDisc_def, starDisc_def]; nlinarith [mul_pos hG₂_pos hG2₂_pos]
private lemma hasCrit_of_zero {μ : Measure ℕ} {tc : ℝ} (htc : 0 < tc) (hμ0 : 0 < μ.real {0}) (hμ2
    : ∃ k : ℕ, 0 < μ.real {k + 2}) (hser : HasSecondDerivSeriesAt μ tc) (hutc : 0 ≤ pgfVal μ tc -
    tc * pgfDerivVal μ tc) (hdisc : starDisc μ tc = 0) : HasCriticalTime μ tc :=
  HasSubcriticalKernel.hasCriticalTime ((hasSubcriticalKernel_def μ tc).mpr ⟨htc, hμ0, hser, fun
    _ hy ↦ hdisc ▸ strictAnti_starDisc htc hμ0 hμ2 hser hutc ⟨hy.1, hy.2.le⟩ ⟨htc.le, le_rfl⟩
    hy.2⟩) hdisc
private lemma fpt0_crit_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] {T : ℝ} (hkern :
    HasSubcriticalKernel μ T) : fptBoldZero μ (critRadius μ T) = fptZeroFormula μ T := by
  rw [fptBoldZero_eq_fptZeroFormula hkern ⟨(critRadius_pos hkern).le, le_rfl⟩, kernelY_critRadius
    hkern]
private lemma fpt0_crit_sq {μ : Measure ℕ} [IsProbabilityMeasure μ] {T c : ℝ} (hk :
    HasSubcriticalKernel μ T) (hc : 0 ≤ c) (hsq : 4 * (pgfVal μ T) ^ 2 * (pgfVal μ T - T *
    pgfDerivVal μ T) / ((2 * pgfVal μ T - T * pgfDerivVal μ T) ^ 2 * μ.real {0}) = c ^ 2) :
    fptBoldZero μ (critRadius μ T) = c :=
  have hI : T ∈ Icc 0 T := ⟨hk.pos.le, le_rfl⟩
  have hG := hk.pgfVal_pos hI; have hu := hk.pgfVal_sub_mul_deriv_pos hI
  have hv := hk.two_pgfVal_sub_mul_deriv_pos hI; have hμ0 := hk.mu_zero_pos
  fpt0_crit_eq hk ▸ fptZeroFormula_def μ T ▸ (sq_eq_sq₀ (by positivity) hc).mp (by
    simp only [div_pow, mul_pow, sq_sqrt hu.le, sq_sqrt hμ0.le]; convert hsq using 2; ring)
private abbrev ThreshPair (μ : Measure ℕ) (tc : ℝ) (P Q : Prop) : Prop :=
  (tc * (tc - 1) * pgfDerivVal μ tc ≤ (tc - 2) * pgfVal μ tc ↔ P) ∧ (tc * (tc - 1) * pgfDerivVal
    μ tc = (tc - 2) * pgfVal μ tc ↔ Q)
private lemma thresh_of_quot {μ : Measure ℕ} {tc c : ℝ} (hstar : HasCriticalTime μ tc) (hq : (2 *
    pgfVal μ tc - tc * pgfDerivVal μ tc) / (pgfVal μ tc - tc * pgfDerivVal μ tc) = c) :
    ThreshPair μ tc (c ≤ tc) (tc = c) := by
  have hu := hstar.pgfVal_sub_mul_deriv_pos ⟨hstar.pos.le, le_rfl⟩; rw [← hq]
  exact ⟨by rw [div_le_iff₀ hu]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    by rw [eq_div_iff hu.ne']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
private lemma standing_of_two_pos {μ : Measure ℕ} [IsProbabilityMeasure μ] (h2 : 0 < μ.real {2})
    : μ.real {0} + μ.real {1} < 1 := by
  have h := measureReal_mono (μ := μ) (subset_univ (({0} : Set ℕ) ∪ {1} ∪ {2}))
  rw [show μ.real univ = 1 by simp [measureReal_def], measureReal_union (by simp)
    (measurableSet_singleton 2), measureReal_union (by simp) (measurableSet_singleton 1)] at h
  linarith
private lemma isProb_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {μ ν : Measure ℕ} (hμ : μ univ = 1) (hν : ν univ = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) := ⟨by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hμ, hν, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
private lemma real_mix {a b : ℝ} {ν : Measure ℕ} {m : ℕ} (hν : ν {m} ≠ ⊤) : (ENNReal.ofReal a •
    Measure.dirac 0 + ENNReal.ofReal b • ν).real {m} = (ENNReal.ofReal a).toReal * (if m = 0 then
    1 else 0) + (ENNReal.ofReal b).toReal * ν.real {m} := by
  rw [measureReal_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton m), Set.indicator_apply, mem_singleton_iff,
    Pi.one_apply]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← measureReal_def]
  split_ifs <;> try omega
  all_goals simp

/-! ### 1. Binary `0/k` Car Arrivals -/
/-- Binary `0/k` car-arrival distribution `(1 - α / k) δ_0 + (α / k) δ_k` with mean `α`. -/
noncomputable def binary0kMeasure (k : ℕ) (α : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - α / (k : ℝ)) • Measure.dirac 0 + ENNReal.ofReal (α / (k : ℝ)) •
    Measure.dirac k
/-- Definitional unfolding of `binary0kMeasure`. -/
theorem binary0kMeasure_def (k : ℕ) (α : ℝ) : binary0kMeasure k α =
    ENNReal.ofReal (1 - α / (k : ℝ)) • Measure.dirac 0 +
      ENNReal.ofReal (α / (k : ℝ)) • Measure.dirac k := by rfl
/-- For `1 ≤ k` and `α ∈ [0, k]`, `binary0kMeasure k α` is a probability measure. -/
theorem isProbabilityMeasure_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 1 ≤ k) (hα : α ∈ Icc 0 (k :
    ℝ)) : IsProbabilityMeasure (binary0kMeasure k α) :=
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 := (div_le_one hkpos).mpr hα.2
  isProb_add (by linarith) (div_nonneg hα.1 hkpos.le) (by ring) (by simp [Measure.dirac_apply' _
    MeasurableSet.univ]) (by simp [Measure.dirac_apply' _ MeasurableSet.univ])
private lemma b0k_apply (k m : ℕ) (α : ℝ) : (binary0kMeasure k α).real {m} = (ENNReal.ofReal (1 -
    α / (k : ℝ))).toReal * (if m = 0 then 1 else 0) + (ENNReal.ofReal (α / (k : ℝ))).toReal * (if
    m = k then 1 else 0) := by
  rw [binary0kMeasure_def, real_mix (measure_ne_top _ _), measureReal_def, Measure.dirac_apply' _
    (measurableSet_singleton m)]
  by_cases h : m = k <;> simp [h]
/-- Mass at `0` of `binary0kMeasure k α` for `2 ≤ k` and `α ∈ [0, k]`. -/
@[simp] theorem binary0kMeasure_real_zero {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ)) :
    (binary0kMeasure k α).real {0} = 1 - α / (k : ℝ) := by
  have h1 := (div_le_one (show (0 : ℝ) < k by exact_mod_cast (by omega : 0 < k))).mpr hα.2
  rw [b0k_apply]; simp [show (0 : ℕ) ≠ k by omega]; linarith
/-- Mass at `1` of `binary0kMeasure k α` vanishes for `2 ≤ k`. -/
@[simp] theorem binary0kMeasure_real_one {k : ℕ} (α : ℝ) (hk : 2 ≤ k) :
    (binary0kMeasure k α).real {1} = 0 := by rw [b0k_apply]; simp [show (1 : ℕ) ≠ k by omega]
/-- Mass at `k` of `binary0kMeasure k α` for `2 ≤ k` and `α ∈ [0, k]`. -/
@[simp] theorem binary0kMeasure_real_self {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ)) :
    (binary0kMeasure k α).real {k} = α / (k : ℝ) := by
  rw [b0k_apply]; simp [show k ≠ 0 by omega, div_nonneg hα.1 k.cast_nonneg]
private alias b0k_z := binary0kMeasure_real_zero
private alias b0k_s := binary0kMeasure_real_self
/-- Standing non-triviality `μ({0}) + μ({1}) < 1` for `binary0kMeasure k α` (`2 ≤ k`). -/
theorem binary0kMeasure_standing {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Ioc 0 (k : ℝ)) :
    (binary0kMeasure k α).real {0} + (binary0kMeasure k α).real {1} < 1 := by
  rw [b0k_z hk ⟨hα.1.le, hα.2⟩, binary0kMeasure_real_one α hk]
  linarith [div_pos hα.1 (show (0 : ℝ) < k by exact_mod_cast (by omega : 0 < k))]
/-- `pgfSeries (binary0kMeasure k α)` is entire (`radius = ⊤`). -/
@[simp] theorem radius_pgfSeries_binary0kMeasure (k : ℕ) (α : ℝ) :
    (pgfSeries (binary0kMeasure k α)).radius = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
  simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_radius_of_summable r.coe_nonneg
    (summable_of_ne_finset_zero (s := {0, k}) fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [coeff_pgfSeries, b0k_apply]; simp [hm.1, hm.2])
/-- Closed form `G(t) = (1 - α / k) + (α / k) t^k` for `binary0kMeasure k α`. -/
theorem pgfVal_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ)) (t : ℝ) :
    pgfVal (binary0kMeasure k α) t = (1 - α / (k : ℝ)) + α / (k : ℝ) * t ^ k := by
  rw [pgfVal_eq_tsum, tsum_eq_sum (s := ({0, k} : Finset ℕ)) fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [b0k_apply]; simp [hm.1, hm.2], Finset.sum_pair (by omega : 0 ≠ k),
    b0k_z hk hα, b0k_s hk hα, pow_zero, mul_one]
/-- Closed form `G'(t) = α t^(k - 1)` for `binary0kMeasure k α` (`2 ≤ k`). -/
theorem pgfDerivVal_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ)) (t : ℝ)
    : pgfDerivVal (binary0kMeasure k α) t = α * t ^ (k - 1) :=
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  pgfDeriv_entire (radius_pgfSeries_binary0kMeasure k α) (pgfVal_binary0kMeasure hk hα) t
    (((hasDerivAt_const t _).fun_add (((hasDerivAt_id' t).fun_pow k).const_mul (α / (k :
    ℝ)))).congr_deriv (by field_simp [hk0]; ring))
/-- Closed form `G''(t) = α (k - 1) t^(k - 2)` for `binary0kMeasure k α` (`2 ≤ k`). -/
theorem pgfSecondDerivVal_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 2 ≤ k) (hα : α ∈ Icc 0 (k : ℝ))
    (t : ℝ) : pgfSecondDerivVal (binary0kMeasure k α) t = α * ((k : ℝ) - 1) * t ^ (k - 2) :=
  pgfDeriv2_entire (radius_pgfSeries_binary0kMeasure k α) (pgfDerivVal_binary0kMeasure hk hα) t
    ((((hasDerivAt_id' t).fun_pow (k - 1)).const_mul α).congr_deriv <| by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num; ring)
private alias b0k_G := pgfVal_binary0kMeasure
private alias b0k_G1 := pgfDerivVal_binary0kMeasure
private alias b0k_G2 := pgfSecondDerivVal_binary0kMeasure
private lemma b0k2_evals {α : ℝ} (hα : α ∈ Ioo 0 2) : let tc := sqrt ((2 - α) / (3 * α))
    0 < tc ∧ tc ^ 2 = (2 - α) / (3 * α) ∧ pgfVal (binary0kMeasure 2 α) tc = 2 * (2 - α) / 3 ∧
    tc * pgfDerivVal (binary0kMeasure 2 α) tc = (2 - α) / 3 ∧
    pgfSecondDerivVal (binary0kMeasure 2 α) tc = α := by
  intro tc; have hαI : α ∈ Icc 0 (2 : ℝ) := ⟨hα.1.le, hα.2.le⟩
  have hq : 0 < (2 - α) / (3 * α) := div_pos (by linarith [hα.2]) (by linarith [hα.1])
  have htc2 : tc ^ 2 = (2 - α) / (3 * α) := sq_sqrt hq.le
  refine ⟨sqrt_pos.mpr hq, htc2, ?_, ?_, by rw [b0k_G2 le_rfl hαI]; norm_num⟩
  · rw [b0k_G le_rfl hαI]; norm_num [htc2]; field_simp [hα.1.ne']; ring
  · rw [b0k_G1 le_rfl hαI]; norm_num
    rw [show tc * (α * tc) = α * tc ^ 2 by ring, htc2]; field_simp [hα.1.ne']
/-- Critical time `t_c = √((2 - α) / (3 α))` for binary `0/2` arrivals with `α ∈ (0, 2)`. -/
theorem hasCriticalTime_binary0kMeasure_two {α : ℝ} (hα : α ∈ Ioo 0 2) : HasCriticalTime
    (binary0kMeasure 2 α) (sqrt ((2 - α) / (3 * α))) :=
  have hαI : α ∈ Icc 0 (2 : ℝ) := ⟨hα.1.le, hα.2.le⟩
  let ⟨htc, htc2, hG, htcG', hG''⟩ := b0k2_evals hα
  hasCrit_of_zero htc (by rw [b0k_z le_rfl hαI]; linarith [hα.2])
    ⟨0, by rw [b0k_s le_rfl hαI]; linarith [hα.1]⟩ (ser2_of_lt_rad htc.le (by simp))
    (by linarith [hα.2])
    (by rw [starDisc_def, hG, htcG', hG'', htc2]; field_simp [hα.1.ne']; ring)
/-- Critical radius `x_c = 3 √3 / (16 √(α (2 - α)))` for binary `0/2` arrivals (`α ∈ (0, 2)`). -/
theorem critRadius_binary0kMeasure_two {α : ℝ} (hα : α ∈ Ioo 0 2) : critRadius (binary0kMeasure 2
    α) (sqrt ((2 - α) / (3 * α))) = 3 * sqrt 3 / (16 * sqrt (α * (2 - α))) := by
  obtain ⟨_, htc2, hG, htcG', _⟩ := b0k2_evals hα; have hα0 := hα.1
  have h2α : 0 < 2 - α := (by linarith [hα.2])
  rw [critRadius_def, lagrangePsi_def, hG, htcG', show 2 * (2 * (2 - α) / 3) - (2 - α) / 3 = 2 -
    α by ring]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [div_pow, mul_pow, htc2, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_sqrt (by positivity
    : 0 ≤ α * (2 - α))]
  field_simp [hα0.ne', h2α.ne']; ring
/-- Critical zero-flux value `𝐅_0(x_c) = 4 √6 / 9` for binary `0/2` arrivals (`α ∈ (0, 2)`). -/
theorem fptBoldZero_critRadius_binary0kMeasure_two {α : ℝ} (hα : α ∈ Ioo 0 2) : fptBoldZero
    (binary0kMeasure 2 α) (critRadius (binary0kMeasure 2 α) (sqrt ((2 - α) / (3 * α)))) = 4 *
    sqrt 6 / 9 :=
  have hαI : α ∈ Icc 0 (2 : ℝ) := ⟨hα.1.le, hα.2.le⟩; let ⟨_, _, hG, htcG', _⟩ := b0k2_evals hα
  have : IsProbabilityMeasure (binary0kMeasure 2 α) := isProbabilityMeasure_binary0kMeasure (by
    omega : 1 ≤ 2) hαI
  have h2α : 0 < 2 - α := by linarith [hα.2]
  fpt0_crit_sq (hasCriticalTime_binary0kMeasure_two hα).hasSubcriticalKernel (by positivity) (by
    simp only [div_pow, mul_pow, hG, htcG', b0k_z le_rfl hαI, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num; field_simp [h2α.ne']; ring)
private lemma b0k2_thresh {α : ℝ} (hα : α ∈ Ioo 0 2) : ThreshPair (binary0kMeasure 2 α) (sqrt ((2
    - α) / (3 * α))) (α ≤ 1 / 14) (α = 1 / 14) :=
  let ⟨_, _, hG, htcG', _⟩ := b0k2_evals hα
  have hα0 := hα.1; have h2α : 0 < 2 - α := by linarith [hα.2]
  let ⟨hle, heq⟩ := thresh_of_quot (hasCriticalTime_binary0kMeasure_two hα) (c := 3)
    (by rw [hG, htcG']; field_simp [h2α.ne']; ring)
  ⟨hle.trans <| (le_sqrt (by norm_num) (by positivity)).trans <| (le_div_iff₀
      (by positivity)).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    heq.trans <| (sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).trans <| (div_eq_iff
      (by positivity)).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
/-- Phase-transition threshold inequality for binary `0/2` arrivals (`α ∈ (0, 2)`). -/
theorem threshold_binary0kMeasure_two_iff {α : ℝ} (hα : α ∈ Ioo 0 2) : sqrt ((2 - α) / (3 * α)) *
    (sqrt ((2 - α) / (3 * α)) - 1) * pgfDerivVal (binary0kMeasure 2 α) (sqrt ((2 - α) / (3 * α)))
    ≤ (sqrt ((2 - α) / (3 * α)) - 2) * pgfVal (binary0kMeasure 2 α) (sqrt ((2 - α) / (3 * α))) ↔
    α ≤ 1 / 14 := (b0k2_thresh hα).1
/-- Critical threshold equality for binary `0/2` arrivals (`α ∈ (0, 2)`). -/
theorem threshold_eq_binary0kMeasure_two_iff {α : ℝ} (hα : α ∈ Ioo 0 2) : sqrt ((2 - α) / (3 *
    α)) * (sqrt ((2 - α) / (3 * α)) - 1) * pgfDerivVal (binary0kMeasure 2 α) (sqrt ((2 - α) / (3
    * α))) = (sqrt ((2 - α) / (3 * α)) - 2) * pgfVal (binary0kMeasure 2 α) (sqrt ((2 - α) / (3 *
    α))) ↔ α = 1 / 14 := (b0k2_thresh hα).2
/-- Critical mean `α_c(Binary_{0/k})` for general binary `0/k` car arrivals (`k ≥ 2`). -/
noncomputable def binary0kCritAlpha (k : ℕ) : ℝ :=
  (k : ℝ) / (1 + (2 : ℝ) ^ (-((k : ℤ) + 2)) * (3 + sqrt (((k : ℝ) + 7) / ((k : ℝ) - 1))) ^ k *
    (((k : ℝ) - 1) * ((k : ℝ) + 4) + (k : ℝ) * sqrt (((k : ℝ) + 7) * ((k : ℝ) - 1))))
/-- Definitional unfolding of `binary0kCritAlpha`. -/
theorem binary0kCritAlpha_def (k : ℕ) : binary0kCritAlpha k =
    (k : ℝ) / (1 + (2 : ℝ) ^ (-((k : ℤ) + 2)) * (3 + sqrt (((k : ℝ) + 7) / ((k : ℝ) - 1))) ^ k *
      (((k : ℝ) - 1) * ((k : ℝ) + 4) + (k : ℝ) * sqrt (((k : ℝ) + 7) * ((k : ℝ) - 1)))) := by rfl
/-- At `k = 2`, `binary0kCritAlpha 2 = 1 / 14`. -/
@[simp] theorem binary0kCritAlpha_two : binary0kCritAlpha 2 = 1 / 14 := by
  rw [binary0kCritAlpha_def]
  have hs : sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num [hs]
/-- For `2 ≤ k`, `binary0kCritAlpha k ∈ (0, k)`. -/
theorem binary0kCritAlpha_mem_Ioo {k : ℕ} (hk : 2 ≤ k) : binary0kCritAlpha k ∈ Ioo 0 (k : ℝ)
    := by
  rw [binary0kCritAlpha_def]; have hk2 : (2 : ℝ) ≤ k := (by exact_mod_cast hk)
  have hk1 : 0 < (k : ℝ) - 1 := (by linarith); have hk4 : 0 < (k : ℝ) + 4 := (by linarith)
  have hB : 0 < (2 : ℝ) ^ (-((k : ℤ) + 2)) * (3 + sqrt (((k : ℝ) + 7) / ((k : ℝ) - 1))) ^ k *
    (((k : ℝ) - 1) * ((k : ℝ) + 4) + (k : ℝ) * sqrt (((k : ℝ) + 7) * ((k : ℝ) - 1))) := (by
    positivity)
  exact ⟨div_pos (by linarith) (by linarith), div_lt_self (by linarith) (by linarith)⟩
/-- Critical time `t_c = Y(x_c)` for binary `0/k` arrivals (`k ≥ 3`, `α ∈ (0, k)`). -/
noncomputable def binary0kCritTime (k : ℕ) (α : ℝ) : ℝ :=
  (((k : ℝ) - α) * (-4 + (k : ℝ) * (3 + (k : ℝ) - sqrt (((k : ℝ) - 1) * ((k : ℝ) + 7)))) / (2 * α
    * ((k : ℝ) - 2) * ((k : ℝ) - 1))) ^ (1 / (k : ℝ))
/-- Definitional unfolding of `binary0kCritTime`. -/
theorem binary0kCritTime_def (k : ℕ) (α : ℝ) : binary0kCritTime k α =
    (((k : ℝ) - α) * (-4 + (k : ℝ) * (3 + (k : ℝ) - sqrt (((k : ℝ) - 1) * ((k : ℝ) + 7)))) /
      (2 * α * ((k : ℝ) - 2) * ((k : ℝ) - 1))) ^ (1 / (k : ℝ)) := by rfl
private noncomputable def b0kS0 (k : ℕ) : ℝ :=
  (-4 + (k : ℝ) * (3 + (k : ℝ) - sqrt (((k : ℝ) - 1) * ((k : ℝ) + 7)))) / (2 * ((k : ℝ) - 2) *
    ((k : ℝ) - 1))
private lemma b0kS0_props {k : ℕ} (hk : 3 ≤ k) :
    let K := (k : ℝ); let s₀ := b0kS0 k; let R := sqrt ((K - 1) * (K + 7))
    0 < s₀ ∧ s₀ * ((K - 1) * (K + 4) + K * R) = 4 ∧
    (K - 1) * (K - 2) * s₀ ^ 2 - (K - 1) * (K + 4) * s₀ + 2 = 0 ∧
    1 + s₀ = K * (3 * K - R - 3) / (2 * (K - 2) * (K - 1)) ∧
    1 - (K - 1) * s₀ = K * (R - K - 1) / (2 * (K - 2)) ∧
    2 - (K - 2) * s₀ = K * (R - K + 1) / (2 * (K - 1)) ∧ 0 < 1 - (K - 1) * s₀ ∧
    0 < 3 * K - R - 3 ∧ 0 < 5 - K + R ∧
    (2 - (K - 2) * s₀) / (1 - (K - 1) * s₀) = (3 + sqrt ((K + 7) / (K - 1))) / 2 := by
  have hK3' : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); intro K s₀ R
  have hK1 : 0 < K - 1 := (by linarith); have hK2 : 0 < K - 2 := (by linarith)
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  have hR2 : R ^ 2 = (K - 1) * (K + 7) := sq_sqrt (by positivity)
  have hs0_def : s₀ = (-4 + K * (3 + K - R)) / (2 * (K - 2) * (K - 1)) := rfl
  have hlin : 2 * (K - 2) * (K - 1) * s₀ = -4 + K * (3 + K - R) := (by
    rw [hs0_def]; field_simp [hK2.ne', hK1.ne'])
  have hmul : s₀ * ((K - 1) * (K + 4) + K * R) = 4 := (by
    rw [hs0_def]; field_simp [hK2.ne', hK1.ne']; linear_combination -K ^ 2 * hR2)
  have hs0 : 0 < s₀ := (by have : 0 < (K - 1) * (K + 4) + K * R := (by positivity); nlinarith)
  have hus : 1 - (K - 1) * s₀ = K * (R - K - 1) / (2 * (K - 2)) := (by
    rw [hs0_def]; field_simp [hK2.ne', hK1.ne']; ring)
  have hvs : 2 - (K - 2) * s₀ = K * (R - K + 1) / (2 * (K - 1)) := (by
    rw [hs0_def]; field_simp [hK2.ne', hK1.ne']; ring)
  have hRK1 : K + 1 < R := (by nlinarith)
  refine ⟨hs0, hmul, by linear_combination (1 / 2 : ℝ) * s₀ * hlin - (1 / 2 : ℝ) * hmul,
    by rw [hs0_def]; field_simp [hK2.ne', hK1.ne']; ring, hus, hvs,
    hus ▸ div_pos (mul_pos (by linarith) (by linarith)) (by positivity), by nlinarith,
    by linarith, ?_⟩
  rw [show (K + 7) / (K - 1) = (R / (K - 1)) ^ 2 by rw [div_pow, hR2]; field_simp [hK1.ne'],
    sqrt_sq (by positivity), hvs, hus]
  field_simp [hK1.ne', hK2.ne', (by linarith : K ≠ 0), (by linarith : R - K - 1 ≠ 0)]
  linear_combination -hR2
private lemma b0k_evals {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k : ℝ)) :
    let tc := binary0kCritTime k α; let s₀ := b0kS0 k
    0 < tc ∧ tc ^ k = ((k : ℝ) - α) / α * s₀ ∧
    pgfVal (binary0kMeasure k α) tc = (1 - α / (k : ℝ)) * (1 + s₀) ∧
    tc * pgfDerivVal (binary0kMeasure k α) tc = (k : ℝ) * (1 - α / (k : ℝ)) * s₀ ∧
    tc ^ 2 * pgfSecondDerivVal (binary0kMeasure k α) tc =
      (k : ℝ) * ((k : ℝ) - 1) * (1 - α / (k : ℝ)) * s₀ := by
  have hK : (0 : ℝ) < (k : ℝ) := (by exact_mod_cast (by omega : 0 < k)); intro tc s₀
  have hk2 : 2 ≤ k := (by omega); have hαI : α ∈ Icc 0 (k : ℝ) := ⟨hα.1.le, hα.2.le⟩
  obtain ⟨hs0_pos, _, _, _, _, _, _, _, _, _⟩ := b0kS0_props hk; set K := (k : ℝ)
  have hKα : 0 < K - α := (by linarith [hα.2])
  have hbase_eq : tc = ((K - α) / α * s₀) ^ (1 / K) := (by
    dsimp [tc, s₀, b0kS0]; rw [binary0kCritTime_def]; congr 1
    rw [div_mul_div_comm]; congr 1; ring)
  have hbase_pos : 0 < (K - α) / α * s₀ := (by have := hα.1; positivity)
  have htc_pos : 0 < tc := hbase_eq ▸ rpow_pos_of_pos hbase_pos _
  have htc_pow : tc ^ k = (K - α) / α * s₀ := (by
    rw [hbase_eq, ← rpow_natCast, ← rpow_mul hbase_pos.le, one_div_mul_cancel hK.ne', rpow_one])
  refine ⟨htc_pos, htc_pow, by rw [b0k_G hk2 hαI, htc_pow]; field_simp [hK.ne', hα.1.ne']; ring,
    ?_, ?_⟩
  · rw [b0k_G1 hk2 hαI, show tc * (α * tc ^ (k - 1)) = α * (tc ^ (k - 1) * tc) by ring,
      ← pow_succ, Nat.sub_add_cancel (by omega), htc_pow]; field_simp [hK.ne', hα.1.ne']
  · rw [b0k_G2 hk2 hαI, show tc ^ 2 * (α * (K - 1) * tc ^ (k - 2)) =
      α * (K - 1) * (tc ^ (k - 2) * tc ^ 2) by ring, ← pow_add, Nat.sub_add_cancel (by omega),
      htc_pow]; field_simp [hK.ne', hα.1.ne']
/-- Critical time `HasCriticalTime (binary0kMeasure k α) (binary0kCritTime k α)` (`3 ≤ k`). -/
theorem hasCriticalTime_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k : ℝ)) :
    HasCriticalTime (binary0kMeasure k α) (binary0kCritTime k α) :=
  have hk2 : 2 ≤ k := by omega
  have hαI : α ∈ Icc 0 (k : ℝ) := ⟨hα.1.le, hα.2.le⟩
  have hK0' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let ⟨_, _, hs0_quad, _, _, _, hu_pos, _, _, _⟩ := b0kS0_props hk
  let ⟨htc_pos, _, hG, htcG', htcG''⟩ := b0k_evals hk hα
  have hμ0 : 0 < 1 - α / (k : ℝ) := sub_pos.mpr ((div_lt_one hK0').mpr hα.2)
  hasCrit_of_zero htc_pos (by rw [b0k_z hk2 hαI]; exact hμ0)
    ⟨k - 2, by rw [Nat.sub_add_cancel hk2, b0k_s hk2 hαI]; have := hα.1; positivity⟩
    (ser2_of_lt_rad htc_pos.le (by simp)) (by
      rw [hG, htcG', show (1 - α / (k : ℝ)) * (1 + b0kS0 k) -
        (k : ℝ) * (1 - α / (k : ℝ)) * b0kS0 k =
        (1 - α / (k : ℝ)) * (1 - ((k : ℝ) - 1) * b0kS0 k) by ring]; positivity) (by
      rw [starDisc_def, hG, htcG', show (binary0kCritTime k α) ^ 2 * ((1 - α / (k : ℝ)) *
          (1 + b0kS0 k)) * pgfSecondDerivVal (binary0kMeasure k α) (binary0kCritTime k α) =
        ((1 - α / (k : ℝ)) * (1 + b0kS0 k)) * ((binary0kCritTime k α) ^ 2 *
          pgfSecondDerivVal (binary0kMeasure k α) (binary0kCritTime k α)) by ring, htcG'']
      linear_combination (1 - α / (k : ℝ)) ^ 2 * hs0_quad)
/-- Parameter-independent critical zero-flux value `𝐅_0(x_c)` for binary `0/k` (`3 ≤ k`). -/
theorem fptBoldZero_critRadius_binary0kMeasure {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k :
    ℝ)) : fptBoldZero (binary0kMeasure k α) (critRadius (binary0kMeasure k α) (binary0kCritTime k
    α)) = sqrt 2 * (3 * (k : ℝ) - sqrt (((k : ℝ) - 1) * ((k : ℝ) + 7)) - 3) / (((k : ℝ) - 2) *
    ((k : ℝ) - 1) * sqrt ((5 - (k : ℝ) + sqrt (((k : ℝ) - 1) * ((k : ℝ) + 7))) / (((k : ℝ) - 1) *
    (k : ℝ)))) := by
  have hk2 : 2 ≤ k := (by omega); have hαI : α ∈ Icc 0 (k : ℝ) := ⟨hα.1.le, hα.2.le⟩
  have hK3' : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk)
  have : IsProbabilityMeasure (binary0kMeasure k α) := isProbabilityMeasure_binary0kMeasure (by
    omega : 1 ≤ k) hαI
  obtain ⟨hs0_pos, _, _, h1s, hus, hvs, hu_pos, h3KR, h5KR, _⟩ := b0kS0_props hk
  obtain ⟨_, _, hG, htcG', _⟩ := b0k_evals hk hα; set K := (k : ℝ); set s₀ := b0kS0 k
  set R := sqrt ((K - 1) * (K + 7)); have hK0 : 0 < K := (by linarith)
  have hK1 : 0 < K - 1 := (by linarith); have hK2 : 0 < K - 2 := (by linarith)
  have hR2 : R ^ 2 = (K - 1) * (K + 7) := sq_sqrt (by positivity)
  have hv_pos : 0 < 2 - (K - 2) * s₀ := (by linarith [hu_pos, hs0_pos])
  have hRKp : R - K + 1 ≠ 0 := fun h ↦ (by rw [h, mul_zero, zero_div] at hvs; linarith)
  refine fpt0_crit_sq (hasCriticalTime_binary0kMeasure hk hα).hasSubcriticalKernel (by
    positivity) ?_
  simp only [div_pow, mul_pow]; rw [hG, htcG', b0k_z hk2 hαI]; set m₀ := 1 - α / K
  have hm₀ : 0 < m₀ := sub_pos.mpr ((div_lt_one hK0).mpr hα.2)
  rw [show m₀ * (1 + s₀) - K * m₀ * s₀ = m₀ * (1 - (K - 1) * s₀) by ring, show 2 * (m₀ * (1 +
    s₀)) - K * m₀ * s₀ = m₀ * (2 - (K - 2) * s₀) by ring, sq_sqrt (by norm_num), sq_sqrt (by
    positivity : 0 ≤ (5 - K + R) / ((K - 1) * K)), h1s, hus, hvs]
  field_simp [hm₀.ne', hK0.ne', hK1.ne', hK2.ne', h5KR.ne', hRKp]
  linear_combination 4 * (3 * K - R - 3) ^ 2 * hR2
private lemma b0k_thresh {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k : ℝ)) : ThreshPair
    (binary0kMeasure k α) (binary0kCritTime k α) (α ≤ binary0kCritAlpha k) (α = binary0kCritAlpha
    k) := by
  have hK3' : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk)
  obtain ⟨hs0_pos, hs0_mul, _, _, _, _, _, _, _, hratio⟩ := b0kS0_props hk
  obtain ⟨htc_pos, htc_pow, hG, htcG', _⟩ := b0k_evals hk hα; set K := (k : ℝ); set s₀ := b0kS0 k
  have hK0 : 0 < K := (by linarith); have hK1 : 0 < K - 1 := (by linarith)
  have hμ0 : 0 < 1 - α / K := sub_pos.mpr ((div_lt_one hK0).mpr hα.2)
  set c := (3 + sqrt ((K + 7) / (K - 1))) / 2; have hc_pos : 0 < c := (by positivity)
  obtain ⟨hle, heq⟩ := thresh_of_quot (hasCriticalTime_binary0kMeasure hk hα) (c := c) <| by
    rw [hG, htcG', show 2 * ((1 - α / K) * (1 + s₀)) - K * (1 - α / K) * s₀ =
        (1 - α / K) * (2 - (K - 2) * s₀) by ring,
      show (1 - α / K) * (1 + s₀) - K * (1 - α / K) * s₀ =
        (1 - α / K) * (1 - (K - 1) * s₀) by ring, mul_div_mul_left _ _ hμ0.ne', hratio]
  have hαc : binary0kCritAlpha k = K / (1 + c ^ k / s₀) := (by
    rw [binary0kCritAlpha_def, show -((k : ℤ) + 2) = -((k : ℤ) + (2 : ℤ)) by ring, zpow_neg,
      zpow_add₀ two_ne_zero, zpow_natCast]; norm_num
    change K / (1 + _ * _ * ((K - 1) * (K + 4) + K * sqrt ((K + 7) * (K - 1)))) = _
    rw [show sqrt ((K + 7) * (K - 1)) = sqrt ((K - 1) * (K + 7)) by ring_nf]
    dsimp [c]; congr 2; rw [div_pow, eq_div_iff hs0_pos.ne']; field_simp
    linear_combination (3 + sqrt ((K + 7) / (K - 1))) ^ k * hs0_mul)
  have hk_ne : k ≠ 0 := (by omega); have hd_pos : 0 < 1 + c ^ k / s₀ := (by positivity)
  exact ⟨hle.trans <| by
      rw [← pow_le_pow_iff_left₀ hc_pos.le htc_pos.le hk_ne, htc_pow, ← div_le_iff₀ hs0_pos,
        le_div_iff₀ hα.1, hαc, le_div_iff₀ hd_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    heq.trans <| by
      rw [← pow_left_inj₀ htc_pos.le hc_pos.le hk_ne, htc_pow, eq_comm, ← div_eq_iff hs0_pos.ne',
        eq_div_iff hα.1.ne', hαc, eq_div_iff hd_pos.ne']
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
/-- Phase-transition threshold inequality for binary `0/k` arrivals (`3 ≤ k`, `α ∈ (0, k)`). -/
theorem threshold_binary0kMeasure_iff {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k : ℝ)) :
    binary0kCritTime k α * (binary0kCritTime k α - 1) * pgfDerivVal (binary0kMeasure k α)
    (binary0kCritTime k α) ≤ (binary0kCritTime k α - 2) * pgfVal (binary0kMeasure k α)
    (binary0kCritTime k α) ↔ α ≤ binary0kCritAlpha k := (b0k_thresh hk hα).1
/-- Critical threshold equality for binary `0/k` arrivals (`3 ≤ k`, `α ∈ (0, k)`). -/
theorem threshold_eq_binary0kMeasure_iff {k : ℕ} {α : ℝ} (hk : 3 ≤ k) (hα : α ∈ Ioo 0 (k : ℝ)) :
    binary0kCritTime k α * (binary0kCritTime k α - 1) * pgfDerivVal (binary0kMeasure k α)
    (binary0kCritTime k α) = (binary0kCritTime k α - 2) * pgfVal (binary0kMeasure k α)
    (binary0kCritTime k α) ↔ α = binary0kCritAlpha k := (b0k_thresh hk hα).2

/-! ### 2. Poisson Car Arrivals -/
/-- Standing non-triviality condition `Po(r).real {0} + Po(r).real {1} < 1` for `0 < r`. -/
theorem poissonMeasure_standing {r : ℝ≥0} (hr : 0 < r) : (poissonMeasure r).real {0} +
    (poissonMeasure r).real {1} < 1 :=
  standing_of_two_pos (poissonMeasure_real_singleton_pos 2 hr)
/-- `pgfSeries (poissonMeasure r)` is entire (`radius = ⊤`). -/
@[simp] theorem radius_pgfSeries_poissonMeasure (r : ℝ≥0) :
    (pgfSeries (poissonMeasure r)).radius = ⊤ := ENNReal.eq_top_of_forall_nnreal_le fun s ↦ by
  simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_radius_of_summable s.coe_nonneg
    ((TauCeti.Probability.hasSum_pow_poissonMeasure r (s : ℝ)).summable.congr fun k ↦ by
      rw [coeff_pgfSeries, poissonMeasure_real_singleton])
/-- Closed form `G(t) = exp(r (t - 1))` for `poissonMeasure r`. -/
@[simp] theorem pgfVal_poissonMeasure (r : ℝ≥0) (t : ℝ) : pgfVal (poissonMeasure r) t = exp ((r :
    ℝ) * (t - 1)) := by
  rw [pgfVal_eq_tsum, ((TauCeti.Probability.hasSum_pow_poissonMeasure r t).congr_fun fun k ↦ by
    rw [poissonMeasure_real_singleton]).tsum_eq, mul_comm]
/-- Closed form `G'(t) = r exp(r (t - 1))` for `poissonMeasure r`. -/
@[simp] theorem pgfDerivVal_poissonMeasure (r : ℝ≥0) (t : ℝ) : pgfDerivVal (poissonMeasure r) t =
    (r : ℝ) * exp ((r : ℝ) * (t - 1)) :=
  pgfDeriv_entire (radius_pgfSeries_poissonMeasure r) (pgfVal_poissonMeasure r) t
    ((((hasDerivAt_id' t).sub_const 1).const_mul (r : ℝ)).exp.congr_deriv (by ring))
/-- Closed form `G''(t) = r^2 exp(r (t - 1))` for `poissonMeasure r`. -/
@[simp] theorem pgfSecondDerivVal_poissonMeasure (r : ℝ≥0) (t : ℝ) : pgfSecondDerivVal
    (poissonMeasure r) t = (r : ℝ) ^ 2 * exp ((r : ℝ) * (t - 1)) :=
  pgfDeriv2_entire (radius_pgfSeries_poissonMeasure r) (pgfDerivVal_poissonMeasure r) t
    (((((hasDerivAt_id' t).sub_const 1).const_mul (r : ℝ)).exp.const_mul (r : ℝ)).congr_deriv (by
    ring))
private lemma pois_evals {r : ℝ≥0} (hr : 0 < r) :
    let tc := (2 - sqrt 2) / (r : ℝ); let E := exp ((r : ℝ) * (tc - 1))
    0 < (r : ℝ) ∧ 0 < tc ∧ 1 < sqrt 2 ∧ sqrt 2 ^ 2 = 2 ∧ 0 < E ∧
    pgfVal (poissonMeasure r) tc = E ∧ tc * pgfDerivVal (poissonMeasure r) tc = (2 - sqrt 2) * E ∧
    tc ^ 2 * E * pgfSecondDerivVal (poissonMeasure r) tc = (2 - sqrt 2) ^ 2 * E ^ 2 := by
  intro tc E; have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hs2_lt : sqrt 2 < 2 := (by rw [sqrt_lt' (by norm_num)]; norm_num)
  have hs2_gt : 1 < sqrt 2 := (by rw [lt_sqrt (by norm_num)]; norm_num)
  refine ⟨hr', div_pos (by linarith) hr', hs2_gt, sq_sqrt (by norm_num), exp_pos _,
    pgfVal_poissonMeasure r tc, ?_, ?_⟩
  · rw [pgfDerivVal_poissonMeasure]; dsimp [tc, E]; field_simp [hr'.ne']
  · rw [pgfSecondDerivVal_poissonMeasure]; dsimp [tc, E]; field_simp [hr'.ne']
/-- Critical time `t_c = (2 - √2) / r` for Poisson arrivals with mean `r > 0`. -/
theorem hasCriticalTime_poissonMeasure {r : ℝ≥0} (hr : 0 < r) : HasCriticalTime (poissonMeasure
    r) ((2 - sqrt 2) / (r : ℝ)) :=
  let ⟨_, htc, hs2_gt, hs2_sq, hE, hG, htcG', hG''⟩ := pois_evals hr
  hasCrit_of_zero htc (poissonMeasure_real_singleton_pos 0 hr)
    ⟨0, poissonMeasure_real_singleton_pos 2 hr⟩ (ser2_of_lt_rad htc.le (by simp))
    (by rw [hG, htcG']; nlinarith)
    (by rw [starDisc_def, hG, htcG', hG'']; linear_combination _ ^ 2 * hs2_sq)
/-- Critical radius `x_c = (√2 - 1) exp(r - 2 + √2) / (2 r)` for `poissonMeasure r` (`r > 0`). -/
theorem critRadius_poissonMeasure {r : ℝ≥0} (hr : 0 < r) : critRadius (poissonMeasure r) ((2 -
    sqrt 2) / (r : ℝ)) = (sqrt 2 - 1) * exp ((r : ℝ) - 2 + sqrt 2) / (2 * (r : ℝ)) := by
  obtain ⟨hr', _, _, hs2_sq, _, _, _, _⟩ := pois_evals hr
  rw [critRadius_def, lagrangePsi_def, pgfVal_poissonMeasure, pgfDerivVal_poissonMeasure, show (r
    : ℝ) * ((2 - sqrt 2) / (r : ℝ) - 1) = -((r : ℝ) - 2 + sqrt 2) by field_simp [hr'.ne']; ring,
    exp_neg]
  field_simp [hr'.ne', (exp_pos ((r : ℝ) - 2 + sqrt 2)).ne']; linear_combination -2 * hs2_sq
/-- Critical zero-flux value `𝐅_0(x_c) = √(2 (√2 - 1)) exp(1 - 1 / √2)` for Poisson (`r > 0`). -/
theorem fptBoldZero_critRadius_poissonMeasure {r : ℝ≥0} (hr : 0 < r) : fptBoldZero
    (poissonMeasure r) (critRadius (poissonMeasure r) ((2 - sqrt 2) / (r : ℝ))) = sqrt (2 * (sqrt
    2 - 1)) * exp (1 - 1 / sqrt 2) :=
  let ⟨hr', _, hs2_gt, hs2_sq, hE, hG, htcG', _⟩ := pois_evals hr
  have hs2_pos : 0 < sqrt 2 := by positivity
  fpt0_crit_sq (hasCriticalTime_poissonMeasure hr).hasSubcriticalKernel (by positivity) (by
    set F := exp (1 - 1 / sqrt 2); set E := exp ((r : ℝ) * ((2 - sqrt 2) / (r : ℝ) - 1))
    rw [hG, htcG', TauCeti.Probability.poissonMeasure_real_singleton_zero, mul_pow,
      show 2 * E - (2 - sqrt 2) * E = sqrt 2 * E by ring, mul_pow, hs2_sq,
      sq_sqrt (by nlinarith : 0 ≤ 2 * (sqrt 2 - 1))]
    have hexp_eq : E = F ^ 2 * exp (-(r : ℝ)) := (by
      dsimp [E, F]; rw [sq, ← exp_add, ← exp_add]; congr 1
      field_simp [hr'.ne', hs2_pos.ne']; linear_combination -hs2_sq)
    field_simp [hE.ne', (exp_pos (-(r : ℝ))).ne']; rw [hexp_eq]; ring)
private lemma pois_thresh {r : ℝ≥0} (hr : 0 < r) : ThreshPair (poissonMeasure r) ((2 - sqrt 2) /
    (r : ℝ)) ((r : ℝ) ≤ 3 - 2 * sqrt 2) ((r : ℝ) = 3 - 2 * sqrt 2) :=
  let ⟨hr', _, hs2_gt, hs2_sq, hE, hG, htcG', _⟩ := pois_evals hr
  have hprod : (2 + sqrt 2) * (3 - 2 * sqrt 2) = 2 - sqrt 2 := by linear_combination -2 * hs2_sq
  let ⟨hle, heq⟩ := thresh_of_quot (hasCriticalTime_poissonMeasure hr) (c := 2 + sqrt 2) (by
    set E := exp ((r : ℝ) * ((2 - sqrt 2) / (r : ℝ) - 1))
    rw [hG, htcG', div_eq_iff (show 0 < E - (2 - sqrt 2) * E by nlinarith).ne']
    linear_combination -E * hs2_sq)
  ⟨hle.trans <| (le_div_iff₀ hr').trans ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    heq.trans <| (div_eq_iff hr'.ne').trans ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩
/-- Phase-transition threshold inequality for `poissonMeasure r` (`r > 0`). -/
theorem threshold_poissonMeasure_iff {r : ℝ≥0} (hr : 0 < r) : (2 - sqrt 2) / (r : ℝ) * ((2 - sqrt
    2) / (r : ℝ) - 1) * pgfDerivVal (poissonMeasure r) ((2 - sqrt 2) / (r : ℝ)) ≤ ((2 - sqrt 2) /
    (r : ℝ) - 2) * pgfVal (poissonMeasure r) ((2 - sqrt 2) / (r : ℝ)) ↔ (r : ℝ) ≤ 3 - 2 * sqrt 2
    := (pois_thresh hr).1
/-- Critical threshold equality for `poissonMeasure r` (`r > 0`). -/
theorem threshold_eq_poissonMeasure_iff {r : ℝ≥0} (hr : 0 < r) : (2 - sqrt 2) / (r : ℝ) * ((2 -
    sqrt 2) / (r : ℝ) - 1) * pgfDerivVal (poissonMeasure r) ((2 - sqrt 2) / (r : ℝ)) = ((2 - sqrt
    2) / (r : ℝ) - 2) * pgfVal (poissonMeasure r) ((2 - sqrt 2) / (r : ℝ)) ↔ (r : ℝ) = 3 - 2 *
    sqrt 2 := (pois_thresh hr).2

/-! ### 3. Geometric Car Arrivals -/
/-- Success-probability parameter `q = 1 / (1 + α) ∈ [0, 1]` for geometric law of mean `α`. -/
noncomputable def geometricMeanParam (α : ℝ) : unitInterval :=
  if h : 0 ≤ α then ⟨1 / (1 + α), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by
    positivity)⟩⟩
  else 1
/-- Definitional unfolding of `geometricMeanParam`. -/
theorem geometricMeanParam_def (α : ℝ) : geometricMeanParam α =
    if h : 0 ≤ α then
      ⟨1 / (1 + α), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
    else 1 := by rfl
/-- Coercion of `geometricMeanParam α` to `ℝ` for `0 ≤ α`. -/
@[simp] theorem coe_geometricMeanParam_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    (geometricMeanParam α : ℝ) = 1 / (1 + α) := by simp [geometricMeanParam_def, hα]
/-- Standing non-triviality `μ({0}) + μ({1}) < 1` for `geometricMeasure q` (`0 < q < 1`). -/
theorem geometricMeasure_standing {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (geometricMeasure q).real {0} + (geometricMeasure q).real {1} < 1 :=
  standing_of_two_pos (geometricMeasure_real_singleton_pos (fun h ↦ by simp [h] at hq0)
    (fun h ↦ by simp [h] at hq1) 2)
/-- Radius `(pgfSeries (geometricMeasure q)).radius` equals `1 / (1 - q)` (`0 < q < 1`). -/
theorem radius_pgfSeries_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) <
    1) : (pgfSeries (geometricMeasure q)).radius = ENNReal.ofReal (1 / (1 - (q : ℝ))) := by
  have hq_ne : q ≠ 0 := fun h ↦ (by simp [h] at hq0)
  set p := 1 - (q : ℝ); have hp : 0 < p := sub_pos.mpr hq1; refine le_antisymm ?_ ?_
  · by_contra! hgt; obtain ⟨R, hRgt, hRr⟩ := exists_gt_le_rad (by positivity : 0 ≤ 1 / p) hgt
    have hconst : Summable fun _ : ℕ ↦ (q : ℝ) := ((onOpenDisc_le hRr).summable_coeff_mul_pow
      (t := 1 / p) (by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hRgt)).congr
      fun k ↦ by
        rw [coeff_pgfSeries, geometricMeasure_real_singleton hq_ne]
        change p ^ k * (q : ℝ) * (1 / p) ^ k = (q : ℝ)
        rw [mul_comm (p ^ k), mul_assoc, ← mul_pow]; field_simp [hp.ne']; ring
    exact hq0.ne' (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds).symm
  · refine le_rad_of_Ioo fun r hr ↦ ?_; have hpr : p * r < 1 := (lt_div_iff₀' hp).mp hr.2
    exact ((summable_geometric_of_lt_one (mul_nonneg hp.le hr.1.le) hpr).mul_left (q : ℝ)).congr
      fun k ↦ by
        rw [geometricMeasure_real_singleton hq_ne]
        change (q : ℝ) * (p * r) ^ k = p ^ k * (q : ℝ) * r ^ k; rw [mul_pow]; ring
private lemma geom_ball {q : unitInterval} (hq1 : (q : ℝ) < 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 / (1 - (q : ℝ))) (1 / (1 - (q : ℝ)))) :
    t ∈ Ioo (-(1 / (1 - (q : ℝ)))) (1 / (1 - (q : ℝ))) ∧
    |(1 - (q : ℝ)) * t| < 1 ∧ 1 - (1 - (q : ℝ)) * t ≠ 0 :=
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have ht1 : -(1 / (1 - (q : ℝ))) < t := by rw [← neg_div]; exact ht.1
  have habs : |(1 - (q : ℝ)) * t| < 1 := by
    rw [abs_mul, abs_of_pos hp]; exact (lt_div_iff₀' hp).mp (abs_lt.mpr ⟨ht1, ht.2⟩)
  ⟨⟨ht1, ht.2⟩, habs, by linarith [(abs_lt.mp habs).2]⟩
/-- Closed form `G(t) = q / (1 - (1 - q) t)` for `geometricMeasure q` on `(-1/(1-q), 1/(1-q))`. -/
theorem pgfVal_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {t :
    ℝ} (ht : t ∈ Ioo (-1 / (1 - (q : ℝ))) (1 / (1 - (q : ℝ)))) : pgfVal (geometricMeasure q) t =
    (q : ℝ) / (1 - (1 - (q : ℝ)) * t) := by
  have hq_ne : q ≠ 0 := fun h ↦ (by simp [h] at hq0)
  obtain ⟨_, habs, _⟩ := geom_ball hq1 ht
  rw [pgfVal_eq_pgf_of_integrable _ ((TauCeti.Probability.integrable_pow_geometricMeasure_iff
    hq_ne t).mpr habs), TauCeti.Probability.pgf_geometricMeasure hq_ne habs]
/-- Closed form `G'(t) = q (1 - q) / (1 - (1 - q) t)^2` for `geometricMeasure q`. -/
theorem pgfDerivVal_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 / (1 - (q : ℝ))) (1 / (1 - (q : ℝ)))) : pgfDerivVal
    (geometricMeasure q) t = (q : ℝ) * (1 - (q : ℝ)) / (1 - (1 - (q : ℝ)) * t) ^ 2 :=
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; let ⟨ht', _, hden⟩ := geom_ball hq1 ht
  pgfDeriv_Ioo (by positivity) (radius_pgfSeries_geometricMeasure hq0 hq1).ge ht' (fun _ hz ↦
    pgfVal_geometricMeasure hq0 hq1 ⟨by rw [neg_div]; exact hz.1, hz.2⟩) (((hasDerivAt_const t (q
    : ℝ)).fun_div ((hasDerivAt_const t 1).fun_sub ((hasDerivAt_id' t).const_mul (1 - (q : ℝ))))
    hden).congr_deriv (by ring))
/-- Closed form `G''(t) = 2 q (1 - q)^2 / (1 - (1 - q) t)^3` for `geometricMeasure q`. -/
theorem pgfSecondDerivVal_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ)
    < 1) {t : ℝ} (ht : t ∈ Ioo (-1 / (1 - (q : ℝ))) (1 / (1 - (q : ℝ)))) : pgfSecondDerivVal
    (geometricMeasure q) t = 2 * (q : ℝ) * (1 - (q : ℝ)) ^ 2 / (1 - (1 - (q : ℝ)) * t) ^ 3 :=
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; let ⟨ht', _, hden⟩ := geom_ball hq1 ht
  pgfDeriv2_Ioo (by positivity) (radius_pgfSeries_geometricMeasure hq0 hq1).ge ht' (fun _ hz ↦
    pgfDerivVal_geometricMeasure hq0 hq1 ⟨by rw [neg_div]; exact hz.1, hz.2⟩) (((hasDerivAt_const
    t ((q : ℝ) * (1 - (q : ℝ)))).fun_div (((hasDerivAt_const t 1).fun_sub ((hasDerivAt_id'
    t).const_mul (1 - (q : ℝ)))).fun_pow 2) (pow_ne_zero 2 hden)).congr_deriv (by
    field_simp [hden]; ring))
private alias geom_G := pgfVal_geometricMeasure
private alias geom_G1 := pgfDerivVal_geometricMeasure
private alias geom_G2 := pgfSecondDerivVal_geometricMeasure
private lemma geom_evals {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let tc := 1 / (3 * (1 - (q : ℝ)))
    0 < tc ∧ tc < 1 / (1 - (q : ℝ)) ∧ pgfVal (geometricMeasure q) tc = 3 * (q : ℝ) / 2 ∧
    tc * pgfDerivVal (geometricMeasure q) tc = 3 * (q : ℝ) / 4 ∧
    tc ^ 2 * pgfSecondDerivVal (geometricMeasure q) tc = 3 * (q : ℝ) / 4 := by
  intro tc; have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; have htc : 0 < tc := (by positivity)
  have htc_lt : tc < 1 / (1 - (q : ℝ)) := (by
    dsimp [tc]; rw [div_lt_div_iff₀ (by positivity) hp]; linarith)
  have htcI : tc ∈ Ioo (-1 / (1 - (q : ℝ))) (1 / (1 - (q : ℝ))) :=
    ⟨by rw [neg_div]; linarith [show 0 < 1 / (1 - (q : ℝ)) by positivity], htc_lt⟩
  have hptc : (1 - (q : ℝ)) * tc = 1 / 3 := (by dsimp [tc]; field_simp [hp.ne'])
  refine ⟨htc, htc_lt, by rw [geom_G hq0 hq1 htcI, hptc]; ring, ?_, ?_⟩
  · rw [geom_G1 hq0 hq1 htcI, hptc]; dsimp [tc]; field_simp [hp.ne']; ring
  · rw [geom_G2 hq0 hq1 htcI, hptc]; dsimp [tc]; field_simp [hp.ne']; ring
/-- Critical time `t_c = 1 / (3 (1 - q))` for `geometricMeasure q` (`0 < q < 1`). -/
theorem hasCriticalTime_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) <
    1) : HasCriticalTime (geometricMeasure q) (1 / (3 * (1 - (q : ℝ)))) :=
  have hq0' : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hq1' : q ≠ 1 := fun h ↦ by simp [h] at hq1
  let ⟨htc, htc_lt, hG, htcG', htcG''⟩ := geom_evals hq0 hq1
  hasCrit_of_zero htc (geometricMeasure_real_singleton_pos hq0' hq1' 0) ⟨0,
    geometricMeasure_real_singleton_pos hq0' hq1' 2⟩ (ser2_of_lt_rad htc.le <|
    radius_pgfSeries_geometricMeasure hq0 hq1 ▸ (ENNReal.ofReal_lt_ofReal_iff (lt_trans htc
    htc_lt)).mpr htc_lt) (by linarith) (by rw [starDisc_def, hG, htcG', show (1 / (3 * (1 - (q :
    ℝ)))) ^ 2 * (3 * (q : ℝ) / 2) * pgfSecondDerivVal (geometricMeasure q) (1 / (3 * (1 - (q :
    ℝ)))) = (3 * (q : ℝ) / 2) * ((1 / (3 * (1 - (q : ℝ)))) ^ 2 * pgfSecondDerivVal
    (geometricMeasure q) (1 / (3 * (1 - (q : ℝ))))) by ring, htcG'']; ring)
/-- Critical radius `x_c = 1 / (12 q (1 - q))` for `geometricMeasure q` (`0 < q < 1`). -/
theorem critRadius_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    critRadius (geometricMeasure q) (1 / (3 * (1 - (q : ℝ)))) = 1 / (12 * (q : ℝ) * (1 - (q :
    ℝ))) := by
  obtain ⟨_, _, hG, htcG', _⟩ := geom_evals hq0 hq1; have hp := (sub_pos.mpr hq1).ne'
  rw [critRadius_def, lagrangePsi_def, hG, htcG']; field_simp [hq0.ne', hp]; ring
/-- Critical zero-flux value `𝐅_0(x_c) = 2 / √3` for `geometricMeasure q` (`0 < q < 1`). -/
theorem fptBoldZero_critRadius_geometricMeasure {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q
    : ℝ) < 1) : fptBoldZero (geometricMeasure q) (critRadius (geometricMeasure q) (1 / (3 * (1 -
    (q : ℝ))))) = 2 / sqrt 3 :=
  have hq0' : q ≠ 0 := fun h ↦ by simp [h] at hq0
  let ⟨_, _, hG, htcG', _⟩ := geom_evals hq0 hq1
  fpt0_crit_sq (hasCriticalTime_geometricMeasure hq0 hq1).hasSubcriticalKernel (by positivity)
    (by simp only [div_pow, hG, htcG', geometricMeasure_real_singleton hq0' 0, sq_sqrt (by
    norm_num : (0 : ℝ) ≤ 3)]; norm_num; field_simp [hq0.ne']; ring)
private lemma geom_thresh {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : ThreshPair
    (geometricMeasure q) (1 / (3 * (1 - (q : ℝ)))) (1 - (q : ℝ) ≤ 1 / 9) (1 - (q : ℝ) = 1 / 9) :=
  let ⟨_, _, hG, htcG', _⟩ := geom_evals hq0 hq1; have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  let ⟨hle, heq⟩ := thresh_of_quot (hasCriticalTime_geometricMeasure hq0 hq1) (c := 3) (by
    rw [hG, htcG']; field_simp [hq0.ne']; ring)
  ⟨hle.trans <| (le_div_iff₀ (by positivity)).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    heq.trans <| (div_eq_iff (by positivity)).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
/-- Phase-transition threshold inequality for `geometricMeasure q` (`0 < q < 1`). -/
theorem threshold_geometricMeasure_iff {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    : 1 / (3 * (1 - (q : ℝ))) * (1 / (3 * (1 - (q : ℝ))) - 1) * pgfDerivVal (geometricMeasure q)
    (1 / (3 * (1 - (q : ℝ)))) ≤ (1 / (3 * (1 - (q : ℝ))) - 2) * pgfVal (geometricMeasure q) (1 /
    (3 * (1 - (q : ℝ)))) ↔ 1 - (q : ℝ) ≤ 1 / 9 := (geom_thresh hq0 hq1).1
/-- Critical threshold equality for `geometricMeasure q` (`0 < q < 1`). -/
theorem threshold_eq_geometricMeasure_iff {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) <
    1) : 1 / (3 * (1 - (q : ℝ))) * (1 / (3 * (1 - (q : ℝ))) - 1) * pgfDerivVal (geometricMeasure
    q) (1 / (3 * (1 - (q : ℝ)))) = (1 / (3 * (1 - (q : ℝ))) - 2) * pgfVal (geometricMeasure q) (1
    / (3 * (1 - (q : ℝ)))) ↔ 1 - (q : ℝ) = 1 / 9 := (geom_thresh hq0 hq1).2
private lemma geomMean_bounds {α : ℝ} (hα : 0 < α) : 0 < (geometricMeanParam α : ℝ) ∧
    (geometricMeanParam α : ℝ) < 1 ∧ 1 / (3 * (1 - (geometricMeanParam α : ℝ))) = (1 + α) / (3 *
    α) ∧ 1 - (geometricMeanParam α : ℝ) = α / (1 + α) := by
  rw [coe_geometricMeanParam_of_nonneg hα.le]
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_, ?_⟩ <;>
    (field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]; ring)
/-- Critical time `t_c = (1 + α) / (3 α)` for mean-`α` geometric arrivals (`0 < α`). -/
theorem hasCriticalTime_geometricMeanParam {α : ℝ} (hα : 0 < α) : HasCriticalTime
    (geometricMeasure (geometricMeanParam α)) ((1 + α) / (3 * α)) :=
  let ⟨hq0, hq1, htc, _⟩ := geomMean_bounds hα; htc ▸ hasCriticalTime_geometricMeasure hq0 hq1
/-- Critical radius `x_c = (1 + α)^2 / (12 α)` for mean-`α` geometric arrivals (`0 < α`). -/
theorem critRadius_geometricMeanParam {α : ℝ} (hα : 0 < α) : critRadius (geometricMeasure
    (geometricMeanParam α)) ((1 + α) / (3 * α)) = (1 + α) ^ 2 / (12 * α) := by
  obtain ⟨hq0, hq1, htc, hp⟩ := geomMean_bounds hα
  rw [← htc, critRadius_geometricMeasure hq0 hq1, hp, coe_geometricMeanParam_of_nonneg hα.le]
  field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]
/-- Critical zero-flux value `𝐅_0(x_c) = 2 / √3` for mean-`α` geometric arrivals (`0 < α`). -/
theorem fptBoldZero_critRadius_geometricMeanParam {α : ℝ} (hα : 0 < α) : fptBoldZero
    (geometricMeasure (geometricMeanParam α)) (critRadius (geometricMeasure (geometricMeanParam
    α)) ((1 + α) / (3 * α))) = 2 / sqrt 3 :=
  let ⟨hq0, hq1, htc, _⟩ := geomMean_bounds hα
  htc ▸ fptBoldZero_critRadius_geometricMeasure hq0 hq1
/-- Phase-transition threshold inequality for mean-`α` geometric arrivals (`0 < α`). -/
theorem threshold_geometricMeanParam_iff {α : ℝ} (hα : 0 < α) : (1 + α) / (3 * α) * ((1 + α) / (3
    * α) - 1) * pgfDerivVal (geometricMeasure (geometricMeanParam α)) ((1 + α) / (3 * α)) ≤ ((1 +
    α) / (3 * α) - 2) * pgfVal (geometricMeasure (geometricMeanParam α)) ((1 + α) / (3 * α)) ↔ α
    ≤ 1 / 8 := by
  obtain ⟨hq0, hq1, htc, hp⟩ := geomMean_bounds hα
  rw [← htc, threshold_geometricMeasure_iff hq0 hq1, hp, div_le_iff₀ (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Critical threshold equality for mean-`α` geometric arrivals (`0 < α`). -/
theorem threshold_eq_geometricMeanParam_iff {α : ℝ} (hα : 0 < α) : (1 + α) / (3 * α) * ((1 + α) /
    (3 * α) - 1) * pgfDerivVal (geometricMeasure (geometricMeanParam α)) ((1 + α) / (3 * α)) =
    ((1 + α) / (3 * α) - 2) * pgfVal (geometricMeasure (geometricMeanParam α)) ((1 + α) / (3 *
    α)) ↔ α = 1 / 8 := by
  obtain ⟨hq0, hq1, htc, hp⟩ := geomMean_bounds hα
  rw [← htc, threshold_eq_geometricMeasure_iff hq0 hq1, hp, div_eq_iff (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 4. Non-Generic Critical Law and Dense Subcritical Law Without `(⋆)` -/
/-- Taylor coefficients of `G(t) = 1 + (1 + t^2) / 26 - (1 / 13) ((3 - t) / 2)^(7 / 3)`. -/
noncomputable def nonGenericCoeff (k : ℕ) : ℝ :=
  (if k = 0 then 27 / 26 else if k = 2 then 1 / 26 else 0) - (1 / 13 : ℝ) * (3 / 2 : ℝ) ^ (7 / 3
    : ℝ) * Ring.choose (7 / 3 : ℝ) k * (-1 / 3 : ℝ) ^ k
/-- Definitional unfolding of `nonGenericCoeff`. -/
theorem nonGenericCoeff_def (k : ℕ) : nonGenericCoeff k =
    (if k = 0 then 27 / 26 else if k = 2 then 1 / 26 else 0) -
      (1 / 13 : ℝ) * (3 / 2 : ℝ) ^ (7 / 3 : ℝ) * Ring.choose (7 / 3 : ℝ) k *
        (-1 / 3 : ℝ) ^ k := by rfl
private lemma ng_rpow_lt : (3 / 2 : ℝ) ^ (7 / 3 : ℝ) < 81 / 28 :=
  (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp <| by
    rw [← rpow_natCast ((3 / 2 : ℝ) ^ (7 / 3 : ℝ)) 3, ← rpow_mul (by norm_num)]; norm_num
private lemma choose_73_2 : Ring.choose (7 / 3 : ℝ) 2 = 14 / 9 := by
  have h := Ring.choose_smul_choose (7 / 3 : ℝ) (by decide : 1 ≤ 2)
  rw [show Nat.choose 2 1 = 2 by decide, show 2 - 1 = 1 from rfl, Ring.choose_one_right,
    nsmul_eq_mul] at h
  norm_num at h; linarith
private lemma neg_choose_73_pos :
    ∀ m : ℕ, 0 < -Ring.choose (7 / 3 : ℝ) (m + 3) * (-1 / 3 : ℝ) ^ (m + 3)
  | 0 => by
    have h := Ring.choose_smul_choose (7 / 3 : ℝ) (by decide : 2 ≤ 3)
    rw [show Nat.choose 3 2 = 3 by decide, show 3 - 2 = 1 from rfl, choose_73_2,
      Ring.choose_one_right, nsmul_eq_mul] at h
    norm_num at h
    rw [show 0 + 3 = 3 from rfl, show Ring.choose (7 / 3 : ℝ) 3 = 14 / 81 by linarith]
    norm_num
  | m + 1 => by
    have ih := neg_choose_73_pos m
    have hrec := Ring.choose_smul_choose (7 / 3 : ℝ) (Nat.le_succ (m + 3))
    rw [Nat.choose_succ_self_right, show (m + 3).succ - (m + 3) = 1 by omega,
      Ring.choose_one_right, nsmul_eq_mul] at hrec
    have hm4 : (0 : ℝ) < (m + 4 : ℕ) := (by positivity)
    rw [show m + 1 + 3 = m + 4 by omega, show Ring.choose (7 / 3 : ℝ) (m + 4) =
      Ring.choose (7 / 3 : ℝ) (m + 3) * (7 / 3 - ((m + 3 : ℕ) : ℝ)) / (m + 4 : ℕ) by
        rw [eq_div_iff hm4.ne', mul_comm]; exact hrec, pow_succ,
      show -(Ring.choose (7 / 3 : ℝ) (m + 3) * (7 / 3 - ((m + 3 : ℕ) : ℝ)) / (m + 4 : ℕ)) *
        ((-1 / 3 : ℝ) ^ (m + 3) * (-1 / 3)) =
        (-Ring.choose (7 / 3 : ℝ) (m + 3) * (-1 / 3 : ℝ) ^ (m + 3)) *
          ((3 * (m : ℝ) + 2) / (9 * ((m : ℝ) + 4))) by
        push_cast; field_simp [show (m : ℝ) + 4 ≠ 0 by positivity]; ring]
    positivity
/-- Every coefficient `nonGenericCoeff k` is strictly positive. -/
theorem nonGenericCoeff_pos (k : ℕ) : 0 < nonGenericCoeff k := by
  have hrp : 0 < (3 / 2 : ℝ) ^ (7 / 3 : ℝ) := (by positivity); have hrlt := ng_rpow_lt
  rcases k with _ | _ | _ | m
  · rw [nonGenericCoeff_def, Ring.choose_zero_right]; norm_num; linarith
  · rw [nonGenericCoeff_def, Ring.choose_one_right]; norm_num; nlinarith
  · rw [nonGenericCoeff_def, choose_73_2]; norm_num; nlinarith
  · rw [nonGenericCoeff_def]; simp only [show m + 3 ≠ 0 by omega, show m + 3 ≠ 2 by omega,
      ↓reduceIte, zero_sub]; have hpos := neg_choose_73_pos m
    rw [show -(1 / 13 * (3 / 2 : ℝ) ^ (7 / 3 : ℝ) * Ring.choose (7 / 3 : ℝ) (m + 3) *
      (-1 / 3 : ℝ) ^ (m + 3)) = 1 / 13 * (3 / 2 : ℝ) ^ (7 / 3 : ℝ) *
      (-Ring.choose (7 / 3 : ℝ) (m + 3) * (-1 / 3 : ℝ) ^ (m + 3)) by ring]
    positivity
/-- Power-series summation of `nonGenericCoeff` on `(-3, 3)`. -/
theorem hasSum_nonGenericCoeff {t : ℝ} (ht : |t| < 3) :
    HasSum (fun k : ℕ ↦ nonGenericCoeff k * t ^ k)
      (1 + (1 + t ^ 2) / 26 - (1 / 13 : ℝ) * ((3 - t) / 2) ^ (7 / 3 : ℝ)) := by
  have hx : -t / 3 ∈ Metric.eball (0 : ℝ) 1 := (by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith))
  have hbin := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := (7 / 3 : ℝ))).hasSum hx
  rw [zero_add] at hbin
  have hbin' : HasSum (fun k : ℕ ↦ Ring.choose (7 / 3 : ℝ) k * (-1 / 3 : ℝ) ^ k * t ^ k)
      ((1 + -t / 3) ^ (7 / 3 : ℝ)) := hbin.congr_fun fun k ↦ by
    rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      show -t / 3 = (-1 / 3 : ℝ) * t by ring, mul_pow]; ring
  have hfin : HasSum
      (fun k : ℕ ↦ (if k = 0 then (27 / 26 : ℝ) else if k = 2 then 1 / 26 else 0) * t ^ k)
      (1 + (1 + t ^ 2) / 26) := (by
    have h := (hasSum_ite_eq (0 : ℕ) ((27 / 26 : ℝ) * t ^ 0)).add
      (hasSum_ite_eq (2 : ℕ) ((1 / 26 : ℝ) * t ^ 2))
    rw [show (27 / 26 : ℝ) * t ^ 0 + (1 / 26 : ℝ) * t ^ 2 = 1 + (1 + t ^ 2) / 26 by ring] at h
    exact h.congr_fun fun k ↦ by
      by_cases hk0 : k = 0 <;> by_cases hk2 : k = 2 <;> simp [hk0, hk2])
  have hsub := hfin.sub (hbin'.mul_left ((1 / 13 : ℝ) * (3 / 2 : ℝ) ^ (7 / 3 : ℝ)))
  rw [mul_assoc, show (3 / 2 : ℝ) ^ (7 / 3 : ℝ) * (1 + -t / 3) ^ (7 / 3 : ℝ) =
    ((3 - t) / 2) ^ (7 / 3 : ℝ) by
      rw [← mul_rpow (by norm_num) (by linarith [(abs_lt.mp ht).2])]; congr 1; ring] at hsub
  exact hsub.congr_fun fun k ↦ by rw [nonGenericCoeff_def]; ring
/-- Non-generic critical arrival law with PGF `1 + (1 + t^2)/26 - (1/13) ((3 - t)/2)^(7/3)`. -/
noncomputable def nonGenericMeasure : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (nonGenericCoeff k) • Measure.dirac k
/-- Definitional unfolding of `nonGenericMeasure`. -/
theorem nonGenericMeasure_def : nonGenericMeasure =
    Measure.sum fun k ↦ ENNReal.ofReal (nonGenericCoeff k) • Measure.dirac k := by rfl
/-- Singleton evaluation of `nonGenericMeasure`. -/
@[simp] theorem nonGenericMeasure_real_singleton (k : ℕ) : nonGenericMeasure.real {k} =
    nonGenericCoeff k := by
  rw [measureReal_def, nonGenericMeasure_def, Measure.sum_apply _ (measurableSet_singleton k),
    tsum_eq_single k fun m hm ↦ by simp [hm]]
  simp [ENNReal.toReal_ofReal (nonGenericCoeff_pos k).le]
/-- `nonGenericMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureNonGenericMeasure : IsProbabilityMeasure nonGenericMeasure := ⟨by
  have h1 := hasSum_nonGenericCoeff (t := 1) (by norm_num); norm_num at h1
  rw [nonGenericMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (nonGenericCoeff_pos k).le) h1.summable,
    h1.tsum_eq, ENNReal.ofReal_one]⟩
/-- Standing non-triviality condition `μ({0}) + μ({1}) < 1` for `nonGenericMeasure`. -/
theorem nonGenericMeasure_standing : nonGenericMeasure.real {0} + nonGenericMeasure.real {1} < 1
    :=
  standing_of_two_pos (by simp [nonGenericCoeff_pos 2])
private lemma three_le_rad_ng : (3 : ℝ≥0∞) ≤ (pgfSeries nonGenericMeasure).radius := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  exact le_rad_of_Ioo fun r hr ↦
    (hasSum_nonGenericCoeff (by rw [abs_of_pos hr.1]; exact hr.2)).summable.congr fun k ↦ by simp
private lemma ng_evals_Ioo {t : ℝ} (ht : t ∈ Ioo (-3 : ℝ) 3) : pgfVal nonGenericMeasure t = 1 +
    (1 + t ^ 2) / 26 - (1 / 13 : ℝ) * ((3 - t) / 2) ^ (7 / 3 : ℝ) ∧ pgfDerivVal nonGenericMeasure
    t = t / 13 + (7 / 78 : ℝ) * ((3 - t) / 2) ^ (4 / 3 : ℝ) ∧ pgfSecondDerivVal nonGenericMeasure
    t = 1 / 13 - (7 / 117 : ℝ) * ((3 - t) / 2) ^ (1 / 3 : ℝ) :=
  have hrad : ENNReal.ofReal 3 ≤ (pgfSeries nonGenericMeasure).radius :=
    by simpa using three_le_rad_ng
  have hlin : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ (3 - w) / 2) (-1 / 2) z := fun z ↦
    (((hasDerivAt_const z 3).fun_sub (hasDerivAt_id' z)).div_const 2).congr_deriv (by ring)
  have hG : ∀ z ∈ Ioo (-3 : ℝ) 3, pgfVal nonGenericMeasure z =
      1 + (1 + z ^ 2) / 26 - (1 / 13 : ℝ) * ((3 - z) / 2) ^ (7 / 3 : ℝ) := fun z hz ↦ by
    rw [pgfVal_eq_tsum]; exact ((hasSum_nonGenericCoeff (abs_lt.mpr hz)).congr_fun fun k ↦ by
      simp).tsum_eq
  have hG' : ∀ z ∈ Ioo (-3 : ℝ) 3, pgfDerivVal nonGenericMeasure z = z / 13 + (7 / 78 : ℝ) * ((3
    - z) / 2) ^ (4 / 3 : ℝ) := fun z hz ↦ pgfDeriv_Ioo (by norm_num) hrad hz hG
    ((((hasDerivAt_const z 1).fun_add (((hasDerivAt_const z 1).fun_add ((hasDerivAt_id'
    z).fun_pow 2)).div_const 26)).fun_sub (((hlin z).rpow_const (Or.inl (by linarith
    [hz.2]))).const_mul (1 / 13 : ℝ))).congr_deriv (by norm_num; ring))
  ⟨hG t ht, hG' t ht, pgfDeriv2_Ioo (by norm_num) hrad ht hG' ((((hasDerivAt_id' t).div_const
    13).fun_add (((hlin t).rpow_const (Or.inl (by linarith [ht.2]))).const_mul (7 / 78 :
    ℝ))).congr_deriv (by norm_num; ring))⟩
/-- `G''(3)` converges for `nonGenericMeasure`. -/
theorem hasSecondDerivSeriesAt_nonGenericMeasure_three : HasSecondDerivSeriesAt nonGenericMeasure
    3 := by
  rw [hasSecondDerivSeriesAt_def]
  refine summable_of_sum_range_le (c := 1 / 13) (fun k ↦ mul_nonneg (PowerSeries.coeff_nonneg _
    k) (by positivity)) fun N ↦ ?_
  have hcont : Continuous fun z : ℝ ↦ ∑ k ∈ Finset.range N, PowerSeries.coeff k
    (pgfSecondDerivSeries nonGenericMeasure) * z ^ k := (by fun_prop)
  refine le_of_tendsto ((hcont.tendsto 3).mono_left (nhdsWithin_le_nhds (s := Iio (3 : ℝ)))) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 3)] with z hz
  have hrad : ENNReal.ofReal 3 ≤ (pgfSeries nonGenericMeasure).radius := (by
    simpa using three_le_rad_ng)
  have hz_ser := ser2_of_lt_rad hz.1.le (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    hz.2).trans_le hrad)
  refine (show ∑ k ∈ Finset.range N, PowerSeries.coeff k (pgfSecondDerivSeries nonGenericMeasure)
    * z ^ k ≤ pgfSecondDerivVal nonGenericMeasure z from ?_).trans ?_
  · simp only [pgfSecondDerivVal_def, PowerSeries.evalAt_def, smul_eq_mul]
    exact ((hasSecondDerivSeriesAt_def _ _).mp hz_ser).sum_le_tsum _
      fun k _ ↦ mul_nonneg (PowerSeries.coeff_nonneg _ k) (pow_nonneg hz.1.le k)
  · rw [(ng_evals_Ioo ⟨by linarith [hz.1], hz.2⟩).2.2]
    linarith [rpow_nonneg (by linarith [hz.2] : 0 ≤ (3 - z) / 2) (1 / 3 : ℝ)]
private alias ng_ser3 := hasSecondDerivSeriesAt_nonGenericMeasure_three
private lemma eq_Icc_of_Ioo {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 3)) (hg : Continuous g)
    (heq : ∀ z ∈ Ioo (-3 : ℝ) 3, f z = g z) {t : ℝ} (ht : t ∈ Icc 0 3) : f t = g t := by
  rcases ht.2.eq_or_lt with rfl | hlt; swap; · exact heq t ⟨by linarith [ht.1], hlt⟩
  refine tendsto_nhds_unique ((hf 3 ⟨by norm_num, le_rfl⟩).tendsto.mono_left <|
    nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 3)] with z hz
        using ⟨hz.1.le, hz.2.le⟩)
    (((hg.tendsto 3).mono_left (nhdsWithin_le_nhds (s := Iio (3 : ℝ)))).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 3)] with z hz
  exact (heq z ⟨by linarith [hz.1], hz.2⟩).symm
private lemma cont_sub_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun z : ℝ ↦ ((3 - z) / 2) ^ p :=
  Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp
/-- Closed form of `pgfVal nonGenericMeasure` on `[0, 3]`. -/
theorem pgfVal_nonGenericMeasure {t : ℝ} (ht : t ∈ Icc 0 3) : pgfVal nonGenericMeasure t = 1 + (1
    + t ^ 2) / 26 - (1 / 13 : ℝ) * ((3 - t) / 2) ^ (7 / 3 : ℝ) :=
  eq_Icc_of_Ioo (ng_ser3.continuousOn_pgfVal (by norm_num))
    (by have := cont_sub_rpow (p := 7 / 3) (by norm_num); fun_prop)
    (fun _ hz ↦ (ng_evals_Ioo hz).1) ht
/-- Closed form of `pgfDerivVal nonGenericMeasure` on `[0, 3]`. -/
theorem pgfDerivVal_nonGenericMeasure {t : ℝ} (ht : t ∈ Icc 0 3) : pgfDerivVal nonGenericMeasure
    t = t / 13 + (7 / 78 : ℝ) * ((3 - t) / 2) ^ (4 / 3 : ℝ) :=
  eq_Icc_of_Ioo (ng_ser3.continuousOn_pgfDerivVal (by norm_num))
    (by have := cont_sub_rpow (p := 4 / 3) (by norm_num); fun_prop)
    (fun _ hz ↦ (ng_evals_Ioo hz).2.1) ht
/-- Closed form of `pgfSecondDerivVal nonGenericMeasure` on `[0, 3]`. -/
theorem pgfSecondDerivVal_nonGenericMeasure {t : ℝ} (ht : t ∈ Icc 0 3) : pgfSecondDerivVal
    nonGenericMeasure t = 1 / 13 - (7 / 117 : ℝ) * ((3 - t) / 2) ^ (1 / 3 : ℝ) :=
  eq_Icc_of_Ioo ng_ser3.continuousOn_pgfSecondDerivVal
    (by have := cont_sub_rpow (p := 1 / 3) (by norm_num); fun_prop)
    (fun _ hz ↦ (ng_evals_Ioo hz).2.2) ht
private alias ng_G := pgfVal_nonGenericMeasure
private alias ng_G1 := pgfDerivVal_nonGenericMeasure
private alias ng_G2 := pgfSecondDerivVal_nonGenericMeasure
/-- Exact radius of convergence `(pgfSeries nonGenericMeasure).radius = 3`. -/
@[simp] theorem radius_pgfSeries_nonGenericMeasure : (pgfSeries nonGenericMeasure).radius = 3
    := by
  refine le_antisymm ?_ three_le_rad_ng
  by_contra! hgt
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num] at hgt
  obtain ⟨R, hRgt, hRr⟩ := exists_gt_le_rad (by norm_num : (0 : ℝ) ≤ 3) hgt
  have hd := (analyticOnNhd_pgfSecondDerivVal (by linarith) hRr 3 ⟨by linarith,
    hRgt⟩).differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := (tendsto_natCast_atTop_atTop (R :=
    ℝ)).atTop_add tendsto_const_nhds
  let hseq : ℕ → ℝ := fun n ↦ -2 * ((n : ℝ) + 1)⁻¹ ^ 3
  have ht0 : Tendsto hseq atTop (𝓝[≠] 0) := (by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ne_of_lt
      (by dsimp [hseq]; linarith [pow_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹) 3])⟩
    have h0 := (((tendsto_inv_atTop_zero.comp htop).pow 3).const_mul (-2 : ℝ))
    simp only [mul_zero, zero_pow (by decide : 3 ≠ 0)] at h0; exact h0.congr fun _ ↦ rfl)
  have hlim := hd.comp ht0
  rw [Function.comp_def, show (fun n : ℕ ↦ (hseq n)⁻¹ • (pgfSecondDerivVal nonGenericMeasure (3 +
      hseq n) - pgfSecondDerivVal nonGenericMeasure 3)) =
    fun n : ℕ ↦ (7 / 234 : ℝ) * ((n : ℝ) + 1) ^ 2 by
      ext n; have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hp3 : ((n : ℝ) + 1)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ hinv.le (inv_le_one_of_one_le₀ hn1)
      rw [ng_G2 ⟨by dsimp [hseq]; linarith, by dsimp [hseq]; linarith [pow_pos hinv 3]⟩,
        ng_G2 ⟨by norm_num, le_rfl⟩]
      simp only [sub_self, zero_div, zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), mul_zero,
        sub_zero, smul_eq_mul, show (3 - (3 + hseq n)) / 2 = ((n : ℝ) + 1)⁻¹ ^ 3 by
          dsimp [hseq]; ring,
        ← rpow_natCast (((n : ℝ) + 1)⁻¹) 3, ← rpow_mul hinv.le]
      norm_num; dsimp [hseq]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring] at hlim
  exact not_tendsto_atTop_of_tendsto_nhds hlim <| Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp htop)
/-- `nonGenericMeasure` satisfies `(⋆)` with critical time `t_c = 3`. -/
theorem hasCriticalTime_nonGenericMeasure : HasCriticalTime nonGenericMeasure 3 :=
  have hI : (3 : ℝ) ∈ Icc 0 3 := ⟨by norm_num, le_rfl⟩
  have hG3 : pgfVal nonGenericMeasure 3 = 18 / 13 := by rw [ng_G hI]; norm_num
  have hG'3 : pgfDerivVal nonGenericMeasure 3 = 3 / 13 := by rw [ng_G1 hI]; norm_num
  have hG''3 : pgfSecondDerivVal nonGenericMeasure 3 = 1 / 13 := by rw [ng_G2 hI]; norm_num
  hasCrit_of_zero (by norm_num) (by simp [nonGenericCoeff_pos 0])
    ⟨0, by simp [nonGenericCoeff_pos 2]⟩ ng_ser3 (by linarith)
    (by rw [starDisc_def, hG3, hG'3, hG''3]; norm_num)
/-- `nonGenericMeasure` satisfies the critical threshold equality at `t_c = 3`. -/
theorem threshold_eq_nonGenericMeasure : (3 - 2) * pgfVal nonGenericMeasure 3 = 3 * (3 - 1) *
    pgfDerivVal nonGenericMeasure 3 := by
  have hI : (3 : ℝ) ∈ Icc 0 3 := ⟨by norm_num, le_rfl⟩; rw [ng_G hI, ng_G1 hI]; norm_num
/-- Dense subcritical arrival law `(9 / 10) δ_0 + (1 / 10) nonGenericMeasure` failing `(⋆)`. -/
noncomputable def denseSubcritMeasure : Measure ℕ :=
  ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 10 : ℝ) • nonGenericMeasure
/-- Definitional unfolding of `denseSubcritMeasure`. -/
theorem denseSubcritMeasure_def : denseSubcritMeasure =
    ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 10 : ℝ) • nonGenericMeasure := by rfl
/-- Singleton evaluation of `denseSubcritMeasure`. -/
@[simp] theorem denseSubcritMeasure_real_singleton (k : ℕ) : denseSubcritMeasure.real {k} = (if k
    = 0 then 9 / 10 else 0) + (1 / 10 : ℝ) * nonGenericCoeff k := by
  rw [denseSubcritMeasure_def, real_mix (measure_ne_top _ _), ENNReal.toReal_ofReal (by
    norm_num), ENNReal.toReal_ofReal (by norm_num), nonGenericMeasure_real_singleton]
  split_ifs <;> simp
/-- `denseSubcritMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureDenseSubcritMeasure : IsProbabilityMeasure denseSubcritMeasure
    :=
  isProb_add (by norm_num) (by norm_num) (by norm_num) (by simp [Measure.dirac_apply' _
    MeasurableSet.univ]) measure_univ
/-- Standing non-triviality condition `μ({0}) + μ({1}) < 1` for `denseSubcritMeasure`. -/
theorem denseSubcritMeasure_standing : denseSubcritMeasure.real {0} + denseSubcritMeasure.real
    {1} < 1 :=
  standing_of_two_pos (by simp; linarith [nonGenericCoeff_pos 2])
private lemma dense_ser_iff {t : ℝ} : HasSecondDerivSeriesAt denseSubcritMeasure t ↔
    HasSecondDerivSeriesAt nonGenericMeasure t := by
  simp only [hasSecondDerivSeriesAt_def, coeff_pgfSecondDerivSeries,
    denseSubcritMeasure_real_singleton, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    ↓reduceIte, zero_add, nonGenericMeasure_real_singleton]
  rw [show (fun k : ℕ ↦ 1 / 10 * nonGenericCoeff (k + 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k)
    = fun k : ℕ ↦ (1 / 10 : ℝ) * (nonGenericCoeff (k + 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^
    k) by ext k; ring]
  exact ⟨fun h ↦ (h.mul_left 10).congr fun k ↦ by ring, fun h ↦ h.mul_left (1 / 10)⟩
/-- Exact radius of convergence `(pgfSeries denseSubcritMeasure).radius = 3`. -/
@[simp] theorem radius_pgfSeries_denseSubcritMeasure : (pgfSeries denseSubcritMeasure).radius = 3
    := by
  have hle3 : (3 : ℝ≥0∞) ≤ (pgfSeries denseSubcritMeasure).radius :=
    (by simpa using le_rad_of_ser2 (by norm_num) (dense_ser_iff.mpr ng_ser3))
  refine le_antisymm ?_ hle3
  by_contra! hgt
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num] at hgt
  obtain ⟨R, hRgt, hRr⟩ := exists_gt_le_rad (by norm_num : (0 : ℝ) ≤ 3) hgt; let t := (3 + R) / 2
  have htr : ENNReal.ofReal t < (pgfSeries denseSubcritMeasure).radius :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp [t]; linarith)).trans_le hRr
  have hle := le_rad_of_ser2 (by dsimp [t]; linarith) (dense_ser_iff.mp (ser2_of_lt_rad (by
    dsimp [t]; linarith) htr))
  rw [radius_pgfSeries_nonGenericMeasure, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  dsimp [t] at hle; linarith
private lemma dense_evals_3 : pgfVal denseSubcritMeasure 3 = 27 / 26 ∧ pgfDerivVal
    denseSubcritMeasure 3 = 3 / 130 ∧ pgfSecondDerivVal denseSubcritMeasure 3 = 1 / 130 := by
  have hs0 : Summable fun k : ℕ ↦ nonGenericCoeff k * (3 : ℝ) ^ k :=
    (ser0_of_ser2 (by norm_num) ng_ser3).congr fun k ↦ by
      rw [coeff_pgfSeries, nonGenericMeasure_real_singleton]
  have hI : (3 : ℝ) ∈ Icc 0 3 := ⟨by norm_num, le_rfl⟩; have hG3 := ng_G hI
  have hG'3 := ng_G1 hI; have hG''3 := ng_G2 hI; norm_num at hG3 hG'3 hG''3; refine ⟨?_, ?_, ?_⟩
  · rw [pgfVal_eq_tsum] at hG3 ⊢; simp only [nonGenericMeasure_real_singleton] at hG3
    rw [(((hasSum_ite_eq (0 : ℕ) (9 / 10 : ℝ)).add (hs0.hasSum.mul_left (1 / 10 : ℝ))).congr_fun
      fun k ↦ by
        rw [denseSubcritMeasure_real_singleton]; by_cases hk : k = 0 <;> simp [hk]; ring).tsum_eq,
      hG3]; norm_num
  · rw [pgfDerivVal_eq_tsum, show (fun k : ℕ ↦
        denseSubcritMeasure.real {k + 1} * ((k : ℝ) + 1) * (3 : ℝ) ^ k) =
      fun k : ℕ ↦ (1 / 10 : ℝ) *
        (nonGenericMeasure.real {k + 1} * ((k : ℝ) + 1) * (3 : ℝ) ^ k) by
        ext k; simp [denseSubcritMeasure_real_singleton]; ring,
      tsum_mul_left, ← pgfDerivVal_eq_tsum, hG'3]; norm_num
  · rw [pgfSecondDerivVal_eq_tsum, show (fun k : ℕ ↦
        denseSubcritMeasure.real {k + 2} * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (3 : ℝ) ^ k) =
      fun k : ℕ ↦ (1 / 10 : ℝ) * (nonGenericMeasure.real {k + 2} * ((k : ℝ) + 2) *
        ((k : ℝ) + 1) * (3 : ℝ) ^ k) by
        ext k; simp [denseSubcritMeasure_real_singleton]; ring,
      tsum_mul_left, ← pgfSecondDerivVal_eq_tsum, hG''3]; norm_num
private lemma starDisc_dense_pos : ∀ y ∈ Icc (0 : ℝ) 3, 0 < starDisc denseSubcritMeasure y :=
  let ⟨hG3, hG'3, hG''3⟩ := dense_evals_3
  have hanti := strictAnti_starDisc (μ := denseSubcritMeasure) (T := 3) (by norm_num)
    (by simp; linarith [nonGenericCoeff_pos 0]) ⟨0, by simp; linarith [nonGenericCoeff_pos 2]⟩
    (dense_ser_iff.mpr ng_ser3) (by linarith)
  have hS3 : 0 < starDisc denseSubcritMeasure 3 :=
    (by rw [starDisc_def, hG3, hG'3, hG''3]; norm_num)
  fun y hy ↦ hS3.trans_le (hanti.antitoneOn hy ⟨by norm_num, le_rfl⟩ hy.2)
/-- `denseSubcritMeasure` has subcritical kernel on `[0, 3]`. -/
theorem hasSubcriticalKernel_denseSubcritMeasure : HasSubcriticalKernel denseSubcritMeasure 3 :=
  (hasSubcriticalKernel_def _ _).mpr ⟨by norm_num, by simp; linarith [nonGenericCoeff_pos 0],
    dense_ser_iff.mpr ng_ser3, fun y hy ↦ starDisc_dense_pos y ⟨hy.1, hy.2.le⟩⟩
private alias ds_kern := hasSubcriticalKernel_denseSubcritMeasure
/-- `denseSubcritMeasure` fails the critical-time condition `(⋆)`: no `t_c` exists. -/
theorem not_exists_hasCriticalTime_denseSubcritMeasure : ¬∃ tc : ℝ, HasCriticalTime
    denseSubcritMeasure tc := by
  rintro ⟨tc, htc⟩; rcases le_or_gt tc 3 with hle | hgt
  · exact (starDisc_dense_pos tc ⟨htc.pos.le, hle⟩).ne' htc.starDisc_eq_zero
  · have hrad := htc.le_radius
    rw [radius_pgfSeries_denseSubcritMeasure, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hrad
    linarith
/-- At `x̃_c = critRadius denseSubcritMeasure 3`, `μ({0}) x̃_c 𝐅_0(x̃_c)^2 = 42 / 29`. -/
theorem mu0_mul_critRadius_mul_fptBoldZero_sq_denseSubcritMeasure : denseSubcritMeasure.real {0}
    * critRadius denseSubcritMeasure 3 * (fptBoldZero denseSubcritMeasure (critRadius
    denseSubcritMeasure 3)) ^ 2 = 42 / 29 := by
  obtain ⟨hG3, hG'3, _⟩ := dense_evals_3
  rw [fpt0_crit_eq ds_kern, critRadius_def, mu0_mul_lagrangePsi_mul_fptZeroFormula_sq ds_kern ⟨by
    norm_num, le_rfl⟩, subcritParam_def, hG3, hG'3]
  norm_num
/-- Subcriticality fixed-point witness for `denseSubcritMeasure` without `(⋆)`. -/
theorem exists_pos_fptBoldZero_eq_denseSubcritMeasure : ∃ x : ℝ, 0 < x ∧ 1 =
    denseSubcritMeasure.real {0} * x * (fptBoldZero denseSubcritMeasure x) ^ 2 :=
  let μ := denseSubcritMeasure; have hkern := ds_kern
  let xc := critRadius μ 3; have hxc : 0 < xc := critRadius_pos hkern
  let g : ℝ → ℝ := fun x ↦ μ.real {0} * x * (fptBoldZero μ x) ^ 2
  have hg_eq : ∀ x ∈ Icc 0 xc, g x = subcritParam μ (kernelY μ 3 x) := fun x hx ↦ by
    set y := kernelY μ 3 x; have hx_eq := (lagrangePsi_kernelY hkern hx).symm
    have hf_eq : fptBoldZero μ x = fptZeroFormula μ y := fptBoldZero_eq_fptZeroFormula hkern hx
    dsimp [g]; rw [hf_eq, hx_eq]
    exact mu0_mul_lagrangePsi_mul_fptZeroFormula_sq hkern (kernelY_mem_Icc hkern hx)
  have hcont_sub : ContinuousOn (subcritParam μ) (Icc 0 3) := by
    rw [funext (subcritParam_def μ)]
    have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfVal hkern.pos.le
    have := hkern.hasSecondDerivSeriesAt.continuousOn_pgfDerivVal hkern.pos.le
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hy ↦
      (hkern.two_pgfVal_sub_mul_deriv_pos hy).ne'
  have hcont_g : ContinuousOn g (Icc 0 xc) := (hcont_sub.comp (continuousOn_kernelY hkern) fun _
    hx ↦ kernelY_mem_Icc hkern hx).congr hg_eq
  have hg0 : g 0 = 0 := by dsimp [g]; ring
  have hgxc : g xc = 42 / 29 := mu0_mul_critRadius_mul_fptBoldZero_sq_denseSubcritMeasure
  let ⟨x, hx, hgx⟩ := intermediate_value_Icc hxc.le hcont_g (show (1 : ℝ) ∈ Icc (g 0) (g xc) from
    ⟨by linarith, by linarith⟩)
  ⟨x, lt_of_le_of_ne hx.1 fun h0 ↦ by rw [← h0, hg0] at hgx; norm_num at hgx, hgx.symm⟩
end Papers.arxiv_2205_15932
