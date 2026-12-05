module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2205_05210.DiskDefs
public import Papers.arxiv_2205_05210.HilbertBoundedness
public import Papers.arxiv_2205_05210.HilbertCompactness

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2205_05210.FockProperties
import Papers.arxiv_2205_05210.Lemmas
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 6: Weighted Measure Hilbert-Type Operators $\mathbf{H}_\lambda^\mu$

Formalization of Section 6 Remark 6.3 and Proposition 6.4 (1)--(2) of Jianjun Jin, Shuan Tang,
and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v1`, *Complex Anal. Oper. Theory* **16**, 103 (2022)), together with concrete
non-zero intended-domain measure and operator witnesses for Theorem 1.5, Proposition 6.2, and
Proposition 6.4, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».hilbertTypeKernel_two_sided_rpow`,
  `Papers.«arxiv-2205.05210».exists_hilbertTypeKernel_asymp_rpow`,
  `Papers.«arxiv-2205.05210».intervalIntegral_pow_mul_one_sub_rpow`,
  `Papers.«arxiv-2205.05210».exists_intervalIntegral_pow_mul_one_sub_rpow_asymp`,
  `Papers.«arxiv-2205.05210».exists_hilbertTypeKernel_asymp_integral`: Remark 6.3 uniform
  two-sided kernel equivalences.
* `Papers.«arxiv-2205.05210».isBoundedWeightedMeasureHilbertOp_of_isCarleson`,
  `Papers.«arxiv-2205.05210».isUnitIntervalCarleson_of_isBoundedWeightedMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».isBoundedWeightedMeasureHilbertOp_iff_isCarleson`,
  `Papers.«arxiv-2205.05210».isCompactWeightedMeasureHilbertOp_of_isVanishingCarleson`,
  `Papers.«arxiv-2205.05210».isVanishingUnitIntervalCarleson_of_isCompactWeightedMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».isCompactWeightedMeasureHilbertOp_iff_isVanishingCarleson`:
  Proposition 6.4 (1) and (2).
* `Papers.«arxiv-2205.05210».unitIntervalVolume`,
  `Papers.«arxiv-2205.05210».isFiniteMeasure_unitIntervalVolume`,
  `Papers.«arxiv-2205.05210».weightedCarlesonMoment_unitIntervalVolume_eq_integral`,
  `Papers.«arxiv-2205.05210».isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume`,
  `Papers.«arxiv-2205.05210».isBoundedMeasureHilbertOp_unitIntervalVolume`,
  `Papers.«arxiv-2205.05210».not_isCompactMeasureHilbertOp_unitIntervalVolume`,
  `Papers.«arxiv-2205.05210».isCompactMeasureHilbertOp_unitIntervalVolume_half`,
  `Papers.«arxiv-2205.05210».isBoundedWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half`,
  `Papers.«arxiv-2205.05210».not_isCompactWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half`,
  `Papers.«arxiv-2205.05210».isCompactWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half_lt`,
  `Papers.«arxiv-2205.05210».not_isBoundedWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half`:
  concrete non-zero witnesses for Lebesgue and Beta-weighted measures on `[0, 1)`.
* `Papers.«arxiv-2205.05210».isBoundedHilbertTypeOp_one_zero_zero`,
  `Papers.«arxiv-2205.05210».not_isBoundedHilbertTypeOp_half_zero_zero`,
  `Papers.«arxiv-2205.05210».isBoundedDiskHilbertTypeOp_diskHardy_two_one`:
  concrete non-zero intended-domain witnesses for Theorem 1.5 and Proposition 6.2.

## Source correspondence

From `main.tex` Section 6 (pp. 10--11): Remark 6.3 kernel
equivalences (L519) and Proposition 6.4 (1)--(2) (L527--533). Note that once
`weightedIntervalMeasure lam μ` is finite, Proposition 6.4 holds for any real exponent `lam`
without needing `0 < lam`, whereas `0 < lam` is strictly used in Remark 6.3 and in the Lebesgue
finiteness theorem `isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology Asymptotics
open scoped ENNReal NNReal Real

/-! ### 1. Kernel Equivalences in Section 6 -/

/-- Explicit uniform two-sided comparison between the Hilbert-type kernel
`((k + n)^λ + 1)⁻¹` and `(k + n + 1)^(-λ)` for `λ > 0`. -/
theorem hilbertTypeKernel_two_sided_rpow {lam : ℝ} (hlam : 0 < lam) (n k : ℕ) :
    (2 : ℝ)⁻¹ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) ≤ hilbertTypeKernel lam n k ∧
      hilbertTypeKernel lam n k ≤ (2 : ℝ) ^ lam * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) := by
  set x : ℝ := (k : ℝ) + (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1_pos : 0 < x + 1 := by positivity
  have hx1_one : (1 : ℝ) ≤ x + 1 := by linarith
  have hrpow_neg : (x + 1) ^ (-lam) = ((x + 1) ^ lam)⁻¹ := Real.rpow_neg hx1_pos.le lam
  have hden_pos : 0 < x ^ lam + 1 := by positivity
  have hpow_pos : 0 < (x + 1) ^ lam := Real.rpow_pos_of_pos hx1_pos lam
  have hlow_den : x ^ lam + 1 ≤ 2 * (x + 1) ^ lam := by
    have h1 : x ^ lam ≤ (x + 1) ^ lam := Real.rpow_le_rpow hx0 (by linarith) hlam.le
    have h2 : (1 : ℝ) ≤ (x + 1) ^ lam := Real.one_le_rpow hx1_one hlam.le
    linarith
  have hupp_den : (2 : ℝ) ^ (-lam) * (x + 1) ^ lam ≤ x ^ lam + 1 := by
    have hmul : (x + 1) ^ lam ≤ 2 ^ lam * (x ^ lam + 1) := by
      by_cases hkn : k + n = 0
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hkn
        have hx_zero : x = 0 := by simp [x]
        rw [hx_zero, zero_add, Real.zero_rpow hlam.ne', zero_add, Real.one_rpow, mul_one]
        exact Real.one_le_rpow (by norm_num) hlam.le
      · have hkn1 : (1 : ℝ) ≤ x := by
          dsimp only [x]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hkn)
        calc (x + 1) ^ lam ≤ (2 * x) ^ lam :=
              Real.rpow_le_rpow hx1_pos.le (by linarith) hlam.le
          _ = 2 ^ lam * x ^ lam := Real.mul_rpow zero_le_two hx0
          _ ≤ 2 ^ lam * (x ^ lam + 1) := by gcongr; linarith
    have h2_pos : 0 < (2 : ℝ) ^ (-lam) := Real.rpow_pos_of_pos zero_lt_two (-lam)
    calc (2 : ℝ) ^ (-lam) * (x + 1) ^ lam
        ≤ (2 : ℝ) ^ (-lam) * (2 ^ lam * (x ^ lam + 1)) := by gcongr
      _ = ((2 : ℝ) ^ (-lam) * 2 ^ lam) * (x ^ lam + 1) := by ring
      _ = x ^ lam + 1 := by
          rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hilbertTypeKernel_apply, hrpow_neg, ← mul_inv]
    exact inv_anti₀ hden_pos hlow_den
  · rw [hilbertTypeKernel_apply, hrpow_neg,
      show (2 : ℝ) ^ lam * ((x + 1) ^ lam)⁻¹ = ((2 : ℝ) ^ (-lam) * (x + 1) ^ lam)⁻¹ by
        rw [mul_inv, Real.rpow_neg zero_le_two, inv_inv]]
    exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos zero_lt_two (-lam)) hpow_pos) hupp_den

/-- Uniform two-sided equivalence between `hilbertTypeKernel lam n k` and `(k + n + 1)^(-λ)`
for `λ > 0`. -/
theorem exists_hilbertTypeKernel_asymp_rpow {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ > 0, c₁ ≤ c₂ ∧ ∀ n k : ℕ,
      c₁ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) ≤ hilbertTypeKernel lam n k ∧
        hilbertTypeKernel lam n k ≤ c₂ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) := by
  have hc₁ : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hc₂ : (0 : ℝ) < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos zero_lt_two lam
  have hc₁₂ : (2 : ℝ)⁻¹ ≤ (2 : ℝ) ^ lam :=
    le_trans (by norm_num) (Real.one_le_rpow (by norm_num) hlam.le)
  exact ⟨2⁻¹, hc₁, 2 ^ lam, hc₂, hc₁₂, fun n k ↦ hilbertTypeKernel_two_sided_rpow hlam n k⟩

/-- Beta-Gamma evaluation of the moment integral `∫ t in 0..1, t^m * (1 - t)^(λ - 1)` for
`λ > 0` and `m : ℕ`. -/
theorem intervalIntegral_pow_mul_one_sub_rpow {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (lam - 1) =
      Real.Gamma ((m : ℝ) + 1) * Real.Gamma lam / Real.Gamma ((m : ℝ) + 1 + lam) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [← realBeta_eq_gamma_div hm1 hlam, realBeta_eq_intervalIntegral hm1 hlam]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma exists_intervalIntegral_pow_mul_one_sub_rpow_nat_asymp {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ > 0, c₁ ≤ c₂ ∧ ∀ m : ℕ,
      c₁ * ((m : ℝ) + 1) ^ (-lam) ≤ (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (lam - 1)) ∧
        (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (lam - 1)) ≤ c₂ * ((m : ℝ) + 1) ^ (-lam) := by
  let I : ℕ → ℝ := fun m ↦ ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (lam - 1)
  let q : ℕ → ℝ := fun m ↦ I m / ((m : ℝ) + 1) ^ (-lam)
  have hI_pos : ∀ m : ℕ, 0 < I m := fun m ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp only [I]
    rw [intervalIntegral_pow_mul_one_sub_rpow hlam m, ← realBeta_eq_gamma_div hm1 hlam]
    exact realBeta_pos hm1 hlam
  have hq_pos : ∀ m : ℕ, 0 < q m := fun m ↦
    div_pos (hI_pos m) (Real.rpow_pos_of_pos (by positivity) (-lam))
  have hΓ_lim : Tendsto (fun m : ℕ ↦
      Real.Gamma ((m : ℝ) + 1 + lam) / ((m : ℝ) ^ lam * (m.factorial : ℝ))) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (Real.isEquivalent_Gamma_natCast_add_one_add lam)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hfm : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
    positivity
  have hΓ_inv : Tendsto (fun m : ℕ ↦
      ((m : ℝ) ^ lam * (m.factorial : ℝ)) / Real.Gamma ((m : ℝ) + 1 + lam)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hΓ_lim.inv₀ one_ne_zero
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  have hrpow : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) ^ lam) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hratio.rpow_const (Or.inl one_ne_zero)
  have hq_lim : Tendsto q atTop (𝓝 (Real.Gamma lam)) := by
    have hprod := (hrpow.mul hΓ_inv).const_mul (Real.Gamma lam)
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hΓm : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
    have hΓ_pos : 0 < Real.Gamma ((m : ℝ) + 1 + lam) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [q, I]
    rw [intervalIntegral_pow_mul_one_sub_rpow hlam m, hΓm, Real.rpow_neg hm1.le, div_inv_eq_mul,
      Real.div_rpow hm1.le hm0.le]
    field_simp [hm0.ne', hΓ_pos.ne']
  let L : ℝ := Real.Gamma lam
  have hL_pos : 0 < L := Real.Gamma_pos_of_pos hlam
  obtain ⟨N₀, hN₀⟩ :=
    ((hq_lim.eventually (lt_mem_nhds (show L / 2 < L by linarith))).and
      (hq_lim.eventually (gt_mem_nhds (show L < 3 * L / 2 by linarith)))).exists_forall_of_atTop
  let s : Finset ℕ := Finset.range (N₀ + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  let c₁ : ℝ := min (L / 2) (s.inf' hs q)
  let c₂ : ℝ := max (3 * L / 2) (s.sup' hs q)
  have hc₁ : 0 < c₁ := lt_min (by linarith) ((Finset.lt_inf'_iff hs).mpr fun m _ ↦ hq_pos m)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc₁₂ : c₁ ≤ c₂ := (min_le_left _ _).trans ((by linarith : L / 2 ≤ 3 * L / 2).trans
    (le_max_left _ _))
  refine ⟨c₁, hc₁, c₂, hc₂, hc₁₂, fun m ↦ ?_⟩
  have hqm : c₁ ≤ q m ∧ q m ≤ c₂ := by
    by_cases hm : N₀ ≤ m
    · exact ⟨(min_le_left _ _).trans (hN₀ m hm).1.le, (hN₀ m hm).2.le.trans (le_max_left _ _)⟩
    · have hmem : m ∈ s := Finset.mem_range.mpr (by omega)
      exact ⟨(min_le_right _ _).trans (Finset.inf'_le q hmem),
        (Finset.le_sup' q hmem).trans (le_max_right _ _)⟩
  have hpow_pos : 0 < ((m : ℝ) + 1) ^ (-lam) := Real.rpow_pos_of_pos (by positivity) (-lam)
  exact ⟨(le_div_iff₀ hpow_pos).mp hqm.1, (div_le_iff₀ hpow_pos).mp hqm.2⟩

/-- Uniform two-sided equivalence between `∫ t in 0..1, t^(k + n) * (1 - t)^(λ - 1)` and
`(k + n + 1)^(-λ)` for `λ > 0`. -/
theorem exists_intervalIntegral_pow_mul_one_sub_rpow_asymp {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ > 0, c₁ ≤ c₂ ∧ ∀ n k : ℕ,
      c₁ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) ≤
        (∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1)) ∧
      (∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1)) ≤
        c₂ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂, hbd⟩ :=
    exists_intervalIntegral_pow_mul_one_sub_rpow_nat_asymp hlam
  refine ⟨c₁, hc₁, c₂, hc₂, hc₁₂, fun n k ↦ ?_⟩
  simpa only [Nat.cast_add] using hbd (k + n)

/-- Uniform two-sided equivalence between `hilbertTypeKernel lam n k` and the Beta moment integral
`∫ t in 0..1, t^(k + n) * (1 - t)^(λ - 1)` for `λ > 0`. -/
theorem exists_hilbertTypeKernel_asymp_integral {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₁ > 0, ∃ c₂ > 0, c₁ ≤ c₂ ∧ ∀ n k : ℕ,
      c₁ * (∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1)) ≤ hilbertTypeKernel lam n k ∧
      hilbertTypeKernel lam n k ≤
        c₂ * (∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1)) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂, ha⟩ := exists_hilbertTypeKernel_asymp_rpow hlam
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂, hb⟩ :=
    exists_intervalIntegral_pow_mul_one_sub_rpow_asymp hlam
  refine ⟨a₁ * b₂⁻¹, by positivity, a₂ * b₁⁻¹, by positivity, ?_, fun n k ↦ ?_⟩
  · exact mul_le_mul ha₁₂ (inv_anti₀ hb₁ hb₁₂) (inv_nonneg.mpr hb₂.le) ha₂.le
  · obtain ⟨haL, haU⟩ := ha n k
    obtain ⟨hbL, hbU⟩ := hb n k
    refine ⟨?_, ?_⟩
    · calc a₁ * b₂⁻¹ * ∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1)
          ≤ a₁ * b₂⁻¹ * (b₂ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam)) := by gcongr
        _ = a₁ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) := by field_simp [hb₂.ne']
        _ ≤ hilbertTypeKernel lam n k := haL
    · calc hilbertTypeKernel lam n k ≤ a₂ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam) := haU
        _ = a₂ * b₁⁻¹ * (b₁ * ((k : ℝ) + (n : ℝ) + 1) ^ (-lam)) := by field_simp [hb₁.ne']
        _ ≤ a₂ * b₁⁻¹ * ∫ t in (0 : ℝ)..1, t ^ (k + n) * (1 - t) ^ (lam - 1) := by gcongr

/-! ### 2. Proposition 6.4: Weighted Measure Hilbert Operators $\mathbf{H}_\lambda^\mu$ -/

/-- Sufficiency in Proposition 6.4 (1): if `dν(t) = (1 - t)^(λ - 1) dμ(t)` is a
`(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`, then $\mathbf{H}_\lambda^\mu$ is bounded from
$\mathcal{F}^2_{\theta, \alpha}$ to $\mathcal{F}^2_{\theta, \beta}$. -/
theorem isBoundedWeightedMeasureHilbertOp_of_isCarleson {lam θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hν : IsUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ)) :
    IsBoundedWeightedMeasureHilbertOp lam μ θ α β :=
  (isBoundedWeightedMeasureHilbertOp_iff_measure lam μ θ α β).mpr
    (isBoundedMeasureHilbertOp_of_isCarleson hθ hα₁ hα₂ hβ₁ hβ₂ hν)

/-- Necessity in Proposition 6.4 (1): if `dν(t) = (1 - t)^(λ - 1) dμ(t)` is finite on `[0, 1)` and
$\mathbf{H}_\lambda^\mu$ is bounded from $\mathcal{F}^2_{\theta, \alpha}$ to
$\mathcal{F}^2_{\theta, \beta}$, then `ν` is a `(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`.
-/
theorem isUnitIntervalCarleson_of_isBoundedWeightedMeasureHilbertOp {lam θ α β : ℝ} (hθ : 0 < θ)
    (hα₂ : α < 1) (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    [IsFiniteMeasure (weightedIntervalMeasure lam μ)]
    (hbdd : IsBoundedWeightedMeasureHilbertOp lam μ θ α β) :
    IsUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ) :=
  isUnitIntervalCarleson_of_isBoundedMeasureHilbertOp hθ hα₂ hβ₁
    ((isBoundedWeightedMeasureHilbertOp_iff_measure lam μ θ α β).mp hbdd)

/-- Proposition 6.4 (1): for `θ > 0`, `-1 < α, β < 1`, and a positive Borel measure `μ` on
`[0, 1)` such that `dν(t) = (1 - t)^(λ - 1) dμ(t)` is finite on `[0, 1)`,
$\mathbf{H}_\lambda^\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is
bounded if and only if `ν` is a `(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`. -/
theorem isBoundedWeightedMeasureHilbertOp_iff_isCarleson {lam θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure (weightedIntervalMeasure lam μ)] :
    IsBoundedWeightedMeasureHilbertOp lam μ θ α β ↔
      IsUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ) :=
  (isBoundedWeightedMeasureHilbertOp_iff_measure lam μ θ α β).trans
    (isBoundedMeasureHilbertOp_iff_isCarleson hθ hα₁ hα₂ hβ₁ hβ₂ (weightedIntervalMeasure lam μ))

/-- Sufficiency in Proposition 6.4 (2): if `dν(t) = (1 - t)^(λ - 1) dμ(t)` is a vanishing
`(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`, then $\mathbf{H}_\lambda^\mu$ is compact from
$\mathcal{F}^2_{\theta, \alpha}$ to $\mathcal{F}^2_{\theta, \beta}$. -/
theorem isCompactWeightedMeasureHilbertOp_of_isVanishingCarleson {lam θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hν : IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ)) :
    IsCompactWeightedMeasureHilbertOp lam μ θ α β :=
  (isCompactWeightedMeasureHilbertOp_iff_measure lam μ θ α β).mpr
    (isCompactMeasureHilbertOp_of_isVanishingCarleson hθ hα₁ hα₂ hβ₁ hβ₂ hν)

/-- Necessity in Proposition 6.4 (2): if `dν(t) = (1 - t)^(λ - 1) dμ(t)` is finite on `[0, 1)` and
$\mathbf{H}_\lambda^\mu$ is compact from $\mathcal{F}^2_{\theta, \alpha}$ to
$\mathcal{F}^2_{\theta, \beta}$, then `ν` is a vanishing `(1 + (β - α) / 2)`-Carleson measure on
`[0, 1)`. -/
theorem isVanishingUnitIntervalCarleson_of_isCompactWeightedMeasureHilbertOp {lam θ α β : ℝ}
    (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    [IsFiniteMeasure (weightedIntervalMeasure lam μ)]
    (hcomp : IsCompactWeightedMeasureHilbertOp lam μ θ α β) :
    IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ) :=
  isVanishingUnitIntervalCarleson_of_isCompactMeasureHilbertOp hθ hα₁ hα₂ hβ₁
    ((isCompactWeightedMeasureHilbertOp_iff_measure lam μ θ α β).mp hcomp)

/-- Proposition 6.4 (2): for `θ > 0`, `-1 < α, β < 1`, and a positive Borel measure `μ` on
`[0, 1)` such that `dν(t) = (1 - t)^(λ - 1) dμ(t)` is finite on `[0, 1)`,
$\mathbf{H}_\lambda^\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is
compact if and only if `ν` is a vanishing `(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`. -/
theorem isCompactWeightedMeasureHilbertOp_iff_isVanishingCarleson {lam θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure (weightedIntervalMeasure lam μ)] :
    IsCompactWeightedMeasureHilbertOp lam μ θ α β ↔
      IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) (weightedIntervalMeasure lam μ) :=
  (isCompactWeightedMeasureHilbertOp_iff_measure lam μ θ α β).trans
    (isCompactMeasureHilbertOp_iff_isVanishingCarleson hθ hα₁ hα₂ hβ₁ hβ₂
      (weightedIntervalMeasure lam μ))

/-! ### 3. Lebesgue and Weighted Lebesgue Witnesses on $[0, 1)$ -/

/-- Normalized Lebesgue measure restricted to `[0, 1)`, pulled back to `Set.Ico (0 : ℝ) 1`. -/
def unitIntervalVolume : Measure (Set.Ico (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

theorem unitIntervalVolume_def :
    unitIntervalVolume = Measure.comap Subtype.val volume := by rfl

theorem unitIntervalVolume_unitHalfOpenTail {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    unitIntervalVolume (unitHalfOpenTail t) = ENNReal.ofReal (1 - t) := by
  have himg : Subtype.val '' unitHalfOpenTail t = Set.Ico t 1 := by
    ext x
    simp only [Set.mem_image, mem_unitHalfOpenTail_iff, Subtype.exists, Set.mem_Ico,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨_, hx1⟩, htx⟩ ↦ ⟨htx, hx1⟩, fun ⟨htx, hx1⟩ ↦ ⟨⟨ht.1.trans htx, hx1⟩, htx⟩⟩
  rw [unitIntervalVolume_def, Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hs)
    volume (measurableSet_unitHalfOpenTail t), himg, Real.volume_Ico]

theorem unitIntervalVolume_real_unitHalfOpenTail {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    unitIntervalVolume.real (unitHalfOpenTail t) = 1 - t := by
  rw [Measure.real, unitIntervalVolume_unitHalfOpenTail ht,
    ENNReal.toReal_ofReal (by linarith [ht.2])]

/-- `unitIntervalVolume` is a finite Borel measure on `[0, 1)` (in fact a probability measure). -/
theorem isFiniteMeasure_unitIntervalVolume : IsFiniteMeasure unitIntervalVolume := by
  refine ⟨?_⟩
  rw [← unitHalfOpenTail_zero,
    unitIntervalVolume_unitHalfOpenTail ⟨le_rfl, zero_lt_one⟩, sub_zero, ENNReal.ofReal_one]
  exact ENNReal.one_lt_top

/-- Typeclass instance witnessing finiteness of `unitIntervalVolume`. -/
instance instIsFiniteMeasureUnitIntervalVolume : IsFiniteMeasure unitIntervalVolume :=
  isFiniteMeasure_unitIntervalVolume

/-- Weighted moment of `unitIntervalVolume` equals the Beta interval integral from Remark 6.3. -/
theorem weightedCarlesonMoment_unitIntervalVolume_eq_integral (lam : ℝ) (m : ℕ) :
    weightedCarlesonMoment lam unitIntervalVolume m =
      ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (lam - 1) := by
  rw [weightedCarlesonMoment_def, unitIntervalVolume_def,
    MeasureTheory.integral_subtype_comap measurableSet_Ico
      (fun t : ℝ ↦ t ^ m * (1 - t) ^ (lam - 1)),
    setIntegral_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le zero_le_one]

theorem weightedIntervalMeasure_unitIntervalVolume_unitHalfOpenTail {lam t : ℝ} (hlam : 0 < lam)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    weightedIntervalMeasure lam unitIntervalVolume (unitHalfOpenTail t) =
      ENNReal.ofReal ((1 - t) ^ lam / lam) := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (lam - 1)) volume (1 - 1) (1 - t) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_t : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ (lam - 1)) volume t 1 := by
    simpa only [sub_sub_cancel, sub_self, sub_zero] using (hint_u.comp_sub_left 1).symm
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ (lam - 1)) (Set.Ioc t 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mp hint_t
  have heval : ∫ y in Set.Ioc t 1, (1 - y) ^ (lam - 1) = (1 - t) ^ lam / lam := by
    rw [← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (lam - 1)) 1, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hlam.ne', sub_zero]
  have hset : Set.Ici t ∩ Set.Ico (0 : ℝ) 1 = Set.Ico t 1 := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    exact ⟨fun ⟨hty, _, hy1⟩ ↦ ⟨hty, hy1⟩, fun ⟨hty, hy1⟩ ↦ ⟨hty, ht.1.trans hty, hy1⟩⟩
  have hind : (fun x : Set.Ico (0 : ℝ) 1 ↦
      (unitHalfOpenTail t).indicator
        (fun x : Set.Ico (0 : ℝ) 1 ↦ ENNReal.ofReal ((1 - (x : ℝ)) ^ (lam - 1))) x) =
      fun x : Set.Ico (0 : ℝ) 1 ↦
        (Set.Ici t).indicator (fun y : ℝ ↦ ENNReal.ofReal ((1 - y) ^ (lam - 1))) (x : ℝ) := by
    ext x
    by_cases hx : x ∈ unitHalfOpenTail t
    · have hxt : (x : ℝ) ∈ Set.Ici t := mem_unitHalfOpenTail_iff.mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxt]
    · have hxt : (x : ℝ) ∉ Set.Ici t := by simpa [mem_unitHalfOpenTail_iff] using hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxt]
  rw [weightedIntervalMeasure_def, withDensity_apply _ (measurableSet_unitHalfOpenTail t),
    ← lintegral_indicator (measurableSet_unitHalfOpenTail t), hind, unitIntervalVolume_def,
    MeasureTheory.lintegral_subtype_comap measurableSet_Ico,
    setLIntegral_indicator measurableSet_Ici, hset, setLIntegral_congr Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        Real.rpow_nonneg (by linarith [hy.2]) _),
    heval]

/-- For every `λ > 0`, the weighted measure `dν(t) = (1 - t)^(λ - 1) dt` on `[0, 1)` is finite. -/
theorem isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume {lam : ℝ} (hlam : 0 < lam) :
    IsFiniteMeasure (weightedIntervalMeasure lam unitIntervalVolume) := by
  refine ⟨?_⟩
  rw [← unitHalfOpenTail_zero,
    weightedIntervalMeasure_unitIntervalVolume_unitHalfOpenTail hlam ⟨le_rfl, zero_lt_one⟩]
  exact ENNReal.ofReal_lt_top

theorem weightedIntervalMeasure_unitIntervalVolume_real_unitHalfOpenTail {lam t : ℝ}
    (hlam : 0 < lam) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (weightedIntervalMeasure lam unitIntervalVolume).real (unitHalfOpenTail t) =
      (1 - t) ^ lam / lam := by
  have hpos : 0 ≤ (1 - t) ^ lam / lam :=
    div_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) hlam.le
  rw [Measure.real, weightedIntervalMeasure_unitIntervalVolume_unitHalfOpenTail hlam ht,
    ENNReal.toReal_ofReal hpos]

private lemma tendsto_one_sub_rpow_nhdsLT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (1 : ℝ)) (𝓝 1) := continuous_id.continuousWithinAt
  have ht1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
  simpa only [Real.zero_rpow hr.ne'] using ht1.rpow_const (Or.inr hr.le)

/-- `unitIntervalVolume` is `s`-Carleson whenever `s ≤ 1`. -/
theorem isUnitIntervalCarleson_unitIntervalVolume {s : ℝ} (hs : s ≤ 1) :
    IsUnitIntervalCarleson s unitIntervalVolume := by
  refine (isUnitIntervalCarleson_iff s unitIntervalVolume).mpr ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [unitIntervalVolume_unitHalfOpenTail ht, one_mul]
  exact ENNReal.ofReal_le_ofReal <|
    by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht.1]) hs

/-- `unitIntervalVolume` is not a vanishing `1`-Carleson measure. -/
theorem not_isVanishingUnitIntervalCarleson_one_unitIntervalVolume :
    ¬ IsVanishingUnitIntervalCarleson 1 unitIntervalVolume := by
  intro hvan
  have hlim := ((isVanishingUnitIntervalCarleson_iff 1 unitIntervalVolume).mp hvan).2
  have hev : (fun t : ℝ ↦ unitIntervalVolume.real (unitHalfOpenTail t) / (1 - t) ^ (1 : ℝ))
      =ᶠ[𝓝[<] (1 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [unitIntervalVolume_real_unitHalfOpenTail ⟨ht.1.le, ht.2⟩, Real.rpow_one,
      div_self (sub_pos.mpr ht.2).ne']
  have hlim1 : Tendsto (fun t : ℝ ↦ unitIntervalVolume.real (unitHalfOpenTail t) / (1 - t) ^ (1 :
      ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds.congr' hev.symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

/-- `unitIntervalVolume` is a vanishing `s`-Carleson measure whenever `s < 1`. -/
theorem isVanishingUnitIntervalCarleson_unitIntervalVolume_of_lt {s : ℝ} (hs : s < 1) :
    IsVanishingUnitIntervalCarleson s unitIntervalVolume := by
  refine (isVanishingUnitIntervalCarleson_iff s unitIntervalVolume).mpr
    ⟨isUnitIntervalCarleson_unitIntervalVolume hs.le, ?_⟩
  have hev : (fun t : ℝ ↦ unitIntervalVolume.real (unitHalfOpenTail t) / (1 - t) ^ s)
      =ᶠ[𝓝[<] (1 : ℝ)] (fun t : ℝ ↦ (1 - t) ^ (1 - s)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [unitIntervalVolume_real_unitHalfOpenTail ⟨ht.1.le, ht.2⟩]
    nth_rw 1 [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_sub h1t]
  exact (tendsto_one_sub_rpow_nhdsLT (by linarith)).congr' hev.symm

/-- `weightedIntervalMeasure lam unitIntervalVolume` is `s`-Carleson whenever `0 < lam` and
`s ≤ lam`. -/
theorem isUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume {lam s : ℝ}
    (hlam : 0 < lam) (hs : s ≤ lam) :
    IsUnitIntervalCarleson s (weightedIntervalMeasure lam unitIntervalVolume) := by
  refine (isUnitIntervalCarleson_iff s _).mpr ⟨lam⁻¹, inv_pos.mpr hlam, fun t ht ↦ ?_⟩
  rw [weightedIntervalMeasure_unitIntervalVolume_unitHalfOpenTail hlam ht, div_eq_inv_mul]
  exact ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht.1]) hs)
      (inv_nonneg.mpr hlam.le)

/-- `weightedIntervalMeasure lam unitIntervalVolume` is not a vanishing `lam`-Carleson measure. -/
theorem not_isVanishingUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume {lam : ℝ}
    (hlam : 0 < lam) :
    ¬ IsVanishingUnitIntervalCarleson lam (weightedIntervalMeasure lam unitIntervalVolume) := by
  intro hvan
  have hlim :=
    ((isVanishingUnitIntervalCarleson_iff lam (weightedIntervalMeasure lam unitIntervalVolume)).mp
      hvan).2
  have hev : (fun t : ℝ ↦ (weightedIntervalMeasure lam unitIntervalVolume).real
      (unitHalfOpenTail t) / (1 - t) ^ lam) =ᶠ[𝓝[<] (1 : ℝ)] (fun _ ↦ lam⁻¹) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hpow_ne : (1 - t) ^ lam ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) lam).ne'
    rw [weightedIntervalMeasure_unitIntervalVolume_real_unitHalfOpenTail hlam ⟨ht.1.le, ht.2⟩,
      div_div, mul_comm lam ((1 - t) ^ lam), ← div_div, div_self hpow_ne, one_div]
  have hlim_inv : Tendsto (fun t : ℝ ↦ (weightedIntervalMeasure lam unitIntervalVolume).real
      (unitHalfOpenTail t) / (1 - t) ^ lam) (𝓝[<] (1 : ℝ)) (𝓝 lam⁻¹) :=
    tendsto_const_nhds.congr' hev.symm
  exact (inv_ne_zero hlam.ne') (tendsto_nhds_unique hlim_inv hlim)

/-- `weightedIntervalMeasure lam unitIntervalVolume` is a vanishing `s`-Carleson measure whenever
`0 < lam` and `s < lam`. -/
theorem isVanishingUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume_of_lt
    {lam s : ℝ} (hlam : 0 < lam) (hs : s < lam) :
    IsVanishingUnitIntervalCarleson s (weightedIntervalMeasure lam unitIntervalVolume) := by
  refine (isVanishingUnitIntervalCarleson_iff s _).mpr
    ⟨isUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume hlam hs.le, ?_⟩
  have hev : (fun t : ℝ ↦ (weightedIntervalMeasure lam unitIntervalVolume).real
      (unitHalfOpenTail t) / (1 - t) ^ s) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun t : ℝ ↦ lam⁻¹ * (1 - t) ^ (lam - s)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [weightedIntervalMeasure_unitIntervalVolume_real_unitHalfOpenTail hlam ⟨ht.1.le, ht.2⟩]
    calc (1 - t) ^ lam / lam / (1 - t) ^ s = lam⁻¹ * ((1 - t) ^ lam / (1 - t) ^ s) := by ring
      _ = lam⁻¹ * (1 - t) ^ (lam - s) := by rw [← Real.rpow_sub h1t]
  have hmul : Tendsto (fun t : ℝ ↦ lam⁻¹ * (1 - t) ^ (lam - s)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_sub_rpow_nhdsLT (by linarith)).const_mul lam⁻¹
  exact hmul.congr' hev.symm

/-- Non-zero separation witness on `unitIntervalVolume`: at `θ = 1, α = 0, β = 0` (`s = 1`),
$\mathbf{H}_\mu : \mathcal{F}^2_{1, 0} \to \mathcal{F}^2_{1, 0}$ is bounded. -/
theorem isBoundedMeasureHilbertOp_unitIntervalVolume :
    IsBoundedMeasureHilbertOp unitIntervalVolume 1 0 0 :=
  isBoundedMeasureHilbertOp_of_isCarleson zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (isUnitIntervalCarleson_unitIntervalVolume (by norm_num))

/-- Non-zero separation witness on `unitIntervalVolume`: at `θ = 1, α = 0, β = 0` (`s = 1`),
$\mathbf{H}_\mu : \mathcal{F}^2_{1, 0} \to \mathcal{F}^2_{1, 0}$ is not compact. -/
theorem not_isCompactMeasureHilbertOp_unitIntervalVolume :
    ¬ IsCompactMeasureHilbertOp unitIntervalVolume 1 0 0 := by
  intro hcomp
  have hvan := (isCompactMeasureHilbertOp_iff_isVanishingCarleson zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) unitIntervalVolume).mp hcomp
  rw [show (1 : ℝ) + ((0 : ℝ) - 0) / 2 = 1 by norm_num] at hvan
  exact not_isVanishingUnitIntervalCarleson_one_unitIntervalVolume hvan

/-- Non-zero compactness witness on `unitIntervalVolume`: at `θ = 1, α = 1 / 2, β = -1 / 2`
(`s = 1 / 2`), $\mathbf{H}_\mu : \mathcal{F}^2_{1, 1/2} \to \mathcal{F}^2_{1, -1/2}$ is compact.
-/
theorem isCompactMeasureHilbertOp_unitIntervalVolume_half :
    IsCompactMeasureHilbertOp unitIntervalVolume 1 (1 / 2) (-1 / 2) :=
  isCompactMeasureHilbertOp_of_isVanishingCarleson zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (isVanishingUnitIntervalCarleson_unitIntervalVolume_of_lt (by norm_num))

/-- Non-zero separation witness on weighted Lebesgue measure (`λ = 1 / 2`): at `θ = 1, α = 1 / 2,
β = -1 / 2` (`s = 1 / 2`), $\mathbf{H}_{1/2}^\mu$ is bounded. -/
theorem isBoundedWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half :
    IsBoundedWeightedMeasureHilbertOp (1 / 2) unitIntervalVolume 1 (1 / 2) (-1 / 2) :=
  isBoundedWeightedMeasureHilbertOp_of_isCarleson zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (isUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume
      (by norm_num) (by norm_num))

/-- Non-zero separation witness on weighted Lebesgue measure (`λ = 1 / 2`): at `θ = 1, α = 1 / 2,
β = -1 / 2` (`s = 1 / 2`), $\mathbf{H}_{1/2}^\mu$ is not compact. -/
theorem not_isCompactWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half :
    ¬ IsCompactWeightedMeasureHilbertOp (1 / 2) unitIntervalVolume 1 (1 / 2) (-1 / 2) := by
  have : IsFiniteMeasure (weightedIntervalMeasure (1 / 2) unitIntervalVolume) :=
    isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume (by norm_num)
  intro hcomp
  have hvan := (isCompactWeightedMeasureHilbertOp_iff_isVanishingCarleson zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) unitIntervalVolume).mp hcomp
  rw [show (1 : ℝ) + ((-1 / 2 : ℝ) - 1 / 2) / 2 = 1 / 2 by norm_num] at hvan
  exact not_isVanishingUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume
    (by norm_num) hvan

/-- Non-zero compactness witness on weighted Lebesgue measure (`λ = 1 / 2`): at `θ = 1, α = 1 / 2,
β = -3 / 4` (`s = 3 / 8 < 1 / 2`), $\mathbf{H}_{1/2}^\mu$ is compact. -/
theorem isCompactWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half_lt :
    IsCompactWeightedMeasureHilbertOp (1 / 2) unitIntervalVolume 1 (1 / 2) (-3 / 4) :=
  isCompactWeightedMeasureHilbertOp_of_isVanishingCarleson zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (isVanishingUnitIntervalCarleson_weightedIntervalMeasure_unitIntervalVolume_of_lt
      (by norm_num) (by norm_num))

/-- Non-zero unboundedness witness on weighted Lebesgue measure (`λ = 1 / 2`): at `θ = 1, α = 0,
β = -1 / 2` (`s = 3 / 4 > 1 / 2`), $\mathbf{H}_{1/2}^\mu$ is not bounded. -/
theorem not_isBoundedWeightedMeasureHilbertOp_weightedUnitIntervalVolume_half :
    ¬ IsBoundedWeightedMeasureHilbertOp (1 / 2) unitIntervalVolume 1 0 (-1 / 2) := by
  have : IsFiniteMeasure (weightedIntervalMeasure (1 / 2) unitIntervalVolume) :=
    isFiniteMeasure_weightedIntervalMeasure_unitIntervalVolume (by norm_num)
  intro hbdd
  have hcarl := (isBoundedWeightedMeasureHilbertOp_iff_isCarleson zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) unitIntervalVolume).mp hbdd
  rw [show (1 : ℝ) + ((-1 / 2 : ℝ) - 0) / 2 = 3 / 4 by norm_num] at hcarl
  obtain ⟨C₁, hC₁, hbd⟩ := (isUnitIntervalCarleson_iff_measureReal _).mp hcarl
  have hle : ∀ t ∈ Set.Ico (0 : ℝ) 1, 2 ≤ C₁ * (1 - t) ^ (1 / 4 : ℝ) := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hraw := hbd t ht
    rw [weightedIntervalMeasure_unitIntervalVolume_real_unitHalfOpenTail (by norm_num) ht] at hraw
    have hdiv : (1 - t) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * (1 - t) ^ (1 / 2 : ℝ) := by ring
    have hsplit : (1 - t) ^ (3 / 4 : ℝ) = (1 - t) ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add h1t]; norm_num
    rw [hdiv, hsplit] at hraw
    have hpow_pos : 0 < (1 - t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h1t _
    nlinarith
  have ht1 : Tendsto (fun t : ℝ ↦ C₁ * (1 - t) ^ (1 / 4 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_sub_rpow_nhdsLT (by norm_num)).const_mul C₁
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 2 ≤ C₁ * (1 - t) ^ (1 / 4 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ hle t ⟨ht.1.le, ht.2⟩
  have h2_le_0 : (2 : ℝ) ≤ 0 := ge_of_tendsto ht1 hev
  linarith

/-! ### 4. Concrete Intended-Domain Witnesses for Theorem 1.5 and Proposition 6.2 -/

/-- Non-zero witness for Theorem 1.5: at `λ = 1, θ = 1, α = 0, β = 0`,
$\mathbf{H}_1 : \mathcal{F}^2_{1, 0} \to \mathcal{F}^2_{1, 0}$ is bounded. -/
theorem isBoundedHilbertTypeOp_one_zero_zero : IsBoundedHilbertTypeOp 1 1 0 0 :=
  isBoundedHilbertTypeOp_of_le zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Non-zero counterexample witness for Theorem 1.5: at `λ = 1 / 2, θ = 1, α = 0, β = 0`,
$\mathbf{H}_{1/2} : \mathcal{F}^2_{1, 0} \to \mathcal{F}^2_{1, 0}$ is not bounded. -/
theorem not_isBoundedHilbertTypeOp_half_zero_zero : ¬ IsBoundedHilbertTypeOp (1 / 2) 1 0 0 :=
  not_isBoundedHilbertTypeOp_of_lt (by norm_num) (by norm_num) zero_lt_one (by norm_num)

/-- Unconditional non-degenerate witness for Proposition 6.2
(`one_le_of_isBoundedDiskHilbertTypeOp`): on the non-trivial unit-disc Hardy space
`DiskHardySpace 2` (`p = 2`, satisfying `IsDiskHolomorphicSpace (DiskHardySpace 2)` and
`HasMonotoneTaylorProperty (DiskHardySpace 2) 2`), the classical Hilbert operator
$\widehat{\mathbf{H}}_1$ (`λ = 1`) is bounded. -/
theorem isBoundedDiskHilbertTypeOp_diskHardy_two_one :
    IsBoundedDiskHilbertTypeOp (DiskHardySpace 2) 1 := by
  let : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  let a (f : DiskHardySpace 2) (k : ℕ) : ℂ := entireTaylorCoeff f k
  have ha_sq_sum (f : DiskHardySpace 2) : Summable (fun k : ℕ ↦ ‖a f k‖ ^ 2) :=
    (DiskHardySpace.parseval_diskHardySpace_two f).summable.congr fun k ↦ by
      simp [a, diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff]
  have ha_norm_sq (f : DiskHardySpace 2) : ∑' k : ℕ, ‖a f k‖ ^ 2 = ‖f‖ ^ 2 := by
    have hs := (DiskHardySpace.parseval_diskHardySpace_two f).tsum_eq
    simpa [a, diskHardy_taylorCoeffCLM_eq_entireTaylorCoeff] using hs
  let v : ℕ → ℕ → ℝ := fun n k ↦
    (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
      (((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((k : ℝ) + 1) ^ (1 / 4 : ℝ))
  let u (f : DiskHardySpace 2) (n k : ℕ) : ℝ :=
    (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
      (((k : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) * ‖a f k‖
  have hv_nn (n k : ℕ) : 0 ≤ v n k := by dsimp [v]; positivity
  have hu_nn (f : DiskHardySpace 2) (n k : ℕ) : 0 ≤ u f n k := by dsimp [u]; positivity
  have hv_sq (n k : ℕ) : (v n k) ^ 2 =
      (((k : ℝ) + (n : ℝ) + 2 * (1 : ℝ)) ^ (1 + ((0 : ℝ) - 0) / 2))⁻¹ *
        (((n : ℝ) + 1) ^ ((1 - (0 : ℝ)) / 2) / ((k : ℝ) + 1) ^ ((1 + (0 : ℝ)) / 2)) := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hkn : 0 < (k : ℝ) + (n : ℝ) + 2 := by positivity
    have h1 : (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ)) ^ 2 = (k : ℝ) + (n : ℝ) + 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkn.le]; norm_num
    have h2 : (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((n : ℝ) + 1) ^ ((1 - (0 : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; norm_num
    have h3 : (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ ((1 + (0 : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; congr 1; norm_num
    dsimp only [v]
    rw [mul_pow, inv_pow, div_pow, h1, h2, h3]
    norm_num [Real.rpow_one]
  have hu_sq (f : DiskHardySpace 2) (n k : ℕ) : (u f n k) ^ 2 =
      ((((k : ℝ) + (n : ℝ) + 2 * (1 : ℝ)) ^ (1 + ((0 : ℝ) - 0) / 2))⁻¹ *
        (((k : ℝ) + 1) ^ ((1 + (0 : ℝ)) / 2) / ((n : ℝ) + 1) ^ ((1 - (0 : ℝ)) / 2))) *
      ‖a f k‖ ^ 2 := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hkn : 0 < (k : ℝ) + (n : ℝ) + 2 := by positivity
    have h1 : (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ)) ^ 2 = (k : ℝ) + (n : ℝ) + 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkn.le]; norm_num
    have h2 : (((k : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ ((1 + (0 : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]; congr 1; norm_num
    have h3 : (((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ 2 = ((n : ℝ) + 1) ^ ((1 - (0 : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; norm_num
    dsimp only [u]
    rw [mul_pow, mul_pow, inv_pow, div_pow, h1, h2, h3]
    norm_num [Real.rpow_one]
  have huv (f : DiskHardySpace 2) (n k : ℕ) :
      u f n k * v n k = ((k : ℝ) + (n : ℝ) + 2)⁻¹ * ‖a f k‖ := by
    have hk : 0 < ((k : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
    have hn : 0 < ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
    have hkn : 0 < (k : ℝ) + (n : ℝ) + 2 := by positivity
    have hsq : (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
        (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ = ((k : ℝ) + (n : ℝ) + 2)⁻¹ := by
      rw [← mul_inv, ← Real.rpow_add hkn]; norm_num [Real.rpow_one]
    dsimp only [u, v]
    calc (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
          (((k : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) * ‖a f k‖ *
          ((((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
            (((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((k : ℝ) + 1) ^ (1 / 4 : ℝ)))
        = ((((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ *
            (((k : ℝ) + (n : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹) *
          ((((k : ℝ) + 1) ^ (1 / 4 : ℝ) / ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) *
            (((n : ℝ) + 1) ^ (1 / 4 : ℝ) / ((k : ℝ) + 1) ^ (1 / 4 : ℝ))) * ‖a f k‖ := by ring
      _ = ((k : ℝ) + (n : ℝ) + 2)⁻¹ * 1 * ‖a f k‖ := by rw [hsq]; field_simp [hk.ne', hn.ne']
      _ = ((k : ℝ) + (n : ℝ) + 2)⁻¹ * ‖a f k‖ := by ring
  have hv_sum (n : ℕ) : Summable (fun k : ℕ ↦ (v n k) ^ 2) := by
    simpa only [hv_sq] using
      summable_schurWeightOne (θ := 1) (α := 0) (β := 0) zero_lt_one (by norm_num) (by norm_num) n
  have hv_bd (n : ℕ) : ∑' k : ℕ, (v n k) ^ 2 ≤ π := by
    have h1 : ∑' k : ℕ, (v n k) ^ 2 = schurWeightOne 1 0 0 n := by
      rw [schurWeightOne_def]; exact tsum_congr (hv_sq n)
    rw [h1]
    have h2 := schurWeightOne_le_of_one_le (θ := 1) (α := 0) (β := 0) le_rfl (by norm_num)
      (by norm_num) (by norm_num) n
    simp only [add_zero, sub_zero, neg_zero, Real.rpow_zero, mul_one, realBeta_half_half] at h2
    exact h2
  have hu_col_sum (f : DiskHardySpace 2) (k : ℕ) : Summable (fun n : ℕ ↦ (u f n k) ^ 2) := by
    simpa only [hu_sq] using
      (summable_schurWeightTwo (θ := 1) (α := 0) (β := 0) zero_lt_one (by norm_num)
        (by norm_num) k).mul_right (‖a f k‖ ^ 2)
  have hu_col_bd (f : DiskHardySpace 2) (k : ℕ) : ∑' n : ℕ, (u f n k) ^ 2 ≤ π * ‖a f k‖ ^ 2 := by
    have h1 : ∑' n : ℕ, (u f n k) ^ 2 = schurWeightTwo 1 0 0 k * ‖a f k‖ ^ 2 := by
      rw [schurWeightTwo_def, ← tsum_mul_right]; exact tsum_congr (hu_sq f · k)
    rw [h1]
    have h2 := schurWeightTwo_le_of_one_le (θ := 1) (α := 0) (β := 0) le_rfl (by norm_num)
      (by norm_num) (by norm_num) k
    simp only [add_zero, sub_zero, Real.rpow_zero, mul_one, realBeta_half_half] at h2
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hu_row_sum (f : DiskHardySpace 2) (n : ℕ) : Summable (fun k : ℕ ↦ (u f n k) ^ 2) := by
    have hle (k : ℕ) : (u f n k) ^ 2 ≤ ‖a f k‖ ^ 2 := by
      rw [hu_sq]
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hkn : (k : ℝ) + 1 ≤ (k : ℝ) + (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (((k : ℝ) + (n : ℝ) + 2 * (1 : ℝ)) ^ (1 + ((0 : ℝ) - 0) / 2))⁻¹ *
          (((k : ℝ) + 1) ^ ((1 + (0 : ℝ)) / 2) / ((n : ℝ) + 1) ^ ((1 - (0 : ℝ)) / 2)) ≤ 1 := by
        norm_num [Real.rpow_one]
        rw [← div_eq_inv_mul, div_le_one (by positivity), div_le_iff₀ (by positivity)]
        have hsqrt_k : ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (k : ℝ) + 1 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hsqrt_n : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
        nlinarith
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle (ha_sq_sum f)
  have huv_sum (f : DiskHardySpace 2) (n : ℕ) : Summable (fun k : ℕ ↦ u f n k * v n k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu_nn f n k) (hv_nn n k))
      (fun k ↦ by nlinarith [sq_nonneg (u f n k - v n k)])
      (((hu_row_sum f n).add (hv_sum n)).mul_left (1 / 2 : ℝ))
  have hrow (f : DiskHardySpace 2) (n : ℕ) :
      Summable (fun k : ℕ ↦ a f k / ((((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((huv_sum f n).mul_left 2)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), huv]
    have hkn : (k : ℝ) + (n : ℝ) + 2 ≤ 2 * ((k : ℝ) + (n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
    have hinv : (((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ))⁻¹ ≤ 2 * ((k : ℝ) + (n : ℝ) + 2)⁻¹ := by
      rw [Real.rpow_one, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [div_eq_inv_mul]
    calc (((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ))⁻¹ * ‖a f k‖
        ≤ (2 * ((k : ℝ) + (n : ℝ) + 2)⁻¹) * ‖a f k‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ = 2 * (((k : ℝ) + (n : ℝ) + 2)⁻¹ * ‖a f k‖) := by ring
  let b (f : DiskHardySpace 2) (n : ℕ) : ℂ :=
    ∑' k : ℕ, a f k / ((((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ)
  have hb_row_bd (f : DiskHardySpace 2) (n : ℕ) :
      ‖b f n‖ ^ 2 ≤ 4 * π * ∑' k : ℕ, (u f n k) ^ 2 := by
    have hnorm : ‖b f n‖ ≤ 2 * ∑' k : ℕ, u f n k * v n k := by
      calc ‖b f n‖ ≤ ∑' k : ℕ, ‖a f k / ((((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (hrow f n).norm
        _ ≤ ∑' k : ℕ, 2 * (u f n k * v n k) := by
            refine (hrow f n).norm.tsum_le_tsum (fun k ↦ ?_) ((huv_sum f n).mul_left 2)
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), huv]
            have hkn : (k : ℝ) + (n : ℝ) + 2 ≤ 2 * ((k : ℝ) + (n : ℝ) + 1) := by
              linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
            have hinv : (((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ))⁻¹ ≤ 2 * ((k : ℝ) + (n : ℝ) + 2)⁻¹ := by
              rw [Real.rpow_one, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
              linarith
            rw [div_eq_inv_mul]
            exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans_eq (by ring)
        _ = 2 * ∑' k : ℕ, u f n k * v n k := tsum_mul_left
    have hcs' := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (hu_nn f n) (hv_nn n) (by simpa only [Real.rpow_two] using hu_row_sum f n)
      (by simpa only [Real.rpow_two] using hv_sum n)
    simp only [Real.rpow_two, one_div] at hcs'
    have hcs_sq : (∑' k : ℕ, u f n k * v n k) ^ 2 ≤
        (∑' k : ℕ, (u f n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2) := by
      calc (∑' k : ℕ, u f n k * v n k) ^ 2
          ≤ ((∑' k : ℕ, (u f n k) ^ 2) ^ (2 : ℝ)⁻¹ * (∑' k : ℕ, (v n k) ^ 2) ^ (2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (tsum_nonneg fun k ↦ mul_nonneg (hu_nn f n k) (hv_nn n k)) hcs' 2
        _ = (∑' k : ℕ, (u f n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
              ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
    calc ‖b f n‖ ^ 2 ≤ (2 * ∑' k : ℕ, u f n k * v n k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 4 * (∑' k : ℕ, u f n k * v n k) ^ 2 := by ring
      _ ≤ 4 * ((∑' k : ℕ, (u f n k) ^ 2) * (∑' k : ℕ, (v n k) ^ 2)) := by gcongr
      _ ≤ 4 * ((∑' k : ℕ, (u f n k) ^ 2) * π) := by gcongr; exact hv_bd n
      _ = 4 * π * ∑' k : ℕ, (u f n k) ^ 2 := by ring
  have hb_fin (f : DiskHardySpace 2) (s : Finset ℕ) :
      ∑ n ∈ s, ‖b f n‖ ^ 2 ≤ (2 * π) ^ 2 * ‖f‖ ^ 2 := by
    calc ∑ n ∈ s, ‖b f n‖ ^ 2 ≤ ∑ n ∈ s, 4 * π * ∑' k : ℕ, (u f n k) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hb_row_bd f n
      _ = 4 * π * ∑ n ∈ s, ∑' k : ℕ, (u f n k) ^ 2 := by rw [Finset.mul_sum]
      _ = 4 * π * ∑' k : ℕ, ∑ n ∈ s, (u f n k) ^ 2 := by
          rw [Summable.tsum_finsetSum fun n _ ↦ hu_row_sum f n]
      _ ≤ 4 * π * ∑' k : ℕ, π * ‖a f k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            ((summable_sum fun n _ ↦ hu_row_sum f n).tsum_le_tsum (fun k ↦ ?_)
              ((ha_sq_sum f).mul_left π)) (by positivity)
          exact ((hu_col_sum f k).sum_le_tsum s fun n _ ↦ sq_nonneg _).trans (hu_col_bd f k)
      _ = (2 * π) ^ 2 * ‖f‖ ^ 2 := by rw [tsum_mul_left, ha_norm_sq f]; ring
  have hb_sum (f : DiskHardySpace 2) : Summable (fun n : ℕ ↦ ‖b f n‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) (hb_fin f)
  have hb_tsum_le (f : DiskHardySpace 2) : ∑' n : ℕ, ‖b f n‖ ^ 2 ≤ (2 * π) ^ 2 * ‖f‖ ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (hb_fin f)
  let mkDisk (f : DiskHardySpace 2) : DiskHardySpace 2 :=
    weightedHardyOneEquivDiskHardy
      ((Complex.WeightedHardySpace.weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm
        ⟨b f, memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hb_sum f)⟩)
  have hmkDisk_coeff (f : DiskHardySpace 2) (n : ℕ) : entireTaylorCoeff (mkDisk f) n = b f n := by
    dsimp only [mkDisk]
    rw [entireTaylorCoeff_weightedHardyOneEquivDiskHardy,
      Complex.WeightedHardySpace.coeff_weightedEll2Iso_symm]
    simp
  have hmkDisk_norm (f : DiskHardySpace 2) : ‖mkDisk f‖ ≤ 2 * π * ‖f‖ := by
    dsimp only [mkDisk]
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hsq : ‖(⟨b f, memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hb_sum f)⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 ≤ (2 * π * ‖f‖) ^ 2 := by
      have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
        (⟨b f, memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hb_sum f)⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
      rw [hlp, mul_pow]; exact hb_tsum_le f
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg f))]
    exact Real.sqrt_le_sqrt hsq
  let T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 :=
    LinearMap.mkContinuous
      { toFun := mkDisk
        map_add' := fun f g ↦ IsDiskHolomorphicSpace.eq_of_entireTaylorCoeff_eq fun n ↦ by
          rw [IsDiskHolomorphicSpace.entireTaylorCoeff_coe_add, hmkDisk_coeff, hmkDisk_coeff,
            hmkDisk_coeff]
          dsimp only [b, a]
          rw [← (hrow f n).tsum_add (hrow g n)]
          exact tsum_congr fun k ↦ by
            rw [IsDiskHolomorphicSpace.entireTaylorCoeff_coe_add, add_div]
        map_smul' := fun c f ↦ IsDiskHolomorphicSpace.eq_of_entireTaylorCoeff_eq fun n ↦ by
          rw [RingHom.id_apply, IsDiskHolomorphicSpace.entireTaylorCoeff_coe_smul, hmkDisk_coeff,
            hmkDisk_coeff]
          dsimp only [b, a]
          rw [← tsum_mul_left]
          exact tsum_congr fun k ↦ by
            rw [IsDiskHolomorphicSpace.entireTaylorCoeff_coe_smul, mul_div_assoc] }
      (2 * π) hmkDisk_norm
  rw [isBoundedDiskHilbertTypeOp_iff]
  refine ⟨T, fun f n ↦ ?_⟩
  change HasSum (fun k : ℕ ↦ a f k / ((((k : ℝ) + (n : ℝ) + 1) ^ (1 : ℝ) : ℝ) : ℂ))
    (entireTaylorCoeff (mkDisk f) n)
  rw [hmkDisk_coeff]
  exact (hrow f n).hasSum

end Papers.arxiv_2205_05210
