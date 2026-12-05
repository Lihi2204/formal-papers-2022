module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03312.RiemannianSum
public import Papers.arxiv_2207_03312.TransitionDensity

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Specific Relative Entropy Between Martingale Diffusions on the Line

This module proves the existence and closed-form representation of the specific relative entropy
between uniformly elliptic bounded-$C^2$ martingale diffusions on `[0, 1]` under standard Lean
axioms, together with its canonical path-space form, Gantert's Wiener-measure specialization, and
an explicit non-Gaussian intended-domain positivity witness:

1. **One-step kernel KL divergence**: `log_martingaleTransitionDensity_div_bounds`,
   `diffKernel_eq_withDensity_div`, `diffKernel_absolutelyContinuous`, `rnDeriv_diffKernel`,
   `llr_diffKernel_ae_eq`, `integrable_log_martingaleTransitionDensity_div_diffKernel`, and
   `klDiv_diffKernel_eq_ofReal_integral`.
2. **Markov relative entropy tensorization on uniform grids**:
   `gridRelEntr_canonicalDiffLaw_eq_ofReal_sum`, `gridRelEntr_canonicalDiffLaw_ne_top`,
   `canonicalDiffLaw_trim_ac_and_integrable_llr`, `toReal_gridRelEntr_canonicalDiffLaw`, and
   `toReal_gridRelEntr_of_solvesMartingaleDiffSDE`.
3. **Telescoping sandwich and specific relative entropy formula**:
   `integral_log_transition_ratio_bounds`, `inv_mul_toReal_gridRelEntr_bounds`,
   `specificRelEntr_canonicalDiffLaw_eq`, `tendsto_inv_mul_toReal_gridRelEntr_canonicalDiffLaw`,
   `hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE`,
   `specificRelEntr_of_solvesMartingaleDiffSDE`,
   `specificRelEntr_canonicalDiffLaw_stdWienerMeasure`, and
   `exists_nonconstant_pos_specificRelEntr_stdWienerMeasure`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Theorem 1 and Equation (1) (ll. 112–125):
    `hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE`,
    `specificRelEntr_of_solvesMartingaleDiffSDE`, `specificRelEntr_canonicalDiffLaw_eq`,
    `tendsto_inv_mul_toReal_gridRelEntr_canonicalDiffLaw`.
  * Gantert's $\eta \equiv 1$ Wiener-measure specialization (ll. 132–134):
    `specificRelEntr_canonicalDiffLaw_stdWienerMeasure`,
    `exists_nonconstant_pos_specificRelEntr_stdWienerMeasure`.
  * Section 2 proof of Theorem 1 (ll. 272–385), including Equation (7) (ll. 288–291) and
    Equation (8) (ll. 294–300): `log_martingaleTransitionDensity_div_bounds`,
    `klDiv_diffKernel_eq_ofReal_integral`, `gridRelEntr_canonicalDiffLaw_ne_top`,
    `toReal_gridRelEntr_canonicalDiffLaw`, `toReal_gridRelEntr_of_solvesMartingaleDiffSDE`,
    `integral_log_transition_ratio_bounds`, `inv_mul_toReal_gridRelEntr_bounds`.
-/

public section

namespace Papers.arxiv_2207_03312

open InformationTheory ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

private abbrev transLogRatio (σ η : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  Real.log (martingaleTransitionDensity σ t x y / martingaleTransitionDensity η t x y)

/-! ### 1. Pointwise log-ratio bounds and one-step kernel KL divergence -/

section OneStepKernelKL

/-- Two-sided non-asymptotic bounds on $\log(q(t, x, y) / p(t, x, y))$ for $t \in (0, 1]$ under
`IsRegDiffCoeffPair δ L σ η` with constant `densityUpperConst δ L + densityLowerConst δ L`. -/
theorem log_martingaleTransitionDensity_div_bounds {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    let C := densityUpperConst δ L + densityLowerConst δ L
    let base := (1 / 2 : ℝ) * Real.log ((σ x * η y) / (σ y * η x)) - Real.log (σ y / η y) -
      lampertiDist σ x y ^ 2 / (2 * t) + lampertiDist η x y ^ 2 / (2 * t)
    (-(C * t) + base ≤
        Real.log (martingaleTransitionDensity σ t x y / martingaleTransitionDensity η t x y)) ∧
      Real.log (martingaleTransitionDensity σ t x y / martingaleTransitionDensity η t x y) ≤
        C * t + base := by
  intro C base; obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h; have ht0 := ht.1
  have hct : 0 < 1 / Real.sqrt (2 * Real.pi * t) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht0))
  let Lκ (κ : ℝ → ℝ) : ℝ := Real.log (1 / Real.sqrt (2 * Real.pi * t)) +
    (1 / 2 : ℝ) * (Real.log (κ x) - Real.log (κ y)) - Real.log (κ y) -
    lampertiDist κ x y ^ 2 / (2 * t)
  have hsingle {κ : ℝ → ℝ} (hκ : IsBoundedC2Coeff δ L κ) :
      -densityLowerConst δ L * t + Lκ κ ≤ Real.log (martingaleTransitionDensity κ t x y) ∧
        Real.log (martingaleTransitionDensity κ t x y) ≤ densityUpperConst δ L * t + Lκ κ := by
    obtain ⟨hlo, hhi⟩ := martingaleTransitionDensity_bounds hκ ht x y
    have hκx := hκ.pos x; have hκy := hκ.pos y
    have hpos := martingaleTransitionDensity_pos hκ ht x y
    have hlog_rhs (a : ℝ) : Real.log (Real.exp a * (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.sqrt (κ x / κ y) * (1 / κ y) * Real.exp (-lampertiDist κ x y ^ 2 / (2 * t))) =
        a + Lκ κ := by
      have hsr : 0 < Real.sqrt (κ x / κ y) := Real.sqrt_pos.mpr (div_pos hκx hκy)
      have hinv : 0 < 1 / κ y := div_pos zero_lt_one hκy
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hinv.ne',
        Real.log_mul (by positivity) hsr.ne', Real.log_mul (Real.exp_pos _).ne' hct.ne',
        Real.log_exp, Real.log_sqrt (div_pos hκx hκy).le, Real.log_div hκx.ne' hκy.ne',
        one_div (κ y), Real.log_inv, Real.log_exp]; dsimp only [Lκ]; ring
    exact ⟨(hlog_rhs _).symm.trans_le (Real.log_le_log (by positivity) hlo),
      (Real.log_le_log hpos hhi).trans_eq (hlog_rhs _)⟩
  obtain ⟨hq_lo, hq_hi⟩ := hsingle hσ; obtain ⟨hp_lo, hp_hi⟩ := hsingle hη
  have hσx := hσ.pos x; have hσy := hσ.pos y; have hηx := hη.pos x; have hηy := hη.pos y
  have hbase_eq : Lκ σ - Lκ η = base := by
    dsimp only [Lκ, base]; rw [Real.log_div (mul_pos hσx hηy).ne' (mul_pos hσy hηx).ne',
      Real.log_mul hσx.ne' hηy.ne', Real.log_mul hσy.ne' hηx.ne', Real.log_div hσy.ne' hηy.ne']
    ring
  rw [Real.log_div (martingaleTransitionDensity_pos hσ ht x y).ne'
    (martingaleTransitionDensity_pos hη ht x y).ne']; dsimp only [C]; constructor <;> linarith

private lemma abs_transLogRatio_le {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    |transLogRatio σ η t x y| ≤
      ((densityUpperConst δ L + densityLowerConst δ L) * t + 4 * |Real.log δ|) +
        (1 / (t * δ ^ 2)) * (x - y) ^ 2 := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  obtain ⟨hlo, hhi⟩ := log_martingaleTransitionDensity_div_bounds h ht x y
  have hδ := hσ.delta_pos; have ht0 := ht.1
  have hd_step {κ : ℝ → ℝ} (hκ : IsBoundedC2Coeff δ L κ) :
      lampertiDist κ x y ^ 2 / (2 * t) ≤ (1 / (2 * t * δ ^ 2)) * (x - y) ^ 2 := by
    have hsq := pow_le_pow_left₀ (lampertiDist_nonneg κ x y)
      (lampertiDist_bounds_of_isBoundedC2Coeff hκ x y).2 2
    rw [mul_pow, sq_abs] at hsq
    exact (div_le_div_of_nonneg_right hsq (mul_pos two_pos ht0).le).trans_eq
      (by field_simp [hδ.ne', ht0.ne'])
  have hsum_d : (1 / (2 * t * δ ^ 2)) * (x - y) ^ 2 + (1 / (2 * t * δ ^ 2)) * (x - y) ^ 2 =
      (1 / (t * δ ^ 2)) * (x - y) ^ 2 := by field_simp [hδ.ne', ht0.ne']; ring
  change |Real.log (martingaleTransitionDensity σ t x y / martingaleTransitionDensity η t x y)| ≤ _
  rw [abs_le]; constructor <;>
    linarith [hd_step hσ, hd_step hη, abs_log_cross_ratio_le_of_isRegDiffCoeffPair h x y,
      abs_log_div_le_of_isRegDiffCoeffPair h y y,
      neg_abs_le (Real.log ((σ x * η y) / (σ y * η x))),
      le_abs_self (Real.log ((σ x * η y) / (σ y * η x))),
      neg_abs_le (Real.log (σ y / η y)), le_abs_self (Real.log (σ y / η y)),
      div_nonneg (sq_nonneg (lampertiDist σ x y)) (mul_pos two_pos ht0).le,
      div_nonneg (sq_nonneg (lampertiDist η x y)) (mul_pos two_pos ht0).le]

private lemma measurable_ofReal_transRatio (σ η : ℝ → ℝ) (t x : ℝ) :
    Measurable (fun y ↦ ENNReal.ofReal
      (martingaleTransitionDensity σ t x y / martingaleTransitionDensity η t x y)) :=
  (Measurable.div (measurable_martingaleTransitionDensity σ t x)
    (measurable_martingaleTransitionDensity η t x)).ennreal_ofReal

/-- Explicit Radon–Nikodym `withDensity` representation of `diffKernel σ t x` with respect to
`diffKernel η t x` for `0 < (t : ℝ)`. -/
theorem diffKernel_eq_withDensity_div {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    diffKernel σ t x = (diffKernel η t x).withDensity (fun y ↦ ENNReal.ofReal
      (martingaleTransitionDensity σ (t : ℝ) x y / martingaleTransitionDensity η (t : ℝ) x y)) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  rw [diffKernel_eq_withDensity hσ ht0 x, diffKernel_eq_withDensity hη ht0 x,
    ← MeasureTheory.withDensity_mul volume
      (measurable_martingaleTransitionDensity η (t : ℝ) x).ennreal_ofReal
      (measurable_ofReal_transRatio σ η (t : ℝ) x)]
  congr 1; ext y
  have hp_pos := martingaleTransitionDensity_pos hη ⟨ht0, unitInterval.le_one t⟩ x y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']

/-- Mutual one-step absolute continuity `diffKernel σ t x ≪ diffKernel η t x` for `0 < (t : ℝ)`. -/
theorem diffKernel_absolutelyContinuous {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    diffKernel σ t x ≪ diffKernel η t x := by
  rw [diffKernel_eq_withDensity_div h ht0 x]; exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere formula for the Radon–Nikodym derivative of `diffKernel σ t x` with respect
to `diffKernel η t x` when `0 < (t : ℝ)`. -/
theorem rnDeriv_diffKernel {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    (diffKernel σ t x).rnDeriv (diffKernel η t x) =ᵐ[diffKernel η t x] fun y ↦ ENNReal.ofReal
      (martingaleTransitionDensity σ (t : ℝ) x y / martingaleTransitionDensity η (t : ℝ) x y) := by
  conv_lhs => rw [diffKernel_eq_withDensity_div h ht0 x]
  exact Measure.rnDeriv_withDensity (diffKernel η t x) (measurable_ofReal_transRatio σ η (t : ℝ) x)

/-- Almost-everywhere identification of `llr (diffKernel σ t x) (diffKernel η t x)` under both
`diffKernel η t x` and `diffKernel σ t x`. -/
theorem llr_diffKernel_ae_eq {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    (llr (diffKernel σ t x) (diffKernel η t x) =ᵐ[diffKernel η t x] fun y ↦ Real.log
        (martingaleTransitionDensity σ (t : ℝ) x y /
          martingaleTransitionDensity η (t : ℝ) x y)) ∧
      (llr (diffKernel σ t x) (diffKernel η t x) =ᵐ[diffKernel σ t x] fun y ↦ Real.log
        (martingaleTransitionDensity σ (t : ℝ) x y /
          martingaleTransitionDensity η (t : ℝ) x y)) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have ht_mem : (t : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, unitInterval.le_one t⟩
  have hae_η : llr (diffKernel σ t x) (diffKernel η t x) =ᵐ[diffKernel η t x]
      fun y ↦ transLogRatio σ η (t : ℝ) x y := by
    filter_upwards [rnDeriv_diffKernel h ht0 x] with y hy; rw [llr_def]; dsimp only
    rw [hy, ENNReal.toReal_ofReal (div_pos (martingaleTransitionDensity_pos hσ ht_mem x y)
      (martingaleTransitionDensity_pos hη ht_mem x y)).le]
  exact ⟨hae_η, (diffKernel_absolutelyContinuous h ht0 x).ae_eq hae_η⟩

private lemma integrable_sq_sub_diffKernel {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (t : unitInterval) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (x - y) ^ 2) (diffKernel σ t x) := by
  have hc : Continuous (fun y : ℝ ↦ (x - y) ^ 2) := ((continuous_const).sub continuous_id).pow 2
  rw [diffKernel_apply hσ t x,
    integrable_map_measure hc.aestronglyMeasurable (measurable_coordProc t).aemeasurable]
  refine (integrable_lampertiDist_sq_canonicalDiffLaw hσ isBoundedC2Coeff_const_one x 0 t).congr ?_
  filter_upwards [ae_coordProc_zero_canonicalDiffLaw hσ x] with γ hγ0
  rw [lampertiDist_const_one, sq_abs, hγ0, Function.comp_apply, coordProc_apply]

/-- Integrability of $y \mapsto \log(q(t, x, y) / p(t, x, y))$ under `diffKernel σ t x` for
`0 < (t : ℝ)`. -/
theorem integrable_log_martingaleTransitionDensity_div_diffKernel {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    Integrable (fun y ↦ Real.log
      (martingaleTransitionDensity σ (t : ℝ) x y / martingaleTransitionDensity η (t : ℝ) x y))
      (diffKernel σ t x) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have ht_mem : (t : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, unitInterval.le_one t⟩
  have hcont : Continuous (transLogRatio σ η (t : ℝ) x) :=
    ((continuous_martingaleTransitionDensity σ (t : ℝ) x).div
      (continuous_martingaleTransitionDensity η (t : ℝ) x) fun y ↦
        (martingaleTransitionDensity_pos hη ht_mem x y).ne').log fun y ↦
      (div_pos (martingaleTransitionDensity_pos hσ ht_mem x y)
        (martingaleTransitionDensity_pos hη ht_mem x y)).ne'
  refine ((integrable_const ((densityUpperConst δ L + densityLowerConst δ L) * (t : ℝ) +
      4 * |Real.log δ|)).add ((integrable_sq_sub_diffKernel hσ t x).const_mul
        (1 / ((t : ℝ) * δ ^ 2)))).mono' hcont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_transLogRatio_le h ht_mem x y

/-- Exact one-step kernel relative entropy representation, finiteness, and nonnegativity of the
expected log-transition-density ratio for `0 < (t : ℝ)`. -/
theorem klDiv_diffKernel_eq_ofReal_integral {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : unitInterval} (ht0 : 0 < (t : ℝ)) (x : ℝ) :
    klDiv (diffKernel σ t x) (diffKernel η t x) =
        ENNReal.ofReal (∫ y, Real.log
          (martingaleTransitionDensity σ (t : ℝ) x y / martingaleTransitionDensity η (t : ℝ) x y)
          ∂(diffKernel σ t x)) ∧
      klDiv (diffKernel σ t x) (diffKernel η t x) < ⊤ ∧
      0 ≤ ∫ y, Real.log
        (martingaleTransitionDensity σ (t : ℝ) x y / martingaleTransitionDensity η (t : ℝ) x y)
        ∂(diffKernel σ t x) := by
  have hac := diffKernel_absolutelyContinuous h ht0 x
  have hllr := (llr_diffKernel_ae_eq h ht0 x).2
  have hint_llr := (integrable_log_martingaleTransitionDensity_div_diffKernel h ht0 x).congr
    hllr.symm
  have hint_eq := integral_congr_ae hllr
  have hnn := integral_llr_add_sub_measure_univ_nonneg hac hint_llr
  have hkl := klDiv_of_ac_of_integrable hac hint_llr
  simp only [probReal_univ, add_sub_cancel_right, hint_eq] at hnn hkl
  exact ⟨hkl, hkl ▸ ENNReal.ofReal_lt_top, hnn⟩

end OneStepKernelKL

/-! ### 2. Markov relative entropy tensorization on uniform grids -/

section GridKLTensorization

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  conv_lhs => rw [← hμ, ← hν]
  exact klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma gridTime_one_coe {n : ℕ} (hn : 1 ≤ n) :
    ((gridTime n 1 : unitInterval) : ℝ) = (n : ℝ)⁻¹ := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hval : ((1 : Fin (n + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)
  rw [gridTime_coe_of_ne_zero hn0, hval, Nat.cast_one, one_div]

private lemma continuous_transLogRatio_prod {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Continuous (fun p : ℝ × ℝ ↦ transLogRatio σ η t p.1 p.2) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  exact ((continuous_martingaleTransitionDensity_prod σ t).div
    (continuous_martingaleTransitionDensity_prod η t) fun p ↦
      (martingaleTransitionDensity_pos hη ht p.1 p.2).ne').log fun p ↦
    (div_pos (martingaleTransitionDensity_pos hσ ht p.1 p.2)
      (martingaleTransitionDensity_pos hη ht p.1 p.2)).ne'

/-- Integrability of single-step transition log-ratios along `canonicalDiffLaw σ x` for
`t ∈ (0, 1]`. -/
theorem integrable_log_transition_ratio_canonicalDiffLaw {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (u v : unitInterval) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦
      Real.log (martingaleTransitionDensity σ t (γ u) (γ v) /
        martingaleTransitionDensity η t (γ u) (γ v))) (canonicalDiffLaw σ x) := by
  obtain ⟨hσ, _⟩ := isRegDiffCoeffPair_iff.mp h
  have hcont := (continuous_transLogRatio_prod h ht).comp
    ((continuous_coordProc u).prodMk (continuous_coordProc v))
  let A := (densityUpperConst δ L + densityLowerConst δ L) * t + 4 * |Real.log δ|
  let B := 1 / (t * δ ^ 2)
  have hsq : Integrable (fun γ : C(unitInterval, ℝ) ↦ (γ u - γ v) ^ 2) (canonicalDiffLaw σ x) :=
    (integrable_lampertiDist_sq_canonicalDiffLaw hσ isBoundedC2Coeff_const_one x u v).congr
      (.of_forall fun γ ↦ by dsimp only; rw [lampertiDist_const_one, sq_abs])
  refine ((integrable_const A).add (hsq.const_mul B)).mono' hcont.aestronglyMeasurable
    (.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_transLogRatio_le h ht (γ u) (γ v)

private lemma lintegral_klDiv_diffKernel_gridStep {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    let Qx := canonicalDiffLaw σ x
    (∫⁻ x₀, klDiv (diffKernel σ (gridTime n 1) x₀) (diffKernel η (gridTime n 1) x₀)
        ∂(Qx.map (coordProc (gridTime n k.castSucc)))) =
      ENNReal.ofReal (∫ γ, transLogRatio σ η (n : ℝ)⁻¹
        (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ∂Qx) ∧
    0 ≤ ∫ γ, transLogRatio σ η (n : ℝ)⁻¹
      (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ∂Qx := by
  intro Qx
  obtain ⟨hσ, _⟩ := isRegDiffCoeffPair_iff.mp h
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_coe := gridTime_one_coe hn
  have ht0 : 0 < ((gridTime n 1 : unitInterval) : ℝ) := by rw [ht_coe]; exact inv_pos.mpr hnr_pos
  have ht_mem : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hnr_pos, inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ transLogRatio σ η (n : ℝ)⁻¹ p.1 p.2
  have hφ_cont := continuous_transLogRatio_prod h ht_mem
  let pairMap : C(unitInterval, ℝ) → ℝ × ℝ :=
    fun γ ↦ (γ (gridTime n k.castSucc), γ (gridTime n k.succ))
  have hpair_meas : Measurable pairMap := (measurable_coordProc _).prodMk (measurable_coordProc _)
  let μk := Qx.map (coordProc (gridTime n k.castSucc))
  have hpair_law : Qx.map pairMap = μk ⊗ₘ diffKernel σ (gridTime n 1) :=
    canonicalDiffLaw_map_gridPair_eq_compProd hσ x k
  have hint_Qx : Integrable (fun γ ↦ φ (pairMap γ)) Qx :=
    integrable_log_transition_ratio_canonicalDiffLaw h x ht_mem
      (gridTime n k.castSucc) (gridTime n k.succ)
  have hint_prod : Integrable φ (μk ⊗ₘ diffKernel σ (gridTime n 1)) := by
    rw [← hpair_law]
    exact (integrable_map_measure hφ_cont.aestronglyMeasurable hpair_meas.aemeasurable).mpr hint_Qx
  let g : ℝ → ℝ := fun x₀ ↦ ∫ y, φ (x₀, y) ∂(diffKernel σ (gridTime n 1) x₀)
  have hkl_x₀ : ∀ x₀ : ℝ,
      klDiv (diffKernel σ (gridTime n 1) x₀) (diffKernel η (gridTime n 1) x₀) =
        ENNReal.ofReal (g x₀) ∧ 0 ≤ g x₀ := fun x₀ ↦ by
    obtain ⟨heq, -, hnn⟩ := klDiv_diffKernel_eq_ofReal_integral h ht0 x₀
    simp only [ht_coe] at heq hnn; exact ⟨heq, hnn⟩
  have hg_meas : Measurable g := by
    have heq : g = fun x₀ ↦
        (klDiv (diffKernel σ (gridTime n 1) x₀) (diffKernel η (gridTime n 1) x₀)).toReal := by
      ext x₀; rw [(hkl_x₀ x₀).1, ENNReal.toReal_ofReal (hkl_x₀ x₀).2]
    rw [heq]
    exact (Kernel.measurable_klDiv (diffKernel σ (gridTime n 1))
      (diffKernel η (gridTime n 1))).ennreal_toReal
  have hg_int : Integrable g μk :=
    (((Measure.integrable_compProd_iff hφ_cont.aestronglyMeasurable).mp hint_prod).2).mono'
      hg_meas.aestronglyMeasurable (.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  have hlint : (∫⁻ x₀, klDiv (diffKernel σ (gridTime n 1) x₀) (diffKernel η (gridTime n 1) x₀)
      ∂μk) = ENNReal.ofReal (∫ x₀, g x₀ ∂μk) := by
    simp_rw [fun x₀ ↦ (hkl_x₀ x₀).1]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun x₀ ↦ (hkl_x₀ x₀).2)).symm
  have hint_eq : ∫ x₀, g x₀ ∂μk = ∫ γ, φ (pairMap γ) ∂Qx := by
    rw [← Measure.integral_compProd hint_prod, ← hpair_law,
      integral_map hpair_meas.aemeasurable hφ_cont.aestronglyMeasurable]
  rw [hlint, hint_eq]
  exact ⟨rfl, hint_eq ▸ integral_nonneg fun x₀ ↦ (hkl_x₀ x₀).2⟩

private lemma klDiv_map_gridPrefixEval_eq_ofReal_sum {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ n),
      klDiv ((canonicalDiffLaw σ x).map (gridPrefixEval n m hm))
          ((canonicalDiffLaw η x).map (gridPrefixEval n m hm)) =
        ENNReal.ofReal (∑ j : Fin m, ∫ γ, transLogRatio σ η (n : ℝ)⁻¹
          (γ (gridTime n (Fin.castLE hm j).castSucc)) (γ (gridTime n (Fin.castLE hm j).succ))
          ∂(canonicalDiffLaw σ x)) ∧
      0 ≤ ∑ j : Fin m, ∫ γ, transLogRatio σ η (n : ℝ)⁻¹
        (γ (gridTime n (Fin.castLE hm j).castSucc)) (γ (gridTime n (Fin.castLE hm j).succ))
        ∂(canonicalDiffLaw σ x) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  intro m; induction m with
  | zero =>
    intro hm
    rw [canonicalDiffLaw_map_gridPrefix_zero hσ x n, canonicalDiffLaw_map_gridPrefix_zero hη x n,
      klDiv_self]; simp
  | succ m ih =>
    intro hm
    let hm₀ : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨hkl_m, hnn_m⟩ := ih hm₀
    let Qx := canonicalDiffLaw σ x; let Px := canonicalDiffLaw η x
    let μm := Qx.map (gridPrefixEval n m hm₀); let νm := Px.map (gridPrefixEval n m hm₀)
    let last_m : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ v (Fin.last m)
    have hlast_m : Measurable last_m := measurable_pi_apply (Fin.last m)
    have : IsFiniteMeasure μm := Measure.isFiniteMeasure_map Qx _
    have : IsFiniteMeasure νm := Measure.isFiniteMeasure_map Px _
    have : IsFiniteMeasure (Qx.map (gridPrefixEval n (m + 1) hm)) :=
      Measure.isFiniteMeasure_map Qx _
    have : IsFiniteMeasure (Px.map (gridPrefixEval n (m + 1) hm)) :=
      Measure.isFiniteMeasure_map Px _
    have hstep_kl :
        klDiv (Qx.map (gridPrefixEval n (m + 1) hm)) (Px.map (gridPrefixEval n (m + 1) hm)) =
          klDiv μm νm + ∫⁻ v, klDiv (diffKernel σ (gridTime n 1) (last_m v))
            (diffKernel η (gridTime n 1) (last_m v)) ∂μm := by
      rw [← klDiv_map_measurableEquiv (finSnocMeasEquiv (m + 1)),
        canonicalDiffLaw_map_gridPrefix_snoc hσ x hm, canonicalDiffLaw_map_gridPrefix_snoc hη x hm,
        TauCeti.klDiv_compProd_eq_add_lintegral]
      simp only [Kernel.comap_apply]; rfl
    let km : Fin n := ⟨m, hm⟩
    have hmap_last : μm.map last_m = Qx.map (coordProc (gridTime n km.castSucc)) := by
      dsimp only [μm]; rw [Measure.map_map hlast_m (measurable_gridPrefixEval n m hm₀)]; rfl
    have hlint_eq :
        (∫⁻ v, klDiv (diffKernel σ (gridTime n 1) (last_m v))
            (diffKernel η (gridTime n 1) (last_m v)) ∂μm) =
          ∫⁻ x₀, klDiv (diffKernel σ (gridTime n 1) x₀) (diffKernel η (gridTime n 1) x₀)
            ∂(Qx.map (coordProc (gridTime n km.castSucc))) := by
      rw [← hmap_last, lintegral_map
        (Kernel.measurable_klDiv (diffKernel σ (gridTime n 1)) (diffKernel η (gridTime n 1)))
        hlast_m]
    obtain ⟨hstep_int, hstep_nn⟩ := lintegral_klDiv_diffKernel_gridStep h x hn km
    have hsum_split :
        (∑ j : Fin (m + 1), ∫ γ, transLogRatio σ η (n : ℝ)⁻¹
          (γ (gridTime n (Fin.castLE hm j).castSucc)) (γ (gridTime n (Fin.castLE hm j).succ))
          ∂Qx) =
        (∑ j : Fin m, ∫ γ, transLogRatio σ η (n : ℝ)⁻¹
          (γ (gridTime n (Fin.castLE hm₀ j).castSucc)) (γ (gridTime n (Fin.castLE hm₀ j).succ))
          ∂Qx) +
        ∫ γ, transLogRatio σ η (n : ℝ)⁻¹ (γ (gridTime n km.castSucc)) (γ (gridTime n km.succ))
          ∂Qx := by rw [Fin.sum_univ_castSucc]; rfl
    rw [hstep_kl, hlint_eq, hkl_m, hstep_int, hsum_split, ← ENNReal.ofReal_add hnn_m hstep_nn]
    exact ⟨rfl, add_nonneg hnn_m hstep_nn⟩

/-- Exact `ℝ≥0∞` Markov tensorization formula for `gridRelEntr n` between `canonicalDiffLaw σ x`
and `canonicalDiffLaw η x` for `1 ≤ n`. -/
theorem gridRelEntr_canonicalDiffLaw_eq_ofReal_sum {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gridRelEntr n (canonicalDiffLaw σ x) (canonicalDiffLaw η x) =
      ENNReal.ofReal (∑ k : Fin n, ∫ γ, Real.log
        (martingaleTransitionDensity σ (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) /
          martingaleTransitionDensity η (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ))) ∂(canonicalDiffLaw σ x)) := by
  rw [gridRelEntr_eq_klDiv_map_gridEval, ← gridPrefixEval_self n]
  exact (klDiv_map_gridPrefixEval_eq_ofReal_sum h x hn n le_rfl).1

/-- Finiteness of the grid-restricted relative entropy `gridRelEntr n` between
`canonicalDiffLaw σ x` and `canonicalDiffLaw η x` for every `1 ≤ n`. -/
theorem gridRelEntr_canonicalDiffLaw_ne_top {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    gridRelEntr n (canonicalDiffLaw σ x) (canonicalDiffLaw η x) ≠ ⊤ := by
  rw [gridRelEntr_canonicalDiffLaw_eq_ofReal_sum h x hn]; exact ENNReal.ofReal_ne_top

/-- Absolute continuity and log-likelihood integrability of the trimmed measures on `gridSigmaAlg n`
for `canonicalDiffLaw σ x` and `canonicalDiffLaw η x` (`1 ≤ n`). -/
theorem canonicalDiffLaw_trim_ac_and_integrable_llr {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (canonicalDiffLaw σ x).trim (gridSigmaAlg_le n) ≪
        (canonicalDiffLaw η x).trim (gridSigmaAlg_le n) ∧
      Integrable (llr ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le n))
        ((canonicalDiffLaw η x).trim (gridSigmaAlg_le n)))
        ((canonicalDiffLaw σ x).trim (gridSigmaAlg_le n)) := by
  have hfin := gridRelEntr_canonicalDiffLaw_ne_top h x hn
  rw [gridRelEntr_def] at hfin; exact klDiv_ne_top_iff.mp hfin

/-- Real-valued Markov tensorization identity for `gridRelEntr n` on `canonicalDiffLaw`
(`1 ≤ n`). -/
theorem toReal_gridRelEntr_canonicalDiffLaw {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (gridRelEntr n (canonicalDiffLaw σ x) (canonicalDiffLaw η x)).toReal =
      ∑ k : Fin n, ∫ γ, Real.log
        (martingaleTransitionDensity σ (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) /
          martingaleTransitionDensity η (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ))) ∂(canonicalDiffLaw σ x) := by
  obtain ⟨heq, hnn⟩ := klDiv_map_gridPrefixEval_eq_ofReal_sum h x hn n le_rfl
  rw [gridRelEntr_eq_klDiv_map_gridEval, ← gridPrefixEval_self n, heq, ENNReal.toReal_ofReal hnn]
  rfl

/-- Filtered-process Markov tensorization identity for `gridRelEntr n` between any solutions `M`
and `N` of `SolvesMartingaleDiffSDE` started at `x` (`1 ≤ n`). -/
theorem toReal_gridRelEntr_of_solvesMartingaleDiffSDE
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {S : Measure Ω} {S' : Measure Ω'}
    {hB : IsFilteredPreBrownianReal ℱ B S} {hB' : IsFilteredPreBrownianReal ℱ' B' S'}
    {δ L : ℝ} {σ η : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω' → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (hN : SolvesMartingaleDiffSDE ℱ' B' S' hB' η x N) {n : ℕ} (hn : 1 ≤ n) :
    (gridRelEntr n (processUnitLaw S M) (processUnitLaw S' N)).toReal =
      ∑ k : Fin n, ∫ ω, Real.log
        (martingaleTransitionDensity σ (n : ℝ)⁻¹
            (M (unitInterval.toNNReal (gridTime n k.castSucc)) ω)
            (M (unitInterval.toNNReal (gridTime n k.succ)) ω) /
          martingaleTransitionDensity η (n : ℝ)⁻¹
            (M (unitInterval.toNNReal (gridTime n k.castSucc)) ω)
            (M (unitInterval.toNNReal (gridTime n k.succ)) ω)) ∂S := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have ht_mem : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (Nat.cast_pos.mpr hn), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  have hφ_cont := continuous_transLogRatio_prod h ht_mem
  rw [hM.processUnitLaw_eq_canonicalDiffLaw hσ, hN.processUnitLaw_eq_canonicalDiffLaw hη,
    toReal_gridRelEntr_canonicalDiffLaw h x hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc_k : Continuous (fun γ : C(unitInterval, ℝ) ↦
      transLogRatio σ η (n : ℝ)⁻¹ (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ))) :=
    hφ_cont.comp ((continuous_coordProc _).prodMk (continuous_coordProc _))
  rw [← hM.processUnitLaw_eq_canonicalDiffLaw hσ, integral_processUnitLaw S hM.ae_continuous
    (fun r ↦ ((hM.adapted r).mono (ℱ.le r) le_rfl).aemeasurable) hc_k.aestronglyMeasurable]
  exact integral_congr_ae (hM.ae_continuous.mono fun ω hcω ↦ by
    dsimp only
    rw [aeUnitIntervalRestrict_apply_toNNReal hcω, aeUnitIntervalRestrict_apply_toNNReal hcω])

end GridKLTensorization

/-! ### 3. Telescoping sandwich and specific relative entropy closed-form formula -/

section SpecificRelEntrFormula

/-- Single-step expectation sandwich on $\mathbb{E}[\log(q(1/n, X_{k/n}, X_{(k+1)/n}) /
p(1/n, X_{k/n}, X_{(k+1)/n}))]$ under `canonicalDiffLaw σ x` for `1 ≤ n`. -/
theorem integral_log_transition_ratio_bounds {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    let Qx := canonicalDiffLaw σ x
    let C := densityUpperConst δ L + densityLowerConst δ L
    let stepMean :=
      (1 / 2 : ℝ) * ∫ γ, Real.log
          ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
            (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) ∂Qx -
        (∫ γ, Real.log (σ (γ (gridTime n k.succ)) / η (γ (gridTime n k.succ))) ∂Qx) -
        ((n : ℝ) / 2) *
          (∫ γ, lampertiDist σ (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2 ∂Qx) +
        ((n : ℝ) / 2) *
          (∫ γ, lampertiDist η (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2 ∂Qx)
    (-(C / n) + stepMean ≤ ∫ γ, Real.log
        (martingaleTransitionDensity σ (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) /
          martingaleTransitionDensity η (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ))) ∂Qx) ∧
      (∫ γ, Real.log
        (martingaleTransitionDensity σ (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) /
          martingaleTransitionDensity η (n : ℝ)⁻¹ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ))) ∂Qx) ≤ C / n + stepMean := by
  intro Qx C stepMean
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_mem : (n : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hnr_pos, inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  let u := gridTime n k.castSucc; let v := gridTime n k.succ
  let g₁ : C(unitInterval, ℝ) → ℝ :=
    fun γ ↦ (1 / 2 : ℝ) * Real.log ((σ (γ u) * η (γ v)) / (σ (γ v) * η (γ u)))
  let g₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ Real.log (σ (γ v) / η (γ v))
  let g₃ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((n : ℝ) / 2) * lampertiDist σ (γ u) (γ v) ^ 2
  let g₄ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((n : ℝ) / 2) * lampertiDist η (γ u) (γ v) ^ 2
  let gBase : C(unitInterval, ℝ) → ℝ := fun γ ↦ g₁ γ - g₂ γ - g₃ γ + g₄ γ
  have hi₁ : Integrable g₁ Qx := (integrable_log_cross_ratio h Qx u v).const_mul _
  have hi₂ : Integrable g₂ Qx := integrable_log_coeff_div h Qx v
  have hi₃ : Integrable g₃ Qx :=
    (integrable_lampertiDist_sq_canonicalDiffLaw hσ hσ x u v).const_mul _
  have hi₄ : Integrable g₄ Qx :=
    (integrable_lampertiDist_sq_canonicalDiffLaw hσ hη x u v).const_mul _
  have hint_base : Integrable gBase Qx :=
    Integrable.add (f := fun γ ↦ g₁ γ - g₂ γ - g₃ γ) (g := g₄)
      (Integrable.sub (f := fun γ ↦ g₁ γ - g₂ γ) (g := g₃) (hi₁.sub hi₂) hi₃) hi₄
  have hint_lhs := integrable_log_transition_ratio_canonicalDiffLaw h x ht_mem u v
  have hint_gBase_eq : ∫ γ, gBase γ ∂Qx = stepMean := by
    dsimp only [gBase]
    rw [integral_add (f := fun γ ↦ g₁ γ - g₂ γ - g₃ γ) (g := g₄)
        (Integrable.sub (f := fun γ ↦ g₁ γ - g₂ γ) (g := g₃) (hi₁.sub hi₂) hi₃) hi₄,
      integral_sub (f := fun γ ↦ g₁ γ - g₂ γ) (g := g₃) (hi₁.sub hi₂) hi₃,
      integral_sub (f := g₁) (g := g₂) hi₁ hi₂]
    dsimp only [g₁, g₂, g₃, g₄, stepMean, u, v]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hpt : ∀ γ : C(unitInterval, ℝ),
      -(C / n) + gBase γ ≤ transLogRatio σ η (n : ℝ)⁻¹ (γ u) (γ v) ∧
        transLogRatio σ η (n : ℝ)⁻¹ (γ u) (γ v) ≤ C / n + gBase γ := fun γ ↦ by
    obtain ⟨hlo, hhi⟩ := log_martingaleTransitionDensity_div_bounds h ht_mem (γ u) (γ v)
    have h1 : C * (n : ℝ)⁻¹ = C / n := (div_eq_mul_inv C (n : ℝ)).symm
    have h2 : lampertiDist σ (γ u) (γ v) ^ 2 / (2 * (n : ℝ)⁻¹) =
        ((n : ℝ) / 2) * lampertiDist σ (γ u) (γ v) ^ 2 := by field_simp [hnr_pos.ne']
    have h3 : lampertiDist η (γ u) (γ v) ^ 2 / (2 * (n : ℝ)⁻¹) =
        ((n : ℝ) / 2) * lampertiDist η (γ u) (γ v) ^ 2 := by field_simp [hnr_pos.ne']
    change -(C * (n : ℝ)⁻¹) + _ ≤ _ at hlo; change _ ≤ C * (n : ℝ)⁻¹ + _ at hhi
    rw [h1, h2, h3] at hlo hhi; exact ⟨hlo, hhi⟩
  have hlo_int := integral_mono
    (Integrable.add (f := fun _ ↦ -(C / n)) (g := gBase) (integrable_const _) hint_base)
    hint_lhs fun γ ↦ (hpt γ).1
  have hhi_int := integral_mono hint_lhs
    (Integrable.add (f := fun _ ↦ C / n) (g := gBase) (integrable_const _) hint_base)
    fun γ ↦ (hpt γ).2
  dsimp only [Pi.add_apply] at hlo_int hhi_int
  rw [integral_add (f := fun _ ↦ -(C / n)) (g := gBase) (integrable_const _) hint_base,
    integral_const, show Qx.real univ = 1 from probReal_univ, one_smul, hint_gBase_eq] at hlo_int
  rw [integral_add (f := fun _ ↦ C / n) (g := gBase) (integrable_const _) hint_base,
    integral_const, show Qx.real univ = 1 from probReal_univ, one_smul, hint_gBase_eq] at hhi_int
  exact ⟨hlo_int, hhi_int⟩

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Telescoped two-sided sandwich on the scaled grid relative entropy
$n^{-1} H(\mathbb{Q}^x \mid \mathbb{P}^x)|_{\mathcal{F}^n}$ for all `1 ≤ n`. -/
theorem inv_mul_toReal_gridRelEntr_bounds {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw η x
    let C := densityUpperConst δ L + densityLowerConst δ L
    let teleSeq :=
      (1 / (2 * (n : ℝ))) *
          (∫ γ, Real.log ((σ (γ 0) * η (γ 1)) / (σ (γ 1) * η (γ 0))) ∂Qx) -
        (n : ℝ)⁻¹ *
          (∑ k : Fin n, ∫ γ, Real.log (σ (γ (gridTime n k.succ)) / η (γ (gridTime n k.succ)))
            ∂Qx) -
        (1 / 2 : ℝ) *
          (∑ k : Fin n, ∫ γ, lampertiDist σ (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) ^ 2 ∂Qx) +
        (1 / 2 : ℝ) *
          (∑ k : Fin n, ∫ γ, lampertiDist η (γ (gridTime n k.castSucc))
            (γ (gridTime n k.succ)) ^ 2 ∂Qx)
    (-(C / n) + teleSeq ≤ (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal) ∧
      (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal ≤ C / n + teleSeq := by
  intro Qx Px C teleSeq
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_lo := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin n) _ ↦
    (integral_log_transition_ratio_bounds h x hn k).1
  have hsum_hi := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin n) _ ↦
    (integral_log_transition_ratio_bounds h x hn k).2
  rw [← toReal_gridRelEntr_canonicalDiffLaw h x hn] at hsum_lo hsum_hi
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo (inv_pos.mpr hnr_pos).le
  have hmul_hi := mul_le_mul_of_nonneg_left hsum_hi (inv_pos.mpr hnr_pos).le
  have htele_cr :
      (∑ k : Fin n, ∫ γ, Real.log
          ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
            (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) ∂Qx) =
        ∫ γ, Real.log ((σ (γ 0) * η (γ 1)) / (σ (γ 1) * η (γ 0))) ∂Qx := by
    rw [← integral_finset_sum_fun Finset.univ fun k _ ↦
      integrable_log_cross_ratio h Qx (gridTime n k.castSucc) (gridTime n k.succ)]
    exact integral_congr_ae (.of_forall fun γ ↦
      sum_log_coeff_ratio_telescope hσ.ne_zero hη.ne_zero hn γ)
  let stepFn (k : Fin n) : ℝ :=
    (1 / 2 : ℝ) * ∫ γ, Real.log
        ((σ (γ (gridTime n k.castSucc)) * η (γ (gridTime n k.succ))) /
          (σ (γ (gridTime n k.succ)) * η (γ (gridTime n k.castSucc)))) ∂Qx -
      (∫ γ, Real.log (σ (γ (gridTime n k.succ)) / η (γ (gridTime n k.succ))) ∂Qx) -
      ((n : ℝ) / 2) *
        (∫ γ, lampertiDist σ (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2 ∂Qx) +
      ((n : ℝ) / 2) *
        (∫ γ, lampertiDist η (γ (gridTime n k.castSucc)) (γ (gridTime n k.succ)) ^ 2 ∂Qx)
  have hsimp (s : ℝ) :
      (n : ℝ)⁻¹ * (∑ k : Fin n, (s + stepFn k)) = (n : ℝ) * (n : ℝ)⁻¹ * s + teleSeq := by
    dsimp only [stepFn, teleSeq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, htele_cr]
    field_simp [hnr_pos.ne']
  have hlo' : (n : ℝ) * (n : ℝ)⁻¹ * (-(C / n)) + teleSeq ≤
      (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal := (hsimp (-(C / n))).symm.trans_le hmul_lo
  have hhi' : (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal ≤
      (n : ℝ) * (n : ℝ)⁻¹ * (C / n) + teleSeq := hmul_hi.trans_eq (hsimp (C / n))
  rw [mul_inv_cancel₀ hnr_pos.ne', one_mul] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

private lemma integrable_intervalIntegral_unitPathExtend_of_bdd {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ u : ℝ, |f u| ≤ B) (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] :
    Integrable
      (fun γ : C(unitInterval, ℝ) ↦ ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) Q := by
  have haesm : AEStronglyMeasurable
      (fun γ : C(unitInterval, ℝ) ↦ ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) Q :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (γ : C(unitInterval, ℝ)) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ))
      (fun n ↦ (show Continuous (fun γ : C(unitInterval, ℝ) ↦
        (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ))
          by fun_prop).aestronglyMeasurable)
      (.of_forall fun γ ↦ tendsto_riemannSum_unitPathExtend hf γ)
  refine Integrable.of_bound haesm B (.of_forall fun γ ↦ ?_)
  simpa only [sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
      (f := fun s : ℝ ↦ f (unitPathExtend γ s.toNNReal)) fun s _ ↦ by
        rw [Real.norm_eq_abs]; exact hB _)

private lemma continuous_itakuraSaitoIntegrand {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) :
    Continuous (fun u : ℝ ↦ (σ u) ^ 2 / (η u) ^ 2 - 1 - Real.log ((σ u) ^ 2 / (η u) ^ 2)) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hq : Continuous (fun u : ℝ ↦ (σ u) ^ 2 / (η u) ^ 2) :=
    (hσ.continuous.pow 2).div (hη.continuous.pow 2) fun u ↦ pow_ne_zero 2 (hη.ne_zero u)
  exact (hq.sub continuous_const).sub (hq.log fun u ↦
    (div_pos (sq_pos_of_pos (hσ.pos u)) (sq_pos_of_pos (hη.pos u))).ne')

private lemma itakuraSaitoIntegrand_nonneg {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (u : ℝ) :
    0 ≤ (σ u) ^ 2 / (η u) ^ 2 - 1 - Real.log ((σ u) ^ 2 / (η u) ^ 2) := by
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  linarith [Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hσ.pos u))
    (sq_pos_of_pos (hη.pos u)))]

/-- Canonical path-space existence, finiteness, closed-form coordinate-process formula, and
scaled-grid limit for `canonicalDiffLaw σ x` against `canonicalDiffLaw η x`. -/
theorem specificRelEntr_canonicalDiffLaw_eq {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw η x
    let val := (1 / 2 : ℝ) * ∫ γ, (∫ s : unitInterval,
      ((σ (coordProc s γ)) ^ 2 / (η (coordProc s γ)) ^ 2 - 1 -
        Real.log ((σ (coordProc s γ)) ^ 2 / (η (coordProc s γ)) ^ 2))) ∂Qx
    HasSpecificRelEntr Qx Px ∧ upperSpecificRelEntr Qx Px ≠ ⊤ ∧
      specificRelEntrENNReal Qx Px = ENNReal.ofReal val ∧ specificRelEntr Qx Px = val ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal) atTop (𝓝 val) := by
  intro Qx Px val
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  let C := densityUpperConst δ L + densityLowerConst δ L
  let f : ℝ → ℝ := fun u ↦ (σ u) ^ 2 / (η u) ^ 2 - 1 - Real.log ((σ u) ^ 2 / (η u) ^ 2)
  have hval_nn : 0 ≤ val := by
    refine mul_nonneg (by norm_num) (integral_nonneg fun γ ↦ ?_)
    rw [integral_unitInterval_eq_intervalIntegral_unitPathExtend f γ]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ itakuraSaitoIntegrand_nonneg h _
  let teleSeq : ℕ → ℝ := fun n ↦
    (1 / (2 * (n : ℝ))) * (∫ γ, Real.log ((σ (γ 0) * η (γ 1)) / (σ (γ 1) * η (γ 0))) ∂Qx) -
      (n : ℝ)⁻¹ * (∑ k : Fin n, ∫ γ, Real.log (σ (γ (gridTime n k.succ)) /
        η (γ (gridTime n k.succ))) ∂Qx) -
      (1 / 2 : ℝ) * (∑ k : Fin n, ∫ γ, lampertiDist σ (γ (gridTime n k.castSucc))
        (γ (gridTime n k.succ)) ^ 2 ∂Qx) +
      (1 / 2 : ℝ) * (∑ k : Fin n, ∫ γ, lampertiDist η (γ (gridTime n k.castSucc))
        (γ (gridTime n k.succ)) ^ 2 ∂Qx)
  let f₁ : ℝ → ℝ := fun u ↦ (σ u / η u) ^ 2
  let f₂ : ℝ → ℝ := fun u ↦ Real.log (σ u / η u)
  have hf₁_c : Continuous f₁ := (hσ.continuous.div hη.continuous hη.ne_zero).pow 2
  have hf₂_c : Continuous f₂ := (hσ.continuous.div hη.continuous hη.ne_zero).log fun u ↦
    div_ne_zero (hσ.ne_zero u) (hη.ne_zero u)
  have hf₁_bdd : ∀ u : ℝ, |f₁ u| ≤ (δ⁻¹ / δ) ^ 2 := fun u ↦ by
    dsimp only [f₁]; rw [abs_sq]
    exact pow_le_pow_left₀ (div_pos (hσ.pos u) (hη.pos u)).le
      (div_le_div₀ (inv_pos.mpr hσ.delta_pos).le (hσ.lt_delta_inv u).le
        hη.delta_pos (hη.delta_lt u).le) 2
  have hint_f₁ := integrable_intervalIntegral_unitPathExtend_of_bdd hf₁_c hf₁_bdd Qx
  have hint_f₂ := integrable_intervalIntegral_unitPathExtend_of_bdd hf₂_c
    (fun u ↦ abs_log_div_le_of_isRegDiffCoeffPair h u u) Qx
  have hval_decomp : val = 0 - (∫ γ, (∫ s in (0 : ℝ)..1, f₂ (unitPathExtend γ s.toNNReal)) ∂Qx) -
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∫ γ, (∫ s in (0 : ℝ)..1,
        f₁ (unitPathExtend γ s.toNNReal)) ∂Qx := by
    have hpt_f : ∀ u : ℝ, f u = f₁ u - 1 - 2 * f₂ u := fun u ↦ by
      dsimp only [f, f₁, f₂]; rw [← div_pow, Real.log_pow, Nat.cast_ofNat]
    have hpath : ∀ γ : C(unitInterval, ℝ), (∫ s : unitInterval, f (coordProc s γ)) =
        ((∫ s in (0 : ℝ)..1, f₁ (unitPathExtend γ s.toNNReal)) - 1) -
          2 * ∫ s in (0 : ℝ)..1, f₂ (unitPathExtend γ s.toNNReal) := fun γ ↦ by
      rw [integral_unitInterval_eq_intervalIntegral_unitPathExtend f γ]; simp_rw [hpt_f]
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ f₁ (unitPathExtend γ s.toNNReal)) volume 0 1 :=
        (hf₁_c.comp ((continuous_unitPathExtend γ).comp
          continuous_real_toNNReal)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ f₂ (unitPathExtend γ s.toNNReal)) volume 0 1 :=
        (hf₂_c.comp ((continuous_unitPathExtend γ).comp
          continuous_real_toNNReal)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub (f := fun s ↦ f₁ (unitPathExtend γ s.toNNReal) - 1)
          (g := fun s ↦ 2 * f₂ (unitPathExtend γ s.toNNReal))
          (hi1.sub (intervalIntegrable_const (μ := volume))) (hi2.const_mul 2),
        intervalIntegral.integral_sub (f := fun s ↦ f₁ (unitPathExtend γ s.toNNReal))
          (g := fun _ ↦ (1 : ℝ)) hi1 (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, one_smul]
    have hval_f : val = (1 / 2 : ℝ) * ∫ γ, (∫ s : unitInterval, f (coordProc s γ)) ∂Qx := rfl
    rw [hval_f]; simp_rw [hpath]
    rw [integral_sub (f := fun γ ↦ (∫ s in (0 : ℝ)..1, f₁ (unitPathExtend γ s.toNNReal)) - 1)
        (g := fun γ ↦ 2 * ∫ s in (0 : ℝ)..1, f₂ (unitPathExtend γ s.toNNReal))
        (hint_f₁.sub (integrable_const 1)) (hint_f₂.const_mul 2),
      integral_sub (f := fun γ ↦ ∫ s in (0 : ℝ)..1, f₁ (unitPathExtend γ s.toNNReal))
        (g := fun _ ↦ (1 : ℝ)) hint_f₁ (integrable_const 1),
      integral_const_mul, integral_const, show Qx.real univ = 1 from probReal_univ, one_smul]
    ring
  have htele_lim : Tendsto teleSeq atTop (𝓝 val) := by
    rw [hval_decomp]
    exact (((tendsto_inv_two_mul_integral_log_endpoint_zero σ η Qx).sub
      (tendsto_integral_riemannSum_log_ratio h Qx)).sub
        (tendsto_half_sum_integral_lampertiDist_sq_self_canonicalDiffLaw hσ x)).add
          (tendsto_half_sum_integral_lampertiDist_sq_canonicalDiffLaw hσ hη x)
  have hCn_lim : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, mul_zero, ← div_eq_mul_inv] using h0
  have hu_lim : Tendsto (fun n : ℕ ↦ -(C / (n : ℝ)) + teleSeq n) atTop (𝓝 val) := by
    simpa only [neg_zero, zero_add] using hCn_lim.neg.add htele_lim
  have hv_lim : Tendsto (fun n : ℕ ↦ C / (n : ℝ) + teleSeq n) atTop (𝓝 val) := by
    simpa only [zero_add] using hCn_lim.add htele_lim
  have hscaled_eq : ∀ n : ℕ, 1 ≤ n → ((n : ℝ≥0∞)⁻¹) * gridRelEntr n Qx Px =
      ENNReal.ofReal ((n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal) := fun n hn ↦ by
    have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [ENNReal.ofReal_mul (inv_pos.mpr hnr_pos).le, ENNReal.ofReal_inv_of_pos hnr_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (gridRelEntr_canonicalDiffLaw_ne_top h x hn)]
  refine hasSpecificRelEntr_and_eq_of_real_sandwich hval_nn
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hu_lim hv_lim
  · rw [hscaled_eq n hn]
    exact ENNReal.ofReal_le_ofReal (inv_mul_toReal_gridRelEntr_bounds h x hn).1
  · rw [hscaled_eq n hn]
    exact ENNReal.ofReal_le_ofReal (inv_mul_toReal_gridRelEntr_bounds h x hn).2

/-- Real-valued convergence of $(1 / n)\,H(\mathbb{Q}^x \mid \mathbb{P}^x)|_{\mathcal{F}^n}$ to
`specificRelEntr (canonicalDiffLaw σ x) (canonicalDiffLaw η x)`. -/
theorem tendsto_inv_mul_toReal_gridRelEntr_canonicalDiffLaw {δ L : ℝ} {σ η : ℝ → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (gridRelEntr n (canonicalDiffLaw σ x) (canonicalDiffLaw η x)).toReal)
      atTop (𝓝 (specificRelEntr (canonicalDiffLaw σ x) (canonicalDiffLaw η x))) := by
  obtain ⟨-, -, -, hspec, hlim⟩ := specificRelEntr_canonicalDiffLaw_eq h x
  rwa [hspec]

/-- Existence, finiteness, closed-form representation, and scaled-grid convergence of the specific
relative entropy between the path laws of martingale diffusion solutions $M^x$ and $N^x$ on
arbitrary filtered probability spaces. -/
theorem hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {S : Measure Ω} {S' : Measure Ω'}
    {hB : IsFilteredPreBrownianReal ℱ B S} {hB' : IsFilteredPreBrownianReal ℱ' B' S'}
    {δ L : ℝ} {σ η : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω' → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (hN : SolvesMartingaleDiffSDE ℱ' B' S' hB' η x N) :
    let Qx := processUnitLaw S M
    let Px := processUnitLaw S' N
    let val := (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..1,
      ((σ (M s.toNNReal ω)) ^ 2 / (η (M s.toNNReal ω)) ^ 2 - 1 -
        Real.log ((σ (M s.toNNReal ω)) ^ 2 / (η (M s.toNNReal ω)) ^ 2))) ∂S
    HasSpecificRelEntr Qx Px ∧ upperSpecificRelEntr Qx Px ≠ ⊤ ∧
      specificRelEntrENNReal Qx Px = ENNReal.ofReal val ∧ specificRelEntr Qx Px = val ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (gridRelEntr n Qx Px).toReal) atTop (𝓝 val) := by
  intro Qx Px val
  obtain ⟨hσ, hη⟩ := isRegDiffCoeffPair_iff.mp h
  have hQ : Qx = canonicalDiffLaw σ x := hM.processUnitLaw_eq_canonicalDiffLaw hσ
  have hP : Px = canonicalDiffLaw η x := hN.processUnitLaw_eq_canonicalDiffLaw hη
  let f : ℝ → ℝ := fun u ↦ (σ u) ^ 2 / (η u) ^ 2 - 1 - Real.log ((σ u) ^ 2 / (η u) ^ 2)
  have hval_eq : (1 / 2 : ℝ) * (∫ γ, (∫ s : unitInterval, f (coordProc s γ))
      ∂(canonicalDiffLaw σ x)) = val := by
    dsimp only [val]; congr 1
    rw [← hM.processUnitLaw_eq_canonicalDiffLaw hσ,
      ← integral_processUnitLaw_intervalIntegral_eq hM (continuous_itakuraSaitoIntegrand h)]
    exact integral_congr_ae (.of_forall fun γ ↦
      integral_unitInterval_eq_intervalIntegral_unitPathExtend f γ)
  dsimp only [Qx, Px] at hQ hP ⊢
  rw [hQ, hP, ← hval_eq]
  exact specificRelEntr_canonicalDiffLaw_eq h x

/-- Existence and closed-form specific relative entropy formula for solutions $M^x$ and $N^x$ of
$dM^x_t = \sigma(M^x_t)\,\mathrm{d}B_t$ and $dN^x_t = \eta(N^x_t)\,\mathrm{d}B_t$ on a common
filtered probability space. -/
theorem specificRelEntr_of_solvesMartingaleDiffSDE
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
    {δ L : ℝ} {σ η : ℝ → ℝ} {x : ℝ} {M N : ℝ≥0 → Ω → ℝ}
    (h : IsRegDiffCoeffPair δ L σ η)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (hN : SolvesMartingaleDiffSDE ℱ B S hB η x N) :
    HasSpecificRelEntr (processUnitLaw S M) (processUnitLaw S N) ∧
      upperSpecificRelEntr (processUnitLaw S M) (processUnitLaw S N) ≠ ⊤ ∧
      specificRelEntr (processUnitLaw S M) (processUnitLaw S N) =
        (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..1,
          ((σ (M s.toNNReal ω)) ^ 2 / (η (M s.toNNReal ω)) ^ 2 - 1 -
            Real.log ((σ (M s.toNNReal ω)) ^ 2 / (η (M s.toNNReal ω)) ^ 2))) ∂S := by
  obtain ⟨hhas, hntop, -, hspec, -⟩ :=
    hasSpecificRelEntr_and_specificRelEntr_eq_of_solvesMartingaleDiffSDE h hM hN
  exact ⟨hhas, hntop, hspec⟩

/-! ### 4. Gantert's Wiener-measure specialization and non-Gaussian positivity witness -/

private lemma isRegDiffCoeffPair_const_one_right {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) : IsRegDiffCoeffPair δ L σ (fun _ : ℝ ↦ 1) :=
  isRegDiffCoeffPair_iff.mpr ⟨hσ, isBoundedC2Coeff_of_bounds hσ.delta_pos hσ.delta_le_one
    contDiff_const (fun _ ↦ ⟨hσ.delta_lt_one, one_lt_inv_iff₀.mpr ⟨hσ.delta_pos, hσ.delta_lt_one⟩⟩)
    (M₁ := 0) hσ.L_pos (fun _ ↦ by simp) (M₂ := 0) hσ.L_pos (fun _ ↦ by simp)⟩

/-- Gantert's Wiener-measure specialization ($\eta \equiv 1$, initial state $0$): for any
`IsBoundedC2Coeff δ L σ`, the specific relative entropy of `canonicalDiffLaw σ 0` with respect to
`stdWienerMeasure` exists, is finite, and equals
$\frac{1}{2}\mathbb{E}_{\mathbb{Q}}[\int_0^1
  (\sigma(X_s)^2 - 1 - \log \sigma(X_s)^2)\,\mathrm{d}s]$. -/
theorem specificRelEntr_canonicalDiffLaw_stdWienerMeasure {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) :
    HasSpecificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure ∧
      upperSpecificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure ≠ ⊤ ∧
      specificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure =
        (1 / 2 : ℝ) * ∫ γ, (∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2)))
          ∂(canonicalDiffLaw σ 0) := by
  obtain ⟨hhas, hntop, -, hspec, -⟩ :=
    specificRelEntr_canonicalDiffLaw_eq (isRegDiffCoeffPair_const_one_right hσ) 0
  rw [canonicalDiffLaw_const_one_zero] at hhas hntop hspec
  simp only [one_pow, div_one] at hspec
  exact ⟨hhas, hntop, hspec⟩

/-- Non-Gaussian intended-domain joint non-vacuity and strict positivity witness:
$\sigma(u) = 2 + \frac{1}{2}\sin u$ and $\eta \equiv 1$ jointly satisfy
`IsRegDiffCoeffPair (1 / 4) 2 σ η` with $\sigma$ non-constant, and
`0 < specificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure`. -/
theorem exists_nonconstant_pos_specificRelEntr_stdWienerMeasure :
    let σ : ℝ → ℝ := fun u ↦ 2 + (1 / 2 : ℝ) * Real.sin u
    let η : ℝ → ℝ := fun _ ↦ 1
    IsRegDiffCoeffPair (1 / 4) 2 σ η ∧ (¬ ∃ c : ℝ, σ = fun _ ↦ c) ∧
      HasSpecificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure ∧
      upperSpecificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure ≠ ⊤ ∧
      0 < specificRelEntr (canonicalDiffLaw σ 0) stdWienerMeasure := by
  intro σ η
  have hd1 : deriv σ = fun u ↦ (1 / 2 : ℝ) * Real.cos u :=
    funext fun u ↦ (((Real.hasDerivAt_sin u).const_mul (1 / 2 : ℝ)).const_add 2).deriv
  have hd2 : deriv (deriv σ) = fun u ↦ -(1 / 2 : ℝ) * Real.sin u := by
    rw [hd1]; exact funext fun u ↦ by
      simpa only [mul_neg, neg_mul] using ((Real.hasDerivAt_cos u).const_mul (1 / 2 : ℝ)).deriv
  have hσ : IsBoundedC2Coeff (1 / 4) 2 σ :=
    isBoundedC2Coeff_of_bounds (by norm_num) (by norm_num)
      (contDiff_const.add (contDiff_const.mul Real.contDiff_sin))
      (fun u ↦ by
        have hs := Real.sin_mem_Icc u; dsimp only [σ]
        constructor <;> linarith [hs.1, hs.2, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num])
      (M₁ := 1 / 2) (by norm_num) (fun u ↦ by
        rw [hd1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [Real.abs_cos_le_one u])
      (M₂ := 1 / 2) (by norm_num) (fun u ↦ by
        rw [hd2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [Real.abs_sin_le_one u])
  have hpair : IsRegDiffCoeffPair (1 / 4) 2 σ η := isRegDiffCoeffPair_const_one_right hσ
  have hnonconst : ¬ ∃ c : ℝ, σ = fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0; have hpi := congrFun hc (Real.pi / 2)
    dsimp only [σ] at h0 hpi; rw [Real.sin_zero] at h0; rw [Real.sin_pi_div_two] at hpi; linarith
  obtain ⟨hhas, hntop, hspec⟩ := specificRelEntr_canonicalDiffLaw_stdWienerMeasure hσ
  refine ⟨hpair, hnonconst, hhas, hntop, ?_⟩
  let g : ℝ → ℝ := fun u ↦ (σ u) ^ 2 - 1 - Real.log ((σ u) ^ 2)
  have hg_lo : ∀ u : ℝ, (1 / 4 : ℝ) ≤ g u := fun u ↦ by
    have hσ_lo : (3 / 2 : ℝ) ≤ σ u := by dsimp only [σ]; linarith [(Real.sin_mem_Icc u).1]
    have hr_lo : (9 / 4 : ℝ) ≤ (σ u) ^ 2 := by nlinarith
    have hlog1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    have hlog2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * (σ u) ^ 2 / 3)
    have hlog_split : Real.log ((σ u) ^ 2) = Real.log (3 / 2) + Real.log (2 * (σ u) ^ 2 / 3) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    dsimp only [g]; linarith
  have hg_c : Continuous g := by
    simpa only [g, η, one_pow, div_one] using continuous_itakuraSaitoIntegrand hpair
  have hg_bdd : ∀ u : ℝ, |g u| ≤ 16 + 4 * |Real.log (1 / 4)| := fun u ↦ by
    have hσ_hi : σ u ≤ 4 := by have hlt := hσ.lt_delta_inv u; norm_num at hlt; exact hlt.le
    have hσ_nn : 0 ≤ σ u := (hσ.pos u).le
    have hsq_hi : (σ u) ^ 2 ≤ 16 := by nlinarith
    have hlog_bdd : |Real.log ((σ u) ^ 2)| ≤ 2 * |Real.log (1 / 4)| := by
      rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos two_pos]
      linarith [abs_log_le_of_isBoundedC2Coeff hσ u]
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hg_lo u))]
    dsimp only [g]; linarith [neg_abs_le (Real.log ((σ u) ^ 2)), abs_nonneg (Real.log (1 / 4))]
  have hint_Q : Integrable (fun γ : C(unitInterval, ℝ) ↦ ∫ s : unitInterval, g (coordProc s γ))
      (canonicalDiffLaw σ 0) :=
    (integrable_intervalIntegral_unitPathExtend_of_bdd hg_c hg_bdd (canonicalDiffLaw σ 0)).congr
      (.of_forall fun γ ↦ (integral_unitInterval_eq_intervalIntegral_unitPathExtend g γ).symm)
  have hpath_lo : ∀ γ : C(unitInterval, ℝ), (1 / 4 : ℝ) ≤ ∫ s : unitInterval, g (coordProc s γ) :=
    fun γ ↦ by
      rw [integral_unitInterval_eq_intervalIntegral_unitPathExtend g γ]
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ)))
        ((hg_c.comp ((continuous_unitPathExtend γ).comp
          continuous_real_toNNReal)).intervalIntegrable 0 1) fun s _ ↦ hg_lo _
      rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  have hint_lo := integral_mono (integrable_const (1 / 4 : ℝ)) hint_Q hpath_lo
  simp only [integral_const, probReal_univ, one_smul] at hint_lo
  change (1 / 4 : ℝ) ≤ ∫ γ, (∫ s : unitInterval, g (coordProc s γ)) ∂(canonicalDiffLaw σ 0)
    at hint_lo
  rw [hspec]
  change 0 < (1 / 2 : ℝ) * ∫ γ, (∫ s : unitInterval, g (coordProc s γ)) ∂(canonicalDiffLaw σ 0)
  linarith

end SpecificRelEntrFormula

end

end Papers.arxiv_2207_03312

end
