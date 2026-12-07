module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.ModifiedError

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Error Decomposition Bounds `\eqref{C11}`, `\eqref{Z1}`, Uniform $L^{2k}$ Bounds, and
  Predictable Modifications

Proves Proposition `clean` equations `\eqref{C11}` and `\eqref{Z1}` from Section 4.1
(`main.tex:296–301, 382–418`) of Nualart–Saikia (`arXiv:2203.02460v2`), uniform-in-`n` and
uniform-in-`t` $L^{2k}(P)$ estimates (`k ≥ 1`) for the normalized discrepancy integral
$n^{\alpha + 1/2} \int_0^t \psi_{n,1}(s, t)\,dW_s$, $\widetilde{A}^n_t$, and $\widetilde{C}^n_t$,
and upgrades those processes to strongly predictable modifications with almost surely continuous
paths on $[0, T]$ retaining uniform $L^{2k}(P)$ bounds.

## Main declarations

* `Papers.«arxiv-2203.02460».integral_rpow_le_rpow_integral_of_pos_le_one`: concave Jensen
  inequality $\mathbb{E}[g^\beta] \le \mathbb{E}[g]^\beta$ for $0 < \beta \le 1$.
* `Papers.«arxiv-2203.02460».integral_sq_termC_sub_tildeC_le`,
  `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_termC_sub_tildeC`: Proposition `clean`
  equation `\eqref{C11}`.
* `Papers.«arxiv-2203.02460».integral_sq_termZ_sub_tildeZ_le`,
  `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_termZ_sub_tildeZ`: Proposition `clean`
  equation `\eqref{Z1}`.
* `Papers.«arxiv-2203.02460».memLp_psi1Ito_two_mul_and_le`,
  `Papers.«arxiv-2203.02460».memLp_tildeA_two_mul_and_le`,
  `Papers.«arxiv-2203.02460».memLp_tildeC_two_mul_and_le`: uniform $L^{2k}(P)$ moment bounds for
  all $k \ge 1$.
* `Papers.«arxiv-2203.02460».exists_stronglyPredictable_mod_psi1Ito`,
  `Papers.«arxiv-2203.02460».exists_stronglyPredictable_mod_tildeC`,
  `Papers.«arxiv-2203.02460».exists_stronglyPredictable_mod_tildeA_add_tildeC`: strongly
  predictable modifications with uniform $L^{2k}(P)$ bounds on $[0, T]$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Section 4.1 `Proposition clean` (`\eqref{C11}`, `\eqref{Z1}`, `L296–301`, `L382–418`):
    `integral_sq_termC_sub_tildeC_le`, `tendsto_sup_integral_sq_termC_sub_tildeC`,
    `integral_sq_termZ_sub_tildeZ_le`, `tendsto_sup_integral_sq_termZ_sub_tildeZ`.
  - Section 4.1 (`\eqref{A2}`, `\eqref{C2}`, `L304–308`, `L421–426`): uniform $L^{2k}$ bounds
    and strongly predictable modifications of $\psi_{n,1}$-integral, $\widetilde{A}^n$, and
    $\widetilde{C}^n$.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Concave power Jensen inequality and Proposition `clean` (`\eqref{C11}`, `\eqref{Z1}`) -/

/-- Concave-exponent Jensen inequality on a probability space: for $g \ge 0$ and
$0 < \beta \le 1$, $\mathbb{E}[g^\beta] \le \mathbb{E}[g]^\beta$. -/
theorem integral_rpow_le_rpow_integral_of_pos_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} (hg_nn : ∀ ω, 0 ≤ g ω)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hg_int : Integrable g P) (hgβ_int : Integrable (fun ω ↦ g ω ^ β) P) :
    ∫ ω, g ω ^ β ∂P ≤ (∫ ω, g ω ∂P) ^ β := by
  have hint_nn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hint_nn with h0 | hpos
  · have hg_ae : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0.symm
    have hgβ_ae : (fun ω ↦ g ω ^ β) =ᵐ[P] 0 := by
      filter_upwards [hg_ae] with ω hω
      simp [hω, Real.zero_rpow hβ0.ne']
    have hzero : ∫ ω, g ω ^ β ∂P = 0 := by
      simpa using integral_congr_ae hgβ_ae
    rw [hzero, ← h0, Real.zero_rpow hβ0.ne']
  · let I : ℝ := ∫ ω, g ω ∂P
    have hIβ : 0 < I ^ β := Real.rpow_pos_of_pos hpos β
    have hpt : ∀ ω, g ω ^ β / I ^ β ≤ β * (g ω / I) + (1 - β) := fun ω ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hβ0.le (sub_nonneg.mpr hβ1)
        (div_nonneg (hg_nn ω) hpos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (hg_nn ω) hpos.le] at hgm
      exact hgm
    have hmono : ∫ ω, g ω ^ β / I ^ β ∂P ≤ ∫ ω, β * (g ω / I) + (1 - β) ∂P :=
      integral_mono (hgβ_int.div_const (I ^ β))
        (((hg_int.div_const I).const_mul β).add (integrable_const (1 - β))) hpt
    rw [integral_div, integral_add ((hg_int.div_const I).const_mul β) (integrable_const (1 - β)),
      integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
      div_self hpos.ne', mul_one, add_sub_cancel] at hmono
    exact (div_le_one hIβ).mp hmono

private lemma measurable_deriv_of_hasDerivAt {σ σ' : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) : Measurable σ' := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (σ (x + ((m + 1 : ℕ) : ℝ)⁻¹) - σ x) * ((m + 1 : ℕ) : ℝ)
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦ ?_) ?_
  · exact (((hσ.comp (continuous_id.add continuous_const)).sub hσ).mul
      continuous_const).measurable
  · rw [tendsto_pi_nhds]
    intro x
    have hm_atTop : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
      · have hlim : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hm_atTop)
        rwa [add_zero] at hlim
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero]
        positivity
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hσ' x)).comp h0
    refine hs.congr fun m ↦ ?_
    simp [f, slope_def_field, div_eq_mul_inv, mul_comm]

private lemma holderTriple_four_mul (k : ℕ) (hk : 1 ≤ k) :
    ENNReal.HolderTriple ((2 * (2 * k) : ℕ) : ℝ≥0∞) ((2 * (2 * k) : ℕ) : ℝ≥0∞)
      ((2 * k : ℕ) : ℝ≥0∞) := by
  refine .of_toReal ?_
  rw [Real.holderTriple_iff]
  simp only [ENNReal.toReal_natCast]
  push_cast
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨?_, by positivity, by positivity⟩
  field_simp
  ring

private lemma memLp_mul_and_le_of_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℕ} (hk : 1 ≤ k) {f g : Ω → ℝ}
    (hf : MemLp f (2 * (2 * k) : ℕ) P) (hg : MemLp g (2 * (2 * k) : ℕ) P)
    {Mf Mg : ℝ} (hMf_nn : 0 ≤ Mf)
    (hMf : (eLpNorm f (2 * (2 * k) : ℕ) P).toReal ≤ Mf)
    (hMg : (eLpNorm g (2 * (2 * k) : ℕ) P).toReal ≤ Mg) :
    MemLp (fun ω ↦ f ω * g ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ f ω * g ω) (2 * k : ℕ) P).toReal ≤ Mf * Mg := by
  have := holderTriple_four_mul k hk
  refine ⟨hf.fun_mul hg, ?_⟩
  have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := P)
    (p := ((2 * (2 * k) : ℕ) : ℝ≥0∞)) (q := ((2 * (2 * k) : ℕ) : ℝ≥0∞))
    (r := ((2 * k : ℕ) : ℝ≥0∞)) (· * ·) 1 continuous_mul
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (.of_forall fun ω ↦ by simp [nnNorm_mul])
  rw [ENNReal.coe_one, one_mul] at hmul
  have hne : eLpNorm f (2 * (2 * k) : ℕ) P * eLpNorm g (2 * (2 * k) : ℕ) P ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have htr := ENNReal.toReal_mono hne hmul
  rw [ENNReal.toReal_mul] at htr
  exact htr.trans (mul_le_mul hMf hMg ENNReal.toReal_nonneg hMf_nn)

private lemma integrable_rpow_four_and_mul_beta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f (2 * 2 : ℕ) P)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Integrable (fun ω ↦ |f ω| ^ (4 : ℝ)) P ∧
      Integrable (fun ω ↦ (|f ω| ^ (4 : ℝ)) ^ β) P := by
  have h442 : ENNReal.HolderTriple ((2 * 2 : ℕ) : ℝ≥0∞) ((2 * 2 : ℕ) : ℝ≥0∞) 2 :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  have hf2 : MemLp (fun ω ↦ f ω ^ 2) 2 P := by simpa only [sq] using hf.fun_mul hf
  have hf4 : Integrable (fun ω ↦ |f ω| ^ (4 : ℝ)) P := by
    refine hf2.integrable_sq.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.pow_apply]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  refine ⟨hf4, (hf4.add (integrable_const (1 : ℝ))).mono' ?_ ?_⟩
  · exact (hf4.aestronglyMeasurable.aemeasurable.pow_const β).aestronglyMeasurable
  · filter_upwards with ω
    have hx : 0 ≤ |f ω| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    rcases le_total (|f ω| ^ (4 : ℝ)) 1 with hle1 | hge1
    · calc (|f ω| ^ (4 : ℝ)) ^ β ≤ (1 : ℝ) ^ β := Real.rpow_le_rpow hx hle1 hβ0.le
        _ = 1 := Real.one_rpow β
        _ ≤ |f ω| ^ (4 : ℝ) + 1 := le_add_of_nonneg_left hx
    · calc (|f ω| ^ (4 : ℝ)) ^ β ≤ (|f ω| ^ (4 : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hβ1
        _ = |f ω| ^ (4 : ℝ) := Real.rpow_one _
        _ ≤ |f ω| ^ (4 : ℝ) + 1 := le_add_of_nonneg_right zero_le_one

private lemma eLpNorm_two_toReal_le_sqrt_sqrt_integral_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f (2 * 2 : ℕ) P) {A : ℝ}
    (hle : ∫ ω, |f ω| ^ (4 : ℝ) ∂P ≤ A) :
    (eLpNorm f 2 P).toReal ≤ Real.sqrt (Real.sqrt A) := by
  have hf2 : MemLp f 2 P := memLp_two_of_memLp_four hf
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) (2 * 2 : ℕ) P := memLp_const 1
  have hcs := sq_integral_mul_sq_le h1 hf
  have h14 : ∫ _ : Ω, (1 : ℝ) ^ 4 ∂P = 1 := by simp [probReal_univ]
  have hf4 : (fun ω ↦ f ω ^ 4) = fun ω ↦ |f ω| ^ (4 : ℝ) := by
    ext ω
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h14, Real.sqrt_one, one_mul, hf4] at hcs
  have hsq : ∫ ω, f ω ^ 2 ∂P ≤ Real.sqrt A := by
    simpa only [one_pow, one_mul] using hcs.trans (Real.sqrt_le_sqrt hle)
  exact eLpNorm_two_toReal_le_sqrt_of_integral_sq_le hf2 (Real.sqrt_nonneg A) hsq

private lemma integral_volterraKernel_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have heq : ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hs.2.le
    rw [volterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hts, mul_comm α 2]
  rw [heq, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * α)) (t : ℝ)
    (a := 0) (b := (t : ℝ)), sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow h2α1.ne', sub_zero]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (by exact_mod_cast ht) h2α1.le) h2α1.le

private lemma integral_sq_volterra_secant_rem_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {T : ℝ≥0} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ z, HasDerivAt σ (σ' z) z) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {U V X : ℝ≥0 → Ω → ℝ}
    (hU_pred : IsStronglyPredictable ℱ U)
    (hV_pred : IsStronglyPredictable ℱ V)
    (hX_pred : IsStronglyPredictable ℱ X)
    (hU_lp : ∀ s ≤ T, MemLp (U s) (2 * 2 : ℕ) P)
    (hV_lp : ∀ s ≤ T, MemLp (V s) (2 * 2 : ℕ) P)
    (hX_lp : ∀ s ≤ T, MemLp (X s) (2 * 2 : ℕ) P)
    {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hUV_bd : ∀ s ≤ T, ∫ ω, |U s ω - V s ω| ^ (4 : ℝ) ∂P ≤ cA * (n : ℝ) ^ (-(4 * (α + 1 / 2))))
    (hVX_bd : ∀ s ≤ T, ∫ ω, |V s ω - X s ω| ^ (4 : ℝ) ∂P ≤ cB * (n : ℝ) ^ (-(4 * (α + 1 / 2))))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ((n : ℝ) ^ (α + 1 / 2) *
      (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ (U s ω') - σ (V s ω'))) t ω -
       hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (U s ω' - V s ω'))) t ω)) ^ 2 ∂P ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) *
        Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β) * cA) * (n : ℝ) ^ (-(β * (2 * α + 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have hH_nn : 0 ≤ H := (abs_nonneg (σ' 1 - σ' 0)).trans (by simpa using hσ'_hol 1 0)
  have hσ'_cont : Continuous σ' := continuous_of_holder hβ0 hσ'_hol
  let A : ℝ := cA * (n : ℝ) ^ (-(4 * (α + 1 / 2)))
  let B : ℝ := cB * (n : ℝ) ^ (-(4 * (α + 1 / 2)))
  have hσU_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (U s ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hU_pred
  have hσV_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (V s ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hV_pred
  have hσ'X_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω)) :=
    isStronglyPredictable_comp_of_continuous hσ'_cont hX_pred
  have hUV_meas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (U p.1 p.2, V p.1 p.2)) :=
    hU_pred.measurable.prodMk hV_pred.measurable
  have hpsi_pred : IsStronglyPredictable ℱ (fun s ω ↦ psiDerivMean σ' (U s ω) (V s ω)) :=
    ((measurable_psiDerivMean hσ' hσ'_cont hσ.continuous).comp hUV_meas).stronglyMeasurable
  let F₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ psiDerivMean σ' (U s ω) (V s ω) - σ' (X s ω)
  let F₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ U s ω - V s ω
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ F₁ s ω * F₂ s ω
  have hF₁_pred : IsStronglyPredictable ℱ F₁ := hpsi_pred.sub hσ'X_pred
  have hF₂_pred : IsStronglyPredictable ℱ F₂ := hU_pred.sub hV_pred
  have hG_pred : IsStronglyPredictable ℱ G := hF₁_pred.mul hF₂_pred
  have hF₁_bdd : ∀ s ω, |F₁ s ω| ≤ 2 * (L : ℝ) := fun s ω ↦ by
    have h1 := abs_psiDerivMean_le hσ hσ' hσ'_cont (U s ω) (V s ω)
    have h2 := abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))
    exact (abs_sub _ _).trans (by linarith)
  have hF₂_lp4 : ∀ s ≤ T, MemLp (F₂ s) (2 * 2 : ℕ) P := fun s hs ↦ (hU_lp s hs).sub (hV_lp s hs)
  have hF₂_eLp2 : ∀ s ≤ T, (eLpNorm (F₂ s) 2 P).toReal ≤ Real.sqrt (Real.sqrt A) := fun s hs ↦
    eLpNorm_two_toReal_le_sqrt_sqrt_integral_four (hF₂_lp4 s hs) (hUV_bd s hs)
  have h_eLp_le_mul : ∀ (s : ℝ≥0), s ≤ T → ∀ (u : Ω → ℝ), AEStronglyMeasurable u P →
      (∀ ω, |u ω| ≤ (2 * (L : ℝ) + 1) * |F₂ s ω|) →
      MemLp u 2 P ∧ (eLpNorm u 2 P).toReal ≤ (2 * (L : ℝ) + 1) * Real.sqrt (Real.sqrt A) := by
    intro s hs u hu_aesm hpt
    have hL1 : 0 ≤ 2 * (L : ℝ) + 1 := by linarith [L.coe_nonneg]
    have h2k_lp : MemLp ((2 * (L : ℝ) + 1) • F₂ s) 2 P :=
      (memLp_two_of_memLp_four (hF₂_lp4 s hs)).const_smul _
    have hnorm : ∀ ω, ‖u ω‖ ≤ ‖((2 * (L : ℝ) + 1) • F₂ s) ω‖ := fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hL1]
      exact hpt ω
    have hu_lp : MemLp u 2 P := h2k_lp.mono hu_aesm (.of_forall hnorm)
    have hle : eLpNorm u 2 P ≤ eLpNorm ((2 * (L : ℝ) + 1) • F₂ s) 2 P :=
      eLpNorm_mono hu_aesm hnorm
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL1] at hle
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (memLp_two_of_memLp_four (hF₂_lp4 s hs)).eLpNorm_ne_top)
      hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL1] at htr
    exact ⟨hu_lp, htr.trans (mul_le_mul_of_nonneg_left (hF₂_eLp2 s hs) hL1)⟩
  have hbi1 : BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ (U s ω') - σ (V s ω'))) := by
    have h_pred : IsStronglyPredictable ℱ (fun s ω' ↦ σ (U s ω') - σ (V s ω')) :=
      hσU_pred.sub hσV_pred
    have hsm : ∀ s : ℝ≥0, AEStronglyMeasurable (fun ω' ↦ σ (U s ω') - σ (V s ω')) P := fun s ↦
      ((h_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    have hpt : ∀ s : ℝ≥0, ∀ ω, |σ (U s ω) - σ (V s ω)| ≤ (2 * (L : ℝ) + 1) * |F₂ s ω| :=
      fun s ω ↦ by
      have hd : |σ (U s ω) - σ (V s ω)| ≤ (L : ℝ) * |F₂ s ω| := by
        simpa only [Real.dist_eq, F₂] using hσ.dist_le_mul (U s ω) (V s ω)
      exact hd.trans (mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg]) (abs_nonneg _))
    exact brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) h_pred
      (k := 1) le_rfl (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).1)
      (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).2)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbi2 : BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * (U s ω' - V s ω'))) := by
    have h_pred : IsStronglyPredictable ℱ (fun s ω' ↦ σ' (X s ω') * (U s ω' - V s ω')) :=
      hσ'X_pred.mul hF₂_pred
    have hsm : ∀ s : ℝ≥0,
        AEStronglyMeasurable (fun ω' ↦ σ' (X s ω') * (U s ω' - V s ω')) P := fun s ↦
      ((h_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    have hpt : ∀ s : ℝ≥0, ∀ ω,
        |σ' (X s ω) * (U s ω - V s ω)| ≤ (2 * (L : ℝ) + 1) * |F₂ s ω| := fun s ω ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω)))
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg])
          (abs_nonneg _))
    exact brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) h_pred
      (k := 1) le_rfl (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).1)
      (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).2)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbiG : BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') := by
    have hsm : ∀ s : ℝ≥0, AEStronglyMeasurable (G s) P := fun s ↦
      ((hG_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
    have hpt : ∀ s : ℝ≥0, ∀ ω, |G s ω| ≤ (2 * (L : ℝ) + 1) * |F₂ s ω| := fun s ω ↦ by
      rw [show G s ω = F₁ s ω * F₂ s ω from rfl, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hF₁_bdd s ω) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    exact brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun s hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred
      (k := 1) le_rfl (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).1)
      (fun s hs ↦ (h_eLp_le_mul s (hs.2.trans ht) _ (hsm s) (hpt s)).2)
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hsub_fn : (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ (U s ω') - σ (V s ω'))) -
      (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * (U s ω' - V s ω'))) =
      fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω' := by
    ext s ω'
    dsimp only [Pi.sub_apply, G, F₁, F₂]
    rw [sub_eq_psiDerivMean_mul_sub hσ' hσ'_cont (U s ω') (V s ω')]
    ring
  have hae_ito := (hW.itoIntegral_sub_indist hc hbi1 hbi2).ae_eq_eval t
  rw [hsub_fn] at hae_ito
  have hae_sq : (fun ω ↦ ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ (U s ω') - σ (V s ω'))) t ω -
         hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ' (X s ω') * (U s ω' - V s ω'))) t ω)) ^ 2) =ᵐ[P]
      fun ω ↦ (n : ℝ) ^ (2 * α + 1) *
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t ω ^ 2 := by
    filter_upwards [hae_ito] with ω hω
    have hω' : hW.itoIntegral _ t ω - hW.itoIntegral _ t ω =
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t ω := hω.symm
    have hnp : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hω', mul_pow, hnp]
  let M_G : ℝ := Real.sqrt (8 * H ^ 4 * (A ^ β + B ^ β)) * Real.sqrt A
  have hG_bd : ∀ s ∈ Ioc 0 t, ∫ ω, G s ω ^ 2 ∂P ≤ M_G := fun s hs ↦ by
    have hsT : s ≤ T := hs.2.trans ht
    have hF₁_lp4 : MemLp (F₁ s) (2 * 2 : ℕ) P := by
      have hsm : AEStronglyMeasurable (F₁ s) P :=
        ((hF₁_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
      exact (memLp_const (2 * (L : ℝ))).mono hsm (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        exact hF₁_bdd s ω)
    have hcs := sq_integral_mul_sq_le hF₁_lp4 (hF₂_lp4 s hsT)
    have hF₂_4 : ∫ ω, F₂ s ω ^ 4 ∂P ≤ A := by
      have heq : (fun ω ↦ F₂ s ω ^ 4) = fun ω ↦ |U s ω - V s ω| ^ (4 : ℝ) := by
        ext ω
        dsimp only [F₂]
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]
      exact hUV_bd s hsT
    have hF₁_4 : ∫ ω, F₁ s ω ^ 4 ∂P ≤ 8 * H ^ 4 * (A ^ β + B ^ β) := by
      let g₁ : Ω → ℝ := fun ω ↦ |U s ω - V s ω| ^ (4 : ℝ)
      let g₂ : Ω → ℝ := fun ω ↦ |V s ω - X s ω| ^ (4 : ℝ)
      obtain ⟨hg₁_int, hg₁β_int⟩ :=
        integrable_rpow_four_and_mul_beta (hF₂_lp4 s hsT) hβ0 hβ1
      obtain ⟨hg₂_int, hg₂β_int⟩ :=
        integrable_rpow_four_and_mul_beta ((hV_lp s hsT).sub (hX_lp s hsT)) hβ0 hβ1
      have hj₁ : ∫ ω, g₁ ω ^ β ∂P ≤ A ^ β :=
        (integral_rpow_le_rpow_integral_of_pos_le_one
          (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hβ0 hβ1 hg₁_int hg₁β_int).trans
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (hUV_bd s hsT) hβ0.le)
      have hj₂ : ∫ ω, g₂ ω ^ β ∂P ≤ B ^ β :=
        (integral_rpow_le_rpow_integral_of_pos_le_one
          (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hβ0 hβ1 hg₂_int hg₂β_int).trans
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (hVX_bd s hsT) hβ0.le)
      have h442 : ENNReal.HolderTriple ((2 * 2 : ℕ) : ℝ≥0∞) ((2 * 2 : ℕ) : ℝ≥0∞) 2 :=
        .of_toReal (by norm_num [Real.holderTriple_iff])
      have hF₁_int : Integrable (fun ω ↦ F₁ s ω ^ 4) P := by
        refine (hF₁_lp4.fun_mul hF₁_lp4).integrable_sq.congr (.of_forall fun ω ↦ ?_)
        dsimp only [Pi.pow_apply]; ring
      have hpt : ∀ ω, F₁ s ω ^ 4 ≤ 8 * H ^ 4 * (g₁ ω ^ β + g₂ ω ^ β) := fun ω ↦ by
        have h1 := abs_psiDerivMean_sub_le hβ0 hβ1 hσ'_hol hσ'_cont (U s ω) (V s ω) (X s ω)
        have h4 : F₁ s ω ^ 4 ≤ (H * (|U s ω - V s ω| ^ β + |V s ω - X s ω| ^ β)) ^ 4 := by
          rw [show F₁ s ω ^ 4 = |F₁ s ω| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 4
        have h8 : (|U s ω - V s ω| ^ β + |V s ω - X s ω| ^ β) ^ 4 ≤
            8 * ((|U s ω - V s ω| ^ β) ^ 4 + (|V s ω - X s ω| ^ β) ^ 4) := by
          nlinarith [sq_nonneg (|U s ω - V s ω| ^ β - |V s ω - X s ω| ^ β),
            sq_nonneg ((|U s ω - V s ω| ^ β) ^ 2 - (|V s ω - X s ω| ^ β) ^ 2)]
        have hp1 : (|U s ω - V s ω| ^ β) ^ 4 = g₁ ω ^ β := by
          dsimp only [g₁]
          rw [← Real.rpow_natCast (|U s ω - V s ω| ^ β) 4,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _), mul_comm β]
          norm_num
        have hp2 : (|V s ω - X s ω| ^ β) ^ 4 = g₂ ω ^ β := by
          dsimp only [g₂]
          rw [← Real.rpow_natCast (|V s ω - X s ω| ^ β) 4,
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _), mul_comm β]
          norm_num
        calc F₁ s ω ^ 4
            ≤ H ^ 4 * (|U s ω - V s ω| ^ β + |V s ω - X s ω| ^ β) ^ 4 := by
              rw [← mul_pow]; exact h4
          _ ≤ H ^ 4 * (8 * ((|U s ω - V s ω| ^ β) ^ 4 + (|V s ω - X s ω| ^ β) ^ 4)) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = 8 * H ^ 4 * (g₁ ω ^ β + g₂ ω ^ β) := by rw [hp1, hp2]; ring
      have hi : ∫ ω, F₁ s ω ^ 4 ∂P ≤
          8 * H ^ 4 * (∫ ω, g₁ ω ^ β ∂P + ∫ ω, g₂ ω ^ β ∂P) := by
        have hrhs := (hg₁β_int.add hg₂β_int).const_mul (8 * H ^ 4)
        have hmono := integral_mono hF₁_int hrhs hpt
        rw [integral_const_mul] at hmono
        dsimp only [Pi.add_apply] at hmono
        rwa [integral_add hg₁β_int hg₂β_int] at hmono
      exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add hj₁ hj₂) (by positivity))
    calc ∫ ω, G s ω ^ 2 ∂P
        = ∫ ω, F₁ s ω ^ 2 * F₂ s ω ^ 2 ∂P := by congr 1 with ω; dsimp only [G]; ring
      _ ≤ Real.sqrt (∫ ω, F₁ s ω ^ 4 ∂P) * Real.sqrt (∫ ω, F₂ s ω ^ 4 ∂P) := hcs
      _ ≤ M_G := mul_le_mul (Real.sqrt_le_sqrt hF₁_4) (Real.sqrt_le_sqrt hF₂_4)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hint_sq := integral_sq_itoIntegral_kernel_mul_le hW hc
    (measurable_volterraKernel α (t : ℝ)) measurable_const hbiG hG_bd
    ((intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).mul_const M_G)
  rw [intervalIntegral.integral_mul_const] at hint_sq
  have hMG_eq : M_G = Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β) * cA) *
      (n : ℝ) ^ (-(β * (2 * α + 1))) * (n : ℝ) ^ (-(2 * α + 1)) := by
    dsimp only [M_G, A, B]
    have hnr1 : Real.sqrt ((n : ℝ) ^ (-(2 * (β * (2 * α + 1))))) =
        (n : ℝ) ^ (-(β * (2 * α + 1))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hnr2 : Real.sqrt ((n : ℝ) ^ (-(4 * (α + 1 / 2)))) = (n : ℝ) ^ (-(2 * α + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have h_pos1 : 0 ≤ 8 * H ^ 4 * (cA ^ β + cB ^ β) :=
      mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg hcA _) (Real.rpow_nonneg hcB _))
    rw [Real.mul_rpow hcA (Real.rpow_nonneg hn_pos.le _),
      Real.mul_rpow hcB (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le,
      show -(4 * (α + 1 / 2)) * β = -(2 * (β * (2 * α + 1))) by ring,
      ← add_mul, ← mul_assoc (8 * H ^ 4),
      Real.sqrt_mul h_pos1 ((n : ℝ) ^ (-(2 * (β * (2 * α + 1))))),
      Real.sqrt_mul hcA ((n : ℝ) ^ (-(4 * (α + 1 / 2)))),
      hnr1, hnr2]
    calc Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β)) * (n : ℝ) ^ (-(β * (2 * α + 1))) *
          (Real.sqrt cA * (n : ℝ) ^ (-(2 * α + 1)))
        = (Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β)) * Real.sqrt cA) *
            (n : ℝ) ^ (-(β * (2 * α + 1))) * (n : ℝ) ^ (-(2 * α + 1)) := by ring
      _ = Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β) * cA) *
            (n : ℝ) ^ (-(β * (2 * α + 1))) * (n : ℝ) ^ (-(2 * α + 1)) := by
          rw [← Real.sqrt_mul h_pos1 cA]
  rw [integral_congr_ae hae_sq, integral_const_mul]
  calc (n : ℝ) ^ (2 * α + 1) *
        ∫ ω, hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t ω ^ 2 ∂P
      ≤ (n : ℝ) ^ (2 * α + 1) *
          ((∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2) * M_G) :=
        mul_le_mul_of_nonneg_left hint_sq (Real.rpow_nonneg hn_pos.le _)
    _ ≤ (n : ℝ) ^ (2 * α + 1) * (((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) * M_G) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (integral_volterraKernel_sq_le hα_lo ht) (by positivity))
          (Real.rpow_nonneg hn_pos.le _)
    _ = (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) * Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β) * cA) *
          (n : ℝ) ^ (-(β * (2 * α + 1))) *
          ((n : ℝ) ^ (2 * α + 1) * (n : ℝ) ^ (-(2 * α + 1))) := by
        rw [hMG_eq]; ring
    _ = (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) * Real.sqrt (8 * H ^ 4 * (cA ^ β + cB ^ β) * cA) *
          (n : ℝ) ^ (-(β * (2 * α + 1))) := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma tendsto_sup_of_le_const_mul_rpow_neg {T : ℝ≥0} {f : ℕ → ℝ≥0 → ℝ}
    (hf_nn : ∀ n t, t ≤ T → 0 ≤ f n t) {C r : ℝ} (hr : 0 < r)
    (hbd : ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ≥0}, t ≤ T → f n t ≤ C * (n : ℝ) ^ (-r)) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T, f n t.1) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-r)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, Function.comp_apply] using h0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ Real.iSup_nonneg fun t ↦ hf_nn n t.1 t.2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ciSup_le fun t ↦ hbd hn t.2

/-- Proposition `clean`, equation `\eqref{C11}` (`main.tex:297, 382–406`): explicit rate
$O(n^{-\beta(2\alpha + 1)})$ for $\mathbb{E}[|C^n_t - \widetilde{C}^n_t|^2]$ uniformly in $t$. -/
theorem integral_sq_termC_sub_tildeC_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ {t : ℝ≥0}, t ≤ T →
        ∫ ω, (termC hW n α σ X_n t ω - tildeC hW n α σ' X_n X t ω) ^ 2 ∂P ≤
          C * (n : ℝ) ^ (-(β * (2 * α + 1))) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 2)
      (by norm_num)
  obtain ⟨C_g, hC_g_pos, hgrid⟩ :=
    eulerVolterraSolution_grid_increment_moment_le hW hc hα_lo hα_hi X₀ hσ (T := T) (p := 4)
      (by norm_num)
  obtain ⟨C_s, hC_s_pos, hsub⟩ :=
    eulerVolterraSolution_sub_moment_le hW hc hα_lo hα_hi X₀ hσ (T := T) (p := 4) (by norm_num)
  let C_raw : ℝ := (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) *
    Real.sqrt (8 * H ^ 4 * (C_g ^ β + C_s ^ β) * C_g)
  refine ⟨C_raw + 1, by positivity, fun {n} hn {X_n X} hX_n hX {t} ht ↦ ?_⟩
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  obtain ⟨hX_lp, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hrem := integral_sq_volterra_secant_rem_le hW hc hn hα_lo hσ hσ' hβ0 hβ1 hσ'_hol
    hZ_E hX_n.stronglyPredictable hX.stronglyPredictable
    (fun s hs ↦ hX_n_lp _ ((etaLeft_le n s).trans hs)) hX_n_lp hX_lp hC_g_pos.le hC_s_pos.le
    (fun s hs ↦ by
      have h := (hgrid hn hX_n s hs).2
      simpa only [abs_sub_comm (X_n s _)] using h)
    (fun s hs ↦ hsub hn hX_n hX s hs) ht
  have heq : (fun ω ↦ (termC hW n α σ X_n t ω - tildeC hW n α σ' X_n X t ω) ^ 2) =
      fun ω ↦ ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) t ω -
         hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ' (X s ω') * (X_n (etaLeft n s) ω' - X_n s ω'))) t ω)) ^ 2 := by
    ext ω; rw [termC_def, tildeC_def]; ring
  rw [heq]
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Proposition `clean`, equation `\eqref{C11}` (`main.tex:297`):
$\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|C^n_t - \widetilde{C}^n_t|^2] = 0$. -/
theorem tendsto_sup_integral_sq_termC_sub_tildeC {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
        ∫ ω, (termC hW n α σ (X_n n) t.1 ω - tildeC hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    integral_sq_termC_sub_tildeC_le hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' hβ0 hβ1 hσ'_hol
  exact tendsto_sup_of_le_const_mul_rpow_neg (T := T)
    (f := fun n t ↦ ∫ ω, (termC hW n α σ (X_n n) t ω - tildeC hW n α σ' (X_n n) X t ω) ^ 2 ∂P)
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_pos hβ0 (by linarith))
    (fun {n} hn {t} ht ↦ hbd hn (hX_n hn) hX ht)

/-- Proposition `clean`, equation `\eqref{Z1}` (`main.tex:300, 408–418`): explicit rate
$O(n^{-\beta(2\alpha + 1)})$ for $\mathbb{E}[|Z^n_t - \widetilde{Z}^n_t|^2]$ uniformly in $t$. -/
theorem integral_sq_termZ_sub_tildeZ_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ {t : ℝ≥0}, t ≤ T →
        ∫ ω, (termZ hW n α σ X_n X t ω - tildeZ hW n α σ' X_n X t ω) ^ 2 ∂P ≤
          C * (n : ℝ) ^ (-(β * (2 * α + 1))) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 2)
      (by norm_num)
  obtain ⟨C_s, hC_s_pos, hsub⟩ :=
    eulerVolterraSolution_sub_moment_le hW hc hα_lo hα_hi X₀ hσ (T := T) (p := 4) (by norm_num)
  let C_raw : ℝ := (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) *
    Real.sqrt (8 * H ^ 4 * (C_s ^ β + (0 : ℝ) ^ β) * C_s)
  refine ⟨C_raw + 1, by positivity, fun {n} hn {X_n X} hX_n hX {t} ht ↦ ?_⟩
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  obtain ⟨hX_lp, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  have hrem := integral_sq_volterra_secant_rem_le hW hc hn hα_lo hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n.stronglyPredictable hX.stronglyPredictable hX.stronglyPredictable
    hX_n_lp hX_lp hX_lp hC_s_pos.le le_rfl (fun s hs ↦ hsub hn hX_n hX s hs)
    (fun s _ ↦ by simp) ht
  have heq : (fun ω ↦ (termZ hW n α σ X_n X t ω - tildeZ hW n α σ' X_n X t ω) ^ 2) =
      fun ω ↦ ((n : ℝ) ^ (α + 1 / 2) *
        (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ (X_n s ω') - σ (X s ω'))) t ω -
         hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ' (X s ω') * (X_n s ω' - X s ω'))) t ω)) ^ 2 := by
    ext ω; rw [termZ_def, tildeZ_def]; ring
  rw [heq]
  exact hrem.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Proposition `clean`, equation `\eqref{Z1}` (`main.tex:300`):
$\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|Z^n_t - \widetilde{Z}^n_t|^2] = 0$. -/
theorem tendsto_sup_integral_sq_termZ_sub_tildeZ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
        ∫ ω, (termZ hW n α σ (X_n n) X t.1 ω - tildeZ hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    integral_sq_termZ_sub_tildeZ_le hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' hβ0 hβ1 hσ'_hol
  exact tendsto_sup_of_le_const_mul_rpow_neg (T := T)
    (f := fun n t ↦ ∫ ω, (termZ hW n α σ (X_n n) X t ω - tildeZ hW n α σ' (X_n n) X t ω) ^ 2 ∂P)
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_pos hβ0 (by linarith))
    (fun {n} hn {t} ht ↦ hbd hn (hX_n hn) hX ht)

/-! ### 2. Uniform $L^{2k}(P)$ bounds on `psi1Ito`, `tildeA`, and `tildeC` -/

/-- Uniform-in-`n` and uniform-in-`t` $L^{2k}(P)$ bound for the normalized discrepancy integral
$n^{\alpha + 1/2} \int_0^t \psi_{n,1}(s, t)\,dW_s$ for every $k \ge 1$. -/
theorem memLp_psi1Ito_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ t : ℝ≥0,
      MemLp (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω)
        (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨C₁, hC₁, hle⟩ := lema2_psi1 hα_lo hα_hi
  refine ⟨Real.sqrt (k * (2 * k - 1)) * Real.sqrt C₁ + 1, by positivity, fun {n} hn t ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    stronglyMeasurable_const
  have h1_lp : ∀ s ∈ Ioc 0 t, MemLp (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P := fun _ _ ↦ memLp_const 1
  have h1_le : ∀ s ∈ Ioc 0 t, (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P).toReal ≤ 1 :=
    fun _ _ ↦ by
      rw [eLpNorm_const (1 : ℝ) (Nat.cast_ne_zero.mpr (by omega)) (IsProbabilityMeasure.ne_zero P)]
      simp [measure_univ]
  have hf_meas := measurable_psi1Kernel n α (t : ℝ)
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → psi1Kernel n α (t : ℝ) s = 0 := fun _ hs ↦
    psi1Kernel_eq_zero_of_le hs
  have hf_int := intervalIntegrable_psi1Kernel_sq hn hα_lo t.coe_nonneg
  have hmem_raw := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc hk hf_meas hf_zero
    h1_pred h1_lp measurable_const h1_le (by simpa only [mul_one] using hf_int)
  have hbd_raw := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc hk hf_meas hf_zero
    h1_pred h1_lp zero_le_one h1_le hf_int
  have hfn_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * (1 : ℝ)) =
      fun (s : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (t : ℝ) (s : ℝ) := by
    ext s _; simp
  rw [hfn_eq] at hmem_raw hbd_raw
  refine ⟨hmem_raw.const_mul _, ?_⟩
  have hsmul : (fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω) =
      (n : ℝ) ^ (α + 1 / 2) •
        hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t := rfl
  rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), psi1Kernel n α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [psi1Kernel_eq_of_lt hs.2]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_one, hint_eq] at hbd_raw
  calc (n : ℝ) ^ (α + 1 / 2) *
        (eLpNorm (hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t) (2 * k : ℕ) P).toReal
      ≤ (n : ℝ) ^ (α + 1 / 2) * (Real.sqrt (k * (2 * k - 1)) *
          Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd_raw (Real.rpow_nonneg hn_pos.le _)
    _ = Real.sqrt (k * (2 * k - 1)) *
          (Real.sqrt ((n : ℝ) ^ (2 * α + 1)) *
            Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2)) := by
        rw [Real.sqrt_eq_rpow ((n : ℝ) ^ (2 * α + 1)), ← Real.rpow_mul hn_pos.le,
          show (2 * α + 1) * (1 / 2 : ℝ) = α + 1 / 2 by ring]
        ring
    _ = Real.sqrt (k * (2 * k - 1)) *
          Real.sqrt ((n : ℝ) ^ (2 * α + 1) *
            ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2) := by
        rw [← Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _)]
    _ ≤ Real.sqrt (k * (2 * k - 1)) * Real.sqrt C₁ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle n hn (t : ℝ) t.coe_nonneg))
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (k * (2 * k - 1)) * Real.sqrt C₁ + 1 := le_add_of_nonneg_right zero_le_one

/-- Uniform-in-`n` and uniform-in-`t` $L^{2k}(P)$ bound for $\widetilde{A}^n_t$ for every
$k \ge 1$. -/
theorem memLp_tildeA_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ≥0}, t ≤ T →
      MemLp (tildeA hW n α σ X t) (2 * k : ℕ) P ∧
        (eLpNorm (tildeA hW n α σ X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨hX_lp, M_X, hM_X_nn, hX_le⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX (2 * k)
  obtain ⟨M_I, hM_I_pos, hI_bd⟩ :=
    memLp_psi1Ito_two_mul_and_le hW hc hα_lo hα_hi (k := 2 * k) (by omega)
  let M_σ : ℝ := |σ 0| + (L : ℝ) * M_X
  have hM_σ_nn : 0 ≤ M_σ := by positivity
  refine ⟨M_σ * M_I + 1, by positivity, fun {n} hn {t} ht ↦ ?_⟩
  have hσ_mem : MemLp (fun ω ↦ σ (X t ω)) (2 * (2 * k) : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X t ω)) (2 * (2 * k) : ℕ) P).toReal ≤ M_σ := by
    have he := memLp_sigma_comp_and_le hσ (by omega : 1 ≤ 2 * k) hX.stronglyPredictable (hX_lp t ht)
    exact ⟨he.1, he.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hX_le t ht) L.coe_nonneg))⟩
  obtain ⟨hI_mem, hI_le⟩ := hI_bd hn t
  have hmul := memLp_mul_and_le_of_two_mul hk hσ_mem.1 hI_mem hM_σ_nn hσ_mem.2 hI_le
  have heq : tildeA hW n α σ X t = fun ω ↦ σ (X t ω) * ((n : ℝ) ^ (α + 1 / 2) *
      hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω) := by
    ext ω; rw [tildeA_def]; ring
  rw [heq]
  exact ⟨hmul.1, hmul.2.trans (le_add_of_nonneg_right zero_le_one)⟩

private lemma deriv_mul_gridDiff_memLp_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {n : ℕ} {α : ℝ} {T : ℝ≥0} {X_n X : ℝ≥0 → Ω → ℝ} {k : ℕ}
    (hG_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)))
    (hX_n_lp : ∀ s ≤ T, MemLp (X_n s) (2 * k : ℕ) P) {C_g : ℝ}
    (hgrid : ∀ s ≤ T,
      (eLpNorm (fun ω ↦ X_n s ω - X_n (etaLeft n s) ω) (2 * k : ℕ) P).toReal ≤
        C_g * (n : ℝ) ^ (-(α + 1 / 2)))
    {s : ℝ≥0} (hs : s ≤ T) :
    MemLp (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) (2 * k : ℕ) P).toReal ≤
        (L : ℝ) * C_g * (n : ℝ) ^ (-(α + 1 / 2)) := by
  have hdiff_lp : MemLp (fun ω ↦ X_n s ω - X_n (etaLeft n s) ω) (2 * k : ℕ) P :=
    (hX_n_lp s hs).sub (hX_n_lp _ ((etaLeft_le n s).trans hs))
  have hsm : AEStronglyMeasurable
      (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) P :=
    ((hG_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have hnorm : ∀ ω, ‖σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)‖ ≤
      ‖((L : ℝ) • fun ω ↦ X_n s ω - X_n (etaLeft n s) ω) ω‖ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg L.coe_nonneg, abs_sub_comm (X_n (etaLeft n s) ω)]
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) (abs_nonneg _)
  have hmem : MemLp (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) (2 * k : ℕ) P :=
    (hdiff_lp.const_smul (L : ℝ)).mono hsm (.of_forall hnorm)
  have hle : eLpNorm (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) (2 * k : ℕ) P ≤
      eLpNorm ((L : ℝ) • fun ω ↦ X_n s ω - X_n (etaLeft n s) ω) (2 * k : ℕ) P :=
    eLpNorm_mono hsm hnorm
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg] at hle
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff_lp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr
  refine ⟨hmem, htr.trans ((mul_le_mul_of_nonneg_left (hgrid s hs) L.coe_nonneg).trans_eq ?_)⟩
  ring

/-- Uniform-in-`n` and uniform-in-`t` $L^{2k}(P)$ bound for $\widetilde{C}^n_t$ for every
$k \ge 1$. -/
theorem memLp_tildeC_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      ∀ {t : ℝ≥0}, t ≤ T →
        MemLp (tildeC hW n α σ' X_n X t) (2 * k : ℕ) P ∧
          (eLpNorm (tildeC hW n α σ' X_n X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) hk
  obtain ⟨C_g, hC_g_pos, hgrid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi (T := T) X₀ hσ hk
  have hσ'_meas : Measurable σ' := measurable_deriv_of_hasDerivAt hσ.continuous hσ'
  have hσ'X_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω)) :=
    (hσ'_meas.comp hX.stronglyPredictable.measurable).stronglyMeasurable
  let M : ℝ := Real.sqrt (k * (2 * k - 1)) * ((L : ℝ) * C_g) *
    Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) + 1
  refine ⟨M, by positivity, fun {n} hn {X_n} hX_n {t} ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)
  have hG_pred : IsStronglyPredictable ℱ G := hσ'X_pred.mul (hZ_E.sub hX_n.stronglyPredictable)
  let B : ℝ := (L : ℝ) * C_g * (n : ℝ) ^ (-(α + 1 / 2))
  have hB_nn : 0 ≤ B := by positivity
  have hG_bd : ∀ s ≤ T, MemLp (G s) (2 * k : ℕ) P ∧ (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B :=
    fun s hs ↦ deriv_mul_gridDiff_memLp_and_le hσ hσ' hG_pred hX_n_lp
      (fun r hr ↦ (hgrid hn hX_n r hr).2) hs
  have hG_lp : ∀ s ∈ Ioc 0 t, MemLp (G s) (2 * k : ℕ) P := fun s hs ↦
    (hG_bd s (hs.2.trans ht)).1
  have hG_le : ∀ s ∈ Ioc 0 t, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ B := fun s hs ↦
    (hG_bd s (hs.2.trans ht)).2
  have hf_meas := measurable_volterraKernel α (t : ℝ)
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → volterraKernel α (t : ℝ) s = 0 := fun _ hs ↦ by
    simp [volterraKernel_def, not_lt.mpr hs]
  have hf_int := intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg
  have hmem_raw := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc hk hf_meas hf_zero
    hG_pred hG_lp measurable_const hG_le (by simpa only [mul_pow] using hf_int.mul_const (B ^ 2))
  have hbd_raw := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc hk hf_meas hf_zero
    hG_pred hG_lp hB_nn hG_le hf_int
  have htildeC_eq : tildeC hW n α σ' X_n X t =
      (n : ℝ) ^ (α + 1 / 2) •
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
    ext ω; rw [tildeC_def]; rfl
  refine ⟨by rw [htildeC_eq]; exact hmem_raw.const_smul _, ?_⟩
  rw [htildeC_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  calc (n : ℝ) ^ (α + 1 / 2) *
        (eLpNorm (hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t)
          (2 * k : ℕ) P).toReal
      ≤ (n : ℝ) ^ (α + 1 / 2) * (Real.sqrt (k * (2 * k - 1)) * B *
          Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd_raw (Real.rpow_nonneg hn_pos.le _)
    _ = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) *
          (Real.sqrt (k * (2 * k - 1)) * ((L : ℝ) * C_g) *
            Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2)) := by
        dsimp only [B]; ring
    _ = Real.sqrt (k * (2 * k - 1)) * ((L : ℝ) * C_g) *
          Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2) := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ Real.sqrt (k * (2 * k - 1)) * ((L : ℝ) * C_g) *
          Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_volterraKernel_sq_le hα_lo ht))
          (by positivity)
    _ ≤ M := le_add_of_nonneg_right zero_le_one

/-! ### 3. Strongly predictable, a.s.-continuous modifications on `[0, T]` -/

private lemma exists_nat_ge_one_mul_gt {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 < 2 * (k : ℝ) * γ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * γ))
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have hm_lt : 1 / (2 * γ) < ((max m 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp hm_lt
  linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  exact Real.sqrt_le_sqrt (by
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb])

private lemma rpow_le_const_mul_rpow_of_le {x D p q : ℝ} (hx0 : 0 ≤ x) (hxD : x ≤ D)
    (hp0 : 0 < p) (hq0 : 0 < q) (hqp : q ≤ p) :
    x ^ p ≤ D ^ (p - q) * x ^ q := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne', mul_zero]
  · have hD_pos : 0 < D := hx_pos.trans_le hxD
    have hpow : x ^ (p - q) ≤ D ^ (p - q) :=
      Real.rpow_le_rpow hx0 hxD (sub_nonneg.mpr hqp)
    calc x ^ p = x ^ (p - q + q) := by ring_nf
      _ = x ^ (p - q) * x ^ q := Real.rpow_add hx_pos _ _
      _ ≤ D ^ (p - q) * x ^ q := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0 _)

/-- Constructs a strongly predictable, almost-surely continuous modification on `[0, T]` of the
normalized discrepancy integral $n^{\alpha + 1/2} \int_0^t \psi_{n,1}(s, t)\,dW_s$ together with
uniform $L^{2k}(P)$ bounds on `[0, T]` for every $k \ge 1$. -/
theorem exists_stronglyPredictable_mod_psi1Ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) :
    ∃ psi1Ito_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ psi1Ito_mod ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ psi1Ito_mod t ω)) ∧
      (∀ t ≤ T, psi1Ito_mod t =ᵐ[P] fun ω ↦
        (n : ℝ) ^ (α + 1 / 2) *
          hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (psi1Ito_mod t) (2 * k : ℕ) P ∧
          (eLpNorm (psi1Ito_mod t) (2 * k : ℕ) P).toReal ≤ M) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α + 1 / 2 := by linarith
  let γ : ℝ := min (α + 1 / 2) (1 / 2)
  have hγ_pos : 0 < γ := lt_min hα_pos (by norm_num)
  have hγ_le_α : γ ≤ α + 1 / 2 := min_le_left _ _
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨k₀, hk₀, hq⟩ := exists_nat_ge_one_mul_gt hγ_pos
  let I_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (n : ℝ) ^ (α + 1 / 2) * hW.itoIntegral (fun s _ ↦ psi1Kernel n α (t : ℝ) (s : ℝ)) t ω
  have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    stronglyMeasurable_const
  have h1_lp : ∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ≥0, ∀ s ∈ Ioc 0 t,
      MemLp (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P := fun {_} _ _ _ _ ↦ memLp_const 1
  have h1_le : ∀ {k : ℕ}, 1 ≤ k → ∀ t : ℝ≥0, ∀ s ∈ Ioc 0 t,
      (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * k : ℕ) P).toReal ≤ 1 := fun {k} hk _ _ _ ↦ by
    rw [eLpNorm_const (1 : ℝ) (Nat.cast_ne_zero.mpr (by omega)) (IsProbabilityMeasure.ne_zero P)]
    simp [measure_univ]
  have hbi_psi : ∀ r : ℝ≥0, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (r : ℝ) (s : ℝ)) := fun r ↦ by
    have hbi := brownianIntegrable_kernel_mul_const (measurable_psi1Kernel n α (r : ℝ))
      (fun _ hs ↦ psi1Kernel_eq_zero_of_le hs) h1_pred (k := 1) le_rfl (h1_lp le_rfl r)
      (h1_le le_rfl r) (intervalIntegrable_psi1Kernel_sq hn hα_lo r.coe_nonneg)
    simpa only [mul_one] using hbi
  have hbi_eul : ∀ r : ℝ≥0, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦ eulerVolterraKernel n α (r : ℝ) (s : ℝ) * 1) := fun r ↦
    brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (r : ℝ))
      (fun _ hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs]) h1_pred (k := 1) le_rfl
      (h1_lp le_rfl r) (h1_le le_rfl r)
      (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo r.coe_nonneg)
  have hbi_vol : ∀ r : ℝ≥0, BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦ volterraKernel α (r : ℝ) (s : ℝ) * 1) := fun r ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (r : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) h1_pred (k := 1) le_rfl
      (h1_lp le_rfl r) (h1_le le_rfl r) (intervalIntegrable_volterraKernel_sq hα_lo r.coe_nonneg)
  have hI_adapt : StronglyAdapted ℱ I_raw := fun t ↦
    ((hW.isStronglyPredictable_itoIntegral hc (hbi_psi t)).stronglyAdapted t).const_mul _
  obtain ⟨_, _, h_psi_bd⟩ := memLp_psi1Ito_two_mul_and_le hW hc hα_lo hα_hi hk₀
  have hI_lp : ∀ t ≤ T, MemLp (I_raw t) (2 * k₀ : ℕ) P := fun t _ ↦ (h_psi_bd hn t).1
  obtain ⟨C_E, hC_E_pos, hker_E⟩ := eLpNorm_eulerItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  let c₀ : ℝ := Real.sqrt (k₀ * (2 * k₀ - 1))
  let C_r : ℝ := (n : ℝ) ^ (α + 1 / 2) * (c₀ * Real.sqrt C_E *
      ((T : ℝ) ^ (α + 1 / 2 - γ) + (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) * (T : ℝ) ^ (1 / 2 - γ)) +
    c₀ * Real.sqrt C_V * (T : ℝ) ^ (α + 1 / 2 - γ))
  have hC_nn : 0 ≤ C_r := by positivity
  let C_inc : ℝ≥0 := ⟨C_r, hC_nn⟩
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ I_raw t ω - I_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_inc : ℝ) * ((t : ℝ) - (s : ℝ)) ^ γ := fun s t hst ht ↦ by
    have hsT : s ≤ T := hst.trans ht
    let E_int : ℝ≥0 → Ω → ℝ := fun r ω ↦
      hW.itoIntegral (fun u _ ↦ eulerVolterraKernel n α (r : ℝ) (u : ℝ) * 1) r ω
    let V_int : ℝ≥0 → Ω → ℝ := fun r ω ↦
      hW.itoIntegral (fun u _ ↦ volterraKernel α (r : ℝ) (u : ℝ) * 1) r ω
    have hsplit_r : ∀ r : ℝ≥0,
        hW.itoIntegral (fun u _ ↦ psi1Kernel n α (r : ℝ) (u : ℝ)) r =ᵐ[P]
          fun ω ↦ E_int r ω - V_int r ω := fun r ↦ by
      have hfn : (fun (u : ℝ≥0) (_ : Ω) ↦ eulerVolterraKernel n α (r : ℝ) (u : ℝ) * 1) -
          (fun (u : ℝ≥0) (_ : Ω) ↦ volterraKernel α (r : ℝ) (u : ℝ) * 1) =
          fun (u : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (r : ℝ) (u : ℝ) := by
        ext u _; dsimp only [Pi.sub_apply]
        rw [mul_one, mul_one, eulerVolterraKernel_sub_volterraKernel]
      have hsub := (hW.itoIntegral_sub_indist hc (hbi_eul r) (hbi_vol r)).ae_eq_eval r
      rw [hfn] at hsub
      exact hsub
    have hae_diff : (fun ω ↦ I_raw t ω - I_raw s ω) =ᵐ[P]
        (n : ℝ) ^ (α + 1 / 2) •
          ((fun ω ↦ E_int t ω - E_int s ω) - (fun ω ↦ V_int t ω - V_int s ω)) := by
      filter_upwards [hsplit_r t, hsplit_r s] with ω ht_eq hs_eq
      dsimp only [I_raw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [ht_eq, hs_eq]; ring
    have hE_mem : ∀ r : ℝ≥0, MemLp (E_int r) (2 * k₀ : ℕ) P := fun r ↦
      memLp_kernel_itoIntegral_two_mul_of_le (t := r) hW hc hk₀
        (measurable_eulerVolterraKernel n α (r : ℝ))
        (fun _ hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
        h1_pred (h1_lp hk₀ r) measurable_const (h1_le hk₀ r)
        (by simpa only [mul_one] using
          intervalIntegrable_eulerVolterraKernel_sq hn hα_lo r.coe_nonneg)
    have hV_mem : ∀ r : ℝ≥0, MemLp (V_int r) (2 * k₀ : ℕ) P := fun r ↦
      memLp_kernel_itoIntegral_two_mul_of_le (t := r) hW hc hk₀
        (measurable_volterraKernel α (r : ℝ))
        (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
        h1_pred (h1_lp hk₀ r) measurable_const (h1_le hk₀ r)
        (by simpa only [mul_one] using intervalIntegrable_volterraKernel_sq hα_lo r.coe_nonneg)
    have h1_le_2k₀ : (1 : ℝ≥0∞) ≤ (2 * k₀ : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k₀)
    have hE_inc := hker_E hn hk₀ hst h1_pred (h1_lp hk₀ t) zero_le_one (h1_le hk₀ t)
    have hV_inc := hker_V hk₀ hst h1_pred (h1_lp hk₀ t) zero_le_one (h1_le hk₀ t)
    rw [mul_one] at hE_inc hV_inc
    have hdt : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    have hdt_T : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
      have ht_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
      linarith [s.coe_nonneg]
    have hp_α : ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) ≤
        (T : ℝ) ^ (α + 1 / 2 - γ) * ((t : ℝ) - (s : ℝ)) ^ γ :=
      rpow_le_const_mul_rpow_of_le hdt hdt_T hα_pos hγ_pos hγ_le_α
    have hp_half : ((t : ℝ) - (s : ℝ)) ^ (1 / 2 : ℝ) ≤
        (T : ℝ) ^ (1 / 2 - γ) * ((t : ℝ) - (s : ℝ)) ^ γ :=
      rpow_le_const_mul_rpow_of_le hdt hdt_T (by norm_num) hγ_pos hγ_le_half
    have hE_sqrt : Real.sqrt (((t : ℝ) - (s : ℝ)) ^ (2 * α + 1) +
          if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t : ℝ) - (s : ℝ)) else 0) ≤
        ((T : ℝ) ^ (α + 1 / 2 - γ) +
          (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) * (T : ℝ) ^ (1 / 2 - γ)) *
          ((t : ℝ) - (s : ℝ)) ^ γ := by
      have hterm1 : Real.sqrt (((t : ℝ) - (s : ℝ)) ^ (2 * α + 1)) =
          ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdt,
          show (2 * α + 1) * (1 / 2 : ℝ) = α + 1 / 2 by ring]
      have hterm2 : Real.sqrt (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t : ℝ) - (s : ℝ)) else 0) =
          (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) * ((t : ℝ) - (s : ℝ)) ^ (1 / 2 : ℝ) := by
        split_ifs
        · rw [Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hn_pos.le, show -(2 * α) * (1 / 2 : ℝ) = -α by ring, Real.sqrt_eq_rpow]
        · simp
      have hb_nn : 0 ≤ if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t : ℝ) - (s : ℝ)) else 0 := by
        split_ifs <;> positivity
      have hadd := sqrt_add_le_sqrt_add_sqrt (Real.rpow_nonneg hdt (2 * α + 1)) hb_nn
      rw [hterm1, hterm2] at hadd
      calc Real.sqrt (((t : ℝ) - (s : ℝ)) ^ (2 * α + 1) +
            if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * ((t : ℝ) - (s : ℝ)) else 0)
          ≤ ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) +
              (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) * ((t : ℝ) - (s : ℝ)) ^ (1 / 2 : ℝ) := hadd
        _ ≤ (T : ℝ) ^ (α + 1 / 2 - γ) * ((t : ℝ) - (s : ℝ)) ^ γ +
              (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) *
                ((T : ℝ) ^ (1 / 2 - γ) * ((t : ℝ) - (s : ℝ)) ^ γ) :=
            add_le_add hp_α (mul_le_mul_of_nonneg_left hp_half (by split_ifs <;> positivity))
        _ = ((T : ℝ) ^ (α + 1 / 2 - γ) +
              (if 0 ≤ α then (n : ℝ) ^ (-α) else 0) * (T : ℝ) ^ (1 / 2 - γ)) *
              ((t : ℝ) - (s : ℝ)) ^ γ := by ring
    rw [eLpNorm_congr_ae hae_diff, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have htri := eLpNorm_sub_toReal_le h1_le_2k₀ ((hE_mem t).sub (hE_mem s))
      ((hV_mem t).sub (hV_mem s))
    have hE_bd' := hE_inc.trans (mul_le_mul_of_nonneg_left hE_sqrt (by positivity))
    have hV_bd' := hV_inc.trans (mul_le_mul_of_nonneg_left hp_α (by positivity))
    refine (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hE_bd' hV_bd'))
      (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    rw [show (C_inc : ℝ) = C_r from rfl]
    dsimp only [C_r, c₀]
    ring
  obtain ⟨psi1Ito_mod, hmod_pred, hmod_cont, hmod_ae⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk₀ hq hI_lp hI_inc
  refine ⟨psi1Ito_mod, hmod_pred, hmod_cont, hmod_ae, fun {k} hk ↦ ?_⟩
  obtain ⟨M, hM_pos, hbd⟩ := memLp_psi1Ito_two_mul_and_le hW hc hα_lo hα_hi hk
  refine ⟨M, hM_pos, fun t ht ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbd hn t
  exact ⟨hmem.ae_eq (hmod_ae t ht).symm, by rw [eLpNorm_congr_ae (hmod_ae t ht)]; exact hle⟩

/-- Constructs a strongly predictable, almost-surely continuous modification on `[0, T]` of
$\widetilde{C}^n_t$ together with uniform $L^{2k}(P)$ bounds on `[0, T]` for every $k \ge 1$. -/
theorem exists_stronglyPredictable_mod_tildeC {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ tildeC_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ tildeC_mod ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ tildeC_mod t ω)) ∧
      (∀ t ≤ T, tildeC_mod t =ᵐ[P] tildeC hW n α σ' X_n X t) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (tildeC_mod t) (2 * k : ℕ) P ∧
          (eLpNorm (tildeC_mod t) (2 * k : ℕ) P).toReal ≤ M) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α + 1 / 2 := by linarith
  obtain ⟨k₀, hk₀, hq⟩ := exists_nat_ge_one_mul_gt hα_pos
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) hk₀
  obtain ⟨C_g, hC_g_pos, hgrid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi (T := T) X₀ hσ hk₀
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  have hσ'_meas : Measurable σ' := measurable_deriv_of_hasDerivAt hσ.continuous hσ'
  have hσ'X_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω)) :=
    (hσ'_meas.comp hX.stronglyPredictable.measurable).stronglyMeasurable
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)
  have hG_pred : IsStronglyPredictable ℱ G := hσ'X_pred.mul (hZ_E.sub hX_n.stronglyPredictable)
  let B : ℝ := (L : ℝ) * C_g * (n : ℝ) ^ (-(α + 1 / 2))
  have hB_nn : 0 ≤ B := by positivity
  have hG_bd : ∀ s ≤ T, MemLp (G s) (2 * k₀ : ℕ) P ∧ (eLpNorm (G s) (2 * k₀ : ℕ) P).toReal ≤ B :=
    fun s hs ↦ deriv_mul_gridDiff_memLp_and_le hσ hσ' hG_pred hX_n_lp
      (fun r hr ↦ (hgrid hn hX_n r hr).2) hs
  have hG_lp : ∀ s ≤ T, MemLp (G s) (2 * k₀ : ℕ) P := fun s hs ↦ (hG_bd s hs).1
  have hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * k₀ : ℕ) P).toReal ≤ B := fun s hs ↦ (hG_bd s hs).2
  let I_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then tildeC hW n α σ' X_n X t ω else 0
  have hI_adapt : StronglyAdapted ℱ I_raw := fun t ↦ by
    by_cases ht : t ≤ T
    · have hbi : BrownianIntegrable ℱ P
          (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') :=
        brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
          (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred hk₀
          (fun s hs ↦ hG_lp s (hs.2.trans ht)) (fun s hs ↦ hG_le s (hs.2.trans ht))
          (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
      have heq : I_raw t = (n : ℝ) ^ (α + 1 / 2) •
          hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
        ext ω; simp [I_raw, ht, tildeC_def, G]
      rw [heq]
      exact ((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t).const_mul _
    · have heq : I_raw t = 0 := by ext ω; simp [I_raw, ht]
      rw [heq]
      exact stronglyMeasurable_const
  obtain ⟨_, _, h_C_bd⟩ :=
    memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hk₀
  have hI_lp : ∀ t ≤ T, MemLp (I_raw t) (2 * k₀ : ℕ) P := fun t ht ↦ by
    have heq : I_raw t = tildeC hW n α σ' X_n X t := by ext ω; simp [I_raw, ht]
    rw [heq]
    exact (h_C_bd hn hX_n ht).1
  let C_r : ℝ := Real.sqrt (k₀ * (2 * k₀ - 1)) * ((L : ℝ) * C_g) * Real.sqrt C_V
  have hC_nn : 0 ≤ C_r := by positivity
  let C_inc : ℝ≥0 := ⟨C_r, hC_nn⟩
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ I_raw t ω - I_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_inc : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := fun s t hst ht ↦ by
    have hsT : s ≤ T := hst.trans ht
    have hfn : (fun ω ↦ I_raw t ω - I_raw s ω) = (n : ℝ) ^ (α + 1 / 2) • fun ω ↦
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (t : ℝ) (r : ℝ) * G r ω') t ω -
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * G r ω') s ω := by
      ext ω; simp [I_raw, ht, hsT, tildeC_def, G]; ring
    rw [hfn, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hinc := hker_V hk₀ hst hG_pred (fun r hr ↦ hG_lp r (hr.2.trans ht)) hB_nn
      (fun r hr ↦ hG_le r (hr.2.trans ht))
    refine (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    calc (n : ℝ) ^ (α + 1 / 2) *
          (Real.sqrt (k₀ * (2 * k₀ - 1)) * B * Real.sqrt C_V *
            ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2))
        = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) *
            (Real.sqrt (k₀ * (2 * k₀ - 1)) * ((L : ℝ) * C_g) * Real.sqrt C_V *
              ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2)) := by dsimp only [B]; ring
      _ = (C_inc : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          rfl
  obtain ⟨tildeC_mod, hmod_pred, hmod_cont, hmod_ae⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk₀ hq hI_lp hI_inc
  refine ⟨tildeC_mod, hmod_pred, hmod_cont, ?_, fun {k} hk ↦ ?_⟩
  · intro t ht
    filter_upwards [hmod_ae t ht] with ω hω
    simpa [I_raw, ht] using hω
  · obtain ⟨M, hM_pos, hbd⟩ := memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hk
    refine ⟨M, hM_pos, fun t ht ↦ ?_⟩
    obtain ⟨hmem, hle⟩ := hbd hn hX_n ht
    have hae : tildeC_mod t =ᵐ[P] tildeC hW n α σ' X_n X t := by
      filter_upwards [hmod_ae t ht] with ω hω
      simpa [I_raw, ht] using hω
    exact ⟨hmem.ae_eq hae.symm, by rw [eLpNorm_congr_ae hae]; exact hle⟩

/-- Produces a strongly predictable process `F_mod` matching $\widetilde{A}^n_t + \widetilde{C}^n_t$
$P$-a.e. for all $t \in [0, T]$ with uniform $L^{2k}(P)$ bounds on $[0, T]$ for every $k \ge 1$. -/
theorem exists_stronglyPredictable_mod_tildeA_add_tildeC {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ F_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ F_mod ∧
      (∀ t ≤ T, F_mod t =ᵐ[P] fun ω ↦
        tildeA hW n α σ X t ω + tildeC hW n α σ' X_n X t ω) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (F_mod t) (2 * k : ℕ) P ∧
          (eLpNorm (F_mod t) (2 * k : ℕ) P).toReal ≤ M) := by
  obtain ⟨psi1Ito_mod, hpsi_pred, _, hpsi_ae, hpsi_lp⟩ :=
    exists_stronglyPredictable_mod_psi1Ito hW hc hn hα_lo hα_hi T
  obtain ⟨tildeC_mod, hC_pred, _, hC_ae, hC_lp⟩ :=
    exists_stronglyPredictable_mod_tildeC hW hc hn hα_lo hα_hi hσ hσ' hX_n hX
  let F_mod : ℝ≥0 → Ω → ℝ := fun t ω ↦ σ (X t ω) * psi1Ito_mod t ω + tildeC_mod t ω
  have hσX_pred : IsStronglyPredictable ℱ (fun t ω ↦ σ (X t ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  refine ⟨F_mod, (hσX_pred.mul hpsi_pred).add hC_pred, fun t ht ↦ ?_, fun {k} hk ↦ ?_⟩
  · filter_upwards [hpsi_ae t ht, hC_ae t ht] with ω h1 h2
    dsimp only [F_mod]
    rw [h1, h2, tildeA_def]
    ring
  · obtain ⟨hX_lp, M_X, hM_X_nn, hX_le⟩ :=
      memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX (2 * k)
    obtain ⟨M_psi, hM_psi_pos, hpsi_bd⟩ := hpsi_lp (k := 2 * k) (by omega)
    obtain ⟨M_C, hM_C_pos, hC_bd⟩ := hC_lp hk
    let M_σ : ℝ := |σ 0| + (L : ℝ) * M_X
    have hM_σ_nn : 0 ≤ M_σ := by positivity
    have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    refine ⟨M_σ * M_psi + M_C, by positivity, fun t ht ↦ ?_⟩
    have hσ_mem : MemLp (fun ω ↦ σ (X t ω)) (2 * (2 * k) : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ (X t ω)) (2 * (2 * k) : ℕ) P).toReal ≤ M_σ := by
      have he := memLp_sigma_comp_and_le hσ (by omega : 1 ≤ 2 * k) hX.stronglyPredictable
        (hX_lp t ht)
      exact ⟨he.1, he.2.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hX_le t ht) L.coe_nonneg))⟩
    obtain ⟨hpsi_t_mem, hpsi_t_le⟩ := hpsi_bd t ht
    obtain ⟨hC_t_mem, hC_t_le⟩ := hC_bd t ht
    obtain ⟨hprod_mem, hprod_le⟩ :=
      memLp_mul_and_le_of_two_mul hk hσ_mem.1 hpsi_t_mem hM_σ_nn hσ_mem.2 hpsi_t_le
    refine ⟨hprod_mem.add hC_t_mem, ?_⟩
    exact (eLpNorm_add_toReal_le h1_le_2k hprod_mem hC_t_mem).trans (add_le_add hprod_le hC_t_le)

end

end

end Papers.arxiv_2203_02460
