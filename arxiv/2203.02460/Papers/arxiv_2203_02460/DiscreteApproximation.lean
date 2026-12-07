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

public import Papers.arxiv_2203_02460.LimitSVE

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Uniform $L^2$ Discrete Volterra Approximations (`\eqref{conv1}`, `\eqref{conv2}`) and Scaling

Formalizes the uniform-in-$n$ and uniform-in-$t$ $L^2(P)$ discrete Volterra approximation bounds
`\eqref{conv1}` (`main.tex:1639`) and `\eqref{conv2}` (`main.tex:1643`) in Section 4.4 of
Nualart–Saikia (`arXiv:2203.02460v2`), via a general monotone-sup fractional Gronwall comparison
for linear Volterra equations against their `etaLeft m` time-discretizations, together with
linear $\kappa_2$-scaling and a strict positive second-moment witness for `IsLimitErrorSolution`
when $\sigma = \mathrm{id}$ and $X_0 = 1$.

## Main declarations

* `Papers.«arxiv-2203.02460».integral_sq_generalVolterra_sub_discreteVolterra_le`: abstract
  uniform $O(m^{-(2\alpha + 1)})$ $L^2(P)$ approximation error between continuous and
  `etaLeft m`-discretized linear Volterra solutions.
* `Papers.«arxiv-2203.02460».exists_stronglyPredictable_mod_tildeA1_add_tildeC`: strongly
  predictable modification on $[0, T]$ of $\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$ with
  uniform $L^{2k}(P)$ bounds.
* `Papers.«arxiv-2203.02460».exists_integral_sq_tildeY1_sub_discrete_le`,
  `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_tildeY1_sub_discrete`,
  `Papers.«arxiv-2203.02460».tendsto_unif_integral_sq_tildeY1_sub_discrete`: `\eqref{conv1}`
  (`main.tex:1639`).
* `Papers.«arxiv-2203.02460».exists_integral_sq_limitError_sub_discrete_le`,
  `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_limitError_sub_discrete`: `\eqref{conv2}`
  (`main.tex:1643`).
* `Papers.«arxiv-2203.02460».isLimitErrorSolution_const_mul`,
  `Papers.«arxiv-2203.02460».exists_pos_time_integral_sq_limitErrorSolution_pos_of_id`: linear
  $\kappa_2$-scaling and non-degeneracy for $\sigma = \mathrm{id}$, $X_0 = 1$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Section 4.4 (`\eqref{conv1}`, `\eqref{conv2}`, `\eqref{g1}`, `\eqref{g2}`, `L1638–1667`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Monotone-sup fractional Gronwall and basic L² helpers -/

private def monotoneSup (T_r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else sSup (f '' Icc 0 (min t T_r))

private lemma monotoneSup_nonempty {T_r : ℝ} (hT : 0 ≤ T_r) (f : ℝ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : (f '' Icc 0 (min r T_r)).Nonempty :=
  ⟨f 0, 0, ⟨le_rfl, le_min hr hT⟩, rfl⟩

private lemma monotoneSup_bddAbove {T_r M_bd : ℝ} (f : ℝ → ℝ)
    (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd) (r : ℝ) :
    BddAbove (f '' Icc 0 (min r T_r)) :=
  ⟨M_bd, fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hf_le u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩⟩

private lemma monotoneSup_nonneg {T_r M_bd : ℝ} (hT : 0 ≤ T_r) (f : ℝ → ℝ)
    (hf_nn : ∀ u ∈ Icc 0 T_r, 0 ≤ f u) (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd) (t : ℝ) :
    0 ≤ monotoneSup T_r f t := by
  dsimp only [monotoneSup]
  split_ifs with ht
  · exact le_rfl
  · exact le_csSup_of_le (monotoneSup_bddAbove f hf_le t)
      ⟨0, ⟨le_rfl, le_min (not_lt.mp ht) hT⟩, rfl⟩ (hf_nn 0 ⟨le_rfl, hT⟩)

private lemma monotoneSup_le {T_r M_bd : ℝ} (hT : 0 ≤ T_r) (hM : 0 ≤ M_bd) (f : ℝ → ℝ)
    (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd) (t : ℝ) :
    monotoneSup T_r f t ≤ M_bd := by
  dsimp only [monotoneSup]
  split_ifs with ht
  · exact hM
  · exact csSup_le (monotoneSup_nonempty hT f (not_lt.mp ht)) fun _ ⟨u, hu, heq⟩ ↦
      heq ▸ hf_le u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩

private lemma monotoneSup_monotone {T_r M_bd : ℝ} (hT : 0 ≤ T_r) (f : ℝ → ℝ)
    (hf_nn : ∀ u ∈ Icc 0 T_r, 0 ≤ f u) (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd) :
    Monotone (monotoneSup T_r f) := by
  intro a b hab
  by_cases ha : a < 0
  · rw [monotoneSup, ite_eq_left ha]
    exact monotoneSup_nonneg hT f hf_nn hf_le b
  · have hb : ¬ b < 0 := ((not_lt.mp ha).trans hab).not_gt
    rw [monotoneSup, ite_eq_right ha, monotoneSup, ite_eq_right hb]
    refine csSup_le_csSup (monotoneSup_bddAbove f hf_le b)
      (monotoneSup_nonempty hT f (not_lt.mp ha)) ?_
    exact Set.image_mono (Set.Icc_subset_Icc_right (min_le_min_right T_r hab))

private lemma le_monotoneSup {T_r M_bd : ℝ} (f : ℝ → ℝ)
    (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd) {u : ℝ} (hu : u ∈ Icc 0 T_r) :
    f u ≤ monotoneSup T_r f u := by
  rw [monotoneSup, ite_eq_right hu.1.not_gt]
  exact le_csSup (monotoneSup_bddAbove f hf_le u) ⟨u, ⟨hu.1, le_min le_rfl hu.2⟩, rfl⟩

private lemma monotone_sup_fractional_gronwall {β T_r A B M_bd : ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T_r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M_bd)
    (f : ℝ → ℝ) (hf_nn : ∀ u ∈ Icc 0 T_r, 0 ≤ f u) (hf_le : ∀ u ∈ Icc 0 T_r, f u ≤ M_bd)
    (hf_step : ∀ u ∈ Icc 0 T_r,
      f u ≤ A + B * ∫ s in (0 : ℝ)..u, (u - s) ^ (β - 1) * monotoneSup T_r f s) :
    ∀ t ∈ Icc 0 T_r,
      f t ≤ A * Real.mittagLeffler β 1 (B * Real.Gamma β * T_r ^ β) := by
  let ψ : ℝ → ℝ := monotoneSup T_r f
  have hψ_nn : ∀ r : ℝ, 0 ≤ ψ r := monotoneSup_nonneg hT f hf_nn hf_le
  have hψ_le : ∀ r : ℝ, ψ r ≤ M_bd := monotoneSup_le hT hM f hf_le
  have hψ_mono : Monotone ψ := monotoneSup_monotone hT f hf_nn hf_le
  have hint_sub : ∀ c : ℝ, 0 ≤ c →
      IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1) * ψ (c - v)) volume 0 c := fun c hc0 ↦ by
    have hm : Measurable (fun v : ℝ ↦ v ^ (β - 1) * ψ (c - v)) :=
      (measurable_id.pow_const _).mul
        (hψ_mono.measurable.comp (measurable_const.sub measurable_id))
    refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith only [hβ]) :
        IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1)) volume 0 c).const_mul M_bd).mono_fun'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    rw [uIoc_of_le hc0] at hv
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _) (hψ_nn _)), mul_comm M_bd _]
    exact mul_le_mul_of_nonneg_left (hψ_le _) (Real.rpow_nonneg hv.1.le _)
  have hψ_step : ∀ r ∈ Ioc 0 T_r,
      ψ r ≤ A * r ^ ((1 : ℝ) - 1) + B * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * ψ s := by
    intro r hr
    rw [sub_self, Real.rpow_zero, mul_one, show ψ r = sSup (f '' Icc 0 (min r T_r)) from by
      simp [ψ, monotoneSup, hr.1.le.not_gt]]
    refine csSup_le (monotoneSup_nonempty hT f hr.1.le) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hur : u ≤ r := hu.2.trans (min_le_left _ _)
    have huT : u ≤ T_r := hu.2.trans (min_le_right _ _)
    have hch1 : ∫ s in (0 : ℝ)..u, (u - s) ^ (β - 1) * ψ s =
        ∫ v in (0 : ℝ)..u, v ^ (β - 1) * ψ (u - v) := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun v ↦ v ^ (β - 1) * ψ (u - v)) u (a := (0 : ℝ)) (b := u)
    have hch2 : ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * ψ s =
        ∫ v in (0 : ℝ)..r, v ^ (β - 1) * ψ (r - v) := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun v ↦ v ^ (β - 1) * ψ (r - v)) r (a := (0 : ℝ)) (b := r)
    have hint_mono : ∫ s in (0 : ℝ)..u, (u - s) ^ (β - 1) * ψ s ≤
        ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * ψ s := by
      rw [hch1, hch2]
      have hi1 : ∫ v in (0 : ℝ)..u, v ^ (β - 1) * ψ (u - v) ≤
          ∫ v in (0 : ℝ)..u, v ^ (β - 1) * ψ (r - v) := by
        rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hu1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp (hint_sub u hu.1)
        have hu2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mp
          ((hint_sub r hr.1.le).mono_set
            (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hu.1, hur⟩))))
        refine integral_mono_ae hu1 hu2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        exact mul_le_mul_of_nonneg_left (hψ_mono (sub_le_sub_right hur v))
          (Real.rpow_nonneg hv.1.le _)
      have hi2 : ∫ v in (0 : ℝ)..u, v ^ (β - 1) * ψ (r - v) ≤
          ∫ v in (0 : ℝ)..r, v ^ (β - 1) * ψ (r - v) := by
        refine intervalIntegral.integral_mono_interval le_rfl hu.1 hur ?_ (hint_sub r hr.1.le)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact mul_nonneg (Real.rpow_nonneg hv.1.le _) (hψ_nn _)
      exact hi1.trans hi2
    exact (hf_step u ⟨hu.1, huT⟩).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_mono hB))
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hml_mono : ∀ t ∈ Icc 0 T_r,
      Real.mittagLeffler β 1 (B * Real.Gamma β * t ^ β) ≤
        Real.mittagLeffler β 1 (B * Real.Gamma β * T_r ^ β) := fun t ht ↦
    mittagLeffler_mono_of_nonneg hβ zero_lt_one
      (mul_nonneg (mul_nonneg hB hGβ.le) (Real.rpow_nonneg ht.1 _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hβ.le) (mul_nonneg hB hGβ.le))
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hf0 := hf_step 0 ⟨le_rfl, hT⟩
    rw [intervalIntegral.integral_same, mul_zero, add_zero] at hf0
    have hml0 := hml_mono 0 ⟨le_rfl, hT⟩
    rw [Real.zero_rpow hβ.ne', mul_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one] at hml0
    exact hf0.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hml0 hA)
  · have hgr := fractional_gronwall_rpow_mittagLeffler (γ := 1) hβ zero_lt_one hA
      (fun s _ ↦ hψ_nn s) (hψ_mono.intervalIntegrable) (fun _ _ ↦ hB)
      (fun _ _ _ _ _ ↦ le_rfl) hψ_step (t := t) ⟨ht_pos, ht.2⟩ le_rfl
    rw [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, mul_one] at hgr
    exact (le_monotoneSup f hf_le ht).trans
      (hgr.trans (mul_le_mul_of_nonneg_left (hml_mono t ht) hA))

private lemma measurable_deriv_da {σ σ' : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) : Measurable σ' := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (σ (x + ((m + 1 : ℕ) : ℝ)⁻¹) - σ x) * ((m + 1 : ℕ) : ℝ)
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦
    (((hσ.comp (continuous_id.add continuous_const)).sub hσ).mul continuous_const).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hm : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
    · simpa only [add_zero, Function.comp_def] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hm)
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, inv_eq_zero]; positivity
  exact ((hasDerivAt_iff_tendsto_slope.mp (hσ' x)).comp h0).congr fun m ↦ by
    simp [f, slope_def_field, div_eq_mul_inv, mul_comm]

private lemma isPred_deriv_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable 𝒢 X) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω)) :=
  ((measurable_deriv_da hσ.continuous hσ').comp hX.measurable).stronglyMeasurable

private lemma rpow_sq_da {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm a 2]

private lemma eLpNorm_two_sq_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (eLpNorm g 2 P).toReal ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
  have hL2 : eLpNorm g 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hc : (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) := by
      ext ω
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hc, ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.rpow_two] at hL2
  have htr := congrArg ENNReal.toReal hL2
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr

private lemma eLpNorm_two_le_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) {C : ℝ}
    (hle : ∫ ω, g ω ^ 2 ∂P ≤ C) :
    (eLpNorm g 2 P).toReal ≤ Real.sqrt C := by
  rw [← Real.sqrt_sq ENNReal.toReal_nonneg, eLpNorm_two_sq_da hg]
  exact Real.sqrt_le_sqrt hle

private lemma integral_sq_add_le_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω ↦ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul 2
  have h2 : Integrable (fun ω ↦ 2 * g ω ^ 2) P := hg.integrable_sq.const_mul 2
  have hm := integral_mono (hf.add hg).integrable_sq (h1.fun_add h2) fun ω ↦ by
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f ω - g ω)]
  dsimp only [Pi.add_apply] at hm
  rwa [integral_add h1 h2, integral_const_mul, integral_const_mul] at hm

private lemma integral_sq_sub_le_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, neg_sq] using integral_sq_add_le_da hf hg.neg

private lemma deriv_mul_memLp_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {k : ℕ} {X U : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * U s ω))
    {s : ℝ≥0} (hU_lp : MemLp (U s) (2 * k : ℕ) P) {M : ℝ}
    (hU_le : (eLpNorm (U s) (2 * k : ℕ) P).toReal ≤ M) :
    MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P).toReal ≤ (L : ℝ) * M := by
  have hsm : AEStronglyMeasurable (fun ω ↦ σ' (X s ω) * U s ω) P :=
    ((hpred.stronglyAdapted s).mono (𝒢.le s)).aestronglyMeasurable
  have hnorm : ∀ ω, ‖σ' (X s ω) * U s ω‖ ≤ ‖((L : ℝ) • U s) ω‖ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _)) (abs_nonneg _)
  have hle : eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ≤
      eLpNorm ((L : ℝ) • U s) (2 * k : ℕ) P := eLpNorm_mono hsm hnorm
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg] at hle
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hU_lp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr
  exact ⟨(hU_lp.const_smul (L : ℝ)).mono hsm (ae_of_all P hnorm),
    htr.trans (mul_le_mul_of_nonneg_left hU_le L.coe_nonneg)⟩

private lemma bi_volterra_deriv_mul_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {X U : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable 𝒢 X) (hU_pred : IsStronglyPredictable 𝒢 U)
    (hU_lp : ∀ s ≤ T, MemLp (U s) 2 P) {M : ℝ} (hU_le : ∀ s ≤ T, (eLpNorm (U s) 2 P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * U s ω')) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hG_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * U s ω) :=
    (isPred_deriv_da hσ hσ' hX_pred).mul hU_pred
  have hbd : ∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * M := fun s hs ↦
    deriv_mul_memLp_da hσ hσ' hG_pred (h2 ▸ hU_lp s hs) (h2 ▸ hU_le s hs)
  exact brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
    (fun s hs ↦ (hbd s (hs.2.trans ht)).1) (fun s hs ↦ (hbd s (hs.2.trans ht)).2)
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)

private lemma integral_volterraKernel_sq_le_da {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have heq : ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_da (sub_nonneg.mpr hs.2.le), mul_comm 2 α]
  rw [heq, TauCeti.integral_sub_rpow (by linarith) 0 (t : ℝ), sub_zero]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (by exact_mod_cast ht) h2α1.le) h2α1.le

private lemma integral_sq_volterraIto_sub_da {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {C_V : ℝ} (hC_V : 0 ≤ C_V)
    (hker_V : ∀ {k : ℕ}, 1 ≤ k → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ →
      ∀ {G : ℝ≥0 → Ω → ℝ}, IsStronglyPredictable 𝒢 G →
      (∀ s ∈ Ioc 0 t₂, MemLp (G s) (2 * k : ℕ) P) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioc 0 t₂, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M) →
      (eLpNorm (fun ω ↦
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω) t₂ ω -
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω) t₁ ω)
        (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C_V * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2))
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable 𝒢 G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ M)
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ∫ ω, (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) ^ 2
        ∂P ≤ M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hmem : ∀ r ≤ T, MemLp (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (r : ℝ) (s : ℝ) * G s ω') r) 2 P := fun r hr ↦ by
    have hf_int := intervalIntegrable_volterraKernel_sq hα_lo r.coe_nonneg
    exact h2 ▸ memLp_kernel_itoIntegral_two_mul_of_le (t := r) hW hc (k := 1) le_rfl
      (measurable_volterraKernel α (r : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
      hG_pred (fun s hs ↦ hG_lp s (hs.2.trans hr)) measurable_const
      (fun s hs ↦ hG_le s (hs.2.trans hr)) (by simpa only [mul_pow] using hf_int.mul_const (M ^ 2))
  have hdiff : MemLp (fun ω ↦
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) 2 P :=
    (hmem t₁ ht₁).sub (hmem t₂ ht₂)
  rw [← eLpNorm_two_sq_da hdiff]
  have hsq1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  have hsq_rhs : (M * Real.sqrt C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (α + 1 / 2)) ^ 2 =
      M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_V, rpow_sq_da (abs_nonneg _),
      show 2 * (α + 1 / 2) = 2 * α + 1 by ring]
  rw [← hsq_rhs]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  rcases le_total t₁ t₂ with h12 | h21
  · have hneg : (fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) =
        -(fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω) := by
      ext ω; simp
    have hbd := hker_V (k := 1) le_rfl h12 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₂)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₂))
    rw [hsq1, one_mul, ← h2] at hbd
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12))]
    exact hbd
  · have hbd := hker_V (k := 1) le_rfl h21 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₁)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₁))
    rw [hsq1, one_mul, ← h2] at hbd
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21))]
    exact hbd

/-! ### 2. Abstract uniform $L^2$ discrete Volterra approximation (`\eqref{g1}`, `\eqref{g2}`) -/

private lemma integral_sq_discreteVolterra_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (T : ℝ≥0)
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {M_F : ℝ} (hMF : 0 ≤ M_F)
    {m : ℕ} {X F Y_m : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable 𝒢 X)
    (hF_lp : ∀ t ≤ T, MemLp (F t) 2 P)
    (hF_bd : ∀ t ≤ T, ∫ ω, F t ω ^ 2 ∂P ≤ M_F)
    (hYm : IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y_m) :
    ∀ t ≤ T, ∫ ω, Y_m t ω ^ 2 ∂P ≤
      2 * M_F * Real.mittagLeffler (2 * α + 1) 1
        (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1)) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨M_Ym_raw, hM_Ym_raw⟩ := hYm.eLpNorm_two_bdd
  let M_Ym : ℝ := max M_Ym_raw 0
  have hM_Ym_nn : 0 ≤ M_Ym := le_max_right _ _
  have hYm_le : ∀ t ≤ T, (eLpNorm (Y_m t) 2 P).toReal ≤ M_Ym := fun t ht ↦
    (hM_Ym_raw t ht).trans (le_max_left _ _)
  let f : ℝ → ℝ := fun u ↦ ∫ ω, Y_m (Real.toNNReal u) ω ^ 2 ∂P
  let ψ : ℝ → ℝ := monotoneSup (T : ℝ) f
  have hf_nn : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ f u := fun u _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hf_le : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), f u ≤ M_Ym ^ 2 := fun u hu ↦ by
    have huT : Real.toNNReal u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    dsimp only [f]
    rw [← eLpNorm_two_sq_da (hYm.memLp_two (Real.toNNReal u) huT)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hYm_le (Real.toNNReal u) huT) 2
  have hψ_mono := monotoneSup_monotone T.coe_nonneg f hf_nn hf_le
  have hψ_nn := monotoneSup_nonneg T.coe_nonneg f hf_nn hf_le
  have hψ_le := monotoneSup_le T.coe_nonneg (sq_nonneg M_Ym) f hf_le
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * Y_m (etaLeft m s) ω
  have hG_pred : IsStronglyPredictable 𝒢 G :=
    (isPred_deriv_da hσ hσ' hX_pred).mul
      (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m)
  have hf_step : ∀ u ∈ Icc (0 : ℝ) (T : ℝ),
      f u ≤ 2 * M_F + 2 * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s := by
    intro u hu
    let τ : ℝ≥0 := ⟨u, hu.1⟩
    have hτT : τ ≤ T := hu.2
    have hf_eq : f u = ∫ ω, Y_m τ ω ^ 2 ∂P := by
      dsimp only [f]; rw [show Real.toNNReal u = τ from Real.toNNReal_of_nonneg hu.1]
    have hbi := bi_volterra_deriv_mul_da hα_lo hσ hσ' hX_pred
      (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m)
      (fun s hs ↦ hYm.memLp_two _ ((etaLeft_le m s).trans hs))
      (fun s hs ↦ hYm_le _ ((etaLeft_le m s).trans hs)) hτT
    have hae_sq : (fun ω ↦ Y_m τ ω ^ 2) =ᵐ[P] fun ω ↦ (F τ ω +
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω') τ ω) ^ 2 := by
      filter_upwards [hYm.eq_ae τ hτT] with ω hω; rw [hω]
    have hsplit : ∫ ω, Y_m τ ω ^ 2 ∂P ≤ 2 * ∫ ω, F τ ω ^ 2 ∂P +
        2 * ∫ ω, hW.itoIntegral (fun s ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω') τ ω ^ 2
          ∂P := by
      rw [integral_congr_ae hae_sq]
      exact integral_sq_add_le_da (hF_lp τ hτT) (hW.memLp_itoIntegral hcW hbi τ)
    have hG_sq : ∀ s ∈ Ioc 0 τ, ∫ ω, G s ω ^ 2 ∂P ≤ (L : ℝ) ^ 2 * ψ (s : ℝ) := by
      intro s hs
      have hsT : s ≤ T := hs.2.trans hτT
      have hetaT : etaLeft m s ≤ T := (etaLeft_le m s).trans hsT
      have hG_lp : MemLp (G s) 2 P := by
        have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
        exact h2 ▸ (deriv_mul_memLp_da hσ hσ' hG_pred (h2 ▸ hYm.memLp_two _ hetaT)
          (h2 ▸ hYm_le _ hetaT)).1
      have hmono := integral_mono hG_lp.integrable_sq
        ((hYm.memLp_two _ hetaT).integrable_sq.const_mul ((L : ℝ) ^ 2)) fun ω ↦ by
          dsimp only [G]; rw [mul_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) 2
          rw [sq_abs] at hsq
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [integral_const_mul] at hmono
      have hf_eta : ∫ ω, Y_m (etaLeft m s) ω ^ 2 ∂P = f (etaLeft m s : ℝ) := by
        dsimp only [f]; rw [Real.toNNReal_coe]
      have hψ_eta : f (etaLeft m s : ℝ) ≤ ψ (s : ℝ) :=
        (le_monotoneSup f hf_le ⟨(etaLeft m s).coe_nonneg, by exact_mod_cast hetaT⟩).trans
          (hψ_mono (by exact_mod_cast etaLeft_le m s))
      exact hmono.trans (mul_le_mul_of_nonneg_left (hf_eta ▸ hψ_eta) (sq_nonneg _))
    have hfg_int : IntervalIntegrable
        (fun s ↦ volterraKernel α (τ : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * ψ s)) volume 0 (τ : ℝ) := by
      have hm : Measurable (fun s ↦ volterraKernel α (τ : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * ψ s)) :=
        ((measurable_volterraKernel α (τ : ℝ)).pow_const 2).mul
          (measurable_const.mul hψ_mono.measurable)
      refine ((intervalIntegrable_volterraKernel_sq hα_lo τ.coe_nonneg).const_mul
        ((L : ℝ) ^ 2 * M_Ym ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hψ_nn s))),
        mul_comm ((L : ℝ) ^ 2 * M_Ym ^ 2) _]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hψ_le s) (sq_nonneg _)) (sq_nonneg _)
    have hito_bd := integral_sq_itoIntegral_kernel_mul_le hW hcW
      (measurable_volterraKernel α (τ : ℝ)) (measurable_const.mul hψ_mono.measurable) hbi
      hG_sq hfg_int
    have hint_eq : ∫ s in (0 : ℝ)..(τ : ℝ),
        volterraKernel α (τ : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * ψ s) =
        (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s := by
      rw [← intervalIntegral.integral_const_mul, show (τ : ℝ) = u from rfl,
        intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_da (sub_nonneg.mpr hs.2.le),
        show 2 * α = (2 * α + 1) - 1 by ring]
      ring
    rw [hf_eq]
    have h1 := mul_le_mul_of_nonneg_left (hF_bd τ hτT) zero_le_two
    have h2 := mul_le_mul_of_nonneg_left (hito_bd.trans_eq hint_eq) zero_le_two
    linarith
  have hgr := monotone_sup_fractional_gronwall h2α1 T.coe_nonneg (mul_nonneg zero_le_two hMF)
    (by positivity) (sq_nonneg M_Ym) f hf_nn hf_le hf_step
  intro t ht
  have hf_t := hgr (t : ℝ) ⟨t.coe_nonneg, ht⟩
  dsimp only [f] at hf_t
  rwa [Real.toNNReal_coe] at hf_t

private lemma integral_sq_discreteVolterra_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (T : ℝ≥0)
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {M_F C_F : ℝ} (hMF : 0 ≤ M_F) (hCF : 0 ≤ C_F) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {m : ℕ}, ∀ {X F Y_m : ℝ≥0 → Ω → ℝ},
      IsStronglyPredictable 𝒢 X →
      (∀ t ≤ T, MemLp (F t) 2 P) →
      (∀ t ≤ T, ∫ ω, F t ω ^ 2 ∂P ≤ M_F) →
      (∀ t₁ ≤ T, ∀ t₂ ≤ T,
        ∫ ω, (F t₁ ω - F t₂ ω) ^ 2 ∂P ≤ C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y_m →
      ∀ t₁ ≤ T, ∀ t₂ ≤ T,
        ∫ ω, (Y_m t₁ ω - Y_m t₂ ω) ^ 2 ∂P ≤ C₂ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hcW hα_lo hα_hi
  let C₁ : ℝ := 2 * M_F * Real.mittagLeffler (2 * α + 1) 1
    (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1))
  let C₂ : ℝ := 2 * C_F + 2 * ((L : ℝ) * Real.sqrt C₁) ^ 2 * C_V
  refine ⟨C₂, by positivity, fun {m X F Y_m} hX_pred hF_lp hF_bd hF_hol hYm t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hYm_sq := integral_sq_discreteVolterra_le_unif hW hcW hα_lo T hσ hσ' hMF hX_pred
    hF_lp hF_bd hYm
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * Y_m (etaLeft m s) ω
  have hG_pred : IsStronglyPredictable 𝒢 G :=
    (isPred_deriv_da hσ hσ' hX_pred).mul
      (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m)
  have hG_bd : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P ∧
      (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * Real.sqrt C₁ := fun s hs ↦ by
    have hetaT : etaLeft m s ≤ T := (etaLeft_le m s).trans hs
    have hYm_eLp := eLpNorm_two_le_of_integral_sq_le (hYm.memLp_two _ hetaT) (hYm_sq _ hetaT)
    exact deriv_mul_memLp_da hσ hσ' hG_pred (h2 ▸ hYm.memLp_two _ hetaT) (h2 ▸ hYm_eLp)
  let I_m : ℝ≥0 → Ω → ℝ := fun r ω ↦
    hW.itoIntegral (fun s ω' ↦ volterraKernel α (r : ℝ) (s : ℝ) * G s ω') r ω
  have hbi : ∀ r ≤ T, BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (r : ℝ) (s : ℝ) * G s ω') := fun r hr ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (r : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
      (fun s hs ↦ (hG_bd s (hs.2.trans hr)).1) (fun s hs ↦ (hG_bd s (hs.2.trans hr)).2)
      (intervalIntegrable_volterraKernel_sq hα_lo r.coe_nonneg)
  have hae : (fun ω ↦ (Y_m t₁ ω - Y_m t₂ ω) ^ 2) =ᵐ[P]
      fun ω ↦ ((F t₁ ω - F t₂ ω) + (I_m t₁ ω - I_m t₂ ω)) ^ 2 := by
    filter_upwards [hYm.eq_ae t₁ ht₁, hYm.eq_ae t₂ ht₂] with ω h1 h2
    rw [h1, h2]; ring
  rw [integral_congr_ae hae]
  have hsplit := integral_sq_add_le_da ((hF_lp t₁ ht₁).sub (hF_lp t₂ ht₂))
    ((hW.memLp_itoIntegral hcW (hbi t₁ ht₁) t₁).sub (hW.memLp_itoIntegral hcW (hbi t₂ ht₂) t₂))
  have hI_hol := integral_sq_volterraIto_sub_da hW hcW hα_lo hC_V_pos.le hker_V hG_pred
    (fun s hs ↦ (hG_bd s hs).1) (by positivity) (fun s hs ↦ (hG_bd s hs).2) ht₁ ht₂
  have h1 := mul_le_mul_of_nonneg_left (hF_hol t₁ ht₁ t₂ ht₂) zero_le_two
  have h2' := mul_le_mul_of_nonneg_left hI_hol zero_le_two
  calc ∫ ω, ((F t₁ ω - F t₂ ω) + (I_m t₁ ω - I_m t₂ ω)) ^ 2 ∂P
      ≤ 2 * ∫ ω, (F t₁ ω - F t₂ ω) ^ 2 ∂P + 2 * ∫ ω, (I_m t₁ ω - I_m t₂ ω) ^ 2 ∂P := hsplit
    _ ≤ 2 * (C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) +
          2 * (((L : ℝ) * Real.sqrt C₁) ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) :=
        add_le_add h1 h2'
    _ = C₂ * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by dsimp only [C₂]; ring

/-- Uniform $L^2(P)$ discrete approximation error bound (`\eqref{g1}`–`\eqref{g2}`,
`main.tex:1646–1667`): there exists a constant $C > 0$ depending only on $\alpha, T, L, M_F, C_F$
such that every continuous linear Volterra solution `Y` and its `etaLeft m`-discretization `Y_m`
with the same forcing `F` satisfy $\mathbb{E}[|Y_t - Y_{m,t}|^2] \le C m^{-(2\alpha + 1)}$
for all $t \in [0, T]$ and all $m \ge 1$. -/
theorem integral_sq_generalVolterra_sub_discreteVolterra_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2) (T : ℝ≥0)
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {M_F C_F : ℝ} (hMF : 0 ≤ M_F) (hCF : 0 ≤ C_F) :
    ∃ C > 0, ∀ {m : ℕ}, 0 < m → ∀ {X F Y Y_m : ℝ≥0 → Ω → ℝ},
      IsStronglyPredictable 𝒢 X →
      IsStronglyPredictable 𝒢 F →
      (∀ t ≤ T, MemLp (F t) 2 P) →
      (∀ t ≤ T, ∫ ω, F t ω ^ 2 ∂P ≤ M_F) →
      (∀ t₁ ≤ T, ∀ t₂ ≤ T,
        ∫ ω, (F t₁ ω - F t₂ ω) ^ 2 ∂P ≤ C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) →
      IsGeneralVolterraSolution 𝒢 P hW α T F (fun s ω y ↦ σ' (X s ω) * y) Y →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y_m →
      ∀ t ≤ T, ∫ ω, (Y t ω - Y_m t ω) ^ 2 ∂P ≤ C * (m : ℝ) ^ (-(2 * α + 1)) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨C₂, hC₂_nn, hYm_hol⟩ :=
    integral_sq_discreteVolterra_sub_le hW hcW hα_lo hα_hi T hσ hσ' hMF hCF
  let ML_T : ℝ := Real.mittagLeffler (2 * α + 1) 1
    (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1))
  have hML_pos : 0 < ML_T := Real.mittagLeffler_pos h2α1 zero_lt_one (by
    have := Real.Gamma_pos_of_pos h2α1; positivity)
  let C_raw : ℝ := 2 * (L : ℝ) ^ 2 * C₂ * ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) * ML_T
  have hC_raw_nn : 0 ≤ C_raw := by positivity
  refine ⟨C_raw + 1, by positivity,
    fun {m} hm {X F Y Y_m} hX_pred _ hF_lp hF_bd hF_hol hY hYm t ht ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨M_Y_raw, hM_Y_raw⟩ := hY.eLpNorm_two_bdd
  obtain ⟨M_Ym_raw, hM_Ym_raw⟩ := hYm.eLpNorm_two_bdd
  let M_Y : ℝ := max M_Y_raw 0
  let M_Ym : ℝ := max M_Ym_raw 0
  have hY_le : ∀ s ≤ T, (eLpNorm (Y s) 2 P).toReal ≤ M_Y := fun s hs ↦
    (hM_Y_raw s hs).trans (le_max_left _ _)
  have hYm_le : ∀ s ≤ T, (eLpNorm (Y_m s) 2 P).toReal ≤ M_Ym := fun s hs ↦
    (hM_Ym_raw s hs).trans (le_max_left _ _)
  let f : ℝ → ℝ := fun u ↦ ∫ ω, (Y (Real.toNNReal u) ω - Y_m (Real.toNNReal u) ω) ^ 2 ∂P
  let ψ : ℝ → ℝ := monotoneSup (T : ℝ) f
  have hf_nn : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ f u := fun _ _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hf_le : ∀ u ∈ Icc (0 : ℝ) (T : ℝ), f u ≤ (M_Y + M_Ym) ^ 2 := fun u hu ↦ by
    have huT : Real.toNNReal u ≤ T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    dsimp only [f]
    change ∫ ω, (Y (Real.toNNReal u) - Y_m (Real.toNNReal u)) ω ^ 2 ∂P ≤ _
    rw [← eLpNorm_two_sq_da ((hY.memLp_two _ huT).sub (hYm.memLp_two _ huT))]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((eLpNorm_sub_toReal_le one_le_two (hY.memLp_two _ huT) (hYm.memLp_two _ huT)).trans
        (add_le_add (hY_le _ huT) (hYm_le _ huT))) 2
  have hψ_mono := monotoneSup_monotone T.coe_nonneg f hf_nn hf_le
  have hψ_nn := monotoneSup_nonneg T.coe_nonneg f hf_nn hf_le
  have hψ_le := monotoneSup_le T.coe_nonneg (sq_nonneg (M_Y + M_Ym)) f hf_le
  let D_m : ℝ := 2 * (L : ℝ) ^ 2 * C₂ * (m : ℝ) ^ (-(2 * α + 1))
  have hD_m_nn : 0 ≤ D_m := by positivity
  let A_m : ℝ := D_m * ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1))
  have hA_m_nn : 0 ≤ A_m := by positivity
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (Y s ω - Y_m (etaLeft m s) ω)
  have hG_pred : IsStronglyPredictable 𝒢 G :=
    (isPred_deriv_da hσ hσ' hX_pred).mul
      (hY.stronglyPredictable.sub
        (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m))
  have hf_step : ∀ u ∈ Icc (0 : ℝ) (T : ℝ),
      f u ≤ A_m + 2 * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s := by
    intro u hu
    let τ : ℝ≥0 := ⟨u, hu.1⟩
    have hτT : τ ≤ T := hu.2
    have hbi_Y := bi_volterra_deriv_mul_da hα_lo hσ hσ' hX_pred hY.stronglyPredictable
      hY.memLp_two hY_le hτT
    have hbi_Ym := bi_volterra_deriv_mul_da hα_lo hσ hσ' hX_pred
      (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m)
      (fun s hs ↦ hYm.memLp_two _ ((etaLeft_le m s).trans hs))
      (fun s hs ↦ hYm_le _ ((etaLeft_le m s).trans hs)) hτT
    have hsub := (hW.itoIntegral_sub_indist hcW hbi_Y hbi_Ym).ae_eq_eval τ
    have hsub_fn :
        (fun (s : ℝ≥0) ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * (σ' (X s ω') * Y s ω')) -
        (fun (s : ℝ≥0) ω' ↦
          volterraKernel α (τ : ℝ) (s : ℝ) * (σ' (X s ω') * Y_m (etaLeft m s) ω')) =
        fun (s : ℝ≥0) ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω' := by
      ext s ω'; dsimp only [Pi.sub_apply, G]; ring
    rw [hsub_fn] at hsub
    have hdiff_ae : (fun ω ↦ (Y τ ω - Y_m τ ω) ^ 2) =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω') τ ω ^ 2 := by
      filter_upwards [hY.eq_ae τ hτT, hYm.eq_ae τ hτT, hsub] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h3
      rw [h1, h2, add_sub_add_left_eq_sub, h3]
    have hG_sq : ∀ s ∈ Ioc 0 τ, ∫ ω, G s ω ^ 2 ∂P ≤ 2 * (L : ℝ) ^ 2 * ψ (s : ℝ) + D_m := by
      intro s hs
      have hsT : s ≤ T := hs.2.trans hτT
      have hetaT : etaLeft m s ≤ T := (etaLeft_le m s).trans hsT
      have hdiff_lp : MemLp (fun ω ↦ Y s ω - Y_m (etaLeft m s) ω) 2 P :=
        (hY.memLp_two s hsT).sub (hYm.memLp_two _ hetaT)
      have hG_lp : MemLp (G s) 2 P := by
        have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
        exact h2 ▸ (deriv_mul_memLp_da hσ hσ' hG_pred (h2 ▸ hdiff_lp)
          (M := (eLpNorm (fun ω ↦ Y s ω - Y_m (etaLeft m s) ω) 2 P).toReal) le_rfl).1
      have hmono := integral_mono hG_lp.integrable_sq
        (hdiff_lp.integrable_sq.const_mul ((L : ℝ) ^ 2)) fun ω ↦ by
          dsimp only [G]; rw [mul_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) 2
          rw [sq_abs] at hsq
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [integral_const_mul] at hmono
      have hsplit_eq : (fun ω ↦ Y s ω - Y_m (etaLeft m s) ω) =
          fun ω ↦ (Y s ω - Y_m s ω) + (Y_m s ω - Y_m (etaLeft m s) ω) := by ext ω; ring
      have hsplit := integral_sq_add_le_da ((hY.memLp_two s hsT).sub (hYm.memLp_two s hsT))
        ((hYm.memLp_two s hsT).sub (hYm.memLp_two _ hetaT))
      dsimp only [Pi.sub_apply] at hsplit
      simp_rw [← congrFun hsplit_eq] at hsplit
      have hhol := hYm_hol hX_pred hF_lp hF_bd hF_hol hYm s hsT (etaLeft m s) hetaT
      have hdt : |(s : ℝ) - (etaLeft m s : ℝ)| ^ (2 * α + 1) ≤ (m : ℝ) ^ (-(2 * α + 1)) := by
        have hp := Real.rpow_le_rpow (abs_nonneg _) (self_sub_etaLeft_le_inv hm s) h2α1.le
        rwa [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul hm_pos.le, neg_one_mul] at hp
      have hf_s : ∫ ω, (Y s ω - Y_m s ω) ^ 2 ∂P = f (s : ℝ) := by
        dsimp only [f]; rw [Real.toNNReal_coe]
      have hψ_s : f (s : ℝ) ≤ ψ (s : ℝ) := le_monotoneSup f hf_le ⟨s.coe_nonneg, hsT⟩
      have hhol' := hhol.trans (mul_le_mul_of_nonneg_left hdt hC₂_nn)
      have hbd1 : ∫ ω, (Y s ω - Y_m (etaLeft m s) ω) ^ 2 ∂P ≤
          2 * ψ (s : ℝ) + 2 * (C₂ * (m : ℝ) ^ (-(2 * α + 1))) := by
        calc ∫ ω, (Y s ω - Y_m (etaLeft m s) ω) ^ 2 ∂P
            ≤ 2 * ∫ ω, (Y s ω - Y_m s ω) ^ 2 ∂P +
                2 * ∫ ω, (Y_m s ω - Y_m (etaLeft m s) ω) ^ 2 ∂P := hsplit
          _ ≤ 2 * ψ (s : ℝ) + 2 * (C₂ * (m : ℝ) ^ (-(2 * α + 1))) := by
              rw [hf_s]; exact add_le_add (mul_le_mul_of_nonneg_left hψ_s zero_le_two)
                (mul_le_mul_of_nonneg_left hhol' zero_le_two)
      calc ∫ ω, G s ω ^ 2 ∂P
          ≤ (L : ℝ) ^ 2 * ∫ ω, (Y s ω - Y_m (etaLeft m s) ω) ^ 2 ∂P := hmono
        _ ≤ (L : ℝ) ^ 2 * (2 * ψ (s : ℝ) + 2 * (C₂ * (m : ℝ) ^ (-(2 * α + 1)))) :=
            mul_le_mul_of_nonneg_left hbd1 (sq_nonneg _)
        _ = 2 * (L : ℝ) ^ 2 * ψ (s : ℝ) + D_m := by dsimp only [D_m]; ring
    have hfg_int : IntervalIntegrable
        (fun s ↦ volterraKernel α (τ : ℝ) s ^ 2 * (2 * (L : ℝ) ^ 2 * ψ s + D_m))
        volume 0 (τ : ℝ) := by
      have hm_meas : Measurable
          (fun s ↦ volterraKernel α (τ : ℝ) s ^ 2 * (2 * (L : ℝ) ^ 2 * ψ s + D_m)) :=
        ((measurable_volterraKernel α (τ : ℝ)).pow_const 2).mul
          ((measurable_const.mul hψ_mono.measurable).add measurable_const)
      refine ((intervalIntegrable_volterraKernel_sq hα_lo τ.coe_nonneg).const_mul
        (2 * (L : ℝ) ^ 2 * (M_Y + M_Ym) ^ 2 + D_m)).mono_fun' hm_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
      have hrhs_nn : 0 ≤ 2 * (L : ℝ) ^ 2 * ψ s + D_m := by
        have := hψ_nn s; positivity
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hrhs_nn),
        mul_comm (2 * (L : ℝ) ^ 2 * (M_Y + M_Ym) ^ 2 + D_m) _]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left (hψ_le s) (by positivity)) le_rfl
    have hbi_diff : BrownianIntegrable 𝒢 P
        (fun s ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω') := by
      let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ Y s ω - Y_m (etaLeft m s) ω
      have hU_pred : IsStronglyPredictable 𝒢 U :=
        hY.stronglyPredictable.sub
          (isStronglyPredictable_etaLeft_comp hYm.stronglyPredictable.stronglyAdapted m)
      have hU_lp : ∀ s ≤ T, MemLp (U s) 2 P := fun s hs ↦
        (hY.memLp_two s hs).sub (hYm.memLp_two _ ((etaLeft_le m s).trans hs))
      have hU_le : ∀ s ≤ T, (eLpNorm (U s) 2 P).toReal ≤ M_Y + M_Ym := fun s hs ↦
        (eLpNorm_sub_toReal_le one_le_two (hY.memLp_two s hs)
          (hYm.memLp_two _ ((etaLeft_le m s).trans hs))).trans
          (add_le_add (hY_le s hs) (hYm_le _ ((etaLeft_le m s).trans hs)))
      exact bi_volterra_deriv_mul_da hα_lo hσ hσ' hX_pred hU_pred hU_lp hU_le hτT
    have hito_bd := integral_sq_itoIntegral_kernel_mul_le hW hcW
      (measurable_volterraKernel α (τ : ℝ))
      ((measurable_const.mul hψ_mono.measurable).add measurable_const)
      hbi_diff hG_sq hfg_int
    have hsplit_int : ∫ s in (0 : ℝ)..(τ : ℝ),
        volterraKernel α (τ : ℝ) s ^ 2 * (2 * (L : ℝ) ^ 2 * ψ s + D_m) =
        2 * (L : ℝ) ^ 2 * (∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s) +
          D_m * ∫ s in (0 : ℝ)..(τ : ℝ), volterraKernel α (τ : ℝ) s ^ 2 := by
      have hi1 : IntervalIntegrable
          (fun s ↦ 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * ψ s)) volume 0 (τ : ℝ) := by
        have hm1 : Measurable (fun s ↦ 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * ψ s)) :=
          measurable_const.mul (((measurable_volterraKernel α (τ : ℝ)).pow_const 2).mul
            hψ_mono.measurable)
        refine ((intervalIntegrable_volterraKernel_sq hα_lo τ.coe_nonneg).const_mul
          (2 * (L : ℝ) ^ 2 * (M_Y + M_Ym) ^ 2)).mono_fun' hm1.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
        have hnn : 0 ≤ 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * ψ s) :=
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hψ_nn s))
        rw [Real.norm_of_nonneg hnn, mul_comm (2 * (L : ℝ) ^ 2 * (M_Y + M_Ym) ^ 2) _]
        calc 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * ψ s)
            ≤ 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * (M_Y + M_Ym) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_le s) (sq_nonneg _))
                (by positivity)
          _ = _ := by ring
      have hi2 : IntervalIntegrable (fun s ↦ D_m * volterraKernel α (τ : ℝ) s ^ 2)
          volume 0 (τ : ℝ) :=
        (intervalIntegrable_volterraKernel_sq hα_lo τ.coe_nonneg).const_mul D_m
      have hfn : (fun s ↦ volterraKernel α (τ : ℝ) s ^ 2 * (2 * (L : ℝ) ^ 2 * ψ s + D_m)) =
          fun s ↦ 2 * (L : ℝ) ^ 2 * (volterraKernel α (τ : ℝ) s ^ 2 * ψ s) +
            D_m * volterraKernel α (τ : ℝ) s ^ 2 := by ext s; ring
      have hint_u : ∫ s in (0 : ℝ)..(τ : ℝ), volterraKernel α (τ : ℝ) s ^ 2 * ψ s =
          ∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s := by
        rw [show (τ : ℝ) = u from rfl, intervalIntegral.integral_of_le hu.1,
          intervalIntegral.integral_of_le hu.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_da (sub_nonneg.mpr hs.2.le)]
        congr 2; ring
      rw [hfn, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_u]
    have hker_le := mul_le_mul_of_nonneg_left (integral_volterraKernel_sq_le_da hα_lo hτT) hD_m_nn
    have hf_eq : f u = ∫ ω, (Y τ ω - Y_m τ ω) ^ 2 ∂P := by
      dsimp only [f]; rw [show Real.toNNReal u = τ from Real.toNNReal_of_nonneg hu.1]
    rw [hf_eq, integral_congr_ae hdiff_ae]
    calc ∫ ω, hW.itoIntegral (fun s ω' ↦ volterraKernel α (τ : ℝ) (s : ℝ) * G s ω') τ ω ^ 2 ∂P
        ≤ ∫ s in (0 : ℝ)..(τ : ℝ),
            volterraKernel α (τ : ℝ) s ^ 2 * (2 * (L : ℝ) ^ 2 * ψ s + D_m) := hito_bd
      _ = 2 * (L : ℝ) ^ 2 * (∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s) +
            D_m * ∫ s in (0 : ℝ)..(τ : ℝ), volterraKernel α (τ : ℝ) s ^ 2 := hsplit_int
      _ ≤ A_m + 2 * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..u, (u - s) ^ ((2 * α + 1) - 1) * ψ s := by
          dsimp only [A_m]; linarith [hker_le]
  have hgr := monotone_sup_fractional_gronwall h2α1 T.coe_nonneg hA_m_nn (by positivity)
    (sq_nonneg (M_Y + M_Ym)) f hf_nn hf_le hf_step (t : ℝ) ⟨t.coe_nonneg, ht⟩
  have hf_t : f (t : ℝ) = ∫ ω, (Y t ω - Y_m t ω) ^ 2 ∂P := by
    dsimp only [f]; rw [Real.toNNReal_coe]
  rw [hf_t] at hgr
  refine hgr.trans ?_
  calc A_m * ML_T = C_raw * (m : ℝ) ^ (-(2 * α + 1)) := by
        dsimp only [A_m, D_m, C_raw]; ring
    _ ≤ (C_raw + 1) * (m : ℝ) ^ (-(2 * α + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_nonneg hm_pos.le _)

/-! ### 3. Instantiation `\eqref{conv1}` (`main.tex:1639`) -/

private lemma exists_stronglyPredictable_mod_tildeA1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {A_mod : ℝ≥0 → Ω → ℝ} (hA_pred : IsStronglyPredictable ℱ A_mod)
    (hA_ae : ∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t) :
    ∃ tildeA1_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ tildeA1_mod ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ tildeA1_mod t ω)) ∧
      (∀ t ≤ T, tildeA1_mod t =ᵐ[P] tildeA1 hW α σ' X A_mod t) := by
  have hα_pos : 0 < α + 1 / 2 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (α + 1 / 2)))
  let k₀ : ℕ := max m 1
  have hk₀ : 1 ≤ k₀ := le_max_right _ _
  have hq : 1 < 2 * (k₀ : ℝ) * (α + 1 / 2) := by
    have hm_lt : 1 / (2 * (α + 1 / 2)) < (k₀ : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * (α + 1 / 2))).mp hm_lt]
  obtain ⟨M_A, hM_A_pos, hA_bd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX hk₀
  obtain ⟨C_V, _, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * A_mod s ω
  have hG_pred : IsStronglyPredictable ℱ G :=
    (isPred_deriv_da hσ hσ' hX.stronglyPredictable).mul hA_pred
  have hG_bd : ∀ s ≤ T, MemLp (G s) (2 * k₀ : ℕ) P ∧
      (eLpNorm (G s) (2 * k₀ : ℕ) P).toReal ≤ (L : ℝ) * M_A := fun s hs ↦ by
    obtain ⟨hmem_A, hle_A⟩ := hA_bd hn hs
    exact deriv_mul_memLp_da hσ hσ' hG_pred (hmem_A.ae_eq (hA_ae s hs).symm)
      (by rw [eLpNorm_congr_ae (hA_ae s hs)]; exact hle_A)
  let I_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then tildeA1 hW α σ' X A_mod t ω else 0
  have hI_adapt : StronglyAdapted ℱ I_raw := fun t ↦ by
    by_cases ht : t ≤ T
    · have hf_int := intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg
      have hbi := brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
        (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred hk₀
        (fun s hs ↦ (hG_bd s (hs.2.trans ht)).1) (fun s hs ↦ (hG_bd s (hs.2.trans ht)).2) hf_int
      have heq : I_raw t = hW.itoIntegral (fun s ω' ↦
          volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
        ext ω; simp [I_raw, ht, G]
      rw [heq]
      exact (hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted t
    · have heq : I_raw t = 0 := by ext ω; simp [I_raw, ht]
      rw [heq]; exact stronglyMeasurable_const
  have hI_lp : ∀ t ≤ T, MemLp (I_raw t) (2 * k₀ : ℕ) P := fun t ht ↦ by
    have heq : I_raw t = hW.itoIntegral (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
      ext ω; simp [I_raw, ht, G]
    rw [heq]
    have hconst_int : IntervalIntegrable
        (fun s ↦ (volterraKernel α (t : ℝ) s * ((L : ℝ) * M_A)) ^ 2) volume 0 (t : ℝ) := by
      have heq' : (fun s ↦ (volterraKernel α (t : ℝ) s * ((L : ℝ) * M_A)) ^ 2) =
          fun s ↦ volterraKernel α (t : ℝ) s ^ 2 * ((L : ℝ) * M_A) ^ 2 := by ext s; ring
      rw [heq']
      exact (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).mul_const _
    exact memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc hk₀
      (measurable_volterraKernel α (t : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
      hG_pred (fun s hs ↦ (hG_bd s (hs.2.trans ht)).1) measurable_const
      (fun s hs ↦ (hG_bd s (hs.2.trans ht)).2) hconst_int
  let C_r : ℝ := Real.sqrt (k₀ * (2 * k₀ - 1)) * ((L : ℝ) * M_A) * Real.sqrt C_V
  let C_inc : ℝ≥0 := ⟨C_r, by positivity⟩
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ I_raw t ω - I_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_inc : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := fun s t hst ht ↦ by
    have hfn : (fun ω ↦ I_raw t ω - I_raw s ω) = fun ω ↦
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (t : ℝ) (r : ℝ) * G r ω') t ω -
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * G r ω') s ω := by
      ext ω; simp [I_raw, ht, hst.trans ht, G]
    rw [hfn]
    exact hker_V hk₀ hst hG_pred (fun r hr ↦ (hG_bd r (hr.2.trans ht)).1)
      (mul_nonneg L.coe_nonneg hM_A_pos.le) (fun r hr ↦ (hG_bd r (hr.2.trans ht)).2)
  obtain ⟨tildeA1_mod, hmod_pred, hmod_cont, hmod_ae⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk₀ hq hI_lp hI_inc
  refine ⟨tildeA1_mod, hmod_pred, hmod_cont, fun t ht ↦ ?_⟩
  filter_upwards [hmod_ae t ht] with ω hω
  simpa [I_raw, ht] using hω

/-- Constructs a family `F_mod n` of strongly predictable modifications on `[0, T]` of
$\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$, with uniform-in-`n` and uniform-in-`t` $L^{2k}(P)$
bounds for every $k \ge 1$. -/
theorem exists_stronglyPredictable_mod_tildeA1_add_tildeC {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t) :
    ∃ F_mod : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (F_mod n)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ t ≤ T, F_mod n t =ᵐ[P] fun ω ↦
        tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
        MemLp (F_mod n t) (2 * k : ℕ) P ∧ (eLpNorm (F_mod n t) (2 * k : ℕ) P).toReal ≤ M) := by
  classical
  have hA1 : ∀ n : ℕ, 0 < n → ∃ tildeA1_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ tildeA1_mod ∧
      (∀ t ≤ T, tildeA1_mod t =ᵐ[P] tildeA1 hW α σ' X (A_mod n) t) := fun n hn ↦ by
    obtain ⟨m, hm1, _, hm3⟩ :=
      exists_stronglyPredictable_mod_tildeA1 hW hc hn hα_lo hα_hi hσ hσ' hX
        (hA_pred hn) (hA_ae hn)
    exact ⟨m, hm1, hm3⟩
  have hC : ∀ n : ℕ, 0 < n → ∃ tildeC_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ tildeC_mod ∧
      (∀ t ≤ T, tildeC_mod t =ᵐ[P] tildeC hW n α σ' (X_n n) X t) := fun n hn ↦ by
    obtain ⟨m, hm1, _, hm3, _⟩ :=
      exists_stronglyPredictable_mod_tildeC hW hc hn hα_lo hα_hi hσ hσ' (hX_n hn) hX
    exact ⟨m, hm1, hm3⟩
  let F_mod : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    if hn : 0 < n then fun t ω ↦ (hA1 n hn).choose t ω + (hC n hn).choose t ω
    else fun _ _ ↦ 0
  have hF_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (F_mod n) := fun {n} hn ↦ by
    simp only [F_mod, dite_eq_left hn]
    exact (hA1 n hn).choose_spec.1.add (hC n hn).choose_spec.1
  have hF_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, F_mod n t =ᵐ[P] fun ω ↦
      tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω := fun {n} hn t ht ↦ by
    simp only [F_mod, dite_eq_left hn]
    filter_upwards [(hA1 n hn).choose_spec.2 t ht, (hC n hn).choose_spec.2 t ht] with ω h1 h2
    rw [h1, h2]
  refine ⟨F_mod, hF_pred, hF_ae, fun {k} hk ↦ ?_⟩
  obtain ⟨M_A1, hM_A1_pos, hA1_bd⟩ :=
    memLp_tildeA1_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae hk
  obtain ⟨M_C, hM_C_pos, hC_bd⟩ :=
    memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hk
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  refine ⟨M_A1 + M_C, by positivity, fun {n} hn t ht ↦ ?_⟩
  obtain ⟨hmem_A1, hle_A1⟩ := hA1_bd hn t ht
  obtain ⟨hmem_C, hle_C⟩ := hC_bd hn (hX_n hn) ht
  have hmem_raw := hmem_A1.add hmem_C
  have hle_raw : (eLpNorm (fun ω ↦ tildeA1 hW α σ' X (A_mod n) t ω +
      tildeC hW n α σ' (X_n n) X t ω) (2 * k : ℕ) P).toReal ≤ M_A1 + M_C :=
    (eLpNorm_add_toReal_le h1_le_2k hmem_A1 hmem_C).trans (add_le_add hle_A1 hle_C)
  exact ⟨hmem_raw.ae_eq (hF_ae hn t ht).symm, by rwa [eLpNorm_congr_ae (hF_ae hn t ht)]⟩

/-- `\eqref{conv1}` (`main.tex:1639`), uniform-in-`n` and uniform-in-`t` rate bound:
for any strongly predictable modifications `F_mod n` of $\widetilde{A}^{n,1} + \widetilde{C}^n$
and any `etaLeft m`-discretized solutions `Y_nm n m`, there exists $C > 0$ independent of
$n, m, t$ such that
$$\mathbb{E}\bigl[|\widetilde{Y}^{n,1}_t - \widetilde{Y}^{n,m,1}_t|^2\bigr]
  \le C m^{-(2\alpha + 1)}$$
for all $n \ge 1$, $m \ge 1$, and $t \in [0, T]$. -/
theorem exists_integral_sq_tildeY1_sub_discrete_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod F_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {Y_nm : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t)
    (htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution ℱ P hW n α T σ σ' (X_n n) X (tildeY n))
    (hF_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (F_mod n))
    (hF_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, F_mod n t =ᵐ[P] fun ω ↦
      tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω)
    (hY_nm : ∀ {n m : ℕ}, 0 < n → 0 < m →
      IsDiscreteVolterraSolution ℱ P hW m α T σ' X (F_mod n) (Y_nm n m)) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m → ∀ t ≤ T,
      ∫ ω, (tildeY1 (tildeY n) (A_mod n) t ω - Y_nm n m t ω) ^ 2 ∂P ≤
        C * (m : ℝ) ^ (-(2 * α + 1)) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_A, _, hA_unif⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX (k := 1) le_rfl
  obtain ⟨M_A1, hM_A1_pos, hA1_unif⟩ :=
    memLp_tildeA1_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae (k := 1) le_rfl
  obtain ⟨M_C, hM_C_pos, hC_unif⟩ :=
    memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX (k := 1) le_rfl
  obtain ⟨C_A1, hC_A1_pos, hA1_hol⟩ :=
    integral_sq_tildeA1_sub_le hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae
  obtain ⟨C_C, hC_C_pos, hC_hol⟩ :=
    integral_sq_tildeC_sub_le hW hc hα_lo hα_hi X₀ hσ hσ'
  let M_F : ℝ := 2 * M_A1 ^ 2 + 2 * M_C ^ 2
  let C_F : ℝ := 2 * C_A1 + 2 * C_C
  obtain ⟨C, hC_pos, hgen⟩ := integral_sq_generalVolterra_sub_discreteVolterra_le hW hc hα_lo hα_hi
    T hσ hσ' (M_F := M_F) (C_F := C_F) (by positivity) (by positivity)
  refine ⟨C, hC_pos, fun {n m} hn hm t ht ↦ ?_⟩
  have hF_lp : ∀ s ≤ T, MemLp (F_mod n s) 2 P := fun s hs ↦ by
    have hsum := (h2 ▸ (hA1_unif hn s hs).1).add (h2 ▸ (hC_unif hn (hX_n hn) hs).1)
    exact hsum.ae_eq (hF_ae hn s hs).symm
  have hF_bd : ∀ s ≤ T, ∫ ω, F_mod n s ω ^ 2 ∂P ≤ M_F := fun s hs ↦ by
    have hA1_lp : MemLp (tildeA1 hW α σ' X (A_mod n) s) 2 P := h2 ▸ (hA1_unif hn s hs).1
    have hC_lp : MemLp (tildeC hW n α σ' (X_n n) X s) 2 P := h2 ▸ (hC_unif hn (hX_n hn) hs).1
    have hA1_sq : ∫ ω, tildeA1 hW α σ' X (A_mod n) s ω ^ 2 ∂P ≤ M_A1 ^ 2 := by
      rw [← eLpNorm_two_sq_da hA1_lp, h2]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hA1_unif hn s hs).2 2
    have hC_sq : ∫ ω, tildeC hW n α σ' (X_n n) X s ω ^ 2 ∂P ≤ M_C ^ 2 := by
      rw [← eLpNorm_two_sq_da hC_lp, h2]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hC_unif hn (hX_n hn) hs).2 2
    have hae : (fun ω ↦ F_mod n s ω ^ 2) =ᵐ[P] fun ω ↦
        (tildeA1 hW α σ' X (A_mod n) s ω + tildeC hW n α σ' (X_n n) X s ω) ^ 2 := by
      filter_upwards [hF_ae hn s hs] with ω hω; rw [hω]
    rw [integral_congr_ae hae]
    exact (integral_sq_add_le_da hA1_lp hC_lp).trans (by dsimp only [M_F]; linarith)
  have hF_hol : ∀ t₁ ≤ T, ∀ t₂ ≤ T,
      ∫ ω, (F_mod n t₁ ω - F_mod n t₂ ω) ^ 2 ∂P ≤ C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      have hA1_lp : ∀ s ≤ T, MemLp (tildeA1 hW α σ' X (A_mod n) s) 2 P :=
        fun s hs ↦ h2 ▸ (hA1_unif hn s hs).1
      have hC_lp : ∀ s ≤ T, MemLp (tildeC hW n α σ' (X_n n) X s) 2 P :=
        fun s hs ↦ h2 ▸ (hC_unif hn (hX_n hn) hs).1
      have hae : (fun ω ↦ (F_mod n t₁ ω - F_mod n t₂ ω) ^ 2) =ᵐ[P] fun ω ↦
          ((tildeA1 hW α σ' X (A_mod n) t₁ ω - tildeA1 hW α σ' X (A_mod n) t₂ ω) +
            (tildeC hW n α σ' (X_n n) X t₁ ω - tildeC hW n α σ' (X_n n) X t₂ ω)) ^ 2 := by
        filter_upwards [hF_ae hn t₁ ht₁, hF_ae hn t₂ ht₂] with ω h1 h2; rw [h1, h2]; ring
      rw [integral_congr_ae hae]
      have hadd := integral_sq_add_le_da ((hA1_lp t₁ ht₁).sub (hA1_lp t₂ ht₂))
        ((hC_lp t₁ ht₁).sub (hC_lp t₂ ht₂))
      have h1 := mul_le_mul_of_nonneg_left (hA1_hol hn ht₁ ht₂) zero_le_two
      have h2' := mul_le_mul_of_nonneg_left (hC_hol hn (hX_n hn) hX.stronglyPredictable ht₁ ht₂)
        zero_le_two
      calc ∫ ω, _ ∂P ≤ 2 * _ + 2 * _ := hadd
        _ ≤ 2 * (C_A1 * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) +
              2 * (C_C * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) := add_le_add h1 h2'
        _ = C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by dsimp only [C_F]; ring
  have hA_lp : ∀ s ≤ T, MemLp (A_mod n s) 2 P := fun s hs ↦
    (h2 ▸ (hA_unif hn hs).1).ae_eq (hA_ae hn s hs).symm
  have hA_bdd : ∃ M : ℝ, ∀ s ≤ T, (eLpNorm (A_mod n s) 2 P).toReal ≤ M :=
    ⟨M_A, fun s hs ↦ by rw [eLpNorm_congr_ae (hA_ae hn s hs), h2]; exact (hA_unif hn hs).2⟩
  have hY1_raw := isGeneralVolterraSolution_tildeY1 hW hc hα_lo hσ hσ' hX.stronglyPredictable
    (htildeY hn) (hA_pred hn) (hA_ae hn) hA_lp hA_bdd
  have hY1 : IsGeneralVolterraSolution ℱ P hW α T (F_mod n)
      (fun s ω y ↦ σ' (X s ω) * y) (tildeY1 (tildeY n) (A_mod n)) :=
    ⟨hY1_raw.stronglyPredictable, hY1_raw.memLp_two, hY1_raw.eLpNorm_two_bdd, fun s hs ↦ by
      filter_upwards [hY1_raw.eq_ae s hs, hF_ae hn s hs] with ω h1 h2; rw [h1, h2]⟩
  exact hgen hm hX.stronglyPredictable (hF_pred hn) hF_lp hF_bd hF_hol hY1 (hY_nm hn hm) t ht

/-- `\eqref{conv1}` (`main.tex:1639`) as uniform supremum convergence as $m \to \infty$. -/
theorem tendsto_sup_integral_sq_tildeY1_sub_discrete {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod F_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {Y_nm : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t)
    (htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution ℱ P hW n α T σ σ' (X_n n) X (tildeY n))
    (hF_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (F_mod n))
    (hF_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, F_mod n t =ᵐ[P] fun ω ↦
      tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω)
    (hY_nm : ∀ {n m : ℕ}, 0 < n → 0 < m →
      IsDiscreteVolterraSolution ℱ P hW m α T σ' X (F_mod n) (Y_nm n m)) :
    Tendsto (fun m : ℕ ↦ ⨆ n : Set.Ici (1 : ℕ), ⨆ t : Set.Iic T,
        ∫ ω, (tildeY1 (tildeY n.1) (A_mod n.1) t.1 ω - Y_nm n.1 m t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨C, _, hbd⟩ := exists_integral_sq_tildeY1_sub_discrete_le hW hc hα_lo hα_hi hσ hσ'
    hX_n hX hA_pred hA_ae htildeY hF_pred hF_ae hY_nm
  have hrhs : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h2α1).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hpow.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine ciSup_le fun n ↦ ciSup_le fun t ↦ hbd n.2 hm t.1 t.2

/-- `\eqref{conv1}` (`main.tex:1639`) in $\varepsilon$-$M$ quantifier form. -/
theorem tendsto_unif_integral_sq_tildeY1_sub_discrete {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod F_mod : ℕ → ℝ≥0 → Ω → ℝ}
    {Y_nm : ℕ → ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t)
    (htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution ℱ P hW n α T σ σ' (X_n n) X (tildeY n))
    (hF_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (F_mod n))
    (hF_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, F_mod n t =ᵐ[P] fun ω ↦
      tildeA1 hW α σ' X (A_mod n) t ω + tildeC hW n α σ' (X_n n) X t ω)
    (hY_nm : ∀ {n m : ℕ}, 0 < n → 0 < m →
      IsDiscreteVolterraSolution ℱ P hW m α T σ' X (F_mod n) (Y_nm n m)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ {m : ℕ}, M ≤ m → ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
      ∫ ω, (tildeY1 (tildeY n) (A_mod n) t ω - Y_nm n m t ω) ^ 2 ∂P < ε := by
  have hlim := tendsto_sup_integral_sq_tildeY1_sub_discrete hW hc hα_lo hα_hi hσ hσ'
    hX_n hX hA_pred hA_ae htildeY hF_pred hF_ae hY_nm
  obtain ⟨C, _, hbd⟩ := exists_integral_sq_tildeY1_sub_discrete_le hW hc hα_lo hα_hi hσ hσ'
    hX_n hX hA_pred hA_ae htildeY hF_pred hF_ae hY_nm
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max M₀ 1, fun {m} hm {n} hn t ht ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M₀ 1) hm)
  have ht_bdd : BddAbove (Set.range fun s : Set.Iic T ↦
      ∫ ω, (tildeY1 (tildeY n) (A_mod n) s.1 ω - Y_nm n m s.1 ω) ^ 2 ∂P) :=
    ⟨C * (m : ℝ) ^ (-(2 * α + 1)), by rintro _ ⟨s, rfl⟩; exact hbd hn hm_pos s.1 s.2⟩
  have hn_bdd : BddAbove (Set.range fun k : Set.Ici (1 : ℕ) ↦ ⨆ s : Set.Iic T,
      ∫ ω, (tildeY1 (tildeY k.1) (A_mod k.1) s.1 ω - Y_nm k.1 m s.1 ω) ^ 2 ∂P) :=
    ⟨C * (m : ℝ) ^ (-(2 * α + 1)), by
      rintro _ ⟨k, rfl⟩; exact ciSup_le fun s ↦ hbd k.2 hm_pos s.1 s.2⟩
  have h1 := le_ciSup ht_bdd ⟨t, ht⟩
  have h2 := le_ciSup hn_bdd ⟨n, hn⟩
  exact (h1.trans h2).trans_lt (hM₀ m ((le_max_left M₀ 1).trans hm))

/-! ### 4. Instantiation `\eqref{conv2}` (`main.tex:1643`) -/

/-- `\eqref{conv2}` (`main.tex:1643`), uniform-in-`t` rate bound: for any solution `Y_inf` of
`IsLimitErrorSolution`, strongly predictable modification `F_inf` of `limitForcing`, and
`etaLeft m`-discretized solutions `Y_inf_m m`, there exists $C > 0$ independent of $m, t$ such that
$$\mathbb{E}\bigl[|\widetilde{Y}^{\infty,1}_t - \widetilde{Y}^{\infty,m,1}_t|^2\bigr]
  \le C m^{-(2\alpha + 1)}$$
for all $m \ge 1$ and $t \in [0, T]$. -/
theorem exists_integral_sq_limitError_sub_discrete_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X Y_inf F_inf : ℝ≥0 → Ω → ℝ} {Y_inf_m : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y_inf)
    (hF_pred : IsStronglyPredictable 𝒢 F_inf)
    (hF_ae : ∀ t ≤ T, F_inf t =ᵐ[P] limitForcing hB κ₂ α σ σ' X t)
    (hY_inf_m : ∀ {m : ℕ}, 0 < m →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F_inf (Y_inf_m m)) :
    ∃ C > 0, ∀ {m : ℕ}, 0 < m → ∀ t ≤ T,
      ∫ ω, (Y_inf t ω - Y_inf_m m t ω) ^ 2 ∂P ≤ C * (m : ℝ) ^ (-(2 * α + 1)) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨F_mod₀, _, _, hF₀_ae, hF₀_lp, _⟩ :=
    exists_stronglyPredictable_mod_limitForcing hW hcW hB hcB κ₂ hα_lo hα_hi hσ hσ' hX
  obtain ⟨M_F, hM_F_pos, hM_F_bd⟩ := integral_sq_limitForcing_le hW hcW hB hcB κ₂ hα_lo hα_hi
    hσ hσ' hX
  obtain ⟨C_F, hC_F_pos, hC_F_hol⟩ := integral_sq_limitForcing_sub_le hW hcW hB hcB κ₂ hα_lo hα_hi
    hσ hσ' hX
  obtain ⟨_, _, hF₀_2⟩ := hF₀_lp (k := 1) le_rfl
  have hF_lp : ∀ t ≤ T, MemLp (F_inf t) 2 P := fun t ht ↦ by
    have hae : F_inf t =ᵐ[P] F_mod₀ t := (hF_ae t ht).trans (hF₀_ae t ht).symm
    exact (h2 ▸ (hF₀_2 t ht).1).ae_eq hae.symm
  have hF_bd : ∀ t ≤ T, ∫ ω, F_inf t ω ^ 2 ∂P ≤ M_F := fun t ht ↦ by
    have hae : (fun ω ↦ F_inf t ω ^ 2) =ᵐ[P] fun ω ↦ limitForcing hB κ₂ α σ σ' X t ω ^ 2 := by
      filter_upwards [hF_ae t ht] with ω hω; rw [hω]
    rw [integral_congr_ae hae]; exact hM_F_bd t ht
  have hF_hol : ∀ t₁ ≤ T, ∀ t₂ ≤ T,
      ∫ ω, (F_inf t₁ ω - F_inf t₂ ω) ^ 2 ∂P ≤ C_F * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      have hae : (fun ω ↦ (F_inf t₁ ω - F_inf t₂ ω) ^ 2) =ᵐ[P] fun ω ↦
          (limitForcing hB κ₂ α σ σ' X t₁ ω - limitForcing hB κ₂ α σ σ' X t₂ ω) ^ 2 := by
        filter_upwards [hF_ae t₁ ht₁, hF_ae t₂ ht₂] with ω h1 h2; rw [h1, h2]
      rw [integral_congr_ae hae]; exact hC_F_hol t₁ ht₁ t₂ ht₂
  have hY_gen : IsGeneralVolterraSolution 𝒢 P hW α T F_inf (fun s ω y ↦ σ' (X s ω) * y) Y_inf :=
    ⟨hY_inf.toGeneral.stronglyPredictable, hY_inf.toGeneral.memLp_two,
      hY_inf.toGeneral.eLpNorm_two_bdd, fun t ht ↦ by
      filter_upwards [hY_inf.toGeneral.eq_ae t ht, hF_ae t ht] with ω h1 h2; rw [h1, h2]⟩
  obtain ⟨C, hC_pos, hgen⟩ := integral_sq_generalVolterra_sub_discreteVolterra_le hW hcW hα_lo hα_hi
    T hσ hσ' hM_F_pos.le hC_F_pos.le
  exact ⟨C, hC_pos, fun {m} hm t ht ↦
    hgen hm hX.stronglyPredictable hF_pred hF_lp hF_bd hF_hol hY_gen (hY_inf_m hm) t ht⟩

/-- `\eqref{conv2}` (`main.tex:1643`) as uniform supremum convergence on `[0, T]` as $m \to \infty$.
-/
theorem tendsto_sup_integral_sq_limitError_sub_discrete {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X Y_inf F_inf : ℝ≥0 → Ω → ℝ} {Y_inf_m : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y_inf)
    (hF_pred : IsStronglyPredictable 𝒢 F_inf)
    (hF_ae : ∀ t ≤ T, F_inf t =ᵐ[P] limitForcing hB κ₂ α σ σ' X t)
    (hY_inf_m : ∀ {m : ℕ}, 0 < m →
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F_inf (Y_inf_m m)) :
    Tendsto (fun m : ℕ ↦ ⨆ t : Set.Iic T, ∫ ω, (Y_inf t.1 ω - Y_inf_m m t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  obtain ⟨C, _, hbd⟩ := exists_integral_sq_limitError_sub_discrete_le hW hcW hB hcB κ₂ hα_lo hα_hi
    hσ hσ' hX hY_inf hF_pred hF_ae hY_inf_m
  have hrhs : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(2 * α + 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h2α1).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hpow.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact ciSup_le fun t ↦ hbd hm t.1 t.2

/-! ### 5. Linear $\kappa_2$-scaling and non-degeneracy for $\sigma = \mathrm{id}$, $X_0 = 1$ -/

/-- Linear scaling of `IsLimitErrorSolution`: if `Y` solves `IsLimitErrorSolution` for parameter
`1`, then `fun t ω ↦ κ₂ * Y t ω` solves `IsLimitErrorSolution` for parameter `κ₂`. -/
theorem isLimitErrorSolution_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X Y : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hY : IsLimitErrorSolution 𝒢 P hW hB 1 α T σ σ' X Y) :
    IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X (fun t ω ↦ κ₂ * Y t ω) := by
  obtain ⟨M_raw, hM_raw⟩ := hY.toGeneral.eLpNorm_two_bdd
  let M : ℝ := max M_raw 0
  have hY_le : ∀ t ≤ T, (eLpNorm (Y t) 2 P).toReal ≤ M := fun t ht ↦
    (hM_raw t ht).trans (le_max_left _ _)
  rw [isLimitErrorSolution_def]
  refine ⟨hY.toGeneral.stronglyPredictable.const_mul κ₂,
    fun t ht ↦ (hY.toGeneral.memLp_two t ht).const_mul κ₂,
    ⟨|κ₂| * M, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hsm : (fun ω ↦ κ₂ * Y t ω) = κ₂ • Y t := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hY_le t ht) (abs_nonneg _)
  · have hbi := bi_volterra_deriv_mul_da hα_lo hσ hσ' hX_pred hY.toGeneral.stronglyPredictable
      hY.toGeneral.memLp_two hY_le ht
    have hmul := (hW.itoIntegral_const_mul_indist hcW hbi κ₂).ae_eq_eval t
    have hfn : (fun (s : ℝ≥0) ω' ↦
        κ₂ * (volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y s ω'))) =
        fun (s : ℝ≥0) ω' ↦
          volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * (κ₂ * Y s ω')) := by
      ext s ω'; ring
    rw [hfn] at hmul
    filter_upwards [hY.toGeneral.eq_ae t ht, hmul] with ω h1 h2
    have hlim : limitForcing hB κ₂ α σ σ' X t ω = κ₂ * limitForcing hB 1 α σ σ' X t ω := by
      rw [limitForcing_def, limitForcing_def, one_mul]
    rw [h1, hlim, h2]
    ring

/-- Strict positivity of the second moment of `IsLimitErrorSolution` at a small positive time
`t₀ ∈ (0, T]` when $\sigma = \mathrm{id}$, $\sigma' \equiv 1$, $X_0 = 1$, and $\kappa_2 = 1$. -/
theorem exists_pos_time_integral_sq_limitErrorSolution_pos_of_id {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (_hα_hi : α < 1 / 2) {T : ℝ≥0} (hT : 0 < T)
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution 𝒢 P hW α T 1 id X)
    (hY : IsLimitErrorSolution 𝒢 P hW hB 1 α T id (fun _ ↦ 1) X Y) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ t₀ ≤ T ∧ 0 < ∫ ω, Y t₀ ω ^ 2 ∂P := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have hσ : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hσ' : ∀ x : ℝ, HasDerivAt (id : ℝ → ℝ) ((fun _ ↦ (1 : ℝ)) x) x := hasDerivAt_id
  obtain ⟨M_X_raw, hM_X_raw⟩ := hX.eLpNorm_two_bdd
  obtain ⟨M_Y_raw, hM_Y_raw⟩ := hY.toGeneral.eLpNorm_two_bdd
  let M_X : ℝ := max M_X_raw 0
  let M_Y : ℝ := max M_Y_raw 0
  have hX_le : ∀ s ≤ T, (eLpNorm (X s) 2 P).toReal ≤ M_X := fun s hs ↦
    (hM_X_raw s hs).trans (le_max_left _ _)
  have hY_le : ∀ s ≤ T, (eLpNorm (Y s) 2 P).toReal ≤ M_Y := fun s hs ↦
    (hM_Y_raw s hs).trans (le_max_left _ _)
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hbi_X : ∀ t ≤ T, BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * X s ω') := fun t ht ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hX.stronglyPredictable (k := 1)
      le_rfl (fun s hs ↦ h2 ▸ hX.memLp_two s (hs.2.trans ht))
      (fun s hs ↦ h2 ▸ hX_le s (hs.2.trans ht))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbi_Y : ∀ t ≤ T, BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * Y s ω') := fun t ht ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs])
      hY.toGeneral.stronglyPredictable (k := 1) le_rfl
      (fun s hs ↦ h2 ▸ hY.toGeneral.memLp_two s (hs.2.trans ht))
      (fun s hs ↦ h2 ▸ hY_le s (hs.2.trans ht))
      (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
  have hbi_F : ∀ t ≤ T, BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * X s ω') := hbi_X
  have hX_sq_ge : ∀ s ≤ T, 1 ≤ ∫ ω, X s ω ^ 2 ∂P := fun s hs ↦ by
    have hX_int : Integrable (X s) P := (hX.memLp_two s hs).integrable one_le_two
    have hX_sq_int : Integrable (fun ω ↦ X s ω ^ 2) P := (hX.memLp_two s hs).integrable_sq
    have hito_zero := hW.integral_itoIntegral_eq_zero hcW (hbi_X s hs) s
    have hmean : ∫ ω, X s ω ∂P = 1 := by
      have hae : X s =ᵐ[P] fun ω ↦ 1 +
          hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * X r ω') s ω :=
        hX.eq_ae s hs
      rw [integral_congr_ae hae, integral_add (integrable_const 1)
        ((hW.memLp_itoIntegral hcW (hbi_X s hs) s).integrable one_le_two),
        hito_zero, integral_const, probReal_univ, one_smul, add_zero]
    have hnn : 0 ≤ ∫ ω, (X s ω - 1) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (X s ω - 1) ^ 2 ∂P =
        (∫ ω, X s ω ^ 2 ∂P) - 2 * ∫ ω, X s ω ∂P + 1 := by
      have hfn : (fun ω ↦ (X s ω - 1) ^ 2) = fun ω ↦ (X s ω ^ 2 - 2 * X s ω) + 1 := by
        ext ω; ring
      rw [hfn, integral_add (f := fun ω ↦ X s ω ^ 2 - 2 * X s ω) (g := fun _ ↦ (1 : ℝ))
        (hX_sq_int.sub (hX_int.const_mul 2)) (integrable_const 1),
        integral_sub (f := fun ω ↦ X s ω ^ 2) (g := fun ω ↦ 2 * X s ω)
          hX_sq_int (hX_int.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith [hnn, hexp, hmean]
  have hF_sq_ge : ∀ t ≤ T, (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) ≤
      ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X t ω ^ 2 ∂P := fun t ht ↦ by
    have hF_eq : limitForcing hB 1 α id (fun _ ↦ 1) X t =
        hB.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * X s ω') t := by
      ext ω; simp
    rw [hF_eq, hB.integral_sq_itoIntegral hcB (hbi_F t ht) t]
    have htm : timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
      rw [timeMeasure_def, ← nnvolume_def]
    have hint_sq : Integrable (fun p : ℝ≥0 × Ω ↦ (volterraKernel α (t : ℝ) (p.1 : ℝ) *
        X p.1 p.2) ^ 2) ((timeMeasure t).prod P) := by
      have hm := (hbi_F t ht).memLp t
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def, ← htm] at hm
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    have hprod : ∫ p : ℝ≥0 × Ω, (volterraKernel α (t : ℝ) (p.1 : ℝ) * X p.1 p.2) ^ 2
          ∂((timeMeasure t).prod P) =
        ∫ s in Ioc 0 t, (∫ ω, (volterraKernel α (t : ℝ) (s : ℝ) * X s ω) ^ 2 ∂P) ∂nnvolume := by
      rw [integral_prod _ hint_sq, htm]
    have hint_rhs : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω,
        (volterraKernel α (t : ℝ) (s : ℝ) * X s ω) ^ 2 ∂P) (Ioc 0 t) nnvolume := by
      have hl := hint_sq.integral_prod_left; rwa [htm] at hl
    have hint_lhs : IntegrableOn (fun s : ℝ≥0 ↦ volterraKernel α (t : ℝ) (s : ℝ) ^ 2)
        (Ioc 0 t) nnvolume :=
      (integrableOn_Ioc_nnvolume_iff t ((measurable_volterraKernel α (t : ℝ)).pow_const 2)).mpr
        (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)
    have hmono : ∫ s in Ioc 0 t, volterraKernel α (t : ℝ) (s : ℝ) ^ 2 ∂nnvolume ≤
        ∫ s in Ioc 0 t, (∫ ω, (volterraKernel α (t : ℝ) (s : ℝ) * X s ω) ^ 2 ∂P) ∂nnvolume := by
      refine integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have heq : ∫ ω, (volterraKernel α (t : ℝ) (s : ℝ) * X s ω) ^ 2 ∂P =
          volterraKernel α (t : ℝ) (s : ℝ) ^ 2 * ∫ ω, X s ω ^ 2 ∂P := by
        simp_rw [mul_pow, integral_const_mul]
      rw [heq]
      exact le_mul_of_one_le_right (sq_nonneg _) (hX_sq_ge s (hs.2.trans ht))
    have hker_eval : ∫ s in Ioc 0 t, volterraKernel α (t : ℝ) (s : ℝ) ^ 2 ∂nnvolume =
        (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by
      rw [setIntegral_Ioc_nnvolume_eq_interval t
            ((measurable_volterraKernel α (t : ℝ)).pow_const 2),
        intervalIntegral.integral_of_le t.coe_nonneg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have heq : ∫ s in Ioo (0 : ℝ) (t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
          ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_da (sub_nonneg.mpr hs.2.le), mul_comm 2 α]
      rw [heq, TauCeti.integral_sub_rpow (by linarith) 0 (t : ℝ), sub_zero]
    rw [hprod, ← hker_eval]; exact hmono
  have hF_lp : ∀ t ≤ T, MemLp (limitForcing hB 1 α id (fun _ ↦ 1) X t) 2 P := fun t ht ↦ by
    have hF_eq : limitForcing hB 1 α id (fun _ ↦ 1) X t =
        hB.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * X s ω') t := by
      ext ω; simp
    rw [hF_eq]; exact hB.memLp_itoIntegral hcB (hbi_F t ht) t
  let C_Y : ℝ := 2 * (M_X ^ 2 + M_Y ^ 2) / (2 * α + 1) + 1
  have hC_Y_pos : 0 < C_Y := by positivity
  have hY_sq_le : ∀ s ≤ T, ∫ ω, Y s ω ^ 2 ∂P ≤ C_Y * (s : ℝ) ^ (2 * α + 1) := fun s hs ↦ by
    have hF_sq : ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X s ω ^ 2 ∂P ≤
        M_X ^ 2 * ((s : ℝ) ^ (2 * α + 1) / (2 * α + 1)) := by
      have hF_eq : limitForcing hB 1 α id (fun _ ↦ 1) X s =
          hB.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * X r ω') s := by
        ext ω; simp
      rw [hF_eq]
      have hX_sq : ∀ r ∈ Ioc 0 s, ∫ ω, X r ω ^ 2 ∂P ≤ M_X ^ 2 := fun r hr ↦ by
        rw [← eLpNorm_two_sq_da (hX.memLp_two r (hr.2.trans hs))]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hX_le r (hr.2.trans hs)) 2
      have hbd := integral_sq_itoIntegral_kernel_mul_le hB hcB (measurable_volterraKernel α (s : ℝ))
        measurable_const (hbi_F s hs) hX_sq
        ((intervalIntegrable_volterraKernel_sq hα_lo s.coe_nonneg).mul_const (M_X ^ 2))
      rw [intervalIntegral.integral_mul_const] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (integral_volterraKernel_sq_le_da hα_lo le_rfl) (sq_nonneg _)) |>.trans_eq (mul_comm _ _)
    have hIY_sq : ∫ ω, hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * Y r ω') s ω ^ 2
        ∂P ≤ M_Y ^ 2 * ((s : ℝ) ^ (2 * α + 1) / (2 * α + 1)) := by
      have hY_sq : ∀ r ∈ Ioc 0 s, ∫ ω, Y r ω ^ 2 ∂P ≤ M_Y ^ 2 := fun r hr ↦ by
        rw [← eLpNorm_two_sq_da (hY.toGeneral.memLp_two r (hr.2.trans hs))]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hY_le r (hr.2.trans hs)) 2
      have hbd := integral_sq_itoIntegral_kernel_mul_le hW hcW (measurable_volterraKernel α (s : ℝ))
        measurable_const (hbi_Y s hs) hY_sq
        ((intervalIntegrable_volterraKernel_sq hα_lo s.coe_nonneg).mul_const (M_Y ^ 2))
      rw [intervalIntegral.integral_mul_const] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (integral_volterraKernel_sq_le_da hα_lo le_rfl) (sq_nonneg _)) |>.trans_eq (mul_comm _ _)
    have hae : (fun ω ↦ Y s ω ^ 2) =ᵐ[P] fun ω ↦
        (limitForcing hB 1 α id (fun _ ↦ 1) X s ω +
          hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * Y r ω') s ω) ^ 2 := by
      filter_upwards [hY.toGeneral.eq_ae s hs] with ω hω
      simp only [one_mul] at hω; rw [hω]
    rw [integral_congr_ae hae]
    have hadd := integral_sq_add_le_da (hF_lp s hs) (hW.memLp_itoIntegral hcW (hbi_Y s hs) s)
    calc ∫ ω, (limitForcing hB 1 α id (fun _ ↦ 1) X s ω +
            hW.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * Y r ω') s ω) ^ 2 ∂P
        ≤ 2 * ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X s ω ^ 2 ∂P +
            2 * ∫ ω, hW.itoIntegral (fun r ω' ↦
              volterraKernel α (s : ℝ) (r : ℝ) * Y r ω') s ω ^ 2 ∂P := hadd
      _ ≤ 2 * (M_X ^ 2 * ((s : ℝ) ^ (2 * α + 1) / (2 * α + 1))) +
            2 * (M_Y ^ 2 * ((s : ℝ) ^ (2 * α + 1) / (2 * α + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hF_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hIY_sq zero_le_two)
      _ = (2 * (M_X ^ 2 + M_Y ^ 2) / (2 * α + 1)) * (s : ℝ) ^ (2 * α + 1) := by ring
      _ ≤ C_Y * (s : ℝ) ^ (2 * α + 1) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (Real.rpow_nonneg s.coe_nonneg _)
  let r₀ : ℝ := min (T : ℝ) ((4 * C_Y)⁻¹ ^ (1 / (2 * α + 1)))
  have hr₀_pos : 0 < r₀ := lt_min hT (Real.rpow_pos_of_pos (by positivity) _)
  let t₀ : ℝ≥0 := ⟨r₀, hr₀_pos.le⟩
  have ht₀_pos : 0 < t₀ := hr₀_pos
  have ht₀_T : t₀ ≤ T := min_le_left _ _
  have hsmall : C_Y * (t₀ : ℝ) ^ (2 * α + 1) ≤ 1 / 4 := by
    have hle : (t₀ : ℝ) ≤ (4 * C_Y)⁻¹ ^ (1 / (2 * α + 1)) := min_le_right _ _
    have hp := Real.rpow_le_rpow hr₀_pos.le hle h2α1.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α1.ne', Real.rpow_one] at hp
    calc C_Y * (t₀ : ℝ) ^ (2 * α + 1) ≤ C_Y * (4 * C_Y)⁻¹ :=
      mul_le_mul_of_nonneg_left hp hC_Y_pos.le
      _ = 1 / 4 := by field_simp [hC_Y_pos.ne']
  have hIY_t₀ : ∫ ω, hW.itoIntegral (fun s ω' ↦ volterraKernel α (t₀ : ℝ) (s : ℝ) * Y s ω') t₀ ω ^ 2
      ∂P ≤ (1 / 4 : ℝ) * ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X t₀ ω ^ 2 ∂P := by
    have hY_sq : ∀ s ∈ Ioc 0 t₀, ∫ ω, Y s ω ^ 2 ∂P ≤ C_Y * (t₀ : ℝ) ^ (2 * α + 1) := fun s hs ↦
      (hY_sq_le s (hs.2.trans ht₀_T)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow s.coe_nonneg (by exact_mod_cast hs.2) h2α1.le) hC_Y_pos.le)
    have hbd := integral_sq_itoIntegral_kernel_mul_le hW hcW (measurable_volterraKernel α (t₀ : ℝ))
      measurable_const (hbi_Y t₀ ht₀_T) hY_sq
      ((intervalIntegrable_volterraKernel_sq hα_lo t₀.coe_nonneg).mul_const
        (C_Y * (t₀ : ℝ) ^ (2 * α + 1)))
    rw [intervalIntegral.integral_mul_const] at hbd
    have hbd' : ∫ ω, hW.itoIntegral (fun s ω' ↦
          volterraKernel α (t₀ : ℝ) (s : ℝ) * Y s ω') t₀ ω ^ 2 ∂P ≤
        ((t₀ : ℝ) ^ (2 * α + 1) / (2 * α + 1)) * (C_Y * (t₀ : ℝ) ^ (2 * α + 1)) :=
      hbd.trans (mul_le_mul_of_nonneg_right (integral_volterraKernel_sq_le_da hα_lo le_rfl)
        (by positivity))
    calc ∫ ω, _ ∂P
        ≤ ((t₀ : ℝ) ^ (2 * α + 1) / (2 * α + 1)) * (C_Y * (t₀ : ℝ) ^ (2 * α + 1)) := hbd'
      _ ≤ ((t₀ : ℝ) ^ (2 * α + 1) / (2 * α + 1)) * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsmall (div_nonneg (Real.rpow_nonneg t₀.coe_nonneg _) h2α1.le)
      _ ≤ (1 / 4 : ℝ) * ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X t₀ ω ^ 2 ∂P := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hF_sq_ge t₀ ht₀_T) (by norm_num)
  have hF_t₀_pos : 0 < ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X t₀ ω ^ 2 ∂P :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos ht₀_pos _) h2α1) (hF_sq_ge t₀ ht₀_T)
  have hF_split : ∫ ω, limitForcing hB 1 α id (fun _ ↦ 1) X t₀ ω ^ 2 ∂P ≤
      2 * ∫ ω, Y t₀ ω ^ 2 ∂P +
        2 * ∫ ω, hW.itoIntegral (fun s ω' ↦
          volterraKernel α (t₀ : ℝ) (s : ℝ) * Y s ω') t₀ ω ^ 2 ∂P := by
    have hae : (fun ω ↦ limitForcing hB 1 α id (fun _ ↦ 1) X t₀ ω ^ 2) =ᵐ[P] fun ω ↦
        (Y t₀ ω + (-hW.itoIntegral (fun s ω' ↦
          volterraKernel α (t₀ : ℝ) (s : ℝ) * Y s ω') t₀ ω)) ^ 2 := by
      filter_upwards [hY.toGeneral.eq_ae t₀ ht₀_T] with ω hω
      simp only [one_mul] at hω; rw [hω]; ring
    rw [integral_congr_ae hae]
    have hadd := integral_sq_add_le_da (hY.toGeneral.memLp_two t₀ ht₀_T)
      (hW.memLp_itoIntegral hcW (hbi_Y t₀ ht₀_T) t₀).neg
    simpa only [Pi.neg_apply, neg_sq] using hadd
  refine ⟨t₀, ht₀_pos, ht₀_T, ?_⟩
  linarith [hF_t₀_pos, hIY_t₀, hF_split]

end

end

end Papers.arxiv_2203_02460
