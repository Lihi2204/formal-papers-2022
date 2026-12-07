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

public import Papers.arxiv_2203_02460.VolterraKernel

import PaperLib.Probability.Process.KolmogorovChentsov
import PaperLib.Probability.Process.Modification
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Predictable Continuous Modifications and Weighted $L^{2k}$ Convergence Helpers

Provides elementary derivative bounds, exponentially weighted singular integral decay, predictable
a.s.-continuous modifications via Kolmogorov–Chentsov, and geometric-Cauchy $L^{2k}(P)$ completeness
preserving measurability with respect to any sub-$\sigma$-algebra.

## Main declarations

* `Papers.«arxiv-2203.02460».abs_deriv_le_of_lipschitz`: derivative bound $|\sigma'(x)| \le L$ from
  `LipschitzWith L σ`.
* `Papers.«arxiv-2203.02460».exists_exp_weight_integral_le`: $\lambda$-decay of
  $\int_0^T v^{2\alpha} e^{-\lambda v}\,dv$.
* `Papers.«arxiv-2203.02460».exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le`:
  upgrades an adapted process with an $L^{2k}$ increment bound on $[0, T]$ ($2k\gamma > 1$) to a
  strongly predictable modification with a.s. continuous paths.
* `Papers.«arxiv-2203.02460».exists_stronglyMeasurable_tendsto_eLpNorm_of_sub_le`:
  sub-$\sigma$-algebra–preserving geometric-Cauchy limit in $L^{2k}(P)$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v2`):
  - Supporting regularity and Banach-contraction infrastructure for `\eqref{volterra}`
    (`L107–111`, `L213–221`) and `\eqref{prop45}` (`L1621`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-- If `σ : ℝ → ℝ` is `L`-Lipschitz and has derivative `σ' x` at `x`, then `|σ' x| ≤ L`. -/
theorem abs_deriv_le_of_lipschitz {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {x : ℝ} (hderiv : HasDerivAt σ (σ' x) x) : |σ' x| ≤ (L : ℝ) := by
  have ht : Tendsto (fun y : ℝ ↦ |y - x|⁻¹ * |σ y - σ x|) (𝓝[≠] x) (𝓝 |σ' x|) := by
    have hs := hderiv.tendsto_slope.norm
    refine hs.congr' (eventually_nhdsWithin_of_forall fun y _ ↦ ?_)
    simp only [slope_def_field, Real.norm_eq_abs, abs_mul, abs_inv, div_eq_inv_mul]
  refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hyx : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hlip : |σ y - σ x| ≤ (L : ℝ) * |y - x| := by
    simpa only [Real.dist_eq] using hσ.dist_le_mul y x
  calc |y - x|⁻¹ * |σ y - σ x|
      ≤ |y - x|⁻¹ * ((L : ℝ) * |y - x|) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hyx.le)
    _ = (L : ℝ) := by field_simp [hyx.ne']

/-- For `α > -1/2` and `T ≥ 0`, `∫₀ᵀ v^{2α} e^{-λ v} dv → 0` as `λ → ∞`. -/
theorem exists_exp_weight_integral_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) :
    ∃ l : ℝ, 0 < l ∧ K * ∫ v in (0 : ℝ)..T, v ^ (2 * α) * Real.exp (-l * v) ≤ 1 / 4 := by
  have hint_dom : IntegrableOn (fun v : ℝ ↦ v ^ (2 * α)) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hlim : Tendsto (fun l : ℝ ↦ ∫ v in (0 : ℝ)..T, v ^ (2 * α) * Real.exp (-l * v))
      atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hT]
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioc (0 : ℝ) T, (0 : ℝ)) from by simp]
    refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := (atTop : Filter ℝ))
      (fun v ↦ v ^ (2 * α)) ?_ ?_ hint_dom ?_
    · refine Eventually.of_forall fun l ↦ ?_
      exact ((measurable_id.pow_const (2 * α)).mul
        ((measurable_const.mul measurable_id).exp)).aestronglyMeasurable
    · refine eventually_atTop.mpr ⟨0, fun l hl ↦ ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0 : 0 ≤ v := hv.1.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0 _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv0 _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hv0))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv_pos : 0 < v := hv.1
      have h_exp : Tendsto (fun l : ℝ ↦ Real.exp (-l * v)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hlin : Tendsto (fun l : ℝ ↦ (-v) * l) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hv_pos) tendsto_id
        simpa [mul_comm] using hlin
      simpa using h_exp.const_mul (v ^ (2 * α))
  by_cases hK0 : K = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [hK0]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hev : ∀ᶠ l : ℝ in atTop,
        ∫ v in (0 : ℝ)..T, v ^ (2 * α) * Real.exp (-l * v) < (4 * K)⁻¹ :=
      hlim.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos (by norm_num) hK_pos)))
    obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hev
    let l : ℝ := max l₀ 1
    have hl_pos : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlt := hl₀ l (le_max_left _ _)
    refine ⟨l, hl_pos, ?_⟩
    calc K * ∫ v in (0 : ℝ)..T, v ^ (2 * α) * Real.exp (-l * v)
        ≤ K * (4 * K)⁻¹ := mul_le_mul_of_nonneg_left hlt.le hK
      _ = 1 / 4 := by field_simp [hK_pos.ne']

/-- Upgrades an adapted process satisfying an $L^{2k}$ increment bound on $[0, T]$ with
$2k \gamma > 1$ to a strongly predictable modification on $[0, T]$ with a.s. continuous paths. -/
theorem exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X)
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hq : 1 < 2 * (k : ℝ) * γ)
    (hX_lp : ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P)
    {C : ℝ≥0} (hX_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P).toReal ≤
        (C : ℝ) * ((t : ℝ) - (s : ℝ)) ^ γ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Y ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
      (∀ t ≤ T, Y t =ᵐ[P] X t) := by
  have hγ_pos : 0 < γ := by
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    have h1 : (0 : ℝ) < 2 * (k : ℝ) * γ := lt_trans zero_lt_one hq
    exact pos_of_mul_pos_right h1 h2k_pos.le
  let X_cut : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t T) ω
  have hX_cut_adapt : StronglyAdapted ℱ X_cut := fun t ↦
    (hX_adapt (min t T)).mono (ℱ.mono (min_le_left t T))
  have hX_cut_meas : ∀ t : ℝ≥0, Measurable (X_cut t) := fun t ↦
    ((hX_cut_adapt t).mono (ℱ.le t)).measurable
  let p : ℝ := ((2 * k : ℕ) : ℝ)
  let q : ℝ := p * γ
  have hp_pos : 0 < p := by dsimp only [p]; exact_mod_cast (by omega : 0 < 2 * k)
  have hq_pos : 0 < q := mul_pos hp_pos hγ_pos
  have hq_gt : 1 < q := by
    dsimp only [q, p]
    push_cast
    exact hq
  let M : ℝ≥0 := C ^ (2 * k)
  have hkol : IsKolmogorovProcess X_cut P p q M := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology hX_cut_meas (fun s t ↦ ?_)
      hp_pos hq_pos
    wlog hst : s ≤ t generalizing s t
    · have hts : t ≤ s := (le_total s t).resolve_left hst
      simpa only [edist_comm] using this t s hts
    let s' : ℝ≥0 := min s T
    let t' : ℝ≥0 := min t T
    have hs't' : s' ≤ t' := min_le_min_right T hst
    have ht'T : t' ≤ T := min_le_right t T
    have hs'T : s' ≤ T := hs't'.trans ht'T
    have hdiff_mem : MemLp (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P :=
      (hX_lp t' ht'T).sub (hX_lp s' hs'T)
    have hinc := hX_inc s' t' hs't' ht'T
    have hdt' : 0 ≤ (t' : ℝ) - (s' : ℝ) := sub_nonneg.mpr (by exact_mod_cast hs't')
    have hdt : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    have hdt'_le : (t' : ℝ) - (s' : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
      change (min t T : ℝ) - (min s T : ℝ) ≤ (t : ℝ) - (s : ℝ)
      simp only [min_def]
      split_ifs <;> linarith [show (s : ℝ) ≤ (t : ℝ) from hst]
    have hed_eq : (edist s t : ℝ≥0∞) = ENNReal.ofReal ((t : ℝ) - (s : ℝ)) := by
      rw [edist_dist, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg hdt]
    have h_enorm : eLpNorm (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ γ) := by
      have hle_toReal : (eLpNorm (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P).toReal ≤
          (C : ℝ) * ((t : ℝ) - (s : ℝ)) ^ γ :=
        hinc.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdt' hdt'_le hγ_pos.le) C.coe_nonneg)
      calc eLpNorm (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P
          = ENNReal.ofReal ((eLpNorm (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P).toReal) :=
            (ENNReal.ofReal_toReal hdiff_mem.eLpNorm_ne_top).symm
        _ ≤ ENNReal.ofReal ((C : ℝ) * ((t : ℝ) - (s : ℝ)) ^ γ) :=
            ENNReal.ofReal_le_ofReal hle_toReal
        _ = (C : ℝ≥0∞) * ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ γ) := by
            rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hlint_eq : ∫⁻ ω, edist (X_cut s ω) (X_cut t ω) ^ p ∂P =
        eLpNorm (fun ω ↦ X t' ω - X s' ω) (2 * k : ℕ) P ^ p := by
      have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 * k : ℕ))
        (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top (2 * k)) hdiff_mem.aestronglyMeasurable
      have hp_eq : ((2 * k : ℕ) : ℝ≥0∞).toReal = p := by
        simp [p]
      rw [hp_eq, one_div] at he
      have hcongr : (fun ω ↦ edist (X_cut s ω) (X_cut t ω) ^ p) =
          fun ω ↦ ‖X t' ω - X s' ω‖ₑ ^ p := by
        ext ω
        dsimp only [X_cut, s', t']
        rw [edist_comm, eDist_eq_eNorm_sub]
      rw [hcongr, he, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
    have hrhs_eq : (M : ℝ≥0∞) * edist s t ^ q =
        ((C : ℝ≥0∞) * ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ γ)) ^ p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hed_eq,
        ← ENNReal.ofReal_rpow_of_nonneg hdt hγ_pos.le, ← ENNReal.rpow_mul,
        show γ * p = q from by dsimp only [q]; ring]
      simp only [M, ENNReal.coe_pow]
      rw [← ENNReal.rpow_natCast (C : ℝ≥0∞) (2 * k)]
    rw [hlint_eq, hrhs_eq]
    exact ENNReal.rpow_le_rpow h_enorm hp_pos.le
  obtain ⟨Y₀, hY₀_adapt, hY₀_mod, hY₀_paths⟩ :=
    hkol.IsAEKolmogorovProcess.exists_stronglyAdapted_ae_holderOnWith_isModification hq_gt
      hX_cut_adapt
  have hY₀_left : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ Y₀ t ω) := by
    filter_upwards [hY₀_paths] with ω hω
    exact fun t ↦ hω.1.continuousAt.continuousWithinAt
  obtain ⟨Y, hY_pred, hY_ind⟩ :=
    hY₀_adapt.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous hY₀_left
  refine ⟨Y, hY_pred, ?_, ?_⟩
  · filter_upwards [hY₀_paths, hY_ind] with ω hω h_eq
    have hfun : (fun t ↦ Y t ω) = fun t ↦ Y₀ t ω := funext h_eq
    rw [hfun]
    exact hω.1
  · intro t ht
    filter_upwards [hY_ind.ae_eq_eval t, hY₀_mod t] with ω h1 h2
    have hcut : X_cut t ω = X t ω := by simp [X_cut, min_eq_left ht]
    exact h1.trans (h2.trans hcut)

theorem eLpNorm_add_toReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : MemLp f p P) (hg : MemLp g p P) :
    (eLpNorm (fun ω ↦ f ω + g ω) p P).toReal ≤
      (eLpNorm f p P).toReal + (eLpNorm g p P).toReal := by
  calc (eLpNorm (f + g) p P).toReal
      ≤ (eLpNorm f p P + eLpNorm g p P).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
          (eLpNorm_add_le hp)
    _ = (eLpNorm f p P).toReal + (eLpNorm g p P).toReal :=
        ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top

theorem eLpNorm_sub_toReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : MemLp f p P) (hg : MemLp g p P) :
    (eLpNorm (fun ω ↦ f ω - g ω) p P).toReal ≤
      (eLpNorm f p P).toReal + (eLpNorm g p P).toReal := by
  have hneg : (fun ω ↦ f ω - g ω) = fun ω ↦ f ω + (-g) ω := by
    ext ω; simp [sub_eq_add_neg]
  rw [hneg]
  simpa only [eLpNorm_neg] using eLpNorm_add_toReal_le hp hf hg.neg

/-- An `mG`-strongly measurable geometric Cauchy sequence in `L^{2k}(P)` converges both
`P`-a.e. and in `L^{2k}(P)` to an `mG`-strongly measurable limit function `g`. -/
theorem exists_stronglyMeasurable_tendsto_eLpNorm_of_sub_le
    {Ω : Type*} (mG : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (hmG : mG ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R)
    {f : ℕ → Ω → ℝ} (hf_sm : ∀ m : ℕ, StronglyMeasurable[mG] (f m))
    (hf_lp : ∀ m : ℕ, MemLp (f m) (2 * k : ℕ) P)
    (hf_sub : ∀ m : ℕ,
      (eLpNorm (fun ω ↦ f (m + 1) ω - f m ω) (2 * k : ℕ) P).toReal ≤ R * (1 / 2 : ℝ) ^ m) :
    ∃ g : Ω → ℝ, StronglyMeasurable[mG] g ∧ MemLp g (2 * k : ℕ) P ∧
      ∀ m : ℕ, (eLpNorm (fun ω ↦ g ω - f m ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ m := by
  let g : Ω → ℝ := fun ω ↦ (Filter.liminf (fun m : ℕ ↦ ((f m ω : ℝ) : EReal)) atTop).toReal
  have hg_sm : StronglyMeasurable[mG] g := by
    refine (measurable_ereal_toReal.comp (Measurable.liminf (mδ := mG) fun m ↦ ?_))
      |>.stronglyMeasurable
    exact measurable_coe_real_ereal.comp (hf_sm m).measurable
  have hg_sm_amb : StronglyMeasurable g := hg_sm.mono hmG
  have hg_aesm : AEStronglyMeasurable g P := hg_sm_amb.aestronglyMeasurable
  have hf_meas : ∀ m : ℕ, Measurable (f m) := fun m ↦ ((hf_sm m).mono hmG).measurable
  have h1_le_2k : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have hp_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have htsum_int : ∫⁻ ω, ∑' m : ℕ, ‖f (m + 1) ω - f m ω‖ₑ ∂P < ⊤ := by
    have hm_enorm : ∀ m : ℕ, Measurable (fun ω ↦ ‖f (m + 1) ω - f m ω‖ₑ) := fun m ↦
      ((hf_meas (m + 1)).sub (hf_meas m)).eNorm
    rw [lintegral_tsum fun m ↦ (hm_enorm m).aemeasurable]
    have hterm : ∀ m : ℕ, ∫⁻ ω, ‖f (m + 1) ω - f m ω‖ₑ ∂P ≤ ENNReal.ofReal (R * (1 / 2 : ℝ) ^ m) :=
      fun m ↦ by
      have hdiff_lp : MemLp (fun ω ↦ f (m + 1) ω - f m ω) (2 * k : ℕ) P :=
        (hf_lp (m + 1)).sub (hf_lp m)
      rw [← eLpNorm_one_eq_lintegral_eNorm hdiff_lp.aestronglyMeasurable]
      calc eLpNorm (fun ω ↦ f (m + 1) ω - f m ω) 1 P
          ≤ eLpNorm (fun ω ↦ f (m + 1) ω - f m ω) (2 * k : ℕ) P :=
            eLpNorm_le_eLpNorm_of_exponent_le h1_le_2k
        _ = ENNReal.ofReal (eLpNorm (fun ω ↦ f (m + 1) ω - f m ω) (2 * k : ℕ) P).toReal :=
            (ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top).symm
        _ ≤ ENNReal.ofReal (R * (1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal (hf_sub m)
    have hgeom : Summable (fun m : ℕ ↦ R * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left R
    calc ∑' m : ℕ, ∫⁻ ω, ‖f (m + 1) ω - f m ω‖ₑ ∂P
        ≤ ∑' m : ℕ, ENNReal.ofReal (R * (1 / 2 : ℝ) ^ m) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' m : ℕ, R * (1 / 2 : ℝ) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P, (∑' m : ℕ, ‖f (m + 1) ω - f m ω‖ₑ) < ⊤ :=
    ae_lt_top (Measurable.tsum fun m ↦ ((hf_meas (m + 1)).sub (hf_meas m)).eNorm) htsum_int.ne
  have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ f m ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hae_fin] with ω hω
    let S : ℝ := (∑' m : ℕ, ‖f (m + 1) ω - f m ω‖ₑ).toReal
    have hsum_bdd : ∀ s : Finset ℕ, ∑ m ∈ s, ‖f (m + 1) ω - f m ω‖ ≤ S := fun s ↦ by
      have h_le : ENNReal.ofReal (∑ m ∈ s, ‖f (m + 1) ω - f m ω‖) ≤
          ∑' m : ℕ, ‖f (m + 1) ω - f m ω‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        simp_rw [ofReal_norm]
        exact sum_le_tsum s
      exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).mp h_le
    have hs_norm : Summable (fun m : ℕ ↦ ‖f (m + 1) ω - f m ω‖) :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum_bdd
    have hs_dist : Summable (fun m : ℕ ↦ dist (f m ω) (f (m + 1) ω)) := by
      refine hs_norm.congr fun m ↦ ?_
      rw [dist_comm, dist_eq_norm]
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs_dist)
    have hl_lim : Filter.liminf (fun m : ℕ ↦ ((f m ω : ℝ) : EReal)) atTop = (l : EReal) :=
      (EReal.tendsto_coe.mpr hl).liminf_eq
    have hg_eq : g ω = l := by
      change (Filter.liminf (fun m : ℕ ↦ ((f m ω : ℝ) : EReal)) atTop).toReal = l
      rw [hl_lim, EReal.toReal_coe]
    rwa [hg_eq]
  have hbound_enorm : ∀ m : ℕ,
      eLpNorm (fun ω ↦ g ω - f m ω) (2 * k : ℕ) P ≤ ENNReal.ofReal (2 * R * (1 / 2 : ℝ) ^ m) := by
    intro m
    have htele : ∀ d : ℕ, (eLpNorm (fun ω ↦ f (m + d) ω - f m ω) (2 * k : ℕ) P).toReal ≤
        R * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (m + j) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hdecomp : (fun ω ↦ f (m + (d + 1)) ω - f m ω) =
            fun ω ↦ (f (m + d + 1) ω - f (m + d) ω) + (f (m + d) ω - f m ω) := by
          ext ω; ring
        rw [hdecomp]
        have htri := eLpNorm_add_toReal_le h1_le_2k ((hf_lp (m + d + 1)).sub (hf_lp (m + d)))
          ((hf_lp (m + d)).sub (hf_lp m))
        calc (eLpNorm (fun ω ↦ (f (m + d + 1) ω - f (m + d) ω) + (f (m + d) ω - f m ω))
              (2 * k : ℕ) P).toReal
            ≤ (eLpNorm (fun ω ↦ f (m + d + 1) ω - f (m + d) ω) (2 * k : ℕ) P).toReal +
                (eLpNorm (fun ω ↦ f (m + d) ω - f m ω) (2 * k : ℕ) P).toReal := htri
          _ ≤ R * (1 / 2 : ℝ) ^ (m + d) + R * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (m + j) :=
              add_le_add (hf_sub (m + d)) ih
          _ = R * ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ (m + j) := by
              rw [Finset.sum_range_succ]; ring
    have htele_le : ∀ d : ℕ, (eLpNorm (fun ω ↦ f (m + d) ω - f m ω) (2 * k : ℕ) P).toReal ≤
        2 * R * (1 / 2 : ℝ) ^ m := fun d ↦ by
      refine (htele d).trans ?_
      have hgeom_j : ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j ≤ 2 := by
        have hg_s : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        calc ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j
            ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j := hg_s.sum_le_tsum _ (fun _ _ ↦ by positivity)
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc R * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ (m + j)
          = R * (1 / 2 : ℝ) ^ m * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j := by
            simp_rw [pow_add, ← Finset.mul_sum]; ring
        _ ≤ R * (1 / 2 : ℝ) ^ m * 2 :=
            mul_le_mul_of_nonneg_left hgeom_j (by positivity)
        _ = 2 * R * (1 / 2 : ℝ) ^ m := by ring
    let p_r : ℝ := ((2 * k : ℕ) : ℝ)
    have hliminf_le : ∫⁻ ω, ‖g ω - f m ω‖ₑ ^ p_r ∂P ≤
        ENNReal.ofReal ((2 * R * (1 / 2 : ℝ) ^ m) ^ p_r) := by
      have hae_lim : (fun ω ↦ ‖g ω - f m ω‖ₑ ^ p_r) =ᵐ[P]
          fun ω ↦ Filter.liminf (fun d : ℕ ↦ ‖f (m + d) ω - f m ω‖ₑ ^ p_r) atTop := by
        filter_upwards [hae_conv] with ω hω
        have ht_sub : Tendsto (fun d : ℕ ↦ f (m + d) ω - f m ω) atTop (𝓝 (g ω - f m ω)) := by
          simpa only [Function.comp_def, add_comm] using
            (hω.comp (tendsto_add_atTop_nat m)).sub_const (f m ω)
        have hcont_enorm : Continuous fun x : ℝ ↦ ‖x‖ₑ ^ p_r :=
          (ENNReal.continuous_rpow_const.comp continuous_eNorm)
        exact ((hcont_enorm.continuousAt.tendsto.comp ht_sub).liminf_eq).symm
      rw [lintegral_congr_ae hae_lim]
      have hmeas_d : ∀ d : ℕ, AEMeasurable (fun ω ↦ ‖f (m + d) ω - f m ω‖ₑ ^ p_r) P := fun d ↦
        (((hf_meas (m + d)).sub (hf_meas m)).eNorm.pow_const p_r).aemeasurable
      refine (lintegral_liminf_le' hmeas_d).trans ?_
      refine Filter.liminf_le_of_frequently_le (Eventually.of_forall fun d ↦ ?_).frequently
      have hdiff_lp : MemLp (fun ω ↦ f (m + d) ω - f m ω) (2 * k : ℕ) P :=
        (hf_lp (m + d)).sub (hf_lp m)
      have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 * k : ℕ))
        (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (2 * k))
        hdiff_lp.aestronglyMeasurable
      have hp_eq : ((2 * k : ℕ) : ℝ≥0∞).toReal = p_r := by simp [p_r]
      rw [hp_eq, one_div] at he
      have hlint : ∫⁻ ω, ‖f (m + d) ω - f m ω‖ₑ ^ p_r ∂P =
          eLpNorm (fun ω ↦ f (m + d) ω - f m ω) (2 * k : ℕ) P ^ p_r := by
        rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
      rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (htele_le d)
    have haesm_sub : AEStronglyMeasurable (fun ω ↦ g ω - f m ω) P :=
      hg_aesm.sub (hf_lp m).aestronglyMeasurable
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 * k : ℕ))
      (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (2 * k)) haesm_sub
    have hp_eq : ((2 * k : ℕ) : ℝ≥0∞).toReal = p_r := by simp [p_r]
    rw [hp_eq] at he
    rw [he]
    calc (∫⁻ ω, ‖g ω - f m ω‖ₑ ^ p_r ∂P) ^ (1 / p_r)
        ≤ (ENNReal.ofReal ((2 * R * (1 / 2 : ℝ) ^ m) ^ p_r)) ^ (1 / p_r) :=
          ENNReal.rpow_le_rpow hliminf_le (by positivity)
      _ = ENNReal.ofReal (2 * R * (1 / 2 : ℝ) ^ m) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hg_lp : MemLp g (2 * k : ℕ) P := by
    have hdiff_lp : MemLp (fun ω ↦ g ω - f 0 ω) (2 * k : ℕ) P :=
      (hbound_enorm 0).trans_lt ENNReal.ofReal_lt_top
    have hsum_eq : g = fun ω ↦ (g ω - f 0 ω) + f 0 ω := by ext ω; ring
    rw [hsum_eq]
    exact hdiff_lp.add (hf_lp 0)
  exact ⟨g, hg_sm, hg_lp, fun m ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound_enorm m)⟩

end

end

end Papers.arxiv_2203_02460
