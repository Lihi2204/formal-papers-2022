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

public import Papers.arxiv_2203_02460.MainTheorems
public import Papers.arxiv_2203_02460.AsymptoticIndependence
public import Papers.arxiv_2203_02460.FirstTerm
public import Papers.arxiv_2203_02460.ModifiedError
public import Papers.arxiv_2203_02460.LimitSVE
public import Papers.arxiv_2203_02460.EulerRate
public import Papers.arxiv_2203_02460.EulerScheme
public import Papers.arxiv_2203_02460.VolterraSolution
public import Papers.arxiv_2203_02460.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Papers.arxiv_2203_02460.FirstTermLimit
import Papers.arxiv_2203_02460.LimitProcess
import Papers.arxiv_2203_02460.ModifiedErrorBounds
import Papers.arxiv_2203_02460.VolterraKernel
import PaperLib.Probability.CentralLimitTheorem.StableConvergence
import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Joint Convergence (`Section 5 Proposition`, `Theorem thmjoint`, and `Corollary cor`)

This module proves the joint convergence results of Section 5 and Section 2 of Nualart–Saikia:
- **Section 5 Proposition** (`tendsto_charFun_N_n_1_errorRemY1`, repaired with `kappa1 α * Z` and
  `kappa2True α`): joint characteristic-function convergence of $(N^{n,1}_{\eta_n(t)}, Y^{n,1}_t)$
  toward $(\kappa_1(\alpha) Z, \widetilde{Y}^{\infty,1}_t)$;
- **Joint triple convergence** (`tendstoInDistribution_triple_N_n_1_X_errorRemY1`): convergence in
  distribution of $(N^{n,1}_{\eta_n(t)}, X_t, Y^{n,1}_t)$ toward
  $(\kappa_1(\alpha) Z, X_t, \widetilde{Y}^{\infty,1}_t)$;
- **Theorem `thmjoint`** (`tendstoInDistribution_pair_termA_etaGrid_errorRemY1`, repaired for
  $t \in (0, T]$ with `kappa2True α`): joint convergence in distribution of
  $(A^n_{\eta_n(t)}, Y^{n,1}_t)$ toward $(\kappa_1(\alpha)\sigma(X_t) Z,
  \widetilde{Y}^{\infty,1}_t)$;
- **Corollary `cor`** (`tendstoInDistribution_normalizedError_etaGrid`, repaired for
  $Y^n_{\eta_n(t)}$ at $t \in (0, T]$ with `kappa2True α`): convergence in distribution of the
  normalized Euler error $Y^n_{\eta_n(t)}$ toward
  $\kappa_1(\alpha)\sigma(X_t) Z + \widetilde{Y}^{\infty,1}_t$.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02460

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology NNReal ENNReal

/-! ### 1. Characteristic-Function, Measurability, and $L^2$-Approximation Helpers -/

section Helpers

private lemma integral_cexp_kappa1_mul_gaussian {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (α lam : ℝ) :
    ∫ ω', Complex.exp (Complex.I * ((lam * (kappa1 α * Z ω') : ℝ) : ℂ)) ∂P' =
      Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)) := by
  let ξ : ℝ := lam * kappa1 α
  have hcongr :
      (fun ω' ↦ Complex.exp (Complex.I * ((lam * (kappa1 α * Z ω') : ℝ) : ℂ))) =
        fun ω' ↦ Complex.exp ((ξ : ℂ) * (Z ω' : ℂ) * Complex.I) := by
    ext ω'; congr 1; dsimp only [ξ]; push_cast; ring
  rw [hcongr]
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hcf :
      ∫ ω', Complex.exp ((ξ : ℂ) * (Z ω' : ℂ) * Complex.I) ∂P' = charFun (P'.map Z) ξ := by
    rw [charFun_apply_real, integral_map hZ.aemeasurable hcont.aestronglyMeasurable]
  rw [hcf, hZ.map_eq, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  have hsq : kappa1 α ^ 2 = kappa1Sq α := by
    rw [kappa1_def, Real.sq_sqrt (kappa1Sq_nonneg α)]
  dsimp only [ξ]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  rw [show ((lam * kappa1 α : ℝ) : ℂ) ^ 2 = (((lam * kappa1 α) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (lam * kappa1 α) ^ 2 = lam ^ 2 * kappa1Sq α by rw [mul_pow, hsq]]
  push_cast; ring

private lemma aemeasurable_N_n_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (t : ℝ≥0) :
    AEMeasurable (N_n_1 hW n α t) P := by
  have hm : Measurable (fun ω ↦ N_n_1 hW n α t ω) := by
    simp_rw [N_n_1_def]
    exact measurable_const.mul (measurable_itoIntegral_always hW _ t)
  exact hm.aemeasurable

private lemma aemeasurable_errorRemY1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (σ : ℝ → ℝ)
    (X_n X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    AEMeasurable (errorRemY1 hW n α σ X_n X t) P := by
  have hm : Measurable (fun ω ↦ errorRemY1 hW n α σ X_n X t ω) := by
    simp_rw [errorRemY1_def]
    exact measurable_const.mul (measurable_itoIntegral_always hW _ t)
  exact hm.aemeasurable

private lemma aemeasurable_termA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (σ : ℝ → ℝ)
    (X_n : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    AEMeasurable (termA hW n α σ X_n t) P := by
  have hm : Measurable (fun ω ↦ termA hW n α σ X_n t ω) := by
    simp_rw [termA_def]
    exact measurable_const.mul (measurable_itoIntegral_always hW _ t)
  exact hm.aemeasurable

private lemma aemeasurable_normalizedError_etaGrid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {T : ℝ≥0} {X₀ : ℝ} {σ : ℝ → ℝ} {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) (n : ℕ) (t : ℝ≥0) :
    AEMeasurable (normalizedError n α (X_n n) X (etaGridNN n t)) P := by
  by_cases hn : n = 0
  · subst hn
    have h0 : normalizedError 0 α (X_n 0) X (etaGridNN 0 t) = fun _ ↦ 0 := by
      ext ω
      rw [normalizedError_def, Nat.cast_zero, Real.zero_rpow (by linarith), zero_mul]
    rw [h0]; exact aemeasurable_const
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hm1 : Measurable (X_n n (etaGridNN n t)) :=
      (((hX_n hn_pos).stronglyPredictable.stronglyAdapted _).mono (ℱ.le _)).measurable
    have hm2 : Measurable (X (etaGridNN n t)) :=
      ((hX.stronglyPredictable.stronglyAdapted _).mono (ℱ.le _)).measurable
    have hm : Measurable (fun ω ↦ normalizedError n α (X_n n) X (etaGridNN n t) ω) := by
      simp_rw [normalizedError_def]
      exact measurable_const.mul (hm1.sub hm2)
    exact hm.aemeasurable

private lemma integral_sq_add_le_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  have h := integral_mono (f := fun ω ↦ (f ω + g ω) ^ 2)
    (g := fun ω ↦ 2 * f ω ^ 2 + 2 * g ω ^ 2) (hf.add hg).integrable_sq
    ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
    fun ω ↦ by nlinarith [sq_nonneg (f ω - g ω)]
  rwa [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at h

private lemma tendsto_integral_sq_sigma_sub_mul_N_n_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ℝ≥0} (ht_le : t ≤ T) :
    (∀ᶠ n in atTop, MemLp (fun ω ↦
      (σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω) 2 P) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω,
      ((σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨hX_lp4, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 2
  obtain ⟨M_N, hM_N_pos, hN_unif⟩ :=
    memLp_psi1Ito_two_mul_and_le hW hc hα_lo hα_hi (k := 2) (by norm_num)
  obtain ⟨C4, hC4_pos, hX_inc4⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 4) (by norm_num)
  have hN_eq (n : ℕ) (u : ℝ≥0) :
      N_n_1 hW n α u = fun ω ↦ (n : ℝ) ^ (α + 1 / 2) *
        hW.itoIntegral (fun s _ ↦ psi1Kernel n α (u : ℝ) (s : ℝ)) u ω := by
    ext ω; rw [N_n_1_def]
    have hfn : (fun (s : ℝ≥0) (_ : Ω) ↦ psi1Kernel n α (u : ℝ) (s : ℝ)) =
        fun (s : ℝ≥0) (_ : Ω) ↦ if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0 := by
      ext s _; exact psi1Kernel_def n α (u : ℝ) (s : ℝ)
    rw [hfn]
  have h442 : ENNReal.HolderTriple ((2 * 2 : ℕ) : ℝ≥0∞) ((2 * 2 : ℕ) : ℝ≥0∞) 2 :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  have hf_lp (n : ℕ) (hn : 1 ≤ n) :
      MemLp (fun ω ↦ σ (X (etaGridNN n t) ω) - σ (X t ω)) (2 * 2 : ℕ) P :=
    (memLp_sigma_comp_and_le hσ (k := 2) (by norm_num) hX.stronglyPredictable
      (hX_lp4 _ ((etaGridNN_le hn t).trans ht_le))).1.sub
      (memLp_sigma_comp_and_le hσ (k := 2) (by norm_num) hX.stronglyPredictable
        (hX_lp4 t ht_le)).1
  have hg_lp (n : ℕ) (hn : 1 ≤ n) :
      MemLp (N_n_1 hW n α (etaGridNN n t)) (2 * 2 : ℕ) P := by
    rw [hN_eq]; exact (hN_unif hn (etaGridNN n t)).1
  refine ⟨eventually_atTop.mpr ⟨1, fun n hn ↦ (hf_lp n hn).fun_mul (hg_lp n hn)⟩, ?_⟩
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      Real.sqrt ((L : ℝ) ^ 4 * C4 * ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2))) * M_N ^ 2)
      atTop (𝓝 0) := by
    have hexp : 0 < 4 * (α + 1 / 2) := by linarith
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2))) atTop (𝓝 0) := by
      have hc0 := ((Real.continuous_rpow_const hexp.le).continuousAt (x := (0 : ℝ))).tendsto
      rw [Real.zero_rpow hexp.ne'] at hc0
      exact hc0.comp hinv
    have hsq : Tendsto (fun n : ℕ ↦
        Real.sqrt ((L : ℝ) ^ 4 * C4 * ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2)))) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp
        (hrpow.const_mul ((L : ℝ) ^ 4 * C4))
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using h1
    simpa only [zero_mul] using hsq.mul_const (M_N ^ 2)
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : etaGridNN n t ≤ T := (etaGridNN_le hn t).trans ht_le
  have hcs := sq_integral_mul_sq_le (hf_lp n hn) (hg_lp n hn)
  have hmul_sq :
      (∫ ω, ((σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω) ^ 2 ∂P) =
        ∫ ω, (σ (X (etaGridNN n t) ω) - σ (X t ω)) ^ 2 *
          N_n_1 hW n α (etaGridNN n t) ω ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [hmul_sq]
  have h4_toReal : (((2 * 2 : ℕ) : ℝ≥0∞)).toReal = (4 : ℕ) := by norm_num
  have hpow4_abs (x : ℝ) : x ^ 4 = |x| ^ (4 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hf4_bd :
      ∫ ω, (σ (X (etaGridNN n t) ω) - σ (X t ω)) ^ 4 ∂P ≤
        (L : ℝ) ^ 4 * C4 * ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2)) := by
    have hint_X4 : Integrable (fun ω ↦ (L : ℝ) ^ 4 * |X (etaGridNN n t) ω - X t ω| ^ 4) P := by
      have hint_abs := ((hX_lp4 _ hle).sub (hX_lp4 t ht_le)).integrable_norm_rpow (by norm_num)
        ENNReal.ofNat_ne_top
      convert hint_abs.const_mul ((L : ℝ) ^ 4) using 1; ext ω
      simp only [Pi.sub_apply, Real.norm_eq_abs, h4_toReal, Real.rpow_natCast]
    have hf4_int : Integrable (fun ω ↦ (σ (X (etaGridNN n t) ω) - σ (X t ω)) ^ 4) P := by
      have hint_raw := (hf_lp n hn).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      convert hint_raw using 1; ext ω
      rw [Real.norm_eq_abs, h4_toReal, Real.rpow_natCast, hpow4_abs]
    have hpt : ∀ ω, (σ (X (etaGridNN n t) ω) - σ (X t ω)) ^ 4 ≤
        (L : ℝ) ^ 4 * |X (etaGridNN n t) ω - X t ω| ^ 4 := fun ω ↦ by
      have hlip : |σ (X (etaGridNN n t) ω) - σ (X t ω)| ≤
          (L : ℝ) * |X (etaGridNN n t) ω - X t ω| := by
        simpa only [Real.dist_eq] using hσ.dist_le_mul (X (etaGridNN n t) ω) (X t ω)
      rw [hpow4_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 4
    have hmono := (integral_mono hf4_int hint_X4 hpt).trans_eq (integral_const_mul _ _)
    have hinc := hX_inc4 t ht_le (etaGridNN n t) hle
    have hpow4 : (fun ω ↦ |X (etaGridNN n t) ω - X t ω| ^ (4 : ℝ)) =
        fun ω ↦ |X (etaGridNN n t) ω - X t ω| ^ (4 : ℕ) := by
      ext ω; exact Real.rpow_natCast _ 4
    rw [hpow4] at hinc
    have hdist_le : |(etaGridNN n t : ℝ) - (t : ℝ)| ≤ (n : ℝ)⁻¹ := by
      rw [etaGridNN_coe, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (etaGrid_le hn t.coe_nonneg))]
      exact (self_sub_etaGrid_lt_inv hn (t : ℝ)).le
    have hrpow_le : |(etaGridNN n t : ℝ) - (t : ℝ)| ^ (4 * (α + 1 / 2)) ≤
        ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2)) :=
      Real.rpow_le_rpow (abs_nonneg _) hdist_le (by linarith)
    calc ∫ ω, (σ (X (etaGridNN n t) ω) - σ (X t ω)) ^ 4 ∂P
        ≤ (L : ℝ) ^ 4 * ∫ ω, |X (etaGridNN n t) ω - X t ω| ^ 4 ∂P := hmono
      _ ≤ (L : ℝ) ^ 4 * (C4 * |(etaGridNN n t : ℝ) - (t : ℝ)| ^ (4 * (α + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hinc (by positivity)
      _ ≤ (L : ℝ) ^ 4 * (C4 * ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le hC4_pos.le) (by positivity)
      _ = (L : ℝ) ^ 4 * C4 * ((n : ℝ)⁻¹) ^ (4 * (α + 1 / 2)) := by ring
  have hg4_bd : ∫ ω, N_n_1 hW n α (etaGridNN n t) ω ^ 4 ∂P ≤ M_N ^ 4 := by
    have h1 := integral_rpow_abs_le_of_eLpNorm_le (hg_lp n hn) (p := 4) (by norm_num) (by norm_num)
      hM_N_pos.le (by rw [hN_eq]; exact (hN_unif hn (etaGridNN n t)).2)
    have hcongr : (fun ω ↦ |N_n_1 hW n α (etaGridNN n t) ω| ^ (4 : ℝ)) =
        fun ω ↦ N_n_1 hW n α (etaGridNN n t) ω ^ 4 := by
      ext ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hpow4_abs]
    rw [hcongr, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact h1
  have hsqrt_g : Real.sqrt (∫ ω, N_n_1 hW n α (etaGridNN n t) ω ^ 4 ∂P) ≤ M_N ^ 2 :=
    (Real.sqrt_le_sqrt hg4_bd).trans_eq (by
      rw [show M_N ^ 4 = (M_N ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)])
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hf4_bd) hsqrt_g (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

end Helpers

/-! ### 2. Section 5 Proposition (`main.tex:1684–1692`, repaired) -/

section JointResults

/-- **Section 5 Proposition (repaired with `kappa1 α * Z` and `kappa2True α`,
`main.tex:1684–1692`)**: for every $t \in (0, T]$ and $\lambda, \mu \in \mathbb{R}$,
$\mathbb{E}[\exp(i(\lambda N^{n,1}_{\eta_n(t)} + \mu Y^{n,1}_t))] \to
\mathbb{E}[\exp(i\lambda \kappa_1(\alpha) Z)]\,\mathbb{E}[\exp(i\mu \widetilde{Y}^{\infty,1}_t)]$.
-/
theorem tendsto_charFun_N_n_1_errorRemY1
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') (lam mu : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α (etaGridNN n t) ω +
          mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P)
      atTop
      (𝓝 ((∫ ω', Complex.exp (Complex.I * ((lam * (kappa1 α * Z ω') : ℝ) : ℂ)) ∂P') *
          (∫ ω, Complex.exp (Complex.I * ((mu * Y_inf t ω : ℝ) : ℂ)) ∂P))) := by
  have hsub := tendsto_charFun_N_n_1_errorRemY1_sub hW hcW hα_lo hα_hi hσ hX_n hX ht_pos ht_le
    lam mu
  have hdist := tendstoInDistribution_vec_errorRemY1 (ι := Fin 1) hW hcW hB hcB hInd
    hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hY_inf (ts := fun _ ↦ t) (fun _ ↦ ht_le)
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ mu
  have hcf := hdist.tendsto_charFun u
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp ((inner ℝ v u : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hinner (y : ℝ) :
      ((inner ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ y) u : ℂ) * Complex.I) =
        Complex.I * ((mu * y : ℝ) : ℂ) := by
    simp only [u, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    push_cast; ring
  have hcf_eq (n : ℕ) :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          errorRemY1 hW n α σ (X_n n) X t ω)) u =
        ∫ ω, Complex.exp (Complex.I * ((mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply, integral_map (hdist.forall_aemeasurable n) hcont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hinner])
  have hcf_lim :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Y_inf t ω)) u =
        ∫ ω, Complex.exp (Complex.I * ((mu * Y_inf t ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply, integral_map hdist.aemeasurable_limit hcont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hinner])
  simp_rw [hcf_eq, hcf_lim] at hcf
  have hsum := hsub.add (hcf.const_mul (Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ))))
  rw [zero_add, ← integral_cexp_kappa1_mul_gaussian hZ α lam] at hsum
  simpa only [sub_add_cancel] using hsum

/-! ### 3. Joint Triple Convergence $(N^{n,1}_{\eta_n(t)}, X_t, Y^{n,1}_t)$ -/

/-- Joint convergence in distribution of $(N^{n,1}_{\eta_n(t)}, X_t, Y^{n,1}_t)$ toward
$(\kappa_1(\alpha) Z, X_t, \widetilde{Y}^{\infty,1}_t)$ with $Z \sim \mathcal{N}(0, 1)$
independent of $(X_t, \widetilde{Y}^{\infty,1}_t)$. -/
theorem tendstoInDistribution_triple_N_n_1_X_errorRemY1
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2
        ![N_n_1 hW n α (etaGridNN n t) ω, X t ω, errorRemY1 hW n α σ (X_n n) X t ω])
      atTop
      (fun p : Ω × Ω' ↦ WithLp.toLp 2 ![kappa1 α * Z p.2, X t p.1, Y_inf t p.1])
      (fun _ ↦ P) (P.prod P') := by
  let ℱ_nat := Filtration.natural W
    (fun s ↦ ((hW.adapted s).mono (𝒢.le s) le_rfl).stronglyMeasurable)
  have hst := tendstoStably_vec_errorRemY1 (ι := Fin 1) hW hcW hB hcB hInd
    hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hY_inf (ts := fun _ ↦ t) (fun _ ↦ ht_le)
  obtain ⟨X_nat, hX_nat, hX_ae, -⟩ :=
    tendstoStablyKernel_vec_tildeA_etaGrid (ι := Fin 1) hW hcW hα_lo hα_hi T X₀ hσ hX
      (t := fun _ ↦ t) (fun _ ↦ ht_pos) (fun _ ↦ ht_le)
  have hXnat_m : Measurable[ℱ_nat T] (X_nat t) :=
    ((hX_nat.stronglyPredictable.stronglyAdapted t).mono (ℱ_nat.mono ht_le)).measurable
  have hXnat_amb : Measurable (X_nat t) := hXnat_m.mono (ℱ_nat.le T) le_rfl
  have hX_m : Measurable (X t) :=
    ((hX.stronglyPredictable.stronglyAdapted t).mono (𝒢.le t)).measurable
  have hY_inf_m : Measurable (Y_inf t) :=
    ((hY_inf.toGeneral.stronglyPredictable.stronglyAdapted t).mono (𝒢.le t)).measurable
  have hpair_st :
      TendstoStably
        (fun n ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ errorRemY1 hW n α σ (X_n n) X t ω), X_nat t ω))
        atTop (fun ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ Y_inf t ω), X_nat t ω)) (ℱ_nat T) P :=
    hst.prodMk_of_tendstoInMeasure (fun _ ↦ hXnat_amb.aemeasurable) hXnat_m fun ε hε ↦ by
      have hemp : {ω | ε ≤ dist (X_nat t ω) (X_nat t ω)} = ∅ := by
        ext ω; simp [dist_self, not_le.mpr hε]
      simp only [hemp, measureReal_empty, tendsto_const_nhds]
  have hpair_dist :
      TendstoInDistribution
        (fun n ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ errorRemY1 hW n α σ (X_n n) X t ω), X t ω))
        atTop (fun ω ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ Y_inf t ω), X t ω)) (fun _ ↦ P) P := by
    refine hpair_st.tendstoInDistribution.congr' (fun n ↦ ?_) (.of_forall fun n ↦ ?_) ?_
    · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun _ ↦ aemeasurable_errorRemY1 hW n α σ (X_n n) X t)).prodMk
        hX_m.aemeasurable
    · filter_upwards [hX_ae t ht_le] with ω hω
      exact Prod.ext rfl hω.symm
    · filter_upwards [hX_ae t ht_le] with ω hω
      exact Prod.ext rfl hω.symm
  have hpair_vec :
      TendstoInDistribution
        (fun n ω ↦ WithLp.toLp 2 ![X t ω, errorRemY1 hW n α σ (X_n n) X t ω])
        atTop (fun ω ↦ WithLp.toLp 2 ![X t ω, Y_inf t ω]) (fun _ ↦ P) P := by
    let φ : EuclideanSpace ℝ (Fin 1) × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![p.2, p.1.ofLp 0]
    have hφ : Continuous φ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_snd
          · exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst))
    simpa only [φ, Function.comp_def, WithLp.ofLp_toLp] using hpair_dist.continuous_comp hφ
  have hcf_XY (nu mu : ℝ) :
      Tendsto (fun n : ℕ ↦
          ∫ ω, Complex.exp (Complex.I * ((nu * X t ω +
            mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P)
        atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((nu * X t ω + mu * Y_inf t ω : ℝ) : ℂ)) ∂P)) := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![nu, mu]
    have hcf := hpair_vec.tendsto_charFun v
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((inner ℝ w v : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    have hinner (x y : ℝ) :
        ((inner ℝ (WithLp.toLp 2 ![x, y]) v : ℂ) * Complex.I) =
          Complex.I * ((nu * x + mu * y : ℝ) : ℂ) := by
      simp only [v, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    have hcf_n (n : ℕ) :
        charFun (P.map (fun ω ↦ WithLp.toLp 2 ![X t ω, errorRemY1 hW n α σ (X_n n) X t ω])) v =
          ∫ ω, Complex.exp (Complex.I * ((nu * X t ω +
            mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P := by
      rw [charFun_apply, integral_map (hpair_vec.forall_aemeasurable n) hcont.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hinner])
    have hcf_l :
        charFun (P.map (fun ω ↦ WithLp.toLp 2 ![X t ω, Y_inf t ω])) v =
          ∫ ω, Complex.exp (Complex.I * ((nu * X t ω + mu * Y_inf t ω : ℝ) : ℂ)) ∂P := by
      rw [charFun_apply, integral_map hpair_vec.aemeasurable_limit hcont.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hinner])
    simpa only [hcf_n, hcf_l] using hcf
  have hmeas_n (n : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2
        ![N_n_1 hW n α (etaGridNN n t) ω, X t ω, errorRemY1 hW n α σ (X_n n) X t ω]) P := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ ?_)
    fin_cases i
    · exact aemeasurable_N_n_1 hW n α (etaGridNN n t)
    · exact hX_m.aemeasurable
    · exact aemeasurable_errorRemY1 hW n α σ (X_n n) X t
  have hmeas_lim :
      AEMeasurable (fun p : Ω × Ω' ↦ WithLp.toLp 2 ![kappa1 α * Z p.2, X t p.1, Y_inf t p.1])
        (P.prod P') := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ ?_)
    fin_cases i
    · exact (hZ.aemeasurable.comp_quasiMeasurePreserving
        measurePreserving_snd.quasiMeasurePreserving).const_mul (kappa1 α)
    · exact (hX_m.comp measurable_fst).aemeasurable
    · exact (hY_inf_m.comp measurable_fst).aemeasurable
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun hmeas_n hmeas_lim fun u ↦ ?_
  let lam : ℝ := u.ofLp 0
  let nu : ℝ := u.ofLp 1
  let mu : ℝ := u.ofLp 2
  have hcont3 : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp ((inner ℝ w u : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hinner3 (a b c : ℝ) :
      ((inner ℝ (WithLp.toLp 2 ![a, b, c]) u : ℂ) * Complex.I) =
        Complex.I * ((lam * a + nu * b + mu * c : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial,
      lam, nu, mu]
    push_cast; ring
  have hcf3_n (n : ℕ) :
      charFun (P.map (fun ω ↦ WithLp.toLp 2
        ![N_n_1 hW n α (etaGridNN n t) ω, X t ω, errorRemY1 hW n α σ (X_n n) X t ω])) u =
        ∫ ω, Complex.exp (Complex.I * ((lam * N_n_1 hW n α (etaGridNN n t) ω +
          nu * X t ω + mu * errorRemY1 hW n α σ (X_n n) X t ω : ℝ) : ℂ)) ∂P := by
    rw [charFun_apply, integral_map (hmeas_n n) hcont3.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hinner3])
  have hcf3_lim :
      charFun ((P.prod P').map (fun p : Ω × Ω' ↦
          WithLp.toLp 2 ![kappa1 α * Z p.2, X t p.1, Y_inf t p.1])) u =
        Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)) *
          (∫ ω, Complex.exp (Complex.I * ((nu * X t ω + mu * Y_inf t ω : ℝ) : ℂ)) ∂P) := by
    rw [charFun_apply, integral_map hmeas_lim hcont3.aestronglyMeasurable]
    have hsplit :
        (fun p : Ω × Ω' ↦ Complex.exp ((inner ℝ
            (WithLp.toLp 2 ![kappa1 α * Z p.2, X t p.1, Y_inf t p.1]) u : ℂ) * Complex.I)) =
          fun p : Ω × Ω' ↦
            Complex.exp (Complex.I * ((nu * X t p.1 + mu * Y_inf t p.1 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((lam * (kappa1 α * Z p.2) : ℝ) : ℂ)) := by
      ext p
      rw [hinner3, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hsplit, integral_prod_mul (f := fun ω ↦
        Complex.exp (Complex.I * ((nu * X t ω + mu * Y_inf t ω : ℝ) : ℂ)))
      (g := fun ω' ↦ Complex.exp (Complex.I * ((lam * (kappa1 α * Z ω') : ℝ) : ℂ))),
      mul_comm, integral_cexp_kappa1_mul_gaussian hZ α lam]
  rw [hcf3_lim]
  simp_rw [hcf3_n]
  have hsub := tendsto_charFun_N_n_1_X_errorRemY1_sub hW hcW hα_lo hα_hi hσ hX_n hX
    ht_pos ht_le lam nu mu
  have hprod := (hcf_XY nu mu).const_mul (Complex.exp (-((lam ^ 2 / 2 * kappa1Sq α : ℝ) : ℂ)))
  simpa only [sub_add_cancel, zero_add] using hsub.add hprod

/-! ### 4. Theorem `thmjoint` (`main.tex:194–197`,
  repaired) and Corollary `cor` (`main.tex:200–204`) -/

/-- **Theorem `thmjoint` (repaired for $t \in (0, T]$ with `kappa2True α`, `main.tex:194–197`)**:
joint convergence in distribution of $(A^n_{\eta_n(t)}, Y^{n,1}_t)$ toward
$(\kappa_1(\alpha)\sigma(X_t) Z, \widetilde{Y}^{\infty,1}_t)$ on `(Ω × Ω', P.prod P')`. -/
theorem tendstoInDistribution_pair_termA_etaGrid_errorRemY1
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (termA hW n α σ (X_n n) (etaGridNN n t) ω,
        errorRemY1 hW n α σ (X_n n) X t ω))
      atTop
      (fun p : Ω × Ω' ↦ (kappa1 α * σ (X t p.1) * Z p.2, Y_inf t p.1))
      (fun _ ↦ P) (P.prod P') := by
  have htriple := tendstoInDistribution_triple_N_n_1_X_errorRemY1 hW hcW hB hcB hInd
    hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hY_inf ht_pos ht_le hZ
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![σ (v.ofLp 1) * v.ofLp 0, v.ofLp 2]
  have hψ : Continuous ψ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (hσ.continuous.comp ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))).mul
          ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
      · exact (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _))
  have happrox :
      TendstoInDistribution
        (fun n ω ↦ WithLp.toLp 2 ![σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω,
          errorRemY1 hW n α σ (X_n n) X t ω])
        atTop
        (fun p : Ω × Ω' ↦ WithLp.toLp 2 ![kappa1 α * σ (X t p.1) * Z p.2, Y_inf t p.1])
        (fun _ ↦ P) (P.prod P') := by
    have hcomp := htriple.continuous_comp hψ
    have hlim_eq :
        (ψ ∘ fun p : Ω × Ω' ↦ WithLp.toLp 2 ![kappa1 α * Z p.2, X t p.1, Y_inf t p.1]) =
          fun p : Ω × Ω' ↦ WithLp.toLp 2 ![kappa1 α * σ (X t p.1) * Z p.2, Y_inf t p.1] := by
      ext p i; fin_cases i <;> simp [ψ]; ring
    have hseq_eq :
        (fun n ↦ ψ ∘ fun ω ↦ WithLp.toLp 2
            ![N_n_1 hW n α (etaGridNN n t) ω, X t ω, errorRemY1 hW n α σ (X_n n) X t ω]) =
          fun n ω ↦ WithLp.toLp 2 ![σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω,
            errorRemY1 hW n α σ (X_n n) X t ω] := by
      ext n ω i; fin_cases i <;> simp [ψ]
    rwa [hseq_eq, hlim_eq] at hcomp
  obtain ⟨_, hlp1, hlim1⟩ := termA_sub_tildeA_L2_hyp (ι := Fin 1) hW hcW hα_lo hα_hi hσ
    hX_n hX (t := fun _ ↦ t) (fun _ ↦ ht_le)
  obtain ⟨hlp2, hlim2⟩ :=
    tendsto_integral_sq_sigma_sub_mul_N_n_1 hW hcW hα_lo hα_hi hσ hX ht_le
  have hZ_m (n : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2 ![termA hW n α σ (X_n n) (etaGridNN n t) ω,
        errorRemY1 hW n α σ (X_n n) X t ω]) P := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ ?_)
    fin_cases i
    · exact aemeasurable_termA hW n α σ (X_n n) (etaGridNN n t)
    · exact aemeasurable_errorRemY1 hW n α σ (X_n n) X t
  have hdiff_split (n : ℕ) (ω : Ω) :
      termA hW n α σ (X_n n) (etaGridNN n t) ω - σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω =
        (termA hW n α σ (X_n n) (etaGridNN n t) ω -
          tildeA_firstTerm hW n α σ X (etaGridNN n t) ω) +
        (σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω := by
    rw [tildeA_firstTerm_apply]; ring
  have hdiff_lp :
      ∀ᶠ n in atTop, ∀ i : Fin 2, MemLp (fun ω ↦
        (WithLp.toLp 2 ![termA hW n α σ (X_n n) (etaGridNN n t) ω,
          errorRemY1 hW n α σ (X_n n) X t ω]).ofLp i -
        (WithLp.toLp 2 ![σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω,
          errorRemY1 hW n α σ (X_n n) X t ω]).ofLp i) 2 P := by
    filter_upwards [hlp1, hlp2] with n h1 h2 i
    fin_cases i
    · change MemLp (fun ω ↦ termA hW n α σ (X_n n) (etaGridNN n t) ω -
          σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω) 2 P
      have heq : (fun ω ↦ termA hW n α σ (X_n n) (etaGridNN n t) ω -
          σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω) =
          fun ω ↦ (termA hW n α σ (X_n n) (etaGridNN n t) ω -
            tildeA_firstTerm hW n α σ X (etaGridNN n t) ω) +
            (σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω :=
        funext (hdiff_split n)
      rw [heq]; exact (h1 0).add h2
    · change MemLp (fun ω ↦ errorRemY1 hW n α σ (X_n n) X t ω -
          errorRemY1 hW n α σ (X_n n) X t ω) 2 P
      simp only [sub_self]; exact memLp_const (0 : ℝ)
  have hdiff_lim (i : Fin 2) :
      Tendsto (fun n ↦ ∫ ω,
        ((WithLp.toLp 2 ![termA hW n α σ (X_n n) (etaGridNN n t) ω,
          errorRemY1 hW n α σ (X_n n) X t ω]).ofLp i -
        (WithLp.toLp 2 ![σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω,
          errorRemY1 hW n α σ (X_n n) X t ω]).ofLp i) ^ 2 ∂P) atTop (𝓝 0) := by
    fin_cases i
    · change Tendsto (fun n ↦ ∫ ω, (termA hW n α σ (X_n n) (etaGridNN n t) ω -
          σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω) ^ 2 ∂P) atTop (𝓝 0)
      have hrhs : Tendsto (fun n ↦
          2 * (∫ ω, (termA hW n α σ (X_n n) (etaGridNN n t) ω -
            tildeA_firstTerm hW n α σ X (etaGridNN n t) ω) ^ 2 ∂P) +
          2 * (∫ ω, ((σ (X (etaGridNN n t) ω) - σ (X t ω)) *
            N_n_1 hW n α (etaGridNN n t) ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using ((hlim1 0).const_mul 2).add (hlim2.const_mul 2)
      refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hrhs
      filter_upwards [hlp1, hlp2] with n h1 h2
      have hcongr :
          (fun ω ↦ (termA hW n α σ (X_n n) (etaGridNN n t) ω -
              σ (X t ω) * N_n_1 hW n α (etaGridNN n t) ω) ^ 2) =
            fun ω ↦ ((termA hW n α σ (X_n n) (etaGridNN n t) ω -
              tildeA_firstTerm hW n α σ X (etaGridNN n t) ω) +
              (σ (X (etaGridNN n t) ω) - σ (X t ω)) * N_n_1 hW n α (etaGridNN n t) ω) ^ 2 := by
        ext ω; rw [hdiff_split]
      rw [hcongr]
      exact integral_sq_add_le_two (h1 0) h2
    · change Tendsto (fun n ↦ ∫ ω, (errorRemY1 hW n α σ (X_n n) X t ω -
          errorRemY1 hW n α σ (X_n n) X t ω) ^ 2 ∂P) atTop (𝓝 0)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      exact tendsto_const_nhds
  have hvec := tendstoInDistribution_of_L2_sub_tendsto happrox hZ_m hdiff_lp hdiff_lim
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v.ofLp 0, v.ofLp 1)
  have hproj : Continuous proj :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  simpa only [proj, Function.comp_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using hvec.continuous_comp hproj

/-- **Corollary `cor` (repaired for $Y^n_{\eta_n(t)}$ at $t \in (0, T]$ with `kappa2True α`,
`main.tex:200–204`)**: convergence in distribution of the normalized Euler error
$Y^n_{\eta_n(t)} = n^{\alpha + 1/2}(X^n_{\eta_n(t)} - X_{\eta_n(t)})$ toward
$\kappa_1(\alpha)\sigma(X_t) Z + \widetilde{Y}^{\infty,1}_t$ on `(Ω × Ω', P.prod P')`. -/
theorem tendstoInDistribution_normalizedError_etaGrid
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hInd : Indep
      (⨆ s, Filtration.natural W
        (fun t ↦ ((hW.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s)
      (⨆ s, Filtration.natural B
        (fun t ↦ ((hB.adapted t).mono (𝒢.le t) le_rfl).stronglyMeasurable) s) P)
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X Y_inf : ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    (hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True α) α T σ σ' X Y_inf)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : t ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ normalizedError n α (X_n n) X (etaGridNN n t) ω)
      atTop
      (fun p : Ω × Ω' ↦ kappa1 α * σ (X t p.1) * Z p.2 + Y_inf t p.1)
      (fun _ ↦ P) (P.prod P') := by
  have hpair := tendstoInDistribution_pair_termA_etaGrid_errorRemY1 hW hcW hB hcB hInd
    hα_lo hα_hi T X₀ hσ hσ' hβ0 hβ1 hσ'_hol hX_n hX hY_inf ht_pos ht_le hZ
  let addVec : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) := fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ p.1 + p.2
  have haddVec : Continuous addVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_fst.add continuous_snd)
  have hsum_dist :
      TendstoInDistribution
        (fun n ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          termA hW n α σ (X_n n) (etaGridNN n t) ω + errorRemY1 hW n α σ (X_n n) X t ω)
        atTop
        (fun p : Ω × Ω' ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          kappa1 α * σ (X t p.1) * Z p.2 + Y_inf t p.1)
        (fun _ ↦ P) (P.prod P') := by
    simpa only [addVec, Function.comp_def] using hpair.continuous_comp haddVec
  obtain ⟨_, _, hbd_A⟩ := memLp_and_bdd_termA_sub_tildeA hW hcW hα_lo hα_hi hσ hX_n hX
  have hae_diff (n : ℕ) (hn : 1 ≤ n) :
      (fun ω ↦ normalizedError n α (X_n n) X (etaGridNN n t) ω -
          (termA hW n α σ (X_n n) (etaGridNN n t) ω + errorRemY1 hW n α σ (X_n n) X t ω)) =ᵐ[P]
        fun ω ↦ errorRemY1 hW n α σ (X_n n) X (etaGridNN n t) ω -
          errorRemY1 hW n α σ (X_n n) X t ω := by
    have hle : etaGridNN n t ≤ T := (etaGridNN_le hn t).trans ht_le
    filter_upwards [normalizedError_eq_termA_add_errorRemY1_ae hW hcW hn hα_lo hα_hi hσ
      (hX_n hn) hX hle] with ω hω
    rw [hω]; ring
  have hnorm_lp (n : ℕ) (hn : 1 ≤ n) (s : ℝ≥0) (hs : s ≤ T) :
      MemLp (normalizedError n α (X_n n) X s) 2 P := by
    have heq : normalizedError n α (X_n n) X s =
        fun ω ↦ (n : ℝ) ^ (α + 1 / 2) * (X_n n s ω - X s ω) := funext fun _ ↦ normalizedError_def ..
    rw [heq]
    exact (((hX_n hn).memLp_two s hs).sub (hX.memLp_two s hs)).const_mul _
  have hrem_lp (n : ℕ) (hn : 1 ≤ n) (s : ℝ≥0) (hs : s ≤ T) :
      MemLp (errorRemY1 hW n α σ (X_n n) X s) 2 P := by
    have hsub_lp : MemLp (fun ω ↦ normalizedError n α (X_n n) X s ω -
        termA hW n α σ (X_n n) s ω) 2 P :=
      (hnorm_lp n hn s hs).sub (hbd_A hn s hs).1
    refine hsub_lp.ae_eq ?_
    filter_upwards [normalizedError_eq_termA_add_errorRemY1_ae hW hcW hn hα_lo hα_hi hσ
      (hX_n hn) hX hs] with ω hω
    rw [hω]; ring
  have hZ_m (n : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        normalizedError n α (X_n n) X (etaGridNN n t) ω) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun _ ↦ aemeasurable_normalizedError_etaGrid hα_lo hX_n hX n t)
  have hdiff_lp :
      ∀ᶠ n in atTop, ∀ i : Fin 1, MemLp (fun ω ↦
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          normalizedError n α (X_n n) X (etaGridNN n t) ω).ofLp i -
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          termA hW n α σ (X_n n) (etaGridNN n t) ω + errorRemY1 hW n α σ (X_n n) X t ω).ofLp i)
        2 P := by
    filter_upwards [eventually_ge_atTop 1] with n hn _
    have hle : etaGridNN n t ≤ T := (etaGridNN_le hn t).trans ht_le
    exact ((hrem_lp n hn _ hle).sub (hrem_lp n hn t ht_le)).ae_eq (hae_diff n hn).symm
  have hdiff_lim (i : Fin 1) :
      Tendsto (fun n ↦ ∫ ω,
        ((WithLp.toLp 2 fun _ : Fin 1 ↦
          normalizedError n α (X_n n) X (etaGridNN n t) ω).ofLp i -
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          termA hW n α σ (X_n n) (etaGridNN n t) ω + errorRemY1 hW n α σ (X_n n) X t ω).ofLp i) ^ 2
        ∂P) atTop (𝓝 0) := by
    have hgrid := tendsto_integral_sq_errorRemY1_etaGrid_sub hW hcW hα_lo hα_hi T X₀ hσ hσ'
      hβ0 hβ1 hσ'_hol hX_n hX ht_le
    refine hgrid.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_congr_ae ((hae_diff n hn).symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hvec := tendstoInDistribution_of_L2_sub_tendsto hsum_dist hZ_m hdiff_lp hdiff_lim
  let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v.ofLp 0
  have hproj0 : Continuous proj0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  simpa only [proj0, Function.comp_def, WithLp.ofLp_toLp] using hvec.continuous_comp hproj0

end JointResults

end Papers.arxiv_2203_02460
