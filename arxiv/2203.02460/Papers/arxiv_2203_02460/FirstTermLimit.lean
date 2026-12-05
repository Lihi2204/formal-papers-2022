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

public import Papers.arxiv_2203_02460.FirstTerm
public import PaperLib.Probability.CentralLimitTheorem.StableConvergence
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Singular First Term Limit: Boundary Disproof, Stable CLT, and Non-Convergence Remark

Formalizes `Proposition first_term` (`main.tex:455–509`) and the un-discretized Remark
(`main.tex:514–520`) for `N^{n,1}` and `\widetilde{A}^n` in `arXiv:2203.02460v1`:

1. **Boundary refutation at $t = 0$**: `N_n_1_etaGrid_zero_ae`,
   `tildeA_firstTerm_etaGrid_zero_ae`, and `not_first_term_at_zero` show that at $t = 0$ the
   literal claim of Proposition 4.3 fails because $\widetilde{A}^n_{\eta_n(0)} = 0$ a.s.
   whereas $\kappa_1 \sigma(X_0) Z_0$ is nondegenerate Gaussian whenever $\sigma(X_0) \ne 0$.
2. **Repaired Proposition 4.3 on $(0, T]$**: `tendstoStablyKernel_vec_N_n_1_etaGrid`,
   `tendstoStablyKernel_vec_tildeA_etaGrid`, and `tendstoInDistribution_vec_tildeA_etaGrid` prove
   joint $\mathcal{F}^W_T$-stable convergence and joint convergence in distribution of
   $(\widetilde{A}^n_{\eta_n(t_i)})$ for finite evaluation times $t_i \in (0, T]$.
3. **Un-discretized Remark and non-convergence**: `variance_N_n_1_eq`,
   `not_tendsto_variance_N_n_1_half`, and `not_tendstoInDistribution_N_n_1_half` prove the exact
   variance identity of the Remark and disprove both variance convergence and convergence in
   distribution of $N^{n,1}_{1/2}$ for $\alpha = 1/4$.

## Main declarations

* `Papers.arxiv_2203_02460.N_n_1_etaGrid_zero_ae`,
  `Papers.arxiv_2203_02460.tildeA_firstTerm_etaGrid_zero_ae`,
  `Papers.arxiv_2203_02460.not_first_term_at_zero`: boundary degeneracy and counterexample at
  $t = 0$.
* `Papers.arxiv_2203_02460.tendstoStablyKernel_vec_N_n_1_etaGrid`,
  `Papers.arxiv_2203_02460.tendstoStablyKernel_vec_tildeA_etaGrid`,
  `Papers.arxiv_2203_02460.tendstoInDistribution_vec_tildeA_etaGrid`: joint stable and
  distributional limits on $(0, T]$.
* `Papers.arxiv_2203_02460.variance_N_n_1_eq`,
  `Papers.arxiv_2203_02460.not_tendsto_variance_N_n_1_half`,
  `Papers.arxiv_2203_02460.not_tendstoInDistribution_N_n_1_half`: exact un-discretized variance
  formula and counterexamples showing $N^{n,1}_{1/2}$ diverges in $L^2$ and in distribution at
  $\alpha = 1/4$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - Section 4.2 Proposition 4.3 (`L455–509`): `not_first_term_at_zero` (boundary
    refutation at $t = 0$), `tendstoStablyKernel_vec_N_n_1_etaGrid`,
    `tendstoStablyKernel_vec_tildeA_etaGrid`, `tendstoInDistribution_vec_tildeA_etaGrid` (repaired
    formulation on $(0, T]$).
  - Section 4.2 `Remark` (`L514–520`): `variance_N_n_1_eq`, `not_tendsto_variance_N_n_1_half`,
    `not_tendstoInDistribution_N_n_1_half`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 0. Shared integration and matrix helpers -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ s ∈ Ioo a b, f s = g s) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegral_eq_zero_of_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, f s = 0) :
    ∫ s in a..b, f s = 0 := by
  rw [intervalIntegral_congr_Ioo hab hf, intervalIntegral.integral_zero]

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hfg : ∀ s ∈ Ioo a b, g s = f s) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hg).congr_fun hfg
      measurableSet_Ioo)

private lemma tendsto_linear_atTop {a : ℕ} (ha : 0 < a) (b : ℕ) :
    Tendsto (fun m : ℕ ↦ a * m + b) atTop atTop :=
  tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun m hm ↦ by nlinarith⟩

/-! ### 1. Boundary degeneracy at `t = 0` and counterexample -/

private lemma brownianIntegrable_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨stronglyMeasurable_const, fun T ↦ ?_⟩
  have h0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext p; rfl
  rw [h0]
  exact MemLp.zero

/-- At $t = 0$, $N^{n,1}_{\eta_n(0)} = 0$ almost surely. -/
theorem N_n_1_etaGrid_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (n : ℕ) (α : ℝ) :
    N_n_1 hW n α (etaGridNN n 0) =ᵐ[P] 0 := by
  have hker :
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < ((0 : ℝ≥0) : ℝ) then psi1 n α (s : ℝ) ((0 : ℝ≥0) : ℝ) else 0) = 0 := by
    ext s _
    simp [not_lt.mpr s.coe_nonneg]
  have hz := hW.itoIntegral_zero_ae_eq hc brownianIntegrable_zero
  filter_upwards [hz] with ω hω
  rw [N_n_1_apply, etaGridNN_zero, hker]
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, mul_zero]

/-- At $t = 0$, $\widetilde{A}^n_{\eta_n(0)} = 0$ almost surely. -/
theorem tildeA_firstTerm_etaGrid_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    tildeA_firstTerm hW n α σ X (etaGridNN n 0) =ᵐ[P] 0 := by
  filter_upwards [N_n_1_etaGrid_zero_ae hW hc n α] with ω hω
  rw [tildeA_firstTerm_apply, hω, Pi.zero_apply, mul_zero]

/-- **Boundary counterexample at $t = 0$**: for $\alpha = 1/4$, $T = 1$, $X_0 = 1$, and
$\sigma \equiv 1$, there is an a.s.-continuous solution $X$ of `\eqref{volterra}` on canonical
Wiener space for which $\widetilde{A}^n_{\eta_n(0)} = 0$ a.s. does not converge in distribution to
$\kappa_1(1/4)\,\sigma(X_0) Z_0$. -/
theorem not_first_term_at_zero :
    ∃ X : ℝ≥0 → SingleWienerSpace → ℝ,
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (Z₀ : Ω₀ → ℝ), HasLaw Z₀ (gaussianReal 0 1) P₀ →
        ¬ TendstoInDistribution
            (fun n ↦ tildeA_firstTerm isFilteredPreBrownianReal_singleGluedWiener n (1 / 4)
              (fun _ ↦ 1) X (etaGridNN n 0))
            atTop
            (fun p : SingleWienerSpace × Ω₀ ↦
              kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2)
            (fun _ ↦ stdWienerInfinitePi) (stdWienerInfinitePi.prod P₀) := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, hX_sol, hX_cont⟩ := exists_isVolterraSolution
    isFilteredPreBrownianReal_singleGluedWiener hc (α := 1 / 4) (by norm_num) (by norm_num) 1 1
    (LipschitzWith.const (1 : ℝ))
  refine ⟨X, hX_sol, hX_cont, fun {Ω₀} _ P₀ _ Z₀ hZ₀ htd ↦ ?_⟩
  have hmap_lhs (n : ℕ) :
      stdWienerInfinitePi.map
        (tildeA_firstTerm isFilteredPreBrownianReal_singleGluedWiener n (1 / 4)
          (fun _ ↦ 1) X (etaGridNN n 0)) = Measure.dirac 0 := by
    rw [Measure.map_congr (tildeA_firstTerm_etaGrid_zero_ae
      isFilteredPreBrownianReal_singleGluedWiener hc n (1 / 4) (fun _ ↦ 1) X)]
    exact (Measure.map_const stdWienerInfinitePi 0).trans (by simp)
  let v₀ : ℝ≥0 := ⟨(kappa1 (1 / 4)) ^ 2, sq_nonneg _⟩
  have hmap_rhs :
      (stdWienerInfinitePi.prod P₀).map
          (fun p : SingleWienerSpace × Ω₀ ↦
            kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2) =
        gaussianReal 0 v₀ := by
    let Z₀' : Ω₀ → ℝ := hZ₀.aemeasurable.mk Z₀
    have hZ₀_meas : Measurable Z₀' := hZ₀.aemeasurable.measurable_mk
    have hZ₀_ae : Z₀ =ᵐ[P₀] Z₀' := hZ₀.aemeasurable.ae_eq_mk
    have hfn :
        (fun p : SingleWienerSpace × Ω₀ ↦
          kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2) =ᵐ[
            stdWienerInfinitePi.prod P₀]
        (fun z : ℝ ↦ kappa1 (1 / 4) * z) ∘ (Z₀' ∘ Prod.snd) := by
      filter_upwards [MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hZ₀_ae]
        with p hp
      simp only [Function.comp_apply, mul_one]
      rw [hp]
    have hZ₀'_eq : P₀.map Z₀' = gaussianReal 0 1 :=
      (Measure.map_congr hZ₀_ae.symm).trans hZ₀.map_eq
    rw [Measure.map_congr hfn,
      ← Measure.map_map (continuous_const_mul (kappa1 (1 / 4))).measurable
        (hZ₀_meas.comp measurable_snd),
      ← Measure.map_map hZ₀_meas measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, hZ₀'_eq, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
  have ht_const :
      Tendsto (fun _ : ℕ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure)
        atTop (𝓝 (gaussianReal 0 v₀).toProbabilityMeasure) := by
    refine (htd.tendsto.congr' (.of_forall fun n ↦ ?_)).trans_eq ?_
    · apply ProbabilityMeasure.toMeasure_injective
      exact hmap_lhs n
    · refine congrArg 𝓝 (ProbabilityMeasure.toMeasure_injective ?_)
      exact hmap_rhs
  have hpm_eq :
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure = (gaussianReal 0 v₀).toProbabilityMeasure :=
    tendsto_nhds_unique tendsto_const_nhds ht_const
  have heq_meas : Measure.dirac (0 : ℝ) = gaussianReal 0 v₀ := by
    exact congrArg ProbabilityMeasure.toMeasure hpm_eq
  have hk_pos : 0 < kappa1 (1 / 4) := kappa1_pos (by norm_num) (by norm_num) (by norm_num)
  have hv_ne : v₀ ≠ 0 := by
    intro h
    have hv_sq : (kappa1 (1 / 4)) ^ 2 = 0 := congrArg (Subtype.val : ℝ≥0 → ℝ) h
    nlinarith [sq_pos_of_pos hk_pos]
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) heq_meas
  have _ : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv_ne
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0), measure_singleton] at h0
  exact one_ne_zero h0

/-! ### 2. Joint stable convergence and distributional limit on `(0, T]` -/

private lemma psi1_kernel_brownianIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (u : ℝ≥0) :
    BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0) := by
  let f : ℝ → ℝ := fun s ↦ if s < (u : ℝ) then psi1 n α s (u : ℝ) else 0
  have hf_meas : Measurable f :=
    (measurable_psi1 n α (u : ℝ)).ite measurableSet_Iio measurable_const
  have hf_zero : ∀ s : ℝ, (u : ℝ) ≤ s → f s = 0 := fun s hs ↦ by
    simp [f, not_lt.mpr hs]
  have hf_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 (u : ℝ) := by
    by_cases hn : n = 0
    · subst hn
      have hdom : IntervalIntegrable
          (fun s ↦ 2 * ((u : ℝ) ^ α) ^ 2 + 2 * ((u : ℝ) - s) ^ (2 * α)) volume 0 (u : ℝ) :=
        intervalIntegrable_const.add
          ((TauCeti.intervalIntegrable_sub_rpow (by linarith) 0 (u : ℝ)).const_mul 2)
      have hfun_int :
          IntervalIntegrable (fun s ↦ ((u : ℝ) ^ α - ((u : ℝ) - s) ^ α) ^ 2) volume 0 (u : ℝ) := by
        refine hdom.mono_fun' ?_ ?_
        · exact ((measurable_const.sub
            ((measurable_const.sub measurable_id).pow_const α)).pow_const 2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
          rw [uIoc_of_le u.coe_nonneg] at hs
          have hus : 0 ≤ (u : ℝ) - s := sub_nonneg.mpr hs.2
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm 2 α, Real.rpow_mul hus,
            Real.rpow_two]
          nlinarith [sq_nonneg ((u : ℝ) ^ α + ((u : ℝ) - s) ^ α)]
      refine intervalIntegrable_congr_Ioo u.coe_nonneg hfun_int fun s hs ↦ ?_
      simp [f, hs.2, psi1_def]
    · exact intervalIntegrable_congr_Ioo u.coe_nonneg
        (intervalIntegrable_psi1_sq (Nat.pos_of_ne_zero hn) hα_lo u.coe_nonneg)
        fun s hs ↦ by simp [f, hs.2]
  have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ continuous_const
  have h1_le : ∀ (s : ℝ≥0) (_ : s ∈ Ioc 0 u),
      (eLpNorm (fun _ : Ω ↦ (1 : ℝ)) (2 * 1 : ℕ) P).toReal ≤ 1 := fun _ _ ↦ by
    rw [show ((2 * 1 : ℕ) : ℝ≥0∞) = 2 by norm_num,
      eLpNorm_const (1 : ℝ) two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  simpa only [mul_one] using brownianIntegrable_kernel_mul_const (ℱ := ℱ) (P := P) (t := u)
    hf_meas hf_zero h1_pred (k := 1) le_rfl (fun _ _ ↦ memLp_const (1 : ℝ)) (M := 1) h1_le hf_int

private lemma itoIntegral_psi1_etaGrid_eq_N_n_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {t T : ℝ≥0} (ht : t ≤ T) :
    hW.itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < (etaGridNN n t : ℝ) then
          (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (etaGridNN n t : ℝ)
        else 0) T =ᵐ[P] N_n_1 hW n α (etaGridNN n t) := by
  let u := etaGridNN n t
  have hK := psi1_kernel_brownianIntegrable (ℱ := ℱ) (P := P) (n := n) hα_lo u
  have hH_eq :
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < (u : ℝ) then (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (u : ℝ) else 0) =
      fun (s : ℝ≥0) _ ↦ (n : ℝ) ^ (α + 1 / 2) *
        (if (s : ℝ) < (u : ℝ) then psi1 n α (s : ℝ) (u : ℝ) else 0) := by
    ext s _; split_ifs <;> simp
  have hH : BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if (s : ℝ) < (u : ℝ) then (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (u : ℝ) else 0) := by
    rw [hH_eq]
    exact hK.const_mul _
  have hcut :
      (fun (s : ℝ≥0) (_ : Ω) ↦
        if s ≤ u then
          (if (s : ℝ) < (u : ℝ) then (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (u : ℝ) else 0)
        else 0) =
      fun (s : ℝ≥0) _ ↦
        if (s : ℝ) < (u : ℝ) then (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (u : ℝ) else 0 := by
    ext s _
    by_cases hsu : s ≤ u
    · simp [hsu]
    · have hs_ge : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast (lt_of_not_ge hsu).le
      simp [hsu, not_lt.mpr hs_ge]
  have hstop := (hW.itoIntegral_indicator_Iic_indist hc hH u).ae_eq_eval T
  rw [hcut, min_eq_right ((etaGridNN_le hn t).trans ht)] at hstop
  have hmul := (hW.itoIntegral_const_mul_indist hc hK ((n : ℝ) ^ (α + 1 / 2))).ae_eq_eval u
  rw [← hH_eq] at hmul
  filter_upwards [hstop, hmul] with ω hs hm
  rw [hs, hm, N_n_1_apply]

private lemma unitCov_posSemidef {ι : Type*} [Finite ι] (t : ι → ℝ≥0) :
    (Matrix.of fun i j : ι ↦ if t i = t j then (1 : ℝ) else 0).PosSemidef := by
  let _ := Fintype.ofFinite ι
  classical
  have hM_eq :
      (Matrix.of fun i j : ι ↦ if t i = t j then (1 : ℝ) else 0) =
        ∑ c ∈ Finset.univ.image t,
          Matrix.vecMulVec (fun i : ι ↦ if t i = c then (1 : ℝ) else 0)
            (star fun i : ι ↦ if t i = c then (1 : ℝ) else 0) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial]
    by_cases hij : t i = t j
    · rw [Finset.sum_eq_single (t i)]
      · simp [hij]
      · intro c _ hci; simp [Ne.symm hci]
      · intro hni; exact absurd (Finset.mem_image_of_mem t (Finset.mem_univ i)) hni
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hci : t i = c
      · simp [show t j ≠ c from fun h ↦ hij (hci.trans h.symm)]
      · simp [hci]
  rw [hM_eq]
  exact Finset.sum_induction _ (fun (A : Matrix ι ι ℝ) ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun c _ ↦
    Matrix.posSemidef_vecMulVec_self_star _

private lemma tendstoInMeasure_const_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    TendstoInMeasure P (fun n _ ↦ f n) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [Metric.tendsto_nhds] at hf
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
  filter_upwards [hf ε hε] with n hn
  symm
  refine measure_eq_zero_iff_ae_notMem.mpr (.of_forall fun ω ↦ ?_)
  simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← Real.dist_eq, not_le] using hn

/-- Joint $\mathcal{F}^W_T$-stable convergence of $(N^{n,1}_{\eta_n(t_i)})$ for finite
evaluation times $t_i \in (0, T]$ (`Proposition first_term`, `main.tex:455–509`). -/
theorem tendstoStablyKernel_vec_N_n_1_etaGrid
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) {t : ι → ℝ≥0} (ht_pos : ∀ i, 0 < t i) (ht_le : ∀ i, t i ≤ T) :
    TendstoStablyKernel
      (fun n ω ↦ WithLp.toLp 2 fun i ↦ N_n_1 hW n α (etaGridNN n (t i)) ω)
      atTop
      (fun _ ↦ multivariateGaussian 0
        ((kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0))
      (Filtration.natural W
        (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable) T)
      P := by
  let S_lim : Matrix ι ι ℝ :=
    (kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0
  let H : ℕ → ι → ℝ≥0 → Ω → ℝ := fun n i s _ ↦
    if (s : ℝ) < (etaGridNN n (t i) : ℝ) then
      (n : ℝ) ^ (α + 1 / 2) * psi1 n α (s : ℝ) (etaGridNN n (t i) : ℝ)
    else 0
  have hH_bi (n : ℕ) (i : ι) : BrownianIntegrable ℱ P (H n i) := by
    have hK := psi1_kernel_brownianIntegrable (ℱ := ℱ) (P := P) (n := n) hα_lo (etaGridNN n (t i))
    have heq : H n i = fun (s : ℝ≥0) _ ↦ (n : ℝ) ^ (α + 1 / 2) *
        (if (s : ℝ) < (etaGridNN n (t i) : ℝ) then
          psi1 n α (s : ℝ) (etaGridNN n (t i) : ℝ) else 0) := by
      ext s _; dsimp only [H]; split_ifs <;> simp
    rw [heq]
    exact hK.const_mul _
  have hcov : ∀ i j : ι, TendstoInMeasure P
      (fun n ω ↦ itoCovariation (H n i) (H n j) T ω) atTop (fun _ ↦ S_lim i j) := by
    intro i j
    let f : ℕ → ι → ℝ → ℝ := fun n k s ↦
      if s < etaGrid n (t k : ℝ) then
        (n : ℝ) ^ (α + 1 / 2) * psi1 n α s (etaGrid n (t k : ℝ))
      else 0
    have hf_meas (n : ℕ) (k : ι) : Measurable (f n k) :=
      (measurable_const.mul (measurable_psi1 n α _)).ite measurableSet_Iio measurable_const
    have heq_cov (n : ℕ) (ω : Ω) :
        itoCovariation (H n i) (H n j) T ω = ∫ s in (0 : ℝ)..(T : ℝ), f n i s * f n j s := by
      rw [itoCovariation_apply]
      have heq_fn : (fun s : ℝ≥0 ↦ H n i s ω * H n j s ω) =
          fun s : ℝ≥0 ↦ (f n i * f n j) (s : ℝ) := by
        ext s; simp [H, f]
      rw [heq_fn, setIntegral_Ioc_nnvolume_eq_interval T ((hf_meas n i).mul (hf_meas n j))]; rfl
    simp_rw [heq_cov]
    refine tendstoInMeasure_const_of_tendsto ?_
    have hpow_eq : ∀ n : ℕ, 0 < n →
        ((n : ℝ) ^ (α + 1 / 2)) * ((n : ℝ) ^ (α + 1 / 2)) = (n : ℝ) ^ (2 * α + 1) :=
      fun n hn ↦ by rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; ring
    have hsplit_eq : ∀ n : ℕ, 0 < n → ∀ a b : ι, t a ≤ t b →
        ∫ s in (0 : ℝ)..(T : ℝ), f n a s * f n b s =
          (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..etaGrid n (t a : ℝ),
            psi1 n α s (etaGrid n (t a : ℝ)) * psi1 n α s (etaGrid n (t b : ℝ)) := by
      intro n hn a b hab
      let u := etaGrid n (t a : ℝ)
      let v := etaGrid n (t b : ℝ)
      have hu_nn : 0 ≤ u := etaGrid_nonneg n (t a : ℝ)
      have huv : u ≤ v := etaGrid_mono n (by exact_mod_cast hab)
      have hu_le : u ≤ (T : ℝ) := huv.trans
        ((etaGrid_le hn (t b).coe_nonneg).trans (by exact_mod_cast ht_le b))
      have hint_prod : IntervalIntegrable
          (fun s ↦ (n : ℝ) ^ (2 * α + 1) * (psi1 n α s u * psi1 n α s v)) volume 0 u := by
        have hi1 := intervalIntegrable_psi1_sq hn hα_lo hu_nn
        have hi2 := (intervalIntegrable_psi1_sq hn hα_lo (hu_nn.trans huv)).mono_set
          (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hu_nn, huv⟩)))
        refine ((hi1.add hi2).mono_fun'
          (((measurable_psi1 n α u).mul (measurable_psi1 n α v)).aestronglyMeasurable)
          ?_).const_mul _
        filter_upwards with s
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|psi1 n α s u| - |psi1 n α s v|), sq_abs (psi1 n α s u),
          sq_abs (psi1 n α s v)]
      have hcongr_head : ∀ s ∈ Ioo 0 u,
          (n : ℝ) ^ (2 * α + 1) * (psi1 n α s u * psi1 n α s v) = f n a s * f n b s := by
        intro s hs
        dsimp only [f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hs.2.trans_le huv) h), ← hpow_eq n hn]
        ring
      have hint_head := intervalIntegrable_congr_Ioo hu_nn hint_prod hcongr_head
      have hzero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume u (T : ℝ) :=
        intervalIntegrable_const
      have hint_tail : IntervalIntegrable (fun s ↦ f n a s * f n b s) volume u (T : ℝ) :=
        intervalIntegrable_congr_Ioo hu_le hzero fun s hs ↦ by
          dsimp only [f]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h.le), zero_mul]
      have htail0 : ∫ s in u..(T : ℝ), f n a s * f n b s = 0 :=
        intervalIntegral_eq_zero_of_Ioo hu_le fun s hs ↦ by
          dsimp only [f]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h.le), zero_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail, htail0, add_zero,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral_congr_Ioo hu_nn fun s hs ↦ (hcongr_head s hs).symm
    by_cases hij : t i = t j
    · rw [show S_lim i j = kappa1Sq α by simp [S_lim, hij]]
      refine (tendsto_integral_psi1_sq_etaGrid hα_lo hα_hi
        (by exact_mod_cast ht_pos i)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hsplit_eq n hn i j (le_of_eq hij), hij]
      congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ sq _
    · rw [show S_lim i j = 0 by simp [S_lim, hij]]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine (tendsto_integral_psi1_etaGrid_mul hα_lo hα_hi (t i).coe_nonneg
          (by exact_mod_cast hlt)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (hsplit_eq n hn i j hlt.le).symm
      · refine (tendsto_integral_psi1_etaGrid_mul hα_lo hα_hi (t j).coe_nonneg
          (by exact_mod_cast hgt)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        calc (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..etaGrid n (t j : ℝ),
                psi1 n α s (etaGrid n (t j : ℝ)) * psi1 n α s (etaGrid n (t i : ℝ))
            = ∫ s in (0 : ℝ)..(T : ℝ), f n j s * f n i s := (hsplit_eq n hn j i hgt.le).symm
          _ = ∫ s in (0 : ℝ)..(T : ℝ), f n i s * f n j s :=
              intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hcovW : ∀ (i : ι), ∀ s ≤ T,
      TendstoInMeasure P (fun n ω ↦ itoCovariation (H n i) 1 s ω) atTop 0 := by
    intro i s _
    let f : ℕ → ℝ → ℝ := fun n r ↦
      if r < etaGrid n (t i : ℝ) then
        (n : ℝ) ^ (α + 1 / 2) * psi1 n α r (etaGrid n (t i : ℝ))
      else 0
    have hf_meas (n : ℕ) : Measurable (f n) :=
      (measurable_const.mul (measurable_psi1 n α _)).ite measurableSet_Iio measurable_const
    have heq_cov (n : ℕ) (ω : Ω) :
        itoCovariation (H n i) 1 s ω = ∫ r in (0 : ℝ)..(s : ℝ), f n r := by
      rw [itoCovariation_apply]
      have heq_fn : (fun r : ℝ≥0 ↦ H n i r ω * (1 : ℝ≥0 → Ω → ℝ) r ω) =
          fun r : ℝ≥0 ↦ f n (r : ℝ) := by ext r; simp [H, f]
      rw [heq_fn, setIntegral_Ioc_nnvolume_eq_interval s (hf_meas n)]
    simp_rw [heq_cov]
    refine tendstoInMeasure_const_of_tendsto ?_
    refine (tendsto_integral_psi1_etaGrid hα_lo hα_hi (t i).coe_nonneg s.coe_nonneg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let u := etaGrid n (t i : ℝ)
    let m := min (s : ℝ) u
    have hm_nn : 0 ≤ m := le_min s.coe_nonneg (etaGrid_nonneg n (t i : ℝ))
    have hm_le_s : m ≤ (s : ℝ) := min_le_left _ _
    have hm_le_u : m ≤ u := min_le_right _ _
    have hu_le_of_mem : ∀ r ∈ Ioo m (s : ℝ), u ≤ r := fun r hr ↦ by
      by_cases hsu : (s : ℝ) ≤ u
      · linarith [min_eq_left hsu, hr.1, hr.2]
      · linarith [min_eq_right (le_of_not_ge hsu), hr.1]
    have habs : IntervalIntegrable (fun r ↦ (n : ℝ) ^ (α + 1 / 2) * psi1 n α r u)
        volume 0 m := by
      have hsq := (intervalIntegrable_psi1_sq hn hα_lo (etaGrid_nonneg n (t i : ℝ))).mono_set
        (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hm_nn, hm_le_u⟩)))
      refine (((intervalIntegrable_const (c := (1 : ℝ))).add hsq).mono_fun'
        ((measurable_psi1 n α u).aestronglyMeasurable) ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r _
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|psi1 n α r u| - 1), sq_abs (psi1 n α r u)]
    have hint_head : IntervalIntegrable (f n) volume 0 m :=
      intervalIntegrable_congr_Ioo hm_nn habs fun r hr ↦ by
        dsimp only [f]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans_le hm_le_u) h).symm
    have hzero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume m (s : ℝ) :=
      intervalIntegrable_const
    have hint_tail : IntervalIntegrable (f n) volume m (s : ℝ) :=
      intervalIntegrable_congr_Ioo hm_le_s hzero fun r hr ↦ by
        dsimp only [f]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (hu_le_of_mem r hr) (not_le.mpr h)).symm
    have htail0 : ∫ r in m..(s : ℝ), f n r = 0 :=
      intervalIntegral_eq_zero_of_Ioo hm_le_s fun r hr ↦ by
        dsimp only [f]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hu_le_of_mem r hr) (not_le.mpr h)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail, htail0, add_zero,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral_congr_Ioo hm_nn fun r hr ↦ by
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans_le hm_le_u) h]
  have hst := tendstoStablyKernel_vec_itoIntegral_of_covariation_tendsto hW hc hH_bi T
    measurable_const (fun _ ↦ (unitCov_posSemidef t).smul (kappa1Sq_nonneg α)) hcov hcovW
  have hY_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i ↦ N_n_1 hW n α (etaGridNN n (t i)) ω) P := by
    refine ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun i ↦ ?_)).aemeasurable
    have hKi := psi1_kernel_brownianIntegrable (ℱ := ℱ) (P := P) (n := n) hα_lo (etaGridNN n (t i))
    have hI_meas : Measurable (hW.itoIntegral
        (fun s _ ↦ if (s : ℝ) < (etaGridNN n (t i) : ℝ) then
          psi1 n α (s : ℝ) (etaGridNN n (t i) : ℝ) else 0) (etaGridNN n (t i))) :=
      (((hW.isStronglyPredictable_itoIntegral hc hKi).stronglyAdapted
        (etaGridNN n (t i))).mono (ℱ.le _)).measurable
    simpa only [N_n_1_def] using hI_meas.const_mul _
  refine hst.congr' hY_aem ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hall : ∀ᵐ ω ∂P, ∀ i : ι,
      hW.itoIntegral (H n i) T ω = N_n_1 hW n α (etaGridNN n (t i)) ω :=
    ae_all_iff.mpr fun i ↦ itoIntegral_psi1_etaGrid_eq_N_n_1 hW hc hn hα_lo (ht_le i)
  filter_upwards [hall] with ω hω
  ext i; exact hω i

private lemma predictable_mono {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] {ℱ₁ ℱ₂ : Filtration ι mΩ} (hle : ℱ₁ ≤ ℱ₂) :
    ℱ₁.predictable ≤ ℱ₂.predictable :=
  measurableSpace_le_predictable_of_measurableSet
    (fun _ hA ↦ measurableSet_predictable_singleton_bot_prod (hle ⊥ _ hA))
    (fun s _ hA ↦ measurableSet_predictable_Ioi_prod (hle s _ hA))

private lemma isVolterraSolution_mono_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} (hle : ℱ₁ ≤ ℱ₂)
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W P) (hW₂ : IsFilteredPreBrownianReal ℱ₂ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {X₀ : ℝ}
    {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ₁ P hW₁ α T X₀ σ X) :
    IsVolterraSolution ℱ₂ P hW₂ α T X₀ σ X := by
  obtain ⟨M, hM_le⟩ := hX.eLpNorm_two_bdd
  refine (isVolterraSolution_def ℱ₂ P hW₂ α T X₀ σ X).mpr
    ⟨hX.stronglyPredictable.mono (predictable_mono hle), hX.memLp_two, ⟨M, hM_le⟩,
      fun s hs ↦ ?_⟩
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hσ_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ₁ Z →
      IsStronglyPredictable ℱ₁ (fun r ω ↦ σ (Z r ω)) :=
    fun _ hZ ↦ isStronglyPredictable_comp_of_continuous hσ.continuous hZ
  have hσ_lip : ∀ (_ : ℝ≥0) (_ : Ω) x y, |σ x - σ y| ≤ (L : ℝ) * |x - y| :=
    fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y
  have hmb := fun (r : ℝ≥0) (hr : r ≤ s) ↦ memLp_b_of_memLp hσ_pred hσ_lip (k := 1) le_rfl
    hX.stronglyPredictable (h2_eq ▸ memLp_const (σ 0)) (h2_eq ▸ hX.memLp_two r (hr.trans hs))
  have hσ0_le : (eLpNorm (fun _ : Ω ↦ σ 0) (2 * 1 : ℕ) P).toReal ≤ |σ 0| := by
    rw [← h2_eq, eLpNorm_const (σ 0) two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hbi : BrownianIntegrable ℱ₁ P
      (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * σ (X r ω')) :=
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (s : ℝ))
      (fun r hr ↦ by simp [volterraKernel_def, not_lt.mpr hr]) (hσ_pred X hX.stronglyPredictable)
      (k := 1) le_rfl (fun r hr ↦ (hmb r hr.2).1) (M := |σ 0| + (L : ℝ) * M)
      (fun r hr ↦ (hmb r hr.2).2.trans (add_le_add hσ0_le
        (mul_le_mul_of_nonneg_left (by simpa only [← h2_eq] using hM_le r (hr.2.trans hs))
          L.coe_nonneg)))
      (intervalIntegrable_volterraKernel_sq hα_lo s.coe_nonneg)
  have hmono := (hW₁.itoIntegral_mono_filtration_indist hW₂ hle hc hbi).ae_eq_eval s
  filter_upwards [hX.eq_ae s hs, hmono] with ω hx hm
  rw [hx, hm]

/-- Joint $\mathcal{F}^W_T$-stable convergence of $(\widetilde{A}^n_{\eta_n(t_i)})$ for finite
evaluation times $t_i \in (0, T]$ (`Proposition first_term`, `main.tex:455–509`). -/
theorem tendstoStablyKernel_vec_tildeA_etaGrid
    {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ι → ℝ≥0} (ht_pos : ∀ i, 0 < t i) (ht_le : ∀ i, t i ≤ T) :
    ∃ X_nat : ℝ≥0 → Ω → ℝ,
      IsVolterraSolution
        (Filtration.natural W
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable))
        P
        (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable))
        α T X₀ σ X_nat ∧
      (∀ s ≤ T, X s =ᵐ[P] X_nat s) ∧
      TendstoStablyKernel
        (fun n ω ↦ WithLp.toLp 2 fun i ↦ tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω)
        atTop
        (fun ω ↦ (multivariateGaussian 0
          ((kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i))
        (Filtration.natural W
          (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable) T)
        P := by
  let hW_sm : ∀ s, StronglyMeasurable (W s) :=
    fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable
  let ℱ_nat := Filtration.natural W hW_sm
  let hW_nat := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW_sm
  have hle : ℱ_nat ≤ ℱ := (Filtration.natural_le_iff W hW_sm ℱ).mpr hW.adapted
  obtain ⟨X_nat, hX_nat, _⟩ := exists_isVolterraSolution hW_nat hc hα_lo hα_hi T X₀ hσ
  have hae : ∀ s ≤ T, X s =ᵐ[P] X_nat s := isVolterraSolution_ae_eq hW hc hα_lo hσ hX
    (isVolterraSolution_mono_filtration hle hW_nat hW hc hα_lo hσ hX_nat)
  refine ⟨X_nat, hX_nat, hae, ?_⟩
  let A : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦ Matrix.diagonal fun i ↦ σ (X (etaGridNN n (t i)) ω)
  let ALim : Ω → Matrix ι ι ℝ := fun ω ↦ Matrix.diagonal fun i ↦ σ (X_nat (t i) ω)
  have hA_aem (n : ℕ) : AEMeasurable (A n) P := by
    refine (Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦ ?_).aemeasurable
    by_cases hrc : r = c
    · subst hrc
      have hm : Measurable (fun ω ↦ σ (X (etaGridNN n (t r)) ω)) :=
        hσ.continuous.measurable.comp
          ((hX.stronglyPredictable.stronglyAdapted _).mono (ℱ.le _)).measurable
      simpa only [A, Matrix.diagonal_apply_eq] using hm
    · simpa only [A, Matrix.diagonal_apply_ne _ hrc] using measurable_const
  have hAL_meas : Measurable[ℱ_nat T] ALim := by
    refine @Measurable.of_eval _ _ _ (ℱ_nat T) _ _ fun r ↦
      @Measurable.of_eval _ _ _ (ℱ_nat T) _ _ fun c ↦ ?_
    by_cases hrc : r = c
    · subst hrc
      have hm : Measurable[ℱ_nat T] (fun ω ↦ σ (X_nat (t r) ω)) :=
        hσ.continuous.measurable.comp
          ((hX_nat.stronglyPredictable.stronglyAdapted (t r)).mono
            (ℱ_nat.mono (ht_le r))).measurable
      simpa only [ALim, Matrix.diagonal_apply_eq] using hm
    · simpa only [ALim, Matrix.diagonal_apply_ne _ hrc] using
        @measurable_const ℝ Ω _ (ℱ_nat T) (0 : ℝ)
  obtain ⟨C₂, hC₂_pos, hinc⟩ :=
    volterraSolution_increment_moment_le hW hc hα_lo hα_hi hσ hX (p := 2) le_rfl
  have hA_prob : ∀ (r c : ι) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω r c - ALim ω r c|}) atTop (𝓝 0) := by
    intro r c ε hε
    by_cases hrc : r ≠ c
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hemp : {ω : Ω | ε ≤ |A n ω r c - ALim ω r c|} = ∅ := by
        ext ω; simp [A, ALim, Matrix.diagonal_apply_ne _ hrc, hε.not_ge]
      simp [hemp]
    · push Not at hrc
      subst hrc
      let δ : ℝ := ε / ((L : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      have hpow_lim' :
          Tendsto (fun n : ℕ ↦ C₂ * ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2)) / δ ^ 2) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hp : 0 < 2 * (α + 1 / 2) := by linarith
        have hrp : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2))) atTop (𝓝 0) := by
          have hc0 : Continuous (fun x : ℝ ↦ x ^ (2 * (α + 1 / 2))) :=
            continuous_id.rpow_const fun _ ↦ Or.inr hp.le
          have h0 : (0 : ℝ) ^ (2 * (α + 1 / 2)) = 0 := Real.zero_rpow hp.ne'
          simpa only [Function.comp_def, h0] using (hc0.continuousAt (x := 0)).tendsto.comp hinv
        simpa using (tendsto_const_nhds.mul hrp).div_const (δ ^ 2)
      refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow_lim'
      filter_upwards [eventually_ge_atTop 1] with n hn
      let f : Ω → ℝ := fun ω ↦ |X (t r) ω - X (etaGridNN n (t r)) ω| ^ 2
      have hf_int : Integrable f P := by
        have hdiff : MemLp (fun ω ↦ X (t r) ω - X (etaGridNN n (t r)) ω) 2 P :=
          (hX.memLp_two (t r) (ht_le r)).sub
            (hX.memLp_two (etaGridNN n (t r)) ((etaGridNN_le hn (t r)).trans (ht_le r)))
        simp_rw [f, sq_abs]
        exact hdiff.integrable_sq
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        hf_int (δ ^ 2)
      have hsub_meas :
          P.real {ω | ε ≤ |A n ω r r - ALim ω r r|} ≤ P.real {ω | δ ^ 2 ≤ f ω} := by
        refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
        filter_upwards [hae (t r) (ht_le r)] with ω hω hεω
        simp only [A, ALim, Matrix.diagonal_apply_eq] at hεω ⊢
        rw [← hω] at hεω
        have hlip : |σ (X (etaGridNN n (t r)) ω) - σ (X (t r) ω)| ≤
            ((L : ℝ) + 1) * |X (t r) ω - X (etaGridNN n (t r)) ω| := by
          have h1 : |σ (X (etaGridNN n (t r)) ω) - σ (X (t r) ω)| ≤
              (L : ℝ) * |X (t r) ω - X (etaGridNN n (t r)) ω| := by
            rw [abs_sub_comm (X (t r) ω)]
            simpa only [Real.dist_eq] using hσ.dist_le_mul (X (etaGridNN n (t r)) ω) (X (t r) ω)
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        have hδ_le : δ ≤ |X (t r) ω - X (etaGridNN n (t r)) ω| := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
          exact (hεω.trans hlip).trans_eq (mul_comm _ _)
        exact pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have hdiff_le : |(t r : ℝ) - (etaGridNN n (t r) : ℝ)| ≤ (n : ℝ)⁻¹ := by
        rw [etaGridNN_coe, abs_of_nonneg (sub_nonneg.mpr (etaGrid_le hn (t r).coe_nonneg))]
        exact self_sub_etaGrid_le_inv hn (t r : ℝ)
      have hrpow_le :
          |(t r : ℝ) - (etaGridNN n (t r) : ℝ)| ^ (2 * (α + 1 / 2)) ≤
            ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2)) :=
        Real.rpow_le_rpow (abs_nonneg _) hdiff_le (by linarith)
      have hInt_le : ∫ ω, f ω ∂P ≤ C₂ * ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2)) := by
        have hmom := hinc (etaGridNN n (t r)) ((etaGridNN_le hn (t r)).trans (ht_le r))
          (t r) (ht_le r)
        simp only [f, ← Real.rpow_two]
        exact hmom.trans (mul_le_mul_of_nonneg_left hrpow_le hC₂_pos.le)
      calc P.real {ω | ε ≤ |A n ω r r - ALim ω r r|}
          ≤ P.real {ω | δ ^ 2 ≤ f ω} := hsub_meas
        _ ≤ (∫ ω, f ω ∂P) / δ ^ 2 := (le_div_iff₀' (sq_pos_of_pos hδ_pos)).mpr hmarkov
        _ ≤ C₂ * ((n : ℝ)⁻¹) ^ (2 * (α + 1 / 2)) / δ ^ 2 :=
            div_le_div_of_nonneg_right hInt_le (sq_nonneg δ)
  have hslut := (tendstoStablyKernel_vec_N_n_1_etaGrid hW hc hα_lo hα_hi T ht_pos
    ht_le).matrix_toEuclideanLin_of_tendstoInMeasure hA_aem hAL_meas hA_prob
  have hlin_lhs :
      (fun n ω ↦ (A n ω).toEuclideanLin
          (WithLp.toLp 2 fun i ↦ N_n_1 hW n α (etaGridNN n (t i)) ω)) =
      fun n ω ↦ WithLp.toLp 2 fun i ↦ tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω := by
    ext n ω i
    simp [A, tildeA_firstTerm_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
  have hlin_rhs :
      (fun ω ↦ (multivariateGaussian 0
          ((kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)).map
          (fun x ↦ (ALim ω).toEuclideanLin x)) =
      fun ω ↦ (multivariateGaussian 0
          ((kappa1Sq α) • Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i) := by
    ext ω s _
    congr 2; ext z i
    simp [ALim, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  simpa only [hlin_lhs, hlin_rhs] using hslut

/-- Joint convergence in distribution of $(\widetilde{A}^n_{\eta_n(t_i)})$ for finite evaluation
times $t_i \in (0, T]$ toward $(\kappa_1(\alpha) \sigma(X_{t_i}) Z_i)$ with $(Z_i)$ standard
Gaussian independent of $W$ (`Proposition first_term`, `main.tex:455–509`). -/
theorem tendstoInDistribution_vec_tildeA_etaGrid
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {t : ι → ℝ≥0} (ht_pos : ∀ i, 0 < t i) (ht_le : ∀ i, t i ≤ T)
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ι → Ω' → ℝ}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 fun i ↦ Z i ω')
      (multivariateGaussian 0 (Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0)) P') :
    TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun i ↦ tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω)
      atTop
      (fun p : Ω × Ω' ↦ WithLp.toLp 2 fun i ↦ kappa1 α * σ (X (t i) p.1) * Z i p.2)
      (fun _ ↦ P) (P.prod P') := by
  obtain ⟨X_nat, hX_nat, hae, hst⟩ :=
    tendstoStablyKernel_vec_tildeA_etaGrid hW hc hα_lo hα_hi T X₀ hσ hX ht_pos ht_le
  obtain ⟨hprob_bind, ht_prob⟩ := hst.tendsto_probabilityMeasure
  let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ if t i = t j then (1 : ℝ) else 0
  have hscale :
      (multivariateGaussian 0 M).map (fun z : EuclideanSpace ℝ ι ↦ kappa1 α • z) =
        multivariateGaussian 0 ((kappa1Sq α) • M) := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) (unitCov_posSemidef t) 0 (kappa1 α)
    have hsq : (kappa1 α) ^ 2 = kappa1Sq α := by
      rw [kappa1_def, Real.sq_sqrt (kappa1Sq_nonneg α)]
    simpa only [zero_add, smul_zero, hsq] using h1
  let Zvec : Ω' → EuclideanSpace ℝ ι := fun ω' ↦ WithLp.toLp 2 fun i ↦ Z i ω'
  let Z' : Ω' → EuclideanSpace ℝ ι := hZ.aemeasurable.mk Zvec
  have hZ'_meas : Measurable Z' := hZ.aemeasurable.measurable_mk
  have hZ'_ae : Zvec =ᵐ[P'] Z' := hZ.aemeasurable.ae_eq_mk
  have hXnat_meas (i : ι) : Measurable (X_nat (t i)) :=
    ((hX_nat.stronglyPredictable.stronglyAdapted (t i)).mono
      ((Filtration.natural W _).le _)).measurable
  let g_nat : Ω × Ω' → EuclideanSpace ℝ ι :=
    fun p ↦ WithLp.toLp 2 fun i ↦ kappa1 α * σ (X_nat (t i) p.1) * (Z' p.2).ofLp i
  let g_target : Ω × Ω' → EuclideanSpace ℝ ι :=
    fun p ↦ WithLp.toLp 2 fun i ↦ kappa1 α * σ (X (t i) p.1) * Z i p.2
  have hg_nat_meas : Measurable g_nat := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ ?_)
    have hm : Measurable (fun p : Ω × Ω' ↦
        kappa1 α * σ (X_nat (t i) p.1) * (Z' p.2).ofLp i) :=
      ((hσ.continuous.measurable.comp ((hXnat_meas i).comp measurable_fst)).const_mul
        (kappa1 α)).mul (((continuous_apply i).comp
          (PiLp.continuous_ofLp 2 _)).measurable.comp (hZ'_meas.comp measurable_snd))
    exact hm
  have h_ae_eq : g_nat =ᵐ[P.prod P'] g_target := by
    have hX_ae : ∀ᵐ ω ∂P, ∀ i : ι, X_nat (t i) ω = X (t i) ω :=
      ae_all_iff.mpr fun i ↦ (hae (t i) (ht_le i)).symm
    filter_upwards [MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hX_ae,
      MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hZ'_ae] with p hp1 hp2
    ext i
    simp only [g_nat, g_target]
    have hzi : (Z' p.2).ofLp i = Z i p.2 := by
      simpa [Zvec] using (congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hp2).symm
    rw [hp1 i, hzi]
  have hbind_eq :
      P.bind (fun ω ↦ (multivariateGaussian 0 ((kappa1Sq α) • M)).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i)) =
        (P.prod P').map g_target := by
    have hκ_eq (ω : Ω) :
        (multivariateGaussian 0 ((kappa1Sq α) • M)).map
            (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i) =
          P'.map (fun ω' ↦ g_nat (ω, ω')) := by
      have hf_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦
          WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i) :=
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦
          continuous_const.mul ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
      have hsm_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ kappa1 α • z) :=
        (continuous_const_smul (kappa1 α)).measurable
      have hZ'_map : P'.map Z' = multivariateGaussian 0 M :=
        (Measure.map_congr hZ'_ae.symm).trans hZ.map_eq
      rw [← hscale, Measure.map_map hf_cont.measurable hsm_meas, ← hZ'_map,
        Measure.map_map (hf_cont.measurable.comp hsm_meas) hZ'_meas]
      refine Measure.map_congr ?_
      filter_upwards with ω'
      ext i
      simp [g_nat, mul_assoc, mul_left_comm]
    have hbind_nat : P.bind (fun ω ↦ P'.map (fun ω' ↦ g_nat (ω, ω'))) = (P.prod P').map g_nat := by
      have hmeas_g : Measurable (fun ω ↦ P'.map (fun ω' ↦ g_nat (ω, ω'))) := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have heq_s : (fun ω ↦ (P'.map fun ω' ↦ g_nat (ω, ω')) s) =
            fun ω ↦ P' (Prod.mk ω ⁻¹' (g_nat ⁻¹' s)) := by
          ext ω
          have hmk : Measurable (fun ω' ↦ g_nat (ω, ω')) := hg_nat_meas.comp measurable_prodMk_left
          exact Measure.map_apply hmk hs
        rw [heq_s]
        exact measurable_measure_prodMk_left (hg_nat_meas hs)
      ext s hs
      rw [Measure.bind_apply hs hmeas_g.aemeasurable, Measure.map_apply hg_nat_meas hs,
        Measure.prod_apply (hg_nat_meas hs)]
      refine lintegral_congr fun ω ↦ ?_
      have hmk : Measurable (fun ω' ↦ g_nat (ω, ω')) := hg_nat_meas.comp measurable_prodMk_left
      exact Measure.map_apply hmk hs
    simp_rw [hκ_eq]
    exact hbind_nat.trans (Measure.map_congr h_ae_eq)
  have _ := hprob_bind
  refine ⟨hst.tendstoInDistribution.forall_aemeasurable, hg_nat_meas.aemeasurable.congr h_ae_eq, ?_⟩
  have hfn :
      (fun n ↦ (⟨P.map (fun ω ↦ WithLp.toLp 2 fun i ↦
          tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) =
      fun n ↦ (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦
        tildeA_firstTerm hW n α σ X (etaGridNN n (t i)) ω)).toProbabilityMeasure :=
    funext fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  have hlim :
      (⟨(P.prod P').map g_target, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι)) =
      (@Measure.toProbabilityMeasure _ _ (P.bind fun ω ↦
        (multivariateGaussian 0 ((kappa1Sq α) • M)).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ σ (X_nat (t i) ω) * z.ofLp i)) hprob_bind) :=
    ProbabilityMeasure.toMeasure_injective hbind_eq.symm
  rw [hfn, hlim]
  exact ht_prob

/-! ### 3. Un-discretized Remark and non-convergence of $N^{n,1}_{1/2}$ at $\alpha = 1/4$ -/

private lemma variance_N_n_1_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (t : ℝ≥0) :
    ∫ ω, (N_n_1 hW n α t ω) ^ 2 ∂P =
      (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
  let K : ℝ≥0 → Ω → ℝ :=
    fun s _ ↦ if (s : ℝ) < (t : ℝ) then psi1 n α (s : ℝ) (t : ℝ) else 0
  have hK : BrownianIntegrable ℱ P K := psi1_kernel_brownianIntegrable hα_lo t
  have heq :
      (fun ω ↦ (N_n_1 hW n α t ω) ^ 2) =
        fun ω ↦ ((n : ℝ) ^ (α + 1 / 2)) ^ 2 * (hW.itoIntegral K t ω) ^ 2 := by
    ext ω; rw [N_n_1_apply, mul_pow]
  have hpow : ((n : ℝ) ^ (α + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * α + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
  let g : ℝ → ℝ := fun s ↦ if s < (t : ℝ) then psi1 n α s (t : ℝ) ^ 2 else 0
  have hg_meas : Measurable g :=
    ((measurable_psi1 n α (t : ℝ)).pow_const 2).ite measurableSet_Iio measurable_const
  have hK_sq : (fun p : ℝ≥0 × Ω ↦ (K p.1 p.2) ^ 2) = fun p ↦ g (p.1 : ℝ) := by
    ext p; dsimp only [K, g]; split_ifs <;> simp
  have hint_prod : Integrable (fun p : ℝ≥0 × Ω ↦ g (p.1 : ℝ)) ((timeMeasure t).prod P) := by
    rw [← hK_sq]; exact (hK.memLp_timeMeasure t).integrable_sq
  have hint_g : ∫ p : ℝ≥0 × Ω, g (p.1 : ℝ) ∂((timeMeasure t).prod P) =
      ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
    rw [integral_prod _ hint_prod]
    simp_rw [integral_const, show P.real Set.univ = 1 by simp [Measure.real_def], one_smul,
      timeMeasure_def, ← nnvolume_def, setIntegral_Ioc_nnvolume_eq_interval t hg_meas]
    exact intervalIntegral_congr_Ioo t.coe_nonneg fun s hs ↦ by simp [g, hs.2]
  rw [heq, integral_const_mul, hW.integral_sq_itoIntegral hc hK t, hpow, hK_sq, hint_g]

private lemma n_sq_psi1_sq_eq {n : ℕ} (hn : 0 < n) {α t s : ℝ} {j : ℕ}
    (h_eta : etaGrid n s = (j : ℝ) / n) (hj : (j : ℝ) / n ≤ t) (hs : s ≤ t) :
    (n : ℝ) ^ (2 * α) * psi1 n α s t ^ 2 =
      (((n : ℝ) * t - (j : ℝ)) ^ α -
        ((n : ℝ) * t - (j : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_sq : (n : ℝ) ^ (2 * α) = ((n : ℝ) ^ α) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le, mul_comm α 2]
  have hmul1 : (n : ℝ) * (t - (j : ℝ) / n) = (n : ℝ) * t - (j : ℝ) := by
    field_simp [hn_pos.ne']
  have hmul2 : (n : ℝ) * (t - s) = (n : ℝ) * t - (j : ℝ) - ((n : ℝ) * s + -(j : ℝ)) := by ring
  rw [psi1_def, h_eta, hn_sq, ← mul_pow, mul_sub,
    ← Real.mul_rpow hn_pos.le (sub_nonneg.mpr hj),
    ← Real.mul_rpow hn_pos.le (sub_nonneg.mpr hs), hmul1, hmul2]

/-- Exact un-discretized variance formula from the Section 4.2 Remark (`main.tex:514–520`). -/
theorem variance_N_n_1_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (t : ℝ≥0) :
    ∫ ω, (N_n_1 hW n α t ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range (Nat.floor ((n : ℝ) * (t : ℝ)) + 1),
        ∫ y in (0 : ℝ)..min 1 ((n : ℝ) * (t : ℝ) - k),
          (((n : ℝ) * (t : ℝ) - k) ^ α - ((n : ℝ) * (t : ℝ) - k - y) ^ α) ^ 2 := by
  rw [variance_N_n_1_eq_integral hW hc hα_lo t]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := Nat.floor ((n : ℝ) * (t : ℝ))
  let a : ℝ := (M : ℝ) / n
  have ha_nn : 0 ≤ a := by positivity
  have ha_le : a ≤ (t : ℝ) := (div_le_iff₀ hn_pos).mpr
    ((Nat.floor_le (mul_nonneg hn_pos.le t.coe_nonneg)).trans_eq (mul_comm _ _))
  have ht_lt : (t : ℝ) < ((M + 1 : ℕ) : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos, mul_comm]; push_cast
    exact Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
  have hint_all : IntervalIntegrable (fun s ↦ psi1 n α s (t : ℝ) ^ 2) volume 0 (t : ℝ) :=
    intervalIntegrable_psi1_sq hn hα_lo t.coe_nonneg
  have hint_head : IntervalIntegrable (fun s ↦ psi1 n α s (t : ℝ) ^ 2) volume 0 a :=
    hint_all.mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, ha_le⟩)))
  have hint_tail : IntervalIntegrable (fun s ↦ psi1 n α s (t : ℝ) ^ 2) volume a (t : ℝ) :=
    hint_all.mono_set
      (uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha_nn, ha_le⟩)) Set.right_mem_uIcc)
  have hpow : (n : ℝ) ^ (2 * α + 1) = (n : ℝ) * (n : ℝ) ^ (2 * α) := by
    rw [add_comm (2 * α) 1, Real.rpow_add hn_pos, Real.rpow_one]
  have hhead_cells :
      (n : ℝ) ^ (2 * α + 1) * ∫ s in (0 : ℝ)..a, psi1 n α s (t : ℝ) ^ 2 =
        ∑ k ∈ Finset.range M,
          ∫ y in (0 : ℝ)..min 1 ((n : ℝ) * (t : ℝ) - k),
            (((n : ℝ) * (t : ℝ) - k) ^ α - ((n : ℝ) * (t : ℝ) - k - y) ^ α) ^ 2 := by
    have hsum_int :
        ∫ s in (0 : ℝ)..a, psi1 n α s (t : ℝ) ^ 2 =
          ∑ j ∈ Finset.range M,
            ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n), psi1 n α s (t : ℝ) ^ 2 := by
      have hmem : ∀ i ≤ M, ((i : ℝ) / n) ∈ Set.uIcc 0 a := fun i hi ↦ by
        rw [Set.uIcc_of_le ha_nn]
        exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hi) hn_pos.le⟩
      have hs := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun s ↦ psi1 n α s (t : ℝ) ^ 2) (a := fun i : ℕ ↦ (i : ℝ) / n) (n := M)
        fun i hi ↦ hint_head.mono_set (uIcc_subset_uIcc (hmem i hi.le) (hmem (i + 1) hi))
      simpa only [Nat.cast_zero, zero_div] using hs.symm
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j < M := Finset.mem_range.mp hj
    have hj1 : ((j : ℝ) / n) ≤ ((j + 1 : ℕ) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
    have hmin1 : min 1 ((n : ℝ) * (t : ℝ) - (j : ℝ)) = 1 := by
      refine min_eq_left ?_
      have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
      have h2 : (M : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hn_pos.le t.coe_nonneg)
      linarith
    rw [hmin1, hpow, mul_assoc, ← intervalIntegral.integral_const_mul]
    have hcongr :
        ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            ((n : ℝ) ^ (2 * α) * psi1 n α s (t : ℝ) ^ 2) =
          ∫ s in ((j : ℝ) / n)..(((j + 1 : ℕ) : ℝ) / n),
            (((n : ℝ) * (t : ℝ) - (j : ℝ)) ^ α -
              ((n : ℝ) * (t : ℝ) - (j : ℝ) - ((n : ℝ) * s + -(j : ℝ))) ^ α) ^ 2 :=
      intervalIntegral_congr_Ioo hj1 fun s hs ↦
        n_sq_psi1_sq_eq hn (etaGrid_eq_of_mem_Ico hn hs.1.le hs.2)
          ((div_le_div_of_nonneg_right (by exact_mod_cast hjM.le) hn_pos.le).trans ha_le)
          (hs.2.le.trans
            ((div_le_div_of_nonneg_right (by exact_mod_cast hjM) hn_pos.le).trans ha_le))
    rw [hcongr]
    have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (j : ℝ) / n)
      (b := ((j + 1 : ℕ) : ℝ) / n)
      (f := fun y : ℝ ↦ (((n : ℝ) * (t : ℝ) - (j : ℝ)) ^ α -
        ((n : ℝ) * (t : ℝ) - (j : ℝ) - y) ^ α) ^ 2)
      (c := (n : ℝ)) (d := -(j : ℝ))
    have ha0 : (n : ℝ) * ((j : ℝ) / n) + -(j : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
    have hb1 : (n : ℝ) * (((j + 1 : ℕ) : ℝ) / n) + -(j : ℝ) = 1 := by
      push_cast; field_simp [hn_pos.ne']; ring
    rwa [ha0, hb1] at hsub
  have htail_cell :
      (n : ℝ) ^ (2 * α + 1) * ∫ s in a..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 =
        ∫ y in (0 : ℝ)..min 1 ((n : ℝ) * (t : ℝ) - (M : ℝ)),
          (((n : ℝ) * (t : ℝ) - (M : ℝ)) ^ α - ((n : ℝ) * (t : ℝ) - (M : ℝ) - y) ^ α) ^ 2 := by
    have hM_sub_lt : (n : ℝ) * (t : ℝ) - (M : ℝ) < 1 := by
      have := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ)); dsimp only [M]; linarith
    rw [min_eq_right hM_sub_lt.le, hpow, mul_assoc, ← intervalIntegral.integral_const_mul]
    have hcongr :
        ∫ s in a..(t : ℝ), ((n : ℝ) ^ (2 * α) * psi1 n α s (t : ℝ) ^ 2) =
          ∫ s in a..(t : ℝ),
            (((n : ℝ) * (t : ℝ) - (M : ℝ)) ^ α -
              ((n : ℝ) * (t : ℝ) - (M : ℝ) - ((n : ℝ) * s + -(M : ℝ))) ^ α) ^ 2 :=
      intervalIntegral_congr_Ioo ha_le fun s hs ↦
        n_sq_psi1_sq_eq hn (etaGrid_eq_of_mem_Ico hn hs.1.le (hs.2.trans ht_lt)) ha_le hs.2.le
    rw [hcongr]
    have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (M : ℝ) / n) (b := (t : ℝ))
      (f := fun y : ℝ ↦ (((n : ℝ) * (t : ℝ) - (M : ℝ)) ^ α -
        ((n : ℝ) * (t : ℝ) - (M : ℝ) - y) ^ α) ^ 2)
      (c := (n : ℝ)) (d := -(M : ℝ))
    have ha0 : (n : ℝ) * ((M : ℝ) / n) + -(M : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
    have hb1 : (n : ℝ) * (t : ℝ) + -(M : ℝ) = (n : ℝ) * (t : ℝ) - (M : ℝ) := by ring
    rwa [ha0, hb1] at hsub
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail, mul_add, hhead_cells,
    htail_cell, Finset.sum_range_succ]

private lemma tendsto_variance_N_n_1_half_even {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    Tendsto
      (fun m : ℕ ↦ ∫ ω, (N_n_1 hW (2 * (m + 1)) (1 / 4) (1 / 2) ω) ^ 2 ∂P)
      atTop (𝓝 (kappa1Sq (1 / 4))) := by
  have heta : ∀ m : ℕ, etaGrid (2 * (m + 1)) ((1 / 2 : ℝ≥0) : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) := by
    intro m
    rw [etaGrid_of_pos (by omega)]
    have hmul : ((2 * (m + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul, Nat.floor_natCast]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  have hvar (m : ℕ) :
      ∫ ω, (N_n_1 hW (2 * (m + 1)) (1 / 4) (1 / 2) ω) ^ 2 ∂P =
        ((2 * (m + 1) : ℕ) : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) *
          ∫ s in (0 : ℝ)..etaGrid (2 * (m + 1)) ((1 / 2 : ℝ≥0) : ℝ),
            psi1 (2 * (m + 1)) (1 / 4) s (etaGrid (2 * (m + 1)) ((1 / 2 : ℝ≥0) : ℝ)) ^ 2 := by
    rw [variance_N_n_1_eq_integral hW hc (by norm_num) (1 / 2), heta m]
  simp_rw [hvar]
  exact (tendsto_integral_psi1_sq_etaGrid (α := 1 / 4) (t := ((1 / 2 : ℝ≥0) : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).comp
    (by simpa only [mul_add, mul_one] using tendsto_linear_atTop (by norm_num) 2)

private noncomputable def oddHalfTerm (r : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..min 1 ((r : ℝ) + 1 / 2),
    (((r : ℝ) + 1 / 2) ^ (1 / 4 : ℝ) - ((r : ℝ) + 1 / 2 - y) ^ (1 / 4 : ℝ)) ^ 2

private lemma oddHalfTerm_zero_le : oddHalfTerm 0 ≤ (6 / 16 : ℝ) * kappa1Term (1 / 4) 0 := by
  have heq :
      oddHalfTerm 0 =
        (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
          ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - 2 * y) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [oddHalfTerm, Nat.cast_zero, zero_add, min_eq_right (by norm_num),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_Ioo (by norm_num) fun y hy ↦ ?_
    have hpow2 : ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num)]; norm_num
    have h1_pow : (1 : ℝ) ^ (1 / 4 : ℝ) = 1 := Real.one_rpow _
    rw [show (1 / 2 : ℝ) - y = (1 / 2 : ℝ) * (1 - 2 * y) by ring,
      Real.mul_rpow (by norm_num) (by linarith [hy.2])]
    calc ((1 / 2 : ℝ) ^ (1 / 4 : ℝ) -
            (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (1 - 2 * y) ^ (1 / 4 : ℝ)) ^ 2
        = ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
            ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - 2 * y) ^ (1 / 4 : ℝ)) ^ 2 := by rw [h1_pow]; ring
      _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
            ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - 2 * y) ^ (1 / 4 : ℝ)) ^ 2 := by rw [hpow2]
  have hsub := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun u : ℝ ↦ ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - u) ^ (1 / 4 : ℝ)) ^ 2) (c := 2) (d := 0)
  have hκ0 : kappa1Term (1 / 4) 0 =
      ∫ u in (0 : ℝ)..1, ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - u) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [kappa1Term_def]; norm_num
  have hint_eq : ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
      ((1 : ℝ) ^ (1 / 4 : ℝ) - (1 - 2 * y) ^ (1 / 4 : ℝ)) ^ 2 =
      (1 / 2 : ℝ) * kappa1Term (1 / 4) 0 := by
    simp only [mul_zero, add_zero, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hsub
    linarith [hsub, hκ0]
  have hcoeff : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ 6 / 16 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [mul_pow, ← Real.rpow_two ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [heq, hint_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (kappa1Term_nonneg (1 / 4) 0)

private lemma oddHalfTerm_one_le : oddHalfTerm 1 ≤ (9 / 16 : ℝ) * kappa1Term (1 / 4) 0 := by
  have heq : oddHalfTerm 1 =
      ∫ y in (0 : ℝ)..1, ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) - (3 / 2 - y) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [oddHalfTerm]; norm_num
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) - (3 / 2 - y) ^ (1 / 4 : ℝ)) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hcont : ContinuousOn (fun y : ℝ ↦ (3 / 2 - y) ^ (1 / 4 : ℝ)) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun y hy ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.2])
    exact (continuousOn_const.sub hcont).pow 2
  have hint2 := (intervalIntegrable_kappa1Term (α := 1 / 4) (by norm_num) 0).const_mul (9 / 16 : ℝ)
  have hmono := intervalIntegral_mono_Ioo zero_le_one hint1 hint2 ?_
  · rw [intervalIntegral.integral_const_mul, ← heq] at hmono
    refine hmono.trans_eq ?_
    rw [kappa1Term_def]
  · have hp_le : (3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_
      have h4 : ((3 / 2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) = (2 / 3 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]; norm_num
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    let g : ℝ → ℝ := fun z ↦
      (3 / 4 : ℝ) * (1 - (1 - z) ^ (1 / 4 : ℝ)) -
        ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) - (3 / 2 - z) ^ (1 / 4 : ℝ))
    let g' : ℝ → ℝ := fun z ↦
      (1 / 4 : ℝ) * ((3 / 4 : ℝ) * (1 - z) ^ (-(3 / 4 : ℝ)) - (3 / 2 - z) ^ (-(3 / 4 : ℝ)))
    have hg0 : g 0 = 0 := by simp [g]
    have hg_cont : ContinuousOn g (Icc 0 y) := by
      have h1 : ContinuousOn (fun z : ℝ ↦ (1 - z) ^ (1 / 4 : ℝ)) (Icc 0 y) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hz.2, hy.2])
      have h2 : ContinuousOn (fun z : ℝ ↦ (3 / 2 - z) ^ (1 / 4 : ℝ)) (Icc 0 y) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun z hz ↦
          Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hz.2, hy.2])
      exact (continuousOn_const.mul (continuousOn_const.sub h1)).sub (continuousOn_const.sub h2)
    have hg_deriv : ∀ z ∈ Ioo 0 y, HasDerivAt g (g' z) z := fun z hz ↦ by
      have hz1 : 0 < 1 - z := by linarith [hz.2, hy.2]
      have hz2 : 0 < 3 / 2 - z := by linarith [hz.2, hy.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 / 4 : ℝ))
          (-(1 / 4 : ℝ) * (1 - z) ^ (-(3 / 4 : ℝ))) z := by
        have h := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).rpow_const (p := 1 / 4)
          (Or.inl hz1.ne')
        norm_num at h ⊢; simpa [neg_mul] using h
      have hd2 : HasDerivAt (fun x : ℝ ↦ (3 / 2 - x) ^ (1 / 4 : ℝ))
          (-(1 / 4 : ℝ) * (3 / 2 - z) ^ (-(3 / 4 : ℝ))) z := by
        have h := ((hasDerivAt_const z (3 / 2 : ℝ)).sub (hasDerivAt_id z)).rpow_const (p := 1 / 4)
          (Or.inl hz2.ne')
        norm_num at h ⊢; simpa [neg_mul] using h
      convert ((hasDerivAt_const z (1 : ℝ)).sub hd1).const_mul (3 / 4 : ℝ) |>.sub
        ((hasDerivAt_const z ((3 / 2 : ℝ) ^ (1 / 4 : ℝ))).sub hd2) using 1
      dsimp only [g']; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hy.1 hg_cont hg_deriv
    have hc_deriv_nn : 0 ≤ g' c := by
      have hc1_pos : 0 < 1 - c := by linarith [hc_mem.2, hy.2]
      have hpow_c : (3 / 2 - c) ^ (-(3 / 4 : ℝ)) ≤
          (3 / 2 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 - c) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.mul_rpow (by norm_num) hc1_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hc_mem.1]) (by norm_num)
      have hpow_le : (3 / 2 - c) ^ (-(3 / 4 : ℝ)) ≤ (3 / 4 : ℝ) * (1 - c) ^ (-(3 / 4 : ℝ)) :=
        hpow_c.trans (mul_le_mul_of_nonneg_right hp_le (Real.rpow_nonneg hc1_pos.le _))
      dsimp only [g']; linarith
    have hgy_nn : 0 ≤ g y := by
      rw [show g y = g' c * y by rw [hc_eq, hg0, sub_zero, sub_zero, div_mul_cancel₀ _ hy.1.ne']]
      exact mul_nonneg hc_deriv_nn hy.1.le
    have hdiff_nn : 0 ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) - (3 / 2 - y) ^ (1 / 4 : ℝ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow (by linarith [hy.2]) (by linarith [hy.1]) (by norm_num))
    have hdiff_le : (3 / 2 : ℝ) ^ (1 / 4 : ℝ) - (3 / 2 - y) ^ (1 / 4 : ℝ) ≤
        (3 / 4 : ℝ) * (1 - (1 - y) ^ (1 / 4 : ℝ)) := by dsimp only [g] at hgy_nn; linarith
    refine (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans_eq ?_
    rw [show (((0 + 1 : ℕ) : ℝ)) = 1 by norm_num, Real.one_rpow, mul_pow]
    norm_num

private lemma oddHalfTerm_add_two_le (k : ℕ) :
    oddHalfTerm (k + 2) ≤ kappa1Term (1 / 4) (k + 1) := by
  have heq : oddHalfTerm (k + 2) =
      ∫ y in (0 : ℝ)..1,
        ((((k + 2 : ℕ) : ℝ) + 1 / 2) ^ (1 / 4 : ℝ) -
          (((k + 2 : ℕ) : ℝ) + 1 / 2 - y) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [oddHalfTerm, min_eq_left (by push_cast; linarith)]
  rw [heq, kappa1Term_def]
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦
        ((((k + 2 : ℕ) : ℝ) + 1 / 2) ^ (1 / 4 : ℝ) -
          (((k + 2 : ℕ) : ℝ) + 1 / 2 - y) ^ (1 / 4 : ℝ)) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hcont : ContinuousOn (fun y : ℝ ↦ (((k + 2 : ℕ) : ℝ) + 1 / 2 - y) ^ (1 / 4 : ℝ))
        (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun y hy ↦
        Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hy.2, hk2])
    exact (continuousOn_const.sub hcont).pow 2
  refine intervalIntegral_mono_Ioo zero_le_one hint1
    (intervalIntegrable_kappa1Term (α := 1 / 4) (by norm_num) (k + 1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hle := abs_sub_rpow_sub_le_of_le (α := 1 / 4) (r := 0) (u := 1 / 2)
    (s := ((k + 2 : ℕ) : ℝ) + 1 / 2 - y) (t := ((k + 2 : ℕ) : ℝ) + 1 / 2)
    (by norm_num) (by norm_num) (by linarith [hy.2, hk2]) (by linarith [hy.1])
  have h1 : ((k + 2 : ℕ) : ℝ) + 1 / 2 - (1 / 2 : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : ((k + 2 : ℕ) : ℝ) + 1 / 2 - y - (1 / 2 : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) - y := by
    push_cast; ring
  simp only [sub_zero, h1, h2] at hle
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2

private lemma variance_N_n_1_half_odd_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (m : ℕ) :
    ∫ ω, (N_n_1 hW (2 * m + 1) (1 / 4) (1 / 2) ω) ^ 2 ∂P ≤ kappa1Sq (1 / 4) - 1 / 240 := by
  have hfl : Nat.floor (((2 * m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)) = m := by
    rw [show ((2 * m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = (m : ℝ) + 1 / 2 by push_cast; ring]
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  have hvar := variance_N_n_1_eq hW hc (by omega : 0 < 2 * m + 1)
    (by norm_num : -(1 / 2 : ℝ) < 1 / 4) (1 / 2)
  rw [hfl] at hvar
  have h_eq_sum :
      ∫ ω, (N_n_1 hW (2 * m + 1) (1 / 4) (1 / 2) ω) ^ 2 ∂P =
        ∑ r ∈ Finset.range (m + 1), oddHalfTerm r := by
    rw [hvar, ← Finset.sum_range_reflect oddHalfTerm (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_eq : ((2 * m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) - (k : ℝ) =
        ((m + 1 - 1 - k : ℕ) : ℝ) + 1 / 2 := by
      rw [show m + 1 - 1 - k = m - k by omega, Nat.cast_sub hk_le]; push_cast; ring
    simp_rw [hsub_eq, oddHalfTerm]
  rw [h_eq_sum]
  have hsum_k1 := summable_kappa1Term (α := 1 / 4) (by norm_num)
  have hk0 : kappa1Term (1 / 4) 0 = 1 / 15 := by
    rw [kappa1Term_zero (by norm_num)]; norm_num
  cases m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have hk0_le : kappa1Term (1 / 4) 0 ≤ kappa1Sq (1 / 4) := by
      rw [kappa1Sq_def]
      simpa using hsum_k1.sum_le_tsum (Finset.range 1) (fun _ _ ↦ kappa1Term_nonneg _ _)
    linarith [oddHalfTerm_zero_le, hk0, hk0_le]
  | succ m' =>
    have hsplit : ∑ r ∈ Finset.range (m' + 2), oddHalfTerm r =
        oddHalfTerm 0 + oddHalfTerm 1 + ∑ k ∈ Finset.range m', oddHalfTerm (k + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']; ring
    have htail : ∑ k ∈ Finset.range m', oddHalfTerm (k + 2) ≤
        ∑ k ∈ Finset.range m', kappa1Term (1 / 4) (k + 1) :=
      Finset.sum_le_sum fun k _ ↦ oddHalfTerm_add_two_le k
    have hfull : kappa1Term (1 / 4) 0 + ∑ k ∈ Finset.range m', kappa1Term (1 / 4) (k + 1) ≤
        kappa1Sq (1 / 4) := by
      have hcomb : kappa1Term (1 / 4) 0 + ∑ k ∈ Finset.range m', kappa1Term (1 / 4) (k + 1) =
          ∑ k ∈ Finset.range (m' + 1), kappa1Term (1 / 4) k := by
        rw [Finset.sum_range_succ', add_comm]
      rw [hcomb, kappa1Sq_def]
      exact hsum_k1.sum_le_tsum (Finset.range (m' + 1)) (fun _ _ ↦ kappa1Term_nonneg _ _)
    linarith [oddHalfTerm_zero_le, oddHalfTerm_one_le, hk0]

/-- Non-convergence of the un-discretized second moment `E[(N^{n,1}_{1/2})^2]` at $\alpha = 1/4$
(`Remark`, `main.tex:514–520`). -/
theorem not_tendsto_variance_N_n_1_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ¬ ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ ω, (N_n_1 hW n (1 / 4) (1 / 2) ω) ^ 2 ∂P) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hLeq : L = kappa1Sq (1 / 4) := tendsto_nhds_unique
    (hL.comp (by simpa only [mul_add, mul_one] using tendsto_linear_atTop (by norm_num) 2))
    (tendsto_variance_N_n_1_half_even hW hc)
  have hL_le : L ≤ kappa1Sq (1 / 4) - 1 / 240 := le_of_tendsto
    (hL.comp (tendsto_linear_atTop (by norm_num) 1))
    (.of_forall fun m ↦ variance_N_n_1_half_odd_le hW hc m)
  linarith

/-- Non-convergence in distribution of the un-discretized singular integral `N^{n,1}_{1/2}` at
$\alpha = 1/4$ (`Remark`, `main.tex:514–520`). -/
theorem not_tendstoInDistribution_N_n_1_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ¬ ∃ (Ω' : Type*) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Y : Ω' → ℝ),
      TendstoInDistribution (fun n ↦ N_n_1 hW n (1 / 4) (1 / 2)) atTop Y (fun _ ↦ P) P' := by
  rintro ⟨Ω', mΩ', P', hP', Y, htd⟩
  let v : ℕ → ℝ := fun n ↦ ∫ ω, (N_n_1 hW n (1 / 4) (1 / 2) ω) ^ 2 ∂P
  have h_cexp (n : ℕ) (hn : 0 < n) :
      ∫ ω, Complex.exp ((N_n_1 hW n (1 / 4) (1 / 2) ω : ℂ) * Complex.I) ∂P =
        Complex.exp (-(v n : ℂ) / 2) := by
    let H : Unit → ℝ≥0 → Ω → ℝ := fun _ s _ ↦
      if (s : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) then
        (n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) * psi1 n (1 / 4) (s : ℝ) ((1 / 2 : ℝ≥0) : ℝ)
      else 0
    have hK := psi1_kernel_brownianIntegrable (ℱ := ℱ) (P := P) (n := n) (α := 1 / 4)
      (by norm_num) (1 / 2)
    have hH_mul : H () = fun (s : ℝ≥0) _ ↦ (n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) *
        (if (s : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) then
          psi1 n (1 / 4) (s : ℝ) ((1 / 2 : ℝ≥0) : ℝ) else 0) := by
      ext s _; dsimp only [H]; split_ifs <;> simp
    have hH_bi : ∀ i : Unit, BrownianIntegrable ℱ P (H i) := fun _ ↦ by
      rw [hH_mul]; exact hK.const_mul _
    let S : Ω → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ v n
    have hS_psd : ∀ ω, (S ω).PosSemidef := fun ω ↦ by
      have hv_nn : 0 ≤ v n := integral_nonneg fun _ ↦ sq_nonneg _
      have hvec : S ω =
          Matrix.vecMulVec (fun _ : Unit ↦ √(v n)) (star fun _ : Unit ↦ √(v n)) := by
        ext i j
        simp [S, Matrix.vecMulVec_apply, star_trivial, Real.mul_self_sqrt hv_nn]
      rw [hvec]
      exact Matrix.posSemidef_vecMulVec_self_star _
    have hQ : ∀ i j : Unit,
        (fun ω ↦ itoCovariation (H i) (H j) (1 / 2) ω) =ᵐ[P] fun ω ↦ S ω i j := by
      rintro ⟨⟩ ⟨⟩
      refine .of_forall fun ω ↦ ?_
      have hpow : ((n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ)) * ((n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ)) =
          (n : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; ring
      let g : ℝ → ℝ := fun s ↦
        if s < ((1 / 2 : ℝ≥0) : ℝ) then
          (n : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) * psi1 n (1 / 4) s ((1 / 2 : ℝ≥0) : ℝ) ^ 2
        else 0
      have hg_meas : Measurable g :=
        (measurable_const.mul ((measurable_psi1 n (1 / 4) _).pow_const 2)).ite
          measurableSet_Iio measurable_const
      have hfn : (fun s : ℝ≥0 ↦ H () s ω * H () s ω) = fun s : ℝ≥0 ↦ g (s : ℝ) := by
        ext s; dsimp only [H, g]
        split_ifs
        · rw [← hpow]; ring
        · simp
      dsimp only [S]
      rw [itoCovariation_apply, hfn, setIntegral_Ioc_nnvolume_eq_interval (1 / 2) hg_meas]
      have hcongr : ∫ s in (0 : ℝ)..((1 / 2 : ℝ≥0) : ℝ), g s =
          (n : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) *
            ∫ s in (0 : ℝ)..((1 / 2 : ℝ≥0) : ℝ), psi1 n (1 / 4) s ((1 / 2 : ℝ≥0) : ℝ) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_Ioo (by norm_num) fun s hs ↦ by
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
      rw [hcongr, ← variance_N_n_1_eq_integral hW hc (by norm_num) (1 / 2)]
      rfl
    let u : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hid := integral_indicator_cexp_vec_localItoIntegral_eq_multivariateGaussian
      hW hc (fun i ↦ (hH_bi i).locallyBrownianIntegrable) (1 / 2) measurable_const hS_psd hQ
      MeasurableSet.univ u
    have hloc_eq : hW.localItoIntegral (H ()) (1 / 2) =ᵐ[P] N_n_1 hW n (1 / 4) (1 / 2) := by
      filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc (hH_bi ())).ae_eq_eval (1 / 2),
        (hW.itoIntegral_const_mul_indist hc hK ((n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ))).ae_eq_eval (1 / 2)]
        with ω h1ω h2ω
      rw [h1ω, hH_mul, h2ω, N_n_1_apply]
    have hlhs :
        ∫ ω in Set.univ, Complex.exp ((inner ℝ (WithLp.toLp 2 fun i : Unit ↦
            hW.localItoIntegral (H i) (1 / 2) ω) u : ℂ) * Complex.I) ∂P =
          ∫ ω, Complex.exp ((N_n_1 hW n (1 / 4) (1 / 2) ω : ℂ) * Complex.I) ∂P := by
      rw [setIntegral_univ]
      refine integral_congr_ae ?_
      have hinner : ∀ x : ℝ, inner ℝ x (1 : ℝ) = x := fun x ↦ by simp
      filter_upwards [hloc_eq] with ω hω
      simp only [u, PiLp.inner_apply, Fintype.sum_unique, PUnit.default_eq_unit, hinner]
      rw [hω]
    have hrhs :
        ∫ ω in Set.univ,
            Complex.exp (-((u.ofLp ⬝ᵥ Matrix.mulVec (fun _ _ : Unit ↦ v n) u.ofLp : ℝ) : ℂ) / 2)
            ∂P =
          Complex.exp (-(v n : ℂ) / 2) := by
      have hdot : u.ofLp ⬝ᵥ Matrix.mulVec (fun _ _ : Unit ↦ v n) u.ofLp = v n := by
        simp [u, dotProduct, Matrix.mulVec]
      simp_rw [hdot, setIntegral_univ, integral_const,
        show P.real Set.univ = 1 by simp [Measure.real_def], one_smul]
    rw [← hlhs, hid, hrhs]
  have hcos_eq (n : ℕ) (hn : 0 < n) :
      ∫ ω, Real.cos (N_n_1 hW n (1 / 4) (1 / 2) ω) ∂P = Real.exp (-v n / 2) := by
    let f_c : Ω → ℂ := fun ω ↦ Complex.exp ((N_n_1 hW n (1 / 4) (1 / 2) ω : ℂ) * Complex.I)
    have hf_int : Integrable f_c P := Integrable.of_bound
      (Complex.continuous_exp.measurable.comp_aemeasurable
        ((Complex.continuous_ofReal.measurable.comp_aemeasurable (htd.forall_aemeasurable n)).mul
          aemeasurable_const)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hre := integral_re hf_int
    simp only [RCLike.re_to_complex] at hre
    have hre_fn : (fun ω ↦ (f_c ω).re) = fun ω ↦ Real.cos (N_n_1 hW n (1 / 4) (1 / 2) ω) := by
      ext ω; exact Complex.exp_ofReal_mul_I_re _
    have hre_rhs : (Complex.exp (-(v n : ℂ) / 2)).re = Real.exp (-v n / 2) := by
      rw [show -(v n : ℂ) / 2 = ((-v n / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
    rw [← hre_fn, hre, h_cexp n hn, hre_rhs]
  let cosBCF : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨Real.cos, Real.continuous_cos⟩ 2 fun x y ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, ← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y]
  have h_weak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htd.tendsto) cosBCF
  have h_int_eq (n : ℕ) (hn : 0 < n) :
      ∫ x, cosBCF x ∂(P.map (N_n_1 hW n (1 / 4) (1 / 2))).toProbabilityMeasure =
        Real.exp (-v n / 2) := by
    change ∫ x, Real.cos x ∂(P.map (N_n_1 hW n (1 / 4) (1 / 2))) = Real.exp (-v n / 2)
    rw [integral_map (htd.forall_aemeasurable n) Real.continuous_cos.aestronglyMeasurable]
    exact hcos_eq n hn
  let c_lim : ℝ := ∫ x, cosBCF x ∂(P'.map Y).toProbabilityMeasure
  have h_exp : Tendsto (fun n : ℕ ↦ Real.exp (-v n / 2)) atTop (𝓝 c_lim) :=
    h_weak.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact h_int_eq n hn)
  have h_exp_even :
      Tendsto (fun m : ℕ ↦ Real.exp (-v (2 * (m + 1)) / 2)) atTop
        (𝓝 (Real.exp (-kappa1Sq (1 / 4) / 2))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp
      (((tendsto_variance_N_n_1_half_even hW hc).neg).div_const 2)
  have hc_eq : c_lim = Real.exp (-kappa1Sq (1 / 4) / 2) := tendsto_nhds_unique
    (h_exp.comp (by simpa only [mul_add, mul_one] using tendsto_linear_atTop (by norm_num) 2))
    h_exp_even
  have h_log := (Real.continuousAt_log (hc_eq.symm ▸ Real.exp_pos _).ne').tendsto.comp h_exp
  have h_v : Tendsto v atTop (𝓝 (kappa1Sq (1 / 4))) := by
    rw [show v = fun n ↦ -2 * Real.log (Real.exp (-v n / 2)) by ext n; rw [Real.log_exp]; ring,
      show kappa1Sq (1 / 4) = -2 * Real.log c_lim by rw [hc_eq, Real.log_exp]; ring]
    exact tendsto_const_nhds.mul h_log
  exact not_tendsto_variance_N_n_1_half hW hc ⟨kappa1Sq (1 / 4), h_v⟩

end

end

end Papers.arxiv_2203_02460
