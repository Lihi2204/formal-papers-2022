module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "On Sibson's $\alpha$-Mutual Information", arXiv:2202.03951
   (v1), https://arxiv.org/abs/2202.03951. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03951.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Decision.Risk.Defs

import Papers.arxiv_2202_03951.Bounds
import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Bayesian Risk Lower Bounds via Negative-Order Sibson Mutual Information (`arXiv:2202.03951v1`)

This module formalizes Section VI ("Bayesian Risk", `conference_041818.tex:420-461`) of Amedeo
Roberto Esposito, Adrien Vandenbroucque, and Michael Gastpar, *"On Sibson's $\alpha$-Mutual
Information"* (`arXiv:2202.03951v1`), under standard Lean axioms on canonical `Mathlib` decision
theory (`ProbabilityTheory.avgRisk`, `ProbabilityTheory.bayesRisk`) and `PaperLib` Rényi /
Sibson information carriers:

- **Bayesian risk (`Equation (36)`, )**: deterministic-estimator Bayesian risk
  `detBayesRisk` and its bridge `bayesRisk_le_detBayesRisk` to `ProbabilityTheory.bayesRisk` over
  general Markov-kernel estimators.
- **Corollary 4 (`conference_041818.tex:426-440`)**: estimator-dependent Bayesian expected-loss
  lower bounds for $\alpha < 0$ (Equation (37)) and at $\alpha = -\infty$ via maximal-cost leakage
  (repaired Equation (38), removing the unbound typographical factor $\rho$), proved for both
  randomized Markov estimators and deterministic measurable estimators $\hat{W} = \phi(X)$,
  together with `corollary4_stray_rho_counterexample` refuting the stray factor $\rho = 2$.
- **Corollary 5 (`conference_041818.tex:442-461`)**: small-ball probability `smallBallProb`
  ($L_W(\rho) = \sup_{\hat{w}} P_W(\ell(W, \hat{w}) \le \rho)$) and estimator-independent risk
  lower bounds for $\alpha < 0$ (Equation (40)) and $\alpha = -\infty$ (Equation (41)) across
  deterministic estimators, `detBayesRisk`, `ProbabilityTheory.avgRisk`, and
  `ProbabilityTheory.bayesRisk`.
- **Non-vacuity verification**: concrete binary symmetric channel (`Bool`) Bayesian estimation
  instance certifying strictly positive, finite lower bounds in Corollaries 4 and 5.

## Main declarations

- `Papers.arxiv_2202_03951.detBayesRisk`, `Papers.arxiv_2202_03951.avgRisk_deterministic`,
  `Papers.arxiv_2202_03951.bayesRisk_le_detBayesRisk`: deterministic Bayesian risk and bridge to
  `ProbabilityTheory.bayesRisk`.
- `Papers.arxiv_2202_03951.avgRisk_ge_exp_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.lintegral_detEstimator_ge_exp_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.avgRisk_ge_exp_kernelMaximalCostLeakage`,
  `Papers.arxiv_2202_03951.lintegral_detEstimator_ge_exp_kernelMaximalCostLeakage`,
  `Papers.arxiv_2202_03951.corollary4_stray_rho_counterexample`: Corollary 4 and stray-$\rho$
  counterexample.
- `Papers.arxiv_2202_03951.smallBallProb`, `Papers.arxiv_2202_03951.realSmallBallProb`,
  `Papers.arxiv_2202_03951.lintegral_detEstimator_ge_smallBall_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.detBayesRisk_ge_smallBall_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.bayesRisk_ge_smallBall_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.integral_detEstimator_ge_smallBall_negSibsonMutualInfo`,
  `Papers.arxiv_2202_03951.lintegral_detEstimator_ge_smallBall_kernelMaximalCostLeakage`,
  `Papers.arxiv_2202_03951.detBayesRisk_ge_smallBall_kernelMaximalCostLeakage`,
  `Papers.arxiv_2202_03951.bayesRisk_ge_smallBall_kernelMaximalCostLeakage`: Corollary 5.
- `Papers.arxiv_2202_03951.bool_bsc_bayesianRisk_bounds_pos`: concrete non-vacuity check on
  `Bool`.

## Source correspondence

- Equation (36),  (`conference_041818.tex:422-425`).
- Corollary 4, Equations (37)–(38) (`conference_041818.tex:426-440`).
- Corollary 5, Equations (40)–(41) and Markov proof (`conference_041818.tex:442-461`).

## Formalization Notes

In Equation (38) of Corollary 4 (`conference_041818.tex:435`), an unbound multiplicative symbol
$\rho$ (introduced only in Corollary 5) appears in front of
$\exp(-\mathcal{L}^c(W \to X^n))\,\mathrm{ess\,inf}_{P_{\hat{W}}}\mathbb{E}_{P_W}[\ell(W,\hat{W})]$.
Taking $\alpha \to -\infty$ ($\beta \to 1$) in Equation (37) yields the bound without $\rho$, and
`corollary4_stray_rho_counterexample` refutes the stray factor at $\rho = 2$; see
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_03951

/-! ### Internal Markov-kernel data-processing, absolute-continuity, and `EReal` helpers -/

section Helpers

private noncomputable def rpowOrderIsoPos (c : ℝ) (hc : 0 < c) : ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := x ^ c
  invFun x := x ^ c⁻¹
  left_inv x := by dsimp only; rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hc.ne', ENNReal.rpow_one]
  right_inv x := by dsimp only; rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hc.ne', ENNReal.rpow_one]
  map_rel_iff' := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.rpow_le_rpow h hc.le⟩
    simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hc.ne'] using
      ENNReal.rpow_le_rpow h (inv_nonneg.2 hc.le)

private lemma rpow_essInf_pos {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (g : Y → ℝ≥0∞)
    {c : ℝ} (hc : 0 < c) :
    essInf g μ ^ c = essInf (fun y ↦ g y ^ c) μ :=
  (rpowOrderIsoPos c hc).essInf_apply g μ

private lemma measure_comp_absolutelyContinuous {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ ν : Measure A} (h : μ ≪ ν) (K : Kernel A B) :
    K ∘ₘ μ ≪ K ∘ₘ ν := by
  intro s hs0
  set s' : Set B := toMeasurable (K ∘ₘ ν) s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable (K ∘ₘ ν) s
  have hs'0 : (K ∘ₘ ν) s' = 0 := by rwa [measure_toMeasurable]
  rw [Measure.bind_apply hs'_meas K.aemeasurable] at hs'0
  have hae_ν : (fun a ↦ K a s') =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff (K.measurable_coe hs'_meas)).1 hs'0
  have hae_μ : (fun a ↦ K a s') =ᵐ[μ] 0 := h.ae_eq hae_ν
  have hμs' : (K ∘ₘ μ) s' = 0 := by
    rw [Measure.bind_apply hs'_meas K.aemeasurable]
    exact (lintegral_congr_ae hae_μ).trans lintegral_zero
  exact le_bot_iff.1 ((measure_mono (subset_toMeasurable (K ∘ₘ ν) s)).trans_eq hμs')

private lemma compProd_comp_ac_of_ac {W Xobs Wh : Type*} [MeasurableSpace W]
    [MeasurableSpace Xobs] [MeasurableSpace Wh] (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (η : Kernel Xobs Wh) [IsMarkovKernel η]
    (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)) :
    PW ⊗ₘ (η ∘ₖ κ) ≪ PW.prod ((η ∘ₖ κ) ∘ₘ PW) := by
  rw [← Measure.parallelComp_comp_compProd, ← Measure.comp_assoc, Measure.prod_comp_right]
  exact measure_comp_absolutelyContinuous h_ac (Kernel.id ∥ₖ η)

private lemma negSibsonMutualInfo_comp_le {W Xobs Wh : Type*} [MeasurableSpace W]
    [MeasurableSpace Xobs] [MeasurableSpace Wh] {α : ℝ} (hα : α < 0)
    (PW : Measure W) [IsProbabilityMeasure PW] (κ : Kernel W Xobs) [IsMarkovKernel κ]
    (η : Kernel Xobs Wh) [IsMarkovKernel η] :
    negSibsonMutualInfo α PW (η ∘ₖ κ) ≤ negSibsonMutualInfo α PW κ := by
  rw [negSibsonMutualInfo_def, negSibsonMutualInfo_def]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (sSup_le ?_))
  rintro _ ⟨QX, hQX, rfl⟩
  have : IsProbabilityMeasure QX := hQX
  dsimp only
  have hdpi := negRenyiDiv_le_comp (ν := PW ⊗ₘ κ) (μ := PW.prod QX) (Kernel.id ∥ₖ η) hα
  rw [Measure.parallelComp_comp_compProd, ← Measure.prod_comp_right] at hdpi
  exact hdpi.trans (le_sSup ⟨η ∘ₘ QX, inferInstance, rfl⟩)

private lemma kernelMaximalCostLeakage_comp_le {W Xobs Wh : Type*} [MeasurableSpace W]
    [MeasurableSpace Xobs] [MeasurableSpace Wh] (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (η : Kernel Xobs Wh) [IsMarkovKernel η] :
    kernelMaximalCostLeakage PW (η ∘ₖ κ) ≤ kernelMaximalCostLeakage PW κ := by
  rw [kernelMaximalCostLeakage_def, kernelMaximalCostLeakage_def]
  refine le_sInf ?_
  rintro _ ⟨QX, hQX, rfl⟩
  have : IsProbabilityMeasure QX := hQX
  dsimp only
  have hdpi := renyiDiv_comp_right_le ∞ (Kernel.id ∥ₖ η) (μ := PW.prod QX) (ν := PW ⊗ₘ κ)
  rw [renyiDiv_top, renyiDiv_top, Measure.parallelComp_comp_compProd,
    ← Measure.prod_comp_right] at hdpi
  refine le_trans ?_ hdpi
  exact sInf_le ⟨η ∘ₘ QX, inferInstance, rfl⟩

private lemma ereal_coe_mul_mono_nonneg {c : ℝ} (hc : 0 ≤ c) {u v : EReal} (huv : u ≤ v) :
    (c : EReal) * u ≤ (c : EReal) * v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  induction u with
  | bot => rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  | coe r =>
    induction v with
    | bot => exact absurd huv (by simp)
    | coe s =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 huv) hc
    | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
  | top => rw [top_unique huv]

private lemma exp_neg_mul_anti {c : ℝ} (hc : 0 ≤ c) {I₁ I₂ : ℝ≥0∞} (hI : I₁ ≤ I₂) :
    EReal.exp (-((c : EReal) * (I₂ : EReal))) ≤ EReal.exp (-((c : EReal) * (I₁ : EReal))) :=
  EReal.exp_monotone (EReal.neg_le_neg_iff.2
    (ereal_coe_mul_mono_nonneg hc (EReal.coe_ennreal_le_coe_ennreal_iff.2 hI)))

private lemma rpow_mul_exp_neg_eq_exp_add {c : ℝ} (hc : 0 < c) (M I : ℝ≥0∞) :
    M ^ c * EReal.exp (-((c : EReal) * (I : EReal))) =
      EReal.exp ((c : EReal) * (-(I : EReal) + ENNReal.log M)) := by
  rcases eq_or_ne I ∞ with rfl | hI_top
  · rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc, EReal.neg_top, EReal.exp_bot,
      mul_zero, EReal.bot_add, EReal.coe_mul_bot_of_pos hc, EReal.exp_bot]
  lift I to ℝ≥0 using hI_top
  have hI_coe : ((I : ℝ≥0∞) : EReal) = ((I : ℝ) : EReal) := rfl
  rw [hI_coe]
  rcases eq_or_ne M 0 with rfl | hM₀
  · rw [ENNReal.zero_rpow_of_pos hc, zero_mul, ENNReal.log_zero, EReal.add_bot,
      EReal.coe_mul_bot_of_pos hc, EReal.exp_bot]
  rcases eq_or_ne M ∞ with rfl | hM_top
  · have hexp_pos : EReal.exp (-((c : EReal) * ((I : ℝ) : EReal))) ≠ 0 := by
      rw [← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe]
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [ENNReal.top_rpow_of_pos hc, ENNReal.top_mul hexp_pos, ENNReal.log_top,
      ← EReal.coe_neg, EReal.coe_add_top, EReal.coe_mul_top_of_pos hc, EReal.exp_top]
  have hL_bot : ENNReal.log M ≠ ⊥ := by simp [hM₀]
  have hL_top : ENNReal.log M ≠ ⊤ := by simp [hM_top]
  lift ENNReal.log M to ℝ using ⟨hL_top, hL_bot⟩ with L hL
  rw [ENNReal.rpow_eq_exp_mul_log, ← hL, ← EReal.exp_add]
  congr 1
  simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

end Helpers

/-! ### Bayesian Risk (`Equation (36)`) and Bridge to `ProbabilityTheory.bayesRisk` -/

section RiskDefs

variable {W Xobs Wh : Type*} [MeasurableSpace W] [MeasurableSpace Xobs] [MeasurableSpace Wh]

/-- **Deterministic-estimator Bayesian risk** (`Equation (36)`, ,
`conference_041818.tex:422-425`):
$$R = \inf_{\phi} \mathbb{E}[\ell(W, \phi(X))]$$
over all measurable deterministic estimators $\phi : X_{\mathrm{obs}} \to \hat{W}$ under prior
$P_W$ and observation channel $\kappa : W \to X_{\mathrm{obs}}$. -/
noncomputable def detBayesRisk (ℓ : W → Wh → ℝ≥0∞) (PW : Measure W) (κ : Kernel W Xobs) :
    ℝ≥0∞ :=
  ⨅ (ϕ : Xobs → Wh) (_ : Measurable ϕ), ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ)

/-- Definitional unfolding of `detBayesRisk`. -/
theorem detBayesRisk_def (ℓ : W → Wh → ℝ≥0∞) (PW : Measure W) (κ : Kernel W Xobs) :
    detBayesRisk ℓ PW κ =
      ⨅ (ϕ : Xobs → Wh) (_ : Measurable ϕ), ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) :=
  (rfl)

/-- Every measurable deterministic estimator $\phi$ upper-bounds `detBayesRisk`. -/
theorem detBayesRisk_le_lintegral (ℓ : W → Wh → ℝ≥0∞) (PW : Measure W) (κ : Kernel W Xobs)
    {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) :
    detBayesRisk ℓ PW κ ≤ ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  rw [detBayesRisk_def]
  exact iInf₂_le ϕ hϕ

/-- Representation of `ProbabilityTheory.avgRisk` as the Lebesgue integral of the loss with respect
to the composed joint law $P_W \otimes (\eta \circ \kappa)$. -/
theorem avgRisk_eq_lintegral_compProd {ℓ : W → Wh → ℝ≥0∞} (hl : Measurable (uncurry ℓ))
    (PW : Measure W) [SFinite PW] (κ : Kernel W Xobs) [IsSFiniteKernel κ]
    (η : Kernel Xobs Wh) [IsSFiniteKernel η] :
    avgRisk ℓ κ η PW = ∫⁻ p, ℓ p.1 p.2 ∂(PW ⊗ₘ (η ∘ₖ κ)) := by
  have hcomp : ∫⁻ p, uncurry ℓ p ∂(PW ⊗ₘ (η ∘ₖ κ)) =
      ∫⁻ w, ∫⁻ wh, ℓ w wh ∂((η ∘ₖ κ) w) ∂PW :=
    Measure.lintegral_compProd hl
  exact hcomp.symm

/-- For a measurable deterministic estimator $\phi : X_{\mathrm{obs}} \to \hat{W}$, the `Mathlib`
average risk of `Kernel.deterministic ϕ hϕ` equals $\int \ell(w, \phi(x)) \, d(P_W \otimes \kappa)$.
-/
theorem avgRisk_deterministic {ℓ : W → Wh → ℝ≥0∞} (hl : Measurable (uncurry ℓ))
    (PW : Measure W) [SFinite PW] (κ : Kernel W Xobs) [IsSFiniteKernel κ]
    {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) :
    avgRisk ℓ κ (Kernel.deterministic ϕ hϕ) PW = ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  rw [avgRisk_eq_lintegral_compProd hl PW κ (Kernel.deterministic ϕ hϕ),
    Kernel.deterministic_comp_eq_map hϕ κ, Measure.compProd_map hϕ]
  exact lintegral_map (hl : Measurable fun p : W × Wh ↦ ℓ p.1 p.2) (measurable_id.prodMap hϕ)

/-- **Bridge between randomized and deterministic Bayesian risks**: `Mathlib`'s randomized
Markov-kernel Bayes risk `ProbabilityTheory.bayesRisk ℓ κ PW` is bounded above by the
deterministic-estimator Bayes risk `detBayesRisk ℓ PW κ`. -/
theorem bayesRisk_le_detBayesRisk {ℓ : W → Wh → ℝ≥0∞} (hl : Measurable (uncurry ℓ))
    (PW : Measure W) [SFinite PW] (κ : Kernel W Xobs) [IsSFiniteKernel κ] :
    bayesRisk ℓ κ PW ≤ detBayesRisk ℓ PW κ := by
  rw [detBayesRisk_def]
  refine le_iInf₂ fun ϕ hϕ ↦ ?_
  rw [← avgRisk_deterministic hl PW κ hϕ]
  exact bayesRisk_le_avgRisk ℓ κ (Kernel.deterministic ϕ hϕ) PW

end RiskDefs

/-! ### Corollary 4 (`conference_041818.tex:426-440`): Estimator-Dependent Risk Lower Bounds -/

section Corollary4

variable {W Xobs Wh : Type*} [MeasurableSpace W] [MeasurableSpace Xobs] [MeasurableSpace Wh]

/-- **Corollary 4, Equation (37) (`conference_041818.tex:427-431`, general Markov estimator
form)**: for every $\alpha < 0$ with Hölder conjugate $\beta = \frac{\alpha}{\alpha - 1}$
($\frac{1}{\beta} = \frac{\alpha - 1}{\alpha} > 1$), prior $P_W$, Markov observation channel
$\kappa : W \to X_{\mathrm{obs}}$ satisfying $P_W \otimes \kappa \ll P_W \times (\kappa \circ P_W)$,
measurable loss $\ell : W \times \hat{W} \to [0, \infty]$, and Markov estimator
$\eta : X_{\mathrm{obs}} \to \hat{W}$,
$$\mathrm{avgRisk}(\ell, \kappa, \eta, P_W) \ge
  \exp\left(\frac{1}{\beta}\left(-I_\alpha(P_W, \kappa)
    + \log\left(\mathrm{ess\,inf}_{P_{\hat{W}}}
      \int \ell(w, \cdot)^\beta \, dP_W(w)\right)\right)\right).$$ -/
theorem avgRisk_ge_exp_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞} (hl : Measurable (uncurry ℓ))
    (PW : Measure W) [IsProbabilityMeasure PW] (κ : Kernel W Xobs) [IsMarkovKernel κ]
    (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)) (η : Kernel Xobs Wh) [IsMarkovKernel η]
    {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    let PWh := (η ∘ₖ κ) ∘ₘ PW
    EReal.exp (((1 / β : ℝ) : EReal) *
      (-(negSibsonMutualInfo α PW κ : EReal) +
        ENNReal.log (essInf (fun wh ↦ ∫⁻ w, ℓ w wh ^ β ∂PW) PWh))) ≤
      avgRisk ℓ κ η PW := by
  intro β PWh
  have hsub : α - 1 < 0 := by linarith
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hα hsub
  have h1β_pos : 0 < 1 / β := one_div_pos.2 hβ_pos
  have h1β_eq : 1 / β = (α - 1) / α := one_div_div α (α - 1)
  set Pjoint : Measure (W × Wh) := PW ⊗ₘ (η ∘ₖ κ)
  have hfst : Pjoint.fst = PW := Measure.fst_compProd PW (η ∘ₖ κ)
  have hsnd : Pjoint.snd = PWh := Measure.snd_compProd PW (η ∘ₖ κ)
  have h_ac_joint : Pjoint ≪ Pjoint.fst.prod Pjoint.snd := by
    rw [hfst, hsnd]
    exact compProd_comp_ac_of_ac PW κ η h_ac
  have hcor1 := lintegral_joint_ge_essInf_mul_exp_realSibsonMI Pjoint h_ac_joint
    hl.aemeasurable hα.ne (hα.trans zero_lt_one)
  dsimp only at hcor1
  rw [hfst, hsnd, Real.sign_of_neg hα, neg_one_mul, EReal.coe_neg, realSibsonMI_of_neg hα,
    negSibsonMI_compProd, ← rpow_essInf_pos PWh _ h1β_pos, ← h1β_eq, EReal.neg_mul] at hcor1
  have hdpi : EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) ≤
      EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW (η ∘ₖ κ) : EReal))) :=
    exp_neg_mul_anti h1β_pos.le (negSibsonMutualInfo_comp_le hα PW κ η)
  rw [← rpow_mul_exp_neg_eq_exp_add h1β_pos, avgRisk_eq_lintegral_compProd hl PW κ η]
  exact (mul_le_mul_right hdpi _).trans hcor1

/-- **Corollary 4, Equation (37) (`conference_041818.tex:427-431`, deterministic estimator
$\hat{W} = \phi(X)$ form)**: expected-loss lower bound for every measurable deterministic estimator
$\phi : X_{\mathrm{obs}} \to \hat{W}$. -/
theorem lintegral_detEstimator_ge_exp_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW))
    {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    let PWh := (κ ∘ₘ PW).map ϕ
    EReal.exp (((1 / β : ℝ) : EReal) *
      (-(negSibsonMutualInfo α PW κ : EReal) +
        ENNReal.log (essInf (fun wh ↦ ∫⁻ w, ℓ w wh ^ β ∂PW) PWh))) ≤
      ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  intro β PWh
  rw [← avgRisk_deterministic hl PW κ hϕ]
  have hPWh : (Kernel.deterministic ϕ hϕ ∘ₖ κ) ∘ₘ PW = PWh := by
    rw [Kernel.deterministic_comp_eq_map hϕ κ, ← Measure.map_comp PW κ hϕ]
  simpa only [hPWh] using
    avgRisk_ge_exp_negSibsonMutualInfo hl PW κ h_ac (Kernel.deterministic ϕ hϕ) hα

/-- **Corollary 4, repaired Equation (38) (`conference_041818.tex:432-436`, Markov estimator form
at $\alpha = -\infty$)**: without requiring any absolute-continuity assumption and without the
unbound typographical factor $\rho$,
$$\mathrm{avgRisk}(\ell, \kappa, \eta, P_W) \ge
  \exp\left(-\mathcal{L}^c(P_W, \kappa)\right)
  \cdot \mathrm{ess\,inf}_{P_{\hat{W}}} \int \ell(w, \cdot) \, dP_W(w).$$ -/
theorem avgRisk_ge_exp_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞} (hl : Measurable (uncurry ℓ))
    (PW : Measure W) [IsProbabilityMeasure PW] (κ : Kernel W Xobs) [IsMarkovKernel κ]
    (η : Kernel Xobs Wh) [IsMarkovKernel η] :
    let PWh := (η ∘ₖ κ) ∘ₘ PW
    EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
      essInf (fun wh ↦ ∫⁻ w, ℓ w wh ∂PW) PWh ≤
      avgRisk ℓ κ η PW := by
  intro PWh
  set Pjoint : Measure (W × Wh) := PW ⊗ₘ (η ∘ₖ κ)
  have hbase := lintegral_joint_ge_essInf_mul_exp_maximalCostLeakage Pjoint hl
  have hfst : Pjoint.fst = PW := Measure.fst_compProd PW (η ∘ₖ κ)
  have hsnd : Pjoint.snd = PWh := Measure.snd_compProd PW (η ∘ₖ κ)
  rw [hfst, hsnd, maximalCostLeakage_compProd] at hbase
  have hdpi : EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) ≤
      EReal.exp (-(kernelMaximalCostLeakage PW (η ∘ₖ κ) : EReal)) :=
    EReal.exp_monotone (EReal.neg_le_neg_iff.2
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (kernelMaximalCostLeakage_comp_le PW κ η)))
  rw [mul_comm, avgRisk_eq_lintegral_compProd hl PW κ η]
  exact (mul_le_mul_right hdpi _).trans hbase

/-- **Corollary 4, repaired Equation (38) (`conference_041818.tex:432-436`, deterministic estimator
$\hat{W} = \phi(X)$ form)**: maximal-cost leakage lower bound for every measurable deterministic
estimator $\phi : X_{\mathrm{obs}} \to \hat{W}$. -/
theorem lintegral_detEstimator_ge_exp_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) :
    let PWh := (κ ∘ₘ PW).map ϕ
    EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
      essInf (fun wh ↦ ∫⁻ w, ℓ w wh ∂PW) PWh ≤
      ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  intro PWh
  rw [← avgRisk_deterministic hl PW κ hϕ]
  have hPWh : (Kernel.deterministic ϕ hϕ ∘ₖ κ) ∘ₘ PW = PWh := by
    rw [Kernel.deterministic_comp_eq_map hϕ κ, ← Measure.map_comp PW κ hϕ]
  simpa only [hPWh] using
    avgRisk_ge_exp_kernelMaximalCostLeakage hl PW κ (Kernel.deterministic ϕ hϕ)

/-- **Counterexample refuting the stray factor $\rho$ in Equation (38) (`conference_041818.tex:435`)
at $\rho = 2$**: on `Bool` with Dirac prior $P_W = \delta_{\mathrm{false}}$, independent observation
channel $\kappa$, identity estimator $\phi = \mathrm{id}$, and strictly positive constant loss
$\ell \equiv 1$, $\mathcal{L}^c(P_W, \kappa) = 0$ and $\mathbb{E}[\ell(W, \hat{W})] = 1$, whereas
multiplying the RHS of Equation (38) by $\rho = 2$ yields $2 > 1$. -/
theorem corollary4_stray_rho_counterexample :
    ∃ (PW : Measure Bool) (κ : Kernel Bool Bool) (ϕ : Bool → Bool) (ℓ : Bool → Bool → ℝ≥0∞),
      IsProbabilityMeasure PW ∧
      IsMarkovKernel κ ∧
      (PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)) ∧
      Measurable ϕ ∧
      Measurable (uncurry ℓ) ∧
      (∀ w wh, 0 < ℓ w wh) ∧
      let ρ : ℝ≥0∞ := 2
      let PWh := (κ ∘ₘ PW).map ϕ
      ¬ (ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
          essInf (fun wh ↦ ∫⁻ w, ℓ w wh ∂PW) PWh ≤
          ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ)) := by
  let PW : Measure Bool := Measure.dirac false
  let κ : Kernel Bool Bool := Kernel.const Bool PW
  let ϕ : Bool → Bool := id
  let ℓ : Bool → Bool → ℝ≥0∞ := fun _ _ ↦ 1
  have hcomp_prod : PW ⊗ₘ κ = PW.prod PW := Measure.compProd_const
  have hcomp_meas : κ ∘ₘ PW = PW := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp [κ, PW]
  have h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW) := by rw [hcomp_prod, hcomp_meas]
  refine ⟨PW, κ, ϕ, ℓ, inferInstance, inferInstance, h_ac, measurable_id,
    measurable_const, fun _ _ ↦ zero_lt_one, ?_⟩
  dsimp only
  have hL0 : kernelMaximalCostLeakage PW κ = 0 := by
    apply le_antisymm _ zero_le
    rw [kernelMaximalCostLeakage_def]
    refine sInf_le ⟨PW, inferInstance, ?_⟩
    dsimp only
    rw [hcomp_prod, maxDiv_self]
  have hess : essInf (fun wh ↦ ∫⁻ w, (1 : ℝ≥0∞) ∂PW) ((κ ∘ₘ PW).map id) = 1 := by
    have h1 : (fun _ : Bool ↦ ∫⁻ _ : Bool, (1 : ℝ≥0∞) ∂PW) = fun _ ↦ 1 := by
      ext _; exact (lintegral_const (μ := PW) 1).trans (by rw [measure_univ, mul_one])
    rw [h1, Measure.map_id, hcomp_meas, essInf_const' 1]
  have hRHS : ∫⁻ _ : Bool × Bool, (1 : ℝ≥0∞) ∂(PW ⊗ₘ κ) = 1 :=
    (lintegral_const (μ := PW ⊗ₘ κ) 1).trans (by rw [measure_univ, mul_one])
  rw [hL0, EReal.coe_ennreal_zero, neg_zero, EReal.exp_zero, mul_one, hess, mul_one, hRHS]
  norm_num

end Corollary4

/-! ### Corollary 5 (`conference_041818.tex:442-461`): Small-Ball Estimator-Independent Bounds -/

section Corollary5

variable {W Xobs Wh : Type*} [MeasurableSpace W] [MeasurableSpace Xobs]

/-- **Small-ball probability** (`conference_041818.tex:448`):
$$L_W(\rho) = \sup_{\hat{w} \in \hat{W}}
  P_W\bigl(\{w \in W \mid \ell(w, \hat{w}) \le \rho\}\bigr).$$ -/
noncomputable def smallBallProb (PW : Measure W) (ℓ : W → Wh → ℝ≥0∞) (ρ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ wh : Wh, PW {w : W | ℓ w wh ≤ ρ}

/-- Definitional unfolding of `smallBallProb`. -/
theorem smallBallProb_def (PW : Measure W) (ℓ : W → Wh → ℝ≥0∞) (ρ : ℝ≥0∞) :
    smallBallProb PW ℓ ρ = ⨆ wh : Wh, PW {w : W | ℓ w wh ≤ ρ} :=
  (rfl)

/-- Real-valued loss wrapper for the small-ball probability $L_W(\rho)$. -/
noncomputable def realSmallBallProb (PW : Measure W) (ℓ : W → Wh → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ wh : Wh, PW {w : W | ℓ w wh ≤ ρ}

/-- Definitional unfolding of `realSmallBallProb`. -/
theorem realSmallBallProb_def (PW : Measure W) (ℓ : W → Wh → ℝ) (ρ : ℝ) :
    realSmallBallProb PW ℓ ρ = ⨆ wh : Wh, PW {w : W | ℓ w wh ≤ ρ} :=
  (rfl)

/-- Consistency of `smallBallProb` and `realSmallBallProb` for thresholds $\rho \ge 0$. -/
theorem smallBallProb_ofReal (PW : Measure W) (ℓ : W → Wh → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    smallBallProb PW (fun w wh ↦ ENNReal.ofReal (ℓ w wh)) (ENNReal.ofReal ρ) =
      realSmallBallProb PW ℓ ρ := by
  rw [smallBallProb_def, realSmallBallProb_def]
  refine iSup_congr fun wh ↦ congrArg PW ?_
  ext w
  exact ENNReal.ofReal_le_ofReal_iff hρ

variable [MeasurableSpace Wh]

private lemma one_sub_smallBallProb_le_iInf_gt {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW] (ρ : ℝ≥0∞) :
    1 - smallBallProb PW ℓ ρ ≤ ⨅ wh : Wh, PW {w : W | ρ < ℓ w wh} := by
  refine le_iInf fun wh ↦ ?_
  have h_meas_le : MeasurableSet {w : W | ℓ w wh ≤ ρ} :=
    (hl.comp measurable_prodMk_right) measurableSet_Iic
  have hcompl : {w : W | ρ < ℓ w wh} = {w : W | ℓ w wh ≤ ρ}ᶜ := by ext w; simp
  rw [hcompl, prob_compl_eq_one_sub h_meas_le, smallBallProb_def]
  exact tsub_le_tsub_left (le_iSup (fun wh' : Wh ↦ PW {w : W | ℓ w wh' ≤ ρ}) wh) 1

/-- **Corollary 5, Equation (40) (`conference_041818.tex:443-448`, Markov estimator `avgRisk`
form)**: for every $\rho \in [0, \infty]$, $\alpha < 0$ with Hölder conjugate
$\beta = \frac{\alpha}{\alpha - 1}$ ($\frac{1}{\beta} = \frac{\alpha - 1}{\alpha}$), prior $P_W$,
Markov channel $\kappa$ with $P_W \otimes \kappa \ll P_W \times (\kappa \circ P_W)$, measurable
loss $\ell$, and Markov estimator $\eta$,
$$\mathrm{avgRisk}(\ell, \kappa, \eta, P_W) \ge
  \rho \exp\left(-\frac{1}{\beta} I_\alpha(P_W, \kappa)\right)
  \left(1 - L_W(\rho)\right)^{1/\beta}.$$ -/
theorem avgRisk_ge_smallBall_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW))
    (η : Kernel Xobs Wh) [IsMarkovKernel η] (ρ : ℝ≥0∞) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    ρ * EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤
      avgRisk ℓ κ η PW := by
  intro β
  have hsub : α - 1 < 0 := by linarith
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hα hsub
  have h1β_pos : 0 < 1 / β := one_div_pos.2 hβ_pos
  have h1β_eq : 1 / β = (α - 1) / α := one_div_div α (α - 1)
  set Pjoint : Measure (W × Wh) := PW ⊗ₘ (η ∘ₖ κ)
  have hfst : Pjoint.fst = PW := Measure.fst_compProd PW (η ∘ₖ κ)
  have hsnd : Pjoint.snd = (η ∘ₖ κ) ∘ₘ PW := Measure.snd_compProd PW (η ∘ₖ κ)
  have h_ac_joint : Pjoint ≪ Pjoint.fst.prod Pjoint.snd := by
    rw [hfst, hsnd]
    exact compProd_comp_ac_of_ac PW κ η h_ac
  set E : Set (W × Wh) := {p | ρ < uncurry ℓ p}
  have hE_meas : MeasurableSet E := hl measurableSet_Ioi
  have hcor2 := measure_joint_ge_iInf_rpow_mul_exp_negSibsonMI Pjoint h_ac_joint hE_meas hα
  dsimp only at hcor2
  rw [hfst, negSibsonMI_compProd, ← h1β_eq, EReal.neg_mul] at hcor2
  have hslice_le : (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤
      (⨅ wh : Wh, PW {w : W | (w, wh) ∈ E}) ^ (1 / β) :=
    ENNReal.rpow_le_rpow (one_sub_smallBallProb_le_iInf_gt hl PW ρ) h1β_pos.le
  have hdpi : EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) ≤
      EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW (η ∘ₖ κ) : EReal))) :=
    exp_neg_mul_anti h1β_pos.le (negSibsonMutualInfo_comp_le hα PW κ η)
  have hprob : EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤ Pjoint E := by
    rw [mul_comm]
    exact (mul_le_mul hslice_le hdpi zero_le zero_le).trans hcor2
  have hsub_E : E ⊆ {p | ρ ≤ uncurry ℓ p} :=
    fun p (hp : ρ < uncurry ℓ p) ↦ (le_of_lt hp : ρ ≤ uncurry ℓ p)
  have hmarkov : ρ * Pjoint E ≤ ∫⁻ p, uncurry ℓ p ∂Pjoint :=
    (mul_le_mul_right (measure_mono hsub_E) ρ).trans (mul_meas_ge_le_lintegral hl ρ)
  rw [mul_assoc, avgRisk_eq_lintegral_compProd hl PW κ η]
  exact (mul_le_mul_right hprob ρ).trans hmarkov

/-- **Corollary 5, Equation (40) (`conference_041818.tex:443-448`, deterministic estimator
$\hat{W} = \phi(X)$ form)**: small-ball lower bound for every measurable estimator
$\phi : X_{\mathrm{obs}} \to \hat{W}$. -/
theorem lintegral_detEstimator_ge_smallBall_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW))
    {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) (ρ : ℝ≥0∞) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    ρ * EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤
      ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  rw [← avgRisk_deterministic hl PW κ hϕ]
  exact avgRisk_ge_smallBall_negSibsonMutualInfo hl PW κ h_ac (Kernel.deterministic ϕ hϕ) ρ hα

/-- **Corollary 5, Equation (40) (`ProbabilityTheory.bayesRisk` lower bound)**: estimator-free
lower bound on `ProbabilityTheory.bayesRisk ℓ κ PW` for all $\alpha < 0$. -/
theorem bayesRisk_ge_smallBall_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW))
    (ρ : ℝ≥0∞) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    ρ * EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤
      bayesRisk ℓ κ PW :=
  le_iInf₂ fun η hη ↦ by
    have : IsMarkovKernel η := hη
    exact avgRisk_ge_smallBall_negSibsonMutualInfo hl PW κ h_ac η ρ hα

/-- **Corollary 5, Equation (40) (`detBayesRisk` lower bound)**: estimator-free lower bound on the
deterministic-estimator Bayesian risk `detBayesRisk ℓ PW κ`. -/
theorem detBayesRisk_ge_smallBall_negSibsonMutualInfo {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW))
    (ρ : ℝ≥0∞) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    ρ * EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - smallBallProb PW ℓ ρ) ^ (1 / β) ≤
      detBayesRisk ℓ PW κ :=
  (bayesRisk_ge_smallBall_negSibsonMutualInfo hl PW κ h_ac ρ hα).trans
    (bayesRisk_le_detBayesRisk hl PW κ)

/-- **Corollary 5, Equation (40) (guarded real Bochner expectation form)**: for a measurable
nonnegative real loss $\ell : W \to \hat{W} \to \mathbb{R}$, threshold $\rho > 0$, $\alpha < 0$,
and integrable $\ell(W, \phi(X))$,
$$\int \ell(w, \phi(x)) \, d(P_W \otimes \kappa) \ge
  \rho \left(\left(\exp\left(-\frac{1}{\beta} I_\alpha(P_W, \kappa)\right)
    \left(1 - L_W(\rho)\right)^{1/\beta}\right)\right).\mathrm{toReal}.$$ -/
theorem integral_detEstimator_ge_smallBall_negSibsonMutualInfo {ℓ : W → Wh → ℝ}
    (hl : Measurable (uncurry ℓ)) (hl_nn : ∀ w wh, 0 ≤ ℓ w wh)
    (PW : Measure W) [IsProbabilityMeasure PW] (κ : Kernel W Xobs) [IsMarkovKernel κ]
    (h_ac : PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)) {ϕ : Xobs → Wh} (hϕ : Measurable ϕ)
    (hint : Integrable (fun p : W × Xobs ↦ ℓ p.1 (ϕ p.2)) (PW ⊗ₘ κ))
    {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ} (hα : α < 0) :
    let β := α / (α - 1)
    ρ * (EReal.exp (-(((1 / β : ℝ) : EReal) * (negSibsonMutualInfo α PW κ : EReal))) *
      (1 - realSmallBallProb PW ℓ ρ) ^ (1 / β)).toReal ≤
      ∫ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  intro β
  set ℓ' : W → Wh → ℝ≥0∞ := fun w wh ↦ ENNReal.ofReal (ℓ w wh)
  have hl' : Measurable (uncurry ℓ') := hl.ennreal_ofReal
  have hmain := lintegral_detEstimator_ge_smallBall_negSibsonMutualInfo hl' PW κ h_ac hϕ
    (ENNReal.ofReal ρ) hα
  dsimp only at hmain
  rw [smallBallProb_ofReal PW ℓ hρ.le, mul_assoc] at hmain
  have hRHS : ∫⁻ p, ℓ' p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) =
      ENNReal.ofReal (∫ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun p ↦ hl_nn p.1 (ϕ p.2))).symm
  rw [hRHS] at hmain
  have h_le_top : ∫ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) ≥ 0 :=
    integral_nonneg fun p ↦ hl_nn p.1 (ϕ p.2)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rw [ENNReal.toReal_ofReal h_le_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le] at htoReal
  exact htoReal

/-- **Corollary 5, Equation (41) (`conference_041818.tex:450-453`, Markov estimator `avgRisk`
form)**: at $\alpha = -\infty$ (without requiring any absolute-continuity assumption),
$$\mathrm{avgRisk}(\ell, \kappa, \eta, P_W) \ge
  \rho \exp\left(-\mathcal{L}^c(P_W, \kappa)\right)\left(1 - L_W(\rho)\right).$$ -/
theorem avgRisk_ge_smallBall_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (η : Kernel Xobs Wh) [IsMarkovKernel η] (ρ : ℝ≥0∞) :
    ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) * (1 - smallBallProb PW ℓ ρ) ≤
      avgRisk ℓ κ η PW := by
  set Pjoint : Measure (W × Wh) := PW ⊗ₘ (η ∘ₖ κ)
  have hfst : Pjoint.fst = PW := Measure.fst_compProd PW (η ∘ₖ κ)
  set E : Set (W × Wh) := {p | ρ < uncurry ℓ p}
  have hE_meas : MeasurableSet E := hl measurableSet_Ioi
  have hcor2 := measure_joint_ge_iInf_mul_exp_maximalCostLeakage Pjoint hE_meas
  rw [hfst, maximalCostLeakage_compProd] at hcor2
  have hslice_le : 1 - smallBallProb PW ℓ ρ ≤ ⨅ wh : Wh, PW {w : W | (w, wh) ∈ E} :=
    one_sub_smallBallProb_le_iInf_gt hl PW ρ
  have hdpi : EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) ≤
      EReal.exp (-(kernelMaximalCostLeakage PW (η ∘ₖ κ) : EReal)) :=
    EReal.exp_monotone (EReal.neg_le_neg_iff.2
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (kernelMaximalCostLeakage_comp_le PW κ η)))
  have hprob : EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
      (1 - smallBallProb PW ℓ ρ) ≤ Pjoint E := by
    rw [mul_comm]
    exact (mul_le_mul hslice_le hdpi zero_le zero_le).trans hcor2
  have hsub_E : E ⊆ {p | ρ ≤ uncurry ℓ p} :=
    fun p (hp : ρ < uncurry ℓ p) ↦ (le_of_lt hp : ρ ≤ uncurry ℓ p)
  have hmarkov : ρ * Pjoint E ≤ ∫⁻ p, uncurry ℓ p ∂Pjoint :=
    (mul_le_mul_right (measure_mono hsub_E) ρ).trans (mul_meas_ge_le_lintegral hl ρ)
  rw [mul_assoc, avgRisk_eq_lintegral_compProd hl PW κ η]
  exact (mul_le_mul_right hprob ρ).trans hmarkov

/-- **Corollary 5, Equation (41) (`conference_041818.tex:450-453`, deterministic estimator
$\hat{W} = \phi(X)$ form)**: maximal-cost leakage small-ball lower bound for every measurable
estimator $\phi : X_{\mathrm{obs}} \to \hat{W}$. -/
theorem lintegral_detEstimator_ge_smallBall_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] {ϕ : Xobs → Wh} (hϕ : Measurable ϕ) (ρ : ℝ≥0∞) :
    ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) * (1 - smallBallProb PW ℓ ρ) ≤
      ∫⁻ p, ℓ p.1 (ϕ p.2) ∂(PW ⊗ₘ κ) := by
  rw [← avgRisk_deterministic hl PW κ hϕ]
  exact avgRisk_ge_smallBall_kernelMaximalCostLeakage hl PW κ (Kernel.deterministic ϕ hϕ) ρ

/-- **Corollary 5, Equation (41) (`ProbabilityTheory.bayesRisk` lower bound)**: estimator-free
maximal-cost leakage lower bound on `ProbabilityTheory.bayesRisk ℓ κ PW`. -/
theorem bayesRisk_ge_smallBall_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (ρ : ℝ≥0∞) :
    ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) * (1 - smallBallProb PW ℓ ρ) ≤
      bayesRisk ℓ κ PW :=
  le_iInf₂ fun η hη ↦ by
    have : IsMarkovKernel η := hη
    exact avgRisk_ge_smallBall_kernelMaximalCostLeakage hl PW κ η ρ

/-- **Corollary 5, Equation (41) (`detBayesRisk` lower bound)**: estimator-free maximal-cost
leakage lower bound on `detBayesRisk ℓ PW κ`. -/
theorem detBayesRisk_ge_smallBall_kernelMaximalCostLeakage {ℓ : W → Wh → ℝ≥0∞}
    (hl : Measurable (uncurry ℓ)) (PW : Measure W) [IsProbabilityMeasure PW]
    (κ : Kernel W Xobs) [IsMarkovKernel κ] (ρ : ℝ≥0∞) :
    ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) * (1 - smallBallProb PW ℓ ρ) ≤
      detBayesRisk ℓ PW κ :=
  (bayesRisk_ge_smallBall_kernelMaximalCostLeakage hl PW κ ρ).trans
    (bayesRisk_le_detBayesRisk hl PW κ)

end Corollary5

/-! ### Non-Vacuity Check on a Genuine Binary Symmetric Channel (`Bool`) -/

section NonVacuity

private lemma measure_eq_sum_singleton {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) (s : Set A) :
    μ s = ∑ a : A, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a * μ {a} := by
  rw [← lintegral_fintype, lintegral_indicator MeasurableSet.of_discrete,
    lintegral_const, Measure.restrict_apply_univ, one_mul]

private noncomputable def unifBool : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool := by
  refine ⟨?_⟩
  simp only [unifBool, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private lemma unifBool_singleton (b : Bool) : unifBool {b} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rcases b <;> simp [unifBool]

private noncomputable def bscQuarter : Kernel Bool Bool where
  toFun w := ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac w +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!w)
  measurable' := measurable_of_finite _

private lemma isMarkovKernel_bscQuarter : IsMarkovKernel bscQuarter := by
  refine ⟨fun w ↦ ⟨?_⟩⟩
  change (((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac w +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!w)) Set.univ = 1
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) + 1 / 4 = 1)

private lemma bscQuarter_singleton (w x : Bool) :
    bscQuarter w {x} = if x = w then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  change (((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac w +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!w)) {x} = _
  rcases w <;> rcases x <;> simp

private lemma exp_neg_mul_pos_of_lt_top (c : ℝ) {I : ℝ≥0∞} (hI : I < ∞) :
    0 < EReal.exp (-((c : EReal) * (I : EReal))) := by
  lift I to ℝ≥0 using hI.ne
  have hcoe : ((I : ℝ≥0∞) : EReal) = ((I : ℝ) : EReal) := rfl
  rw [hcoe, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe]
  exact ENNReal.ofReal_pos.2 (Real.exp_pos _)

/-- **Non-vacuity sanity check on `Bool`**: for a uniform binary prior $W \sim \mathrm{Ber}(1/2)$
observed through a non-degenerate Binary Symmetric Channel `bscQuarter` with crossover probability
$1/4$ (neither independent nor noiseless):
1. All standing hypotheses of Corollaries 4 and 5 hold jointly (`IsProbabilityMeasure`,
   `IsMarkovKernel`, and `PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)`).
2. Both `negSibsonMutualInfo (-1) PW κ` and `kernelMaximalCostLeakage PW κ` are strictly finite.
3. For Hamming ($0$-$1$) loss at $\rho = 1/2$, both the Corollary 5 finite-$\alpha$ lower bound
   ($\alpha = -1$) and the $\alpha = -\infty$ lower bound on `ProbabilityTheory.bayesRisk` are
   strictly positive and strictly finite.
4. For the shifted positive loss $\ell(w, \hat{w}) \in \{1, 2\}$ and estimator $\phi = \mathrm{id}$,
   both Corollary 4's Equation (37) lower bound ($\alpha = -1$) and repaired Equation (38) lower
   bound are strictly positive and strictly finite. -/
theorem bool_bsc_bayesianRisk_bounds_pos :
    let ℓ01 : Bool → Bool → ℝ≥0∞ := fun w wh ↦ if w = wh then 0 else 1
    let ℓ12 : Bool → Bool → ℝ≥0∞ := fun w wh ↦ if w = wh then 1 else 2
    ∃ (PW : Measure Bool) (κ : Kernel Bool Bool),
      IsProbabilityMeasure PW ∧
      IsMarkovKernel κ ∧
      (PW ⊗ₘ κ ≪ PW.prod (κ ∘ₘ PW)) ∧
      negSibsonMutualInfo (-1) PW κ < ∞ ∧
      kernelMaximalCostLeakage PW κ < ∞ ∧
      (let ρ : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)
       let α : ℝ := -1
       let β : ℝ := α / (α - 1)
       let b40 := ρ * EReal.exp (-(((1 / β : ℝ) : EReal) *
         (negSibsonMutualInfo α PW κ : EReal))) *
           (1 - smallBallProb PW ℓ01 ρ) ^ (1 / β)
       let b41 := ρ * EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
         (1 - smallBallProb PW ℓ01 ρ)
       0 < b40 ∧ b40 ≤ bayesRisk ℓ01 κ PW ∧ bayesRisk ℓ01 κ PW < ∞ ∧
       0 < b41 ∧ b41 ≤ bayesRisk ℓ01 κ PW) ∧
      (let α : ℝ := -1
       let β : ℝ := α / (α - 1)
       let PWh := (κ ∘ₘ PW).map id
       let b37 := EReal.exp (((1 / β : ℝ) : EReal) *
         (-(negSibsonMutualInfo α PW κ : EReal) +
           ENNReal.log (essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ^ β ∂PW) PWh)))
       let b38 := EReal.exp (-(kernelMaximalCostLeakage PW κ : EReal)) *
         essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ∂PW) PWh
       0 < b37 ∧ b37 ≤ ∫⁻ p, ℓ12 p.1 p.2 ∂(PW ⊗ₘ κ) ∧
       0 < b38 ∧ b38 ≤ ∫⁻ p, ℓ12 p.1 p.2 ∂(PW ⊗ₘ κ)) := by
  intro ℓ01 ℓ12
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have : IsMarkovKernel bscQuarter := isMarkovKernel_bscQuarter
  have hcomp_sing : ∀ x : Bool, (bscQuarter ∘ₘ unifBool) {x} = unifBool {x} := fun x ↦ by
    rw [Measure.bind_apply (MeasurableSet.singleton x) bscQuarter.aemeasurable,
      lintegral_fintype, Fintype.sum_bool, unifBool_singleton, unifBool_singleton,
      bscQuarter_singleton, bscQuarter_singleton, unifBool_singleton]
    rcases x with _ | _
    · change ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
        ((3 / 4 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) * (1 / 2) + (3 / 4) * (1 / 2) = 1 / 2)
    · change ((3 / 4 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) +
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) * (1 / 2) + (1 / 4) * (1 / 2) = 1 / 2)
  have hcomp_eq : bscQuarter ∘ₘ unifBool = unifBool := by
    ext s _
    rw [measure_eq_sum_singleton, measure_eq_sum_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hcomp_sing x]
  have hprod_pos : ∀ z : Bool × Bool, (unifBool.prod unifBool) {z} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rintro ⟨w, x⟩
    have hsing : ({(w, x)} : Set (Bool × Bool)) = {w} ×ˢ {x} := by ext p; cases p; simp
    rw [hsing, Measure.prod_prod, unifBool_singleton, unifBool_singleton, ← ENNReal.coe_mul]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4)
  have hjoint_ge : ∀ z : Bool × Bool, ((1 / 8 : ℝ≥0) : ℝ≥0∞) ≤ (unifBool ⊗ₘ bscQuarter) {z} := by
    rintro ⟨w, x⟩
    rw [Measure.compProd_apply (MeasurableSet.singleton (w, x)), lintegral_fintype,
      Fintype.sum_bool, unifBool_singleton, unifBool_singleton]
    have hpre_t : Prod.mk true ⁻¹' {(w, x)} = if w = true then {x} else ∅ := by
      ext y; rcases w <;> simp [eq_comm]
    have hpre_f : Prod.mk false ⁻¹' {(w, x)} = if w = false then {x} else ∅ := by
      ext y; rcases w <;> simp [eq_comm]
    rw [hpre_t, hpre_f]
    rcases w with _ | _ <;> rcases x with _ | _ <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, measure_empty, zero_mul,
        zero_add, add_zero, bscQuarter_singleton] <;>
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe] <;>
      exact NNReal.coe_le_coe.1 (by norm_num)
  have h_ac : unifBool ⊗ₘ bscQuarter ≪ unifBool.prod (bscQuarter ∘ₘ unifBool) := by
    rw [hcomp_eq]
    intro s hs0
    rw [measure_eq_sum_singleton]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ s
    · exfalso
      have h0 : (unifBool.prod unifBool) {z} ≤ (unifBool.prod unifBool) s :=
        measure_mono (singleton_subset_iff.2 hz)
      rw [hs0, hprod_pos z] at h0
      exact absurd h0 (by simp)
    · simp [hz]
  have hdom : unifBool.prod unifBool ≤ ((2 : ℝ≥0) : ℝ≥0∞) • (unifBool ⊗ₘ bscQuarter) := by
    intro s
    rw [smul_apply, smul_eq_mul, measure_eq_sum_singleton, measure_eq_sum_singleton,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : z ∈ s
    · simp only [Set.indicator_of_mem hz, one_mul, hprod_pos z]
      calc ((1 / 4 : ℝ≥0) : ℝ≥0∞)
          = ((2 : ℝ≥0) : ℝ≥0∞) * ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul]; exact_mod_cast (by norm_num : (1 / 4 : ℝ≥0) = 2 * (1 / 8))
        _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) * (unifBool ⊗ₘ bscQuarter) {z} :=
            mul_le_mul_right (hjoint_ge z) _
    · simp [Set.indicator_of_notMem hz]
  have hmax_le : maxDiv (unifBool.prod unifBool) (unifBool ⊗ₘ bscQuarter) ≤
      ENNReal.ofReal (Real.log 2) := by
    rw [maxDiv_le_ofReal_iff (Real.log_nonneg (by norm_num)),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h2 : ENNReal.ofReal (2 : ℝ) = ((2 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (2 : ℝ) = ((2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
    rwa [h2]
  have hLc_lt : kernelMaximalCostLeakage unifBool bscQuarter < ∞ := by
    refine (?_ : kernelMaximalCostLeakage unifBool bscQuarter ≤
      ENNReal.ofReal (Real.log 2)).trans_lt ENNReal.ofReal_lt_top
    rw [kernelMaximalCostLeakage_def]
    refine le_trans ?_ hmax_le
    exact sInf_le ⟨unifBool, inferInstance, rfl⟩
  have hI_lt : negSibsonMutualInfo (-1) unifBool bscQuarter < ∞ := by
    have hle : negSibsonMutualInfo (-1) unifBool bscQuarter ≤
        (-negRenyiDiv (-1) (unifBool ⊗ₘ bscQuarter) (unifBool.prod unifBool)).toENNReal := by
      rw [← negSibsonMI_compProd]
      have h := negSibsonMI_le_of_isProbabilityMeasure (-1) (unifBool ⊗ₘ bscQuarter) unifBool
      rwa [Measure.fst_compProd] at h
    refine hle.trans_lt ?_
    have hmono := extRenyiDiv_mono (ν := unifBool ⊗ₘ bscQuarter) (μ := unifBool.prod unifBool)
      (a := (⊥ : EReal)) (b := ((-1 : ℝ) : EReal)) bot_le
    dsimp only at hmono
    rw [extRenyiDiv_bot, extRenyiDiv_coe_of_neg (by norm_num)] at hmono
    have hneg_le : -negRenyiDiv (-1) (unifBool ⊗ₘ bscQuarter) (unifBool.prod unifBool) ≤
        (maxDiv (unifBool.prod unifBool) (unifBool ⊗ₘ bscQuarter) : EReal) := by
      simpa using EReal.neg_le_neg_iff.2 hmono
    have hmax_lt : maxDiv (unifBool.prod unifBool) (unifBool ⊗ₘ bscQuarter) < ∞ :=
      hmax_le.trans_lt ENNReal.ofReal_lt_top
    exact (EReal.toENNReal_le_toENNReal hneg_le).trans_lt (by simpa using hmax_lt)
  refine ⟨unifBool, bscQuarter, inferInstance, inferInstance, h_ac, hI_lt, hLc_lt, ?_, ?_⟩
  · dsimp only
    have hsb : smallBallProb unifBool ℓ01 ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [smallBallProb_def]
      have h_wh : ∀ wh : Bool,
          unifBool {w : Bool | ℓ01 w wh ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)} =
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) := fun wh ↦ by
        have hset : {w : Bool | ℓ01 w wh ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞)} = {wh} := by
          ext w; rcases w <;> rcases wh <;> simp [ℓ01]
        rw [hset, unifBool_singleton]
      simp_rw [h_wh]
      exact ciSup_const
    have hsub_half : (1 : ℝ≥0∞) - ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by rfl, ← ENNReal.coe_sub]
      refine congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (NNReal.eq ?_)
      rw [NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
      norm_num
    have hexp40_pos : 0 < EReal.exp (-(((1 / ((-1 : ℝ) / ((-1 : ℝ) - 1)) : ℝ) : EReal) *
        (negSibsonMutualInfo (-1) unifBool bscQuarter : EReal))) :=
      exp_neg_mul_pos_of_lt_top _ hI_lt
    have hexp41_pos : 0 < EReal.exp (-(kernelMaximalCostLeakage unifBool bscQuarter : EReal)) := by
      simpa using exp_neg_mul_pos_of_lt_top 1 hLc_lt
    have hrisk_lt : bayesRisk ℓ01 bscQuarter unifBool < ∞ := by
      refine bayesRisk_lt_top bscQuarter unifBool (C := 1) fun w wh ↦ ?_
      rcases w <;> rcases wh <;> simp [ℓ01]
    refine ⟨?_, bayesRisk_ge_smallBall_negSibsonMutualInfo (measurable_of_finite _) unifBool
      bscQuarter h_ac _ (by norm_num : (-1 : ℝ) < 0), hrisk_lt, ?_,
      bayesRisk_ge_smallBall_kernelMaximalCostLeakage (measurable_of_finite _) unifBool
        bscQuarter _⟩
    · rw [hsb, hsub_half]
      refine ENNReal.mul_pos (ENNReal.mul_pos (by simp) hexp40_pos.ne').ne' ?_
      exact (ENNReal.rpow_pos (by simp) ENNReal.coe_ne_top).ne'
    · rw [hsb, hsub_half]
      exact ENNReal.mul_pos (ENNReal.mul_pos (by simp) hexp41_pos.ne').ne' (by simp)
  · dsimp only
    have hβ_val : (-1 : ℝ) / ((-1 : ℝ) - 1) = 1 / 2 := by norm_num
    have h37_le : EReal.exp (((1 / ((-1 : ℝ) / ((-1 : ℝ) - 1)) : ℝ) : EReal) *
        (-(negSibsonMutualInfo (-1) unifBool bscQuarter : EReal) +
          ENNReal.log (essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ^
            ((-1 : ℝ) / ((-1 : ℝ) - 1)) ∂unifBool) ((bscQuarter ∘ₘ unifBool).map id)))) ≤
        ∫⁻ p, ℓ12 p.1 p.2 ∂(unifBool ⊗ₘ bscQuarter) :=
      lintegral_detEstimator_ge_exp_negSibsonMutualInfo (measurable_of_finite _) unifBool
        bscQuarter h_ac measurable_id (by norm_num : (-1 : ℝ) < 0)
    have h38_le : EReal.exp (-(kernelMaximalCostLeakage unifBool bscQuarter : EReal)) *
        essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ∂unifBool) ((bscQuarter ∘ₘ unifBool).map id) ≤
        ∫⁻ p, ℓ12 p.1 p.2 ∂(unifBool ⊗ₘ bscQuarter) :=
      lintegral_detEstimator_ge_exp_kernelMaximalCostLeakage (measurable_of_finite _) unifBool
        bscQuarter measurable_id
    have hess_pos1 : 1 ≤ essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ^
        ((-1 : ℝ) / ((-1 : ℝ) - 1)) ∂unifBool) ((bscQuarter ∘ₘ unifBool).map id) := by
      rw [Measure.map_id, hcomp_eq]
      refine (essInf_const' (μ := unifBool) (1 : ℝ≥0∞)) ▸ essInf_mono_ae (Eventually.of_forall
        fun wh ↦ ?_)
      have hge1 : ∀ w : Bool, (1 : ℝ≥0∞) ≤ ℓ12 w wh ^ ((-1 : ℝ) / ((-1 : ℝ) - 1)) := fun w ↦ by
        rw [hβ_val]
        rcases w <;> rcases wh <;> simp only [ℓ12, ↓reduceIte, Bool.false_eq_true,
          ENNReal.one_rpow, le_rfl]
        all_goals
          exact ENNReal.one_rpow ((1 : ℝ) / 2) ▸
            ENNReal.rpow_le_rpow (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Bool, 1 ∂unifBool :=
            ((lintegral_const (μ := unifBool) 1).trans (by rw [measure_univ, mul_one])).symm
        _ ≤ ∫⁻ w, ℓ12 w wh ^ ((-1 : ℝ) / ((-1 : ℝ) - 1)) ∂unifBool := lintegral_mono hge1
    have hess_pos2 : 1 ≤ essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ∂unifBool)
        ((bscQuarter ∘ₘ unifBool).map id) := by
      rw [Measure.map_id, hcomp_eq]
      refine (essInf_const' (μ := unifBool) (1 : ℝ≥0∞)) ▸ essInf_mono_ae (Eventually.of_forall
        fun wh ↦ ?_)
      have hge1 : ∀ w : Bool, (1 : ℝ≥0∞) ≤ ℓ12 w wh := fun w ↦ by
        rcases w <;> rcases wh <;> simp [ℓ12]
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Bool, 1 ∂unifBool :=
            ((lintegral_const (μ := unifBool) 1).trans (by rw [measure_univ, mul_one])).symm
        _ ≤ ∫⁻ w, ℓ12 w wh ∂unifBool := lintegral_mono hge1
    have hb37_pos : 0 < EReal.exp (((1 / ((-1 : ℝ) / ((-1 : ℝ) - 1)) : ℝ) : EReal) *
        (-(negSibsonMutualInfo (-1) unifBool bscQuarter : EReal) +
          ENNReal.log (essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ^
            ((-1 : ℝ) / ((-1 : ℝ) - 1)) ∂unifBool) ((bscQuarter ∘ₘ unifBool).map id)))) := by
      rw [← rpow_mul_exp_neg_eq_exp_add (by norm_num : (0 : ℝ) < 1 / ((-1 : ℝ) / ((-1 : ℝ) - 1)))]
      have hpow_pos : (0 : ℝ≥0∞) < essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ^
          ((-1 : ℝ) / ((-1 : ℝ) - 1)) ∂unifBool) ((bscQuarter ∘ₘ unifBool).map id) ^
          (1 / ((-1 : ℝ) / ((-1 : ℝ) - 1))) := by
        calc (0 : ℝ≥0∞) < 1 ^ (1 / ((-1 : ℝ) / ((-1 : ℝ) - 1))) := by simp
          _ ≤ _ := ENNReal.rpow_le_rpow hess_pos1 (by norm_num)
      exact ENNReal.mul_pos hpow_pos.ne' (exp_neg_mul_pos_of_lt_top _ hI_lt).ne'
    have hb38_pos : 0 < EReal.exp (-(kernelMaximalCostLeakage unifBool bscQuarter : EReal)) *
        essInf (fun wh ↦ ∫⁻ w, ℓ12 w wh ∂unifBool)
          ((bscQuarter ∘ₘ unifBool).map id) := by
      have hexp_pos : 0 < EReal.exp (-(kernelMaximalCostLeakage unifBool bscQuarter : EReal)) := by
        simpa using exp_neg_mul_pos_of_lt_top 1 hLc_lt
      exact ENNReal.mul_pos hexp_pos.ne' (zero_lt_one.trans_le hess_pos2).ne'
    exact ⟨hb37_pos, h37_le, hb38_pos, h38_le⟩

end NonVacuity

end Papers.arxiv_2202_03951
