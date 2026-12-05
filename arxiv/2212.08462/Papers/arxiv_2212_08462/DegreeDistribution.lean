module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.AnnealedIdentities
public import PaperLib.Analysis.Asymptotics.KaramataAbelian
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Probability.Distributions.ParetoProduct
public import PaperLib.Probability.Distributions.CountConvergence
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Degree Distribution and Scaling Limits

This module formalizes Karamata's Tauberian equivalence for Laplace–Stieltjes transforms, the
Pareto product tail asymptotic, and Theorem 1(i)–(ii) for the inhomogeneous random graph ensemble
`inhomogeneousGraphMeasure n α ε` with $\alpha \in (0, 1)$. Theorem 1(iii) on joint degree
behaviour is formalized in `Papers.arxiv_2212_08462.JointDegrees`.

## Main results

- `karamata_tauberian_laplace_iff`: Karamata's Tauberian equivalence relating
  $1 - \mathbb{E}[\mathrm{e}^{-s X}] \sim \Gamma(1 - \alpha) s^\alpha L(s^{-1})$ as $s \to 0^+$
  to $\mathbb{P}(X > x) \sim x^{-\alpha} L(x)$ as $x \to +\infty$.
- `pareto_product_tail_ge_isEquivalent` (and `ProbabilityTheory.pareto_mul_tail_isEquivalent`):
  asymptotic tail $\mathbb{P}(W_1 W_2 > x) \sim \mathbb{P}(W_1 W_2 \ge x) \sim
  \alpha x^{-\alpha} \log x$.
- `tendsto_expected_edgeConnProb_div`, `theorem1_i_fixed_n`, `theorem1_i_seq`,
  `theorem1_i_critical`: expected degree scaling as $\varepsilon \downarrow 0$ and at the
  critical scale $\varepsilon_n = n^{-1/\alpha}$.
- `mixedPoissonDegreeMeasure`, `theorem1_ii_tendstoInDistribution`,
  `theorem1_ii_tendstoInDistribution_real`, `theorem1_ii_tail`: convergence in distribution of
  typical vertex degrees to the mixed Poisson law with rate $\Gamma(1 - \alpha) W^\alpha$, and
  its $\Gamma(1 - \alpha) x^{-1}$ tail asymptotic.

## Source correspondence

- `RevisedversionOct2024.tex`: Theorem 5
  (`\label{app: Tauberian}`, line 603), Lemma 6 (`\label{lemma:product}`, line 616), and
  Theorem 1(i)–(ii) (`\label{Th1}`, lines 313–326; eqs. `\label{eq:expectdeg}` line 318 and
  `\label{eq:taildegree}` line 324; proofs in Section 4 `\label{Proof: Th 1}`, line 600).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Set Asymptotics
open scoped Topology Finset ENNReal NNReal Nat

/-! ### Shared Helpers -/

/-- Almost every sample from the product of two $\mathrm{Pareto}(1, \alpha)$ measures has both
coordinates at least $1$. -/
lemma ae_paretoProd_mem_Ici (α : ℝ) (hα : 0 < α) :
    ∀ᵐ p : ℝ × ℝ ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)),
      1 ≤ p.1 ∧ 1 ≤ p.2 := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h1 := (Measure.quasiMeasurePreserving_fst
    (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)).ae
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  have h2 := (Measure.quasiMeasurePreserving_snd
    (μ := paretoMeasure 1 α) (ν := paretoMeasure 1 α)).ae
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)
  exact h1.and h2

private lemma rpow_neg_inv_mul_rpow {α x : ℝ} (hα : α ≠ 0) (hx : 0 ≤ x) :
    (x ^ (-1 / α)) ^ α = x⁻¹ := by
  rw [← Real.rpow_mul hx, show (-1 / α) * α = -1 by field_simp [hα], Real.rpow_neg_one]

private lemma exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

/-- Integrability of $z \mapsto \mathrm{e}^{-\varepsilon c z}$ under $\mathrm{Pareto}(1, \alpha)$
for $\alpha > 0$ and $\varepsilon, c \ge 0$. -/
lemma integrable_exp_neg_mul {α ε c : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    Integrable (fun z : ℝ ↦ Real.exp (-(ε * c * z))) (paretoMeasure 1 α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with z hz
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_neg_le_one (mul_nonneg (mul_nonneg hε hc) (zero_le_one.trans hz))

/-- Unit-interval bounds for $(1 - t) \mathrm{e}^{-\varepsilon x y} + t$ when $t \in [0, 1]$ and
$\varepsilon, x, y \ge 0$. -/
lemma one_sub_mul_exp_add_bounds {t ε x y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (1 - t) * Real.exp (-ε * x * y) + t ∧
      (1 - t) * Real.exp (-ε * x * y) + t ≤ 1 := by
  have hexp : Real.exp (-(ε * x * y)) ≤ 1 := exp_neg_le_one (mul_nonneg (mul_nonneg hε hx) hy)
  rw [show -ε * x * y = -(ε * x * y) by ring]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (Real.exp_nonneg _)) ht0,
    by nlinarith [sub_nonneg.mpr ht1]⟩

/-- Unit-interval bounds for the $\mathrm{Pareto}(1, \alpha)$-integral of a function taking values
in $[0, 1]$ almost everywhere. -/
lemma integral_pareto_Icc_of_ae {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : ∀ᵐ y ∂(paretoMeasure 1 α), 0 ≤ f y ∧ f y ≤ 1) :
    0 ≤ ∫ y, f y ∂(paretoMeasure 1 α) ∧ ∫ y, f y ∂(paretoMeasure 1 α) ≤ 1 := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine ⟨integral_nonneg_of_ae (hf.mono fun _ h ↦ h.1), ?_⟩
  calc ∫ y, f y ∂(paretoMeasure 1 α)
      ≤ ∫ _y, (1 : ℝ) ∂(paretoMeasure 1 α) :=
        integral_mono_of_nonneg (hf.mono fun _ h ↦ h.1) (integrable_const 1)
          (hf.mono fun _ h ↦ h.2)
    _ = 1 := by simp

/-! ### 1. Karamata's Tauberian Theorem for Laplace–Stieltjes Transforms -/

private lemma integral_exp_neg_mul_tail_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * μ.real {ω | t < X ω} =
      s⁻¹ * (1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) := by
  rw [one_sub_laplace_eq_integral_tail hX_meas hX_nonneg hs]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * μ.real {ω | u / s < X ω}) (0 : ℝ) hs
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_div_cancel_left₀ t hs.ne', neg_mul]

/-- Karamata's Tauberian equivalence for Laplace–Stieltjes transforms of non-negative random
variables with regularly varying tail exponent $-\alpha \in (-1, 0)$. -/
theorem karamata_tauberian_laplace_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (hL_meas : Measurable L) :
    ((fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) ~[𝓝[>] 0]
      (fun s ↦ Real.Gamma (1 - α) * s ^ α * L s⁻¹)) ↔
    ((fun x : ℝ ↦ μ.real {ω | x < X ω}) ~[atTop] (fun x ↦ x ^ (-α) * L x)) := by
  refine ⟨fun h_lap ↦ ?_,
    Asymptotics.tendsto_one_sub_laplace_of_isEquivalent_rpow_mul hX_meas hX_nonneg hα0 hα1 hL
      hL_meas⟩
  let f : ℝ → ℝ := fun t ↦ μ.real {ω | t < X ω}
  have hanti : Antitone f := fun _ _ hab ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hab hω
  have hf_meas : Measurable f := hanti.measurable
  have hf_le_one : ∀ t : ℝ, f t ≤ 1 := fun t ↦
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hloc : LocallyIntegrableOn f (Ici 0) volume := by
    refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K _ hK ↦ ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hK.measure_lt_top.ne)).mono'
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact hf_le_one t
  have hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
    intro s hs
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        hf_meas).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hf_le_one t)
  have heq_lap : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      (fun s ↦ Real.Gamma (1 - α) * s ^ (-(1 - α)) * L s⁻¹) := by
    refine (((IsEquivalent.refl (u := fun s : ℝ ↦ s⁻¹) (l := 𝓝[>] 0)).mul h_lap).congr_left
        ?_).congr_right ?_
    · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      exact (integral_exp_neg_mul_tail_eq hX_meas hX_nonneg hs).symm
    · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      have hpow : s⁻¹ * s ^ α = s ^ (-(1 - α)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs, show (-1 : ℝ) + α = -(1 - α) by ring]
      calc s⁻¹ * (Real.Gamma (1 - α) * s ^ α * L s⁻¹)
          = Real.Gamma (1 - α) * (s⁻¹ * s ^ α) * L s⁻¹ := by ring
        _ = Real.Gamma (1 - α) * s ^ (-(1 - α)) * L s⁻¹ := by rw [hpow]
  have h_int := hL.isEquivalent_integral_of_isEquivalent_laplace (by linarith : 0 ≤ 1 - α)
    (Real.Gamma_pos_of_pos (by linarith)) hloc hint (fun _ _ ↦ measureReal_nonneg) heq_lap
  have hΓ : Real.Gamma (1 - α) / Real.Gamma (1 - α + 1) = (1 - α)⁻¹ := by
    rw [Real.Gamma_add_one (by linarith : 1 - α ≠ 0)]
    have hne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hne]
  rw [hΓ] at h_int
  have h_res := hL.isEquivalent_of_integral_isEquivalent_of_monotone
    (inv_pos.mpr (by linarith : 0 < 1 - α)) (by linarith : 0 < 1 - α)
    (Or.inr (hanti.antitoneOn _)) hloc h_int
  refine h_res.congr_right (Eventually.of_forall fun x ↦ ?_)
  have h1α : 1 - α ≠ 0 := by linarith
  dsimp only
  rw [show (1 - α) - 1 = -α by ring, inv_mul_cancel₀ h1α, one_mul]

/-! ### 2. Pareto Product Tail Asymptotic -/

private lemma pareto_prod_eq_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ((paretoMeasure 1 α).prod (paretoMeasure 1 α)) {p : ℝ × ℝ | p.1 * p.2 = x} = 0 := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = x} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const |>.measurableSet
  rw [Measure.prod_apply hs]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hs).aemeasurable).mpr ?_
  refine (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun y₁ hy₁ ↦ ?_
  have hy0 : y₁ ≠ 0 := (zero_lt_one.trans_le hy₁).ne'
  have hpre : (Prod.mk y₁ ⁻¹' {p : ℝ × ℝ | p.1 * p.2 = x}) = {x / y₁} := by
    ext y₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hy0],
      fun h ↦ by rw [h, mul_div_cancel₀ x hy0]⟩
  dsimp only; rw [hpre]; exact hμ_ac Real.volume_singleton

/-- Upper tail asymptotic for the product of two independent `paretoMeasure 1 α` variables
(non-strict inequality). -/
theorem pareto_product_tail_ge_isEquivalent {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦
      ((paretoMeasure 1 α).prod (paretoMeasure 1 α)).real {p : ℝ × ℝ | x ≤ p.1 * p.2})
      ~[atTop] (fun x ↦ α * x ^ (-α) * Real.log x) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  refine (ProbabilityTheory.pareto_mul_tail_isEquivalent hα).congr_left
    (Eventually.of_forall fun x ↦ ?_)
  have hsplit : {p : ℝ × ℝ | x ≤ p.1 * p.2} =
      {p : ℝ × ℝ | x < p.1 * p.2} ∪ {p : ℝ × ℝ | p.1 * p.2 = x} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hdisj : Disjoint {p : ℝ × ℝ | x < p.1 * p.2} {p : ℝ × ℝ | p.1 * p.2 = x} :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp1.ne hp2.symm
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = x} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const |>.measurableSet
  dsimp only
  rw [hsplit, measureReal_union hdisj hm2, measureReal_def _ {p : ℝ × ℝ | p.1 * p.2 = x},
    pareto_prod_eq_zero hα x, ENNReal.toReal_zero, add_zero]

/-! ### 3. Theorem 1(i): Expected Degree Scaling -/

private lemma integral_prod_edgeConnProb_eq {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) =
      1 - ∫ p : ℝ × ℝ, Real.exp (-(ε * (p.1 * p.2)))
        ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α)) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(ε * (p.1 * p.2)))) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_paretoProd_mem_Ici α hα] with p hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_neg_le_one
      (mul_nonneg hε (mul_nonneg (zero_le_one.trans hp.1) (zero_le_one.trans hp.2)))
  have hrew : (fun p : ℝ × ℝ ↦ edgeConnProb ε p.1 p.2) =
      fun p : ℝ × ℝ ↦ 1 - Real.exp (-(ε * (p.1 * p.2))) := by
    ext p; simp only [edgeConnProb_apply]; ring_nf
  rw [hrew, integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul]

/-- Asymptotic scaling of the annealed single-edge connection probability as
$\varepsilon \downarrow 0$. -/
theorem tendsto_expected_edgeConnProb_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ p : ℝ × ℝ, edgeConnProb ε p.1 p.2 ∂((paretoMeasure 1 α).prod (paretoMeasure 1 α))) /
        (Real.Gamma (1 - α) * α * ε ^ α * Real.log ε⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hX_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  have hX_nonneg : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.1 * p.2 :=
    (ae_paretoProd_mem_Ici α hα0).mono fun _ hp ↦
      mul_nonneg (zero_le_one.trans hp.1) (zero_le_one.trans hp.2)
  have heq := Asymptotics.tendsto_one_sub_laplace_of_rpow_mul_log
    hX_meas hX_nonneg hα0 hα1 hα0 (ProbabilityTheory.pareto_mul_tail_isEquivalent hα0)
  have hrhs_ne : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Real.Gamma (1 - α) * α * ε ^ α * Real.log ε⁻¹ ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (1 : ℝ))] with ε (hε : 0 < ε) hinv
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' hα0.ne')
      (Real.rpow_pos_of_pos hε α).ne') (Real.log_pos hinv).ne'
  refine ((isEquivalent_iff_tendsto_one hrhs_ne).mp heq).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Pi.div_apply]; rw [integral_prod_edgeConnProb_eq hα0 hε.le]

/-- Expected degree scaling for fixed $n \ge 2$ as $\varepsilon \downarrow 0$. -/
theorem theorem1_i_fixed_n {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : Fin n) :
    Tendsto (fun ε : ℝ ↦
      (∫ G, (vertexDegree G i : ℝ) ∂(inhomogeneousGraphMeasure n α ε)) /
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * ε ^ α * Real.log (ε ^ α)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_expected_edgeConnProb_div hα0 hα1).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_inhomogeneousGraphMeasure_vertexDegree hα0 hε.le i,
    Real.log_rpow hε, ← neg_neg (Real.log ε), ← Real.log_inv]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  rw [show -((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * ε ^ α * (α * -Real.log ε⁻¹) =
      ((n - 1 : ℕ) : ℝ) * (Real.Gamma (1 - α) * α * ε ^ α * Real.log ε⁻¹) by ring,
    mul_div_mul_left _ _ hn1]

/-- Expected degree scaling along any sequence $\varepsilon_n \to 0^+$ as $n \to \infty$. -/
theorem theorem1_i_seq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (∫ G, (vertexDegree G (i n hn) : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) /
          (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * Real.log ((ε n) ^ α))
      else 0) atTop (𝓝 1) := by
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hε_tendsto, hε_pos⟩
  refine ((tendsto_expected_edgeConnProb_div hα0 hα1).comp hε_gt).congr' ?_
  filter_upwards [hε_pos, eventually_ge_atTop 2] with n hεn hn2
  have hn1 : 1 ≤ n := by omega
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  rw [Function.comp_apply, dite_eq_left hn1,
    integral_inhomogeneousGraphMeasure_vertexDegree hα0 hεn.le (i n hn1),
    Real.log_rpow hεn, ← neg_neg (Real.log (ε n)), ← Real.log_inv,
    show -((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * (α * -Real.log (ε n)⁻¹) =
      ((n - 1 : ℕ) : ℝ) * (Real.Gamma (1 - α) * α * (ε n) ^ α * Real.log (ε n)⁻¹) by ring,
    mul_div_mul_left _ _ hn1_ne]

/-- Critical expected degree asymptotic $\mathbb{E}[D_n(i)] \sim \Gamma(1 - \alpha) \log n$ at
$\varepsilon_n = n^{-1/\alpha}$. -/
theorem theorem1_i_critical {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (∫ G, (vertexDegree G (i n hn) : ℝ)
          ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
          (Real.Gamma (1 - α) * Real.log (n : ℝ))
      else 0) atTop (𝓝 1) := by
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / α)
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp tendsto_natCast_atTop_atTop |>.congr
      fun n ↦ by simp only [Function.comp_apply, ε, neg_div]
  have hratio_n : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only; rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0, one_div]
  have hprod := (theorem1_i_seq hα0 hα1 hε_pos hε_tendsto i).mul hratio_n
  rw [mul_one] at hprod
  refine hprod.congr' ((eventually_ge_atTop 2).mono fun n hn2 ↦ ?_)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  dsimp only [ε]; simp_rw [dite_eq_left hn1]
  rw [rpow_neg_inv_mul_rpow hα0.ne' hn0.le, Real.log_inv]
  have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
  have hΓ_ne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  field_simp [hn_ne, hlog_ne, hΓ_ne, hn1_ne]

/-! ### 4. Theorem 1(ii): Asymptotic Degree Distribution and Tail -/

/-- Limiting mixed Poisson degree distribution with random rate
$\Gamma(1 - \alpha) W^\alpha$, where $W \sim \mathrm{Pareto}(1, \alpha)$. -/
noncomputable def mixedPoissonDegreeMeasure (α : ℝ) : Measure ℕ :=
  TauCeti.Probability.mixedPoissonMeasure
    ((paretoMeasure 1 α).map (fun w : ℝ ↦ Real.toNNReal (Real.Gamma (1 - α) * w ^ α)))

/-- Unfolding lemma for `mixedPoissonDegreeMeasure`. -/
theorem mixedPoissonDegreeMeasure_def (α : ℝ) :
    mixedPoissonDegreeMeasure α =
      TauCeti.Probability.mixedPoissonMeasure
        ((paretoMeasure 1 α).map (fun w : ℝ ↦ Real.toNNReal (Real.Gamma (1 - α) * w ^ α))) := by
  rfl

/-- `mixedPoissonDegreeMeasure α` is a probability measure for $0 < \alpha$. -/
theorem isProbabilityMeasure_mixedPoissonDegreeMeasure {α : ℝ} (hα0 : 0 < α) :
    IsProbabilityMeasure (mixedPoissonDegreeMeasure α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have : IsProbabilityMeasure
      ((paretoMeasure 1 α).map (fun w : ℝ ↦ Real.toNNReal (Real.Gamma (1 - α) * w ^ α))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, measure_univ]⟩
  rw [mixedPoissonDegreeMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_mixedPoissonMeasure

/-- Probability generating function of the limiting mixed Poisson degree distribution for
$\alpha < 1$. -/
theorem pgf_mixedPoissonDegreeMeasure {α : ℝ} (hα1 : α < 1) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.Probability.pgf id (mixedPoissonDegreeMeasure α) t =
      ∫ w : ℝ, Real.exp ((t - 1) * (Real.Gamma (1 - α) * w ^ α)) ∂(paretoMeasure 1 α) := by
  rw [mixedPoissonDegreeMeasure_def, TauCeti.Probability.pgf_mixedPoissonMeasure _ ht, mgf,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
  have hpos : 0 ≤ Real.Gamma (1 - α) * w ^ α :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg (zero_le_one.trans hw) _)
  rw [Real.coe_toNNReal _ hpos]

/-- Probability generating function of `mixedPoissonDegreeMeasure α` written in terms of $1 - t$. -/
lemma pgf_mixedPoissonDegreeMeasure_one_sub {α : ℝ} (hα1 : α < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ k : ℕ, t ^ k ∂(mixedPoissonDegreeMeasure α) =
      ∫ w : ℝ, Real.exp (-(Real.Gamma (1 - α) * (1 - t) * w ^ α)) ∂(paretoMeasure 1 α) := by
  have h := pgf_mixedPoissonDegreeMeasure hα1 ht
  rw [TauCeti.Probability.pgf_def] at h
  simpa only [id_eq, show ∀ w : ℝ, (t - 1) * (Real.Gamma (1 - α) * w ^ α) =
    -(Real.Gamma (1 - α) * (1 - t) * w ^ α) from fun w ↦ by ring] using h

/-- Scaled Laplace transform limit for $\mathrm{Pareto}(1, \alpha)$ at rate $n^{-1/\alpha} c$. -/
lemma tendsto_nat_mul_one_sub_laplace_pareto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * (1 - ∫ y, Real.exp (-((n : ℝ) ^ (-1 / α) * c * y)) ∂(paretoMeasure 1 α)))
      atTop (𝓝 (Real.Gamma (1 - α) * c ^ α)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have : IsProbabilityMeasure (paretoMeasure 1 α) :=
      isProbabilityMeasure_paretoMeasure zero_lt_one hα0
    simp [Real.zero_rpow hα0.ne']
  · let μ := paretoMeasure 1 α
    have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
    let F : ℕ → ℝ → ℝ := fun n u ↦
      Real.exp (-u) * ((n : ℝ) * μ.real (Ioi (u / ((n : ℝ) ^ (-1 / α) * c))))
    let bound : ℝ → ℝ := fun u ↦ c ^ α * (Real.exp (-u) * u ^ (-α))
    have hns : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * ((n : ℝ) ^ (-1 / α) * c) ^ α = c ^ α := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.mul_rpow (Real.rpow_nonneg hn0.le _) hc_pos.le,
        rpow_neg_inv_mul_rpow hα0.ne' hn0.le, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    have hF_eq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (1 - ∫ y, Real.exp (-((n : ℝ) ^ (-1 / α) * c * y)) ∂μ) =
          ∫ u in Ioi (0 : ℝ), F n u := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs_pos : 0 < (n : ℝ) ^ (-1 / α) * c :=
        mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hc_pos
      have hrep := Asymptotics.one_sub_laplace_eq_integral_tail (μ := μ) (X := id)
        measurable_id ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono
          fun _ hw ↦ zero_le_one.trans hw) hs_pos
      have hrew : (fun y : ℝ ↦ Real.exp (-((n : ℝ) ^ (-1 / α) * c * y))) =
          fun y : ℝ ↦ Real.exp (-(((n : ℝ) ^ (-1 / α) * c) * id y)) := by
        ext y; simp [mul_assoc]
      rw [hrew, hrep, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [F]; rw [mul_left_comm]; rfl
    have hF_meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hs_pos : 0 < (n : ℝ) ^ (-1 / α) * c :=
        mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hc_pos
      have hanti : Antitone (fun u : ℝ ↦ μ.real (Ioi (u / ((n : ℝ) ^ (-1 / α) * c)))) :=
        fun _ _ hu ↦ measureReal_mono (Ioi_subset_Ioi (div_le_div_of_nonneg_right hu hs_pos.le))
      exact ((Real.measurable_exp.comp measurable_neg).mul
        (measurable_const.mul hanti.measurable)).aestronglyMeasurable
    have hF_bound : ∀ᶠ n : ℕ in atTop, ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖F n u‖ ≤ bound u := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      let s : ℝ := (n : ℝ) ^ (-1 / α) * c
      have hs_pos : 0 < s := mul_pos (Real.rpow_pos_of_pos hn_pos _) hc_pos
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [F, bound]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg hn_pos.le measureReal_nonneg))]
      have hle : (n : ℝ) * μ.real (Ioi (u / s)) ≤ c ^ α * u ^ (-α) := by
        rcases le_or_gt 1 (u / s) with hus | hus
        · rw [ProbabilityTheory.paretoMeasure_real_Ioi zero_lt_one hα0 hus, one_div,
            Real.inv_rpow (div_nonneg hu.le hs_pos.le), Real.div_rpow hu.le hs_pos.le,
            inv_div, div_eq_mul_inv, ← Real.rpow_neg hu.le, ← mul_assoc, hns n hn]
        · have hprob1 : μ.real (Ioi (u / s)) ≤ 1 :=
            (measureReal_mono (subset_univ _)).trans_eq probReal_univ
          have hn_eq : (n : ℝ) = c ^ α * s ^ (-α) := by
            rw [Real.rpow_neg hs_pos.le]; dsimp only [s]; rw [← hns n hn]
            field_simp [(Real.rpow_pos_of_pos hs_pos α).ne']
          calc (n : ℝ) * μ.real (Ioi (u / s))
              ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hprob1 hn_pos.le
            _ = c ^ α * s ^ (-α) := by rw [mul_one, hn_eq]
            _ ≤ c ^ α * u ^ (-α) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hu ((div_lt_one hs_pos).mp hus).le
                  (neg_nonpos.mpr hα0.le))
                (Real.rpow_nonneg hc_pos.le _)
      calc Real.exp (-u) * ((n : ℝ) * μ.real (Ioi (u / s)))
          ≤ Real.exp (-u) * (c ^ α * u ^ (-α)) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        _ = c ^ α * (Real.exp (-u) * u ^ (-α)) := by ring
    have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
      have h0 := Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (s := 1 - α) (by linarith) le_rfl
      exact (h0.congr_fun (fun u _ ↦ by rw [mul_comm, show (1 - α) - 1 = -α by ring])
        measurableSet_Ioi).const_mul (c ^ α)
    have hptwise : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
        Tendsto (fun n ↦ F n u) atTop (𝓝 (c ^ α * (Real.exp (-u) * u ^ (-α)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hs_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / α) * c) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          ((tendsto_rpow_neg_atTop (by positivity : 0 < 1 / α)).comp
            tendsto_natCast_atTop_atTop |>.congr fun n ↦ by simp [neg_div]).mul_const c
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hs_lim.eventually_le_const hu] with n hn hsu
      have hs_pos : 0 < (n : ℝ) ^ (-1 / α) * c :=
        mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) hc_pos
      have hus : 1 ≤ u / ((n : ℝ) ^ (-1 / α) * c) := (one_le_div hs_pos).mpr hsu
      dsimp only [F]
      rw [ProbabilityTheory.paretoMeasure_real_Ioi zero_lt_one hα0 hus, one_div,
        Real.inv_rpow (div_nonneg hu.le hs_pos.le), Real.div_rpow hu.le hs_pos.le,
        inv_div, div_eq_mul_inv, ← Real.rpow_neg hu.le, ← mul_assoc (n : ℝ), hns n hn]
      ring
    have hint_lim := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
      hbound_int hptwise
    have hint_val : ∫ u in Ioi (0 : ℝ), c ^ α * (Real.exp (-u) * u ^ (-α)) =
        Real.Gamma (1 - α) * c ^ α := by
      rw [integral_const_mul]
      have h0 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-α) =
          ∫ u in Ioi (0 : ℝ), u ^ ((1 - α) - 1) * Real.exp (-(1 * u)) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          rw [one_mul, mul_comm, show (1 - α) - 1 = -α by ring]
      rw [h0, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith) zero_lt_one,
        Real.one_rpow, one_mul, mul_comm]
    rw [hint_val] at hint_lim
    exact hint_lim.congr' (hF_eq.mono fun _ h ↦ h.symm)

/-- Exponential limit $(1 + g(n))^{n - k} \to \mathrm{e}^t$ whenever $n g(n) \to t$. -/
lemma tendsto_one_add_pow_sub_exp_of_tendsto {g : ℕ → ℝ} {t : ℝ} (k : ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ (1 + g n) ^ (n - k)) atTop (𝓝 (Real.exp t)) := by
  have hgn : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((n : ℝ) * g n)) atTop (𝓝 (0 * t)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hg
    rw [zero_mul] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have h1g : Tendsto (fun n : ℕ ↦ 1 + g n) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hgn
  have hdiv := (Real.tendsto_one_add_pow_exp_of_tendsto hg).div
    (by simpa only [one_pow] using h1g.pow k) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop k, h1g.eventually_ne one_ne_zero] with n hnk hne
  exact (pow_sub₀ (1 + g n) hne hnk).symm

/-- Convergence in distribution of typical vertex degrees $D_n(i)$ at
$\varepsilon_n = n^{-1/\alpha}$ to the mixed Poisson distribution `mixedPoissonDegreeMeasure α`. -/
theorem theorem1_ii_tendstoInDistribution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    @TendstoInDistribution ℕ ℕ ℕ (fun n ↦ SimpleGraph (Fin n)) _ _ _ _ _
      (fun n G ↦ if hn : 1 ≤ n then vertexDegree G (i n hn) else 0)
      atTop id (fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      (fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _)
      (mixedPoissonDegreeMeasure α)
      (isProbabilityMeasure_mixedPoissonDegreeMeasure hα0) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
    fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have : IsProbabilityMeasure (mixedPoissonDegreeMeasure α) :=
    isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  refine ProbabilityTheory.tendstoInDistribution_nat_of_tendsto_pgf_Ioo
    (fun n ↦ (measurable_simpleGraph_fun _).aemeasurable) aemeasurable_id
    ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [pgf_mixedPoissonDegreeMeasure hα1 ht.1.le]
  let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / α)
  let F : ℕ → ℝ → ℝ := fun n x ↦
    (∫ y, ((1 - t) * Real.exp (-ε n * x * y) + t) ∂(paretoMeasure 1 α)) ^ (n - 1)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (paretoMeasure 1 α) := fun n ↦
    ((by fun_prop : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ (1 - t) * Real.exp (-ε n * p.1 * p.2) + t)).integral_prod_right.pow
      (n - 1)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂(paretoMeasure 1 α), ‖F n x‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
    obtain ⟨hnn, hle⟩ := integral_pareto_Icc_of_ae hα0
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun y hy ↦
        one_sub_mul_exp_add_bounds ht.1.le ht.2.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (zero_le_one.trans hx) (zero_le_one.trans hy))
    dsimp only [F]; rw [Real.norm_of_nonneg (pow_nonneg hnn _)]; exact pow_le_one₀ hnn hle
  have hF_ptwise : ∀ᵐ x ∂(paretoMeasure 1 α),
      Tendsto (fun n ↦ F n x) atTop
        (𝓝 (Real.exp ((t - 1) * (Real.Gamma (1 - α) * x ^ α)))) := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
    let g : ℕ → ℝ := fun n ↦
      (∫ y, ((1 - t) * Real.exp (-ε n * x * y) + t) ∂(paretoMeasure 1 α)) - 1
    have hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop
        (𝓝 ((t - 1) * (Real.Gamma (1 - α) * x ^ α))) := by
      have hsub : ∀ n : ℕ, g n = -(1 - t) *
          (1 - ∫ y, Real.exp (-(ε n * x * y)) ∂(paretoMeasure 1 α)) := by
        intro n
        have hint := integrable_exp_neg_mul hα0
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-1 / α)) (zero_le_one.trans hx)
        have hrew : (fun y : ℝ ↦ (1 - t) * Real.exp (-ε n * x * y) + t) =
            fun y : ℝ ↦ (1 - t) * Real.exp (-(ε n * x * y)) + t := by ext y; ring_nf
        dsimp only [g]
        rw [hrew, integral_add (hint.const_mul (1 - t)) (integrable_const t),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        ring
      have hlap := (tendsto_nat_mul_one_sub_laplace_pareto hα0 hα1
        (zero_le_one.trans hx)).const_mul (-(1 - t))
      rw [show -(1 - t) * (Real.Gamma (1 - α) * x ^ α) =
          (t - 1) * (Real.Gamma (1 - α) * x ^ α) by ring] at hlap
      refine hlap.congr fun n ↦ ?_
      rw [hsub n]; dsimp only [ε]; ring
    have hg_eq : ∀ n : ℕ, 1 + g n =
        ∫ y, ((1 - t) * Real.exp (-ε n * x * y) + t) ∂(paretoMeasure 1 α) :=
      fun n ↦ add_sub_cancel 1 _
    simpa only [F, hg_eq] using tendsto_one_add_pow_sub_exp_of_tendsto 1 hng_lim
  have hint_tendsto := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) (integrable_const (1 : ℝ))
    hF_ptwise
  refine hint_tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [TauCeti.Probability.pgf_def]; simp_rw [dite_eq_left hn]
  exact (integral_inhomogeneousGraphMeasure_degree_pgf hα0
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (i n hn) t).symm

/-- Real-valued convergence in distribution of `(vertexDegree G (i n) : ℝ)`. -/
theorem theorem1_ii_tendstoInDistribution_real {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    @TendstoInDistribution ℕ ℝ ℕ (fun n ↦ SimpleGraph (Fin n)) _ _ _ _ _
      (fun n (G : SimpleGraph (Fin n)) ↦
        if hn : 1 ≤ n then (vertexDegree G (i n hn) : ℝ) else 0)
      atTop (Nat.cast : ℕ → ℝ)
      (fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      (fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _)
      (mixedPoissonDegreeMeasure α)
      (isProbabilityMeasure_mixedPoissonDegreeMeasure hα0) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
    fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have : IsProbabilityMeasure (mixedPoissonDegreeMeasure α) :=
    isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  have hcomp := (theorem1_ii_tendstoInDistribution hα0 hα1 i).continuous_comp
    (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ))
  refine hcomp.congr (fun n ↦ ae_of_all _ fun G ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  split_ifs <;> simp

private lemma integral_Ioi_Gamma_rpow_mul_exp_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    ∫ w in Ioi (1 : ℝ),
        Real.exp (-(Real.Gamma (1 - α) * w ^ α)) * (Real.Gamma (1 - α) * w ^ α) ^ m *
          (α * w ^ (-(α + 1))) =
      Real.Gamma (1 - α) * ∫ y in Ioi (Real.Gamma (1 - α)), y ^ (m - 2) * Real.exp (-y) := by
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  let ψ : ℝ → ℝ := fun w ↦ c * w ^ α
  let dψ : ℝ → ℝ := fun w ↦ c * α * w ^ (α - 1)
  have himage : ψ '' Ioi 1 = Ioi c := by
    ext y; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : 1 < w ^ α := Real.one_lt_rpow hw hα0
      nlinarith
    · intro hy
      refine ⟨(y / c) ^ α⁻¹, Real.one_lt_rpow ((one_lt_div hc).mpr hy) (inv_pos.mpr hα0), ?_⟩
      dsimp only [ψ]
      rw [← Real.rpow_mul (div_pos (hc.trans hy) hc).le, inv_mul_cancel₀ hα0.ne',
        Real.rpow_one, mul_div_cancel₀ y hc.ne']
  have hderiv : ∀ w ∈ Ioi (1 : ℝ), HasDerivWithinAt ψ (dψ w) (Ioi 1) w := by
    intro w (hw : 1 < w)
    have hw0 : w ≠ 0 := (zero_lt_one.trans hw).ne'
    simpa only [ψ, dψ, mul_assoc] using
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hw0)).const_mul c).hasDerivWithinAt
  have hinj : InjOn ψ (Ioi 1) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have hw := congrArg (· ^ α⁻¹) (mul_left_cancel₀ hc.ne' h)
    rwa [← Real.rpow_mul (zero_lt_one.trans hw₁).le,
      ← Real.rpow_mul (zero_lt_one.trans hw₂).le,
      mul_inv_cancel₀ hα0.ne', Real.rpow_one, Real.rpow_one] at hw
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hinj (fun y : ℝ ↦ y ^ (m - 2) * Real.exp (-y))
  rw [himage] at hsub
  rw [hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 1 < w) ↦ ?_
  have hw_pos : 0 < w := zero_lt_one.trans hw
  rw [smul_eq_mul, abs_of_pos (mul_pos (mul_pos hc hα0) (Real.rpow_pos_of_pos hw_pos _))]
  have hpow : (c * w ^ α) ^ m = (c * w ^ α) ^ (m - 2) * c ^ 2 * (w ^ α) ^ 2 := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add, mul_pow]
    ring
  have hw_pow : (w ^ α) ^ 2 * w ^ (-(α + 1)) = w ^ (α - 1) := by
    rw [← Real.rpow_natCast (w ^ α) 2, ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
    congr 1; push_cast; ring
  dsimp only [ψ, dψ]
  calc Real.exp (-(c * w ^ α)) * (c * w ^ α) ^ m * (α * w ^ (-(α + 1)))
      = Real.exp (-(c * w ^ α)) * ((c * w ^ α) ^ (m - 2) * c ^ 2 *
          ((w ^ α) ^ 2 * w ^ (-(α + 1)))) * α := by rw [hpow]; ring
    _ = Real.exp (-(c * w ^ α)) * ((c * w ^ α) ^ (m - 2) * c ^ 2 * w ^ (α - 1)) * α := by
          rw [hw_pow]
    _ = c * (c * α * w ^ (α - 1) * ((c * w ^ α) ^ (m - 2) * Real.exp (-(c * w ^ α)))) := by
          ring

private lemma mixedPoissonDegreeMeasure_real_singleton {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    (mixedPoissonDegreeMeasure α).real {m} =
      Real.Gamma (1 - α) * (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) -
        (Real.Gamma (1 - α) / (m ! : ℝ)) *
          ∫ y in (0 : ℝ)..Real.Gamma (1 - α), y ^ (m - 2) * Real.exp (-y) := by
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  rw [mixedPoissonDegreeMeasure_def, TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    integral_map (by fun_prop) (by fun_prop)]
  have hae : ∫ w : ℝ, Real.exp (-((Real.toNNReal (c * w ^ α) : ℝ))) *
        ((Real.toNNReal (c * w ^ α) : ℝ)) ^ m / (m ! : ℝ) ∂(paretoMeasure 1 α) =
      ∫ w : ℝ, Real.exp (-(c * w ^ α)) * (c * w ^ α) ^ m / (m ! : ℝ) ∂(paretoMeasure 1 α) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
    rw [Real.coe_toNNReal _ (mul_nonneg hc.le (Real.rpow_nonneg (zero_le_one.trans hw) _))]
  rw [hae, integral_paretoMeasure_one_alpha_eq hα0]
  have hdiv : (∫ w in Ioi (1 : ℝ),
        Real.exp (-(c * w ^ α)) * (c * w ^ α) ^ m / (m ! : ℝ) * (α * w ^ (-(α + 1)))) =
      (m ! : ℝ)⁻¹ * ∫ w in Ioi (1 : ℝ),
        Real.exp (-(c * w ^ α)) * (c * w ^ α) ^ m * (α * w ^ (-(α + 1))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  rw [hdiv, integral_Ioi_Gamma_rpow_mul_exp_neg hα0 hα1 hm]
  have hint_all : IntegrableOn (fun y : ℝ ↦ y ^ (m - 2) * Real.exp (-y)) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (s := ((m - 2 : ℕ) : ℝ) + 1)
      (by positivity) le_rfl).congr_fun
      (fun y _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]) measurableSet_Ioi
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := c)) measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hc.le))
  rw [Ioc_union_Ioi_eq_Ioi hc.le, ← intervalIntegral.integral_of_le hc.le] at hsplit
  have htot : ∫ y in Ioi (0 : ℝ), y ^ (m - 2) * Real.exp (-y) = ((m - 2)! : ℝ) := by
    have h0 : ∫ y in Ioi (0 : ℝ), y ^ (m - 2) * Real.exp (-y) =
        ∫ y in Ioi (0 : ℝ), y ^ (((m - 2 : ℕ) : ℝ) + 1 - 1) * Real.exp (-(1 * y)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [one_mul, add_sub_cancel_right, Real.rpow_natCast]
    rw [h0, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) zero_lt_one,
      Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial]
  have htail : ∫ y in Ioi c, y ^ (m - 2) * Real.exp (-y) =
      ((m - 2)! : ℝ) - ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y) := by linarith
  rw [htail]
  have hfac : (m ! : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2)! : ℝ) := by
    have h1 : m ! = m * (m - 1)! := (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have h2 : (m - 1)! = (m - 1) * (m - 2)! := by
      have := (Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)).symm
      rwa [show m - 1 - 1 = m - 2 by omega] at this
    rw [h1, h2]; push_cast; ring
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hm2f : ((m - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub_cast : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  calc (m ! : ℝ)⁻¹ * (c * (((m - 2)! : ℝ) - ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y)))
      = c * (((m - 2)! : ℝ) / (m ! : ℝ)) -
          (c / (m ! : ℝ)) * ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y) := by ring
    _ = c * (((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹) -
          (c / (m ! : ℝ)) * ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y) := by
        congr 2
        rw [hfac]
        field_simp [hm0, hm1, hm2f]
        linarith [hsub_cast]

private lemma hasSum_telescoping_inv_mul_pred (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun j : ℕ ↦ (((j + k - 1 : ℕ) : ℝ)⁻¹ - ((j + k : ℕ) : ℝ)⁻¹))
      (((k - 1 : ℕ) : ℝ)⁻¹) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ ?_) _ |>.mpr ?_
  · rw [sub_nonneg]
    exact inv_anti₀ (by exact_mod_cast (by omega : 0 < j + k - 1))
      (by exact_mod_cast (by omega : j + k - 1 ≤ j + k))
  · have hsum : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (((j + k - 1 : ℕ) : ℝ)⁻¹ - ((j + k : ℕ) : ℝ)⁻¹) =
          ((k - 1 : ℕ) : ℝ)⁻¹ - ((N + k - 1 : ℕ) : ℝ)⁻¹ := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show N + 1 + k - 1 = N + k by omega]
        ring
    simp_rw [hsum]
    have h0 : Tendsto (fun N : ℕ ↦ ((N + k - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ by omega⟩))
    simpa only [sub_zero] using tendsto_const_nhds.sub h0

/-- Tail asymptotic for the limiting mixed Poisson degree distribution:
$\mathbb{P}(D_\infty > x) \sim \Gamma(1 - \alpha) x^{-1}$ as $x \to +\infty$. -/
theorem theorem1_ii_tail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ ↦
      (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ)} /
        (Real.Gamma (1 - α) * x⁻¹))
      atTop (𝓝 1) := by
  let μ := mixedPoissonDegreeMeasure α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  let err : ℕ → ℝ := fun m ↦ (c / (m ! : ℝ)) * ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y)
  have herr_bound : ∀ {m : ℕ}, 2 ≤ m → 0 ≤ err m ∧ err m ≤ c ^ m / (m ! : ℝ) := by
    intro m hm
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (m - 2) * Real.exp (-y)) volume 0 c :=
      ((continuous_pow (m - 2)).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        0 c
    have hlow : 0 ≤ ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y) :=
      intervalIntegral.integral_nonneg hc.le fun y hy ↦
        mul_nonneg (pow_nonneg hy.1 _) (Real.exp_nonneg _)
    have hup : ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y) ≤
        c ^ (m - 1) / ((m - 1 : ℕ) : ℝ) := by
      calc ∫ y in (0 : ℝ)..c, y ^ (m - 2) * Real.exp (-y)
          ≤ ∫ y in (0 : ℝ)..c, y ^ (m - 2) :=
            intervalIntegral.integral_mono_on hc.le hint1
              ((continuous_pow (m - 2)).intervalIntegrable 0 c) fun y hy ↦
              mul_le_of_le_one_right (pow_nonneg hy.1 _) (exp_neg_le_one hy.1)
        _ = (c ^ (m - 2 + 1) - 0 ^ (m - 2 + 1)) / ((m - 2 : ℕ) + 1 : ℝ) :=
            integral_pow (a := 0) (b := c) (n := m - 2)
        _ = c ^ (m - 1) / ((m - 1 : ℕ) : ℝ) := by
            have hcast : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : m - 2 + 1 = m - 1)
            rw [show m - 2 + 1 = m - 1 by omega, zero_pow (by omega), sub_zero, hcast]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hcm : c * c ^ (m - 1) = c ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    refine ⟨mul_nonneg (div_nonneg hc.le (by positivity)) hlow, ?_⟩
    calc err m ≤ (c / (m ! : ℝ)) * (c ^ (m - 1) / ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hup (div_nonneg hc.le (by positivity))
      _ = (c ^ m / (m ! : ℝ)) / ((m - 1 : ℕ) : ℝ) := by rw [← hcm]; ring
      _ ≤ c ^ m / (m ! : ℝ) := div_le_self (by positivity) hm1
  have hexp_sum : Summable (fun n : ℕ ↦ c ^ n / (n ! : ℝ)) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp c).summable
  have hsum_err : ∀ k : ℕ, 2 ≤ k → Summable (fun j : ℕ ↦ err (j + k)) := fun k hk ↦
    Summable.of_nonneg_of_le (fun j ↦ (herr_bound (by omega)).1)
      (fun j ↦ (herr_bound (by omega)).2) ((summable_nat_add_iff k).mpr hexp_sum)
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hnat_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * μ.real {m : ℕ | k ≤ m}) atTop (𝓝 c) := by
    have hIci_tsum : ∀ k : ℕ, 2 ≤ k →
        μ.real {m : ℕ | k ≤ m} = c * ((k - 1 : ℕ) : ℝ)⁻¹ - ∑' j : ℕ, err (j + k) := by
      intro k hk
      have hhas_all : HasSum (fun m : ℕ ↦ μ.real {m}) 1 := by
        simpa only [TauCeti.Probability.pgf_one, probReal_univ, one_pow, mul_one] using
          TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
      have hcompl : (Finset.range k : Set ℕ)ᶜ = {m : ℕ | k ≤ m} := by ext m; simp
      have hadd := measureReal_add_measureReal_compl (μ := μ)
        (Finset.measurableSet (Finset.range k))
      rw [probReal_univ, hcompl, ← sum_measureReal_singleton] at hadd
      have htail_eq : μ.real {m : ℕ | k ≤ m} = ∑' j : ℕ, μ.real {j + k} := by
        rw [((hasSum_nat_add_iff' k).mpr hhas_all).tsum_eq]; linarith
      rw [htail_eq]
      have hterm : ∀ j : ℕ,
          μ.real {j + k} = c * (((j + k - 1 : ℕ) : ℝ)⁻¹ - ((j + k : ℕ) : ℝ)⁻¹) - err (j + k) :=
        fun j ↦ mixedPoissonDegreeMeasure_real_singleton hα0 hα1 (by omega)
      simp_rw [hterm]
      have hsum_main := (hasSum_telescoping_inv_mul_pred k hk).mul_left c
      rw [hsum_main.summable.tsum_sub (hsum_err k hk), hsum_main.tsum_eq]
    have herr_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ∑' j : ℕ, err (j + k)) atTop (𝓝 0) := by
      have hbound_tsum : ∀ k : ℕ, 2 ≤ k →
          0 ≤ (k : ℝ) * ∑' j : ℕ, err (j + k) ∧
            (k : ℝ) * ∑' j : ℕ, err (j + k) ≤
              c * Real.exp c * (c ^ (k - 1) / ((k - 1)! : ℝ)) := by
        intro k hk
        have hle_j : ∀ j : ℕ, err (j + k) ≤ (c ^ k / (k ! : ℝ)) * (c ^ j / (j ! : ℝ)) := by
          intro j
          refine (herr_bound (by omega)).2.trans ?_
          have hfac_le : k ! * j ! ≤ (j + k)! := by
            have := Nat.add_choose_mul_factorial_mul_factorial j k
            have := Nat.choose_pos (Nat.le_add_left k j)
            nlinarith [Nat.factorial_pos j, Nat.factorial_pos k]
          rw [pow_add, mul_comm (c ^ j) (c ^ k)]
          calc c ^ k * c ^ j / ((j + k)! : ℝ)
              ≤ c ^ k * c ^ j / ((k ! : ℝ) * (j ! : ℝ)) := by gcongr; exact_mod_cast hfac_le
            _ = (c ^ k / (k ! : ℝ)) * (c ^ j / (j ! : ℝ)) := by ring
        have htsum_le : ∑' j : ℕ, err (j + k) ≤ (c ^ k / (k ! : ℝ)) * Real.exp c := by
          have hexp_eq : ∑' j : ℕ, (c ^ k / (k ! : ℝ)) * (c ^ j / (j ! : ℝ)) =
              (c ^ k / (k ! : ℝ)) * Real.exp c := by
            rw [tsum_mul_left]; congr 1
            simpa only [← Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp c).tsum_eq
          exact ((hsum_err k hk).tsum_le_tsum hle_j (hexp_sum.mul_left _)).trans_eq hexp_eq
        refine ⟨mul_nonneg (Nat.cast_nonneg k) (tsum_nonneg fun j ↦ (herr_bound (by omega)).1), ?_⟩
        have hfac_k : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hck : c ^ k = c * c ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
        calc (k : ℝ) * ∑' j : ℕ, err (j + k)
            ≤ (k : ℝ) * ((c ^ k / (k ! : ℝ)) * Real.exp c) :=
              mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg k)
          _ = c * Real.exp c * (c ^ (k - 1) / ((k - 1)! : ℝ)) := by
              rw [hfac_k, hck]; field_simp [hk0]
      have hterm0 : Tendsto (fun k : ℕ ↦ c * Real.exp c * (c ^ (k - 1) / ((k - 1)! : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (hexp_sum.tendsto_atTop_zero.comp hsub1).const_mul (c * Real.exp c)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hterm0
        ((eventually_ge_atTop 2).mono fun k hk ↦ (hbound_tsum k hk).1)
        ((eventually_ge_atTop 2).mono fun k hk ↦ (hbound_tsum k hk).2)
    have hmain_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * (c * ((k - 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsub1))
      rw [add_zero] at h0
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k - 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
        h0.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ by
          have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
          dsimp only
          rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : k = k - 1 + 1),
            add_div, div_self hk1, one_div])
      simpa only [mul_one] using (hinv.const_mul c).congr fun k ↦ by ring
    have hdiff := hmain_lim.sub herr_lim
    rw [sub_zero] at hdiff
    exact hdiff.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ by
      dsimp only; rw [hIci_tsum k hk, mul_sub])
  have hfloor_lim : Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun x hx ↦
      Nat.le_succ_of_le (Nat.le_floor (by exact_mod_cast hx))⟩
  have hratio_floor : Tendsto (fun x : ℝ ↦ x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ (((⌊x⌋₊ + 1 : ℕ) : ℝ) - x) / ((⌊x⌋₊ + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hfloor_lim))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
        have hlt := (Nat.lt_floor_add_one x).le; push_cast
        exact div_nonneg (sub_nonneg.mpr hlt) (by positivity)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hle : ((⌊x⌋₊ + 1 : ℕ) : ℝ) - x ≤ 1 := by
          have := Nat.floor_le hx; push_cast; linarith
        simpa only [Function.comp_apply, one_div] using
          div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ))
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    have hne : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hprod := ((hnat_lim.comp hfloor_lim).div_const c).mul hratio_floor
  rw [div_self hc.ne', mul_one] at hprod
  refine hprod.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  have hset : {k : ℕ | x < (k : ℝ)} = {k : ℕ | ⌊x⌋₊ + 1 ≤ k} := by
    ext k; simp only [Set.mem_ofPred_eq, Nat.succ_le_iff, Nat.floor_lt (zero_le_one.trans hx)]
  have hx0 : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  have hfl0 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [Function.comp_apply, μ, c] at hprod ⊢
  rw [hset]; field_simp [hc.ne', hx0, hfl0]

end Papers.arxiv_2212_08462
