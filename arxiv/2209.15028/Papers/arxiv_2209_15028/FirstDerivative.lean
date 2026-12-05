module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15028.QuantileTransport
public import TauCeti.Probability.Quantile

import Papers.arxiv_2209_15028.OptimalCouplingStability
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile.Map

/-!
# First Lions Derivative of Gaussian-Regularized Sliced Wasserstein Distance

This module establishes the Fréchet Lions $L$-differentiability of the directional projected
Wasserstein cost $\mu \mapsto W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$
and of the Gaussian-regularized sliced quadratic Wasserstein distance
$\mu \mapsto SW_2^\sigma(\mu, \nu)^2$ on $\mathcal{P}_2(\mathbb{R}^k)$,
using the one-dimensional $W_2$-stability from `OptimalCouplingStability`.

## Main declarations

- `Papers.arxiv_2209_15028.hasLionsDerivAt_projWassersteinSq_of_nonneg`,
  `Papers.arxiv_2209_15028.hasLionsDerivAt_projWassersteinSq`: Fréchet $L$-differentiability
  of $\mu \mapsto W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$.
- `Papers.arxiv_2209_15028.hasLionsDerivAt_regSlicedWassersteinSq_of_nonneg`,
  `Papers.arxiv_2209_15028.hasLionsDerivAt_regSlicedWassersteinSq`: Fréchet $L$-differentiability
  of $\mu \mapsto SW_2^\sigma(\mu, \nu)^2$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2):
  - : `hasLionsDerivAt_projWassersteinSq_of_nonneg`,
    `hasLionsDerivAt_projWassersteinSq`.
  - : `hasLionsDerivAt_regSlicedWassersteinSq_of_nonneg`,
    `hasLionsDerivAt_regSlicedWassersteinSq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2209_15028

private abbrev UnitSphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
private abbrev projW2 {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) : TauCeti.WassersteinSpace 2 ℝ :=
  projMeasure θ.1 ρ
private abbrev projConvMeas {k : ℕ} (σ : ℝ) (θ : UnitSphere k) (μ : P2 k) : Measure ℝ :=
  ((projW2 θ (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ)
private abbrev gauss1D (σ : ℝ) : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))

private lemma integrable_norm_sq_Lp {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Lp E 2 P) : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
  simpa [Real.rpow_two] using (Lp.memLp Z).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-! ### Section 2: Lions Differentiability of Directional and Sliced Wasserstein Costs -/

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] (m : Measure α)
    {f g : α → ℝ} (hf : Integrable (fun a ↦ f a ^ 2) m) (hg : Integrable (fun a ↦ g a ^ 2) m)
    (hfg : Integrable (fun a ↦ f a * g a) m) :
    |∫ a, f a * g a ∂m| ≤ Real.sqrt (∫ a, f a ^ 2 ∂m) * Real.sqrt (∫ a, g a ^ 2 ∂m) := by
  set A : ℝ := ∫ a, f a ^ 2 ∂m; set B : ℝ := ∫ a, f a * g a ∂m; set C : ℝ := ∫ a, g a ^ 2 ∂m
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ a, (f a + t * g a) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
    have hi1 := hf.add (hfg.const_mul (2 * t)); have hi2 := hg.const_mul (t ^ 2)
    have hexp : ∫ a, (f a + t * g a) ^ 2 ∂m = A + 2 * t * B + t ^ 2 * C := by
      calc ∫ a, (f a + t * g a) ^ 2 ∂m
          = ∫ a, ((f a ^ 2 + 2 * t * (f a * g a)) + t ^ 2 * g a ^ 2) ∂m :=
            integral_congr_ae (.of_forall fun _ ↦ by ring)
        _ = ∫ a, (f a ^ 2 + 2 * t * (f a * g a)) ∂m + ∫ a, t ^ 2 * g a ^ 2 ∂m :=
            integral_add hi1 hi2
        _ = (∫ a, f a ^ 2 ∂m + ∫ a, 2 * t * (f a * g a) ∂m) + ∫ a, t ^ 2 * g a ^ 2 ∂m := by
            rw [integral_add hf (hfg.const_mul (2 * t))]
        _ = A + 2 * t * B + t ^ 2 * C := by simp [A, B, C, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB; have hq := hquad (-(A + 1) / (2 * B)); rw [← hC0, mul_zero, add_zero] at hq
      have heq : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by field_simp [hB]; linarith
      linarith [hq, heq]
    simp [hB0, ← hC0]
  · have hB2 : B ^ 2 ≤ A * C := by
      have hq := hquad (-B / C)
      have heq : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']; ring
      rw [heq, sub_nonneg, div_le_iff₀ hCpos] at hq; linarith
    calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma memLp_projMap_Lp {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : UnitSphere k) (Z : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    MemLp (fun ω ↦ projMap θ.1 (Z ω)) 2 P :=
  (Lp.memLp Z).norm.mono'
    ((lipschitzWith_projMap (by simp : ‖θ.1‖ ≤ 1)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable Z))
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_projMap_le_norm θ (Z ω))

private lemma integral_projMap_Lp_sq_le {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : UnitSphere k) (Z : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    ∫ ω, projMap θ.1 (Z ω) ^ 2 ∂P ≤ ‖Z‖ ^ 2 := by
  calc ∫ ω, projMap θ.1 (Z ω) ^ 2 ∂P ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
        integral_mono (memLp_projMap_Lp θ Z).integrable_sq (integrable_norm_sq_Lp P Z)
          (fun ω ↦ projMap_sq_le_norm_sq θ (Z ω))
    _ = ‖Z‖ ^ 2 := integral_norm_sq_Lp P Z

private lemma dist_sq_le_integral_of_map_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] (μ₁ μ₂ : TauCeti.WassersteinSpace 2 ℝ) {U V : α → ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (hU_map : m.map U = ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hV_map : m.map V = ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    dist μ₁ μ₂ ^ 2 ≤ ∫ a, |U a - V a| ^ 2 ∂m := by
  have hUV : Measurable (fun a ↦ (U a, V a)) := hU.prodMk hV
  have _ : IsProbabilityMeasure (m.map fun a ↦ (U a, V a)) :=
    ⟨by rw [Measure.map_apply hUV MeasurableSet.univ]; exact measure_univ⟩
  have hγ : TauCeti.IsCoupling (m.map fun a ↦ (U a, V a))
      ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    { fst_eq := by rw [Measure.fst, Measure.map_map measurable_fst hUV]; exact hU_map
      snd_eq := by rw [Measure.snd, Measure.map_map measurable_snd hUV]; exact hV_map }
  refine (TauCeti.WassersteinSpace.dist_sq_le_integral hγ).trans_eq ?_
  rw [integral_map hUV.aemeasurable
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun a ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma integral_inner_lDerivProjWassersteinSq_eq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (ν : P2 k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X ξ : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf (projConvMeas σ θ (lawToWassersteinSpace X)))) :
    let μ := lawToWassersteinSpace X
    let X_m := (Lp.aestronglyMeasurable X).mk X
    ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P =
      ∫ p : Ω × ℝ, projMap θ.1 (ξ p.1) * ((projMap θ.1 (X_m p.1) + p.2) -
        quantileTransportMap σ θ μ ν (projMap θ.1 (X_m p.1) + p.2)) ∂(P.prod (gauss1D σ)) := by
  intro μ X_m; have hXm_meas : Measurable X_m := (Lp.aestronglyMeasurable X).measurable_mk
  have hXm_ae : X =ᵐ[P] X_m := (Lp.aestronglyMeasurable X).ae_eq_mk
  let T : ℝ → ℝ := quantileTransportMap σ θ μ ν
  let g : Ω × ℝ → ℝ := fun p ↦ (projMap θ.1 (X_m p.1) + p.2) - T (projMap θ.1 (X_m p.1) + p.2)
  have hT_mem_prod :
      MemLp (fun p : Ω × ℝ ↦ T (projMap θ.1 (X_m p.1) + p.2)) 2 (P.prod (gauss1D σ)) := by
    have hT_mem := memLp_of_map_eq _ (measurable_quantileTransportMap σ θ μ ν)
      (map_quantileTransportMap_eq θ μ ν hFμ) (memLp_id_projMeasure θ (gaussianConv σ ν))
    exact (memLp_map_measure_iff (measurable_quantileTransportMap σ θ μ ν).aestronglyMeasurable
      (((measurable_projMap _).comp hXm_meas |>.comp measurable_fst).add
        measurable_snd).aemeasurable).1
      ((map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae).symm ▸ hT_mem)
  have hg_mem : MemLp g 2 (P.prod (gauss1D σ)) :=
    (((memLp_projMap_Lp θ X).ae_eq (by filter_upwards [hXm_ae] with ω hω; rw [hω])).comp_fst
      (gauss1D σ)).add ((memLp_id_gaussianReal 2).comp_snd P) |>.sub hT_mem_prod
  have hξ_mem : MemLp (fun p : Ω × ℝ ↦ projMap θ.1 (ξ p.1)) 2 (P.prod (gauss1D σ)) :=
    (memLp_projMap_Lp θ ξ).comp_fst (gauss1D σ)
  have hprod_int : Integrable (fun p : Ω × ℝ ↦ projMap θ.1 (ξ p.1) * g p) (P.prod (gauss1D σ)) :=
    hξ_mem.integrable_mul hg_mem
  have h_inner_y (ω : Ω) (hy : MemLp (fun y ↦ T (projMap θ.1 (X_m ω) + y)) 2 (gauss1D σ)) :
      projMap θ.1 (X_m ω) - ∫ y, T (projMap θ.1 (X_m ω) + y) ∂gauss1D σ =
        ∫ y, g (ω, y) ∂gauss1D σ := by
    have hg_id : Integrable (fun y : ℝ ↦ y) (gauss1D σ) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have h1 : Integrable (fun y ↦ projMap θ.1 (X_m ω) + y) (gauss1D σ) :=
      (integrable_const _).add hg_id
    have h2 : Integrable (fun y ↦ T (projMap θ.1 (X_m ω) + y)) (gauss1D σ) :=
      hy.integrable one_le_two
    have h_id : ∫ y, (projMap θ.1 (X_m ω) + y) ∂gauss1D σ = projMap θ.1 (X_m ω) := by
      rw [integral_add (integrable_const _) hg_id, integral_const, probReal_univ, one_smul]
      simp [gauss1D]
    rw [← sub_eq_zero]
    calc projMap θ.1 (X_m ω) - (∫ y, T (projMap θ.1 (X_m ω) + y) ∂gauss1D σ) -
          (∫ y, g (ω, y) ∂gauss1D σ)
        = ((∫ y, (projMap θ.1 (X_m ω) + y) ∂gauss1D σ) -
            (∫ y, T (projMap θ.1 (X_m ω) + y) ∂gauss1D σ)) - (∫ y, g (ω, y) ∂gauss1D σ) := by
          rw [h_id]
      _ = 0 := by rw [← integral_sub h1 h2]; simp [g]
  have h_ae_mem : ∀ᵐ ω ∂P, MemLp (fun y ↦ T (projMap θ.1 (X_m ω) + y)) 2 (gauss1D σ) := by
    filter_upwards [hT_mem_prod.integrable_sq.prod_right_ae] with ω hω
    exact memLp_two_of_integrable_norm_sq
      ((measurable_quantileTransportMap σ θ μ ν).comp
        (measurable_const.add measurable_id)).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hω)
  calc ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P
      = ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X_m ω), ξ ω⟫ ∂P := by
        refine integral_congr_ae ?_; filter_upwards [hXm_ae] with ω hω; rw [hω]
    _ = ∫ ω, projMap θ.1 (ξ ω) * (∫ y, g (ω, y) ∂gauss1D σ) ∂P := by
        refine integral_congr_ae ?_; filter_upwards [h_ae_mem] with ω hω
        rw [lDerivProjWassersteinSq_eq_integral hσ θ μ ν (X_m ω), inner_smul_left,
          starRingEnd_apply, star_trivial, real_inner_comm, ← projMap_def,
          h_inner_y ω hω, mul_comm]
    _ = ∫ ω, (∫ y, projMap θ.1 (ξ ω) * g (ω, y) ∂gauss1D σ) ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ (integral_const_mul _ _).symm)
    _ = ∫ p : Ω × ℝ, projMap θ.1 (ξ p.1) * g p ∂(P.prod (gauss1D σ)) :=
        (integral_prod _ hprod_int).symm

private lemma abs_projWassersteinSq_sub_sub_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (ν : P2 k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X ξ : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf (projConvMeas σ θ (lawToWassersteinSpace X))))
    {Γ : Measure ((Ω × ℝ) × ℝ × ℝ)} [IsProbabilityMeasure Γ]
    (hΓ_fst : Γ.map Prod.fst = P.prod (gauss1D σ))
    (hΓ_u : ∀ᵐ q ∂Γ, q.2.1 = projMap θ.1 ((X + ξ) q.1.1) + q.1.2)
    (hΓ_snd : Γ.snd =
      (projConvMeas σ θ (lawToWassersteinSpace (X + ξ))).quantileCoupling (projConvMeas σ θ ν)) :
    let μ := lawToWassersteinSpace X
    let f_θ (Z : Lp (EuclideanSpace ℝ (Fin k)) 2 P) : ℝ :=
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ (lawToWassersteinSpace Z)))
        (projW2 θ (gaussianConv σ ν)) ^ 2
    |f_θ (X + ξ) - f_θ X - ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P| ≤
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + ‖ξ‖ * Real.sqrt (∫ q, |quantileTransportMap σ θ μ ν
        (projMap θ.1 ((Lp.aestronglyMeasurable X).mk X q.1.1) + q.1.2) - q.2.2| ^ 2 ∂Γ) := by
  intro μ f_θ; let X_m := (Lp.aestronglyMeasurable X).mk X
  let ξ_m := (Lp.aestronglyMeasurable ξ).mk ξ
  have hXm_meas : Measurable X_m := (Lp.aestronglyMeasurable X).measurable_mk
  have hξm_meas : Measurable ξ_m := (Lp.aestronglyMeasurable ξ).measurable_mk
  have hXm_ae : X =ᵐ[P] X_m := (Lp.aestronglyMeasurable X).ae_eq_mk
  have hξm_ae : ξ =ᵐ[P] ξ_m := (Lp.aestronglyMeasurable ξ).ae_eq_mk
  let T : ℝ → ℝ := quantileTransportMap σ θ μ ν
  have hT_meas : Measurable T := measurable_quantileTransportMap σ θ μ ν
  let U0 : Ω × ℝ → ℝ := fun p ↦ projMap θ.1 (X_m p.1) + p.2
  let dξ : Ω × ℝ → ℝ := fun p ↦ projMap θ.1 (ξ_m p.1); let Uξ : Ω × ℝ → ℝ := fun p ↦ U0 p + dξ p
  have hU0_meas : Measurable U0 :=
    ((measurable_projMap _).comp hXm_meas |>.comp measurable_fst).add measurable_snd
  have hdξ_meas : Measurable dξ := (measurable_projMap _).comp hξm_meas |>.comp measurable_fst
  have hUξ_meas : Measurable Uξ := hU0_meas.add hdξ_meas
  have hUξ_ae : ∀ p : Ω × ℝ, Uξ p = projMap θ.1 ((X_m + ξ_m) p.1) + p.2 := fun p ↦ by
    simp only [Uξ, U0, dξ, Pi.add_apply, projMap_def, inner_add_left]; ring
  have hXξ_ae : X + ξ =ᵐ[P] X_m + ξ_m := by
    filter_upwards [Lp.coeFn_add X ξ, hXm_ae, hξm_ae] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have hUξ_law : (P.prod (gauss1D σ)).map Uξ =
      projConvMeas σ θ (lawToWassersteinSpace (X + ξ)) := by
    rw [show Uξ = fun p ↦ projMap θ.1 ((X_m + ξ_m) p.1) + p.2 from funext hUξ_ae]
    exact map_prod_projMap_add_X_eq hσ θ P (X + ξ) (X_m + ξ_m) (hXm_meas.add hξm_meas) hXξ_ae
  have hTU0_law : (P.prod (gauss1D σ)).map (T ∘ U0) = projConvMeas σ θ ν := by
    rw [← Measure.map_map hT_meas hU0_meas, map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae]
    exact map_quantileTransportMap_eq θ μ ν hFμ
  have h_der_eq : ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P =
      ∫ p : Ω × ℝ, dξ p * (U0 p - T (U0 p)) ∂(P.prod (gauss1D σ)) := by
    rw [integral_inner_lDerivProjWassersteinSq_eq hσ θ ν X ξ hFμ]; refine integral_congr_ae ?_
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := gauss1D σ)).ae hξm_ae
    filter_upwards [h2] with p hp; simp only [dξ, U0, T]; rw [hp]
  have hdξ_mem : MemLp dξ 2 (P.prod (gauss1D σ)) := ((memLp_projMap_Lp θ ξ).ae_eq
      (by filter_upwards [hξm_ae] with ω hω; rw [hω])).comp_fst (gauss1D σ)
  have hdξ_sq_int : ∫ p, dξ p ^ 2 ∂(P.prod (gauss1D σ)) ≤ ‖ξ‖ ^ 2 := by
    have heq : ∫ p : Ω × ℝ, dξ p ^ 2 ∂(P.prod (gauss1D σ)) = ∫ ω, projMap θ.1 (ξ ω) ^ 2 ∂P := by
      rw [integral_prod _ hdξ_mem.integrable_sq]
      simp only [dξ, integral_const, probReal_univ, one_smul]
      refine integral_congr_ae ?_; filter_upwards [hξm_ae] with ω hω; rw [hω]
    rw [heq]; exact integral_projMap_Lp_sq_le θ ξ
  have hU0_mem : MemLp U0 2 (P.prod (gauss1D σ)) :=
    (((memLp_projMap_Lp θ X).ae_eq (by filter_upwards [hXm_ae] with ω hω; rw [hω])).comp_fst
      (gauss1D σ)).add ((memLp_id_gaussianReal 2).comp_snd P)
  have hTU0_mem : MemLp (T ∘ U0) 2 (P.prod (gauss1D σ)) :=
    memLp_of_map_eq _ (hT_meas.comp hU0_meas) hTU0_law (memLp_id_projMeasure θ (gaussianConv σ ν))
  have h_fX : f_θ X = (1 / 2 : ℝ) * ∫ p, |U0 p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ)) := by
    change (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ μ)) (projW2 θ (gaussianConv σ ν)) ^ 2 = _
    rw [wassersteinSq_1D_eq_integral_quantileTransportMap1D _ _ hFμ, integral_const_mul]
    change (1 / 2 : ℝ) * ∫ a, |a - quantileTransportMap1D (projConvMeas σ θ μ)
      (projConvMeas σ θ ν) a| ^ 2 ∂projConvMeas σ θ μ = _
    simp_rw [← quantileTransportMap_def]
    dsimp only [projConvMeas, projW2]
    rw [← map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae,
      integral_map (f := fun a : ℝ ↦ |a - T a| ^ 2) hU0_meas.aemeasurable
        ((continuous_abs.measurable.comp
          (measurable_id.sub hT_meas)).pow_const 2).aestronglyMeasurable]
  have h_upper : f_θ (X + ξ) - f_θ X - ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P ≤
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
    have hd1 : f_θ (X + ξ) ≤ (1 / 2 : ℝ) * ∫ p, |Uξ p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ)) :=
      mul_le_mul_of_nonneg_left
        (dist_sq_le_integral_of_map_eq _ _ _ hUξ_meas (hT_meas.comp hU0_meas) hUξ_law hTU0_law)
        (by norm_num)
    have hdiff_mem : MemLp (fun p ↦ U0 p - T (U0 p)) 2 (P.prod (gauss1D σ)) := hU0_mem.sub hTU0_mem
    have ha1 : Integrable (fun p : Ω × ℝ ↦ |U0 p - T (U0 p)| ^ 2) (P.prod (gauss1D σ)) := by
      simpa [sq_abs] using hdiff_mem.integrable_sq
    have ha2 : Integrable (fun p : Ω × ℝ ↦ 2 * (dξ p * (U0 p - T (U0 p))))
        (P.prod (gauss1D σ)) := (hdξ_mem.integrable_mul hdiff_mem).const_mul 2
    have h_exp : ∫ p, |Uξ p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ)) =
        ∫ p, |U0 p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ)) +
          2 * ∫ p, dξ p * (U0 p - T (U0 p)) ∂(P.prod (gauss1D σ)) +
          ∫ p, dξ p ^ 2 ∂(P.prod (gauss1D σ)) := by
      calc ∫ p, |Uξ p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ))
          = ∫ p, ((|U0 p - T (U0 p)| ^ 2 + 2 * (dξ p * (U0 p - T (U0 p)))) + dξ p ^ 2)
              ∂(P.prod (gauss1D σ)) :=
            integral_congr_ae (.of_forall fun p ↦ by simp only [Uξ, sq_abs]; ring)
        _ = (∫ p, |U0 p - T (U0 p)| ^ 2 ∂(P.prod (gauss1D σ)) +
              ∫ p, 2 * (dξ p * (U0 p - T (U0 p))) ∂(P.prod (gauss1D σ))) +
              ∫ p, dξ p ^ 2 ∂(P.prod (gauss1D σ)) := by
            refine (integral_add (ha1.add ha2) hdξ_mem.integrable_sq).trans ?_
            simp only [Pi.add_apply]; rw [integral_add ha1 ha2]
        _ = _ := by rw [integral_const_mul]
    rw [h_exp] at hd1; rw [h_fX, h_der_eq]; linarith
  have hΓ_U0_law : Γ.map (fun q : (Ω × ℝ) × ℝ × ℝ ↦ U0 q.1) = projConvMeas σ θ μ := by
    change Γ.map (U0 ∘ Prod.fst) = _; rw [← Measure.map_map hU0_meas measurable_fst, hΓ_fst]
    exact map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae
  have hΓ_Y_law : Γ.map (fun q : (Ω × ℝ) × ℝ × ℝ ↦ q.2.2) = projConvMeas σ θ ν :=
    coupling_law_y θ _ ν hΓ_snd
  have hΓ_fX : f_θ X ≤ (1 / 2 : ℝ) * ∫ q, |U0 q.1 - q.2.2| ^ 2 ∂Γ :=
    mul_le_mul_of_nonneg_left (dist_sq_le_integral_of_map_eq Γ _ _ (hU0_meas.comp measurable_fst)
      (measurable_snd.comp measurable_snd) hΓ_U0_law hΓ_Y_law) (by norm_num)
  have hΓ_fXξ : f_θ (X + ξ) = (1 / 2 : ℝ) * ∫ q, |q.2.1 - q.2.2| ^ 2 ∂Γ := by
    change (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ (lawToWassersteinSpace (X + ξ))))
      (projW2 θ (gaussianConv σ ν)) ^ 2 = _
    have hopt := isOptimalCoupling_quantileCoupling_two
      (projConvMeas σ θ (lawToWassersteinSpace (X + ξ))) (projConvMeas σ θ ν)
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt, ← hΓ_snd, Measure.snd,
      integral_map measurable_snd.aemeasurable
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable]
    simp only [Real.norm_eq_abs, sq_abs]
  have hΓ_U0_mem : MemLp (fun q : (Ω × ℝ) × ℝ × ℝ ↦ U0 q.1) 2 Γ :=
    memLp_of_map_eq Γ (hU0_meas.comp measurable_fst) hΓ_U0_law
      (memLp_id_projMeasure θ (gaussianConv σ μ))
  have hΓ_TU0_mem : MemLp (fun q : (Ω × ℝ) × ℝ × ℝ ↦ T (U0 q.1)) 2 Γ :=
    memLp_of_map_eq Γ ((hT_meas.comp hU0_meas).comp measurable_fst)
      (coupling_law_TU0 hσ θ ν X hFμ X_m hXm_meas hXm_ae hΓ_fst)
      (memLp_id_projMeasure θ (gaussianConv σ ν))
  have hΓ_Y_mem : MemLp (fun q : (Ω × ℝ) × ℝ × ℝ ↦ q.2.2) 2 Γ :=
    memLp_of_map_eq Γ (measurable_snd.comp measurable_snd) hΓ_Y_law
      (memLp_id_projMeasure θ (gaussianConv σ ν))
  have hΓ_dξ_mem : MemLp (fun q : (Ω × ℝ) × ℝ × ℝ ↦ dξ q.1) 2 Γ :=
    (memLp_map_measure_iff hdξ_meas.aestronglyMeasurable measurable_fst.aemeasurable).1
      (hΓ_fst.symm ▸ hdξ_mem)
  have hΓ_Uξ_ae : ∀ᵐ q ∂Γ, q.2.1 = U0 q.1 + dξ q.1 := by
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := gauss1D σ)).ae hXξ_ae
    rw [← hΓ_fst] at h2
    filter_upwards [hΓ_u, ae_of_ae_map measurable_fst.aemeasurable h2] with q hq1 hq2
    rw [hq1, hq2, ← hUξ_ae q.1]
  have hΓ_der : ∫ q, dξ q.1 * (U0 q.1 - T (U0 q.1)) ∂Γ =
      ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P := by
    have haesm : AEStronglyMeasurable (fun p : Ω × ℝ ↦ dξ p * (U0 p - T (U0 p)))
        (Γ.map Prod.fst) := by
      rw [hΓ_fst]; exact (hdξ_mem.integrable_mul (hU0_mem.sub hTU0_mem)).aestronglyMeasurable
    rw [h_der_eq, ← hΓ_fst]; exact (integral_map measurable_fst.aemeasurable haesm).symm
  have hΓ_dξ_sq : ∫ q, dξ q.1 ^ 2 ∂Γ = ∫ p, dξ p ^ 2 ∂(P.prod (gauss1D σ)) := by
    have haesm : AEStronglyMeasurable (fun p : Ω × ℝ ↦ dξ p ^ 2) (Γ.map Prod.fst) := by
      rw [hΓ_fst]; exact hdξ_mem.integrable_sq.aestronglyMeasurable
    rw [← hΓ_fst]; exact (integral_map measurable_fst.aemeasurable haesm).symm
  have hΓ_Y_sq : ∫ q, |q.2.1 - q.2.2| ^ 2 ∂Γ = ∫ q, |(U0 q.1 + dξ q.1) - q.2.2| ^ 2 ∂Γ := by
    refine integral_congr_ae ?_; filter_upwards [hΓ_Uξ_ae] with q hq; rw [hq]
  have hΓ_expand : ∫ q, |(U0 q.1 + dξ q.1) - q.2.2| ^ 2 ∂Γ = ∫ q, |U0 q.1 - q.2.2| ^ 2 ∂Γ +
        2 * ∫ q, dξ q.1 * (U0 q.1 - T (U0 q.1)) ∂Γ + 2 * ∫ q, dξ q.1 * (T (U0 q.1) - q.2.2) ∂Γ +
        ∫ q, dξ q.1 ^ 2 ∂Γ := by
    have h1_int : Integrable (fun q : (Ω × ℝ) × ℝ × ℝ ↦ |U0 q.1 - q.2.2| ^ 2) Γ := by
      simpa [sq_abs] using (hΓ_U0_mem.sub hΓ_Y_mem).integrable_sq
    have h2_int : Integrable (fun q : (Ω × ℝ) × ℝ × ℝ ↦
        2 * (dξ q.1 * (U0 q.1 - T (U0 q.1)))) Γ :=
      (hΓ_dξ_mem.integrable_mul (hΓ_U0_mem.sub hΓ_TU0_mem)).const_mul 2
    have h3_int : Integrable (fun q : (Ω × ℝ) × ℝ × ℝ ↦
        2 * (dξ q.1 * (T (U0 q.1) - q.2.2))) Γ :=
      (hΓ_dξ_mem.integrable_mul (hΓ_TU0_mem.sub hΓ_Y_mem)).const_mul 2
    calc ∫ q, |(U0 q.1 + dξ q.1) - q.2.2| ^ 2 ∂Γ
        = ∫ q, (((|U0 q.1 - q.2.2| ^ 2 + 2 * (dξ q.1 * (U0 q.1 - T (U0 q.1)))) +
            2 * (dξ q.1 * (T (U0 q.1) - q.2.2))) + dξ q.1 ^ 2) ∂Γ :=
          integral_congr_ae (.of_forall fun q ↦ by simp only [sq_abs]; ring)
      _ = ((∫ q, |U0 q.1 - q.2.2| ^ 2 ∂Γ +
              ∫ q, 2 * (dξ q.1 * (U0 q.1 - T (U0 q.1))) ∂Γ) +
              ∫ q, 2 * (dξ q.1 * (T (U0 q.1) - q.2.2)) ∂Γ) +
              ∫ q, dξ q.1 ^ 2 ∂Γ := by
          refine (integral_add ((h1_int.add h2_int).add h3_int) hΓ_dξ_mem.integrable_sq).trans ?_
          have h123 :
              ∫ q, ((|U0 q.1 - q.2.2| ^ 2 + 2 * (dξ q.1 * (U0 q.1 - T (U0 q.1)))) +
                2 * (dξ q.1 * (T (U0 q.1) - q.2.2))) ∂Γ =
              (∫ q, |U0 q.1 - q.2.2| ^ 2 ∂Γ +
                ∫ q, 2 * (dξ q.1 * (U0 q.1 - T (U0 q.1))) ∂Γ) +
                ∫ q, 2 * (dξ q.1 * (T (U0 q.1) - q.2.2)) ∂Γ := by
            refine (integral_add (h1_int.add h2_int) h3_int).trans ?_
            simp only [Pi.add_apply]
            rw [integral_add h1_int h2_int]
          simp only [Pi.add_apply]; rw [h123]
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hCS := integral_mul_le_sqrt_mul_sqrt Γ hΓ_dξ_mem.integrable_sq
    (f := fun q ↦ dξ q.1) (g := fun q ↦ T (U0 q.1) - q.2.2)
    (by simpa [sq_abs] using (hΓ_TU0_mem.sub hΓ_Y_mem).integrable_sq)
    (hΓ_dξ_mem.integrable_mul (hΓ_TU0_mem.sub hΓ_Y_mem))
  have hsqrt_dξ : Real.sqrt (∫ q, dξ q.1 ^ 2 ∂Γ) ≤ ‖ξ‖ := by
    rw [hΓ_dξ_sq]; exact (Real.sqrt_le_sqrt hdξ_sq_int).trans_eq (Real.sqrt_sq (norm_nonneg ξ))
  have h_lower : ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P - (f_θ (X + ξ) - f_θ X) ≤
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 + ‖ξ‖ * Real.sqrt (∫ q, |T (U0 q.1) - q.2.2| ^ 2 ∂Γ) := by
    rw [hΓ_fXξ, hΓ_Y_sq, hΓ_expand, hΓ_der, hΓ_dξ_sq]
    have hcs_bnd : |∫ q, dξ q.1 * (T (U0 q.1) - q.2.2) ∂Γ| ≤
        ‖ξ‖ * Real.sqrt (∫ q, |T (U0 q.1) - q.2.2| ^ 2 ∂Γ) := by
      simp_rw [sq_abs]
      exact hCS.trans (mul_le_mul_of_nonneg_right hsqrt_dξ (Real.sqrt_nonneg _))
    have hdξ_nonneg : 0 ≤ ∫ p, dξ p ^ 2 ∂(P.prod (gauss1D σ)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [(neg_le_abs _).trans hcs_bnd, (le_abs_self _).trans hcs_bnd, hΓ_fX,
      sq_nonneg ‖ξ‖, hdξ_nonneg]
  dsimp only [T, U0, X_m] at h_lower; rw [abs_le]
  have hnonneg : 0 ≤ ‖ξ‖ * Real.sqrt (∫ q, |quantileTransportMap σ θ μ ν
      (projMap θ.1 ((Lp.aestronglyMeasurable X).mk X q.1.1) + q.1.2) - q.2.2| ^ 2 ∂Γ) :=
    mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  constructor <;> linarith

private lemma projWassersteinSq_sub_sub_div_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (ν : P2 k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X ξ : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf (projConvMeas σ θ (lawToWassersteinSpace X))))
    {Γ : Measure ((Ω × ℝ) × ℝ × ℝ)} [IsProbabilityMeasure Γ]
    (hΓ_fst : Γ.map Prod.fst = P.prod (gauss1D σ))
    (hΓ_u : ∀ᵐ q ∂Γ, q.2.1 = projMap θ.1 ((X + ξ) q.1.1) + q.1.2)
    (hΓ_snd : Γ.snd =
      (projConvMeas σ θ (lawToWassersteinSpace (X + ξ))).quantileCoupling (projConvMeas σ θ ν)) :
    let μ := lawToWassersteinSpace X
    let f_θ (Z : Lp (EuclideanSpace ℝ (Fin k)) 2 P) : ℝ :=
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ (lawToWassersteinSpace Z)))
        (projW2 θ (gaussianConv σ ν)) ^ 2
    |f_θ (X + ξ) - f_θ X - ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ ω⟫ ∂P| / ‖ξ‖ ≤
      (1 / 2 : ℝ) * ‖ξ‖ + Real.sqrt (∫ q, |quantileTransportMap σ θ μ ν
        (projMap θ.1 ((Lp.aestronglyMeasurable X).mk X q.1.1) + q.1.2) - q.2.2| ^ 2 ∂Γ) := by
  by_cases hξ0 : ‖ξ‖ = 0
  · simp [hξ0]
  · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0))]
    exact (abs_projWassersteinSq_sub_sub_le hσ θ ν X ξ hFμ hΓ_fst hΓ_u hΓ_snd).trans_eq (by ring)

private lemma hasFDerivAt_of_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : E →L[ℝ] ℝ} {X : E}
    (hseq : ∀ ξ : ℕ → E, Tendsto ξ atTop (𝓝 0) →
      Tendsto (fun n ↦ |f (X + ξ n) - f X - D (ξ n)| / ‖ξ n‖) atTop (𝓝 0)) :
    HasFDerivAt f D X := by
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]; by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hall⟩ := hnot; have hex (n : ℕ) := hall (1 / ((n : ℝ) + 1)) (by positivity)
  choose Y hY_ball hY_ge using hex; let ξ : ℕ → E := fun n ↦ Y n - X
  have hξ_tendsto : Tendsto ξ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro r hr; obtain ⟨N, hN⟩ :=
      (Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) r hr).exists
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_trans (hY_ball n) (((one_div_le_one_div (by positivity) (by positivity)).mpr
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (hseq ξ hξ_tendsto) ε hε).exists
  have h2 := hY_ge N; have heq : X + ξ N = Y N := add_sub_cancel X (Y N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_mul_eq_div,
    Real.norm_eq_abs, ← heq, add_sub_cancel_left] at h2
  linarith

private lemma exists_coupling_X_add_seq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (θ : UnitSphere k) (ν : P2 k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) (ξ : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    ∃ Γ : ℕ → Measure ((Ω × ℝ) × ℝ × ℝ), (∀ n, IsProbabilityMeasure (Γ n)) ∧
      (∀ n, (Γ n).map Prod.fst = P.prod (gauss1D σ)) ∧
      (∀ n, ∀ᵐ q ∂(Γ n), q.2.1 = projMap θ.1 ((X + ξ n) q.1.1) + q.1.2) ∧
      (∀ n, (Γ n).snd = (projConvMeas σ θ (lawToWassersteinSpace (X + ξ n))).quantileCoupling
          (projConvMeas σ θ ν)) := by
  have hex (n : ℕ) : ∃ γ : Measure ((Ω × ℝ) × ℝ × ℝ),
      IsProbabilityMeasure γ ∧ γ.map Prod.fst = P.prod (gauss1D σ) ∧
      (∀ᵐ q ∂γ, q.2.1 = projMap θ.1 ((X + ξ n) q.1.1) + q.1.2) ∧
      γ.snd = (projConvMeas σ θ (lawToWassersteinSpace (X + ξ n))).quantileCoupling
        (projConvMeas σ θ ν) := by
    let Zm := (Lp.aestronglyMeasurable (X + ξ n)).mk (X + ξ n)
    have hZm_meas : Measurable Zm := (Lp.aestronglyMeasurable (X + ξ n)).measurable_mk
    have hZm_ae : X + ξ n =ᵐ[P] Zm := (Lp.aestronglyMeasurable (X + ξ n)).ae_eq_mk
    let g : Ω × ℝ → ℝ := fun p ↦ projMap θ.1 (Zm p.1) + p.2; have hg_meas : Measurable g :=
      ((measurable_projMap _).comp hZm_meas |>.comp measurable_fst).add measurable_snd
    let φ : Ω × ℝ → (Ω × ℝ) × ℝ := fun p ↦ (p, g p)
    have hφ : Measurable φ := measurable_id.prodMk hg_meas
    let π₁ : Measure ((Ω × ℝ) × ℝ) := (P.prod (gauss1D σ)).map φ
    let σ₂ : Measure (ℝ × ℝ) :=
      (projConvMeas σ θ (lawToWassersteinSpace (X + ξ n))).quantileCoupling (projConvMeas σ θ ν)
    have hπ₁_prob : IsProbabilityMeasure π₁ :=
      ⟨by dsimp only [π₁]; rw [Measure.map_apply hφ MeasurableSet.univ]; exact measure_univ⟩
    have hσ₂_prob : IsProbabilityMeasure σ₂ :=
      (Measure.isCoupling_quantileCoupling _ _).isProbabilityMeasure
    have h_mid : π₁.snd = σ₂.fst := by
      dsimp only [π₁]
      rw [Measure.snd, Measure.map_map measurable_snd hφ,
        (Measure.isCoupling_quantileCoupling _ _).fst_eq]
      exact map_prod_projMap_add_X_eq hσ θ P (X + ξ n) Zm hZm_meas hZm_ae
    obtain ⟨γ, hγ1, hγ2⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁ σ₂ h_mid
    have hγ_fst : γ.map Prod.fst = P.prod (gauss1D σ) := by
      have h1 : Prod.fst ∘ Prod.map (id : Ω × ℝ → Ω × ℝ) (Prod.fst : ℝ × ℝ → ℝ) = Prod.fst := rfl
      dsimp only [π₁] at *
      rw [← h1, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hγ1,
        Measure.map_map measurable_fst hφ, show Prod.fst ∘ φ = id from rfl, Measure.map_id]
    have hγ_prob : IsProbabilityMeasure γ :=
      ⟨by have h1 : (γ.map Prod.fst) Set.univ = 1 := by rw [hγ_fst]; exact measure_univ
          rwa [Measure.map_apply measurable_fst MeasurableSet.univ] at h1⟩
    have hγ_u : ∀ᵐ q ∂γ, q.2.1 = projMap θ.1 ((X + ξ n) q.1.1) + q.1.2 := by
      have h_ae1 : ∀ᵐ z ∂π₁, z.2 = g z.1 := by
        dsimp only [π₁]
        rw [ae_map_iff (p := fun z : (Ω × ℝ) × ℝ ↦ z.2 = g z.1) hφ.aemeasurable
          (measurableSet_eq_fun measurable_snd (hg_meas.comp measurable_fst))]
        exact .of_forall fun _ ↦ rfl
      rw [← hγ1] at h_ae1
      have h_ae2 := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable h_ae1
      have h_ae3 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := gauss1D σ)).ae hZm_ae
      rw [← hγ_fst] at h_ae3
      filter_upwards [h_ae2, ae_of_ae_map measurable_fst.aemeasurable h_ae3] with q h1 h2
      dsimp only [Prod.map, id_eq] at h1; rw [h1]; dsimp only [g]; rw [h2]
    exact ⟨γ, hγ_prob, hγ_fst, hγ_u, hγ2⟩
  choose Γ h1 h2 h3 h4 using hex; exact ⟨Γ, h1, h2, h3, h4⟩

/-- Directional $L$-differentiability of
$\mu \mapsto W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$ for $\sigma \ge 0$ when
$F_{\mu^\sigma_\theta}$ and $F_{\nu^\sigma_\theta}$ are continuous and strictly increasing. -/
theorem hasLionsDerivAt_projWassersteinSq_of_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ν : P2 k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf
        ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ (lawToWassersteinSpace X)) :
          ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      StrictMono (cdf
          ((projMeasure (θ : EuclideanSpace ℝ (Fin k))
          (gaussianConv σ (lawToWassersteinSpace X)) :
    ProbabilityMeasure ℝ) : Measure ℝ)))
    (hFν : Continuous (cdf ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν) :
          ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      StrictMono (cdf ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν) :
          ProbabilityMeasure ℝ) : Measure ℝ))) :
    HasLionsDerivAt P
      (fun μ' : P2 k ↦ (1 / 2 : ℝ) *
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ'))
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν)) ^ 2)
      X (lDerivProjWassersteinSq σ θ (lawToWassersteinSpace X) ν) := by
  let μ := lawToWassersteinSpace X
  have hmem : MemLp (fun ω ↦ lDerivProjWassersteinSq σ θ μ ν (X ω)) 2 P :=
    memLp_comp_lawToWassersteinSpace P X (memLp_lDerivProjWassersteinSq_toMeasure hσ θ μ ν hFμ.1)
  rw [hasLionsDerivAt_iff]; refine ⟨hmem, hasFDerivAt_of_seq fun ξ hξ ↦ ?_⟩
  let X_m := (Lp.aestronglyMeasurable X).mk X
  obtain ⟨Γ, hΓ_prob, hΓ_fst, hΓ_u, hΓ_snd⟩ := exists_coupling_X_add_seq hσ θ ν P X ξ
  have h_tendsto_rem := tendsto_integral_sq_sub_quantileTransportMap_coupling hσ θ ν X hFμ hFν
    X_m (Lp.aestronglyMeasurable X).measurable_mk (Lp.aestronglyMeasurable X).ae_eq_mk
    ξ hξ Γ hΓ_prob hΓ_fst hΓ_u hΓ_snd
  have h_tendsto_rhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖ξ n‖ +
      Real.sqrt (∫ q, |quantileTransportMap σ θ μ ν
        (projMap θ.1 (X_m q.1.1) + q.1.2) - q.2.2| ^ 2 ∂(Γ n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_zero_iff_norm_tendsto_zero.mp hξ)).add
      ((Real.continuous_sqrt.tendsto 0).comp h_tendsto_rem)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h_tendsto_rhs; have _ := hΓ_prob n
  have h_inner_eq : (innerSL ℝ (hmem.toLp (fun ω ↦ lDerivProjWassersteinSq σ θ μ ν (X ω)))) (ξ n) =
      ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ n ω⟫ ∂P := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with ω hω; rw [hω]
  simp only [lionsLift_apply]; rw [h_inner_eq]
  exact projWassersteinSq_sub_sub_div_le hσ θ ν X (ξ n) hFμ.1 (hΓ_fst n) (hΓ_u n) (hΓ_snd n)

/-- Directional $L$-differentiability of
$\mu \mapsto W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$ for every $\sigma > 0$. -/
theorem hasLionsDerivAt_projWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ν : P2 k)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    HasLionsDerivAt P (fun μ' : P2 k ↦ (1 / 2 : ℝ) *
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ'))
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν)) ^ 2)
      X (lDerivProjWassersteinSq σ θ (lawToWassersteinSpace X) ν) :=
  hasLionsDerivAt_projWassersteinSq_of_nonneg hσ.le θ ν P X
    (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ _)
    (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ ν)

/-- $L$-differentiability of $\mu \mapsto SW_2^\sigma(\mu, \nu)^2$
for $\sigma \ge 0$ when every directional projected CDF is continuous and strictly increasing. -/
theorem hasLionsDerivAt_regSlicedWassersteinSq_of_nonneg {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (ν : P2 k) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      Continuous (cdf
          ((projMeasure (θ : EuclideanSpace ℝ (Fin k))
            (gaussianConv σ (lawToWassersteinSpace X)) :
    ProbabilityMeasure ℝ) : Measure ℝ)) ∧
        StrictMono (cdf
          ((projMeasure (θ : EuclideanSpace ℝ (Fin k))
            (gaussianConv σ (lawToWassersteinSpace X)) :
    ProbabilityMeasure ℝ) : Measure ℝ)))
    (hFν : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, Continuous (cdf
          ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν) :
            ProbabilityMeasure ℝ) : Measure ℝ)) ∧
        StrictMono (cdf ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ν) :
            ProbabilityMeasure ℝ) : Measure ℝ))) :
    HasLionsDerivAt P (fun μ' : P2 k ↦ regSlicedWassersteinSq σ μ' ν) X
      (lDerivRegSlicedWassersteinSq σ (lawToWassersteinSpace X) ν) := by
  let μ := lawToWassersteinSpace X; rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : lDerivRegSlicedWassersteinSq σ μ ν = fun _ ↦ 0 := by
      ext x; have := isEmpty_unitSphere_zero
      simp [lDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    have hconst : (fun μ' : P2 0 ↦ regSlicedWassersteinSq σ μ' ν) = fun _ ↦ 0 := by
      ext μ'; have := isEmpty_unitSphere_zero
      simp [regSlicedWassersteinSq_def, slicedWassersteinSq_def, integral_of_isEmpty]
    rw [hconst, hzero]; exact hasLionsDerivAt_const (0 : ℝ) X
  · have : NeZero k := ⟨hk.ne'⟩; let X_m := (Lp.aestronglyMeasurable X).mk X
    have hF_sm := stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν
    have h_prod_F := integrable_lDerivProjWassersteinSq_norm_sq_prod hσ μ ν fun θ ↦ (hFμ θ).1
    have h_norm_sq_P : Integrable (fun p : Ω × UnitSphere k ↦
        ‖lDerivProjWassersteinSq σ p.2 μ ν (X p.1)‖ ^ 2) (P.prod (sphereMeasure k)) := by
      have h1 : (P.prod (sphereMeasure k)).map (Prod.map X_m id) =
          (toMeasure μ).prod (sphereMeasure k) := by
        rw [← Measure.map_prod_map (μa := P) (μc := sphereMeasure k)
          (Lp.aestronglyMeasurable X).measurable_mk measurable_id, Measure.map_id, map_ae_mk_eq P X]
      refine ((integrable_map_measure (hF_sm.norm.pow 2).aestronglyMeasurable
        ((Lp.aestronglyMeasurable X).measurable_mk.prodMap measurable_id).aemeasurable).1
        (h1 ▸ h_prod_F)).congr ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := sphereMeasure k)).ae
        (Lp.aestronglyMeasurable X).ae_eq_mk] with p hp
      simp only [Function.comp_apply, Pi.pow_apply, Prod.map, id_eq]; rw [hp]
    have hmem : MemLp (fun ω ↦ lDerivRegSlicedWassersteinSq σ μ ν (X ω)) 2 P := by
      have h_int_sm : AEStronglyMeasurable (lDerivRegSlicedWassersteinSq σ μ ν)
          (toMeasure μ) := by
        rw [show lDerivRegSlicedWassersteinSq σ μ ν = fun x ↦
          ∫ θ : UnitSphere k, lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k from
          funext (lDerivRegSlicedWassersteinSq_def σ μ ν)]
        exact (hF_sm.integral_prod_right' (ν := sphereMeasure k)).aestronglyMeasurable
      refine memLp_comp_lawToWassersteinSpace P X (memLp_two_of_integrable_norm_sq h_int_sm
        (h_prod_F.integral_prod_left.mono' (h_int_sm.norm.pow 2) ?_))
      filter_upwards [h_prod_F.prod_right_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), lDerivRegSlicedWassersteinSq_def]
      have hmem_x := memLp_two_of_integrable_norm_sq
        (stronglyMeasurable_lDerivProjWassersteinSq hσ μ ν x).norm.aestronglyMeasurable
        (by simpa [Real.norm_eq_abs, sq_abs] using hx)
      have h1 : ‖lDerivRegSlicedWassersteinSq σ μ ν x‖ ≤
          ∫ θ : UnitSphere k, ‖lDerivProjWassersteinSq σ θ μ ν x‖ ∂sphereMeasure k := by
        rw [lDerivRegSlicedWassersteinSq_def]
        exact norm_integral_le_integral_norm (μ := sphereMeasure k)
          fun θ ↦ lDerivProjWassersteinSq σ θ μ ν x
      have h2 := sq_integral_le_integral_sq_of_memLp (sphereMeasure k) hmem_x
      rw [lDerivRegSlicedWassersteinSq_def] at h1
      have hnn :=
        norm_nonneg (∫ θ : UnitSphere k, lDerivProjWassersteinSq σ θ μ ν x ∂sphereMeasure k)
      nlinarith
    rw [hasLionsDerivAt_iff]; refine ⟨hmem, hasFDerivAt_of_seq fun ξ hξ ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
      (tendsto_zero_iff_norm_tendsto_zero.mp hξ) 1 zero_lt_one)
    let ξ' : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 P := fun n ↦ ξ (n + N₀)
    have hξ'_le : ∀ n : ℕ, ‖ξ' n‖ ≤ 1 := fun n ↦ by
      have h := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h; exact h.le
    have hξ'_tendsto : Tendsto ξ' atTop (𝓝 0) := hξ.comp (tendsto_add_atTop_nat N₀)
    choose Γ hΓ_prob hΓ_fst hΓ_u hΓ_snd using
      fun θ : UnitSphere k ↦ exists_coupling_X_add_seq hσ θ ν P X ξ'
    have hG_sm (n : ℕ) : AEStronglyMeasurable
        (fun p : Ω × UnitSphere k ↦ ⟪lDerivProjWassersteinSq σ p.2 μ ν (X p.1), ξ' n p.1⟫)
        (P.prod (sphereMeasure k)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hF_sm.aestronglyMeasurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable X).aemeasurable.prodMap aemeasurable_id)).prodMk
          ((Lp.aestronglyMeasurable (ξ' n)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst (μ := P) (ν := sphereMeasure k))))
    have hG_int (n : ℕ) : Integrable
        (fun p : Ω × UnitSphere k ↦ ⟪lDerivProjWassersteinSq σ p.2 μ ν (X p.1), ξ' n p.1⟫)
        (P.prod (sphereMeasure k)) := by
      refine ((h_norm_sq_P.add
        ((integrable_norm_sq_Lp P (ξ' n)).comp_fst (sphereMeasure k))).const_mul
        (1 / 2)).mono' (hG_sm n) (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      have := abs_real_inner_le_norm (lDerivProjWassersteinSq σ p.2 μ ν (X p.1)) (ξ' n p.1)
      nlinarith [sq_nonneg (‖lDerivProjWassersteinSq σ p.2 μ ν (X p.1)‖ - ‖ξ' n p.1‖)]
    have h_inner_eq (n : ℕ) :
        (innerSL ℝ (hmem.toLp (fun ω ↦ lDerivRegSlicedWassersteinSq σ μ ν (X ω)))) (ξ' n) =
          ∫ θ : UnitSphere k, ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂P
            ∂sphereMeasure k := by
      rw [innerSL_apply_apply, L2.inner_def]
      have hae : ∫ ω, ⟪hmem.toLp (fun ω ↦ lDerivRegSlicedWassersteinSq σ μ ν (X ω)) ω, ξ' n ω⟫ ∂P =
          ∫ ω, ⟪lDerivRegSlicedWassersteinSq σ μ ν (X ω), ξ' n ω⟫ ∂P := by
        refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with ω hω; rw [hω]
      rw [hae]; have h_swap_ae : ∀ᵐ ω ∂P, ⟪lDerivRegSlicedWassersteinSq σ μ ν (X ω), ξ' n ω⟫ =
          ∫ θ : UnitSphere k, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂sphereMeasure k := by
        filter_upwards [h_norm_sq_P.prod_right_ae] with ω hω
        have hint_ω : Integrable (fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν (X ω))
            (sphereMeasure k) := (memLp_two_of_integrable_norm_sq
          (stronglyMeasurable_lDerivProjWassersteinSq hσ μ ν (X ω)).aestronglyMeasurable
          (by simpa [Real.norm_eq_abs, sq_abs] using hω)).integrable one_le_two
        have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (ξ' n ω)) hint_ω
        rw [lDerivRegSlicedWassersteinSq_def, real_inner_comm, ← innerSL_apply_apply, ← hcomm]
        exact integral_congr_ae (.of_forall fun θ ↦ by simp [innerSL_apply_apply, real_inner_comm])
      rw [integral_congr_ae h_swap_ae, integral_integral_swap (hG_int n)]
    let f_θ (θ : UnitSphere k) (Z : Lp (EuclideanSpace ℝ (Fin k)) 2 P) : ℝ :=
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ (lawToWassersteinSpace Z)))
        (projW2 θ (gaussianConv σ ν)) ^ 2
    let rem (n : ℕ) (θ : UnitSphere k) : ℝ :=
      |f_θ θ (X + ξ' n) - f_θ θ X - ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂P| /
        ‖ξ' n‖
    have h_rem_meas (n : ℕ) : AEStronglyMeasurable (rem n) (sphereMeasure k) := by
      have hm1 := (integrable_projMeasure_dist_sq σ
        (lawToWassersteinSpace (X + ξ' n)) ν).aestronglyMeasurable
      have hm2 := (integrable_projMeasure_dist_sq σ μ ν).aestronglyMeasurable
      have hm3 := (hG_int n).integral_prod_right.aestronglyMeasurable
      exact ((hm1.sub hm2).sub hm3).norm.mul_const (‖ξ' n‖⁻¹)
    let C_dom : ℝ := (1 / 2 : ℝ) + Real.sqrt (4 * ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ν))
    have h_dom_tendsto :
        Tendsto (fun n ↦ ∫ θ : UnitSphere k, rem n θ ∂sphereMeasure k) atTop (𝓝 0) := by
      rw [← (by simp : ∫ _ : UnitSphere k, (0 : ℝ) ∂sphereMeasure k = 0)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom) h_rem_meas
        (integrable_const C_dom) (fun n ↦ .of_forall fun θ ↦ ?_) (.of_forall fun θ ↦ ?_)
      · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
        have _ := hΓ_prob θ n
        have h_law_TU0 := coupling_law_TU0 hσ θ ν X (hFμ θ).1 X_m
          (Lp.aestronglyMeasurable X).measurable_mk (Lp.aestronglyMeasurable X).ae_eq_mk
          (hΓ_fst θ n)
        have h_law_y := coupling_law_y θ _ ν (hΓ_snd θ n)
        have hm_TU0 : Measurable fun q : (Ω × ℝ) × ℝ × ℝ ↦
            quantileTransportMap σ θ μ ν (projMap θ.1 (X_m q.1.1) + q.1.2) :=
          (measurable_quantileTransportMap σ θ μ ν).comp
            ((((measurable_projMap _).comp
              (Lp.aestronglyMeasurable X).measurable_mk).comp measurable_fst).add
              measurable_snd |>.comp measurable_fst)
        have h4 := (integral_sq_sub_le_four_mul (Γ θ n) θ ν hm_TU0
          (measurable_snd.comp measurable_snd) h_law_TU0 h_law_y).2
        dsimp only [Function.comp_apply] at h4
        refine (projWassersteinSq_sub_sub_div_le hσ θ ν X (ξ' n) (hFμ θ).1
          (hΓ_fst θ n) (hΓ_u θ n) (hΓ_snd θ n)).trans ?_
        have hrt := Real.sqrt_le_sqrt h4
        have hle1 : (1 / 2 : ℝ) * ‖ξ' n‖ ≤ 1 / 2 := by nlinarith [hξ'_le n]
        dsimp only [C_dom]; linarith
      · have h_tr := tendsto_integral_sq_sub_quantileTransportMap_coupling hσ θ ν X (hFμ θ) (hFν θ)
          X_m (Lp.aestronglyMeasurable X).measurable_mk (Lp.aestronglyMeasurable X).ae_eq_mk
          ξ' hξ'_tendsto (Γ θ) (hΓ_prob θ) (hΓ_fst θ) (hΓ_u θ) (hΓ_snd θ)
        have h_rhs_lim : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖ξ' n‖ +
            Real.sqrt (∫ q, |quantileTransportMap σ θ μ ν
              (projMap θ.1 (X_m q.1.1) + q.1.2) - q.2.2| ^ 2 ∂(Γ θ n))) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
            (tendsto_zero_iff_norm_tendsto_zero.mp hξ'_tendsto)).add
            ((Real.continuous_sqrt.tendsto 0).comp h_tr)
        refine squeeze_zero (fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
          h_rhs_lim
        have _ := hΓ_prob θ n
        exact projWassersteinSq_sub_sub_div_le hσ θ ν X (ξ' n) (hFμ θ).1
          (hΓ_fst θ n) (hΓ_u θ n) (hΓ_snd θ n)
    have h_shift_tendsto : Tendsto
        (fun n ↦
          |MeasureTheory.lionsLift P (fun μ' : P2 k ↦ regSlicedWassersteinSq σ μ' ν) (X + ξ' n) -
            MeasureTheory.lionsLift P (fun μ' : P2 k ↦ regSlicedWassersteinSq σ μ' ν) X -
            (innerSL ℝ (hmem.toLp (fun ω ↦ lDerivRegSlicedWassersteinSq σ μ ν (X ω)))) (ξ' n)| /
          ‖ξ' n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
        h_dom_tendsto
      simp only [lionsLift_apply, regSlicedWassersteinSq_def, slicedWassersteinSq_def]
      rw [h_inner_eq n]
      have hi1 := integrable_projMeasure_dist_sq σ (lawToWassersteinSpace (X + ξ' n)) ν
      have hi2 := integrable_projMeasure_dist_sq σ μ ν
      have hi3 : Integrable (fun θ : UnitSphere k ↦
          ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂P) (sphereMeasure k) :=
        (hG_int n).integral_prod_right
      have heq_int :
          ∫ θ : UnitSphere k, f_θ θ (X + ξ' n) ∂sphereMeasure k -
            ∫ θ : UnitSphere k, f_θ θ X ∂sphereMeasure k -
            ∫ θ : UnitSphere k, ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂P
              ∂sphereMeasure k =
          ∫ θ : UnitSphere k, (f_θ θ (X + ξ' n) - f_θ θ X -
            ∫ ω, ⟪lDerivProjWassersteinSq σ θ μ ν (X ω), ξ' n ω⟫ ∂P) ∂sphereMeasure k := by
        rw [← integral_sub hi1 hi2]; exact (integral_sub (hi1.sub hi2) hi3).symm
      rw [heq_int]
      exact (div_le_div_of_nonneg_right abs_integral_le_integral_abs (norm_nonneg _)).trans_eq
        (integral_div _ _).symm
    rwa [← tendsto_add_atTop_iff_nat N₀]

/-- $L$-differentiability of $\mu \mapsto SW_2^\sigma(\mu, \nu)^2$
for every $\sigma > 0$. -/
theorem hasLionsDerivAt_regSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ν : P2 k) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    HasLionsDerivAt P (fun μ' : P2 k ↦ regSlicedWassersteinSq σ μ' ν) X
      (lDerivRegSlicedWassersteinSq σ (lawToWassersteinSpace X) ν) :=
  hasLionsDerivAt_regSlicedWassersteinSq_of_nonneg hσ.le ν P X
    (fun θ ↦ continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ _)
    (fun θ ↦ continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ ν)

end Papers.arxiv_2209_15028
