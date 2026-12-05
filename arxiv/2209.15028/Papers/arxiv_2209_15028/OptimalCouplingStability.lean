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
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile.Map

/-!
# One-Dimensional Optimal Coupling Stability and $L^2$ Measurability Helpers

This module establishes the one-dimensional $W_2$-stability of quantile optimal couplings
(`[Gangbo-Tudorascu, Lemma 2.5]`) together with the $L^2$, measurability, and coupling marginal
lemmas required for the Fréchet Lions $L$-differentiability proofs in `FirstDerivative`.

## Main declarations

- `Papers.arxiv_2209_15028.tendsto_integral_sq_sub_quantileTransportMap_coupling`: $L^2$
  stability of optimal couplings between Gaussian-convolved projected measures.
- `Papers.arxiv_2209_15028.memLp_lDerivProjWassersteinSq_toMeasure`,
  `Papers.arxiv_2209_15028.integrable_lDerivProjWassersteinSq_norm_sq_prod`: $L^2$ and joint
  integrability estimates for the directional Lions derivative fields.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2, proof of
   citing `[Gangbo-Tudorascu, Lemma 2.5]`):
  - `tendsto_integral_sq_sub_quantileTransportMap_coupling`.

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

/-- Pushing forward `projMeasure θ.1 (gaussianConv σ μ)` along `quantileTransportMap σ θ μ ν`
yields `projMeasure θ.1 (gaussianConv σ ν)` when the source CDF is continuous. -/
theorem map_quantileTransportMap_eq {k : ℕ} {σ : ℝ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (hcont : Continuous (cdf ((projMeasure θ.1 (gaussianConv σ μ) :
      ProbabilityMeasure ℝ) : Measure ℝ))) :
    ((projMeasure θ.1 (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ).map
        (quantileTransportMap σ θ μ ν) =
      ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [show quantileTransportMap σ θ μ ν =
    quantileTransportMap1D (projConvMeas σ θ μ) (projConvMeas σ θ ν) from
    funext (quantileTransportMap_def σ θ μ ν)]
  exact map_quantileTransportMap1D_eq hcont

/-- The quantile coupling of two probability measures on `ℝ` is optimal for the squared
Euclidean distance cost. -/
theorem isOptimalCoupling_quantileCoupling_two (m₁ m₂ : Measure ℝ)
    [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (m₁.quantileCoupling m₂) m₁ m₂ := by
  simpa using Measure.isOptimalCoupling_quantileCoupling m₁ m₂ (p := 2) one_le_two

private lemma sq_sub_le_two_mul_sq_add (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sphere_norm {k : ℕ} (θ : UnitSphere k) : ‖θ.1‖ = 1 := by simp

/-- The unit sphere in $\mathbb{R}^0$ is empty. -/
theorem isEmpty_unitSphere_zero :
    IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun θ ↦ by
    have h1 := sphere_norm θ; rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩

private lemma memLp_id_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) : MemLp (fun x : E ↦ x) 2 ν := by
  rw [TauCeti.hasFiniteMoment_def] at hν; obtain ⟨x₀, hx₀⟩ := hν
  have h0 : MemLp (fun x : E ↦ x - x₀) 2 ν :=
    (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
      (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_dist, dist_eq_norm', ofReal_norm])).2 hx₀
  exact (h0.add (memLp_const x₀)).ae_eq (.of_forall fun x ↦ by simp)

/-- The identity function on `ℝ` belongs to $L^2$ with respect to any projected measure in
$\mathcal{P}_2(\mathbb{R}^k)$. -/
theorem memLp_id_projMeasure {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ρ : P2 k) :
    MemLp (fun x : ℝ ↦ x) 2 ((projMeasure θ.1 ρ : ProbabilityMeasure ℝ) : Measure ℝ) :=
  memLp_id_of_hasFiniteMoment (projW2 θ ρ).hasFiniteMoment

/-- A measurable map pushing `m` forward to an $L^2$-integrable measure `ν` belongs to
$L^2(m)$. -/
theorem memLp_of_map_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {f : α → ℝ} (hf : Measurable f) {ν : Measure ℝ}
    (hmap : m.map f = ν) (hν : MemLp (fun x : ℝ ↦ x) 2 ν) :
    MemLp f 2 m :=
  (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).1 (hmap.symm ▸ hν)

private lemma integrable_sq_of_map_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {f : α → ℝ} (hf : Measurable f) {ν : Measure ℝ}
    (hmap : m.map f = ν) (hν : Integrable (fun w : ℝ ↦ w ^ 2) ν) :
    Integrable (fun a ↦ f a ^ 2) m :=
  (integrable_map_measure (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable
    hf.aemeasurable).1 (hmap ▸ hν)

private lemma integral_sq_of_map_eq {α : Type*} [MeasurableSpace α] (m : Measure α)
    {f : α → ℝ} (hf : Measurable f) {ν : Measure ℝ}
    (hmap : m.map f = ν) : ∫ a, f a ^ 2 ∂m = ∫ w, w ^ 2 ∂ν := by
  rw [← hmap, integral_map hf.aemeasurable
    (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]

/-- Pushing `P` forward by a measurable representative of `X` gives the law of `X` in
$\mathcal{P}_2(\mathbb{R}^k)$. -/
theorem map_ae_mk_eq {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P) :
    P.map ((Lp.aestronglyMeasurable X).mk X) = toMeasure (lawToWassersteinSpace X) := by
  rw [Measure.map_congr (Lp.aestronglyMeasurable X).ae_eq_mk.symm, toMeasure_def,
    coe_lawToWassersteinSpace]

/-- An a.e. strongly measurable function with integrable squared norm belongs to
$L^2(m)$. -/
theorem memLp_two_of_integrable_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {m : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f m) (hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) m) : MemLp f 2 m :=
  (memLp_two_iff_integrable_sq_norm hf).2 hsq

private lemma integrable_norm_sq_Lp {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Lp E 2 P) : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := by
  simpa [Real.rpow_two] using (Lp.memLp Z).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-- The integral of `‖Z ω‖ ^ 2` for an $L^2$ Hilbert-space random variable `Z` equals
`‖Z‖ ^ 2`. -/
theorem integral_norm_sq_Lp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Lp E 2 P) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P = ‖Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq Z, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ (real_inner_self_eq_norm_sq _).symm)

/-- Jensen's inequality for squares: `(∫ f dm) ^ 2 ≤ ∫ f ^ 2 dm` for a probability
measure `m` and `f ∈ L^2(m)`. -/
theorem sq_integral_le_integral_sq_of_memLp {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} (hf : MemLp f 2 m) :
    (∫ y, f y ∂m) ^ 2 ≤ ∫ y, f y ^ 2 ∂m := by
  set c : ℝ := ∫ y, f y ∂m
  have hnonneg : 0 ≤ ∫ y, (f y - c) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ y, (f y - c) ^ 2 ∂m = ∫ y, f y ^ 2 ∂m - 2 * c * ∫ y, f y ∂m + c ^ 2 := by
    have hi1 := hf.integrable_sq.sub ((hf.integrable one_le_two).const_mul (2 * c))
    calc ∫ y, (f y - c) ^ 2 ∂m = ∫ y, ((f y ^ 2 - 2 * c * f y) + c ^ 2) ∂m :=
          integral_congr_ae (.of_forall fun _ ↦ by ring)
      _ = ∫ y, (f y ^ 2 - 2 * c * f y) ∂m + ∫ _ : α, c ^ 2 ∂m :=
          integral_add hi1 (integrable_const _)
      _ = _ := by
          rw [integral_sub hf.integrable_sq ((hf.integrable one_le_two).const_mul _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hexp] at hnonneg; dsimp only [c] at hnonneg; nlinarith

/-- The directional projection `|projMap θ.1 x|` is bounded by `‖x‖` for `θ` on the unit
sphere. -/
theorem abs_projMap_le_norm {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (x : EuclideanSpace ℝ (Fin k)) :
    |projMap θ.1 x| ≤ ‖x‖ := by
  rw [projMap_def]; simpa [sphere_norm θ] using abs_real_inner_le_norm x θ.1

/-- The squared projection `projMap θ.1 x ^ 2` is bounded by `‖x‖ ^ 2` for `θ` on the
unit sphere. -/
theorem projMap_sq_le_norm_sq {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (x : EuclideanSpace ℝ (Fin k)) :
    projMap θ.1 x ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_norm]; exact abs_projMap_le_norm θ x)

private lemma integrable_projMap_sq {k : ℕ} (θ : UnitSphere k) (μ : P2 k) :
    Integrable (fun x ↦ projMap θ.1 x ^ 2) (toMeasure μ) :=
  (integrable_norm_sq_toMeasure μ).mono' ((measurable_projMap _).pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact projMap_sq_le_norm_sq θ x)

private lemma integral_projMap_sq_le {k : ℕ} (θ : UnitSphere k) (μ : P2 k) :
    ∫ x, projMap θ.1 x ^ 2 ∂toMeasure μ ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure μ :=
  integral_mono (integrable_projMap_sq θ μ) (integrable_norm_sq_toMeasure μ)
    (projMap_sq_le_norm_sq θ)

private lemma integral_projMeasure_sq_le {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    ∫ w, w ^ 2 ∂((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ := by
  rw [toMeasure_projMeasure, integral_map (measurable_projMap _).aemeasurable
    (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]
  exact integral_projMap_sq_le θ ρ

private lemma map_prod_projMap_add_eq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (θ : UnitSphere k) (μ : P2 k) :
    ((toMeasure μ).prod (gauss1D σ)).map
        (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) = projConvMeas σ θ μ := by
  unfold projConvMeas projW2
  rw [toMeasure_projMeasure_gaussianConv_of_nonneg hσ θ μ, toMeasure_projMeasure, Measure.conv]
  change ((toMeasure μ).prod (gauss1D σ)).map
    ((fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ Prod.map (projMap θ.1) id) = _
  rw [← Measure.map_map measurable_add ((measurable_projMap _).prodMap measurable_id),
    ← Measure.map_prod_map (μa := toMeasure μ) (μc := gauss1D σ)
      (measurable_projMap _) measurable_id, Measure.map_id]

/-- The directional Lions derivative field `lDerivProjWassersteinSq σ θ μ ν` belongs to
$L^2(\mu)$ when `projMeasure θ.1 (gaussianConv σ μ)` has a continuous CDF. -/
theorem memLp_lDerivProjWassersteinSq_toMeasure {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k)
    (hcont : Continuous (cdf ((projMeasure θ.1 (gaussianConv σ μ) :
      ProbabilityMeasure ℝ) : Measure ℝ))) :
    MemLp (lDerivProjWassersteinSq σ θ μ ν) 2 (toMeasure μ) := by
  let F : EuclideanSpace ℝ (Fin k) × ℝ → ℝ :=
    fun p ↦ quantileTransportMap σ θ μ ν (projMap θ.1 p.1 + p.2)
  have hm_proj : Measurable (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) :=
    ((measurable_projMap _).comp measurable_fst).add measurable_snd
  have hF_meas : Measurable F := (measurable_quantileTransportMap σ θ μ ν).comp hm_proj
  have hT_mem := memLp_of_map_eq _ (measurable_quantileTransportMap σ θ μ ν)
    (map_quantileTransportMap_eq θ μ ν hcont) (memLp_id_projMeasure θ (gaussianConv σ ν))
  have hF_sq_int := ((memLp_map_measure_iff
    (measurable_quantileTransportMap σ θ μ ν).aestronglyMeasurable hm_proj.aemeasurable).1
    (by rw [map_prod_projMap_add_eq hσ θ μ]; exact hT_mem)).integrable_sq
  have hF_ae : ∀ᵐ x ∂toMeasure μ, MemLp (fun y ↦ F (x, y)) 2 (gauss1D σ) := by
    filter_upwards [hF_sq_int.prod_right_ae] with x hx
    exact memLp_two_of_integrable_norm_sq
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hx)
  have h_sm := StronglyMeasurable.integral_prod_right' (ν := gauss1D σ) hF_meas.stronglyMeasurable
  have h_int_sq : Integrable (fun x ↦ (∫ y, F (x, y) ∂gauss1D σ) ^ 2) (toMeasure μ) :=
    hF_sq_int.integral_prod_left.mono' (h_sm.measurable.pow_const 2).aestronglyMeasurable
      (by filter_upwards [hF_ae] with x hx; rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_integral_le_integral_sq_of_memLp (gauss1D σ) hx)
  have h_sm_diff : AEStronglyMeasurable (fun x ↦ projMap θ.1 x -
      ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) (toMeasure μ) :=
    (measurable_projMap _).aestronglyMeasurable.sub h_sm.aestronglyMeasurable
  have h_int_diff : Integrable (fun x ↦ (projMap θ.1 x -
      ∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ) ^ 2) (toMeasure μ) := by
    refine (((integrable_projMap_sq θ μ).add h_int_sq).const_mul 2).mono' (h_sm_diff.pow 2)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    linarith [sq_sub_le_two_mul_sq_add (projMap θ.1 x)
      (∫ y, quantileTransportMap σ θ μ ν (projMap θ.1 x + y) ∂gauss1D σ)]
  exact memLp_two_of_integrable_norm_sq
    ((h_sm_diff.smul_const (θ.1 : EuclideanSpace ℝ (Fin k))).congr
      (.of_forall fun x ↦ (lDerivProjWassersteinSq_eq_integral hσ θ μ ν x).symm))
    (h_int_diff.congr (.of_forall fun x ↦ by
      dsimp only; rw [lDerivProjWassersteinSq_eq_integral hσ θ μ ν x, norm_smul,
        Real.norm_eq_abs, sphere_norm θ, mul_one, sq_abs]))

private lemma continuous_projMeasure {k : ℕ} (ρ : P2 k) :
    Continuous fun θ : UnitSphere k ↦ (projW2 θ ρ : ProbabilityMeasure ℝ) := by
  rw [continuous_iff_seqContinuous]; intro θs θ hθ
  change Tendsto (fun n ↦ (projW2 (θs n) ρ : ProbabilityMeasure ℝ))
    atTop (𝓝 (projW2 θ ρ : ProbabilityMeasure ℝ))
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hint (u : UnitSphere k) :
      ∫ z, f z ∂(projW2 u ρ : ProbabilityMeasure ℝ) = ∫ w, f (projMap u.1 w) ∂toMeasure ρ := by
    rw [toMeasure_projMeasure,
      integral_map (measurable_projMap _).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [hint]; refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp
      (lipschitzWith_projMap (by simp : ‖(θs n).1‖ ≤ 1)).continuous).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ .of_forall fun w ↦ f.norm_coe_le_norm _)
    (.of_forall fun w ↦ (f.continuous.tendsto _).comp ?_)
  have hinner : Continuous fun u : UnitSphere k ↦ projMap u.1 w := by
    simp only [projMap_def]
    exact continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)
  exact (hinner.tendsto θ).comp hθ

private lemma measurable_cdf_projConvMeas_const {k : ℕ} (σ : ℝ) (ρ : P2 k) (b : ℝ) :
    Measurable fun θ : UnitSphere k ↦ cdf (projConvMeas σ θ ρ) b := by
  let φ : ℕ → ℝ →ᵇ ℝ := fun m ↦
    { toFun := fun z ↦ max 0 (min 1 ((b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1))))
      continuous_toFun := continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const _))
      map_bounded' := ⟨2, fun x y ↦ by
        have hb (z : ℝ) : max (0 : ℝ) (min 1 ((b + 1 / ((m : ℝ) + 1) - z) /
            (1 / ((m : ℝ) + 1)))) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]⟩ }
  have hcont_m (m : ℕ) : Continuous fun θ : UnitSphere k ↦ ∫ z, φ m z ∂projConvMeas σ θ ρ := by
    rw [continuous_iff_seqContinuous]; intro θs θ hθ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (((continuous_projMeasure (gaussianConv σ ρ)).tendsto θ).comp hθ)) (φ m)
  refine measurable_of_tendsto_metrizable (fun m ↦ (hcont_m m).measurable)
    (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (φ m).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun m ↦ .of_forall fun z ↦ by
      dsimp only [φ, BoundedContinuousFunction.coe_mk]
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ≤ b
  · rw [indicator_of_mem hz, Pi.one_apply]; refine tendsto_const_nhds.congr fun m ↦ ?_
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 : 1 ≤ (b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1)) :=
      (le_div_iff₀ hδ).mpr (by linarith)
    dsimp only [φ, BoundedContinuousFunction.coe_mk]; rw [min_eq_left h1, max_eq_right zero_le_one]
  · push Not at hz; rw [indicator_of_notMem (not_le.mpr hz)]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (z - b) (sub_pos.mpr hz)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle0 : (b + 1 / ((m : ℝ) + 1) - z) / (1 / ((m : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    dsimp only [φ, BoundedContinuousFunction.coe_mk]
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private lemma measurable_cdf_projConvMeas {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2 := by
  apply measurable_of_Iio; intro c
  have hset : (fun p : UnitSphere k × ℝ ↦ cdf (projConvMeas σ p.1 ρ) p.2) ⁻¹' Iio c =
      ⋃ q : ℚ, {θ : UnitSphere k | cdf (projConvMeas σ θ ρ) (q : ℝ) < c} ×ˢ Iio (q : ℝ) := by
    ext ⟨θ, z⟩; simp only [mem_preimage, mem_Iio, mem_iUnion, mem_prod, mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((cdf (projConvMeas σ θ ρ)).right_continuous z)
        (c - cdf (projConvMeas σ θ ρ) z) (sub_pos.mpr hlt)
      obtain ⟨q, hzq, hqδ⟩ := exists_rat_btwn (lt_add_of_pos_right z hδ_pos)
      refine ⟨q, ?_, hzq⟩
      have hd := hball hzq.le
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzq.le)]; linarith)
      rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans_lt hd]
    · rintro ⟨q, hqc, hzq⟩; exact ((cdf (projConvMeas σ θ ρ)).mono hzq.le).trans_lt hqc
  rw [hset]; exact MeasurableSet.iUnion fun q : ℚ ↦
    (measurableSet_lt (measurable_cdf_projConvMeas_const σ ρ q) measurable_const).prod
      measurableSet_Iio

private lemma measurableSet_const_prop {α : Type*} [MeasurableSpace α] (P : Prop) :
    MeasurableSet (Set.ofPred fun _ : α ↦ P) := by
  by_cases hP : P
  · have hset : (Set.ofPred fun _ : α ↦ P) = Set.univ := Set.ext fun _ ↦ iff_of_true hP trivial
    rw [hset]; exact MeasurableSet.univ
  · have hset : (Set.ofPred fun _ : α ↦ P) = ∅ := Set.ext fun _ ↦ iff_of_false hP id
    rw [hset]; exact MeasurableSet.empty

private lemma measurable_quantile_projConvMeas {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun q : UnitSphere k × ℝ ↦ (projConvMeas σ q.1 ρ).quantile q.2 := by
  have hp_ioo : MeasurableSet {t : ℝ | 0 < t ∧ t < 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  have h_one : Measurable fun θ : UnitSphere k ↦ (projConvMeas σ θ ρ).quantile 1 := by
    apply measurable_of_Iic; intro b
    have hset : {θ : UnitSphere k | (projConvMeas σ θ ρ).quantile 1 ≤ b} =
        ({θ : UnitSphere k | ∀ r : ℚ, cdf (projConvMeas σ θ ρ) r < 1} ∩ {θ | (0 : ℝ) ≤ b}) ∪
        (⋂ m : ℕ, {θ : UnitSphere k | ∃ r : ℚ, (r : ℝ) < b + 1 / ((m : ℝ) + 1) ∧
          1 ≤ cdf (projConvMeas σ θ ρ) r}) := by
      ext θ; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter]
      let s1 : Set ℝ := {x : ℝ | 1 ≤ cdf (projConvMeas σ θ ρ) x}
      rw [Measure.quantile_def]; constructor
      · intro hle; by_cases hemp : s1.Nonempty
        · right; obtain ⟨x₀, hx₀⟩ := hemp; have hclosed : IsClosed s1 := by
            rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
            simp only [s1, mem_compl_iff, mem_ofPred_eq, not_le] at hx
            obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
              ((cdf (projConvMeas σ θ ρ)).right_continuous x)
              (1 - cdf (projConvMeas σ θ ρ) x) (sub_pos.mpr hx)
            refine mem_of_superset (Iio_mem_nhds (lt_add_of_pos_right x hδ_pos))
              fun y (hy : y < x + δ) ↦ ?_
            simp only [s1, mem_compl_iff, mem_ofPred_eq, not_le]
            rcases lt_or_ge y x with hyx | hyx
            · exact ((cdf _).mono hyx.le).trans_lt hx
            · have hd := hball hyx
                (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith)
              rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans_lt hd]
          have hmem_inf : 1 ≤ cdf (projConvMeas σ θ ρ) (sInf s1) :=
            hclosed.csInf_mem ⟨x₀, hx₀⟩ (Measure.bddBelow_setOf_le_cdf _ zero_lt_one)
          intro m; have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          obtain ⟨r, hsr, hrb⟩ :=
            exists_rat_btwn (show sInf s1 < b + 1 / ((m : ℝ) + 1) by linarith)
          exact ⟨r, hrb, hmem_inf.trans ((cdf _).mono hsr.le)⟩
        · left; rw [not_nonempty_iff_eq_empty] at hemp
          have hq0 : sInf s1 = 0 := by rw [hemp, Real.sInf_empty]
          refine ⟨fun r ↦ ?_, hq0 ▸ hle⟩; by_contra hge; push Not at hge
          have : (r : ℝ) ∈ s1 := hge; rw [hemp] at this; exact this
      · rintro (⟨hall, hb0⟩ | hall_m)
        · have hemp : s1 = ∅ := by
            ext x; simp only [s1, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            obtain ⟨r, hxr⟩ := exists_rat_gt x; exact ((cdf _).mono hxr.le).trans_lt (hall r)
          change sInf s1 ≤ b; rw [hemp, Real.sInf_empty]; exact hb0
        · by_contra hlt; push Not at hlt
          obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
            (sInf s1 - b) (sub_pos.mpr hlt))
          have hm := hm m le_rfl; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hm
          obtain ⟨r, hrb, hrcdf⟩ := hall_m m
          have := csInf_le (Measure.bddBelow_setOf_le_cdf _ zero_lt_one) hrcdf; linarith
    change MeasurableSet {θ : UnitSphere k | (projConvMeas σ θ ρ).quantile 1 ≤ b}; rw [hset]
    simp only [ofPred_forall, ofPred_exists, ofPred_and]
    exact ((MeasurableSet.iInter fun r : ℚ ↦
        measurableSet_lt (measurable_cdf_projConvMeas_const σ ρ r) measurable_const).inter
      (measurableSet_const_prop (α := UnitSphere k) _)).union
      (MeasurableSet.iInter fun m : ℕ ↦ MeasurableSet.iUnion fun r : ℚ ↦
        (measurableSet_const_prop (α := UnitSphere k) _).inter
          (measurableSet_le measurable_const (measurable_cdf_projConvMeas_const σ ρ r)))
  have h_mid : Measurable fun q : UnitSphere k × ℝ ↦
      if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 := by
    apply measurable_of_Iic; intro b; have hset : {q : UnitSphere k × ℝ |
        (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b} =
        (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1}) ∩
          {q : UnitSphere k × ℝ | q.2 ≤ cdf (projConvMeas σ q.1 ρ) b}) ∪
        (((Set.univ : Set (UnitSphere k)) ×ˢ {t : ℝ | 0 < t ∧ t < 1})ᶜ ∩
          {q : UnitSphere k × ℝ | (0 : ℝ) ≤ b}) := by
      ext ⟨θ, t⟩; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ,
        true_and, mem_compl_iff]
      by_cases ht : 0 < t ∧ t < 1 <;> simp [ht, Measure.quantile_le_iff]
    change MeasurableSet {q : UnitSphere k × ℝ |
      (if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0) ≤ b}; rw [hset]
    exact ((MeasurableSet.univ.prod hp_ioo).inter (measurableSet_le measurable_snd
        ((measurable_cdf_projConvMeas σ ρ).comp (measurable_fst.prodMk measurable_const)))).union
      ((MeasurableSet.univ.prod hp_ioo).compl.inter (measurableSet_const_prop _))
  rw [show (fun q : UnitSphere k × ℝ ↦ (projConvMeas σ q.1 ρ).quantile q.2) =
      fun q ↦ if q.2 = 1 then (projConvMeas σ q.1 ρ).quantile 1
        else if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 by
    ext ⟨θ, t⟩; by_cases ht1 : t = 1
    · simp [ht1]
    · simp only [ht1, ↓reduceIte]; by_cases ht0 : 0 < t ∧ t < 1
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]; rcases le_or_gt t 0 with hle0 | hgt0
        · exact Measure.quantile_of_nonpos _ hle0
        · exact Measure.quantile_of_one_lt _
            (lt_of_le_of_ne (not_lt.mp fun hlt1 ↦ ht0 ⟨hgt0, hlt1⟩) (Ne.symm ht1))]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (h_one.comp measurable_fst) h_mid

/-- The directional half-squared $W_2$ distance is integrable over the unit sphere with
respect to `sphereMeasure k`. -/
theorem integrable_projMeasure_dist_sq {k : ℕ} (σ : ℝ) (ρ ν : P2 k) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      (1 / 2 : ℝ) * dist (projMeasure θ.1 (gaussianConv σ ρ))
        (projMeasure θ.1 (gaussianConv σ ν)) ^ 2)
      (sphereMeasure k) := by
  have heq (θ : UnitSphere k) :
      (1 / 2 : ℝ) * dist (projW2 θ (gaussianConv σ ρ)) (projW2 θ (gaussianConv σ ν)) ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * |(projConvMeas σ θ ρ).quantile t - (projConvMeas σ θ ν).quantile t| ^ 2 := by
    have hopt := isOptimalCoupling_quantileCoupling_two (projConvMeas σ θ ρ) (projConvMeas σ θ ν)
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt, Measure.quantileCoupling_def,
      integral_map (by fun_prop : Measurable fun t : ℝ ↦
        ((projConvMeas σ θ ρ).quantile t, (projConvMeas σ θ ν).quantile t)).aemeasurable
        (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp_rw [heq]; have hm : Measurable fun q : UnitSphere k × ℝ ↦
      (1 / 2 : ℝ) * |(projConvMeas σ q.1 ρ).quantile q.2 -
        (projConvMeas σ q.1 ν).quantile q.2| ^ 2 :=
    measurable_const.mul ((continuous_abs.measurable.comp
      ((measurable_quantile_projConvMeas σ ρ).sub
        (measurable_quantile_projConvMeas σ ν))).pow_const 2)
  set B : ℝ := ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ρ) +
    ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ν)
  refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
    (.of_forall fun θ ↦ ?_)
  rw [← heq θ, Real.norm_of_nonneg (by positivity)]
  have hopt := isOptimalCoupling_quantileCoupling_two (projConvMeas σ θ ρ) (projConvMeas σ θ ν)
  have _ : IsProbabilityMeasure ((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) :=
    hopt.1.isProbabilityMeasure
  have hi1 := hopt.1.integrable_comp_fst (memLp_id_projMeasure θ (gaussianConv σ ρ)).integrable_sq
  have hi2 := hopt.1.integrable_comp_snd (memLp_id_projMeasure θ (gaussianConv σ ν)).integrable_sq
  have hd_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2)
      ((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) :=
    ((hi1.add hi2).const_mul 2).mono'
      (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable
      (.of_forall fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        linarith [sq_sub_le_two_mul_sq_add z.1 z.2])
  rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hopt]; have hle : ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2
      ∂((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) ≤
      2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ρ + 2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ν := by
    calc _ ≤ ∫ z : ℝ × ℝ, (2 * z.1 ^ 2 + 2 * z.2 ^ 2)
            ∂((projConvMeas σ θ ρ).quantileCoupling (projConvMeas σ θ ν)) := by
          refine integral_mono hd_int ((hi1.const_mul 2).add (hi2.const_mul 2)) fun z ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]; exact sq_sub_le_two_mul_sq_add z.1 z.2
      _ = _ := by
          have hm_sq : AEStronglyMeasurable (fun w : ℝ ↦ w ^ 2) (projConvMeas σ θ ρ) :=
            (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable
          have hm_sq2 : AEStronglyMeasurable (fun w : ℝ ↦ w ^ 2) (projConvMeas σ θ ν) :=
            (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
            integral_const_mul, hopt.1.integral_comp_fst hm_sq, hopt.1.integral_comp_snd hm_sq2]
  linarith [integral_projMeasure_sq_le θ (gaussianConv σ ρ),
    integral_projMeasure_sq_le θ (gaussianConv σ ν)]

/-- The map `(x, θ) ↦ lDerivProjWassersteinSq σ θ μ ν x` is jointly strongly
measurable. -/
theorem stronglyMeasurable_lDerivProjWassersteinSq_prod {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k) :
    StronglyMeasurable fun p :
      EuclideanSpace ℝ (Fin k) × Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      lDerivProjWassersteinSq σ p.2 μ ν p.1 := by
  have hm_proj :
      Measurable fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦ projMap p.2.1 p.1 := by
    simp only [projMap_def]; exact (continuous_inner.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable
  have hm_T : Measurable fun q : (EuclideanSpace ℝ (Fin k) × UnitSphere k) × ℝ ↦
      quantileTransportMap σ q.1.2 μ ν (projMap q.1.2.1 q.1.1 + q.2) := by
    simp_rw [quantileTransportMap_def, quantileTransportMap1D_def]
    exact (measurable_quantile_projConvMeas σ ν).comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_cdf_projConvMeas σ μ).comp ((measurable_snd.comp measurable_fst).prodMk
        ((hm_proj.comp measurable_fst).add measurable_snd))))
  rw [show (fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      lDerivProjWassersteinSq σ p.2 μ ν p.1) =
      fun p ↦ (projMap p.2.1 p.1 - ∫ y, quantileTransportMap σ p.2 μ ν
        (projMap p.2.1 p.1 + y) ∂gauss1D σ) • p.2.1 from
      funext fun p ↦ lDerivProjWassersteinSq_eq_integral hσ p.2 μ ν p.1]
  exact (hm_proj.stronglyMeasurable.sub hm_T.stronglyMeasurable.integral_prod_right').smul
    (continuous_subtype_val.comp continuous_snd).stronglyMeasurable

/-- For fixed `x`, the map `θ ↦ lDerivProjWassersteinSq σ θ μ ν x` is strongly
measurable. -/
theorem stronglyMeasurable_lDerivProjWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      lDerivProjWassersteinSq σ θ μ ν x :=
  (stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν).comp_measurable
    (Measurable.prodMk (measurable_const (a := x)) measurable_id)

/-- The squared norm of `(x, θ) ↦ lDerivProjWassersteinSq σ θ μ ν x` is integrable on the
product space `toMeasure μ × sphereMeasure k`. -/
theorem integrable_lDerivProjWassersteinSq_norm_sq_prod {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (μ ν : P2 k)
    (hcont : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      Continuous (cdf ((projMeasure θ.1 (gaussianConv σ μ) :
        ProbabilityMeasure ℝ) : Measure ℝ))) :
    Integrable (fun p :
      EuclideanSpace ℝ (Fin k) × Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      ‖lDerivProjWassersteinSq σ p.2 μ ν p.1‖ ^ 2) ((toMeasure μ).prod (sphereMeasure k)) := by
  have hF_sm := stronglyMeasurable_lDerivProjWassersteinSq_prod hσ μ ν; rw [integrable_prod_iff'
    (f := fun p : EuclideanSpace ℝ (Fin k) × UnitSphere k ↦
      ‖lDerivProjWassersteinSq σ p.2 μ ν p.1‖ ^ 2) (hF_sm.aestronglyMeasurable.norm.pow 2)]
  refine ⟨.of_forall fun θ ↦ ?_, ?_⟩
  · simpa [Real.rpow_two] using (memLp_lDerivProjWassersteinSq_toMeasure hσ θ μ ν
      (hcont θ)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  · refine (integrable_const (2 * (∫ x, ‖x‖ ^ 2 ∂toMeasure μ +
        ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)))).mono'
      (((hF_sm.norm.pow 2).norm).integral_prod_left' (μ := toMeasure μ)).aestronglyMeasurable
      (.of_forall fun θ ↦ ?_)
    dsimp only [Pi.pow_apply]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact integral_norm_sq_lDerivProjWassersteinSq_le hσ θ μ ν (hcont θ)

/-! ### Section 1: One-Dimensional Quantile Stability under $W_2$ Convergence -/

private lemma abs_integral_sub_le_lipschitz_mul_dist
    (μ₁ μ₂ : TauCeti.WassersteinSpace 2 ℝ) {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    |∫ x, φ x ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) -
      ∫ y, φ y ∂((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)| ≤ (K : ℝ) * dist μ₁ μ₂ := by
  let m₁ : Measure ℝ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₂ : Measure ℝ := ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hint (μ : TauCeti.WassersteinSpace 2 ℝ) :
      Integrable φ ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine ((integrable_const |φ 0|).add
      (((memLp_id_of_hasFiniteMoment μ.hasFiniteMoment).integrable one_le_two).abs.const_mul
        K)).mono' hφ.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hd := hφ.dist_le_mul x 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    rw [Real.norm_eq_abs, Pi.add_apply]; linarith [abs_add_le (φ x - φ 0) (φ 0),
      (by simpa using abs_add_le (φ x - φ 0) (φ 0) : |φ x| ≤ |φ x - φ 0| + |φ 0|)]
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow m₁ m₂ 2
  have hπ' : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) π m₁ m₂ := by
    simpa using hπ
  have _ : IsProbabilityMeasure π := hπ'.1.isProbabilityMeasure
  have h1 := memLp_of_map_eq π measurable_fst (by rw [← Measure.fst, hπ'.1.fst_eq])
    (memLp_id_of_hasFiniteMoment μ₁.hasFiniteMoment)
  have h2 := memLp_of_map_eq π measurable_snd (by rw [← Measure.snd, hπ'.1.snd_eq])
    (memLp_id_of_hasFiniteMoment μ₂.hasFiniteMoment)
  have hmem_diff : MemLp (fun z : ℝ × ℝ ↦ |z.1 - z.2|) 2 π := (h1.sub h2).norm
  have h_sq_le : (∫ z, |z.1 - z.2| ∂π) ^ 2 ≤ dist μ₁ μ₂ ^ 2 := by
    refine (sq_integral_le_integral_sq_of_memLp π hmem_diff).trans_eq ?_
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hπ']
    exact integral_congr_ae (.of_forall fun z ↦ by simp)
  have h_l1_le : ∫ z, |z.1 - z.2| ∂π ≤ dist μ₁ μ₂ := by
    nlinarith [integral_nonneg (μ := π) fun z ↦ abs_nonneg (z.1 - z.2),
      (dist_nonneg : 0 ≤ dist μ₁ μ₂)]
  rw [← hπ'.1.integral_comp_fst hφ.continuous.aestronglyMeasurable,
    ← hπ'.1.integral_comp_snd hφ.continuous.aestronglyMeasurable,
    ← integral_sub (hπ'.1.integrable_comp_fst (hint μ₁)) (hπ'.1.integrable_comp_snd (hint μ₂))]
  calc |∫ z, (φ z.1 - φ z.2) ∂π| ≤ ∫ z, |φ z.1 - φ z.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, (K : ℝ) * |z.1 - z.2| ∂π := integral_mono ((hπ'.1.integrable_comp_fst (hint μ₁)).sub
          (hπ'.1.integrable_comp_snd (hint μ₂))).abs
          ((hmem_diff.integrable one_le_two).const_mul (K : ℝ))
          fun z ↦ by simpa [Real.dist_eq] using hφ.dist_le_mul z.1 z.2
    _ = (K : ℝ) * ∫ z, |z.1 - z.2| ∂π := integral_const_mul _ _
    _ ≤ (K : ℝ) * dist μ₁ μ₂ := mul_le_mul_of_nonneg_left h_l1_le K.coe_nonneg

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 (x y : ℝ) : min c x - min c y ≤ |x - y| := by
    have hxy := le_abs_self (x - y); have hnn := abs_nonneg (x - y)
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  rw [abs_le]; exact ⟨by have := h1 b a; rw [abs_sub_comm] at this; linarith, h1 a b⟩

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h1 (x y : ℝ) : max c x - max c y ≤ |x - y| := by
    have hxy := le_abs_self (x - y); have hnn := abs_nonneg (x - y)
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith
  rw [abs_le]; exact ⟨by have := h1 b a; rw [abs_sub_comm] at this; linarith, h1 a b⟩

private lemma cdf_le_cdf_add_of_dist (μ₁ μ₂ : TauCeti.WassersteinSpace 2 ℝ) (x : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    cdf ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) x ≤
      cdf ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ) (x + δ) + δ⁻¹ * dist μ₁ μ₂ := by
  let m₁ : Measure ℝ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₂ : Measure ℝ := ((μ₂ : ProbabilityMeasure ℝ) : Measure ℝ)
  let φ : ℝ → ℝ := fun z ↦ max 0 (min 1 ((x + δ - z) / δ))
  have hφ_lip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_; simp only [Real.dist_eq, φ]
    have hlin : |((x + δ - z₁) / δ) - ((x + δ - z₂) / δ)| ≤ δ⁻¹ * |z₁ - z₂| := by
      have heq : (x + δ - z₁) / δ - (x + δ - z₂) / δ = δ⁻¹ * (z₂ - z₁) := by
        field_simp [hδ.ne']; ring
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hδ.le), abs_sub_comm]
    exact (abs_max_sub_max_le 0 _ _).trans ((abs_min_sub_min_le 1 _ _).trans hlin)
  have hφ_int (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable φ m :=
    Integrable.of_bound hφ_lip.continuous.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
  have h_low : cdf m₁ x ≤ ∫ z, φ z ∂m₁ := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      (hφ_int m₁) fun z ↦ ?_
    by_cases hz : z ≤ x
    · rw [indicator_of_mem hz, Pi.one_apply]
      have h1 : 1 ≤ (x + δ - z) / δ := (le_div_iff₀ hδ).mpr (by linarith)
      dsimp only [φ]; rw [min_eq_left h1, max_eq_right zero_le_one]
    · rw [indicator_of_notMem hz]; exact le_max_left _ _
  have h_high : ∫ z, φ z ∂m₂ ≤ cdf m₂ (x + δ) := by
    rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic]; refine integral_mono (hφ_int m₂)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) fun z ↦ ?_
    by_cases hz : z ≤ x + δ
    · rw [indicator_of_mem hz, Pi.one_apply]; exact max_le zero_le_one (min_le_left _ _)
    · rw [indicator_of_notMem hz]
      have hle0 : (x + δ - z) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      dsimp only [φ]; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have h_sub : ∫ x, φ x ∂m₁ - ∫ x, φ x ∂m₂ ≤ δ⁻¹ * dist μ₁ μ₂ :=
    (le_abs_self _).trans (abs_integral_sub_le_lipschitz_mul_dist μ₁ μ₂ hφ_lip)
  simp only [m₁, m₂] at h_low h_high h_sub; linarith

private lemma tendsto_cdf_of_tendsto_wassersteinSpace_and_point
    {μs : ℕ → TauCeti.WassersteinSpace 2 ℝ} {μ : TauCeti.WassersteinSpace 2 ℝ}
    (hμs : Tendsto μs atTop (𝓝 μ)) {zs : ℕ → ℝ} {z₀ : ℝ} (hzs : Tendsto zs atTop (𝓝 z₀))
    (hcont : ContinuousAt (cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) z₀) :
    Tendsto (fun n ↦ cdf ((μs n : ProbabilityMeasure ℝ) : Measure ℝ) (zs n))
      atTop (𝓝 (cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ) z₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ : ℝ := δ₀ / 3; have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ < δ₀ := by dsimp only [δ]; linarith
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_iff_dist_tendsto_zero.mp hμs)
      (δ * (ε / 2)) (mul_pos hδ (half_pos hε)), Metric.tendsto_nhds.mp hzs δ hδ] with n hn_pm hn_z
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn_pm; rw [Real.dist_eq, abs_lt] at hn_z
  have hδ_inv : δ⁻¹ * dist (μs n) μ < ε / 2 := (inv_mul_lt_iff₀ hδ).mpr hn_pm
  have h1 := (cdf_le_cdf_add_of_dist (μs n) μ (zs n) hδ).trans
    (add_le_add_left ((cdf _).mono (by linarith : zs n + δ ≤ z₀ + 2 * δ)) _)
  have h2 := (cdf_le_cdf_add_of_dist μ (μs n) (z₀ - 2 * δ) hδ).trans
    (add_le_add_left ((cdf _).mono (by linarith : z₀ - 2 * δ + δ ≤ zs n)) _)
  rw [dist_comm] at h2; have hu := hball (x := z₀ + 2 * δ)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; exact h2δ)
  have hl := hball (x := z₀ - 2 * δ)
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; exact h2δ)
  rw [Real.dist_eq] at hu hl; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_abs_self _).trans_lt hu, (neg_le_abs _).trans_lt hl]

private lemma tendsto_quantile_of_tendsto_wassersteinSpace
    {μs : ℕ → TauCeti.WassersteinSpace 2 ℝ} {μ : TauCeti.WassersteinSpace 2 ℝ}
    (hμs : Tendsto μs atTop (𝓝 μ))
    (hcont : Continuous (cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ)))
    (hmono : StrictMono (cdf ((μ : ProbabilityMeasure ℝ) : Measure ℝ)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun n ↦ ((μs n : ProbabilityMeasure ℝ) : Measure ℝ).quantile t)
      atTop (𝓝 (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile t)) := by
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ); set q : ℝ := m.quantile t
  have hcdf_q : cdf m q = t := Measure.cdf_quantile m hcont ht0 ht1
  rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards
    [(tendsto_cdf_of_tendsto_wassersteinSpace_and_point hμs tendsto_const_nhds
      (z₀ := q - ε / 2) hcont.continuousAt).eventually
      (eventually_lt_nhds (show cdf m (q - ε / 2) < t by
        rw [← hcdf_q]; exact hmono (by linarith))),
     (tendsto_cdf_of_tendsto_wassersteinSpace_and_point hμs tendsto_const_nhds
      (z₀ := q + ε / 2) hcont.continuousAt).eventually
      (eventually_gt_nhds (show t < cdf m (q + ε / 2) by
        rw [← hcdf_q]; exact hmono (by linarith)))] with n hnL hnR
  have hq_gt := (Measure.lt_quantile_iff _ ht0 ht1).mpr hnL
  have hq_le := (Measure.quantile_le_iff _ ht0 ht1).mpr hnR.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma dist_projMeasure_gaussianConv_le {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : UnitSphere k) (μ₁ μ₂ : P2 k) :
    dist (projW2 θ (gaussianConv σ μ₁)) (projW2 θ (gaussianConv σ μ₂)) ≤ dist μ₁ μ₂ := by
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def]
  refine ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₁ μ₂) ?_
  rw [toMeasure_projMeasure_gaussianConv_of_nonneg hσ θ μ₁,
    toMeasure_projMeasure_gaussianConv_of_nonneg hσ θ μ₂]
  refine (TauCeti.wassersteinEDist_conv_right_le measurable_edist _ _ _).trans ?_
  rw [toMeasure_projMeasure, toMeasure_projMeasure]
  simpa using TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    (measurable_projMap _) (lipschitzWith_projMap (by simp : ‖θ.1‖ ≤ 1))
    (toMeasure μ₁) (toMeasure μ₂)

/-- Pushing forward `P × N(0, σ²)` under `(ω, y) ↦ projMap θ.1 (X_m ω) + y` yields the
projected Gaussian-convolved law of `X`. -/
theorem map_prod_projMap_add_X_eq {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (X_m : Ω → EuclideanSpace ℝ (Fin k)) (hXm_meas : Measurable X_m) (hXm_ae : X =ᵐ[P] X_m) :
    (P.prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))).map
        (fun p : Ω × ℝ ↦ projMap θ.1 (X_m p.1) + p.2) =
      ((projMeasure θ.1 (gaussianConv σ (lawToWassersteinSpace X)) :
        ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hPX : P.map X_m = toMeasure (lawToWassersteinSpace X) := by
    rw [Measure.map_congr hXm_ae.symm, toMeasure_def, coe_lawToWassersteinSpace]
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) :=
    ((measurable_projMap _).comp measurable_fst).add measurable_snd
  have hcomp : (fun p : Ω × ℝ ↦ projMap θ.1 (X_m p.1) + p.2) =
      (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ projMap θ.1 p.1 + p.2) ∘ Prod.map X_m id := rfl
  rw [hcomp, ← Measure.map_map hm (hXm_meas.prodMap (measurable_id : Measurable (id : ℝ → ℝ))),
    ← Measure.map_prod_map (μa := P) (μc := gauss1D σ)
      hXm_meas (measurable_id : Measurable (id : ℝ → ℝ)),
    Measure.map_id, hPX]
  exact map_prod_projMap_add_eq hσ θ _

private lemma integral_le_add_of_le_on_compl {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} (hf : Integrable f m)
    (hf1 : ∀ x, f x ≤ 1) {s : Set α} (hs : MeasurableSet s)
    {c : ℝ} (hc : 0 ≤ c) (hfc : ∀ x ∈ sᶜ, f x ≤ c) : ∫ x, f x ∂m ≤ c + m.real s := by
  rw [← integral_add_compl hs hf]; have hm1 : m.real sᶜ ≤ 1 := by
    rw [← probReal_univ (μ := m)]; exact measureReal_mono (subset_univ _)
  have h1 : ∫ x in sᶜ, f x ∂m ≤ c := (setIntegral_mono_on hf.integrableOn
    (integrableOn_const (hs := measure_ne_top m _)) hs.compl hfc).trans
    (by rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left hc hm1)
  have h2 : ∫ x in s, f x ∂m ≤ m.real s := (setIntegral_mono_on hf.integrableOn
    (integrableOn_const (hs := measure_ne_top m _)) hs fun x _ ↦ hf1 x).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_one])
  linarith

private lemma setIntegral_sq_le_of_map_eq {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {ν : Measure ℝ}
    {Z : α → ℝ} (hZ : Measurable Z) (hmap : m.map Z = ν)
    (hν_sq : Integrable (fun w : ℝ ↦ w ^ 2) ν)
    {s : Set α} (hs : MeasurableSet s) {R : ℝ} (hR : 0 < R) :
    ∫ q in s, Z q ^ 2 ∂m ≤
      R ^ 2 * m.real s + ∫ w, ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν := by
  let tail : ℝ → ℝ := ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2)
  have hm_tail : Measurable tail := (measurable_id.pow_const 2).indicator
    (measurableSet_lt measurable_const continuous_abs.measurable)
  have hZ_sq := integrable_sq_of_map_eq m hZ hmap hν_sq
  have h_tail_int : Integrable (fun q ↦ tail (Z q)) m :=
    hZ_sq.mono' (hm_tail.comp hZ).aestronglyMeasurable (.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      exact indicator_le_self' (s := {w : ℝ | R < |w|}) (fun _ _ ↦ sq_nonneg _) _)
  have hi1 := ((integrable_const (μ := m) (1 : ℝ)).indicator hs).const_mul (R ^ 2)
  rw [← integral_indicator hs]
  calc ∫ q, s.indicator (fun q ↦ Z q ^ 2) q ∂m
      ≤ ∫ q, (R ^ 2 * s.indicator (fun _ ↦ (1 : ℝ)) q + tail (Z q)) ∂m := by
          refine integral_mono (hZ_sq.indicator hs) (hi1.add h_tail_int) fun q ↦ ?_
          by_cases hRq : R < |Z q|
          · have htail_eq : tail (Z q) = Z q ^ 2 := indicator_of_mem hRq _
            have h1 : s.indicator (fun q ↦ Z q ^ 2) q ≤ Z q ^ 2 :=
              indicator_le_self' (fun _ _ ↦ sq_nonneg (Z q)) q
            linarith [mul_nonneg (sq_nonneg R) (indicator_nonneg (fun _ _ ↦ zero_le_one) q :
              0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) q)]
          · push Not at hRq; have hsq : Z q ^ 2 ≤ R ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hR]; exact hRq)
            have hnn_t : 0 ≤ tail (Z q) := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            by_cases hqs : q ∈ s
            · simp [hqs]; linarith
            · simp [hqs, hnn_t]
    _ = R ^ 2 * m.real s + ∫ w, tail w ∂ν := by
          rw [integral_add hi1 h_tail_int, integral_const_mul,
            show (fun _ : α ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hs, ← hmap,
            integral_map hZ.aemeasurable hm_tail.aestronglyMeasurable]

private lemma measureReal_ge_le_div_integral {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} (hf : Integrable f m)
    (hf0 : ∀ᵐ x ∂m, 0 ≤ f x) {c : ℝ} (hc : 0 < c) {s : Set α} (hs : MeasurableSet s)
    (hcs : ∀ᵐ x ∂m, x ∈ s → c ≤ f x) : m.real s ≤ (∫ x, f x ∂m) / c := by
  rw [le_div_iff₀' hc, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top m _))
    hf.integrableOn ((ae_restrict_iff' hs).mpr hcs)).trans (setIntegral_le_integral hf hf0)

/-- Under a coupling `Γ` with first marginal `P × N(0, σ²)`, the image of `U_0` under
`quantileTransportMap σ θ μ ν` has law `projMeasure θ.1 (gaussianConv σ ν)`. -/
theorem coupling_law_TU0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ν : P2 k)
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf ((projMeasure θ.1 (gaussianConv σ (lawToWassersteinSpace X)) :
      ProbabilityMeasure ℝ) : Measure ℝ)))
    (X_m : Ω → EuclideanSpace ℝ (Fin k)) (hXm_meas : Measurable X_m) (hXm_ae : X =ᵐ[P] X_m)
    {Γ : Measure ((Ω × ℝ) × ℝ × ℝ)}
    (hΓ_fst : Γ.map Prod.fst = P.prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))) :
    Γ.map (fun q : (Ω × ℝ) × ℝ × ℝ ↦ quantileTransportMap σ θ (lawToWassersteinSpace X) ν
        (projMap θ.1 (X_m q.1.1) + q.1.2)) =
      ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let μ := lawToWassersteinSpace X
  let U0 : Ω × ℝ → ℝ := fun p ↦ projMap θ.1 (X_m p.1) + p.2
  have hU0_meas : Measurable U0 :=
    ((measurable_projMap _).comp hXm_meas |>.comp measurable_fst).add measurable_snd
  have h1 : Γ.map ((quantileTransportMap σ θ μ ν ∘ U0) ∘ Prod.fst) =
      (Γ.map Prod.fst).map (quantileTransportMap σ θ μ ν ∘ U0) :=
    (Measure.map_map ((measurable_quantileTransportMap σ θ μ ν).comp hU0_meas)
      measurable_fst).symm
  have h2 : (P.prod (gauss1D σ)).map (quantileTransportMap σ θ μ ν ∘ U0) =
      ((P.prod (gauss1D σ)).map U0).map (quantileTransportMap σ θ μ ν) :=
    (Measure.map_map (measurable_quantileTransportMap σ θ μ ν) hU0_meas).symm
  change Γ.map ((quantileTransportMap σ θ μ ν ∘ U0) ∘ Prod.fst) = _
  rw [h1, hΓ_fst, h2, map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae]
  exact map_quantileTransportMap_eq θ μ ν hFμ

/-- Under a coupling `Γ` whose second marginal is the quantile coupling of projected laws,
the last coordinate has law `projMeasure θ.1 (gaussianConv σ ν)`. -/
theorem coupling_law_y {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {σ : ℝ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ' ν : P2 k)
    {Γ : Measure ((Ω × ℝ) × ℝ × ℝ)}
    (hΓ_snd : Γ.snd =
      ((projMeasure θ.1 (gaussianConv σ μ') : ProbabilityMeasure ℝ) : Measure ℝ).quantileCoupling
        ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ)) :
    Γ.map (fun q : (Ω × ℝ) × ℝ × ℝ ↦ q.2.2) =
      ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have h1 := Measure.map_map measurable_snd measurable_snd (μ := Γ)
  change Γ.map (Prod.snd ∘ Prod.snd) = _; rw [← h1]; change Γ.snd.map Prod.snd = _
  rw [hΓ_snd]; exact (Measure.isCoupling_quantileCoupling _ _).snd_eq

/-- Any two real-valued random variables with law `projMeasure θ.1 (gaussianConv σ ν)`
have square-integrable difference bounded in $L^2$ by `4 ∫ ‖w‖² d(gaussianConv σ ν)`. -/
theorem integral_sq_sub_le_four_mul {α : Type*} [MeasurableSpace α]
    (m : Measure α) {k : ℕ} {σ : ℝ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ν : P2 k)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_law : m.map f = ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ))
    (hg_law : m.map g =
      ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ)) :
    Integrable (fun a ↦ |f a - g a| ^ 2) m ∧
      ∫ a, |f a - g a| ^ 2 ∂m ≤ 4 * ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ν) := by
  have hν_sq := (memLp_id_projMeasure θ (gaussianConv σ ν)).integrable_sq
  have hif := integrable_sq_of_map_eq m hf hf_law hν_sq
  have hig := integrable_sq_of_map_eq m hg hg_law hν_sq
  have hdiff : Integrable (fun a ↦ |f a - g a| ^ 2) m := ((hif.add hig).const_mul 2).mono'
      (by fun_prop : Measurable fun a ↦ |f a - g a| ^ 2).aestronglyMeasurable
      (.of_forall fun a ↦ by
        simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), sq_abs]
        linarith [sq_sub_le_two_mul_sq_add (f a) (g a)])
  refine ⟨hdiff, ?_⟩
  calc ∫ a, |f a - g a| ^ 2 ∂m
      ≤ ∫ a, (2 * f a ^ 2 + 2 * g a ^ 2) ∂m := by
          refine integral_mono hdiff ((hif.const_mul 2).add (hig.const_mul 2)) fun a ↦ ?_
          rw [sq_abs]; exact sq_sub_le_two_mul_sq_add _ _
    _ = 2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ν + 2 * ∫ w, w ^ 2 ∂projConvMeas σ θ ν := by
          rw [integral_add (hif.const_mul 2) (hig.const_mul 2), integral_const_mul,
            integral_const_mul, integral_sq_of_map_eq m hf hf_law,
            integral_sq_of_map_eq m hg hg_law]
    _ ≤ 4 * ∫ w, ‖w‖ ^ 2 ∂toMeasure (gaussianConv σ ν) := by
          linarith [integral_projMeasure_sq_le θ (gaussianConv σ ν)]

/-- Composing a function in $L^2(\mathrm{law}(X))$ with `X` yields an element of
$L^2(P)$. -/
theorem memLp_comp_lawToWassersteinSpace {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin k) → E}
    (hf : MemLp f 2 (toMeasure (lawToWassersteinSpace X))) :
    MemLp (fun ω ↦ f (X ω)) 2 P := by
  let X_m := (Lp.aestronglyMeasurable X).mk X
  have hPX : P.map X_m = toMeasure (lawToWassersteinSpace X) := map_ae_mk_eq P X
  rw [← hPX] at hf; refine ((memLp_map_measure_iff hf.aestronglyMeasurable
    (Lp.aestronglyMeasurable X).measurable_mk.aemeasurable).1 hf).ae_eq ?_
  filter_upwards [(Lp.aestronglyMeasurable X).ae_eq_mk] with ω hω; exact (congrArg f hω).symm

/-- Optimal coupling $L^2$-stability (`[Gangbo-Tudorascu, Lemma 2.5]`): along a sequence
`ξ n → 0` in $L^2(P)$, the $L^2$-discrepancy between `T(projMap θ.1 (X_m ω) + y)` and the
coupled target coordinate vanishes. -/
theorem tendsto_integral_sq_sub_quantileTransportMap_coupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (ν : P2 k)
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P)
    (hFμ : Continuous (cdf ((projMeasure θ.1 (gaussianConv σ (lawToWassersteinSpace X)) :
        ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      StrictMono (cdf ((projMeasure θ.1 (gaussianConv σ (lawToWassersteinSpace X)) :
        ProbabilityMeasure ℝ) : Measure ℝ)))
    (hFν : Continuous (cdf ((projMeasure θ.1 (gaussianConv σ ν) :
        ProbabilityMeasure ℝ) : Measure ℝ)) ∧
      StrictMono (cdf ((projMeasure θ.1 (gaussianConv σ ν) :
        ProbabilityMeasure ℝ) : Measure ℝ)))
    (X_m : Ω → EuclideanSpace ℝ (Fin k)) (hXm_meas : Measurable X_m) (hXm_ae : X =ᵐ[P] X_m)
    (ξ : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 P) (hξ : Tendsto ξ atTop (𝓝 0))
    (Γ : ℕ → Measure ((Ω × ℝ) × ℝ × ℝ)) (hΓ_prob : ∀ n, IsProbabilityMeasure (Γ n))
    (hΓ_fst : ∀ n, (Γ n).map Prod.fst = P.prod (gaussianReal 0 (Real.toNNReal (σ ^ 2))))
    (hΓ_u : ∀ n, ∀ᵐ q ∂(Γ n), q.2.1 = projMap θ.1 ((X + ξ n) q.1.1) + q.1.2)
    (hΓ_snd : ∀ n, (Γ n).snd =
      ((projMeasure θ.1 (gaussianConv σ (lawToWassersteinSpace (X + ξ n))) :
        ProbabilityMeasure ℝ) : Measure ℝ).quantileCoupling
        ((projMeasure θ.1 (gaussianConv σ ν) : ProbabilityMeasure ℝ) : Measure ℝ)) :
    Tendsto (fun n ↦ ∫ q, |quantileTransportMap σ θ (lawToWassersteinSpace X) ν
          (projMap θ.1 (X_m q.1.1) + q.1.2) - q.2.2| ^ 2 ∂(Γ n)) atTop (𝓝 0) := by
  let Q := (Ω × ℝ) × ℝ × ℝ; let μ : P2 k := lawToWassersteinSpace X
  let μ1D := projConvMeas σ θ μ; let ν1D := projConvMeas σ θ ν
  let μn1D (n : ℕ) := projConvMeas σ θ (lawToWassersteinSpace (X + ξ n))
  let T : ℝ → ℝ := quantileTransportMap σ θ μ ν
  let U0 : Ω × ℝ → ℝ := fun p ↦ projMap θ.1 (X_m p.1) + p.2; have hU0_meas : Measurable U0 :=
    ((measurable_projMap _).comp hXm_meas |>.comp measurable_fst).add measurable_snd
  have hT_cont : Continuous T := by
    change Continuous fun z ↦ quantileTransportMap σ θ μ ν z
    simp_rw [quantileTransportMap_def, quantileTransportMap1D_def]
    exact (Measure.continuousOn_quantile ν1D (hFν.2.strictMonoOn _)).comp_continuous hFμ.1 fun z ↦
      ⟨(cdf_nonneg _ _).trans_lt (hFμ.2 (sub_one_lt z)),
       (hFμ.2 (lt_add_one z)).trans_le (cdf_le_one _ _)⟩
  have hT_meas : Measurable T := hT_cont.measurable
  have hU0_law : (P.prod (gauss1D σ)).map U0 = μ1D :=
    map_prod_projMap_add_X_eq hσ θ P X X_m hXm_meas hXm_ae
  have hbnd_min (n : ℕ) (f : Q → ℝ) (hf : Measurable f) :
      Integrable (fun q ↦ min (1 : ℝ) |f q|) (Γ n) := by
    have _ := hΓ_prob n; exact Integrable.of_bound
      (measurable_const.min (continuous_abs.measurable.comp hf)).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
  have hμn_tendsto : Tendsto (fun n ↦ projW2 θ (gaussianConv σ (lawToWassersteinSpace (X + ξ n))))
        atTop (𝓝 (projW2 θ (gaussianConv σ μ))) := by
    rw [tendsto_iff_dist_tendsto_zero]; refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hξ)
    calc dist (projW2 θ (gaussianConv σ (lawToWassersteinSpace (X + ξ n))))
          (projW2 θ (gaussianConv σ μ))
        ≤ dist (lawToWassersteinSpace (X + ξ n))
            (lawToWassersteinSpace X) := dist_projMeasure_gaussianConv_le hσ θ _ _
      _ ≤ ‖(X + ξ n) - X‖ := dist_lawToWassersteinSpace_le _ _
      _ = ‖ξ n‖ := by simp
  have h_step1 : Tendsto (fun n ↦ ∫ q, min (1 : ℝ) |T q.2.1 - q.2.2| ∂(Γ n)) atTop (𝓝 0) := by
    have heq (n : ℕ) : ∫ q, min (1 : ℝ) |T q.2.1 - q.2.2| ∂(Γ n) =
        ∫ t in Ioo (0 : ℝ) 1, min (1 : ℝ) |T ((μn1D n).quantile t) - ν1D.quantile t| := by
      have _ := hΓ_prob n; rw [← integral_map measurable_snd.aemeasurable
          (by fun_prop : Measurable fun z : ℝ × ℝ ↦ min (1 : ℝ) |T z.1 - z.2|).aestronglyMeasurable,
        ← Measure.snd, hΓ_snd n, Measure.quantileCoupling_def,
        integral_map (by fun_prop : Measurable fun t : ℝ ↦
          ((μn1D n).quantile t, ν1D.quantile t)).aemeasurable
          (by fun_prop : Measurable fun z : ℝ × ℝ ↦ min (1 : ℝ) |T z.1 - z.2|).aestronglyMeasurable]
    simp_rw [heq]; conv_rhs => rw [← (by simp : ∫ _ : ℝ in Ioo (0 : ℝ) 1, (0 : ℝ) = 0)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (by fun_prop : Measurable fun t : ℝ ↦
        min (1 : ℝ) |T ((μn1D n).quantile t) - ν1D.quantile t|).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (fun _ ↦ .of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hT_qt : Tendsto (fun n ↦ T ((μn1D n).quantile t)) atTop (𝓝 (T (μ1D.quantile t))) :=
      (hT_cont.tendsto (μ1D.quantile t)).comp
        (tendsto_quantile_of_tendsto_wassersteinSpace hμn_tendsto hFμ.1 hFμ.2 ht.1 ht.2)
    have h_inv : T (μ1D.quantile t) = ν1D.quantile t := by
      change quantileTransportMap σ θ μ ν (μ1D.quantile t) = ν1D.quantile t
      rw [quantileTransportMap_def, quantileTransportMap1D_def,
        Measure.cdf_quantile μ1D hFμ.1 ht.1 ht.2]
    rw [h_inv] at hT_qt
    have hmin_cont : Continuous fun x : ℝ ↦ min (1 : ℝ) |x - ν1D.quantile t| :=
      continuous_const.min (continuous_abs.comp (continuous_id.sub continuous_const))
    have hmin_lim := (hmin_cont.tendsto (ν1D.quantile t)).comp hT_qt
    have h0 : min (1 : ℝ) |ν1D.quantile t - ν1D.quantile t| = 0 := by simp
    rw [h0] at hmin_lim; exact hmin_lim
  have h_step2 : Tendsto (fun n ↦ ∫ q, min (1 : ℝ) |T (U0 q.1) - T q.2.1| ∂(Γ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h_union : (⋃ N : ℕ, Icc (-(N : ℝ)) (N : ℝ)) = Set.univ := by
      ext z; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      exact ⟨⌈|z|⌉₊, by linarith [neg_abs_le z, (Nat.le_ceil |z| : (|z| : ℝ) ≤ (⌈|z|⌉₊ : ℝ))],
        (le_abs_self z).trans (Nat.le_ceil |z|)⟩
    have h_compl_tendsto :
        Tendsto (fun N : ℕ ↦ μ1D.real (Icc (-(N : ℝ)) (N : ℝ))ᶜ) atTop (𝓝 0) := by
      simp_rw [probReal_compl_eq_one_sub measurableSet_Icc]; have ht_meas :
          Tendsto (fun N : ℕ ↦ μ1D (Icc (-(N : ℝ)) (N : ℝ))) atTop (𝓝 (μ1D Set.univ)) := by
        rw [← h_union]; exact tendsto_measure_iUnion_atTop fun a b hab ↦
          Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hab)) (Nat.cast_le.mpr hab)
      have hreal : Tendsto (fun N : ℕ ↦ μ1D.real (Icc (-(N : ℝ)) (N : ℝ))) atTop (𝓝 1) := by
        change Tendsto (ENNReal.toReal ∘ fun N : ℕ ↦ μ1D (Icc (-(N : ℝ)) (N : ℝ))) atTop (𝓝 1)
        simpa [Measure.real, measure_univ] using
          (ENNReal.tendsto_toReal (by simp [measure_univ])).comp ht_meas
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hreal; simpa using hsub
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h_compl_tendsto (ε / 4) (by positivity)).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN
    obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hT_cont.continuousOn (s := Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)))) (ε / 4) (by positivity)
    let δ : ℝ := min δ₀ (1 / 2); have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_zero_iff_norm_tendsto_zero.mp hξ)
      (δ * Real.sqrt (ε / 4)) (mul_pos hδ (Real.sqrt_pos.mpr (by positivity)))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn; have _ := hΓ_prob n
    have hm_rhs : Integrable (fun q : Q ↦ ‖ξ n q.1.1‖ ^ 2) (Γ n) := by
      have h2 := (integrable_norm_sq_Lp P (ξ n)).comp_fst (gauss1D σ); rw [← hΓ_fst n] at h2
      exact (integrable_map_measure h2.aestronglyMeasurable measurable_fst.aemeasurable).1 h2
    have h_int_diff_sq : ∫ q, ‖ξ n q.1.1‖ ^ 2 ∂(Γ n) = ‖ξ n‖ ^ 2 := by
      have h1 : (Γ n).map (Prod.fst ∘ Prod.fst) = P := by
        have hmap1 : (Γ n).map (Prod.fst ∘ Prod.fst) = ((Γ n).map Prod.fst).map Prod.fst :=
          (Measure.map_map (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
            (measurable_fst : Measurable (Prod.fst : (Ω × ℝ) × ℝ × ℝ → Ω × ℝ))).symm
        rw [hmap1, hΓ_fst n, ← Measure.fst, Measure.fst_prod]
      have haesm : AEStronglyMeasurable (fun ω ↦ ‖ξ n ω‖ ^ 2)
          ((Γ n).map (Prod.fst ∘ Prod.fst)) := by
        rw [h1]; exact (integrable_norm_sq_Lp P (ξ n)).aestronglyMeasurable
      calc ∫ q, ‖ξ n q.1.1‖ ^ 2 ∂(Γ n)
          = ∫ ω, ‖ξ n ω‖ ^ 2 ∂((Γ n).map (Prod.fst ∘ Prod.fst)) :=
            (integral_map (measurable_fst.comp measurable_fst).aemeasurable haesm).symm
        _ = ∫ ω, ‖ξ n ω‖ ^ 2 ∂P := by rw [h1]
        _ = ‖ξ n‖ ^ 2 := integral_norm_sq_Lp P (ξ n)
    let s1 : Set Q := {q | U0 q.1 ∉ Icc (-(N : ℝ)) (N : ℝ)}
    let s2 : Set Q := {q | δ ≤ |q.2.1 - U0 q.1|}
    have hm1 : MeasurableSet s1 := measurableSet_Icc.compl.preimage (hU0_meas.comp measurable_fst)
    have hm2 : MeasurableSet s2 := measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_fst.comp measurable_snd).sub
        (hU0_meas.comp measurable_fst)))
    have h_markov : (Γ n).real s2 ≤ ε / 4 := by
      have h_u_ae : ∀ᵐ q ∂(Γ n), |q.2.1 - U0 q.1| ≤ ‖ξ n q.1.1‖ := by
        have h1 : ∀ᵐ ω ∂P, (X + ξ n) ω = X_m ω + ξ n ω := by
          filter_upwards [Lp.coeFn_add X (ξ n), hXm_ae] with ω ha hb; rw [ha, Pi.add_apply, hb]
        have h2 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := gauss1D σ)).ae h1
        rw [← hΓ_fst n] at h2
        filter_upwards [hΓ_u n, ae_of_ae_map measurable_fst.aemeasurable h2] with q hq1 hq2
        rw [hq1, hq2]
        simp only [U0, projMap_def, inner_add_left, add_sub_add_right_eq_sub, add_sub_cancel_left]
        simpa [sphere_norm θ] using abs_real_inner_le_norm (ξ n q.1.1) θ.1
      have hm1_le := measureReal_ge_le_div_integral (Γ n) hm_rhs (.of_forall fun _ ↦ sq_nonneg _)
        (sq_pos_of_pos hδ) hm2 (by filter_upwards [h_u_ae] with q hq hq_set
                                   have hle : δ ≤ ‖ξ n q.1.1‖ := hq_set.trans hq
                                   nlinarith [norm_nonneg (ξ n q.1.1)])
      rw [h_int_diff_sq] at hm1_le; have h_sq_lt : ‖ξ n‖ ^ 2 < δ ^ 2 * (ε / 4) := by
        have h1 : ‖ξ n‖ ^ 2 < (δ * Real.sqrt (ε / 4)) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hn)
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact hm1_le.trans ((div_lt_iff₀' (sq_pos_of_pos hδ)).mpr h_sq_lt).le
    have h_tail_U0 : (Γ n).real s1 < ε / 4 := by
      have heq : (Γ n).real s1 = μ1D.real (Icc (-(N : ℝ)) (N : ℝ))ᶜ := by
        rw [← hU0_law, ← hΓ_fst n, Measure.map_map hU0_meas measurable_fst,
          map_measureReal_apply (hU0_meas.comp measurable_fst) measurableSet_Icc.compl]; rfl
      rwa [heq]
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _))]
    have h_split := integral_le_add_of_le_on_compl (Γ n)
      (hbnd_min n _ ((hT_meas.comp (hU0_meas.comp measurable_fst)).sub
        (hT_meas.comp (measurable_fst.comp measurable_snd))))
      (fun _ ↦ min_le_left _ _) (hm1.union hm2) (by positivity : 0 ≤ ε / 4) fun q hq ↦ ?_
    · dsimp only [Pi.sub_apply, Function.comp_apply] at h_split
      have hunion_le := measureReal_union_le (μ := Γ n) s1 s2; linarith
    · dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [mem_compl_iff, mem_union, not_or] at hq
      have hq1 : U0 q.1 ∈ Icc (-(N : ℝ)) (N : ℝ) := by
        have h := hq.1; dsimp only [s1] at h; rw [mem_ofPred_eq, not_not] at h; exact h
      have hq2 : |q.2.1 - U0 q.1| < δ := by
        have h := hq.2; dsimp only [s2] at h; rw [mem_ofPred_eq, not_le] at h; exact h
      have habs := abs_lt.mp hq2; have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
      have hT_lt : |T (U0 q.1) - T q.2.1| < ε / 4 := by
        rw [← Real.dist_eq]; exact huc_δ (U0 q.1)
          (by simp only [mem_Icc] at hq1 ⊢; constructor <;> linarith [hq1.1, hq1.2])
          q.2.1 (by simp only [mem_Icc] at hq1 ⊢; constructor <;> linarith [hq1.1, hq1.2])
          (by rw [Real.dist_eq, abs_sub_comm]; exact hq2.trans_le (min_le_left _ _))
      exact (min_le_right (1 : ℝ) _).trans hT_lt.le
  have h_step3 : Tendsto (fun n ↦ ∫ q, min (1 : ℝ) |T (U0 q.1) - q.2.2| ∂(Γ n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _))
      (fun n ↦ ?_) (by simpa using h_step2.add h_step1)
    have ha := hbnd_min n (fun q ↦ T (U0 q.1) - q.2.2)
      ((hT_meas.comp (hU0_meas.comp measurable_fst)).sub (measurable_snd.comp measurable_snd))
    have hb := hbnd_min n (fun q ↦ T (U0 q.1) - T q.2.1)
      ((hT_meas.comp (hU0_meas.comp measurable_fst)).sub
        (hT_meas.comp (measurable_fst.comp measurable_snd)))
    have hc := hbnd_min n (fun q ↦ T q.2.1 - q.2.2)
      ((hT_meas.comp (measurable_fst.comp measurable_snd)).sub (measurable_snd.comp measurable_snd))
    rw [← integral_add hb hc]; refine integral_mono ha (hb.add hc) fun q ↦ ?_
    have htri := abs_sub_le (T (U0 q.1)) (T q.2.1) q.2.2
    have hnn1 := abs_nonneg (T (U0 q.1) - T q.2.1); have hnn2 := abs_nonneg (T q.2.1 - q.2.2)
    rcases le_total 1 |T (U0 q.1) - T q.2.1| with h1 | h1 <;>
      rcases le_total 1 |T q.2.1 - q.2.2| with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans htri
  rw [Metric.tendsto_nhds]; intro ε hε; let δ : ℝ := min (1 / 2) (Real.sqrt (ε / 3))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hδ_sq : δ ^ 2 ≤ ε / 3 := (sq_le_sq.mpr (by
    rw [abs_of_pos hδ, abs_of_nonneg (Real.sqrt_nonneg _)]; exact min_le_right _ _)).trans_eq
    (Real.sq_sqrt (by positivity))
  have hν_sq_int : Integrable (fun w : ℝ ↦ w ^ 2) ν1D :=
    (memLp_id_projMeasure θ (gaussianConv σ ν)).integrable_sq
  have h_tail_tendsto : Tendsto (fun N : ℕ ↦
      ∫ w, ({w : ℝ | (N : ℝ) + 1 < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν1D) atTop (𝓝 0) := by
    rw [← (by simp : ∫ _ : ℝ, (0 : ℝ) ∂ν1D = 0)]
    refine tendsto_integral_of_dominated_convergence (fun w : ℝ ↦ w ^ 2)
      (fun N ↦ ((measurable_id.pow_const 2).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)).aestronglyMeasurable)
      hν_sq_int (fun N ↦ .of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact indicator_le_self' (s := {w : ℝ | (N : ℝ) + 1 < |w|}) (fun _ _ ↦ sq_nonneg _) _)
      (.of_forall fun w ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop ⌈|w|⌉₊] with N hN
    have hnot : w ∉ {w : ℝ | (N : ℝ) + 1 < |w|} := by
      simp only [mem_ofPred_eq, not_lt]
      have : |w| ≤ (N : ℝ) := (Nat.le_ceil |w|).trans (Nat.cast_le.mpr hN.le); linarith
    exact (indicator_of_notMem hnot _).symm
  obtain ⟨N, hN_tail⟩ := (Metric.tendsto_nhds.mp h_tail_tendsto (ε / 24) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)] at hN_tail
  let R : ℝ := (N : ℝ) + 1; have hR : 0 < R := by positivity
  filter_upwards [Metric.tendsto_nhds.mp h_step3 (δ * (ε / (12 * R ^ 2)))
    (mul_pos hδ (by positivity))] with n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _))] at hn
  have _ := hΓ_prob n; let s_del : Set Q := {q | δ ≤ |T (U0 q.1) - q.2.2|}
  have hm_del : MeasurableSet s_del := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hT_meas.comp (hU0_meas.comp measurable_fst)).sub
      (measurable_snd.comp measurable_snd)))
  have h_markov_q : (Γ n).real s_del < ε / (12 * R ^ 2) := (measureReal_ge_le_div_integral (Γ n)
      (hbnd_min n _ ((hT_meas.comp (hU0_meas.comp measurable_fst)).sub
        (measurable_snd.comp measurable_snd)))
      (.of_forall fun _ ↦ le_min zero_le_one (abs_nonneg _)) hδ hm_del
      (.of_forall fun _ hq ↦ le_min ((min_le_left _ _).trans (by norm_num)) hq)).trans_lt
      ((div_lt_iff₀' hδ).mpr hn)
  have h_law_TU0 : (Γ n).map (fun q : Q ↦ T (U0 q.1)) = ν1D :=
    coupling_law_TU0 hσ θ ν X hFμ.1 X_m hXm_meas hXm_ae (hΓ_fst n)
  have h_law_y : (Γ n).map (fun q : Q ↦ q.2.2) = ν1D := coupling_law_y θ _ ν (hΓ_snd n)
  have hint_TU0_sq : Integrable (fun q : Q ↦ T (U0 q.1) ^ 2) (Γ n) :=
    integrable_sq_of_map_eq (Γ n) ((hT_meas.comp hU0_meas).comp measurable_fst) h_law_TU0 hν_sq_int
  have hint_y_sq : Integrable (fun q : Q ↦ q.2.2 ^ 2) (Γ n) :=
    integrable_sq_of_map_eq (Γ n) (measurable_snd.comp measurable_snd) h_law_y hν_sq_int
  have hint_diff_sq : Integrable (fun q : Q ↦ |T (U0 q.1) - q.2.2| ^ 2) (Γ n) :=
    (integral_sq_sub_le_four_mul (Γ n) θ ν ((hT_meas.comp hU0_meas).comp measurable_fst)
      (measurable_snd.comp measurable_snd) h_law_TU0 h_law_y).1
  have h_compl_le : ∫ q in s_delᶜ, |T (U0 q.1) - q.2.2| ^ 2 ∂(Γ n) ≤ ε / 3 := by
    have hpt : ∀ q ∈ s_delᶜ, |T (U0 q.1) - q.2.2| ^ 2 ≤ ε / 3 := fun q hq ↦ by
      simp only [mem_compl_iff, s_del, mem_ofPred_eq, not_le] at hq
      exact (sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_abs]; exact hq.le)).trans hδ_sq
    refine (setIntegral_mono_on hint_diff_sq.integrableOn
      (integrableOn_const (hs := measure_ne_top (Γ n) _)) hm_del.compl hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity)
      (by rw [← probReal_univ (μ := Γ n)]; exact measureReal_mono (subset_univ _))
  have h1_set := setIntegral_sq_le_of_map_eq (Γ n) ((hT_meas.comp hU0_meas).comp measurable_fst)
    h_law_TU0 hν_sq_int hm_del hR
  have h2_set := setIntegral_sq_le_of_map_eq (Γ n) (measurable_snd.comp measurable_snd)
    h_law_y hν_sq_int hm_del hR
  have h_set_le : ∫ q in s_del, |T (U0 q.1) - q.2.2| ^ 2 ∂(Γ n) ≤ 2 * (R ^ 2 * (Γ n).real s_del +
        ∫ w, ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν1D) +
      2 * (R ^ 2 * (Γ n).real s_del +
        ∫ w, ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν1D) := by
    calc ∫ q in s_del, |T (U0 q.1) - q.2.2| ^ 2 ∂(Γ n)
        ≤ ∫ q in s_del, (2 * T (U0 q.1) ^ 2 + 2 * q.2.2 ^ 2) ∂(Γ n) := by
            refine setIntegral_mono hint_diff_sq.integrableOn
              ((hint_TU0_sq.const_mul 2).add (hint_y_sq.const_mul 2)).integrableOn fun q ↦ ?_
            rw [sq_abs]; exact sq_sub_le_two_mul_sq_add _ _
      _ = 2 * ∫ q in s_del, T (U0 q.1) ^ 2 ∂(Γ n) + 2 * ∫ q in s_del, q.2.2 ^ 2 ∂(Γ n) := by
            rw [integral_add (hint_TU0_sq.const_mul 2).integrableOn
              (hint_y_sq.const_mul 2).integrableOn, integral_const_mul, integral_const_mul]
      _ ≤ _ := by dsimp only [Function.comp_apply] at h1_set h2_set; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    ← integral_add_compl hm_del hint_diff_sq]
  calc ∫ q in s_del, |T (U0 q.1) - q.2.2| ^ 2 ∂(Γ n) +
        ∫ q in s_delᶜ, |T (U0 q.1) - q.2.2| ^ 2 ∂(Γ n)
      ≤ 2 * (R ^ 2 * (Γ n).real s_del + ∫ w, ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν1D) +
        2 * (R ^ 2 * (Γ n).real s_del +
          ∫ w, ({w : ℝ | R < |w|}).indicator (fun w ↦ w ^ 2) w ∂ν1D) + ε / 3 := by gcongr
    _ < 2 * (R ^ 2 * (ε / (12 * R ^ 2)) + ε / 24) +
        2 * (R ^ 2 * (ε / (12 * R ^ 2)) + ε / 24) + ε / 3 := by gcongr
    _ = (5 / 6 : ℝ) * ε := by have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'; field_simp [hR2]; ring
    _ < ε := by linarith


end Papers.arxiv_2209_15028
