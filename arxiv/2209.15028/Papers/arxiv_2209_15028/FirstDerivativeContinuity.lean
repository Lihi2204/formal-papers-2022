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

public import Papers.arxiv_2209_15028.FirstDerivative

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Quantile.Map

/-!
# Joint Continuity and Full $L$-Differentiability of $SW_2^\sigma$

This module establishes the joint continuity of the Lions derivative
$(\mu, x) \mapsto D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ on
$\mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k$ for every $\sigma > 0$, and combines it with
Fréchet $L$-differentiability to conclude `IsLDifferentiable` for
$\mu \mapsto SW_2^\sigma(\mu, \nu)^2$.

## Main declarations

- `Papers.arxiv_2209_15028.continuous_uncurry_lDerivRegSlicedWassersteinSq`: joint continuity of
  $(\mu, x) \mapsto D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ on
  $\mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k$ for $\sigma > 0$.
- `Papers.arxiv_2209_15028.isLDifferentiableAt_regSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.isLDifferentiable_regSlicedWassersteinSq`: complete Lions
  $L$-differentiability of $\mu \mapsto SW_2^\sigma(\mu, \nu)^2$ for $\sigma > 0$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2):
  -  & Definition 1.1: `continuous_uncurry_lDerivRegSlicedWassersteinSq`,
    `isLDifferentiableAt_regSlicedWassersteinSq`, `isLDifferentiable_regSlicedWassersteinSq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2209_15028

universe u

private abbrev UnitSphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1
private abbrev projW2 {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) : TauCeti.WassersteinSpace 2 ℝ :=
  projMeasure θ.1 ρ
private abbrev projConvMeas {k : ℕ} (σ : ℝ) (θ : UnitSphere k) (μ : P2 k) : Measure ℝ :=
  ((projW2 θ (gaussianConv σ μ) : ProbabilityMeasure ℝ) : Measure ℝ)
private abbrev gauss1D (σ : ℝ) : Measure ℝ := gaussianReal 0 (Real.toNNReal (σ ^ 2))

private lemma sphere_norm {k : ℕ} (θ : UnitSphere k) : ‖θ.1‖ = 1 := by simp

private lemma isEmpty_unitSphere_zero : IsEmpty (UnitSphere 0) :=
  ⟨fun θ ↦ by
    have h1 := sphere_norm θ; rw [Subsingleton.elim θ.1 0, norm_zero] at h1; exact zero_ne_one h1⟩

private lemma abs_projMap_le_norm {k : ℕ} (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) :
    |projMap θ.1 x| ≤ ‖x‖ := by
  rw [projMap_def]; simpa [sphere_norm θ] using abs_real_inner_le_norm x θ.1

private lemma projMap_sq_le_norm_sq {k : ℕ} (θ : UnitSphere k) (x : EuclideanSpace ℝ (Fin k)) :
    projMap θ.1 x ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_norm]; exact abs_projMap_le_norm θ x)

private lemma memLp_id_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) : MemLp (fun x : E ↦ x) 2 ν := by
  rw [TauCeti.hasFiniteMoment_def] at hν; obtain ⟨x₀, hx₀⟩ := hν
  have h0 : MemLp (fun x : E ↦ x - x₀) 2 ν :=
    (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
      (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_dist, dist_eq_norm', ofReal_norm])).2 hx₀
  exact (h0.add (memLp_const x₀)).ae_eq (.of_forall fun x ↦ by simp)

private lemma memLp_id_projMeasure {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    MemLp (fun x : ℝ ↦ x) 2 ((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) :=
  memLp_id_of_hasFiniteMoment (projW2 θ ρ).hasFiniteMoment

private lemma integral_projMeasure_sq_le {k : ℕ} (θ : UnitSphere k) (ρ : P2 k) :
    ∫ w, w ^ 2 ∂((projW2 θ ρ : ProbabilityMeasure ℝ) : Measure ℝ) ≤
      ∫ y, ‖y‖ ^ 2 ∂toMeasure ρ := by
  rw [toMeasure_projMeasure, integral_map (measurable_projMap _).aemeasurable
    (by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable]
  refine integral_mono ((integrable_norm_sq_toMeasure ρ).mono'
    ((measurable_projMap _).pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact projMap_sq_le_norm_sq θ x))
    (integrable_norm_sq_toMeasure ρ) (projMap_sq_le_norm_sq θ)

private lemma measureReal_ge_le_div_integral {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} (hf : Integrable f m)
    (hf0 : ∀ᵐ x ∂m, 0 ≤ f x) {c : ℝ} (hc : 0 < c) {s : Set α} (hs : MeasurableSet s)
    (hcs : ∀ᵐ x ∂m, x ∈ s → c ≤ f x) : m.real s ≤ (∫ x, f x ∂m) / c := by
  rw [le_div_iff₀' hc, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top m _))
    hf.integrableOn ((ae_restrict_iff' hs).mpr hcs)).trans (setIntegral_le_integral hf hf0)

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
  have h1 : MemLp (fun z : ℝ × ℝ ↦ z.1) 2 π :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
      (by rw [← Measure.fst, hπ'.1.fst_eq]; exact memLp_id_of_hasFiniteMoment μ₁.hasFiniteMoment)
  have h2 : MemLp (fun z : ℝ × ℝ ↦ z.2) 2 π :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1
      (by rw [← Measure.snd, hπ'.1.snd_eq]; exact memLp_id_of_hasFiniteMoment μ₂.hasFiniteMoment)
  have hdiff : MemLp (fun z : ℝ × ℝ ↦ |z.1 - z.2|) 2 π := by
    simpa [Real.norm_eq_abs] using (h1.sub h2).norm
  have hsq : (∫ z, |z.1 - z.2| ∂π) ^ 2 ≤ dist μ₁ μ₂ ^ 2 := by
    set c : ℝ := ∫ z, |z.1 - z.2| ∂π
    have hnn : 0 ≤ ∫ z, (|z.1 - z.2| - c) ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    have hi1 := hdiff.integrable_sq.sub ((hdiff.integrable one_le_two).const_mul (2 * c))
    have hexp : ∫ z, (|z.1 - z.2| - c) ^ 2 ∂π = ∫ z, |z.1 - z.2| ^ 2 ∂π - c ^ 2 := by
      calc ∫ z, (|z.1 - z.2| - c) ^ 2 ∂π
          = ∫ z, ((|z.1 - z.2| ^ 2 - 2 * c * |z.1 - z.2|) + c ^ 2) ∂π :=
            integral_congr_ae (.of_forall fun _ ↦ by ring)
        _ = ∫ z, (|z.1 - z.2| ^ 2 - 2 * c * |z.1 - z.2|) ∂π + ∫ _ : ℝ × ℝ, c ^ 2 ∂π :=
            integral_add hi1 (integrable_const _)
        _ = _ := by
            rw [integral_sub hdiff.integrable_sq ((hdiff.integrable one_le_two).const_mul _),
              integral_const_mul, integral_const, probReal_univ, one_smul]; ring
    rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hπ',
      show (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) = ∫ z, |z.1 - z.2| ^ 2 ∂π from
        integral_congr_ae (.of_forall fun z ↦ by simp)]
    rw [hexp] at hnn; dsimp only [c] at hnn; linarith
  have hl1 : ∫ z, |z.1 - z.2| ∂π ≤ dist μ₁ μ₂ := by
    nlinarith [integral_nonneg (μ := π) fun z ↦ abs_nonneg (z.1 - z.2),
      (dist_nonneg : 0 ≤ dist μ₁ μ₂)]
  rw [← hπ'.1.integral_comp_fst hφ.continuous.aestronglyMeasurable,
    ← hπ'.1.integral_comp_snd hφ.continuous.aestronglyMeasurable,
    ← integral_sub (hπ'.1.integrable_comp_fst (hint μ₁)) (hπ'.1.integrable_comp_snd (hint μ₂))]
  calc |∫ z, (φ z.1 - φ z.2) ∂π| ≤ ∫ z, |φ z.1 - φ z.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, (K : ℝ) * |z.1 - z.2| ∂π := integral_mono ((hπ'.1.integrable_comp_fst (hint μ₁)).sub
          (hπ'.1.integrable_comp_snd (hint μ₂))).abs
          ((hdiff.integrable one_le_two).const_mul (K : ℝ))
          fun z ↦ by simpa [Real.dist_eq] using hφ.dist_le_mul z.1 z.2
    _ = (K : ℝ) * ∫ z, |z.1 - z.2| ∂π := integral_const_mul _ _
    _ ≤ (K : ℝ) * dist μ₁ μ₂ := mul_le_mul_of_nonneg_left hl1 K.coe_nonneg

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
  have h_sub := (le_abs_self _).trans (abs_integral_sub_le_lipschitz_mul_dist μ₁ μ₂ hφ_lip)
  have h_sub' : ∫ z, φ z ∂m₁ - ∫ z, φ z ∂m₂ ≤ δ⁻¹ * dist μ₁ μ₂ := h_sub
  simp only [m₁, m₂] at h_low h_high h_sub'; linarith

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

private lemma measurable_quantile_projConvMeas_Ioo {k : ℕ} (σ : ℝ) (ρ : P2 k) :
    Measurable fun q : UnitSphere k × ℝ ↦
      if 0 < q.2 ∧ q.2 < 1 then (projConvMeas σ q.1 ρ).quantile q.2 else 0 := by
  have hp_ioo : MeasurableSet {t : ℝ | 0 < t ∧ t < 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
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

private lemma stronglyMeasurable_lDerivProjWassersteinSq_of_pos {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) (x : EuclideanSpace ℝ (Fin k)) :
    StronglyMeasurable fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x := by
  have hm_proj : Measurable fun θ : UnitSphere k ↦ projMap θ.1 x := by
    simp only [projMap_def]
    exact (continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)).measurable
  have hm_T : Measurable fun q : UnitSphere k × ℝ ↦
      quantileTransportMap σ q.1 μ ν (projMap q.1.1 x + q.2) := by
    have heq : (fun q : UnitSphere k × ℝ ↦
        quantileTransportMap σ q.1 μ ν (projMap q.1.1 x + q.2)) =
        fun q ↦ if 0 < cdf (projConvMeas σ q.1 μ) (projMap q.1.1 x + q.2) ∧
          cdf (projConvMeas σ q.1 μ) (projMap q.1.1 x + q.2) < 1
          then (projConvMeas σ q.1 ν).quantile (cdf (projConvMeas σ q.1 μ) (projMap q.1.1 x + q.2))
          else 0 := by
      ext ⟨θ, y⟩; rw [quantileTransportMap_def, quantileTransportMap1D_def]
      have hF := (continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ).2
      rw [ite_eq_left ⟨(cdf_nonneg _ _).trans_lt (hF (sub_one_lt _)),
        (hF (lt_add_one _)).trans_le (cdf_le_one _ _)⟩]
    rw [heq]; exact (measurable_quantile_projConvMeas_Ioo σ ν).comp
      (measurable_fst.prodMk ((measurable_cdf_projConvMeas σ μ).comp
        (measurable_fst.prodMk ((hm_proj.comp measurable_fst).add measurable_snd))))
  rw [show (fun θ : UnitSphere k ↦ lDerivProjWassersteinSq σ θ μ ν x) =
      fun θ ↦ (projMap θ.1 x - ∫ y, quantileTransportMap σ θ μ ν
        (projMap θ.1 x + y) ∂gauss1D σ) • θ.1 from
      funext fun θ ↦ lDerivProjWassersteinSq_eq_integral hσ.le θ μ ν x]
  exact (hm_proj.stronglyMeasurable.sub hm_T.stronglyMeasurable.integral_prod_right').smul
    continuous_subtype_val.stronglyMeasurable

private lemma seq_norm_bdd {E : Type*} [NormedAddCommGroup E] {u : ℕ → E} {u₀ : E}
    (hu : Tendsto u atTop (𝓝 u₀)) : ∃ R > 0, ∀ n, ‖u n‖ ≤ R := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu 1 zero_lt_one)
  refine ⟨‖u₀‖ + (∑ i ∈ Finset.range N, ‖u i‖) + 1, by
    have : 0 ≤ ∑ i ∈ Finset.range N, ‖u i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity, fun n ↦ ?_⟩
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, ‖u i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hn : n < N
  · have h1 := Finset.single_le_sum (f := fun i ↦ ‖u i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hn)
    have : 0 ≤ ‖u₀‖ := norm_nonneg _; linarith
  · push Not at hn; have h := hN n hn; rw [dist_eq_norm] at h
    have htri : ‖u n‖ ≤ ‖u n - u₀‖ + ‖u₀‖ := by simpa [add_comm] using norm_le_insert' (u n) u₀
    linarith

private lemma abs_quantile_le_of_integral_sq_le (m : Measure ℝ) [IsProbabilityMeasure m]
    (hm_int : Integrable (fun w : ℝ ↦ w ^ 2) m) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∫ w, w ^ 2 ∂m ≤ a) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    |m.quantile q| ≤ Real.sqrt (a / min q (1 - q)) + 1 := by
  let c : ℝ := min q (1 - q); have hc : 0 < c := lt_min hq0 (sub_pos.mpr hq1)
  let R : ℝ := Real.sqrt (a / c) + 1; have hR : 0 < R := by positivity
  have hR2_gt : a / c < R ^ 2 := by
    have h2 : Real.sqrt (a / c) ^ 2 < R ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR]; exact lt_add_one _)
    rwa [Real.sq_sqrt (div_nonneg ha hc.le)] at h2
  have ha_lt : a < R ^ 2 * c := (div_lt_iff₀ hc).mp hR2_gt
  have h_Ici : m.real (Ici R) < c :=
    (measureReal_ge_le_div_integral m hm_int (.of_forall fun _ ↦ sq_nonneg _)
      (sq_pos_of_pos hR) measurableSet_Ici (.of_forall fun w (hw : R ≤ w) ↦
        sq_le_sq.mpr (by rw [abs_of_pos hR, abs_of_pos (hR.trans_le hw)]; exact hw))).trans_lt
      ((div_lt_iff₀' (sq_pos_of_pos hR)).mpr (hm.trans_lt ha_lt))
  have h_Iic : m.real (Iic (-R)) < c :=
    (measureReal_ge_le_div_integral m hm_int (.of_forall fun _ ↦ sq_nonneg _)
      (sq_pos_of_pos hR) measurableSet_Iic (.of_forall fun w (hw : w ≤ -R) ↦
        sq_le_sq.mpr (by rw [abs_of_pos hR]; exact le_abs.mpr (Or.inr (by linarith))))).trans_lt
      ((div_lt_iff₀' (sq_pos_of_pos hR)).mpr (hm.trans_lt ha_lt))
  have h_upper : m.quantile q ≤ R := by
    by_contra hlt; push Not at hlt; have hcdf := (Measure.lt_quantile_iff _ hq0 hq1).mp hlt
    have h1 : (1 : ℝ) = m.real (Iic R ∪ Ici R) := by rw [Iic_union_Ici, probReal_univ]
    rw [cdf_eq_real] at hcdf
    linarith [measureReal_union_le (μ := m) (Iic R) (Ici R), min_le_right q (1 - q)]
  have h_lower : -R < m.quantile q := by
    refine (Measure.lt_quantile_iff _ hq0 hq1).mpr ?_; rw [cdf_eq_real]
    exact h_Iic.trans_le (min_le_left q (1 - q))
  rw [abs_le]; constructor <;> linarith

private lemma gaussianPDFReal_add_one_le_cdf_neg (s : ℝ) :
    gaussianPDFReal 0 1 (|s| + 1) ≤ cdf (gaussianReal 0 1) (-s) ∧
    gaussianPDFReal 0 1 (|s| + 1) ≤ 1 - cdf (gaussianReal 0 1) s := by
  have h1 := TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) 1 (abs_nonneg s) (t := 1)
  rw [one_mul, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero |s|,
    zero_sub] at h1
  have h2 := h1.trans ((cdf (gaussianReal 0 1)).mono
    (by simp only [NNReal.coe_one, Real.sqrt_one, div_one]; exact neg_le_neg (le_abs_self s)))
  exact ⟨h2, by rwa [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg s]⟩

private lemma min_cdf_projConvMeas_ge_of_moment_le {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ : P2 k) {M : ℝ} (hM : 0 ≤ M)
    (hμM : ∫ w, ‖w‖ ^ 2 ∂toMeasure μ ≤ M) (z : ℝ) :
    (1 / 2 : ℝ) * gaussianPDFReal 0 1 ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1) ≤
      min (cdf (projConvMeas σ θ μ) z) (1 - cdf (projConvMeas σ θ μ) z) := by
  let mθ : Measure ℝ := ((projW2 θ μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have _ : IsProbabilityMeasure mθ := (projW2 θ μ : ProbabilityMeasure ℝ).2
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hsqrtv : √(v : ℝ) = σ := by rw [Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
  let K : ℝ := Real.sqrt (2 * M) + 1; have hK : 0 < K := by positivity
  have hK2 : 2 * M < K ^ 2 := by
    have h2 : Real.sqrt (2 * M) ^ 2 < K ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hK]; exact lt_add_one _)
    rwa [Real.sq_sqrt (by positivity)] at h2
  let sK : Set ℝ := {u : ℝ | |u| ≤ K}
  have hmK : MeasurableSet sK := measurableSet_le continuous_abs.measurable measurable_const
  have h_mass_sK : 1 / 2 ≤ mθ.real sK := by
    have h_out : mθ.real sKᶜ ≤ 1 / 2 := by
      have h1 := measureReal_ge_le_div_integral mθ (memLp_id_projMeasure θ μ).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _) (sq_pos_of_pos hK) hmK.compl
        (.of_forall fun u (hu : u ∈ sKᶜ) ↦ by
          simp only [sK, mem_compl_iff, mem_ofPred_eq, not_le] at hu; rw [← sq_abs u]
          exact sq_le_sq.mpr (by rw [abs_of_pos hK, abs_abs]; exact hu.le))
      have hm_le : ∫ w, w ^ 2 ∂mθ ≤ M := (integral_projMeasure_sq_le θ μ).trans hμM
      exact h1.trans ((div_le_iff₀' (sq_pos_of_pos hK)).mpr (by linarith))
    have h1 : mθ.real sK + mθ.real sKᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hmK.compl, union_compl_self, probReal_univ]
    linarith
  set c : ℝ := gaussianPDFReal 0 1 ((|z| + K) / σ + 1)
  have hc_nn : 0 ≤ c := gaussianPDFReal_nonneg 0 1 _
  have h_pt (u : ℝ) (hu : u ∈ sK) :
      c ≤ cdf (gaussianReal 0 v) (z - u) ∧ c ≤ 1 - cdf (gaussianReal 0 v) (z - u) := by
    have habs_le : |(z - u) / σ| ≤ (|z| + K) / σ := by
      rw [abs_div, abs_of_pos hσ]; have h1 := abs_sub_le z 0 u
      simp only [sub_zero, zero_sub, abs_neg] at h1; have hu' : |u| ≤ K := hu
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    have hpdf : c ≤ gaussianPDFReal 0 1 (|(z - u) / σ| + 1) :=
      TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
        (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (z - u), sub_zero, hsqrtv]
    have hg1 := (gaussianPDFReal_add_one_le_cdf_neg (-((z - u) / σ))).1
    simp only [abs_neg, neg_neg] at hg1
    exact ⟨hpdf.trans hg1, hpdf.trans (gaussianPDFReal_add_one_le_cdf_neg ((z - u) / σ)).2⟩
  have hint_cdf : Integrable (fun u ↦ cdf (gaussianReal 0 v) (z - u)) mθ :=
    Integrable.of_bound ((cdf (gaussianReal 0 v)).mono.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have h_cdf_eq : cdf (projConvMeas σ θ μ) z = ∫ u, cdf (gaussianReal 0 v) (z - u) ∂mθ := by
    unfold projConvMeas; rw [toMeasure_projMeasure_gaussianConv hσ θ μ]
    exact Measure.cdf_conv mθ (gaussianReal 0 v) z
  have h_low1 : (1 / 2 : ℝ) * c ≤ cdf (projConvMeas σ θ μ) z := by
    rw [h_cdf_eq]; calc (1 / 2 : ℝ) * c ≤ c * mθ.real sK := by nlinarith
      _ = ∫ _ in sK, c ∂mθ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in sK, cdf (gaussianReal 0 v) (z - u) ∂mθ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top mθ _))
            hint_cdf.integrableOn hmK fun u hu ↦ (h_pt u hu).1
      _ ≤ ∫ u, cdf (gaussianReal 0 v) (z - u) ∂mθ :=
          setIntegral_le_integral hint_cdf (.of_forall fun _ ↦ cdf_nonneg _ _)
  have h_low2 : (1 / 2 : ℝ) * c ≤ 1 - cdf (projConvMeas σ θ μ) z := by
    rw [h_cdf_eq]
    have hcalc : (1 / 2 : ℝ) * c ≤ ∫ u, (1 - cdf (gaussianReal 0 v) (z - u)) ∂mθ := by
      calc (1 / 2 : ℝ) * c ≤ c * mθ.real sK := by nlinarith
        _ = ∫ _ in sK, c ∂mθ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ u in sK, (1 - cdf (gaussianReal 0 v) (z - u)) ∂mθ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top mθ _))
              ((integrable_const (1 : ℝ)).sub hint_cdf).integrableOn hmK fun u hu ↦ (h_pt u hu).2
        _ ≤ ∫ u, (1 - cdf (gaussianReal 0 v) (z - u)) ∂mθ :=
            setIntegral_le_integral ((integrable_const (1 : ℝ)).sub hint_cdf)
              (.of_forall fun _ ↦ sub_nonneg.mpr (cdf_le_one _ _))
    rwa [integral_sub (integrable_const (1 : ℝ)) hint_cdf, integral_const, probReal_univ, one_smul]
      at hcalc
  exact le_min h_low1 h_low2

private lemma integrable_gaussianReal_inv_sqrt_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ)
    {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun y : ℝ ↦ (gaussianPDFReal 0 1 ((|y| + B) / σ + 1))⁻¹ ^ (1 / 2 : ℝ))
      (gauss1D σ) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  set v₄ : ℝ≥0 := Real.toNNReal (4 * σ ^ 2)
  have hv₄ : v₄ ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hv₄_coe : (v₄ : ℝ) = 4 * σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [gauss1D, gaussianReal_of_var_ne_zero 0 hv,
    integrable_withDensity_iff (measurable_gaussianPDF 0 v) (.of_forall fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]; let B' : ℝ := B + σ; have hB' : 0 < B' := by positivity
  let C₀ : ℝ := 2 * (√(2 * Real.pi)) ^ (1 / 2 : ℝ) * Real.exp ((3 * B' ^ 2) / (4 * σ ^ 2))
  refine ((integrable_gaussianPDFReal 0 v₄).const_mul C₀).mono'
    (by fun_prop : Measurable fun y : ℝ ↦
      (gaussianPDFReal 0 1 ((|y| + B) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) *
        gaussianPDFReal 0 v y).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hpdf1_pos := gaussianPDFReal_pos 0 (1 : ℝ≥0) ((|y| + B) / σ + 1) one_ne_zero
  have hpdfv_nn := gaussianPDFReal_nonneg 0 v y
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hpdf1_pos.le) _) hpdfv_nn)]
  have hw_eq : (|y| + B) / σ + 1 = (|y| + B') / σ := by
    dsimp only [B']; field_simp [hσ.ne']; ring
  have h1 : (gaussianPDFReal 0 1 ((|y| + B) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) =
      (√(2 * Real.pi)) ^ (1 / 2 : ℝ) * Real.exp (((|y| + B') / σ) ^ 2 / 4) := by
    rw [hw_eq, gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_inv, inv_inv, Real.mul_rpow (Real.sqrt_nonneg _)
      (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg, ← Real.exp_mul]; congr 2; ring
  have h2 : ((|y| + B') / σ) ^ 2 / 4 ≤
      (3 / 8 : ℝ) * (y ^ 2 / σ ^ 2) + (3 * B' ^ 2) / (4 * σ ^ 2) := by
    have hsq : (|y| + B') ^ 2 ≤ (3 / 2 : ℝ) * y ^ 2 + 3 * B' ^ 2 := by
      have : |y| ^ 2 = y ^ 2 := sq_abs y; nlinarith [sq_nonneg (|y| - 2 * B')]
    calc ((|y| + B') / σ) ^ 2 / 4 = ((|y| + B') ^ 2) / (4 * σ ^ 2) := by ring
      _ ≤ ((3 / 2 : ℝ) * y ^ 2 + 3 * B' ^ 2) / (4 * σ ^ 2) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = (3 / 8 : ℝ) * (y ^ 2 / σ ^ 2) + (3 * B' ^ 2) / (4 * σ ^ 2) := by ring
  have h3 : gaussianPDFReal 0 v y =
      2 * (gaussianPDFReal 0 v₄ y * Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2))) := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def, hv_coe, hv₄_coe]; simp only [sub_zero]
    have hsqrt : √(2 * Real.pi * (4 * σ ^ 2)) = 2 * √(2 * Real.pi * σ ^ 2) := by
      rw [show 2 * Real.pi * (4 * σ ^ 2) = 4 * (2 * Real.pi * σ ^ 2) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2))
        = 2 * ((2 * √(2 * Real.pi * σ ^ 2))⁻¹ *
            (Real.exp (-y ^ 2 / (2 * (4 * σ ^ 2))) *
              Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)))) := by
          rw [← Real.exp_add]
          have h2s : (2 : ℝ) * (2 * √(2 * Real.pi * σ ^ 2))⁻¹ = (√(2 * Real.pi * σ ^ 2))⁻¹ := by
            field_simp
          rw [← mul_assoc, h2s]; congr 2; field_simp [hσ.ne']; ring
      _ = _ := by rw [hsqrt]; ring
  rw [h1, h3]; have hexp_le := Real.exp_le_exp.mpr h2
  have hexp_add : Real.exp ((3 / 8 : ℝ) * (y ^ 2 / σ ^ 2) + (3 * B' ^ 2) / (4 * σ ^ 2)) =
      Real.exp ((3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)) * Real.exp ((3 * B' ^ 2) / (4 * σ ^ 2)) :=
    Real.exp_add _ _
  have hexp_cancel : Real.exp ((3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)) *
      Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)) = 1 := by rw [← Real.exp_add]; simp
  have hrhs_nn : 0 ≤ 2 * (gaussianPDFReal 0 v₄ y * Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2))) := by
    have := gaussianPDFReal_nonneg 0 v₄ y; positivity
  calc ((√(2 * Real.pi)) ^ (1 / 2 : ℝ) * Real.exp (((|y| + B') / σ) ^ 2 / 4)) *
        (2 * (gaussianPDFReal 0 v₄ y * Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2))))
      ≤ ((√(2 * Real.pi)) ^ (1 / 2 : ℝ) *
          (Real.exp ((3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)) * Real.exp ((3 * B' ^ 2) / (4 * σ ^ 2)))) *
          (2 * (gaussianPDFReal 0 v₄ y * Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)))) := by
        rw [← hexp_add]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) hrhs_nn
    _ = C₀ * gaussianPDFReal 0 v₄ y := by
        dsimp only [C₀]
        calc _ = 2 * (√(2 * Real.pi)) ^ (1 / 2 : ℝ) *
              Real.exp ((3 * B' ^ 2) / (4 * σ ^ 2)) * gaussianPDFReal 0 v₄ y *
              (Real.exp ((3 / 8 : ℝ) * (y ^ 2 / σ ^ 2)) *
                Real.exp (-(3 / 8 : ℝ) * (y ^ 2 / σ ^ 2))) := by ring
          _ = _ := by rw [hexp_cancel, mul_one]

private lemma norm_quantileTransportMap_le_of_pos {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : UnitSphere k) (μ ν : P2 k) {M : ℝ} (hM : 0 ≤ M)
    (hμM : ∫ w, ‖w‖ ^ 2 ∂toMeasure μ ≤ M) (z : ℝ) :
    |quantileTransportMap σ θ μ ν z| ≤
      Real.sqrt (2 * ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) *
        (gaussianPDFReal 0 1 ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) + 1 := by
  rw [quantileTransportMap_def, quantileTransportMap1D_def]
  have hFμ := continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ μ
  set q : ℝ := cdf (projConvMeas σ θ μ) z
  have hq0 : 0 < q := (cdf_nonneg _ _).trans_lt (hFμ.2 (sub_one_lt z))
  have hq1 : q < 1 := (hFμ.2 (lt_add_one z)).trans_le (cdf_le_one _ _)
  have hmin_ge := min_cdf_projConvMeas_ge_of_moment_le hσ θ μ hM hμM z
  have h_q_le := abs_quantile_le_of_integral_sq_le (projConvMeas σ θ ν)
    (memLp_id_projMeasure θ (gaussianConv σ ν)).integrable_sq
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_projMeasure_sq_le θ (gaussianConv σ ν)) hq0 hq1
  change |(projConvMeas σ θ ν).quantile q| ≤ _ at h_q_le
  set p_lb : ℝ := (1 / 2 : ℝ) * gaussianPDFReal 0 1 ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1)
  have hp_pos : 0 < p_lb := mul_pos (by norm_num) (gaussianPDFReal_pos 0 (1 : ℝ≥0) _ one_ne_zero)
  have hsqrt_le : Real.sqrt ((∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) / min q (1 - q)) ≤
      Real.sqrt (2 * ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) *
        (gaussianPDFReal 0 1 ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) := by
    refine (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _) hp_pos hmin_ge)).trans_eq ?_
    have heq : (∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) / p_lb =
        (2 * ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν)) *
          (gaussianPDFReal 0 1 ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1))⁻¹ := by
      dsimp only [p_lb]; field_simp [hp_pos.ne']
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (gaussianPDFReal 0 1
      ((|z| + (Real.sqrt (2 * M) + 1)) / σ + 1))⁻¹]
  exact h_q_le.trans (add_le_add_left hsqrt_le 1)

private lemma secondMoment_le_of_dist_le {k : ℕ} (ρ p₀ : P2 k) :
    ∫ w, ‖w‖ ^ 2 ∂toMeasure ρ ≤ 2 * dist ρ p₀ ^ 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure p₀ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (toMeasure ρ) (toMeasure p₀) 2
  have hπ' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      (toMeasure ρ) (toMeasure p₀) := by simpa using hπ
  have _ : IsProbabilityMeasure π := hπ'.1.isProbabilityMeasure
  have hi1 := hπ'.1.integrable_comp_fst (integrable_norm_sq_toMeasure ρ)
  have hi2 := hπ'.1.integrable_comp_snd (integrable_norm_sq_toMeasure p₀)
  have hd_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1 - z.2‖ ^ 2) π := ((hi1.add hi2).const_mul 2).mono'
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1 - z.2‖ ^ 2).aestronglyMeasurable
    (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]; have := norm_sub_le z.1 z.2
      nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
        sq_nonneg (‖z.1‖ - ‖z.2‖)])
  calc ∫ w, ‖w‖ ^ 2 ∂toMeasure ρ = ∫ z, ‖z.1‖ ^ 2 ∂π :=
        (hπ'.1.integral_comp_fst (integrable_norm_sq_toMeasure ρ).aestronglyMeasurable).symm
    _ ≤ ∫ z, (2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2) ∂π :=
        integral_mono hi1 ((hd_int.const_mul 2).add (hi2.const_mul 2)) fun z ↦ by
          have h1 := norm_le_insert' z.1 z.2
          nlinarith [norm_nonneg z.1, norm_nonneg z.2, norm_nonneg (z.1 - z.2),
            sq_nonneg (‖z.1 - z.2‖ - ‖z.2‖)]
    _ = 2 * dist ρ p₀ ^ 2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure p₀ := by
        rw [integral_add (hd_int.const_mul 2) (hi2.const_mul 2), integral_const_mul,
          integral_const_mul, TauCeti.WassersteinSpace.dist_sq_eq_integral hπ',
          hπ'.1.integral_comp_snd (integrable_norm_sq_toMeasure p₀).aestronglyMeasurable]

/-- Joint continuity of the Lions derivative
$(\mu, x) \mapsto D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ on $\mathcal{P}_2(\mathbb{R}^k) \times
\mathbb{R}^k$ whenever $\sigma > 0$. -/
theorem continuous_uncurry_lDerivRegSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ν : P2 k) :
    Continuous (Function.uncurry (lDerivRegSlicedWassersteinSq σ · ν)) := by
  rw [continuous_iff_seqContinuous]; intro p_seq p hp; rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : ∀ q : P2 0 × EuclideanSpace ℝ (Fin 0),
        Function.uncurry (lDerivRegSlicedWassersteinSq σ · ν) q = 0 := fun q ↦ by
      have := isEmpty_unitSphere_zero
      simp [Function.uncurry, lDerivRegSlicedWassersteinSq_def, integral_of_isEmpty]
    rw [show (Function.uncurry (lDerivRegSlicedWassersteinSq σ · ν)) ∘ p_seq =
      fun _ ↦ 0 from funext fun n ↦ hzero (p_seq n), hzero p]; exact tendsto_const_nhds
  · have : NeZero k := ⟨hk.ne'⟩
    have hμs : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
    have hxs : Tendsto (fun n ↦ (p_seq n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
    obtain ⟨Rx, hRx_pos, hxs_bdd⟩ := seq_norm_bdd hxs
    obtain ⟨Nμ, hNμ⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (tendsto_iff_dist_tendsto_zero.mp hμs) 1 zero_lt_one)
    let Mμ : ℝ := (2 + 2 * ∫ w, ‖w‖ ^ 2 ∂toMeasure p.1) +
      (∑ i ∈ Finset.range Nμ, ∫ w, ‖w‖ ^ 2 ∂toMeasure (p_seq i).1)
    have hMμ_nn : 0 ≤ Mμ := by
      have : 0 ≤ ∫ w, ‖w‖ ^ 2 ∂toMeasure p.1 := integral_nonneg fun _ ↦ sq_nonneg _
      have : 0 ≤ ∑ i ∈ Finset.range Nμ, ∫ w, ‖w‖ ^ 2 ∂toMeasure (p_seq i).1 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    have hμs_bdd : ∀ n : ℕ, ∫ w, ‖w‖ ^ 2 ∂toMeasure (p_seq n).1 ≤ Mμ := by
      intro n; by_cases hn : n < Nμ
      · have hle := Finset.single_le_sum (f := fun i ↦ ∫ w, ‖w‖ ^ 2 ∂toMeasure (p_seq i).1)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mpr hn)
        have : 0 ≤ ∫ w, ‖w‖ ^ 2 ∂toMeasure p.1 := integral_nonneg fun _ ↦ sq_nonneg _
        dsimp only [Mμ]; linarith
      · push Not at hn
        have h := hNμ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
        have hsq : dist (p_seq n).1 p.1 ^ 2 ≤ 1 := by
          nlinarith [dist_nonneg (x := (p_seq n).1) (y := p.1)]
        have : 0 ≤ ∑ i ∈ Finset.range Nμ, ∫ w, ‖w‖ ^ 2 ∂toMeasure (p_seq i).1 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have := secondMoment_le_of_dist_le (p_seq n).1 p.1; dsimp only [Mμ]; linarith
    let K : ℝ := Real.sqrt (2 * Mμ) + 1; let B : ℝ := Rx + K; have hB_nn : 0 ≤ B := by positivity
    let Cν : ℝ := Real.sqrt (2 * ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianConv σ ν))
    let domY : ℝ → ℝ := fun y ↦ Cν * (gaussianPDFReal 0 1 ((|y| + B) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) + 1
    have hdomY_int : Integrable domY (gauss1D σ) :=
      ((integrable_gaussianReal_inv_sqrt_gaussianPDFReal hσ hB_nn).const_mul Cν).add
        (integrable_const 1)
    have h_T_dom (n : ℕ) (θ : UnitSphere k) (y : ℝ) :
        |quantileTransportMap σ θ (p_seq n).1 ν (projMap θ.1 (p_seq n).2 + y)| ≤ domY y := by
      have habs_z : |projMap θ.1 (p_seq n).2 + y| + K ≤ |y| + B := by
        have h1 : |projMap θ.1 (p_seq n).2| ≤ Rx :=
          (abs_projMap_le_norm θ (p_seq n).2).trans (hxs_bdd n)
        dsimp only [B]; linarith [abs_add_le (projMap θ.1 (p_seq n).2) y]
      have hpdf_mono : gaussianPDFReal 0 1 ((|y| + B) / σ + 1) ≤
          gaussianPDFReal 0 1 ((|projMap θ.1 (p_seq n).2 + y| + K) / σ + 1) :=
        TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
          (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by gcongr)
      have hpdf_pos := gaussianPDFReal_pos 0 (1 : ℝ≥0) ((|y| + B) / σ + 1) one_ne_zero
      have hinv_le : (gaussianPDFReal 0 1
          ((|projMap θ.1 (p_seq n).2 + y| + K) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) ≤
          (gaussianPDFReal 0 1 ((|y| + B) / σ + 1))⁻¹ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (inv_nonneg.mpr (gaussianPDFReal_nonneg 0 1 _))
          (inv_anti₀ hpdf_pos hpdf_mono) (by norm_num)
      refine (norm_quantileTransportMap_le_of_pos hσ θ (p_seq n).1 ν hMμ_nn (hμs_bdd n) _).trans ?_
      dsimp only [domY, Cν, K]; gcongr
    let Cθ : ℝ := Rx + ∫ y, domY y ∂gauss1D σ
    simp only [Function.comp_def, Function.uncurry, lDerivRegSlicedWassersteinSq_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cθ)
      (fun n ↦ (stronglyMeasurable_lDerivProjWassersteinSq_of_pos hσ
        (p_seq n).1 ν (p_seq n).2).aestronglyMeasurable)
      (integrable_const (μ := sphereMeasure k) Cθ) (fun n ↦ .of_forall fun θ ↦ ?_)
      (.of_forall fun θ ↦ ?_)
    · rw [lDerivProjWassersteinSq_eq_integral hσ.le θ (p_seq n).1 ν (p_seq n).2, norm_smul,
        Real.norm_eq_abs, sphere_norm θ, mul_one]
      have h1 : |projMap θ.1 (p_seq n).2| ≤ Rx :=
        (abs_projMap_le_norm θ (p_seq n).2).trans (hxs_bdd n)
      have h2 : |∫ y, quantileTransportMap σ θ (p_seq n).1 ν
          (projMap θ.1 (p_seq n).2 + y) ∂gauss1D σ| ≤ ∫ y, domY y ∂gauss1D σ :=
        abs_integral_le_integral_abs.trans (integral_mono
          (hdomY_int.mono' (continuous_abs.measurable.comp
            ((measurable_quantileTransportMap σ θ (p_seq n).1 ν).comp
              (measurable_const.add measurable_id))).aestronglyMeasurable
            (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h_T_dom n θ y))
          hdomY_int (fun y ↦ h_T_dom n θ y))
      dsimp only [Cθ]; linarith [abs_sub (projMap θ.1 (p_seq n).2)
        (∫ y, quantileTransportMap σ θ (p_seq n).1 ν (projMap θ.1 (p_seq n).2 + y) ∂gauss1D σ)]
    · rw [lDerivProjWassersteinSq_eq_integral hσ.le θ p.1 ν p.2]
      simp_rw [lDerivProjWassersteinSq_eq_integral hσ.le θ _ ν _]
      have hproj_lim : Tendsto (fun n ↦ projMap θ.1 (p_seq n).2) atTop (𝓝 (projMap θ.1 p.2)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          (tendsto_iff_dist_tendsto_zero.mp hxs)
        rw [Real.dist_eq, projMap_def, projMap_def, ← inner_sub_left, ← projMap_def]
        exact (abs_projMap_le_norm θ ((p_seq n).2 - p.2)).trans_eq (dist_eq_norm _ _).symm
      have hint_lim : Tendsto (fun n ↦ ∫ y, quantileTransportMap σ θ (p_seq n).1 ν
          (projMap θ.1 (p_seq n).2 + y) ∂gauss1D σ) atTop
          (𝓝 (∫ y, quantileTransportMap σ θ p.1 ν (projMap θ.1 p.2 + y) ∂gauss1D σ)) := by
        refine tendsto_integral_of_dominated_convergence
          (F := fun n y ↦ quantileTransportMap σ θ (p_seq n).1 ν (projMap θ.1 (p_seq n).2 + y))
          (f := fun y ↦ quantileTransportMap σ θ p.1 ν (projMap θ.1 p.2 + y)) domY
          (fun n ↦ ((measurable_quantileTransportMap σ θ (p_seq n).1 ν).comp
            ((measurable_const (a := projMap θ.1 (p_seq n).2)).add
              measurable_id)).aestronglyMeasurable)
          hdomY_int (fun n ↦ .of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact h_T_dom n θ y)
          (.of_forall fun y ↦ ?_)
        have hFμ := continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ p.1
        have hFν := continuous_and_strictMono_cdf_projMeasure_gaussianConv hσ θ ν
        have hμ_w2 : Tendsto (fun n ↦ projW2 θ (gaussianConv σ (p_seq n).1))
            atTop (𝓝 (projW2 θ (gaussianConv σ p.1))) := by
          rw [tendsto_iff_dist_tendsto_zero]; exact squeeze_zero (fun _ ↦ dist_nonneg)
            (fun n ↦ dist_projMeasure_gaussianConv_le hσ.le θ _ _)
            (tendsto_iff_dist_tendsto_zero.mp hμs)
        have hcdf_lim := tendsto_cdf_of_tendsto_wassersteinSpace_and_point hμ_w2
          (hproj_lim.add (tendsto_const_nhds (x := y))) hFμ.1.continuousAt
        set q₀ : ℝ := cdf (projConvMeas σ θ p.1) (projMap θ.1 p.2 + y)
        have hq₀_mem : q₀ ∈ Ioo (0 : ℝ) 1 := ⟨(cdf_nonneg _ _).trans_lt (hFμ.2 (sub_one_lt _)),
           (hFμ.2 (lt_add_one _)).trans_le (cdf_le_one _ _)⟩
        simp_rw [quantileTransportMap_def, quantileTransportMap1D_def]
        exact ((Measure.continuousOn_quantile (projConvMeas σ θ ν)
          (hFν.2.strictMonoOn _)).continuousAt (Ioo_mem_nhds hq₀_mem.1 hq₀_mem.2)).tendsto.comp
          hcdf_lim
      exact (hproj_lim.sub hint_lim).smul_const θ.1

/-- For every $\sigma > 0$ and $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$, the functional
$\mu' \mapsto SW_2^\sigma(\mu', \nu)^2$ is $L$-differentiable at $\mu$ with Lions derivative
$D_\mu SW_2^\sigma(\mu, \nu)^2$. -/
theorem isLDifferentiableAt_regSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ ν : P2 k) :
    IsLDifferentiableAt.{u} (fun μ' : P2 k ↦ regSlicedWassersteinSq σ μ' ν) μ
      (lDerivRegSlicedWassersteinSq σ μ ν) := by
  rw [isLDifferentiableAt_iff]
  intro Ω _ P _ X hX
  rw [← hX]
  exact hasLionsDerivAt_regSlicedWassersteinSq hσ ν P X

/-- For every $\sigma > 0$ and $\nu \in \mathcal{P}_2(\mathbb{R}^k)$, the functional
$\mu \mapsto SW_2^\sigma(\mu, \nu)^2$ is $L$-differentiable on $\mathcal{P}_2(\mathbb{R}^k)$
with jointly continuous Lions derivative $D_\mu SW_2^\sigma(\mu, \nu)^2$. -/
theorem isLDifferentiable_regSlicedWassersteinSq {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (ν : P2 k) :
    IsLDifferentiable.{u} (fun μ : P2 k ↦ regSlicedWassersteinSq σ μ ν)
      (fun μ x ↦ lDerivRegSlicedWassersteinSq σ μ ν x) := by
  rw [isLDifferentiable_iff]
  exact ⟨continuous_uncurry_lDerivRegSlicedWassersteinSq hσ ν,
    fun μ ↦ isLDifferentiableAt_regSlicedWassersteinSq.{u} hσ μ ν⟩

end Papers.arxiv_2209_15028
