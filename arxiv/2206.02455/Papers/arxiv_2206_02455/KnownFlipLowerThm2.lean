module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.KnownFlipLowerPrep

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MetricFano
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Known-Flip Impossibility Lower Bound (Theorem 2)

KL divergence reductions, local spherical packings, and minimax impossibility lower bounds for
mean estimation in the high-dimensional binary Markov Gaussian mixture model (`arXiv:2206.02455`):

1. **Reduced-model and Gaussian-location KL bounds**: `klDiv_reduced_gaussianMarkovMeasure_le`
   (combining Lemmas 10–12 on the effective-flip reduced model) and
   `klDiv_gaussianMarkovMeasure_le_glm` (`klDiv P_θ₁ P_θ₀ ≤ (n / 2) ‖θ₀ - θ₁‖²`).
2. **Exact Doeblin regeneration KL bound**: `klDiv_gaussianMarkovMeasure_le_doeblin`
   (`klDiv P_θ₁ P_θ₀ ≤ (8 n t² / δ) ‖θ₀ - θ₁‖²` for `0 < δ ≤ 1 / 2` and `‖θ₀‖ = ‖θ₁‖ = t`),
   decomposing the stationary binary symmetric Markov chain into independent constant-sign
   regeneration runs via `(1 - 2δ) I + 2δ Unif{±1}` and reducing each run to its sample average.
3. **Local spherical cap packing and Theorem 2**: `thm2LocalRate`, the sharp log-free bound
   `thm2_impossibility_lower_bound_logFree`, the paper's stated `1 / √(log n)` bound
   `thm2_impossibility_lower_bound`, and deterministic-estimator corollary
   `thm2_det_impossibility_lower_bound`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Theorem `\ref{thm: impossibility lower bound for mean estimation}` and Appendix B.2:
    `klDiv_reduced_gaussianMarkovMeasure_le`, `klDiv_gaussianMarkovMeasure_le_glm`,
    `klDiv_gaussianMarkovMeasure_le_doeblin`, `thm2LocalRate`,
    `thm2_impossibility_lower_bound_logFree`, `thm2_impossibility_lower_bound`,
    `thm2_det_impossibility_lower_bound`.

## Formalization Notes

In Appendix B.2 (`arXiv:2206.02455`, lines 1805–1826), revealing all intra-block sign changes
except at block boundaries `j = ik` leaves the conditional inter-block flip probability equal to
`δ` rather than `(1 - ρ^k) / 2`. Using the exact Doeblin regeneration representation of the binary
symmetric Markov chain (`klDiv_gaussianMarkovMeasure_le_doeblin`) repairs the genie step without
any block divisibility assumption and removes the `1 / √(log n)` loss; both the sharper log-free
bound and the stated `1 / √(log n)` bound are proved here under standard Lean axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. Tail-Path Mixture Decomposition, Reduced-Model KL, and GLM KL -/

section ReducedAndGLM

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def fixedSignSampleMeasure {ℓ d : ℕ} (r : Fin ℓ → Bool)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (Fin ℓ → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun j : Fin ℓ ↦
    multivariateGaussian (signVal (r j) • θ) ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))

private instance {ℓ d : ℕ} (r : Fin ℓ → Bool) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (fixedSignSampleMeasure r θ) := by
  dsimp [fixedSignSampleMeasure]; infer_instance

private lemma shift_stdGaussian_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun w ↦ v + w) =
      multivariateGaussian v ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  simpa [multivariateGaussian_zero_one] using TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one v 1

private lemma gaussianMarkovMeasure_eq_sum_tailPath {ℓ d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) : gaussianMarkovMeasure ℓ d δ θ =
      ∑ r : Fin ℓ → Bool, ENNReal.ofReal (markovTailProb ℓ δ r) • fixedSignSampleMeasure r θ := by
  have hm_shift : ∀ r : Fin ℓ → Bool,
      Measurable (fun z : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ fun j ↦ signVal (r j) • θ + z j) :=
    fun _ ↦ by fun_prop
  have hpi_map : ∀ r : Fin ℓ → Bool,
      (stdGaussianNoiseMeasure ℓ d).map (fun z j ↦ signVal (r j) • θ + z j) =
        fixedSignSampleMeasure r θ := fun r ↦ by
    rw [stdGaussianNoiseMeasure_def, fixedSignSampleMeasure,
      Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
    congr 1; funext j; exact shift_stdGaussian_eq (signVal (r j) • θ)
  let ν := (markovSignMeasure ℓ δ).map tailPath
  have hm_rz : Measurable (fun rz : (Fin ℓ → Bool) × (Fin ℓ → EuclideanSpace ℝ (Fin d)) ↦
      fun j ↦ signVal (rz.1 j) • θ + rz.2 j) := Measurable.of_eval fun j ↦
    ((measurable_signVal.comp ((measurable_pi_apply j).comp measurable_fst)).smul_const θ).add
      ((measurable_pi_apply j).comp measurable_snd)
  have hprod_map : ((markovSignMeasure ℓ δ).prod (stdGaussianNoiseMeasure ℓ d)).map
      (Prod.map tailPath id) = ν.prod (stdGaussianNoiseMeasure ℓ d) := by
    simpa [ν, Measure.map_id] using (Measure.map_prod_map (markovSignMeasure ℓ δ)
      (stdGaussianNoiseMeasure ℓ d) .of_discrete measurable_id).symm
  rw [gaussianMarkovMeasure_def, gaussianMarkovJointMeasure_def, show gaussianMarkovSample θ =
    (fun rz : (Fin ℓ → Bool) × (Fin ℓ → EuclideanSpace ℝ (Fin d)) ↦
      fun j ↦ signVal (rz.1 j) • θ + rz.2 j) ∘ Prod.map tailPath id from rfl,
    ← Measure.map_map hm_rz (Measurable.prodMap .of_discrete measurable_id), hprod_map]
  ext A hA; rw [Measure.map_apply hm_rz hA, Measure.prod_apply (hA.preimage hm_rz),
    lintegral_fintype, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_comm, markovTailProb_def,
    ofReal_measureReal (measure_ne_top ν {r}), ← hpi_map r, Measure.map_apply (hm_shift r) hA]; rfl

private lemma sum_uniform_bool_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ_b : (i : ι) → Bool → Measure (α i))
    [∀ i b, IsProbabilityMeasure (μ_b i b)] :
    (∑ r : ι → Bool, ((2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι) • Measure.pi (fun i : ι ↦ μ_b i (r i))) =
      Measure.pi fun i : ι ↦ ((1 / 2 : ℝ≥0∞) • μ_b i true + (1 / 2 : ℝ≥0∞) • μ_b i false) := by
  have : ∀ i : ι, IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • μ_b i true + (1 / 2 : ℝ≥0∞) • μ_b i false) := fun i ↦
    ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.add_halves 1⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm; rw [finset_sum_measure_apply]
  have hfac : ∀ r : ι → Bool,
      (((2 : ℝ≥0∞)⁻¹ ^ Fintype.card ι) • Measure.pi (fun i : ι ↦ μ_b i (r i))) (Set.univ.pi s) =
        ∏ i : ι, (2 : ℝ≥0∞)⁻¹ * μ_b i (r i) (s i) := fun r ↦ by
    rw [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  simp_rw [hfac, ← Fintype.prod_sum (fun i (b : Bool) ↦ (2 : ℝ≥0∞)⁻¹ * μ_b i b (s i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Fintype.sum_bool, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, one_div]

private lemma gaussianMarkovMeasure_half_eq_pi (ℓ d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMarkovMeasure ℓ d (1 / 2) θ =
      Measure.pi fun _ : Fin ℓ ↦ balancedGaussianMixture d 1 θ := by
  rw [gaussianMarkovMeasure_eq_sum_tailPath θ]
  have hterm : ∀ r : Fin ℓ → Bool,
      ENNReal.ofReal (markovTailProb ℓ (1 / 2) r) = (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (Fin ℓ) := fun r ↦
    by rw [Fintype.card_fin, markovTailProb_half ℓ r, ENNReal.ofReal_pow (by positivity),
         ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp_rw [hterm, fixedSignSampleMeasure]
  refine (sum_uniform_bool_pi fun (_ : Fin ℓ) b ↦
    multivariateGaussian (signVal b • θ) ((1 ^ 2 : ℝ) • 1)).trans ?_
  congr 1; funext _; simp [balancedGaussianMixture_def]

/-- Reduced-model relative-entropy upper bound combining `lem10_markovTailProb_ratio_bounds`,
`lem11_change_of_measure_klDiv`, `klDiv_le_chiSqDiv`, and
`lem12_chiSqDiv_balancedGaussianMixture_le`. -/
theorem klDiv_reduced_gaussianMarkovMeasure_le {n ℓ d : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ n)
    {δ r σ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr : Real.log n / δ ≤ r)
    (hσ : 0 < σ) (ht0 : 0 ≤ t) (htσ : t ≤ σ) {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ‖θ₀‖ = t) (hθ₁ : ‖θ₁‖ = t) :
    let δbar := (1 - markovCorr δ ^ r) / 2
    klDiv (gaussianMarkovMeasure ℓ d δbar (σ⁻¹ • θ₁))
        (gaussianMarkovMeasure ℓ d δbar (σ⁻¹ • θ₀)) ≤
      ENNReal.ofReal (8 * (ℓ : ℝ) * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2 + 4 / (n : ℝ)) := by
  intro δbar
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρr_nn : 0 ≤ markovCorr δ ^ r := Real.rpow_nonneg (markovCorr_nonneg hδ1) r
  have hρr_le1 : markovCorr δ ^ r ≤ 1 :=
    Real.rpow_le_one (markovCorr_nonneg hδ1) (by rw [markovCorr_def]; linarith)
      ((div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hδ0.le).trans hr)
  have hδbar0 : 0 ≤ δbar := by dsimp [δbar]; linarith
  have hδbar1 : δbar ≤ 1 / 2 := by dsimp [δbar]; linarith
  have hratio := fun s : Fin ℓ → Bool ↦ lem10_markovTailProb_ratio_bounds hn1 hℓ hδ0 hδ1 hr s
  have hsmul_tail : ∀ (θ : EuclideanSpace ℝ (Fin d)) {c : ℝ}, 0 ≤ c →
      (∀ s : Fin ℓ → Bool, markovTailProb ℓ δbar s ≤ c * markovTailProb ℓ (1 / 2) s) →
      gaussianMarkovMeasure ℓ d δbar θ ≤ ENNReal.ofReal c •
        Measure.pi (fun i : Fin ℓ ↦ (gaussianMarkovMeasure ℓ d δbar θ).map (Function.eval i)) :=
    fun θ {c} hc hbd A ↦ by
      simp_rw [gaussianMarkovMeasure_map_eval hδbar0 (hδbar1.trans (by norm_num)) θ,
        ← gaussianMarkovMeasure_half_eq_pi ℓ d θ, gaussianMarkovMeasure_eq_sum_tailPath θ]
      rw [Finset.smul_sum, finset_sum_measure_apply, finset_sum_measure_apply]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [smul_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul hc]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbd s)) (by positivity)
  have h_le_prod : ∀ θ : EuclideanSpace ℝ (Fin d),
      gaussianMarkovMeasure ℓ d δbar θ ≤ ENNReal.ofReal (1 + 2 / (n : ℝ)) •
        Measure.pi (fun i : Fin ℓ ↦ (gaussianMarkovMeasure ℓ d δbar θ).map (Function.eval i)) :=
    fun θ ↦ hsmul_tail θ (by positivity) fun s ↦
      (div_le_iff₀ (by rw [markovTailProb_half]; positivity)).mp (hratio s).2
  have h_prod_le : ∀ θ : EuclideanSpace ℝ (Fin d),
      Measure.pi (fun i : Fin ℓ ↦ (gaussianMarkovMeasure ℓ d δbar θ).map (Function.eval i)) ≤
        ENNReal.ofReal ((1 - 1 / (n : ℝ))⁻¹) • gaussianMarkovMeasure ℓ d δbar θ := fun θ ↦ by
    simp_rw [gaussianMarkovMeasure_map_eval hδbar0 (hδbar1.trans (by norm_num)) θ,
      ← gaussianMarkovMeasure_half_eq_pi ℓ d θ, gaussianMarkovMeasure_eq_sum_tailPath θ]
    rw [Finset.smul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_; intro A
    rw [smul_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hhalf_pos : 0 < markovTailProb ℓ (1 / 2) s := by rw [markovTailProb_half]; positivity
    have h1n_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    rw [inv_mul_eq_div, le_div_iff₀ h1n_pos]; linarith [(le_div_iff₀ hhalf_pos).mp (hratio s).1]
  set P₁ := gaussianMarkovMeasure ℓ d δbar (σ⁻¹ • θ₁)
  set P₀ := gaussianMarkovMeasure ℓ d δbar (σ⁻¹ • θ₀)
  set βP : ℝ := 1 + 2 / (n : ℝ)
  set βQ : ℝ := (1 - 1 / (n : ℝ))⁻¹
  have hβP : 0 < βP := by dsimp [βP]; positivity
  have hβQ : 0 < βQ := by dsimp [βQ]; rw [inv_pos, sub_pos, div_lt_one hn_pos]; linarith
  have hkl1 := lem11_change_of_measure_klDiv P₁ P₀ hβP hβQ (h_le_prod _) (h_prod_le _)
  dsimp only at hkl1
  have hm_eq₁ : (fun i : Fin ℓ ↦ P₁.map (Function.eval i)) =
      fun _ ↦ balancedGaussianMixture d 1 (σ⁻¹ • θ₁) :=
    funext (gaussianMarkovMeasure_map_eval hδbar0 (hδbar1.trans (by norm_num)) _)
  have hm_eq₀ : (fun i : Fin ℓ ↦ P₀.map (Function.eval i)) =
      fun _ ↦ balancedGaussianMixture d 1 (σ⁻¹ • θ₀) :=
    funext (gaussianMarkovMeasure_map_eval hδbar0 (hδbar1.trans (by norm_num)) _)
  rw [hm_eq₁, hm_eq₀, klDiv_pi_fin_eq_sum] at hkl1
  have hchi_le : klDiv (balancedGaussianMixture d 1 (σ⁻¹ • θ₁))
        (balancedGaussianMixture d 1 (σ⁻¹ • θ₀)) ≤
      ENNReal.ofReal (8 * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2) := by
    have hchi := lem12_chiSqDiv_balancedGaussianMixture_le hσ ht0 htσ hθ₀ hθ₁
    let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      (Homeomorph.smulOfNeZero σ⁻¹ (inv_ne_zero hσ.ne')).toMeasurableEquiv
    rw [← chiSqDiv_map_measurableEquiv _ _ e, balancedGaussianMixture_map_inv_smul d hσ θ₁,
      balancedGaussianMixture_map_inv_smul d hσ θ₀] at hchi
    exact (klDiv_le_chiSqDiv _ _).trans hchi
  have hlog_le : Real.log (βP * βQ) ≤ 4 / (n : ℝ) := by
    have hβQ_le : βQ ≤ βP := by
      dsimp [βQ, βP]
      have hpos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
      rw [inv_le_iff_one_le_mul₀ hpos, show (1 + 2 / (n : ℝ)) * (1 - 1 / (n : ℝ)) =
        1 + ((n : ℝ) - 2) / (n : ℝ) ^ 2 by field_simp [hn_pos.ne']; ring]
      linarith [div_nonneg (by linarith : 0 ≤ (n : ℝ) - 2) (sq_nonneg (n : ℝ))]
    calc Real.log (βP * βQ)
        ≤ Real.log (βP * βP) := Real.log_le_log (mul_pos hβP hβQ)
            (mul_le_mul_of_nonneg_left hβQ_le hβP.le)
      _ = 2 * Real.log (1 + 2 / (n : ℝ)) := by
            rw [Real.log_mul hβP.ne' hβP.ne']; dsimp [βP]; ring
      _ ≤ 2 * (2 / (n : ℝ)) := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (n : ℝ))]
      _ = 4 / (n : ℝ) := by ring
  calc klDiv P₁ P₀
      ≤ (∑ _i : Fin ℓ, ENNReal.ofReal (8 * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2)) +
          ENNReal.ofReal (4 / (n : ℝ)) := hkl1.trans
            (add_le_add (Finset.sum_le_sum fun _ _ ↦ hchi_le) (ENNReal.ofReal_le_ofReal hlog_le))
    _ = ENNReal.ofReal (8 * (ℓ : ℝ) * t ^ 2 / σ ^ 4 * ‖θ₀ - θ₁‖ ^ 2 + 4 / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

private lemma klDiv_fixedSignSampleMeasure {ℓ d : ℕ} (r : Fin ℓ → Bool)
    (θ₀ θ₁ : EuclideanSpace ℝ (Fin d)) :
    klDiv (fixedSignSampleMeasure r θ₁) (fixedSignSampleMeasure r θ₀) =
      ENNReal.ofReal (((ℓ : ℝ) / 2) * ‖θ₀ - θ₁‖ ^ 2) := by
  rw [fixedSignSampleMeasure, fixedSignSampleMeasure, klDiv_pi_eq_sum]
  have hcoord : ∀ j : Fin ℓ,
      klDiv (multivariateGaussian (signVal (r j) • θ₁) ((1 ^ 2 : ℝ) • 1))
        (multivariateGaussian (signVal (r j) • θ₀) ((1 ^ 2 : ℝ) • 1)) =
        ENNReal.ofReal (2⁻¹ * ‖θ₀ - θ₁‖ ^ 2) := fun j ↦ by
    rw [one_pow, one_smul, klDiv_multivariateGaussian_same_cov _ _ Matrix.PosDef.one,
      inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, ← smul_sub, norm_smul, norm_signVal, one_mul]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast ℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]
  congr 1; ring

/-- Gaussian location model KL upper bound for the Gaussian-Markov observation law: revealing all
latent signs `S₁^n` gives `klDiv (P_θ₁) (P_θ₀) ≤ ENNReal.ofReal ((n / 2) * ‖θ₀ - θ₁‖ ^ 2)`. -/
theorem klDiv_gaussianMarkovMeasure_le_glm {n d : ℕ} {δ : ℝ}
    (θ₀ θ₁ : EuclideanSpace ℝ (Fin d)) :
    klDiv (gaussianMarkovMeasure n d δ θ₁) (gaussianMarkovMeasure n d δ θ₀) ≤
      ENNReal.ofReal (((n : ℝ) / 2) * ‖θ₀ - θ₁‖ ^ 2) := by
  let κ : EuclideanSpace ℝ (Fin d) → Kernel (Fin n → Bool) (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun θ ↦ ⟨fun r ↦ fixedSignSampleMeasure r θ, .of_discrete⟩
  have hmk : ∀ θ, IsMarkovKernel (κ θ) := fun θ ↦ ⟨fun r ↦ by dsimp [κ]; infer_instance⟩
  let ν := (markovSignMeasure n δ).map tailPath
  have hcomp : ∀ θ, gaussianMarkovMeasure n d δ θ = (κ θ) ∘ₘ ν := fun θ ↦ by
    rw [gaussianMarkovMeasure_eq_sum_tailPath θ]; ext A hA
    rw [Measure.bind_apply hA (κ θ).aemeasurable, lintegral_fintype, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_apply, smul_eq_mul, mul_comm, markovTailProb_def,
      ofReal_measureReal (measure_ne_top ν {r})]; rfl
  have _ := hmk θ₁; have _ := hmk θ₀
  rw [hcomp θ₁, hcomp θ₀]
  refine (klDiv_comp_same_le_lintegral (μ := ν) (κ := κ θ₁) (η := κ θ₀)).trans ?_
  have hpt : ∀ r : Fin n → Bool, klDiv (κ θ₁ r) (κ θ₀ r) =
      ENNReal.ofReal (((n : ℝ) / 2) * ‖θ₀ - θ₁‖ ^ 2) := fun r ↦ klDiv_fixedSignSampleMeasure r θ₀ θ₁
  simp_rw [hpt, lintegral_const, measure_univ, mul_one]; exact le_rfl

end ReducedAndGLM

/-! ### 2. Constant-Sign Run KL Bound via Sufficient-Statistic Data Processing -/

section ConstantSignRun

private noncomputable def constSignRunMeasure (α : Type*) [Fintype α] {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (α → EuclideanSpace ℝ (Fin d)) :=
  (1 / 2 : ℝ≥0∞) • Measure.pi (fun _ : α ↦
      multivariateGaussian θ ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) +
    (1 / 2 : ℝ≥0∞) • Measure.pi (fun _ : α ↦
      multivariateGaussian (-θ) ((1 ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))

private instance (α : Type*) [Fintype α] {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (constSignRunMeasure α θ) where
  measure_univ := by
    simp only [constSignRunMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private def toFlatEuclidean {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (m * d)) :=
  WithLp.toLp 2 fun k ↦ (x (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2

private def fromFlatEuclidean {m d : ℕ} (h : EuclideanSpace ℝ (Fin (m * d))) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ h.ofLp (finProdFinEquiv (j, i))

private lemma measurable_toFlatEuclidean (m d : ℕ) :
    Measurable (toFlatEuclidean (m := m) (d := d)) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun k ↦
    (measurable_pi_apply (finProdFinEquiv.symm k).2).comp
      ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply (finProdFinEquiv.symm k).1)))

private lemma measurable_fromFlatEuclidean (m d : ℕ) :
    Measurable (fromFlatEuclidean (m := m) (d := d)) :=
  Measurable.of_eval fun j ↦ (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    (measurable_pi_apply (finProdFinEquiv (j, i))).comp (WithLp.measurable_ofLp 2 _))

private lemma inner_toFlatEuclidean {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin (m * d))) :
    ⟪toFlatEuclidean x, h⟫ = ∑ j : Fin m, ⟪x j, fromFlatEuclidean h j⟫ := by
  simp only [PiLp.inner_apply, toFlatEuclidean, fromFlatEuclidean]
  rw [← Equiv.sum_comp finProdFinEquiv (fun k ↦
    ⟪(x (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2, h.ofLp k⟫)]
  simp only [Equiv.symm_apply_apply]
  exact Fintype.sum_prod_type fun p ↦ ⟪(x p.1).ofLp p.2, h.ofLp (finProdFinEquiv p)⟫

private lemma measurable_sufficientStatMap (m d : ℕ) :
    Measurable (fun yg : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      fun j : Fin m ↦ (Real.sqrt (m : ℝ))⁻¹ • yg.1 +
        (yg.2 j - (m : ℝ)⁻¹ • ∑ i : Fin m, yg.2 i)) := by
  have hc : Continuous (fun yg : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      fun j : Fin m ↦ (Real.sqrt (m : ℝ))⁻¹ • yg.1 +
        (yg.2 j - (m : ℝ)⁻¹ • ∑ i : Fin m, yg.2 i)) := by fun_prop
  exact hc.measurable

private lemma sufficientStat_noise_reconstruction_fin {m d : ℕ} (hm : 1 ≤ m) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianNoiseMeasure m d)).map
      (fun wg : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        fun j : Fin m ↦ (Real.sqrt (m : ℝ))⁻¹ • wg.1 +
          (wg.2 j - (m : ℝ)⁻¹ • ∑ i : Fin m, wg.2 i)) =
      stdGaussianNoiseMeasure m d := by
  set mr : ℝ := (m : ℝ)
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let γ_m := stdGaussianNoiseMeasure m d
  have hm_pos : 0 < mr := by dsimp [mr]; exact_mod_cast hm
  have hsqrt_ne : Real.sqrt mr ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  let Z : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) →
      (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun wg j ↦ (Real.sqrt mr)⁻¹ • wg.1 + (wg.2 j - mr⁻¹ • ∑ i : Fin m, wg.2 i)
  have hZ_meas : Measurable Z := measurable_sufficientStatMap m d
  have hm_to := measurable_toFlatEuclidean m d
  have hm_from := measurable_fromFlatEuclidean m d
  change (γ.prod γ_m).map Z = γ_m
  suffices heq : ((γ.prod γ_m).map Z).map toFlatEuclidean = γ_m.map toFlatEuclidean by
    have hinv : fromFlatEuclidean ∘ (toFlatEuclidean (m := m) (d := d)) = id := by
      ext x j i; simp only [Function.comp_apply, fromFlatEuclidean, toFlatEuclidean,
        Equiv.symm_apply_apply]; rfl
    have h1 : (((γ.prod γ_m).map Z).map toFlatEuclidean).map fromFlatEuclidean =
        (γ.prod γ_m).map Z := by rw [Measure.map_map hm_from hm_to, hinv, Measure.map_id]
    have h2 : (γ_m.map toFlatEuclidean).map fromFlatEuclidean = γ_m := by
      rw [Measure.map_map hm_from hm_to, hinv, Measure.map_id]
    exact h1.symm.trans ((congrArg (Measure.map fromFlatEuclidean) heq).trans h2)
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin (m * d)))
  ext h; set t : Fin m → EuclideanSpace ℝ (Fin d) := fromFlatEuclidean h
  set tbar : EuclideanSpace ℝ (Fin d) := mr⁻¹ • ∑ j : Fin m, t j
  have hsum_t : ∑ j : Fin m, t j = mr • tbar := by
    dsimp [tbar]; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hcexp_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (m * d)) ↦
      Complex.exp ((⟪x, h⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  rw [Measure.map_map hm_to hZ_meas, charFun_apply, charFun_apply,
    integral_map (hm_to.comp hZ_meas).aemeasurable hcexp_cont.aestronglyMeasurable,
    integral_map hm_to.aemeasurable hcexp_cont.aestronglyMeasurable]
  have hrhs_pt : ∀ g : Fin m → EuclideanSpace ℝ (Fin d),
      Complex.exp ((⟪toFlatEuclidean g, h⟫ : ℂ) * Complex.I) =
        ∏ j : Fin m, Complex.exp ((⟪g j, t j⟫ : ℂ) * Complex.I) := fun g ↦ by
    rw [inner_toFlatEuclidean, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [Function.comp_apply, hrhs_pt]
  have hrhs : ∫ g, (∏ j : Fin m, Complex.exp ((⟪g j, t j⟫ : ℂ) * Complex.I)) ∂γ_m =
      Complex.exp ((-((∑ j : Fin m, ‖t j‖ ^ 2 : ℝ) : ℂ)) / 2) := by
    dsimp [γ_m]; rw [stdGaussianNoiseMeasure_def,
      integral_fintype_prod_eq_prod (f := fun j x ↦ Complex.exp ((⟪x, t j⟫ : ℂ) * Complex.I))]
    simp_rw [← charFun_apply, charFun_stdGaussian]; rw [← Complex.exp_sum]; congr 1; push_cast
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hrhs]
  have hinner_Z : ∀ wg : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)),
      (∑ j : Fin m, ⟪Z wg j, t j⟫) =
        ⟪wg.1, Real.sqrt mr • tbar⟫ + ∑ i : Fin m, ⟪wg.2 i, t i - tbar⟫ := fun wg ↦ by
    have h1 : ∑ j : Fin m, ⟪(Real.sqrt mr)⁻¹ • wg.1, t j⟫ = ⟪wg.1, Real.sqrt mr • tbar⟫ := by
      simp_rw [real_inner_smul_left, ← Finset.mul_sum, ← inner_sum, hsum_t,
        real_inner_smul_right, ← mul_assoc]
      congr 1
      calc (Real.sqrt mr)⁻¹ * mr = (Real.sqrt mr)⁻¹ * (Real.sqrt mr * Real.sqrt mr) := by
            rw [Real.mul_self_sqrt hm_pos.le]
        _ = Real.sqrt mr := inv_mul_cancel_left₀ hsqrt_ne _
    have h2 : ∑ j : Fin m, ⟪mr⁻¹ • ∑ i : Fin m, wg.2 i, t j⟫ = ∑ i : Fin m, ⟪wg.2 i, tbar⟫ := by
      simp_rw [real_inner_smul_left, ← Finset.mul_sum, ← inner_sum, ← real_inner_smul_right,
        sum_inner]; rfl
    calc ∑ j : Fin m, ⟪Z wg j, t j⟫
        = (∑ j : Fin m, ⟪(Real.sqrt mr)⁻¹ • wg.1, t j⟫) +
            ((∑ j : Fin m, ⟪wg.2 j, t j⟫) - ∑ j : Fin m, ⟪mr⁻¹ • ∑ i : Fin m, wg.2 i, t j⟫) := by
            simp_rw [Z, inner_add_left, inner_sub_left, Finset.sum_add_distrib,
              Finset.sum_sub_distrib]
      _ = ⟪wg.1, Real.sqrt mr • tbar⟫ + ∑ i : Fin m, ⟪wg.2 i, t i - tbar⟫ := by
            rw [h1, h2, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm
  have hlhs_congr : (fun wg ↦ ∏ j : Fin m, Complex.exp ((⟪Z wg j, t j⟫ : ℂ) * Complex.I)) =
      fun wg : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
        Complex.exp ((⟪wg.1, Real.sqrt mr • tbar⟫ : ℂ) * Complex.I) *
          ∏ i : Fin m, Complex.exp ((⟪wg.2 i, t i - tbar⟫ : ℂ) * Complex.I) := by
    ext wg; rw [← hrhs_pt (Z wg), inner_toFlatEuclidean, hinner_Z, Complex.ofReal_add,
      add_mul, Complex.exp_add, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hlhs_congr, integral_prod_mul (μ := γ) (ν := γ_m)
    (f := fun x ↦ Complex.exp ((⟪x, Real.sqrt mr • tbar⟫ : ℂ) * Complex.I))
    (g := fun y ↦ ∏ i : Fin m, Complex.exp ((⟪y i, t i - tbar⟫ : ℂ) * Complex.I))]
  dsimp [γ, γ_m]; rw [stdGaussianNoiseMeasure_def,
    integral_fintype_prod_eq_prod (f := fun i x ↦ Complex.exp ((⟪x, t i - tbar⟫ : ℂ) * Complex.I))]
  simp_rw [← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
  have hpyth : ‖Real.sqrt mr • tbar‖ ^ 2 + ∑ i : Fin m, ‖t i - tbar‖ ^ 2 =
      ∑ i : Fin m, ‖t i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg mr), mul_pow, Real.sq_sqrt hm_pos.le]
    simp_rw [norm_sub_sq_real _ tbar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← sum_inner, hsum_t, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp [mr]; ring
  rw [← hpyth]; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]; ring

private lemma klDiv_constSignRunMeasure_fin_le {m d : ℕ} {t : ℝ}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)} (hθ₀ : ‖θ₀‖ = t) (hθ₁ : ‖θ₁‖ = t) :
    klDiv (constSignRunMeasure (Fin m) θ₁) (constSignRunMeasure (Fin m) θ₀) ≤
      ENNReal.ofReal (8 * (m : ℝ) ^ 2 * t ^ 2 * ‖θ₀ - θ₁‖ ^ 2) := by
  have ht0 : 0 ≤ t := hθ₀ ▸ norm_nonneg θ₀
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [probabilityMeasure_eq_of_subsingleton (constSignRunMeasure (Fin 0) θ₁)
      (constSignRunMeasure (Fin 0) θ₀), klDiv_self]; simp
  · set mr : ℝ := (m : ℝ)
    have hm_real_pos : 0 < mr := by dsimp [mr]; exact_mod_cast hm_pos
    rcases le_or_gt (mr * t ^ 2) 1 with hsmall | hlarge
    · let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
      let γ_m := stdGaussianNoiseMeasure m d
      let T : EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) →
          (Fin m → EuclideanSpace ℝ (Fin d)) :=
        fun yg j ↦ (Real.sqrt mr)⁻¹ • yg.1 + (yg.2 j - mr⁻¹ • ∑ i : Fin m, yg.2 i)
      have hT_meas : Measurable T := measurable_sufficientStatMap m d
      have hT_comp : ∀ b : Bool, ∀ θ : EuclideanSpace ℝ (Fin d),
          ((multivariateGaussian (Real.sqrt mr • (signVal b • θ)) ((1 ^ 2 : ℝ) • 1)).prod
            γ_m).map T = fixedSignSampleMeasure (fun _ : Fin m ↦ b) θ := fun b θ ↦ by
        set v := signVal b • θ
        rw [← shift_stdGaussian_eq (Real.sqrt mr • v),
          show ((γ.map (fun w ↦ Real.sqrt mr • v + w)).prod γ_m) =
            (γ.prod γ_m).map (Prod.map (fun w ↦ Real.sqrt mr • v + w) id) by
            simpa only [Measure.map_id] using
              Measure.map_prod_map γ γ_m (measurable_const_add (Real.sqrt mr • v)) measurable_id,
          Measure.map_map hT_meas ((measurable_const_add _).prodMap measurable_id)]
        have hcomp_eq : T ∘ Prod.map (fun w ↦ Real.sqrt mr • v + w) id =
            (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ fun j : Fin m ↦ v + z j) ∘ T := by
          ext wg j : 2; dsimp [T]
          rw [smul_add, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hm_real_pos).ne', one_smul,
            add_assoc]
        have hm_v : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ fun j ↦ v + z j) :=
          (continuous_pi fun j ↦ continuous_const.add (continuous_apply j)).measurable
        rw [hcomp_eq, ← Measure.map_map hm_v hT_meas,
          sufficientStat_noise_reconstruction_fin hm_pos, stdGaussianNoiseMeasure_def,
          fixedSignSampleMeasure, Measure.pi_map_pi fun _ ↦ (measurable_const_add v).aemeasurable]
        congr 1; funext _; exact shift_stdGaussian_eq v
      have hT_mix : ∀ θ : EuclideanSpace ℝ (Fin d),
          ((balancedGaussianMixture d 1 (Real.sqrt mr • θ)).prod γ_m).map T =
            constSignRunMeasure (Fin m) θ := fun θ ↦ by
        have hadd_prod : ((balancedGaussianMixture d 1 (Real.sqrt mr • θ)).prod γ_m) =
            (1 / 2 : ℝ≥0∞) •
              ((multivariateGaussian (Real.sqrt mr • θ) ((1 ^ 2 : ℝ) • 1)).prod γ_m) +
            (1 / 2 : ℝ≥0∞) •
              ((multivariateGaussian (-(Real.sqrt mr • θ)) ((1 ^ 2 : ℝ) • 1)).prod γ_m) := by
          ext A hA; rw [balancedGaussianMixture_def, Measure.prod_apply hA, add_apply, smul_apply,
            smul_apply, Measure.prod_apply hA, Measure.prod_apply hA, lintegral_add_measure,
            lintegral_smul_measure, lintegral_smul_measure]
        have hp_t := hT_comp true θ; simp only [signVal_true, one_smul] at hp_t
        have hp_f := hT_comp false θ; simp only [signVal_false, neg_one_smul, smul_neg] at hp_f
        rw [hadd_prod]; ext A hA
        rw [Measure.map_apply hT_meas hA, add_apply, smul_apply, smul_apply,
          ← Measure.map_apply hT_meas hA, ← Measure.map_apply hT_meas hA, hp_t, hp_f]
        simp only [constSignRunMeasure, fixedSignSampleMeasure, signVal_true, one_smul,
          signVal_false, neg_one_smul, add_apply, smul_apply]
      have hrt_le : Real.sqrt mr * t ≤ 1 := by
        have hsq : (Real.sqrt mr * t) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm_real_pos.le, one_pow]; exact hsmall
        nlinarith [Real.sqrt_nonneg mr]
      have hchi := lem12_chiSqDiv_balancedGaussianMixture_le (d := d) (σ := 1)
        (t := Real.sqrt mr * t) (θ₀ := Real.sqrt mr • θ₀) (θ₁ := Real.sqrt mr • θ₁)
        one_pos (mul_nonneg (Real.sqrt_nonneg mr) ht0) hrt_le
        (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg mr), hθ₀])
        (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg mr), hθ₁])
      rw [← hT_mix θ₁, ← hT_mix θ₀]; refine (klDiv_map_le _ _ hT_meas).trans ?_
      rw [TauCeti.klDiv_prod_prod, klDiv_self, add_zero]
      refine ((klDiv_le_chiSqDiv _ _).trans hchi).trans_eq ?_
      congr 1
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg mr), mul_pow, mul_pow,
        Real.sq_sqrt hm_real_pos.le]; ring
    · have hsmul_eq : ∀ θ : EuclideanSpace ℝ (Fin d), constSignRunMeasure (Fin m) θ =
          (2⁻¹ : ℝ≥0) • fixedSignSampleMeasure (fun _ : Fin m ↦ true) θ +
            (2⁻¹ : ℝ≥0) • fixedSignSampleMeasure (fun _ : Fin m ↦ false) θ := fun θ ↦ by
        ext A _; simp only [constSignRunMeasure, fixedSignSampleMeasure, signVal_true, one_smul,
          signVal_false, neg_one_smul, add_apply, smul_apply, smul_eq_mul]
        congr 2 <;> norm_num
      rw [hsmul_eq θ₁, hsmul_eq θ₀]
      have hconv := InformationTheory.klDiv_smul_add_smul_le_add
        (μ₁ := fixedSignSampleMeasure (fun _ : Fin m ↦ true) θ₁)
        (μ₂ := fixedSignSampleMeasure (fun _ : Fin m ↦ false) θ₁)
        (ν₁ := fixedSignSampleMeasure (fun _ : Fin m ↦ true) θ₀)
        (ν₂ := fixedSignSampleMeasure (fun _ : Fin m ↦ false) θ₀)
        (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num)
      refine hconv.trans ?_
      rw [klDiv_fixedSignSampleMeasure, klDiv_fixedSignSampleMeasure,
        show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : mr / 2 ≤ 8 * mr ^ 2 * t ^ 2 := by dsimp [mr] at hm_real_pos hlarge ⊢; nlinarith
      dsimp [mr] at h1; linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖θ₀ - θ₁‖)]

private lemma klDiv_constSignRunMeasure_le (α : Type*) [Fintype α] {d : ℕ} {t : ℝ}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)} (hθ₀ : ‖θ₀‖ = t) (hθ₁ : ‖θ₁‖ = t) :
    klDiv (constSignRunMeasure α θ₁) (constSignRunMeasure α θ₀) ≤
      ENNReal.ofReal (8 * (Fintype.card α : ℝ) ^ 2 * t ^ 2 * ‖θ₀ - θ₁‖ ^ 2) := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eMeas := MeasurableEquiv.piCongrLeft (fun _ : α ↦ EuclideanSpace ℝ (Fin d)) e
  have hmap : ∀ θ : EuclideanSpace ℝ (Fin d),
      (constSignRunMeasure (Fin (Fintype.card α)) θ).map eMeas = constSignRunMeasure α θ :=
    fun θ ↦ by
      have hp : ∀ v : EuclideanSpace ℝ (Fin d),
          (Measure.pi fun _ : Fin (Fintype.card α) ↦
            multivariateGaussian v ((1 ^ 2 : ℝ) • 1)).map eMeas =
            Measure.pi fun _ : α ↦ multivariateGaussian v ((1 ^ 2 : ℝ) • 1) := fun v ↦
        (measurePreserving_piCongrLeft
          (fun _ : α ↦ multivariateGaussian v ((1 ^ 2 : ℝ) • 1)) e).map_eq
      ext A hA; rw [Measure.map_apply eMeas.measurable hA, constSignRunMeasure, add_apply,
        smul_apply, smul_apply, ← Measure.map_apply eMeas.measurable hA,
        ← Measure.map_apply eMeas.measurable hA, hp θ, hp (-θ), constSignRunMeasure, add_apply,
        smul_apply, smul_apply]
  rw [← hmap θ₁, ← hmap θ₀, klDiv_map_measurableEquiv]
  exact klDiv_constSignRunMeasure_fin_le hθ₀ hθ₁

end ConstantSignRun

/-! ### 3. Exact Doeblin Regeneration Chain and KL Upper Bound -/

section DoeblinKL

private noncomputable def localBern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

private instance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (localBern p hp0 hp1) := by dsimp [localBern]; infer_instance

private lemma localBern_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    localBern p hp0 hp1 {true} = ENNReal.ofReal p := by
  rw [localBern, bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private lemma localBern_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    localBern p hp0 hp1 {false} = ENNReal.ofReal (1 - p) := by
  rw [localBern, bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by decide) (Set.mem_singleton false),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

private lemma measure_eq_of_singleton {α : Type*} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ ν : Measure α)
    (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ := Fintype.ofFinite α
  ext A _
  rw [show A = ⋃ x ∈ (Finset.univ.filter (· ∈ A)), ({x} : Set α) by ext x; simp,
    measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete),
    measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private def doeblinLeader : ∀ {n : ℕ}, (Fin n → Bool) → Fin (n + 1) → Fin (n + 1)
  | 0, _, _ => 0
  | m + 1, r, j => Fin.lastCases
      (if r (Fin.last m) then Fin.last (m + 1)
       else (doeblinLeader (fun i : Fin m ↦ r i.castSucc) (Fin.last m)).castSucc)
      (fun i ↦ (doeblinLeader (fun k : Fin m ↦ r k.castSucc) i).castSucc) j

private lemma doeblinLeader_zero {n : ℕ} (r : Fin n → Bool) : doeblinLeader r 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [doeblinLeader]
    rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.lastCases_castSucc,
      ih (fun k ↦ r k.castSucc)]

private lemma doeblinLeader_succ {n : ℕ} (r : Fin n → Bool) (i : Fin n) :
    doeblinLeader r i.succ = if r i then i.succ else doeblinLeader r i.castSucc := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rcases i.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
    · simp only [doeblinLeader, ← Fin.castSucc_succ, Fin.lastCases_castSucc]
      rw [ih (fun j ↦ r j.castSucc) k]; split_ifs <;> rfl
    · simp only [doeblinLeader, Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]

private lemma doeblinLeader_le {n : ℕ} (r : Fin n → Bool) (j : Fin (n + 1)) :
    doeblinLeader r j ≤ j := by
  induction j using Fin.induction with
  | zero => rw [doeblinLeader_zero]
  | succ i ih =>
    rw [doeblinLeader_succ]; split_ifs
    · exact le_rfl
    · exact ih.trans i.castSucc_le_succ

private lemma doeblinLeader_eq_iff {n : ℕ} (r : Fin n → Bool) {j₁ j₂ : Fin (n + 1)}
    (hj : j₁ ≤ j₂) : doeblinLeader r j₁ = doeblinLeader r j₂ ↔
      ∀ i : Fin n, j₁.val ≤ i.val → i.val < j₂.val → r i = false := by
  induction j₂ using Fin.induction with
  | zero => have hj0 : j₁ = 0 := Fin.le_zero_iff.mp hj; subst hj0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simp only [true_iff]; intro i h1 h2; omega
    · have hj_le : j₁ ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      rw [doeblinLeader_succ]; cases hrk : r k
      · simp only [Bool.false_eq_true, ↓reduceIte, ih hj_le]
        refine ⟨fun hall i hi1 hi2 ↦ ?_,
          fun hall i hi1 hi2 ↦ hall i hi1 (Nat.lt_succ_of_lt hi2)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt_k | heq_k
        · exact hall i hi1 hlt_k
        · exact Fin.ext heq_k ▸ hrk
      · simp only [↓reduceIte]; refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
        · have hle := (doeblinLeader_le r j₁).trans hj_le
          rw [heq] at hle; exact absurd hle (not_le.mpr k.castSucc_lt_succ)
        · have hk_false := hall k hj_le (Nat.lt_succ_self k.val)
          rw [hrk] at hk_false; cases hk_false

private def doeblinChain {n : ℕ} (r : Fin n → Bool) (u : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool := fun j ↦ u (doeblinLeader r j)

private lemma doeblinChain_map_eq_markovSignMeasure (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ((Measure.pi fun _ : Fin n ↦ localBern (2 * δ) (by linarith) (by linarith)).prod
      (Measure.pi fun _ : Fin (n + 1) ↦ localBern (1 / 2) (by norm_num) (by norm_num))).map
        (fun ru ↦ doeblinChain ru.1 ru.2) = markovSignMeasure n δ := by
  have h2δ0 : 0 ≤ 2 * δ := by linarith
  have h2δ1 : 2 * δ ≤ 1 := by linarith
  have hhalf : ∀ b : Bool,
      localBern (1 / 2) (by norm_num) (by norm_num) {b} = ENNReal.ofReal (1 / 2) := by
    rintro (_ | _)
    · rw [localBern_false (by norm_num) (by norm_num)]; norm_num
    · exact localBern_true (by norm_num) (by norm_num)
  refine measure_eq_of_singleton _ _ fun s ↦ ?_
  rw [markovSignMeasure_singleton hδ0 (by linarith) s,
    Measure.map_apply .of_discrete (measurableSet_singleton s)]
  let cylSet : (Fin n → Bool) → Set (Fin (n + 1) → Bool) := fun r ↦ Set.univ.pi fun j ↦
    if h : j.val = 0 then {s 0} else if r ⟨j.val - 1, by omega⟩ then {s j}
    else if s j = s ⟨j.val - 1, by omega⟩ then Set.univ else ∅
  have hpre : (fun ru : (Fin n → Bool) × (Fin (n + 1) → Bool) ↦ doeblinChain ru.1 ru.2) ⁻¹' {s} =
      ⋃ r : Fin n → Bool, {r} ×ˢ cylSet r := by
    ext ⟨r, u⟩; simp only [cylSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun h ↦ ⟨r, rfl, fun j ↦ ?_⟩, ?_⟩
    · by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0
        simp only [Fin.val_zero, ↓reduceDIte, Set.mem_singleton_iff, ← h]
        simp [doeblinChain, doeblinLeader_zero]
      · simp only [hj, ↓reduceDIte]
        let i : Fin n := ⟨j.val - 1, by omega⟩
        have hjs : j = i.succ := Fin.ext (by dsimp [i]; omega)
        have hstep : doeblinChain r u i.succ =
            if r i then u i.succ else doeblinChain r u i.castSucc := by
          simp only [doeblinChain, doeblinLeader_succ]; split_ifs <;> rfl
        rw [h, ← hjs] at hstep; by_cases hri : r i = true
        · simp only [i, hri, ↓reduceIte, Set.mem_singleton_iff]; simpa [hri, hjs] using hstep.symm
        · have hrf : r i = false := Bool.eq_false_iff.mpr hri
          have hcast : (i.castSucc : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ := rfl
          simp only [i, hrf, Bool.false_eq_true, ↓reduceIte]
          rw [hrf] at hstep; simp only [Bool.false_eq_true, ↓reduceIte, hcast] at hstep
          simp [hstep]
    · rintro ⟨_, rfl, hu⟩; ext j; induction j using Fin.induction with
      | zero => simpa [doeblinChain, doeblinLeader_zero] using hu 0
      | succ i ih =>
        have hstep : doeblinChain r u i.succ =
            if r i then u i.succ else doeblinChain r u i.castSucc := by
          simp only [doeblinChain, doeblinLeader_succ]; split_ifs <;> rfl
        rw [hstep, ih]; have huj := hu i.succ
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at huj
        by_cases hri : r i = true
        · simp only [hri, ↓reduceIte] at huj ⊢; exact huj
        · have hrf : r i = false := Bool.eq_false_iff.mpr hri
          simp only [hrf, Bool.false_eq_true, ↓reduceIte] at huj ⊢
          change u i.succ ∈ if s i.succ = s i.castSucc then Set.univ else ∅ at huj
          split_ifs at huj with heq
          · exact heq.symm
          · exact False.elim huj
  have hdisj : Pairwise fun r₁ r₂ : Fin n → Bool ↦ Disjoint ({r₁} ×ˢ cylSet r₁)
      ({r₂} ×ˢ cylSet r₂) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [hpre, measure_iUnion hdisj (fun _ ↦ .of_discrete), tsum_fintype]
  have hterm : ∀ r : Fin n → Bool,
      ((Measure.pi fun _ : Fin n ↦ localBern (2 * δ) h2δ0 h2δ1).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ localBern (1 / 2) (by norm_num) (by norm_num)))
        ({r} ×ˢ cylSet r) = ENNReal.ofReal (1 / 2) *
        ∏ i : Fin n, ((if r i then ENNReal.ofReal (2 * δ) else ENNReal.ofReal (1 - 2 * δ)) *
          (if r i then ENNReal.ofReal (1 / 2) else if s i.succ = s i.castSucc then 1 else 0)) :=
    fun r ↦ by
      dsimp only [cylSet]
      rw [Measure.prod_prod, show ({r} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {r i}) by
        ext x; simp [funext_iff], Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, hhalf (s 0), Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [← mul_assoc, mul_comm (∏ i : Fin n, localBern (2 * δ) h2δ0 h2δ1 {r i}), mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      · cases r i
        · exact localBern_false h2δ0 h2δ1
        · exact localBern_true h2δ0 h2δ1
      · cases r i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change localBern (1 / 2) _ _ (if s i.succ = s i.castSucc then Set.univ else ∅) =
            if s i.succ = s i.castSucc then 1 else 0
          split_ifs
          · exact measure_univ
          · exact measure_empty
        · simp only [↓reduceIte]; exact hhalf (s i.succ)
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    (if b then ENNReal.ofReal (2 * δ) else ENNReal.ofReal (1 - 2 * δ)) *
      (if b then ENNReal.ofReal (1 / 2) else if s i.succ = s i.castSucc then 1 else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with heq
  · rw [mul_one, ← ENNReal.ofReal_mul h2δ0, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · rw [mul_zero, add_zero, ← ENNReal.ofReal_mul h2δ0]; congr 1; ring

private abbrev doeblinFiber {n : ℕ} (r : Fin n → Bool) (k : Fin (n + 1)) :=
  {j : Fin n // doeblinLeader r j.succ = k}

private def doeblinFiberEquiv {n : ℕ} (r : Fin n → Bool) (E : Type*) [MeasurableSpace E] :
    (Fin n → E) ≃ᵐ ((k : Fin (n + 1)) → doeblinFiber r k → E) where
  toFun x k j := x j.1
  invFun y j := y (doeblinLeader r j.succ) ⟨j, rfl⟩
  left_inv x := by ext j; rfl
  right_inv y := by ext k ⟨j, hj⟩; subst hj; rfl
  measurable_toFun :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  measurable_invFun := Measurable.of_eval fun j ↦
    (measurable_pi_apply (⟨j, rfl⟩ : doeblinFiber r (doeblinLeader r j.succ))).comp
      (measurable_pi_apply (doeblinLeader r j.succ))

private lemma sum_range_pow_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, q ^ k) ≤ 1 / (1 - q) := by
  have hsub : 0 < 1 - q := by linarith
  induction m with
  | zero => positivity
  | succ m ih =>
    rw [Finset.sum_range_succ']
    calc (∑ k ∈ Finset.range m, q ^ (k + 1)) + q ^ 0
        = 1 + q * ∑ k ∈ Finset.range m, q ^ k := by
          simp_rw [pow_succ', ← Finset.mul_sum, pow_zero, add_comm]
      _ ≤ 1 + q * (1 / (1 - q)) := add_le_add_right (mul_le_mul_of_nonneg_left ih hq0) 1
      _ = 1 / (1 - q) := by field_simp [hsub.ne']; ring

private lemma expected_sum_sq_doeblinFiber_le {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫⁻ r, ENNReal.ofReal
        (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ localBern (2 * δ) (by linarith) (by linarith)) ≤
      ENNReal.ofReal ((n : ℝ) / δ) := by
  let μR := Measure.pi fun _ : Fin n ↦ localBern (2 * δ) (by linarith) (by linarith)
  have h2δ0 : 0 ≤ 2 * δ := by linarith
  have h2δ1 : 2 * δ ≤ 1 := by linarith
  set q : ℝ := 1 - 2 * δ
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hsq_eq : ∀ r : Fin n → Bool,
      (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (if doeblinLeader r j₁.succ = doeblinLeader r j₂.succ then (1 : ℝ) else 0) := fun r ↦ by
    have hcard : ∀ k : Fin (n + 1),
        (Fintype.card (doeblinFiber r k) : ℝ) =
          ∑ j : Fin n, if doeblinLeader r j.succ = k then (1 : ℝ) else 0 := fun k ↦ by
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    simp_rw [hcard, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hsum_k : ∑ k : Fin (n + 1),
        (if doeblinLeader r j₁.succ = k then (1 : ℝ) else 0) *
          (if doeblinLeader r j₂.succ = k then 1 else 0) =
        ∑ k : Fin (n + 1),
          if k = doeblinLeader r j₁.succ then
            (if doeblinLeader r j₁.succ = doeblinLeader r j₂.succ then (1 : ℝ) else 0)
          else 0 := Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k = doeblinLeader r j₁.succ
      · subst hk
        by_cases h12 : doeblinLeader r j₁.succ = doeblinLeader r j₂.succ <;> simp [h12, eq_comm]
      · simp [hk, Ne.symm hk]
    rw [hsum_k, Finset.sum_ite_eq']; simp
  have hprob_pair : ∀ {j₁ j₂ : Fin n}, j₁ ≤ j₂ →
      μR {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} ≤
        ENNReal.ofReal (q ^ (j₂.val - j₁.val)) := by
    intro j₁ j₂ hj
    let p : Fin n → Prop := fun i ↦ j₁.succ.val ≤ i.val ∧ i.val < j₂.succ.val
    have hset : {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} =
        Set.univ.pi (fun i : Fin n ↦ if p i then {false} else Set.univ) := by
      ext r
      simp only [Set.mem_ofPred_eq, doeblinLeader_eq_iff r (Fin.succ_le_succ_iff.mpr hj),
        Set.mem_univ_pi]
      refine ⟨fun hall i ↦ ?_, fun hall i hi1 hi2 ↦ ?_⟩
      · split_ifs with hp
        · exact Set.mem_singleton_iff.mpr (hall i hp.1 hp.2)
        · trivial
      · have hm := hall i; have hp : p i := ⟨hi1, hi2⟩; simpa [hp] using hm
    rw [hset, Measure.pi_pi]
    have hfac : ∀ i : Fin n,
        localBern (2 * δ) h2δ0 h2δ1 (if p i then {false} else Set.univ) =
          if p i then ENNReal.ofReal q else 1 := fun i ↦ by
      split_ifs
      · exact localBern_false h2δ0 h2δ1
      · exact measure_univ
    simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← ENNReal.ofReal_pow hq0]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq0 hq1.le ?_)
    let ψ : Fin (j₂.val - j₁.val) → {i : Fin n // p i} :=
      fun k ↦ ⟨⟨j₁.val + 1 + k.val, by omega⟩, ⟨by simp, by simp; omega⟩⟩
    have hψ : Function.Injective ψ := fun a b hab ↦ by
      ext; have := congrArg (fun x ↦ x.1.val) hab; dsimp [ψ] at this; omega
    have hcard_le := Fintype.card_le_of_injective ψ hψ
    rw [Fintype.card_fin, Fintype.card_subtype] at hcard_le
    exact hcard_le
  have hprob_symm : ∀ j₁ j₂ : Fin n,
      μR {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} ≤
        ENNReal.ofReal (q ^ (max j₁.val j₂.val - min j₁.val j₂.val)) := fun j₁ j₂ ↦ by
    rcases le_total j₁ j₂ with hj | hj
    · rw [max_eq_right (Fin.le_def.mp hj), min_eq_left (Fin.le_def.mp hj)]; exact hprob_pair hj
    · rw [max_eq_left (Fin.le_def.mp hj), min_eq_right (Fin.le_def.mp hj),
        show {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} =
          {r : Fin n → Bool | doeblinLeader r j₂.succ = doeblinLeader r j₁.succ} by
          ext r; simp [eq_comm]]
      exact hprob_pair hj
  have hl_eq : ∫⁻ r, ENNReal.ofReal
        (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) ∂μR =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        μR {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} := by
    rw [lintegral_fintype]
    have hterm_r : ∀ r : Fin n → Bool,
        ENNReal.ofReal (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) * μR {r} =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          if doeblinLeader r j₁.succ = doeblinLeader r j₂.succ then μR {r} else 0 := fun r ↦ by
      rw [hsq_eq r, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> norm_num, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by split_ifs <;> simp
    simp_rw [hterm_r]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [← Finset.sum_filter,
      show ({r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ} :
        Set (Fin n → Bool)) = ⋃ r ∈ Finset.univ.filter
          (fun r : Fin n → Bool ↦ doeblinLeader r j₁.succ = doeblinLeader r j₂.succ), {r} by
        ext r; simp,
      measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ .of_discrete)]
  change ∫⁻ r, ENNReal.ofReal
    (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) ∂μR ≤ _
  rw [hl_eq]
  have hsub_bound : ∀ (S : Finset (Fin n)) (f : Fin n → ℕ),
      (∀ j ∈ S, f j < n) → Set.InjOn f S → ∑ j ∈ S, q ^ (f j) ≤ 1 / (2 * δ) :=
    fun S f hlt_n hinj ↦ by
      have hsub : S.image f ⊆ Finset.range n := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (hlt_n j hj)
      calc ∑ j ∈ S, q ^ (f j) = ∑ k ∈ S.image f, q ^ k := (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range n, q ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq0 _
        _ ≤ 1 / (2 * δ) := (sum_range_pow_le_inv hq0 hq1 n).trans_eq (by dsimp [q]; ring)
  have hrow_le : ∀ j₁ : Fin n,
      (∑ j₂ : Fin n, q ^ (max j₁.val j₂.val - min j₁.val j₂.val)) ≤ 1 / δ := fun j₁ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j₂ : Fin n ↦ j₁ ≤ j₂)]
    have hge : (∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin n ↦ j₁ ≤ j₂),
        q ^ (max j₁.val j₂.val - min j₁.val j₂.val)) ≤ 1 / (2 * δ) := by
      refine (Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_).trans_le
        (hsub_bound _ (fun j₂ ↦ j₂.val - j₁.val) (fun j₂ _ ↦ by omega) fun a ha b hb h ↦ by
          have ha' : j₁.val ≤ a.val := (Finset.mem_filter.mp ha).2
          have hb' : j₁.val ≤ b.val := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by dsimp at h; omega))
      have hle : j₁.val ≤ j₂.val := (Finset.mem_filter.mp hj₂).2
      rw [max_eq_right hle, min_eq_left hle]
    have hlt : (∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin n ↦ ¬ j₁ ≤ j₂),
        q ^ (max j₁.val j₂.val - min j₁.val j₂.val)) ≤ 1 / (2 * δ) := by
      refine (Finset.sum_le_sum fun j₂ hj₂ ↦ ?_).trans
        (hsub_bound _ (fun j₂ ↦ j₁.val - 1 - j₂.val) (fun j₂ _ ↦ by omega) fun a ha b hb h ↦ by
          have ha' : a.val < j₁.val := not_le.mp (Finset.mem_filter.mp ha).2
          have hb' : b.val < j₁.val := not_le.mp (Finset.mem_filter.mp hb).2
          exact Fin.ext (by dsimp at h; omega))
      have hlt' : j₂.val < j₁.val := not_le.mp (Finset.mem_filter.mp hj₂).2
      rw [max_eq_left hlt'.le, min_eq_right hlt'.le]
      exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
    linarith [show (1 : ℝ) / (2 * δ) + 1 / (2 * δ) = 1 / δ by field_simp [hδ0.ne']; ring]
  calc ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          μR {r : Fin n → Bool | doeblinLeader r j₁.succ = doeblinLeader r j₂.succ}
      ≤ ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          ENNReal.ofReal (q ^ (max j₁.val j₂.val - min j₁.val j₂.val)) :=
        Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ hprob_symm j₁ j₂
    _ ≤ ∑ _j₁ : Fin n, ENNReal.ofReal (1 / δ) := Finset.sum_le_sum fun j₁ _ ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hq0 _]
        exact ENNReal.ofReal_le_ofReal (hrow_le j₁)
    _ = ENNReal.ofReal ((n : ℝ) / δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

/-- Exact Doeblin regeneration KL upper bound for the Gaussian-Markov observation law: for all
`n, d`, `0 < δ ≤ 1 / 2`, and `‖θ₀‖ = ‖θ₁‖ = t`,
`klDiv (gaussianMarkovMeasure n d δ θ₁) (gaussianMarkovMeasure n d δ θ₀) ≤
  ENNReal.ofReal (8 * n * t ^ 2 / δ * ‖θ₀ - θ₁‖ ^ 2)`. -/
theorem klDiv_gaussianMarkovMeasure_le_doeblin {n d : ℕ} {δ t : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : ‖θ₀‖ = t) (hθ₁ : ‖θ₁‖ = t) :
    klDiv (gaussianMarkovMeasure n d δ θ₁) (gaussianMarkovMeasure n d δ θ₀) ≤
      ENNReal.ofReal (8 * (n : ℝ) * t ^ 2 / δ * ‖θ₀ - θ₁‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μR := Measure.pi fun _ : Fin n ↦ localBern (2 * δ) (by linarith) (by linarith)
  let μU := Measure.pi fun _ : Fin (n + 1) ↦ localBern (1 / 2) (by norm_num) (by norm_num)
  have hμU_sing : ∀ u : Fin (n + 1) → Bool, μU {u} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := fun u ↦ by
    rw [show ({u} : Set (Fin (n + 1) → Bool)) = Set.univ.pi (fun k ↦ {u k}) by
      ext x; simp [funext_iff], Measure.pi_pi]
    have h1 : ∀ k : Fin (n + 1),
        localBern (1 / 2) (by norm_num) (by norm_num) {u k} = (2 : ℝ≥0∞)⁻¹ := fun k ↦ by
      cases u k
      · rw [localBern_false (by norm_num) (by norm_num),
          show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      · rw [localBern_true (by norm_num) (by norm_num), one_div,
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let κ : E → Kernel (Fin n → Bool) (Fin n → E) := fun θ ↦
    ⟨fun r ↦ (Measure.pi fun k : Fin (n + 1) ↦ constSignRunMeasure (doeblinFiber r k) θ).map
        (doeblinFiberEquiv r E).symm, .of_discrete⟩
  have hmk : ∀ θ : E, IsMarkovKernel (κ θ) := fun θ ↦ ⟨fun r ↦ by
    dsimp [κ]; exact isProbMap _ (doeblinFiberEquiv r E).symm.measurable⟩
  have hκ_eq : ∀ (θ : E) (r : Fin n → Bool),
      κ θ r = ∑ u : Fin (n + 1) → Bool, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) •
        fixedSignSampleMeasure (fun j : Fin n ↦ u (doeblinLeader r j.succ)) θ := fun θ r ↦ by
    have hfixed_u : ∀ u : Fin (n + 1) → Bool,
        (Measure.pi fun k : Fin (n + 1) ↦ Measure.pi fun _ : doeblinFiber r k ↦
          multivariateGaussian (signVal (u k) • θ) ((1 ^ 2 : ℝ) • 1)).map
          (doeblinFiberEquiv r E).symm =
          fixedSignSampleMeasure (fun j : Fin n ↦ u (doeblinLeader r j.succ)) θ := fun u ↦ by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply (doeblinFiberEquiv r E).symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : (doeblinFiberEquiv r E).symm ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun k : Fin (n + 1) ↦ Set.univ.pi (fun j : doeblinFiber r k ↦ s j.1)) := by
        ext y; simp only [Set.mem_preimage, Set.mem_univ_pi]
        exact ⟨fun hy k ⟨j, hj⟩ ↦ by subst hj; exact hy j,
          fun hy j ↦ hy (doeblinLeader r j.succ) ⟨j, rfl⟩⟩
      rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin (n + 1)))) (g := fun j : Fin n ↦ doeblinLeader r j.succ)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j : Fin n ↦ multivariateGaussian (signVal (u (doeblinLeader r j.succ)) • θ)
          ((1 ^ 2 : ℝ) • 1) (s j))
      refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans hfib
      exact ((Finset.prod_subtype
        (Finset.univ.filter fun j : Fin n ↦ doeblinLeader r j.succ = k) (fun _ ↦ by simp)
        (fun j : Fin n ↦ multivariateGaussian (signVal (u k) • θ)
          ((1 ^ 2 : ℝ) • 1) (s j))).symm).trans
        (Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2])
    have hsum_pi := sum_uniform_bool_pi (ι := Fin (n + 1)) (α := fun k ↦ doeblinFiber r k → E)
      (μ_b := fun k b ↦ Measure.pi fun _ : doeblinFiber r k ↦
        multivariateGaussian (signVal b • θ) ((1 ^ 2 : ℝ) • 1))
    rw [Fintype.card_fin] at hsum_pi
    change (Measure.pi fun k : Fin (n + 1) ↦ constSignRunMeasure (doeblinFiber r k) θ).map
      (doeblinFiberEquiv r E).symm = _
    have hcs : (fun k : Fin (n + 1) ↦ constSignRunMeasure (doeblinFiber r k) θ) =
        fun i ↦ ((1 / 2 : ℝ≥0∞) • Measure.pi (fun _ : doeblinFiber r i ↦
          multivariateGaussian (signVal true • θ) ((1 ^ 2 : ℝ) • 1)) +
        (1 / 2 : ℝ≥0∞) • Measure.pi (fun _ : doeblinFiber r i ↦
          multivariateGaussian (signVal false • θ) ((1 ^ 2 : ℝ) • 1))) := by
      funext k; simp [constSignRunMeasure]
    rw [hcs, ← hsum_pi]; ext A hA
    rw [Measure.map_apply (doeblinFiberEquiv r E).symm.measurable hA, finset_sum_measure_apply,
      finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, ← hfixed_u u,
      Measure.map_apply (doeblinFiberEquiv r E).symm.measurable hA]
  have hbind : ∀ θ : E, gaussianMarkovMeasure n d δ θ = (κ θ) ∘ₘ μR := fun θ ↦ by
    rw [gaussianMarkovMeasure_eq_sum_tailPath θ]; ext A hA
    rw [Measure.bind_apply hA (κ θ).aemeasurable, lintegral_fintype, finset_sum_measure_apply]
    have hlhs : ∑ s : Fin n → Bool,
          (ENNReal.ofReal (markovTailProb n δ s) • fixedSignSampleMeasure s θ) A =
        ∫⁻ s, fixedSignSampleMeasure s θ A ∂((markovSignMeasure n δ).map tailPath) := by
      rw [lintegral_fintype]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul, mul_comm, markovTailProb_def,
        ofReal_measureReal (measure_ne_top _ {s})]
    rw [hlhs, ← doeblinChain_map_eq_markovSignMeasure n hδ0.le hδ1,
      Measure.map_map .of_discrete .of_discrete, lintegral_map .of_discrete .of_discrete,
      lintegral_prod _ .of_discrete, lintegral_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hκ_eq θ r, finset_sum_measure_apply, lintegral_fintype]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [smul_apply, smul_eq_mul, hμU_sing u, mul_comm]; rfl
  have _ := hmk θ₁; have _ := hmk θ₀; rw [hbind θ₁, hbind θ₀]
  refine (klDiv_comp_same_le_lintegral (μ := μR) (κ := κ θ₁) (η := κ θ₀)).trans ?_
  have hkl_r : ∀ r : Fin n → Bool,
      klDiv (κ θ₁ r) (κ θ₀ r) ≤ ENNReal.ofReal (8 * t ^ 2 * ‖θ₀ - θ₁‖ ^ 2) *
        ENNReal.ofReal (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) := fun r ↦ by
    dsimp [κ]; rw [klDiv_map_measurableEquiv _ _ (doeblinFiberEquiv r E).symm, klDiv_pi_eq_sum]
    refine (Finset.sum_le_sum fun k _ ↦ klDiv_constSignRunMeasure_le (doeblinFiber r k) hθ₀ hθ₁)
      |>.trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc ∫⁻ r, klDiv (κ θ₁ r) (κ θ₀ r) ∂μR
      ≤ ENNReal.ofReal (8 * t ^ 2 * ‖θ₀ - θ₁‖ ^ 2) *
          ∫⁻ r, ENNReal.ofReal
            (∑ k : Fin (n + 1), (Fintype.card (doeblinFiber r k) : ℝ) ^ 2) ∂μR :=
        (lintegral_mono hkl_r).trans_eq (lintegral_const_mul _ .of_discrete)
    _ ≤ ENNReal.ofReal (8 * t ^ 2 * ‖θ₀ - θ₁‖ ^ 2) * ENNReal.ofReal ((n : ℝ) / δ) :=
        mul_le_mul_of_nonneg_left (expected_sum_sq_doeblinFiber_le hδ0 hδ1) (by positivity)
    _ = ENNReal.ofReal (8 * (n : ℝ) * t ^ 2 / δ * ‖θ₀ - θ₁‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end DoeblinKL

/-! ### 4. Local Spherical Packing, Fano Bridge, and Theorem 2 -/

section Theorem2

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hlog := Real.log_le_log (Real.exp_pos 1)
    (exp_one_le_three.trans (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)))
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma norm_sq_comb_orth {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪u, w⟫ = 0) (a b : ℝ) :
    ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    horth, mul_zero, mul_zero, mul_zero, add_zero, hu, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma exists_local_sphere_packing {d : ℕ} (hd : 2 ≤ d) {t ε : ℝ}
    (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (θ₀ : EuclideanSpace ℝ (Fin d)),
      ‖θ₀‖ = t ∧ 2 ^ d ≤ S.card ∧ (∀ θ ∈ S, ‖θ‖ = t) ∧
      (∀ θ ∈ S, ‖θ₀ - θ‖ ^ 2 ≤ 2 * ε ^ 2 * t ^ 2) ∧
      (∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ε * t / 16 ≤ signLoss θ₁ θ₂) := by
  classical
  have hε_sq : ε ^ 2 ≤ 1 / 4 := by have := pow_le_pow_left₀ hε0.le hε1 2; linarith
  rcases eq_or_lt_of_le hd with rfl | hd3
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₀]
    have he₁ : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₁]
    have horth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two]
    let φ : Fin 8 → ℝ := fun m ↦ ε * (m.val : ℝ) / 7
    let v : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ (t * Real.cos (φ m)) • e₀ + (t * Real.sin (φ m)) • e₁
    let θ₀ : EuclideanSpace ℝ (Fin 2) := t • e₀
    have hv_norm : ∀ m : Fin 8, ‖v m‖ = t := fun m ↦ by
      have hsq : ‖v m‖ ^ 2 = t ^ 2 := by
        rw [norm_sq_comb_orth he₀ he₁ horth, mul_pow, mul_pow, ← mul_add,
          Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [norm_nonneg (v m)]
    have hv_dist : ∀ m : Fin 8, ‖θ₀ - v m‖ ^ 2 ≤ 2 * ε ^ 2 * t ^ 2 := fun m ↦ by
      have hsub : θ₀ - v m = (t * (1 - Real.cos (φ m))) • e₀ + (-(t * Real.sin (φ m))) • e₁ := by
        dsimp [θ₀, v]; ext i; simp; ring
      have hφ0 : 0 ≤ φ m := by dsimp [φ]; positivity
      have hφ_le : φ m ≤ ε := by
        dsimp [φ]; have hm7 : (m.val : ℝ) ≤ 7 := by exact_mod_cast (by omega : m.val ≤ 7)
        nlinarith
      have hcos_half : 1 - Real.cos (φ m) = 2 * Real.sin (φ m / 2) ^ 2 := by
        conv_lhs => rw [show φ m = 2 * (φ m / 2) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (φ m / 2)]
      have hsin_le : |Real.sin (φ m / 2)| ≤ φ m / 2 :=
        (@Real.abs_sin_le_abs (φ m / 2)).trans_eq (abs_of_nonneg (by linarith))
      have hsq : ‖θ₀ - v m‖ ^ 2 = (2 * t * |Real.sin (φ m / 2)|) ^ 2 := by
        rw [hsub, norm_sq_comb_orth he₀ he₁ horth]; conv_rhs => rw [mul_pow, mul_pow, sq_abs]
        calc (t * (1 - Real.cos (φ m))) ^ 2 + (-(t * Real.sin (φ m))) ^ 2
            = t ^ 2 * ((Real.sin (φ m) ^ 2 + Real.cos (φ m) ^ 2) + 1 - 2 * Real.cos (φ m)) := by
                ring
          _ = 2 ^ 2 * t ^ 2 * Real.sin (φ m / 2) ^ 2 := by
                rw [Real.sin_sq_add_cos_sq,
                  show (1 : ℝ) + 1 - 2 * Real.cos (φ m) = 2 * (1 - Real.cos (φ m)) by ring,
                  hcos_half]; ring
      rw [hsq]; nlinarith [pow_le_pow_left₀ (by positivity)
        (by nlinarith : 2 * t * |Real.sin (φ m / 2)| ≤ ε * t) 2]
    have hv_sep : ∀ m₁ m₂ : Fin 8, m₁ ≠ m₂ → ε * t / 16 ≤ signLoss (v m₁) (v m₂) := by
      intro m₁ m₂ hne; set dφ : ℝ := |φ m₁ - φ m₂|
      have hdφ_lo : ε / 7 ≤ dφ := by
        dsimp [dφ, φ]
        rw [show ε * (m₁.val : ℝ) / 7 - ε * (m₂.val : ℝ) / 7 =
            (ε / 7) * ((m₁.val : ℝ) - m₂.val) by ring, abs_mul, abs_of_pos (by positivity)]
        have h1 : (1 : ℝ) ≤ |(m₁.val : ℝ) - m₂.val| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : (m₁.val : ℝ) + 1 ≤ m₂.val := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have hle : (m₂.val : ℝ) + 1 ≤ m₁.val := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        nlinarith
      have hdφ_hi : dφ ≤ 1 / 2 := by
        dsimp [dφ, φ]
        have hm₁ : (m₁.val : ℝ) ≤ 7 := by exact_mod_cast (by omega : m₁.val ≤ 7)
        have hm₂ : (m₂.val : ℝ) ≤ 7 := by exact_mod_cast (by omega : m₂.val ≤ 7)
        rw [abs_le]; constructor <;>
          nlinarith [Nat.cast_nonneg (α := ℝ) m₁.val, Nat.cast_nonneg (α := ℝ) m₂.val]
      have hdiff_sq : ‖v m₁ - v m₂‖ ^ 2 = (2 * t * Real.sin (dφ / 2)) ^ 2 := by
        have hsub : v m₁ - v m₂ = (t * (Real.cos (φ m₁) - Real.cos (φ m₂))) • e₀ +
            (t * (Real.sin (φ m₁) - Real.sin (φ m₂))) • e₁ := by dsimp [v]; ext i; simp; ring
        have hhalf : 1 - Real.cos dφ = 2 * Real.sin (dφ / 2) ^ 2 := by
          conv_lhs => rw [show dφ = 2 * (dφ / 2) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (dφ / 2)]
        rw [hsub, norm_sq_comb_orth he₀ he₁ horth]
        calc (t * (Real.cos (φ m₁) - Real.cos (φ m₂))) ^ 2 +
              (t * (Real.sin (φ m₁) - Real.sin (φ m₂))) ^ 2
            = t ^ 2 * ((Real.sin (φ m₁) ^ 2 + Real.cos (φ m₁) ^ 2) +
                (Real.sin (φ m₂) ^ 2 + Real.cos (φ m₂) ^ 2) -
                2 * (Real.cos (φ m₁) * Real.cos (φ m₂) +
                  Real.sin (φ m₁) * Real.sin (φ m₂))) := by ring
          _ = 2 * t ^ 2 * (1 - Real.cos dφ) := by
                rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← Real.cos_sub,
                  ← Real.cos_abs]; ring
          _ = (2 * t * Real.sin (dφ / 2)) ^ 2 := by rw [hhalf]; ring
      have hsin_gt := Real.sin_gt_sub_cube (by linarith : 0 < dφ / 2)
      have hsin_lo : ε / 16 ≤ 2 * Real.sin (dφ / 2) := by
        have hsq := pow_le_pow_left₀ (by linarith) (by linarith : dφ / 2 ≤ 1 / 4) 2
        nlinarith
      have hsub_ge : ε * t / 16 ≤ ‖v m₁ - v m₂‖ := by
        rw [(sq_eq_sq₀ (norm_nonneg _) (by nlinarith : 0 ≤ 2 * t * Real.sin (dφ / 2))).mp hdiff_sq]
        nlinarith
      have hadd_ge : ε * t / 16 ≤ ‖v m₁ + v m₂‖ := by
        have hadd_vec : v m₁ + v m₂ = (t * (Real.cos (φ m₁) + Real.cos (φ m₂))) • e₀ +
            (t * (Real.sin (φ m₁) + Real.sin (φ m₂))) • e₁ := by dsimp [v]; ext i; simp; ring
        have hadd_sq : ‖v m₁ + v m₂‖ ^ 2 = 2 * t ^ 2 * (1 + Real.cos dφ) := by
          rw [hadd_vec, norm_sq_comb_orth he₀ he₁ horth]
          calc (t * (Real.cos (φ m₁) + Real.cos (φ m₂))) ^ 2 +
                (t * (Real.sin (φ m₁) + Real.sin (φ m₂))) ^ 2
              = t ^ 2 * ((Real.sin (φ m₁) ^ 2 + Real.cos (φ m₁) ^ 2) +
                  (Real.sin (φ m₂) ^ 2 + Real.cos (φ m₂) ^ 2) +
                  2 * (Real.cos (φ m₁) * Real.cos (φ m₂) +
                    Real.sin (φ m₁) * Real.sin (φ m₂))) := by ring
            _ = 2 * t ^ 2 * (1 + Real.cos dφ) := by
                  rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, ← Real.cos_sub,
                    ← Real.cos_abs]; ring
        have hcos_nn : 0 ≤ Real.cos dφ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [hadd_sq]; nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hcos_nn]
      exact le_min hsub_ge hadd_ge
    have hv_inj : Function.Injective v := fun m₁ m₂ h ↦ by
      by_contra hne; have h0 := hv_sep m₁ m₂ hne
      rw [h, signLoss_self] at h0; linarith [mul_pos hε0 ht]
    refine ⟨Finset.univ.image v, θ₀, by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg ht.le],
      by rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]; norm_num,
      fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ₁ h₁ θ₂ h₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hθ with ⟨m, _, rfl⟩; exact hv_norm m
    · rcases Finset.mem_image.mp hθ with ⟨m, _, rfl⟩; exact hv_dist m
    · rcases Finset.mem_image.mp h₁ with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨m₂, _, rfl⟩
      exact hv_sep m₁ m₂ fun hm ↦ hne (congrArg v hm)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    set α : ℝ := Real.arcsin (1 / 16)
    have hα0 : 0 < α := Real.arcsin_pos.mpr (by norm_num)
    have hα1 : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin_α : Real.sin α = 1 / 16 := Real.sin_arcsin (by norm_num) (by norm_num)
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos α := by
      rw [Real.cos_arcsin, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsin_half_ge : (1 / 16 : ℝ) ≤ 2 * Real.sin (α / 2) := by
      have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
        conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (x := α / 2) (by linarith) (by linarith)
      nlinarith [Real.cos_le_one (α / 2)]
    obtain ⟨S₀, hS₀_norm, hS₀_sep, hS₀_card⟩ := lem13_projective_spherical_code hm hα0 hα1
    have hcard_ge : 2 ^ (m + 1) ≤ S₀.card := by
      have hreal : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ S₀.card := by
        rw [hsin_α] at hS₀_card
        have hpow_eq : (1 / 2 : ℝ) / (1 / 16 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (4 * (m - 1) - 1) := by
          have hexp : 4 * (m - 1) = (4 * (m - 1) - 1) + 1 := by omega
          have h16 : (16 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (4 * (m - 1) - 1) * 2 := by
            conv_lhs =>
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul, hexp, pow_succ]
          rw [_root_.one_div_pow, div_div_eq_mul_div, div_one, h16]; ring
        calc ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rfl
          _ ≤ (2 : ℝ) ^ (4 * (m - 1) - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ S₀.card := (hpow_eq ▸ div_le_div_of_nonneg_right hcos_ge (by positivity)).trans
                hS₀_card
      exact_mod_cast hreal
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cases 1 (fun _ ↦ 0))
    let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun u ↦ WithLp.toLp 2 (Fin.cases 0 (fun j ↦ u.ofLp j))
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      nlinarith [norm_nonneg e₀]
    have hι_norm : ∀ u : EuclideanSpace ℝ (Fin m), ‖ι u‖ = ‖u‖ := fun u ↦ by
      have hsq : ‖ι u‖ ^ 2 = ‖u‖ ^ 2 := by simp [ι, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      nlinarith [norm_nonneg (ι u), norm_nonneg u]
    have hι_orth : ∀ u : EuclideanSpace ℝ (Fin m), ⟪e₀, ι u⟫ = 0 := fun u ↦ by
      simp [e₀, ι, PiLp.inner_apply, Fin.sum_univ_succ]
    have hι_sub : ∀ u v : EuclideanSpace ℝ (Fin m), ι (u - v) = ι u - ι v := fun u v ↦ by
      ext i; cases i using Fin.cases <;> simp [ι]
    have hι_add : ∀ u v : EuclideanSpace ℝ (Fin m), ι (u + v) = ι u + ι v := fun u v ↦ by
      ext i; cases i using Fin.cases <;> simp [ι]
    let lift : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun u ↦ (t * Real.sqrt (1 - ε ^ 2)) • e₀ + (t * ε) • ι u
    let θ₀ : EuclideanSpace ℝ (Fin (m + 1)) := t • e₀
    have h1ε_nn : 0 ≤ 1 - ε ^ 2 := by linarith
    have hlift_norm : ∀ u ∈ S₀, ‖lift u‖ = t := fun u hu ↦ by
      have hu1 : ‖ι u‖ = 1 := (hι_norm u).trans (hS₀_norm u hu)
      have hsq : ‖lift u‖ ^ 2 = t ^ 2 := by
        rw [norm_sq_comb_orth he₀ hu1 (hι_orth u), mul_pow, mul_pow, Real.sq_sqrt h1ε_nn]; ring
      nlinarith only [ht, hsq, norm_nonneg (lift u)]
    have hlift_dist : ∀ u ∈ S₀, ‖θ₀ - lift u‖ ^ 2 ≤ 2 * ε ^ 2 * t ^ 2 := fun u hu ↦ by
      have hu1 : ‖ι u‖ = 1 := (hι_norm u).trans (hS₀_norm u hu)
      have hsub : θ₀ - lift u = (t * (1 - Real.sqrt (1 - ε ^ 2))) • e₀ + (-(t * ε)) • ι u := by
        dsimp [θ₀, lift]
        rw [show t * (1 - Real.sqrt (1 - ε ^ 2)) = t - t * Real.sqrt (1 - ε ^ 2) by ring,
          sub_smul, neg_smul]; abel
      have hsqrt_ge : 1 - ε ^ 2 ≤ Real.sqrt (1 - ε ^ 2) := by
        rw [Real.le_sqrt h1ε_nn h1ε_nn]; nlinarith only [h1ε_nn, sq_nonneg ε]
      rw [hsub, norm_sq_comb_orth he₀ hu1 (hι_orth u)]
      have hexp : (t * (1 - Real.sqrt (1 - ε ^ 2))) ^ 2 + (-(t * ε)) ^ 2 =
          2 * t ^ 2 * (1 - Real.sqrt (1 - ε ^ 2)) := by
        calc (t * (1 - Real.sqrt (1 - ε ^ 2))) ^ 2 + (-(t * ε)) ^ 2
            = t ^ 2 * (1 - 2 * Real.sqrt (1 - ε ^ 2) + Real.sqrt (1 - ε ^ 2) ^ 2 + ε ^ 2) := by ring
          _ = 2 * t ^ 2 * (1 - Real.sqrt (1 - ε ^ 2)) := by rw [Real.sq_sqrt h1ε_nn]; ring
      rw [hexp]; nlinarith only [hsqrt_ge, sq_nonneg t]
    have hlift_sep : ∀ u ∈ S₀, ∀ v ∈ S₀, u ≠ v → ε * t / 16 ≤ signLoss (lift u) (lift v) := by
      intro u hu v hv hne
      have hsep0 := (hS₀_sep u hu v hv hne).le
      have hsub_eq : lift u - lift v = (t * ε) • ι (u - v) := by
        dsimp [lift]; rw [hι_sub, smul_sub]; abel
      have hsub_ge : ε * t / 16 ≤ ‖lift u - lift v‖ := by
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity), hι_norm]
        exact (by ring : ε * t / 16 = (t * ε) * (1 / 16)).trans_le (mul_le_mul_of_nonneg_left
          (hsin_half_ge.trans (hsep0.trans (signLoss_le_norm_sub u v))) (by positivity))
      have hadd_ge : ε * t / 16 ≤ ‖lift u + lift v‖ := by
        have hadd_eq : lift u + lift v =
            (2 * t * Real.sqrt (1 - ε ^ 2)) • e₀ + (t * ε) • ι (u + v) := by
          dsimp [lift]; rw [hι_add, smul_add, show 2 * t * Real.sqrt (1 - ε ^ 2) =
            t * Real.sqrt (1 - ε ^ 2) + t * Real.sqrt (1 - ε ^ 2) by ring, add_smul]; abel
        have hadd_orth : ⟪(2 * t * Real.sqrt (1 - ε ^ 2)) • e₀, (t * ε) • ι (u + v)⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, hι_orth, mul_zero, mul_zero]
        have hsq : 3 * t ^ 2 ≤ ‖lift u + lift v‖ ^ 2 := by
          rw [hadd_eq, norm_add_sq_real, hadd_orth, mul_zero, add_zero, norm_smul, he₀, mul_one,
            Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, Real.sq_sqrt h1ε_nn]
          have hnn := sq_nonneg ‖(t * ε) • ι (u + v)‖; have ht2 := sq_nonneg t
          nlinarith only [hε_sq, hnn, ht2]
        have hsq_lo : (ε * t / 16) ^ 2 ≤ 3 * t ^ 2 := by
          have ht2 := sq_nonneg t; nlinarith only [hε_sq, ht2]
        exact le_of_sq_le_sq (hsq_lo.trans hsq) (norm_nonneg _)
      exact le_min hsub_ge hadd_ge
    have hlift_inj : Set.InjOn lift S₀ := fun u hu v hv h ↦ by
      by_contra hne; have h0 := hlift_sep u hu v hv hne
      rw [h, signLoss_self] at h0; linarith [mul_pos hε0 ht]
    refine ⟨S₀.image lift, θ₀, by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg ht.le],
      by rwa [Finset.card_image_of_injOn hlift_inj], fun θ hθ ↦ ?_, fun θ hθ ↦ ?_,
      fun θ₁ h₁ θ₂ h₂ hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩; exact hlift_norm u hu
    · rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩; exact hlift_dist u hu
    · rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨v, hv, rfl⟩
      exact hlift_sep u hu v hv fun huv ↦ hne (congrArg lift huv)

private lemma localMinimaxERisk_le_ofReal (n d : ℕ) (δ t : ℝ) :
    localMinimaxERisk n d δ t ≤ ENNReal.ofReal t := by
  refine (localMinimaxERisk_le_det (fun _ ↦ 0) measurable_const).trans (iSup_le fun θ ↦ ?_)
  have hloss : signLoss 0 θ.1 = t := by rw [signLoss_comm, signLoss_zero_right, θ.2]
  simp_rw [hloss, lintegral_const, measure_univ, mul_one]; exact le_rfl

private lemma localMinimaxRisk_ge_of_kl_bound {n d : ℕ} (hd : 2 ≤ d) {δ t ε : ℝ}
    (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hkl_bd : ∀ θ₀ θ₁ : EuclideanSpace ℝ (Fin d), ‖θ₀‖ = t → ‖θ₁‖ = t →
      ‖θ₀ - θ₁‖ ^ 2 ≤ 2 * ε ^ 2 * t ^ 2 →
      klDiv (gaussianMarkovMeasure n d δ θ₁) (gaussianMarkovMeasure n d δ θ₀) ≤
        ENNReal.ofReal ((d : ℝ) / 8)) :
    ε * t / 128 ≤ localMinimaxRisk n d δ t := by
  obtain ⟨S, θ₀, hθ₀, hScard, hSnorm, hSdist, hSsep⟩ :=
    exists_local_sphere_packing hd ht hε0 hε1
  have hScard_ge4 : 4 ≤ S.card :=
    (show 4 ≤ 2 ^ d from (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hd))
      |>.trans hScard
  have hlog_S : (d : ℝ) * Real.log 2 ≤ Real.log S.card := by
    have h := Real.log_le_log (by positivity) (by exact_mod_cast hScard : ((2 : ℝ) ^ d) ≤ S.card)
    rwa [Real.log_pow] at h
  have hlog_pos : 0 < Real.log S.card :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast (by omega : 0 < d)) (Real.log_pos one_lt_two)) hlog_S
  have hfano_coef : (1 / 4 : ℝ) ≤ 1 - ((d : ℝ) / 8 + Real.log 2) / Real.log S.card := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hnum : (d : ℝ) / 8 + Real.log 2 ≤ (3 / 4 : ℝ) * ((d : ℝ) * Real.log 2) := by
      nlinarith [half_le_log_two, Real.log_pos one_lt_two]
    have hdiv : ((d : ℝ) / 8 + Real.log 2) / Real.log S.card ≤ 3 / 4 := by
      rw [div_le_iff₀ hlog_pos]; linarith
    linarith
  have herisk_ge : ENNReal.ofReal (ε * t / 128) ≤ localMinimaxERisk n d δ t := by
    refine le_iInf₂ fun κ hκ ↦ ?_
    have hfano := ProbabilityTheory.fano_finset_anchor_kernel_max_erisk_ge
      (I := S) (ν := gaussianMarkovMeasure n d δ) (θ := id)
      (ρ := fun a b ↦ ENNReal.ofReal (signLoss a b))
      (by omega) (fun _ _ ↦ inferInstance) (fun a b ↦ by rw [signLoss_comm])
      (fun a b c ↦ by
        rw [← ENNReal.ofReal_add (signLoss_nonneg _ _) (signLoss_nonneg _ _)]
        exact ENNReal.ofReal_le_ofReal (signLoss_triangle a b c))
      (fun _ _ ↦ (measurable_signLoss.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
      (by positivity : 0 ≤ ε * t / 16) (by positivity : 0 ≤ (d : ℝ) / 8)
      (fun j hj k hk hne ↦ ENNReal.ofReal_le_ofReal (hSsep j hj k hk hne))
      (gaussianMarkovMeasure n d δ θ₀)
      (fun k hk ↦ hkl_bd θ₀ k hθ₀ (hSnorm k hk) (hSdist k hk)) κ
    have hlhs : ENNReal.ofReal (ε * t / 128) ≤ ENNReal.ofReal
        ((ε * t / 16 / 2) * max (1 - ((d : ℝ) / 8 + Real.log 2) / Real.log S.card) 0) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hmax := hfano_coef.trans (le_max_left _ 0)
      nlinarith [mul_pos hε0 ht]
    refine (hlhs.trans hfano).trans (iSup₂_le fun k hk ↦ ?_)
    dsimp only [id]
    have hsymm_eq : (∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss k y) ∂(κ x))
          ∂(gaussianMarkovMeasure n d δ k)) =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y k) ∂(κ x)) ∂(gaussianMarkovMeasure n d δ k) := by
      simp_rw [signLoss_comm k]
    rw [hsymm_eq]
    exact le_iSup (fun u : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t} ↦
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y u.1) ∂(κ x))
        ∂(gaussianMarkovMeasure n d δ u.1)) ⟨k, hSnorm k hk⟩
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (localMinimaxERisk_le_ofReal n d δ t)
  have hreal := ENNReal.toReal_mono hfin herisk_ge
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

/-- Piecewise local minimax target rate:
`t` if `t ≤ (δ d / n)^(1/4)`, `(1 / t) √(δ d / n)` if `(δ d / n)^(1/4) < t ≤ √δ`,
and `√(d / n)` if `√δ < t`. -/
noncomputable def thm2LocalRate (n d : ℕ) (δ t : ℝ) : ℝ :=
  if t ≤ (δ * (d : ℝ) / n) ^ ((1 : ℝ) / 4) then t
  else if t ≤ Real.sqrt δ then t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)
  else Real.sqrt ((d : ℝ) / n)

/-- Definitional unfolding of `thm2LocalRate`. -/
lemma thm2LocalRate_def (n d : ℕ) (δ t : ℝ) :
    thm2LocalRate n d δ t =
      if t ≤ (δ * (d : ℝ) / n) ^ ((1 : ℝ) / 4) then t
      else if t ≤ Real.sqrt δ then t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)
      else Real.sqrt ((d : ℝ) / n) := rfl

/-- Sharp log-free minimax lower bound on `localMinimaxRisk n d δ t` for `2 ≤ d ≤ δ n` and
`0 ≤ δ ≤ 1 / 2`, removing the `1 / √(log n)` factor via the exact Doeblin regeneration KL bound. -/
theorem thm2_impossibility_lower_bound_logFree {n d : ℕ} {δ t : ℝ}
    (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hdn : (d : ℝ) ≤ δ * n) (ht0 : 0 ≤ t) :
    (1 / 1536 : ℝ) * thm2LocalRate n d δ t ≤ localMinimaxRisk n d δ t := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hδn_pos : 0 < δ * (n : ℝ) := lt_of_lt_of_le hd_pos hdn
  have hδ_pos : 0 < δ := by
    by_contra hle; have h0 : δ = 0 := le_antisymm (not_lt.mp hle) hδ0; subst h0; simp at hδn_pos
  have hn_pos : (0 : ℝ) < n := pos_of_mul_pos_right hδn_pos hδ0
  rcases ht0.eq_or_lt with rfl | ht_pos
  · have h0 : thm2LocalRate n d δ 0 = 0 := by
      rw [thm2LocalRate_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Real.rpow_nonneg (by positivity) _) h
    rw [h0, mul_zero]; exact ENNReal.toReal_nonneg
  · by_cases ht_sqrt : t ≤ Real.sqrt δ
    · set A : ℝ := Real.sqrt (δ * (d : ℝ) / n)
      have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
      have hA_sq : A ^ 2 = δ * (d : ℝ) / n := Real.sq_sqrt (by positivity)
      set ε : ℝ := min (1 / 2) (A / (12 * t ^ 2))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε ≤ 1 / 2 := min_le_left _ _
      have hε_bound : ε ≤ A / (12 * t ^ 2) := min_le_right _ _
      have hrisk := localMinimaxRisk_ge_of_kl_bound (n := n) (δ := δ) hd ht_pos hε0 hε1
        fun θ₀ θ₁ h0 h1 hdist ↦ by
          refine (klDiv_gaussianMarkovMeasure_le_doeblin hδ_pos hδ1 h0 h1).trans
            (ENNReal.ofReal_le_ofReal ?_)
          have hε_sq : ε ^ 2 ≤ (δ * (d : ℝ) / n) / (144 * t ^ 4) :=
            (pow_le_pow_left₀ hε0.le hε_bound 2).trans_eq (by rw [div_pow, hA_sq]; ring)
          calc 8 * (n : ℝ) * t ^ 2 / δ * ‖θ₀ - θ₁‖ ^ 2
              ≤ 8 * (n : ℝ) * t ^ 2 / δ * (2 * ε ^ 2 * t ^ 2) :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ = (16 * (n : ℝ) * t ^ 4 / δ) * ε ^ 2 := by ring
            _ ≤ (16 * (n : ℝ) * t ^ 4 / δ) * ((δ * (d : ℝ) / n) / (144 * t ^ 4)) :=
                mul_le_mul_of_nonneg_left hε_sq (by positivity)
            _ ≤ (d : ℝ) / 8 := by
                have : (16 * (n : ℝ) * t ^ 4 / δ) * ((δ * (d : ℝ) / n) / (144 * t ^ 4)) =
                    (d : ℝ) / 9 := by field_simp [hn_pos.ne', hδ_pos.ne', ht_pos.ne']; ring
                linarith
      rw [thm2LocalRate_def]; split_ifs with ht_r1
      · have ht2_le_A : t ^ 2 ≤ A := by
          have hp := Real.rpow_le_rpow ht0 ht_r1 (by norm_num : (0 : ℝ) ≤ 2)
          rwa [← Real.rpow_mul (by positivity), show ((1 : ℝ) / 4) * 2 = 1 / 2 by ring,
            ← Real.sqrt_eq_rpow, Real.rpow_two] at hp
        have h12 : (1 / 12 : ℝ) ≤ A / (12 * t ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith [mul_le_mul_of_nonneg_right
          (le_min (by norm_num : (1 / 12 : ℝ) ≤ 1 / 2) h12) ht_pos.le]
      · have hA_lt_t2 : A < t ^ 2 := by
          by_contra hle; push Not at hle
          have hsq4 : t ^ (4 : ℕ) ≤ δ * (d : ℝ) / n := by
            have := pow_le_pow_left₀ (sq_nonneg t) hle 2; rwa [hA_sq, ← pow_mul] at this
          have hp := Real.rpow_le_rpow (by positivity) hsq4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0] at hp; norm_num at hp; exact ht_r1 hp
        have hε_eq : ε = A / (12 * t ^ 2) :=
          min_eq_right (by rw [div_le_iff₀ (by positivity)]; linarith)
        linarith [show (1 / 1536 : ℝ) * (t⁻¹ * A) = ε * t / 128 by
          rw [hε_eq]; field_simp [ht_pos.ne']; ring]
    · push Not at ht_sqrt; set B : ℝ := Real.sqrt ((d : ℝ) / n)
      have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
      have hB_sq : B ^ 2 = (d : ℝ) / n := Real.sq_sqrt (by positivity)
      have hB_lt_t : B < t := (Real.sqrt_le_sqrt ((div_le_iff₀ hn_pos).mpr hdn)).trans_lt ht_sqrt
      set ε : ℝ := B / (3 * t)
      have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; rw [div_le_iff₀ (by positivity)]; linarith
      have hrisk := localMinimaxRisk_ge_of_kl_bound (n := n) (δ := δ) hd ht_pos (by positivity) hε1
        fun θ₀ θ₁ _ _ hdist ↦ by
          refine (klDiv_gaussianMarkovMeasure_le_glm θ₀ θ₁).trans (ENNReal.ofReal_le_ofReal ?_)
          calc ((n : ℝ) / 2) * ‖θ₀ - θ₁‖ ^ 2
              ≤ ((n : ℝ) / 2) * (2 * ε ^ 2 * t ^ 2) :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ = (d : ℝ) / 9 := by
                dsimp [ε]; rw [div_pow, hB_sq]; field_simp [hn_pos.ne', ht_pos.ne']; ring
            _ ≤ (d : ℝ) / 8 := by linarith
      have hnot_r1 : ¬ t ≤ (δ * (d : ℝ) / n) ^ ((1 : ℝ) / 4) := fun hle ↦ by
        have hd_le_δn : δ * (d : ℝ) / n ≤ δ ^ (2 : ℕ) := by rw [div_le_iff₀ hn_pos]; nlinarith
        have h4 : (δ * (d : ℝ) / n) ^ ((1 : ℝ) / 4) ≤ Real.sqrt δ :=
          (Real.rpow_le_rpow (by positivity) hd_le_δn (by norm_num)).trans_eq (by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0, Real.sqrt_eq_rpow]
            congr 1; norm_num)
        linarith [hle.trans h4]
      rw [thm2LocalRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_r1,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_sqrt)]
      linarith [show ε * t / 128 = (1 / 384 : ℝ) * B by dsimp [ε]; field_simp [ht_pos.ne']; ring]

/-- Minimax impossibility lower bound for mean estimation in the binary Markov Gaussian mixture
model: under `2 ≤ d ≤ δ n`, `128 / d ≤ n`, and `0 ≤ δ ≤ 1 / 2`, the randomized local minimax risk
satisfies `c / √(log n) * thm2LocalRate n d δ t ≤ localMinimaxRisk n d δ t` with `c = 1 / 1536`. -/
theorem thm2_impossibility_lower_bound {n d : ℕ} {δ t : ℝ}
    (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hdn : (d : ℝ) ≤ δ * n)
    (hn : 128 / (d : ℝ) ≤ n) (ht0 : 0 ≤ t) :
    (1 / (1536 * Real.sqrt (Real.log n))) * thm2LocalRate n d δ t ≤ localMinimaxRisk n d δ t := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h128 : 128 ≤ (d : ℝ) * n := by linarith [(div_le_iff₀ hd_pos).mp hn]
  have hn_ge_16 : (16 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_ge_1 : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (exp_one_le_three.trans (by linarith))
  have hsqrt_ge_1 : 1 ≤ Real.sqrt (Real.log n) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  have hrate_nn : 0 ≤ thm2LocalRate n d δ t := by rw [thm2LocalRate_def]; split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_right ?_ hrate_nn).trans
    (thm2_impossibility_lower_bound_logFree hd hδ0 hδ1 hdn ht0)
  rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith

/-- Deterministic-estimator minimax lower bound: for every measurable estimator
`est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)`, its worst-case expected
`signLoss` over `‖θ‖ = t` is bounded below by the local minimax rate. -/
theorem thm2_det_impossibility_lower_bound {n d : ℕ} {δ t : ℝ}
    (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hdn : (d : ℝ) ≤ δ * n)
    (hn : 128 / (d : ℝ) ≤ n) (ht0 : 0 ≤ t)
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hest : Measurable est) :
    ENNReal.ofReal ((1 / (1536 * Real.sqrt (Real.log n))) * thm2LocalRate n d δ t) ≤
      ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t},
        ∫⁻ x, ENNReal.ofReal (signLoss (est x) θ.1) ∂(gaussianMarkovMeasure n d δ θ.1) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (localMinimaxERisk_le_ofReal n d δ t)
  have hto : ENNReal.ofReal (localMinimaxRisk n d δ t) = localMinimaxERisk n d δ t :=
    ENNReal.ofReal_toReal hfin
  exact (ENNReal.ofReal_le_ofReal (thm2_impossibility_lower_bound hd hδ0 hδ1 hdn hn ht0)).trans
    (hto.le.trans (localMinimaxERisk_le_det est hest))

end Theorem2

end Papers.arxiv_2206_02455
