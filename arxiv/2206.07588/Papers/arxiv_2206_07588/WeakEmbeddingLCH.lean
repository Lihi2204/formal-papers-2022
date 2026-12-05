module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Topological Embedding of Radon Probability Measures on Locally Compact Hausdorff Spaces

Formalizes the locally compact Hausdorff topological-embedding step of Theorem 5.1 Part 1 of
Ziegel, Ginsbourger, and Dümbgen (`arXiv:2206.07588v1`),
following Simon-Gabriel et al. (2020, Theorem 7):

- For a continuous, bounded, positive-semidefinite kernel $k_1$ on a locally compact Hausdorff
  Borel space $\mathcal{X}$ such that $H_{k_1}$ is separable, $k_1$ is integrally strictly
  positive definite on $\mathcal{M}(\mathcal{X})$, and $k_1(y, \cdot) \in C_0(\mathcal{X})$ for
  every $y \in \mathcal{X}$, the linear span of $\{k_1(y, \cdot) : y \in \mathcal{X}\}$ is norm
  dense in $C_0(\mathcal{X})$ (`c0_span_dense_of_ispd`), and the kernel mean embedding
  $\mu \mapsto \Phi_{k_1}(\mu)$ is a topological embedding (`Topology.IsEmbedding`) of the space
  of Radon probability measures into $H_{k_1}$ (`kernelMeanEmbedding_prob_isEmbedding_lch`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace ZeroAtInfty CompactlySupported
  BoundedContinuousFunction

namespace Papers.arxiv_2206_07588

private lemma kernelMeanEmbedding_prob_continuous_of_separable_rkhs
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    [TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace] :
    Continuous
      (fun μ : ProbabilityMeasure X ↦ hk₁_psd.kernelMeanEmbedding (μ : Measure X)) := by
  let H := hk₁_psd.KolmogorovSpace
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopologyEither X H := ⟨Or.inr inferInstance⟩
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hk₁_bd₀ (x y : X) : |k₁ x y| ≤ C₀ := (hk₁_bd x y).trans (le_max_left _ _)
  have hfeat_cont : Continuous hk₁_psd.kolmogorovFeature :=
    Matrix.PosSemidef.continuous_kolmogorovFeature hk₁_psd hk₁_cont
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    have hdiag : Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
      Integrable.of_bound
        (Real.continuous_sqrt.comp
          (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
        (Real.sqrt C₀)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ x x)))
    refine Integrable.mono' hdiag hfeat_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  have : Countable ι := by
    obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
    have h_ex (i : ι) : ∃ y : s, dist y.1 (b i) < 1 / 2 := by
      have hne := hs_dense.inter_open_nonempty (Metric.ball (b i) (1 / 2))
        Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity))
      obtain ⟨y, hy_ball, hy_s⟩ := hne
      exact ⟨⟨y, hy_s⟩, Metric.mem_ball.mp hy_ball⟩
    choose f hf using h_ex
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h_orth : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hne
      have h_dist_sq : dist (b i) (b j) ^ 2 = 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, b.orthonormal.1 j, real_inner_comm (b i) (b j), h_orth]
        ring
      have h_tri : dist (b i) (b j) < 1 := by
        have h1 : dist (b i) (f i).1 < 1 / 2 := by rw [dist_comm]; exact hf i
        have h2 : dist (f j).1 (b j) < 1 / 2 := hf j
        rw [hij] at h1
        linarith [dist_triangle (b i) (f j).1 (b j)]
      nlinarith [dist_nonneg (x := b i) (y := b j)]
    have : Countable s := hs_count.to_subtype
    exact hf_inj.countable
  have h_summ_sq (v : H) : Summable (fun i : ι ↦ (inner ℝ (b i) v) ^ 2) := by
    refine (b.summable_inner_mul_inner v v).congr fun i ↦ ?_
    rw [real_inner_comm v (b i), sq]
  have h_parseval (v : H) : (∑' i : ι, (inner ℝ (b i) v) ^ 2) = ‖v‖ ^ 2 := by
    have h1 := b.tsum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq] at h1
    refine (tsum_congr fun i ↦ ?_).trans h1
    rw [real_inner_comm v (b i), sq]
  let φ : ι → BoundedContinuousFunction X ℝ := fun i ↦
    { toFun := fun x ↦ inner ℝ (b i) (hk₁_psd.kolmogorovFeature x)
      continuous_toFun := continuous_const.inner hfeat_cont
      map_bounded' := ⟨2 * Real.sqrt C₀, fun x y ↦ by
        rw [Real.dist_eq]
        have hbx (z : X) : |inner ℝ (b i) (hk₁_psd.kolmogorovFeature z)| ≤ Real.sqrt C₀ := by
          calc |inner ℝ (b i) (hk₁_psd.kolmogorovFeature z)|
            _ ≤ ‖b i‖ * ‖hk₁_psd.kolmogorovFeature z‖ := abs_real_inner_le_norm _ _
            _ = Real.sqrt (k₁ z z) := by
              rw [b.orthonormal.1 i, one_mul, ← Real.sqrt_sq (norm_nonneg _)]
              simp
            _ ≤ Real.sqrt C₀ := Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ z z))
        calc |inner ℝ (b i) (hk₁_psd.kolmogorovFeature x) -
              inner ℝ (b i) (hk₁_psd.kolmogorovFeature y)|
          _ ≤ |inner ℝ (b i) (hk₁_psd.kolmogorovFeature x)| +
              |inner ℝ (b i) (hk₁_psd.kolmogorovFeature y)| :=
            abs_sub _ _
          _ ≤ 2 * Real.sqrt C₀ := by linarith [hbx x, hbx y]⟩ }
  have hinner_kme (μ : ProbabilityMeasure X) (i : ι) :
      inner ℝ (b i) (hk₁_psd.kernelMeanEmbedding (μ : Measure X)) =
        ∫ x : X, φ i x ∂(μ : Measure X) := by
    rw [hk₁_psd.kernelMeanEmbedding_def]
    exact ((innerSL ℝ (b i)).integral_comp_comm (hfeat (μ : Measure X))).symm
  have hsq_bd (x : X) (i : ι) : (φ i x) ^ 2 ≤ C₀ := by
    have h1 : (φ i x) ^ 2 ≤ ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 := by
      have habs : |φ i x| ≤ ‖hk₁_psd.kolmogorovFeature x‖ := by
        calc |inner ℝ (b i) (hk₁_psd.kolmogorovFeature x)|
          _ ≤ ‖b i‖ * ‖hk₁_psd.kolmogorovFeature x‖ := abs_real_inner_le_norm _ _
          _ = ‖hk₁_psd.kolmogorovFeature x‖ := by rw [b.orthonormal.1 i, one_mul]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    exact h1.trans (hsq.le.trans ((le_abs_self _).trans (hk₁_bd₀ x x)))
  have hsq_int (μ : ProbabilityMeasure X) (i : ι) :
      Integrable (fun x : X ↦ (φ i x) ^ 2) (μ : Measure X) :=
    Integrable.of_bound ((φ i).continuous.pow 2).aestronglyMeasurable C₀
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_bd x i)
  have h_jensen (μ : ProbabilityMeasure X) (i : ι) :
      (∫ x : X, φ i x ∂(μ : Measure X)) ^ 2 ≤ ∫ x : X, (φ i x) ^ 2 ∂(μ : Measure X) := by
    let c : ℝ := ∫ x : X, φ i x ∂(μ : Measure X)
    have hnn : 0 ≤ ∫ x : X, (φ i x - c) ^ 2 ∂(μ : Measure X) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add (hsq_int μ i)
      (((φ i).integrable (μ : Measure X) |>.const_mul (-2 * c)).add (integrable_const (c ^ 2)))
    have h2 := integral_add
      ((φ i).integrable (μ : Measure X) |>.const_mul (-2 * c)) (integrable_const (c ^ 2))
    dsimp only [Pi.add_apply] at h1 h2
    have heq : (∫ x : X, (φ i x - c) ^ 2 ∂(μ : Measure X)) =
        ∫ x : X, ((φ i x) ^ 2 + ((-2 * c) * φ i x + c ^ 2)) ∂(μ : Measure X) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    dsimp only [c] at hnn
    linarith
  have h_parseval_pt (x : X) : (∑' i, (φ i x) ^ 2) = k₁ x x := by
    have hp := h_parseval (hk₁_psd.kolmogorovFeature x)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    have hφ_def (i : ι) : φ i x = inner ℝ (b i) (hk₁_psd.kolmogorovFeature x) := rfl
    simp_rw [hφ_def]
    exact hp.trans hsq
  have h_diag_tsum (m : ProbabilityMeasure X) :
      Summable (fun i ↦ ∫ x : X, (φ i x) ^ 2 ∂(m : Measure X)) ∧
        (∑' i, ∫ x : X, (φ i x) ^ 2 ∂(m : Measure X)) = ∫ x : X, k₁ x x ∂(m : Measure X) := by
    have h_lint :
        (∑' i, ∫⁻ x : X, ENNReal.ofReal ((φ i x) ^ 2) ∂(m : Measure X)) =
          ∫⁻ x : X, ENNReal.ofReal (k₁ x x) ∂(m : Measure X) := by
      rw [← lintegral_tsum (f := fun i : ι ↦ fun x : X ↦ ENNReal.ofReal ((φ i x) ^ 2))
        fun i ↦ ((φ i).continuous.pow 2).measurable.ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have hφ_sq (i : ι) : ENNReal.ofReal ((φ i x) ^ 2) =
          ENNReal.ofReal (inner ℝ (b i) (hk₁_psd.kolmogorovFeature x) ^ 2) := rfl
      have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
      simp_rw [hφ_sq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        (h_summ_sq (hk₁_psd.kolmogorovFeature x)), h_parseval (hk₁_psd.kolmogorovFeature x), hsq]
    have hk_int : Integrable (fun x : X ↦ k₁ x x) (m : Measure X) :=
      Integrable.of_bound
        (hk₁_cont.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable C₀
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x x)
    have hdiag_nn : ∀ x : X, 0 ≤ k₁ x x := fun x ↦ by
      have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
      rw [← hsq]; exact sq_nonneg _
    have h_ofReal (i : ι) :
        ENNReal.ofReal (∫ x : X, (φ i x) ^ 2 ∂(m : Measure X)) =
          ∫⁻ x : X, ENNReal.ofReal ((φ i x) ^ 2) ∂(m : Measure X) :=
      ofReal_integral_eq_lintegral_ofReal (hsq_int m i) (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hsumm : Summable (fun i ↦ ∫ x : X, (φ i x) ^ 2 ∂(m : Measure X)) :=
      ENNReal.summable_toReal (by
        simp_rw [h_ofReal]
        rw [h_lint, ← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ hdiag_nn)]
        exact ENNReal.ofReal_ne_top) |>.congr fun i ↦
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
    refine ⟨hsumm, ?_⟩
    have h1 := ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsumm
    simp_rw [h_ofReal] at h1
    rw [h_lint, ← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ hdiag_nn)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg hdiag_nn)).mp h1
  rw [Metric.continuous_iff']
  intro μ₀ ε hε
  let η : ℝ := ε ^ 2 / 16
  have hη : 0 < η := by positivity
  obtain ⟨hsumm₀, h_sum_eq⟩ := h_diag_tsum μ₀
  obtain ⟨F, hF⟩ := ((Summable.hasSum hsumm₀).eventually
    (Metric.ball_mem_nhds _ (div_pos hη (by norm_num : (0 : ℝ) < 4)))).exists
  rw [Real.dist_eq, h_sum_eq] at hF
  let rF : BoundedContinuousFunction X ℝ :=
    { toFun := fun x ↦ k₁ x x - ∑ i ∈ F, (φ i x) ^ 2
      continuous_toFun := by
        have h1 : Continuous (fun x : X ↦ k₁ x x) :=
          hk₁_cont.comp (continuous_id.prodMk continuous_id)
        have h2 : Continuous (fun x : X ↦ ∑ i ∈ F, (φ i x) ^ 2) := by
          classical
          refine Finset.induction_on F (by simp [continuous_const]) fun a s ha ih ↦ ?_
          have heq : (fun x : X ↦ ∑ i ∈ insert a s, (φ i x) ^ 2) =
              (fun x : X ↦ (φ a x) ^ 2) + (fun x : X ↦ ∑ i ∈ s, (φ i x) ^ 2) := by
            ext x; simp [Finset.sum_insert ha]
          rw [heq]
          exact ((φ a).continuous.pow 2).add ih
        exact h1.sub h2
      map_bounded' := ⟨2 * C₀, fun x y ↦ by
        rw [Real.dist_eq]
        have hr_nn (z : X) : 0 ≤ k₁ z z - ∑ i ∈ F, (φ i z) ^ 2 := by
          rw [← h_parseval_pt z, sub_nonneg]
          exact (h_summ_sq (hk₁_psd.kolmogorovFeature z)).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
        have hr_le (z : X) : k₁ z z - ∑ i ∈ F, (φ i z) ^ 2 ≤ C₀ := by
          have hsum_nn : 0 ≤ ∑ i ∈ F, (φ i z) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith [(le_abs_self (k₁ z z)).trans (hk₁_bd₀ z z)]
        rw [abs_le]
        constructor <;> linarith [hr_nn x, hr_nn y, hr_le x, hr_le y]⟩ }
  have hrF_int (μ : ProbabilityMeasure X) :
      ∫ x : X, rF x ∂(μ : Measure X) =
        ∫ x : X, k₁ x x ∂(μ : Measure X) - ∑ i ∈ F, ∫ x : X, (φ i x) ^ 2 ∂(μ : Measure X) := by
    have hk_int : Integrable (fun x : X ↦ k₁ x x) (μ : Measure X) :=
      Integrable.of_bound
        (hk₁_cont.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable C₀
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ x x)
    have hsum_int_eq :
        Integrable (fun x : X ↦ ∑ i ∈ F, (φ i x) ^ 2) (μ : Measure X) ∧
          (∫ x : X, (∑ i ∈ F, (φ i x) ^ 2) ∂(μ : Measure X)) =
            ∑ i ∈ F, ∫ x : X, (φ i x) ^ 2 ∂(μ : Measure X) := by
      classical
      refine Finset.induction_on F ⟨by simp, by simp⟩ fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact ⟨(hsq_int μ a).add ih.1,
        (integral_add (hsq_int μ a) ih.1).trans (congrArg _ ih.2)⟩
    change ∫ x : X, (k₁ x x - ∑ i ∈ F, (φ i x) ^ 2) ∂(μ : Measure X) = _
    rw [integral_sub hk_int hsum_int_eq.1, hsum_int_eq.2]
  have hrF_μ₀ : ∫ x : X, rF x ∂(μ₀ : Measure X) < η / 4 := by
    rw [hrF_int μ₀]
    dsimp only at hF
    exact (abs_lt.mp (by rwa [abs_sub_comm] at hF)).2
  have h_open_r : ∀ᶠ (μ : ProbabilityMeasure X) in 𝓝 μ₀,
      |∫ x : X, rF x ∂(μ : Measure X) - ∫ x : X, rF x ∂(μ₀ : Measure X)| < η / 4 :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction rF).continuousAt.tendsto.sub
      tendsto_const_nhds).norm.eventually
      (gt_mem_nhds (by simpa using div_pos hη (by norm_num : (0 : ℝ) < 4)))
  have h_open_F : ∀ᶠ (μ : ProbabilityMeasure X) in 𝓝 μ₀, ∀ i ∈ F,
      |∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)| <
        Real.sqrt (η / (2 * (F.card + 1))) := by
    rw [eventually_all_finset F]
    intro i _
    have hrad_pos : 0 < Real.sqrt (η / (2 * ((F.card : ℝ) + 1))) :=
      Real.sqrt_pos.mpr (div_pos hη (by positivity))
    have hcont_i :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (φ i)).continuousAt
        (x := μ₀)
    exact (hcont_i.tendsto.sub tendsto_const_nhds).norm.eventually
      (gt_mem_nhds (by simpa using hrad_pos))
  filter_upwards [h_open_r, h_open_F] with μ hrμ hFμ
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' hε]
  have h_norm_sq : ‖hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
      hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X)‖ ^ 2 =
      (∑ i ∈ F, (∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)) ^ 2) +
      ∑' i : {i : ι // i ∈ (F : Set ι)ᶜ},
        (∫ x : X, φ i.1 x ∂(μ : Measure X) - ∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2 := by
    have hp := (h_parseval
      (hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
        hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X))).symm
    have hterm (i : ι) :
        (inner ℝ (b i) (hk₁_psd.kernelMeanEmbedding (μ : Measure X) -
          hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X))) ^ 2 =
        (∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)) ^ 2 := by
      rw [inner_sub_right, hinner_kme μ i, hinner_kme μ₀ i]
    simp_rw [hterm] at hp
    have hsumm_diff : Summable (fun i ↦
        (∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)) ^ 2) :=
      (h_summ_sq _).congr fun i ↦ hterm i
    rw [hp, ← hsumm_diff.sum_add_tsum_compl (s := F)]
  have h_head : (∑ i ∈ F, (∫ x : X, φ i x ∂(μ : Measure X) -
      ∫ x : X, φ i x ∂(μ₀ : Measure X)) ^ 2) < η / 2 := by
    calc ∑ i ∈ F, (∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)) ^ 2
      _ ≤ ∑ _ ∈ F, (η / (2 * (F.card + 1))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt := hFμ i hi
        rw [← sq_abs]
        calc |∫ x : X, φ i x ∂(μ : Measure X) - ∫ x : X, φ i x ∂(μ₀ : Measure X)| ^ 2
          _ ≤ (Real.sqrt (η / (2 * (F.card + 1)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
          _ = η / (2 * (F.card + 1)) := Real.sq_sqrt (by positivity)
      _ = (F.card : ℝ) * (η / (2 * (F.card + 1))) := by simp
      _ < η / 2 := by
        have hcard : (F.card : ℝ) < (F.card : ℝ) + 1 := by linarith
        calc (F.card : ℝ) * (η / (2 * (F.card + 1)))
          _ < ((F.card : ℝ) + 1) * (η / (2 * (F.card + 1))) := by gcongr
          _ = η / 2 := by field_simp
  have h_tail_m (m : ProbabilityMeasure X) :
      (∑' i : {i : ι // i ∈ (F : Set ι)ᶜ}, (∫ x : X, φ i.1 x ∂(m : Measure X)) ^ 2) ≤
        ∫ x : X, rF x ∂(m : Measure X) := by
    obtain ⟨hsumm_m, h_tsum_m⟩ := h_diag_tsum m
    have hcompl_eq :
        (∑' i : {i : ι // i ∈ (F : Set ι)ᶜ}, ∫ x : X, (φ i.1 x) ^ 2 ∂(m : Measure X)) =
          ∫ x : X, rF x ∂(m : Measure X) := by
      rw [hrF_int m, ← h_tsum_m, ← hsumm_m.sum_add_tsum_compl (s := F)]
      ring
    rw [← hcompl_eq]
    have hsub_m : Summable (fun i : {i : ι // i ∈ (F : Set ι)ᶜ} ↦
        ∫ x : X, (φ i.1 x) ^ 2 ∂(m : Measure X)) :=
      hsumm_m.subtype (fun i : ι ↦ i ∈ (F : Set ι)ᶜ)
    exact Summable.tsum_le_tsum (fun i ↦ h_jensen m i.1)
      (hsub_m.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ h_jensen m i.1)) hsub_m
  have h_tail :
      (∑' i : {i : ι // i ∈ (F : Set ι)ᶜ},
        (∫ x : X, φ i.1 x ∂(μ : Measure X) - ∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2) ≤
      2 * (∫ x : X, rF x ∂(μ : Measure X)) + 2 * (∫ x : X, rF x ∂(μ₀ : Measure X)) := by
    have h_pt (i : {i : ι // i ∈ (F : Set ι)ᶜ}) :
        (∫ x : X, φ i.1 x ∂(μ : Measure X) - ∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2 ≤
          2 * (∫ x : X, φ i.1 x ∂(μ : Measure X)) ^ 2 +
            2 * (∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2 := by
      nlinarith [sq_nonneg ((∫ x : X, φ i.1 x ∂(μ : Measure X)) +
        (∫ x : X, φ i.1 x ∂(μ₀ : Measure X)))]
    have hs1 : Summable (fun i : {i : ι // i ∈ (F : Set ι)ᶜ} ↦
        (∫ x : X, φ i.1 x ∂(μ : Measure X)) ^ 2) := by
      exact ((h_summ_sq (hk₁_psd.kernelMeanEmbedding (μ : Measure X))).congr
        fun i ↦ by rw [hinner_kme μ i]).subtype (fun i : ι ↦ i ∈ (F : Set ι)ᶜ)
    have hs2 : Summable (fun i : {i : ι // i ∈ (F : Set ι)ᶜ} ↦
        (∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2) := by
      exact ((h_summ_sq (hk₁_psd.kernelMeanEmbedding (μ₀ : Measure X))).congr
        fun i ↦ by rw [hinner_kme μ₀ i]).subtype (fun i : ι ↦ i ∈ (F : Set ι)ᶜ)
    calc ∑' i : {i : ι // i ∈ (F : Set ι)ᶜ},
          (∫ x : X, φ i.1 x ∂(μ : Measure X) - ∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2
      _ ≤ ∑' i : {i : ι // i ∈ (F : Set ι)ᶜ},
          (2 * (∫ x : X, φ i.1 x ∂(μ : Measure X)) ^ 2 +
            2 * (∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2) :=
        Summable.tsum_le_tsum h_pt
          (((hs1.mul_left 2).add (hs2.mul_left 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_pt)
          ((hs1.mul_left 2).add (hs2.mul_left 2))
      _ = 2 * (∑' i : {i : ι // i ∈ (F : Set ι)ᶜ}, (∫ x : X, φ i.1 x ∂(μ : Measure X)) ^ 2) +
          2 * (∑' i : {i : ι // i ∈ (F : Set ι)ᶜ}, (∫ x : X, φ i.1 x ∂(μ₀ : Measure X)) ^ 2) := by
        rw [(hs1.mul_left 2).tsum_add (hs2.mul_left 2), tsum_mul_left, tsum_mul_left]
      _ ≤ 2 * (∫ x : X, rF x ∂(μ : Measure X)) + 2 * (∫ x : X, rF x ∂(μ₀ : Measure X)) := by
        gcongr
        · exact h_tail_m μ
        · exact h_tail_m μ₀
  have hrμ_lt : ∫ x : X, rF x ∂(μ : Measure X) < η / 2 := by
    have h1 := (abs_lt.mp hrμ).2
    linarith
  rw [h_norm_sq]
  have h_tot : η / 2 + (2 * (η / 2) + 2 * (η / 4)) = 2 * η := by ring
  have h_eps : 2 * η < ε ^ 2 := by dsimp only [η]; nlinarith
  linarith

private lemma c0_span_dense_of_ispd
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ)
    (hc₀ : ∀ y : X, Tendsto (fun x : X ↦ k₁ y x) (cocompact X) (𝓝 0))
    (g : C₀(X, ℝ)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (y : Fin m → X),
      ∀ x : X, |g x - ∑ j : Fin m, a j * k₁ (y j) x| < θ := by
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hk₁_bd₀ (x y : X) : |k₁ x y| ≤ C₀ := (hk₁_bd x y).trans (le_max_left _ _)
  let k₁_c0 : X → C₀(X, ℝ) := fun y ↦
    { toFun := fun x ↦ k₁ y x
      continuous_toFun := hk₁_cont.comp (continuous_const.prodMk continuous_id)
      zero_at_infty' := hc₀ y }
  let S : Submodule ℝ C₀(X, ℝ) := Submodule.span ℝ (Set.range k₁_c0)
  have hg_mem : g ∈ S.topologicalClosure := by
    by_contra hnot
    obtain ⟨Λ, u, hΛ_S, hΛ_g⟩ := geometric_hahn_banach_closed_point
      S.topologicalClosure.convex S.isClosed_topologicalClosure hnot
    have hu_pos : 0 < u := by
      have h0 := hΛ_S 0 S.topologicalClosure.zero_mem
      simpa using h0
    have hΛ_ker : ∀ z ∈ S.topologicalClosure, Λ z = 0 := by
      intro z hz
      by_contra hne
      let t : ℝ := (|u| + 1) / Λ z
      have ht_mem : t • z ∈ S.topologicalClosure := S.topologicalClosure.smul_mem t hz
      have hlt := hΛ_S (t • z) ht_mem
      rw [map_smul, smul_eq_mul] at hlt
      dsimp only [t] at hlt
      rw [div_mul_cancel₀ _ hne] at hlt
      linarith [le_abs_self u]
    have hΛ_g_ne : Λ g ≠ 0 := by linarith
    let toC0 (f : C_c(X, ℝ)) : C₀(X, ℝ) := (f : C₀(X, ℝ))
    have h_norm_toC0 (f : C_c(X, ℝ)) (x : X) : |f x| ≤ ‖toC0 f‖ := by
      rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (toC0 f).toBCF.norm_coe_le_norm x
    let Λ_cc : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ Λ (toC0 f)
        map_add' := fun f₁ f₂ ↦ by
          have : toC0 (f₁ + f₂) = toC0 f₁ + toC0 f₂ := by ext x; rfl
          rw [this, map_add]
        map_smul' := fun r f ↦ by
          have : toC0 (r • f) = r • toC0 f := by ext x; rfl
          rw [this, map_smul, RingHom.id_apply] }
    have hΛ_bdd : ∀ f : C_c(X, ℝ), BddAbove (Λ_cc '' Set.Icc 0 f) := by
      intro f
      refine ⟨‖Λ‖ * ‖toC0 f‖, ?_⟩
      rintro _ ⟨h, ⟨hh0, hhf⟩, rfl⟩
      have h_le_norm : ‖toC0 h‖ ≤ ‖toC0 f‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
          BoundedContinuousFunction.norm_le (norm_nonneg _)]
        intro x
        change ‖h x‖ ≤ ‖toC0 f‖
        rw [Real.norm_of_nonneg (hh0 x)]
        exact (hhf x).trans ((le_abs_self _).trans (h_norm_toC0 f x))
      calc Λ_cc h
        _ ≤ |Λ (toC0 h)| := le_abs_self _
        _ ≤ ‖Λ‖ * ‖toC0 h‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * ‖toC0 f‖ := by gcongr
    let ν₁ : Measure X := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.posPart Λ_cc hΛ_bdd)
    let ν₂ : Measure X := _root_.RealRMK.rieszMeasure (TauCeti.RealRMK.negPart Λ_cc hΛ_bdd)
    have hν₁_fin : IsFiniteMeasure ν₁ := by
      refine ⟨?_⟩
      let c := _root_.rieszContent
        (CompactlySupportedContinuousMap.toNNRealLinear (TauCeti.RealRMK.posPart Λ_cc hΛ_bdd))
      change c.measure Set.univ < ⊤
      rw [c.measure_apply, c.outerMeasure_of_isOpen Set.univ isOpen_univ]
      swap
      · exact MeasurableSet.univ
      refine (iSup₂_le fun K _ ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ‖Λ‖ * 1))
      rw [← Content.measure_eq_content_of_regular c
        (_root_.contentRegular_rieszContent
          (CompactlySupportedContinuousMap.toNNRealLinear (TauCeti.RealRMK.posPart Λ_cc hΛ_bdd))) K]
      obtain ⟨χ, hχ1, hχ_supp, _, hχ_range⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen K.2 isOpen_univ (Set.subset_univ _)
      let η_cc : C_c(X, ℝ) := ⟨χ, hχ_supp⟩
      have hη_nonneg : (0 : C_c(X, ℝ)) ≤ η_cc := fun x ↦ (hχ_range x).1
      have hpos_le : TauCeti.RealRMK.posPart Λ_cc hΛ_bdd η_cc ≤ ‖Λ‖ * 1 := by
        refine TauCeti.RealRMK.posPart_apply_le hΛ_bdd hη_nonneg fun h hh0 hhη ↦ ?_
        have h_le : ‖toC0 h‖ ≤ 1 := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
            BoundedContinuousFunction.norm_le zero_le_one]
          intro x
          change ‖h x‖ ≤ 1
          rw [Real.norm_of_nonneg (hh0 x)]
          exact (hhη x).trans ((hχ_range x).2)
        calc Λ_cc h
          _ ≤ |Λ (toC0 h)| := le_abs_self _
          _ ≤ ‖Λ‖ * ‖toC0 h‖ := Λ.le_opNorm _
          _ ≤ ‖Λ‖ * 1 := by gcongr
      exact (_root_.RealRMK.rieszMeasure_le_of_eq_one
        (TauCeti.RealRMK.posPart Λ_cc hΛ_bdd) hη_nonneg K.2 hχ1).trans
        (ENNReal.ofReal_le_ofReal hpos_le)
    have hν₂_fin : IsFiniteMeasure ν₂ := by
      refine ⟨?_⟩
      let c := _root_.rieszContent
        (CompactlySupportedContinuousMap.toNNRealLinear (TauCeti.RealRMK.negPart Λ_cc hΛ_bdd))
      change c.measure Set.univ < ⊤
      rw [c.measure_apply, c.outerMeasure_of_isOpen Set.univ isOpen_univ]
      swap
      · exact MeasurableSet.univ
      refine (iSup₂_le fun K _ ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ‖Λ‖ * 1))
      rw [← Content.measure_eq_content_of_regular c
        (_root_.contentRegular_rieszContent
          (CompactlySupportedContinuousMap.toNNRealLinear (TauCeti.RealRMK.negPart Λ_cc hΛ_bdd))) K]
      obtain ⟨χ, hχ1, hχ_supp, _, hχ_range⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen K.2 isOpen_univ (Set.subset_univ _)
      let η_cc : C_c(X, ℝ) := ⟨χ, hχ_supp⟩
      have hη_nonneg : (0 : C_c(X, ℝ)) ≤ η_cc := fun x ↦ (hχ_range x).1
      have hneg_le : TauCeti.RealRMK.negPart Λ_cc hΛ_bdd η_cc ≤ ‖Λ‖ * 1 := by
        refine TauCeti.RealRMK.negPart_apply_le hΛ_bdd hη_nonneg fun h hh0 hhη ↦ ?_
        have h_le : ‖toC0 h‖ ≤ 1 := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
            BoundedContinuousFunction.norm_le zero_le_one]
          intro x
          change ‖h x‖ ≤ 1
          rw [Real.norm_of_nonneg (hh0 x)]
          exact (hhη x).trans ((hχ_range x).2)
        calc -Λ_cc h
          _ ≤ |Λ (toC0 h)| := neg_le_abs _
          _ ≤ ‖Λ‖ * ‖toC0 h‖ := Λ.le_opNorm _
          _ ≤ ‖Λ‖ * 1 := by gcongr
      exact (_root_.RealRMK.rieszMeasure_le_of_eq_one
        (TauCeti.RealRMK.negPart Λ_cc hΛ_bdd) hη_nonneg K.2 hχ1).trans
        (ENNReal.ofReal_le_ofReal hneg_le)
    have hΛ_c0 (h : C₀(X, ℝ)) : Λ h = ∫ x : X, h x ∂ν₁ - ∫ x : X, h x ∂ν₂ := by
      let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      have hr_pos (n : ℕ) : 0 < r n := by positivity
      have hKn_comp (n : ℕ) : IsCompact {x : X | r n ≤ |h x|} := by
        have hmem := (zero_at_infty h) (Metric.ball_mem_nhds (0 : ℝ) (hr_pos n))
        rw [Filter.mem_map, Filter.mem_cocompact] at hmem
        obtain ⟨K₀, hK₀, hsub⟩ := hmem
        have hsub' : {x : X | r n ≤ |h x|} ⊆ K₀ := by
          intro x hx
          by_contra hxK
          have hb : h x ∈ Metric.ball (0 : ℝ) (r n) := hsub hxK
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
          exact (not_lt_of_ge hx) hb
        exact hK₀.of_isClosed_subset
          (isClosed_le continuous_const (continuous_abs.comp h.continuous)) hsub'
      have hex_approx : ∀ n : ℕ, ∃ fn : C_c(X, ℝ),
          (∀ x : X, |fn x - h x| ≤ r n) ∧ (∀ x : X, |fn x| ≤ ‖h‖) := by
        intro n
        obtain ⟨χn, hχn1, hχn_supp, _, hχn_range⟩ :=
          exists_continuousMap_one_of_isCompact_subset_isOpen (hKn_comp n) isOpen_univ
            (Set.subset_univ _)
        let fn : C_c(X, ℝ) := ⟨⟨fun x ↦ χn x * h x, by fun_prop⟩,
          HasCompactSupport.mul_right hχn_supp⟩
        refine ⟨fn, fun x ↦ ?_, fun x ↦ ?_⟩
        · change |χn x * h x - h x| ≤ r n
          by_cases hx : x ∈ {x : X | r n ≤ |h x|}
          · have h1 := hχn1 hx
            simp only [Pi.one_apply] at h1
            simp [h1, (hr_pos n).le]
          · have hlt : |h x| < r n := lt_of_not_ge hx
            have h0 : 0 ≤ χn x := (hχn_range x).1
            have h1 : χn x ≤ 1 := (hχn_range x).2
            have heq : χn x * h x - h x = -(1 - χn x) * h x := by ring
            rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
            nlinarith [abs_nonneg (h x)]
        · change |χn x * h x| ≤ ‖h‖
          rw [abs_mul, abs_of_nonneg (hχn_range x).1]
          calc χn x * |h x|
            _ ≤ 1 * ‖h‖ := by
              gcongr
              · exact (hχn_range x).2
              · rw [← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
                exact h.toBCF.norm_coe_le_norm x
            _ = ‖h‖ := one_mul _
      choose fn hfn_err hfn_bd using hex_approx
      have hfn_lim : Tendsto (fun n ↦ toC0 (fn n)) atTop (𝓝 h) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        filter_upwards [eventually_ge_atTop N] with n hn
        have h_le : ‖toC0 (fn n) - h‖ ≤ r n := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
            BoundedContinuousFunction.norm_le (hr_pos n).le]
          intro x
          change |fn n x - h x| ≤ r n
          exact hfn_err n x
        rw [dist_eq_norm]
        refine h_le.trans_lt ?_
        dsimp only [r]
        rw [div_lt_iff₀ (by positivity)]
        have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : δ * (1 / δ) = 1 := mul_one_div_cancel hδ.ne'
        nlinarith
      have h_lhs : Tendsto (fun n ↦ Λ (toC0 (fn n))) atTop (𝓝 (Λ h)) :=
        (Λ.continuous.tendsto h).comp hfn_lim
      have h_int_lim (m : Measure X) [IsFiniteMeasure m] :
          Tendsto (fun n ↦ ∫ x : X, fn n x ∂m) atTop (𝓝 (∫ x : X, h x ∂m)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ : X ↦ ‖h‖)
          (fun n ↦ (fn n).continuous.aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hfn_bd n x)
          (ae_of_all _ fun x ↦ ?_)
        rw [Metric.tendsto_nhds]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [Real.dist_eq]
        calc |fn n x - h x|
          _ ≤ r n := hfn_err n x
          _ < δ := by
            dsimp only [r]
            rw [div_lt_iff₀ (by positivity)]
            have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have h1 : δ * (1 / δ) = 1 := mul_one_div_cancel hδ.ne'
            nlinarith
      have h_rhs : Tendsto (fun n ↦ Λ (toC0 (fn n))) atTop
          (𝓝 (∫ x : X, h x ∂ν₁ - ∫ x : X, h x ∂ν₂)) := by
        have heq (n : ℕ) : Λ (toC0 (fn n)) = ∫ x : X, fn n x ∂ν₁ - ∫ x : X, fn n x ∂ν₂ :=
          (TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
            hΛ_bdd (fn n)).symm
        simp_rw [heq]
        exact (h_int_lim ν₁).sub (h_int_lim ν₂)
      exact tendsto_nhds_unique h_lhs h_rhs
    let σ : SignedMeasure X := signedDiff ν₁ ν₂
    have hσ_sd : signedDoubleIntegral σ k₁ = 0 := by
      have hk_int (m : Measure X) [IsFiniteMeasure m] (y : X) :
          Integrable (fun x : X ↦ k₁ y x) m :=
        Integrable.of_bound
          (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          C₀ (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ y x)
      have h_inner (y : X) : signedIntegral σ (fun x ↦ k₁ y x) = 0 := by
        have hk_eq : (fun x : X ↦ k₁ y x) = ⇑(k₁_c0 y) := rfl
        rw [signedIntegral_signedDiff ν₁ ν₂ (hk_int ν₁ y) (hk_int ν₂ y), hk_eq, ← hΛ_c0 (k₁_c0 y)]
        exact hΛ_ker (k₁_c0 y) (S.le_topologicalClosure (Submodule.subset_span ⟨y, rfl⟩))
      rw [signedDoubleIntegral_def]
      simp_rw [h_inner]
      rw [signedIntegral_def]
      simp
    have hσ0 : σ = 0 := by
      by_contra hne
      exact (hk₁_ispd σ (Set.mem_univ σ) hne).ne' hσ_sd
    have hν12 : ν₁ = ν₂ := (signedDiff_eq_zero_iff ν₁ ν₂).mp hσ0
    exact hΛ_g_ne (by rw [hΛ_c0 g, hν12, sub_self])
  have hg_cl : g ∈ closure (S : Set C₀(X, ℝ)) := hg_mem
  rw [Metric.mem_closure_iff] at hg_cl
  obtain ⟨u, huS, hgu⟩ := hg_cl θ hθ
  have huS' : u ∈ Submodule.span ℝ (Set.range k₁_c0) := huS
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at huS'
  obtain ⟨c, rfl⟩ := huS'
  let s : Finset X := c.support
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  refine ⟨s.card, fun j ↦ c (e j).1, fun j ↦ (e j).1, fun x ↦ ?_⟩
  have hsum_eq : (∑ j : Fin s.card, c (e j).1 * k₁ (e j).1 x) =
      (c.sum fun y r ↦ r • k₁_c0 y) x := by
    rw [Fintype.sum_equiv e (fun j ↦ c (e j).1 * k₁ (e j).1 x)
      (fun y : s ↦ c y.1 • k₁_c0 y.1 x) (fun _ ↦ by dsimp only [k₁_c0]; rfl)]
    rw [Finset.sum_coe_sort s (fun y ↦ c y • k₁_c0 y x)]
    change (∑ y ∈ c.support, c y • k₁_c0 y x) = (c.sum fun y r ↦ r • k₁_c0 y) x
    simp [Finsupp.sum]
  rw [hsum_eq]
  calc |g x - (c.sum fun y r ↦ r • k₁_c0 y) x|
    _ = ‖(g - c.sum fun y r ↦ r • k₁_c0 y) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g - c.sum fun y r ↦ r • k₁_c0 y‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (g - c.sum fun y r ↦ r • k₁_c0 y).toBCF.norm_coe_le_norm x
    _ = dist g (c.sum fun y r ↦ r • k₁_c0 y) := (dist_eq_norm _ _).symm
    _ < θ := hgu

/-- On any locally compact Hausdorff Borel space `X`, if $k_1$ is continuous, bounded,
integrally strictly positive definite on $\mathcal{M}(\mathcal{X})$, and $k_1(y, \cdot) \in C_0(X)$
for all $y \in X$, then the kernel mean embedding $\mu \mapsto \Phi_{k_1}(\mu)$ is a topological
embedding of the space of Radon probability measures into $H_{k_1}$
(Simon-Gabriel et al. 2020, Theorem 7; used in Theorem 5.1 Part 1). -/
theorem kernelMeanEmbedding_prob_isEmbedding_lch
    {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {k₁ : X → X → ℝ} (hk₁_psd : Matrix.PosSemidef k₁)
    (hk₁_cont : Continuous (Function.uncurry k₁))
    {C : ℝ} (hk₁_bd : ∀ x x' : X, |k₁ x x'| ≤ C)
    (hk₁_ispd : IsIntegrallyStrictlyPosDef k₁ Set.univ)
    (hc₀ : ∀ y : X, Tendsto (fun x : X ↦ k₁ y x) (cocompact X) (𝓝 0))
    [TopologicalSpace.SeparableSpace hk₁_psd.KolmogorovSpace] :
    Topology.IsEmbedding
      (fun μ : {μ : ProbabilityMeasure X // (μ : Measure X).InnerRegularCompactLTTop} ↦
        hk₁_psd.kernelMeanEmbedding (μ.1 : Measure X)) := by
  have : SecondCountableTopology hk₁_psd.KolmogorovSpace :=
    UniformSpace.secondCountable_of_separable _
  have : SecondCountableTopologyEither X hk₁_psd.KolmogorovSpace := ⟨Or.inr inferInstance⟩
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hk₁_bd₀ (x y : X) : |k₁ x y| ≤ C₀ := (hk₁_bd x y).trans (le_max_left _ _)
  let Φ : {μ : ProbabilityMeasure X // (μ : Measure X).InnerRegularCompactLTTop} →
      hk₁_psd.KolmogorovSpace :=
    fun μ ↦ hk₁_psd.kernelMeanEmbedding (μ.1 : Measure X)
  have hΦ_cont : Continuous Φ :=
    (kernelMeanEmbedding_prob_continuous_of_separable_rkhs hk₁_psd hk₁_cont hk₁_bd).comp
      continuous_subtype_val
  have hfeat_cont : Continuous hk₁_psd.kolmogorovFeature :=
    Matrix.PosSemidef.continuous_kolmogorovFeature hk₁_psd hk₁_cont
  have hfeat (m : Measure X) [IsFiniteMeasure m] : Integrable hk₁_psd.kolmogorovFeature m := by
    have hdiag : Integrable (fun x : X ↦ Real.sqrt (k₁ x x)) m :=
      Integrable.of_bound
        (Real.continuous_sqrt.comp
          (hk₁_cont.comp (continuous_id.prodMk continuous_id))).aestronglyMeasurable
        (Real.sqrt C₀)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ x x)))
    refine Integrable.mono' hdiag hfeat_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hsq : ‖hk₁_psd.kolmogorovFeature x‖ ^ 2 = k₁ x x := by simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hΦ_inj : Function.Injective Φ := by
    intro μ ν h_eq
    dsimp only [Φ] at h_eq
    let σ : SignedMeasure X := signedDiff (μ.1 : Measure X) (ν.1 : Measure X)
    have hσ_tot : Integrable hk₁_psd.kolmogorovFeature (totalVarMeasure σ) :=
      ((hfeat (μ.1 : Measure X)).mono_measure (posPart_signedDiff_le _ _)).add_measure
        ((hfeat (ν.1 : Measure X)).mono_measure (negPart_signedDiff_le _ _))
    have h_emb_eq : signedKernelMeanEmbedding hk₁_psd σ =
        hk₁_psd.kernelMeanEmbedding (μ.1 : Measure X) -
          hk₁_psd.kernelMeanEmbedding (ν.1 : Measure X) := by
      rw [signedKernelMeanEmbedding_def]
      have h_add_meas : posPart σ + (ν.1 : Measure X) = negPart σ + (μ.1 : Measure X) := by
        rw [add_comm (posPart σ), add_comm (negPart σ)]
        exact (signedDiff_measure_eq (μ.1 : Measure X) (ν.1 : Measure X)).symm
      have h_kme_add (m₁ m₂ : Measure X) (hm₁ : Integrable hk₁_psd.kolmogorovFeature m₁)
          (hm₂ : Integrable hk₁_psd.kolmogorovFeature m₂) :
          hk₁_psd.kernelMeanEmbedding (m₁ + m₂) =
            hk₁_psd.kernelMeanEmbedding m₁ + hk₁_psd.kernelMeanEmbedding m₂ := by
        rw [hk₁_psd.kernelMeanEmbedding_def, hk₁_psd.kernelMeanEmbedding_def,
          hk₁_psd.kernelMeanEmbedding_def, integral_add_measure hm₁ hm₂]
      have h1 : hk₁_psd.kernelMeanEmbedding (posPart σ) +
          hk₁_psd.kernelMeanEmbedding (ν.1 : Measure X) =
          hk₁_psd.kernelMeanEmbedding (negPart σ) +
          hk₁_psd.kernelMeanEmbedding (μ.1 : Measure X) := by
        rw [← h_kme_add (posPart σ) (ν.1 : Measure X)
              ((hfeat (μ.1 : Measure X)).mono_measure (posPart_signedDiff_le _ _)) (hfeat _),
            ← h_kme_add (negPart σ) (μ.1 : Measure X)
              ((hfeat (ν.1 : Measure X)).mono_measure (negPart_signedDiff_le _ _)) (hfeat _),
            h_add_meas]
      rw [add_comm (hk₁_psd.kernelMeanEmbedding (negPart σ))] at h1
      exact sub_eq_sub_iff_add_eq_add.mpr h1
    have h_sd0 : signedDoubleIntegral σ k₁ = 0 := by
      rw [← norm_signedKernelMeanEmbedding_sq hk₁_psd hσ_tot, h_emb_eq, h_eq, sub_self, norm_zero]
      ring
    have hσ0 : σ = 0 := by
      by_contra hne
      exact (hk₁_ispd σ (Set.mem_univ σ) hne).ne' h_sd0
    exact Subtype.ext
      (Subtype.ext ((signedDiff_eq_zero_iff (μ.1 : Measure X) (ν.1 : Measure X)).mp hσ0))
  refine { toIsInducing := ?_, injective := hΦ_inj }
  rw [Topology.isInducing_iff_nhds]
  intro μ₀
  refine le_antisymm (tendsto_iff_comap.mp (hΦ_cont.tendsto μ₀)) ?_
  rw [← Filter.tendsto_id', nhds_subtype_eq_comap, tendsto_comap_iff,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := min (ε / (6 * M)) 1
  have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_le_eps : η ≤ ε / (6 * M) := min_le_left _ _
  have h_one_sub_lt : ENNReal.ofReal (1 - η) < (μ₀.1 : Measure X) Set.univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨K, _, hK_comp, hK_gt⟩ :=
    μ₀.2.innerRegular ⟨isOpen_univ.measurableSet, measure_ne_top _ _⟩
      (ENNReal.ofReal (1 - η)) h_one_sub_lt
  have hK_real : 1 - η < (μ₀.1 : Measure X).real K := by
    dsimp only [Measure.real]
    have hne : (μ₀.1 : Measure X) K ≠ ⊤ := measure_ne_top _ K
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp
      ((ENNReal.ofReal_toReal hne).symm ▸ hK_gt)
  have hKc_real : (μ₀.1 : Measure X).real Kᶜ < η := by
    have hsum := probReal_add_probReal_compl (μ := (μ₀.1 : Measure X)) hK_comp.measurableSet
    linarith
  obtain ⟨χ, hχ1, hχ_supp, _, hχ_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp isOpen_univ (Set.subset_univ K)
  have h_comp_c0 {g : X → ℝ} (hg : HasCompactSupport g) : Tendsto g (cocompact X) (𝓝 0) :=
    tendsto_nhds.mpr fun U hU h0U ↦
      Filter.mem_of_superset (mem_cocompact.mpr ⟨tsupport g, hg, subset_rfl⟩)
        fun x hx ↦ by
          change g x ∈ U
          have hx' : x ∉ tsupport g := hx
          rw [image_eq_zero_of_notMem_tsupport hx']
          exact h0U
  let χ₀ : C₀(X, ℝ) :=
    { toFun := χ, continuous_toFun := χ.continuous,
      zero_at_infty' := h_comp_c0 hχ_supp }
  let g₀ : C₀(X, ℝ) :=
    { toFun := fun x ↦ χ x * f x
      continuous_toFun := by fun_prop
      zero_at_infty' := h_comp_c0 (HasCompactSupport.mul_right hχ_supp) }
  have h_approx_int (h : C₀(X, ℝ)) {θ : ℝ} (hθ : 0 < θ) :
      ∃ δ > 0, ∀ μ : {μ : ProbabilityMeasure X // (μ : Measure X).InnerRegularCompactLTTop},
        ‖Φ μ - Φ μ₀‖ < δ →
          |∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X)| < 3 * θ := by
    obtain ⟨m, a, y, happ⟩ := c0_span_dense_of_ispd hk₁_cont hk₁_bd hk₁_ispd hc₀ h hθ
    let A : ℝ := ∑ j : Fin m, |a j|
    let δ : ℝ := θ / ((A + 1) * (Real.sqrt C₀ + 1))
    refine ⟨δ, by positivity, fun μ hμ_dist ↦ ?_⟩
    let c : X → ℝ := fun x ↦ ∑ j : Fin m, a j * k₁ (y j) x
    have hc_sum_int (p : ProbabilityMeasure X) (s : Finset (Fin m)) :
        Integrable (fun x : X ↦ ∑ j ∈ s, a j * k₁ (y j) x) (p : Measure X) ∧
          (∫ x : X, (∑ j ∈ s, a j * k₁ (y j) x) ∂(p : Measure X)) =
            ∑ j ∈ s, ∫ x : X, a j * k₁ (y j) x ∂(p : Measure X) := by
      refine Finset.induction_on s ⟨by simp, by simp⟩ fun b t hb ih ↦ ?_
      have hterm : Integrable (fun x : X ↦ a b * k₁ (y b) x) (p : Measure X) :=
        (Integrable.of_bound
          (hk₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          C₀ (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hk₁_bd₀ (y b) x)).const_mul _
      simp only [Finset.sum_insert hb]
      exact ⟨hterm.add ih.1, (integral_add hterm ih.1).trans (congrArg _ ih.2)⟩
    have hc_int (p : ProbabilityMeasure X) : Integrable c (p : Measure X) :=
      (hc_sum_int p Finset.univ).1
    have h_err_p (p : ProbabilityMeasure X) :
        |∫ x : X, h x ∂(p : Measure X) - ∫ x : X, c x ∂(p : Measure X)| ≤ θ := by
      change |∫ x : X, h.toBCF x ∂(p : Measure X) - ∫ x : X, c x ∂(p : Measure X)| ≤ θ
      rw [← integral_sub (h.toBCF.integrable (p : Measure X)) (hc_int p)]
      exact (norm_integral_le_of_norm_le_const (C := θ)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (happ x).le)).trans
        (by rw [probReal_univ (μ := (p : Measure X)), mul_one])
    have h_k_inner (p : ProbabilityMeasure X) (z : X) :
        ∫ x : X, k₁ z x ∂(p : Measure X) =
          inner ℝ (hk₁_psd.kolmogorovFeature z) (hk₁_psd.kernelMeanEmbedding (p : Measure X)) := by
      rw [hk₁_psd.kernelMeanEmbedding_def]
      have hcomm := ((innerSL ℝ (hk₁_psd.kolmogorovFeature z)).integral_comp_comm
        (hfeat (p : Measure X))).symm
      have hinner (x : X) :
          inner ℝ (hk₁_psd.kolmogorovFeature z) (hk₁_psd.kolmogorovFeature x) = k₁ z x := by simp
      simpa [innerSL_apply_apply, hinner] using hcomm.symm
    have h_c_diff :
        |∫ x : X, c x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ₀.1 : Measure X)| < θ := by
      have hint_eq (p : ProbabilityMeasure X) :
          ∫ x : X, c x ∂(p : Measure X) =
            ∑ j : Fin m, a j * inner ℝ (hk₁_psd.kolmogorovFeature (y j))
              (hk₁_psd.kernelMeanEmbedding (p : Measure X)) := by
        dsimp only [c]
        rw [(hc_sum_int p Finset.univ).2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, h_k_inner p (y j)]
      rw [hint_eq μ.1, hint_eq μ₀.1, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin m, (a j * inner ℝ (hk₁_psd.kolmogorovFeature (y j)) (Φ μ) -
              a j * inner ℝ (hk₁_psd.kolmogorovFeature (y j)) (Φ μ₀))|
        _ ≤ ∑ j : Fin m, |a j * inner ℝ (hk₁_psd.kolmogorovFeature (y j)) (Φ μ - Φ μ₀)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, ← inner_sub_right]
        _ ≤ ∑ j : Fin m, |a j| * (Real.sqrt C₀ * ‖Φ μ - Φ μ₀‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hnorm_feat : ‖hk₁_psd.kolmogorovFeature (y j)‖ ≤ Real.sqrt C₀ := by
            have hsq : ‖hk₁_psd.kolmogorovFeature (y j)‖ ^ 2 = k₁ (y j) (y j) := by simp
            rw [← Real.sqrt_sq (norm_nonneg _), hsq]
            exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hk₁_bd₀ (y j) (y j)))
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hnorm_feat (norm_nonneg _))
        _ = A * (Real.sqrt C₀ * ‖Φ μ - Φ μ₀‖) := by rw [← Finset.sum_mul]
        _ ≤ (A + 1) * ((Real.sqrt C₀ + 1) * ‖Φ μ - Φ μ₀‖) := by
          have hA : A ≤ A + 1 := by linarith
          have hS : Real.sqrt C₀ ≤ Real.sqrt C₀ + 1 := by linarith
          have h1 : Real.sqrt C₀ * ‖Φ μ - Φ μ₀‖ ≤ (Real.sqrt C₀ + 1) * ‖Φ μ - Φ μ₀‖ :=
            mul_le_mul_of_nonneg_right hS (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_right hA (by positivity)).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ < (A + 1) * ((Real.sqrt C₀ + 1) * δ) := by
          gcongr
        _ = θ := by
          dsimp only [δ]
          field_simp
          exact div_self (by positivity)
    calc |∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X)|
      _ ≤ |∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ.1 : Measure X)| +
          |∫ x : X, c x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ₀.1 : Measure X)| +
          |∫ x : X, c x ∂(μ₀.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X)| := by
        have htri := abs_add_le
          (∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ.1 : Measure X))
          ((∫ x : X, c x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ₀.1 : Measure X)) +
            (∫ x : X, c x ∂(μ₀.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X)))
        have htri2 := abs_add_le
          (∫ x : X, c x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ₀.1 : Measure X))
          (∫ x : X, c x ∂(μ₀.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X))
        have heq : (∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ.1 : Measure X)) +
            ((∫ x : X, c x ∂(μ.1 : Measure X) - ∫ x : X, c x ∂(μ₀.1 : Measure X)) +
              (∫ x : X, c x ∂(μ₀.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X))) =
            ∫ x : X, h x ∂(μ.1 : Measure X) - ∫ x : X, h x ∂(μ₀.1 : Measure X) := by ring
        rw [heq] at htri
        linarith
      _ < θ + θ + θ := by
        have h_sym := abs_sub_comm (∫ x : X, c x ∂(μ₀.1 : Measure X))
          (∫ x : X, h x ∂(μ₀.1 : Measure X))
        linarith [h_err_p μ.1, h_c_diff, h_err_p μ₀.1]
      _ = 3 * θ := by ring
  obtain ⟨δ₁, hδ₁, h_chi_ball⟩ := h_approx_int χ₀ (by positivity : 0 < η / 3)
  obtain ⟨δ₂, hδ₂, h_g_ball⟩ := h_approx_int g₀ (by positivity : 0 < ε / 6)
  rw [Filter.eventually_comap]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (Φ μ₀) (lt_min hδ₁ hδ₂)) ?_
  intro y hy μ hμy
  rw [← hμy, Metric.mem_ball, dist_eq_norm] at hy
  have h_chi_diff := h_chi_ball μ (lt_of_lt_of_le hy (min_le_left _ _))
  have h_g_diff := h_g_ball μ (lt_of_lt_of_le hy (min_le_right _ _))
  have hχ₀_ge : 1 - η < ∫ x : X, χ₀ x ∂(μ₀.1 : Measure X) := by
    have h_ind_le : K.indicator (fun _ : X ↦ (1 : ℝ)) ≤ χ₀.toBCF := fun x ↦ by
      by_cases hx : x ∈ K
      · simp [hx, χ₀, hχ1 hx]
      · rw [Set.indicator_of_notMem hx]
        exact (hχ_range x).1
    have h_int_le := integral_mono
      ((integrable_const (1 : ℝ)).indicator hK_comp.measurableSet)
      (χ₀.toBCF.integrable (μ₀.1 : Measure X)) h_ind_le
    rw [integral_indicator_const 1 hK_comp.measurableSet, smul_eq_mul, mul_one] at h_int_le
    exact lt_of_lt_of_le hK_real h_int_le
  have hχ_gt : 1 - 2 * η < ∫ x : X, χ₀ x ∂(μ.1 : Measure X) := by
    have h1 := (abs_lt.mp h_chi_diff).1
    linarith
  have h_fg_err (p : ProbabilityMeasure X) :
      |∫ x : X, f x ∂(p : Measure X) - ∫ x : X, g₀ x ∂(p : Measure X)| ≤
        M * (1 - ∫ x : X, χ₀ x ∂(p : Measure X)) := by
    change |∫ x : X, f x ∂(p : Measure X) - ∫ x : X, g₀.toBCF x ∂(p : Measure X)| ≤ _
    rw [← integral_sub (f.integrable (p : Measure X)) (g₀.toBCF.integrable (p : Measure X))]
    have h_pt : (fun x : X ↦ f x - g₀.toBCF x) ≤ fun x : X ↦ M * (1 - χ₀.toBCF x) := fun x ↦ by
      dsimp only
      have h0 : 0 ≤ 1 - χ x := by linarith [(hχ_range x).2]
      have hfx : f x ≤ M := by
        have := f.norm_coe_le_norm x
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self (f x)]
      have heq : f x - g₀.toBCF x = (1 - χ x) * f x := by
        change f x - χ x * f x = (1 - χ x) * f x
        ring
      have hrhs : M * (1 - χ₀.toBCF x) = (1 - χ x) * M := by
        change M * (1 - χ x) = (1 - χ x) * M
        ring
      rw [heq, hrhs]
      exact mul_le_mul_of_nonneg_left hfx h0
    have h_neg_pt : (fun x : X ↦ g₀.toBCF x - f x) ≤ fun x : X ↦ M * (1 - χ₀.toBCF x) := fun x ↦ by
      dsimp only
      have h0 : 0 ≤ 1 - χ x := by linarith [(hχ_range x).2]
      have hfx : -f x ≤ M := by
        have := f.norm_coe_le_norm x
        rw [Real.norm_eq_abs] at this
        linarith [neg_le_abs (f x)]
      have heq : g₀.toBCF x - f x = (1 - χ x) * (-f x) := by
        change χ x * f x - f x = (1 - χ x) * (-f x)
        ring
      have hrhs : M * (1 - χ₀.toBCF x) = (1 - χ x) * M := by
        change M * (1 - χ x) = (1 - χ x) * M
        ring
      rw [heq, hrhs]
      exact mul_le_mul_of_nonneg_left hfx h0
    have h_dom_int : Integrable (fun x : X ↦ M * (1 - χ₀.toBCF x)) (p : Measure X) :=
      ((integrable_const (1 : ℝ)).sub (χ₀.toBCF.integrable (p : Measure X))).const_mul M
    have h_dom_val :
        (∫ x : X, M * (1 - χ₀.toBCF x) ∂(p : Measure X)) =
          M * (1 - ∫ x : X, χ₀ x ∂(p : Measure X)) := by
      rw [integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) (χ₀.toBCF.integrable (p : Measure X)),
        integral_const, probReal_univ (μ := (p : Measure X)), one_smul]
      rfl
    rw [abs_le]
    constructor
    · have h1 := integral_mono
        ((g₀.toBCF.integrable (p : Measure X)).sub (f.integrable (p : Measure X)))
        h_dom_int h_neg_pt
      have h_sub1 : (∫ x : X, (⇑g₀.toBCF - ⇑f) x ∂(p : Measure X)) =
          ∫ x : X, (g₀.toBCF x - f x) ∂(p : Measure X) := rfl
      rw [h_sub1, integral_sub (g₀.toBCF.integrable (p : Measure X)) (f.integrable (p : Measure X)),
        h_dom_val] at h1
      rw [integral_sub (f.integrable (p : Measure X)) (g₀.toBCF.integrable (p : Measure X))]
      linarith
    · have h1 := integral_mono
        ((f.integrable (p : Measure X)).sub (g₀.toBCF.integrable (p : Measure X)))
        h_dom_int h_pt
      have h_sub2 : (∫ x : X, (⇑f - ⇑g₀.toBCF) x ∂(p : Measure X)) =
          ∫ x : X, (f x - g₀.toBCF x) ∂(p : Measure X) := rfl
      rw [h_sub2, integral_sub (f.integrable (p : Measure X)) (g₀.toBCF.integrable (p : Measure X)),
        h_dom_val] at h1
      rw [integral_sub (f.integrable (p : Measure X)) (g₀.toBCF.integrable (p : Measure X))]
      linarith
  have h_sum_M : M * (2 * η) + M * η ≤ ε / 2 := by
    have h3 : 3 * η ≤ ε / (2 * M) := by
      calc 3 * η ≤ 3 * (ε / (6 * M)) := by gcongr
        _ = ε / (2 * M) := by ring_nf
    calc M * (2 * η) + M * η = M * (3 * η) := by ring
      _ ≤ M * (ε / (2 * M)) := by gcongr
      _ = ε / 2 := by field_simp
  have h_goal_eq : dist (∫ x : X, f x ∂(↑((Subtype.val ∘ id) μ) : Measure X))
      (∫ x : X, f x ∂(μ₀.1 : Measure X)) =
      |∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X)| := by
    rw [Real.dist_eq]; rfl
  rw [h_goal_eq]
  have h_tri : |∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X)| ≤
      |∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ.1 : Measure X)| +
      |∫ x : X, g₀ x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ₀.1 : Measure X)| +
      |∫ x : X, g₀ x ∂(μ₀.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X)| := by
    have h1 := abs_add_le
      (∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ.1 : Measure X))
      ((∫ x : X, g₀ x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ₀.1 : Measure X)) +
        (∫ x : X, g₀ x ∂(μ₀.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X)))
    have h2 := abs_add_le
      (∫ x : X, g₀ x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ₀.1 : Measure X))
      (∫ x : X, g₀ x ∂(μ₀.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X))
    have heq : (∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ.1 : Measure X)) +
        ((∫ x : X, g₀ x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ₀.1 : Measure X)) +
          (∫ x : X, g₀ x ∂(μ₀.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X))) =
        ∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X) := by ring
    rw [heq] at h1
    linarith
  have h_err1 : |∫ x : X, f x ∂(μ.1 : Measure X) - ∫ x : X, g₀ x ∂(μ.1 : Measure X)| <
      M * (2 * η) :=
    (h_fg_err μ.1).trans_lt (mul_lt_mul_of_pos_left (by linarith) hM_pos)
  have h_err2 : |∫ x : X, g₀ x ∂(μ₀.1 : Measure X) - ∫ x : X, f x ∂(μ₀.1 : Measure X)| <
      M * η := by
    rw [abs_sub_comm]
    exact (h_fg_err μ₀.1).trans_lt (mul_lt_mul_of_pos_left (by linarith) hM_pos)
  linarith

end Papers.arxiv_2206_07588
