module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.LagProductMartingale
public import Papers.arxiv_2203_10405.WhitenedMatrixSlutsky
public import PaperLib.Analysis.Bochner.CramerWold
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Main Covariance and Correlation Central Limit Theorems (`arXiv:2203.10405v2`)

This module proves the core multivariate central limit theorems of Section 2 of Andrey Sarantsev,
*"IID Time Series Testing"* (`arXiv:2203.10405v2`, `testing.tex:142-224`):

1. **Theorem 1** (`\label{thm:main-cov}`, `testing.tex:142-171`):
   `tendstoInDistribution_empiricalCovMultiVec` proves
   $$N^{1/2}[\hat{\mathbb{Q}}_1, \ldots, \hat{\mathbb{Q}}_K] \Rightarrow
   \mathcal{N}_{m^2 K}(\mathbf{0}, I_K \otimes \mathbf{Q})$$
   by combining the stationary lag-product martingale CLT
   (`tendstoInDistribution_lagMartingale_sum`), an $L^1$/$L^2$ Slutsky reduction removing
   empirical-mean centering and boundary terms, and the Cramér–Wold device
   (`ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto`).
2. **Theorem 2** (`\label{thm:main-corr}`, `testing.tex:173-203`):
   `tendstoInDistribution_empiricalCorrMultiVec` deduces
   $$N^{1/2}[\hat{\mathbb{C}}_1, \ldots, \hat{\mathbb{C}}_K] \Rightarrow
   \mathcal{N}_{m^2 K}(\mathbf{0}, I_K \otimes \mathbf{C})$$
   from Theorem 1, Strong Law consistency of $\hat{s}_N(f_i)$, and matrix Slutsky.
3. **Lemma 3** (`\label{lemma:iid}`, `testing.tex:210-224`):
   `tendstoInDistribution_empiricalCorrMultiVec_of_uncorrelated` specializes Theorem 2 when
   $Q(f_i, f_j) = 0$ for all $i \ne j$, obtaining convergence to $\mathcal{N}_{m^2 K}(0, I)$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2203_10405

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace Ω'] {P' : Measure Ω'}

/-! ### 1. Measurability and Directional Marginals of Multivariate Gaussians -/

section AuxHelpers

private lemma aemeasurable_empiricalMean {X : ℕ → Ω → ℝ} {f : ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : Measurable f) (N : ℕ) :
    AEMeasurable (empiricalMean X f N) P := by
  have hfun : empiricalMean X f N = fun ω ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω) := by
    ext ω; exact empiricalMean_apply X f N ω
  rw [hfun]
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦
    hf.comp_aemeasurable (hX.aemeasurable k)).const_mul _

/-- The empirical cross-covariance is almost-everywhere measurable. -/
lemma aemeasurable_empiricalCrossCov {X : ℕ → Ω → ℝ} {f g : ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : Measurable f) (hg : Measurable g) (N k : ℕ) :
    AEMeasurable (empiricalCrossCov X f g N k) P := by
  have hfun : empiricalCrossCov X f g N k = fun ω ↦
      ((N : ℝ) - (k : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 (N - k),
        (f (X i ω) - empiricalMean X f N ω) * (g (X (i + k) ω) - empiricalMean X g N ω) := by
    ext ω; exact empiricalCrossCov_apply X f g N k ω
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_).const_mul _
  exact ((hf.comp_aemeasurable (hX.aemeasurable i)).sub (aemeasurable_empiricalMean hX hf N)).mul
    ((hg.comp_aemeasurable (hX.aemeasurable (i + k))).sub (aemeasurable_empiricalMean hX hg N))

/-- The empirical standard deviation is almost-everywhere measurable. -/
lemma aemeasurable_empiricalStdDev {X : ℕ → Ω → ℝ} {f : ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : Measurable f) (N : ℕ) :
    AEMeasurable (empiricalStdDev X f N) P := by
  have hfun : empiricalStdDev X f N = fun ω ↦ √(empiricalCrossCov X f f N 0 ω) := by
    ext ω
    rw [empiricalStdDev_apply, ← empiricalCrossCov_zero_self]
  rw [hfun]
  exact Real.continuous_sqrt.measurable.comp_aemeasurable
    (aemeasurable_empiricalCrossCov hX hf hf N 0)

/-- The stacked empirical covariance vector is almost-everywhere measurable. -/
lemma aemeasurable_empiricalCovMultiVec {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (K N : ℕ) :
    AEMeasurable (empiricalCovMultiVec X f K N) P := by
  have hfun : empiricalCovMultiVec X f K N = fun ω ↦
      WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω) := by
    ext ω q; exact empiricalCovMultiVec_apply X f K N ω q
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin K × (Fin m × Fin m) → ℝ)).comp_aemeasurable ?_
  exact aemeasurable_pi_iff.mpr fun q ↦
    aemeasurable_empiricalCrossCov hX (hf.measurable q.2.1) (hf.measurable q.2.2) N (q.1.1 + 1)

/-- The stacked empirical correlation vector is almost-everywhere measurable. -/
lemma aemeasurable_empiricalCorrMultiVec {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (K N : ℕ) :
    AEMeasurable (empiricalCorrMultiVec X f K N) P := by
  have hfun0 : empiricalCorrMultiVec X f K N = fun ω ↦
      WithLp.toLp 2 (fun q : Fin K × (Fin m × Fin m) ↦
        empiricalCrossCorr X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω) := by
    ext ω q; exact empiricalCorrMultiVec_apply X f K N ω q
  rw [hfun0]
  refine (WithLp.measurable_toLp 2 (Fin K × (Fin m × Fin m) → ℝ)).comp_aemeasurable ?_
  refine aemeasurable_pi_iff.mpr fun q ↦ ?_
  have hfun : (fun ω ↦ empiricalCrossCorr X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω) =
      fun ω ↦ empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω /
        (empiricalStdDev X (f q.2.1) N ω * empiricalStdDev X (f q.2.2) N ω) := by
    ext ω; exact empiricalCrossCorr_apply X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω
  rw [hfun]
  exact (aemeasurable_empiricalCrossCov hX (hf.measurable q.2.1) (hf.measurable q.2.2) N
    (q.1.1 + 1)).div
    ((aemeasurable_empiricalStdDev hX (hf.measurable q.2.1) N).mul
      (aemeasurable_empiricalStdDev hX (hf.measurable q.2.2) N))

private lemma hasLaw_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') (u : EuclideanSpace ℝ ι) :
    HasLaw (fun ω' ↦ ⟪Z ω', u⟫)
      (gaussianReal 0 (⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0))
      P' := by
  let v : ℝ≥0 := ⟨u.ofLp ⬝ᵥ S.mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫) :=
    continuous_id.inner continuous_const
  refine ⟨hcont.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change P'.map ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫) ∘ Z) = gaussianReal 0 v
  rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hZ.aemeasurable,
    hZ.map_eq]
  have hdir : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫) =
      (multivariateGaussian 0 S).directionalMarginal u := (Measure.directionalMarginal_def _ _).symm
  rw [hdir]
  have : IsFiniteMeasure ((multivariateGaussian 0 S).directionalMarginal u) := by
    rw [Measure.directionalMarginal_def]; infer_instance
  have : IsProbabilityMeasure (gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  apply Measure.ext_of_charFun
  ext s
  rw [charFun_directionalMarginal, charFun_multivariateGaussian hS, charFun_gaussianReal]
  have hdot : (s • u).ofLp ⬝ᵥ S.mulVec (s • u).ofLp = s ^ 2 * (u.ofLp ⬝ᵥ S.mulVec u.ofLp) := by
    change (s • u.ofLp) ⬝ᵥ S.mulVec (s • u.ofLp) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hdot]
  congr 1
  have hv : ((v : ℝ) : ℂ) = ((u.ofLp ⬝ᵥ S.mulVec u.ofLp : ℝ) : ℂ) := rfl
  rw [hv]; push_cast; ring

end AuxHelpers

/-! ### 2. $L^1$/$L^2$ Empirical-to-Martingale Approximation -/

section EmpiricalApproximation

variable [IsProbabilityMeasure P]

private lemma abs_mul_le_amgm {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |a * b| ≤ 2⁻¹ * (t * a ^ 2 + t⁻¹ * b ^ 2) := by
  have hsq : 0 ≤ (√t * |a| - (√t)⁻¹ * |b|) ^ 2 := sq_nonneg _
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : (√t * |a|) ^ 2 = t * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]
  have h2 : ((√t)⁻¹ * |b|) ^ 2 = t⁻¹ * b ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ht.le, sq_abs]
  have h3 : √t * |a| * ((√t)⁻¹ * |b|) = |a * b| := by
    rw [abs_mul]; field_simp [hst]
  nlinarith

private lemma tendsto_measureReal_mul_centered_sums
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) {A B : ℕ → Finset ℕ} {α β : ℕ → ℝ}
    (hα : ∀ᶠ N in atTop, α N ^ 2 * ((A N).card : ℝ) ≤ 2)
    (hβ : Tendsto (fun N : ℕ ↦ β N ^ 2 * ((B N).card : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
      |(α N * ∑ t ∈ A N, centeredRV (fun ω' ↦ f i (X t ω')) P ω) *
        (β N * ∑ s ∈ B N, centeredRV (fun ω' ↦ f j (X s ω')) P ω)|}) atTop (𝓝 0) := by
  let aF : ℕ → Ω → ℝ := fun N ω ↦ α N * ∑ t ∈ A N, centeredRV (fun ω' ↦ f i (X t ω')) P ω
  let bF : ℕ → Ω → ℝ := fun N ω ↦ β N * ∑ s ∈ B N, centeredRV (fun ω' ↦ f j (X s ω')) P ω
  have ha_L2 (N : ℕ) : MemLp (aF N) 2 P :=
    (memLp_finset_sum_centered hX hf i (A N)).const_mul _
  have hb_L2 (N : ℕ) : MemLp (bF N) 2 P :=
    (memLp_finset_sum_centered hX hf j (B N)).const_mul _
  refine tendsto_measureReal_abs_ge_of_tendsto_integral_abs
    (.of_forall fun N ↦ ((ha_L2 N).integrable_mul (hb_L2 N)).abs) ?_ hε
  let Qi := theoreticalCov X P (f i) (f i)
  let Qj := theoreticalCov X P (f j) (f j)
  have hQi_nn : 0 ≤ Qi := by
    have := integral_sum_centeredRV_sq hX hf i {0}
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at this
    dsimp only [Qi]; rw [← this]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hQj_nn : 0 ≤ Qj := by
    have := integral_sum_centeredRV_sq hX hf j {0}
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at this
    dsimp only [Qj]; rw [← this]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have ha_sq (N : ℕ) : ∫ ω, (aF N ω) ^ 2 ∂P = α N ^ 2 * ((A N).card : ℝ) * Qi := by
    simp only [aF, mul_pow, integral_const_mul, integral_sum_centeredRV_sq hX hf i (A N)]
    ring
  have hb_sq (N : ℕ) : ∫ ω, (bF N ω) ^ 2 ∂P = β N ^ 2 * ((B N).card : ℝ) * Qj := by
    simp only [bF, mul_pow, integral_const_mul, integral_sum_centeredRV_sq hX hf j (B N)]
    ring
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hQi1 : 0 < Qi + 1 := by linarith
  let t : ℝ := δ / (2 * (Qi + 1))
  have ht : 0 < t := div_pos hδ (by positivity)
  have hβ_ev : ∀ᶠ N : ℕ in atTop,
      2⁻¹ * t⁻¹ * (β N ^ 2 * ((B N).card : ℝ) * Qj) < δ / 2 := by
    have hlim : Tendsto (fun N : ℕ ↦ 2⁻¹ * t⁻¹ * (β N ^ 2 * ((B N).card : ℝ) * Qj))
        atTop (𝓝 0) := by
      simpa using (hβ.mul_const Qj).const_mul (2⁻¹ * t⁻¹)
    exact (tendsto_order.mp hlim).2 (δ / 2) (half_pos hδ)
  filter_upwards [hα, hβ_ev] with N hαN hβN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hle : ∫ ω, |aF N ω * bF N ω| ∂P ≤
      2⁻¹ * (t * (∫ ω, (aF N ω) ^ 2 ∂P) + t⁻¹ * (∫ ω, (bF N ω) ^ 2 ∂P)) := by
    have hbound : ∀ ω, |aF N ω * bF N ω| ≤ 2⁻¹ * (t * (aF N ω) ^ 2 + t⁻¹ * (bF N ω) ^ 2) :=
      fun ω ↦ abs_mul_le_amgm ht (aF N ω) (bF N ω)
    have hintR : Integrable (fun ω ↦ 2⁻¹ * (t * (aF N ω) ^ 2 + t⁻¹ * (bF N ω) ^ 2)) P :=
      (((ha_L2 N).integrable_sq.const_mul t).add ((hb_L2 N).integrable_sq.const_mul t⁻¹)).const_mul
        2⁻¹
    calc ∫ ω, |aF N ω * bF N ω| ∂P
        ≤ ∫ ω, 2⁻¹ * (t * (aF N ω) ^ 2 + t⁻¹ * (bF N ω) ^ 2) ∂P :=
          integral_mono ((ha_L2 N).integrable_mul (hb_L2 N)).abs hintR hbound
      _ = 2⁻¹ * (t * (∫ ω, (aF N ω) ^ 2 ∂P) + t⁻¹ * (∫ ω, (bF N ω) ^ 2 ∂P)) := by
          rw [integral_const_mul, integral_add ((ha_L2 N).integrable_sq.const_mul t)
            ((hb_L2 N).integrable_sq.const_mul t⁻¹), integral_const_mul, integral_const_mul]
  have ht1 : 2⁻¹ * (t * (∫ ω, (aF N ω) ^ 2 ∂P)) ≤ δ / 2 := by
    rw [ha_sq]
    have hmul : α N ^ 2 * ((A N).card : ℝ) * Qi ≤ 2 * Qi :=
      mul_le_mul_of_nonneg_right hαN hQi_nn
    have hlt1 : 2 * Qi ≤ 2 * (Qi + 1) := by linarith
    have hmul2 : t * (α N ^ 2 * ((A N).card : ℝ) * Qi) ≤ t * (2 * (Qi + 1)) :=
      mul_le_mul_of_nonneg_left (hmul.trans hlt1) ht.le
    have hcalc : t * (2 * (Qi + 1)) = δ := by dsimp only [t]; field_simp [hQi1.ne']
    linarith
  rw [hb_sq] at hle
  change ∫ ω, |aF N ω * bF N ω| ∂P < δ
  linarith
where
  memLp_finset_sum_centered {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
      (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
      (r : Fin m) (S : Finset ℕ) :
      MemLp (fun ω ↦ ∑ t ∈ S, centeredRV (fun ω' ↦ f r (X t ω')) P ω) 2 P := by
    induction S using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty]
      exact (MemLp.zero (p := 2) (μ := P) : MemLp (0 : Ω → ℝ) 2 P)
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (memLp_centeredRV (hf.memLp_two_time hX r a)).add ih

private lemma memLp_two_finset_sum_lag_prod
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i j : Fin m) (k : ℕ) (S : Finset ℕ) :
    MemLp (fun ω ↦ ∑ t ∈ S, centeredRV (fun ω' ↦ f i (X t ω')) P ω *
      centeredRV (fun ω' ↦ f j (X (t + k) ω')) P ω) 2 P := by
  induction S using Finset.induction_on with
  | empty =>
    simp_rw [Finset.sum_empty]
    exact (MemLp.zero (p := 2) (μ := P) : MemLp (0 : Ω → ℝ) 2 P)
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (memLp_two_centeredRV_mul hX hf i j a (a + k)).add ih

omit [IsProbabilityMeasure P] in
private lemma empiricalCrossCov_sub_martingale_eq
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (k : Fin K) (i j : Fin m) {N : ℕ} (hN : 2 * K + 2 < N) (ω : Ω) :
    √(N : ℝ) * empiricalCrossCov X (f i) (f j) N (k.1 + 1) ω -
        (√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N,
          centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω *
            centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω =
      (((k.1 + 1 : ℕ) : ℝ) / (((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) * √(N : ℝ))) *
          (∑ t ∈ Finset.Icc 1 (N - (k.1 + 1)),
            centeredRV (fun ω' ↦ f i (X t ω')) P ω *
              centeredRV (fun ω' ↦ f j (X (t + (k.1 + 1)) ω')) P ω) +
        (√(N : ℝ))⁻¹ * (∑ t ∈ Finset.Ico 1 (K - k.1),
            centeredRV (fun ω' ↦ f i (X t ω')) P ω *
              centeredRV (fun ω' ↦ f j (X (t + (k.1 + 1)) ω')) P ω) +
        (-((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico (N - (k.1 + 1) + 1) (N + (K - k.1)),
            centeredRV (fun ω' ↦ f i (X t ω')) P ω *
              centeredRV (fun ω' ↦ f j (X (t + (k.1 + 1)) ω')) P ω)) +
        (-(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, centeredRV (fun ω' ↦ f j (X t ω')) P ω) *
          (((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))⁻¹ *
            ∑ t ∈ Finset.Icc 1 (N - (k.1 + 1)), centeredRV (fun ω' ↦ f i (X t ω')) P ω))) +
        (-(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, centeredRV (fun ω' ↦ f i (X t ω')) P ω) *
          (((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))⁻¹ *
            ∑ t ∈ Finset.Icc (1 + (k.1 + 1)) N, centeredRV (fun ω' ↦ f j (X t ω')) P ω))) +
        ((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, centeredRV (fun ω' ↦ f i (X t ω')) P ω) *
          ((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, centeredRV (fun ω' ↦ f j (X t ω')) P ω) := by
  let L : ℕ := k.1 + 1
  let a : ℕ := K - k.1
  have ha1 : 1 ≤ a := by have := k.2; omega
  let Y : Fin m → ℕ → Ω → ℝ := fun idx t ω ↦ centeredRV (fun ω' ↦ f idx (X t ω')) P ω
  have hY_eq (idx : Fin m) (t : ℕ) :
      f idx (X t ω) - theoreticalMean X P (f idx) = Y idx t ω := by
    simp only [Y, centeredRV_apply, theoreticalMean_apply,
      (hf.identDistrib_comp hX idx t).integral_eq]
  have hN1 : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNL_pos : 0 < (N : ℝ) - (L : ℝ) := by
    have : (L : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by have := k.2; omega)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hcard_N : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hcard_NL : ((Finset.Icc 1 (N - L)).card : ℝ) = (N : ℝ) - (L : ℝ) := by
    rw [Nat.card_Icc]
    have hle : L ≤ N := by have := k.2; omega
    have hsub : N - L + 1 - 1 = N - L := by omega
    rw [hsub, Nat.cast_sub hle]
  have hDelta (idx : Fin m) :
      empiricalMean X (f idx) N ω - theoreticalMean X P (f idx) =
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y idx t ω := by
    rw [empiricalMean_apply]
    have hsub : ∑ t ∈ Finset.Icc 1 N, Y idx t ω =
        (∑ t ∈ Finset.Icc 1 N, f idx (X t ω)) - (N : ℝ) * theoreticalMean X P (f idx) := by
      simp_rw [← hY_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_N]
    rw [hsub]; field_simp [hN0]
  let Di : ℝ := (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y i t ω
  let Dj : ℝ := (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y j t ω
  have hfactor (t : ℕ) :
      (f i (X t ω) - empiricalMean X (f i) N ω) *
          (f j (X (t + L) ω) - empiricalMean X (f j) N ω) =
        Y i t ω * Y j (t + L) ω - Dj * Y i t ω - Di * Y j (t + L) ω + Di * Dj := by
    have h1 : f i (X t ω) - empiricalMean X (f i) N ω = Y i t ω - Di := by
      dsimp only [Di]; rw [← hY_eq, ← hDelta i]; ring
    have h2 : f j (X (t + L) ω) - empiricalMean X (f j) N ω = Y j (t + L) ω - Dj := by
      dsimp only [Dj]; rw [← hY_eq, ← hDelta j]; ring
    rw [h1, h2]; ring
  have hshift : ∑ t ∈ Finset.Icc 1 (N - L), Y j (t + L) ω =
      ∑ t ∈ Finset.Icc (1 + L) N, Y j t ω := by
    refine Finset.sum_nbij (fun t ↦ t + L)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨by rcases Finset.mem_Icc.mp ht with ⟨h1, _⟩; omega,
        by rcases Finset.mem_Icc.mp ht with ⟨_, h2⟩; omega⟩)
      (fun t₁ _ t₂ _ h ↦ by dsimp at h; omega)
      (fun s hs ↦ ⟨s - L, Finset.mem_Icc.mpr ⟨by rcases Finset.mem_Icc.mp hs with ⟨h1, _⟩; omega,
        by rcases Finset.mem_Icc.mp hs with ⟨_, h2⟩; omega⟩,
        by rcases Finset.mem_Icc.mp hs with ⟨h1, _⟩; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  have hcov_expand : √(N : ℝ) * empiricalCrossCov X (f i) (f j) N L ω =
      (√(N : ℝ) / ((N : ℝ) - (L : ℝ))) * ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω +
        (-(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y j t ω) *
          (((N : ℝ) - (L : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω))) +
        (-(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y i t ω) *
          (((N : ℝ) - (L : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 + L) N, Y j t ω))) +
        ((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y i t ω) *
          ((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y j t ω) := by
    rw [empiricalCrossCov_apply]
    simp_rw [hfactor]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_NL, hshift]
    dsimp only [Di, Dj]
    have hNL_ne : (N : ℝ) - (L : ℝ) ≠ 0 := hNL_pos.ne'
    have hsq : √(N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    field_simp [hNL_ne, hsqrt_ne, hN0]
    rw [hsq]; ring
  have hmart_reindex :
      ∑ r ∈ Finset.range N, Y i (r + a) ω * Y j (r + K + 1) ω =
        ∑ t ∈ Finset.Ico a (N + a), Y i t ω * Y j (t + L) ω := by
    refine Finset.sum_nbij (fun r ↦ r + a)
      (fun r hr ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
      (fun r₁ _ r₂ _ h ↦ by dsimp at h; omega)
      (fun t ht ↦ ⟨t - a, Finset.mem_range.mpr (by
        rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩; omega),
        by rcases Finset.mem_Ico.mp ht with ⟨h1, _⟩; dsimp; omega⟩)
      (fun r _ ↦ by
        have hidx : r + K + 1 = r + a + L := by have := k.2; omega
        rw [hidx])
  have hsplit1 : ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω =
      (∑ t ∈ Finset.Ico 1 a, Y i t ω * Y j (t + L) ω) +
        ∑ t ∈ Finset.Ico a (N - L + 1), Y i t ω * Y j (t + L) ω := by
    have hIcc : Finset.Icc 1 (N - L) = Finset.Ico 1 (N - L + 1) := rfl
    rw [hIcc, Finset.sum_Ico_consecutive _ ha1 (by omega : a ≤ N - L + 1)]
  have hsplit2 : ∑ t ∈ Finset.Ico a (N + a), Y i t ω * Y j (t + L) ω =
      (∑ t ∈ Finset.Ico a (N - L + 1), Y i t ω * Y j (t + L) ω) +
        ∑ t ∈ Finset.Ico (N - L + 1) (N + a), Y i t ω * Y j (t + L) ω :=
    (Finset.sum_Ico_consecutive _ (by omega : a ≤ N - L + 1) (by omega : N - L + 1 ≤ N + a)).symm
  have hcoef : √(N : ℝ) / ((N : ℝ) - (L : ℝ)) - (√(N : ℝ))⁻¹ =
      (L : ℝ) / (((N : ℝ) - (L : ℝ)) * √(N : ℝ)) := by
    have hNL_ne : (N : ℝ) - (L : ℝ) ≠ 0 := hNL_pos.ne'
    have hsq : √(N : ℝ) * √(N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    field_simp [hNL_ne, hsqrt_ne]
    linarith [hsq]
  change √(N : ℝ) * empiricalCrossCov X (f i) (f j) N L ω -
      (√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N, Y i (r + a) ω * Y j (r + K + 1) ω = _
  rw [hcov_expand, hmart_reindex]
  have hdiff_sum :
      (√(N : ℝ) / ((N : ℝ) - (L : ℝ))) * ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω -
        (√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico a (N + a), Y i t ω * Y j (t + L) ω =
      ((L : ℝ) / (((N : ℝ) - (L : ℝ)) * √(N : ℝ))) *
        ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω +
      (√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 1 a, Y i t ω * Y j (t + L) ω -
      (√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico (N - L + 1) (N + a), Y i t ω * Y j (t + L) ω := by
    rw [← hcoef]
    have hsub_s : (∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω) -
        (∑ t ∈ Finset.Ico a (N + a), Y i t ω * Y j (t + L) ω) =
        (∑ t ∈ Finset.Ico 1 a, Y i t ω * Y j (t + L) ω) -
        (∑ t ∈ Finset.Ico (N - L + 1) (N + a), Y i t ω * Y j (t + L) ω) := by
      rw [hsplit1, hsplit2]; ring
    linear_combination (√(N : ℝ))⁻¹ * hsub_s
  linarith [hdiff_sum]

private lemma tendsto_measureReal_empiricalCrossCov_sub_martingale
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (k : Fin K) (i j : Fin m) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P.real {ω | ε ≤
        |√(N : ℝ) * empiricalCrossCov X (f i) (f j) N (k.1 + 1) ω -
          (√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f i (X (r + (K - k.1)) ω')) P ω *
              centeredRV (fun ω' ↦ f j (X (r + K + 1) ω')) P ω|}) atTop (𝓝 0) := by
  let L : ℕ := k.1 + 1
  have hL : 1 ≤ L := Nat.succ_pos k.1
  let a : ℕ := K - k.1
  let Y : Fin m → ℕ → Ω → ℝ := fun idx t ω ↦ centeredRV (fun ω' ↦ f idx (X t ω')) P ω
  let T1 : ℕ → Ω → ℝ := fun N ω ↦
    ((L : ℝ) / (((N : ℝ) - (L : ℝ)) * √(N : ℝ))) *
      ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω * Y j (t + L) ω
  let T2 : ℕ → Ω → ℝ := fun N ω ↦
    (√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 1 a, Y i t ω * Y j (t + L) ω
  let T3 : ℕ → Ω → ℝ := fun N ω ↦
    -((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Ico (N - L + 1) (N + a), Y i t ω * Y j (t + L) ω)
  let T4 : ℕ → Ω → ℝ := fun N ω ↦
    -(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y j t ω) *
      (((N : ℝ) - (L : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 (N - L), Y i t ω))
  let T5 : ℕ → Ω → ℝ := fun N ω ↦
    -(((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y i t ω) *
      (((N : ℝ) - (L : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 + L) N, Y j t ω))
  let T6 : ℕ → Ω → ℝ := fun N ω ↦
    ((√(N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y i t ω) *
      ((N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, Y j t ω)
  let Qij := theoreticalCov X P (f i) (f i) * theoreticalCov X P (f j) (f j)
  have hT1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T1 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simp only [sub_zero]
    refine tendsto_measureReal_abs_ge_of_tendsto_integral_sq (.of_forall fun N ↦ ?_) ?_ hε
    · exact ((memLp_two_finset_sum_lag_prod hX hf i j L (Finset.Icc 1 (N - L))).const_mul
        _).integrable_sq
    · have hcalc : ∀ᶠ N : ℕ in atTop,
          ∫ ω, (T1 N ω) ^ 2 ∂P = (L : ℝ) ^ 2 * Qij * (((N : ℝ) - (L : ℝ))⁻¹ * (N : ℝ)⁻¹) := by
        filter_upwards [eventually_gt_atTop (2 * K + 2)] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : L ≤ N := by have := k.2; omega
        have hNL_ne : (N : ℝ) - (L : ℝ) ≠ 0 := by
          have : (L : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by have := k.2; omega)
          linarith
        have hcard : ((Finset.Icc 1 (N - L)).card : ℝ) = (N : ℝ) - (L : ℝ) := by
          rw [Nat.card_Icc, show N - L + 1 - 1 = N - L by omega, Nat.cast_sub hle]
        dsimp only [T1, Qij, Y]
        rw [show (fun ω ↦ (((L : ℝ) / (((N : ℝ) - (L : ℝ)) * √(N : ℝ))) *
            ∑ t ∈ Finset.Icc 1 (N - L),
              centeredRV (fun ω' ↦ f i (X t ω')) P ω *
                centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω) ^ 2) =
            fun ω ↦ ((L : ℝ) / (((N : ℝ) - (L : ℝ)) * √(N : ℝ))) ^ 2 *
              (∑ t ∈ Finset.Icc 1 (N - L),
                centeredRV (fun ω' ↦ f i (X t ω')) P ω *
                  centeredRV (fun ω' ↦ f j (X (t + L) ω')) P ω) ^ 2 by ext ω; rw [mul_pow]]
        rw [integral_const_mul, integral_sum_centeredRV_lag_prod_sq hX hf i j hL _, hcard,
          div_pow, mul_pow, Real.sq_sqrt hN_pos.le]
        field_simp [hNL_ne, hN_pos.ne']
      have hinvN : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hinvNL : Tendsto (fun N : ℕ ↦ ((N : ℝ) - (L : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-(L : ℝ))
          tendsto_natCast_atTop_atTop)
      have hlim : Tendsto (fun N : ℕ ↦ (L : ℝ) ^ 2 * Qij * (((N : ℝ) - (L : ℝ))⁻¹ * (N : ℝ)⁻¹))
          atTop (𝓝 0) := by
        simpa using (hinvNL.mul hinvN).const_mul ((L : ℝ) ^ 2 * Qij)
      exact hlim.congr' (hcalc.mono fun _ h ↦ h.symm)
  have hT2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T2 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simp only [sub_zero]
    refine tendsto_measureReal_abs_ge_of_tendsto_integral_sq (.of_forall fun N ↦ ?_) ?_ hε
    · exact ((memLp_two_finset_sum_lag_prod hX hf i j L (Finset.Ico 1 a)).const_mul _).integrable_sq
    · have hcalc : ∀ᶠ N : ℕ in atTop,
          ∫ ω, (T2 N ω) ^ 2 ∂P = (N : ℝ)⁻¹ * (((Finset.Ico 1 a).card : ℝ) * Qij) := by
        filter_upwards [eventually_ge_atTop 1] with N _
        dsimp only [T2, Qij, Y]
        simp_rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        rw [integral_const_mul, integral_sum_centeredRV_lag_prod_sq hX hf i j hL _]
      have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (((Finset.Ico 1 a).card : ℝ) * Qij))
          atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
            (((Finset.Ico 1 a).card : ℝ) * Qij)
      exact hlim.congr' (hcalc.mono fun _ h ↦ h.symm)
  have hT3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T3 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simp only [sub_zero]
    refine tendsto_measureReal_abs_ge_of_tendsto_integral_sq (.of_forall fun N ↦ ?_) ?_ hε
    · exact (((memLp_two_finset_sum_lag_prod hX hf i j L
        (Finset.Ico (N - L + 1) (N + a))).const_mul _).neg).integrable_sq
    · have hcalc : ∀ᶠ N : ℕ in atTop,
          ∫ ω, (T3 N ω) ^ 2 ∂P = (N : ℝ)⁻¹ * ((K : ℝ) * Qij) := by
        filter_upwards [eventually_gt_atTop (2 * K + 2)] with N hN
        have hcard : (Finset.Ico (N - L + 1) (N + a)).card = K := by
          rw [Nat.card_Ico]; have := k.2; omega
        dsimp only [T3, Qij, Y]
        simp_rw [neg_sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        rw [integral_const_mul, integral_sum_centeredRV_lag_prod_sq hX hf i j hL _, hcard]
      have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ((K : ℝ) * Qij)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, zero_mul] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ((K : ℝ) * Qij)
      exact hlim.congr' (hcalc.mono fun _ h ↦ h.symm)
  have hα_N : ∀ᶠ N : ℕ in atTop, ((√(N : ℝ))⁻¹) ^ 2 * ((Finset.Icc 1 N).card : ℝ) ≤ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Nat.card_Icc, Nat.add_sub_cancel,
      inv_mul_cancel₀ hN0]
    norm_num
  have hβ_NL : Tendsto (fun N : ℕ ↦ (((N : ℝ) - (L : ℝ))⁻¹) ^ 2 *
      ((Finset.Icc 1 (N - L)).card : ℝ)) atTop (𝓝 0) := by
    have hinvNL : Tendsto (fun N : ℕ ↦ ((N : ℝ) - (L : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-(L : ℝ))
        tendsto_natCast_atTop_atTop)
    refine hinvNL.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * K + 2)] with N hN
    have hle : L ≤ N := by have := k.2; omega
    have hNL_ne : (N : ℝ) - (L : ℝ) ≠ 0 := by
      have : (L : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by have := k.2; omega)
      linarith
    rw [Nat.card_Icc, show N - L + 1 - 1 = N - L by omega, Nat.cast_sub hle]
    field_simp [hNL_ne]
  have hβ_shift : Tendsto (fun N : ℕ ↦ (((N : ℝ) - (L : ℝ))⁻¹) ^ 2 *
      ((Finset.Icc (1 + L) N).card : ℝ)) atTop (𝓝 0) := by
    refine hβ_NL.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * K + 2)] with N hN
    congr 2
    rw [Nat.card_Icc, Nat.card_Icc]
    have := k.2; omega
  have hβ_N : Tendsto (fun N : ℕ ↦ (((N : ℝ))⁻¹) ^ 2 * ((Finset.Icc 1 N).card : ℝ))
      atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Nat.card_Icc, Nat.add_sub_cancel]
    field_simp [hN0]
  have hT4 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T4 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [T4, sub_zero, abs_neg] using
      tendsto_measureReal_mul_centered_sums hX hf j i hα_N hβ_NL hε
  have hT5 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T5 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [T5, sub_zero, abs_neg] using
      tendsto_measureReal_mul_centered_sums hX hf i j hα_N hβ_shift hε
  have hT6 : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ P.real {ω | ε ≤ |T6 N ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [T6, sub_zero] using
      tendsto_measureReal_mul_centered_sums hX hf i j hα_N hβ_N hε
  have hsum : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ |(T1 N ω + T2 N ω + T3 N ω + T4 N ω + T5 N ω + T6 N ω) -
        0|}) atTop (𝓝 0) := by
    have h12 := tendsto_measureReal_abs_sub_ge_add hT1 hT2
    have h123 := tendsto_measureReal_abs_sub_ge_add h12 hT3
    have h1234 := tendsto_measureReal_abs_sub_ge_add h123 hT4
    have h12345 := tendsto_measureReal_abs_sub_ge_add h1234 hT5
    have h123456 := tendsto_measureReal_abs_sub_ge_add h12345 hT6
    simpa only [add_zero] using h123456
  intro ε hε
  have hcongr := tendsto_measureReal_abs_sub_ge_congr_ae
    ((eventually_gt_atTop (2 * K + 2)).mono fun N hN ↦
      ae_of_all P (empiricalCrossCov_sub_martingale_eq K hX hf k i j hN))
    hsum ε hε
  simpa only [sub_zero] using hcongr

private lemma tendstoInDistribution_inner_empiricalCovMultiVec [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hXm : ∀ n, Measurable (X n))
    (hf : HasFiniteFourthMoments X P f)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f)) P')
    (u : EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ ⟪√(N : ℝ) • empiricalCovMultiVec X f K N ω, u⟫)
      atTop (fun ω' ↦ ⟪Z ω', u⟫) (fun _ ↦ P) P' := by
  have hZu := hasLaw_inner_multivariateGaussian
    (posSemidef_one_kronecker_limitingCovMatrix hX hf) hZ u
  have hmart := tendstoInDistribution_lagMartingale_sum K hX hXm hf u hZu
  have hY_meas (N : ℕ) :
      AEMeasurable (fun ω ↦ ⟪√(N : ℝ) • empiricalCovMultiVec X f K N ω, u⟫) P :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable
      ((continuous_const_smul (√(N : ℝ))).measurable.comp_aemeasurable
        (aemeasurable_empiricalCovMultiVec hX hf K N))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hmart hY_meas fun ε hε ↦ ?_
  let F : Fin K × (Fin m × Fin m) → ℕ → Ω → ℝ := fun q N ω ↦
    u q * (√(N : ℝ) * empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω -
      (√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N,
        centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
          centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω)
  have hdiff_eq (N : ℕ) (ω : Ω) :
      dist ⟪√(N : ℝ) • empiricalCovMultiVec X f K N ω, u⟫
        (∑ r ∈ Finset.range N, (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω) =
      |∑ q : Fin K × (Fin m × Fin m), F q N ω| := by
    rw [Real.dist_eq]
    congr 1
    have hinner : ⟪√(N : ℝ) • empiricalCovMultiVec X f K N ω, u⟫ =
        ∑ q : Fin K × (Fin m × Fin m),
          u q * (√(N : ℝ) * empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul, empiricalCovMultiVec_apply]
    have hsum_mart : ∑ r ∈ Finset.range N, (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω =
        ∑ q : Fin K × (Fin m × Fin m),
          u q * ((√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
              centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω) := by
      simp_rw [lagMartingaleDiff_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hinner, hsum_mart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by dsimp only [F]; ring
  have hF_zero (q : Fin K × (Fin m × Fin m)) :
      ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ P.real {ω | δ ≤ |F q N ω - 0|}) atTop (𝓝 0) := by
    have hq := tendsto_measureReal_empiricalCrossCov_sub_martingale K hX hf q.1 q.2.1 q.2.2
    have hq0 : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦ P.real {ω | δ ≤
        |(√(N : ℝ) * empiricalCrossCov X (f q.2.1) (f q.2.2) N (q.1.1 + 1) ω -
          (√(N : ℝ))⁻¹ * ∑ r ∈ Finset.range N,
            centeredRV (fun ω' ↦ f q.2.1 (X (r + (K - q.1.1)) ω')) P ω *
              centeredRV (fun ω' ↦ f q.2.2 (X (r + K + 1) ω')) P ω) - 0|}) atTop (𝓝 0) := by
      intro δ hδ; simpa only [sub_zero] using hq δ hδ
    have hmul := tendsto_measureReal_abs_sub_ge_const_mul hq0 (u q)
    intro δ hδ
    simpa only [F, mul_zero] using hmul δ hδ
  have hsum_prob := tendsto_measureReal_abs_sub_ge_sum (P := P) Finset.univ
    (F := F) (c := fun _ ↦ (0 : ℝ)) (fun q _ ↦ hF_zero q) ε hε
  have hfun_eq : (fun N : ℕ ↦ P.real {ω | ε ≤ dist ⟪√(N : ℝ) • empiricalCovMultiVec X f K N ω, u⟫
        (∑ r ∈ Finset.range N, (√(N : ℝ))⁻¹ * lagMartingaleDiff X P f K u r ω)}) =
      fun N : ℕ ↦ P.real {ω | ε ≤ |∑ q ∈ Finset.univ, F q N ω -
        ∑ _q ∈ (Finset.univ : Finset (Fin K × (Fin m × Fin m))), (0 : ℝ)|} := by
    ext N
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, hdiff_eq, Finset.sum_const_zero, sub_zero]
  rw [hfun_eq]
  exact hsum_prob

end EmpiricalApproximation

/-! ### 3. Theorem 1, Theorem 2, and Lemma 3 -/

section MainTheorems

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private lemma cov_congr_ae {Y₁ Y₂ Z₁ Z₂ : Ω → ℝ}
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P)
    (hY : Y₁ =ᵐ[P] Y₂) (hZ : Z₁ =ᵐ[P] Z₂) :
    cov[Y₁, Z₁; P] = cov[Y₂, Z₂; P] := by
  rw [ProbabilityTheory.covariance_eq_sub hY₁ hZ₁, ProbabilityTheory.covariance_eq_sub hY₂ hZ₂,
    integral_congr_ae hY, integral_congr_ae hZ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hY, hZ] with ω h1 h2
  simp only [Pi.mul_apply, h1, h2]

/-- **Theorem 1** (`\label{thm:main-cov}`, `testing.tex:142-171`):
under the null hypothesis (`IsIIDTimeSeries X P`) and Assumption 1
(`HasFiniteFourthMoments X P f`), the scaled vector of empirical auto- and cross-covariances
$N^{1/2}[\hat{\mathbb{Q}}_1, \ldots, \hat{\mathbb{Q}}_K]$ converges in distribution to
$\mathcal{N}_{m^2 K}(\mathbf{0}, I_K \otimes \mathbf{Q})$. -/
theorem tendstoInDistribution_empiricalCovMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCovMultiVec X f K N ω)
      atTop Z (fun _ ↦ P) P' := by
  -- Replace `X` by a strictly measurable `P`-a.e. equal version `X'`
  let X' : ℕ → Ω → ℝ := fun n ↦ (hX.aemeasurable n).mk (X n)
  have hX'm (n : ℕ) : Measurable (X' n) := (hX.aemeasurable n).measurable_mk
  have hXX' (n : ℕ) : X n =ᵐ[P] X' n := (hX.aemeasurable n).ae_eq_mk
  have hXX'_all : ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω = X' n ω := ae_all_iff.mpr hXX'
  have hX'_iid : IsIIDTimeSeries X' P := by
    rw [isIIDTimeSeries_iff]
    refine ⟨hX.iIndepFun.congr hXX', fun n ↦ ?_⟩
    refine ⟨(hX'm n).aemeasurable, (hX'm 0).aemeasurable, ?_⟩
    rw [← Measure.map_congr (hXX' n), ← Measure.map_congr (hXX' 0)]
    exact (hX.identDistrib n).map_eq
  have hX'_hf : HasFiniteFourthMoments X' P f := by
    rw [hasFiniteFourthMoments_iff]
    intro i
    exact ⟨hf.measurable i,
      (hf.memLp_four i).ae_eq ((hXX' 0).mono fun ω hω ↦ by dsimp only; rw [hω])⟩
  have hQ_eq : limitingCovMatrix X' P f = limitingCovMatrix X P f := by
    ext p q
    simp only [limitingCovMatrix_apply, theoreticalCov_apply]
    have h1 : (fun ω ↦ f p.1 (X' 0 ω)) =ᵐ[P] fun ω ↦ f p.1 (X 0 ω) :=
      (hXX' 0).symm.mono fun ω hω ↦ by dsimp only; rw [hω]
    have h2 : (fun ω ↦ f q.1 (X' 0 ω)) =ᵐ[P] fun ω ↦ f q.1 (X 0 ω) :=
      (hXX' 0).symm.mono fun ω hω ↦ by dsimp only; rw [hω]
    have h3 : (fun ω ↦ f p.2 (X' 0 ω)) =ᵐ[P] fun ω ↦ f p.2 (X 0 ω) :=
      (hXX' 0).symm.mono fun ω hω ↦ by dsimp only; rw [hω]
    have h4 : (fun ω ↦ f q.2 (X' 0 ω)) =ᵐ[P] fun ω ↦ f q.2 (X 0 ω) :=
      (hXX' 0).symm.mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [cov_congr_ae (hX'_hf.memLp_two_time hX'_iid p.1 0) (hf.memLp_two_time hX p.1 0)
        (hX'_hf.memLp_two_time hX'_iid q.1 0) (hf.memLp_two_time hX q.1 0) h1 h2,
      cov_congr_ae (hX'_hf.memLp_two_time hX'_iid p.2 0) (hf.memLp_two_time hX p.2 0)
        (hX'_hf.memLp_two_time hX'_iid q.2 0) (hf.memLp_two_time hX q.2 0) h3 h4]
  have hZ' : HasLaw Z (multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X' P f)) P' := hQ_eq.symm ▸ hZ
  -- Apply Cramér–Wold to `X'`
  have hX'_meas (N : ℕ) :
      AEMeasurable (fun ω ↦ √(N : ℝ) • empiricalCovMultiVec X' f K N ω) P :=
    (continuous_const_smul (√(N : ℝ))).measurable.comp_aemeasurable
      (aemeasurable_empiricalCovMultiVec hX'_iid hX'_hf K N)
  have hX'_clt : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCovMultiVec X' f K N ω) atTop Z (fun _ ↦ P) P' := by
    have hprobN (N : ℕ) :
        IsProbabilityMeasure (P.map (fun ω ↦ √(N : ℝ) • empiricalCovMultiVec X' f K N ω)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hX'_meas N) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hprobZ : IsProbabilityMeasure (P'.map Z) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hZ'.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) := fun N ↦
      ⟨P.map (fun ω ↦ √(N : ℝ) • empiricalCovMultiVec X' f K N ω), hprobN N⟩
    let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K × (Fin m × Fin m))) :=
      ⟨P'.map Z, hprobZ⟩
    have htend : Tendsto μ atTop (𝓝 μ₀) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto]
      intro u
      have hu := tendstoInDistribution_inner_empiricalCovMultiVec K hX'_iid hX'm hX'_hf hZ' u
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) ↦ ⟪x, u⟫) :=
        continuous_id.inner continuous_const
      have hprobNu (N : ℕ) :
          IsProbabilityMeasure (P.map (fun ω ↦ ⟪√(N : ℝ) • empiricalCovMultiVec X' f K N ω, u⟫)) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable (hu.forall_aemeasurable N) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hprobZu : IsProbabilityMeasure (P'.map (fun ω' ↦ ⟪Z ω', u⟫)) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable hu.aemeasurable_limit MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hmapN (N : ℕ) : (μ N).directionalMarginal u =
          ⟨P.map (fun ω ↦ ⟪√(N : ℝ) • empiricalCovMultiVec X' f K N ω, u⟫), hprobNu N⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def]
        exact AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable (hX'_meas N)
      have hmapZ : μ₀.directionalMarginal u =
          ⟨P'.map (fun ω' ↦ ⟪Z ω', u⟫), hprobZu⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def]
        exact AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hZ'.aemeasurable
      have hfun : (fun n : ℕ ↦ (μ n).directionalMarginal u) =
          fun n : ℕ ↦ ⟨P.map (fun ω ↦ ⟪√(n : ℝ) • empiricalCovMultiVec X' f K n ω, u⟫),
            hprobNu n⟩ := funext hmapN
      rw [hfun, hmapZ]
      exact hu.tendsto
    exact ⟨hX'_meas, hZ'.aemeasurable, htend⟩
  -- Transfer back from `X'` to `X` using `X n =ᵐ[P] X' n` for all `n`
  have hX_meas (N : ℕ) :
      AEMeasurable (fun ω ↦ √(N : ℝ) • empiricalCovMultiVec X f K N ω) P :=
    (continuous_const_smul (√(N : ℝ))).measurable.comp_aemeasurable
      (aemeasurable_empiricalCovMultiVec hX hf K N)
  refine hX'_clt.congr_ae_eventually_eq hX_meas ?_
  filter_upwards [hXX'_all] with ω hω
  refine Eventually.of_forall fun N ↦ ?_
  ext q
  simp only [PiLp.smul_apply, smul_eq_mul, empiricalCovMultiVec_apply, empiricalCrossCov_apply,
    empiricalMean_apply, hω]

/-- **Theorem 2** (`\label{thm:main-corr}`, `testing.tex:173-203`):
under the null hypothesis (`IsIIDTimeSeries X P`), Assumption 1 (`HasFiniteFourthMoments X P f`),
and positive marginal variances $Q(f_i) > 0$, the scaled vector of empirical auto- and
cross-correlations $N^{1/2}[\hat{\mathbb{C}}_1, \ldots, \hat{\mathbb{C}}_K]$ converges in
distribution to $\mathcal{N}_{m^2 K}(\mathbf{0}, I_K \otimes \mathbf{C})$. -/
theorem tendstoInDistribution_empiricalCorrMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i))
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCorrMatrix X P f)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCorrMultiVec X f K N ω)
      atTop Z (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  let S_Q : Matrix ι ι ℝ := (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f
  let D_hat : ℕ → Ω → Matrix ι ι ℝ := fun N ω ↦
    Matrix.diagonal fun q : ι ↦
      (empiricalStdDev X (f q.2.1) N ω * empiricalStdDev X (f q.2.2) N ω)⁻¹
  let D₀ : Matrix ι ι ℝ :=
    Matrix.diagonal fun q : ι ↦
      (theoreticalStdDev X P (f q.2.1) * theoreticalStdDev X P (f q.2.2))⁻¹
  have hS_Q : S_Q.PosSemidef := posSemidef_one_kronecker_limitingCovMatrix hX hf
  have hcltQ : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCovMultiVec X f K N ω)
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 S_Q) :=
    tendstoInDistribution_empiricalCovMultiVec K hX hf ⟨aemeasurable_id, Measure.map_id⟩
  have hD_meas (N : ℕ) : AEMeasurable (D_hat N) P := by
    refine aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_pi_iff.mpr fun q ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      have hfun : (fun ω ↦ D_hat N ω p p) = fun ω ↦
          (empiricalStdDev X (f p.2.1) N ω * empiricalStdDev X (f p.2.2) N ω)⁻¹ := by
        ext ω; simp [D_hat]
      rw [hfun]
      exact ((aemeasurable_empiricalStdDev hX (hf.measurable p.2.1) N).mul
        (aemeasurable_empiricalStdDev hX (hf.measurable p.2.2) N)).inv
    · have hfun : (fun ω ↦ D_hat N ω p q) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [D_hat, Matrix.diagonal_apply_ne _ hpq]
      rw [hfun]; exact aemeasurable_const
  have hs_ne (i : Fin m) : theoreticalStdDev X P (f i) ≠ 0 := by
    rw [theoreticalStdDev_def]; exact (Real.sqrt_pos.mpr (hvar i)).ne'
  have hD_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ D_hat N ω) atTop (𝓝 D₀) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin m,
        Tendsto (fun N ↦ empiricalStdDev X (f i) N ω) atTop (𝓝 (theoreticalStdDev X P (f i))) :=
      ae_all_iff.mpr fun i ↦ tendsto_empiricalStdDev_ae hX hf i
    filter_upwards [hall] with ω hω
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    by_cases hpq : p = q
    · subst hpq
      simp only [D_hat, D₀, Matrix.diagonal_apply_eq]
      exact ((hω p.2.1).mul (hω p.2.2)).inv₀ (mul_ne_zero (hs_ne p.2.1) (hs_ne p.2.2))
    · simp only [D_hat, D₀, Matrix.diagonal_apply_ne _ hpq]
      exact tendsto_const_nhds
  have hcov : D₀ * S_Q * D₀ᵀ = (1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCorrMatrix X P f := by
    ext p q
    rw [Matrix.diagonal_transpose]
    simp only [D₀, S_Q, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.kroneckerMap_apply,
      limitingCovMatrix_apply, limitingCorrMatrix_apply, theoreticalCorr_def]
    ring
  have hZ_eq : HasLaw Z (multivariateGaussian 0 (D₀ * S_Q * D₀ᵀ)) P' := hcov.symm ▸ hZ
  have hslut := ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hS_Q hcltQ ⟨aemeasurable_id, Measure.map_id⟩ hD_meas hD_ae hZ_eq
  have heq : (fun (N : ℕ) ω ↦ (D_hat N ω).toEuclideanLin
      (√(N : ℝ) • empiricalCovMultiVec X f K N ω)) =
      fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCorrMultiVec X f K N ω := by
    ext N ω q
    change ((D_hat N ω).mulVec (√(N : ℝ) • empiricalCovMultiVec X f K N ω).ofLp) q = _
    simp only [D_hat, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      empiricalCovMultiVec_apply, empiricalCorrMultiVec_apply, empiricalCrossCorr_apply,
      div_eq_mul_inv]
    ring
  exact heq ▸ hslut

/-- **Lemma 3** (`\label{lemma:iid}`, `testing.tex:210-224`):
under the null hypothesis (`IsIIDTimeSeries X P`), Assumption 1 (`HasFiniteFourthMoments X P f`),
positive marginal variances $Q(f_i) > 0$, and zero off-diagonal covariances
$Q(f_i, f_j) = 0$ for $i \ne j$, the scaled empirical correlation vector converges in distribution
to the standard multivariate Gaussian $\mathcal{N}_{m^2 K}(\mathbf{0}, I_{m^2 K})$. -/
theorem tendstoInDistribution_empiricalCorrMultiVec_of_uncorrelated
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i))
    (huncorr : ∀ i j : Fin m, i ≠ j → theoreticalCov X P (f i) (f j) = 0)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCorrMultiVec X f K N ω)
      atTop Z (fun _ ↦ P) P' := by
  have hcorr : ∀ i j : Fin m, i ≠ j → theoreticalCorr X P (f i) (f j) = 0 := fun i j hij ↦ by
    rw [theoreticalCorr_def, huncorr i j hij, zero_div]
  have hC : limitingCorrMatrix X P f = 1 :=
    limitingCorrMatrix_eq_one_of_theoreticalCorrMatrix_eq_one
      (theoreticalCorrMatrix_eq_one_of_uncorrelated (hX.aemeasurable 0) hf.measurable hvar hcorr)
  have h1 : ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCorrMatrix X P f) = 1 := by
    rw [hC, Matrix.one_kronecker_one]
  exact tendstoInDistribution_empiricalCorrMultiVec K hX hf hvar (h1.symm ▸ hZ)

end MainTheorems

end Papers.arxiv_2203_10405
