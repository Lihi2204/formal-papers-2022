module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2208_12930.PriorFactorization
public import TauCeti.Probability.Distributions.MultivariateT.GaussianLimit

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.InverseGamma.Basic

/-!
# Repaired Conditional Regression Priors, Student-$t$ Marginals, and Gaussian Limits

Formalizes Equation (8) and the marginal Student-$t$ / Gaussian-limit results of Section 3
(lines 141–150) and the Section 4 simulation prior specification (lines 154–189) of Cai, van
Buuren, and Vink (`arXiv:2208.12930v1`), under standard Lean axioms:

* **Repaired Equation (8)**: marginal inverse-gamma law on $\sigma_j$, joint conditional law of
  $(\sigma_j, \beta_j)$, conditional intercept kernel $\alpha_j \mid \sigma_j$ obtained by
  integrating out $\beta_j$ (`conditionalRegressionAlphaGivenSigmaKernel`), and joint conditional
  law of $(\sigma_j, \alpha_j)$.
* **Marginal Student-$t$ Priors (Section 3, line 148)**: exact marginal multivariate Student-$t$
  distributions of $\beta_j$ and $\alpha_j$ via `bind_inverseGammaMeasure_multivariateGaussian`.
* **Gaussian Limits ($m \to \infty$)**: preserving $(\Lambda_{-j}, \psi_j)$ with scaled residual
  scatter `scaledResidualScatter`, both $\beta_j$ and $\alpha_j$ marginal priors converge
  weakly in `ProbabilityMeasure` to their asymptotic multivariate Gaussian limits.
* **Section 4 Simulation Setup**: positive definiteness of the simulation covariance matrix and
  prior scatter matrix $\Lambda = 60 I_3$, validity of the Normal--Inverse-Wishart
  hyperparameters, and exact induced conditional and marginal regression priors.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

section RepairedEq8

private lemma isProbabilityMeasure_conditionalRegressionSigmaMeasure {q : ℕ} (j : Fin (q + 1))
    {m : ℝ} (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) := by
  have hm_pos : 0 < m / 2 := by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hlam : 0 < schurScalar j Λ :=
    ((posDef_iff_blockSubmatrix_and_schurScalar_pos j ⟨Λ, hΛ.isHermitian⟩).mp hΛ).2
  rw [conditionalRegressionSigmaMeasure_def]
  exact isProbabilityMeasure_inverseGammaMeasure hm_pos (half_pos hlam)

/-- **Repaired Equation (8), joint $(\sigma_j, \beta_j)$ prior**: pushing
`conditionalRegressionPriorMeasure` forward by $\theta_j = (\alpha_j, \beta_j, \sigma_j) \mapsto
(\sigma_j, \beta_j)$ yields the composition product of $\sigma_j \sim
\mathrm{InvGamma}(m/2, \lambda_j/2)$ with $\beta_j \mid \sigma_j \sim
\mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$. -/
theorem map_beta_sigma_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (conditionalRegressionPriorMeasure j μ₀ τ m Λ).map (fun θ ↦ (θ.2.2, θ.2.1)) =
      conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ := by
  have hprob_σ : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_conditionalRegressionSigmaMeasure j hm hΛ
  let Pβσ := conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ
  have hprob_βσ : IsProbabilityMeasure Pβσ := inferInstance
  have hswap : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.2, (p.1.2, p.1.1))) :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  have hproj : Measurable (fun θ : RegressionParam q ↦ (θ.2.2, θ.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  rw [conditionalRegressionPriorMeasure_eq_map j μ₀ hτ hm hΛ, Measure.map_map hproj hswap]
  change (Pβσ ⊗ₘ conditionalRegressionAlphaKernel j μ₀ τ).fst = Pβσ
  exact Measure.fst_compProd Pβσ (conditionalRegressionAlphaKernel j μ₀ τ)

/-- **Repaired Equation (8), marginal $\sigma_j$ prior**: pushing
`conditionalRegressionPriorMeasure` forward to the residual variance coordinate $\sigma_j$ yields
$\mathrm{InvGamma}(m/2, \lambda_j/2)$. -/
theorem map_sigma_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (conditionalRegressionPriorMeasure j μ₀ τ m Λ).map (fun θ ↦ θ.2.2) =
      inverseGammaMeasure (m / 2) (schurScalar j Λ / 2) := by
  have hprob_σ : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_conditionalRegressionSigmaMeasure j hm hΛ
  have hproj : Measurable (fun θ : RegressionParam q ↦ (θ.2.2, θ.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have hcomp : (fun θ : RegressionParam q ↦ θ.2.2) =
      Prod.fst ∘ (fun θ : RegressionParam q ↦ (θ.2.2, θ.2.1)) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hproj,
    map_beta_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ]
  change (conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ).fst =
    _
  rw [Measure.fst_compProd, conditionalRegressionSigmaMeasure_def]

/-- **Repaired Equation (8), conditional Markov kernel $\alpha_j \mid \sigma_j$**: integrating
$\beta_j \mid \sigma_j \sim \mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$ out
of $\alpha_j \mid (\beta_j, \sigma_j) \sim \mathcal{N}(\mu_{0j} - \langle \beta_j,
\mu_{0,-j}\rangle, \tau^{-1}\sigma_j)$ gives $\sigma_j \mapsto \mathcal{N}(\mu_{0j} -
\langle \Lambda_{-j}^{-1}\psi_j, \mu_{0,-j}\rangle, \sigma_j(\tau^{-1} +
\langle \mu_{0,-j}, \Lambda_{-j}^{-1}\mu_{0,-j}\rangle))$. -/
def conditionalRegressionAlphaGivenSigmaKernel {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Kernel ℝ ℝ where
  toFun σ :=
    scalarGaussian (regressionIntercept j μ₀ Λ)
      (σ * (τ⁻¹ + ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫))
  measurable' :=
    measurable_scalarGaussian.comp (measurable_const.prodMk (measurable_id.mul_const _))

/-- Pointwise evaluation of `conditionalRegressionAlphaGivenSigmaKernel`. -/
@[simp]
theorem conditionalRegressionAlphaGivenSigmaKernel_apply {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (σ : ℝ) :
    conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ σ =
      scalarGaussian (regressionIntercept j μ₀ Λ)
        (σ * (τ⁻¹ + ⟪coordsNegJ j μ₀,
          (blockSubmatrix j Λ)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫)) := by
  unfold conditionalRegressionAlphaGivenSigmaKernel
  rfl

instance instIsMarkovKernelConditionalRegressionAlphaGivenSigmaKernel {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    IsMarkovKernel (conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ) where
  isProbabilityMeasure σ := by
    rw [conditionalRegressionAlphaGivenSigmaKernel_apply]
    infer_instance

private lemma scalarGaussian_eq_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    scalarGaussian m v = gaussianReal m (NNReal.mk v hv) := by
  let s : ℝ := √v
  have hs_sq : s ^ 2 = v := Real.sq_sqrt hv
  let m₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ m)
  have hV : (Matrix.of fun _ _ : Fin 1 ↦ v) = s ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [hs_sq]
  have hgauss : multivariateGaussian m₀ (Matrix.of fun _ _ : Fin 1 ↦ v) =
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (fun z ↦ m₀ + s • z) := by
    have h := (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      Matrix.PosDef.one.posSemidef m₀ s).symm
    simpa [hV] using h
  have heval_meas : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
    (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
  have hshift_meas : Measurable fun z : EuclideanSpace ℝ (Fin 1) ↦ m₀ + s • z :=
    measurable_const.add (measurable_id.const_smul s)
  have haff_meas : Measurable fun z : ℝ ↦ m + s * z :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hcomp :
      (((fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) ∘ (fun z ↦ m₀ + s • z)) ∘ WithLp.toLp 2) =
        (fun z : ℝ ↦ m + s * z) ∘ (fun f : Fin 1 → ℝ ↦ f 0) := by
    funext f
    simp [m₀]
  have hpi0 : (fun i : Fin 1 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 1)) i) 1) =
      fun _ : Fin 1 ↦ gaussianReal 0 1 := by
    funext i
    simp
  have heval : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (fun f : Fin 1 → ℝ ↦ f 0) =
      gaussianReal 0 1 := by
    simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  rw [scalarGaussian_def, hgauss, multivariateGaussian_one_eq_map_pi,
    Measure.map_map heval_meas hshift_meas,
    Measure.map_map (heval_meas.comp hshift_meas) (WithLp.measurable_toLp 2 _),
    hcomp, hpi0, ← Measure.map_map haff_meas (measurable_pi_apply 0), heval,
    gaussianReal_map_const_add_const_mul]
  refine congr_arg₂ gaussianReal (by ring) (Subtype.ext (by simp [hs_sq]))

private lemma gaussianReal_prod_map_linear (m₁ : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ m₁ + √v₁ * p.1 + √v₂ * p.2) =
      gaussianReal m₁ (NNReal.mk (v₁ + v₂) (add_nonneg hv₁ hv₂)) := by
  by_cases hsum : v₁ + v₂ = 0
  · have hv₁0 : v₁ = 0 := by linarith
    have hv₂0 : v₂ = 0 := by linarith
    have hfun : (fun p : ℝ × ℝ ↦ m₁ + √v₁ * p.1 + √v₂ * p.2) = fun _ ↦ m₁ := by
      funext p
      simp [hv₁0, hv₂0]
    have hnn : NNReal.mk (v₁ + v₂) (add_nonneg hv₁ hv₂) = (0 : ℝ≥0) := Subtype.ext hsum
    rw [hfun, Measure.map_const, measure_univ, one_smul, hnn, gaussianReal_zero_var]
  · have hpos : 0 < v₁ + v₂ := lt_of_le_of_ne (add_nonneg hv₁ hv₂) (Ne.symm hsum)
    let s : ℝ := √(v₁ + v₂)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = v₁ + v₂ := Real.sq_sqrt hpos.le
    let a : ℝ := √v₁ / s
    let b : ℝ := √v₂ / s
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]
      rw [div_pow, div_pow, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂, ← add_div, hs_sq,
        div_self hpos.ne']
    have hcomp : (fun p : ℝ × ℝ ↦ m₁ + √v₁ * p.1 + √v₂ * p.2) =
        (fun z : ℝ ↦ m₁ + s * z) ∘ (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) := by
      funext p
      dsimp only [Function.comp_apply, a, b]
      field_simp [hs_pos.ne']
      ring
    have haff : Measurable fun z : ℝ ↦ m₁ + s * z :=
      measurable_const.add (measurable_const.mul measurable_id)
    have hlin : Measurable fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 :=
      (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
    rw [hcomp, ← Measure.map_map haff hlin, gaussianReal_map_linear_combination a b hab,
      gaussianReal_map_const_add_const_mul]
    refine congr_arg₂ gaussianReal (by ring) (Subtype.ext (by simp [hs_sq]))

private lemma prod_map_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind (fun a ↦ ν.map (fun b ↦ f (a, b))) := by
  have hfa : ∀ a : α, Measurable (fun b ↦ f (a, b)) := fun a ↦ hf.comp measurable_prodMk_left
  have hmeas : Measurable (fun a ↦ ν.map (fun b ↦ f (a, b))) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun a ↦ (ν.map (fun b ↦ f (a, b))) s) =
        fun a ↦ ∫⁻ b, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f (a, b)) ∂ν := by
      funext a
      rw [Measure.map_apply (hfa a) hs, ← lintegral_indicator_one ((hfa a) hs)]
      refine lintegral_congr fun b ↦ ?_
      by_cases hb : f (a, b) ∈ s <;> simp [hb]
    rw [heq]
    exact ((measurable_const.indicator hs).comp hf).lintegral_prod_right'
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs),
    Measure.bind_apply hs hmeas.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Measure.map_apply (hfa a) hs]
  rfl

private lemma bind_scalarGaussian_scalarGaussian (m₁ : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) :
    (scalarGaussian m₁ v₁).bind (fun y ↦ scalarGaussian y v₂) = scalarGaussian m₁ (v₁ + v₂) := by
  have h1 : scalarGaussian m₁ v₁ =
      (gaussianReal 0 1).map (fun z₁ : ℝ ↦ m₁ + √v₁ * z₁) := by
    rw [scalarGaussian_eq_gaussianReal m₁ hv₁, gaussianReal_map_const_add_const_mul]
    refine congr_arg₂ gaussianReal (by ring) (Subtype.ext (by simp [Real.sq_sqrt hv₁]))
  have h2 : ∀ y : ℝ, scalarGaussian y v₂ =
      (gaussianReal 0 1).map (fun z₂ : ℝ ↦ y + √v₂ * z₂) := fun y ↦ by
    rw [scalarGaussian_eq_gaussianReal y hv₂, gaussianReal_map_const_add_const_mul]
    refine congr_arg₂ gaussianReal (by ring) (Subtype.ext (by simp [Real.sq_sqrt hv₂]))
  have hm1 : Measurable fun z₁ : ℝ ↦ m₁ + √v₁ * z₁ :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hm2 : Measurable (fun y : ℝ ↦ scalarGaussian y v₂) :=
    measurable_scalarGaussian.comp (measurable_id.prodMk measurable_const)
  have hm_sum : Measurable (fun p : ℝ × ℝ ↦ m₁ + √v₁ * p.1 + √v₂ * p.2) :=
    (measurable_const.add (measurable_const.mul measurable_fst)).add
      (measurable_const.mul measurable_snd)
  rw [h1, Measure.bind_map hm1.aemeasurable hm2.aemeasurable]
  simp_rw [h2]
  rw [← prod_map_eq_bind (gaussianReal 0 1) (gaussianReal 0 1) hm_sum,
    gaussianReal_prod_map_linear m₁ hv₁ hv₂,
    ← scalarGaussian_eq_gaussianReal m₁ (add_nonneg hv₁ hv₂)]

private lemma bind_betaKernel_alphaKernel {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ : ℝ} (hτ : 0 < τ)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) {σ : ℝ} (hσ : 0 ≤ σ) :
    (conditionalRegressionBetaKernel j Λ σ).bind
        (fun β ↦ conditionalRegressionAlphaKernel j μ₀ τ (σ, β)) =
      conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ σ := by
  let u : EuclideanSpace ℝ (Fin q) := coordsNegJ j μ₀
  let f : EuclideanSpace ℝ (Fin q) → ℝ := fun β ↦ coordJ j μ₀ - ⟪β, u⟫
  have hf_meas : Measurable f :=
    measurable_const.sub
      (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const))
  have hg_meas : Measurable (fun y : ℝ ↦ scalarGaussian y (τ⁻¹ * σ)) :=
    measurable_scalarGaussian.comp (measurable_id.prodMk measurable_const)
  have hcomp_ker : (fun β ↦ conditionalRegressionAlphaKernel j μ₀ τ (σ, β)) =
      fun β ↦ scalarGaussian (f β) (τ⁻¹ * σ) := by
    funext β
    rw [conditionalRegressionAlphaKernel_apply]
  rw [conditionalRegressionBetaKernel_apply, hcomp_ker,
    ← Measure.bind_map hf_meas.aemeasurable hg_meas.aemeasurable]
  let L : Matrix (Fin 1) (Fin q) ℝ := Matrix.of fun _ k ↦ -u k
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ coordJ j μ₀)
  have hf_aff :
      f = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘ (fun β ↦ L.toEuclideanLin β + c) := by
    funext β
    simp only [Function.comp_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, L, c, f, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hcomm : ∑ k : Fin q, u k * β k = ∑ k : Fin q, β k * u k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  have haff_meas : Measurable (fun β : EuclideanSpace ℝ (Fin q) ↦ L.toEuclideanLin β + c) :=
    (L.toEuclideanLin.continuous_of_finiteDimensional.measurable).add measurable_const
  have hcov_pos : (σ • (blockSubmatrix j Λ)⁻¹).PosSemidef :=
    (posDef_blockSubmatrix j hΛ).inv.posSemidef.smul hσ
  have hmap_f :
      (multivariateGaussian (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹)).map f =
        scalarGaussian (regressionIntercept j μ₀ Λ)
          (σ * ⟪u, (blockSubmatrix j Λ)⁻¹.toEuclideanLin u⟫) := by
    have heval : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    rw [hf_aff, ← Measure.map_map heval haff_meas,
      map_affine_multivariateGaussian _ hcov_pos L c, scalarGaussian_def]
    congr 2
    · ext i
      rw [Subsingleton.elim i 0, regressionIntercept_def]
      simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, L, c,
        Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hcomm : ∑ k : Fin q, u k * (regressionSlope j Λ) k =
          ∑ k : Fin q, (regressionSlope j Λ) k * u k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    · ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
        Matrix.of_apply, L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toLpLin_apply, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
  have hquad_nn : 0 ≤ ⟪u, (blockSubmatrix j Λ)⁻¹.toEuclideanLin u⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posDef_blockSubmatrix j hΛ).inv.posSemidef).inner_nonneg_right u
  have hv₁ : 0 ≤ σ * ⟪u, (blockSubmatrix j Λ)⁻¹.toEuclideanLin u⟫ := mul_nonneg hσ hquad_nn
  have hv₂ : 0 ≤ τ⁻¹ * σ := mul_nonneg (inv_nonneg.mpr hτ.le) hσ
  rw [hmap_f, bind_scalarGaussian_scalarGaussian _ hv₁ hv₂,
    conditionalRegressionAlphaGivenSigmaKernel_apply]
  congr 1
  ring

/-- **Repaired Equation (8), joint $(\sigma_j, \alpha_j)$ prior**: pushing
`conditionalRegressionPriorMeasure` forward by $\theta_j = (\alpha_j, \beta_j, \sigma_j) \mapsto
(\sigma_j, \alpha_j)$ yields the composition product of $\sigma_j \sim
\mathrm{InvGamma}(m/2, \lambda_j/2)$ with the marginalized kernel $\alpha_j \mid \sigma_j$
given by `conditionalRegressionAlphaGivenSigmaKernel`. -/
theorem map_alpha_sigma_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (conditionalRegressionPriorMeasure j μ₀ τ m Λ).map (fun θ ↦ (θ.2.2, θ.1)) =
      conditionalRegressionSigmaMeasure j m Λ ⊗ₘ
        conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ := by
  have hprob_σ : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_conditionalRegressionSigmaMeasure j hm hΛ
  let Pβσ := conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ
  have hprob_βσ : IsProbabilityMeasure Pβσ := inferInstance
  have hswap : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.2, (p.1.2, p.1.1))) :=
    measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst)
  have hproj : Measurable (fun θ : RegressionParam q ↦ (θ.2.2, θ.1)) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hmap_meas : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  rw [conditionalRegressionPriorMeasure_eq_map j μ₀ hτ hm hΛ, Measure.map_map hproj hswap]
  have hcomp_fn :
      ((fun θ : RegressionParam q ↦ (θ.2.2, θ.1)) ∘
        (fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.2, (p.1.2, p.1.1)))) =
        fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.1.1, p.2) := rfl
  rw [hcomp_fn]
  ext A hA
  have hA_pre :
      MeasurableSet ((fun p : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (p.1.1, p.2)) ⁻¹' A) :=
    hA.preimage hmap_meas
  rw [Measure.map_apply hmap_meas hA, Measure.compProd_apply hA_pre, Measure.compProd_apply hA]
  have hker_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
      conditionalRegressionAlphaKernel j μ₀ τ p
        (Prod.mk p ⁻¹' ((fun q : (ℝ × EuclideanSpace ℝ (Fin q)) × ℝ ↦ (q.1.1, q.2)) ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left (κ := conditionalRegressionAlphaKernel j μ₀ τ) hA_pre
  have hker_meas' : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦
      conditionalRegressionAlphaKernel j μ₀ τ p (Prod.mk p.1 ⁻¹' A) := hker_meas
  change (∫⁻ p : ℝ × EuclideanSpace ℝ (Fin q),
      conditionalRegressionAlphaKernel j μ₀ τ p (Prod.mk p.1 ⁻¹' A) ∂Pβσ) = _
  dsimp only [Pβσ]
  rw [Measure.lintegral_compProd hker_meas']
  refine lintegral_congr_ae ?_
  rw [conditionalRegressionSigmaMeasure_def]
  filter_upwards [ae_pos_inverseGammaMeasure (m / 2) (schurScalar j Λ / 2)] with σ hσ
  have hA_σ : MeasurableSet (Prod.mk σ ⁻¹' A) := measurable_prodMk_left hA
  have ha_meas : Measurable (fun β : EuclideanSpace ℝ (Fin q) ↦
      conditionalRegressionAlphaKernel j μ₀ τ (σ, β)) :=
    (Kernel.measurable (conditionalRegressionAlphaKernel j μ₀ τ)).comp measurable_prodMk_left
  rw [← Measure.bind_apply hA_σ ha_meas.aemeasurable,
    bind_betaKernel_alphaKernel j μ₀ hτ hΛ hσ.le,
    conditionalRegressionAlphaGivenSigmaKernel_apply]

end RepairedEq8

section MarginalStudentTPriors

/-- **Marginal $\beta_j$ Student-$t$ prior (Section 3, line 148)**: pushing
`conditionalRegressionPriorMeasure` forward to $\beta_j$ yields the multivariate Student-$t$
distribution $\beta_j \sim t_m(\Lambda_{-j}^{-1}\psi_j, (\lambda_j / m)\Lambda_{-j}^{-1})$. -/
theorem map_beta_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (conditionalRegressionPriorMeasure j μ₀ τ m Λ).map (fun θ ↦ θ.2.1) =
      multivariateTMeasure (regressionSlope j Λ)
        ((schurScalar j Λ / m) • (blockSubmatrix j Λ)⁻¹) m := by
  have hprob_σ : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_conditionalRegressionSigmaMeasure j hm hΛ
  have hproj : Measurable (fun θ : RegressionParam q ↦ (θ.2.2, θ.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have hcomp : (fun θ : RegressionParam q ↦ θ.2.1) =
      Prod.snd ∘ (fun θ : RegressionParam q ↦ (θ.2.2, θ.2.1)) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd hproj,
    map_beta_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ]
  change (conditionalRegressionSigmaMeasure j m Λ ⊗ₘ conditionalRegressionBetaKernel j Λ).snd = _
  have hker : (⇑(conditionalRegressionBetaKernel j Λ)) =
      fun σ ↦ multivariateGaussian (regressionSlope j Λ) (σ • (blockSubmatrix j Λ)⁻¹) :=
    funext fun σ ↦ conditionalRegressionBetaKernel_apply j Λ σ
  rw [Measure.snd_compProd, conditionalRegressionSigmaMeasure_def, hker]
  have hm_pos : 0 < m / 2 := by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hlam : 0 < schurScalar j Λ :=
    ((posDef_iff_blockSubmatrix_and_schurScalar_pos j ⟨Λ, hΛ.isHermitian⟩).mp hΛ).2
  have hR : ((blockSubmatrix j Λ)⁻¹).PosSemidef := (posDef_blockSubmatrix j hΛ).inv.posSemidef
  have hbind := bind_inverseGammaMeasure_multivariateGaussian (regressionSlope j Λ) hR
    hm_pos (half_pos hlam)
  have hm_ne : m ≠ 0 := by linarith
  simpa only [show (schurScalar j Λ / 2) / (m / 2) = schurScalar j Λ / m by field_simp [hm_ne],
    show 2 * (m / 2) = m by ring] using hbind

/-- **Marginal $\alpha_j$ Student-$t$ prior (Section 3, line 148)**: pushing
`conditionalRegressionPriorMeasure` forward to $\alpha_j$ (embedded in
`EuclideanSpace ℝ (Fin 1)`) yields the $1$-dimensional Student-$t$ distribution
$\alpha_j \sim t_m(\mu_{0j} - \langle \Lambda_{-j}^{-1}\psi_j, \mu_{0,-j}\rangle,
(\lambda_j / m)(\tau^{-1} + \langle \mu_{0,-j}, \Lambda_{-j}^{-1}\mu_{0,-j}\rangle))$. -/
theorem map_alpha_conditionalRegressionPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (conditionalRegressionPriorMeasure j μ₀ τ m Λ).map
        (fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ θ.1)) =
      multivariateTMeasure (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept j μ₀ Λ)
        (((schurScalar j Λ / m) *
          (τ⁻¹ + ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) m := by
  have hprob_σ : IsProbabilityMeasure (conditionalRegressionSigmaMeasure j m Λ) :=
    isProbabilityMeasure_conditionalRegressionSigmaMeasure j hm hΛ
  let toFin1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun α ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ α)
  have htoFin1 : Measurable toFin1 :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hproj : Measurable (fun θ : RegressionParam q ↦ (θ.2.2, θ.1)) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hcomp : (fun θ : RegressionParam q ↦ toFin1 θ.1) =
      (toFin1 ∘ Prod.snd) ∘ (fun θ : RegressionParam q ↦ (θ.2.2, θ.1)) := rfl
  rw [hcomp, ← Measure.map_map (htoFin1.comp measurable_snd) hproj,
    map_alpha_sigma_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ,
    ← Measure.map_map htoFin1 measurable_snd]
  change ((conditionalRegressionSigmaMeasure j m Λ ⊗ₘ
      conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ).snd).map toFin1 = _
  have hker_meas : Measurable (conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ) :=
    Kernel.measurable _
  rw [Measure.snd_compProd,
    Measure.map_bind hker_meas.aemeasurable htoFin1.aemeasurable,
    conditionalRegressionSigmaMeasure_def]
  let c : ℝ :=
    τ⁻¹ + ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫
  have hc_pos : 0 < c := by
    have hq : 0 ≤ ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posDef_blockSubmatrix j hΛ).inv.posSemidef).inner_nonneg_right (coordsNegJ j μ₀)
    linarith [inv_pos.mpr hτ]
  have heval : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
  have hmap_sg : ∀ σ : ℝ,
      (conditionalRegressionAlphaGivenSigmaKernel j μ₀ τ Λ σ).map toFin1 =
        multivariateGaussian (toFin1 (regressionIntercept j μ₀ Λ))
          (σ • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := fun σ ↦ by
    rw [conditionalRegressionAlphaGivenSigmaKernel_apply, scalarGaussian_def,
      Measure.map_map htoFin1 heval]
    have hid : toFin1 ∘ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = id := by
      funext x
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    have hmat : (Matrix.of fun _ _ : Fin 1 ↦ σ * c) =
        σ • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      ext i k
      rw [Subsingleton.elim i 0, Subsingleton.elim k 0]
      simp
    rw [hid, Measure.map_id, hmat]
  simp_rw [hmap_sg]
  have hm_pos : 0 < m / 2 := by
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hlam : 0 < schurScalar j Λ :=
    ((posDef_iff_blockSubmatrix_and_schurScalar_pos j ⟨Λ, hΛ.isHermitian⟩).mp hΛ).2
  have hR : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul hc_pos).posSemidef
  have hbind := bind_inverseGammaMeasure_multivariateGaussian
    (toFin1 (regressionIntercept j μ₀ Λ)) hR hm_pos (half_pos hlam)
  have hm_ne : m ≠ 0 := by linarith
  simpa only [show (schurScalar j Λ / 2) / (m / 2) = schurScalar j Λ / m by field_simp [hm_ne],
    show 2 * (m / 2) = m by ring, smul_smul] using hbind

end MarginalStudentTPriors

section GaussianLimits

private lemma half_add_conjTranspose_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (1 / 2 : ℝ) • (M + Mᴴ) = M := by
  rw [hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

/-- Scaled prior scatter matrix preserving $(\Lambda_{-j}, \psi_j)$ while fixing the asymptotic
conditional residual scale $\lambda_j / m = s_0$ at degrees of freedom $m$ (Section 3). -/
def scaledResidualScatter {q : ℕ} (j : Fin (q + 1)) (Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (m s₀ : ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  (assembleSymmMatrix j
    (m * s₀ + ⟪regressionSlope j Λ₀, (blockSubmatrix j Λ₀).toEuclideanLin (regressionSlope j Λ₀)⟫)
    (blockXi j Λ₀)
    (blockSymmSubmatrix j
      ⟨(1 / 2 : ℝ) • (Λ₀ + Λ₀ᴴ),
        (Matrix.isHermitian_add_transpose_self Λ₀).smul (star_trivial _)⟩) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)

theorem scaledResidualScatter_def {q : ℕ} (j : Fin (q + 1))
    (Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (m s₀ : ℝ) :
    scaledResidualScatter j Λ₀ m s₀ =
      (assembleSymmMatrix j
        (m * s₀ +
          ⟪regressionSlope j Λ₀, (blockSubmatrix j Λ₀).toEuclideanLin (regressionSlope j Λ₀)⟫)
        (blockXi j Λ₀)
        (blockSymmSubmatrix j
          ⟨(1 / 2 : ℝ) • (Λ₀ + Λ₀ᴴ),
            (Matrix.isHermitian_add_transpose_self Λ₀).smul (star_trivial _)⟩) :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
  unfold scaledResidualScatter
  rfl

private lemma isHermitian_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    (Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (m s₀ : ℝ) :
    (scaledResidualScatter j Λ₀ m s₀).IsHermitian :=
  selfAdjoint.isHermitian_coe _

/-- The scaled scatter matrix preserves the principal submatrix $\Lambda_{-j}$. -/
@[simp]
theorem blockSubmatrix_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) (m s₀ : ℝ) :
    blockSubmatrix j (scaledResidualScatter j Λ₀ m s₀) = blockSubmatrix j Λ₀ := by
  rw [scaledResidualScatter_def, ← coe_blockSymmSubmatrix, blockSymmSubmatrix_assembleSymmMatrix,
    coe_blockSymmSubmatrix]
  change blockSubmatrix j ((1 / 2 : ℝ) • (Λ₀ + Λ₀ᴴ)) = blockSubmatrix j Λ₀
  rw [half_add_conjTranspose_of_isHermitian hΛ₀.isHermitian]

/-- The scaled scatter matrix preserves the regression slope $\Lambda_{-j}^{-1}\psi_j$. -/
@[simp]
theorem regressionSlope_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) (m s₀ : ℝ) :
    regressionSlope j (scaledResidualScatter j Λ₀ m s₀) = regressionSlope j Λ₀ := by
  rw [regressionSlope_def, scaledResidualScatter_def, blockXi_assembleSymmMatrix,
    ← scaledResidualScatter_def, blockSubmatrix_scaledResidualScatter j hΛ₀ m s₀,
    ← regressionSlope_def]

/-- The scaled scatter matrix preserves the regression intercept
$\mu_{0j} - \langle \Lambda_{-j}^{-1}\psi_j, \mu_{0,-j}\rangle$. -/
@[simp]
theorem regressionIntercept_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ₀ : Λ₀.PosDef) (m s₀ : ℝ) :
    regressionIntercept j μ₀ (scaledResidualScatter j Λ₀ m s₀) =
      regressionIntercept j μ₀ Λ₀ := by
  rw [regressionIntercept_def, regressionSlope_scaledResidualScatter j hΛ₀ m s₀,
    ← regressionIntercept_def]

/-- The scaled scatter matrix sets the Schur complement $\lambda_j$ to $m s_0$. -/
@[simp]
theorem schurScalar_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) (m s₀ : ℝ) :
    schurScalar j (scaledResidualScatter j Λ₀ m s₀) = m * s₀ := by
  let D := blockSubmatrix j Λ₀
  have hD : D.PosDef := posDef_blockSubmatrix j hΛ₀
  have hD_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD.det_pos.ne'.isUnit
  have hlin : D.toEuclideanLin (regressionSlope j Λ₀) = blockXi j Λ₀ := by
    rw [regressionSlope_def]
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have h1 : ∑ x : Fin q, ∑ y : Fin q, D i x * (D⁻¹ x y * blockXi j Λ₀ y) =
        ∑ y : Fin q, (∑ x : Fin q, D i x * D⁻¹ x y) * blockXi j Λ₀ y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    rw [h1]
    have hrow : ∀ y : Fin q,
        (∑ x : Fin q, D i x * D⁻¹ x y) = (1 : Matrix (Fin q) (Fin q) ℝ) i y :=
      fun y ↦ congr_fun (congr_fun hD_inv i) y
    simp_rw [hrow, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [schurScalar_def, scaledResidualScatter_def, blockOmega_assembleSymmMatrix,
    blockXi_assembleSymmMatrix, ← scaledResidualScatter_def,
    blockSubmatrix_scaledResidualScatter j hΛ₀ m s₀, ← regressionSlope_def]
  change m * s₀ + ⟪regressionSlope j Λ₀, D.toEuclideanLin (regressionSlope j Λ₀)⟫ -
      ⟪blockXi j Λ₀, regressionSlope j Λ₀⟫ = m * s₀
  rw [hlin, real_inner_comm]
  ring

/-- The scaled scatter matrix `scaledResidualScatter j Λ₀ m s₀` is positive definite whenever
`Λ₀.PosDef`, `0 < m`, and `0 < s₀`. -/
theorem posDef_scaledResidualScatter {q : ℕ} (j : Fin (q + 1))
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) {m s₀ : ℝ}
    (hm : 0 < m) (hs₀ : 0 < s₀) :
    (scaledResidualScatter j Λ₀ m s₀).PosDef := by
  let S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    ⟨scaledResidualScatter j Λ₀ m s₀, isHermitian_scaledResidualScatter j Λ₀ m s₀⟩
  change (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
  rw [posDef_iff_blockSubmatrix_and_schurScalar_pos j S]
  change (blockSubmatrix j (scaledResidualScatter j Λ₀ m s₀)).PosDef ∧
    0 < schurScalar j (scaledResidualScatter j Λ₀ m s₀)
  rw [blockSubmatrix_scaledResidualScatter j hΛ₀ m s₀,
    schurScalar_scaledResidualScatter j hΛ₀ m s₀]
  exact ⟨posDef_blockSubmatrix j hΛ₀, mul_pos hm hs₀⟩

private lemma tendsto_coe_Ioi {q : ℕ} :
    Tendsto (fun m : Set.Ioi (q : ℝ) ↦ (⟨(m : ℝ), lt_of_le_of_lt (Nat.cast_nonneg q) m.2⟩ :
        Set.Ioi (0 : ℝ)))
      atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⟨max ((q : ℝ) + 1) (b : ℝ), lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩, ?_⟩
  intro a ha
  change (b : ℝ) ≤ (a : ℝ)
  exact (le_max_right ((q : ℝ) + 1) (b : ℝ)).trans (Subtype.coe_le_coe.mp ha)

/-- **Gaussian limit of the marginal $\beta_j$ Student-$t$ prior as $m \to \infty$**: holding
$(\Lambda_{-j}, \psi_j)$ and the asymptotic conditional residual scale $s_0 > 0$ fixed, the
marginal law of $\beta_j$ converges weakly in `ProbabilityMeasure` to
$\mathcal{N}(\Lambda_{-j}^{-1}\psi_j, s_0 \Lambda_{-j}^{-1})$. -/
theorem tendsto_beta_marginal_atTop {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ s₀ : ℝ} (hτ : 0 < τ) (hs₀ : 0 < s₀)
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin q)))
      (fun m : Set.Ioi (q : ℝ) ↦
        have : IsProbabilityMeasure
            ((conditionalRegressionPriorMeasure j μ₀ τ (m : ℝ)
              (scaledResidualScatter j Λ₀ (m : ℝ) s₀)).map (fun θ ↦ θ.2.1)) := by
          have hpos : 0 < (m : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg q) m.2
          have hΛm := posDef_scaledResidualScatter j hΛ₀ hpos hs₀
          have hprob := isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ m.2 hΛm
          exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob
        ((conditionalRegressionPriorMeasure j μ₀ τ (m : ℝ)
          (scaledResidualScatter j Λ₀ (m : ℝ) s₀)).map (fun θ ↦ θ.2.1)).toProbabilityMeasure)
      atTop
      (𝓝 (multivariateGaussian (regressionSlope j Λ₀)
        (s₀ • (blockSubmatrix j Λ₀)⁻¹)).toProbabilityMeasure) := by
  let S_lim : Matrix (Fin q) (Fin q) ℝ := s₀ • (blockSubmatrix j Λ₀)⁻¹
  have hS_lim : S_lim.PosSemidef := ((posDef_blockSubmatrix j hΛ₀).inv.smul hs₀).posSemidef
  have hlim := (tendsto_multivariateTMeasure_atTop (regressionSlope j Λ₀) hS_lim).comp
    (tendsto_coe_Ioi (q := q))
  refine hlim.congr fun m ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  have hpos : 0 < (m : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg q) m.2
  have hΛm := posDef_scaledResidualScatter j hΛ₀ hpos hs₀
  rw [Measure.coe_toProbabilityMeasure]
  change multivariateTMeasure (regressionSlope j Λ₀) S_lim (m : ℝ) = _
  rw [map_beta_conditionalRegressionPriorMeasure j μ₀ hτ m.2 hΛm,
    regressionSlope_scaledResidualScatter j hΛ₀ (m : ℝ) s₀,
    schurScalar_scaledResidualScatter j hΛ₀ (m : ℝ) s₀,
    blockSubmatrix_scaledResidualScatter j hΛ₀ (m : ℝ) s₀]
  have hm_ne : (m : ℝ) ≠ 0 := hpos.ne'
  rw [mul_div_cancel_left₀ s₀ hm_ne]

/-- **Gaussian limit of the marginal $\alpha_j$ Student-$t$ prior as $m \to \infty$**: holding
$(\Lambda_{-j}, \psi_j)$ and the asymptotic conditional residual scale $s_0 > 0$ fixed, the
marginal law of $\alpha_j$ converges weakly in `ProbabilityMeasure` to
$\mathcal{N}(\mu_{0j} - \langle \Lambda_{-j}^{-1}\psi_j, \mu_{0,-j}\rangle,
s_0(\tau^{-1} + \langle \mu_{0,-j}, \Lambda_{-j}^{-1}\mu_{0,-j}\rangle))$. -/
theorem tendsto_alpha_marginal_atTop {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ s₀ : ℝ} (hτ : 0 < τ) (hs₀ : 0 < s₀)
    {Λ₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ₀ : Λ₀.PosDef) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)))
      (fun m : Set.Ioi (q : ℝ) ↦
        have : IsProbabilityMeasure
            ((conditionalRegressionPriorMeasure j μ₀ τ (m : ℝ)
              (scaledResidualScatter j Λ₀ (m : ℝ) s₀)).map
                (fun θ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1)) := by
          have hpos : 0 < (m : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg q) m.2
          have hΛm := posDef_scaledResidualScatter j hΛ₀ hpos hs₀
          have hprob := isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ m.2 hΛm
          have hmeas : Measurable (fun θ : RegressionParam q ↦
              WithLp.toLp 2 (fun _ : Fin 1 ↦ θ.1)) :=
            (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_fst)
          exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
        ((conditionalRegressionPriorMeasure j μ₀ τ (m : ℝ)
          (scaledResidualScatter j Λ₀ (m : ℝ) s₀)).map
            (fun θ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ θ.1)).toProbabilityMeasure)
      atTop
      (𝓝 (multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept j μ₀ Λ₀)
        ((s₀ * (τ⁻¹ + ⟪coordsNegJ j μ₀,
          (blockSubmatrix j Λ₀)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ))).toProbabilityMeasure) := by
  let c : ℝ :=
    τ⁻¹ + ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ₀)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫
  have hc_pos : 0 < c := by
    have hq : 0 ≤ ⟪coordsNegJ j μ₀, (blockSubmatrix j Λ₀)⁻¹.toEuclideanLin (coordsNegJ j μ₀)⟫ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr
        (posDef_blockSubmatrix j hΛ₀).inv.posSemidef).inner_nonneg_right (coordsNegJ j μ₀)
    linarith [inv_pos.mpr hτ]
  let S_lim : Matrix (Fin 1) (Fin 1) ℝ := (s₀ * c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS_lim : S_lim.PosSemidef := (Matrix.PosDef.one.smul (mul_pos hs₀ hc_pos)).posSemidef
  have hlim := (tendsto_multivariateTMeasure_atTop
    (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept j μ₀ Λ₀) hS_lim).comp
    (tendsto_coe_Ioi (q := q))
  refine hlim.congr fun m ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  have hpos : 0 < (m : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg q) m.2
  have hΛm := posDef_scaledResidualScatter j hΛ₀ hpos hs₀
  rw [Measure.coe_toProbabilityMeasure]
  change multivariateTMeasure
      (WithLp.toLp 2 fun _ : Fin 1 ↦ regressionIntercept j μ₀ Λ₀) S_lim (m : ℝ) = _
  rw [map_alpha_conditionalRegressionPriorMeasure j μ₀ hτ m.2 hΛm,
    regressionIntercept_scaledResidualScatter j μ₀ hΛ₀ (m : ℝ) s₀,
    schurScalar_scaledResidualScatter j hΛ₀ (m : ℝ) s₀,
    blockSubmatrix_scaledResidualScatter j hΛ₀ (m : ℝ) s₀]
  have hm_ne : (m : ℝ) ≠ 0 := hpos.ne'
  rw [mul_div_cancel_left₀ s₀ hm_ne]

end GaussianLimits

section Section4SimulationSetup

/-- Data-generating mean vector $(1, 4, 9)^T$ in the Section 4 simulation study. -/
def sec4TrueMean : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 4, 9]

theorem sec4TrueMean_def : sec4TrueMean = WithLp.toLp 2 ![1, 4, 9] := by
  unfold sec4TrueMean
  rfl

/-- Data-generating covariance matrix $\Sigma_{\mathrm{true}}$ in the Section 4 simulation
study. -/
def sec4TrueCov : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, 2, 2; 2, 4, 2; 2, 2, 9]

theorem sec4TrueCov_def : sec4TrueCov = !![4, 2, 2; 2, 4, 2; 2, 2, 9] := by
  unfold sec4TrueCov
  rfl

/-- Joint Normal--Inverse-Wishart prior mean $\mu_0 = (0, 0, 0)^T$ in the Section 4 simulation
study. -/
def sec4PriorMean : EuclideanSpace ℝ (Fin 3) := 0

theorem sec4PriorMean_def : sec4PriorMean = 0 := by
  unfold sec4PriorMean
  rfl

/-- Joint Normal--Inverse-Wishart prior precision multiplier $\tau = 1$ in the Section 4
simulation study. -/
def sec4PriorTau : ℝ := 1

theorem sec4PriorTau_def : sec4PriorTau = 1 := by
  unfold sec4PriorTau
  rfl

/-- Joint Normal--Inverse-Wishart prior degrees of freedom $m = 3$ in the Section 4 simulation
study. -/
def sec4PriorDf : ℝ := 3

theorem sec4PriorDf_def : sec4PriorDf = 3 := by
  unfold sec4PriorDf
  rfl

/-- Joint Normal--Inverse-Wishart prior scatter matrix $\Lambda = 60 I_3$ in the Section 4
simulation study. -/
def sec4PriorScatter : Matrix (Fin 3) (Fin 3) ℝ := (60 : ℝ) • 1

theorem sec4PriorScatter_def :
    sec4PriorScatter = (60 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold sec4PriorScatter
  rfl

/-- The Section 4 data-generating covariance matrix $\Sigma_{\mathrm{true}}$ is positive
definite. -/
theorem posDef_sec4TrueCov : sec4TrueCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sec4TrueCov_def]
  · have hsum : star x ⬝ᵥ sec4TrueCov.mulVec x =
        2 * (x 0 + x 1 + x 2) ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 7 * x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, sec4TrueCov_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> assumption

/-- The Section 4 prior scatter matrix $\Lambda = 60 I_3$ is positive definite. -/
theorem posDef_sec4PriorScatter : sec4PriorScatter.PosDef := by
  rw [sec4PriorScatter_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- The Section 4 hyperparameters satisfy the Normal--Inverse-Wishart validity domain
$0 < \tau$, $q < m$ (with $q = 2$), and $\Lambda \succ 0$. -/
theorem sec4_valid_niw : 0 < sec4PriorTau ∧ (2 : ℝ) < sec4PriorDf ∧ sec4PriorScatter.PosDef :=
  ⟨by rw [sec4PriorTau_def]; norm_num, by rw [sec4PriorDf_def]; norm_num, posDef_sec4PriorScatter⟩

private lemma sec4_blockSubmatrix_eq (j : Fin 3) :
    blockSubmatrix j sec4PriorScatter = (60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext k l
  simp only [blockSubmatrix_apply, sec4PriorScatter_def, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, (Fin.succAbove_right_injective).eq_iff]

private lemma sec4_blockSubmatrix_inv_eq (j : Fin 3) :
    (blockSubmatrix j sec4PriorScatter)⁻¹ = (1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sec4_blockSubmatrix_eq j]
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, Matrix.mul_one]
  norm_num

private lemma sec4_blockXi_eq (j : Fin 3) : blockXi j sec4PriorScatter = 0 := by
  ext k
  simp [blockXi_apply, sec4PriorScatter_def, Fin.succAbove_ne j k]

/-- For every variable $j \in \mathrm{Fin}\; 3$, the Section 4 prior Schur complement is
$\lambda_j = 60$. -/
theorem sec4_schurScalar_eq (j : Fin 3) : schurScalar j sec4PriorScatter = 60 := by
  rw [schurScalar_def, blockOmega_apply, sec4_blockXi_eq j, inner_zero_left, sub_zero,
    sec4PriorScatter_def]
  simp

/-- For every variable $j \in \mathrm{Fin}\; 3$, the Section 4 prior regression slope mean is
$\beta_{0j} = 0$. -/
theorem sec4_regressionSlope_eq (j : Fin 3) : regressionSlope j sec4PriorScatter = 0 := by
  rw [regressionSlope_def, sec4_blockXi_eq j, map_zero]

/-- For every variable $j \in \mathrm{Fin}\; 3$, the Section 4 prior regression intercept mean is
$\alpha_{0j} = 0$. -/
theorem sec4_regressionIntercept_eq (j : Fin 3) :
    regressionIntercept j sec4PriorMean sec4PriorScatter = 0 := by
  rw [regressionIntercept_def, coordJ_apply, sec4PriorMean_def, sec4_regressionSlope_eq j,
    inner_zero_left, sub_zero]
  rfl

/-- In the Section 4 simulation setup, the exact induced marginal prior on $\sigma_j$ is
$\mathrm{InvGamma}(3/2, 30)$ (i.e., $W^{-1}(3, 60)$). -/
theorem sec4_sigma_marginal_eq (j : Fin 3) :
    (conditionalRegressionPriorMeasure j
        sec4PriorMean sec4PriorTau sec4PriorDf sec4PriorScatter).map (fun θ ↦ θ.2.2) =
      inverseGammaMeasure (3 / 2) 30 := by
  have hv := sec4_valid_niw
  rw [map_sigma_conditionalRegressionPriorMeasure j sec4PriorMean hv.1 hv.2.1 hv.2.2,
    sec4PriorDf_def, sec4_schurScalar_eq j]
  norm_num

/-- In the Section 4 simulation setup, the conditional prior on $\beta_j \mid \sigma_j$ is
$\mathcal{N}_2(0, (\sigma_j / 60) I_2)$. -/
theorem sec4_beta_given_sigma_eq (j : Fin 3) (σ : ℝ) :
    conditionalRegressionBetaKernel j sec4PriorScatter σ =
      multivariateGaussian 0 (σ • ((1 / 60 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [conditionalRegressionBetaKernel_apply, sec4_regressionSlope_eq j,
    sec4_blockSubmatrix_inv_eq j]

/-- In the Section 4 simulation setup, the conditional prior on $\alpha_j \mid \sigma_j$ is
$\mathcal{N}(0, \sigma_j)$. -/
theorem sec4_alpha_given_sigma_eq (j : Fin 3) (σ : ℝ) :
    conditionalRegressionAlphaGivenSigmaKernel j sec4PriorMean sec4PriorTau sec4PriorScatter σ =
      scalarGaussian 0 σ := by
  rw [conditionalRegressionAlphaGivenSigmaKernel_apply, sec4_regressionIntercept_eq j,
    sec4PriorMean_def, sec4PriorTau_def]
  have hzero : coordsNegJ j (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    simp [coordsNegJ_apply]
  rw [hzero, inner_zero_left, add_zero, inv_one, mul_one]

/-- In the Section 4 simulation setup, the exact induced marginal prior on $\beta_j$ is
$t_3(0, \frac{1}{3} I_2)$. -/
theorem sec4_beta_marginal_eq (j : Fin 3) :
    (conditionalRegressionPriorMeasure j
        sec4PriorMean sec4PriorTau sec4PriorDf sec4PriorScatter).map (fun θ ↦ θ.2.1) =
      multivariateTMeasure 0 ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 := by
  have hv := sec4_valid_niw
  rw [map_beta_conditionalRegressionPriorMeasure j sec4PriorMean hv.1 hv.2.1 hv.2.2,
    sec4_regressionSlope_eq j, sec4_schurScalar_eq j, sec4_blockSubmatrix_inv_eq j,
    sec4PriorDf_def, smul_smul]
  norm_num

/-- In the Section 4 simulation setup, the exact induced marginal prior on $\alpha_j$ is
$t_3(0, 20)$. -/
theorem sec4_alpha_marginal_eq (j : Fin 3) :
    (conditionalRegressionPriorMeasure j
        sec4PriorMean sec4PriorTau sec4PriorDf sec4PriorScatter).map
        (fun θ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ θ.1)) =
      multivariateTMeasure 0 ((20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 3 := by
  have hv := sec4_valid_niw
  rw [map_alpha_conditionalRegressionPriorMeasure j sec4PriorMean hv.1 hv.2.1 hv.2.2,
    sec4_regressionIntercept_eq j, sec4_schurScalar_eq j, sec4PriorMean_def, sec4PriorTau_def,
    sec4PriorDf_def]
  have hmean : (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by
    ext i
    simp
  have hzero : coordsNegJ j (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    simp [coordsNegJ_apply]
  rw [hmean, hzero, inner_zero_left, add_zero, inv_one, mul_one]
  norm_num

end Section4SimulationSetup

end Papers.arxiv_2208_12930
