module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2207_09573.Appendix
public import Papers.arxiv_2207_09573.Consistency
public import TauCeti.Probability.Distributions.Gaussian.LowDimension

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Source Discrepancy 5: Bivariate Normal Posterior Predictive Slope and Mean (Example 3)

Formalization of the counterexample and sharp general-$n$ conjugate Gaussian posterior predictive
regression curve theorem for Section 4, Example 3 (`main.tex`,
lines 369–402) of Agustin G. Nogales, *Consistency of the Bayes Estimator of a Regression Curve*
(`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.discrepancy5_counterexample`: at $n = 0, \mu = 0, \sigma = 1, \tau = 1,
  \rho = 1/2$, the source slope formula evaluates to $-13/22$ whereas the exact posterior
  predictive slope is $3/4$, and at $x_1 = 1$ the source regression curve gives $-13/22$ while the
  exact posterior predictive expectation is $3/4$.
* `Papers.arxiv_2207_09573.repairedEx3Est_ae_eq_condExp`: for all $n \in \mathbb{N}$, $\mu \in
  \mathbb{R}$, $\sigma > 0$, $\tau > 0$, and $-1 < \rho < 1$, the posterior predictive conditional
  expectation of $X_2$ given $(X'_{(n)}, X_1)$ equals $(1 - \rho_{1, n})\mu_n(X') + \rho_{1, n}
  X_1$ almost surely.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2207_09573

section Discrepancy5

/-- Source parameter `a_n(ρ, σ, τ) = 2 (n + 1) (1 + ρ) + σ² / τ²` in Example 3. -/
noncomputable def paperEx3An (n : ℕ) (ρ σ τ : ℝ) : ℝ :=
  2 * ((n : ℝ) + 1) * (1 + ρ) + σ ^ 2 / τ ^ 2

/-- Source slope `ρ₁` in Example 3 (`main.tex`, line 392). -/
noncomputable def paperEx3Rho1 (n : ℕ) (ρ σ τ : ℝ) : ℝ :=
  let a := paperEx3An n ρ σ τ;
  -((a + (1 - ρ) / (1 + ρ)) / (a - (1 - ρ) / (1 + ρ))) * ρ

/-- Source intercept mean `m₁(x')` in Example 3 (`main.tex`, line 394). -/
noncomputable def paperEx3Mean1 {n : ℕ} (ρ σ τ μ : ℝ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  let a := paperEx3An n ρ σ τ
  let r1 := paperEx3Rho1 n ρ σ τ
  let s1 := ∑ i : Fin n, ((x' i).1 + (x' i).2)
  (s1 + (1 + ρ) * (σ ^ 2 / τ ^ 2) * μ) / (2 * (1 - r1) * (1 + ρ) ^ 2 * σ ^ 2 * a)

/-- Source posterior predictive regression curve `(1 - ρ₁) m₁(x') + ρ₁ x₁` in Example 3. -/
noncomputable def paperEx3RegCurve {n : ℕ} (ρ σ τ μ : ℝ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  let r1 := paperEx3Rho1 n ρ σ τ
  (1 - r1) * paperEx3Mean1 ρ σ τ μ x' + r1 * x₁

/-- Exact posterior variance `v_n² = (2 n / (σ² (1 + ρ)) + τ⁻²)⁻¹` of `θ` given `x'` in
Example 3. -/
noncomputable def repairedEx3PostVar (n : ℕ) (ρ σ τ : ℝ) : ℝ :=
  (2 * (n : ℝ) / (σ ^ 2 * (1 + ρ)) + τ⁻¹ ^ 2)⁻¹

/-- Exact posterior mean `μ_n(x') = v_n² (s₁(x') / (σ² (1 + ρ)) + μ / τ²)` of `θ` given `x'` in
Example 3. -/
noncomputable def repairedEx3PostMean {n : ℕ} (ρ σ τ μ : ℝ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  let s1 := ∑ i : Fin n, ((x' i).1 + (x' i).2)
  repairedEx3PostVar n ρ σ τ * (s1 / (σ ^ 2 * (1 + ρ)) + μ / τ ^ 2)

/-- Exact posterior predictive slope `ρ_{1, n} = (ρ σ² + v_n²) / (σ² + v_n²)` in Example 3. -/
noncomputable def repairedEx3Rho1 (n : ℕ) (ρ σ τ : ℝ) : ℝ :=
  let vn2 := repairedEx3PostVar n ρ σ τ
  (ρ * σ ^ 2 + vn2) / (σ ^ 2 + vn2)

/-- Exact posterior predictive regression curve `(1 - ρ_{1, n}) μ_n(x') + ρ_{1, n} x₁` in
Example 3. -/
noncomputable def repairedEx3RegCurve {n : ℕ} (ρ σ τ μ : ℝ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  let r1 := repairedEx3Rho1 n ρ σ τ
  (1 - r1) * repairedEx3PostMean ρ σ τ μ x' + r1 * x₁

/-- Bivariate normal covariance matrix `σ² [[1, ρ], [ρ, 1]]` on `Fin 2`. -/
noncomputable def bivarNormCov (σ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ ^ 2, ρ * σ ^ 2; ρ * σ ^ 2, σ ^ 2]

/-- Cholesky factor `[[σ, 0], [σ ρ, σ √(1 - ρ²)]]` of `bivarNormCov σ ρ`. -/
noncomputable def bivarNormChol (σ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ, 0; σ * ρ, σ * Real.sqrt (1 - ρ ^ 2)]

private lemma bivarNormChol_mul_transpose {σ ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    bivarNormChol σ ρ * (bivarNormChol σ ρ).transpose = bivarNormCov σ ρ := by
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m
  ext i j
  match i, j with
  | 0, 0 => simp [bivarNormChol, bivarNormCov, Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 0, 1 => simp [bivarNormChol, bivarNormCov, Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 0 => simp [bivarNormChol, bivarNormCov, Matrix.mul_apply, Fin.sum_univ_two]; ring
  | 1, 1 =>
    simp only [bivarNormChol, bivarNormCov, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.isValue]
    calc
      σ * ρ * (σ * ρ) + σ * Real.sqrt (1 - ρ ^ 2) * (σ * Real.sqrt (1 - ρ ^ 2))
          = σ ^ 2 * ρ ^ 2 + σ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 := by ring
      _ = σ ^ 2 := by rw [hsq]; ring

/-- Bivariate normal distribution `N₂((θ, θ), σ² [[1, ρ], [ρ, 1]])` on `ℝ × ℝ`. -/
noncomputable def bivarNormMeasure (σ ρ θ : ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 ![θ, θ]) (bivarNormCov σ ρ)).map
    (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))

/-- Sampling Markov kernel of Example 3 parameterized by `θ : ℝ`. -/
noncomputable def bivarNormKernel (σ ρ : ℝ) : Kernel ℝ (ℝ × ℝ) where
  toFun := bivarNormMeasure σ ρ
  measurable' := by
    have hm : Measurable (fun θ : ℝ ↦
        (WithLp.toLp 2 ![θ, θ] : EuclideanSpace ℝ (Fin 2))) := by
      refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.2 fun i ↦ ?_)
      fin_cases i <;> fun_prop
    have hmg : Measurable (fun θ : ℝ ↦
        multivariateGaussian (WithLp.toLp 2 ![θ, θ]) (bivarNormCov σ ρ)) :=
      measurable_multivariateGaussian.comp (hm.prodMk measurable_const)
    exact (Measure.measurable_map _ (by fun_prop)).comp hmg

instance instIsMarkovKernelBivarNormKernel (σ ρ : ℝ) : IsMarkovKernel (bivarNormKernel σ ρ) := by
  refine ⟨fun θ ↦ ?_⟩
  have _ : AEMeasurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))
      (multivariateGaussian (WithLp.toLp 2 ![θ, θ]) (bivarNormCov σ ρ)) :=
    (by fun_prop : Measurable _).aemeasurable
  change IsProbabilityMeasure ((multivariateGaussian _ _).map _)
  infer_instance

/-- Prior distribution `N(μ, τ²)` of Example 3. -/
noncomputable def ex3PriorMeasure (μ τ : ℝ) : Measure ℝ :=
  gaussianReal μ ⟨τ ^ 2, sq_nonneg τ⟩

instance instIsProbabilityMeasureEx3PriorMeasure (μ τ : ℝ) :
    IsProbabilityMeasure (ex3PriorMeasure μ τ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ ⟨τ ^ 2, sq_nonneg τ⟩

/-- Joint observation measure `((R^n ×ₖ R) ∘ₘ Q)` on `(Fin n → ℝ × ℝ) × (ℝ × ℝ)` in Example 3. -/
noncomputable def ex3ObsJointMeasure (n : ℕ) (μ τ σ ρ : ℝ) :
    Measure ((Fin n → ℝ × ℝ) × (ℝ × ℝ)) :=
  (Kernel.finSample (bivarNormKernel σ ρ) n ×ₖ bivarNormKernel σ ρ) ∘ₘ ex3PriorMeasure μ τ

instance instIsProbabilityMeasureEx3ObsJointMeasure (n : ℕ) (μ τ σ ρ : ℝ) :
    IsProbabilityMeasure (ex3ObsJointMeasure n μ τ σ ρ) := by
  refine ⟨?_⟩
  rw [ex3ObsJointMeasure, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  have huniv : ∀ θ : ℝ,
      (Kernel.finSample (bivarNormKernel σ ρ) n ×ₖ bivarNormKernel σ ρ) θ Set.univ = 1 := by
    intro θ
    rw [Kernel.prod_apply, ← Set.univ_prod_univ, Measure.prod_prod, Kernel.finSample_apply,
      Measure.pi_univ, Finset.prod_eq_one (fun _ _ ↦ measure_univ), measure_univ, mul_one]
  simp_rw [huniv]
  simp

/-- Measurable linear equivalence identifying `(Fin n → ℝ × ℝ) × (ℝ × ℝ)` with
`EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Unit))` so that `X₂` sits in the left `Unit` block
and `(X'_{(n)}, X₁)` sits in the right `(Fin n × Bool) ⊕ Unit` block. -/
noncomputable def ex3ObsEquiv (n : ℕ) :
    (Fin n → ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) where
  toFun p := WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl () => p.2.2
    | Sum.inr (Sum.inl (i, false)) => (p.1 i).1
    | Sum.inr (Sum.inl (i, true)) => (p.1 i).2
    | Sum.inr (Sum.inr ()) => p.2.1
  invFun v :=
    (fun i : Fin n ↦ (v (Sum.inr (Sum.inl (i, false))), v (Sum.inr (Sum.inl (i, true)))),
     (v (Sum.inr (Sum.inr ())), v (Sum.inl ())))
  left_inv p := by ext i <;> rfl
  right_inv v := by
    ext k
    rcases k with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
    · rfl
    · cases b <;> rfl
    · rfl
  measurable_toFun := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k ↦ ?_)
    rcases k with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
    · fun_prop
    · cases b <;> fun_prop
    · fun_prop
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) ?_ <;> fun_prop

/-- Measurable equivalence embedding observed conditioning data `(x', x₁)` into
`EuclideanSpace ℝ ((Fin n × Bool) ⊕ Unit)`. -/
noncomputable def ex3CondObsEquiv (n : ℕ) :
    (Fin n → ℝ × ℝ) × ℝ ≃ᵐ EuclideanSpace ℝ ((Fin n × Bool) ⊕ Unit) where
  toFun q := WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl (i, false) => (q.1 i).1
    | Sum.inl (i, true) => (q.1 i).2
    | Sum.inr () => q.2
  invFun y :=
    (fun i : Fin n ↦ (y (Sum.inl (i, false)), y (Sum.inl (i, true))), y (Sum.inr ()))
  left_inv q := by ext i <;> rfl
  right_inv y := by
    ext k
    rcases k with ⟨i, b⟩ | ⟨⟩
    · cases b <;> rfl
    · rfl
  measurable_toFun := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k ↦ ?_)
    rcases k with ⟨i, b⟩ | ⟨⟩
    · cases b <;> fun_prop
    · fun_prop
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) ?_ <;> fun_prop

/-- Unconditional mean vector `(μ, ..., μ)` on `Unit ⊕ ((Fin n × Bool) ⊕ Unit)`. -/
noncomputable def ex3JointMean (n : ℕ) (μ : ℝ) :
    EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) :=
  WithLp.toLp 2 fun _ ↦ μ

/-- Loading matrix `L` mapping latent independent standard Gaussians on
`Unit ⊕ ((Fin n × Bool) ⊕ Bool)` to `(X₂, (X'_{(n)}, X₁))`. -/
noncomputable def ex3LoadMat (n : ℕ) (τ σ ρ : ℝ) :
    Matrix (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ℝ :=
  fun row col ↦
    match col with
    | Sum.inl () => τ
    | Sum.inr (Sum.inl (j, false)) =>
        match row with
        | Sum.inr (Sum.inl (i, false)) => if i = j then σ else 0
        | Sum.inr (Sum.inl (i, true)) => if i = j then σ * ρ else 0
        | _ => 0
    | Sum.inr (Sum.inl (j, true)) =>
        match row with
        | Sum.inr (Sum.inl (i, true)) => if i = j then σ * Real.sqrt (1 - ρ ^ 2) else 0
        | _ => 0
    | Sum.inr (Sum.inr false) =>
        match row with
        | Sum.inr (Sum.inr ()) => σ
        | Sum.inl () => σ * ρ
        | _ => 0
    | Sum.inr (Sum.inr true) =>
        match row with
        | Sum.inl () => σ * Real.sqrt (1 - ρ ^ 2)
        | _ => 0

/-- Unconditional covariance matrix `S = L * Lᵀ` of `(X₂, (X'_{(n)}, X₁))`. -/
noncomputable def ex3JointCov (n : ℕ) (τ σ ρ : ℝ) :
    Matrix (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) ℝ :=
  ex3LoadMat n τ σ ρ * (ex3LoadMat n τ σ ρ).transpose

private lemma ex3LoadMat_transpose_ker_trivial {n : ℕ} {τ σ ρ : ℝ}
    (hτ : τ ≠ 0) (hσ : σ ≠ 0) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (v : Unit ⊕ ((Fin n × Bool) ⊕ Unit) → ℝ)
    (hv : (ex3LoadMat n τ σ ρ).transpose.mulVec v = 0) : v = 0 := by
  have _ := hτ
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsq_ne : σ * Real.sqrt (1 - ρ ^ 2) ≠ 0 :=
    mul_ne_zero hσ (Real.sqrt_pos.2 h1m).ne'
  have h_x2 : v (Sum.inl ()) = 0 := by
    have h0 := congrFun hv (Sum.inr (Sum.inr true))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    have hsum : (∑ row : Unit ⊕ ((Fin n × Bool) ⊕ Unit),
        ex3LoadMat n τ σ ρ row (Sum.inr (Sum.inr true)) * v row) =
        σ * Real.sqrt (1 - ρ ^ 2) * v (Sum.inl ()) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, ex3LoadMat, zero_mul, add_zero,
        Finset.sum_const_zero]
    rw [hsum, mul_eq_zero] at h0
    exact h0.resolve_left hsq_ne
  have h_x1 : v (Sum.inr (Sum.inr ())) = 0 := by
    have h0 := congrFun hv (Sum.inr (Sum.inr false))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    have hsum : (∑ row : Unit ⊕ ((Fin n × Bool) ⊕ Unit),
        ex3LoadMat n τ σ ρ row (Sum.inr (Sum.inr false)) * v row) =
        σ * ρ * v (Sum.inl ()) + σ * v (Sum.inr (Sum.inr ())) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, ex3LoadMat, zero_mul, zero_add,
        Finset.sum_const_zero]
    rw [hsum, h_x2, mul_zero, zero_add, mul_eq_zero] at h0
    exact h0.resolve_left hσ
  have h_xi_true : ∀ i : Fin n, v (Sum.inr (Sum.inl (i, true))) = 0 := by
    intro i
    have h0 := congrFun hv (Sum.inr (Sum.inl (i, true)))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    have hsum : (∑ row : Unit ⊕ ((Fin n × Bool) ⊕ Unit),
        ex3LoadMat n τ σ ρ row (Sum.inr (Sum.inl (i, true))) * v row) =
        σ * Real.sqrt (1 - ρ ^ 2) * v (Sum.inr (Sum.inl (i, true))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
        ex3LoadMat, zero_mul, add_zero, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [hsum, mul_eq_zero] at h0
    exact h0.resolve_left hsq_ne
  have h_xi_false : ∀ i : Fin n, v (Sum.inr (Sum.inl (i, false))) = 0 := by
    intro i
    have h0 := congrFun hv (Sum.inr (Sum.inl (i, false)))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    have hsum : (∑ row : Unit ⊕ ((Fin n × Bool) ⊕ Unit),
        ex3LoadMat n τ σ ρ row (Sum.inr (Sum.inl (i, false))) * v row) =
        σ * v (Sum.inr (Sum.inl (i, false))) + σ * ρ * v (Sum.inr (Sum.inl (i, true))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
        ex3LoadMat, zero_mul, add_zero, zero_add, ite_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hsum, h_xi_true i, mul_zero, add_zero, mul_eq_zero] at h0
    exact h0.resolve_left hσ
  ext r
  rcases r with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
  · exact h_x2
  · cases b
    · exact h_xi_false i
    · exact h_xi_true i
  · exact h_x1

private lemma posSemidef_ex3JointCov (n : ℕ) (τ σ ρ : ℝ) :
    (ex3JointCov n τ σ ρ).PosSemidef := by
  simpa [ex3JointCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (n := Unit ⊕ ((Fin n × Bool) ⊕ Bool))
      (R := ℝ)).mul_mul_conjTranspose_same (ex3LoadMat n τ σ ρ)

private lemma posDef_ex3JointCov {n : ℕ} {τ σ ρ : ℝ}
    (hτ : τ ≠ 0) (hσ : σ ≠ 0) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    (ex3JointCov n τ σ ρ).PosDef := by
  have hpsd := posSemidef_ex3JointCov n τ σ ρ
  refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ex3JointCov n τ σ ρ i j * xj) =
      star (⇑x) ⬝ᵥ (ex3JointCov n τ σ ρ).mulVec (⇑x) := by
    have hinner : ∀ (i) (xi : ℝ),
        (x.sum fun j xj ↦ star xi * ex3JointCov n τ σ ρ i j * xj) =
          ∑ j, star xi * ex3JointCov n τ σ ρ i j * x j :=
      fun _ _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    let g : (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) → ℝ → ℝ :=
      fun i xi ↦ ∑ j, star xi * ex3JointCov n τ σ ρ i j * x j
    have houter : x.sum g = ∑ i, g i (x i) := by
      rw [Finsupp.sum_fintype]
      intro i
      dsimp only [g]
      rw [star_zero]
      simp only [zero_mul, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [houter]
    dsimp only [g]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact mul_assoc _ _ _
  rw [hsum_eq]
  have hnorm : star (⇑x) ⬝ᵥ (ex3JointCov n τ σ ρ).mulVec (⇑x) =
      ∑ c, ((ex3LoadMat n τ σ ρ).transpose.mulVec (⇑x) c) ^ 2 := by
    calc
      star (⇑x) ⬝ᵥ (ex3JointCov n τ σ ρ).mulVec (⇑x)
          = ((ex3LoadMat n τ σ ρ).transpose.mulVec (⇑x)) ⬝ᵥ
              ((ex3LoadMat n τ σ ρ).transpose.mulVec (⇑x)) := by
        rw [ex3JointCov, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, star_trivial]
      _ = ∑ c, ((ex3LoadMat n τ σ ρ).transpose.mulVec (⇑x) c) ^ 2 := by
        simp [dotProduct, sq]
  have hnonneg : 0 ≤ star (⇑x) ⬝ᵥ (ex3JointCov n τ σ ρ).mulVec (⇑x) := by
    rw [hnorm]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hdot ↦ hx ?_)
  rw [hnorm] at hdot
  have hker : (ex3LoadMat n τ σ ρ).transpose.mulVec (⇑x) = 0 := by
    ext col
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hdot
      col (Finset.mem_univ col))
  have hfun0 : (⇑x : Unit ⊕ ((Fin n × Bool) ⊕ Unit) → ℝ) = 0 :=
    ex3LoadMat_transpose_ker_trivial hτ hσ hρ1 hρ2 (⇑x) hker
  exact Finsupp.ext fun i ↦ congrFun hfun0 i

private lemma ex3JointCov_entry {n : ℕ} {τ σ ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    (r₁ r₂ : Unit ⊕ ((Fin n × Bool) ⊕ Unit)) :
    ex3JointCov n τ σ ρ r₁ r₂ =
      match r₁, r₂ with
      | Sum.inl (), Sum.inl () => τ ^ 2 + σ ^ 2
      | Sum.inl (), Sum.inr (Sum.inr ()) => τ ^ 2 + ρ * σ ^ 2
      | Sum.inr (Sum.inr ()), Sum.inl () => τ ^ 2 + ρ * σ ^ 2
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => τ ^ 2 + σ ^ 2
      | Sum.inr (Sum.inl (i, b₁)), Sum.inr (Sum.inl (j, b₂)) =>
          if i = j then (if b₁ = b₂ then τ ^ 2 + σ ^ 2 else τ ^ 2 + ρ * σ ^ 2) else τ ^ 2
      | _, _ => τ ^ 2 := by
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1m
  simp only [ex3JointCov, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases r₁ with ⟨⟩ | (⟨i, b₁⟩ | ⟨⟩) <;> rcases r₂ with ⟨⟩ | (⟨j, b₂⟩ | ⟨⟩)
  · dsimp only [ex3LoadMat]
    simp only [mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    calc
      τ * τ + (σ * Real.sqrt (1 - ρ ^ 2) * (σ * Real.sqrt (1 - ρ ^ 2)) + σ * ρ * (σ * ρ))
          = τ ^ 2 + σ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 + σ ^ 2 * ρ ^ 2 := by ring
      _ = τ ^ 2 + σ ^ 2 := by rw [hsq]; ring
  · simp [ex3LoadMat]; ring
  · simp [ex3LoadMat]; ring
  · simp [ex3LoadMat]; ring
  · by_cases hij : i = j
    · subst hij
      cases b₁ <;> cases b₂ <;> dsimp only [ex3LoadMat]
      · simp only [ite_true, mul_zero, zero_mul, add_zero, ite_mul, mul_ite,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero]
        ring
      · simp only [Bool.false_eq_true, ite_false, ite_true, mul_zero, zero_mul, add_zero,
          zero_add, ite_mul, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        ring
      · simp only [Bool.true_eq_false, ite_false, ite_true, mul_zero, zero_mul, add_zero,
          ite_mul, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          Finset.sum_const_zero]
        ring
      · simp only [ite_true, mul_zero, zero_mul, add_zero, ite_mul, mul_ite,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        calc
          τ * τ + (σ * Real.sqrt (1 - ρ ^ 2) * (σ * Real.sqrt (1 - ρ ^ 2)) + σ * ρ * (σ * ρ))
              = τ ^ 2 + σ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 + σ ^ 2 * ρ ^ 2 := by ring
          _ = τ ^ 2 + σ ^ 2 := by rw [hsq]; ring
    · cases b₁ <;> cases b₂ <;> simp [ex3LoadMat, Finset.sum_add_distrib, hij] <;> ring
  · simp [ex3LoadMat]; ring
  · simp [ex3LoadMat]; ring
  · simp [ex3LoadMat]; ring
  · simp [ex3LoadMat]; ring

private lemma ex3_gaussianCondMean_eq {n : ℕ} {τ σ ρ μ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    ((ex3JointMean n μ).gaussianCondMean (ex3JointCov n τ σ ρ)
      (ex3CondObsEquiv n (x', x₁))) () =
      repairedEx3RegCurve ρ σ τ μ x' x₁ := by
  have hS : (ex3JointCov n τ σ ρ).PosDef :=
    posDef_ex3JointCov hτ.ne' hσ.ne' hρ1 hρ2
  have hS₂₂ : ((ex3JointCov n τ σ ρ).submatrix Sum.inr Sum.inr).PosDef :=
    hS.submatrix Sum.inr_injective
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂]
  let S₁₂ := (ex3JointCov n τ σ ρ).submatrix (Sum.inl : Unit → _) Sum.inr
  let S₂₂ := (ex3JointCov n τ σ ρ).submatrix (Sum.inr : (Fin n × Bool) ⊕ Unit → _) Sum.inr
  let r1 : ℝ := repairedEx3Rho1 n ρ σ τ
  let α : ℝ := (1 - r1) / (2 * (n : ℝ) + (1 + ρ) * σ ^ 2 / τ ^ 2)
  let w : Matrix Unit ((Fin n × Bool) ⊕ Unit) ℝ := fun _ col ↦
    match col with
    | Sum.inl _ => α
    | Sum.inr () => r1
  have h1p_pos : 0 < 1 + ρ := by linarith
  have hdenom_pos : 0 < 2 * (n : ℝ) * τ ^ 2 + (1 + ρ) * σ ^ 2 := by positivity
  have hvn2_eq : repairedEx3PostVar n ρ σ τ =
      (1 + ρ) * σ ^ 2 * τ ^ 2 / (2 * (n : ℝ) * τ ^ 2 + (1 + ρ) * σ ^ 2) := by
    unfold repairedEx3PostVar
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hτ_ne : τ ≠ 0 := hτ.ne'
    have h1p_ne : 1 + ρ ≠ 0 := h1p_pos.ne'
    field_simp
  have hσ_vn_pos : 0 < σ ^ 2 + repairedEx3PostVar n ρ σ τ := by
    rw [hvn2_eq]; positivity
  have h1_sub_r1 : 1 - r1 = (1 - ρ) * σ ^ 2 / (σ ^ 2 + repairedEx3PostVar n ρ σ τ) := by
    dsimp only [r1, repairedEx3Rho1]
    field_simp [hσ_vn_pos.ne']
    ring
  have hα_rel1 : (2 * (n : ℝ) * τ ^ 2 + (1 + ρ) * σ ^ 2) * α + τ ^ 2 * r1 = τ ^ 2 := by
    dsimp only [α]
    have hden2 : 0 < 2 * (n : ℝ) + (1 + ρ) * σ ^ 2 / τ ^ 2 := by positivity
    rw [h1_sub_r1]
    dsimp only [r1, repairedEx3Rho1]
    rw [hvn2_eq]
    field_simp [hden2.ne', hτ.ne', hσ.ne', h1p_pos.ne']
    ring
  have hα_rel2 : 2 * (n : ℝ) * τ ^ 2 * α + (τ ^ 2 + σ ^ 2) * r1 = τ ^ 2 + ρ * σ ^ 2 := by
    dsimp only [α]
    have hden2 : 0 < 2 * (n : ℝ) + (1 + ρ) * σ ^ 2 / τ ^ 2 := by positivity
    rw [h1_sub_r1]
    dsimp only [r1, repairedEx3Rho1]
    rw [hvn2_eq]
    field_simp [hden2.ne', hτ.ne', hσ.ne', h1p_pos.ne']
    ring
  have hwS : w * S₂₂ = S₁₂ := by
    ext ⟨⟩ col
    simp only [Matrix.mul_apply, S₂₂, S₁₂, Matrix.submatrix_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
    rcases col with ⟨j, b⟩ | ⟨⟩
    · have hsum_i : (∑ i : Fin n,
          (w () (Sum.inl (i, true)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, true)))
            (Sum.inr (Sum.inl (j, b))) +
           w () (Sum.inl (i, false)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, false)))
            (Sum.inr (Sum.inl (j, b))))) =
          (2 * (n : ℝ) * τ ^ 2 + (1 + ρ) * σ ^ 2) * α := by
        have hterm : ∀ i : Fin n,
            w () (Sum.inl (i, true)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, true)))
              (Sum.inr (Sum.inl (j, b))) +
            w () (Sum.inl (i, false)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, false)))
              (Sum.inr (Sum.inl (j, b))) =
            α * (2 * τ ^ 2 + if i = j then (1 + ρ) * σ ^ 2 else 0) := by
          intro i
          simp only [w, ex3JointCov_entry hρ1.le hρ2.le]
          by_cases hij : i = j
          · subst hij; cases b <;> simp <;> ring
          · simp [hij]; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [hsum_i]
      simp only [w, ex3JointCov_entry hρ1.le hρ2.le]
      linarith [hα_rel1]
    · have hsum_i : (∑ i : Fin n,
          (w () (Sum.inl (i, true)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, true)))
            (Sum.inr (Sum.inr ())) +
           w () (Sum.inl (i, false)) * ex3JointCov n τ σ ρ (Sum.inr (Sum.inl (i, false)))
            (Sum.inr (Sum.inr ())))) =
          2 * (n : ℝ) * τ ^ 2 * α := by
        simp only [w, ex3JointCov_entry hρ1.le hρ2.le, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum_i]
      simp only [w, ex3JointCov_entry hρ1.le hρ2.le]
      linarith [hα_rel2]
  have hinv_eq : S₁₂ * S₂₂⁻¹ = w := by
    have _ : Invertible S₂₂ := hS₂₂.isUnit.invertible
    rw [← hwS, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hm1 : (EuclideanSpace.sumEquivProd (ex3JointMean n μ)).1 () = μ := rfl
  have hm2 : ∀ k : (Fin n × Bool) ⊕ Unit,
      (EuclideanSpace.sumEquivProd (ex3JointMean n μ)).2 k = μ := fun _ ↦ rfl
  change ((EuclideanSpace.sumEquivProd (ex3JointMean n μ)).1 +
    (S₁₂ * S₂₂⁻¹).toEuclideanLin
      (ex3CondObsEquiv n (x', x₁) - (EuclideanSpace.sumEquivProd (ex3JointMean n μ)).2)) () = _
  rw [hinv_eq]
  change μ + (w.mulVec ((ex3CondObsEquiv n (x', x₁)).ofLp -
    (EuclideanSpace.sumEquivProd (ex3JointMean n μ)).2.ofLp)) () = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_unique, Pi.sub_apply, hm2, ex3CondObsEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, WithLp.ofLp_toLp, w]
  set s1 : ℝ := ∑ i : Fin n, ((x' i).1 + (x' i).2)
  have hsum_s1 : (∑ i : Fin n, (α * ((x' i).2 - μ) + α * ((x' i).1 - μ))) =
      α * (s1 - 2 * (n : ℝ) * μ) := by
    have hterm : ∀ i : Fin n, α * ((x' i).2 - μ) + α * ((x' i).1 - μ) =
        α * ((x' i).1 + (x' i).2) - 2 * α * μ := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s1]; ring
  rw [hsum_s1]
  unfold repairedEx3RegCurve repairedEx3PostMean
  dsimp only [r1, α, s1]
  have hden2 : 0 < 2 * (n : ℝ) + (1 + ρ) * σ ^ 2 / τ ^ 2 := by positivity
  rw [hvn2_eq]
  field_simp [hden2.ne', hτ.ne', hσ.ne', h1p_pos.ne']
  ring

private lemma bivarNormMeasure_eq_map_pi (σ ρ t : ℝ) (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    (Measure.pi fun _ : Bool ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (fun b : Bool → ℝ ↦ (t + σ * b false,
          t + σ * ρ * b false + σ * Real.sqrt (1 - ρ ^ 2) * b true)) =
      bivarNormMeasure σ ρ t := by
  let idxEquiv : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ i = 1
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hmp2 := measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ))
    idxEquiv
  have hbool : (Measure.pi fun _ : Bool ↦ (gaussianReal 0 1 : Measure ℝ)).map
      (fun b : Bool → ℝ ↦ WithLp.toLp 2 ![b false, b true]) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin 2))]
    simp only [PiLp.zero_apply]
    rw [← hmp2.map_eq, Measure.map_map (WithLp.measurable_toLp 2 (Fin 2 → ℝ))
      (MeasurableEquiv.measurable _)]
    congr 1; ext b i; fin_cases i <;>
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, idxEquiv]
  have haff2 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one (bivarNormChol σ ρ)
    (WithLp.toLp 2 ![t, t])
  rw [Matrix.mul_one, map_zero, zero_add, bivarNormChol_mul_transpose hρ1 hρ2] at haff2
  rw [bivarNormMeasure, ← haff2, ← hbool,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext b <;> simp [bivarNormChol] <;> ring

private lemma toEuclideanLin_toLp_apply {m k : Type*} [Fintype k]
    [DecidableEq k] (M : Matrix m k ℝ) (z : k → ℝ) (r : m) :
    (M.toEuclideanLin (WithLp.toLp 2 z)) r = ∑ c : k, M r c * z c := rfl

private lemma ex3NoiseLaw (n : ℕ) (τ σ ρ θ : ℝ) (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool))).map
      ((ex3ObsEquiv n).symm ∘ fun w ↦
        ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin w +
          (WithLp.toLp 2 fun _ ↦ θ)) =
      (Kernel.finSample (bivarNormKernel σ ρ) n ×ₖ bivarNormKernel σ ρ) θ := by
  have hpi : stdGaussian (EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool)) =
      (Measure.pi fun _ : (Fin n × Bool) ⊕ Bool ↦ (gaussianReal 0 1 : Measure ℝ)).map
        (WithLp.toLp 2) := by
    have h0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool))
    rw [ProbabilityTheory.multivariateGaussian_zero_one] at h0
    simp only [PiLp.zero_apply] at h0
    exact h0
  have hm_lin : Measurable (fun w : EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool) ↦
      ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin w +
        (WithLp.toLp 2 fun _ ↦ θ)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.add measurable_const
  rw [hpi, Measure.map_map ((ex3ObsEquiv n).symm.measurable.comp hm_lin)
    (WithLp.measurable_toLp _ _)]
  let φ_noise : (((Fin n × Bool) ⊕ Bool) → ℝ) → (Fin n → ℝ × ℝ) × (ℝ × ℝ) :=
    fun z ↦
      (fun i : Fin n ↦
        (θ + σ * z (Sum.inl (i, false)),
         θ + σ * ρ * z (Sum.inl (i, false)) + σ * Real.sqrt (1 - ρ ^ 2) * z (Sum.inl (i, true))),
       (θ + σ * z (Sum.inr false),
        θ + σ * ρ * z (Sum.inr false) + σ * Real.sqrt (1 - ρ ^ 2) * z (Sum.inr true)))
  have hcomp_noise : (((ex3ObsEquiv n).symm ∘
      fun w ↦ ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin w +
        (WithLp.toLp 2 fun _ ↦ θ)) ∘ WithLp.toLp 2) = φ_noise := by
    ext z i
    · change (((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin (WithLp.toLp 2 z))
        (Sum.inr (Sum.inl (i, false))) + θ = _
      rw [toEuclideanLin_toLp_apply]
      simp only [Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, ex3LoadMat, zero_mul, add_zero, zero_add, ite_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      ring
    · change (((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin (WithLp.toLp 2 z))
        (Sum.inr (Sum.inl (i, true))) + θ = _
      rw [toEuclideanLin_toLp_apply]
      simp only [Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, ex3LoadMat, zero_mul, add_zero, ite_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · change (((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin (WithLp.toLp 2 z))
        (Sum.inr (Sum.inr ())) + θ = _
      rw [toEuclideanLin_toLp_apply]
      simp only [Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, ex3LoadMat, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      ring
    · change (((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin (WithLp.toLp 2 z))
        (Sum.inl ()) + θ = _
      rw [toEuclideanLin_toLp_apply]
      simp only [Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, ex3LoadMat, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      ring
  rw [hcomp_noise]
  let splitIdx : ((Fin n → Bool → ℝ) × (Bool → ℝ)) ≃ᵐ (((Fin n × Bool) ⊕ Bool) → ℝ) :=
    { toFun := fun p k ↦ match k with | Sum.inl (i, b) => p.1 i b | Sum.inr b => p.2 b
      invFun := fun z ↦ (fun i b ↦ z (Sum.inl (i, b)), fun b ↦ z (Sum.inr b))
      left_inv := fun p ↦ by ext i b <;> rfl
      right_inv := fun z ↦ by ext k; rcases k with ⟨i, b⟩ | b <;> rfl
      measurable_toFun := measurable_pi_iff.2 fun k ↦ by
        rcases k with ⟨i, b⟩ | b
        · exact (measurable_pi_apply b).comp ((measurable_pi_apply i).comp measurable_fst)
        · exact (measurable_pi_apply b).comp measurable_snd
      measurable_invFun := Measurable.prodMk
        (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun b ↦ measurable_pi_apply _)
        (measurable_pi_iff.2 fun b ↦ measurable_pi_apply _) }
  have hsplit_law :
      ((Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Bool ↦ (gaussianReal 0 1 : Measure ℝ)).prod
        (Measure.pi fun _ : Bool ↦ (gaussianReal 0 1 : Measure ℝ))).map splitIdx =
      Measure.pi fun _ : (Fin n × Bool) ⊕ Bool ↦ (gaussianReal 0 1 : Measure ℝ) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply splitIdx.measurable (MeasurableSet.univ_pi hs)]
    have hpre : splitIdx ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun i : Fin n ↦ Set.univ.pi fun b : Bool ↦ s (Sum.inl (i, b))) ×ˢ
        (Set.univ.pi fun b : Bool ↦ s (Sum.inr b)) := by
      ext ⟨f, g⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        splitIdx, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h ↦ ⟨fun i b ↦ h (Sum.inl (i, b)), fun b ↦ h (Sum.inr b)⟩,
        fun ⟨h1, h2⟩ k ↦ by
          rcases k with ⟨i, b⟩ | b
          · exact h1 i b
          · exact h2 b⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hm_φ : Measurable φ_noise :=
    Measurable.prodMk (measurable_pi_iff.2 fun i ↦ by fun_prop) (by fun_prop)
  rw [← hsplit_law, Measure.map_map hm_φ splitIdx.measurable]
  let rowMap : (Bool → ℝ) → ℝ × ℝ := fun g ↦
    (θ + σ * g false, θ + σ * ρ * g false + σ * Real.sqrt (1 - ρ ^ 2) * g true)
  have hm_row : Measurable rowMap := by fun_prop
  have hm_rows : Measurable (fun f : Fin n → Bool → ℝ ↦ fun i : Fin n ↦ rowMap (f i)) :=
    measurable_pi_iff.2 fun i ↦ hm_row.comp (measurable_pi_apply i)
  have hcomp_split : (φ_noise ∘ splitIdx) =
      Prod.map (fun f : Fin n → Bool → ℝ ↦ fun i : Fin n ↦ rowMap (f i)) rowMap := rfl
  rw [hcomp_split, ← Measure.map_prod_map _ _ hm_rows hm_row,
    Measure.pi_map_pi (fun _ ↦ hm_row.aemeasurable), Kernel.prod_apply, Kernel.finSample_apply]
  have hrow_eq : (Measure.pi fun _ : Bool ↦ (gaussianReal 0 1 : Measure ℝ)).map rowMap =
      bivarNormKernel σ ρ θ := bivarNormMeasure_eq_map_pi σ ρ θ hρ1 hρ2
  congr 1
  congr 1
  exact funext fun _ ↦ hrow_eq

private lemma ex3ObsJointMeasure_map_equiv (n : ℕ) (μ τ σ ρ : ℝ) (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    (ex3ObsJointMeasure n μ τ σ ρ).map (ex3ObsEquiv n) =
      multivariateGaussian (ex3JointMean n μ) (ex3JointCov n τ σ ρ) := by
  have h_aff_law : (stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
      (fun z ↦ (ex3LoadMat n τ σ ρ).toEuclideanLin z + ex3JointMean n μ) =
      multivariateGaussian (ex3JointMean n μ) (ex3JointCov n τ σ ρ) := by
    have h1 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))
      Matrix.PosSemidef.one (ex3LoadMat n τ σ ρ) (ex3JointMean n μ)
    rw [ProbabilityTheory.multivariateGaussian_zero_one, Matrix.mul_one, map_zero, zero_add,
      ← ex3JointCov] at h1
    exact h1
  rw [← h_aff_law]
  let γ₁ := stdGaussian (EuclideanSpace ℝ Unit)
  let γ₂ := stdGaussian (EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool))
  have hm_sep : Measurable (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) →
        EuclideanSpace ℝ Unit × EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool)) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hind : IndepFun (fun z : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ↦
        (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool))) 1) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0
      Matrix.PosSemidef.one).2 rfl
  have h1_marg :
      (stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = γ₁ := by
    have h1 := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool))) Matrix.PosSemidef.one
      (Sum.inl : Unit → _)
    have hsub1 : (1 : Matrix (Unit ⊕ ((Fin n × Bool) ⊕ Bool))
        (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ℝ).submatrix Sum.inl Sum.inl = 1 := by
      ext i j; simp [Matrix.submatrix_apply]
    have hzero1 : (WithLp.toLp 2 fun k : Unit ↦
        WithLp.ofLp (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool))) (Sum.inl k)) = 0 := by
      ext ⟨⟩; rfl
    rw [hsub1, hzero1, ProbabilityTheory.multivariateGaussian_zero_one,
      ProbabilityTheory.multivariateGaussian_zero_one] at h1
    exact h1
  have h2_marg :
      (stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) = γ₂ := by
    have h2 := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool))) Matrix.PosSemidef.one
      (Sum.inr : (Fin n × Bool) ⊕ Bool → _)
    have hsub2 : (1 : Matrix (Unit ⊕ ((Fin n × Bool) ⊕ Bool))
        (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ℝ).submatrix Sum.inr Sum.inr = 1 := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
    have hzero2 : (WithLp.toLp 2 fun k : (Fin n × Bool) ⊕ Bool ↦
        WithLp.ofLp (0 : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool))) (Sum.inr k)) = 0 := by
      ext k; rfl
    rw [hsub2, hzero2, ProbabilityTheory.multivariateGaussian_zero_one,
      ProbabilityTheory.multivariateGaussian_zero_one] at h2
    exact h2
  have hγ_split : (stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
      EuclideanSpace.sumEquivProd = γ₁.prod γ₂ := by
    have hm_fst : Measurable (fun z : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ↦
        (EuclideanSpace.sumEquivProd z).1) := measurable_fst.comp hm_sep
    have hm_snd : Measurable (fun z : EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)) ↦
        (EuclideanSpace.sumEquivProd z).2) := measurable_snd.comp hm_sep
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hm_sep (hs.prod ht),
      ← h1_marg, ← h2_marg, Measure.map_apply hm_fst hs, Measure.map_apply hm_snd ht,
      ← ProbabilityTheory.multivariateGaussian_zero_one]
    exact hind.measure_inter_preimage_eq_mul s t hs ht
  let θ_of : EuclideanSpace ℝ Unit → ℝ := fun u ↦ μ + τ * u ()
  have hm_θ : Measurable θ_of :=
    measurable_const.add (measurable_const.mul
      (PiLp.continuous_apply 2 (fun _ : Unit ↦ ℝ) ()).measurable)
  have hθ_law : γ₁.map θ_of = ex3PriorMeasure μ τ := by
    change (stdGaussian (EuclideanSpace ℝ Unit)).map θ_of = ex3PriorMeasure μ τ
    rw [← ProbabilityTheory.multivariateGaussian_zero_one,
      EuclideanSpace.multivariateGaussian_eq_map_single]
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one]
    have hm_single : Measurable (EuclideanSpace.single (default : Unit) :
        ℝ → EuclideanSpace ℝ Unit) :=
      (WithLp.measurable_toLp 2 (Unit → ℝ)).comp
        (measurable_pi_iff.2 fun ⟨⟩ ↦ by simpa [Pi.single_apply] using measurable_id')
    rw [Measure.map_map hm_θ hm_single]
    have hcomp : (θ_of ∘ EuclideanSpace.single ()) = fun t : ℝ ↦ μ + τ * t := by
      ext t; simp [θ_of]
    rw [hcomp, ex3PriorMeasure]
    have hg := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μ τ
    convert hg using 2
    simp
    rfl
  have hγ_param : ((stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
      EuclideanSpace.sumEquivProd).map (Prod.map θ_of id) =
      (ex3PriorMeasure μ τ).prod γ₂ := by
    rw [hγ_split, ← Measure.map_prod_map _ _ hm_θ measurable_id, hθ_law, Measure.map_id]
  let combine : ℝ × EuclideanSpace ℝ ((Fin n × Bool) ⊕ Bool) →
      EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Unit)) :=
    fun p ↦ ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin p.2 +
      (WithLp.toLp 2 fun _ ↦ p.1)
  have hm_shift : Measurable (fun θ : ℝ ↦
      (WithLp.toLp 2 fun _ : Unit ⊕ ((Fin n × Bool) ⊕ Unit) ↦ θ)) :=
    (WithLp.measurable_toLp 2 (Unit ⊕ ((Fin n × Bool) ⊕ Unit) → ℝ)).comp
      (measurable_pi_iff.2 fun _ ↦ measurable_id)
  have hm_combine : Measurable combine :=
    ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_snd).add
      (hm_shift.comp measurable_fst)
  have h_aff_decomp : (fun z ↦ (ex3LoadMat n τ σ ρ).toEuclideanLin z + ex3JointMean n μ) =
      combine ∘ Prod.map θ_of id ∘ EuclideanSpace.sumEquivProd := by
    ext z r
    change ((ex3LoadMat n τ σ ρ).toEuclideanLin (WithLp.toLp 2 z.ofLp)) r + μ =
      (((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin
        (WithLp.toLp 2 (z.ofLp ∘ Sum.inr))) r + (μ + τ * z (Sum.inl ()))
    rw [toEuclideanLin_toLp_apply, toEuclideanLin_toLp_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rcases r with ⟨⟩ | (⟨i, b⟩ | ⟨⟩)
    · simp only [ex3LoadMat, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      ring
    · cases b
      · simp only [ex3LoadMat, zero_mul, add_zero, zero_add, ite_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        ring
      · simp only [ex3LoadMat, zero_mul, add_zero, ite_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
    · simp only [ex3LoadMat, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      ring
  have hmain : ex3ObsJointMeasure n μ τ σ ρ =
      ((stdGaussian (EuclideanSpace ℝ (Unit ⊕ ((Fin n × Bool) ⊕ Bool)))).map
        (fun z ↦ (ex3LoadMat n τ σ ρ).toEuclideanLin z + ex3JointMean n μ)).map
        (ex3ObsEquiv n).symm := by
    rw [h_aff_decomp,
      ← Measure.map_map hm_combine ((hm_θ.prodMap measurable_id).comp hm_sep),
      ← Measure.map_map (hm_θ.prodMap measurable_id) hm_sep, hγ_param,
      Measure.map_map (ex3ObsEquiv n).symm.measurable hm_combine]
    ext B hB
    rw [Measure.map_apply ((ex3ObsEquiv n).symm.measurable.comp hm_combine) hB,
      Measure.prod_apply (hB.preimage ((ex3ObsEquiv n).symm.measurable.comp hm_combine)),
      ex3ObsJointMeasure, Measure.bind_apply hB (Kernel.aemeasurable _)]
    refine lintegral_congr fun θ ↦ ?_
    have hm_sec : Measurable ((ex3ObsEquiv n).symm ∘ fun w ↦
        ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin w +
          (WithLp.toLp 2 fun _ ↦ θ)) :=
      (ex3ObsEquiv n).symm.measurable.comp
        ((LinearMap.continuous_of_finiteDimensional _).measurable.add measurable_const)
    have hsec : Prod.mk θ ⁻¹' (((ex3ObsEquiv n).symm ∘ combine) ⁻¹' B) =
        ((ex3ObsEquiv n).symm ∘ fun w ↦
          ((ex3LoadMat n τ σ ρ).submatrix id Sum.inr).toEuclideanLin w +
            (WithLp.toLp 2 fun _ ↦ θ)) ⁻¹' B := rfl
    rw [hsec, ← Measure.map_apply hm_sec hB]
    exact congrArg (fun ν : Measure _ ↦ ν B) (ex3NoiseLaw n τ σ ρ θ hρ1 hρ2).symm
  rw [hmain, Measure.map_map (ex3ObsEquiv n).measurable (ex3ObsEquiv n).symm.measurable]
  have hcomp_id : (ex3ObsEquiv n ∘ (ex3ObsEquiv n).symm) = id :=
    funext fun v ↦ (ex3ObsEquiv n).right_inv v
  rw [hcomp_id, Measure.map_id]

/-- Sharp general-$n$ conjugate Gaussian posterior predictive regression theorem for Example 3:
for all `n : ℕ`, `μ : ℝ`, `σ > 0`, `τ > 0`, and `-1 < ρ < 1`, the regular conditional expectation
of `X₂` given `(X'_{(n)}, X₁)` under `ex3ObsJointMeasure n μ τ σ ρ` equals
`repairedEx3RegCurve ρ σ τ μ x' x₁` almost surely. -/
theorem repairedEx3Est_ae_eq_condExp (n : ℕ) {μ τ σ ρ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    ∀ᵐ q ∂((ex3ObsJointMeasure n μ τ σ ρ).map fun p ↦ (p.1, p.2.1)),
      ∫ x₂ : ℝ, x₂ ∂(condDistrib (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2)
        (fun p ↦ (p.1, p.2.1)) (ex3ObsJointMeasure n μ τ σ ρ) q) =
        repairedEx3RegCurve ρ σ τ μ q.1 q.2 := by
  let μ_obs := ex3ObsJointMeasure n μ τ σ ρ
  let m := ex3JointMean n μ
  let S := ex3JointCov n τ σ ρ
  have hS : S.PosDef := posDef_ex3JointCov hτ.ne' hσ.ne' hρ1 hρ2
  have hX : HasLaw (ex3ObsEquiv n) (multivariateGaussian m S) μ_obs :=
    ⟨(ex3ObsEquiv n).measurable.aemeasurable,
      ex3ObsJointMeasure_map_equiv n μ τ σ ρ hρ1.le hρ2.le⟩
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian
    (ex3ObsEquiv n) m hX hS.posSemidef
  let π_obs : (Fin n → ℝ × ℝ) × (ℝ × ℝ) → (Fin n → ℝ × ℝ) × ℝ := fun p ↦ (p.1, p.2.1)
  have hm_π : Measurable π_obs := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm_y : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  let eval0 : EuclideanSpace ℝ Unit → ℝ := fun v ↦ v ()
  have hm_eval0 : Measurable eval0 :=
    (PiLp.continuous_apply 2 (fun _ : Unit ↦ ℝ) ()).measurable
  have h_block2 : (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦
      (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).2) = ex3CondObsEquiv n ∘ π_obs := by
    ext p (⟨i, b⟩ | ⟨⟩)
    · cases b <;> rfl
    · rfl
  have h_block1 : (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦
      (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).1) =
      EuclideanSpace.single () ∘ fun p ↦ p.2.2 := by
    ext p ⟨⟩; rfl
  have hmap_eq : μ_obs.map (fun p ↦ (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).2) =
      (μ_obs.map π_obs).map (ex3CondObsEquiv n) := by
    rw [h_block2, ← Measure.map_map (ex3CondObsEquiv n).measurable hm_π]
  rw [hmap_eq] at hcd
  have hcd_obs : ∀ᵐ q ∂(μ_obs.map π_obs),
      condDistrib (fun p ↦ (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).1)
        (fun p ↦ (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).2) μ_obs
        (ex3CondObsEquiv n q) =
      m.gaussianCondKernel S (ex3CondObsEquiv n q) :=
    ae_of_ae_map (ex3CondObsEquiv n).measurable.aemeasurable hcd
  have hcd_comp :
      condDistrib (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) π_obs μ_obs =ᵐ[μ_obs.map π_obs]
      ((condDistrib (fun p ↦ (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).1)
        (fun p ↦ (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).2) μ_obs).comap
        (ex3CondObsEquiv n) (ex3CondObsEquiv n).measurable).map eval0 := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hm_π.aemeasurable hm_y.aemeasurable ?_
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    rw [Measure.map_apply (hm_π.prodMk hm_y) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hm_sum := EuclideanSpace.sumEquivProd.continuous.measurable.comp
      (ex3ObsEquiv n).measurable
    have hdis := compProd_map_condDistrib hm_sum.snd.aemeasurable hm_sum.fst.aemeasurable
      (μ := μ_obs)
    let A' : Set (EuclideanSpace ℝ ((Fin n × Bool) ⊕ Unit)) := (ex3CondObsEquiv n).symm ⁻¹' A
    let B' : Set (EuclideanSpace ℝ Unit) := eval0 ⁻¹' B
    have hA' : MeasurableSet A' := hA.preimage (ex3CondObsEquiv n).symm.measurable
    have hB' : MeasurableSet B' := hB.preimage hm_eval0
    have heval := congrArg (fun ν ↦ ν (A' ×ˢ B')) hdis
    dsimp only [Function.comp_apply] at heval
    have hpreA : (ex3CondObsEquiv n) ⁻¹' A' = A := by ext q; simp [A']
    have hm_pair : Measurable (fun a : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦
        ((EuclideanSpace.sumEquivProd (ex3ObsEquiv n a)).2,
          (EuclideanSpace.sumEquivProd (ex3ObsEquiv n a)).1)) :=
      hm_sum.snd.prodMk hm_sum.fst
    rw [Measure.compProd_apply_prod hA' hB', hmap_eq,
      setLIntegral_map hA' (Kernel.measurable_coe _ hB') (ex3CondObsEquiv n).measurable,
      hpreA, Measure.map_apply hm_pair (hA'.prod hB')] at heval
    have hpre1 : (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) ↦ (π_obs p, p.2.2)) ⁻¹' (A ×ˢ B) =
        (fun p ↦ ((EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).2,
          (EuclideanSpace.sumEquivProd (ex3ObsEquiv n p)).1)) ⁻¹' (A' ×ˢ B') := rfl
    rw [hpre1, ← heval]
    refine setLIntegral_congr_fun hA fun q _ ↦ ?_
    rw [Kernel.map_apply' _ hm_eval0 _ hB, Kernel.comap_apply]
  filter_upwards [hcd_obs, hcd_comp] with q hq1 hq2
  rw [hq2, Kernel.map_apply _ hm_eval0, Kernel.comap_apply, hq1,
    EuclideanSpace.gaussianCondKernel_apply]
  change ∫ x₂ : ℝ, id x₂ ∂((multivariateGaussian (m.gaussianCondMean S (ex3CondObsEquiv n q))
    S.gaussianCondCov).map eval0) = repairedEx3RegCurve ρ σ τ μ q.1 q.2
  rw [integral_map hm_eval0.aemeasurable aestronglyMeasurable_id]
  simpa [eval0] using (TauCeti.Probability.integral_eval_multivariateGaussian
    (m.gaussianCondMean S (ex3CondObsEquiv n q)) S.gaussianCondCov ()).trans
    (ex3_gaussianCondMean_eq hτ hσ hρ1 hρ2 q.1 q.2)

/-- Counterexample showing that at `n = 0, μ = 0, σ = 1, τ = 1, ρ = 1 / 2`, the source formula
`paperEx3Rho1` evaluates to `-13 / 22` whereas the exact posterior predictive slope
`repairedEx3Rho1` is `3 / 4`, and at `x₁ = 1` the source regression curve gives `-13 / 22` while
the exact posterior predictive regression curve is `3 / 4`. -/
theorem discrepancy5_counterexample :
    paperEx3Rho1 0 (1 / 2) 1 1 = -13 / 22 ∧
    repairedEx3Rho1 0 (1 / 2) 1 1 = 3 / 4 ∧
    paperEx3Rho1 0 (1 / 2) 1 1 ≠ repairedEx3Rho1 0 (1 / 2) 1 1 ∧
    paperEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 = -13 / 22 ∧
    repairedEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 = 3 / 4 ∧
    paperEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 ≠
      repairedEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 := by
  have hr_paper : paperEx3Rho1 0 (1 / 2) 1 1 = -13 / 22 := by
    simp only [paperEx3Rho1, paperEx3An]; norm_num
  have hr_rep : repairedEx3Rho1 0 (1 / 2) 1 1 = 3 / 4 := by
    simp only [repairedEx3Rho1, repairedEx3PostVar]; norm_num
  have hm_paper : paperEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 = -13 / 22 := by
    simp only [paperEx3RegCurve, paperEx3Mean1, hr_paper, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  have hm_rep : repairedEx3RegCurve (1 / 2) 1 1 0 Fin.elim0 1 = 3 / 4 := by
    simp only [repairedEx3RegCurve, repairedEx3PostMean, hr_rep, Finset.univ_eq_empty,
      Finset.sum_empty]
    norm_num
  refine ⟨hr_paper, hr_rep, by rw [hr_paper, hr_rep]; norm_num,
    hm_paper, hm_rep, by rw [hm_paper, hm_rep]; norm_num⟩

/-- The bivariate normal sampling kernel `bivarNormKernel σ ρ` is injective on `ℝ`. -/
theorem bivarNormKernel_injective (σ ρ : ℝ) : Function.Injective (bivarNormKernel σ ρ) := by
  intro θ₁ θ₂ h
  have h1 := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ∫ x : ℝ × ℝ, x.1 ∂ν) h
  have heval : ∀ θ : ℝ, ∫ x : ℝ × ℝ, x.1 ∂(bivarNormKernel σ ρ θ) = θ := fun θ ↦ by
    change ∫ x : ℝ × ℝ, x.1 ∂((multivariateGaussian (WithLp.toLp 2 ![θ, θ])
      (bivarNormCov σ ρ)).map (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))) = θ
    rw [integral_map (by fun_prop : Measurable _).aemeasurable
      measurable_fst.aestronglyMeasurable]
    exact TauCeti.Probability.integral_eval_multivariateGaussian
      (WithLp.toLp 2 ![θ, θ]) (bivarNormCov σ ρ) 0
  rw [heval θ₁, heval θ₂] at h1
  exact h1

/-- Strong consistency of the Bayes regression estimator for Example 3 via Theorem 1
(`bayesRegEstFin_strong_consistency`). -/
theorem ex3BivarNorm_strong_consistency {μ τ σ ρ : ℝ}
    (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    (∀ᵐ θ ∂(ex3PriorMeasure μ τ),
      ∀ᵐ x₁ ∂((bivarNormKernel σ ρ θ).map Prod.fst),
        ∀ᵐ x' ∂(Kernel.iidSample (bivarNormKernel σ ρ) θ),
          Tendsto (fun n ↦ bayesRegEstFin (ex3PriorMeasure μ τ) (bivarNormKernel σ ρ) n
              (fun i : Fin n ↦ x' i) x₁)
            atTop (𝓝 (regCurve (bivarNormKernel σ ρ) θ x₁))) ∧
    (∀ᵐ z ∂(regExpInf (ex3PriorMeasure μ τ) (bivarNormKernel σ ρ)),
      Tendsto (fun n ↦ bayesRegEstFin (ex3PriorMeasure μ τ) (bivarNormKernel σ ρ) n
          (fun i : Fin n ↦ z.1.1 i) z.1.2.1)
        atTop (𝓝 (jointParamRegCurve (ex3PriorMeasure μ τ) (bivarNormKernel σ ρ)
          z.2 z.1.2.1))) := by
  have hm_proj : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
      ((Fin.elim0 : Fin 0 → ℝ × ℝ), p.2)) :=
    measurable_const.prodMk measurable_snd
  have hmap_joint : (ex3PriorMeasure μ τ ⊗ₘ bivarNormKernel σ ρ).map
      (fun p : ℝ × (ℝ × ℝ) ↦ ((Fin.elim0 : Fin 0 → ℝ × ℝ), p.2)) =
      ex3ObsJointMeasure 0 μ τ σ ρ := by
    ext B hB
    rw [Measure.map_apply hm_proj hB, Measure.compProd_apply (hB.preimage hm_proj),
      ex3ObsJointMeasure, Measure.bind_apply hB (Kernel.aemeasurable _)]
    refine lintegral_congr fun θ ↦ ?_
    have hfin0 : Kernel.finSample (bivarNormKernel σ ρ) 0 θ =
        Measure.dirac (Fin.elim0 : Fin 0 → ℝ × ℝ) := by
      rw [Kernel.finSample_apply, Measure.pi_of_empty]
      congr 1
    rw [Kernel.prod_apply, hfin0, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hB]
    rfl
  have hm_y2 : Measurable (fun q : (Fin 0 → ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  have hm_eval : Measurable (fun v : EuclideanSpace ℝ (Unit ⊕ ((Fin 0 × Bool) ⊕ Unit)) ↦
      v (Sum.inl ())) :=
    (PiLp.continuous_apply 2 (fun _ : Unit ⊕ ((Fin 0 × Bool) ⊕ Unit) ↦ ℝ)
      (Sum.inl ())).measurable
  let f_y2 : ℝ × (ℝ × ℝ) → ℝ := Prod.snd ∘ Prod.snd
  have hgauss_y2 : ((ex3PriorMeasure μ τ ⊗ₘ bivarNormKernel σ ρ).map f_y2) =
      (multivariateGaussian (ex3JointMean 0 μ) (ex3JointCov 0 τ σ ρ)).map
        (fun v : EuclideanSpace ℝ (Unit ⊕ ((Fin 0 × Bool) ⊕ Unit)) ↦ v (Sum.inl ())) := by
    have hcomp1 : f_y2 =
        (fun q : (Fin 0 → ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2) ∘
        (fun p : ℝ × (ℝ × ℝ) ↦ ((Fin.elim0 : Fin 0 → ℝ × ℝ), p.2)) := rfl
    have hcomp2 : (fun q : (Fin 0 → ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2) =
        (fun v : EuclideanSpace ℝ (Unit ⊕ ((Fin 0 × Bool) ⊕ Unit)) ↦ v (Sum.inl ())) ∘
        ex3ObsEquiv 0 := rfl
    rw [hcomp1, ← Measure.map_map hm_y2 hm_proj, hmap_joint, hcomp2,
      ← Measure.map_map hm_eval (ex3ObsEquiv 0).measurable,
      ex3ObsJointMeasure_map_equiv 0 μ τ σ ρ hρ1 hρ2]
  have hmem : MemLp f_y2 2 (ex3PriorMeasure μ τ ⊗ₘ bivarNormKernel σ ρ) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_snd.comp measurable_snd).aemeasurable).1 ?_
    rw [hgauss_y2]
    refine (memLp_map_measure_iff aestronglyMeasurable_id hm_eval.aemeasurable).2 ?_
    exact (ProbabilityTheory.IsGaussian.hasGaussianLaw_id.map
      (PiLp.proj 2 (fun _ : Unit ⊕ ((Fin 0 × Bool) ⊕ Unit) ↦ ℝ) (Sum.inl ()))).memLp_two
  have h := bayesRegEstFin_strong_consistency (ex3PriorMeasure μ τ) (bivarNormKernel σ ρ)
    (bivarNormKernel_injective σ ρ) hmem
  exact ⟨h.1, h.2.2.1⟩

end Discrepancy5

end Papers.arxiv_2207_09573
