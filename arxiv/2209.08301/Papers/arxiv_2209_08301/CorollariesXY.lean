module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08301.XYGibbs

/-!
# Geometric Ergodicity Corollaries for EIV Regression with Feature and Response Errors

Formalizes Section 2.2 (`main.tex:839–1030`) of `arXiv:2209.08301`, defining the direct posterior
measures and 3-variable deterministic scan Gibbs samplers for Bayesian multivariate EIV regression
with errors in both features `X` and responses `Y`, proving geometric ergodicity from `theorem_ge`
via `xy_gibbs_conjugation` and `transfer_ge_equiv`:

1. **Corollary 3 (`corollary3_berkson_xy`)**: Berkson errors in `X` and additive Gaussian errors
   in `Y` (`\eqref{eq:EIV_regression_model_X_Y}`, `main.tex:842–947`).
2. **Corollary 4 (`corollary4_classical_xy`)**: classical errors in `X` with conjugate Gaussian
   prior `A_i ~ N_p(k_i, K_i)` and additive Gaussian errors in `Y` (`main.tex:949–1029`).
3. **Joint intended-domain witness (`witness_intended_domain_jointly_valid`)**: explicit
   non-diagonal `2 × 2` SPD data verifying Theorem 1 and Corollaries 1–4 simultaneously.

## Main declarations

* `Papers.arxiv_2209_08301.BerksonXYRegression`, `Papers.arxiv_2209_08301.berksonXYPosterior`,
  `Papers.arxiv_2209_08301.berksonXYGibbsKernel`,
  `Papers.arxiv_2209_08301.corollary3_berkson_xy`: Berkson feature-and-response-error model
  and Corollary 3.
* `Papers.arxiv_2209_08301.ClassicalXYRegression`,
  `Papers.arxiv_2209_08301.classicalXYPosterior`,
  `Papers.arxiv_2209_08301.classicalXYGibbsKernel`,
  `Papers.arxiv_2209_08301.corollary4_classical_xy`: classical feature-and-response-error
  model and Corollary 4.
* `Papers.arxiv_2209_08301.witness_intended_domain_jointly_valid`: joint non-vacuity witness
  across `generalPosterior` and Corollaries 1–4.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2.2 (`main.tex:839–1030`).

## Formalization notes

Both corollaries require `(m : ℝ) - 1 < n + a₀` (`Erratum 1`, strictly generalizing `m ≤ a₀` in
`\eqref{eq:EIV_priors}`, `main.tex:160`) and use the full stacked dimension `m * (n + q + p)` in
Step 2 (`Erratum 3`); `classicalXYStep3Cov` repairs `\Sigma_t` to `\Sigma_t⁻¹` in `main.tex:1019`
(`Erratum 2`). See `Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

private lemma measurable_xyStep3Cov_aux (n m p q : ℕ) (P₀ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      (extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta y.1.2)ᵀ + P₀)⁻¹ := by
  rw [Matrix.measurable_iff]
  intro l₁ l₂
  have hB : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      extractBeta y.1.2 :=
    measurable_extractBeta.comp (measurable_snd.comp measurable_fst)
  have hinv : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hprod : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta y.1.2)ᵀ := by
    rw [Matrix.measurable_iff]
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun k₂ _ ↦ ?_
    refine (Finset.measurable_sum _ fun k₁ _ ↦
      (hB.eval_matrix (i := a) (j := k₁)).mul (hinv.eval_matrix (i := k₁) (j := k₂))).mul
      (hB.eval_matrix (i := b) (j := k₂))
  have hsum : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta y.1.2)ᵀ + P₀ := by
    rw [Matrix.measurable_iff]
    intro a b
    exact (hprod.eval_matrix (i := a) (j := b)).add measurable_const
  exact (measurable_matrix_inv.comp hsum).eval_matrix

private lemma measurable_xyStep3Mean_aux {m n p q : ℕ}
    (Z : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) (v₀ : EuclideanSpace ℝ (Fin p))
    {covF : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m →
      Matrix (Fin p) (Fin p) ℝ}
    (hcov : Measurable covF) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      (covF y).toEuclideanLin
        (v₀ + (extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
          (WithLp.toLp 2 (y.1.1 i - (extractTheta y.1.2)ᵀ *ᵥ Z i))) := by
  have hΘ : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      extractTheta y.1.2 :=
    measurable_extractTheta.comp (measurable_snd.comp measurable_fst)
  have hB : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      extractBeta y.1.2 :=
    measurable_extractBeta.comp (measurable_snd.comp measurable_fst)
  have hinv : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hVlat : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      y.1.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hres : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      y.1.1 i - (extractTheta y.1.2)ᵀ *ᵥ Z i := by
    refine measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp hVlat |>.sub ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun j _ ↦ (hΘ.eval_matrix (i := j) (j := k)).mul measurable_const
  have hrhs : Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      v₀ + (extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (y.1.1 i - (extractTheta y.1.2)ᵀ *ᵥ Z i)) := by
    refine measurable_const.add ((MeasurableEquiv.toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun l ↦ ?_))
    change Measurable fun y :
        (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      ((extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹) *ᵥ
        (y.1.1 i - (extractTheta y.1.2)ᵀ *ᵥ Z i)) l
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun k₂ _ ↦ ?_
    exact (Finset.measurable_sum _ fun k₁ _ ↦
      (hB.eval_matrix (i := l) (j := k₁)).mul (hinv.eval_matrix (i := k₁) (j := k₂))).mul
      ((measurable_pi_apply k₂).comp hres)
  refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun l ↦ ?_)
  change Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
    (covF y *ᵥ (v₀ + (extractBeta y.1.2 * (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
      (WithLp.toLp 2 (y.1.1 i - (extractTheta y.1.2)ᵀ *ᵥ Z i))).ofLp) l
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun l' _ ↦ ?_
  exact (hcov.eval_matrix (i := l) (j := l')).mul
    ((PiLp.continuous_apply 2 _ l').measurable.comp hrhs)

/-! ### 1. Corollary 3: Berkson Errors in Features and Responses (`main.tex:842–947`) -/

section Corollary3

/-- Hyperparameters and observed data `(a₀, B₀, j₀, J₀, X, V, Y, U, Z)` for Bayesian EIV
regression with Berkson feature errors and response errors (`\eqref{eq:EIV_regression_model_X_Y}`,
`main.tex:842–878`). -/
@[ext]
structure BerksonXYRegression (m n p q : ℕ) where
  /-- Prior inverse-Wishart degrees of freedom `a₀`. -/
  a₀ : ℝ
  /-- Prior inverse-Wishart scale matrix `B₀ ∈ ℝ^{m × m}`. -/
  B₀ : Matrix (Fin m) (Fin m) ℝ
  /-- Prior Gaussian mean `j₀ ∈ ℝ^{m(q+p)}` for `(θ, β)^T`. -/
  j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p)
  /-- Prior Gaussian covariance `J₀ ∈ ℝ^{m(q+p) × m(q+p)}` for `(θ, β)^T`. -/
  J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ
  /-- Observed features `x_i ∈ ℝ^p` (`i = 1, …, n`). -/
  X : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Known Berkson feature error covariance matrices `V_i ∈ ℝ^{p × p}`. -/
  V : Fin n → Matrix (Fin p) (Fin p) ℝ
  /-- Observed responses `Y = (y_1, …, y_n)^T ∈ ℝ^{n × m}`. -/
  Y : Matrix (Fin n) (Fin m) ℝ
  /-- Known response error covariance matrices `U_i ∈ ℝ^{m × m}`. -/
  U : Fin n → Matrix (Fin m) (Fin m) ℝ
  /-- Fixed known covariate matrix `Z ∈ ℝ^{n × q}`. -/
  Z : Matrix (Fin n) (Fin q) ℝ

/-- Embedding of `BerksonXYRegression` into `GeneralEIVRegression m n p (n + q)`
(`main.tex:869–877`). -/
def BerksonXYRegression.toGeneral (P : BerksonXYRegression m n p q) :
    GeneralEIVRegression m n p (n + q) where
  a₀ := P.a₀
  B₀ := P.B₀
  c₀ := xyRawToGen m n q p (xyPairToRaw m n q p (P.Y, P.j₀))
  C₀ := (Matrix.fromBlocks (Matrix.blockDiagonal P.U) 0 0 P.J₀).submatrix
    (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm
  d := P.X
  D := P.V
  R := 0
  M := (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) P.Z).submatrix id finSumFinEquiv.symm

/-- Real-valued unnormalized posterior density `\pi_n(A, ν, θ, β, Σ)` for Bayesian EIV
regression with Berkson feature errors and response errors (`main.tex:846–868`). -/
def berksonXYUnnormalizedDensityReal (P : BerksonXYRegression m n p q)
    (z : XYSpace n p m q) : ℝ := by
  classical
  exact
    let A := z.1.1
    let V_lat := z.1.2.1
    let θβ := z.1.2.2
    let cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    if cov.PosDef then
      cov.det ^ (-((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
            (cov⁻¹ *ᵥ (V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (V_lat i - P.Y i) ⬝ᵥ ((P.U i)⁻¹ *ᵥ (V_lat i - P.Y i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.X i,
            (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.X i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.j₀, P.J₀⁻¹.toEuclideanLin (θβ - P.j₀)⟫_ℝ)
    else 0

/-- Normalized posterior probability measure `\Pi_n` for Berkson feature-and-response-error EIV
regression. -/
def berksonXYPosterior (P : BerksonXYRegression m n p q) : Measure (XYSpace n p m q) :=
  (xyRefMeasure m n p q).withDensity fun z ↦
    (∫⁻ w, ENNReal.ofReal (berksonXYUnnormalizedDensityReal P w) ∂xyRefMeasure m n p q)⁻¹ *
      ENNReal.ofReal (berksonXYUnnormalizedDensityReal P z)

/-- Unnormalized density agreement for Berkson feature-and-response-error EIV regression across
`xyFirstCoordEquiv`. -/
theorem berksonXYUnnormalizedDensityReal_eq (P : BerksonXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef) (z : XYSpace n p m q) :
    berksonXYUnnormalizedDensityReal P z =
      generalUnnormalizedDensityReal P.toGeneral
        ((xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m)) z) := by
  classical
  let e := (xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m))
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hcov' : ((e z).2 : Matrix (Fin m) (Fin m) ℝ).PosDef := hcov
    dsimp only [berksonXYUnnormalizedDensityReal]
    rw [ite_eq_left hcov, generalUnnormalizedDensityReal_of_posDef P.toGeneral hcov']
    have htr := sum_residual_quadForm_eq_trace P.toGeneral (e z).1.1 (e z).1.2 (e z).2
    have hR0 : P.toGeneral.R = 0 := rfl
    have hM0 : P.toGeneral.M =
        (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) P.Z).submatrix id finSumFinEquiv.symm :=
      rfl
    have he_fst : (e z).1.1 = z.1.1 := rfl
    have he_snd : (e z).1.2 = xyRawToGen m n q p (xyPairToRaw m n q p z.1.2) := by
      change (xyFirstCoordEquiv n p m q z.1).2 = _
      rw [xyFirstCoordEquiv_apply]
    have hres : ∀ i : Fin n,
        P.toGeneral.R i - (extractTheta (e z).1.2)ᵀ *ᵥ P.toGeneral.M i -
            (extractBeta (e z).1.2)ᵀ *ᵥ (e z).1.1 i =
          z.1.2.1 i - (extractTheta z.1.2.2)ᵀ *ᵥ P.Z i - (extractBeta z.1.2.2)ᵀ *ᵥ z.1.1 i :=
      fun i ↦ by
        rw [he_fst, he_snd]
        exact xy_residual_eq P.Z z.1.1 z.1.2.1 z.1.2.2 P.toGeneral hR0 hM0 i
    have hquad := xy_prior_quadForm_eq P.U P.J₀ hU hJ₀ P.Y z.1.2.1 P.j₀ z.1.2.2
    have hdeg : -((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2 =
        -((n : ℝ) + P.toGeneral.a₀ + 1 + (m : ℝ)) / 2 := by
      dsimp only [BerksonXYRegression.toGeneral]; ring
    have hexp_pri :
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            (z.1.2.1 i - P.Y i) ⬝ᵥ ((P.U i)⁻¹ *ᵥ (z.1.2.1 i - P.Y i))) *
          Real.exp (-(1 / 2 : ℝ) *
            ⟪z.1.2.2 - P.j₀, P.J₀⁻¹.toEuclideanLin (z.1.2.2 - P.j₀)⟫_ℝ) =
        Real.exp (-(1 / 2 : ℝ) *
          ⟪(e z).1.2 - P.toGeneral.c₀,
            P.toGeneral.C₀⁻¹.toEuclideanLin ((e z).1.2 - P.toGeneral.c₀)⟫_ℝ) := by
      rw [← Real.exp_add]
      congr 1
      rw [he_snd]
      dsimp only [BerksonXYRegression.toGeneral] at hquad ⊢
      rw [hquad]
      ring
    have he_cov : ((e z).2 : Matrix (Fin m) (Fin m) ℝ) = (z.2 : Matrix (Fin m) (Fin m) ℝ) := rfl
    have he_d : ∀ i, P.toGeneral.d i = P.X i := fun _ ↦ rfl
    have he_D : ∀ i, P.toGeneral.D i = P.V i := fun _ ↦ rfl
    have hB0 : P.toGeneral.B₀ = P.B₀ := rfl
    have hreassoc : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        a1 * a2 * a3 * a4 * a5 * a6 = a1 * a2 * a3 * a5 * (a4 * a6) :=
      fun _ _ _ _ _ _ ↦ by ring
    rw [hdeg, ← htr]
    simp_rw [hres, he_fst, he_cov, he_d, he_D]
    rw [hB0, hreassoc, hexp_pri]
  · have hcov' : ¬ ((e z).2 : Matrix (Fin m) (Fin m) ℝ).PosDef := hcov
    dsimp only [berksonXYUnnormalizedDensityReal]
    rw [ite_eq_right hcov, generalUnnormalizedDensityReal_of_not_posDef P.toGeneral hcov']

/-- Exact normalized posterior pushforward identity for Corollary 3 (`main.tex:869–877`). -/
theorem berksonXYPosterior_eq_map_generalPosterior (P : BerksonXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef) :
    berksonXYPosterior P =
      (generalPosterior P.toGeneral).map
        ((xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m))) := by
  let e : XYSpace n p m q ≃ᵐ EIVSpace n p m (n + q) :=
    (xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m))
  have hmp := measurePreserving_xySpaceEquiv n p m q
  have hden : ∀ z : XYSpace n p m q,
      ENNReal.ofReal (berksonXYUnnormalizedDensityReal P z) =
        generalUnnormalizedDensity P.toGeneral (e z) := fun z ↦ by
    rw [generalUnnormalizedDensity_def, berksonXYUnnormalizedDensityReal_eq P hU hJ₀ z]
  have hZ : (∫⁻ w, ENNReal.ofReal (berksonXYUnnormalizedDensityReal P w) ∂xyRefMeasure m n p q) =
      generalNormalizingConst P.toGeneral := by
    simp_rw [hden]
    have hemb := e.measurableEmbedding
    have hlint := hmp.lintegral_comp_emb hemb (generalUnnormalizedDensity P.toGeneral)
    rw [generalNormalizingConst_def]
    exact hlint
  have he_symm : (e.symm : EIVSpace n p m (n + q) → XYSpace n p m q) =
      (xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m)) :=
    funext fun _ ↦ rfl
  rw [berksonXYPosterior, generalPosterior_def, hZ, ← he_symm,
    e.symm.map_withDensity, (hmp.symm e).map_eq]
  congr 1 with z
  rw [MeasurableEquiv.symm_symm, hden z]

/-- Step 3 covariance `K''_{n, i, t} = (B Σ⁻¹ Bᵀ + V_i⁻¹)⁻¹` (`main.tex:937`). -/
def berksonXYStep3Cov (P : BerksonXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta νθβ.2)ᵀ + (P.V i)⁻¹)⁻¹

/-- Step 3 mean `k''_{n, i, t}` (`main.tex:939–942`). -/
def berksonXYStep3Mean (P : BerksonXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  (berksonXYStep3Cov P νθβ cov i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) +
      (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (νθβ.1 i - (extractTheta νθβ.2)ᵀ *ᵥ P.Z i)))

/-- Measurability of `berksonXYStep3Cov P` in `((V_lat, θβ), Σ)`. -/
@[fun_prop]
lemma measurable_berksonXYStep3Cov (P : BerksonXYRegression m n p q) (i : Fin n) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      berksonXYStep3Cov P y.1 y.2 i :=
  measurable_xyStep3Cov_aux n m p q (P.V i)⁻¹

/-- Measurability of `berksonXYStep3Mean P` in `((V_lat, θβ), Σ)`. -/
@[fun_prop]
lemma measurable_berksonXYStep3Mean (P : BerksonXYRegression m n p q) (i : Fin n) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      berksonXYStep3Mean P y.1 y.2 i :=
  measurable_xyStep3Mean_aux P.Z i ((P.V i)⁻¹.toEuclideanLin (P.X i))
    (measurable_berksonXYStep3Cov P i)

private lemma berksonXYStep3Cov_eq (P : BerksonXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) :
    berksonXYStep3Cov P νθβ cov i =
      step3Cov P.toGeneral (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i := by
  rcases νθβ with ⟨V_lat, θβ⟩
  have hB : extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))) =
      extractBeta θβ := by
    ext l k'
    simp only [extractBeta_apply, xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
  rw [berksonXYStep3Cov, step3Cov_def, hB]
  rfl

private lemma berksonXYStep3Mean_eq (P : BerksonXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) :
    berksonXYStep3Mean P νθβ cov i =
      step3Mean P.toGeneral (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i := by
  rcases νθβ with ⟨V_lat, θβ⟩
  have hres0 := xy_residual_eq P.Z 0 V_lat θβ P.toGeneral rfl rfl i
  have hB : extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))) =
      extractBeta θβ := by
    ext l k'
    simp only [extractBeta_apply, xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
  have hsub : P.toGeneral.R i -
      (extractTheta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ
        P.toGeneral.M i =
      V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i := by
    have h0 : (extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ
        (0 : Matrix (Fin n) (Fin p) ℝ) i = 0 := by
      change _ *ᵥ (0 : Fin p → ℝ) = 0
      exact Matrix.mulVec_zero _
    have h0' : (extractBeta θβ)ᵀ *ᵥ (0 : Matrix (Fin n) (Fin p) ℝ) i = 0 := by
      change _ *ᵥ (0 : Fin p → ℝ) = 0
      exact Matrix.mulVec_zero _
    simpa only [h0, h0', sub_zero] using hres0
  rw [berksonXYStep3Mean, berksonXYStep3Cov_eq, step3Mean_def, step3Rhs_def, hB, hsub]
  rfl

/-- Direct 3-variable deterministic scan Gibbs sampler for Berkson feature-and-response-error EIV
regression (`main.tex:880–943`). -/
def berksonXYGibbsKernel (P : BerksonXYRegression m n p q) :
    Kernel (XYSpace n p m q) (XYSpace n p m q) :=
  xyGibbsKernel P.a₀ P.B₀ P.j₀ P.J₀ P.U P.Y P.Z
    (berksonXYStep3Mean P) (berksonXYStep3Cov P)
    (measurable_berksonXYStep3Mean P) (measurable_berksonXYStep3Cov P)

/-- Kernel conjugation between `berksonXYGibbsKernel P` and `gibbsKernel P.toGeneral`. -/
lemma berksonXYGibbsKernel_eq_map (P : BerksonXYRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hU : ∀ i, (P.U i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (z : XYSpace n p m q) :
    berksonXYGibbsKernel P z =
      (gibbsKernel P.toGeneral (xyFirstCoordEquiv n p m q z.1, z.2)).map
        ((xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m))) :=
  xy_gibbs_conjugation P.toGeneral P.a₀ P.B₀ P.j₀ P.J₀ P.U P.Y P.Z
    hB₀ ha₀ hU hJ₀ rfl rfl rfl rfl rfl rfl
    (berksonXYStep3Mean P) (berksonXYStep3Cov P)
    (measurable_berksonXYStep3Mean P) (measurable_berksonXYStep3Cov P)
    (fun νθβ cov i _ ↦ berksonXYStep3Cov_eq P νθβ cov i)
    (fun νθβ cov i _ ↦ berksonXYStep3Mean_eq P νθβ cov i) z

/-- Drift function `V(A, ν, θ, β)` for Berkson feature-and-response-error EIV regression. -/
def berksonXYDriftV (P : BerksonXYRegression m n p q) (x : XYFirstCoord n p m q) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
      ⟪extractRow x.1 i - P.X i, (P.V i)⁻¹.toEuclideanLin (extractRow x.1 i - P.X i)⟫_ℝ +
    (1 / 2 : ℝ) * ((∑ i : Fin n, x.2.1 i ⬝ᵥ ((P.U i)⁻¹ *ᵥ x.2.1 i)) +
      ⟪x.2.2, P.J₀⁻¹.toEuclideanLin x.2.2⟫_ℝ)

/-- Equality between `berksonXYDriftV P` and `driftV P.toGeneral` across `xyFirstCoordEquiv`.
-/
lemma berksonXYDriftV_eq (P : BerksonXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef) (x : XYFirstCoord n p m q) :
    berksonXYDriftV P x = driftV P.toGeneral (xyFirstCoordEquiv n p m q x) := by
  have hquad := xy_prior_quadForm_eq P.U P.J₀ hU hJ₀ 0 x.2.1 0 x.2.2
  have hzero : xyRawToGen m n q p (xyPairToRaw m n q p (0, 0)) = 0 := by
    ext u
    rcases u with ⟨k, r⟩ | ⟨k, l⟩
    · rw [xyRawToGen_apply, PiLp.zero_apply]
      cases h : finSumFinEquiv.symm r with
      | inl i =>
        have hr : r = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k, r)) = Sum.inl (k, i) := by
          rw [hr, ← xyIndexEquiv_inl, Equiv.symm_apply_apply]
        rw [heq, xyPairToRaw_apply_inl]
        rfl
      | inr j =>
        have hr : r = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k, r)) = Sum.inr (Sum.inl (k, j)) := by
          rw [hr, ← xyIndexEquiv_inr_inl, Equiv.symm_apply_apply]
        rw [heq, xyPairToRaw_apply_inr]
        rfl
    · rw [xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
      rfl
  have h0_row : ∀ i : Fin n, x.2.1 i - (0 : Matrix (Fin n) (Fin m) ℝ) i = x.2.1 i := fun i ↦ by
    change x.2.1 i - (0 : Fin m → ℝ) = x.2.1 i
    exact sub_zero _
  have hpair : (x.2.1, x.2.2) = x.2 := rfl
  dsimp only at hquad
  rw [hzero] at hquad
  simp only [sub_zero] at hquad
  simp_rw [h0_row, hpair] at hquad
  rw [berksonXYDriftV, driftV_def, xyFirstCoordEquiv_apply]
  dsimp only [BerksonXYRegression.toGeneral] at hquad ⊢
  congr 2
  exact hquad.symm

/-- **Corollary 3 (`main.tex:945–947`)**: under `B₀, J₀, U_i, V_i` positive definite and
`(m : ℝ) - 1 < n + a₀`, the 3-variable deterministic scan Gibbs sampler `berksonXYGibbsKernel P`
targeting `berksonXYPosterior P` is `berksonXYDriftV P`-weighted and total-variation geometrically
ergodic. -/
theorem corollary3_berkson_xy (P : BerksonXYRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hU : ∀ i, (P.U i).PosDef)
    (hV : ∀ i, (P.V i).PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsProbabilityMeasure (berksonXYPosterior P) ∧
      ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
        Integrable (fun z : XYSpace n p m q ↦ berksonXYDriftV P z.1) (berksonXYPosterior P) ∧
        ∫ z : XYSpace n p m q, berksonXYDriftV P z.1 ∂(berksonXYPosterior P) ≤
          generalDriftBound P.toGeneral ∧
        (∀ (π' : Measure (XYSpace n p m q)) [IsProbabilityMeasure π'],
          (berksonXYGibbsKernel P).Invariant π' → π' = berksonXYPosterior P) ∧
        ∀ (t : ℕ) (x : XYFirstCoord n p m q) (cov : SymMat m),
          weightedTVDist (fun u : XYSpace n p m q ↦ 1 + M₀ * berksonXYDriftV P u.1)
              (((berksonXYGibbsKernel P) ^ t) (x, cov)) (berksonXYPosterior P) ≤
            (2 + M₀ * berksonXYDriftV P x +
              M₀ * ∫ z, berksonXYDriftV P z.1 ∂(berksonXYPosterior P)) * ρ ^ t ∧
          tvDist (((berksonXYGibbsKernel P) ^ t) (x, cov)) (berksonXYPosterior P) ≤
            (2 + M₀ * berksonXYDriftV P x +
              M₀ * ∫ z, berksonXYDriftV P z.1 ∂(berksonXYPosterior P)) * ρ ^ t ∧
          ∀ (φ : XYSpace n p m q → ℝ), Measurable φ →
            (∀ u, |φ u| ≤ 1 + M₀ * berksonXYDriftV P u.1) →
            Integrable φ (((berksonXYGibbsKernel P) ^ t) (x, cov)) ∧
              Integrable φ (berksonXYPosterior P) ∧
              |∫ u, φ u ∂(((berksonXYGibbsKernel P) ^ t) (x, cov)) -
                  ∫ v, φ v ∂(berksonXYPosterior P)| ≤
                (2 + M₀ * berksonXYDriftV P x +
                  M₀ * ∫ z, berksonXYDriftV P z.1 ∂(berksonXYPosterior P)) * ρ ^ t := by
  have hC₀ : P.toGeneral.C₀.PosDef :=
    (posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀).submatrix
      (xyIndexEquiv m n q p).symm.injective
  exact transfer_ge_equiv P.toGeneral hB₀ hC₀ hV ha₀
    (xyFirstCoordEquiv n p m q) (berksonXYGibbsKernel P) (berksonXYPosterior P)
    (berksonXYDriftV P)
    (berksonXYGibbsKernel_eq_map P hB₀ hJ₀ hU ha₀)
    (berksonXYPosterior_eq_map_generalPosterior P hU hJ₀)
    (berksonXYDriftV_eq P hU hJ₀)

end Corollary3

/-! ### 2. Corollary 4: Classical Errors in Features and Responses (`main.tex:949–1029`) -/

section Corollary4

/-- Hyperparameters and observed data `(a₀, B₀, j₀, J₀, X, V, k, K, Y, U, Z)` for Bayesian EIV
regression with classical feature errors, response errors, and prior `A_i ~ N_p(k_i, K_i)`
(`main.tex:949–1029`). -/
@[ext]
structure ClassicalXYRegression (m n p q : ℕ) where
  /-- Prior inverse-Wishart degrees of freedom `a₀`. -/
  a₀ : ℝ
  /-- Prior inverse-Wishart scale matrix `B₀ ∈ ℝ^{m × m}`. -/
  B₀ : Matrix (Fin m) (Fin m) ℝ
  /-- Prior Gaussian mean `j₀ ∈ ℝ^{m(q+p)}` for `(θ, β)^T`. -/
  j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p)
  /-- Prior Gaussian covariance `J₀ ∈ ℝ^{m(q+p) × m(q+p)}` for `(θ, β)^T`. -/
  J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ
  /-- Observed features `x_i ∈ ℝ^p` (`i = 1, …, n`). -/
  X : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Known classical feature error covariance matrices `V_i ∈ ℝ^{p × p}`. -/
  V : Fin n → Matrix (Fin p) (Fin p) ℝ
  /-- Prior means `k_i ∈ ℝ^p` for latent features `A_i`. -/
  k : Fin n → EuclideanSpace ℝ (Fin p)
  /-- Prior covariance matrices `K_i ∈ ℝ^{p × p}` for latent features `A_i`. -/
  K : Fin n → Matrix (Fin p) (Fin p) ℝ
  /-- Observed responses `Y = (y_1, …, y_n)^T ∈ ℝ^{n × m}`. -/
  Y : Matrix (Fin n) (Fin m) ℝ
  /-- Known response error covariance matrices `U_i ∈ ℝ^{m × m}`. -/
  U : Fin n → Matrix (Fin m) (Fin m) ℝ
  /-- Fixed known covariate matrix `Z ∈ ℝ^{n × q}`. -/
  Z : Matrix (Fin n) (Fin q) ℝ

/-- Completed-the-square covariance `D_i = (V_i⁻¹ + K_i⁻¹)⁻¹` (`main.tex:984`). -/
def classicalXYCompletedCov (P : ClassicalXYRegression m n p q) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹

/-- Completed-the-square mean `k'_i = (V_i⁻¹ + K_i⁻¹)⁻¹ (V_i⁻¹ x_i + K_i⁻¹ k_i)`
(`main.tex:984`). -/
def classicalXYCompletedMean (P : ClassicalXYRegression m n p q) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (classicalXYCompletedCov P i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i))

/-- Positive definiteness of `classicalXYCompletedCov P i` when `V_i` and `K_i` are positive
definite. -/
lemma posDef_classicalXYCompletedCov (P : ClassicalXYRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) (i : Fin n) :
    (classicalXYCompletedCov P i).PosDef :=
  ((hV i).inv.add (hK i).inv).inv

/-- Embedding of `ClassicalXYRegression` into `GeneralEIVRegression m n p (n + q)`
(`main.tex:976–984`). -/
def ClassicalXYRegression.toGeneral (P : ClassicalXYRegression m n p q) :
    GeneralEIVRegression m n p (n + q) where
  a₀ := P.a₀
  B₀ := P.B₀
  c₀ := xyRawToGen m n q p (xyPairToRaw m n q p (P.Y, P.j₀))
  C₀ := (Matrix.fromBlocks (Matrix.blockDiagonal P.U) 0 0 P.J₀).submatrix
    (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm
  d := classicalXYCompletedMean P
  D := classicalXYCompletedCov P
  R := 0
  M := (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) P.Z).submatrix id finSumFinEquiv.symm

/-- Direct unnormalized posterior density before completing the square from
`\eqref{eq:EIV_regression_model_X_Y}`, `\eqref{eq:EIV_priors}`, and `\eqref{eq:EIV_priors_A}`. -/
def classicalXYUnnormalizedDensityReal (P : ClassicalXYRegression m n p q)
    (z : XYSpace n p m q) : ℝ := by
  classical
  exact
    let A := z.1.1
    let V_lat := z.1.2.1
    let θβ := z.1.2.2
    let cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    if cov.PosDef then
      cov.det ^ (-((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
            (cov⁻¹ *ᵥ (V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (V_lat i - P.Y i) ⬝ᵥ ((P.U i)⁻¹ *ᵥ (V_lat i - P.Y i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.X i,
            (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.X i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.k i,
            (P.K i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.k i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.j₀, P.J₀⁻¹.toEuclideanLin (θβ - P.j₀)⟫_ℝ)
    else 0

/-- Normalized posterior probability measure `\Pi_n` for classical feature-and-response-error EIV
regression. -/
def classicalXYPosterior (P : ClassicalXYRegression m n p q) : Measure (XYSpace n p m q) :=
  (xyRefMeasure m n p q).withDensity fun z ↦
    (∫⁻ w, ENNReal.ofReal (classicalXYUnnormalizedDensityReal P w) ∂xyRefMeasure m n p q)⁻¹ *
      ENNReal.ofReal (classicalXYUnnormalizedDensityReal P z)

/-- Unnormalized density proportionality identity (completing the square in `A_i`) for classical
feature-and-response-error EIV regression across `xyFirstCoordEquiv`. -/
theorem classicalXYUnnormalizedDensityReal_eq_mul (P : ClassicalXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) (z : XYSpace n p m q) :
    let rem : ℝ := Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
      (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
        ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
        ⟪classicalXYCompletedMean P i,
          ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXYCompletedMean P i)⟫_ℝ))
    classicalXYUnnormalizedDensityReal P z =
      rem * generalUnnormalizedDensityReal P.toGeneral
        ((xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m)) z) := by
  classical
  intro rem
  let e := (xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m))
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hcov' : ((e z).2 : Matrix (Fin m) (Fin m) ℝ).PosDef := hcov
    have hD_inv : ∀ i : Fin n, (classicalXYCompletedCov P i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
      fun i ↦ by
        have hpos := (hV i).inv.add (hK i).inv
        exact Matrix.nonsing_inv_nonsing_inv _ hpos.det_pos.ne'.isUnit
    have hsq : ∀ i : Fin n,
        ⟪WithLp.toLp 2 (z.1.1 i) - P.X i,
            (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.X i)⟫_ℝ +
          ⟪WithLp.toLp 2 (z.1.1 i) - P.k i,
            (P.K i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.k i)⟫_ℝ =
          ⟪WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i,
            (P.toGeneral.D i)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i)⟫_ℝ +
          (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
            ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
            ⟪classicalXYCompletedMean P i,
              ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXYCompletedMean P i)⟫_ℝ) :=
      fun i ↦ by
        have hc := complete_square_two_quadForms (hV i).inv (hK i).inv (P.X i) (P.k i)
          (WithLp.toLp 2 (z.1.1 i))
        dsimp only [ClassicalXYRegression.toGeneral]
        rw [hD_inv i]
        simpa only [classicalXYCompletedMean, classicalXYCompletedCov] using hc
    dsimp only [classicalXYUnnormalizedDensityReal]
    rw [ite_eq_left hcov, generalUnnormalizedDensityReal_of_posDef P.toGeneral hcov']
    have htr := sum_residual_quadForm_eq_trace P.toGeneral (e z).1.1 (e z).1.2 (e z).2
    have hR0 : P.toGeneral.R = 0 := rfl
    have hM0 : P.toGeneral.M =
        (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) P.Z).submatrix id finSumFinEquiv.symm :=
      rfl
    have he_fst : (e z).1.1 = z.1.1 := rfl
    have he_snd : (e z).1.2 = xyRawToGen m n q p (xyPairToRaw m n q p z.1.2) := by
      change (xyFirstCoordEquiv n p m q z.1).2 = _
      rw [xyFirstCoordEquiv_apply]
    have hres : ∀ i : Fin n,
        P.toGeneral.R i - (extractTheta (e z).1.2)ᵀ *ᵥ P.toGeneral.M i -
            (extractBeta (e z).1.2)ᵀ *ᵥ (e z).1.1 i =
          z.1.2.1 i - (extractTheta z.1.2.2)ᵀ *ᵥ P.Z i - (extractBeta z.1.2.2)ᵀ *ᵥ z.1.1 i :=
      fun i ↦ by
        rw [he_fst, he_snd]
        exact xy_residual_eq P.Z z.1.1 z.1.2.1 z.1.2.2 P.toGeneral hR0 hM0 i
    have hquad := xy_prior_quadForm_eq P.U P.J₀ hU hJ₀ P.Y z.1.2.1 P.j₀ z.1.2.2
    have hsum :
        (∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.X i,
              (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.X i)⟫_ℝ) +
          (∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.k i,
              (P.K i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.k i)⟫_ℝ) =
          (∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i,
              (P.toGeneral.D i)⁻¹.toEuclideanLin
                (WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i)⟫_ℝ) +
          ∑ i : Fin n,
            (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
              ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
              ⟪classicalXYCompletedMean P i,
                ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXYCompletedMean P i)⟫_ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsq i
    have hexpA :
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.X i,
              (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.X i)⟫_ℝ) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            ⟪WithLp.toLp 2 (z.1.1 i) - P.k i,
              (P.K i)⁻¹.toEuclideanLin (WithLp.toLp 2 (z.1.1 i) - P.k i)⟫_ℝ) =
        rem * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i,
            (P.toGeneral.D i)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (z.1.1 i) - P.toGeneral.d i)⟫_ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [ClassicalXYRegression.toGeneral] at hsum ⊢
      linarith
    have hexp_pri :
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
            (z.1.2.1 i - P.Y i) ⬝ᵥ ((P.U i)⁻¹ *ᵥ (z.1.2.1 i - P.Y i))) *
          Real.exp (-(1 / 2 : ℝ) *
            ⟪z.1.2.2 - P.j₀, P.J₀⁻¹.toEuclideanLin (z.1.2.2 - P.j₀)⟫_ℝ) =
        Real.exp (-(1 / 2 : ℝ) *
          ⟪(e z).1.2 - P.toGeneral.c₀,
            P.toGeneral.C₀⁻¹.toEuclideanLin ((e z).1.2 - P.toGeneral.c₀)⟫_ℝ) := by
      rw [← Real.exp_add]
      congr 1
      rw [he_snd]
      dsimp only [ClassicalXYRegression.toGeneral] at hquad ⊢
      rw [hquad]
      ring
    have hdeg : -((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2 =
        -((n : ℝ) + P.toGeneral.a₀ + 1 + (m : ℝ)) / 2 := by
      dsimp only [ClassicalXYRegression.toGeneral]; ring
    have he_cov : ((e z).2 : Matrix (Fin m) (Fin m) ℝ) = (z.2 : Matrix (Fin m) (Fin m) ℝ) := rfl
    have hB0 : P.toGeneral.B₀ = P.B₀ := rfl
    rw [hdeg, ← htr]
    simp_rw [hres, he_fst, he_cov]
    rw [hB0]
    have hlhs :
        ∀ a1 a2 a3 a4 a5 a6 a7 : ℝ,
          a1 * a2 * a3 * a4 * a5 * a6 * a7 =
            (a1 * a2 * a3) * (a5 * a6) * (a4 * a7) := fun _ _ _ _ _ _ _ ↦ by ring
    change _ * _ * _ * _ * _ * _ * _ = _
    rw [hlhs, hexpA, hexp_pri]
    ring
  · have hcov' : ¬ ((e z).2 : Matrix (Fin m) (Fin m) ℝ).PosDef := hcov
    dsimp only [classicalXYUnnormalizedDensityReal]
    rw [ite_eq_right hcov, generalUnnormalizedDensityReal_of_not_posDef P.toGeneral hcov',
      mul_zero]

/-- Exact normalized posterior pushforward identity for Corollary 4 (`main.tex:951–984`). -/
theorem classicalXYPosterior_eq_map_generalPosterior (P : ClassicalXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) :
    classicalXYPosterior P =
      (generalPosterior P.toGeneral).map
        ((xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m))) := by
  let e : XYSpace n p m q ≃ᵐ EIVSpace n p m (n + q) :=
    (xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m))
  let rem : ℝ := Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
    (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
      ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
      ⟪classicalXYCompletedMean P i,
        ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXYCompletedMean P i)⟫_ℝ))
  have hrem_pos : 0 < rem := Real.exp_pos _
  have hden : ∀ z : XYSpace n p m q,
      ENNReal.ofReal (classicalXYUnnormalizedDensityReal P z) =
        ENNReal.ofReal rem * generalUnnormalizedDensity P.toGeneral (e z) := fun z ↦ by
    rw [generalUnnormalizedDensity_def,
      classicalXYUnnormalizedDensityReal_eq_mul P hU hJ₀ hV hK z,
      ENNReal.ofReal_mul hrem_pos.le]
  have hZ : (∫⁻ w, ENNReal.ofReal (classicalXYUnnormalizedDensityReal P w) ∂xyRefMeasure m n p q) =
      ENNReal.ofReal rem * generalNormalizingConst P.toGeneral := by
    simp_rw [hden]
    have hmeas_e : Measurable fun w : XYSpace n p m q ↦
        generalUnnormalizedDensity P.toGeneral (e w) :=
      (measurable_generalUnnormalizedDensity P.toGeneral).comp e.measurable
    rw [lintegral_const_mul _ hmeas_e]
    have hlint := (measurePreserving_xySpaceEquiv n p m q).lintegral_comp_emb
      e.measurableEmbedding (generalUnnormalizedDensity P.toGeneral)
    rw [generalNormalizingConst_def]
    exact congrArg (ENNReal.ofReal rem * ·) hlint
  have hrem_ne0 : ENNReal.ofReal rem ≠ 0 := (ENNReal.ofReal_pos.mpr hrem_pos).ne'
  have hrem_ne_top : ENNReal.ofReal rem ≠ ⊤ := ENNReal.ofReal_ne_top
  have he_symm : (e.symm : EIVSpace n p m (n + q) → XYSpace n p m q) =
      (xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m)) :=
    funext fun _ ↦ rfl
  rw [classicalXYPosterior, generalPosterior_def, hZ, ← he_symm,
    e.symm.map_withDensity, ((measurePreserving_xySpaceEquiv n p m q).symm e).map_eq]
  congr 1 with z
  rw [MeasurableEquiv.symm_symm, hden z,
    ENNReal.mul_inv (Or.inl hrem_ne0) (Or.inl hrem_ne_top)]
  calc ((ENNReal.ofReal rem)⁻¹ * (generalNormalizingConst P.toGeneral)⁻¹) *
        (ENNReal.ofReal rem * generalUnnormalizedDensity P.toGeneral (e z))
      = ((ENNReal.ofReal rem)⁻¹ * ENNReal.ofReal rem) *
          ((generalNormalizingConst P.toGeneral)⁻¹ *
            generalUnnormalizedDensity P.toGeneral (e z)) := by ring
    _ = (generalNormalizingConst P.toGeneral)⁻¹ *
          generalUnnormalizedDensity P.toGeneral (e z) := by
        rw [ENNReal.inv_mul_cancel hrem_ne0 hrem_ne_top, one_mul]

/-- Step 3 covariance `K'''_{n, i, t} = (B Σ⁻¹ Bᵀ + V_i⁻¹ + K_i⁻¹)⁻¹` (repaired from
`main.tex:1019`; see `Erratum 2`). -/
def classicalXYStep3Cov (P : ClassicalXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta νθβ.2)ᵀ +
    (P.V i)⁻¹ + (P.K i)⁻¹)⁻¹

theorem classicalXYStep3Cov_def (P : ClassicalXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) :
    classicalXYStep3Cov P νθβ cov i =
      (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta νθβ.2)ᵀ +
        (P.V i)⁻¹ + (P.K i)⁻¹)⁻¹ := rfl

/-- Step 3 mean `k'''_{n, i, t}` (`main.tex:1021–1024`). -/
def classicalXYStep3Mean (P : ClassicalXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) : EuclideanSpace ℝ (Fin p) :=
  (classicalXYStep3Cov P νθβ cov i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i) +
      (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (νθβ.1 i - (extractTheta νθβ.2)ᵀ *ᵥ P.Z i)))

/-- Measurability of `classicalXYStep3Cov P` in `((V_lat, θβ), Σ)`. -/
@[fun_prop]
lemma measurable_classicalXYStep3Cov (P : ClassicalXYRegression m n p q) (i : Fin n) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      classicalXYStep3Cov P y.1 y.2 i := by
  simpa only [classicalXYStep3Cov, add_assoc] using
    measurable_xyStep3Cov_aux n m p q ((P.V i)⁻¹ + (P.K i)⁻¹)

/-- Measurability of `classicalXYStep3Mean P` in `((V_lat, θβ), Σ)`. -/
@[fun_prop]
lemma measurable_classicalXYStep3Mean (P : ClassicalXYRegression m n p q) (i : Fin n) :
    Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      classicalXYStep3Mean P y.1 y.2 i :=
  measurable_xyStep3Mean_aux P.Z i
    ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i))
    (measurable_classicalXYStep3Cov P i)

private lemma classicalXYStep3Cov_eq (P : ClassicalXYRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) :
    classicalXYStep3Cov P νθβ cov i =
      step3Cov P.toGeneral (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i := by
  rcases νθβ with ⟨V_lat, θβ⟩
  have hB : extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))) =
      extractBeta θβ := by
    ext l k'
    simp only [extractBeta_apply, xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
  have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
  have hinv : (P.toGeneral.D i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
    Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit
  rw [classicalXYStep3Cov, step3Cov_def, hB, hinv, add_assoc]

private lemma classicalXYStep3Mean_eq (P : ClassicalXYRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) :
    classicalXYStep3Mean P νθβ cov i =
      step3Mean P.toGeneral (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i := by
  rcases νθβ with ⟨V_lat, θβ⟩
  have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
  let _ : Invertible ((P.V i)⁻¹ + (P.K i)⁻¹) := hVK.isUnit.invertible
  have hmul : (((P.V i)⁻¹ + (P.K i)⁻¹) * ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹).toEuclideanLin
      ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i)) =
      (P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i) := by
    rw [Matrix.mul_inv_of_invertible, Matrix.toLpLin_one, LinearMap.id_apply]
  have hrhs : (P.toGeneral.D i)⁻¹.toEuclideanLin (P.toGeneral.d i) =
      (P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i) := by
    change ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹⁻¹.toEuclideanLin
      (((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹.toEuclideanLin
        ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i))) = _
    rw [Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit]
    calc ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin
          (((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹.toEuclideanLin
            ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i)))
        = (((P.V i)⁻¹ + (P.K i)⁻¹) * ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹).toEuclideanLin
            ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i)) := by
          ext l
          simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = _ := hmul
  have hres0 := xy_residual_eq P.Z 0 V_lat θβ P.toGeneral rfl rfl i
  have hB : extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))) =
      extractBeta θβ := by
    ext l k'
    simp only [extractBeta_apply, xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
  have hsub : P.toGeneral.R i -
      (extractTheta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ
        P.toGeneral.M i =
      V_lat i - (extractTheta θβ)ᵀ *ᵥ P.Z i := by
    have h0 : (extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ
        (0 : Matrix (Fin n) (Fin p) ℝ) i = 0 := by
      change _ *ᵥ (0 : Fin p → ℝ) = 0
      exact Matrix.mulVec_zero _
    have h0' : (extractBeta θβ)ᵀ *ᵥ (0 : Matrix (Fin n) (Fin p) ℝ) i = 0 := by
      change _ *ᵥ (0 : Fin p → ℝ) = 0
      exact Matrix.mulVec_zero _
    simpa only [h0, h0', sub_zero] using hres0
  rw [classicalXYStep3Mean, classicalXYStep3Cov_eq P hV hK, step3Mean_def, step3Rhs_def, hrhs, hB,
    hsub]

/-- Direct 3-variable deterministic scan Gibbs sampler for classical feature-and-response-error EIV
regression (`main.tex:987–1025`, with Step 3 corrected per `Erratum 2`). -/
def classicalXYGibbsKernel (P : ClassicalXYRegression m n p q) :
    Kernel (XYSpace n p m q) (XYSpace n p m q) :=
  xyGibbsKernel P.a₀ P.B₀ P.j₀ P.J₀ P.U P.Y P.Z
    (classicalXYStep3Mean P) (classicalXYStep3Cov P)
    (measurable_classicalXYStep3Mean P) (measurable_classicalXYStep3Cov P)

/-- Kernel conjugation between `classicalXYGibbsKernel P` and `gibbsKernel P.toGeneral`. -/
lemma classicalXYGibbsKernel_eq_map (P : ClassicalXYRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hU : ∀ i, (P.U i).PosDef)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (z : XYSpace n p m q) :
    classicalXYGibbsKernel P z =
      (gibbsKernel P.toGeneral (xyFirstCoordEquiv n p m q z.1, z.2)).map
        ((xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m))) :=
  xy_gibbs_conjugation P.toGeneral P.a₀ P.B₀ P.j₀ P.J₀ P.U P.Y P.Z
    hB₀ ha₀ hU hJ₀ rfl rfl rfl rfl rfl rfl
    (classicalXYStep3Mean P) (classicalXYStep3Cov P)
    (measurable_classicalXYStep3Mean P) (measurable_classicalXYStep3Cov P)
    (fun νθβ cov i _ ↦ classicalXYStep3Cov_eq P hV hK νθβ cov i)
    (fun νθβ cov i _ ↦ classicalXYStep3Mean_eq P hV hK νθβ cov i) z

/-- Drift function `V(A, ν, θ, β)` for classical feature-and-response-error EIV regression. -/
def classicalXYDriftV (P : ClassicalXYRegression m n p q) (x : XYFirstCoord n p m q) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
      ⟪extractRow x.1 i - classicalXYCompletedMean P i,
        ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin
          (extractRow x.1 i - classicalXYCompletedMean P i)⟫_ℝ +
    (1 / 2 : ℝ) * ((∑ i : Fin n, x.2.1 i ⬝ᵥ ((P.U i)⁻¹ *ᵥ x.2.1 i)) +
      ⟪x.2.2, P.J₀⁻¹.toEuclideanLin x.2.2⟫_ℝ)

/-- Equality between `classicalXYDriftV P` and `driftV P.toGeneral` across
`xyFirstCoordEquiv`. -/
lemma classicalXYDriftV_eq (P : ClassicalXYRegression m n p q)
    (hU : ∀ i, (P.U i).PosDef) (hJ₀ : P.J₀.PosDef)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) (x : XYFirstCoord n p m q) :
    classicalXYDriftV P x = driftV P.toGeneral (xyFirstCoordEquiv n p m q x) := by
  have hquad := xy_prior_quadForm_eq P.U P.J₀ hU hJ₀ 0 x.2.1 0 x.2.2
  have hzero : xyRawToGen m n q p (xyPairToRaw m n q p (0, 0)) = 0 := by
    ext u
    rcases u with ⟨k, r⟩ | ⟨k, l⟩
    · rw [xyRawToGen_apply, PiLp.zero_apply]
      cases h : finSumFinEquiv.symm r with
      | inl i =>
        have hr : r = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k, r)) = Sum.inl (k, i) := by
          rw [hr, ← xyIndexEquiv_inl, Equiv.symm_apply_apply]
        rw [heq, xyPairToRaw_apply_inl]
        rfl
      | inr j =>
        have hr : r = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k, r)) = Sum.inr (Sum.inl (k, j)) := by
          rw [hr, ← xyIndexEquiv_inr_inl, Equiv.symm_apply_apply]
        rw [heq, xyPairToRaw_apply_inr]
        rfl
    · rw [xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
      rfl
  have h0_row : ∀ i : Fin n, x.2.1 i - (0 : Matrix (Fin n) (Fin m) ℝ) i = x.2.1 i := fun i ↦ by
    change x.2.1 i - (0 : Fin m → ℝ) = x.2.1 i
    exact sub_zero _
  have hpair : (x.2.1, x.2.2) = x.2 := rfl
  dsimp only at hquad
  rw [hzero] at hquad
  simp only [sub_zero] at hquad
  simp_rw [h0_row, hpair] at hquad
  rw [classicalXYDriftV, driftV_def, xyFirstCoordEquiv_apply]
  dsimp only [ClassicalXYRegression.toGeneral] at hquad ⊢
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
    have hinv : (classicalXYCompletedCov P i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
      Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit
    rw [hinv]
  · congr 1
    exact hquad.symm

/-- **Corollary 4 (`main.tex:1027–1029`)**: under `B₀, J₀, U_i, V_i, K_i` positive definite and
`(m : ℝ) - 1 < n + a₀`, the 3-variable deterministic scan Gibbs sampler `classicalXYGibbsKernel P`
targeting `classicalXYPosterior P` is `classicalXYDriftV P`-weighted and total-variation
geometrically ergodic. -/
theorem corollary4_classical_xy (P : ClassicalXYRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hU : ∀ i, (P.U i).PosDef)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsProbabilityMeasure (classicalXYPosterior P) ∧
      ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
        Integrable (fun z : XYSpace n p m q ↦ classicalXYDriftV P z.1)
          (classicalXYPosterior P) ∧
        ∫ z : XYSpace n p m q, classicalXYDriftV P z.1 ∂(classicalXYPosterior P) ≤
          generalDriftBound P.toGeneral ∧
        (∀ (π' : Measure (XYSpace n p m q)) [IsProbabilityMeasure π'],
          (classicalXYGibbsKernel P).Invariant π' → π' = classicalXYPosterior P) ∧
        ∀ (t : ℕ) (x : XYFirstCoord n p m q) (cov : SymMat m),
          weightedTVDist (fun u : XYSpace n p m q ↦ 1 + M₀ * classicalXYDriftV P u.1)
              (((classicalXYGibbsKernel P) ^ t) (x, cov)) (classicalXYPosterior P) ≤
            (2 + M₀ * classicalXYDriftV P x +
              M₀ * ∫ z, classicalXYDriftV P z.1 ∂(classicalXYPosterior P)) * ρ ^ t ∧
          tvDist (((classicalXYGibbsKernel P) ^ t) (x, cov)) (classicalXYPosterior P) ≤
            (2 + M₀ * classicalXYDriftV P x +
              M₀ * ∫ z, classicalXYDriftV P z.1 ∂(classicalXYPosterior P)) * ρ ^ t ∧
          ∀ (φ : XYSpace n p m q → ℝ), Measurable φ →
            (∀ u, |φ u| ≤ 1 + M₀ * classicalXYDriftV P u.1) →
            Integrable φ (((classicalXYGibbsKernel P) ^ t) (x, cov)) ∧
              Integrable φ (classicalXYPosterior P) ∧
              |∫ u, φ u ∂(((classicalXYGibbsKernel P) ^ t) (x, cov)) -
                  ∫ v, φ v ∂(classicalXYPosterior P)| ≤
                (2 + M₀ * classicalXYDriftV P x +
                  M₀ * ∫ z, classicalXYDriftV P z.1 ∂(classicalXYPosterior P)) * ρ ^ t := by
  have hC₀ : P.toGeneral.C₀.PosDef :=
    (posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀).submatrix
      (xyIndexEquiv m n q p).symm.injective
  have hD_pd : ∀ i, (P.toGeneral.D i).PosDef := fun i ↦
    posDef_classicalXYCompletedCov P hV hK i
  exact transfer_ge_equiv P.toGeneral hB₀ hC₀ hD_pd ha₀
    (xyFirstCoordEquiv n p m q) (classicalXYGibbsKernel P) (classicalXYPosterior P)
    (classicalXYDriftV P)
    (classicalXYGibbsKernel_eq_map P hB₀ hJ₀ hU hV hK ha₀)
    (classicalXYPosterior_eq_map_generalPosterior P hU hJ₀ hV hK)
    (classicalXYDriftV_eq P hU hJ₀ hV hK)

end Corollary4

/-! ### 3. Joint Non-Degenerate Intended-Domain Witness (`m = n = p = q = 2`) -/

section Witness

/-- Non-diagonal symmetric positive-definite witness covariance matrix `I + 11ᵀ`. -/
def witnessSPD (ι : Type*) [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) + Matrix.of fun _ _ ↦ 1

private lemma posDef_witnessSPD (ι : Type*) [Finite ι] [DecidableEq ι] :
    (witnessSPD ι).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, witnessSPD, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one]
    ext i j
    simp
  · simp only [star_trivial]
    have hmul : v ⬝ᵥ (witnessSPD ι) *ᵥ v = (∑ i : ι, (v i) ^ 2) + (∑ i : ι, v i) ^ 2 := by
      simp only [witnessSPD, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      congr 1
      · simp [dotProduct, sq]
      · rw [sq, Finset.sum_mul]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Finset.mul_sum]
    rw [hmul]
    have hpos : 0 < ∑ i : ι, (v i) ^ 2 := by
      have hex : ∃ i : ι, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    linarith [sq_nonneg (∑ i : ι, v i)]

/-- Concrete non-degenerate `2 × 2` regression instance with non-diagonal SPD covariances
`I + 11ᵀ` (`witnessSPD (Fin 2) 0 1 ≠ 0`), `a₀ = 2 ≥ m`, and nonzero data, jointly verifying
posterior propriety and geometric ergodicity in Theorem 1 and Corollaries 1–4. -/
theorem witness_intended_domain_jointly_valid :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 fun j ↦ (i : ℝ) + (j : ℝ) + 1
    let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 fun j ↦ 2 * (i : ℝ) - (j : ℝ) + 1
    let j₀ : EuclideanSpace ℝ (ThetaBetaIndex 2 2 2) := WithLp.toLp 2 fun _ ↦ 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i l ↦ (i : ℝ) + 2 * (l : ℝ) + 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i : ℝ) * (j : ℝ) + 1
    let Pgen : GeneralEIVRegression 2 2 2 2 :=
      { a₀ := 2, B₀ := witnessSPD (Fin 2), c₀ := j₀, C₀ := witnessSPD _,
        d := X, D := fun _ ↦ witnessSPD (Fin 2), R := Y, M := Z }
    let P1 : BerksonXRegression 2 2 2 2 :=
      { a₀ := 2, B₀ := witnessSPD (Fin 2), j₀ := j₀, J₀ := witnessSPD _,
        X := X, V := fun _ ↦ witnessSPD (Fin 2), Y := Y, Z := Z }
    let P2 : ClassicalXRegression 2 2 2 2 :=
      { a₀ := 2, B₀ := witnessSPD (Fin 2), j₀ := j₀, J₀ := witnessSPD _,
        X := X, V := fun _ ↦ witnessSPD (Fin 2), k := k, K := fun _ ↦ witnessSPD (Fin 2),
        Y := Y, Z := Z }
    let P3 : BerksonXYRegression 2 2 2 2 :=
      { a₀ := 2, B₀ := witnessSPD (Fin 2), j₀ := j₀, J₀ := witnessSPD _,
        X := X, V := fun _ ↦ witnessSPD (Fin 2), Y := Y, U := fun _ ↦ witnessSPD (Fin 2),
        Z := Z }
    let P4 : ClassicalXYRegression 2 2 2 2 :=
      { a₀ := 2, B₀ := witnessSPD (Fin 2), j₀ := j₀, J₀ := witnessSPD _,
        X := X, V := fun _ ↦ witnessSPD (Fin 2), k := k, K := fun _ ↦ witnessSPD (Fin 2),
        Y := Y, U := fun _ ↦ witnessSPD (Fin 2), Z := Z }
    ((witnessSPD (Fin 2)).PosDef ∧ witnessSPD (Fin 2) 0 1 ≠ 0) ∧
      (IsProbabilityMeasure (generalPosterior Pgen) ∧
        ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
          ∀ (t : ℕ) (x : EIVFirstCoord 2 2 2 2) (cov : SymMat 2),
            weightedTVDist (fun u ↦ 1 + M₀ * driftV Pgen u.1)
                (((gibbsKernel Pgen) ^ t) (x, cov)) (generalPosterior Pgen) ≤
              (2 + M₀ * driftV Pgen x +
                M₀ * ∫ z, driftV Pgen z.1 ∂(generalPosterior Pgen)) * ρ ^ t) ∧
      (IsProbabilityMeasure (berksonXPosterior P1) ∧
        ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
          ∀ (t : ℕ) (x : EIVFirstCoord 2 2 2 2) (cov : SymMat 2),
            tvDist (((berksonXGibbsKernel P1) ^ t) (x, cov)) (berksonXPosterior P1) ≤
              (2 + M₀ * berksonXDriftV P1 x +
                M₀ * ∫ z, berksonXDriftV P1 z.1 ∂(berksonXPosterior P1)) * ρ ^ t) ∧
      (IsProbabilityMeasure (classicalXPosterior P2) ∧
        ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
          ∀ (t : ℕ) (x : EIVFirstCoord 2 2 2 2) (cov : SymMat 2),
            tvDist (((classicalXGibbsKernel P2) ^ t) (x, cov)) (classicalXPosterior P2) ≤
              (2 + M₀ * classicalXDriftV P2 x +
                M₀ * ∫ z, classicalXDriftV P2 z.1 ∂(classicalXPosterior P2)) * ρ ^ t) ∧
      (IsProbabilityMeasure (berksonXYPosterior P3) ∧
        ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
          ∀ (t : ℕ) (x : XYFirstCoord 2 2 2 2) (cov : SymMat 2),
            tvDist (((berksonXYGibbsKernel P3) ^ t) (x, cov)) (berksonXYPosterior P3) ≤
              (2 + M₀ * berksonXYDriftV P3 x +
                M₀ * ∫ z, berksonXYDriftV P3 z.1 ∂(berksonXYPosterior P3)) * ρ ^ t) ∧
      (IsProbabilityMeasure (classicalXYPosterior P4) ∧
        ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
          ∀ (t : ℕ) (x : XYFirstCoord 2 2 2 2) (cov : SymMat 2),
            tvDist (((classicalXYGibbsKernel P4) ^ t) (x, cov)) (classicalXYPosterior P4) ≤
              (2 + M₀ * classicalXYDriftV P4 x +
                M₀ * ∫ z, classicalXYDriftV P4 z.1 ∂(classicalXYPosterior P4)) * ρ ^ t) := by
  intro X k j₀ Y Z Pgen P1 P2 P3 P4
  have hB : (witnessSPD (Fin 2)).PosDef := posDef_witnessSPD (Fin 2)
  have hB01 : witnessSPD (Fin 2) 0 1 ≠ 0 := by simp [witnessSPD]
  have hJ : (witnessSPD (ThetaBetaIndex 2 2 2)).PosDef := posDef_witnessSPD _
  have ha : ((2 : ℕ) : ℝ) - 1 < ((2 : ℕ) : ℝ) + (2 : ℝ) := by norm_num
  obtain ⟨ρ0, M0, hρ0_pos, hρ0_lt, hM0, -, -, -, hconv0⟩ :=
    theorem_ge Pgen hB hJ (fun _ ↦ hB) ha
  obtain ⟨hp1, ρ1, M1, hρ1_pos, hρ1_lt, hM1, -, -, -, hconv1⟩ :=
    corollary1_berkson_x P1 hB hJ (fun _ ↦ hB) ha
  obtain ⟨hp2, ρ2, M2, hρ2_pos, hρ2_lt, hM2, -, -, -, hconv2⟩ :=
    corollary2_classical_x P2 hB hJ (fun _ ↦ hB) (fun _ ↦ hB) ha
  obtain ⟨hp3, ρ3, M3, hρ3_pos, hρ3_lt, hM3, -, -, -, hconv3⟩ :=
    corollary3_berkson_xy P3 hB hJ (fun _ ↦ hB) (fun _ ↦ hB) ha
  obtain ⟨hp4, ρ4, M4, hρ4_pos, hρ4_lt, hM4, -, -, -, hconv4⟩ :=
    corollary4_classical_xy P4 hB hJ (fun _ ↦ hB) (fun _ ↦ hB) (fun _ ↦ hB) ha
  exact ⟨⟨hB, hB01⟩,
    ⟨isProbabilityMeasure_generalPosterior Pgen hB hJ (fun _ ↦ hB) ha,
      ρ0, M0, hρ0_pos, hρ0_lt, hM0, fun t x cov ↦ (hconv0 t x cov).1⟩,
    ⟨hp1, ρ1, M1, hρ1_pos, hρ1_lt, hM1, fun t x cov ↦ (hconv1 t x cov).2.1⟩,
    ⟨hp2, ρ2, M2, hρ2_pos, hρ2_lt, hM2, fun t x cov ↦ (hconv2 t x cov).2.1⟩,
    ⟨hp3, ρ3, M3, hρ3_pos, hρ3_lt, hM3, fun t x cov ↦ (hconv3 t x cov).2.1⟩,
    ⟨hp4, ρ4, M4, hρ4_pos, hρ4_lt, hM4, fun t x cov ↦ (hconv4 t x cov).2.1⟩⟩

end Witness

end Papers.arxiv_2209_08301
