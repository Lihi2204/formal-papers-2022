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

public import Papers.arxiv_2209_08301.GeometricErgodicity

/-!
# Geometric Ergodicity Corollaries for EIV Regression with Feature Errors

Formalizes Section 2.1 (`main.tex:665–838`) of `arXiv:2209.08301`, embedding the two Bayesian
multivariate error-in-variables regression models with feature errors into `GeneralEIVRegression`
and deducing geometric ergodicity of their explicit 3-variable deterministic scan Gibbs samplers
from `theorem_ge`:

1. **Shared transfer helpers**: `complete_square_two_quadForms`, `inv_submatrix_equiv`,
   `quadForm_submatrix_equiv`, and `transfer_ge_equiv`.
2. **Corollary 1 (`corollary1_berkson_x`)**: errors in the features `X` with Berkson errors
   (`\eqref{eq:EIV_regression_model_X}`).
3. **Corollary 2 (`corollary2_classical_x`)**: errors in the features `X` with classical errors
   and conjugate Gaussian prior `A_i ~ N_p(k_i, K_i)`.

## Main declarations

* `Papers.arxiv_2209_08301.transfer_ge_equiv`,
  `Papers.arxiv_2209_08301.complete_square_two_quadForms`,
  `Papers.arxiv_2209_08301.inv_submatrix_equiv`,
  `Papers.arxiv_2209_08301.quadForm_submatrix_equiv`: shared algebraic and measurable-equivalence
  transfer infrastructure for all four corollaries.
* `Papers.arxiv_2209_08301.BerksonXRegression`, `Papers.arxiv_2209_08301.berksonXPosterior`,
  `Papers.arxiv_2209_08301.berksonXGibbsKernel`,
  `Papers.arxiv_2209_08301.corollary1_berkson_x`: Berkson feature-error model and Corollary 1.
* `Papers.arxiv_2209_08301.ClassicalXRegression`, `Papers.arxiv_2209_08301.classicalXPosterior`,
  `Papers.arxiv_2209_08301.classicalXGibbsKernel`,
  `Papers.arxiv_2209_08301.corollary2_classical_x`: classical feature-error model and
  Corollary 2.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2.1 (`main.tex:665–838`).

## Formalization notes

Both corollaries require the sharp inverse-Wishart degree hypothesis `(m : ℝ) - 1 < n + a₀`
(`Erratum 1`); see `Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

/-! ### 1. Shared Algebraic and Equivalence Transfer Helpers -/

section SharedHelpers

private lemma toEuclideanLin_mul_vec {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hh : M.IsHermitian := (Matrix.conjTranspose_eq_transpose_of_trivial M).trans hM
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hh
  exact (real_inner_comm _ _).trans (hsym v u)

private lemma inner_toLp_ofLp_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Completing the square for the sum of two positive-definite quadratic forms. -/
lemma complete_square_two_quadForms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P₁ P₂ : Matrix ι ι ℝ} (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef)
    (d₁ d₂ a : EuclideanSpace ℝ ι) :
    let P := P₁ + P₂
    let k' := P⁻¹.toEuclideanLin (P₁.toEuclideanLin d₁ + P₂.toEuclideanLin d₂)
    ⟪a - d₁, P₁.toEuclideanLin (a - d₁)⟫_ℝ + ⟪a - d₂, P₂.toEuclideanLin (a - d₂)⟫_ℝ =
      ⟪a - k', P.toEuclideanLin (a - k')⟫_ℝ +
        (⟪d₁, P₁.toEuclideanLin d₁⟫_ℝ + ⟪d₂, P₂.toEuclideanLin d₂⟫_ℝ -
          ⟪k', P.toEuclideanLin k'⟫_ℝ) := by
  intro P k'
  have hP : P.PosDef := hP₁.add hP₂
  let _ : Invertible P := hP.isUnit.invertible
  have hPk' : P.toEuclideanLin k' = P₁.toEuclideanLin d₁ + P₂.toEuclideanLin d₂ := by
    dsimp only [k']
    rw [← toEuclideanLin_mul_vec, Matrix.mul_inv_of_invertible, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hP_lin : ∀ u : EuclideanSpace ℝ ι,
      P.toEuclideanLin u = P₁.toEuclideanLin u + P₂.toEuclideanLin u := fun u ↦ by
    ext l; simp [P, Matrix.toLpLin_apply]
  have hs1 : ⟪d₁, P₁.toEuclideanLin a⟫_ℝ = ⟪a, P₁.toEuclideanLin d₁⟫_ℝ :=
    inner_toEuclideanLin_symm hP₁.isHermitian.isSymm d₁ a
  have hs2 : ⟪d₂, P₂.toEuclideanLin a⟫_ℝ = ⟪a, P₂.toEuclideanLin d₂⟫_ℝ :=
    inner_toEuclideanLin_symm hP₂.isHermitian.isSymm d₂ a
  have hsk : ⟪k', P.toEuclideanLin a⟫_ℝ = ⟪a, P.toEuclideanLin k'⟫_ℝ :=
    inner_toEuclideanLin_symm hP.isHermitian.isSymm k' a
  rw [map_sub, map_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_left, inner_sub_right, inner_sub_right,
    hs1, hs2, hsk, hP_lin a, inner_add_right, hPk', inner_add_right]
  ring

/-- Matrix inversion commutes with congruence reindexing along an equivalence. -/
lemma inv_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {M : Matrix β β ℝ} (hM : M.PosDef) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  let _ : Invertible M := hM.isUnit.invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, Matrix.mul_inv_of_invertible,
    Matrix.submatrix_one_equiv]

/-- Quadratic forms are preserved under simultaneous reindexing of the matrix and vector. -/
lemma quadForm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ)
    (v : EuclideanSpace ℝ α) (w : EuclideanSpace ℝ β) (hw : ∀ a, w (e a) = v a) :
    ⟪v, (M.submatrix e e).toEuclideanLin v⟫_ℝ = ⟪w, M.toEuclideanLin w⟫_ℝ := by
  rw [inner_toLp_ofLp_eq_dotProduct, inner_toLp_ofLp_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hw a]
  congr 1
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun a' _ ↦ by rw [hw a']

/-- Transfers geometric ergodicity (`weightedTVDist`, `tvDist`, and observable bounds),
invariant-measure uniqueness, and drift integrability from `generalPosterior P` / `gibbsKernel P`
across a measurable state-space equivalence. -/
lemma transfer_ge_equiv {S₁ : Type*} [MeasurableSpace S₁]
    (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀)
    (e₁ : S₁ ≃ᵐ EIVFirstCoord n p m q)
    (κ : Kernel (S₁ × SymMat m) (S₁ × SymMat m))
    (πm : Measure (S₁ × SymMat m))
    (V : S₁ → ℝ)
    (hκ : ∀ z, κ z =
      (gibbsKernel P (e₁ z.1, z.2)).map (e₁.symm.prodCongr (MeasurableEquiv.refl (SymMat m))))
    (hπ : πm = (generalPosterior P).map (e₁.symm.prodCongr (MeasurableEquiv.refl (SymMat m))))
    (hV : ∀ x, V x = driftV P (e₁ x)) :
    IsProbabilityMeasure πm ∧
      ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
        Integrable (fun z : S₁ × SymMat m ↦ V z.1) πm ∧
        ∫ z : S₁ × SymMat m, V z.1 ∂πm ≤ generalDriftBound P ∧
        (∀ (π' : Measure (S₁ × SymMat m)) [IsProbabilityMeasure π'],
          κ.Invariant π' → π' = πm) ∧
        ∀ (t : ℕ) (x : S₁) (cov : SymMat m),
          weightedTVDist (fun u : S₁ × SymMat m ↦ 1 + M₀ * V u.1)
              ((κ ^ t) (x, cov)) πm ≤
            (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t ∧
          tvDist ((κ ^ t) (x, cov)) πm ≤
            (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t ∧
          ∀ (φ : S₁ × SymMat m → ℝ), Measurable φ →
            (∀ u, |φ u| ≤ 1 + M₀ * V u.1) →
            Integrable φ ((κ ^ t) (x, cov)) ∧
              Integrable φ πm ∧
              |∫ u, φ u ∂((κ ^ t) (x, cov)) - ∫ v, φ v ∂πm| ≤
                (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t := by
  let e : (S₁ × SymMat m) ≃ᵐ EIVSpace n p m q := e₁.prodCongr (MeasurableEquiv.refl (SymMat m))
  have he_symm : (e₁.symm.prodCongr (MeasurableEquiv.refl (SymMat m)) :
      EIVSpace n p m q → S₁ × SymMat m) = e.symm := funext fun _ ↦ rfl
  have he_symm_fst : ∀ w : EIVSpace n p m q, e₁ (e.symm w).1 = w.1 := fun w ↦ by
    change e₁ (e₁.symm w.1) = w.1
    exact e₁.apply_symm_apply w.1
  have := isMarkovKernel_gibbsKernel P hB₀ ha₀
  have := isProbabilityMeasure_generalPosterior P hB₀ hC₀ hD ha₀
  have hπ_prob : IsProbabilityMeasure πm := by
    rw [hπ]
    infer_instance
  refine ⟨hπ_prob, ?_⟩
  obtain ⟨ρ, M₀, hρ0, hρ1, hM₀, hV_int, hV_bd, huniq, hconv⟩ :=
    theorem_ge P hB₀ hC₀ hD ha₀
  have hV_eq_symm : (V ∘ Prod.fst) ∘ e.symm = fun w ↦ driftV P w.1 := by
    ext w
    rw [Function.comp_apply, Function.comp_apply, hV (e.symm w).1, he_symm_fst w]
  have hmV : Measurable V := by
    have hf : V = driftV P ∘ e₁ := funext hV
    rw [hf]
    exact (measurable_driftV P).comp e₁.measurable
  have hV_int_π : Integrable (fun z : S₁ × SymMat m ↦ V z.1) πm := by
    rw [hπ, he_symm]
    refine (integrable_map_measure (hmV.comp measurable_fst).aestronglyMeasurable
      e.symm.measurable.aemeasurable).mpr ?_
    rwa [hV_eq_symm]
  have hV_int_eq : ∫ z : S₁ × SymMat m, V z.1 ∂πm =
      ∫ w : EIVSpace n p m q, driftV P w.1 ∂(generalPosterior P) := by
    rw [hπ, he_symm]
    change ∫ z : S₁ × SymMat m, (V ∘ Prod.fst) z ∂(generalPosterior P).map e.symm = _
    rw [integral_map e.symm.measurable.aemeasurable
      (hmV.comp measurable_fst).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact congrFun hV_eq_symm w
  have hpow : ∀ t : ℕ, ∀ z : S₁ × SymMat m,
      (κ ^ t) z = ((gibbsKernel P ^ t) (e z)).map e.symm := fun t ↦ by
    induction t with
    | zero =>
      intro z
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply]
      rw [Measure.map_dirac' e.symm.measurable, e.symm_apply_apply]
    | succ t ih =>
      intro z
      have hκpow : (κ ^ (t + 1) : Kernel (S₁ × SymMat m) (S₁ × SymMat m)) = (κ ^ t) ∘ₖ κ := by
        simpa only [pow_one] using Kernel.pow_add κ t 1
      have hGpow : (gibbsKernel P ^ (t + 1) : Kernel (EIVSpace n p m q) (EIVSpace n p m q)) =
          (gibbsKernel P ^ t) ∘ₖ gibbsKernel P := by
        simpa only [pow_one] using Kernel.pow_add (gibbsKernel P) t 1
      ext s hs
      rw [hκpow, Kernel.comp_apply' _ _ _ hs,
        Measure.map_apply e.symm.measurable hs, hGpow,
        Kernel.comp_apply' _ _ _ (e.symm.measurable hs), hκ z, he_symm]
      rw [lintegral_map (Kernel.measurable_coe _ hs) e.symm.measurable]
      refine lintegral_congr fun w ↦ ?_
      rw [ih (e.symm w), Measure.map_apply e.symm.measurable hs, e.apply_symm_apply]
  have hκ_markov : IsMarkovKernel κ := ⟨fun z ↦ by rw [hκ z]; infer_instance⟩
  refine ⟨ρ, M₀, hρ0, hρ1, hM₀, hV_int_π, hV_int_eq.symm ▸ hV_bd, ?_, ?_⟩
  · intro π' hπ'_prob hπ'_inv
    have hmap_prob : IsProbabilityMeasure (π'.map e) := inferInstance
    have hmap_inv : (gibbsKernel P).Invariant (π'.map e) := by
      rw [Kernel.Invariant]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hs) e.measurable,
        Measure.map_apply e.measurable hs]
      have hκ_eq : ∫⁻ z, κ z (e ⁻¹' s) ∂π' = π' (e ⁻¹' s) := by
        have hinv := congrArg (fun ν ↦ ν (e ⁻¹' s)) hπ'_inv.def
        rw [Measure.bind_apply (e.measurable hs) (Kernel.aemeasurable _)] at hinv
        exact hinv
      rw [← hκ_eq]
      refine lintegral_congr fun z ↦ ?_
      rw [hκ z, he_symm, Measure.map_apply e.symm.measurable (e.measurable hs)]
      congr 1
      ext w
      simp [e]
    have heq := huniq (π'.map e) hmap_inv
    rw [← heq, he_symm, Measure.map_map e.symm.measurable e.measurable] at hπ
    simpa [e] using hπ.symm
  · intro t x cov
    have hV_nn_pt : ∀ u : S₁, 0 ≤ V u := fun u ↦ by
      rw [hV u]
      exact driftV_nonneg P hC₀ hD (e₁ u)
    have hV_nn : 0 ≤ ∫ z, V z.1 ∂πm := integral_nonneg fun z ↦ hV_nn_pt z.1
    have hVx_nn : 0 ≤ V x := hV_nn_pt x
    have hrhs_nn : 0 ≤ (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t :=
      mul_nonneg (by nlinarith) (pow_nonneg hρ0.le t)
    rcases hconv t (e₁ x) cov with ⟨-, -, hφ_ge⟩
    have hobs : ∀ (φ : S₁ × SymMat m → ℝ), Measurable φ →
        (∀ u, |φ u| ≤ 1 + M₀ * V u.1) →
        Integrable φ ((κ ^ t) (x, cov)) ∧
          Integrable φ πm ∧
          |∫ u, φ u ∂((κ ^ t) (x, cov)) - ∫ v, φ v ∂πm| ≤
            (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t := by
      intro φ hφm hφb
      let ψ : EIVSpace n p m q → ℝ := φ ∘ e.symm
      have hψm : Measurable ψ := hφm.comp e.symm.measurable
      have hψb : ∀ w, |ψ w| ≤ 1 + M₀ * driftV P w.1 := fun w ↦ by
        dsimp only [ψ]
        have heq := hφb (e.symm w)
        rwa [hV (e.symm w).1, he_symm_fst w] at heq
      rcases hφ_ge ψ hψm hψb with ⟨hψ_int_t, hψ_int_π, hψ_diff⟩
      have hφ_int_t : Integrable φ ((κ ^ t) (x, cov)) := by
        rw [hpow t (x, cov)]
        exact (integrable_map_measure hφm.aestronglyMeasurable
          e.symm.measurable.aemeasurable).mpr hψ_int_t
      have hφ_int_π : Integrable φ πm := by
        rw [hπ, he_symm]
        exact (integrable_map_measure hφm.aestronglyMeasurable
          e.symm.measurable.aemeasurable).mpr hψ_int_π
      have he_xcov : e (x, cov) = (e₁ x, cov) := rfl
      have hint_t : ∫ u, φ u ∂((κ ^ t) (x, cov)) =
          ∫ w, ψ w ∂((gibbsKernel P ^ t) (e₁ x, cov)) := by
        rw [hpow t (x, cov), he_xcov,
          integral_map e.symm.measurable.aemeasurable hφm.aestronglyMeasurable]
        rfl
      have hint_π : ∫ v, φ v ∂πm = ∫ w, ψ w ∂(generalPosterior P) := by
        rw [hπ, he_symm, integral_map e.symm.measurable.aemeasurable hφm.aestronglyMeasurable]
        rfl
      refine ⟨hφ_int_t, hφ_int_π, ?_⟩
      rw [hint_t, hint_π]
      simpa only [← hV x, ← hV_int_eq] using hψ_diff
    let W : S₁ × SymMat m → ℝ := fun u ↦ 1 + M₀ * V u.1
    have hmW : Measurable W := measurable_const.add ((hmV.comp measurable_fst).const_mul M₀)
    have hW1 : ∀ u, 1 ≤ W u := fun u ↦ by
      dsimp only [W]
      linarith [mul_nonneg hM₀.le (hV_nn_pt u.1)]
    have hWb : ∀ u, |W u| ≤ 1 + M₀ * V u.1 := fun u ↦ by
      rw [abs_of_nonneg (zero_le_one.trans (hW1 u))]
    rcases hobs W hmW hWb with ⟨hW_int_t, hW_int_π, -⟩
    have hw_le : weightedTVDist W ((κ ^ t) (x, cov)) πm ≤
        (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t :=
      (weightedTVDist_le_iff hW_int_t hW_int_π hrhs_nn).mpr
        fun φ hφm hφb ↦ (hobs φ hφm hφb).2.2
    have hpow_prob : IsProbabilityMeasure ((κ ^ t) (x, cov)) := by
      rw [hpow t (x, cov)]
      infer_instance
    have htv_le : tvDist ((κ ^ t) (x, cov)) πm ≤
        (2 + M₀ * V x + M₀ * ∫ z, V z.1 ∂πm) * ρ ^ t :=
      (tvDist_le_weightedTVDist hW1 hW_int_t hW_int_π).trans hw_le
    exact ⟨hw_le, htv_le, hobs⟩

end SharedHelpers

/-! ### 2. Corollary 1: Berkson Errors in Features (`main.tex:665–758`) -/

section Corollary1

/-- Hyperparameters and observed data `(a₀, B₀, j₀, J₀, X, V, Y, Z)` for Bayesian EIV linear
regression with Berkson feature errors (`\eqref{eq:EIV_regression_model_X}`, `main.tex:668–696`). -/
@[ext]
structure BerksonXRegression (m n p q : ℕ) where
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
  /-- Observed response matrix `Y ∈ ℝ^{n × m}`. -/
  Y : Matrix (Fin n) (Fin m) ℝ
  /-- Fixed known covariate matrix `Z ∈ ℝ^{n × q}`. -/
  Z : Matrix (Fin n) (Fin q) ℝ

/-- Embedding of `BerksonXRegression` into `GeneralEIVRegression` (`main.tex:695`). -/
def BerksonXRegression.toGeneral (P : BerksonXRegression m n p q) :
    GeneralEIVRegression m n p q where
  a₀ := P.a₀
  B₀ := P.B₀
  c₀ := P.j₀
  C₀ := P.J₀
  d := P.X
  D := P.V
  R := P.Y
  M := P.Z

/-- Real-valued unnormalized posterior density `\pi_n(A, θ, β, Σ)` for Berkson feature-error
regression (`main.tex:671–694`). -/
def berksonXUnnormalizedDensityReal (P : BerksonXRegression m n p q)
    (z : EIVSpace n p m q) : ℝ := by
  classical
  exact
    let A := z.1.1
    let θβ := z.1.2
    let cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    if cov.PosDef then
      cov.det ^ (-((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
            (cov⁻¹ *ᵥ (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.X i,
            (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.X i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.j₀, P.J₀⁻¹.toEuclideanLin (θβ - P.j₀)⟫_ℝ)
    else 0

/-- Normalized posterior probability measure `\Pi_n` for Berkson feature-error regression. -/
def berksonXPosterior (P : BerksonXRegression m n p q) : Measure (EIVSpace n p m q) :=
  (generalRefMeasure m n p q).withDensity fun z ↦
    (∫⁻ w, ENNReal.ofReal (berksonXUnnormalizedDensityReal P w)
      ∂generalRefMeasure m n p q)⁻¹ *
      ENNReal.ofReal (berksonXUnnormalizedDensityReal P z)

theorem berksonXUnnormalizedDensityReal_eq (P : BerksonXRegression m n p q)
    (z : EIVSpace n p m q) :
    berksonXUnnormalizedDensityReal P z =
      generalUnnormalizedDensityReal P.toGeneral z := by
  classical
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · dsimp only [berksonXUnnormalizedDensityReal]
    rw [ite_eq_left hcov, generalUnnormalizedDensityReal_of_posDef P.toGeneral hcov]
    have htr := sum_residual_quadForm_eq_trace P.toGeneral z.1.1 z.1.2 z.2
    have hexp : -((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2 =
        -((n : ℝ) + P.toGeneral.a₀ + 1 + (m : ℝ)) / 2 := by
      simp only [BerksonXRegression.toGeneral]; ring
    rw [hexp, ← htr]
    rfl
  · dsimp only [berksonXUnnormalizedDensityReal]
    rw [ite_eq_right hcov, generalUnnormalizedDensityReal_of_not_posDef P.toGeneral hcov]

/-- Exact posterior identity for Berkson feature-error regression (`main.tex:695`). -/
theorem berksonXPosterior_eq_generalPosterior (P : BerksonXRegression m n p q) :
    berksonXPosterior P = generalPosterior P.toGeneral := by
  have hden : ∀ w : EIVSpace n p m q,
      ENNReal.ofReal (berksonXUnnormalizedDensityReal P w) =
        generalUnnormalizedDensity P.toGeneral w := fun w ↦ by
    rw [generalUnnormalizedDensity_def, berksonXUnnormalizedDensityReal_eq]
  rw [berksonXPosterior, generalPosterior_def, generalNormalizingConst_def]
  simp_rw [hden]

/-- Step 1 scale `B_{n, t} = (Y - Z Θ - A B)ᵀ (Y - Z Θ - A B) + B₀` (`main.tex:710–713`). -/
def berksonXStep1Scale (P : BerksonXRegression m n p q) (x : EIVFirstCoord n p m q) :
    Matrix (Fin m) (Fin m) ℝ :=
  (P.Y - P.Z * extractTheta x.2 - x.1 * extractBeta x.2)ᵀ *
    (P.Y - P.Z * extractTheta x.2 - x.1 * extractBeta x.2) + P.B₀

theorem berksonXStep1Scale_eq (P : BerksonXRegression m n p q) (x : EIVFirstCoord n p m q) :
    berksonXStep1Scale P x = step1Scale P.toGeneral x := rfl

/-- Step 2 covariance `J_{n, t}` (`main.tex:724–727`, in `ThetaBetaIndex m q p` order). -/
def berksonXStep2Cov (P : BerksonXRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ :=
  ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ
    ((Matrix.fromCols P.Z A)ᵀ * Matrix.fromCols P.Z A))).submatrix
    (vecStackEquiv m q p) (vecStackEquiv m q p) + P.J₀⁻¹)⁻¹

theorem berksonXStep2Cov_eq (P : BerksonXRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    berksonXStep2Cov P A cov = step2Cov P.toGeneral A cov := rfl

/-- Step 2 mean `j_{n, t}` (`main.tex:729–733`). -/
def berksonXStep2Mean (P : BerksonXRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) : EuclideanSpace ℝ (ThetaBetaIndex m q p) :=
  (berksonXStep2Cov P A cov).toEuclideanLin
    (WithLp.toLp 2 ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ
      (Matrix.fromCols P.Z A)ᵀ) *ᵥ P.Y.vec) ∘ vecStackEquiv m q p) +
      P.J₀⁻¹.toEuclideanLin P.j₀)

theorem berksonXStep2Mean_eq (P : BerksonXRegression m n p q) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) :
    berksonXStep2Mean P A cov = step2Mean P.toGeneral A cov := rfl

/-- Step 3 covariance `K_{n, i, t} = (B Σ⁻¹ Bᵀ + V_i⁻¹)⁻¹` (`main.tex:747–748`). -/
def berksonXStep3Cov (P : BerksonXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ)ᵀ + (P.V i)⁻¹)⁻¹

theorem berksonXStep3Cov_eq (P : BerksonXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    berksonXStep3Cov P θβ cov i = step3Cov P.toGeneral θβ cov i := rfl

/-- Step 3 mean `k_{n, i, t}` (`main.tex:750–752`). -/
def berksonXStep3Mean (P : BerksonXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (berksonXStep3Cov P θβ cov i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) +
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i)))

theorem berksonXStep3Mean_eq (P : BerksonXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    berksonXStep3Mean P θβ cov i = step3Mean P.toGeneral θβ cov i := rfl

/-- Direct 3-variable deterministic scan Gibbs sampler for Berkson feature-error regression
(`main.tex:700–754`). -/
def berksonXGibbsKernel (P : BerksonXRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  gibbsKernel P.toGeneral

theorem berksonXGibbsKernel_def (P : BerksonXRegression m n p q) :
    berksonXGibbsKernel P = gibbsKernel P.toGeneral := rfl

/-- Drift function `V(A, θ, β)` for Berkson feature-error regression. -/
def berksonXDriftV (P : BerksonXRegression m n p q) (x : EIVFirstCoord n p m q) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
      ⟪extractRow x.1 i - P.X i, (P.V i)⁻¹.toEuclideanLin (extractRow x.1 i - P.X i)⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x.2, P.J₀⁻¹.toEuclideanLin x.2⟫_ℝ

theorem berksonXDriftV_eq (P : BerksonXRegression m n p q) (x : EIVFirstCoord n p m q) :
    berksonXDriftV P x = driftV P.toGeneral x := rfl

/-- **Corollary 1 (`main.tex:756–758`)**: under `B₀, J₀, V_i` positive definite and
`(m : ℝ) - 1 < n + a₀`, the 3-variable deterministic scan Gibbs sampler `berksonXGibbsKernel P`
targeting `berksonXPosterior P` is `berksonXDriftV P`-weighted and total-variation geometrically
ergodic. -/
theorem corollary1_berkson_x (P : BerksonXRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hV : ∀ i, (P.V i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsProbabilityMeasure (berksonXPosterior P) ∧
      ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
        Integrable (fun z : EIVSpace n p m q ↦ berksonXDriftV P z.1) (berksonXPosterior P) ∧
        ∫ z : EIVSpace n p m q, berksonXDriftV P z.1 ∂(berksonXPosterior P) ≤
          generalDriftBound P.toGeneral ∧
        (∀ (π' : Measure (EIVSpace n p m q)) [IsProbabilityMeasure π'],
          (berksonXGibbsKernel P).Invariant π' → π' = berksonXPosterior P) ∧
        ∀ (t : ℕ) (x : EIVFirstCoord n p m q) (cov : SymMat m),
          weightedTVDist (fun u : EIVSpace n p m q ↦ 1 + M₀ * berksonXDriftV P u.1)
              (((berksonXGibbsKernel P) ^ t) (x, cov)) (berksonXPosterior P) ≤
            (2 + M₀ * berksonXDriftV P x +
              M₀ * ∫ z, berksonXDriftV P z.1 ∂(berksonXPosterior P)) * ρ ^ t ∧
          tvDist (((berksonXGibbsKernel P) ^ t) (x, cov)) (berksonXPosterior P) ≤
            (2 + M₀ * berksonXDriftV P x +
              M₀ * ∫ z, berksonXDriftV P z.1 ∂(berksonXPosterior P)) * ρ ^ t ∧
          ∀ (φ : EIVSpace n p m q → ℝ), Measurable φ →
            (∀ u, |φ u| ≤ 1 + M₀ * berksonXDriftV P u.1) →
            Integrable φ (((berksonXGibbsKernel P) ^ t) (x, cov)) ∧
              Integrable φ (berksonXPosterior P) ∧
              |∫ u, φ u ∂(((berksonXGibbsKernel P) ^ t) (x, cov)) -
                  ∫ v, φ v ∂(berksonXPosterior P)| ≤
                (2 + M₀ * berksonXDriftV P x +
                  M₀ * ∫ z, berksonXDriftV P z.1 ∂(berksonXPosterior P)) * ρ ^ t := by
  have hprob : IsProbabilityMeasure (berksonXPosterior P) := by
    rw [berksonXPosterior_eq_generalPosterior]
    exact isProbabilityMeasure_generalPosterior P.toGeneral hB₀ hJ₀ hV ha₀
  refine ⟨hprob, ?_⟩
  simp_rw [berksonXPosterior_eq_generalPosterior, berksonXGibbsKernel_def, berksonXDriftV_eq]
  exact theorem_ge P.toGeneral hB₀ hJ₀ hV ha₀

end Corollary1

/-! ### 3. Corollary 2: Classical Errors in Features (`main.tex:760–838`) -/

section Corollary2

/-- Hyperparameters and observed data `(a₀, B₀, j₀, J₀, X, V, k, K, Y, Z)` for Bayesian EIV
linear regression with classical feature errors and prior `A_i ~ N_p(k_i, K_i)`
(`\\eqref{eq:EIV_regression_model_X}`, `\\eqref{eq:EIV_priors_A}`, `main.tex:760–793`). -/
@[ext]
structure ClassicalXRegression (m n p q : ℕ) where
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
  /-- Observed response matrix `Y ∈ ℝ^{n × m}`. -/
  Y : Matrix (Fin n) (Fin m) ℝ
  /-- Fixed known covariate matrix `Z ∈ ℝ^{n × q}`. -/
  Z : Matrix (Fin n) (Fin q) ℝ

/-- Completed-the-square covariance `D_i = (V_i⁻¹ + K_i⁻¹)⁻¹` (`main.tex:792`). -/
def classicalXCompletedCov (P : ClassicalXRegression m n p q) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹

/-- Completed-the-square mean `k'_i = (V_i⁻¹ + K_i⁻¹)⁻¹ (V_i⁻¹ x_i + K_i⁻¹ k_i)`
(`main.tex:788–790`). -/
def classicalXCompletedMean (P : ClassicalXRegression m n p q) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (classicalXCompletedCov P i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i))

lemma posDef_classicalXCompletedCov (P : ClassicalXRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) (i : Fin n) :
    (classicalXCompletedCov P i).PosDef :=
  ((hV i).inv.add (hK i).inv).inv

/-- Embedding of `ClassicalXRegression` into `GeneralEIVRegression` (`main.tex:792`). -/
def ClassicalXRegression.toGeneral (P : ClassicalXRegression m n p q) :
    GeneralEIVRegression m n p q where
  a₀ := P.a₀
  B₀ := P.B₀
  c₀ := P.j₀
  C₀ := P.J₀
  d := classicalXCompletedMean P
  D := classicalXCompletedCov P
  R := P.Y
  M := P.Z

/-- Direct unnormalized posterior density from the classical feature-error specification
`\eqref{eq:EIV_regression_model_X}` and `\eqref{eq:EIV_priors_A}` before completing the square. -/
def classicalXUnnormalizedDensityReal (P : ClassicalXRegression m n p q)
    (z : EIVSpace n p m q) : ℝ := by
  classical
  exact
    let A := z.1.1
    let θβ := z.1.2
    let cov := (z.2 : Matrix (Fin m) (Fin m) ℝ)
    if cov.PosDef then
      cov.det ^ (-((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (cov⁻¹ * P.B₀).trace) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i) ⬝ᵥ
            (cov⁻¹ *ᵥ (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i - (extractBeta θβ)ᵀ *ᵥ A i))) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.X i,
            (P.V i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.X i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪WithLp.toLp 2 (A i) - P.k i,
            (P.K i)⁻¹.toEuclideanLin (WithLp.toLp 2 (A i) - P.k i)⟫_ℝ) *
        Real.exp (-(1 / 2 : ℝ) * ⟪θβ - P.j₀, P.J₀⁻¹.toEuclideanLin (θβ - P.j₀)⟫_ℝ)
    else 0

/-- Normalized posterior probability measure `\Pi_n` for classical feature-error regression. -/
def classicalXPosterior (P : ClassicalXRegression m n p q) : Measure (EIVSpace n p m q) :=
  (generalRefMeasure m n p q).withDensity fun z ↦
    (∫⁻ w, ENNReal.ofReal (classicalXUnnormalizedDensityReal P w)
      ∂generalRefMeasure m n p q)⁻¹ *
      ENNReal.ofReal (classicalXUnnormalizedDensityReal P z)

theorem classicalXUnnormalizedDensityReal_eq_mul (P : ClassicalXRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) (z : EIVSpace n p m q) :
    let rem : ℝ := Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
      (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
        ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
        ⟪classicalXCompletedMean P i,
          ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXCompletedMean P i)⟫_ℝ))
    classicalXUnnormalizedDensityReal P z =
      rem * generalUnnormalizedDensityReal P.toGeneral z := by
  classical
  intro rem
  by_cases hcov : (z.2 : Matrix (Fin m) (Fin m) ℝ).PosDef
  · have hD_inv : ∀ i : Fin n, (classicalXCompletedCov P i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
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
            ⟪classicalXCompletedMean P i,
              ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXCompletedMean P i)⟫_ℝ) :=
      fun i ↦ by
        have hc := complete_square_two_quadForms (hV i).inv (hK i).inv (P.X i) (P.k i)
          (WithLp.toLp 2 (z.1.1 i))
        dsimp only [ClassicalXRegression.toGeneral]
        rw [hD_inv i]
        simpa only [classicalXCompletedMean, classicalXCompletedCov] using hc
    dsimp only [classicalXUnnormalizedDensityReal]
    rw [ite_eq_left hcov, generalUnnormalizedDensityReal_of_posDef P.toGeneral hcov]
    have htr := sum_residual_quadForm_eq_trace P.toGeneral z.1.1 z.1.2 z.2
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
              ⟪classicalXCompletedMean P i,
                ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXCompletedMean P i)⟫_ℝ) := by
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
      dsimp only [ClassicalXRegression.toGeneral] at hsum ⊢
      linarith
    have hdeg : -((n : ℝ) + P.a₀ + (m : ℝ) + 1) / 2 =
        -((n : ℝ) + P.toGeneral.a₀ + 1 + (m : ℝ)) / 2 := by
      simp only [ClassicalXRegression.toGeneral]; ring
    have hreassoc : ∀ a b c d : ℝ, a * b * c * d = a * (b * c) * d := fun _ _ _ _ ↦ by ring
    rw [hdeg, ← htr, hreassoc _ _ _
      (Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - P.j₀, P.J₀⁻¹.toEuclideanLin (z.1.2 - P.j₀)⟫_ℝ)),
      hexpA]
    simp only [ClassicalXRegression.toGeneral]
    ring
  · dsimp only [classicalXUnnormalizedDensityReal]
    rw [ite_eq_right hcov, generalUnnormalizedDensityReal_of_not_posDef P.toGeneral hcov,
      mul_zero]

/-- Exact normalized posterior identity for classical feature-error regression
(`main.tex:763–792`). -/
theorem classicalXPosterior_eq_generalPosterior (P : ClassicalXRegression m n p q)
    (hV : ∀ i, (P.V i).PosDef) (hK : ∀ i, (P.K i).PosDef) :
    classicalXPosterior P = generalPosterior P.toGeneral := by
  let rem : ℝ := Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n,
    (⟪P.X i, (P.V i)⁻¹.toEuclideanLin (P.X i)⟫_ℝ +
      ⟪P.k i, (P.K i)⁻¹.toEuclideanLin (P.k i)⟫_ℝ -
      ⟪classicalXCompletedMean P i,
        ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin (classicalXCompletedMean P i)⟫_ℝ))
  have hrem_pos : 0 < rem := Real.exp_pos _
  have hdens : ∀ z : EIVSpace n p m q,
      ENNReal.ofReal (classicalXUnnormalizedDensityReal P z) =
        ENNReal.ofReal rem * generalUnnormalizedDensity P.toGeneral z := fun z ↦ by
    rw [generalUnnormalizedDensity_def, classicalXUnnormalizedDensityReal_eq_mul P hV hK z,
      ENNReal.ofReal_mul hrem_pos.le]
  have hZ : (∫⁻ w, ENNReal.ofReal (classicalXUnnormalizedDensityReal P w)
      ∂generalRefMeasure m n p q) =
      ENNReal.ofReal rem * generalNormalizingConst P.toGeneral := by
    simp_rw [hdens]
    rw [lintegral_const_mul _ (measurable_generalUnnormalizedDensity P.toGeneral),
      generalNormalizingConst_def]
  have hrem_ne0 : ENNReal.ofReal rem ≠ 0 := (ENNReal.ofReal_pos.mpr hrem_pos).ne'
  have hrem_ne_top : ENNReal.ofReal rem ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [classicalXPosterior, generalPosterior_def, hZ]
  congr 1 with z
  rw [hdens z, ENNReal.mul_inv (Or.inl hrem_ne0) (Or.inl hrem_ne_top)]
  calc ((ENNReal.ofReal rem)⁻¹ * (generalNormalizingConst P.toGeneral)⁻¹) *
        (ENNReal.ofReal rem * generalUnnormalizedDensity P.toGeneral z)
      = ((ENNReal.ofReal rem)⁻¹ * ENNReal.ofReal rem) *
          ((generalNormalizingConst P.toGeneral)⁻¹ *
            generalUnnormalizedDensity P.toGeneral z) := by ring
    _ = (generalNormalizingConst P.toGeneral)⁻¹ *
          generalUnnormalizedDensity P.toGeneral z := by
        rw [ENNReal.inv_mul_cancel hrem_ne0 hrem_ne_top, one_mul]

/-- Step 3 covariance `K'_{n, i, t} = (B Σ⁻¹ Bᵀ + V_i⁻¹ + K_i⁻¹)⁻¹` (`main.tex:827`). -/
def classicalXStep3Cov (P : ClassicalXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ)ᵀ +
    (P.V i)⁻¹ + (P.K i)⁻¹)⁻¹

theorem classicalXStep3Cov_eq (P : ClassicalXRegression m n p q) (hV : ∀ i, (P.V i).PosDef)
    (hK : ∀ i, (P.K i).PosDef) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m)
    (i : Fin n) :
    classicalXStep3Cov P θβ cov i = step3Cov P.toGeneral θβ cov i := by
  have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
  have hinv : (P.toGeneral.D i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
    Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit
  rw [classicalXStep3Cov, step3Cov_def, hinv, add_assoc]

/-- Step 3 mean `k'_{n, i, t}` (`main.tex:829–831`). -/
def classicalXStep3Mean (P : ClassicalXRegression m n p q)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  (classicalXStep3Cov P θβ cov i).toEuclideanLin
    ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i) +
      (extractBeta θβ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin
        (WithLp.toLp 2 (P.Y i - (extractTheta θβ)ᵀ *ᵥ P.Z i)))

theorem classicalXStep3Mean_eq (P : ClassicalXRegression m n p q) (hV : ∀ i, (P.V i).PosDef)
    (hK : ∀ i, (P.K i).PosDef) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m)
    (i : Fin n) :
    classicalXStep3Mean P θβ cov i = step3Mean P.toGeneral θβ cov i := by
  have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
  let _ : Invertible ((P.V i)⁻¹ + (P.K i)⁻¹) := hVK.isUnit.invertible
  have hrhs : (P.toGeneral.D i)⁻¹.toEuclideanLin (P.toGeneral.d i) =
      (P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i) := by
    change ((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹⁻¹.toEuclideanLin
      (((P.V i)⁻¹ + (P.K i)⁻¹)⁻¹.toEuclideanLin
        ((P.V i)⁻¹.toEuclideanLin (P.X i) + (P.K i)⁻¹.toEuclideanLin (P.k i))) = _
    rw [Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit, ← toEuclideanLin_mul_vec,
      Matrix.mul_inv_of_invertible, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [classicalXStep3Mean, classicalXStep3Cov_eq P hV hK, step3Mean_def, step3Rhs_def, hrhs]
  rfl

/-- Direct 3-variable deterministic scan Gibbs sampler for classical feature-error regression
(`main.tex:794–833`). -/
def classicalXGibbsKernel (P : ClassicalXRegression m n p q) :
    Kernel (EIVSpace n p m q) (EIVSpace n p m q) :=
  gibbsKernel P.toGeneral

theorem classicalXGibbsKernel_def (P : ClassicalXRegression m n p q) :
    classicalXGibbsKernel P = gibbsKernel P.toGeneral := rfl

/-- Drift function `V(A, θ, β)` for classical feature-error regression. -/
def classicalXDriftV (P : ClassicalXRegression m n p q) (x : EIVFirstCoord n p m q) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
      ⟪extractRow x.1 i - classicalXCompletedMean P i,
        ((P.V i)⁻¹ + (P.K i)⁻¹).toEuclideanLin
          (extractRow x.1 i - classicalXCompletedMean P i)⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x.2, P.J₀⁻¹.toEuclideanLin x.2⟫_ℝ

theorem classicalXDriftV_eq (P : ClassicalXRegression m n p q) (hV : ∀ i, (P.V i).PosDef)
    (hK : ∀ i, (P.K i).PosDef) (x : EIVFirstCoord n p m q) :
    classicalXDriftV P x = driftV P.toGeneral x := by
  rw [classicalXDriftV, driftV_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hVK : ((P.V i)⁻¹ + (P.K i)⁻¹).PosDef := (hV i).inv.add (hK i).inv
  have hinv : (P.toGeneral.D i)⁻¹ = (P.V i)⁻¹ + (P.K i)⁻¹ :=
    Matrix.nonsing_inv_nonsing_inv _ hVK.det_pos.ne'.isUnit
  rw [hinv]
  rfl

/-- **Corollary 2 (`main.tex:835–837`)**: under `B₀, J₀, V_i, K_i` positive definite and
`(m : ℝ) - 1 < n + a₀`, the 3-variable deterministic scan Gibbs sampler `classicalXGibbsKernel P`
targeting `classicalXPosterior P` is `classicalXDriftV P`-weighted and total-variation geometrically
ergodic. -/
theorem corollary2_classical_x (P : ClassicalXRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hJ₀ : P.J₀.PosDef) (hV : ∀ i, (P.V i).PosDef)
    (hK : ∀ i, (P.K i).PosDef) (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    IsProbabilityMeasure (classicalXPosterior P) ∧
      ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
        Integrable (fun z : EIVSpace n p m q ↦ classicalXDriftV P z.1)
          (classicalXPosterior P) ∧
        ∫ z : EIVSpace n p m q, classicalXDriftV P z.1 ∂(classicalXPosterior P) ≤
          generalDriftBound P.toGeneral ∧
        (∀ (π' : Measure (EIVSpace n p m q)) [IsProbabilityMeasure π'],
          (classicalXGibbsKernel P).Invariant π' → π' = classicalXPosterior P) ∧
        ∀ (t : ℕ) (x : EIVFirstCoord n p m q) (cov : SymMat m),
          weightedTVDist (fun u : EIVSpace n p m q ↦ 1 + M₀ * classicalXDriftV P u.1)
              (((classicalXGibbsKernel P) ^ t) (x, cov)) (classicalXPosterior P) ≤
            (2 + M₀ * classicalXDriftV P x +
              M₀ * ∫ z, classicalXDriftV P z.1 ∂(classicalXPosterior P)) * ρ ^ t ∧
          tvDist (((classicalXGibbsKernel P) ^ t) (x, cov)) (classicalXPosterior P) ≤
            (2 + M₀ * classicalXDriftV P x +
              M₀ * ∫ z, classicalXDriftV P z.1 ∂(classicalXPosterior P)) * ρ ^ t ∧
          ∀ (φ : EIVSpace n p m q → ℝ), Measurable φ →
            (∀ u, |φ u| ≤ 1 + M₀ * classicalXDriftV P u.1) →
            Integrable φ (((classicalXGibbsKernel P) ^ t) (x, cov)) ∧
              Integrable φ (classicalXPosterior P) ∧
              |∫ u, φ u ∂(((classicalXGibbsKernel P) ^ t) (x, cov)) -
                  ∫ v, φ v ∂(classicalXPosterior P)| ≤
                (2 + M₀ * classicalXDriftV P x +
                  M₀ * ∫ z, classicalXDriftV P z.1 ∂(classicalXPosterior P)) * ρ ^ t := by
  have hD_pd : ∀ i, (P.toGeneral.D i).PosDef := fun i ↦
    posDef_classicalXCompletedCov P hV hK i
  have hprob : IsProbabilityMeasure (classicalXPosterior P) := by
    rw [classicalXPosterior_eq_generalPosterior P hV hK]
    exact isProbabilityMeasure_generalPosterior P.toGeneral hB₀ hJ₀ hD_pd ha₀
  refine ⟨hprob, ?_⟩
  simp_rw [classicalXPosterior_eq_generalPosterior P hV hK,
    classicalXGibbsKernel_def, classicalXDriftV_eq P hV hK]
  exact theorem_ge P.toGeneral hB₀ hJ₀ hD_pd ha₀

end Corollary2

end Papers.arxiv_2209_08301
