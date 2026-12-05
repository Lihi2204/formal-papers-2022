module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (AISTATS 2023 accepted revision,
   updated 2023-02-21), https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05411.VariationalBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Batch Variational Bounds, Cholesky Reparameterization & Non-Vacuity for `arXiv:2204.05411`

Formalizes the batch extension ($\text{q-}\{\text{PF}\}^2\text{ES}$, Appendix C.1 Eq. 16–18),
the general non-diagonal multivariate Gaussian Cholesky reparameterization law (Appendix C.2,
L826), and continuous non-vacuity witnesses for `arXiv:2204.05411` (AISTATS 2023 accepted
revision) under standard Lean axioms.

## Main declarations

- Appendix C.1 Eq. (16)–(18): `batchNonDomRegion_measure_eq_zero_iff`,
  `batch_klDiv_eq_klDiv_cond_add_pf2esIntegrand`,
  `batch_pf2esExactENNReal_le_mutualInfo_compProd`, `batch_pf2esExactENNReal_le_mutualInfo`,
  `batch_toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd`,
  `batch_pf2esExact_le_toReal_mutualInfo_compProd`,
  `batch_toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv`, `batch_pf2esExact_le_toReal_mutualInfo`.
- Appendix C.2 (L826): `multivariateGaussian_map_cholesky_reparam`,
  `gpPosterior_multivariateGaussian_reparam`.
- Non-vacuity witnesses: `witness_gpPosterior_posDef_cholesky`,
  `witness_continuous_truncatedGaussian_pf2es`,
  `witness_continuous_batch_indepGaussian_strictGap`,
  `nonvacuity_variationalBound_intendedDomain`.

## Source correspondence

Formalized from `arXiv:2204.05411` (AISTATS 2023 accepted revision, updated 2023-02-21):
- Appendix C.1 Eq. (16)–(18): batch variational lower bound and truncated conditional distribution.
- Appendix C.2 (L826): multivariate Gaussian Cholesky reparameterization
  $\mathbf{h}_X = \mathbf{m}_X + L_X \lambda$ with $\lambda \sim \mathcal{N}(\mathbf{0}, I)$.
-/

public section

namespace Papers.arxiv_2204_05411

open MeasureTheory InformationTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal BigOperators Matrix RealInnerProductSpace

/-! ### Appendix C.1 Eq. (16)–(18): Batch Variational Lower Bound (`q-{PF}^2ES`) -/

section BatchVariationalBound

/-- A batch measure `p` on `Fin q → H` assigns zero mass to `batchNonDomRegion q A` if and only
if every batch coordinate marginal `p.map (fun h ↦ h l)` assigns zero mass to `A`
(Appendix C.1). -/
theorem batchNonDomRegion_measure_eq_zero_iff {H : Type*} [MeasurableSpace H] {q : ℕ}
    (p : Measure (Fin q → H)) {A : Set H} (hA : MeasurableSet A) :
    p (batchNonDomRegion q A) = 0 ↔ ∀ l : Fin q, p.map (fun h : Fin q → H ↦ h l) A = 0 := by
  have heq : batchNonDomRegion q A = ⋃ l : Fin q, (fun h : Fin q → H ↦ h l) ⁻¹' A := by
    ext h; simp [batchNonDomRegion_def]
  rw [heq, measure_iUnion_null_iff]
  refine forall_congr' fun l ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply l) hA]

/-- Pointwise KL identity for the batch truncated conditional distribution
`ν[|batchDomRegion q A]` (Appendix C.1, Eq. 17). -/
theorem batch_klDiv_eq_klDiv_cond_add_pf2esIntegrand {H : Type*} [MeasurableSpace H] {q : ℕ}
    {p ν : Measure (Fin q → H)} [IsProbabilityMeasure p] [IsProbabilityMeasure ν]
    {A : Set H} (hA : MeasurableSet A) (hpA : p (batchNonDomRegion q A) = 0)
    (hνc : ν (batchDomRegion q A) ≠ 0) :
    klDiv p ν =
      klDiv p (ν[|batchDomRegion q A]) +
        ENNReal.ofReal (pf2esIntegrand (ν.real (batchNonDomRegion q A))) := by
  rw [batchDomRegion_def] at hνc ⊢
  exact klDiv_eq_klDiv_cond_add_pf2esIntegrand (measurableSet_batchNonDomRegion hA) hpA hνc

/-- Extended-real batch $\{\text{PF}\}^2$ES lower bound on `mutualInfo (μ ⊗ₘ κq)`
(Appendix C.1, Eq. 16–18). -/
theorem batch_pf2esExactENNReal_le_mutualInfo_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] {q : ℕ} [MeasurableSpace.CountableOrCountablyGenerated ΩF (Fin q → H)]
    (μ : Measure ΩF) (κq : Kernel ΩF (Fin q → H)) [IsProbabilityMeasure μ] [IsMarkovKernel κq]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κq F (batchNonDomRegion q (A F)) = 0) :
    pf2esExactENNReal μ ((μ ⊗ₘ κq).snd) (fun F ↦ batchNonDomRegion q (A F)) ≤
      mutualInfo (μ ⊗ₘ κq) :=
  pf2esExactENNReal_le_mutualInfo_compProd μ κq (fun F ↦ batchNonDomRegion q (A F))
    (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h) hpA

/-- Extended-real batch $\{\text{PF}\}^2$ES lower bound on `mutualInfo ρ` for a general joint
probability measure `ρ` on `ΩF × (Fin q → H)` (Appendix C.1, Eq. 16–18). -/
theorem batch_pf2esExactENNReal_le_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H] {q : ℕ}
    (ρ : Measure (ΩF × (Fin q → H))) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (batchNonDomRegion q (A F)) = 0) :
    pf2esExactENNReal ρ.fst ρ.snd (fun F ↦ batchNonDomRegion q (A F)) ≤ mutualInfo ρ :=
  pf2esExactENNReal_le_mutualInfo ρ (fun F ↦ batchNonDomRegion q (A F))
    (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h) hpA

/-- Exact batch variational gap decomposition for `μ ⊗ₘ κq` (Appendix C.1, Eq. 16–18). -/
theorem batch_toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd {ΩF H : Type*}
    [MeasurableSpace ΩF] [MeasurableSpace H] {q : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated ΩF (Fin q → H)]
    (μ : Measure ΩF) (κq : Kernel ΩF (Fin q → H)) [IsProbabilityMeasure μ] [IsMarkovKernel κq]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κq F (batchNonDomRegion q (A F)) = 0) (hmi : mutualInfo (μ ⊗ₘ κq) ≠ ⊤)
    (hmeas : AEStronglyMeasurable
      (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κq).snd.real (batchNonDomRegion q (A F)))) μ) :
    (mutualInfo (μ ⊗ₘ κq)).toReal =
      pf2esExact μ ((μ ⊗ₘ κq).snd) (fun F ↦ batchNonDomRegion q (A F)) +
        ∫ F, (klDiv (κq F) ((μ ⊗ₘ κq).snd[|batchDomRegion q (A F)])).toReal ∂μ := by
  simp_rw [batchDomRegion_def]
  exact toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv_compProd μ κq
    (fun F ↦ batchNonDomRegion q (A F)) (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h)
    hpA hmi hmeas

/-- Real-valued batch $\{\text{PF}\}^2$ES lower bound on `mutualInfo (μ ⊗ₘ κq)`
(Appendix C.1, Eq. 16–18). -/
theorem batch_pf2esExact_le_toReal_mutualInfo_compProd {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] {q : ℕ} [MeasurableSpace.CountableOrCountablyGenerated ΩF (Fin q → H)]
    (μ : Measure ΩF) (κq : Kernel ΩF (Fin q → H)) [IsProbabilityMeasure μ] [IsMarkovKernel κq]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂μ, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂μ, κq F (batchNonDomRegion q (A F)) = 0) (hmi : mutualInfo (μ ⊗ₘ κq) ≠ ⊤)
    (hmeas : AEStronglyMeasurable
      (fun F ↦ pf2esIntegrand ((μ ⊗ₘ κq).snd.real (batchNonDomRegion q (A F)))) μ) :
    pf2esExact μ ((μ ⊗ₘ κq).snd) (fun F ↦ batchNonDomRegion q (A F)) ≤
      (mutualInfo (μ ⊗ₘ κq)).toReal :=
  pf2esExact_le_toReal_mutualInfo_compProd μ κq (fun F ↦ batchNonDomRegion q (A F))
    (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h) hpA hmi hmeas

/-- Exact batch variational gap decomposition for an arbitrary joint probability measure `ρ`
on `ΩF × (Fin q → H)` (Appendix C.1, Eq. 16–18). -/
theorem batch_toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H] {q : ℕ}
    (ρ : Measure (ΩF × (Fin q → H))) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (batchNonDomRegion q (A F)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable
      (fun F ↦ pf2esIntegrand (ρ.snd.real (batchNonDomRegion q (A F)))) ρ.fst) :
    (mutualInfo ρ).toReal =
      pf2esExact ρ.fst ρ.snd (fun F ↦ batchNonDomRegion q (A F)) +
        ∫ F, (klDiv (ρ.condKernel F) (ρ.snd[|batchDomRegion q (A F)])).toReal ∂ρ.fst := by
  simp_rw [batchDomRegion_def]
  exact toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv ρ (fun F ↦ batchNonDomRegion q (A F))
    (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h) hpA hmi hmeas

/-- Real-valued batch $\{\text{PF}\}^2$ES lower bound on `mutualInfo ρ` for an arbitrary joint
probability measure `ρ` on `ΩF × (Fin q → H)` (Appendix C.1, Eq. 16–18). -/
theorem batch_pf2esExact_le_toReal_mutualInfo {ΩF H : Type*} [MeasurableSpace ΩF]
    [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H] {q : ℕ}
    (ρ : Measure (ΩF × (Fin q → H))) [IsProbabilityMeasure ρ]
    (A : ΩF → Set H) (hAm : ∀ᵐ F ∂ρ.fst, MeasurableSet (A F))
    (hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (batchNonDomRegion q (A F)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable
      (fun F ↦ pf2esIntegrand (ρ.snd.real (batchNonDomRegion q (A F)))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd (fun F ↦ batchNonDomRegion q (A F)) ≤ (mutualInfo ρ).toReal :=
  pf2esExact_le_toReal_mutualInfo ρ (fun F ↦ batchNonDomRegion q (A F))
    (hAm.mono fun _ h ↦ measurableSet_batchNonDomRegion h) hpA hmi hmeas

end BatchVariationalBound

/-! ### Appendix C.2 (L826): Multivariate Gaussian Cholesky Reparameterization -/

section CholeskyReparameterization

private lemma euclideanSpace_inner_eq_dotProduct {K : ℕ}
    (x y : EuclideanSpace ℝ (Fin K)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma measurable_mulVec_toLp {K : ℕ} (L : Matrix (Fin K) (Fin K) ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ WithLp.toLp 2 (L *ᵥ z.ofLp) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin K) ↦ WithLp.toLp 2 (L *ᵥ z.ofLp)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) L := by
    ext z i
    simp [Matrix.ofLp_toEuclideanCLM]
  rw [heq]
  fun_prop

/-- General non-diagonal Cholesky reparameterization law (Appendix C.2, L826):
pushing standard Gaussian samples `λ ~ 𝒩(0, I)` forward along `z ↦ m + L z` yields the
multivariate Gaussian distribution `𝒩(m, L * Lᵀ)`. -/
theorem multivariateGaussian_map_cholesky_reparam {K : ℕ}
    (m : EuclideanSpace ℝ (Fin K)) (L : Matrix (Fin K) (Fin K) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin K))).map
        (fun z ↦ m + WithLp.toLp 2 (L *ᵥ z.ofLp)) =
      ProbabilityTheory.multivariateGaussian m (L * Lᵀ) := by
  have hL_meas : Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ WithLp.toLp 2 (L *ᵥ z.ofLp) :=
    measurable_mulVec_toLp L
  have hcomp :
      (fun z : EuclideanSpace ℝ (Fin K) ↦ m + WithLp.toLp 2 (L *ᵥ z.ofLp)) =
        (fun y ↦ m + y) ∘ fun z ↦ WithLp.toLp 2 (L *ᵥ z.ofLp) := rfl
  have hS : (L * Lᵀ).PosSemidef := by
    have h1 : (L * 1 * Lᴴ).PosSemidef := Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  refine MeasureTheory.Measure.ext_of_charFun ?_
  ext x
  rw [hcomp, ← Measure.map_map (measurable_const_add m) hL_meas, charFun_map_const_add,
    charFun_multivariateGaussian hS]
  have hlin :
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin K))).map
          (fun z ↦ WithLp.toLp 2 (L *ᵥ z.ofLp))) x =
        Complex.exp (-((x.ofLp ⬝ᵥ (L * Lᵀ) *ᵥ x.ofLp : ℝ) : ℂ) / 2) := by
    rw [charFun_apply, integral_map hL_meas.aemeasurable (by fun_prop)]
    have hinner :
        ∀ z : EuclideanSpace ℝ (Fin K),
          ⟪WithLp.toLp 2 (L *ᵥ z.ofLp), x⟫ = ⟪z, WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)⟫ := by
      intro z
      rw [euclideanSpace_inner_eq_dotProduct, euclideanSpace_inner_eq_dotProduct]
      change (L *ᵥ z.ofLp) ⬝ᵥ x.ofLp = z.ofLp ⬝ᵥ (Lᵀ *ᵥ x.ofLp)
      rw [dotProduct_comm (L *ᵥ z.ofLp) x.ofLp, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      exact dotProduct_comm _ _
    simp_rw [hinner, ← charFun_apply, charFun_stdGaussian]
    have hnorm :
        ‖WithLp.toLp 2 (Lᵀ *ᵥ x.ofLp)‖ ^ 2 = x.ofLp ⬝ᵥ (L * Lᵀ) *ᵥ x.ofLp := by
      rw [← real_inner_self_eq_norm_sq, euclideanSpace_inner_eq_dotProduct]
      change (Lᵀ *ᵥ x.ofLp) ⬝ᵥ (Lᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (L * Lᵀ) *ᵥ x.ofLp
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
        ← Matrix.mulVec_mulVec]
    rw [← Complex.ofReal_pow, hnorm]
  rw [hlin, ← Complex.exp_add]
  congr 1
  rw [real_inner_comm m x]
  simp only [neg_div]
  ring

/-- GP posterior multivariate Cholesky reparameterization (Appendix C.2, L826):
pushing standard normal base samples `λ ~ 𝒩(0, I)` forward along `z ↦ m + L_X z`, where
`L_X = gpPosteriorCovCholesky hCov`, produces `𝒩(m, gpPosteriorCov K Kxx Kx)`. -/
theorem gpPosterior_multivariateGaussian_reparam {q N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {Kxx : Matrix (Fin q) (Fin q) ℝ} {Kx : Matrix (Fin N) (Fin q) ℝ}
    (hCov : (gpPosteriorCov K Kxx Kx).PosDef) (m : EuclideanSpace ℝ (Fin q)) :
    (stdGaussian (EuclideanSpace ℝ (Fin q))).map
        (fun z ↦ m + WithLp.toLp 2 (gpPosteriorCovCholesky hCov *ᵥ z.ofLp)) =
      ProbabilityTheory.multivariateGaussian m (gpPosteriorCov K Kxx Kx) := by
  rw [multivariateGaussian_map_cholesky_reparam, gpPosteriorCovCholesky_mul_transpose hCov]

end CholeskyReparameterization

/-! ### Non-Vacuity Witnesses (Intended-Domain Joint Satisfiability) -/

section NonVacuityWitnesses

private lemma posDef_two_by_two_symm {a b : ℝ} (ha : 0 < a) (hdet : 0 < a - b ^ 2 / a) :
    (!![a, b; b, a]).PosDef := by
  have hsym : (!![a, b; b, a]).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hcalc : star x ⬝ᵥ !![a, b; b, a] *ᵥ x =
      a * (x 0 + b / a * x 1) ^ 2 + (a - b ^ 2 / a) * (x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    field_simp [ha.ne']
    ring
  rw [hcalc]
  rcases hne with h0 | h1
  · by_cases h1' : x 1 = 0
    · have hsimp : a * (x 0 + b / a * x 1) ^ 2 + (a - b ^ 2 / a) * (x 1) ^ 2 =
          a * (x 0) ^ 2 := by
        rw [h1']; ring
      rw [hsimp]
      exact mul_pos ha (sq_pos_of_ne_zero h0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos hdet (sq_pos_of_ne_zero h1'))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
      (mul_pos hdet (sq_pos_of_ne_zero h1))

/-- Concrete non-diagonal `2 × 2` GP posterior covariance and Cholesky witness (Section 2.2 Eq. 2
& Appendix C.2): `K = !![1, 1/2; 1/2, 1]`, `kxx = 1`, `kx = ![1/2, 1/4]`,
`Kxx = !![2, 1/2; 1/2, 2]`, and `Kx = !![1/2, 0; 0, 1/2]` yield positive-definite joint block
matrices, `gpPosteriorVar = 3/4`, positive-definite batch covariance `gpPosteriorCov`, and
lower-triangular Cholesky factor `L * Lᵀ = gpPosteriorCov`. -/
theorem witness_gpPosterior_posDef_cholesky :
    ∃ (K Kxx Kx : Matrix (Fin 2) (Fin 2) ℝ) (kxx : ℝ) (kx : Fin 2 → ℝ),
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
        (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K).PosDef ∧
      0 < gpPosteriorVar K kxx kx ∧
      (Matrix.fromBlocks Kxx Kxᵀ Kx K).PosDef ∧
      ∃ hCov : (gpPosteriorCov K Kxx Kx).PosDef,
        (gpPosteriorCovCholesky hCov).IsPosDiagLowerTriangular ∧
          gpPosteriorCovCholesky hCov * (gpPosteriorCovCholesky hCov)ᵀ =
            gpPosteriorCov K Kxx Kx := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
  let Kxx : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1 / 2; 1 / 2, 2]
  let Kx : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  let kxx : ℝ := 1
  let kx : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have hK : K.PosDef := posDef_two_by_two_symm (by norm_num) (by norm_num)
  have hK_inv : K⁻¹ = !![4 / 3, -(2 / 3); -(2 / 3), 4 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hvar : gpPosteriorVar K kxx kx = 3 / 4 := by
    rw [gpPosteriorVar_def, hK_inv]
    simp [kxx, kx, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hsingle_pd :
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
        (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K).PosDef := by
    have hconj : (Matrix.replicateRow (Fin 1) kx)ᴴ = Matrix.replicateCol (Fin 1) kx := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_replicateRow]
    rw [← hconj, Matrix.fromBlocks_posDef_iff_posDef_schurComplement]
    refine ⟨hK, ?_⟩
    let S : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.schurComplement (Matrix.of fun _ _ : Fin 1 ↦ kxx) (Matrix.replicateRow (Fin 1) kx) K
    have hsym : S.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
    have hentry : S 0 0 = 3 / 4 := by
      dsimp only [S]
      rw [← gpPosteriorVar_eq_schurComplement_apply, hvar]
    have hcalc : star x ⬝ᵥ S *ᵥ x = S 0 0 * (x 0) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      ring
    rw [hcalc, hentry]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
  have hjoint_pd : (Matrix.fromBlocks Kxx Kxᵀ Kx K).PosDef := by
    have hconj : (Kxᵀ)ᴴ = Kx := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    nth_rw 2 [← hconj]
    rw [Matrix.fromBlocks_posDef_iff_posDef_schurComplement]
    refine ⟨hK, ?_⟩
    rw [← gpPosteriorCov_eq_schurComplement]
    have hcov_eq : gpPosteriorCov K Kxx Kx = !![5 / 3, 2 / 3; 2 / 3, 5 / 3] := by
      rw [gpPosteriorCov_def, hK_inv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Kxx, Kx, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hcov_eq]
    exact posDef_two_by_two_symm (by norm_num) (by norm_num)
  refine ⟨K, Kxx, Kx, kxx, kx, hsingle_pd, by linarith, hjoint_pd, ?_⟩
  have hCov := gpPosteriorCov_posDef hjoint_pd
  exact ⟨hCov, gpPosteriorCovCholesky_isPosDiagLowerTriangular hCov,
    gpPosteriorCovCholesky_mul_transpose hCov⟩

private lemma gaussianReal_zero_one_Iic_zero :
    ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Iic 0) = (2 : ℝ≥0∞)⁻¹ := by
  have hcdf :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  have hne : ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Iic 0) ≠ ⊤ :=
    measure_ne_top _ _
  have hreal : (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Iic 0)).toReal =
      ((2 : ℝ≥0∞)⁻¹).toReal := by
    simpa [measureReal_def] using hcdf
  exact (ENNReal.toReal_eq_toReal_iff' hne (by simp)).mp hreal

private lemma gaussianReal_zero_one_Ioi_zero :
    ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Ioi 0) = (2 : ℝ≥0∞)⁻¹ := by
  have hcomp : (Set.Ioi (0 : ℝ)) = (Set.Iic (0 : ℝ))ᶜ := by ext x; simp
  rw [hcomp, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    gaussianReal_zero_one_Iic_zero]
  exact ENNReal.sub_eq_of_eq_add (by simp) (by rw [ENNReal.inv_two_add_inv_two])

/-- Continuous truncated-Gaussian non-vacuity witness on `Bool × ℝ`:
under uniform prior `μ = uniformBoolMeasure` on `Bool` and truncated standard normal
conditionals `κ false = γ[|Iic 0]`, `κ true = γ[|Ioi 0]` (where `γ = gaussianReal 0 1`), the
marginal is `γ`, all hypotheses of `pf2esExact_le_toReal_mutualInfo` and
`toReal_mutualInfo_eq_pf2esExact_add_cond_klDiv` hold jointly, and
`0 < pf2esExact μ γ A = (mutualInfo ρ).toReal = Real.log 2 < ∞`. -/
theorem witness_continuous_truncatedGaussian_pf2es :
    ∃ (ρ : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure ρ) (A : Bool → Set ℝ),
      ρ.snd = ProbabilityTheory.gaussianReal 0 1 ∧
      (∀ F, MeasurableSet (A F)) ∧
      (∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) ∧
      mutualInfo ρ ≠ ⊤ ∧
      AEStronglyMeasurable (fun F ↦ pf2esIntegrand (ρ.snd.real (A F))) ρ.fst ∧
      0 < pf2esExact ρ.fst ρ.snd A ∧
      pf2esExact ρ.fst ρ.snd A ≤ (mutualInfo ρ).toReal ∧
      pf2esExact ρ.fst ρ.snd A = (mutualInfo ρ).toReal := by
  let γ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let μ : Measure Bool := InformationTheory.uniformBoolMeasure
  let A : Bool → Set ℝ := fun b ↦ if b then Set.Iic 0 else Set.Ioi 0
  have hIic_ne : γ (Set.Iic 0) ≠ 0 := by rw [gaussianReal_zero_one_Iic_zero]; simp
  have hIoi_ne : γ (Set.Ioi 0) ≠ 0 := by rw [gaussianReal_zero_one_Ioi_zero]; simp
  have hp0 : IsProbabilityMeasure (γ[|Set.Iic 0]) := cond_isProbabilityMeasure hIic_ne
  have hp1 : IsProbabilityMeasure (γ[|Set.Ioi 0]) := cond_isProbabilityMeasure hIoi_ne
  let κ : Kernel Bool ℝ :=
    Kernel.piecewise (measurableSet_singleton true)
      (Kernel.const Bool (γ[|Set.Ioi 0])) (Kernel.const Bool (γ[|Set.Iic 0]))
  have hκ_mk : IsMarkovKernel κ := ⟨fun b ↦ by
    rw [Kernel.piecewise_apply]
    split_ifs <;> [exact hp1; exact hp0]⟩
  have hμ_prob : IsProbabilityMeasure μ :=
    InformationTheory.instIsProbabilityMeasureUniformBoolMeasure
  let ρ : Measure (Bool × ℝ) := μ ⊗ₘ κ
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hfst : ρ.fst = μ := Measure.fst_compProd μ κ
  have hκ_false : κ false = γ[|Set.Iic 0] := by simp [κ, Kernel.piecewise_apply]
  have hκ_true : κ true = γ[|Set.Ioi 0] := by simp [κ, Kernel.piecewise_apply]
  have hsnd : ρ.snd = γ := by
    rw [Measure.snd_compProd]
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_fintype]
    simp only [Fintype.sum_bool, μ, InformationTheory.uniformBoolMeasure_singleton, hκ_false,
      hκ_true]
    rw [cond_apply measurableSet_Iic, cond_apply measurableSet_Ioi,
      gaussianReal_zero_one_Iic_zero, gaussianReal_zero_one_Ioi_zero]
    have hcancel : ∀ x : ℝ≥0∞, (2 : ℝ≥0∞)⁻¹⁻¹ * x * (2 : ℝ≥0∞)⁻¹ = x := fun x ↦ by
      rw [inv_inv, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    rw [hcancel, hcancel]
    have hunion : (Set.Ioi (0 : ℝ) ∩ s) ∪ (Set.Iic (0 : ℝ) ∩ s) = s := by
      ext y
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hys ↦ by
        rcases le_or_gt y 0 with h | h <;> [exact Or.inr ⟨h, hys⟩; exact Or.inl ⟨h, hys⟩]⟩
    have hdisj : Disjoint (Set.Ioi (0 : ℝ) ∩ s) (Set.Iic (0 : ℝ) ∩ s) := by
      simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, not_and]
      rintro y ⟨hy1, _⟩ hy2 _
      linarith
    rw [← measure_union hdisj (measurableSet_Iic.inter hs), hunion]
  have hAm : ∀ F, MeasurableSet (A F) := fun b ↦ by
    cases b <;> simp [A, measurableSet_Iic, measurableSet_Ioi]
  have hκA : ∀ b, κ b (A b) = 0 := fun b ↦ by
    cases b
    · rw [hκ_false, cond_apply measurableSet_Iic]
      have hinter : Set.Iic (0 : ℝ) ∩ A false = ∅ := by
        ext x; simp only [A, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, Set.mem_Iic,
          Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith
      rw [hinter, measure_empty, mul_zero]
    · rw [hκ_true, cond_apply measurableSet_Ioi]
      have hinter : Set.Ioi (0 : ℝ) ∩ A true = ∅ := by
        ext x; simp only [A, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith
      rw [hinter, measure_empty, mul_zero]
  have hcond_ae : ρ.condKernel =ᵐ[μ] κ := ProbabilityTheory.condKernel_compProd μ κ
  have hpA : ∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0 := by
    rw [hfst]
    filter_upwards [hcond_ae] with b hb
    rw [hb, hκA b]
  have hγ_real : ∀ b, γ.real (A b) = 1 / 2 := fun b ↦ by
    cases b
    · simp only [A, Bool.false_eq_true, ↓reduceIte]
      rw [measureReal_def, gaussianReal_zero_one_Ioi_zero]
      norm_num
    · simp only [A, ↓reduceIte]
      rw [measureReal_def, gaussianReal_zero_one_Iic_zero]
      norm_num
  have hpf_val : ∀ b, pf2esIntegrand (γ.real (A b)) = Real.log 2 := fun b ↦ by
    rw [hγ_real b, pf2esIntegrand_def]
    have h2 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, Real.log_inv, neg_neg]
  have hkl_val : ∀ b, klDiv (κ b) γ = ENNReal.ofReal (Real.log 2) := fun b ↦ by
    have hνc : γ (A b)ᶜ ≠ 0 := by
      cases b <;> [simpa [A] using hIic_ne; simpa [A] using hIoi_ne]
    have heq := klDiv_eq_klDiv_cond_add_pf2esIntegrand (hAm b) (hκA b) hνc
    have hκ_eq : κ b = γ[|(A b)ᶜ] := by
      cases b
      · rw [hκ_false]; congr 1; ext x; simp [A]
      · rw [hκ_true]; congr 1; ext x; simp [A]
    rw [← hκ_eq, klDiv_self, zero_add, hpf_val b] at heq
    exact heq
  have hmi_eq : mutualInfo ρ = ENNReal.ofReal (Real.log 2) := by
    rw [show ρ = μ ⊗ₘ κ from rfl, mutualInfo_compProd_eq_lintegral]
    change ∫⁻ b, klDiv (κ b) ρ.snd ∂μ = _
    rw [hsnd]
    simp_rw [hkl_val, lintegral_const, measure_univ, mul_one]
  have hmi_ne_top : mutualInfo ρ ≠ ⊤ := by rw [hmi_eq]; exact ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun F ↦ pf2esIntegrand (ρ.snd.real (A F))) ρ.fst :=
    Measurable.aestronglyMeasurable (measurable_of_countable _)
  have hpf_exact : pf2esExact ρ.fst ρ.snd A = Real.log 2 := by
    rw [pf2esExact_def, hfst, hsnd]
    simp_rw [hpf_val, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmi_toReal : (mutualInfo ρ).toReal = Real.log 2 := by
    rw [hmi_eq, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  refine ⟨ρ, hρ_prob, A, hsnd, hAm, hpA, hmi_ne_top, hmeas, ?_, ?_, ?_⟩
  · rw [hpf_exact]; exact Real.log_pos one_lt_two
  · rw [hpf_exact, hmi_toReal]
  · rw [hpf_exact, hmi_toReal]

/-- Continuous 2D batch independent-Gaussian non-vacuity witness on `Bool × (Fin 2 → ℝ)`:
using `indepGaussianMeasure 0 1` as the marginal `γ₂`, `A₂ false = Set.Ioi 0`, `A₂ true = ∅`,
and `μ₂ = (1/4) δ_false + (3/4) δ_true`, all hypotheses of `batch_pf2esExact_le_toReal_mutualInfo`
hold jointly with `0 < pf2esExact ρ₂.fst ρ₂.snd (fun b ↦ batchNonDomRegion 2 (A₂ b)) <
(mutualInfo ρ₂).toReal < ∞`. -/
theorem witness_continuous_batch_indepGaussian_strictGap :
    ∃ (ρ : Measure (Bool × (Fin 2 → ℝ))) (_ : IsProbabilityMeasure ρ) (A : Bool → Set ℝ),
      ρ.snd = indepGaussianMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
      (∀ F, MeasurableSet (A F)) ∧
      (∀ᵐ F ∂ρ.fst, ρ.condKernel F (batchNonDomRegion 2 (A F)) = 0) ∧
      mutualInfo ρ ≠ ⊤ ∧
      AEStronglyMeasurable
        (fun F ↦ pf2esIntegrand (ρ.snd.real (batchNonDomRegion 2 (A F)))) ρ.fst ∧
      0 < pf2esExact ρ.fst ρ.snd (fun F ↦ batchNonDomRegion 2 (A F)) ∧
      pf2esExact ρ.fst ρ.snd (fun F ↦ batchNonDomRegion 2 (A F)) < (mutualInfo ρ).toReal := by
  let γ₂ : Measure (Fin 2 → ℝ) := indepGaussianMeasure (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
  let D : Set (Fin 2 → ℝ) := batchDomRegion 2 (Set.Ioi 0)
  let N : Set (Fin 2 → ℝ) := batchNonDomRegion 2 (Set.Ioi 0)
  have hND : Nᶜ = D := by dsimp only [N, D]; rw [batchDomRegion_def]
  have hDN : Dᶜ = N := by dsimp only [N, D]; rw [batchDomRegion_def, compl_compl]
  have hN_meas : MeasurableSet N := measurableSet_batchNonDomRegion measurableSet_Ioi
  have hD_meas : MeasurableSet D := by rw [← hND]; exact hN_meas.compl
  have hD_pi : D = Set.univ.pi (fun _ : Fin 2 ↦ Set.Iic 0) := by
    ext h
    simp [D, batchDomRegion_def, batchNonDomRegion_def, Pi.le_def]
  have hγD : γ₂ D = (4 : ℝ≥0∞)⁻¹ := by
    dsimp only [γ₂]
    rw [hD_pi, indepGaussianMeasure_def, Measure.pi_pi, Fin.prod_univ_two,
      gaussianReal_zero_one_Iic_zero]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp))
      (by simp)).mp ?_
    rw [ENNReal.toReal_mul]
    norm_num
  have h34_sum : (3 / 4 : ℝ≥0∞) + (4 : ℝ≥0∞)⁻¹ = 1 := by
    have hne1 : (3 / 4 : ℝ≥0∞) + (4 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), by simp⟩
    refine (ENNReal.toReal_eq_toReal_iff' hne1 (by simp)).mp ?_
    rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by simp)]
    norm_num
  have hγN : γ₂ N = 3 / 4 := by
    rw [← hDN, measure_compl hD_meas (measure_ne_top _ _), measure_univ, hγD]
    exact ENNReal.sub_eq_of_eq_add (by simp) h34_sum.symm
  have hD_ne : γ₂ D ≠ 0 := by rw [hγD]; simp
  have hN_ne : γ₂ N ≠ 0 := by rw [hγN]; simp
  have hpD : IsProbabilityMeasure (γ₂[|D]) := cond_isProbabilityMeasure hD_ne
  have hpN : IsProbabilityMeasure (γ₂[|N]) := cond_isProbabilityMeasure hN_ne
  let μ₂ : Measure Bool :=
    (4⁻¹ : ℝ≥0) • Measure.dirac false + ((3 / 4 : ℝ≥0) • Measure.dirac true)
  have hμ₂_false : μ₂ {false} = (4 : ℝ≥0∞)⁻¹ := by simp [μ₂, ENNReal.smul_def]
  have hμ₂_true : μ₂ {true} = 3 / 4 := by simp [μ₂, ENNReal.smul_def]
  have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true), hμ₂_false, hμ₂_true,
      add_comm]
    exact h34_sum⟩
  let κ₂ : Kernel Bool (Fin 2 → ℝ) :=
    Kernel.piecewise (measurableSet_singleton true)
      (Kernel.const Bool (γ₂[|N])) (Kernel.const Bool (γ₂[|D]))
  have hκ₂_mk : IsMarkovKernel κ₂ := ⟨fun b ↦ by
    rw [Kernel.piecewise_apply]
    split_ifs <;> [exact hpN; exact hpD]⟩
  let ρ₂ : Measure (Bool × (Fin 2 → ℝ)) := μ₂ ⊗ₘ κ₂
  have hρ₂_prob : IsProbabilityMeasure ρ₂ := inferInstance
  have hfst : ρ₂.fst = μ₂ := Measure.fst_compProd μ₂ κ₂
  have hκ₂_false : κ₂ false = γ₂[|D] := by simp [κ₂, Kernel.piecewise_apply]
  have hκ₂_true : κ₂ true = γ₂[|N] := by simp [κ₂, Kernel.piecewise_apply]
  have hsnd : ρ₂.snd = γ₂ := by
    rw [Measure.snd_compProd]
    ext s hs
    rw [Measure.bind_apply hs κ₂.aemeasurable, lintegral_fintype]
    simp only [Fintype.sum_bool, hμ₂_false, hμ₂_true, hκ₂_false, hκ₂_true]
    rw [cond_apply hD_meas, cond_apply hN_meas, hγD, hγN]
    have h1 : (4 : ℝ≥0∞)⁻¹⁻¹ * γ₂ (D ∩ s) * (4 : ℝ≥0∞)⁻¹ = γ₂ (D ∩ s) := by
      rw [inv_inv, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
    have h2 : (3 / 4 : ℝ≥0∞)⁻¹ * γ₂ (N ∩ s) * (3 / 4 : ℝ≥0∞) = γ₂ (N ∩ s) := by
      rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
        (ENNReal.div_ne_top (by norm_num) (by norm_num)), one_mul]
    rw [h1, h2]
    have hunion : (N ∩ s) ∪ (D ∩ s) = s := by
      rw [← hDN]
      ext y
      by_cases hy : y ∈ D <;> simp [hy]
    have hdisj : Disjoint (N ∩ s) (D ∩ s) := by
      rw [← hDN, Set.disjoint_left]
      rintro y ⟨hyD, _⟩ ⟨hyD', _⟩
      exact hyD hyD'
    rw [← measure_union hdisj (hD_meas.inter hs), hunion]
  let A₂ : Bool → Set ℝ := fun b ↦ if b then ∅ else Set.Ioi 0
  have hAm : ∀ b, MeasurableSet (A₂ b) := fun b ↦ by
    cases b <;> simp [A₂, measurableSet_Ioi]
  have hκ₂_A_false : κ₂ false N = 0 := by
    rw [hκ₂_false, cond_apply hD_meas, ← hND, Set.compl_inter_self, measure_empty, mul_zero]
  have hcond_ae : ρ₂.condKernel =ᵐ[μ₂] κ₂ := ProbabilityTheory.condKernel_compProd μ₂ κ₂
  have hpA : ∀ᵐ b ∂ρ₂.fst, ρ₂.condKernel b (batchNonDomRegion 2 (A₂ b)) = 0 := by
    rw [hfst]
    filter_upwards [hcond_ae] with b hb
    rw [hb]
    cases b
    · simpa [A₂, N] using hκ₂_A_false
    · have hemp : batchNonDomRegion 2 (A₂ true) = ∅ := by
        ext h; simp [A₂, batchNonDomRegion_def]
      rw [hemp, measure_empty]
  have hkl_false : klDiv (κ₂ false) γ₂ = ENNReal.ofReal (Real.log 4) := by
    have heq := klDiv_eq_klDiv_cond_add_pf2esIntegrand hN_meas hκ₂_A_false
      (by rw [hND]; exact hD_ne)
    rw [hND, ← hκ₂_false, klDiv_self, zero_add, pf2esIntegrand_def] at heq
    have hN_real : γ₂.real N = 3 / 4 := by simp [measureReal_def, hγN]
    rw [hN_real] at heq
    have h4 : (1 : ℝ) - 3 / 4 = (4 : ℝ)⁻¹ := by norm_num
    rw [h4, Real.log_inv, neg_neg] at heq
    exact heq
  have hκ₂_true_D : κ₂ true D = 0 := by
    rw [hκ₂_true, cond_apply hN_meas, ← hDN, Set.compl_inter_self, measure_empty, mul_zero]
  have hkl_true : klDiv (κ₂ true) γ₂ = ENNReal.ofReal (Real.log (4 / 3)) := by
    have heq := klDiv_eq_klDiv_cond_add_pf2esIntegrand hD_meas hκ₂_true_D
      (by rw [hDN]; exact hN_ne)
    rw [hDN, ← hκ₂_true, klDiv_self, zero_add, pf2esIntegrand_def] at heq
    have hD_real : γ₂.real D = 1 / 4 := by simp [measureReal_def, hγD]
    rw [hD_real] at heq
    have h34 : (1 : ℝ) - 1 / 4 = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [h34, Real.log_inv, neg_neg] at heq
    exact heq
  have hmi_eq : mutualInfo ρ₂ =
      (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.log 4) +
        (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (Real.log (4 / 3)) := by
    rw [show ρ₂ = μ₂ ⊗ₘ κ₂ from rfl, mutualInfo_compProd_eq_lintegral]
    change ∫⁻ b, klDiv (κ₂ b) ρ₂.snd ∂μ₂ = _
    rw [hsnd, lintegral_fintype]
    simp only [Fintype.sum_bool, hμ₂_false, hμ₂_true, hkl_false, hkl_true]
    ring
  have h34_ne_top : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hmi_ne_top : mutualInfo ρ₂ ≠ ⊤ := by
    rw [hmi_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top h34_ne_top ENNReal.ofReal_ne_top⟩
  have hmeas : AEStronglyMeasurable
      (fun F ↦ pf2esIntegrand (ρ₂.snd.real (batchNonDomRegion 2 (A₂ F)))) ρ₂.fst :=
    Measurable.aestronglyMeasurable (measurable_of_countable _)
  have hpf_eq : pf2esExact ρ₂.fst ρ₂.snd (fun b ↦ batchNonDomRegion 2 (A₂ b)) =
      (1 / 4 : ℝ) * Real.log 4 := by
    rw [pf2esExact_def, hfst, hsnd, integral_fintype]
    · simp only [Fintype.sum_bool, smul_eq_mul]
      have hm_false : μ₂.real {false} = 1 / 4 := by simp [measureReal_def, hμ₂_false]
      have hm_true : μ₂.real {true} = 3 / 4 := by simp [measureReal_def, hμ₂_true]
      have hp_false : pf2esIntegrand (γ₂.real (batchNonDomRegion 2 (A₂ false))) = Real.log 4 := by
        change pf2esIntegrand (γ₂.real N) = Real.log 4
        rw [show γ₂.real N = 3 / 4 by simp [measureReal_def, hγN], pf2esIntegrand_def]
        have h14 : (1 : ℝ) - 3 / 4 = (4 : ℝ)⁻¹ := by norm_num
        rw [h14, Real.log_inv, neg_neg]
      have hp_true : pf2esIntegrand (γ₂.real (batchNonDomRegion 2 (A₂ true))) = 0 := by
        have hemp : batchNonDomRegion 2 (A₂ true) = ∅ := by
          ext h; simp [A₂, batchNonDomRegion_def]
        rw [hemp, measureReal_empty, pf2esIntegrand_zero]
      rw [hm_false, hm_true, hp_false, hp_true, mul_zero, zero_add]
    · exact Integrable.of_finite
  have hmi_toReal : (mutualInfo ρ₂).toReal =
      (1 / 4 : ℝ) * Real.log 4 + (3 / 4 : ℝ) * Real.log (4 / 3) := by
    rw [hmi_eq, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top h34_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
    norm_num
  refine ⟨ρ₂, hρ₂_prob, A₂, hsnd, hAm, hpA, hmi_ne_top, hmeas, ?_, ?_⟩
  · rw [hpf_eq]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [hpf_eq, hmi_toReal]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4)
      (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))]

/-- Combined non-vacuity theorem exhibiting simultaneously:
1. positive-definite GP posterior variance and non-diagonal `2 × 2` batch covariance with Cholesky
   factor `L * Lᵀ = Σ`,
2. an exact continuous truncated-Gaussian witness satisfying `pf2esExact_le_toReal_mutualInfo`
   with `0 < pf2esExact = (mutualInfo ρ).toReal < ∞`, and
3. a strict-gap continuous 2D batch `indepGaussianMeasure` witness satisfying
   `batch_pf2esExact_le_toReal_mutualInfo` with
   `0 < batch_pf2esExact < (mutualInfo ρ₂).toReal < ∞`.
-/
theorem nonvacuity_variationalBound_intendedDomain :
    (∃ (K Kxx Kx : Matrix (Fin 2) (Fin 2) ℝ) (kxx : ℝ) (kx : Fin 2 → ℝ),
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ kxx)
        (Matrix.replicateRow (Fin 1) kx) (Matrix.replicateCol (Fin 1) kx) K).PosDef ∧
      0 < gpPosteriorVar K kxx kx ∧
      (Matrix.fromBlocks Kxx Kxᵀ Kx K).PosDef ∧
      ∃ hCov : (gpPosteriorCov K Kxx Kx).PosDef,
        (gpPosteriorCovCholesky hCov).IsPosDiagLowerTriangular ∧
          gpPosteriorCovCholesky hCov * (gpPosteriorCovCholesky hCov)ᵀ =
            gpPosteriorCov K Kxx Kx) ∧
    (∃ (ρ : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure ρ) (A : Bool → Set ℝ),
      (∀ F, MeasurableSet (A F)) ∧
      (∀ᵐ F ∂ρ.fst, ρ.condKernel F (A F) = 0) ∧
      mutualInfo ρ ≠ ⊤ ∧
      AEStronglyMeasurable (fun F ↦ pf2esIntegrand (ρ.snd.real (A F))) ρ.fst ∧
      0 < pf2esExact ρ.fst ρ.snd A ∧
      pf2esExact ρ.fst ρ.snd A ≤ (mutualInfo ρ).toReal) ∧
    (∃ (ρ₂ : Measure (Bool × (Fin 2 → ℝ))) (_ : IsProbabilityMeasure ρ₂) (A₂ : Bool → Set ℝ),
      (∀ F, MeasurableSet (A₂ F)) ∧
      (∀ᵐ F ∂ρ₂.fst, ρ₂.condKernel F (batchNonDomRegion 2 (A₂ F)) = 0) ∧
      mutualInfo ρ₂ ≠ ⊤ ∧
      AEStronglyMeasurable
        (fun F ↦ pf2esIntegrand (ρ₂.snd.real (batchNonDomRegion 2 (A₂ F)))) ρ₂.fst ∧
      0 < pf2esExact ρ₂.fst ρ₂.snd (fun F ↦ batchNonDomRegion 2 (A₂ F)) ∧
      pf2esExact ρ₂.fst ρ₂.snd (fun F ↦ batchNonDomRegion 2 (A₂ F)) <
        (mutualInfo ρ₂).toReal) := by
  rcases witness_gpPosterior_posDef_cholesky with ⟨K, Kxx, Kx, kxx, kx, h1, h2, h3, h4⟩
  rcases witness_continuous_truncatedGaussian_pf2es with
    ⟨ρ, hρ, A, _, hAm, hpA, hmi, hmeas, hpos, hle, _⟩
  rcases witness_continuous_batch_indepGaussian_strictGap with
    ⟨ρ₂, hρ₂, A₂, _, hAm₂, hpA₂, hmi₂, hmeas₂, hpos₂, hlt₂⟩
  exact ⟨⟨K, Kxx, Kx, kxx, kx, h1, h2, h3, h4⟩,
    ⟨ρ, hρ, A, hAm, hpA, hmi, hmeas, hpos, hle⟩,
    ⟨ρ₂, hρ₂, A₂, hAm₂, hpA₂, hmi₂, hmeas₂, hpos₂, hlt₂⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_05411

end
