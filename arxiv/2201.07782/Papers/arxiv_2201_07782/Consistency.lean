module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07782.Model

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# GP Posterior Consistency, Correlation Bounds, and Mean Laws

This module formalizes the Gaussian process (GP) consistency framework from Sait Cakmak,
Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Section 6.1 and Appendices A and B) in Lean with standard axioms.

## Main declarations

- **Prior specification and correlations (Section 6.1)**: `GPPrior`, `IsConsistentGPPrior`,
  `exists_nontrivial_consistentGPPrior`, `corrMat`, `corrMat_mem_Ioo_of_posDef`, and
  `posteriorCov_corrMat_mem_Ioo`.
- **Counterexamples (`3 × 3`)**: `ceCovPSD`, `ceCovPSD_corrMat_tendsto_neg_one`, `ceCovInv`, and
  `ceCovInv_obsPosteriorCov_corrMat_lt_neg_one`.
- **Variance consistency**: `posteriorVar_loewner_bounds`, `posteriorCov_antitone`,
  `posteriorVar_antitone`, `tendsto_posteriorVar_zero_iff`, `ae_tendsto_posteriorVar_zero_iff`,
  and `exists_limit_posteriorVar_of_monotone`.
- **Mean consistency and exact posterior Gaussian laws**: `tendsto_posteriorCov_zero_of_tendsto`,
  `tendsto_posteriorMean_of_mem_sllnEvent`, `ae_tendsto_posteriorMean`,
  `exists_limit_posteriorMean_of_monotone`, `postMeanExp`, `postMeanVar`,
  `hasLaw_posteriorMean_obsMeasure`, `indepFun_posteriorMean_obsMeasure`,
  `hasLaw_posteriorMean_sub_obsMeasure`, `tendsto_postMeanExp`,
  `tendsto_mul_posteriorVar_of_tendsto_div`, and `tendsto_mul_postMeanVar_of_tendsto_div`.

## Source correspondence

From `main.tex`:

- Section 6.1: `GPPrior`, `IsConsistentGPPrior`.
- Section 6.1: `posteriorCov_corrMat_mem_Ioo` and
  counterexamples `ceCovPSD`, `ceCovInv`.
- Section 6.1: `tendsto_posteriorVar_zero_iff`,
  `ae_tendsto_posteriorVar_zero_iff`, `exists_limit_posteriorVar_of_monotone`.
- Section 6.1: `ae_tendsto_posteriorMean`,
  `exists_limit_posteriorMean_of_monotone`.
- Appendix A: `hasLaw_posteriorMean_obsMeasure`,
  `hasLaw_posteriorMean_sub_obsMeasure`, `tendsto_postMeanExp`,
  `tendsto_mul_postMeanVar_of_tendsto_div`.

## Formalization Notes

- Section 6.1: the
  pairwise strict correlation condition `-1 < Corr_0(c, c'; k) < 1` for `c ≠ c'` does not
  imply positive definiteness (or prevent `Corr_n → -1`) when `|C| ≥ 3`. Explicit `3 × 3`
  counterexamples (`ceCovPSD` and `ceCovInv`) are formalized here.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder NNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Prior Specification, Correlation Bounds, and Counterexamples -/

section GPConsistency

section PriorAndCorrelations

/-- GP prior specification `(μ₀, cov₀, σSq)` for contextual ranking and selection. -/
structure GPPrior (K C : Type*) where
  /-- Prior mean `μ₀ k c` for alternative `k` at context `c`. -/
  μ₀ : K → C → ℝ
  /-- Prior covariance matrix `cov₀ k` across contexts for alternative `k`. -/
  cov₀ : K → Matrix C C ℝ
  /-- Observation noise variance `σSq k c` for alternative `k` at context `c`. -/
  σSq : K → C → ℝ

/-- Standing GP consistency conditions: unique best alternative `πStar`, positive observation
variances `σSq k c > 0`, and strictly positive definite prior covariances `cov₀ k`. -/
structure IsConsistentGPPrior {K C : Type*} [Fintype C] (F : K → C → ℝ)
    (prior : GPPrior K C) (πStar : C → K) : Prop where
  /-- Strictly unique optimal alternative policy `πStar`. -/
  unique_best : IsUniqueBest F πStar
  /-- Strictly positive observation noise variances `σSq k c > 0`. -/
  noise_pos : ∀ k c, 0 < prior.σSq k c
  /-- Strictly positive definite prior covariance matrices `cov₀ k`. -/
  prior_posDef : ∀ k, (prior.cov₀ k).PosDef

lemma isConsistentGPPrior_def {K C : Type*} [Fintype C] (F : K → C → ℝ)
    (prior : GPPrior K C) (πStar : C → K) :
    IsConsistentGPPrior F prior πStar ↔
      IsUniqueBest F πStar ∧ (∀ k c, 0 < prior.σSq k c) ∧ (∀ k, (prior.cov₀ k).PosDef) :=
  ⟨fun h ↦ ⟨h.unique_best, h.noise_pos, h.prior_posDef⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp, grind =] lemma isConsistentGPPrior_iff {K C : Type*} [Fintype C] (F : K → C → ℝ)
    (prior : GPPrior K C) (πStar : C → K) :
    IsConsistentGPPrior F prior πStar ↔
      IsUniqueBest F πStar ∧ (∀ k c, 0 < prior.σSq k c) ∧ (∀ k, (prior.cov₀ k).PosDef) :=
  isConsistentGPPrior_def F prior πStar

/-- Existence of a correlated squared-exponential GP prior satisfying `IsConsistentGPPrior` on
`Fin 3 × Fin 2`. -/
theorem exists_nontrivial_consistentGPPrior :
    ∃ (F : Fin 3 → Fin 2 → ℝ) (prior : GPPrior (Fin 3) (Fin 2)) (πStar : Fin 2 → Fin 3),
      IsConsistentGPPrior F prior πStar := by
  let ctxVec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
  have hne : ctxVec 0 ≠ ctxVec 1 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [ctxVec] at this
  let prior : GPPrior (Fin 3) (Fin 2) :=
    { μ₀ := fun _ _ ↦ 0, cov₀ := fun _ ↦ sqExpKernel 1 ![1, 1] ctxVec, σSq := fun _ _ ↦ 1 }
  let F : Fin 3 → Fin 2 → ℝ := ![![3, 1], ![2, 4], ![0, 2]]
  let πStar : Fin 2 → Fin 3 := ![0, 1]
  refine ⟨F, prior, πStar, ⟨fun c k hk ↦ ?_, fun _ _ ↦ one_pos, fun _ ↦ ?_⟩⟩
  · fin_cases c <;> fin_cases k <;> simp [F, πStar] at hk ⊢ <;> norm_num
  · exact posDef_sqExpKernel_fin_two one_pos (fun i ↦ by fin_cases i <;> norm_num) hne

/-- Normalized correlation entry `M c c' / √(M c c * M c' c')` associated with matrix `M`. -/
def corrMat {C : Type*} (M : Matrix C C ℝ) (c c' : C) : ℝ :=
  M c c' / Real.sqrt (M c c * M c' c')

lemma corrMat_def {C : Type*} (M : Matrix C C ℝ) (c c' : C) :
    corrMat M c c' = M c c' / Real.sqrt (M c c * M c' c') := rfl

@[simp, grind =] lemma corrMat_apply {C : Type*} (M : Matrix C C ℝ) (c c' : C) :
    corrMat M c c' = M c c' / Real.sqrt (M c c * M c' c') := rfl

lemma corrMat_self_of_pos {C : Type*} {M : Matrix C C ℝ} {c : C} (hc : 0 < M c c) :
    corrMat M c c = 1 := by
  rw [corrMat_apply, Real.sqrt_mul_self hc.le, div_self hc.ne']

/-- Off-diagonal entries of `corrMat M` lie strictly in `(-1, 1)` when `M.PosDef`. -/
theorem corrMat_mem_Ioo_of_posDef {C : Type*} {M : Matrix C C ℝ} (hM : M.PosDef)
    {c c' : C} (hcc' : c ≠ c') : corrMat M c c' ∈ Set.Ioo (-1 : ℝ) 1 := by
  classical
  let v : C →₀ ℝ := Finsupp.single c (M c' c') - Finsupp.single c' (M c c')
  have hcc : 0 < M c c := hM.diag_pos
  have hc'c' : 0 < M c' c' := hM.diag_pos
  have hvne : v ≠ 0 := fun hv ↦ by
    have hvc : M c' c' = 0 := by
      simpa [v, hcc'.symm] using congrFun (congrArg DFunLike.coe hv) c
    exact hc'c'.ne' hvc
  have hsym : M c' c = M c c' := ((isHermitian_iff_isSymm.mp hM.isHermitian).apply c' c).symm
  have hv_sum : ∀ f : C → ℝ → ℝ, (∀ x, f x 0 = 0) → (∀ x a b, f x (a - b) = f x a - f x b) →
      v.sum f = f c (M c' c') - f c' (M c c') := fun f h0 hs ↦ by
    dsimp [v]
    rw [Finsupp.sum_sub_index (fun x a b ↦ hs x a b), Finsupp.sum_single_index (h0 c),
      Finsupp.sum_single_index (h0 c')]
  have hquad : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * M i j * xj) =
      M c' c' * (M c c * M c' c' - (M c c') ^ 2) := by
    rw [hv_sum _ (fun _ ↦ by simp) (fun i a b ↦ by
      simp only [Finsupp.sum, star_trivial, sub_mul, Finset.sum_sub_distrib])]
    rw [hv_sum _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring),
      hv_sum _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
    simp only [star_trivial, hsym]; ring
  have hpos := hM.2 hvne
  rw [hquad] at hpos
  have hdet : (M c c') ^ 2 < M c c * M c' c' := by nlinarith
  have hsq : (corrMat M c c') ^ 2 < 1 := by
    rw [corrMat_apply, div_pow, Real.sq_sqrt (mul_pos hcc hc'c').le]
    exact (div_lt_one (mul_pos hcc hc'c')).mpr hdet
  exact Set.mem_Ioo.mpr (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hsq))

/-- Posterior correlation `corrMat (posteriorCov ...)` stays in `(-1, 1)` for `c ≠ c'`. -/
theorem posteriorCov_corrMat_mem_Ioo {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) {c c' : C} (hcc' : c ≠ c') :
    corrMat (posteriorCov cov₀ σSq k N) c c' ∈ Set.Ioo (-1 : ℝ) 1 :=
  corrMat_mem_Ioo_of_posDef (posDef_posteriorCov hcov hσ N) hcc'

end PriorAndCorrelations

section CorrelationCounterexamples

/-- Singular PSD `3 × 3` equicorrelated matrix with diagonal `1` and off-diagonal `-1/2`. -/
def ceCovPSD : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1 / 2

lemma ceCovPSD_posSemidef : ceCovPSD.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; simp [ceCovPSD, eq_comm])) fun x ↦ ?_
  have hq : star x ⬝ᵥ (ceCovPSD *ᵥ x) =
      (1 / 2 : ℝ) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, ceCovPSD, Matrix.of_apply]
    norm_num; ring
  rw [hq]; positivity

lemma ceCovPSD_not_posDef : ¬ ceCovPSD.PosDef := by
  intro h
  have hv : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := h.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, ceCovPSD,
    Matrix.of_apply] at hpos
  norm_num at hpos

lemma ceCovPSD_corrMat_mem_Ioo {i j : Fin 3} (hij : i ≠ j) :
    corrMat ceCovPSD i j ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp [corrMat_apply, ceCovPSD, hij]; norm_num

/-- Counterexample: `ceCovPSD` has `Corr₀ ∈ (-1, 1)` yet `Corr_m 1 2 → -1` as `m → ∞`. -/
theorem ceCovPSD_corrMat_tendsto_neg_one :
    (∀ m : ℕ, corrMat (obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
        (fun _ : Fin m ↦ (0 : Fin 3))) 1 2 = -(3 * (m : ℝ) + 2) / (3 * (m : ℝ) + 4)) ∧
      Tendsto (fun m : ℕ ↦ corrMat (obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
        (fun _ : Fin m ↦ (0 : Fin 3))) 1 2) atTop (𝓝 (-1)) := by
  have hgram : ∀ m : ℕ,
      (obsGramMatrix (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
          (fun _ : Fin m ↦ (0 : Fin 3)))⁻¹ *ᵥ (fun _ : Fin m ↦ (1 : ℝ)) =
        fun _ ↦ ((m : ℝ) + 1)⁻¹ := by
    intro m
    let A := obsGramMatrix (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
      (fun _ : Fin m ↦ (0 : Fin 3))
    have hA : A.PosDef := posDef_obsGramMatrix (K := Fin 1) ceCovPSD_posSemidef (fun _ ↦ one_pos) _
    have hmul : A *ᵥ (fun _ : Fin m ↦ ((m : ℝ) + 1)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i; simp only [A, obsGramMatrix_apply, ceCovPSD, mulVec, dotProduct]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      calc ∑ j : Fin m, (1 + (if i = j then (1 : ℝ) else 0)) * ((m : ℝ) + 1)⁻¹
          = ∑ _j : Fin m, ((m : ℝ) + 1)⁻¹ +
              ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * ((m : ℝ) + 1)⁻¹ := by
            simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
        _ = (m : ℝ) * ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := by simp [Finset.sum_const]
        _ = 1 := by field_simp [hm1]
    have hinvA : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    calc A⁻¹ *ᵥ (fun _ : Fin m ↦ (1 : ℝ))
        = (A⁻¹ * A) *ᵥ (fun _ : Fin m ↦ ((m : ℝ) + 1)⁻¹) := by rw [← mulVec_mulVec, hmul]
      _ = fun _ ↦ ((m : ℝ) + 1)⁻¹ := by rw [hinvA, one_mulVec]
  have hcol : ∀ (m : ℕ) (a b : Fin 3),
      obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
          (fun _ : Fin m ↦ (0 : Fin 3)) a b =
        ceCovPSD a b - ceCovPSD a 0 * ceCovPSD b 0 * (m : ℝ) / ((m : ℝ) + 1) := by
    intro m a b
    let C0 := obsCrossCov (fun _ : Fin 1 ↦ ceCovPSD) 0 (fun _ : Fin m ↦ (0 : Fin 3))
    let A := obsGramMatrix (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
      (fun _ : Fin m ↦ (0 : Fin 3))
    have hprod : (C0 * (A⁻¹ * C0ᵀ)) a b =
        ceCovPSD a 0 * ceCovPSD b 0 * (m : ℝ) / ((m : ℝ) + 1) := by
      have hvec : (A⁻¹ *ᵥ (C0ᵀ.col b)) = fun _ ↦ ceCovPSD b 0 * ((m : ℝ) + 1)⁻¹ := by
        have hcolb : C0ᵀ.col b = ceCovPSD b 0 • (fun _ : Fin m ↦ (1 : ℝ)) := by
          ext i; simp [C0, obsCrossCov_apply]
        rw [hcolb, mulVec_smul, hgram m]; ext i; simp
      rw [Matrix.mul_apply]
      have hrow : ∀ i : Fin m, (A⁻¹ * C0ᵀ) i b = (A⁻¹ *ᵥ (C0ᵀ.col b)) i := fun i ↦ by
        simp [mulVec, dotProduct, Matrix.mul_apply]
      simp_rw [hrow, hvec]; simp [C0, obsCrossCov_apply, Finset.sum_const]; ring
    rw [obsPosteriorCov_def, Matrix.sub_apply, Matrix.mul_assoc]
    exact congrArg (ceCovPSD a b - ·) hprod
  have hformula : ∀ m : ℕ, corrMat (obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
      (fun _ : Fin m ↦ (0 : Fin 3))) 1 2 = -(3 * (m : ℝ) + 2) / (3 * (m : ℝ) + 4) := by
    intro m
    have h11 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
        (fun _ : Fin m ↦ (0 : Fin 3)) 1 1 = (3 * (m : ℝ) + 4) / (4 * ((m : ℝ) + 1)) := by
      rw [hcol m 1 1]; simp [ceCovPSD]; field_simp; ring
    have h22 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
        (fun _ : Fin m ↦ (0 : Fin 3)) 2 2 = (3 * (m : ℝ) + 4) / (4 * ((m : ℝ) + 1)) := by
      rw [hcol m 2 2]; simp [ceCovPSD]; field_simp; ring
    have h12 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovPSD) (fun _ _ ↦ 1) 0
        (fun _ : Fin m ↦ (0 : Fin 3)) 1 2 = -(3 * (m : ℝ) + 2) / (4 * ((m : ℝ) + 1)) := by
      rw [hcol m 1 2]; simp [ceCovPSD]; field_simp; ring
    have hpos : 0 < (3 * (m : ℝ) + 4) / (4 * ((m : ℝ) + 1)) := by positivity
    rw [corrMat_apply, h11, h22, h12, Real.sqrt_mul_self hpos.le]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : 3 * (m : ℝ) + 4 ≠ 0)]
  refine ⟨hformula, ?_⟩
  simp_rw [hformula]
  have hev : ∀ᶠ m : ℕ in atTop,
      -(3 * (m : ℝ) + 2) / (3 * (m : ℝ) + 4) = -(3 + 2 / (m : ℝ)) / (3 + 4 / (m : ℝ)) := by
    filter_upwards [eventually_ne_atTop 0] with m hm
    field_simp [Nat.cast_ne_zero.mpr hm]
  rw [tendsto_congr' hev, show (-1 : ℝ) = -(3 + 0) / (3 + 0) by norm_num]
  have htop := tendsto_natCast_atTop_atTop (R := ℝ)
  exact ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htop)).neg).div
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htop)) (by norm_num)

/-- Invertible indefinite `3 × 3` symmetric matrix with unit diagonal and off-diagonal `-2/3`. -/
def ceCovInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -2 / 3

lemma ceCovInv_isUnit : IsUnit ceCovInv := by
  let invM : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then -3 / 5 else -6 / 5
  refine isUnit_iff_exists_inv.mpr ⟨invM, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ceCovInv, invM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma ceCovInv_not_posDef : ¬ ceCovInv.PosDef := by
  intro h
  have hv : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hpos := h.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, ceCovInv,
    Matrix.of_apply] at hpos
  norm_num at hpos

lemma ceCovInv_corrMat_mem_Ioo {i j : Fin 3} (hij : i ≠ j) :
    corrMat ceCovInv i j ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp [corrMat_apply, ceCovInv, hij]; norm_num

/-- Counterexample: invertible `ceCovInv` has `Corr₀ ∈ (-1, 1)` yet `Corr₁ 1 2 < -1`. -/
theorem ceCovInv_obsPosteriorCov_corrMat_lt_neg_one :
    corrMat (obsPosteriorCov (fun _ : Fin 1 ↦ ceCovInv) (fun _ _ ↦ 1) 0
        (fun _ : Fin 1 ↦ (0 : Fin 3))) 1 2 < -1 := by
  let A := obsGramMatrix (fun _ : Fin 1 ↦ ceCovInv) (fun _ _ ↦ 1) 0
    (fun _ : Fin 1 ↦ (0 : Fin 3))
  have hAinv : A⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [A, obsGramMatrix_apply, ceCovInv, Matrix.mul_apply]; norm_num
  have h11 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovInv) (fun _ _ ↦ 1) 0
      (fun _ : Fin 1 ↦ (0 : Fin 3)) 1 1 = 7 / 9 := by
    rw [obsPosteriorCov_def, Matrix.sub_apply, hAinv]
    simp [obsCrossCov_apply, ceCovInv, Matrix.mul_apply]; norm_num
  have h22 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovInv) (fun _ _ ↦ 1) 0
      (fun _ : Fin 1 ↦ (0 : Fin 3)) 2 2 = 7 / 9 := by
    rw [obsPosteriorCov_def, Matrix.sub_apply, hAinv]
    simp [obsCrossCov_apply, ceCovInv, Matrix.mul_apply]; norm_num
  have h12 : obsPosteriorCov (fun _ : Fin 1 ↦ ceCovInv) (fun _ _ ↦ 1) 0
      (fun _ : Fin 1 ↦ (0 : Fin 3)) 1 2 = -8 / 9 := by
    rw [obsPosteriorCov_def, Matrix.sub_apply, hAinv]
    simp [obsCrossCov_apply, ceCovInv, Matrix.mul_apply]; norm_num
  rw [corrMat_apply, h11, h22, h12, Real.sqrt_mul_self (by norm_num)]; norm_num

end CorrelationCounterexamples

section VarianceConsistency

private lemma inv_le_inv_of_posDef {C : Type*} [Fintype C] [DecidableEq C]
    {A B : Matrix C C ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let _ := hA.isUnit.invertible
  let _ := hA.inv.isUnit.invertible
  let _ := hB.isUnit.invertible
  have h1 : (Matrix.fromBlocks A (1 : Matrix C C ℝ) 1 A⁻¹).PosSemidef := by
    have h1' : (Matrix.fromBlocks A (1 : Matrix C C ℝ) (1 : Matrix C C ℝ)ᴴ A⁻¹).PosSemidef := by
      rw [Matrix.PosDef.fromBlocks₂₂ A 1 hA.inv]
      simpa [Matrix.inv_inv_of_invertible A] using (PosSemidef.zero : (0 : Matrix C C ℝ).PosSemidef)
    simpa [conjTranspose_one] using h1'
  have h2 : (Matrix.fromBlocks (B - A) 0 0 (0 : Matrix C C ℝ)).PosSemidef := by
    have hBA := Matrix.le_iff.mp hAB
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [isHermitian_iff_isSymm]; ext i j; cases i <;> cases j <;>
        simp [(isHermitian_iff_isSymm.mp hBA.isHermitian).apply]
    · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      simpa [dotProduct, mulVec] using hBA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hsum : (Matrix.fromBlocks B (1 : Matrix C C ℝ) 1 A⁻¹).PosSemidef := by
    convert h1.add h2 using 1; rw [fromBlocks_add]; simp [add_sub_cancel]
  have hsum' : (Matrix.fromBlocks B (1 : Matrix C C ℝ) (1 : Matrix C C ℝ)ᴴ A⁻¹).PosSemidef := by
    simpa [conjTranspose_one] using hsum
  rw [Matrix.PosDef.fromBlocks₁₁ 1 A⁻¹ hB] at hsum'
  simpa [Matrix.le_iff] using hsum'

private lemma exists_le_smul_one_of_posSemidef {C : Type*} [Finite C] [DecidableEq C]
    {Q : Matrix C C ℝ} (hQ : Q.PosSemidef) : ∃ M : ℝ, 0 < M ∧ Q ≤ M • (1 : Matrix C C ℝ) := by
  let _ := Fintype.ofFinite C
  let M : ℝ := 1 + ∑ i : C, ∑ j : C, |Q i j|
  have hM : 0 < M := by positivity
  have hHerm : (M • (1 : Matrix C C ℝ) - Q).IsHermitian := by
    refine (IsHermitian.sub ?_ hQ.isHermitian)
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  refine ⟨M, hM, Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_)⟩
  have hbound : star x ⬝ᵥ (Q *ᵥ x) ≤ M * (star x ⬝ᵥ x) := by
    have hxx : ∀ i j : C, |x i * x j| ≤ star x ⬝ᵥ x := fun i j ↦ by
      have hi : x i ^ 2 ≤ star x ⬝ᵥ x := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun a _ ↦ sq_nonneg (x a)) (Finset.mem_univ i)
      have hj : x j ^ 2 ≤ star x ⬝ᵥ x := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun a _ ↦ sq_nonneg (x a)) (Finset.mem_univ j)
      have h2 : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      linarith
    calc star x ⬝ᵥ (Q *ᵥ x)
        = ∑ i : C, ∑ j : C, Q i j * (x i * x j) := by
          simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ i : C, ∑ j : C, |Q i j| * |x i * x j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i : C, ∑ j : C, |Q i j| * (star x ⬝ᵥ x) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)
      _ = (∑ i : C, ∑ j : C, |Q i j|) * (star x ⬝ᵥ x) := by simp_rw [← Finset.sum_mul]
      _ ≤ M * (star x ⬝ᵥ x) := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  simp only [star_trivial, dotProduct_sub, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at hbound ⊢
  linarith

/-- Positive-definite matrices on finite `C` admit positive two-sided Loewner scalar bounds. -/
theorem exists_loewner_bounds_of_posDef {C : Type*} [Finite C] [DecidableEq C]
    {P : Matrix C C ℝ} (hP : P.PosDef) :
    ∃ c_min C_max : ℝ, 0 < c_min ∧ 0 < C_max ∧
      c_min • (1 : Matrix C C ℝ) ≤ P ∧ P ≤ C_max • (1 : Matrix C C ℝ) := by
  let _ := Fintype.ofFinite C
  obtain ⟨C_max, hC_max, hupper⟩ := exists_le_smul_one_of_posSemidef hP.posSemidef
  obtain ⟨M₁, hM₁, hinv_upper⟩ := exists_le_smul_one_of_posSemidef hP.inv.posSemidef
  have hM₁_pos : (M₁ • (1 : Matrix C C ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal]; exact PosDef.diagonal fun _ ↦ hM₁
  have hinv_eq : (M₁ • (1 : Matrix C C ℝ))⁻¹ = M₁⁻¹ • (1 : Matrix C C ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hM₁.ne', one_smul]
  have hlower := inv_le_inv_of_posDef hP.inv hM₁_pos hinv_upper
  let _ := hP.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible P, hinv_eq] at hlower
  exact ⟨M₁⁻¹, C_max, inv_pos.mpr hM₁, hC_max, hlower, hupper⟩

/-- Uniform two-sided Loewner bounds on `posteriorVar cov₀ σSq k N c` in terms of `N c`. -/
theorem posteriorVar_loewner_bounds {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) :
    ∃ c_min C_max : ℝ, 0 < c_min ∧ 0 < C_max ∧ ∀ (N : C → ℕ) (c : C),
      (C_max + (N c : ℝ) / σSq k c)⁻¹ ≤ posteriorVar cov₀ σSq k N c ∧
        posteriorVar cov₀ σSq k N c ≤ (c_min + (N c : ℝ) / σSq k c)⁻¹ := by
  obtain ⟨c_min, C_max, hc_min, hC_max, hlo, hhi⟩ := exists_loewner_bounds_of_posDef hcov.inv
  refine ⟨c_min, C_max, hc_min, hC_max, fun N c ↦ ?_⟩
  let D : Matrix C C ℝ := Matrix.diagonal fun c' ↦ (N c' : ℝ) / σSq k c'
  let D_lo : Matrix C C ℝ := Matrix.diagonal fun c' ↦ c_min + (N c' : ℝ) / σSq k c'
  let D_hi : Matrix C C ℝ := Matrix.diagonal fun c' ↦ C_max + (N c' : ℝ) / σSq k c'
  have hD_lo : D_lo.PosDef := PosDef.diagonal fun c' ↦ by have := hσ c'; positivity
  have hD_hi : D_hi.PosDef := PosDef.diagonal fun c' ↦ by have := hσ c'; positivity
  have hPN : (posteriorPrecision cov₀ σSq k N).PosDef := posDef_posteriorPrecision hcov hσ N
  have h_le1 : D_lo ≤ posteriorPrecision cov₀ σSq k N := by
    rw [show D_lo = c_min • (1 : Matrix C C ℝ) + D by
      rw [Matrix.smul_one_eq_diagonal, diagonal_add], posteriorPrecision_def]
    exact add_le_add hlo le_rfl
  have h_le2 : posteriorPrecision cov₀ σSq k N ≤ D_hi := by
    rw [show D_hi = C_max • (1 : Matrix C C ℝ) + D by
      rw [Matrix.smul_one_eq_diagonal, diagonal_add], posteriorPrecision_def]
    exact add_le_add hhi le_rfl
  have hinv_lo := inv_le_inv_of_posDef hD_lo hPN h_le1
  have hinv_hi := inv_le_inv_of_posDef hPN hD_hi h_le2
  have hD_lo_inv : D_lo⁻¹ = Matrix.diagonal fun c' ↦ (c_min + (N c' : ℝ) / σSq k c')⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext c'
    exact mul_inv_cancel₀ (by have := hσ c'; positivity : c_min + (N c' : ℝ) / σSq k c' ≠ 0)
  have hD_hi_inv : D_hi⁻¹ = Matrix.diagonal fun c' ↦ (C_max + (N c' : ℝ) / σSq k c')⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext c'
    exact mul_inv_cancel₀ (by have := hσ c'; positivity : C_max + (N c' : ℝ) / σSq k c' ≠ 0)
  rw [hD_lo_inv] at hinv_lo; rw [hD_hi_inv] at hinv_hi
  have d1 := (Matrix.le_iff.mp hinv_hi).diag_nonneg (i := c)
  have d2 := (Matrix.le_iff.mp hinv_lo).diag_nonneg (i := c)
  simp only [Matrix.sub_apply, diagonal_apply_eq] at d1 d2
  exact ⟨sub_nonneg.mp d1, sub_nonneg.mp d2⟩

/-- Loewner antitonicity of `posteriorCov` in the per-context sample-count function `N`. -/
theorem posteriorCov_antitone {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {N₁ N₂ : C → ℕ} (hN : ∀ c, N₁ c ≤ N₂ c) :
    posteriorCov cov₀ σSq k N₂ ≤ posteriorCov cov₀ σSq k N₁ := by
  refine inv_le_inv_of_posDef (posDef_posteriorPrecision hcov hσ N₁)
    (posDef_posteriorPrecision hcov hσ N₂) ?_
  rw [Matrix.le_iff, posteriorPrecision_def, posteriorPrecision_def, add_sub_add_left_eq_sub,
    Matrix.diagonal_sub]
  exact PosSemidef.diagonal fun c ↦
    sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hN c)) (hσ c).le)

/-- Pointwise antitonicity of `posteriorVar` in the per-context sample-count function `N`. -/
theorem posteriorVar_antitone {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {N₁ N₂ : C → ℕ} (hN : ∀ c, N₁ c ≤ N₂ c)
    (c : C) :
    posteriorVar cov₀ σSq k N₂ c ≤ posteriorVar cov₀ σSq k N₁ c := by
  have d := (Matrix.le_iff.mp (posteriorCov_antitone hcov hσ hN)).diag_nonneg (i := c)
  simpa [Matrix.sub_apply, posteriorVar_def] using sub_nonneg.mp d

lemma posteriorVar_le_prior {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c : C) :
    posteriorVar cov₀ σSq k N c ≤ cov₀ k c c := by
  simpa [show (fun _ : C ↦ (0 : ℕ)) = 0 from rfl, posteriorVar_zero hcov c] using
    posteriorVar_antitone hcov hσ (fun x ↦ Nat.zero_le (N x)) c

/-- `posteriorVar cov₀ σSq k (N n) c → 0` if and only if `N n c → ∞`. -/
theorem tendsto_posteriorVar_zero_iff {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : ℕ → C → ℕ) (c : C) :
    Tendsto (fun n ↦ posteriorVar cov₀ σSq k (N n) c) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ N n c) atTop atTop := by
  obtain ⟨c_min, C_max, hc_min, hC_max, hbounds⟩ := posteriorVar_loewner_bounds hcov hσ
  constructor
  · intro hzero
    have hinv_zero : Tendsto (fun n ↦ (C_max + (N n c : ℝ) / σSq k c)⁻¹) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun n ↦ inv_nonneg.mpr (by have := hσ c; positivity)) (fun n ↦ (hbounds (N n) c).1)
    have hinv_gt : Tendsto (fun n ↦ (C_max + (N n c : ℝ) / σSq k c)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_zero
        (Eventually.of_forall fun n ↦ inv_pos.mpr (by have := hσ c; positivity))
    have hden_top : Tendsto (fun n ↦ C_max + (N n c : ℝ) / σSq k c) atTop atTop :=
      (hinv_gt.inv_tendsto_nhdsGT_zero).congr fun n ↦ inv_inv _
    have hdiv_top : Tendsto (fun n ↦ (N n c : ℝ) / σSq k c) atTop atTop :=
      (hden_top.atTop_add (tendsto_const_nhds (x := -C_max))).congr fun n ↦ by ring
    exact tendsto_natCast_atTop_iff.mp (by
      simpa [div_mul_cancel₀ _ (hσ c).ne'] using hdiv_top.atTop_mul_const (hσ c))
  · intro htop
    have hden_top : Tendsto (fun n ↦ c_min + (N n c : ℝ) / σSq k c) atTop atTop :=
      tendsto_const_nhds.add_atTop ((tendsto_natCast_atTop_iff.mpr htop).atTop_div_const (hσ c))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hden_top)
      (fun n ↦ (posteriorVar_pos hcov hσ (N n) c).le) (fun n ↦ (hbounds (N n) c).2)

/-- Almost-sure equivalence between `posteriorVar → 0` and `N n ω c → ∞`. -/
theorem ae_tendsto_posteriorVar_zero_iff {Ω K C : Type*} [MeasurableSpace Ω]
    [Fintype C] [DecidableEq C] (P : Measure Ω) {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : ℕ → Ω → C → ℕ) (c : C) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorVar cov₀ σSq k (N n ω) c) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ N n ω c) atTop atTop) :=
  eventually_congr (Eventually.of_forall fun ω ↦
    tendsto_posteriorVar_zero_iff hcov hσ (fun n ↦ N n ω) c)

/-- Monotone nondecreasing sample counts induce a nonnegative limiting `posteriorVar`. -/
theorem exists_limit_posteriorVar_of_monotone {K C : Type*} [Fintype C] [DecidableEq C]
    {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {N : ℕ → C → ℕ}
    (hN : ∀ n c', N n c' ≤ N (n + 1) c') (c : C) :
    ∃ v_inf : ℝ, 0 ≤ v_inf ∧ Tendsto (fun n ↦ posteriorVar cov₀ σSq k (N n) c) atTop (𝓝 v_inf) := by
  have hanti : Antitone (fun n ↦ posteriorVar cov₀ σSq k (N n) c) :=
    antitone_nat_of_succ_le fun n ↦ posteriorVar_antitone hcov hσ (hN n) c
  have hbdd : BddBelow (Set.range fun n ↦ posteriorVar cov₀ σSq k (N n) c) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (posteriorVar_pos hcov hσ (N n) c).le⟩
  exact ⟨⨅ n, posteriorVar cov₀ σSq k (N n) c,
    le_ciInf fun n ↦ (posteriorVar_pos hcov hσ (N n) c).le, tendsto_atTop_ciInf hanti hbdd⟩

end VarianceConsistency

section MeanConsistencyAndLaws

variable {K C : Type*} [Fintype C] [DecidableEq C]

lemma abs_posteriorCov_le_sqrt {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c b : C) :
    |posteriorCov cov₀ σSq k N c b| ≤
      Real.sqrt (posteriorVar cov₀ σSq k N c * posteriorVar cov₀ σSq k N b) := by
  by_cases hcb : c = b
  · subst hcb; rw [← posteriorVar_def, Real.sqrt_mul_self (posteriorVar_pos hcov hσ N c).le,
      abs_of_pos (posteriorVar_pos hcov hσ N c)]
  · have hcorr := posteriorCov_corrMat_mem_Ioo hcov hσ N hcb
    have hden : 0 < Real.sqrt (posteriorVar cov₀ σSq k N c * posteriorVar cov₀ σSq k N b) :=
      Real.sqrt_pos.mpr (mul_pos (posteriorVar_pos hcov hσ N c) (posteriorVar_pos hcov hσ N b))
    have habs : |corrMat (posteriorCov cov₀ σSq k N) c b| < 1 := abs_lt.mpr ⟨hcorr.1, hcorr.2⟩
    rw [corrMat_apply, ← posteriorVar_def, ← posteriorVar_def, abs_div,
      abs_of_pos hden, div_lt_one hden] at habs
    exact habs.le

/-- If `N n c → ∞`, every row entry `posteriorCov ... (N n) c b` converges to `0`. -/
theorem tendsto_posteriorCov_zero_of_tendsto {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {N : ℕ → C → ℕ} {c : C}
    (hNc : Tendsto (fun n ↦ N n c) atTop atTop) (b : C) :
    Tendsto (fun n ↦ posteriorCov cov₀ σSq k (N n) c b) atTop (𝓝 0) := by
  have hv0 := (tendsto_posteriorVar_zero_iff hcov hσ N c).mpr hNc
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (posteriorVar cov₀ σSq k (N n) c * cov₀ k b b))
      atTop (𝓝 0) := by simpa using (hv0.mul_const (cov₀ k b b)).sqrt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_posteriorCov_le_sqrt hcov hσ (N n) c b).trans <| Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (posteriorVar_le_prior hcov hσ (N n) b)
      (posteriorVar_pos hcov hσ (N n) c).le)

/-- Pathwise consistency `posteriorMean → F k c` on `sllnEvent F` when `N n k c → ∞`. -/
theorem tendsto_posteriorMean_of_mem_sllnEvent {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {F : K → C → ℝ} {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c)
    {ω : ObsSpace K C} (hω : ω ∈ sllnEvent F) {N : ℕ → K → C → ℕ} {c : C}
    (hNc : Tendsto (fun n ↦ N n k c) atTop atTop) :
    Tendsto (fun n ↦ posteriorMean μ₀ cov₀ σSq k (N n k) (sampleSum ω (N n) k) c)
      atTop (𝓝 (F k c)) := by
  let yBar (n : ℕ) (b : C) : ℝ :=
    if N n k b = 0 then F k b else (∑ m ∈ Finset.range (N n k b), ω m (k, b)) / (N n k b : ℝ)
  have hy : ∀ n b, (N n k b : ℝ) * yBar n b = sampleSum ω (N n) k b := fun n b ↦ by
    by_cases h0 : N n k b = 0
    · simp [yBar, h0, sampleSum_def]
    · simp [yBar, h0, sampleSum_def, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ).mpr h0)]
  have hmean_eq : ∀ n, posteriorMean μ₀ cov₀ σSq k (N n k) (sampleSum ω (N n) k) c =
      yBar n c + (posteriorCov cov₀ σSq k (N n k) *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - yBar n))) c :=
    fun n ↦ congrFun (posteriorMean_eq_add_residual hcov hσ (N n k) _ (yBar n) (hy n)) c
  simp_rw [hmean_eq]
  have hy_lim : Tendsto (fun n ↦ yBar n c) atTop (𝓝 (F k c)) :=
    ((hω k c).comp hNc).congr'
      (by filter_upwards [hNc.eventually_ne_atTop 0] with n hn; simp [yBar, hn])
  have hbound : ∀ b : C, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |((cov₀ k)⁻¹ *ᵥ (μ₀ k - yBar n)) b| ≤ M := by
    intro b
    choose B hB0 hB using fun b' ↦ exists_bound_sampleMean_of_mem_sllnEvent hω k b'
    refine ⟨∑ b' : C, |(cov₀ k)⁻¹ b b'| * (|μ₀ k b'| + B b'),
      Finset.sum_nonneg fun b' _ ↦ mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (hB0 b')),
      fun n ↦ ?_⟩
    simp only [mulVec, dotProduct, Pi.sub_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl (hB b' (N n k b'))))
      (abs_nonneg _)
  have herr :
      Tendsto (fun n ↦ (posteriorCov cov₀ σSq k (N n k) *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - yBar n))) c)
        atTop (𝓝 0) := by
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset C))]
    refine tendsto_finsetSum _ fun b _ ↦ ?_
    obtain ⟨M, _, hM⟩ := hbound b
    have hcov0 := tendsto_posteriorCov_zero_of_tendsto hcov hσ (N := fun n ↦ N n k) hNc b
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hcov0.abs.mul_const M) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
  simpa using hy_lim.add herr

/-- Almost-sure posterior mean consistency `posteriorMean → F k c` when `N n ω k c → ∞`. -/
theorem ae_tendsto_posteriorMean {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {F : K → C → ℝ} [Fintype K] (hcov : ∀ k, (cov₀ k).PosDef) (hσ : ∀ k c, 0 < σSq k c)
    (N : ℕ → ObsSpace K C → K → C → ℕ) (k : K) (c : C)
    (hN : ∀ᵐ ω ∂obsMeasure F σSq hσ, Tendsto (fun n ↦ N n ω k c) atTop atTop) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ,
      Tendsto (fun n ↦ posteriorMean μ₀ cov₀ σSq k (N n ω k) (sampleSum ω (N n ω) k) c)
        atTop (𝓝 (F k c)) := by
  filter_upwards [ae_tendsto_sampleMean_obsMeasure F σSq hσ, hN] with ω hω hNc
  exact tendsto_posteriorMean_of_mem_sllnEvent (hcov k) (hσ k) hω hNc

private lemma tendsto_atTop_of_monotone_not_eventually_eq {f : ℕ → ℕ} (hmono : Monotone f)
    (hfin : ¬ ∃ M : ℕ, ∀ᶠ n in atTop, f n = M) : Tendsto f atTop atTop := by
  classical
  by_contra hnot; rw [tendsto_atTop_atTop] at hnot; push Not at hnot; obtain ⟨M, hM⟩ := hnot
  have hlt : ∀ n : ℕ, f n < M := fun n ↦ let ⟨a, hna, ha⟩ := hM n; lt_of_le_of_lt (hmono hna) ha
  have hne : (Finset.filter (fun m ↦ ∃ n, f n = m) (Finset.range M)).Nonempty :=
    ⟨f 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt 0), 0, rfl⟩⟩
  let M₀ := (Finset.filter (fun m ↦ ∃ n, f n = m) (Finset.range M)).max' hne
  obtain ⟨n₀, hn₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  refine hfin ⟨M₀, eventually_atTop.mpr ⟨n₀, fun n hn ↦ le_antisymm ?_ ?_⟩⟩
  · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt n), n, rfl⟩)
  · change (Finset.filter (fun m ↦ ∃ n, f n = m) (Finset.range M)).max' hne ≤ f n
    rw [← hn₀]; exact hmono hn

/-- Monotone nondecreasing sample counts induce a convergent limit for `posteriorMean` on
`sllnEvent F`. -/
theorem exists_limit_posteriorMean_of_monotone {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {F : K → C → ℝ} {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c)
    {ω : ObsSpace K C} (hω : ω ∈ sllnEvent F) {N : ℕ → C → ℕ}
    (hN : ∀ n c', N n c' ≤ N (n + 1) c') (c : C) :
    ∃ μ_inf : ℝ, Tendsto (fun n ↦ posteriorMean μ₀ cov₀ σSq k (N n)
      (fun b ↦ ∑ m ∈ Finset.range (N n b), ω m (k, b)) c) atTop (𝓝 μ_inf) := by
  classical
  let S (n : ℕ) (b : C) : ℝ := ∑ m ∈ Finset.range (N n b), ω m (k, b)
  let μ (n : ℕ) : C → ℝ := posteriorMean μ₀ cov₀ σSq k (N n) (S n)
  let isFin (b : C) : Prop := ∃ M : ℕ, ∀ᶠ n in atTop, N n b = M
  have hinf_lim : ∀ b : C, ¬ isFin b → Tendsto (fun n ↦ μ n b) atTop (𝓝 (F k b)) := by
    intro b hb
    have htop := tendsto_atTop_of_monotone_not_eventually_eq
      (monotone_nat_of_le_succ fun n ↦ hN n b) hb
    let N' : ℕ → K → C → ℕ := fun n _ c' ↦ N n c'
    exact (tendsto_posteriorMean_of_mem_sllnEvent (μ₀ := μ₀) (cov₀ := cov₀) (σSq := σSq)
      (N := N') hcov hσ hω htop).congr fun _ ↦ rfl
  by_cases hc : ¬ isFin c
  · exact ⟨F k c, hinf_lim c hc⟩
  · push Not at hc
    let C_fin := {b : C // isFin b}
    let M_fin (a : C_fin) : ℕ := Classical.choose a.2
    have hev_all : ∀ᶠ n in atTop, ∀ a : C_fin, N n a.1 = M_fin a :=
      eventually_all.mpr fun a ↦ Classical.choose_spec a.2
    let P₀ := (cov₀ k)⁻¹
    let A_fin : Matrix C_fin C_fin ℝ :=
      P₀.submatrix Subtype.val Subtype.val +
        Matrix.diagonal fun a : C_fin ↦ (M_fin a : ℝ) / σSq k a.1
    have hA_fin : A_fin.PosDef :=
      (hcov.inv.submatrix Subtype.val_injective).add_posSemidef
        (PosSemidef.diagonal fun a ↦ div_nonneg (Nat.cast_nonneg _) (hσ a.1).le)
    let rhs (n : ℕ) (a : C_fin) : ℝ :=
      (P₀ *ᵥ μ₀ k) a.1 + (∑ m ∈ Finset.range (M_fin a), ω m (k, a.1)) / σSq k a.1 -
        ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ isFin b), P₀ a.1 b * μ n b
    let rhs_lim (a : C_fin) : ℝ :=
      (P₀ *ᵥ μ₀ k) a.1 + (∑ m ∈ Finset.range (M_fin a), ω m (k, a.1)) / σSq k a.1 -
        ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ isFin b), P₀ a.1 b * F k b
    have hrhs_tend : ∀ a : C_fin, Tendsto (fun n ↦ rhs n a) atTop (𝓝 (rhs_lim a)) := fun a ↦
      Tendsto.sub tendsto_const_nhds (tendsto_finsetSum _ fun b hb ↦
        tendsto_const_nhds.mul (hinf_lim b (Finset.mem_filter.mp hb).2))
    have hsol_tend : Tendsto (fun n ↦ (A_fin⁻¹ *ᵥ rhs n) ⟨c, hc⟩) atTop
        (𝓝 ((A_fin⁻¹ *ᵥ rhs_lim) ⟨c, hc⟩)) :=
      tendsto_finsetSum _ fun a _ ↦ tendsto_const_nhds.mul (hrhs_tend a)
    have heq_ev : ∀ᶠ n in atTop, μ n c = (A_fin⁻¹ *ᵥ rhs n) ⟨c, hc⟩ := by
      filter_upwards [hev_all] with n hn
      have hlin : A_fin *ᵥ (fun b : C_fin ↦ μ n b.1) = rhs n := by
        ext a
        have hrow := congrFun (by
          dsimp [μ]
          rw [posteriorMean_eq_inv_mulVec hcov hσ (N n) (S n), mulVec_mulVec,
            posteriorPrecision_mul_posteriorCov hcov hσ (N n), one_mulVec] :
            posteriorPrecision cov₀ σSq k (N n) *ᵥ μ n =
              P₀ *ᵥ μ₀ k + fun b ↦ S n b / σSq k b) a.1
        simp only [posteriorPrecision_def, add_mulVec, mulVec_diagonal, Pi.add_apply,
          S, hn a] at hrow
        have hsplit : (P₀ *ᵥ μ n) a.1 =
            ∑ b : C_fin, P₀ a.1 b.1 * μ n b.1 +
              ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ isFin b), P₀ a.1 b * μ n b := by
          simp only [mulVec, dotProduct]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isFin (fun b ↦ P₀ a.1 b * μ n b)]
          congr 1
          exact Finset.sum_subtype (Finset.univ.filter isFin)
            (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
            (fun b ↦ P₀ a.1 b * μ n b)
        dsimp only [A_fin, rhs]
        rw [add_mulVec, Pi.add_apply, mulVec_diagonal]
        simp only [mulVec, dotProduct, submatrix_apply]
        rw [hsplit] at hrow
        simp only [mulVec, dotProduct] at hrow
        linarith
      have hinvA : A_fin⁻¹ * A_fin = 1 :=
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_fin.det_pos.ne')
      exact congrFun (show (fun b : C_fin ↦ μ n b.1) = A_fin⁻¹ *ᵥ rhs n by
        rw [← hlin, mulVec_mulVec, hinvA, one_mulVec]) ⟨c, hc⟩
    exact ⟨(A_fin⁻¹ *ᵥ rhs_lim) ⟨c, hc⟩, hsol_tend.congr' (heq_ev.mono fun _ h ↦ h.symm)⟩

/-- Sampling-distribution expectation of the GP posterior mean `posteriorMean` under deterministic
sample counts `N` and true reward table `F`. -/
def postMeanExp (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ)
    (F : K → C → ℝ) (N : K → C → ℕ) (k : K) (c : C) : ℝ :=
  F k c + (posteriorCov cov₀ σSq k (N k) *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - F k))) c

/-- Sampling-distribution variance of the GP posterior mean `posteriorMean` at `(k, c)` under
deterministic sample counts `N`. -/
def postMeanVar (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) : ℝ :=
  ∑ b : C, (N b : ℝ) * (posteriorCov cov₀ σSq k N c b) ^ 2 / σSq k b

lemma postMeanVar_nonneg {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hσ : ∀ b, 0 < σSq k b) (N : C → ℕ) (c : C) : 0 ≤ postMeanVar cov₀ σSq k N c :=
  Finset.sum_nonneg fun b _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hσ b).le

lemma postMeanVar_pos {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ b, 0 < σSq k b) {N : C → ℕ} {c : C} (hNc : 0 < N c) :
    0 < postMeanVar cov₀ σSq k N c :=
  Finset.sum_pos' (fun b _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hσ b).le)
    ⟨c, Finset.mem_univ c, div_pos (mul_pos (Nat.cast_pos.mpr hNc)
      (sq_pos_of_ne_zero (posteriorVar_pos hcov hσ N c).ne')) (hσ c)⟩

/-- Variance identity expressing `postMeanVar` as `posteriorVar` minus the prior correction. -/
theorem postMeanVar_eq_sub {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ b, 0 < σSq k b) (N : C → ℕ) (c : C) :
    postMeanVar cov₀ σSq k N c =
      posteriorVar cov₀ σSq k N c -
        (posteriorCov cov₀ σSq k N * (cov₀ k)⁻¹ * posteriorCov cov₀ σSq k N) c c := by
  let covN := posteriorCov cov₀ σSq k N
  let D := Matrix.diagonal fun b ↦ (N b : ℝ) / σSq k b
  have h1 : covN * ((cov₀ k)⁻¹ + D) = 1 := posteriorCov_mul_posteriorPrecision hcov hσ N
  have h2 : covN * D * covN = covN - covN * (cov₀ k)⁻¹ * covN := by
    calc covN * D * covN = (covN * ((cov₀ k)⁻¹ + D) - covN * (cov₀ k)⁻¹) * covN := by
          rw [mul_add, add_sub_cancel_left]
      _ = covN - covN * (cov₀ k)⁻¹ * covN := by rw [h1, sub_mul, one_mul]
  have hsym : covN.IsSymm := isSymm_posteriorCov hcov hσ N
  have hdiag : (covN * D * covN) c c = postMeanVar cov₀ σSq k N c := by
    simp only [Matrix.mul_apply, D, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, postMeanVar]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hsym.apply c b]; ring
  rw [← hdiag, h2, Matrix.sub_apply, posteriorVar_def]

lemma postMeanVar_le_posteriorVar {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ b, 0 < σSq k b) (N : C → ℕ) (c : C) :
    postMeanVar cov₀ σSq k N c ≤ posteriorVar cov₀ σSq k N c := by
  rw [postMeanVar_eq_sub hcov hσ N c]
  have hpsd : (posteriorCov cov₀ σSq k N * (cov₀ k)⁻¹ * posteriorCov cov₀ σSq k N).PosSemidef := by
    have hsym := isSymm_posteriorCov hcov hσ N
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq] using
      hcov.inv.posSemidef.mul_mul_conjTranspose_same (posteriorCov cov₀ σSq k N)
  linarith [hpsd.diag_nonneg (i := c)]

/-- Exact Gaussian law of `posteriorMean` under `obsMeasure` for fixed counts `N`. -/
theorem hasLaw_posteriorMean_obsMeasure [Fintype K] {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {F : K → C → ℝ} (hcov : ∀ k, (cov₀ k).PosDef) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) (k : K) (c : C) :
    HasLaw (fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k (N k) (sampleSum ω N k) c)
      (gaussianReal (postMeanExp μ₀ cov₀ σSq F N k c)
        ⟨postMeanVar cov₀ σSq k (N k) c, postMeanVar_nonneg (hσ k) (N k) c⟩)
      (obsMeasure F σSq hσ) := by
  let ι := Sigma fun b : C ↦ Fin (N k b)
  let f : ι → ℕ × K × C := fun ⟨b, m⟩ ↦ (m.1, k, b)
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, m₁⟩ ⟨b₂, m₂⟩ h
    obtain ⟨hm, hkb⟩ := Prod.ext_iff.mp h
    obtain ⟨-, hb⟩ := Prod.ext_iff.mp hkb
    subst hb; congr 1; exact Fin.ext hm
  have hind : iIndepFun (fun i : ι ↦ fun ω : ObsSpace K C ↦ ω i.2.1 (k, i.1))
      (obsMeasure F σSq hσ) := (iIndepFun_obsMeasure F σSq hσ).precomp hf_inj
  let v : ι → ℝ≥0 := fun i ↦ ⟨σSq k i.1, (hσ k i.1).le⟩
  have hlaw : ∀ i : ι, HasLaw (fun ω : ObsSpace K C ↦ ω i.2.1 (k, i.1))
      (gaussianReal (F k i.1) (v i)) (obsMeasure F σSq hσ) :=
    fun ⟨b, m⟩ ↦ hasLaw_coord_obsMeasure F σSq hσ m.1 k b
  let w : ι → ℝ := fun ⟨b, _⟩ ↦ posteriorCov cov₀ σSq k (N k) c b / σSq k b
  let a : ℝ :=
    μ₀ k c - ∑ b : C, (N k b : ℝ) * (posteriorCov cov₀ σSq k (N k) c b / σSq k b) * μ₀ k b
  have hlin := hasLaw_const_add_sum_of_iIndepFun hind hlaw a w
  have hrv : (fun ω : ObsSpace K C ↦ a + ∑ i : ι, w i * ω i.2.1 (k, i.1)) =
      fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k (N k) (sampleSum ω N k) c := by
    ext ω; dsimp only [w, a]
    rw [Fintype.sum_sigma]
    have h1 : ∀ b : C, ∑ m : Fin (N k b),
        (posteriorCov cov₀ σSq k (N k) c b / σSq k b) * ω m.1 (k, b) =
        posteriorCov cov₀ σSq k (N k) c b / σSq k b * ∑ m ∈ Finset.range (N k b), ω m (k, b) :=
      fun b ↦ by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦ ω m (k, b))]
    have h2 : ∀ b : C, posteriorCov cov₀ σSq k (N k) c b *
        ((sampleSum ω N k b - (N k b : ℝ) * μ₀ k b) / σSq k b) =
        posteriorCov cov₀ σSq k (N k) c b / σSq k b * ∑ m ∈ Finset.range (N k b), ω m (k, b) -
          (N k b : ℝ) * (posteriorCov cov₀ σSq k (N k) c b / σSq k b) * μ₀ k b :=
      fun b ↦ by rw [sampleSum_def]; ring
    simp_rw [h1]
    rw [posteriorMean_def]
    change μ₀ k c - ∑ b : C, (N k b : ℝ) * (posteriorCov cov₀ σSq k (N k) c b / σSq k b) * μ₀ k b +
        ∑ b : C, posteriorCov cov₀ σSq k (N k) c b / σSq k b *
          ∑ m ∈ Finset.range (N k b), ω m (k, b) =
      μ₀ k c + ∑ b : C, posteriorCov cov₀ σSq k (N k) c b *
        ((sampleSum ω N k b - (N k b : ℝ) * μ₀ k b) / σSq k b)
    simp_rw [h2, Finset.sum_sub_distrib]; ring
  have hmean : a + ∑ i : ι, w i * F k i.1 = postMeanExp μ₀ cov₀ σSq F N k c := by
    dsimp only [w, a]; rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hres := congrFun (@posteriorMean_eq_add_residual K C _ _ μ₀ cov₀ σSq k (hcov k) (hσ k)
      (N k) (fun b ↦ (N k b : ℝ) * F k b) (F k) (fun _ ↦ rfl)) c
    rw [posteriorMean_def, Pi.add_apply] at hres
    change μ₀ k c + ∑ b : C, posteriorCov cov₀ σSq k (N k) c b *
        (((N k b : ℝ) * F k b - (N k b : ℝ) * μ₀ k b) / σSq k b) = _ at hres
    rw [postMeanExp, ← hres]
    have h2 : ∀ b : C, posteriorCov cov₀ σSq k (N k) c b *
        (((N k b : ℝ) * F k b - (N k b : ℝ) * μ₀ k b) / σSq k b) =
        (N k b : ℝ) * ((posteriorCov cov₀ σSq k (N k) c b / σSq k b) * F k b) -
          (N k b : ℝ) * (posteriorCov cov₀ σSq k (N k) c b / σSq k b) * μ₀ k b :=
      fun b ↦ by ring
    simp_rw [h2, Finset.sum_sub_distrib]; ring
  have hvar : ∑ i : ι, w i ^ 2 * (v i : ℝ) = postMeanVar cov₀ σSq k (N k) c := by
    rw [Fintype.sum_sigma, postMeanVar]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb_term : ∀ m : Fin (N k b),
        w ⟨b, m⟩ ^ 2 * (v ⟨b, m⟩ : ℝ) = (posteriorCov cov₀ σSq k (N k) c b) ^ 2 / σSq k b :=
      fun m ↦ by
        rw [show (v ⟨b, m⟩ : ℝ) = σSq k b from rfl]
        dsimp only [w]; field_simp [(hσ k b).ne']
    simp_rw [hb_term]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar_nn : (⟨∑ i : ι, w i ^ 2 * (v i : ℝ),
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (v i).2⟩ : ℝ≥0) =
      ⟨postMeanVar cov₀ σSq k (N k) c, postMeanVar_nonneg (hσ k) (N k) c⟩ := Subtype.ext hvar
  rw [hrv, hmean, hvar_nn] at hlin
  exact hlin

/-- Independence of `posteriorMean` across distinct alternatives `k₁ ≠ k₂` under `obsMeasure`. -/
theorem indepFun_posteriorMean_obsMeasure [Fintype K] {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {F : K → C → ℝ} (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) (c : C) :
    IndepFun
      (fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k₁ (N k₁) (sampleSum ω N k₁) c)
      (fun ω : ObsSpace K C ↦ posteriorMean μ₀ cov₀ σSq k₂ (N k₂) (sampleSum ω N k₂) c)
      (obsMeasure F σSq hσ) := by
  let S₁ : Set (ℕ × K × C) := {p | p.2.1 = k₁}
  let S₂ : Set (ℕ × K × C) := {p | p.2.1 = k₂}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ hk (h1.symm.trans h2)
  have hind := (iIndepFun_obsMeasure F σSq hσ).indepFun_set S₁ S₂ hdisj
    (fun p ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))
  let φ₁ : (↥S₁ → ℝ) → ℝ := fun z ↦ posteriorMean μ₀ cov₀ σSq k₁ (N k₁)
    (fun b ↦ ∑ m ∈ Finset.range (N k₁ b), z ⟨(m, k₁, b), rfl⟩) c
  let φ₂ : (↥S₂ → ℝ) → ℝ := fun z ↦ posteriorMean μ₀ cov₀ σSq k₂ (N k₂)
    (fun b ↦ ∑ m ∈ Finset.range (N k₂ b), z ⟨(m, k₂, b), rfl⟩) c
  have hφ₁ : Measurable φ₁ := by
    change Measurable fun z : ↥S₁ → ℝ ↦
      μ₀ k₁ c + ∑ b : C, posteriorCov cov₀ σSq k₁ (N k₁) c b *
        ((∑ m ∈ Finset.range (N k₁ b), z ⟨(m, k₁, b), rfl⟩ - (N k₁ b : ℝ) * μ₀ k₁ b) / σSq k₁ b)
    fun_prop
  have hφ₂ : Measurable φ₂ := by
    change Measurable fun z : ↥S₂ → ℝ ↦
      μ₀ k₂ c + ∑ b : C, posteriorCov cov₀ σSq k₂ (N k₂) c b *
        ((∑ m ∈ Finset.range (N k₂ b), z ⟨(m, k₂, b), rfl⟩ - (N k₂ b : ℝ) * μ₀ k₂ b) / σSq k₂ b)
    fun_prop
  exact hind.comp hφ₁ hφ₂

/-- Exact Gaussian law of the pairwise posterior-mean difference for `k₁ ≠ k₂`. -/
theorem hasLaw_posteriorMean_sub_obsMeasure [Fintype K] {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {F : K → C → ℝ} (hcov : ∀ k, (cov₀ k).PosDef) (hσ : ∀ k c, 0 < σSq k c)
    (N : K → C → ℕ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) (c : C) :
    HasLaw (fun ω : ObsSpace K C ↦
        posteriorMean μ₀ cov₀ σSq k₁ (N k₁) (sampleSum ω N k₁) c -
          posteriorMean μ₀ cov₀ σSq k₂ (N k₂) (sampleSum ω N k₂) c)
      (gaussianReal (postMeanExp μ₀ cov₀ σSq F N k₁ c - postMeanExp μ₀ cov₀ σSq F N k₂ c)
        ⟨postMeanVar cov₀ σSq k₁ (N k₁) c + postMeanVar cov₀ σSq k₂ (N k₂) c,
          add_nonneg (postMeanVar_nonneg (hσ k₁) (N k₁) c) (postMeanVar_nonneg (hσ k₂) (N k₂) c)⟩)
      (obsMeasure F σSq hσ) := by
  have h1 := hasLaw_posteriorMean_obsMeasure (μ₀ := μ₀) (cov₀ := cov₀) (σSq := σSq) (F := F)
    hcov hσ N k₁ c
  have h2 := gaussianReal_neg (hasLaw_posteriorMean_obsMeasure (μ₀ := μ₀) (cov₀ := cov₀)
    (σSq := σSq) (F := F) hcov hσ N k₂ c)
  have hind := (indepFun_posteriorMean_obsMeasure (μ₀ := μ₀) (cov₀ := cov₀) (F := F) hσ N hk c).comp
    measurable_id measurable_neg
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have heq : (fun ω : ObsSpace K C ↦
      posteriorMean μ₀ cov₀ σSq k₁ (N k₁) (sampleSum ω N k₁) c -
        posteriorMean μ₀ cov₀ σSq k₂ (N k₂) (sampleSum ω N k₂) c) =
      (id ∘ fun ω ↦ posteriorMean μ₀ cov₀ σSq k₁ (N k₁) (sampleSum ω N k₁) c) +
        (Neg.neg ∘ fun ω ↦ posteriorMean μ₀ cov₀ σSq k₂ (N k₂) (sampleSum ω N k₂) c) := by
    ext ω; simp [sub_eq_add_neg]
  have hv_nn : (⟨postMeanVar cov₀ σSq k₁ (N k₁) c, postMeanVar_nonneg (hσ k₁) (N k₁) c⟩ +
      ⟨postMeanVar cov₀ σSq k₂ (N k₂) c, postMeanVar_nonneg (hσ k₂) (N k₂) c⟩ : ℝ≥0) =
      ⟨postMeanVar cov₀ σSq k₁ (N k₁) c + postMeanVar cov₀ σSq k₂ (N k₂) c,
        add_nonneg (postMeanVar_nonneg (hσ k₁) (N k₁) c) (postMeanVar_nonneg (hσ k₂) (N k₂) c)⟩ :=
    Subtype.ext rfl
  refine ⟨heq ▸ h1.aemeasurable.add h2.aemeasurable, ?_⟩
  rw [heq, hmap, sub_eq_add_neg, hv_nn]

/-- Convergence of the expected posterior mean `postMeanExp` to `F k c` as `N n k c → ∞`. -/
theorem tendsto_postMeanExp {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {F : K → C → ℝ} (hcov : ∀ k, (cov₀ k).PosDef) (hσ : ∀ k c, 0 < σSq k c)
    {N : ℕ → K → C → ℕ} {k : K} {c : C} (hNc : Tendsto (fun n ↦ N n k c) atTop atTop) :
    Tendsto (fun n ↦ postMeanExp μ₀ cov₀ σSq F (N n) k c) atTop (𝓝 (F k c)) := by
  simp only [postMeanExp]
  have herr : Tendsto (fun n ↦ (posteriorCov cov₀ σSq k (N n k) *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - F k))) c)
      atTop (𝓝 0) := by
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset C))]
    exact tendsto_finsetSum _ fun b _ ↦ by
      simpa using (tendsto_posteriorCov_zero_of_tendsto (hcov k) (hσ k)
        (N := fun n ↦ N n k) hNc b).mul_const _
  simpa using tendsto_const_nhds.add herr

/-- Asymptotic variance scaling `n * posteriorVar → σSq k c / p` when `N n c / n → p > 0`. -/
theorem tendsto_mul_posteriorVar_of_tendsto_div {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {N : ℕ → C → ℕ} {c : C} {p : ℝ}
    (hp : 0 < p) (hNp : Tendsto (fun n ↦ (N n c : ℝ) / (n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * posteriorVar cov₀ σSq k (N n) c)
      atTop (𝓝 (σSq k c / p)) := by
  obtain ⟨c_min, C_max, hc_min, hC_max, hbounds⟩ := posteriorVar_loewner_bounds hcov hσ
  have hlim_inv (C0 : ℝ) :
      Tendsto (fun n : ℕ ↦ (C0 / (n : ℝ) + ((N n c : ℝ) / (n : ℝ)) / σSq k c)⁻¹)
        atTop (𝓝 (σSq k c / p)) := by
    convert ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (hNp.div_const _)).inv₀ (ne_of_gt (by have := hσ c; positivity : 0 < (0 : ℝ) + p / σSq k c))
      using 2
    rw [zero_add, inv_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_inv C_max) (hlim_inv c_min) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show C_max / (n : ℝ) + ((N n c : ℝ) / (n : ℝ)) / σSq k c =
        (C_max + (N n c : ℝ) / σSq k c) / (n : ℝ) by field_simp [hnR.ne'],
      inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hbounds (N n) c).1 hnR.le
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show c_min / (n : ℝ) + ((N n c : ℝ) / (n : ℝ)) / σSq k c =
        (c_min + (N n c : ℝ) / σSq k c) / (n : ℝ) by field_simp [hnR.ne'],
      inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hbounds (N n) c).2 hnR.le

/-- Asymptotic scaling `n * postMeanVar → σSq k c / p c` when `N n b / n → p b > 0`. -/
theorem tendsto_mul_postMeanVar_of_tendsto_div {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ b, 0 < σSq k b) {N : ℕ → C → ℕ} {p : C → ℝ}
    (hp : ∀ b, 0 < p b) (hNp : ∀ b, Tendsto (fun n ↦ (N n b : ℝ) / (n : ℝ)) atTop (𝓝 (p b)))
    (c : C) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * postMeanVar cov₀ σSq k (N n) c)
      atTop (𝓝 (σSq k c / p c)) := by
  have hsub : ∀ n : ℕ, (n : ℝ) * postMeanVar cov₀ σSq k (N n) c =
      (n : ℝ) * posteriorVar cov₀ σSq k (N n) c -
        (n : ℝ) *
          (posteriorCov cov₀ σSq k (N n) * (cov₀ k)⁻¹ * posteriorCov cov₀ σSq k (N n)) c c :=
    fun n ↦ by rw [postMeanVar_eq_sub hcov hσ (N n) c, mul_sub]
  simp_rw [hsub]
  have hmain := tendsto_mul_posteriorVar_of_tendsto_div hcov hσ (hp c) (hNp c)
  have hNb_top : ∀ b, Tendsto (fun n ↦ N n b) atTop atTop := fun b ↦ by
    have hmul := Filter.Tendsto.pos_mul_atTop (hp b) (hNp b) tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, (N n b : ℝ) = ((N n b : ℝ) / (n : ℝ)) * (n : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with n hn; field_simp [Nat.cast_ne_zero.mpr hn]
    exact tendsto_natCast_atTop_iff.mp (hmul.congr' (hev.mono fun _ h ↦ h.symm))
  have hv_zero : ∀ b, Tendsto (fun n ↦ posteriorVar cov₀ σSq k (N n) b) atTop (𝓝 0) :=
    fun b ↦ (tendsto_posteriorVar_zero_iff hcov hσ N b).mpr (hNb_top b)
  have herr : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (posteriorCov cov₀ σSq k (N n) * (cov₀ k)⁻¹ * posteriorCov cov₀ σSq k (N n)) c c)
      atTop (𝓝 0) := by
    have hexp : ∀ n : ℕ, (n : ℝ) *
        (posteriorCov cov₀ σSq k (N n) * (cov₀ k)⁻¹ * posteriorCov cov₀ σSq k (N n)) c c =
        ∑ a : C, ∑ b : C, ((n : ℝ) * posteriorCov cov₀ σSq k (N n) c a *
          posteriorCov cov₀ σSq k (N n) b c) * (cov₀ k)⁻¹ a b := by
      intro n; simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hexp]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset C))]
    refine tendsto_finsetSum _ fun a _ ↦ ?_
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset C))]
    refine tendsto_finsetSum _ fun b _ ↦ ?_
    have hbound : Tendsto (fun n : ℕ ↦ ((n : ℝ) * posteriorVar cov₀ σSq k (N n) c) *
        Real.sqrt (posteriorVar cov₀ σSq k (N n) a * posteriorVar cov₀ σSq k (N n) b) *
        |(cov₀ k)⁻¹ a b|) atTop (𝓝 0) := by
      simpa using ((hmain.mul ((hv_zero a).mul (hv_zero b)).sqrt).mul_const |(cov₀ k)⁻¹ a b|)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_posteriorCov_le_sqrt hcov hσ (N n) c a
    have h2 : |posteriorCov cov₀ σSq k (N n) b c| ≤
        Real.sqrt (posteriorVar cov₀ σSq k (N n) c * posteriorVar cov₀ σSq k (N n) b) := by
      rw [← (isSymm_posteriorCov hcov hσ (N n)).apply b c]
      exact abs_posteriorCov_le_sqrt hcov hσ (N n) c b
    have hvc := (posteriorVar_pos hcov hσ (N n) c).le
    calc |((n : ℝ) * posteriorCov cov₀ σSq k (N n) c a *
            posteriorCov cov₀ σSq k (N n) b c) * (cov₀ k)⁻¹ a b|
        = (n : ℝ) * (|posteriorCov cov₀ σSq k (N n) c a| *
            |posteriorCov cov₀ σSq k (N n) b c|) * |(cov₀ k)⁻¹ a b| := by
          simp only [abs_mul, Nat.abs_cast]; ring
      _ ≤ (n : ℝ) * (Real.sqrt (posteriorVar cov₀ σSq k (N n) c * posteriorVar cov₀ σSq k (N n) a) *
            Real.sqrt (posteriorVar cov₀ σSq k (N n) c * posteriorVar cov₀ σSq k (N n) b)) *
            |(cov₀ k)⁻¹ a b| := by gcongr
      _ = ((n : ℝ) * posteriorVar cov₀ σSq k (N n) c) *
            Real.sqrt (posteriorVar cov₀ σSq k (N n) a * posteriorVar cov₀ σSq k (N n) b) *
            |(cov₀ k)⁻¹ a b| := by
          rw [← Real.sqrt_mul (mul_nonneg hvc (posteriorVar_pos hcov hσ (N n) a).le),
            show posteriorVar cov₀ σSq k (N n) c * posteriorVar cov₀ σSq k (N n) a *
                (posteriorVar cov₀ σSq k (N n) c * posteriorVar cov₀ σSq k (N n) b) =
              posteriorVar cov₀ σSq k (N n) c ^ 2 *
                (posteriorVar cov₀ σSq k (N n) a * posteriorVar cov₀ σSq k (N n) b) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvc]; ring
  simpa using hmain.sub herr

end MeanConsistencyAndLaws

section PostMeanApi

lemma postMeanExp_def {K C : Type*} [Fintype C] [DecidableEq C] (μ₀ : K → C → ℝ)
    (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (F : K → C → ℝ) (N : K → C → ℕ)
    (k : K) (c : C) :
    postMeanExp μ₀ cov₀ σSq F N k c =
      F k c + (posteriorCov cov₀ σSq k (N k) *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - F k))) c := rfl

lemma postMeanVar_def {K C : Type*} [Fintype C] [DecidableEq C] (cov₀ : K → Matrix C C ℝ)
    (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) :
    postMeanVar cov₀ σSq k N c =
      ∑ b : C, (N b : ℝ) * (posteriorCov cov₀ σSq k N c b) ^ 2 / σSq k b := rfl

end PostMeanApi

end GPConsistency

end Papers.arxiv_2201_07782
