module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayanne A. Luke, Anthony J. Kearsley, Paul
   N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic
   settings with more than two classes", arXiv:2210.02366 (v1),
   https://arxiv.org/abs/2210.02366v1, DOI: https://doi.org/10.1016/j.mbs.2023.108982. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_02366.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Probability.Independence.Integration

/-!
# Generalized Prevalence Estimation and Monte Carlo Convergence

Formalization of the generalized prevalence estimation linear system, reduced `(n - 1) × (n - 1)`
matrix reduction, determinant and singularity equivalences, permutation-matrix limiting behavior,
and unbiasedness and `O(1 / S)` mean-square convergence of empirical prevalence estimators.

## Main declarations

- `mixtureDensity_nonneg`, `integrable_mixtureDensity`, and `integral_mixtureDensity_eq_one`:
  nonnegativity, Bochner integrability, and unit normalization of `Q(r) = ∑ j, q_j P_j(r)`.
- `domainMixtureProb_eq_sum`, `domainClassMatrix_mulVec_eq`, `domainClassMatrix_nonneg`,
  `sum_domainClassMatrix_eq_one`, `reducedClassMatrix_mulVec_eq`, and
  `estimatePrevalence_eq_of_isUnit_det`: domain probability linear system `Q = P q` and its
  reduced inversion formula.
- `det_domainClassMatrix_eq_det_reduced`, `singular_iff_reduced_singular`,
  `singular_of_zero_domain`, and `estimatePrevalence_eq_perm_of_permutationMatrix`: determinant
  equality `det(P) = det(P - P_n)`, singularity from zero-probability trial domains, and reduction
  to domain frequencies for permutation matrices.
- `integral_empiricalDomainProb`, `integral_estimatePrevalence`, `mse_empiricalDomainProb`,
  `mse_estimatePrevalence_le`, and `tendsto_mse_estimatePrevalence`: unbiasedness and `O(1 / S)`
  mean-square error convergence of empirical prevalence estimates.

## Source correspondence

- `Multiclass_paper_arXiv.tex`, Section 3 (lines 175–191),
  Section 3.1 (lines 193–262), Section 4.1 (lines 453–494), and Section 5.1 (lines 545–578).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02366

open MeasureTheory Filter

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

section TotalProbabilityMixture

/-- The unconditional measurement density `Q(r) = ∑ j, q_j P_j(r)` is pointwise nonnegative. -/
theorem mixtureDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P) (r : Ω) :
    0 ≤ mixtureDensity q P r := by
  rw [mixtureDensity_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq.nonneg j) (hP.nonneg j r)

/-- The unconditional measurement density `Q(r) = ∑ j, q_j P_j(r)` is Bochner integrable. -/
theorem integrable_mixtureDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) :
    Integrable (mixtureDensity q P) μ := by
  rw [mixtureDensity_def]
  exact integrable_finset_sum' Finset.univ fun j _ ↦ (hP.integrable j).const_mul (q j)

/-- The unconditional measurement density integrates to `1` over `Ω`. -/
theorem integral_mixtureDensity_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P) :
    ∫ r, mixtureDensity q P r ∂μ = 1 := by
  rw [mixtureDensity_def, integral_finset_sum' Finset.univ
    (fun j _ ↦ (hP.integrable j).const_mul (q j))]
  simp only [integral_const_mul, hP.integral_eq_one, mul_one]
  exact hq.sum_eq_one

end TotalProbabilityMixture

section DomainProbabilityLinearSystem

/-- Domain mixture probability `Q_j = ∫_{D_j} Q(r) dμ` expands as `∑ k, P_{j,k} * q_k`. -/
theorem domainMixtureProb_eq_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (D : Fin n → Set Ω) (j : Fin n) :
    domainMixtureProb μ q P D j = ∑ k, domainClassMatrix μ P D j k * q k := by
  rw [domainMixtureProb_apply, mixtureDensity_def, integral_finset_sum' Finset.univ
    (fun k _ ↦ ((hP.integrable k).const_mul (q k)).integrableOn)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, domainClassMatrix_apply, mul_comm]

/-- Matrix-vector form `P q = Q` of the domain probability system. -/
theorem domainClassMatrix_mulVec_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (D : Fin n → Set Ω) :
    Matrix.mulVec (domainClassMatrix μ P D) q = domainMixtureProb μ q P D := by
  ext j
  rw [Matrix.mulVec, dotProduct, domainMixtureProb_eq_sum μ q hP D j]

/-- Every entry `P_{j,k} = ∫_{D_j} P_k(r) dμ` of the domain-class matrix is nonnegative. -/
theorem domainClassMatrix_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (D : Fin n → Set Ω) (j k : Fin n) :
    0 ≤ domainClassMatrix μ P D j k := by
  rw [domainClassMatrix_apply]
  exact integral_nonneg fun r ↦ hP.nonneg k r

/-- Each column of `domainClassMatrix μ P D` sums to `1` over a measurable partition `D`. -/
theorem sum_domainClassMatrix_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin n → Set Ω} (hD : IsMeasurablePartition D) (k : Fin n) :
    ∑ j, domainClassMatrix μ P D j k = 1 := by
  have hint := integral_iUnion (fun j ↦ hD.measurableSet j) (fun _ _ hij ↦ hD.disjoint hij)
    (hP.integrable k).integrableOn
  rw [hD.iUnion_eq_univ, setIntegral_univ, hP.integral_eq_one k, tsum_fintype] at hint
  simpa only [domainClassMatrix_apply] using hint.symm

private lemma setIntegral_union_add_inter' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ r in s ∪ t, f r ∂μ + ∫ r in t ∩ s, f r ∂μ =
      ∫ r in s, f r ∂μ + ∫ r in t, f r ∂μ := by
  have h1 : s ∪ t = s ∪ (t \ s) := Set.union_sdiff_self.symm
  have h2 : t = (t ∩ s) ∪ (t \ s) := (Set.inter_union_sdiff t s).symm
  have hdisj : Disjoint (t ∩ s) (t \ s) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ h2'.2 h1'.2
  have hu1 := setIntegral_union disjoint_sdiff_self_right (ht.diff hs)
    hf.integrableOn hf.integrableOn
  have hu2 := setIntegral_union hdisj (ht.diff hs)
    hf.integrableOn hf.integrableOn
  rw [h1, hu1]
  conv_rhs => rw [h2, hu2]
  ring

private lemma setIntegral_union_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf_nonneg : ∀ r, 0 ≤ f r) :
    ∫ r in s ∪ t, f r ∂μ ≤ ∫ r in s, f r ∂μ + ∫ r in t, f r ∂μ := by
  have h := setIntegral_union_add_inter' hs ht hf
  have hnonneg : 0 ≤ ∫ r in t ∩ s, f r ∂μ := integral_nonneg hf_nonneg
  linarith

/-- Each column of `domainClassMatrix μ P D` sums to `1` over an admissible partition `D`. -/
theorem sum_domainClassMatrix_eq_one_of_isAdmissiblePartition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin n → Set Ω} (hD : IsAdmissiblePartition μ P D) (k : Fin n) :
    ∑ j, domainClassMatrix μ P D j k = 1 := by
  have hfin : ∀ s : Finset (Fin n),
      ∫ r in ⋃ j ∈ s, D j, P k r ∂μ = ∑ j ∈ s, ∫ r in D j, P k r ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
      have hinter_zero : ∫ r in (⋃ j ∈ s, D j) ∩ D a, P k r ∂μ = 0 := by
        apply le_antisymm
        · rw [Set.iUnion₂_inter]
          have hle : ∀ t : Finset (Fin n),
              ∫ r in ⋃ j ∈ t, D j ∩ D a, P k r ∂μ ≤
                ∑ j ∈ t, ∫ r in D j ∩ D a, P k r ∂μ := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | insert b t hb iht =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert hb]
              calc
                ∫ r in (D b ∩ D a) ∪ ⋃ j ∈ t, D j ∩ D a, P k r ∂μ
                  ≤ ∫ r in D b ∩ D a, P k r ∂μ + ∫ r in ⋃ j ∈ t, D j ∩ D a, P k r ∂μ :=
                    setIntegral_union_le' ((hD.measurableSet b).inter (hD.measurableSet a))
                      (Finset.measurableSet_biUnion t fun j _ ↦
                        (hD.measurableSet j).inter (hD.measurableSet a))
                      (hP.integrable k) (fun r ↦ hP.nonneg k r)
                _ ≤ ∫ r in D b ∩ D a, P k r ∂μ + ∑ j ∈ t, ∫ r in D j ∩ D a, P k r ∂μ :=
                    add_le_add le_rfl iht
          refine (hle s).trans (le_of_eq (Finset.sum_eq_zero fun j hj ↦ ?_))
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simpa only [classMeasure_apply] using hD.classMeasure_inter_eq_zero hja k
        · exact integral_nonneg fun r ↦ hP.nonneg k r
      have hunion := setIntegral_union_add_inter' (hD.measurableSet a)
        (Finset.measurableSet_biUnion s fun j _ ↦ hD.measurableSet j) (hP.integrable k)
      linarith
  have huniv := hfin Finset.univ
  have hset : (⋃ j ∈ (Finset.univ : Finset (Fin n)), D j) = ⋃ j, D j := by
    ext r
    simp
  rw [hset] at huniv
  have h1 := hD.classMeasure_iUnion_eq_one k
  rw [classMeasure_apply] at h1
  simpa only [domainClassMatrix_apply] using huniv.symm.trans h1

/-- Reduced `(m × m)` linear system `(P - P_n) q_{1..m} = Q_{1..m} - P_n` for `n = m + 1`. -/
theorem reducedClassMatrix_mulVec_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {q : Fin (m + 1) → ℝ} (hq : IsPrevalence q)
    {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (D : Fin (m + 1) → Set Ω) :
    Matrix.mulVec (reducedClassMatrix (domainClassMatrix μ P D)) (fun i ↦ q i.castSucc) =
      reducedRHS (domainMixtureProb μ q P D) (domainClassMatrix μ P D) := by
  have hlast : q (Fin.last m) = 1 - ∑ k : Fin m, q k.castSucc := by
    have hsum := hq.sum_eq_one
    rw [Fin.sum_univ_castSucc] at hsum
    linarith
  ext i
  rw [Matrix.mulVec, dotProduct, reducedRHS_apply, domainMixtureProb_eq_sum μ q hP D i.castSucc,
    Fin.sum_univ_castSucc]
  simp only [reducedClassMatrix_apply]
  calc
    ∑ k : Fin m,
        (domainClassMatrix μ P D i.castSucc k.castSucc -
          domainClassMatrix μ P D i.castSucc (Fin.last m)) * q k.castSucc
      = ∑ k : Fin m, domainClassMatrix μ P D i.castSucc k.castSucc * q k.castSucc -
          domainClassMatrix μ P D i.castSucc (Fin.last m) * ∑ k : Fin m, q k.castSucc := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ k : Fin m, domainClassMatrix μ P D i.castSucc k.castSucc * q k.castSucc +
          domainClassMatrix μ P D i.castSucc (Fin.last m) * q (Fin.last m)) -
          domainClassMatrix μ P D i.castSucc (Fin.last m) := by
        rw [hlast]
        ring

private lemma estimatePrevalence_eq_of_mulVec_eq {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {q Qhat : Fin (m + 1) → ℝ}
    (hq_sum : ∑ k, q k = 1)
    (hred : Matrix.mulVec (reducedClassMatrix Pmat) (fun i ↦ q i.castSucc) = reducedRHS Qhat Pmat)
    (hdet : IsUnit (reducedClassMatrix Pmat).det) :
    estimatePrevalence Pmat Qhat = q := by
  have hinv : (reducedClassMatrix Pmat)⁻¹ * reducedClassMatrix Pmat = 1 :=
    Matrix.nonsing_inv_mul (reducedClassMatrix Pmat) hdet
  have hvec : Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qhat Pmat) =
      fun i ↦ q i.castSucc := by
    rw [← hred, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  ext j
  refine Fin.lastCases ?_ ?_ j
  · rw [estimatePrevalence_last, hvec]
    rw [Fin.sum_univ_castSucc] at hq_sum
    linarith
  · intro i
    rw [estimatePrevalence_castSucc, hvec]

/-- Exact recovery `estimatePrevalence P Q = q` when `P - P_n` is invertible. -/
theorem estimatePrevalence_eq_of_isUnit_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {q : Fin (m + 1) → ℝ} (hq : IsPrevalence q)
    {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (D : Fin (m + 1) → Set Ω)
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    {Qhat : Fin (m + 1) → ℝ} (hQ : Qhat = domainMixtureProb μ q P D) :
    estimatePrevalence (domainClassMatrix μ P D) Qhat = q := by
  subst hQ
  exact estimatePrevalence_eq_of_mulVec_eq (domainClassMatrix μ P D) hq.sum_eq_one
    (reducedClassMatrix_mulVec_eq μ hq hP D) hdet

end DomainProbabilityLinearSystem

section DeterminantSingularityAndPermutationLimit

/-- Any column-stochastic `(m + 1) × (m + 1)` matrix has the same determinant as its reduced
`m × m` matrix `P - P_n`. -/
theorem det_domainClassMatrix_eq_det_reduced {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hcol : ∀ k, ∑ j, Pmat j k = 1) :
    Pmat.det = (reducedClassMatrix Pmat).det := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦ Pmat i.castSucc k.castSucc
  let B : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ Pmat i.castSucc (Fin.last m)
  let C : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ k ↦ Pmat (Fin.last m) k.castSucc
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Pmat (Fin.last m) (Fin.last m)
  let ones : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
  let L : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 ones 1
  have hcast : ∀ i : Fin m, finSumFinEquiv (Sum.inl i) = i.castSucc := fun i ↦ rfl
  have hlast : ∀ z : Fin 1, finSumFinEquiv (Sum.inr z) = Fin.last m := by
    intro z
    fin_cases z
    ext
    simp
  have hsub : Pmat.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> simp [A, B, C, D, hcast, hlast]
  have hmul : L * Matrix.fromBlocks A B C D = Matrix.fromBlocks A B ones 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · ext i k
      fin_cases i
      simp only [Matrix.add_apply, Matrix.mul_apply, ones, A, C, Matrix.of_apply, one_mul]
      have hk := hcol k.castSucc
      rw [Fin.sum_univ_castSucc] at hk
      exact hk
    · ext i j
      fin_cases i
      fin_cases j
      simp only [Matrix.add_apply, Matrix.mul_apply, ones, B, D, Matrix.of_apply, one_mul,
        Matrix.one_apply_eq]
      have hlast_col := hcol (Fin.last m)
      rw [Fin.sum_univ_castSucc] at hlast_col
      exact hlast_col
  have hLdet : L.det = 1 := by
    simp [L]
  have hblock_det : (Matrix.fromBlocks A B C D).det = (A - B * ones).det := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_one₂₂] at h1
    exact h1
  have hred_eq : A - B * ones = reducedClassMatrix Pmat := by
    ext i k
    simp [A, B, ones, reducedClassMatrix_apply, Matrix.mul_apply]
  calc
    Pmat.det = (Pmat.submatrix finSumFinEquiv finSumFinEquiv).det :=
      (Matrix.det_submatrix_equiv_self finSumFinEquiv Pmat).symm
    _ = (Matrix.fromBlocks A B C D).det := by rw [hsub]
    _ = (A - B * ones).det := hblock_det
    _ = (reducedClassMatrix Pmat).det := by rw [hred_eq]

/-- Singularity of `domainClassMatrix μ P D` is equivalent to singularity of
`reducedClassMatrix (domainClassMatrix μ P D)`. -/
theorem singular_iff_reduced_singular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin (m + 1) → Set Ω} (hD : IsMeasurablePartition D) :
    ¬ IsUnit (domainClassMatrix μ P D).det ↔
      ¬ IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det := by
  rw [det_domainClassMatrix_eq_det_reduced (domainClassMatrix μ P D)
    (sum_domainClassMatrix_eq_one μ hP hD)]

/-- If some trial domain `D j₀` has zero probability under every class density, then both
`domainClassMatrix` and `reducedClassMatrix` are singular (determinant zero). -/
theorem singular_of_zero_domain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin (m + 1) → Set Ω} (hD : IsMeasurablePartition D)
    (hzero : ∃ j₀, ∀ k, ∫ r in D j₀, P k r ∂μ = 0) :
    (domainClassMatrix μ P D).det = 0 ∧
      (reducedClassMatrix (domainClassMatrix μ P D)).det = 0 := by
  obtain ⟨j₀, hj₀⟩ := hzero
  have hrow : domainClassMatrix μ P D j₀ = 0 := by
    ext k
    simp [domainClassMatrix_apply, hj₀ k]
  have hdet0 : (domainClassMatrix μ P D).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero j₀ (fun k ↦ congrFun hrow k)
  refine ⟨hdet0, ?_⟩
  rw [← det_domainClassMatrix_eq_det_reduced (domainClassMatrix μ P D)
    (sum_domainClassMatrix_eq_one μ hP hD)]
  exact hdet0

/-- In the permutation-matrix limit `P_{j,k} = δ_{j, σ(k)}`, `P - P_n` is invertible and the
prevalence estimator reduces to `q̂_k = Q̂_{σ(k)}`. -/
theorem estimatePrevalence_eq_perm_of_permutationMatrix {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (σ : Equiv.Perm (Fin (m + 1)))
    (hPmat : ∀ j k, Pmat j k = if j = σ k then 1 else 0)
    {Qhat : Fin (m + 1) → ℝ} (hQ : ∑ j, Qhat j = 1) :
    IsUnit (reducedClassMatrix Pmat).det ∧
      ∀ k, estimatePrevalence Pmat Qhat k = Qhat (σ k) := by
  have hPeq : Pmat = Equiv.Perm.permMatrix ℝ σ.symm := by
    ext j k
    rw [hPmat]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    by_cases h : j = σ k
    · simp [h]
    · have h' : σ.symm j ≠ k := fun hc ↦ h (((Equiv.eq_symm_apply σ).mp hc.symm).symm)
      simp [h, h']
  have hcol : ∀ k, ∑ j, Pmat j k = 1 := by
    intro k
    simp [hPmat]
  have hdetP : IsUnit Pmat.det := by
    rw [hPeq, Matrix.det_permutation]
    exact (Units.map (Int.castRingHom ℝ).toMonoidHom (Equiv.Perm.sign σ.symm)).isUnit
  have hdetR : IsUnit (reducedClassMatrix Pmat).det := by
    rwa [← det_domainClassMatrix_eq_det_reduced Pmat hcol]
  let q' : Fin (m + 1) → ℝ := fun k ↦ Qhat (σ k)
  have hq'_sum : ∑ k, q' k = 1 := by
    simpa only [q'] using (Equiv.sum_comp σ Qhat).trans hQ
  have hmul : Matrix.mulVec Pmat q' = Qhat := by
    rw [hPeq, Matrix.permMatrix_mulVec]
    ext j
    simp [q']
  have hred : Matrix.mulVec (reducedClassMatrix Pmat) (fun i ↦ q' i.castSucc) =
      reducedRHS Qhat Pmat := by
    have hlast : q' (Fin.last m) = 1 - ∑ k : Fin m, q' k.castSucc := by
      have hsum := hq'_sum
      rw [Fin.sum_univ_castSucc] at hsum
      linarith
    ext i
    have hi := congrFun hmul i.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
    rw [Matrix.mulVec, dotProduct, reducedRHS_apply]
    simp only [reducedClassMatrix_apply]
    calc
      ∑ k : Fin m, (Pmat i.castSucc k.castSucc - Pmat i.castSucc (Fin.last m)) * q' k.castSucc
        = ∑ k : Fin m, Pmat i.castSucc k.castSucc * q' k.castSucc -
            Pmat i.castSucc (Fin.last m) * ∑ k : Fin m, q' k.castSucc := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (∑ k : Fin m, Pmat i.castSucc k.castSucc * q' k.castSucc +
            Pmat i.castSucc (Fin.last m) * q' (Fin.last m)) -
            Pmat i.castSucc (Fin.last m) := by
          rw [hlast]
          ring
      _ = Qhat i.castSucc - Pmat i.castSucc (Fin.last m) := by rw [hi]
  refine ⟨hdetR, fun k ↦ ?_⟩
  exact congrFun (estimatePrevalence_eq_of_mulVec_eq Pmat hq'_sum hred hdetR) k

end DeterminantSingularityAndPermutationLimit

section MonteCarloUnbiasednessAndConvergence

private lemma integrable_domainIndicator {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsFiniteMeasure ℙ]
    {X : Ω₀ → Ω} (hX : Measurable X) {A : Set Ω} (hA : MeasurableSet A) :
    Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (X ω)) ℙ := by
  have heq : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (X ω)) =
      (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : X ω ∈ A <;> simp [Set.indicator, h]
  rw [heq]
  exact (integrable_const (1 : ℝ)).indicator (hA.preimage hX)

private lemma integral_domainIndicator {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀}
    {X : Ω₀ → Ω} (hX : Measurable X) {A : Set Ω} (hA : MeasurableSet A)
    {p : ℝ} (hp_nonneg : 0 ≤ p) (hp : ℙ (X ⁻¹' A) = ENNReal.ofReal p) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂ℙ = p := by
  have heq : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (X ω)) =
      (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : X ω ∈ A <;> simp [Set.indicator, h]
  rw [heq, integral_indicator_const (1 : ℝ) (hA.preimage hX), smul_eq_mul, mul_one,
    Measure.real, hp, ENNReal.toReal_ofReal hp_nonneg]

private lemma integrable_empiricalDomainProb {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsFiniteMeasure ℙ] {n : ℕ}
    {X : ℕ → Ω₀ → Ω} (hX : ∀ s, Measurable (X s))
    {D : Fin n → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    (S : ℕ) (j : Fin n) :
    Integrable (fun ω ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) ℙ := by
  simp only [empiricalDomainProb_apply]
  exact (integrable_finset_sum' (Finset.univ : Finset (Fin S))
    fun s _ ↦ integrable_domainIndicator (hX s) (hD j)).const_mul _

/-- Each empirical domain frequency `Q̂_j` is an unbiased estimator of `Q_j`. -/
theorem integral_empiricalDomainProb {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {n : ℕ}
    {X : ℕ → Ω₀ → Ω} (hX : ∀ s, Measurable (X s))
    {D : Fin n → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin n → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {S : ℕ} (hS : 0 < S) (j : Fin n) :
    ∫ ω, empiricalDomainProb (fun s : Fin S ↦ X s ω) D j ∂ℙ = Qvec j := by
  have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  simp only [empiricalDomainProb_apply]
  rw [integral_const_mul, integral_finset_sum' (Finset.univ : Finset (Fin S))
    (fun s _ ↦ integrable_domainIndicator (hX s) (hD j))]
  simp only [integral_domainIndicator (hX _) (hD j) (hQ_nonneg j) (hQ _ j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hSne]

/-- When `q = estimatePrevalence P Q`, each prevalence estimator `q̂_k` is unbiased
(`E[q̂_k] = q_k`). -/
theorem integral_estimatePrevalence {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {X : ℕ → Ω₀ → Ω} (hX : ∀ s, Measurable (X s))
    {D : Fin (m + 1) → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin (m + 1) → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {q : Fin (m + 1) → ℝ} (hq : estimatePrevalence Pmat Qvec = q)
    {S : ℕ} (hS : 0 < S) (k : Fin (m + 1)) :
    ∫ ω, estimatePrevalence Pmat (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k ∂ℙ =
      q k := by
  have hint_rhs : ∀ i : Fin m,
      Integrable (fun ω ↦ reducedRHS (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j)
        Pmat i) ℙ := by
    intro i
    simp only [reducedRHS_apply]
    exact (integrable_empiricalDomainProb hX hD S i.castSucc).sub (integrable_const _)
  have hint_coord : ∀ i : Fin m,
      Integrable (fun ω ↦ Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹)
        (reducedRHS (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) Pmat) i) ℙ := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finset_sum' (Finset.univ : Finset (Fin m)) fun j _ ↦ (hint_rhs j).const_mul _
  have hcast_raw : ∀ i : Fin m,
      ∫ ω, Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹)
        (reducedRHS (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) Pmat) i ∂ℙ =
        Matrix.mulVec ((reducedClassMatrix Pmat)⁻¹) (reducedRHS Qvec Pmat) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finset_sum' (Finset.univ : Finset (Fin m)) (fun j _ ↦ (hint_rhs j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    simp only [reducedRHS_apply]
    rw [integral_sub (integrable_empiricalDomainProb hX hD S j.castSucc) (integrable_const _),
      integral_empiricalDomainProb hX hD hQ_nonneg hQ hS j.castSucc, integral_const,
      probReal_univ, one_smul]
  rw [← hq]
  refine Fin.lastCases ?_ (fun i ↦ by simp only [estimatePrevalence_castSucc]; exact hcast_raw i) k
  simp_rw [estimatePrevalence_last]
  rw [integral_sub (integrable_const _)
      (integrable_finset_sum' (Finset.univ : Finset (Fin m)) fun i _ ↦ hint_coord i),
    integral_const, probReal_univ, one_smul,
    integral_finset_sum' (Finset.univ : Finset (Fin m)) (fun i _ ↦ hint_coord i)]
  simp only [hcast_raw]

/-- Exact mean-square error `E[(Q̂_j - Q_j)^2] = Q_j (1 - Q_j) / S` of the empirical domain
frequency for i.i.d. samples. -/
theorem mse_empiricalDomainProb {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {n : ℕ}
    {X : ℕ → Ω₀ → Ω} (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    {D : Fin n → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin n → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {S : ℕ} (hS : 0 < S) (j : Fin n) :
    ∫ ω, (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j - Qvec j) ^ 2 ∂ℙ =
      Qvec j * (1 - Qvec j) / (S : ℝ) := by
  have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  let g : Ω → ℝ := fun r ↦ (D j).indicator (fun _ ↦ (1 : ℝ)) r - Qvec j
  have hg_meas : Measurable g :=
    (measurable_const.indicator (hD j)).sub measurable_const
  let Y : ℕ → Ω₀ → ℝ := fun s ω ↦ g (X s ω)
  have hY_meas : ∀ s, Measurable (Y s) := fun s ↦ hg_meas.comp (hX s)
  have hY_int : ∀ s, Integrable (Y s) ℙ := fun s ↦
    (integrable_domainIndicator (hX s) (hD j)).sub (integrable_const _)
  have hY_mean : ∀ s, ∫ ω, Y s ω ∂ℙ = 0 := by
    intro s
    simp only [Y, g]
    rw [integral_sub (integrable_domainIndicator (hX s) (hD j)) (integrable_const _),
      integral_domainIndicator (hX s) (hD j) (hQ_nonneg j) (hQ s j),
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_sq_eq : ∀ s ω, Y s ω ^ 2 =
      (1 - 2 * Qvec j) * (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω) + Qvec j ^ 2 := by
    intro s ω
    simp only [Y, g]
    by_cases hmem : X s ω ∈ D j
    · simp only [hmem, Set.indicator_of_mem]
      ring
    · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem, mul_zero, zero_add, zero_sub,
        neg_sq]
  have hY_sq_int : ∀ s, Integrable (fun ω ↦ Y s ω ^ 2) ℙ := by
    intro s
    simp_rw [hY_sq_eq s]
    exact ((integrable_domainIndicator (hX s) (hD j)).const_mul _).add (integrable_const _)
  have hY_sq_mean : ∀ s, ∫ ω, Y s ω ^ 2 ∂ℙ = Qvec j * (1 - Qvec j) := by
    intro s
    simp_rw [hY_sq_eq s]
    rw [integral_add ((integrable_domainIndicator (hX s) (hD j)).const_mul _) (integrable_const _),
      integral_const_mul, integral_domainIndicator (hX s) (hD j) (hQ_nonneg j) (hQ s j),
      integral_const, probReal_univ, one_smul]
    ring
  have hY_off : ∀ s t : Fin S, s ≠ t → ∫ ω, Y s ω * Y t ω ∂ℙ = 0 := by
    intro s t hst
    have hind : ProbabilityTheory.IndepFun (Y s) (Y t) ℙ :=
      (hX_indep.indepFun (Fin.val_ne_of_ne hst)).comp hg_meas hg_meas
    change ∫ ω, (Y s * Y t) ω ∂ℙ = 0
    rw [hind.integral_mul_eq_mul_integral (hY_meas s).aestronglyMeasurable
      (hY_meas t).aestronglyMeasurable, hY_mean s, hY_mean t, mul_zero]
  have hY_prod_int : ∀ s t : Fin S, Integrable (fun ω ↦ Y s ω * Y t ω) ℙ := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simpa only [sq] using hY_sq_int s
    · have hind : ProbabilityTheory.IndepFun (Y s) (Y t) ℙ :=
        (hX_indep.indepFun (Fin.val_ne_of_ne hst)).comp hg_meas hg_meas
      exact hind.integrable_mul (hY_int s) (hY_int t)
  have hdiff : ∀ ω, empiricalDomainProb (fun s : Fin S ↦ X s ω) D j - Qvec j =
      (S : ℝ)⁻¹ * ∑ s : Fin S, Y s ω := by
    intro ω
    simp only [empiricalDomainProb_apply, Y, g, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hSne]
  have hsq : ∀ ω, (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j - Qvec j) ^ 2 =
      ((S : ℝ) ^ 2)⁻¹ * ∑ s : Fin S, ∑ t : Fin S, Y s ω * Y t ω := by
    intro ω
    rw [hdiff ω, mul_pow, inv_pow, sq (∑ s : Fin S, Y s ω), Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_const_mul, integral_finset_sum' (Finset.univ : Finset (Fin S))
    (fun s _ ↦ integrable_finset_sum' (Finset.univ : Finset (Fin S))
      fun t _ ↦ hY_prod_int s t)]
  have hsum_diag : ∑ s : Fin S, ∫ ω, ∑ t : Fin S, Y s ω * Y t ω ∂ℙ =
      ∑ s : Fin S, Qvec j * (1 - Qvec j) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finset_sum' (Finset.univ : Finset (Fin S)) (fun t _ ↦ hY_prod_int s t),
      Finset.sum_eq_single s (fun t _ hts ↦ hY_off s t hts.symm)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simpa only [sq] using hY_sq_mean s
  rw [hsum_diag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hSne]

/-- Mean-square error of the empirical domain frequency is bounded by `1 / (4 * S)`. -/
theorem mse_empiricalDomainProb_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {n : ℕ}
    {X : ℕ → Ω₀ → Ω} (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    {D : Fin n → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin n → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {S : ℕ} (hS : 0 < S) (j : Fin n) :
    ∫ ω, (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j - Qvec j) ^ 2 ∂ℙ ≤
      1 / (4 * (S : ℝ)) := by
  rw [mse_empiricalDomainProb hX_indep hX hD hQ_nonneg hQ hS j]
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hquad : Qvec j * (1 - Qvec j) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Qvec j - 1 / 2)]
  rw [div_le_div_iff₀ hSpos (by positivity)]
  nlinarith

private noncomputable def prevCoeff {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) (j : Fin m) : ℝ :=
  Fin.lastCases (- ∑ i : Fin m, (reducedClassMatrix Pmat)⁻¹ i j)
    (fun i ↦ (reducedClassMatrix Pmat)⁻¹ i j) k

private lemma prevCoeff_last {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin m) :
    prevCoeff Pmat (Fin.last m) j = - ∑ i : Fin m, (reducedClassMatrix Pmat)⁻¹ i j :=
  Fin.lastCases_last

private lemma prevCoeff_castSucc {m : ℕ} (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin m) :
    prevCoeff Pmat i.castSucc j = (reducedClassMatrix Pmat)⁻¹ i j :=
  Fin.lastCases_castSucc i

/-- The prevalence estimation error `estimatePrevalence Pmat Q̂ k - q k` is bounded in mean square
by `C / S` for a constant `C ≥ 0` independent of `S`. -/
theorem mse_estimatePrevalence_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {X : ℕ → Ω₀ → Ω} (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    {D : Fin (m + 1) → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin (m + 1) → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {q : Fin (m + 1) → ℝ} (hq : estimatePrevalence Pmat Qvec = q)
    (k : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℕ}, 0 < S →
      ∫ ω, (estimatePrevalence Pmat
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ ≤
        C / (S : ℝ) := by
  let C : ℝ := (∑ j : Fin m, prevCoeff Pmat k j ^ 2) * ((m : ℝ) / 4)
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (by positivity), fun {S} hS ↦ ?_⟩
  let Δ : Ω₀ → Fin (m + 1) → ℝ := fun ω j ↦
    empiricalDomainProb (fun s : Fin S ↦ X s ω) D j - Qvec j
  have herr_lin : ∀ ω, estimatePrevalence Pmat
      (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k =
      ∑ j : Fin m, prevCoeff Pmat k j * Δ ω j.castSucc := by
    intro ω
    rw [← hq]
    refine Fin.lastCases ?_ ?_ k
    · simp only [prevCoeff_last, estimatePrevalence_last, Matrix.mulVec, dotProduct,
        reducedRHS_apply, Δ]
      have hswap : ∑ i : Fin m, ∑ j : Fin m,
          (reducedClassMatrix Pmat)⁻¹ i j *
            (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j.castSucc -
              Qvec j.castSucc) =
          ∑ j : Fin m, (∑ i : Fin m, (reducedClassMatrix Pmat)⁻¹ i j) *
            (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j.castSucc -
              Qvec j.castSucc) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
      calc
        1 - ∑ i : Fin m, ∑ j : Fin m, (reducedClassMatrix Pmat)⁻¹ i j *
              (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j.castSucc -
                Pmat j.castSucc (Fin.last m)) -
            (1 - ∑ i : Fin m, ∑ j : Fin m, (reducedClassMatrix Pmat)⁻¹ i j *
              (Qvec j.castSucc - Pmat j.castSucc (Fin.last m)))
          = - ∑ i : Fin m, ∑ j : Fin m, (reducedClassMatrix Pmat)⁻¹ i j *
              (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j.castSucc -
                Qvec j.castSucc) := by
            rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib (G := ℝ),
              ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_sub_distrib (G := ℝ), ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ j : Fin m, (- ∑ i : Fin m, (reducedClassMatrix Pmat)⁻¹ i j) *
              (empiricalDomainProb (fun s : Fin S ↦ X s ω) D j.castSucc -
                Qvec j.castSucc) := by
            rw [hswap, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    · intro i
      simp only [prevCoeff_castSucc, estimatePrevalence_castSucc, Matrix.mulVec, dotProduct,
        reducedRHS_apply, Δ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hΔ_sq_int : ∀ j : Fin (m + 1), Integrable (fun ω ↦ Δ ω j ^ 2) ℙ := by
    intro j
    have h1 := integrable_empiricalDomainProb (ℙ := ℙ) hX hD S j
    have h2 : Integrable (fun ω ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j ^ 2) ℙ := by
      simp only [empiricalDomainProb_apply]
      have hsum_sq : ∀ ω, ((S : ℝ)⁻¹ * ∑ s : Fin S,
          (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω)) ^ 2 =
          ((S : ℝ) ^ 2)⁻¹ * ∑ s : Fin S, ∑ t : Fin S,
            (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω) *
              (D j).indicator (fun _ ↦ (1 : ℝ)) (X t ω) := by
        intro ω
        rw [mul_pow, inv_pow, sq (∑ s : Fin S, _), Finset.sum_mul_sum]
      simp_rw [hsum_sq]
      refine (integrable_finset_sum' (Finset.univ : Finset (Fin S)) fun s _ ↦
        integrable_finset_sum' (Finset.univ : Finset (Fin S)) fun t _ ↦ ?_).const_mul _
      by_cases hst : s = t
      · subst hst
        have hdiag : ∀ ω, (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω) *
            (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω) =
            (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω) := by
          intro ω
          by_cases hm : X s ω ∈ D j <;> simp [hm]
        simp_rw [hdiag]
        exact integrable_domainIndicator (hX s) (hD j)
      · have hind : ProbabilityTheory.IndepFun
            (fun ω ↦ (D j).indicator (fun _ ↦ (1 : ℝ)) (X s ω))
            (fun ω ↦ (D j).indicator (fun _ ↦ (1 : ℝ)) (X t ω)) ℙ :=
          (hX_indep.indepFun (Fin.val_ne_of_ne hst)).comp
            (measurable_const.indicator (hD j)) (measurable_const.indicator (hD j))
        exact hind.integrable_mul (integrable_domainIndicator (hX s) (hD j))
          (integrable_domainIndicator (hX t) (hD j))
    have hexp : ∀ ω, Δ ω j ^ 2 =
        empiricalDomainProb (fun s : Fin S ↦ X s ω) D j ^ 2 -
          2 * Qvec j * empiricalDomainProb (fun s : Fin S ↦ X s ω) D j + Qvec j ^ 2 := by
      intro ω
      simp only [Δ]
      ring
    simp_rw [hexp]
    exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  have hf_meas : AEStronglyMeasurable
      (fun ω ↦ ∑ j : Fin m, prevCoeff Pmat k j * Δ ω j.castSucc) ℙ :=
    (integrable_finset_sum' (Finset.univ : Finset (Fin m)) fun j _ ↦
      ((integrable_empiricalDomainProb hX hD S j.castSucc).sub
        (integrable_const _)).const_mul (prevCoeff Pmat k j)).aestronglyMeasurable
  have hcs : ∀ ω, (∑ j : Fin m, prevCoeff Pmat k j * Δ ω j.castSucc) ^ 2 ≤
      (∑ j : Fin m, prevCoeff Pmat k j ^ 2) * ∑ j : Fin m, Δ ω j.castSucc ^ 2 :=
    fun ω ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ prevCoeff Pmat k j)
      (fun j ↦ Δ ω j.castSucc)
  simp_rw [herr_lin]
  calc
    ∫ ω, (∑ j : Fin m, prevCoeff Pmat k j * Δ ω j.castSucc) ^ 2 ∂ℙ
      ≤ ∫ ω, (∑ j : Fin m, prevCoeff Pmat k j ^ 2) * ∑ j : Fin m, Δ ω j.castSucc ^ 2 ∂ℙ := by
        refine integral_mono ?_ ?_ hcs
        · exact ((integrable_finset_sum' (Finset.univ : Finset (Fin m))
            fun j _ ↦ (hΔ_sq_int j.castSucc)).const_mul _).mono' (hf_meas.pow 2)
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact hcs ω)
        · exact (integrable_finset_sum' (Finset.univ : Finset (Fin m))
            fun j _ ↦ hΔ_sq_int j.castSucc).const_mul _
    _ = (∑ j : Fin m, prevCoeff Pmat k j ^ 2) * ∑ j : Fin m, ∫ ω, Δ ω j.castSucc ^ 2 ∂ℙ := by
        rw [integral_const_mul, integral_finset_sum' (Finset.univ : Finset (Fin m))
          fun j _ ↦ hΔ_sq_int j.castSucc]
    _ ≤ (∑ j : Fin m, prevCoeff Pmat k j ^ 2) * ∑ _j : Fin m, (1 / (4 * (S : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        exact mse_empiricalDomainProb_le hX_indep hX hD hQ_nonneg hQ hS (Fin.castSucc j)
    _ = C / (S : ℝ) := by
        simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The mean-square error `E[(q̂_k - q_k)^2]` of the empirical prevalence estimator converges to
`0` as the sample size `S → ∞`. -/
theorem tendsto_mse_estimatePrevalence {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ] {m : ℕ}
    (Pmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {X : ℕ → Ω₀ → Ω} (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    {D : Fin (m + 1) → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {Qvec : Fin (m + 1) → ℝ} (hQ_nonneg : ∀ j, 0 ≤ Qvec j)
    (hQ : ∀ s j, ℙ (X s ⁻¹' D j) = ENNReal.ofReal (Qvec j))
    {q : Fin (m + 1) → ℝ} (hq : estimatePrevalence Pmat Qvec = q)
    (k : Fin (m + 1)) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∫ ω, (estimatePrevalence Pmat
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ :=
    mse_estimatePrevalence_le Pmat hX_indep hX hD hQ_nonneg hQ hq k
  have hlim : Tendsto (fun S : ℕ ↦ C / (S : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun S ↦ integral_nonneg fun ω ↦ sq_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with S hS
    exact hC hS

end MonteCarloUnbiasednessAndConvergence

end Papers.arxiv_2210_02366
