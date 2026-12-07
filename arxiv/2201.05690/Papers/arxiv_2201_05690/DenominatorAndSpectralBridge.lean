module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2201_05690.OperatorNormAndTrace
public import Papers.arxiv_2201_05690.OptimalRIE
public import Papers.arxiv_2201_05690.StieltjesInversion

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Empirical Spectral Measures, Radon–Nikodym Bridge, and RIE Denominator Bound

This module formalizes three bridges in Florent Benaych-Georges, *A short proof of Ledoit-Péché's
RIE formula for covariance matrices* (`arXiv:2201.05690v5`):

## Main declarations (in `Papers.arxiv_2201_05690`)

* **Empirical spectral measures, Stieltjes bridge, and Radon–Nikodym density (`lines 558–560`)**:
  * `empSpectralMeasure`, `empSpectralMeasure_def`, `empSpectralMeasure_apply`
  * `empWeightedMeasure`, `empWeightedMeasure_def`, `empWeightedMeasure_apply`
  * `empWeightedSignedMeasure`, `empWeightedSignedMeasure_def`, `empWeightedSignedMeasure_apply`
  * `empStieltjesG_eq_signedStieltjes`, `empWeightedL_eq_signedStieltjes`,
    `toSignedMeasure_empWeightedMeasure_eq`
  * `empEigenvalueDensity`, `empEigenvalueDensity_def`, `empEigenvalueDensity_of_simple`,
    `withDensity_empSpectralMeasure_empEigenvalueDensity`,
    `absolutelyContinuous_empWeightedMeasure`, `rnDeriv_empWeightedMeasure_ae_eq`,
    `rnDeriv_empWeightedMeasure_apply`, `rnDeriv_empWeightedMeasure_apply_of_simple`
* **Spectral expansion and imaginary-part lower bound  (`lines 604–606`)**:
  * `mul_empStieltjesG_sub_div_eq_sum`, `abs_im_mul_empStieltjesG_sub_div_eq_sum`,
    `abs_im_mul_empStieltjesG_sub_div_ge`, `norm_rieDenominator_ge`,
    `tendsto_prob_norm_rieDenominator_gt`
* **Remark 1 and cleaned eigenvalue formula  (`lines 566–575`)**:
  * `cleanedEigenvalue`, `cleanedEigenvalue_def`, `rieCleanedEigenvalue`,
    `rieCleanedEigenvalue_def`, `neg_im_inv_rieDenominator_div_im_eq`,
    `tendsto_neg_im_inv_rieDenominator_div_im`
* **Concrete `Fin 2` non-vacuity witnesses**:
  * `rnDeriv_empWeightedMeasure_fin_two_witness`, `norm_rieDenominator_ge_fin_two_witness`,
    `rieCleanedEigenvalue_fin_two_witness`

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`):
  * Lines 558–560: `empSpectralMeasure`, `empWeightedMeasure`,
    `empWeightedSignedMeasure`, `empEigenvalueDensity`, `empStieltjesG_eq_signedStieltjes`,
    `empWeightedL_eq_signedStieltjes`, `rnDeriv_empWeightedMeasure_ae_eq`.
  * Lines 566–575 (Remark 1 and ): `cleanedEigenvalue`,
    `rieCleanedEigenvalue`, `neg_im_inv_rieDenominator_div_im_eq`,
    `tendsto_neg_im_inv_rieDenominator_div_im`.
  * Lines 604–606: `mul_empStieltjesG_sub_div_eq_sum`,
    `abs_im_mul_empStieltjesG_sub_div_eq_sum`, `abs_im_mul_empStieltjesG_sub_div_ge`,
    `norm_rieDenominator_ge`, `tendsto_prob_norm_rieDenominator_gt`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Matrix Real Set Topology
open scoped BigOperators ENNReal Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2201_05690

/-! ### 1. Empirical spectral measures, Stieltjes bridge, and Radon–Nikodym representation -/

section SpectralMeasureBridge

private lemma finset_sum_measure_apply {ι : Type*} (I : Finset ι) (μ : ι → Measure ℝ)
    (s : Set ℝ) :
    (∑ k ∈ I, μ k) s = ∑ k ∈ I, μ k s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma finset_sum_signedMeasure_apply {ι : Type*} (I : Finset ι) (ν : ι → SignedMeasure ℝ)
    (s : Set ℝ) :
    (∑ k ∈ I, ν k) s = ∑ k ∈ I, ν k s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The unnormalized empirical spectral measure `\sum_{k=1}^n \delta_{\lambda_k}`
on `\mathbb{R}`. -/
def empSpectralMeasure {n : ℕ} (lam : Fin n → ℝ) : Measure ℝ :=
  ∑ k : Fin n, Measure.dirac (lam k)

/-- Definitional unfolding lemma for `empSpectralMeasure`. -/
theorem empSpectralMeasure_def {n : ℕ} (lam : Fin n → ℝ) :
    empSpectralMeasure lam = ∑ k : Fin n, Measure.dirac (lam k) :=
  (rfl)

/-- Set evaluation of `empSpectralMeasure`. -/
@[simp]
theorem empSpectralMeasure_apply {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ) :
    empSpectralMeasure lam s = ∑ k : Fin n, Measure.dirac (lam k) s := by
  rw [empSpectralMeasure_def, finset_sum_measure_apply]

instance instIsFiniteMeasureEmpSpectralMeasure {n : ℕ} (lam : Fin n → ℝ) :
    IsFiniteMeasure (empSpectralMeasure lam) := by
  rw [empSpectralMeasure_def]
  infer_instance

/-- The empirical spectral measure weighted by `u_k^T S u_k` (truncated at zero for general `S`,
and exact when `S` is positive semidefinite). -/
def empWeightedMeasure {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Measure ℝ :=
  ∑ k : Fin n, ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) • Measure.dirac (lam k)

/-- Definitional unfolding lemma for `empWeightedMeasure`. -/
theorem empWeightedMeasure_def {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    empWeightedMeasure u S lam =
      ∑ k : Fin n, ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) • Measure.dirac (lam k) :=
  (rfl)

/-- Set evaluation of `empWeightedMeasure`. -/
@[simp]
theorem empWeightedMeasure_apply {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (s : Set ℝ) :
    empWeightedMeasure u S lam s =
      ∑ k : Fin n, ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) * Measure.dirac (lam k) s := by
  rw [empWeightedMeasure_def, finset_sum_measure_apply]
  simp [smul_apply]

instance instIsFiniteMeasureEmpWeightedMeasure {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsFiniteMeasure (empWeightedMeasure u S lam) := by
  refine ⟨?_⟩
  rw [empWeightedMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The signed empirical weighted spectral measure
`\sum_{k=1}^n (u_k^T S u_k) \delta_{\lambda_k}` on `\mathbb{R}`. -/
def empWeightedSignedMeasure {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : SignedMeasure ℝ :=
  ∑ k : Fin n, (u k ⬝ᵥ S *ᵥ u k) • (Measure.dirac (lam k)).toSignedMeasure

/-- Definitional unfolding lemma for `empWeightedSignedMeasure`. -/
theorem empWeightedSignedMeasure_def {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    empWeightedSignedMeasure u S lam =
      ∑ k : Fin n, (u k ⬝ᵥ S *ᵥ u k) • (Measure.dirac (lam k)).toSignedMeasure :=
  (rfl)

/-- Set evaluation of `empWeightedSignedMeasure`. -/
@[simp]
theorem empWeightedSignedMeasure_apply {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (s : Set ℝ) :
    empWeightedSignedMeasure u S lam s =
      ∑ k : Fin n, (u k ⬝ᵥ S *ᵥ u k) * ((Measure.dirac (lam k)).toSignedMeasure s) := by
  rw [empWeightedSignedMeasure_def, finset_sum_signedMeasure_apply]
  simp

private lemma toSignedMeasure_congr {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    μ₁.toSignedMeasure = μ₂.toSignedMeasure := by
  subst h
  rfl

private lemma toSignedMeasure_finset_sum {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    (∑ i ∈ s, μ i).toSignedMeasure = ∑ i ∈ s, (μ i).toSignedMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact (toSignedMeasure_congr Finset.sum_empty).trans Measure.toSignedMeasure_zero
  | insert a s ha ih =>
      exact (toSignedMeasure_congr (Finset.sum_insert ha)).trans
        ((Measure.toSignedMeasure_add (μ a) (∑ i ∈ s, μ i)).trans
          (by rw [Finset.sum_insert ha, ih]))

/-- For a positive-semidefinite matrix `S`, the signed measure induced by `empWeightedMeasure`
coincides with `empWeightedSignedMeasure`. -/
theorem toSignedMeasure_empWeightedMeasure_eq {n : ℕ} (u : Fin n → Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (lam : Fin n → ℝ) :
    (empWeightedMeasure u S lam).toSignedMeasure = empWeightedSignedMeasure u S lam := by
  have hfin : ∀ k : Fin n,
      IsFiniteMeasure (ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) • Measure.dirac (lam k)) := fun k ↦
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [toSignedMeasure_congr (empWeightedMeasure_def u S lam), toSignedMeasure_finset_sum,
    empWeightedSignedMeasure_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnn : 0 ≤ u k ⬝ᵥ S *ᵥ u k := hS.dotProduct_mulVec_nonneg (u k)
  let r : ℝ≥0 := ⟨u k ⬝ᵥ S *ᵥ u k, hnn⟩
  have hofReal : ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) = (r : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    rfl
  have hsmul_eq : ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) • Measure.dirac (lam k) =
      r • Measure.dirac (lam k) := by
    rw [hofReal]
    rfl
  rw [toSignedMeasure_congr hsmul_eq, Measure.toSignedMeasure_smul]
  ext s
  rfl

private lemma integrable_dirac_inv_sub_ofReal (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (Measure.dirac t).toSignedMeasure.Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) := by
  rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  have hsub_ne : z - (t : ℂ) ≠ 0 := by
    intro h0
    apply hz
    simpa using congrArg Complex.im h0
  exact integrable_dirac (by
    rw [eNorm_eq_nnNorm, nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr hsub_ne)]
    exact ENNReal.inv_lt_top.mpr (ENNReal.coe_pos.mpr (nnNorm_pos.mpr hsub_ne)))

private lemma vectorMeasure_integrable_smul (c : ℝ) (ν : SignedMeasure ℝ) {f : ℝ → ℂ}
    (hf : ν.Integrable f) :
    (c • ν).Integrable f := by
  rw [VectorMeasure.Integrable, VectorMeasure.variation_smul]
  exact hf.smul_measure ENNReal.coe_ne_top

private lemma integral_signedStieltjes_finset_sum {ι : Type*} (s : Finset ι)
    (ν : ι → SignedMeasure ℝ) {z : ℂ}
    (hint : ∀ i ∈ s, (ν i).Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹)) :
    signedStieltjes (∑ i ∈ s, ν i) z = ∑ i ∈ s, signedStieltjes (ν i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [signedStieltjes_def]
  | insert a t ha ih =>
      have ha_int := hint a (Finset.mem_insert_self a t)
      have ht_int : (∑ i ∈ t, ν i).Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) := by
        clear ih ha
        induction t using Finset.induction_on with
        | empty =>
            rw [Finset.sum_empty, VectorMeasure.Integrable]
            simp
        | insert b t' hb iht =>
            rw [Finset.sum_insert hb, VectorMeasure.Integrable]
            refine ((hint b (Finset.mem_insert_of_mem (Finset.mem_insert_self b t'))).add_measure
              (iht fun j hj ↦ hint j ?_)).mono_measure VectorMeasure.variation_add_le
            rcases Finset.mem_insert.mp hj with rfl | hjt
            · exact Finset.mem_insert_self j (insert b t')
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjt)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, signedStieltjes_def,
        VectorMeasure.integral_add_vectorMeasure ha_int ht_int,
        ← signedStieltjes_def, ← signedStieltjes_def,
        ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)]

/-- Bridge between `empStieltjesG` (`OptimalRIE`) and `signedStieltjes` (`StieltjesInversion`). -/
theorem empStieltjesG_eq_signedStieltjes {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    empStieltjesG T E z =
      ((T : ℂ)⁻¹) * signedStieltjes (empSpectralMeasure lam).toSignedMeasure z := by
  rw [empStieltjesG_eq_sum T hu heig hz, toSignedMeasure_congr (empSpectralMeasure_def lam),
    toSignedMeasure_finset_sum,
    integral_signedStieltjes_finset_sum _ _ (fun k _ ↦ integrable_dirac_inv_sub_ofReal _ hz)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [signedStieltjes_def, VectorMeasure.integral_toSignedMeasure, integral_dirac]

/-- Bridge between `empWeightedL` (`OptimalRIE`) and `signedStieltjes` (`StieltjesInversion`). -/
theorem empWeightedL_eq_signedStieltjes {n : ℕ} (T : ℕ) {E : Matrix (Fin n) (Fin n) ℝ}
    (S : Matrix (Fin n) (Fin n) ℝ)
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    empWeightedL T E S z =
      ((T : ℂ)⁻¹) * signedStieltjes (empWeightedSignedMeasure u S lam) z := by
  rw [empWeightedL_eq_sum T S hu heig hz, empWeightedSignedMeasure_def,
    integral_signedStieltjes_finset_sum _ _ fun k _ ↦
      vectorMeasure_integrable_smul _ _ (integrable_dirac_inv_sub_ofReal _ hz)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [signedStieltjes_def, VectorMeasure.integral_smul_vectorMeasure,
    VectorMeasure.integral_toSignedMeasure, integral_dirac, Complex.real_smul]

/-- The eigenspace-average Radon–Nikodym density of `empWeightedMeasure u S lam` with respect
to `empSpectralMeasure lam`. -/
def empEigenvalueDensity {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ((Finset.univ.filter fun j ↦ lam j = x).card : ℝ≥0∞)⁻¹ *
    ∑ j ∈ Finset.univ.filter (fun j ↦ lam j = x), ENNReal.ofReal (u j ⬝ᵥ S *ᵥ u j)

/-- Definitional unfolding lemma for `empEigenvalueDensity`. -/
theorem empEigenvalueDensity_def {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (x : ℝ) :
    empEigenvalueDensity u S lam x =
      ((Finset.univ.filter fun j ↦ lam j = x).card : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j ↦ lam j = x), ENNReal.ofReal (u j ⬝ᵥ S *ᵥ u j) :=
  (rfl)

/-- At a simple eigenvalue `lam k`, `empEigenvalueDensity` equals
`ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k)`. -/
theorem empEigenvalueDensity_of_simple {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ} {k : Fin n}
    (hsimple : ∀ j, lam j = lam k → j = k) :
    empEigenvalueDensity u S lam (lam k) = ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) := by
  have hfilter : (Finset.univ.filter fun j ↦ lam j = lam k) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hsimple j, fun h ↦ h ▸ rfl⟩
  simp [empEigenvalueDensity_def, hfilter]

private lemma measurable_empEigenvalueDensity {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Measurable (empEigenvalueDensity u S lam) := by
  classical
  have heq : empEigenvalueDensity u S lam =
      fun x : ℝ ↦ ∑ y ∈ Finset.univ.image lam,
        ({y} : Set ℝ).indicator (fun _ ↦ empEigenvalueDensity u S lam y) x := by
    funext x
    by_cases hx : x ∈ Finset.univ.image lam
    · rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Set.indicator_of_notMem, hyx.symm]
      · intro hnot
        exact (hnot hx).elim
    · have hleft : empEigenvalueDensity u S lam x = 0 := by
        have hemp : (Finset.univ.filter fun j ↦ lam j = x) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hjk
          exact hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjk⟩)
        simp [empEigenvalueDensity_def, hemp]
      rw [hleft, eq_comm]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
      simp [Set.indicator_of_notMem, hxy]
  rw [heq]
  exact Finset.measurable_sum _ fun y _ ↦
    measurable_const.indicator (measurableSet_singleton y)

private lemma setLIntegral_finset_sum_measure {ι : Type*} (I : Finset ι) (μ : ι → Measure ℝ)
    (f : ℝ → ℝ≥0∞) (s : Set ℝ) :
    ∫⁻ a in s, f a ∂(∑ k ∈ I, μ k) = ∑ k ∈ I, ∫⁻ a in s, f a ∂(μ k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, lintegral_add_measure,
        ih]

/-- Integrating `empEigenvalueDensity` against `empSpectralMeasure lam` recovers
`empWeightedMeasure u S lam`. -/
theorem withDensity_empSpectralMeasure_empEigenvalueDensity {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    (empSpectralMeasure lam).withDensity (empEigenvalueDensity u S lam) =
      empWeightedMeasure u S lam := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, empSpectralMeasure_def, empWeightedMeasure_apply,
    setLIntegral_finset_sum_measure]
  simp_rw [setLIntegral_dirac, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  let img := Finset.univ.image lam
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin n)), lam k ∈ img := fun k _ ↦
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let F := Finset.univ.filter fun k : Fin n ↦ lam k = x
  have hF_pos : 0 < F.card := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hF_ne_zero : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
  have hF_ne_top : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
  by_cases hxs : x ∈ s
  · have hlhs : (∑ k ∈ F, if lam k ∈ s then empEigenvalueDensity u S lam (lam k) else 0) =
        (F.card : ℝ≥0∞) * empEigenvalueDensity u S lam x := by
      have hcongr : ∀ k ∈ F,
          (if lam k ∈ s then empEigenvalueDensity u S lam (lam k) else 0) =
            empEigenvalueDensity u S lam x := by
        intro k hk
        have hlk : lam k = x := (Finset.mem_filter.mp hk).2
        simp [hlk, hxs]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hrhs : (∑ k ∈ F, if lam k ∈ s then ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) else 0) =
        ∑ k ∈ F, ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlk : lam k = x := (Finset.mem_filter.mp hk).2
      simp [hlk, hxs]
    rw [hlhs, hrhs, empEigenvalueDensity_def, ← mul_assoc,
      ENNReal.mul_inv_cancel hF_ne_zero hF_ne_top, one_mul]
  · have hlhs : (∑ k ∈ F, if lam k ∈ s then empEigenvalueDensity u S lam (lam k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlk : lam k = x := (Finset.mem_filter.mp hk).2
      simp [hlk, hxs]
    have hrhs : (∑ k ∈ F, if lam k ∈ s then ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlk : lam k = x := (Finset.mem_filter.mp hk).2
      simp [hlk, hxs]
    rw [hlhs, hrhs]

/-- `empWeightedMeasure u S lam` is absolutely continuous with respect to
`empSpectralMeasure lam`. -/
theorem absolutelyContinuous_empWeightedMeasure {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    empWeightedMeasure u S lam ≪ empSpectralMeasure lam := by
  rw [← withDensity_empSpectralMeasure_empEigenvalueDensity]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere Radon–Nikodym derivative of `empWeightedMeasure u S lam` with respect to
`empSpectralMeasure lam`. -/
theorem rnDeriv_empWeightedMeasure_ae_eq {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    (empWeightedMeasure u S lam).rnDeriv (empSpectralMeasure lam) =ᵐ[empSpectralMeasure lam]
      empEigenvalueDensity u S lam := by
  rw [← withDensity_empSpectralMeasure_empEigenvalueDensity]
  exact Measure.rnDeriv_withDensity (empSpectralMeasure lam)
    (measurable_empEigenvalueDensity u S lam)

/-- Pointwise evaluation of the Radon–Nikodym derivative at each empirical eigenvalue `lam k`. -/
theorem rnDeriv_empWeightedMeasure_apply {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    (empWeightedMeasure u S lam).rnDeriv (empSpectralMeasure lam) (lam k) =
      empEigenvalueDensity u S lam (lam k) := by
  have hae := rnDeriv_empWeightedMeasure_ae_eq u S lam
  rw [Filter.EventuallyEq, ae_iff] at hae
  by_contra hne
  have hmem : lam k ∈ {x | ¬ (empWeightedMeasure u S lam).rnDeriv (empSpectralMeasure lam) x =
      empEigenvalueDensity u S lam x} := hne
  have hle : empSpectralMeasure lam {lam k} ≤
      empSpectralMeasure lam
        {x | ¬ (empWeightedMeasure u S lam).rnDeriv (empSpectralMeasure lam) x =
          empEigenvalueDensity u S lam x} :=
    measure_mono (Set.singleton_subset_iff.mpr hmem)
  have hpos : 0 < empSpectralMeasure lam {lam k} := by
    rw [empSpectralMeasure_apply]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (f := fun j ↦ Measure.dirac (lam j) {lam k})
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
    simp
  rw [hae] at hle
  exact not_lt_of_ge hle hpos

/-- At a simple eigenvalue `lam k`, the Radon–Nikodym derivative at `lam k` equals
`ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k)`. -/
theorem rnDeriv_empWeightedMeasure_apply_of_simple {n : ℕ} (u : Fin n → Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ} {k : Fin n}
    (hsimple : ∀ j, lam j = lam k → j = k) :
    (empWeightedMeasure u S lam).rnDeriv (empSpectralMeasure lam) (lam k) =
      ENNReal.ofReal (u k ⬝ᵥ S *ᵥ u k) := by
  rw [rnDeriv_empWeightedMeasure_apply, empEigenvalueDensity_of_simple u S hsimple]

end SpectralMeasureBridge

/-! ### 2. Spectral expansion and imaginary-part lower bound  -/

section DenominatorBound

/-- Spectral expansion `z G(z) - n / T = T⁻¹ \sum_{i=1}^n \lambda_i / (z - \lambda_i)`
(`main.tex`, line 604). -/
theorem mul_empStieltjesG_sub_div_eq_sum {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k) {z : ℂ} (hz : z.im ≠ 0) :
    z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ) =
      ((T : ℂ)⁻¹) * ∑ i : Fin n, (lam i : ℂ) / (z - (lam i : ℂ)) := by
  rw [empStieltjesG_eq_sum T hu heig hz]
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hq : ((n : ℝ) / (T : ℝ) : ℂ) = ((T : ℂ)⁻¹) * ∑ _i : Fin n, (1 : ℂ) := by
    simp [div_eq_inv_mul, mul_comm]
  rw [hq, ← mul_assoc, mul_comm z ((T : ℂ)⁻¹), mul_assoc, ← mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub_ne : z - (lam i : ℂ) ≠ 0 := by
    intro h0
    apply hz
    simpa using congrArg Complex.im h0
  rw [div_eq_mul_inv]
  refine mul_right_cancel₀ hsub_ne ?_
  calc (z * (z - (lam i : ℂ))⁻¹ - 1) * (z - (lam i : ℂ))
      = z * ((z - (lam i : ℂ))⁻¹ * (z - (lam i : ℂ))) - (z - (lam i : ℂ)) := by ring
    _ = z - (z - (lam i : ℂ)) := by rw [inv_mul_cancel₀ hsub_ne, mul_one]
    _ = (lam i : ℂ) := by ring
    _ = (lam i : ℂ) * ((z - (lam i : ℂ))⁻¹ * (z - (lam i : ℂ))) := by
        rw [inv_mul_cancel₀ hsub_ne, mul_one]
    _ = ((lam i : ℂ) * (z - (lam i : ℂ))⁻¹) * (z - (lam i : ℂ)) := by ring

private lemma im_ofReal_div_sub_ofReal (a : ℝ) (z : ℂ) :
    ((a : ℂ) / (z - (a : ℂ))).im = -(a * z.im / ((z.re - a) ^ 2 + z.im ^ 2)) := by
  have hz_eq : z - (a : ℂ) = ((z.re - a : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have him_inv : ((z - (a : ℂ))⁻¹).im = -(z.im / ((z.re - a) ^ 2 + z.im ^ 2)) := by
    rw [hz_eq, Complex.inv_im]
    have hre : (((z.re - a : ℝ) : ℂ) + (z.im : ℂ) * Complex.I).re = z.re - a := by simp
    have him : (((z.re - a : ℝ) : ℂ) + (z.im : ℂ) * Complex.I).im = z.im := by simp
    have hns : Complex.normSq (((z.re - a : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) =
        (z.re - a) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply, hre, him, sq, sq]
    rw [him, hns, neg_div]
  rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    him_inv]
  ring

/-- Exact spectral formula for `|\Im(z G(z) - n / T)|` when `E` has nonnegative eigenvalues. -/
theorem abs_im_mul_empStieltjesG_sub_div_eq_sum {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ}
    {u : Fin n → Fin n → ℝ} (hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)))
    {lam : Fin n → ℝ} (heig : ∀ k, E *ᵥ u k = lam k • u k)
    (hlam : ∀ i, 0 ≤ lam i) {z : ℂ} (hz : z.im ≠ 0) :
    |(z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)).im| =
      |z.im| * (T : ℝ)⁻¹ * ∑ i : Fin n, lam i / ((z.re - lam i) ^ 2 + z.im ^ 2) := by
  rw [mul_empStieltjesG_sub_div_eq_sum hT hu heig hz]
  have hT_cast : ((T : ℂ)⁻¹) = (((T : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hT_cast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  simp_rw [im_ofReal_div_sub_ofReal, Finset.sum_neg_distrib, mul_neg]
  rw [abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
  have hsum_nn : 0 ≤ ∑ i : Fin n, lam i / ((z.re - lam i) ^ 2 + z.im ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (hlam i) (by positivity)
  have hfactor : (∑ i : Fin n, lam i * z.im / ((z.re - lam i) ^ 2 + z.im ^ 2)) =
      z.im * ∑ i : Fin n, lam i / ((z.re - lam i) ^ 2 + z.im ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor, abs_mul, abs_of_nonneg hsum_nn]
  ring

private lemma abs_eigenvalue_le_l2_opNorm {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.IsHermitian) (i : Fin n) :
    |hE.eigenvalues i| ≤ ‖E‖ := by
  let b := hE.eigenvectorBasis
  have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
  have heig : E *ᵥ ⇑(b i) = hE.eigenvalues i • ⇑(b i) := hE.mulVec_eigenvectorBasis i
  have hmul : (EuclideanSpace.equiv (Fin n) ℝ).symm (E *ᵥ ⇑(b i)) =
      hE.eigenvalues i • b i := by
    ext j
    exact congrFun heig j
  have hle := Matrix.l2_opNorm_mulVec E (b i)
  rw [hmul, norm_smul, Real.norm_eq_abs, hb_norm, mul_one, mul_one] at hle
  exact hle

/-- Imaginary-part lower bound  (`main.tex`, line 605):
`|\Im(z G(z) - n / T)| \ge |\Im z| (\Tr E / T) / (2 (\Re z)^2 + 2 \|E\|^2 + (\Im z)^2)`. -/
theorem abs_im_mul_empStieltjesG_sub_div_ge {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) {z : ℂ} (hz : z.im ≠ 0) :
    (|z.im| * (E.trace / (T : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ≤
      |(z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)).im| := by
  let b := hE.isHermitian.eigenvectorBasis
  let u : Fin n → Fin n → ℝ := fun i ↦ (b i).ofLp
  let lam : Fin n → ℝ := hE.isHermitian.eigenvalues
  have hu : Orthonormal ℝ (fun i ↦ WithLp.toLp 2 (u i)) := by
    convert b.orthonormal
  have heig : ∀ i : Fin n, E *ᵥ u i = lam i • u i := hE.isHermitian.mulVec_eigenvectorBasis
  have hlam : ∀ i : Fin n, 0 ≤ lam i := hE.eigenvalues_nonneg
  have hzim_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  rw [abs_im_mul_empStieltjesG_sub_div_eq_sum hT hu heig hlam hz]
  have hden_pos : 0 < 2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2 := by positivity
  have hterm : ∀ i : Fin n,
      lam i / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ≤
        lam i / ((z.re - lam i) ^ 2 + z.im ^ 2) := by
    intro i
    have hden_i_pos : 0 < (z.re - lam i) ^ 2 + z.im ^ 2 := by positivity
    have hlam_sq : lam i ^ 2 ≤ ‖E‖ ^ 2 := by
      have habs := abs_eigenvalue_le_l2_opNorm hE.isHermitian i
      have hsq : |lam i| ^ 2 ≤ ‖E‖ ^ 2 := by gcongr
      simpa [sq_abs] using hsq
    have hden_le : (z.re - lam i) ^ 2 + z.im ^ 2 ≤ 2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2 := by
      have hquad : (z.re - lam i) ^ 2 ≤ 2 * z.re ^ 2 + 2 * lam i ^ 2 := by
        nlinarith [sq_nonneg (z.re + lam i)]
      linarith
    exact div_le_div_of_nonneg_left (hlam i) hden_i_pos hden_le
  have hsum_le : E.trace / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ≤
      ∑ i : Fin n, lam i / ((z.re - lam i) ^ 2 + z.im ^ 2) := by
    have htr : E.trace = ∑ i : Fin n, lam i := by
      simpa [lam] using hE.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hfac_nn : 0 ≤ |z.im| * (T : ℝ)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hfac_nn
  refine le_trans ?_ hmul
  apply le_of_eq
  ring

/-- Lower bound on the modulus of the RIE denominator `1 - n / T + z G(z)` (`main.tex`,
lines 605–606). -/
theorem norm_rieDenominator_ge {n T : ℕ} (hT : 0 < T)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) {z : ℂ} (hz : z.im ≠ 0) :
    (|z.im| * (E.trace / (T : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ≤
      ‖1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z‖ := by
  have him_eq : (1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z).im =
      (z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)).im := by
    simp
  calc (|z.im| * (E.trace / (T : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2)
      ≤ |(z * empStieltjesG T E z - ((n : ℝ) / (T : ℝ) : ℂ)).im| :=
        abs_im_mul_empStieltjesG_sub_div_ge hT hE hz
    _ = |(1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z).im| := by rw [him_eq]
    _ ≤ ‖1 - ((n : ℝ) / (T : ℝ) : ℂ) + z * empStieltjesG T E z‖ :=
        Complex.abs_im_le_norm _

/-- High-probability lower bound `|1 - q + z G(z)| > c` for Gaussian sample covariance matrices
(`main.tex`, line 606). -/
theorem tendsto_prob_norm_rieDenominator_gt
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    (hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    (hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS)
    (hS_tr_pos : ∀ k, 0 < (S k).trace)
    (hT_tr_bdd : ∃ Btr : ℝ, ∀ k, (T k : ℝ) / (S k).trace ≤ Btr)
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k))
    {z : ℂ} (hz : z.im ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k ↦ (P k).real
      {ω | c < ‖1 - ((n k : ℝ) / (T k : ℝ) : ℂ) +
        z * empStieltjesG (T k) (Matrix.sampleCovariance (X k ω)) z‖}) atTop (𝓝 1) := by
  obtain ⟨Bq, hBq⟩ := hq_bdd
  obtain ⟨BS, hBS⟩ := hS_bdd
  obtain ⟨Btr, hBtr⟩ := hT_tr_bdd
  obtain ⟨C, hC_pos, hC_tendsto⟩ := tendsto_prob_opNorm_and_trace_sampleCovariance
    hn hT hT_pos hS_psd hX_indep hX_law
  have hBq_nn : 0 ≤ Bq := le_trans (by positivity) (hBq 0)
  have hBS_nn : 0 ≤ BS := le_trans (norm_nonneg _) (hBS 0)
  have hBtr_pos : 0 < Btr := by
    have hT0 : (0 : ℝ) < T 0 := Nat.cast_pos.mpr (hT_pos 0)
    have htr0 : 0 < (S 0).trace := hS_tr_pos 0
    exact lt_of_lt_of_le (div_pos hT0 htr0) (hBtr 0)
  have hzim : 0 < |z.im| := abs_pos.mpr hz
  have hzim_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  let c₀ : ℝ :=
    (|z.im| * (C * Btr)⁻¹) / (2 * z.re ^ 2 + 2 * ((Bq + 1) * BS * C) ^ 2 + z.im ^ 2)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    positivity
  refine ⟨c₀ / 2, half_pos hc₀_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hC_tendsto tendsto_const_nhds
      (fun k ↦ measureReal_mono fun ω hω ↦ ?_) (fun k ↦ measureReal_le_one)⟩
  rcases hω with ⟨hop, htr⟩
  simp only [Set.mem_ofPred_eq]
  have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr (hT_pos k)
  have hSk_tr_pos : 0 < (S k).trace := hS_tr_pos k
  have hop_le : ‖Matrix.sampleCovariance (X k ω)‖ ≤ (Bq + 1) * BS * C := by
    refine hop.trans ?_
    have h1 : (n k : ℝ) / (T k : ℝ) + 1 ≤ Bq + 1 := by linarith [hBq k]
    have h2 : ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ ≤ (Bq + 1) * BS :=
      mul_le_mul h1 (hBS k) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 hC_pos.le
  have htr_ge : (C * Btr)⁻¹ ≤ (Matrix.sampleCovariance (X k ω)).trace / (T k : ℝ) := by
    have h1 : ((S k).trace / C) / (T k : ℝ) ≤ (Matrix.sampleCovariance (X k ω)).trace / (T k : ℝ) :=
      div_le_div_of_nonneg_right htr hTk_pos.le
    have h2 : ((S k).trace / C) / (T k : ℝ) = (C * ((T k : ℝ) / (S k).trace))⁻¹ := by
      field_simp [hC_pos.ne', hTk_pos.ne', hSk_tr_pos.ne']
    have h3 : (C * Btr)⁻¹ ≤ (C * ((T k : ℝ) / (S k).trace))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (hBtr k) hC_pos.le
    linarith
  have hden_ge := norm_rieDenominator_ge (hT_pos k)
    (Matrix.posSemidef_sampleCovariance (X k ω)) hz
  have htr_sc_nn : 0 ≤ (Matrix.sampleCovariance (X k ω)).trace :=
    (Matrix.posSemidef_sampleCovariance (X k ω)).trace_nonneg
  have hnum_nn : 0 ≤ |z.im| * ((Matrix.sampleCovariance (X k ω)).trace / (T k : ℝ)) := by
    positivity
  have hden_pos : 0 < 2 * z.re ^ 2 + 2 * ‖Matrix.sampleCovariance (X k ω)‖ ^ 2 + z.im ^ 2 := by
    linarith [sq_nonneg z.re, sq_nonneg ‖Matrix.sampleCovariance (X k ω)‖]
  have hc₀_le : c₀ ≤
      (|z.im| * ((Matrix.sampleCovariance (X k ω)).trace / (T k : ℝ))) /
        (2 * z.re ^ 2 + 2 * ‖Matrix.sampleCovariance (X k ω)‖ ^ 2 + z.im ^ 2) := by
    dsimp only [c₀]
    refine div_le_div₀ hnum_nn ?_ hden_pos ?_
    · exact mul_le_mul_of_nonneg_left htr_ge (abs_nonneg _)
    · have hsq : ‖Matrix.sampleCovariance (X k ω)‖ ^ 2 ≤ ((Bq + 1) * BS * C) ^ 2 := by
        gcongr
      linarith
  linarith [half_lt_self hc₀_pos]

end DenominatorBound

/-! ### 3. Remark 1 and cleaned eigenvalue formula  -/

section CleanedEigenvalue

/-- The asymptotic Ledoit–Péché RIE cleaned eigenvalue formula
`\hat{\lambda} = \lambda / |1 - q + \lambda G|^2` (`main.tex`, lines 571 & 574). -/
def cleanedEigenvalue (q lam : ℝ) (G_val : ℂ) : ℝ :=
  lam / ‖1 - (q : ℂ) + (lam : ℂ) * G_val‖ ^ 2

/-- Definitional unfolding lemma for `cleanedEigenvalue`. -/
theorem cleanedEigenvalue_def (q lam : ℝ) (G_val : ℂ) :
    cleanedEigenvalue q lam G_val = lam / ‖1 - (q : ℂ) + (lam : ℂ) * G_val‖ ^ 2 :=
  (rfl)

/-- The finite-sample regularized RIE cleaned eigenvalue at spectral resolution `\eta`
(`main.tex`, line 574, ). -/
def rieCleanedEigenvalue {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ)
    (lam η : ℝ) : ℝ :=
  cleanedEigenvalue ((n : ℝ) / (T : ℝ)) lam
    (empStieltjesG T E ((lam : ℂ) + (η : ℂ) * Complex.I))

/-- Definitional unfolding lemma for `rieCleanedEigenvalue`. -/
theorem rieCleanedEigenvalue_def {n : ℕ} (T : ℕ) (E : Matrix (Fin n) (Fin n) ℝ)
    (lam η : ℝ) :
    rieCleanedEigenvalue T E lam η =
      cleanedEigenvalue ((n : ℝ) / (T : ℝ)) lam
        (empStieltjesG T E ((lam : ℂ) + (η : ℂ) * Complex.I)) :=
  (rfl)

/-- Exact imaginary-part ratio at `z = \lambda + i \eta` (`main.tex`, lines 568–571). -/
theorem neg_im_inv_rieDenominator_div_im_eq (q lam η : ℝ) (G_val : ℂ)
    (hden : 1 - (q : ℂ) + ((lam : ℂ) + (η : ℂ) * Complex.I) * G_val ≠ 0)
    (hG : G_val.im ≠ 0) :
    (-(1 - (q : ℂ) + ((lam : ℂ) + (η : ℂ) * Complex.I) * G_val)⁻¹).im / G_val.im =
      (‖1 - (q : ℂ) + ((lam : ℂ) + (η : ℂ) * Complex.I) * G_val‖ ^ 2)⁻¹ *
        (lam + η * (G_val.re / G_val.im)) := by
  rw [neg_im_inv_one_sub_add_mul_div_im q ((lam : ℂ) + (η : ℂ) * Complex.I) G_val hden hG]
  congr 1
  have him : (((lam : ℂ) + (η : ℂ) * Complex.I) * G_val).im =
      lam * G_val.im + η * G_val.re := by
    simp [Complex.mul_im, Complex.add_im]
  rw [him]
  field_simp [hG]

/-- As `\eta \to 0`, the ratio `\Im(-(1 - q + (\lambda + i \eta) G)^{-1}) / \Im G` converges to
`cleanedEigenvalue q lam G` (`main.tex`, line 571). -/
theorem tendsto_neg_im_inv_rieDenominator_div_im (q lam : ℝ) (G_val : ℂ)
    (hden : 1 - (q : ℂ) + (lam : ℂ) * G_val ≠ 0) (hG : G_val.im ≠ 0) :
    Tendsto
      (fun η : ℝ ↦
        (-(1 - (q : ℂ) + ((lam : ℂ) + (η : ℂ) * Complex.I) * G_val)⁻¹).im / G_val.im)
      (𝓝 0) (𝓝 (cleanedEigenvalue q lam G_val)) := by
  let d : ℝ → ℂ := fun η ↦ 1 - (q : ℂ) + ((lam : ℂ) + (η : ℂ) * Complex.I) * G_val
  let rhs : ℝ → ℝ := fun η ↦ (‖d η‖ ^ 2)⁻¹ * (lam + η * (G_val.re / G_val.im))
  have hd_cont : Continuous d := by
    dsimp only [d]
    fun_prop
  have hd0 : d 0 ≠ 0 := by
    simpa [d] using hden
  have hnorm0 : ‖d 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd0)
  have hrhs_cont : ContinuousAt rhs 0 := by
    dsimp only [rhs]
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact ((hd_cont.norm.pow 2).continuousAt).inv₀ hnorm0
  have hrhs0 : rhs 0 = cleanedEigenvalue q lam G_val := by
    simp [rhs, d, cleanedEigenvalue_def, div_eq_inv_mul, mul_comm]
  have hev_ne : ∀ᶠ η in 𝓝 (0 : ℝ), d η ≠ 0 :=
    hd_cont.continuousAt.eventually_ne hd0
  refine (hrhs0 ▸ hrhs_cont.tendsto).congr' ?_
  filter_upwards [hev_ne] with η hη
  exact (neg_im_inv_rieDenominator_div_im_eq q lam η G_val hη hG).symm

end CleanedEigenvalue

/-! ### 4. Concrete `Fin 2` non-vacuity witnesses -/

section NonVacuity

private lemma orthonormal_stdBasis_fin_two :
    Orthonormal ℝ
      (fun k : Fin 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if k = i then (1 : ℝ) else 0)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, Fin.sum_univ_two] <;>
    norm_num

/-- Concrete `Fin 2` witness checking the Stieltjes-measure bridge and Radon–Nikodym derivative
in both the simple-spectrum case `E = diag(3, 1)` and the degenerate case `E = diag(3, 3)` with
`S = diag(2, 1)`. -/
theorem rnDeriv_empWeightedMeasure_fin_two_witness :
    let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 2 else 1)
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 3 else 1)
    let lam₁ : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
    let lam₂ : Fin 2 → ℝ := fun _ ↦ 3
    empStieltjesG 2 E₁ Complex.I =
      ((2 : ℂ)⁻¹) * signedStieltjes (empSpectralMeasure lam₁).toSignedMeasure Complex.I ∧
    empWeightedL 2 E₁ S Complex.I =
      ((2 : ℂ)⁻¹) * signedStieltjes (empWeightedMeasure u S lam₁).toSignedMeasure Complex.I ∧
    (empWeightedMeasure u S lam₁).rnDeriv (empSpectralMeasure lam₁) (lam₁ 0) =
      ENNReal.ofReal 2 ∧
    (empWeightedMeasure u S lam₂).rnDeriv (empSpectralMeasure lam₂) (lam₂ 0) =
      ENNReal.ofReal (3 / 2) := by
  intro u S E₁ lam₁ lam₂
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have heig₁ : ∀ k : Fin 2, E₁ *ᵥ u k = lam₁ k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [E₁, u, lam₁, mulVec, dotProduct]
  have hS_psd : S.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsimple₁ : ∀ j : Fin 2, lam₁ j = lam₁ 0 → j = 0 := by
    intro j hj
    fin_cases j
    · rfl
    · simp [lam₁] at hj
  have hdot0 : u 0 ⬝ᵥ S *ᵥ u 0 = 2 := by simp [u, S, dotProduct, mulVec]
  have hdot1 : u 1 ⬝ᵥ S *ᵥ u 1 = 1 := by simp [u, S, dotProduct, mulVec]
  refine ⟨empStieltjesG_eq_signedStieltjes 2 hu heig₁ (by simp), ?_, ?_, ?_⟩
  · rw [toSignedMeasure_empWeightedMeasure_eq u hS_psd lam₁]
    exact empWeightedL_eq_signedStieltjes 2 S hu heig₁ (by simp)
  · exact (rnDeriv_empWeightedMeasure_apply_of_simple u S hsimple₁).trans (by rw [hdot0])
  · refine (rnDeriv_empWeightedMeasure_apply u S lam₂ 0).trans ?_
    rw [empEigenvalueDensity_def]
    have hfilter : (Finset.univ.filter fun j : Fin 2 ↦ lam₂ j = lam₂ 0) = Finset.univ := by
      ext j
      simp [lam₂]
    rw [hfilter, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, hdot0, hdot1]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [Nat.cast_ofNat, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- Concrete `Fin 2` witness checking non-vacuity and strict positivity of
`norm_rieDenominator_ge` on a non-diagonal positive-definite `2 × 2` matrix `E = A * Aᵀ` at
`T = 2`, `z = 1 + i`. -/
theorem norm_rieDenominator_ge_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then 1 else 2
    let E : Matrix (Fin 2) (Fin 2) ℝ := A * Aᵀ
    let z : ℂ := 1 + Complex.I
    E.PosSemidef ∧
      0 < (|z.im| * (E.trace / (2 : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ∧
      (|z.im| * (E.trace / (2 : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) ≤
        ‖1 - ((2 : ℝ) / (2 : ℝ) : ℂ) + z * empStieltjesG 2 E z‖ := by
  intro A E z
  have hE_psd : E.PosSemidef := by
    simpa only [E, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hE_tr : E.trace = 7 := by
    simp [E, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hzim : z.im = 1 := by simp [z]
  have hpos : 0 < (|z.im| * (E.trace / (2 : ℝ))) / (2 * z.re ^ 2 + 2 * ‖E‖ ^ 2 + z.im ^ 2) := by
    rw [hE_tr, hzim]
    positivity
  exact ⟨hE_psd, hpos, norm_rieDenominator_ge (n := 2) (T := 2) (by norm_num) hE_psd (by simp [z])⟩

/-- Concrete `Fin 2` witness checking `rieCleanedEigenvalue` and
`tendsto_neg_im_inv_rieDenominator_div_im` on `E = diag(3, 1)`, `T = 2`, `\lambda = 3`,
`\eta = 1`. -/
theorem rieCleanedEigenvalue_fin_two_witness :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 3 else 1)
    rieCleanedEigenvalue 2 E 3 1 =
      (3 : ℝ) / ‖(3 : ℂ) * ((2 : ℂ)⁻¹ * ((Complex.I)⁻¹ + (2 + Complex.I)⁻¹))‖ ^ 2 ∧
    Tendsto
      (fun η : ℝ ↦
        (-(1 - (1 : ℂ) + ((3 : ℂ) + (η : ℂ) * Complex.I) * Complex.I)⁻¹).im / Complex.I.im)
      (𝓝 0) (𝓝 (cleanedEigenvalue 1 3 Complex.I)) := by
  intro E
  let u : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 0
  let lam : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 else 1
  have hu : Orthonormal ℝ (fun k ↦ WithLp.toLp 2 (u k)) := orthonormal_stdBasis_fin_two
  have heig : ∀ k : Fin 2, E *ᵥ u k = lam k • u k := by
    intro k
    ext i
    fin_cases k <;> fin_cases i <;> simp [E, u, lam, mulVec, dotProduct]
  have hG := empStieltjesG_eq_sum 2 hu heig (z := (3 : ℂ) + (1 : ℂ) * Complex.I) (by simp)
  rw [Fin.sum_univ_two] at hG
  have hG' : empStieltjesG 2 E ((3 : ℂ) + (1 : ℂ) * Complex.I) =
      (2 : ℂ)⁻¹ * ((Complex.I)⁻¹ + (2 + Complex.I)⁻¹) := by
    rw [hG]
    congr 2
    · congr 1
      norm_num [lam]
    · congr 1
      norm_num [lam]
      ring
  refine ⟨?_, ?_⟩
  · rw [rieCleanedEigenvalue_def, cleanedEigenvalue_def]
    have harg : ((3 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = (3 : ℂ) + (1 : ℂ) * Complex.I := by
      norm_num
    rw [harg, hG']
    norm_num
  · refine tendsto_neg_im_inv_rieDenominator_div_im 1 3 Complex.I ?_ (by simp)
    intro h0
    have him := congrArg Complex.im h0
    simp at him

end NonVacuity

end Papers.arxiv_2201_05690

end
