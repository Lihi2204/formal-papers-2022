module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Wishart.Moments

/-!
# Operator-Norm and Trace Bounds for Gaussian Sample Covariance Matrices

This module formalizes the joint Gaussian matrix law reduction, universal standard Wishart
operator-norm tail bounds, sample-covariance trace mean and variance bounds, and both repaired
asymptotic forms of the operator-norm and trace lemma from Florent
Benaych-Georges, *A short proof of Ledoit-Péché's RIE formula for covariance matrices*,
`arXiv:2201.05690v5`.

## Main declarations (in `Papers.arxiv_2201_05690`)

* `aemeasurable_of_columns`,
  `map_sqrt_mul_stdGaussianMatrix_eq`,
  `map_sampleCovariance_gaussian_eq`: measurability and pushforward law
  identifications `P.map X = (stdGaussianMatrix n T).map (CFC.sqrt S * ·)` and
  `P.map (sampleCovariance ∘ X) = (stdGaussianMatrix n T).map (T⁻¹ • (CFC.sqrt S * (· * ·ᵀ) *
  CFC.sqrt S))` for matrices `X` with independent `N(0, S)` columns.
* `measureReal_opNorm_stdGaussianMatrix_mul_transpose_gt_le`,
  `tendsto_prob_opNorm_stdGaussianMatrix_mul_transpose_le`: universal exponential
  tail bound `P(‖Y * Yᵀ‖ > 9 (n + T)) ≤ exp (-(n + T) / 2)` for all `n, T : ℕ` and probability-one
  convergence as `n + T → ∞`.
* `integral_trace_sampleCovariance_gaussian`,
  `variance_trace_sampleCovariance_gaussian_le`,
  `trace_sq_le_trace_sq_of_posSemidef`,
  `measureReal_trace_sampleCovariance_lt_half_le`: exact trace expectation
  `S.trace`, variance bound `(2 / T) * (S ^ 2).trace`, positive-semidefinite trace inequality
  `(S ^ 2).trace ≤ S.trace ^ 2`, and Chebyshev lower-tail bound
  `P(Tr(sampleCovariance X) < S.trace / 2) ≤ 8 / T`.
* `tendsto_prob_opNorm_and_trace_sampleCovariance`,
  `tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos`,
  `not_exists_const_opNorm_sampleCovariance_le_ratio_when_vanishing`,
  `exists_sampleCovariance_opNorm_trace_witness`: both repaired
  forms of Lemma , a vanishing-ratio sharpness counterexample for the literal
  `(n / T) * ‖S‖ * C` upper bound, and concrete non-degenerate non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`, lines 611–614,
  ):
  * Gaussian matrix factorization `X =ᵈ Σ^{1/2} Y` and sample covariance representation:
    `aemeasurable_of_columns`, `map_sqrt_mul_stdGaussianMatrix_eq`,
    `map_sampleCovariance_gaussian_eq`.
  * Universal operator-norm bound `‖Y Yᵀ‖ ≤ C₀ (n + T)` with probability tending to `1`:
    `measureReal_opNorm_stdGaussianMatrix_mul_transpose_gt_le`,
    `tendsto_prob_opNorm_stdGaussianMatrix_mul_transpose_le`.
  * Trace expectation `Tr Σ`, variance bound `2 T⁻¹ Tr(Σ²)`, and lower-tail concentration:
    `integral_trace_sampleCovariance_gaussian`, `variance_trace_sampleCovariance_gaussian_le`,
    `trace_sq_le_trace_sq_of_posSemidef`, `measureReal_trace_sampleCovariance_lt_half_le`.
  * Lemma : `tendsto_prob_opNorm_and_trace_sampleCovariance` (universal `(q + 1)`
    form valid whenever `n, T → ∞`, strengthening Lemma  by dropping the
    unneeded upper bounds on `q = n / T` and `‖Σ‖`), and
    `tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos` (recovering the literal factor
    `(n / T) * ‖Σ‖ * C` whenever `n / T` is bounded away from zero).

## Formalization Notes

* In `arXiv:2201.05690v5`, Lemma  (lines 611–614) assumes only that `n, T → ∞`
  with `q = n / T` bounded above and `‖Σ‖` bounded above, while stating `‖E‖ ≤ q ‖Σ‖ C` with
  probability tending to `1`. As the author's own proof shows (`T ‖E‖ ≤ ‖Σ‖ · C₀ (n + T)`, i.e.
  `‖E‖ ≤ C₀ (q + 1) ‖Σ‖`), when `n → ∞` and `T → ∞` with `q = n / T → 0` (for example `Σ = I_n`
  and `T = n²`), `‖E‖ → 1` in probability whereas `q ‖Σ‖ C = (n / T) C → 0` for every fixed `C > 0`
  (`not_exists_const_opNorm_sampleCovariance_le_ratio_when_vanishing`). Both natural repairs are
  formalized here: replacing `q` by `q + 1` (valid for all `n, T → ∞`, without even needing
  upper bounds on `q` or `‖Σ‖`, `tendsto_prob_opNorm_and_trace_sampleCovariance`), and adding a
  positive lower bound `0 < cq ≤ n / T` to retain the literal bound `q ‖Σ‖ C`
  (`tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos`). Details are recorded in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Kronecker MatrixOrder Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2201_05690

/-! ### 1. Law identification for i.i.d. centered Gaussian columns -/

section GaussianColumnsLaw

/-- Reconstructing an `n × T` matrix from its column vectors in `EuclideanSpace ℝ (Fin n)`. -/
private def matrixOfCols {n T : ℕ} (cols : Fin T → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i t ↦ (cols t).ofLp i

@[fun_prop]
private lemma measurable_matrixOfCols (n T : ℕ) :
    Measurable (matrixOfCols (n := n) (T := T)) := by
  rw [Matrix.measurable_iff]
  intro i t
  change Measurable ((fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) ∘
    fun cols : Fin T → EuclideanSpace ℝ (Fin n) ↦ cols t)
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp (measurable_pi_apply t)

private lemma continuous_sampleCovariance_fin (n T : ℕ) :
    Continuous (Matrix.sampleCovariance :
      Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have hfn : (Matrix.sampleCovariance :
      Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun M ↦ (T : ℝ)⁻¹ • (M * Mᵀ) := by
    funext M; simp [Matrix.sampleCovariance_def]
  rw [hfn]
  exact (continuous_id.matrix_mul
    (continuous_matrix fun i j ↦ continuous_apply_apply j i)).const_smul (T : ℝ)⁻¹

/-- If the columns of `X : Ω → Matrix (Fin n) (Fin T) ℝ` each have law `multivariateGaussian 0 S`
(hence are `P`-a.e. measurable), then `X` itself is `P`-a.e. measurable. -/
theorem aemeasurable_of_columns {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    AEMeasurable X P := by
  have hcols : AEMeasurable (fun ω (t : Fin T) ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) P :=
    aemeasurable_pi_iff.mpr fun t ↦ (hX_law t).aemeasurable
  have heq : X = matrixOfCols ∘ (fun ω (t : Fin T) ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) := by
    funext ω; ext i t; rfl
  rw [heq]
  exact (measurable_matrixOfCols n T).comp_aemeasurable hcols

/-- Pushing `stdGaussianMatrix n T` forward by reading its `T` columns in `EuclideanSpace ℝ (Fin n)`
yields the product of `T` standard Gaussian laws. -/
private lemma map_cols_stdGaussianMatrix (n T : ℕ) :
    (stdGaussianMatrix n T).map (fun Y (t : Fin T) ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i t)) =
      Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let cols : Matrix (Fin n) (Fin T) ℝ → (Fin T → EuclideanSpace ℝ (Fin n)) :=
    fun Y t ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i t)
  have hcols_meas : Measurable cols :=
    measurable_pi_iff.mpr fun t ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply)
  let eLin : (Fin T → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin T × Fin n) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun p : Fin T × Fin n ↦ (f p.1).ofLp p.2
      invFun := fun x t ↦ WithLp.toLp 2 fun i : Fin n ↦ x.ofLp (t, i)
      left_inv := fun f ↦ by funext t; ext i; rfl
      right_inv := fun x ↦ by ext ⟨t, i⟩; rfl
      map_add' := fun f g ↦ by ext ⟨t, i⟩; rfl
      map_smul' := fun c f ↦ by ext ⟨t, i⟩; rfl }
  let e : (Fin T → EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin T × Fin n) :=
    eLin.toContinuousLinearEquiv
  have hmap_L : ((stdGaussianMatrix n T).map cols).map e =
      stdGaussian (EuclideanSpace ℝ (Fin T × Fin n)) := by
    rw [Measure.map_map e.continuous.measurable hcols_meas]
    have htr_meas : Measurable (Matrix.transpose : Matrix (Fin n) (Fin T) ℝ →
        Matrix (Fin T) (Fin n) ℝ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Matrix.measurable_apply (i := j) (j := i)
    have hmp_t : MeasurePreserving Matrix.transpose (stdGaussianMatrix n T)
        (stdGaussianMatrix T n) := ⟨htr_meas, map_transpose_stdGaussianMatrix n T⟩
    exact ((measurePreserving_toEuclidean_stdGaussianMatrix T n).comp hmp_t).map_eq
  have hmap_R : (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).map e =
      stdGaussian (EuclideanSpace ℝ (Fin T × Fin n)) := by
    have hof_map : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (WithLp.measurable_ofLp 2 _)
        (WithLp.measurable_toLp 2 _)]
      have hid : (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) ∘ WithLp.toLp 2 = id := rfl
      rw [hid, Measure.map_id]
    have hmp1 := measurePreserving_pi
      (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
      (fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (fun _ ↦ ⟨WithLp.measurable_ofLp 2 _, hof_map⟩)
    have hpi_eq : (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun f : Fin T → Fin n → ℝ ↦ WithLp.toLp 2 fun p : Fin T × Fin n ↦ f p.1 p.2) =
        stdGaussian (EuclideanSpace ℝ (Fin T × Fin n)) := by
      rw [← map_pi_eq_stdGaussian]
      have hcomp2 :
          (fun f : Fin T → Fin n → ℝ ↦ WithLp.toLp 2 fun p : Fin T × Fin n ↦ f p.1 p.2) =
          (WithLp.toLp 2) ∘ fun f : Fin T → Fin n → ℝ ↦ fun p : Fin T × Fin n ↦ f p.1 p.2 := rfl
      have hunc_meas : Measurable (fun f : Fin T → Fin n → ℝ ↦
          fun p : Fin T × Fin n ↦ f p.1 p.2) :=
        measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      rw [hcomp2, ← Measure.map_map (WithLp.measurable_toLp 2 _) hunc_meas]
      congr 1
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
      have hpre : (fun f : Fin T → Fin n → ℝ ↦ fun p : Fin T × Fin n ↦ f p.1 p.2) ⁻¹'
          Set.univ.pi s =
          Set.univ.pi fun t : Fin T ↦ Set.univ.pi fun i : Fin n ↦ s (t, i) := by
        ext f; simp [Set.mem_pi]
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
    have hcomp3 : (e : (Fin T → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin T × Fin n)) =
        (fun f : Fin T → Fin n → ℝ ↦ WithLp.toLp 2 fun p : Fin T × Fin n ↦ f p.1 p.2) ∘
          (fun f t ↦ (f t).ofLp) := rfl
    rw [hcomp3, ← Measure.map_map (by fun_prop) hmp1.measurable, hmp1.map_eq, hpi_eq]
  have hinv := congrArg (Measure.map e.symm) (hmap_L.trans hmap_R.symm)
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at hinv
  simpa [Function.comp_def] using hinv

/-- **Joint Gaussian matrix law reduction (`X =ᵈ Σ^{1/2} Y`)**: if the `T` columns of
`X : Ω → Matrix (Fin n) (Fin T) ℝ` are independent centered Gaussian vectors with covariance `S`
(`S.PosSemidef`), then `X` has the same distribution as `CFC.sqrt S * Y` under
`Y ~ stdGaussianMatrix n T`. -/
theorem map_sqrt_mul_stdGaussianMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    P.map X = (TauCeti.Probability.stdGaussianMatrix n T).map (fun Y ↦ CFC.sqrt S * Y) := by
  have hindep_lp : iIndepFun (fun (t : Fin T) ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) P :=
    hX_indep.comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ WithLp.measurable_toLp 2 _)
  have hpi_X : HasLaw (fun ω (t : Fin T) ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S) P :=
    hindep_lp.hasLaw_pi hX_law
  have hX_map : P.map X =
      (Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S).map matrixOfCols := by
    have heq : X = matrixOfCols ∘ (fun ω (t : Fin T) ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) := by
      funext ω; ext i t; rfl
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable (measurable_matrixOfCols n T).aemeasurable
      hpi_X.aemeasurable, hpi_X.map_eq]
  have hsqrt_tr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hsqrt_sq : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
    rw [hsqrt_tr, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hR_mat : (stdGaussianMatrix n T).map (fun Y ↦ CFC.sqrt S * Y) =
      matrixNormalMeasure 0 S 1 := by
    have hfn : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ CFC.sqrt S * Y) =
        fun Y ↦ CFC.sqrt S * Y * (1 : Matrix (Fin T) (Fin T) ℝ) + 0 := by
      funext Y; simp
    rw [stdGaussianMatrix_def, hfn, map_mul_mul_add_matrixNormalMeasure 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one (CFC.sqrt S) 1 0]
    simp [hsqrt_sq]
  rw [hR_mat, hX_map]
  refine (matrixVecMeasurableEquiv (m := Fin n) (n := Fin T) (α := ℝ)
    2).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun (funext fun z ↦ ?_)
  have hvec_L : ((Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S).map matrixOfCols).map
      (matrixVecMeasurableEquiv (m := Fin n) (n := Fin T) (α := ℝ) 2) =
      (Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S).map
        (fun f ↦ WithLp.toLp 2 (matrixOfCols f).vec) := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_matrixOfCols n T)]
    simp only [Function.comp_def, matrixVecMeasurableEquiv_apply]
  have hvec_R : (matrixNormalMeasure (0 : Matrix (Fin n) (Fin T) ℝ) S 1).map
      (matrixVecMeasurableEquiv (m := Fin n) (n := Fin T) (α := ℝ) 2) =
      multivariateGaussian 0 ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S) := by
    have hcoe : (⇑(matrixVecMeasurableEquiv (m := Fin n) (n := Fin T) (α := ℝ) 2)) =
        fun M ↦ WithLp.toLp 2 M.vec := funext fun M ↦ matrixVecMeasurableEquiv_apply 2 M
    rw [hcoe]
    exact map_vec_matrixNormalMeasure (0 : Matrix (Fin n) (Fin T) ℝ) hS Matrix.PosSemidef.one
  rw [hvec_L, hvec_R, charFun_multivariateGaussian (Matrix.PosSemidef.one.kronecker hS)]
  let zcol : Fin T → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 fun i ↦ z.ofLp (t, i)
  have hmeas_vec : Measurable (fun f : Fin T → EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (matrixOfCols f).vec) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p ↦ ?_)
    change Measurable ((fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp p.2) ∘
      fun f : Fin T → EuclideanSpace ℝ (Fin n) ↦ f p.1)
    exact ((measurable_pi_apply p.2).comp (WithLp.measurable_ofLp 2 _)).comp
      (measurable_pi_apply p.1)
  have hinner (f : Fin T → EuclideanSpace ℝ (Fin n)) :
      ⟪WithLp.toLp 2 (matrixOfCols f).vec, z⟫ = ∑ t : Fin T, ⟪f t, zcol t⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [matrixOfCols, zcol, Matrix.vec]
  have hquad : z.ofLp ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S) *ᵥ z.ofLp =
      ∑ t : Fin T, (zcol t).ofLp ⬝ᵥ S *ᵥ (zcol t).ofLp := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single t]
    · simp [zcol]
    · intro t' _ ht'
      simp [ht'.symm]
    · intro ht
      exact (ht (Finset.mem_univ t)).elim
  rw [charFun_apply, integral_map hmeas_vec.aemeasurable (by fun_prop)]
  simp_rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    integral_fintype_prod_eq_prod (f := fun t v ↦ Complex.exp (⟪v, zcol t⟫ * Complex.I)),
    ← charFun_apply, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  simp only [hquad, Complex.ofReal_sum]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]

/-- **Sample covariance Gaussian law reduction**: under the hypotheses of
`map_sqrt_mul_stdGaussianMatrix_eq`, the empirical covariance `Matrix.sampleCovariance (X ω)` has
the same distribution as `(T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)` under
`Y ~ stdGaussianMatrix n T`. -/
theorem map_sampleCovariance_gaussian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    P.map (fun ω ↦ Matrix.sampleCovariance (X ω)) =
      (TauCeti.Probability.stdGaussianMatrix n T).map
        (fun Y ↦ (T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)) := by
  have hX_meas : AEMeasurable X P := aemeasurable_of_columns hX_law
  have hsc_cont := continuous_sampleCovariance_fin n T
  have hmul_meas : Measurable (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ CFC.sqrt S * Y) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hsqrt_tr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  calc P.map (fun ω ↦ Matrix.sampleCovariance (X ω))
      = (P.map X).map Matrix.sampleCovariance :=
        (AEMeasurable.map_map_of_aemeasurable hsc_cont.measurable.aemeasurable hX_meas).symm
    _ = ((stdGaussianMatrix n T).map (fun Y ↦ CFC.sqrt S * Y)).map Matrix.sampleCovariance := by
        rw [map_sqrt_mul_stdGaussianMatrix_eq hS hX_indep hX_law]
    _ = (stdGaussianMatrix n T).map (Matrix.sampleCovariance ∘ fun Y ↦ CFC.sqrt S * Y) :=
        Measure.map_map hsc_cont.measurable hmul_meas
    _ = (stdGaussianMatrix n T).map
          (fun Y ↦ (T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)) := by
        congr 1; funext Y
        simp only [Function.comp_apply, Matrix.sampleCovariance_def, Fintype.card_fin, one_div,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hsqrt_tr,
          Matrix.mul_assoc]

end GaussianColumnsLaw

/-! ### 2. Universal operator-norm bound for `Y * Yᵀ` -/

section StandardWishartOpNorm

/-- Continuity (hence measurability) of the Euclidean `L²` operator norm on `m × r` real
matrices. -/
private lemma continuous_l2_opNorm (m r : ℕ) :
    Continuous (fun M : Matrix (Fin m) (Fin r) ℝ ↦ ‖M‖) :=
  continuous_norm

/-- **Universal exponential upper-tail bound for `‖Y * Yᵀ‖`**: for every `n, T : ℕ` and
`Y ~ stdGaussianMatrix n T`,
`(stdGaussianMatrix n T).real {Y | 9 * (n + T) < ‖Y * Yᵀ‖} ≤ exp (-(n + T) / 2)`. -/
theorem measureReal_opNorm_stdGaussianMatrix_mul_transpose_gt_le (n T : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix n T).real
        {Y | 9 * ((n : ℝ) + (T : ℝ)) < ‖Y * Yᵀ‖} ≤
      Real.exp (-((n : ℝ) + (T : ℝ)) / 2) := by
  let In : Matrix (Fin n) (Fin n) ℝ := 1
  let IT : Matrix (Fin T) (Fin T) ℝ := 1
  have hIn_norm : ‖In‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hIT_norm : ‖IT‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hIn_tr : (Inᵀ * In).trace = (n : ℝ) := by simp [In]
  have hIT_tr : (ITᵀ * IT).trace = (T : ℝ) := by simp [IT]
  let u : ℝ := Real.sqrt ((n : ℝ) + (T : ℝ))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have htail := measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le In IT hu
  have hexp : -u ^ 2 / 2 = -((n : ℝ) + (T : ℝ)) / 2 := by
    dsimp only [u]; rw [Real.sq_sqrt (by positivity)]
  rw [hexp] at htail
  refine (measureReal_mono fun Y hY ↦ ?_).trans htail
  simp only [Set.mem_ofPred_eq] at hY ⊢
  have hnorm_Y : ‖(In * Y * IT).toEuclideanLin.toContinuousLinearMap‖ = ‖Y‖ := by
    simp only [In, IT, Matrix.one_mul, Matrix.mul_one]; rfl
  have hYY : ‖Y * Yᵀ‖ = ‖Y‖ ^ 2 := by
    have hcs := Matrix.l2_opNorm_conjTranspose_mul_self Yᵀ
    have htr_norm : ‖Yᵀ‖ = ‖Y‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose Y
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      htr_norm, ← sq] at hcs
    exact hcs
  have h9 : (3 * Real.sqrt ((n : ℝ) + (T : ℝ))) ^ 2 < ‖Y‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hYY]; linarith
  have h3lt : 3 * Real.sqrt ((n : ℝ) + (T : ℝ)) < ‖Y‖ := by
    nlinarith [norm_nonneg Y, Real.sqrt_nonneg ((n : ℝ) + (T : ℝ))]
  have hsum_sqrt : Real.sqrt (n : ℝ) + Real.sqrt (T : ℝ) + u ≤
      3 * Real.sqrt ((n : ℝ) + (T : ℝ)) := by
    have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + (T : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (T : ℝ) ≤ Real.sqrt ((n : ℝ) + (T : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    dsimp only [u]; linarith
  have h1n : ‖In.toEuclideanLin.toContinuousLinearMap‖ = ‖In‖ := rfl
  have h1T : ‖IT.toEuclideanLin.toContinuousLinearMap‖ = ‖IT‖ := rfl
  rw [hnorm_Y, h1n, h1T, hIn_tr, hIT_tr]
  have hle1 : ‖In‖ * Real.sqrt (T : ℝ) ≤ Real.sqrt (T : ℝ) := by
    nlinarith [Real.sqrt_nonneg (T : ℝ)]
  have hle2 : Real.sqrt (n : ℝ) * ‖IT‖ ≤ Real.sqrt (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hle3 : u * ‖In‖ * ‖IT‖ ≤ u := by
    have ha : u * ‖In‖ ≤ u := mul_le_of_le_one_right hu hIn_norm
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg IT)).trans
      (mul_le_of_le_one_right hu hIT_norm)
  linarith

private lemma tendsto_exp_neg_half_add {n T : ℕ → ℕ}
    (hnT : Tendsto (fun k ↦ n k + T k) atTop atTop) :
    Tendsto (fun k ↦ Real.exp (-((n k : ℝ) + (T k : ℝ)) / 2)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun k ↦ ((n k : ℝ) + (T k : ℝ))) atTop atTop := by
    convert (tendsto_natCast_atTop_atTop (R := ℝ)).comp hnT using 1
    funext k; simp only [Function.comp_apply, Nat.cast_add]
  refine Real.tendsto_exp_atBot.comp ?_
  have hlin : (fun k ↦ -((n k : ℝ) + (T k : ℝ)) / 2) =
      fun k ↦ (-2⁻¹ : ℝ) * ((n k : ℝ) + (T k : ℝ)) := by funext k; ring
  rw [hlin]
  exact Tendsto.const_mul_atTop_of_neg (by norm_num : (-2⁻¹ : ℝ) < 0) hcast

/-- **Asymptotic probability-one bound `‖Y * Yᵀ‖ ≤ 9 (n + T)`**: along any sequence with
`n k + T k → ∞`, `(stdGaussianMatrix (n k) (T k)).real {Y | ‖Y * Yᵀ‖ ≤ 9 * (n k + T k)} → 1`. -/
theorem tendsto_prob_opNorm_stdGaussianMatrix_mul_transpose_le {n T : ℕ → ℕ}
    (hnT : Tendsto (fun k ↦ n k + T k) atTop atTop) :
    Tendsto (fun k ↦ (TauCeti.Probability.stdGaussianMatrix (n k) (T k)).real
      {Y | ‖Y * Yᵀ‖ ≤ 9 * ((n k : ℝ) + (T k : ℝ))}) atTop (𝓝 1) := by
  have htail : Tendsto (fun k ↦ (stdGaussianMatrix (n k) (T k)).real
      {Y | 9 * ((n k : ℝ) + (T k : ℝ)) < ‖Y * Yᵀ‖}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun k ↦ measureReal_opNorm_stdGaussianMatrix_mul_transpose_gt_le (n k) (T k))
      (tendsto_exp_neg_half_add hnT)
  have heq (k : ℕ) : (stdGaussianMatrix (n k) (T k)).real
      {Y | ‖Y * Yᵀ‖ ≤ 9 * ((n k : ℝ) + (T k : ℝ))} =
      1 - (stdGaussianMatrix (n k) (T k)).real {Y | 9 * ((n k : ℝ) + (T k : ℝ)) < ‖Y * Yᵀ‖} := by
    have hms : MeasurableSet {Y : Matrix (Fin (n k)) (Fin (T k)) ℝ |
        9 * ((n k : ℝ) + (T k : ℝ)) < ‖Y * Yᵀ‖} :=
      measurableSet_lt measurable_const
        ((continuous_l2_opNorm (n k) (n k)).comp (continuous_id.matrix_mul
          (continuous_matrix fun i j ↦ continuous_apply_apply j i))).measurable
    have hcompl : {Y : Matrix (Fin (n k)) (Fin (T k)) ℝ |
        ‖Y * Yᵀ‖ ≤ 9 * ((n k : ℝ) + (T k : ℝ))} =
        {Y | 9 * ((n k : ℝ) + (T k : ℝ)) < ‖Y * Yᵀ‖}ᶜ := by
      ext Y; simp [Set.mem_ofPred_eq]
    rw [hcompl, probReal_compl_eq_one_sub hms]
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub htail

end StandardWishartOpNorm

/-! ### 3. Trace mean, variance, and Chebyshev lower tail -/

section TraceMomentsAndTail

/-- Pointwise trace identity `Tr(T⁻¹ • (√S * (Y * Yᵀ) * √S)) = T⁻¹ * Tr(S * (Y * Yᵀ))` for
positive-semidefinite `S`. -/
private lemma trace_sampleCovariance_model_eq {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (Y : Matrix (Fin n) (Fin T) ℝ) :
    Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)) =
      (T : ℝ)⁻¹ * ((S * (Y * Yᵀ)).trace) := by
  rw [Matrix.trace_smul, smul_eq_mul, hS.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm]

/-- Finite second moment of `Y ↦ Tr(T⁻¹ • (√S * (Y * Yᵀ) * √S))` under `stdGaussianMatrix n T`. -/
private lemma memLp_trace_sampleCovariance_gaussian (n T : ℕ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    MemLp (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))) 2
      (stdGaussianMatrix n T) := by
  let Ssym : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩
  have hmemW : MemLp (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((Ssym : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)).trace) 2
      (wishartGramMeasure T (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    memLp_trace_mul_wishartGramMeasure Ssym (1 : Matrix (Fin n) (Fin n) ℝ) T 2
  rw [← map_gramSym_stdGaussianMatrix n T] at hmemW
  have hmemG := (memLp_map_measure_iff hmemW.aestronglyMeasurable
    (measurable_gramSym n T).aemeasurable).mp hmemW
  refine (hmemG.const_mul (T : ℝ)⁻¹).congr_norm ?_ ?_
  · have hcont : Continuous (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
        Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply]
      fun_prop
    exact hcont.aestronglyMeasurable
  · exact ae_of_all _ fun Y ↦ by
      dsimp only [Function.comp_apply]
      rw [coe_gramSym, ← trace_sampleCovariance_model_eq hS Y]

/-- **Unbiased trace expectation**: for `0 < T` and `hS : S.PosSemidef`,
`∫ Y, Tr(T⁻¹ • (√S * (Y * Yᵀ) * √S)) ∂(stdGaussianMatrix n T) = S.trace`. -/
theorem integral_trace_sampleCovariance_gaussian {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ Y, Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))
      ∂(TauCeti.Probability.stdGaussianMatrix n T) = S.trace := by
  let Ssym : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩
  have hcontW : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((Ssym : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)).trace) :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  have hintW := integral_trace_mul_wishartGramMeasure
    (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one Ssym T
  rw [← map_gramSym_stdGaussianMatrix n T,
    integral_map (measurable_gramSym n T).aemeasurable hcontW.aestronglyMeasurable] at hintW
  simp only [Ssym, coe_gramSym, Matrix.mul_one] at hintW
  simp_rw [trace_sampleCovariance_model_eq hS]
  rw [integral_const_mul, hintW]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  field_simp

/-- **Trace variance bound**: for `0 < T` and `hS : S.PosSemidef`,
`Var[Y ↦ Tr(T⁻¹ • (√S * (Y * Yᵀ) * √S)); stdGaussianMatrix n T] ≤ (2 / T) * (S ^ 2).trace`. -/
theorem variance_trace_sampleCovariance_gaussian_le {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    variance (fun Y ↦ Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)))
      (TauCeti.Probability.stdGaussianMatrix n T) ≤ (2 / (T : ℝ)) * (S ^ 2).trace := by
  let Ssym : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩
  have hcontW : Continuous (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((Ssym : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)).trace) :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  have hvarW := variance_trace_mul_wishartGramMeasure
    (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one Ssym T
  rw [← map_gramSym_stdGaussianMatrix n T,
    variance_map hcontW.measurable.aemeasurable (measurable_gramSym n T).aemeasurable] at hvarW
  have hcomp : ((fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((Ssym : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)).trace) ∘
      gramSym (k := n) (n := T)) = fun Y ↦ (S * (Y * Yᵀ)).trace := by
    funext Y; simp [Ssym, coe_gramSym]
  rw [hcomp] at hvarW
  simp only [Ssym, Matrix.mul_one, ← sq] at hvarW
  have hfn : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))) =
      fun Y ↦ (T : ℝ)⁻¹ * (S * (Y * Yᵀ)).trace :=
    funext fun Y ↦ trace_sampleCovariance_model_eq hS Y
  rw [hfn, variance_const_mul, hvarW]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  apply le_of_eq
  field_simp

/-- **Positive-semidefinite squared-trace inequality**: for `hS : S.PosSemidef`,
`(S ^ 2).trace ≤ S.trace ^ 2`. -/
theorem trace_sq_le_trace_sq_of_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : (S ^ 2).trace ≤ S.trace ^ 2 := by
  have htr1 : S.trace = ∑ i : Fin n, hS.isHermitian.eigenvalues i := by
    simpa using hS.isHermitian.trace_eq_sum_eigenvalues
  have htr2 : (S ^ 2).trace = ∑ i : Fin n, (hS.isHermitian.eigenvalues i) ^ 2 := by
    simpa using hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
  rw [htr1, htr2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hS.eigenvalues_nonneg i

private lemma measurable_sampleCovariance_model (n T : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      (T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)) :=
  (((continuous_const.matrix_mul
    (continuous_id.matrix_mul (continuous_matrix fun i j ↦
      continuous_apply_apply j i))).matrix_mul continuous_const).const_smul (T : ℝ)⁻¹).measurable

private lemma hasLaw_sampleCovariance_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ Matrix.sampleCovariance (X ω))
      ((stdGaussianMatrix n T).map
        (fun Y ↦ (T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))) P :=
  { aemeasurable := (continuous_sampleCovariance_fin n T).measurable.comp_aemeasurable
      (aemeasurable_of_columns hX_law)
    map_eq := map_sampleCovariance_gaussian_eq hS hX_indep hX_law }

/-- **Chebyshev lower-tail bound for `Tr(sampleCovariance X)`**: for `0 < T`, `hS : S.PosSemidef`,
and `X` with independent `N(0, S)` columns,
`P.real {ω | Matrix.trace (Matrix.sampleCovariance (X ω)) < S.trace / 2} ≤ 8 / T`. -/
theorem measureReal_trace_sampleCovariance_lt_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    P.real {ω | Matrix.trace (Matrix.sampleCovariance (X ω)) < S.trace / 2} ≤ 8 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have htr_nonneg : 0 ≤ S.trace := hS.trace_nonneg
  rcases htr_nonneg.eq_or_lt with htr0 | htr_pos
  · have hpsd (ω : Ω) : 0 ≤ (Matrix.sampleCovariance (X ω)).trace :=
      (Matrix.posSemidef_sampleCovariance (X ω)).trace_nonneg
    have hempty : {ω : Ω | Matrix.trace (Matrix.sampleCovariance (X ω)) < S.trace / 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← htr0, zero_div]
      exact hpsd ω
    rw [hempty, measureReal_empty]
    positivity
  · let g : Matrix (Fin n) (Fin T) ℝ → ℝ := fun Y ↦
      Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S))
    have hlaw_sc := hasLaw_sampleCovariance_gaussian hS hX_indep hX_law
    have htr_meas : Measurable (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
      Finset.measurable_sum _ fun i _ ↦ Matrix.measurable_apply
    have hms_lt : MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | M.trace < S.trace / 2} :=
      measurableSet_lt htr_meas measurable_const
    have hprob_eq : P.real {ω | Matrix.trace (Matrix.sampleCovariance (X ω)) < S.trace / 2} =
        (stdGaussianMatrix n T).real {Y | g Y < S.trace / 2} := by
      rw [hlaw_sc.measureReal_eq hms_lt, Measure.real,
        Measure.map_apply (measurable_sampleCovariance_model n T S) hms_lt]
      rfl
    rw [hprob_eq]
    have hmem : MemLp g 2 (stdGaussianMatrix n T) :=
      memLp_trace_sampleCovariance_gaussian n T hS
    have hmean : (stdGaussianMatrix n T)[g] = S.trace :=
      integral_trace_sampleCovariance_gaussian hT hS
    have hsub : {Y : Matrix (Fin n) (Fin T) ℝ | g Y < S.trace / 2} ⊆
        {Y | S.trace / 2 ≤ |g Y - (stdGaussianMatrix n T)[g]|} := by
      intro Y hY
      simp only [Set.mem_ofPred_eq, hmean] at hY ⊢
      exact (le_abs.mpr (Or.inr (by linarith)))
    have hcheb_enn := meas_ge_le_variance_div_sq hmem (c := S.trace / 2) (by positivity)
    have hvar_nn : 0 ≤ variance g (stdGaussianMatrix n T) := variance_nonneg _ _
    have hden_pos : 0 < (S.trace / 2) ^ 2 := by positivity
    have hcheb : (stdGaussianMatrix n T).real
        {Y | S.trace / 2 ≤ |g Y - (stdGaussianMatrix n T)[g]|} ≤
        variance g (stdGaussianMatrix n T) / (S.trace / 2) ^ 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg hvar_nn hden_pos.le)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn
    have hvar_le : variance g (stdGaussianMatrix n T) ≤ (2 / (T : ℝ)) * S.trace ^ 2 :=
      (variance_trace_sampleCovariance_gaussian_le hT hS).trans
        (mul_le_mul_of_nonneg_left (trace_sq_le_trace_sq_of_posSemidef hS) (by positivity))
    calc (stdGaussianMatrix n T).real {Y | g Y < S.trace / 2}
        ≤ (stdGaussianMatrix n T).real
            {Y | S.trace / 2 ≤ |g Y - (stdGaussianMatrix n T)[g]|} := measureReal_mono hsub
      _ ≤ variance g (stdGaussianMatrix n T) / (S.trace / 2) ^ 2 := hcheb
      _ ≤ ((2 / (T : ℝ)) * S.trace ^ 2) / (S.trace / 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le hden_pos.le
      _ = 8 / (T : ℝ) := by
          have htr_ne : S.trace ≠ 0 := htr_pos.ne'
          field_simp; ring

end TraceMomentsAndTail

/-! ### 4. Repaired Lemma `bEbounded` and vanishing-ratio sharpness -/

section LemmaBEbounded

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Operator norm of `(CFC.sqrt S) ^ 2 = S` gives `‖CFC.sqrt S‖ ^ 2 = ‖S‖` for positive-semidefinite
real `S`. -/
private lemma l2_opNorm_cfcSqrt_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ‖CFC.sqrt S‖ * ‖CFC.sqrt S‖ = ‖S‖ := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt S)
  have hH : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [hH, CFC.sqrt_mul_sqrt_self S hS.nonneg] at h1
  exact h1.symm

/-- Pointwise operator-norm bound `‖T⁻¹ • (√S * (Y * Yᵀ) * √S)‖ ≤ T⁻¹ * ‖S‖ * ‖Y * Yᵀ‖`. -/
private lemma opNorm_sampleCovariance_model_le {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (Y : Matrix (Fin n) (Fin T) ℝ) :
    ‖(T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)‖ ≤
      (T : ℝ)⁻¹ * ‖S‖ * ‖Y * Yᵀ‖ := by
  have hsmul : ‖(T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)‖ =
      (T : ℝ)⁻¹ * ‖CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
  have hbound : ‖CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S‖ ≤ ‖S‖ * ‖Y * Yᵀ‖ := by
    calc ‖CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S‖
        ≤ ‖CFC.sqrt S * (Y * Yᵀ)‖ * ‖CFC.sqrt S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖CFC.sqrt S‖ * ‖Y * Yᵀ‖) * ‖CFC.sqrt S‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖CFC.sqrt S‖ * ‖CFC.sqrt S‖) * ‖Y * Yᵀ‖ := by ring
      _ = ‖S‖ * ‖Y * Yᵀ‖ := by rw [l2_opNorm_cfcSqrt_sq hS]
  rw [hsmul]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Nat.cast_nonneg T))).trans_eq
    (mul_assoc _ _ _).symm

/-- **Repaired Lemma  (sharp universal `(q + 1)` form)**:
as `n k, T k → ∞` with `0 < T k` and `(S k).PosSemidef`, there exists `C > 0` (universally `C = 9`,
not even needing upper bounds on `n k / T k` or `‖S k‖`) such that with probability tending to `1`,
`‖sampleCovariance (X k ω)‖ ≤ (n k / T k + 1) * ‖S k‖ * C` and
`(S k).trace / C ≤ (sampleCovariance (X k ω)).trace`. -/
theorem tendsto_prob_opNorm_and_trace_sampleCovariance
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun k ↦ (P k).real
      {ω | ‖Matrix.sampleCovariance (X k ω)‖ ≤ ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * C ∧
        (S k).trace / C ≤ (Matrix.sampleCovariance (X k ω)).trace}) atTop (𝓝 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hexp : Tendsto (fun k ↦ Real.exp (-((n k : ℝ) + (T k : ℝ)) / 2)) atTop (𝓝 0) :=
    tendsto_exp_neg_half_add (hn.atTop_add_atTop hT)
  have h8T : Tendsto (fun k ↦ 8 / (T k : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((T k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT)
    simpa [div_eq_mul_inv] using hinv.const_mul (8 : ℝ)
  have hsum_zero : Tendsto (fun k ↦
      Real.exp (-((n k : ℝ) + (T k : ℝ)) / 2) + 8 / (T k : ℝ)) atTop (𝓝 0) := by
    simpa using hexp.add h8T
  have hbad_zero : Tendsto (fun k ↦ 1 - (P k).real
      {ω | ‖Matrix.sampleCovariance (X k ω)‖ ≤ ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 ∧
        (S k).trace / 9 ≤ (Matrix.sampleCovariance (X k ω)).trace}) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sub_nonneg.mpr (measureReal_le_one (P k) _))
      (fun k ↦ ?_) hsum_zero
    let Ev (k : ℕ) : Set (Matrix (Fin (n k)) (Fin (n k)) ℝ) :=
      {M | ‖M‖ ≤ ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 ∧ (S k).trace / 9 ≤ M.trace}
    have hEv_meas : MeasurableSet (Ev k) := by
      refine (measurableSet_le (continuous_l2_opNorm (n k) (n k)).measurable measurable_const).inter
        (measurableSet_le measurable_const (Finset.measurable_sum _ fun _ _ ↦
          Matrix.measurable_apply))
    have hlaw_sc := hasLaw_sampleCovariance_gaussian (hS_psd k) (hX_indep k) (hX_law k)
    have hnull : NullMeasurableSet {ω | Matrix.sampleCovariance (X k ω) ∈ Ev k} (P k) :=
      hlaw_sc.aemeasurable.nullMeasurable hEv_meas
    rw [show {ω : Ω k | ‖Matrix.sampleCovariance (X k ω)‖ ≤
          ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 ∧
          (S k).trace / 9 ≤ (Matrix.sampleCovariance (X k ω)).trace} =
        {ω | Matrix.sampleCovariance (X k ω) ∈ Ev k} from rfl,
      ← probReal_compl_eq_one_sub₀ hnull]
    have hcompl_eq : (P k).real {ω | Matrix.sampleCovariance (X k ω) ∈ Ev k}ᶜ =
        (P k).real {ω | Matrix.sampleCovariance (X k ω) ∈ (Ev k)ᶜ} := rfl
    rw [hcompl_eq]
    have hsub : {ω : Ω k | Matrix.sampleCovariance (X k ω) ∈ (Ev k)ᶜ} ⊆
        {ω | ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 < ‖Matrix.sampleCovariance (X k ω)‖} ∪
          {ω | (Matrix.sampleCovariance (X k ω)).trace < (S k).trace / 2} := by
      intro ω hω
      simp only [Ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
      rcases hω with h1 | h2
      · exact Or.inl h1
      · refine Or.inr (h2.trans_le ?_)
        have htr_nn : 0 ≤ (S k).trace := (hS_psd k).trace_nonneg
        linarith
    have hop_le : (P k).real
        {ω | ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 < ‖Matrix.sampleCovariance (X k ω)‖} ≤
        Real.exp (-((n k : ℝ) + (T k : ℝ)) / 2) := by
      have hms_gt : MeasurableSet {M : Matrix (Fin (n k)) (Fin (n k)) ℝ |
          ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 < ‖M‖} :=
        measurableSet_lt measurable_const (continuous_l2_opNorm (n k) (n k)).measurable
      rw [hlaw_sc.measureReal_eq hms_gt, Measure.real,
        Measure.map_apply (measurable_sampleCovariance_model (n k) (T k) (S k)) hms_gt]
      refine (measureReal_mono fun Y hY ↦ ?_).trans
        (measureReal_opNorm_stdGaussianMatrix_mul_transpose_gt_le (n k) (T k))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hY ⊢
      by_contra! hle
      have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr (hT_pos k)
      have h1 := opNorm_sampleCovariance_model_le (hS_psd k) Y
      have h2 : (T k : ℝ)⁻¹ * ‖S k‖ * ‖Y * Yᵀ‖ ≤
          (T k : ℝ)⁻¹ * ‖S k‖ * (9 * ((n k : ℝ) + (T k : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h3 : (T k : ℝ)⁻¹ * ‖S k‖ * (9 * ((n k : ℝ) + (T k : ℝ))) =
          ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 := by
        field_simp [hTk_pos.ne']
      linarith
    have htr_le : (P k).real {ω | (Matrix.sampleCovariance (X k ω)).trace < (S k).trace / 2} ≤
        8 / (T k : ℝ) :=
      measureReal_trace_sampleCovariance_lt_half_le (hT_pos k) (hS_psd k) (hX_indep k) (hX_law k)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add hop_le htr_le))
  have hsub1 : Tendsto (fun k ↦ 1 - (1 - (P k).real
      {ω | ‖Matrix.sampleCovariance (X k ω)‖ ≤ ((n k : ℝ) / (T k : ℝ) + 1) * ‖S k‖ * 9 ∧
        (S k).trace / 9 ≤ (Matrix.sampleCovariance (X k ω)).trace})) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hbad_zero
  rw [sub_zero] at hsub1
  simpa only [sub_sub_cancel] using hsub1

/-- **Repaired Lemma  (literal `q ‖Σ‖ C` form under `0 < cq ≤ n / T`)**:
when the aspect ratio `q k = n k / T k` is bounded away from zero by `0 < cq ≤ n k / T k`,
there exists `C > 0` (namely `9 * (1 + cq⁻¹)`, without requiring upper bounds on `n k / T k` or
`‖S k‖`) such that with probability tending to `1`,
`‖sampleCovariance (X k ω)‖ ≤ (n k / T k) * ‖S k‖ * C` and
`(S k).trace / C ≤ (sampleCovariance (X k ω)).trace`. -/
theorem tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n T : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hT : Tendsto T atTop atTop) (hT_pos : ∀ k, 0 < T k)
    {cq : ℝ} (hcq_pos : 0 < cq) (hcq_le : ∀ k, cq ≤ (n k : ℝ) / (T k : ℝ))
    {S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} (hS_psd : ∀ k, (S k).PosSemidef)
    {X : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (T k)) ℝ}
    (hX_indep : ∀ k, iIndepFun (fun (t : Fin (T k)) ω i ↦ X k ω i t) (P k))
    (hX_law : ∀ k t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X k ω i t))
      (multivariateGaussian 0 (S k)) (P k)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun k ↦ (P k).real
      {ω | ‖Matrix.sampleCovariance (X k ω)‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
        (S k).trace / C ≤ (Matrix.sampleCovariance (X k ω)).trace}) atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀_tendsto⟩ := tendsto_prob_opNorm_and_trace_sampleCovariance
    hn hT hT_pos hS_psd hX_indep hX_law
  let C : ℝ := C₀ * (1 + cq⁻¹)
  have hC_pos : 0 < C := mul_pos hC₀_pos (by positivity)
  refine ⟨C, hC_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le hC₀_tendsto tendsto_const_nhds
    (fun k ↦ measureReal_mono fun ω hω ↦ ?_) (fun k ↦ measureReal_le_one (P k) _)⟩
  rcases hω with ⟨hop, htr⟩
  refine ⟨hop.trans ?_, ?_⟩
  · have hq_pos : 0 < (n k : ℝ) / (T k : ℝ) := hcq_pos.trans_le (hcq_le k)
    have h1_le : 1 ≤ ((n k : ℝ) / (T k : ℝ)) * cq⁻¹ :=
      (le_mul_inv_iff₀ hcq_pos).mpr (by simpa using hcq_le k)
    have hfactor : ((n k : ℝ) / (T k : ℝ) + 1) * C₀ ≤ ((n k : ℝ) / (T k : ℝ)) * C := by
      dsimp only [C]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hfactor (norm_nonneg (S k))
    linarith
  · refine (div_le_div_of_nonneg_left (hS_psd k).trace_nonneg hC₀_pos ?_).trans htr
    dsimp only [C]
    exact le_mul_of_one_le_right hC₀_pos.le (le_add_of_nonneg_right (inv_nonneg.mpr hcq_pos.le))

private lemma hasLaw_col_stdGaussianMatrix (n T : ℕ) (t : Fin T) :
    HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussianMatrix n T) := by
  refine ⟨(WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) |>.aemeasurable, ?_⟩
  rw [stdGaussianMatrix_def,
    map_col_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one t]
  have hz : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp [hz, multivariateGaussian_zero_one]

private lemma iIndepFun_col_lp_stdGaussianMatrix (n T : ℕ) :
    iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) ↦ WithLp.toLp 2 (fun i ↦ Y i t))
      (stdGaussianMatrix n T) := by
  rw [iIndepFun_iff_hasLaw_pi_pi (hasLaw_col_stdGaussianMatrix n T)]
  refine ⟨(measurable_pi_iff.mpr fun t ↦ (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)).aemeasurable, ?_⟩
  exact map_cols_stdGaussianMatrix n T

private lemma iIndepFun_cols_mul_cfcSqrt {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t)
      (stdGaussianMatrix n T) := by
  let φ : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun v ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) v).ofLp
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_ofLp 2 _).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable
  have heq : (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t) =
      fun t Y ↦ φ (WithLp.toLp 2 (fun i ↦ Y i t)) := by
    funext t Y i
    simp [φ, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [heq]
  exact (iIndepFun_col_lp_stdGaussianMatrix n T).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)

private lemma hasLaw_cols_mul_cfcSqrt {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (t : Fin T) :
    HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t))
      (multivariateGaussian 0 S) (stdGaussianMatrix n T) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hL_law : HasLaw L (multivariateGaussian 0 S)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨L.continuous.measurable.aemeasurable,
      (multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm⟩
  have hcomp : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t)) =
      L ∘ (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t)) := by
    funext Y; ext i
    simp [L, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcomp]
  exact hL_law.comp (hasLaw_col_stdGaussianMatrix n T t)

/-- **Vanishing-ratio counterexample to the literal `q ‖Σ‖ C` bound**: along `n k = k + 1`,
`T k = (k + 1) ^ 2`, and `S k = 1` on `stdGaussianMatrix (n k) (T k)`, every hypothesis of Lemma
 holds (`n k → ∞`, `T k → ∞`, `n k / T k ≤ 1`, `‖S k‖ ≤ 1`, independent
`N(0, 1)` columns), yet there is **no** constant `C > 0` for which
`‖sampleCovariance Y‖ ≤ (n k / T k) * ‖S k‖ * C` holds with probability tending to `1`. -/
theorem not_exists_const_opNorm_sampleCovariance_le_ratio_when_vanishing :
    ∃ (n T : ℕ → ℕ) (S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ),
      Tendsto n atTop atTop ∧
      Tendsto T atTop atTop ∧
      (∀ k, 0 < T k) ∧
      (∀ k, (S k).PosSemidef) ∧
      (∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq) ∧
      (∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS) ∧
      (∀ k, iIndepFun (fun (t : Fin (T k)) (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) i ↦ Y i t)
        (TauCeti.Probability.stdGaussianMatrix (n k) (T k))) ∧
      (∀ k t, HasLaw (fun (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) ↦
          WithLp.toLp 2 (fun i ↦ Y i t))
        (multivariateGaussian 0 (S k))
        (TauCeti.Probability.stdGaussianMatrix (n k) (T k))) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ Tendsto (fun k ↦
          (TauCeti.Probability.stdGaussianMatrix (n k) (T k)).real
            {Y | ‖Matrix.sampleCovariance Y‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
              (S k).trace / C ≤ (Matrix.sampleCovariance Y).trace}) atTop (𝓝 1) := by
  let n : ℕ → ℕ := fun k ↦ k + 1
  let T : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
  let S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ := fun _ ↦ 1
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat 1
  have hT : Tendsto T atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by dsimp [T]; positivity
  have hS_psd : ∀ k, (S k).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  have hq_bdd : ∃ Bq : ℝ, ∀ k, (n k : ℝ) / (T k : ℝ) ≤ Bq := ⟨1, fun k ↦ by
    dsimp [n, T]
    rw [div_le_one (by positivity)]
    push_cast
    nlinarith⟩
  have hS_bdd : ∃ BS : ℝ, ∀ k, ‖S k‖ ≤ BS := ⟨1, fun _ ↦ Matrix.l2_opNorm_one_le⟩
  have hcol_law (k : ℕ) (t : Fin (T k)) :
      HasLaw (fun Y : Matrix (Fin (n k)) (Fin (T k)) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t))
        (multivariateGaussian 0 (S k)) (stdGaussianMatrix (n k) (T k)) := by
    simpa [S, multivariateGaussian_zero_one] using hasLaw_col_stdGaussianMatrix (n k) (T k) t
  have hcol_indep (k : ℕ) :
      iIndepFun (fun (t : Fin (T k)) (Y : Matrix (Fin (n k)) (Fin (T k)) ℝ) i ↦ Y i t)
        (stdGaussianMatrix (n k) (T k)) :=
    (iIndepFun_col_lp_stdGaussianMatrix (n k) (T k)).comp
      (fun _ ↦ WithLp.ofLp) (fun _ ↦ WithLp.measurable_ofLp 2 _)
  refine ⟨n, T, S, hn, hT, hT_pos, hS_psd, hq_bdd, hS_bdd, hcol_indep, hcol_law, ?_⟩
  rintro ⟨C, hC_pos, hC_tendsto⟩
  have hq_zero : Tendsto (fun k ↦ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((n k : ℝ))⁻¹) * C) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
      simpa using hinv.mul_const C
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h1
    have hSk : ‖S k‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hnk_pos : (0 : ℝ) < n k := by dsimp [n]; positivity
    have hq_eq : (n k : ℝ) / (T k : ℝ) = (n k : ℝ)⁻¹ := by
      dsimp [n, T]; push_cast; field_simp
    rw [hq_eq]
    calc (n k : ℝ)⁻¹ * ‖S k‖ * C ≤ (n k : ℝ)⁻¹ * 1 * C := by gcongr
      _ = (n k : ℝ)⁻¹ * C := by ring
  have hev_lt : ∀ᶠ k in atTop, ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C < 1 / 2 :=
    hq_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hprob_le : ∀ᶠ k in atTop,
      (stdGaussianMatrix (n k) (T k)).real
        {Y | ‖Matrix.sampleCovariance Y‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
          (S k).trace / C ≤ (Matrix.sampleCovariance Y).trace} ≤ 8 / (T k : ℝ) := by
    filter_upwards [hev_lt] with k hk_lt
    refine (measureReal_mono fun Y hY ↦ ?_).trans
      (measureReal_trace_sampleCovariance_lt_half_le (hT_pos k) (hS_psd k)
        (hcol_indep k) (hcol_law k))
    simp only [Set.mem_ofPred_eq] at hY ⊢
    have hnorm_lt : ‖Matrix.sampleCovariance Y‖ < 1 / 2 := hY.1.trans_lt hk_lt
    have htr_le_norm : (Matrix.sampleCovariance Y).trace ≤
        (n k : ℝ) * ‖Matrix.sampleCovariance Y‖ := by
      have hpsd_sc := (Matrix.posSemidef_sampleCovariance Y).trace_nonneg
      have h := Matrix.norm_trace_le_card_mul_l2_opNorm (Matrix.sampleCovariance Y)
      rw [Fintype.card_fin, Real.norm_of_nonneg hpsd_sc] at h
      exact h
    have hStr : (S k).trace = (n k : ℝ) := by simp [S]
    have hnk_pos : (0 : ℝ) < n k := by dsimp [n]; positivity
    rw [hStr]
    nlinarith
  have h8T : Tendsto (fun k ↦ 8 / (T k : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ ((T k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT)
    simpa [div_eq_mul_inv] using hinv.const_mul (8 : ℝ)
  have hle_lim : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hC_tendsto h8T hprob_le
  linarith

/-- **Non-vacuity witness** on a non-diagonal `2 × 2` positive-semidefinite matrix
`S₀ = A₀ * A₀ᵀ` (with `S₀ 0 1 = 3 ≠ 0` and `S₀.trace = 7`) and an asymptotic non-scalar sequence
(`n k = k + 2`, `T k = k + 2`, `S k = diag(2, 1, ..., 1)`): verifies all hypotheses and conclusions
of the finite-dimension law, trace, and asymptotic `bEbounded` theorems are jointly inhabited. -/
theorem exists_sampleCovariance_opNorm_trace_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then 1 else 2
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀ * A₀ᵀ
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Y ↦ CFC.sqrt S₀ * Y
    S₀.PosSemidef ∧ S₀ 0 1 ≠ 0 ∧ S₀.trace = 7 ∧
      (stdGaussianMatrix 2 2).real
        {Y | Matrix.trace (Matrix.sampleCovariance (X₀ Y)) < S₀.trace / 2} ≤ 8 / 2 ∧
      ∃ (n T : ℕ → ℕ) (S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)
        (X : ∀ k, Matrix (Fin (n k)) (Fin (T k)) ℝ → Matrix (Fin (n k)) (Fin (T k)) ℝ),
        Tendsto n atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ k, 0 < T k) ∧
        (∀ k, (S k).PosSemidef) ∧ (∀ k, (1 : ℝ) ≤ (n k : ℝ) / (T k : ℝ)) ∧
        (∀ k, S k ≠ 1) ∧
        (∃ C : ℝ, 0 < C ∧ Tendsto (fun k ↦ (stdGaussianMatrix (n k) (T k)).real
          {Y | ‖Matrix.sampleCovariance (X k Y)‖ ≤ ((n k : ℝ) / (T k : ℝ)) * ‖S k‖ * C ∧
            (S k).trace / C ≤ (Matrix.sampleCovariance (X k Y)).trace}) atTop (𝓝 1)) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 0 then 1 else 2
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀ * A₀ᵀ
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Y ↦ CFC.sqrt S₀ * Y
  have hS₀_psd : S₀.PosSemidef := by
    simpa only [S₀, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A₀
  have hS₀_01 : S₀ 0 1 = 3 := by
    simp [S₀, A₀, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hS₀_01_ne : S₀ 0 1 ≠ 0 := by rw [hS₀_01]; norm_num
  have hS₀_tr : S₀.trace = 7 := by
    simp [S₀, A₀, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htail₀ : (stdGaussianMatrix 2 2).real
      {Y | Matrix.trace (Matrix.sampleCovariance (X₀ Y)) < S₀.trace / 2} ≤ 8 / (2 : ℝ) :=
    measureReal_trace_sampleCovariance_lt_half_le (n := 2) (T := 2) (by norm_num) hS₀_psd
      (iIndepFun_cols_mul_cfcSqrt S₀) (hasLaw_cols_mul_cfcSqrt S₀)
  let n : ℕ → ℕ := fun k ↦ k + 2
  let T : ℕ → ℕ := fun k ↦ k + 2
  let S : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ := fun k ↦
    Matrix.diagonal fun i : Fin (n k) ↦ if (i : ℕ) = 0 then (2 : ℝ) else 1
  let X : ∀ k, Matrix (Fin (n k)) (Fin (T k)) ℝ → Matrix (Fin (n k)) (Fin (T k)) ℝ :=
    fun k Y ↦ CFC.sqrt (S k) * Y
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat 2
  have hT : Tendsto T atTop atTop := tendsto_add_atTop_nat 2
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by dsimp [T]; positivity
  have hS_psd : ∀ k, (S k).PosSemidef := fun k ↦
    Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num
  have hcq : ∀ k, (1 : ℝ) ≤ (n k : ℝ) / (T k : ℝ) := fun k ↦ by
    dsimp [n, T]
    rw [div_self (by positivity)]
  have hS_ne : ∀ k, S k ≠ 1 := fun k h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin (n k)) (Fin (n k)) ℝ ↦ M 0 0) h
    simp [S] at h00
  obtain ⟨C, hC_pos, hC_tendsto⟩ :=
    tendsto_prob_opNorm_and_trace_sampleCovariance_of_ratio_pos
      hn hT hT_pos (by norm_num : (0 : ℝ) < 1) hcq hS_psd
      (fun k ↦ iIndepFun_cols_mul_cfcSqrt (S k)) (fun k t ↦ hasLaw_cols_mul_cfcSqrt (S k) t)
  refine ⟨hS₀_psd, hS₀_01_ne, hS₀_tr, htail₀,
    n, T, S, X, hn, hT, hT_pos, hS_psd, hcq, hS_ne, C, hC_pos, hC_tendsto⟩

end LemmaBEbounded

end Papers.arxiv_2201_05690
