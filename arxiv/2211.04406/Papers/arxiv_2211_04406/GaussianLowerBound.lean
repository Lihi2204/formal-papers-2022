module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.ChiSquaredTail
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2211_04406.RandomCoding
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Lower Bounds via Gaussian Codes

This module formalizes Section 11 (`\label{sec:lb-gaussian}`) of `arXiv:2211.04406` under
standard Lean axioms, establishing the chi-squared distribution and tail-asymptotic
prerequisites, the centering matrix `A = I_L - L⁻¹ J_L` and exact `chiSquaredMeasure ((L - 1) * n)`
law of the normalized average squared radius of `L` i.i.d. isotropic Gaussian vectors, the Gaussian
code capacity lower bound `\label{thm:lb-gaussian}`, and the limiting / boundary checks in the
Section 11 remark.

## Main declarations

- `Papers.«arxiv-2211.04406».chiSquared_eq_law_sum_sq_gaussian`: sum of squares of `k` i.i.d.
  standard Gaussian random variables has law `chiSquaredMeasure k` (`\label{def:chi-sqaure}`).
- `Papers.«arxiv-2211.04406».mgf_chiSquared`: moment-generating function of `chiSquaredMeasure k`
  for `t < 1 / 2` (`\label{fact:mgf-chi-sq}`).
- `Papers.«arxiv-2211.04406».tendsto_log_chiSquared_upper_tail`,
  `tendsto_log_chiSquared_lower_tail`, `tendsto_log_chiSquared_lower_tail_Iic`: exact Cramér
  upper and lower tail exponents of `chiSquaredMeasure k` (`\label{fact:asymp-chi-sq}`).
- `Papers.«arxiv-2211.04406».centeringMatrix`, `coordCol`,
  `mul_avgRadSq_eq_sum_centeringMatrix`: centering projection matrix `A = I_L - L⁻¹ J_L` and
  columnwise quadratic-form representation of `L * avgRadSq x`.
- `Papers.«arxiv-2211.04406».hasLaw_centeringMatrix_quadForm_stdGaussian`,
  `hasLaw_avgRadSq_multivariateGaussian`: exact `chiSquaredMeasure (L - 1)` and
  `chiSquaredMeasure ((L - 1) * n)` distributions of Gaussian quadratic forms and average squared
  radii.
- `Papers.«arxiv-2211.04406».gaussianLowerBound`, `lb_gaussian`: lower bound on
  `boundedAvgRadCapacity P N L` via expurgated Gaussian codes (`\label{thm:lb-gaussian}`,
  `\label{eqn:bound-gaussian}`).
- `Papers.«arxiv-2211.04406».gaussianLowerBound_at_plotkin`,
  `tendsto_gaussianLowerBound_atTop`, `gaussianLowerBound_two`: Plotkin-point, large-`L`, and
  `L = 2` remark checks.

## Source correspondence

Corresponds to Section 11 (`\label{sec:lb-gaussian}`: `\label{thm:lb-gaussian}`,
`\label{eqn:bound-gaussian}`, Section 11 remark, `\label{def:chi-sqaure}`,
`\label{fact:mgf-chi-sq}`, `\label{fact:asymp-chi-sq}`, `\label{eqn:def-g}`,
`\label{eqn:to-use-quadratic-form}`) of `arXiv:2211.04406`.

## Formalization Notes

The `+ 1` typographical error in the summary display Eq. (3) (`\label{eqn:compare-lb-gaussian}`)
of Section 3.1 does not appear in Section 11, where `\label{eqn:bound-gaussian}` carries the
correct `- 1`.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

private lemma isHermitian_idempotent_eigenvalues_zero_or_one {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.IsHermitian) (hidem : A * A = A) (i : Fin L) :
    hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 := by
  let v : EuclideanSpace ℝ (Fin L) := hA.eigenvectorBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    rw [show hA.eigenvectorBasis i = 0 from h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have heig : A.toEuclideanLin v = hA.eigenvalues i • v := by simp [v]
  have hsq : (A * A).toEuclideanLin v = (hA.eigenvalues i ^ 2) • v := by
    have hcomp : (A * A).toEuclideanLin v = A.toEuclideanLin (A.toEuclideanLin v) := by
      change Matrix.toLpLin 2 2 (A * A) v = Matrix.toLpLin 2 2 A (Matrix.toLpLin 2 2 A v)
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, heig, map_smul, heig, smul_smul, sq]
  rw [hidem, heig] at hsq
  have hsub : (hA.eigenvalues i ^ 2 - hA.eigenvalues i) • v = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hscalar : hA.eigenvalues i ^ 2 - hA.eigenvalues i = 0 :=
    (smul_eq_zero.1 hsub).resolve_right hv_ne
  rcases mul_eq_zero.1 (show hA.eigenvalues i * (hA.eigenvalues i - 1) = 0 by linarith) with
    h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

private lemma measurePreserving_transpose_pi_real (L n : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (fun (x : Fin L → Fin n → ℝ) (j : Fin n) (i : Fin L) ↦ x i j)
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin L ↦ μ) := by
  let eSwap : ((_ : Fin L) × Fin n) ≃ ((_ : Fin n) × Fin L) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h1 := (TauCeti.measurePreserving_piCurry (fun (_ : Fin L) (_ : Fin n) ↦ μ)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ ℝ) eSwap)
      (Measure.pi fun _ : (_ : Fin L) × Fin n ↦ μ)
      (Measure.pi fun _ : (_ : Fin n) × Fin L ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ μ) eSwap
  have h3 := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin L) ↦ μ)
  have hcomp := h3.comp (h2.comp h1)
  have hfn :
      ⇑(MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin L) ↦ ℝ)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ ℝ) eSwap) ∘
        ⇑(MeasurableEquiv.piCurry (fun (_ : Fin L) (_ : Fin n) ↦ ℝ)).symm =
      fun (x : Fin L → Fin n → ℝ) (j : Fin n) (i : Fin L) ↦ x i j := by
    funext x j i
    change ((Equiv.piCongrLeft (fun _ : (_ : Fin n) × Fin L ↦ ℝ) eSwap)
      (Sigma.uncurry x)) ⟨j, i⟩ = x i j
    have heq : (⟨j, i⟩ : (_ : Fin n) × Fin L) = eSwap ⟨i, j⟩ := rfl
    rw [heq, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [hfn] at hcomp
  exact hcomp

private lemma measurePreserving_toLp_pi_gaussianReal (n : ℕ) {P' : ℝ} (hP' : 0 < P') :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨P', hP'.le⟩)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1)) := by
  let v : NNReal := ⟨P', hP'.le⟩
  have hscal : gaussianReal (0 : ℝ) v = (gaussianReal 0 1).map (Real.sqrt P' * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.coe_injective (Real.sq_sqrt hP'.le).symm
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun y i ↦ Real.sqrt P' * y i) := by
    have : ∀ _ : Fin n, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (Real.sqrt P' * ·)) :=
      fun _ ↦ by rw [← hscal]; infer_instance
    simp only [hscal]
    exact (Measure.pi_map_pi fun _ ↦ (measurable_const_mul (Real.sqrt P')).aemeasurable).symm
  have hmult :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ Real.sqrt P' • z) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (Real.sqrt P')
    simpa [multivariateGaussian_zero_one, Real.sq_sqrt hP'.le] using h.symm
  refine ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, ?_⟩
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop), hmult, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

public section

/-! ### Chi-Squared Distribution, MGF, and Tail Asymptotics -/

/-- Definition of the chi-squared law `\label{def:chi-sqaure}`: the sum of squares of `k` i.i.d.
standard Gaussian random variables has law `chiSquaredMeasure k`. -/
theorem chiSquared_eq_law_sum_sq_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {g : Fin k → Ω → ℝ} (hindep : iIndepFun g μ)
    (hlaw : ∀ i : Fin k, HasLaw (g i) (gaussianReal 0 1) μ) :
    HasLaw (fun ω ↦ ∑ i : Fin k, g i ω ^ 2) (chiSquaredMeasure k) μ := by
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw

/-- Moment-generating function of the chi-squared distribution (`\label{fact:mgf-chi-sq}`):
for `t < 1 / 2`, `mgf id (chiSquaredMeasure k) t = (√(1 - 2 * t)) ^ (-k)`. -/
theorem mgf_chiSquared (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf id (chiSquaredMeasure k) t = (Real.sqrt (1 - 2 * t)) ^ (-(k : ℝ)) := by
  have ht' : t < 2⁻¹ := by simpa [one_div] using ht
  have h1t : 0 < 1 - 2 * t := by linarith
  rw [TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg k) ht',
    Real.sqrt_eq_rpow, ← Real.rpow_mul h1t.le]
  congr 1
  ring

/-- Upper-tail Cramér asymptotics of `chiSquaredMeasure k` (`\label{fact:asymp-chi-sq}`):
for `δ > 0`, `(1 / k) * log P(χ²(k) > (1 + δ) k) → (1 / 2) * (-δ + log (1 + δ))`. -/
theorem tendsto_log_chiSquared_upper_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ((chiSquaredMeasure k).real (Ioi ((1 + δ) * (k : ℝ)))))
      atTop (nhds ((1 / 2) * (-δ + Real.log (1 + δ)))) := by
  have h := ProbabilityTheory.tendsto_log_chiSquaredMeasure_Ioi hδ
  rw [show (-δ + Real.log (1 + δ)) / 2 = (1 / 2) * (-δ + Real.log (1 + δ)) by ring] at h
  simpa only [one_div] using h

/-- Lower-tail Cramér asymptotics of `chiSquaredMeasure k` on the open ray
(`\label{fact:asymp-chi-sq}`): for `0 < δ < 1`,
`(1 / k) * log P(χ²(k) < (1 - δ) k) → (1 / 2) * (δ + log (1 - δ))`. -/
theorem tendsto_log_chiSquared_lower_tail {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ((chiSquaredMeasure k).real (Iio ((1 - δ) * (k : ℝ)))))
      atTop (nhds ((1 / 2) * (δ + Real.log (1 - δ)))) := by
  have h := ProbabilityTheory.tendsto_log_chiSquaredMeasure_Iio hδ0 hδ1
  rw [show (δ + Real.log (1 - δ)) / 2 = (1 / 2) * (δ + Real.log (1 - δ)) by ring] at h
  simpa only [one_div] using h

/-- Lower-tail Cramér asymptotics of `chiSquaredMeasure k` on the closed ray
(`\label{fact:asymp-chi-sq}`): for `0 < δ < 1`,
`(1 / k) * log P(χ²(k) ≤ (1 - δ) k) → (1 / 2) * (δ + log (1 - δ))`. -/
theorem tendsto_log_chiSquared_lower_tail_Iic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto
      (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ((chiSquaredMeasure k).real (Iic ((1 - δ) * (k : ℝ)))))
      atTop (nhds ((1 / 2) * (δ + Real.log (1 - δ)))) := by
  have h := ProbabilityTheory.tendsto_log_chiSquaredMeasure_Iic hδ0 hδ1
  rw [show (δ + Real.log (1 - δ)) / 2 = (1 / 2) * (δ + Real.log (1 - δ)) by ring] at h
  simpa only [one_div] using h

/-! ### Centering Matrix `A = I_L - L⁻¹ J_L` and Quadratic-Form Identity -/

/-- The `L × L` centering projection matrix `A = I_L - L⁻¹ J_L`. -/
noncomputable def centeringMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  1 - ((L : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

theorem centeringMatrix_def (L : ℕ) :
    centeringMatrix L = 1 - ((L : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rfl

/-- Entrywise formula for `centeringMatrix L`. -/
theorem centeringMatrix_apply (L : ℕ) (i j : Fin L) :
    centeringMatrix L i j = (if i = j then (1 : ℝ) else 0) - (L : ℝ)⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- `centeringMatrix L` is symmetric (`IsHermitian`). -/
theorem centeringMatrix_isHermitian (L : ℕ) : (centeringMatrix L).IsHermitian := by
  ext i j
  simp [centeringMatrix_apply, eq_comm]

/-- `centeringMatrix L` is idempotent (`A * A = A`) for `1 ≤ L`. -/
theorem centeringMatrix_mul_self {L : ℕ} (hL : 1 ≤ L) :
    centeringMatrix L * centeringMatrix L = centeringMatrix L := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let J : Matrix (Fin L) (Fin L) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJ2 : J * J = (L : ℝ) • J := by
    ext i j; simp [J, Matrix.mul_apply]
  rw [centeringMatrix_def]
  simp only [mul_sub, sub_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hJ2, smul_smul, show (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * (L : ℝ) = (L : ℝ)⁻¹ by field_simp [hL0]]
  abel

/-- The trace of `centeringMatrix L` equals `L - 1` for `1 ≤ L`. -/
theorem trace_centeringMatrix {L : ℕ} (hL : 1 ≤ L) :
    Matrix.trace (centeringMatrix L) = (L : ℝ) - 1 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Matrix.trace, Matrix.diag_apply, centeringMatrix_apply, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL0]

/-- Quadratic-form formula for `centeringMatrix L` (`\label{eqn:def-g}`):
`⟪t, A t⟫ = ∑ t_i² - L⁻¹ (∑ t_i)²`. -/
theorem centeringMatrix_quadForm (L : ℕ) (t : EuclideanSpace ℝ (Fin L)) :
    ⟪t, (centeringMatrix L).toEuclideanLin t⟫ =
      (∑ i : Fin L, t i ^ 2) - (L : ℝ)⁻¹ * (∑ i : Fin L, t i) ^ 2 := by
  have hAt : ∀ i : Fin L, (centeringMatrix L).toEuclideanLin t i =
      t i - (L : ℝ)⁻¹ * ∑ j : Fin L, t j := by
    intro i
    change ((centeringMatrix L).mulVec t.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hterm : ∀ i : Fin L, (centeringMatrix L).toEuclideanLin t i * t i =
      t i ^ 2 - (L : ℝ)⁻¹ * (∑ j : Fin L, t j) * t i := fun i ↦ by
    rw [hAt i]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sq]
  ring

/-- The quadratic form of `centeringMatrix L` is always nonnegative. -/
theorem centeringMatrix_quadForm_nonneg (L : ℕ) (t : EuclideanSpace ℝ (Fin L)) :
    0 ≤ ⟪t, (centeringMatrix L).toEuclideanLin t⟫ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · simp [centeringMatrix_quadForm]
  · have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
    rw [centeringMatrix_quadForm, sub_nonneg, inv_mul_le_iff₀ hL]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun i ↦ t i) (fun _ ↦ (1 : ℝ))
    simpa [mul_comm (L : ℝ)] using hcs

/-- Column vector `(x 0 j, ..., x (L - 1) j) ∈ ℝ^L` extracted from the `j`-th coordinates of an
`L`-tuple `x : Fin L → EuclideanSpace ℝ (Fin n)`. -/
def coordCol {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun i : Fin L ↦ x i j)

theorem coordCol_def {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    coordCol x j = WithLp.toLp 2 (fun i : Fin L ↦ x i j) := by rfl

/-- Evaluation of `coordCol x j` at index `i` is `x i j`. -/
@[simp]
theorem coordCol_apply {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin L) :
    coordCol x j i = x i j := by rfl

/-- The column-extraction map `x ↦ (fun j ↦ coordCol x j)` is continuous. -/
theorem continuous_coordCol (n L : ℕ) :
    Continuous (fun (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦ coordCol x j) :=
  continuous_pi fun j ↦ (PiLp.continuous_toLp 2 (fun _ : Fin L ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj j).continuous.comp (continuous_apply i))

/-- The column-extraction map `x ↦ (fun j ↦ coordCol x j)` is Borel measurable. -/
theorem measurable_coordCol (n L : ℕ) :
    Measurable (fun (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦ coordCol x j) :=
  (continuous_coordCol n L).measurable

/-- Sum of squared norms is preserved between rows `x i` and columns `coordCol x j`. -/
theorem sum_norm_sq_coordCol_eq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ‖coordCol x j‖ ^ 2 = ∑ i : Fin L, ‖x i‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, coordCol_apply]; exact Finset.sum_comm

/-- Quadratic-form identity for `avgRadSq` (`\label{eqn:to-use-quadratic-form}`,
`\label{eqn:def-g}`): `L * avgRadSq x = ∑ j, ⟪coordCol x j, A (coordCol x j)⟫`. -/
theorem mul_avgRadSq_eq_sum_centeringMatrix {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    (L : ℝ) * avgRadSq x =
      ∑ j : Fin n, ⟪coordCol x j, (centeringMatrix L).toEuclideanLin (coordCol x j)⟫ := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq hL x, mul_sub, mul_inv_cancel_left₀ hL0]
  have hnorm_rows : ∑ i : Fin L, ‖x i‖ ^ 2 = ∑ j : Fin n, ∑ i : Fin L, x i j ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_comm
  have hcent_coord : ∀ j : Fin n, centroid x j = (L : ℝ)⁻¹ * ∑ i : Fin L, x i j := fun j ↦ by
    rw [centroid_def]; simp [PiLp.smul_apply, Finset.sum_apply]
  have hnorm_cent :
      (L : ℝ) * ‖centroid x‖ ^ 2 = ∑ j : Fin n, (L : ℝ)⁻¹ * (∑ i : Fin L, x i j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcent_coord j, mul_pow]; field_simp [hL0]
  rw [hnorm_rows, hnorm_cent, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (centeringMatrix_quadForm L (coordCol x j)).symm

/-! ### Exact Chi-Squared Laws for Isotropic Gaussian Norms and Average Squared Radii -/

/-- The isotropic multivariate Gaussian `N(0, P' I_n)` (`P' > 0`) is the pushforward of
`stdGaussian (EuclideanSpace ℝ (Fin n))` under scaling by `√P'`. -/
theorem multivariateGaussian_smul_one_eq_map_stdGaussian (n : ℕ) {P' : ℝ} (hP' : 0 < P') :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ Real.sqrt P' • z) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (Real.sqrt P')
  simpa [multivariateGaussian_zero_one, Real.sq_sqrt hP'.le] using h.symm

/-- For `X ~ N(0, P' I_n)` (`P' > 0`), the normalized squared norm `(P')⁻¹ * ‖X‖²` has law
`chiSquaredMeasure n`. -/
theorem hasLaw_inv_mul_norm_sq_multivariateGaussian (n : ℕ) {P' : ℝ} (hP' : 0 < P') :
    HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ P'⁻¹ * ‖x‖ ^ 2)
      (chiSquaredMeasure (n : ℝ))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [multivariateGaussian_smul_one_eq_map_stdGaussian n hP',
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ P'⁻¹ * ‖x‖ ^ 2) ∘ (fun z ↦ Real.sqrt P' • z) =
        fun z ↦ ‖z‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg P'), mul_pow, Real.sq_sqrt hP'.le,
      inv_mul_cancel_left₀ hP'.ne']
  rw [hcomp, TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]

/-- Column extraction `x ↦ (fun j ↦ coordCol x j)` maps `N(0, P' I_n)^{⊗ L}` to
`N(0, P' I_L)^{⊗ n}` (`P' > 0`). -/
theorem measurePreserving_coordCol_multivariateGaussian (n L : ℕ) {P' : ℝ} (hP' : 0 < P') :
    MeasurePreserving (fun (x : Fin L → EuclideanSpace ℝ (Fin n)) (j : Fin n) ↦ coordCol x j)
      (Measure.pi fun _ : Fin L ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1))
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (P' • 1)) := by
  let v : NNReal := ⟨P', hP'.le⟩
  have hof : MeasurePreserving
      (fun (x : Fin L → EuclideanSpace ℝ (Fin n)) (i : Fin L) ↦ WithLp.ofLp (x i))
      (Measure.pi fun _ : Fin L ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1))
      (Measure.pi fun _ : Fin L ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) :=
    measurePreserving_pi _ _ fun _ ↦
      (measurePreserving_toLp_pi_gaussianReal n hP').symm (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have hto : MeasurePreserving
      (fun (y : Fin n → Fin L → ℝ) (j : Fin n) ↦ WithLp.toLp 2 (y j))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin L ↦ gaussianReal 0 v)
      (Measure.pi fun _ : Fin n ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (P' • 1)) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_toLp_pi_gaussianReal L hP'
  exact hto.comp ((measurePreserving_transpose_pi_real L n (gaussianReal 0 v)).comp hof)

/-- For `Z ~ stdGaussian (EuclideanSpace ℝ (Fin L))` (`1 ≤ L`), the centering quadratic form
`⟪Z, A Z⟫` has exact law `chiSquaredMeasure (L - 1)`. -/
theorem hasLaw_centeringMatrix_quadForm_stdGaussian {L : ℕ} (hL : 1 ≤ L) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin L) ↦ ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
      (chiSquaredMeasure ((L - 1 : ℕ) : ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin L))) := by
  classical
  have hA := centeringMatrix_isHermitian L
  have hidem := centeringMatrix_mul_self hL
  let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ hA.eigenvalues i = 1)
  have hcard : S.card = L - 1 := by
    have hsum_eigs : ∑ i : Fin L, hA.eigenvalues i = (S.card : ℝ) := by
      have hite : ∀ i : Fin L, hA.eigenvalues i = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
        rcases isHermitian_idempotent_eigenvalues_zero_or_one hA hidem i with h | h <;>
          simp [S, h]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have htr := hA.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    rw [trace_centeringMatrix hL, hsum_eigs] at htr
    exact Nat.cast_injective (show ((S.card : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hL, Nat.cast_one]; exact htr.symm)
  refine ⟨by fun_prop, ?_⟩
  rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun z : EuclideanSpace ℝ (Fin L) ↦ ⟪z, (centeringMatrix L).toEuclideanLin z⟫) ∘
        (fun c : Fin L → ℝ ↦ ∑ i : Fin L, c i • hA.eigenvectorBasis i) =
      fun c : Fin L → ℝ ↦ ∑ i : S, c i.1 ^ 2 := by
    funext c
    simp only [Function.comp_apply, hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
      RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]
    have hite : ∀ i : Fin L, hA.eigenvalues i * c i ^ 2 = if i ∈ S then c i ^ 2 else 0 :=
      fun i ↦ by
        rcases isHermitian_idempotent_eigenvalues_zero_or_one hA hidem i with h | h <;>
          simp [S, h]
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.sum_coe_sort S fun i ↦ c i ^ 2).symm
  rw [hcomp]
  have hindep : iIndepFun (fun (i : S) (c : Fin L → ℝ) ↦ c i.1)
      (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) :=
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
      Subtype.val_injective
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep fun i : S ↦
    ⟨(measurable_pi_apply i.1).aemeasurable,
      (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) i.1).map_eq⟩
  simpa only [Fintype.card_coe, hcard] using hlaw.map_eq

/-- Exact chi-squared law of the normalized average squared radius for `L` i.i.d. isotropic
Gaussian vectors `X_1, ..., X_L ~ N(0, P' I_n)` (`1 ≤ L`, `0 < P'`):
`(L / P') * avgRadSq X ~ chiSquaredMeasure ((L - 1) * n)`. -/
theorem hasLaw_avgRadSq_multivariateGaussian {n L : ℕ} (hL : 1 ≤ L) {P' : ℝ} (hP' : 0 < P') :
    HasLaw
      (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ ((L : ℝ) / P') * avgRadSq x)
      (chiSquaredMeasure (((L - 1) * n : ℕ) : ℝ))
      (Measure.pi fun _ : Fin L ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1)) := by
  have hsingle :
      HasLaw (fun z : EuclideanSpace ℝ (Fin L) ↦
          P'⁻¹ * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
        (chiSquaredMeasure ((L - 1 : ℕ) : ℝ))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (P' • 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [multivariateGaussian_smul_one_eq_map_stdGaussian L hP',
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp :
        (fun z : EuclideanSpace ℝ (Fin L) ↦ P'⁻¹ * ⟪z, (centeringMatrix L).toEuclideanLin z⟫) ∘
          (fun z ↦ Real.sqrt P' • z) =
        fun z ↦ ⟪z, (centeringMatrix L).toEuclideanLin z⟫ := by
      funext z
      simp only [Function.comp_apply, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      rw [← mul_assoc (Real.sqrt P'), Real.mul_self_sqrt hP'.le, inv_mul_cancel_left₀ hP'.ne']
    rw [hcomp]
    exact (hasLaw_centeringMatrix_quadForm_stdGaussian hL).map_eq
  let ν : Measure (Fin n → EuclideanSpace ℝ (Fin L)) :=
    Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (P' • 1)
  have hindep :
      iIndepFun (fun (j : Fin n) (y : Fin n → EuclideanSpace ℝ (Fin L)) ↦
          P'⁻¹ * ⟪y j, (centeringMatrix L).toEuclideanLin (y j)⟫) ν :=
    (iIndepFun_pi
      (μ := fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin L)) (P' • 1))
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp
      (fun _ (z : EuclideanSpace ℝ (Fin L)) ↦ P'⁻¹ * ⟪z, (centeringMatrix L).toEuclideanLin z⟫)
      (fun _ ↦ by fun_prop)
  have hlaw_col (j : Fin n) :
      HasLaw (fun y : Fin n → EuclideanSpace ℝ (Fin L) ↦
          P'⁻¹ * ⟪y j, (centeringMatrix L).toEuclideanLin (y j)⟫)
        (chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) ν :=
    hsingle.comp ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep hlaw_col
  rw [show (∑ _ : Fin n, ((L - 1 : ℕ) : ℝ)) = (((L - 1) * n : ℕ) : ℝ) by
    simp [Nat.cast_mul, mul_comm]] at hsum_law
  have hmp := measurePreserving_coordCol_multivariateGaussian n L hP'
  have hpull := hsum_law.comp ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  simp only [Function.comp_def] at hpull
  have hfun :
      (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, P'⁻¹ * ⟪coordCol x j, (centeringMatrix L).toEuclideanLin (coordCol x j)⟫) =
      fun x ↦ ((L : ℝ) / P') * avgRadSq x := by
    funext x
    rw [← Finset.mul_sum, ← mul_avgRadSq_eq_sum_centeringMatrix hL x]; ring
  rwa [hfun] at hpull

/-! ### Gaussian Code Lower Bound (`\label{thm:lb-gaussian}`) and Remark Checks -/

end

private lemma eventually_gaussian_power_violation_le {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((P / (1 + ε)) • 1)).real
        (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ ≤ 1 / 4 := by
  set P' : ℝ := P / (1 + ε)
  have h1pε_pos : 0 < 1 + ε := by linarith
  have hP'_pos : 0 < P' := div_pos hP h1pε_pos
  have hrate_pos : 0 < (1 / 2) * (ε - Real.log (1 + ε)) := by
    linarith [Real.log_lt_sub_one_of_pos h1pε_pos (by linarith)]
  have hev1 := (tendsto_log_chiSquared_upper_tail hε).eventually
    (gt_mem_nhds (by linarith :
      (1 / 2) * (-ε + Real.log (1 + ε)) < -((1 / 4) * (ε - Real.log (1 + ε)))))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) * ((1 / 4) * (ε - Real.log (1 + ε))))) ≤ 1 / 4 := by
    have h0 : Tendsto (fun n : ℕ ↦
        Real.exp (-((n : ℝ) * ((1 / 4) * (ε - Real.log (1 + ε)))))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)))
    exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with n hn1 hn2 hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hprob_eq :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1)).real
        (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ =
      (chiSquaredMeasure n).real (Ioi ((1 + ε) * (n : ℝ))) := by
    have hlaw := hasLaw_inv_mul_norm_sq_multivariateGaussian n hP'_pos
    have hpre :
        (fun x : EuclideanSpace ℝ (Fin n) ↦ P'⁻¹ * ‖x‖ ^ 2) ⁻¹' Ioi ((1 + ε) * (n : ℝ)) =
          (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      have hP_eq : P' * ((1 + ε) * (n : ℝ)) = (n : ℝ) * P := by
        dsimp only [P']; field_simp [h1pε_pos.ne']
      rw [inv_mul_eq_div, lt_div_iff₀' hP'_pos, hP_eq]
      constructor
      · intro h; by_contra hle; push Not at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg x) hle 2
        rw [Real.sq_sqrt (by positivity)] at hsq; linarith
      · intro h
        have hsq := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre]
  rw [hprob_eq]
  set p := (chiSquaredMeasure n).real (Ioi ((1 + ε) * (n : ℝ)))
  have hp_nn : 0 ≤ p := measureReal_nonneg
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]; norm_num
  · have hlog_le : Real.log p ≤ -((n : ℝ) * ((1 / 4) * (ε - Real.log (1 + ε)))) := by
      have hmul := mul_le_mul_of_nonneg_left hn1.le hn_pos.le
      rw [show (n : ℝ) * ((1 / (n : ℝ)) * Real.log p) = Real.log p by
        field_simp [hn_pos.ne']] at hmul
      linarith
    exact (Real.exp_log hp_pos).symm.trans_le ((Real.exp_le_exp.2 hlog_le).trans hn2)

private lemma eventually_gaussian_avgRadSq_tail_le {P N ε : ℝ} {L : ℕ}
    (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N) (hε : 0 < ε)
    (hδ_pos : 0 < 1 - (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin L ↦
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((P / (1 + ε)) • 1)).real
        {x | avgRadSq x ≤ (n : ℝ) * N} ≤
      Real.exp (-(n : ℝ) * (-(((L : ℝ) - 1) / 2) *
        ((1 - (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P)) +
          Real.log ((L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P))) - η)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  set P' : ℝ := P / (1 + ε)
  have hP'_pos : 0 < P' := div_pos hP h1pε_pos
  set δ : ℝ := 1 - (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P)
  have h1mδ : 1 - δ = (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P) := by dsimp only [δ]; ring
  have hδ_lt_one : δ < 1 := by
    linarith [div_pos (mul_pos (mul_pos hL_pos hN) h1pε_pos) (mul_pos hLm1_pos hP)]
  set E : ℝ := -(((L : ℝ) - 1) / 2) * (δ + Real.log (1 - δ))
  have hmul_atTop : Tendsto (fun n : ℕ ↦ (L - 1) * n) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left _ h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by omega)⟩
  have htend := ((tendsto_log_chiSquared_lower_tail_Iic hδ_pos hδ_lt_one).comp
    hmul_atTop).const_mul ((L : ℝ) - 1)
  rw [show ((L : ℝ) - 1) * ((1 / 2) * (δ + Real.log (1 - δ))) = -E by dsimp only [E]; ring] at htend
  filter_upwards [htend.eventually (gt_mem_nhds (by linarith : -E < -(E - η))),
    eventually_ge_atTop 1] with n hn hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
  have hprob_eq :
      (Measure.pi fun _ : Fin L ↦
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (P' • 1)).real
        {x | avgRadSq x ≤ (n : ℝ) * N} =
      (chiSquaredMeasure (((L - 1) * n : ℕ) : ℝ)).real
        (Iic ((1 - δ) * (((L - 1) * n : ℕ) : ℝ))) := by
    have hlaw := hasLaw_avgRadSq_multivariateGaussian (n := n) (by omega : 1 ≤ L) hP'_pos
    have hpre :
        (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ ((L : ℝ) / P') * avgRadSq x) ⁻¹'
          Iic ((1 - δ) * (((L - 1) * n : ℕ) : ℝ)) =
        {x | avgRadSq x ≤ (n : ℝ) * N} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      have hscale : (1 - δ) * (((L - 1) * n : ℕ) : ℝ) = ((L : ℝ) / P') * ((n : ℝ) * N) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, h1mδ]
        dsimp only [P']; field_simp [hP.ne', hLm1_pos.ne', h1pε_pos.ne']
      rw [hscale, mul_le_mul_iff_right₀ (div_pos hL_pos hP'_pos)]
    rw [Measure.real, Measure.real, ← hlaw.map_eq,
      Measure.map_apply ((measurable_avgRadSq n L).const_mul ((L : ℝ) / P')) measurableSet_Iic,
      hpre]
  rw [← h1mδ, hprob_eq]
  set q := (chiSquaredMeasure (((L - 1) * n : ℕ) : ℝ)).real
    (Iic ((1 - δ) * (((L - 1) * n : ℕ) : ℝ)))
  have hq_nn : 0 ≤ q := measureReal_nonneg
  rcases hq_nn.eq_or_lt with hq0 | hq_pos
  · rw [← hq0]; exact (Real.exp_pos _).le
  · simp only [Function.comp_apply] at hn
    rw [show ((L : ℝ) - 1) * ((1 / (((L - 1) * n : ℕ) : ℝ)) * Real.log q) =
        (n : ℝ)⁻¹ * Real.log q by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      field_simp [hLm1_pos.ne', hn_pos.ne']] at hn
    have hlog_le : Real.log q ≤ -(n : ℝ) * (E - η) := by
      have hmul := mul_le_mul_of_nonneg_left hn.le hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul; linarith
    exact (Real.exp_log hq_pos).symm.trans_le (Real.exp_le_exp.2 hlog_le)

public section

/-- The Gaussian-code average-radius capacity lower bound (`\label{eqn:bound-gaussian}`):
`(1 / 2) * (log (((L - 1) * P) / (L * N)) + (L * N) / ((L - 1) * P) - 1)`. -/
noncomputable def gaussianLowerBound (P N : ℝ) (L : ℕ) : ℝ :=
  (1 / 2) * (Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) +
    (L : ℝ) * N / (((L : ℝ) - 1) * P) - 1)

theorem gaussianLowerBound_def (P N : ℝ) (L : ℕ) :
    gaussianLowerBound P N L =
      (1 / 2) * (Real.log (((L : ℝ) - 1) * P / ((L : ℝ) * N)) +
        (L : ℝ) * N / (((L : ℝ) - 1) * P) - 1) := by
  rfl

/-- At the Plotkin point `N = ((L - 1) / L) * P`, `gaussianLowerBound P N L = 0`
(Section 11 remark). -/
theorem gaussianLowerBound_at_plotkin {P : ℝ} (hP : 0 < P) {L : ℕ} (hL : 2 ≤ L) :
    gaussianLowerBound P (((L : ℝ) - 1) / (L : ℝ) * P) L = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h1 : ((L : ℝ) - 1) * P / ((L : ℝ) * (((L : ℝ) - 1) / (L : ℝ) * P)) = 1 := by
    field_simp [hP.ne', hL_pos.ne', hLm1_pos.ne']
  have h2 : (L : ℝ) * (((L : ℝ) - 1) / (L : ℝ) * P) / (((L : ℝ) - 1) * P) = 1 := by
    field_simp [hP.ne', hL_pos.ne', hLm1_pos.ne']
  rw [gaussianLowerBound_def, h1, h2, Real.log_one]
  ring

/-- Lower bound on `(P, N, L - 1)`-average-radius list-decoding capacity via expurgated Gaussian
codes (`\label{thm:lb-gaussian}`, `\label{eqn:bound-gaussian}`): for `2 ≤ L`, `0 < P`, `0 < N`,
and `N / P ≤ (L - 1) / L`, `gaussianLowerBound P N L ≤ boundedAvgRadCapacity P N L`. -/
theorem lb_gaussian {P N : ℝ} {L : ℕ} (hL : 2 ≤ L) (hP : 0 < P) (hN : 0 < N)
    (hNP : N / P ≤ ((L : ℝ) - 1) / (L : ℝ)) :
    ((gaussianLowerBound P N L : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  rcases hNP.eq_or_lt with hEq | hlt
  · have hN_eq : N = ((L : ℝ) - 1) / (L : ℝ) * P := by
      have := (div_eq_iff hP.ne').1 hEq; linarith
    rw [hN_eq, gaussianLowerBound_at_plotkin hP hL, EReal.coe_zero]
    exact zero_le_boundedAvgRadCapacity hL
  set α : ℝ := (L : ℝ) * N / (((L : ℝ) - 1) * P)
  have hα_pos : 0 < α := div_pos (mul_pos hL_pos hN) (mul_pos hLm1_pos hP)
  have hα_lt : α < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(div_lt_div_iff₀ hP hL_pos).1 hlt]
  let f : ℝ → ℝ := fun ε ↦ (1 / 2) * (-Real.log (α * (1 + ε)) + α * (1 + ε) - 1)
  have hf_le : ∀ ε, 0 < ε → ε < (1 - α) / α →
      ((f ε : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
    intro ε hε hε_lt
    have hδ_pos : 0 < 1 - (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P) := by
      have h1 : ε * α < 1 - α := (lt_div_iff₀ hα_pos).1 hε_lt
      have hEq : (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P) = α * (1 + ε) := by
        dsimp only [α]; ring
      rw [hEq]; linarith
    have hcap := rand_cod_expurg_boundedAvgRadCapacity_of_tail hN.le hL
      (fun n ↦ multivariateGaussian 0 ((P / (1 + ε)) • 1))
      (eventually_gaussian_power_violation_le hP hε)
      (fun η hη ↦ eventually_gaussian_avgRadSq_tail_le hL hP hN hε hδ_pos η hη)
    have hEq : (-(((L : ℝ) - 1) / 2) *
        ((1 - (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P)) +
          Real.log ((L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P)))) / ((L : ℝ) - 1) = f ε := by
      have harg : (L : ℝ) * N * (1 + ε) / (((L : ℝ) - 1) * P) = α * (1 + ε) := by
        dsimp only [α]; ring
      rw [harg]
      dsimp only [f]
      field_simp [hLm1_pos.ne']
      ring
    rwa [hEq] at hcap
  have hf_tendsto : Tendsto f (𝓝[>] (0 : ℝ)) (nhds (gaussianLowerBound P N L)) := by
    have harg_cont : ContinuousAt (fun ε : ℝ ↦ α * (1 + ε)) 0 :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_id)
    have hlog_cont : ContinuousAt (fun ε : ℝ ↦ Real.log (α * (1 + ε))) 0 :=
      harg_cont.log (by positivity)
    have hcont : ContinuousAt f 0 :=
      continuousAt_const.mul ((hlog_cont.neg.add harg_cont).sub continuousAt_const)
    have hf0 : f 0 = gaussianLowerBound P N L := by
      rw [gaussianLowerBound_def]
      dsimp only [f, α]
      rw [add_zero, mul_one, ← Real.log_inv, inv_div]
    rw [← hf0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((f ε : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (div_pos (sub_pos.2 hα_lt) hα_pos))
      fun ε hε ↦ hf_le ε hε.1 hε.2
  exact le_of_tendsto ((EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hf_tendsto)
    hev_le

/-- Large-`L` limit of the Gaussian lower bound (Section 11 remark): for `0 < P` and `0 < N`,
`gaussianLowerBound P N L → (1 / 2) * (log (P / N) + N / P - 1)` as `L → ∞`. -/
theorem tendsto_gaussianLowerBound_atTop {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    Tendsto (fun L : ℕ ↦ gaussianLowerBound P N L) atTop
      (nhds ((1 / 2) * (Real.log (P / N) + N / P - 1))) := by
  have hfrac : Tendsto (fun L : ℕ ↦ ((L : ℝ) - 1) / (L : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 : ℝ) - (L : ℝ)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hL0]
  have harg1 : Tendsto (fun L : ℕ ↦ (((L : ℝ) - 1) / (L : ℝ)) * (P / N)) atTop
      (nhds (P / N)) := by simpa using hfrac.mul_const (P / N)
  have hlog : Tendsto (fun L : ℕ ↦ Real.log ((((L : ℝ) - 1) / (L : ℝ)) * (P / N))) atTop
      (nhds (Real.log (P / N))) :=
    (Real.continuousAt_log (div_pos hP hN).ne').tendsto.comp harg1
  have harg2 : Tendsto (fun L : ℕ ↦ ((((L : ℝ) - 1) / (L : ℝ)))⁻¹ * (N / P)) atTop
      (nhds (N / P)) := by simpa using (hfrac.inv₀ one_ne_zero).mul_const (N / P)
  have hcomb := ((hlog.add harg2).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (1 / 2 : ℝ)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hLm1 : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  rw [gaussianLowerBound_def]
  congr 1; congr 1
  · congr 1
    · congr 1; field_simp [hL0, hN.ne']
    · field_simp [hL0, hLm1, hP.ne']

/-- Explicit formula for the Gaussian lower bound at `L = 2` (Section 11 remark):
`gaussianLowerBound P N 2 = (1 / 2) * (log (P / (2 * N)) + 2 * N / P - 1)`. -/
theorem gaussianLowerBound_two (P N : ℝ) :
    gaussianLowerBound P N 2 = (1 / 2) * (Real.log (P / (2 * N)) + 2 * N / P - 1) := by
  rw [gaussianLowerBound_def]
  norm_num

end

end Papers.arxiv_2211_04406
