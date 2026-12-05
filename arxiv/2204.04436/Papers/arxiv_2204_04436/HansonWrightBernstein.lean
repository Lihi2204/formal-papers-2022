module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_04436.ConcentrationTools

import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Moments.Basic

/-!
# Complex Hanson–Wright Inequality under Bernstein Moment Growth

Formalizes Theorem 2.2 and Corollary 2.3 from
Section 2 of Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples
in Domain Adaptation* (`arXiv:2204.04436v1`).

## Main declarations

* `l2_opNorm_le_frobeniusNorm`: `‖A‖ ≤ frobeniusNorm A`.
* `hasTwoSidedSubGammaMGF_hanson_wright_bernstein`: sub-gamma MGF bound for centered `Re(ξᴴ A ξ)`.
* `hanson_wright_bernstein_moment` & `hanson_wright_bernstein_moment_hermitian`: Theorem 2.2.
* `hanson_wright_norm_sq_complex`: Corollary 2.3.

## Formalization Notes

* In `arXiv:2204.04436v1` Theorem 2.2, the linear-in-`t` term prints
  `256 B^2 ‖A D_σ‖_{2→2} t` with an extraneous `D_σ` factor and omits `σ_i ≤ 2 B`. Here we prove
  the corrected bound with `256 B^2 ‖A‖_{2→2} t` and `∀ i, σ i ≤ 2 * B`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2204_04436

/-! ### Matrix Norm and Quadratic-Form Helpers -/

private lemma sum_norm_sq_col_le_opNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (j : Fin n) :
    ∑ i : Fin m, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  let ej : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hs : ∑ x : Fin n, ‖(Pi.single j (1 : ℂ) : Fin n → ℂ) x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_eq_of_ne]
    simpa [ej] using congrArg Real.sqrt hs
  have hcol : ∑ i : Fin m, ‖A i j‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (A *ᵥ ej.ofLp) i = A i j := by
      simp only [ej, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_eq_of_ne]
    simp [hmul]
  rw [hcol]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa [hej] using A.l2_opNorm_mulVec ej)

private lemma norm_entry_le_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ ‖A‖ :=
  le_of_sq_le_sq ((Finset.single_le_sum (f := fun r ↦ ‖A r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans (sum_norm_sq_col_le_opNorm_sq A j)) (norm_nonneg A)

/-- The spectral operator norm `‖A‖` is bounded above by the Frobenius norm `frobeniusNorm A`. -/
theorem l2_opNorm_le_frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
    rw [show x = 0 from Subsingleton.elim x 0, map_zero, norm_zero]
    exact mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg _)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  have hH := hpsd.isHermitian
  obtain ⟨i₀, hi₀⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [l2_opNorm_eq_sqrt_maxEigenvalue A, ← Real.sqrt_sq (frobeniusNorm_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  calc hH.maxEigenvalue = hH.eigenvalues i₀ := hi₀.symm
    _ ≤ ∑ i : Fin n, hH.eigenvalues i :=
        Finset.single_le_sum (fun i _ ↦ hpsd.eigenvalues_nonneg i) (Finset.mem_univ i₀)
    _ = (Aᴴ * A).trace.re := by
        simpa [RCLike.ofReal_re] using (congrArg Complex.re hH.trace_eq_sum_eigenvalues).symm
    _ = frobeniusNorm A ^ 2 := by
        rw [sq_frobeniusNorm, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma re_star_mul_mul_self_eq {a z : ℂ} :
    Complex.re (star z * a * z) = a.re * ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_star_dotProduct_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Complex.re (star z ⬝ᵥ (A *ᵥ z)) =
      ∑ i : Fin n, ∑ j : Fin n, Complex.re (star (z i) * A i j * z j) := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]

private lemma sq_frobeniusNorm_mul_diagonal_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {σ : Fin n → ℝ} (hσ : ∀ j, 0 ≤ σ j) :
    frobeniusNorm (A * Matrix.diagonal (fun j ↦ (σ j : ℂ))) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 * σ j ^ 2 := by
  rw [sq_frobeniusNorm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hσ j)]

/-! ### Expectation and Diagonal Sub-Gamma Bound -/

private lemma integrable_and_integral_re_quadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    (hsq : ∀ i, Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Integrable (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω))) μ ∧
      ∫ ω, Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) ∂μ =
        ∑ i : Fin n, (A i i).re * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ := by
  have hint1 (i : Fin n) : Integrable (ξ i) μ :=
    ((memLp_two_iff_integrable_sq_norm (hmeas i).aestronglyMeasurable).mpr (hsq i)).integrable
      one_le_two
  have hind {i j : Fin n} (hij : i ≠ j) :
      IndepFun (fun ω ↦ star (ξ i ω)) (fun ω ↦ A i j * ξ j ω) μ :=
    (hindep.indepFun hij).comp continuous_star.measurable
      (continuous_const.mul continuous_id).measurable
  have hind_int {i j : Fin n} (hij : i ≠ j) :
      Integrable (fun ω ↦ star (ξ i ω) * (A i j * ξ j ω)) μ :=
    (hind hij).integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hint1 i))
      ((hint1 j).const_mul (A i j))
  have hterm_int (i j : Fin n) :
      Integrable (fun ω ↦ Complex.re (star (ξ i ω) * A i j * ξ j ω)) μ := by
    by_cases hij : i = j
    · subst hij; simp_rw [re_star_mul_mul_self_eq]; exact (hsq i).const_mul _
    · simpa [mul_assoc] using Complex.reCLM.integrable_comp (hind_int hij)
  have hfull_int :
      Integrable (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω))) μ := by
    simp_rw [re_star_dotProduct_mulVec]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  refine ⟨hfull_int, ?_⟩
  simp_rw [re_star_dotProduct_mulVec]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j, Finset.sum_eq_single i]
  · simp_rw [re_star_mul_mul_self_eq]; rw [integral_const_mul]
  · intro j _ hij
    have hzero : ∫ ω, star (ξ i ω) * (A i j * ξ j ω) ∂μ = 0 := by
      rw [(hind hij.symm).integral_fun_mul_eq_mul_integral
          (continuous_star.measurable.comp_aemeasurable (hmeas i)).aestronglyMeasurable
          ((hmeas j).const_mul _).aestronglyMeasurable,
        integral_const_mul, hmean j, mul_zero, mul_zero]
    simpa [mul_assoc] using
      (Complex.reCLM.integral_comp_comm (hind_int hij.symm)).trans (by rw [hzero, map_zero])
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasTwoSidedSubGammaMGF_diag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) {B : ℝ} (hB : 0 < B) {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ ∑ i : Fin n, (A i i).re * (‖ξ i ω‖ ^ 2 - ∫ ω', ‖ξ i ω'‖ ^ 2 ∂μ))
      (Real.toNNReal (2 * B ^ 2 * ∑ i : Fin n, ‖A i i‖ ^ 2 * σ i ^ 2))
      (Real.toNNReal (B ^ 2 * ‖A‖)) μ := by
  have hind_d := hindep.comp (fun i z ↦ (A i i).re * (‖z‖ ^ 2 - ∫ ω', ‖ξ i ω'‖ ^ 2 ∂μ))
    fun i ↦ measurable_const.mul ((continuous_norm.measurable.pow_const 2).sub measurable_const)
  refine (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_d (s := Finset.univ) fun i _ ↦
    (hasTwoSidedSubGammaMGF_norm_sq_sub_integral (hmeas i) hB (hσ i) (hint i) (hmom i)).const_mul
      (A i i).re).mono ?_ (Finset.sup_le fun i _ ↦ ?_)
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, Real.coe_toNNReal B hB.le,
      Real.coe_toNNReal (2 * B ^ 2 * ∑ i : Fin n, ‖A i i‖ ^ 2 * σ i ^ 2) (by positivity)]
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.coe_toNNReal (σ i) (hσ i)]
    have hre := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (A i i)) 2
    exact (mul_le_mul_of_nonneg_right hre (by positivity)).trans_eq (by ring)
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal B hB.le, Real.coe_toNNReal (B ^ 2 * ‖A‖) (by positivity)]
    have hre := (Complex.abs_re_le_norm (A i i)).trans (norm_entry_le_l2_opNorm A i i)
    exact (mul_le_mul_of_nonneg_right hre (sq_nonneg B)).trans_eq (mul_comm _ _)

/-! ### Complex Bourgain Selector Decoupling and Off-Diagonal Sub-Gamma Bound -/

private lemma ofReal_integral_exp_hb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le_hb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) μ)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) μ ∧ ∫ ω, Real.exp (f ω) ∂μ ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp_hb hint ▸ hle)⟩

private lemma lintegral_finsetSum_meas {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s')),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma four_mul_sum_selector_finset_eq_card {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    4 * (∑ Λ : Finset (Fin n), if i ∈ Λ ∧ j ∈ Λᶜ then (1 : ℝ) else 0) =
      (Fintype.card (Finset (Fin n)) : ℝ) := by
  let flip (k : Fin n) : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨(symmDiff · {k}), (symmDiff · {k}), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hfl (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q] (k : Fin n)
      (h : ∀ Λ, p (flip k Λ) ↔ q Λ) :
      (∑ Λ : Finset (Fin n), if p Λ then (1 : ℝ) else 0) =
        ∑ Λ : Finset (Fin n), if q Λ then 1 else 0 := by
    rw [← Equiv.sum_comp (flip k)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [h]
  have hff := hfl (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) i
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij.symm]
  have htt := hfl (fun Λ ↦ i ∈ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∈ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]
  have hft := (hfl (fun Λ ↦ i ∉ Λ ∧ j ∈ Λ) (fun Λ ↦ i ∉ Λ ∧ j ∉ Λ) j
    fun _ ↦ by simp [flip, Finset.mem_symmDiff, hij]).trans hff
  simp only [Finset.mem_compl]
  calc 4 * (∑ Λ : Finset (Fin n), if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0)
      = ∑ Λ : Finset (Fin n), ((if i ∈ Λ ∧ j ∉ Λ then (1 : ℝ) else 0) +
          (if i ∉ Λ ∧ j ∉ Λ then 1 else 0) + (if i ∈ Λ ∧ j ∈ Λ then 1 else 0) +
          (if i ∉ Λ ∧ j ∈ Λ then 1 else 0)) := by
        simp_rw [Finset.sum_add_distrib]; rw [hff, htt, hft]; ring
    _ = (Fintype.card (Finset (Fin n)) : ℝ) := by
        rw [show (Fintype.card (Finset (Fin n)) : ℝ) = ∑ _Λ : Finset (Fin n), (1 : ℝ) by simp]
        exact Finset.sum_congr rfl fun Λ _ ↦ by
          by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> simp [hi, hj]

private lemma exp_offDiag_le_avg_selector {Ω : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Fin n → Ω → ℂ) (s : ℝ) (ω : Ω) :
    Real.exp (s * ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
        Complex.re (star (ξ i ω) * A i j * ξ j ω)) ≤
      (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ * ∑ Λ : Finset (Fin n),
        Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i ω) * A i j * ξ j ω)) := by
  have hc : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hite (Λ : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
      ∑ i : Fin n, ∑ j : Fin n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
        ∑ i ∈ Λ, ∑ j ∈ Λᶜ, f i j := by
    have hinner (i : Fin n) :
        ∑ j : Fin n, (if i ∈ Λ ∧ j ∈ Λᶜ then f i j else 0) =
          if i ∈ Λ then ∑ j ∈ Λᶜ, f i j else 0 := by
      by_cases hi : i ∈ Λ
      · simp only [hi, true_and, ite_true, Finset.sum_ite_mem, Finset.univ_inter]
      · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  have havg : (∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
      Complex.re (star (ξ i ω) * A i j * ξ j ω)) =
      (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ * ∑ Λ : Finset (Fin n),
        4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i ω) * A i j * ξ j ω) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc.ne', Finset.mul_sum]
    have hswap : (∑ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
        Complex.re (star (ξ i ω) * A i j * ξ j ω)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ Λ : Finset (Fin n),
          4 * (if i ∈ Λ ∧ j ∈ Λᶜ then Complex.re (star (ξ i ω) * A i j * ξ j ω) else 0) := by
      have h1 : ∀ Λ : Finset (Fin n), 4 * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
          Complex.re (star (ξ i ω) * A i j * ξ j ω) =
          ∑ i : Fin n, ∑ j : Fin n,
            4 * (if i ∈ Λ ∧ j ∈ Λᶜ then Complex.re (star (ξ i ω) * A i j * ξ j ω) else 0) := by
        intro Λ
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← hite Λ (fun i j ↦ 4 * Complex.re (star (ξ i ω) * A i j * ξ j ω))]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ≠ i)]
    have hdiag : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≠ i), ∑ Λ : Finset (Fin n),
        4 * (if i ∈ Λ ∧ j ∈ Λᶜ then Complex.re (star (ξ i ω) * A i j * ξ j ω) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hj).2]; simp
    rw [hdiag, add_zero, show Finset.univ.filter (fun j ↦ j ≠ i) = ({i} : Finset (Fin n))ᶜ by
      ext j; simp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← four_mul_sum_selector_finset_eq_card (by simpa [eq_comm] using hj : i ≠ j),
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun Λ _ ↦ by by_cases h : i ∈ Λ ∧ j ∈ Λᶜ <;> simp [h]
  rw [havg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hj := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Finset (Fin n))))
    (w := fun _ ↦ (Fintype.card (Finset (Fin n)) : ℝ)⁻¹)
    (p := fun Λ ↦ 4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i ω) * A i j * ξ j ω))
    (fun _ _ ↦ by positivity) (by simp) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  exact (le_of_eq (congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring))).trans hj

private lemma lintegral_gaussian_quadForm_psd_hb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {s : ℝ} (hs : 0 ≤ s) (hB : 2 * s * ‖B‖ ^ 2 < 1) :
    ∫⁻ g : ι → ℝ, ENNReal.ofReal (Real.exp (s * ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (s * (∑ i : ι, ∑ j : ι, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2))) := by
  set γn : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set M := Bᵀ * B
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hM_herm := hM_psd.isHermitian
  have hM_eig_le (k : ι) : hM_herm.eigenvalues k ≤ ‖B‖ ^ 2 := by
    have h1 := norm_le_pi_norm hM_herm.eigenvalues k
    rwa [← hM_herm.l2_opNorm_eq_norm_eigenvalues, show ‖M‖ = ‖B‖ ^ 2 by
      simpa [M, sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose_mul_self B, Real.norm_eq_abs,
      abs_of_nonneg (hM_psd.eigenvalues_nonneg k)] at h1
  have hM_lt (k : ι) : 2 * s * hM_herm.eigenvalues k < 1 := by nlinarith [hM_eig_le k]
  have hstd : stdGaussian (EuclideanSpace ℝ ι) = γn.map (WithLp.toLp 2) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
    congr 1; funext g; ext i; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hquad_eq (g : ι → ℝ) : ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2 =
      inner ℝ (WithLp.toLp 2 g) (M.toEuclideanLin (WithLp.toLp 2 g)) := by
    simp only [M, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hint_std : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (s * inner ℝ x (M.toEuclideanLin x))) (γn.map (WithLp.toLp 2)) :=
    hstd ▸ (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
      hM_herm s).mpr hM_lt
  rw [← ofReal_integral_exp_hb (by simp_rw [hquad_eq]; exact (integrable_map_measure
    hint_std.aestronglyMeasurable hmeas_toLp.aemeasurable).mp hint_std)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htr : ∑ k : ι, hM_herm.eigenvalues k = ∑ i : ι, ∑ j : ι, B i j ^ 2 := by
    have h1 := hM_herm.trace_eq_sum_eigenvalues; simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1]; simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      sq]; exact Finset.sum_comm
  calc ∫ g : ι → ℝ, Real.exp (s * ∑ i : ι, (∑ j : ι, B i j * g j) ^ 2) ∂γn
      = ∏ k : ι, (1 - 2 * s * hM_herm.eigenvalues k) ^ (-1 / 2 : ℝ) := by
        simp_rw [hquad_eq]
        rw [← TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hM_herm hM_lt, mgf, hstd,
          integral_map hmeas_toLp.aemeasurable (by fun_prop)]
    _ = Real.exp (∑ k : ι, (1 / 2 : ℝ) * (-Real.log (1 - 2 * s * hM_herm.eigenvalues k))) := by
        rw [Real.exp_sum]; refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Real.rpow_def_of_pos (sub_pos.mpr (hM_lt k))]; congr 1; ring
    _ ≤ Real.exp (∑ k : ι, (1 / 2 : ℝ) * (2 * s * hM_herm.eigenvalues k /
          (1 - 2 * s * ‖B‖ ^ 2))) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
          have hu := hM_lt k; have h1 := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hu)
          have h2 : (1 - 2 * s * hM_herm.eigenvalues k)⁻¹ - 1 =
              2 * s * hM_herm.eigenvalues k / (1 - 2 * s * hM_herm.eigenvalues k) := by
            field_simp [sub_ne_zero.mpr hu.ne']; ring
          have h3 : -Real.log (1 - 2 * s * hM_herm.eigenvalues k) ≤
              2 * s * hM_herm.eigenvalues k / (1 - 2 * s * hM_herm.eigenvalues k) := by
            linarith only [h1, h2]
          exact h3.trans (div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (hM_psd.eigenvalues_nonneg k)) (by linarith)
            (by nlinarith [hM_eig_le k]))) (by positivity))
    _ = Real.exp (s * (∑ i : ι, ∑ j : ι, B i j ^ 2) / (1 - 2 * s * ‖B‖ ^ 2)) := by
        congr 1; rw [← htr, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def gComplex {n : ℕ} (g : Fin n ⊕ Fin n → ℝ) (i : Fin n) : ℂ :=
  ⟨g (Sum.inl i), g (Sum.inr i)⟩

private lemma measurable_gComplex {n : ℕ} (i : Fin n) :
    Measurable (fun g : Fin n ⊕ Fin n → ℝ ↦ gComplex g i) := by
  rw [show (fun g : Fin n ⊕ Fin n → ℝ ↦ gComplex g i) =
      fun g ↦ (g (Sum.inl i) : ℂ) + (g (Sum.inr i) : ℂ) * Complex.I from
    funext fun g ↦ Complex.ext (by simp [gComplex]) (by simp [gComplex])]
  exact ((Complex.continuous_ofReal.comp (continuous_apply (Sum.inl i))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (Sum.inr i))).mul
      continuous_const)).measurable

private lemma lintegral_complex_gaussian_linearize {n : ℕ} (Λ : Finset (Fin n)) (a : ℝ)
    (z : Fin n → ℂ) :
    ENNReal.ofReal (Real.exp (a ^ 2 / 2 * ∑ i ∈ Λ, ‖z i‖ ^ 2)) =
      ∫⁻ g : Fin n ⊕ Fin n → ℝ,
        ENNReal.ofReal (Real.exp (a * ∑ i ∈ Λ, Complex.re (star (gComplex g i) * z i)))
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1) := by
  let c : Fin n ⊕ Fin n → ℝ := Sum.elim
    (fun i ↦ if i ∈ Λ then a * (z i).re else 0) (fun i ↦ if i ∈ Λ then a * (z i).im else 0)
  set γ : Measure (Fin n ⊕ Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hsum_sq : (∑ k : Fin n ⊕ Fin n, c k ^ 2) / 2 = a ^ 2 / 2 * ∑ i ∈ Λ, ‖z i‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, apply_ite (· ^ 2), ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_add_distrib,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum_lin (g : Fin n ⊕ Fin n → ℝ) :
      ∑ k : Fin n ⊕ Fin n, c k * g k =
        a * ∑ i ∈ Λ, Complex.re (star (gComplex g i) * z i) := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gComplex, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]; ring
  have hind : iIndepFun (fun (j : Fin n ⊕ Fin n) (g : Fin n ⊕ Fin n → ℝ) ↦ g j) γ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcomp : iIndepFun (fun j g ↦ c j * g j) γ :=
    hind.comp (fun j u ↦ c j * u) fun _ ↦ by fun_prop
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hcomp (s := Finset.univ) fun j _ ↦
    (hasSubgaussianMGF_of_hasLaw_gaussianReal
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩).const_mul (c j)
  have hint_exp : Integrable (fun g ↦ Real.exp (∑ k, c k * g k)) γ := by
    simpa only [one_mul, Function.comp_apply] using hsum.integrable_exp_mul 1
  have hmgf : ∫ g, Real.exp (∑ j, c j * g j) ∂γ = Real.exp ((∑ j, c j ^ 2) / 2) := by
    rw [show ∫ g, Real.exp (∑ j, c j * g j) ∂γ = mgf (fun g ↦ ∑ j, c j * g j) γ 1 by simp [mgf],
      hcomp.mgf_sum_of_aemeasurable (fun j _ ↦ ((measurable_pi_apply j).const_mul _).aemeasurable),
      Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mgf_const_mul, ← mgf_id_map (measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval _ j).map_eq, mgf_id_gaussianReal]
    simp [mul_comm]
  rw [← hsum_sq, ← hmgf, ofReal_integral_exp_hb hint_exp]
  exact lintegral_congr fun g ↦ by rw [hsum_lin g]

private noncomputable def blockComplexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Λ : Finset (Fin n)) (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i ↦ if i ∈ Λ ∧ j ∈ Λᶜ then (c j : ℂ) * star (A i j) else 0

private noncomputable def realRepMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun k r ↦ match k, r with
    | Sum.inl j, Sum.inl i => (C j i).re | Sum.inl j, Sum.inr i => -(C j i).im
    | Sum.inr j, Sum.inl i => (C j i).im | Sum.inr j, Sum.inr i => (C j i).re

private lemma norm_toLp_gComplex_sq {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) :
    ∑ i : Fin n, ‖gComplex x i‖ ^ 2 = ∑ k : Fin n ⊕ Fin n, x k ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [gComplex, sq]

private lemma complexMatrixRealRep_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Λ : Finset (Fin n)) (c : Fin n → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc2 : ∀ j, c j ^ 2 ≤ 2) :
    let C := blockComplexMatrix A Λ c
    let R := realRepMatrix C
    (∀ g : Fin n ⊕ Fin n → ℝ, ∑ k, (∑ r, R k r * g r) ^ 2 =
        ∑ j ∈ Λᶜ, c j ^ 2 * ‖∑ i ∈ Λ, star (A i j) * gComplex g i‖ ^ 2) ∧
      ‖R‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 ∧
      ∑ k, ∑ r, R k r ^ 2 = 2 * ∑ j ∈ Λᶜ, c j ^ 2 * ∑ i ∈ Λ, ‖A i j‖ ^ 2 := by
  intro C R
  have hmulVec (g : Fin n ⊕ Fin n → ℝ) :
      (∀ j, (R *ᵥ g) (Sum.inl j) = ((C *ᵥ gComplex g) j).re) ∧
        (∀ j, (R *ᵥ g) (Sum.inr j) = ((C *ᵥ gComplex g) j).im) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, R, realRepMatrix, Matrix.of_apply, Fintype.sum_sum_type,
        Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, gComplex]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR_norm (g : Fin n ⊕ Fin n → ℝ) :
      ∑ k, (∑ r, R k r * g r) ^ 2 = ∑ j : Fin n, ‖(C *ᵥ gComplex g) j‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (R *ᵥ g) (Sum.inl j) ^ 2 + (R *ᵥ g) (Sum.inr j) ^ 2 = ‖(C *ᵥ gComplex g) j‖ ^ 2
    rw [(hmulVec g).1 j, (hmulVec g).2 j, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  refine ⟨fun g ↦ ?_, ?_, ?_⟩
  · rw [hR_norm g, ← Finset.sum_add_sum_compl Λᶜ (fun j ↦ ‖(C *ᵥ gComplex g) j‖ ^ 2)]
    have hz : ∑ j ∈ Λᶜᶜ, ‖(C *ᵥ gComplex g) j‖ ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp [Matrix.mulVec, dotProduct, C, blockComplexMatrix, (by simpa using hj : j ∈ Λ)]
    rw [hz, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Matrix.mulVec, dotProduct, C, blockComplexMatrix, Matrix.of_apply, hj, and_true,
      ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [show ∑ i ∈ Λ, (c j : ℂ) * star (A i j) * gComplex g i =
        (c j : ℂ) * ∑ i ∈ Λ, star (A i j) * gComplex g i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hc0 j)]
  · have hRC : ‖R‖ ≤ ‖C‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x ↦ ?_
      have hxG : ‖WithLp.toLp 2 (gComplex x.ofLp)‖ = ‖x‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, norm_toLp_gComplex_sq]
        simp [Real.norm_eq_abs, sq_abs]
      have hRx : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) R) x‖ = ‖WithLp.toLp 2 (C *ᵥ gComplex x.ofLp)‖ :=
        by rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
           simpa [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct] using hR_norm x.ofLp
      rw [hRx, ← hxG]; exact C.l2_opNorm_mulVec (WithLp.toLp 2 (gComplex x.ofLp))
    let D1 := Matrix.diagonal fun j : Fin n ↦ if j ∈ Λᶜ then (c j : ℂ) else 0
    let D2 := Matrix.diagonal fun i : Fin n ↦ if i ∈ Λ then (1 : ℂ) else 0
    have hC_eq : C = D1 * Aᴴ * D2 := by
      ext j i; simp only [C, blockComplexMatrix, D1, D2, Matrix.of_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λᶜ <;> simp [hi, hj]
    have hD1 : ‖D1‖ ≤ Real.sqrt 2 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg 2)]
      intro j; split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (hc0 j)]; exact Real.le_sqrt_of_sq_le (hc2 j)
      · simp [Real.sqrt_nonneg]
    have hD2 : ‖D2‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; split_ifs <;> norm_num
    have hR_le : ‖R‖ ≤ Real.sqrt 2 * ‖A‖ := hRC.trans (by
      rw [hC_eq]
      calc ‖D1 * Aᴴ * D2‖ ≤ ‖D1 * Aᴴ‖ * ‖D2‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖D1‖ * ‖Aᴴ‖) * ‖D2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (Real.sqrt 2 * ‖A‖) * 1 := by gcongr; rw [Matrix.l2_opNorm_conjTranspose]
        _ = Real.sqrt 2 * ‖A‖ := mul_one _)
    exact (sq_le_sq₀ (norm_nonneg R) (by positivity)).mpr hR_le |>.trans_eq
      (by rw [mul_pow, Real.sq_sqrt zero_le_two])
  · rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type]
    have hsum1 : (∑ j, (∑ i, R (Sum.inl j) (Sum.inl i) ^ 2 +
        ∑ i, R (Sum.inl j) (Sum.inr i) ^ 2)) +
        (∑ j, (∑ i, R (Sum.inr j) (Sum.inl i) ^ 2 + ∑ i, R (Sum.inr j) (Sum.inr i) ^ 2)) =
        2 * ∑ j, ∑ i, ‖C j i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [R, realRepMatrix, Matrix.of_apply]; rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsum1]; congr 1
    rw [← Finset.sum_add_sum_compl Λᶜ (fun j ↦ ∑ i : Fin n, ‖C j i‖ ^ 2)]
    have hz1 : ∑ j ∈ Λᶜᶜ, ∑ i : Fin n, ‖C j i‖ ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦
      Finset.sum_eq_zero fun i _ ↦ by
        simp [C, blockComplexMatrix, (by simpa using hj : j ∈ Λ)]
    rw [hz1, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_sum_compl Λ (fun i ↦ ‖C j i‖ ^ 2)]
    have hz2 : ∑ i ∈ Λᶜ, ‖C j i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [C, blockComplexMatrix, Finset.mem_compl.mp hi]
    rw [hz2, add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [C, blockComplexMatrix, hi, Finset.mem_compl.mp hj, mul_pow,
      Real.norm_of_nonneg (hc0 j)]

private lemma lintegral_exp_sum_re_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 < B) {σ : Fin n → ℝ}
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (S : Finset (Fin n)) (w : Fin n → ℂ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ S, Complex.re (star (w i) * ξ i ω))) ∂μ ≤
      ENNReal.ofReal (∏ i ∈ S, (1 + (σ i ^ 2 / (4 * B ^ 2)) *
        (Real.exp ((3 / 4 : ℝ) * B ^ 2 * ‖w i‖ ^ 2) - 1)) ^ 2) := by
  have hcoord (i : Fin n) := integrable_and_mgf_re_mul_le (hmeas i) (hmean i) hB (hint i)
    (hmom i) (w i)
  have hind_w : iIndepFun (fun i ω ↦ Complex.re (star (w i) * ξ i ω)) μ :=
    hindep.comp (fun i u ↦ Complex.re (star (w i) * u)) fun i ↦
      Complex.continuous_re.measurable.comp (measurable_const.mul measurable_id)
  have hmeas_w (i : Fin n) : AEMeasurable (fun ω ↦ Complex.re (star (w i) * ξ i ω)) μ :=
    Complex.continuous_re.measurable.comp_aemeasurable ((hmeas i).const_mul (star (w i)))
  have hint_sum : Integrable (fun ω ↦ Real.exp (∑ i ∈ S, Complex.re (star (w i) * ξ i ω))) μ := by
    simpa only [one_mul] using hind_w.integrable_exp_mul_sum_of_aemeasurable (t := 1)
      (fun i _ ↦ hmeas_w i) fun i _ ↦ by simpa only [one_mul] using (hcoord i).1
  rw [← ofReal_integral_exp_hb hint_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmgf_prod : ∫ ω, Real.exp (∑ i ∈ S, Complex.re (star (w i) * ξ i ω)) ∂μ =
      ∏ i ∈ S, ∫ ω, Real.exp (Complex.re (star (w i) * ξ i ω)) ∂μ := by
    simpa only [mgf, one_mul] using hind_w.mgf_sum_of_aemeasurable (t := 1) fun i _ ↦ hmeas_w i
  rw [hmgf_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    fun i _ ↦ (hcoord i).2

private lemma one_sub_add_mul_exp_sq_le {p γ bound : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hbd : γ / (1 - γ) ≤ bound) :
    ((1 - p) + p * Real.exp γ) ^ 2 ≤ Real.exp (2 * p * bound) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hexp_inv : Real.exp γ ≤ (1 - γ)⁻¹ := by
    conv_lhs => rw [← neg_neg γ, Real.exp_neg]
    exact inv_anti₀ h1γ (by linarith [Real.add_one_le_exp (-γ)])
  have hexp_sub : Real.exp γ - 1 ≤ bound := by
    have h1 : (1 - γ)⁻¹ - 1 = γ / (1 - γ) := by field_simp [h1γ.ne']; ring
    exact (show Real.exp γ - 1 ≤ γ / (1 - γ) by linarith).trans hbd
  have hbase : 1 - p + p * Real.exp γ ≤ Real.exp (p * (Real.exp γ - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp γ - 1))]
  have hnn : 0 ≤ 1 - p + p * Real.exp γ := by nlinarith [hp.1, hp.2, Real.one_le_exp hγ0]
  refine (pow_le_pow_left₀ hnn hbase 2).trans ?_
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
  simpa only [Nat.cast_ofNat, mul_assoc] using
    mul_le_mul_of_nonneg_left hexp_sub (mul_nonneg zero_le_two hp.1)

private lemma decoupled_complex_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 < B) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) (Λ : Finset (Fin n)) {s : ℝ}
    (hs : 15 * B ^ 2 * ‖A‖ * |s| < 1) :
    Integrable (fun p : Ω × Ω ↦
        Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i p.1) * A i j * ξ j p.2)))
        (μ.prod μ) ∧
      ∫ p : Ω × Ω,
          Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i p.1) * A i j * ξ j p.2))
          ∂(μ.prod μ) ≤
        Real.exp (36 * B ^ 2 * s ^ 2 *
          (∑ i ∈ Λ, ∑ j ∈ Λᶜ, ‖A i j‖ ^ 2 * σ j ^ 2) / (1 - 15 * B ^ 2 * ‖A‖ * |s|)) := by
  let u : ℝ := B ^ 2 * ‖A‖ * |s|
  have hu_nn : 0 ≤ u := by positivity
  have hu15 : 15 * u < 1 := by simpa [u, mul_assoc] using hs
  have h144 : 144 * u ^ 2 < 1 := by nlinarith
  have h216 : 216 * u ^ 2 < 1 := by nlinarith
  have hden216 : 1 - 15 * u ≤ 1 - 216 * u ^ 2 := by nlinarith
  have hden15 : 0 < 1 - 15 * u := by linarith
  let pwt (j : Fin n) : ℝ := σ j ^ 2 / (4 * B ^ 2)
  have hp_mem (j : Fin n) : pwt j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr
      (by linarith [sq_le_sq' (by linarith [hσ j, hσB j]) (hσB j)])⟩
  have hmeas_prod : AEMeasurable (fun p : Ω × Ω ↦ Real.exp
      (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i p.1) * A i j * ξ j p.2)))
      (μ.prod μ) := by
    refine ((Finset.aemeasurable_fun_sum Λ fun i _ ↦ Finset.aemeasurable_fun_sum Λᶜ fun j _ ↦ ?_)
      |>.const_mul _).exp
    exact Complex.continuous_re.measurable.comp_aemeasurable
      ((((continuous_star.measurable.comp_aemeasurable
        ((hmeas i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).const_mul
        (A i j)).mul ((hmeas j).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).congr (.of_forall fun p ↦ by dsimp; ring))
  refine integrable_and_integral_exp_of_lintegral_le_hb (Real.exp_nonneg _) hmeas_prod ?_
  rw [lintegral_prod_symm _ hmeas_prod.ennreal_ofReal]
  let γ2n : Measure (Fin n ⊕ Fin n → ℝ) := Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 1
  have hstep1 (ω₂ : Ω) :
      ∫⁻ ω₁, ENNReal.ofReal (Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
          Complex.re (star (ξ i ω₁) * A i j * ξ j ω₂))) ∂μ ≤
        ∫⁻ g, ENNReal.ofReal (Real.exp (Real.sqrt 48 * B * s *
          ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂))) ∂γ2n := by
    let z (i : Fin n) : ℂ := ∑ j ∈ Λᶜ, A i j * ξ j ω₂
    let w (i : Fin n) : ℂ := ((4 * s : ℝ) : ℂ) * z i
    have hexp_eq (ω₁ : Ω) :
        4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (ξ i ω₁) * A i j * ξ j ω₂) =
          ∑ i ∈ Λ, Complex.re (star (w i) * ξ i ω₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : 4 * s * ∑ j ∈ Λᶜ, Complex.re (star (ξ i ω₁) * A i j * ξ j ω₂) =
          Complex.re (star (ξ i ω₁) * w i) := by
        simp only [w, z, Finset.mul_sum, ← Complex.re_ofReal_mul, ← Complex.re_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, ← Complex.conj_re]; simp [mul_comm]
    simp_rw [hexp_eq]
    refine (lintegral_exp_sum_re_mul_le hindep hmeas hmean hB hint hmom Λ w).trans ?_
    have hprod_le : ∏ i ∈ Λ, (1 + pwt i *
        (Real.exp ((3 / 4 : ℝ) * B ^ 2 * ‖w i‖ ^ 2) - 1)) ^ 2 ≤
        Real.exp ((Real.sqrt 48 * B * s) ^ 2 / 2 * ∑ i ∈ Λ, ‖z i‖ ^ 2) := by
      have hw_sum : (3 / 2 : ℝ) * B ^ 2 * ∑ i ∈ Λ, ‖w i‖ ^ 2 =
          (Real.sqrt 48 * B * s) ^ 2 / 2 * ∑ i ∈ Λ, ‖z i‖ ^ 2 := by
        have hw_sq (i : Fin n) : ‖w i‖ ^ 2 = 16 * s ^ 2 * ‖z i‖ ^ 2 := by
          simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        simp_rw [hw_sq, ← Finset.mul_sum]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [← hw_sum, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
      set u_i : ℝ := (3 / 4 : ℝ) * B ^ 2 * ‖w i‖ ^ 2
      have hu_i0 : 0 ≤ u_i := by positivity
      have h1 : 1 + pwt i * (Real.exp u_i - 1) ≤ Real.exp u_i := by
        nlinarith [(hp_mem i).1, (hp_mem i).2, Real.one_le_exp hu_i0]
      refine (sq_le_sq' (by nlinarith [Real.exp_pos u_i, (hp_mem i).1, Real.one_le_exp hu_i0])
        h1).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; dsimp [u_i]; ring
    exact (ENNReal.ofReal_le_ofReal hprod_le).trans_eq
      (lintegral_complex_gaussian_linearize Λ (Real.sqrt 48 * B * s) z)
  have hswap : ∫⁻ ω₂, ∫⁻ g, ENNReal.ofReal (Real.exp (Real.sqrt 48 * B * s *
      ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂))) ∂γ2n ∂μ =
      ∫⁻ g, ∫⁻ ω₂, ENNReal.ofReal (Real.exp (Real.sqrt 48 * B * s *
        ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂))) ∂μ ∂γ2n := by
    refine lintegral_lintegral_swap
      ((Finset.aemeasurable_fun_sum Λ fun i _ ↦ ?_).const_mul _).exp.ennreal_ofReal
    exact Complex.continuous_re.measurable.comp_aemeasurable
      (((continuous_star.measurable.comp (measurable_gComplex i)).comp measurable_snd).aemeasurable
        |>.mul (Finset.aemeasurable_fun_sum Λᶜ fun j _ ↦
          ((hmeas j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).const_mul _))
  let αg (g : Fin n ⊕ Fin n → ℝ) (j : Fin n) : ℝ :=
    36 * B ^ 4 * s ^ 2 * ‖∑ i ∈ Λ, star (A i j) * gComplex g i‖ ^ 2
  have hstep2 (g : Fin n ⊕ Fin n → ℝ) :
      ∫⁻ ω₂, ENNReal.ofReal (Real.exp (Real.sqrt 48 * B * s *
        ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂))) ∂μ ≤
        ENNReal.ofReal (∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (αg g j)) ^ 2) := by
    let w' (j : Fin n) : ℂ :=
      ((Real.sqrt 48 * B * s : ℝ) : ℂ) * ∑ i ∈ Λ, star (A i j) * gComplex g i
    have hexp_eq (ω₂ : Ω) : Real.sqrt 48 * B * s *
        ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂) =
        ∑ j ∈ Λᶜ, Complex.re (star (w' j) * ξ j ω₂) := by
      have hs1 : ∑ i ∈ Λ, Complex.re (star (gComplex g i) * ∑ j ∈ Λᶜ, A i j * ξ j ω₂) =
          ∑ j ∈ Λᶜ, ∑ i ∈ Λ, Complex.re (star (gComplex g i) * A i j * ξ j ω₂) := by
        simp_rw [Finset.mul_sum, Complex.re_sum, mul_assoc]; exact Finset.sum_comm
      rw [hs1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w', ← Complex.re_sum, ← Complex.re_ofReal_mul, Finset.mul_sum, star_mul',
        star_sum, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal, Finset.sum_mul]
      exact congrArg Complex.re (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hexp_eq]
    refine (lintegral_exp_sum_re_mul_le hindep hmeas hmean hB hint hmom Λᶜ w').trans
      (ENNReal.ofReal_le_ofReal (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)))
    have hw'_sq : (3 / 4 : ℝ) * B ^ 2 * ‖w' j‖ ^ 2 = αg g j := by
      simp only [w', αg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 48)]; ring
    rw [hw'_sq]; dsimp only [pwt]; ring
  let Λc := {j : Fin n // j ∈ Λᶜ}
  let wt (p : ℝ) : Fin 3 → ℝ := ![ (1 - p) ^ 2, 2 * p * (1 - p), p ^ 2 ]
  have hwt_nn (j : Fin n) (k : Fin 3) : 0 ≤ wt (pwt j) k := by
    have hp := hp_mem j; fin_cases k <;> [exact sq_nonneg _;
      exact mul_nonneg (mul_nonneg zero_le_two hp.1) (sub_nonneg.mpr hp.2); exact sq_nonneg _]
  have hwt_sum (p α : ℝ) : ((1 - p) + p * Real.exp α) ^ 2 =
      ∑ k : Fin 3, wt p k * Real.exp (((k : ℕ) : ℝ) * α) := by
    rw [Fin.sum_univ_three]
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one,
      Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * α = α + α by ring, Real.exp_add]; ring
  let γ (j : Fin n) : ℝ := 72 * B ^ 4 * s ^ 2 * (∑ i ∈ Λ, ‖A i j‖ ^ 2) / (1 - 144 * u ^ 2)
  have hγ_nn (j : Fin n) : 0 ≤ γ j := div_nonneg (by positivity) (sub_pos.mpr h144).le
  have hγ_lt (j : Fin n) : γ j ≤ 72 * u ^ 2 / (1 - 144 * u ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr h144).le
    have hcol : ∑ i ∈ Λ, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Λ) fun _ _ _ ↦ sq_nonneg _).trans
        (sum_norm_sq_col_le_opNorm_sq A j)
    calc 72 * B ^ 4 * s ^ 2 * ∑ i ∈ Λ, ‖A i j‖ ^ 2 ≤ 72 * B ^ 4 * s ^ 2 * ‖A‖ ^ 2 := by gcongr
      _ = 72 * u ^ 2 := by simp [u, mul_pow, sq_abs]; ring
  have hγ_lt1 (j : Fin n) : γ j < 1 :=
    (hγ_lt j).trans_lt ((div_lt_one (sub_pos.mpr h144)).mpr (by linarith))
  have hprod_expand (α : Fin n → ℝ) :
      ∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (α j)) ^ 2 =
        ∑ l : Λc → Fin 3, (∏ j : Λc, wt (pwt j.1) (l j)) *
          Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * α j.1) := by
    rw [← Finset.prod_coe_sort Λᶜ]; simp_rw [hwt_sum]; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib, Real.exp_sum]
  have hterm_g (l : Λc → Fin 3) :
      ∫⁻ g, ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1)) ∂γ2n ≤
        ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * γ j.1)) := by
    let c : Fin n → ℝ := fun j ↦ if hj : j ∈ Λᶜ then Real.sqrt ((l ⟨j, hj⟩ : ℕ) : ℝ) else 0
    have hc0 (j : Fin n) : 0 ≤ c j := by dsimp [c]; split_ifs <;> positivity
    have hc2 (j : Fin n) : c j ^ 2 ≤ 2 := by
      dsimp [c]; split_ifs with hj
      · rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast Nat.le_of_lt_succ (l ⟨j, hj⟩).isLt
      · norm_num
    obtain ⟨hquad, hnorm_R, hfrob_R⟩ := complexMatrixRealRep_bounds A Λ c hc0 hc2
    set R := realRepMatrix (blockComplexMatrix A Λ c)
    have hquad_eq (g : Fin n ⊕ Fin n → ℝ) :
        ∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1 =
          36 * B ^ 4 * s ^ 2 * ∑ k, (∑ r, R k r * g r) ^ 2 := by
      rw [hquad g, Finset.mul_sum, ← Finset.sum_coe_sort Λᶜ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : c j.1 ^ 2 = ((l j : ℕ) : ℝ) := by
        simp only [c, j.2, ↓reduceDIte, Real.sq_sqrt (Nat.cast_nonneg _)]; rfl
      dsimp only [αg]; rw [hcj]; ring
    simp_rw [hquad_eq]
    have hR_lt : 2 * (36 * B ^ 4 * s ^ 2) * ‖R‖ ^ 2 < 1 := calc
      2 * (36 * B ^ 4 * s ^ 2) * ‖R‖ ^ 2 ≤ 2 * (36 * B ^ 4 * s ^ 2) * (2 * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_R (by positivity)
      _ = 144 * u ^ 2 := by simp [u, mul_pow, sq_abs]; ring
      _ < 1 := h144
    refine (lintegral_gaussian_quadForm_psd_hb R (by positivity) hR_lt).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    rw [hfrob_R, ← Finset.sum_coe_sort Λᶜ]
    have hden_pos : 0 < 1 - 144 * u ^ 2 := sub_pos.mpr h144
    have hden_le : 1 - 144 * u ^ 2 ≤ 1 - 2 * (36 * B ^ 4 * s ^ 2) * ‖R‖ ^ 2 := by
      have : 1 - 144 * u ^ 2 = 1 - 2 * (36 * B ^ 4 * s ^ 2) * (2 * ‖A‖ ^ 2) := by
        simp [u, mul_pow, sq_abs]; ring
      linarith [mul_le_mul_of_nonneg_left hnorm_R (by positivity : 0 ≤ 2 * (36 * B ^ 4 * s ^ 2))]
    have hnum : 36 * B ^ 4 * s ^ 2 * (2 * ∑ j : Λc, c j.1 ^ 2 * ∑ i ∈ Λ, ‖A i j.1‖ ^ 2) =
        (1 - 144 * u ^ 2) * ∑ j : Λc, ((l j : ℕ) : ℝ) * γ j.1 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : c j.1 ^ 2 = ((l j : ℕ) : ℝ) := by
        simp only [c, j.2, ↓reduceDIte, Real.sq_sqrt (Nat.cast_nonneg _)]; rfl
      dsimp only [γ]; rw [hcj]; field_simp [hden_pos.ne']; ring
    rw [hnum, div_le_iff₀ (sub_pos.mpr hR_lt),
      mul_comm _ (1 - 2 * (36 * B ^ 4 * s ^ 2) * ‖R‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hden_le
      (Finset.sum_nonneg fun (j : Λc) _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ_nn j.1))
  have hm_l (l : Λc → Fin 3) :
      Measurable (fun g ↦ ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_const.mul ((continuous_norm.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (measurable_gComplex i))).pow_const 2))))
  have hstep3 :
      ∫⁻ g, ENNReal.ofReal (∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (αg g j)) ^ 2) ∂γ2n ≤
        ENNReal.ofReal (∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (γ j)) ^ 2) := by
    calc ∫⁻ g, _ ∂γ2n = ∫⁻ g, ∑ l : Λc → Fin 3, ENNReal.ofReal (∏ j : Λc, wt (pwt j.1) (l j)) *
            ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1)) ∂γ2n :=
          lintegral_congr fun g ↦ by
            rw [hprod_expand, ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg
              (Finset.prod_nonneg fun (j : Λc) _ ↦ hwt_nn j.1 (l j)) (Real.exp_pos _).le)]
            exact Finset.sum_congr rfl fun l _ ↦
              ENNReal.ofReal_mul (Finset.prod_nonneg fun (j : Λc) _ ↦ hwt_nn j.1 (l j))
      _ = ∑ l : Λc → Fin 3, ENNReal.ofReal (∏ j : Λc, wt (pwt j.1) (l j)) *
            ∫⁻ g, ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1)) ∂γ2n := by
          rw [lintegral_finsetSum_meas γ2n Finset.univ
            (f := fun l g ↦ ENNReal.ofReal (∏ j : Λc, wt (pwt j.1) (l j)) *
              ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * αg g j.1)))
            fun l _ ↦ measurable_const.mul (hm_l l)]
          exact Finset.sum_congr rfl fun l _ ↦ lintegral_const_mul _ (hm_l l)
      _ ≤ ∑ l : Λc → Fin 3, ENNReal.ofReal (∏ j : Λc, wt (pwt j.1) (l j)) *
            ENNReal.ofReal (Real.exp (∑ j : Λc, ((l j : ℕ) : ℝ) * γ j.1)) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_right (hterm_g l) _
      _ = ENNReal.ofReal (∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (γ j)) ^ 2) := by
          rw [hprod_expand, ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg
            (Finset.prod_nonneg fun (j : Λc) _ ↦ hwt_nn j.1 (l j)) (Real.exp_pos _).le)]
          exact Finset.sum_congr rfl fun l _ ↦
            (ENNReal.ofReal_mul (Finset.prod_nonneg fun (j : Λc) _ ↦ hwt_nn j.1 (l j))).symm
  have hstep4 : ∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (γ j)) ^ 2 ≤
      Real.exp (36 * B ^ 2 * s ^ 2 * (∑ i ∈ Λ, ∑ j ∈ Λᶜ, ‖A i j‖ ^ 2 * σ j ^ 2) /
        (1 - 15 * B ^ 2 * ‖A‖ * |s|)) := by
    have hprod_le : ∏ j ∈ Λᶜ, ((1 - pwt j) + pwt j * Real.exp (γ j)) ^ 2 ≤
        Real.exp (∑ j ∈ Λᶜ, 36 * B ^ 2 * s ^ 2 * (∑ i ∈ Λ, ‖A i j‖ ^ 2 * σ j ^ 2) /
          (1 - 15 * u)) := by
      rw [Real.exp_sum]; refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_
      have hγ_den : (1 - 216 * u ^ 2) / (1 - 144 * u ^ 2) ≤ 1 - γ j := by
        have hsub := hγ_lt j
        have heq : (1 - 216 * u ^ 2) / (1 - 144 * u ^ 2) = 1 - 72 * u ^ 2 / (1 - 144 * u ^ 2) := by
          rw [show (1 - 216 * u ^ 2) = (1 - 144 * u ^ 2) - 72 * u ^ 2 by ring, sub_div,
            div_self (sub_pos.mpr h144).ne']
        linarith
      have hbd : γ j / (1 - γ j) ≤ 72 * B ^ 4 * s ^ 2 * (∑ i ∈ Λ, ‖A i j‖ ^ 2) / (1 - 15 * u) :=
        ((div_le_div_of_nonneg_left (hγ_nn j) (div_pos (sub_pos.mpr h216) (sub_pos.mpr h144))
          hγ_den).trans_eq (by
            dsimp only [γ]; field_simp [(sub_pos.mpr h144).ne', (sub_pos.mpr h216).ne'])).trans
          (div_le_div_of_nonneg_left (by positivity) hden15 hden216)
      refine (one_sub_add_mul_exp_sq_le (hp_mem j) (hγ_nn j) (hγ_lt1 j) hbd).trans_eq
        (congrArg Real.exp ?_)
      dsimp only [pwt]; rw [← Finset.sum_mul]; field_simp [hB.ne']; ring
    refine hprod_le.trans_eq (congrArg Real.exp ?_)
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]; simp [u, mul_assoc]
  exact (lintegral_mono hstep1).trans ((le_of_eq hswap).trans ((lintegral_mono hstep2).trans
    (hstep3.trans (ENNReal.ofReal_le_ofReal hstep4))))

private lemma selector_coupled_eq_decoupled_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 < B) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) (Λ : Finset (Fin n)) {s : ℝ}
    (hs : 15 * B ^ 2 * ‖A‖ * |s| < 1) :
    Integrable (fun ω ↦ Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
        Complex.re (star (ξ i ω) * A i j * ξ j ω))) μ ∧
      ∫ ω, Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
          Complex.re (star (ξ i ω) * A i j * ξ j ω)) ∂μ =
        ∫ p : Ω × Ω, Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
          Complex.re (star (ξ i p.1) * A i j * ξ j p.2)) ∂(μ.prod μ) := by
  let Λ' : Finset (Fin n) := Λᶜ
  have hm (S : Finset (Fin n)) : AEMeasurable (fun ω (i : S) ↦ ξ i.1 ω) μ :=
    AEMeasurable.of_eval fun i ↦ hmeas i.1
  let φ : (Λ → ℂ) × (Λ' → ℂ) → ℝ := fun uv ↦
    Real.exp (4 * s * ∑ i : Λ, ∑ j : Λ', Complex.re (star (uv.1 i) * A i.1 j.1 * uv.2 j))
  have hid : IdentDistrib (φ ∘ fun ω ↦ (fun i : Λ ↦ ξ i.1 ω, fun j : Λ' ↦ ξ j.1 ω))
      (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ ξ i.1 p.1, fun j : Λ' ↦ ξ j.1 p.2)) μ (μ.prod μ) :=
    IdentDistrib.comp ⟨(hm Λ).prodMk (hm Λ'),
      ((hm Λ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((hm Λ').comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd), by
      rw [(hindep.indepFun_finset₀ Λ Λ' disjoint_compl_right hmeas).map_prod_eq_prod_map_map
          (hm Λ) (hm Λ'), Measure.map_prod_map_of_aemeasurable _ _ (hm Λ) (hm Λ')]; rfl⟩
      (show Measurable φ by fun_prop)
  have hsum (u v : Fin n → ℂ) : φ (fun i : Λ ↦ u i.1, fun j : Λ' ↦ v j.1) =
      Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ, Complex.re (star (u i) * A i j * v j)) := by
    change Real.exp (4 * s * ∑ i : Λ, ∑ j : Λ', Complex.re (star (u i.1) * A i.1 j.1 * v j.1)) =
      _
    congr 2
    rw [Finset.sum_coe_sort Λ (fun i ↦ ∑ j : Λ', Complex.re (star (u i) * A i j.1 * v j.1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort Λ' (fun j ↦ Complex.re (star (u i) * A i j * v j))
  rw [show (φ ∘ fun ω ↦ (fun i : Λ ↦ ξ i.1 ω, fun j : Λ' ↦ ξ j.1 ω)) = _ from
      funext fun ω ↦ hsum (ξ · ω) (ξ · ω),
    show (φ ∘ fun p : Ω × Ω ↦ (fun i : Λ ↦ ξ i.1 p.1, fun j : Λ' ↦ ξ j.1 p.2)) = _ from
      funext fun p ↦ hsum (ξ · p.1) (ξ · p.2)] at hid
  exact ⟨hid.integrable_iff.mpr
    (decoupled_complex_mgf_le hindep hmeas hmean hB hσ hσB hint hmom A Λ hs).1, hid.integral_eq⟩

private lemma hasTwoSidedSubGammaMGF_offDiag {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 < B) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
        Complex.re (star (ξ i ω) * A i j * ξ j ω))
      (Real.toNNReal (72 * B ^ 2 *
        ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2))
      (Real.toNNReal (15 * B ^ 2 * ‖A‖)) μ := by
  let S_off (ω : Ω) : ℝ := ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
    Complex.re (star (ξ i ω) * A i j * ξ j ω)
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hc_eq : ((Real.toNNReal (15 * B ^ 2 * ‖A‖) : ℝ≥0) : ℝ) = 15 * B ^ 2 * ‖A‖ :=
    Real.coe_toNNReal _ (by positivity)
  have hint_off {s : ℝ} (hs : 15 * B ^ 2 * ‖A‖ * |s| < 1) :
      Integrable (fun ω ↦ Real.exp (s * S_off ω)) μ := by
    have hmeas_off : AEMeasurable (fun ω ↦ Real.exp (s * S_off ω)) μ :=
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
        Complex.continuous_re.measurable.comp_aemeasurable
          (((continuous_star.measurable.comp_aemeasurable (hmeas i)).const_mul (A i j)).mul
            (hmeas j) |>.congr (.of_forall fun ω ↦ by dsimp; ring))).const_mul s).exp
    refine Integrable.mono'
      ((integrable_finsetSum Finset.univ fun Λ _ ↦
        (selector_coupled_eq_decoupled_complex hindep hmeas hmean hB hσ hσB hint hmom A Λ hs).1)
        |>.const_mul (Fintype.card (Finset (Fin n)) : ℝ)⁻¹)
      hmeas_off.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact exp_offDiag_le_avg_selector A ξ s ω)
  refine ⟨fun s hcs ↦ hint_off (by rwa [hc_eq] at hcs), fun s hcs ↦ ?_⟩
  have hs : 15 * B ^ 2 * ‖A‖ * |s| < 1 := by rwa [hc_eq] at hcs
  have hc_pos : (0 : ℝ) < (Fintype.card (Finset (Fin n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hint_Λ (Λ : Finset (Fin n)) :=
    (selector_coupled_eq_decoupled_complex hindep hmeas hmean hB hσ hσB hint hmom A Λ hs).1
  let decInt (Λ : Finset (Fin n)) : ℝ := ∫ p : Ω × Ω, Real.exp (4 * s * ∑ i ∈ Λ, ∑ j ∈ Λᶜ,
    Complex.re (star (ξ i p.1) * A i j * ξ j p.2)) ∂(μ.prod μ)
  have havg_le : mgf S_off μ s ≤
      (Fintype.card (Finset (Fin n)) : ℝ)⁻¹ * ∑ Λ : Finset (Fin n), decInt Λ := by
    refine (integral_mono (hint_off hs)
      ((integrable_finsetSum Finset.univ fun Λ _ ↦ hint_Λ Λ).const_mul _)
      (exp_offDiag_le_avg_selector A ξ s)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun Λ _ ↦ hint_Λ Λ]
    congr 1; exact Finset.sum_congr rfl fun Λ _ ↦
      (selector_coupled_eq_decoupled_complex hindep hmeas hmean hB hσ hσB hint hmom A Λ hs).2
  obtain ⟨Λ₀, _, hΛ₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    decInt Finset.univ_nonempty
  have hdec := havg_le.trans ((mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun Λ _ ↦ hΛ₀ Λ (Finset.mem_univ Λ)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]))
  refine hdec.trans ((decoupled_complex_mgf_le hindep hmeas hmean hB hσ hσB hint hmom A Λ₀
    hs).2.trans (Real.exp_le_exp.mpr ?_))
  rw [hc_eq, Real.coe_toNNReal _ (by positivity)]
  have hden : 0 < 1 - 15 * B ^ 2 * ‖A‖ * |s| := sub_pos.mpr hs
  have hsub : ∑ i ∈ Λ₀, ∑ j ∈ Λ₀ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2 ≤
      ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2 :=
    (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      simp only [Finset.mem_compl, Finset.mem_singleton] at hj ⊢
      exact (ne_of_mem_of_not_mem hi hj).symm) fun _ _ _ ↦ by positivity).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Λ₀)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [show 72 * B ^ 2 * (∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2) *
        s ^ 2 / (2 * (1 - 15 * B ^ 2 * ‖A‖ * |s|)) =
      36 * B ^ 2 * s ^ 2 * (∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2) /
        (1 - 15 * B ^ 2 * ‖A‖ * |s|) by field_simp [hden.ne']; ring]
  gcongr

/-! ### Theorem 2.2 and Corollary 2.3 -/

private lemma hasTwoSidedSubGammaMGF_add_holder_4_43 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y Z : Ω → ℝ} {v₁ c₁ v₂ c₂ c : ℝ≥0}
    (hY : HasTwoSidedSubGammaMGF Y v₁ c₁ μ) (hZ : HasTwoSidedSubGammaMGF Z v₂ c₂ μ)
    (hc1 : 4 * c₁ ≤ c) (hc2 : (4 / 3 : ℝ≥0) * c₂ ≤ c) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Y ω + Z ω) (4 * v₁ + (4 / 3 : ℝ≥0) * v₂) c μ := by
  have hconj : Real.HolderConjugate (4 : ℝ) (4 / 3 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hscale {c₀ : ℝ≥0} {p : ℝ} (hp : 0 < p) (hle : p * (c₀ : ℝ) ≤ (c : ℝ)) {s : ℝ}
      (hs : (c : ℝ) * |s| < 1) :
      (c₀ : ℝ) * |p * s| < 1 ∧ 1 - (c : ℝ) * |s| ≤ 1 - (c₀ : ℝ) * |p * s| := by
    rw [abs_mul, abs_of_pos hp]; constructor <;> nlinarith [abs_nonneg s]
  have hmem (W : Ω → ℝ) (v c₀ : ℝ≥0) (hW : HasTwoSidedSubGammaMGF W v c₀ μ) {p : ℝ} (hp0 : 0 < p)
      {s : ℝ} (hps : (c₀ : ℝ) * |p * s| < 1) :
      MemLp (fun ω ↦ Real.exp (s * W ω)) (ENNReal.ofReal p) μ := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (hW.right.aemeasurable.const_mul s).exp.aestronglyMeasurable).mpr ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    have hrw : (fun ω ↦ ‖Real.exp (s * W ω)‖ₑ ^ p) = fun ω ↦ ‖Real.exp (p * s * W ω)‖ₑ := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2; ring
    rw [hrw]; exact (hW.integrable_exp_mul hps).2
  have hc1R : (4 : ℝ) * (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hc2R : (4 / 3 : ℝ) * (c₂ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal (4 / 3)) 1 := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
    exact ((hmem Y v₁ c₁ hY (by norm_num : (0 : ℝ) < 4)
        (hscale (by norm_num) hc1R hs).1).integrable_mul
      (hmem Z v₂ c₂ hZ (by norm_num : (0 : ℝ) < 4 / 3)
        (hscale (by norm_num) hc2R hs).1)).congr
        (.of_forall fun ω ↦ by dsimp; rw [← Real.exp_add, ← mul_add])
  · obtain ⟨h4t, hd1⟩ := hscale (p := 4) (by norm_num) hc1R hs
    obtain ⟨h43t, hd2⟩ := hscale (p := 4 / 3) (by norm_num) hc2R hs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (by simpa using hmem Y v₁ c₁ hY (by norm_num : (0 : ℝ) < 4) h4t)
      (by simpa using hmem Z v₂ c₂ hZ (by norm_num : (0 : ℝ) < 4 / 3) h43t)
    simp_rw [show ∀ (W : Ω → ℝ) (q : ℝ) (ω : Ω),
        Real.exp (q * W ω) ^ (4 : ℝ) = Real.exp (4 * q * W ω) from fun W q ω ↦ by
        rw [← Real.exp_mul]; ring_nf,
      show ∀ (W : Ω → ℝ) (q : ℝ) (ω : Ω),
        Real.exp (q * W ω) ^ (4 / 3 : ℝ) = Real.exp ((4 / 3 : ℝ) * q * W ω) from fun W q ω ↦ by
        rw [← Real.exp_mul]; ring_nf] at hcs
    have hmgf : mgf (fun ω ↦ Y ω + Z ω) μ s ≤
        mgf Y μ (4 * s) ^ (1 / 4 : ℝ) * mgf Z μ ((4 / 3 : ℝ) * s) ^ (3 / 4 : ℝ) := by
      simpa only [mgf, mul_add, Real.exp_add, show (1 / (4 : ℝ) : ℝ) = 1 / 4 by norm_num,
        show (1 / (4 / 3 : ℝ) : ℝ) = 3 / 4 by norm_num] using hcs
    refine hmgf.trans ((mul_le_mul (Real.rpow_le_rpow mgf_nonneg (hY.mgf_le h4t)
        (by norm_num : (0 : ℝ) ≤ 1 / 4))
      (Real.rpow_le_rpow mgf_nonneg (hZ.mgf_le h43t) (by norm_num : (0 : ℝ) ≤ 3 / 4))
      (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans ?_)
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hden : 0 < 1 - (c : ℝ) * |s| := sub_pos.mpr hs
    have hle1 : (v₁ : ℝ) * (4 * s) ^ 2 / (2 * (1 - (c₁ : ℝ) * |4 * s|)) * (1 / 4 : ℝ) ≤
        4 * (v₁ : ℝ) * s ^ 2 / (2 * (1 - (c : ℝ) * |s|)) := by
      rw [show (v₁ : ℝ) * (4 * s) ^ 2 / (2 * (1 - (c₁ : ℝ) * |4 * s|)) * (1 / 4 : ℝ) =
          4 * (v₁ : ℝ) * s ^ 2 / (2 * (1 - (c₁ : ℝ) * |4 * s|)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hle2 : (v₂ : ℝ) * ((4 / 3 : ℝ) * s) ^ 2 /
          (2 * (1 - (c₂ : ℝ) * |(4 / 3 : ℝ) * s|)) * (3 / 4 : ℝ) ≤
        (4 / 3 : ℝ) * (v₂ : ℝ) * s ^ 2 / (2 * (1 - (c : ℝ) * |s|)) := by
      rw [show (v₂ : ℝ) * ((4 / 3 : ℝ) * s) ^ 2 /
            (2 * (1 - (c₂ : ℝ) * |(4 / 3 : ℝ) * s|)) * (3 / 4 : ℝ) =
          (4 / 3 : ℝ) * (v₂ : ℝ) * s ^ 2 / (2 * (1 - (c₂ : ℝ) * |(4 / 3 : ℝ) * s|)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    refine (add_le_add hle1 hle2).trans_eq ?_; push_cast; ring

/-- **Complex Hanson–Wright two-sided sub-gamma MGF bound (Theorem 2.2 MGF form)**:
for mutually independent centered complex random variables `ξ` satisfying the Bernstein moment
bound `𝔼[‖ξᵢ‖^{2p}] ≤ p! B^{2p-2} σᵢ² / 2` with `σᵢ ≤ 2 B`, the centered real part of
`ξᴴ A ξ` satisfies `HasTwoSidedSubGammaMGF` with parameters
`(96 B² ‖A D_σ‖_F², 20 B² ‖A‖)`. -/
theorem hasTwoSidedSubGammaMGF_hanson_wright_bernstein {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ}
    (hindep : iIndepFun ξ μ) (hmeas : ∀ i, AEMeasurable (ξ i) μ)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0) {B : ℝ} (hB : 0 ≤ B) {σ : Fin n → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂μ)
      (Real.toNNReal (96 * B ^ 2 *
        frobeniusNorm (A * Matrix.diagonal (fun i ↦ (σ i : ℂ))) ^ 2))
      (Real.toNNReal (20 * B ^ 2 * ‖A‖)) μ := by
  let Dσ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  rcases hB.eq_or_lt with rfl | hB_pos
  · have hae : ∀ᵐ ω ∂μ, ∀ i : Fin n, ξ i ω = 0 := ae_all_iff.mpr fun i ↦ by
      have hσ0 : σ i = 0 := le_antisymm (by linarith [hσB i]) (hσ i)
      have h0 : ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ = 0 := le_antisymm
        (by simpa [hσ0] using hmom i 1 le_rfl) (integral_nonneg fun _ ↦ sq_nonneg _)
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (by simpa using hint i 1 le_rfl)).mp h0).mono fun _ hω ↦
          norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hquad0 : (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω))) =ᵐ[μ]
        fun _ ↦ 0 := hae.mono fun ω hω ↦ by simp [show (fun i ↦ ξ i ω) = 0 from funext hω]
    have hint0 : ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂μ = 0 := by
      rw [integral_congr_ae hquad0]; simp
    have hcongr : (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂μ) =ᵐ[μ]
        fun _ ↦ 0 := hquad0.mono fun ω hω ↦ by simp [hω, hint0]
    simpa [Dσ] using HasTwoSidedSubGammaMGF.fun_zero.congr hcongr.symm
  have hsplit : (fun ω ↦ Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
      ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂μ) =
      fun ω ↦ (∑ i : Fin n, (A i i).re * (‖ξ i ω‖ ^ 2 - ∫ ω', ‖ξ i ω'‖ ^ 2 ∂μ)) +
        (∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
          Complex.re (star (ξ i ω) * A i j * ξ j ω)) := by
    ext ω
    rw [(integrable_and_integral_re_quadForm hindep hmeas hmean
      (fun i ↦ by simpa using hint i 1 le_rfl) A).2, re_star_dotProduct_mulVec]
    have hrow (i : Fin n) : ∑ j : Fin n, Complex.re (star (ξ i ω) * A i j * ξ j ω) =
        (A i i).re * ‖ξ i ω‖ ^ 2 + ∑ j ∈ ({i} : Finset (Fin n))ᶜ,
          Complex.re (star (ξ i ω) * A i j * ξ j ω) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.erase_eq,
        show Finset.univ \ {i} = ({i} : Finset (Fin n))ᶜ by ext j; simp,
        re_star_mul_mul_self_eq]
    simp_rw [hrow, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  refine (hasTwoSidedSubGammaMGF_add_holder_4_43
    (hasTwoSidedSubGammaMGF_diag hindep hmeas hB_pos hσ hint hmom A)
    (hasTwoSidedSubGammaMGF_offDiag hindep hmeas hmean hB_pos hσ hσB hint hmom A)
    ?_ ?_).mono ?_ le_rfl
  · rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    linarith [mul_nonneg (sq_nonneg B) (norm_nonneg A)]
  · rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; linarith
  · rw [← NNReal.coe_le_coe]; push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), sq_frobeniusNorm_mul_diagonal_nonneg A hσ]
    have hdiag_frob : ∑ i : Fin n, ‖A i i‖ ^ 2 * σ i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ‖A i j‖ ^ 2 * σ j ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 * σ j ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖ ^ 2 * σ j ^ 2) (Finset.mem_univ i),
        Finset.erase_eq, show Finset.univ \ {i} = ({i} : Finset (Fin n))ᶜ by ext j; simp]
    have h1 : 0 ≤ B ^ 2 * ∑ i : Fin n, ‖A i i‖ ^ 2 * σ i ^ 2 :=
      mul_nonneg (sq_nonneg B) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [← hdiag_frob]; linarith

/-- **Hanson–Wright inequality under Bernstein moment growth (Theorem 2.2, )**:
for mutually independent centered complex random variables `ξ₁, …, ξₙ` satisfying
`𝔼[‖ξᵢ‖^{2p}] ≤ p! B^{2p-2} σᵢ² / 2` for all `p ≥ 1` with `0 ≤ B`, `0 ≤ σᵢ ≤ 2 B`, any
`A : Matrix (Fin n) (Fin n) ℂ`, `D_σ = diagonal (σ)`, and `t ≥ 0`,
`ℙ(Re(ξᴴ A ξ) - 𝔼[Re(ξᴴ A ξ)] > 256 B² ‖A‖ t + 8 √3 B ‖A D_σ‖_F √t) ≤ exp (-t)`. -/
theorem hanson_wright_bernstein_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 ≤ B) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    (A : Matrix (Fin n) (Fin n) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let D_σ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
    μ.real {ω | 256 * B ^ 2 * ‖A‖ * t + 8 * Real.sqrt 3 * B * frobeniusNorm (A * D_σ) *
        Real.sqrt t < Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
        ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω')) ∂μ} ≤
      Real.exp (-t) := by
  intro D_σ
  have hsg := (hasTwoSidedSubGammaMGF_hanson_wright_bernstein hindep hmeas hmean hB hσ hσB hint
    hmom A).right.mono le_rfl (c' := Real.toNNReal (256 * B ^ 2 * ‖A‖)) (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      linarith [mul_nonneg (sq_nonneg B) (norm_nonneg A)])
  have htail := hsg.measureReal_gt_quantile_le ht
  have hq : Real.sqrt (2 * (Real.toNNReal (96 * B ^ 2 *
      frobeniusNorm (A * Matrix.diagonal fun i ↦ (σ i : ℂ)) ^ 2) : ℝ) * t) +
      (Real.toNNReal (256 * B ^ 2 * ‖A‖) : ℝ) * t =
      256 * B ^ 2 * ‖A‖ * t + 8 * Real.sqrt 3 * B * frobeniusNorm (A * D_σ) * Real.sqrt t := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have hsq : 2 * (96 * B ^ 2 * frobeniusNorm (A * D_σ) ^ 2) * t =
        (8 * Real.sqrt 3 * B * frobeniusNorm (A * D_σ) * Real.sqrt t) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt ht]; ring
    change Real.sqrt (2 * (96 * B ^ 2 * frobeniusNorm (A * D_σ) ^ 2) * t) +
        256 * B ^ 2 * ‖A‖ * t = _
    rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB)
      (frobeniusNorm_nonneg _)) (Real.sqrt_nonneg t)), add_comm]
  refine (le_of_eq (congrArg μ.real ?_)).trans htail
  ext ω; simp only [Set.mem_ofPred_eq, hq]

/-- **Hermitian specialization of Theorem 2.2**: when `A.IsHermitian`, the quadratic form
`star z ⬝ᵥ (A *ᵥ z)` is real-valued (`im = 0`) and satisfies the same tail bound. -/
theorem hanson_wright_bernstein_moment_hermitian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B : ℝ} (hB : 0 ≤ B) {σ : Fin n → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hσB : ∀ i, σ i ≤ 2 * B)
    (hint : ∀ i p, 1 ≤ p → Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ)
    (hmom : ∀ i p, 1 ≤ p →
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ i ^ 2 / 2)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    let D_σ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
    (∀ z : Fin n → ℂ, (star z ⬝ᵥ (A *ᵥ z)).im = 0) ∧
      μ.real {ω | 256 * B ^ 2 * ‖A‖ * t + 8 * Real.sqrt 3 * B * frobeniusNorm (A * D_σ) *
          Real.sqrt t < Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) -
          Complex.re (∫ ω', star (fun i ↦ ξ i ω') ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω') ∂μ)} ≤
        Real.exp (-t) := by
  intro D_σ
  refine ⟨fun z ↦ hA.im_star_dotProduct_mulVec_self z, ?_⟩
  have h1 := (integrable_and_integral_re_quadForm hindep hmeas hmean
    (fun i ↦ by simpa using hint i 1 le_rfl) A).1
  have hq_int : Integrable (fun ω ↦ star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) μ := by
    rw [show (fun ω ↦ star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) =
        fun ω ↦ (Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (A *ᵥ fun i ↦ ξ i ω)) : ℂ) from
      funext fun ω ↦ (Complex.ext (by simp) (hA.im_star_dotProduct_mulVec_self _).symm).symm]
    exact h1.ofReal
  have hre := Complex.reCLM.integral_comp_comm hq_int
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  exact hanson_wright_bernstein_moment hindep hmeas hmean hB hσ hσB hint hmom A ht

private lemma two_pow_pred_le_factorial : ∀ p : ℕ, 1 ≤ p → 2 ^ (p - 1) ≤ p.factorial
  | 0, h => by omega
  | 1, _ => by norm_num
  | p + 2, _ => by
    have ih := two_pow_pred_le_factorial (p + 1) (by omega)
    rw [show p + 2 - 1 = p + 1 by omega, Nat.factorial_succ]
    calc 2 ^ (p + 1) = 2 * 2 ^ p := by ring
      _ ≤ (p + 2) * (p + 1).factorial := Nat.mul_le_mul (by omega) ih

/-- **Complex Hanson–Wright inequality for squared Euclidean norms (Corollary 2.3,
)**: for mutually independent centered complex random variables
`ξ₁, …, ξₙ` satisfying `𝔼[‖ξᵢ‖²] ≤ σ²` and `‖ξᵢ‖ ≤ B` a.s., any
`A : Matrix (Fin m) (Fin n) ℂ`, and every `t ≥ 0`,
`ℙ(‖A *ᵥ ξ‖₂² > 128 B² ‖A‖² t + (8 √3 B √(t σ²) + σ²) ‖A‖_F²) ≤ exp (-t)`. -/
theorem hanson_wright_norm_sq_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {ξ : Fin n → Ω → ℂ} (hindep : iIndepFun ξ μ)
    (hmeas : ∀ i, AEMeasurable (ξ i) μ) (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0)
    {B σ : ℝ} (hB : 0 ≤ B) (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, ‖ξ i ω‖ ≤ B) (A : Matrix (Fin m) (Fin n) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 128 * B ^ 2 * ‖A‖ ^ 2 * t +
        (8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * frobeniusNorm A ^ 2 <
        ‖WithLp.toLp 2 (A *ᵥ fun i ↦ ξ i ω)‖ ^ 2} ≤ Real.exp (-t) := by
  let σ₀ : ℝ := min |σ| B
  have hσ₀_nn : 0 ≤ σ₀ := le_min (abs_nonneg σ) hB
  let B' : ℝ := B / Real.sqrt 2
  let σ' : Fin n → ℝ := fun _ ↦ Real.sqrt 2 * σ₀
  have hB'_nn : 0 ≤ B' := div_nonneg hB (Real.sqrt_nonneg 2)
  have hσ'_nn (i : Fin n) : 0 ≤ σ' i := mul_nonneg (Real.sqrt_nonneg 2) hσ₀_nn
  have hσ'B' (i : Fin n) : σ' i ≤ 2 * B' := by
    have h2 : 2 * B' = Real.sqrt 2 * B := by
      dsimp only [B']
      rw [mul_div_assoc', div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), mul_right_comm,
        Real.mul_self_sqrt zero_le_two]
    rw [h2]; exact mul_le_mul_of_nonneg_left (min_le_right |σ| B) (Real.sqrt_nonneg 2)
  have hint (i : Fin n) (p : ℕ) (_ : 1 ≤ p) : Integrable (fun ω ↦ ‖ξ i ω‖ ^ (2 * p)) μ :=
    Integrable.of_bound ((hmeas i).norm.pow_const (2 * p)).aestronglyMeasurable (B ^ (2 * p))
      ((hbdd i).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω _)
  have hvar0 (i : Fin n) : ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ ≤ σ₀ ^ 2 := by
    dsimp only [σ₀]; rcases min_cases |σ| B with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, sq_abs]; exact hvar i
    · rw [hmin]; simpa using integral_mono_ae (by simpa using hint i 1 le_rfl)
        (integrable_const (B ^ 2)) ((hbdd i).mono fun _ hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hmom (i : Fin n) (p : ℕ) (hp : 1 ≤ p) :
      ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B' ^ (2 * p - 2) * σ' i ^ 2 / 2 := by
    have hpow : ∀ᵐ ω ∂μ, ‖ξ i ω‖ ^ (2 * p) ≤ B ^ (2 * p - 2) * ‖ξ i ω‖ ^ 2 := by
      filter_upwards [hbdd i] with ω hω
      conv_lhs => rw [show 2 * p = (2 * p - 2) + 2 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω _) (sq_nonneg _)
    have h1 : ∫ ω, ‖ξ i ω‖ ^ (2 * p) ∂μ ≤ B ^ (2 * p - 2) * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ :=
      (integral_mono_ae (hint i p hp)
        ((show Integrable (fun ω ↦ ‖ξ i ω‖ ^ 2) μ by simpa using hint i 1 le_rfl).const_mul _)
        hpow).trans_eq (integral_const_mul _ _)
    refine h1.trans ((mul_le_mul_of_nonneg_left (hvar0 i) (pow_nonneg hB _)).trans ?_)
    have hpow2 : B ^ (2 * p - 2) = (2 : ℝ) ^ (p - 1) * B' ^ (2 * p - 2) := by
      dsimp only [B']
      rw [div_pow, show (Real.sqrt 2) ^ (2 * p - 2) = (2 : ℝ) ^ (p - 1) by
        rw [show 2 * p - 2 = 2 * (p - 1) by omega, pow_mul, Real.sq_sqrt zero_le_two]]
      field_simp [(pow_ne_zero _ two_ne_zero : (2 : ℝ) ^ (p - 1) ≠ 0)]
    have hsig : σ' i ^ 2 / 2 = σ₀ ^ 2 := by
      dsimp only [σ']; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [hpow2, ← hsig]
    have hfac : (2 : ℝ) ^ (p - 1) ≤ (p.factorial : ℝ) :=
      by exact_mod_cast two_pow_pred_le_factorial p hp
    rw [show (2 : ℝ) ^ (p - 1) * B' ^ (2 * p - 2) * (σ' i ^ 2 / 2) =
        (2 : ℝ) ^ (p - 1) * (B' ^ (2 * p - 2) * σ' i ^ 2 / 2) by ring,
      show (p.factorial : ℝ) * B' ^ (2 * p - 2) * σ' i ^ 2 / 2 =
        (p.factorial : ℝ) * (B' ^ (2 * p - 2) * σ' i ^ 2 / 2) by ring]
    gcongr
  let M : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  have hM_norm : ‖M‖ = ‖A‖ ^ 2 := by simpa [M, sq] using Matrix.l2_opNorm_conjTranspose_mul_self A
  have hnorm_eq (z : Fin n → ℂ) :
      ‖WithLp.toLp 2 (A *ᵥ z)‖ ^ 2 = Complex.re (star z ⬝ᵥ (M *ᵥ z)) := by
    rw [EuclideanSpace.norm_sq_eq, ← (by rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec] : (star (A *ᵥ z) ⬝ᵥ (A *ᵥ z)).re = (star z ⬝ᵥ (M *ᵥ z)).re),
      dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.star_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hM_frob : frobeniusNorm (M * Matrix.diagonal fun i ↦ (σ' i : ℂ)) ≤
      Real.sqrt 2 * |σ| * ‖A‖ * frobeniusNorm A := by
    have hdiag_frob : frobeniusNorm (M * Matrix.diagonal fun i ↦ (σ' i : ℂ)) =
        Real.sqrt 2 * σ₀ * frobeniusNorm M := by
      rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), sq_frobeniusNorm_mul_diagonal_nonneg M hσ'_nn]
      have hfactor : ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 * σ' j ^ 2 =
          (Real.sqrt 2 * σ₀) ^ 2 * frobeniusNorm M ^ 2 := by
        rw [sq_frobeniusNorm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [σ']; ring
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2)
        hσ₀_nn), Real.sqrt_sq (frobeniusNorm_nonneg M)]
    rw [hdiag_frob]
    have hfrob_M : frobeniusNorm M ≤ ‖A‖ * frobeniusNorm A := by
      simpa only [M, Matrix.l2_opNorm_conjTranspose] using frobeniusNorm_mul_le_opNorm_mul Aᴴ A
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left |σ| B)
      (Real.sqrt_nonneg 2)) (frobeniusNorm_nonneg M)
    exact h1.trans ((mul_le_mul_of_nonneg_left hfrob_M (by positivity)).trans_eq (by ring))
  have hexp_le : ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (M *ᵥ fun i ↦ ξ i ω')) ∂μ ≤
      σ ^ 2 * frobeniusNorm A ^ 2 := by
    rw [(integrable_and_integral_re_quadForm hindep hmeas hmean
      (fun i ↦ by simpa using hint i 1 le_rfl) M).2]
    have hdiag_M (i : Fin n) : (M i i).re = ∑ k : Fin m, ‖A k i‖ ^ 2 := by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hdiag_M]
    calc ∑ i : Fin n, (∑ k : Fin m, ‖A k i‖ ^ 2) * ∫ ω, ‖ξ i ω‖ ^ 2 ∂μ
        ≤ ∑ i : Fin n, (∑ k : Fin m, ‖A k i‖ ^ 2) * σ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hvar i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = σ ^ 2 * frobeniusNorm A ^ 2 := by
          rw [← Finset.sum_mul, sq_frobeniusNorm, Finset.sum_comm]; ring
  have hsub : {ω | 128 * B ^ 2 * ‖A‖ ^ 2 * t +
        (8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) + σ ^ 2) * frobeniusNorm A ^ 2 <
        ‖WithLp.toLp 2 (A *ᵥ fun i ↦ ξ i ω)‖ ^ 2} ⊆
      {ω | 256 * B' ^ 2 * ‖M‖ * t + 8 * Real.sqrt 3 * B' *
          frobeniusNorm (M * Matrix.diagonal fun i ↦ (σ' i : ℂ)) * Real.sqrt t <
        Complex.re (star (fun i ↦ ξ i ω) ⬝ᵥ (M *ᵥ fun i ↦ ξ i ω)) -
          ∫ ω', Complex.re (star (fun i ↦ ξ i ω') ⬝ᵥ (M *ᵥ fun i ↦ ξ i ω')) ∂μ} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hterm1 : 256 * B' ^ 2 * ‖M‖ * t = 128 * B ^ 2 * ‖A‖ ^ 2 * t := by
      dsimp only [B']; rw [hM_norm, div_pow, Real.sq_sqrt zero_le_two]; ring
    have hterm2 : 8 * Real.sqrt 3 * B' *
        frobeniusNorm (M * Matrix.diagonal fun i ↦ (σ' i : ℂ)) * Real.sqrt t ≤
        8 * Real.sqrt 3 * B * Real.sqrt (t * σ ^ 2) * frobeniusNorm A ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_frob
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg 3)) hB'_nn))
        (Real.sqrt_nonneg t)
      have hcancel : 8 * Real.sqrt 3 * B' * (Real.sqrt 2 * |σ| * ‖A‖ * frobeniusNorm A) *
          Real.sqrt t =
          8 * Real.sqrt 3 * B * (Real.sqrt t * |σ|) * (‖A‖ * frobeniusNorm A) := by
        dsimp only [B']; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      have hnorm_frob : ‖A‖ * frobeniusNorm A ≤ frobeniusNorm A ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (l2_opNorm_le_frobeniusNorm A) (frobeniusNorm_nonneg A)
      refine h1.trans ?_
      rw [hcancel, ← show Real.sqrt t * |σ| = Real.sqrt (t * σ ^ 2) by
        rw [Real.sqrt_mul ht, Real.sqrt_sq_eq_abs]]
      exact mul_le_mul_of_nonneg_left hnorm_frob (by positivity)
    rw [← hnorm_eq]; linarith
  exact (measureReal_mono hsub).trans
    (hanson_wright_bernstein_moment hindep hmeas hmean hB'_nn hσ'_nn hσ'B' hint hmom M ht)

end Papers.arxiv_2204_04436
