module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_05690.OperatorNormAndTrace
public import Papers.arxiv_2201_05690.ResolventBoundAndDerivative

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stein Resolvent Master Expectation Identity and `O(T⁻²)` Bias Bound

This module formalizes the Gaussian Stein resolvent expectation expansion (`main.tex`,
lines 585–600) and the resulting quantitative `O(T⁻²)` bias bound (`line 601`) in the proof of
Theorem  from Florent Benaych-Georges,
*A short proof of Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v5`,
under standard Lean axioms:

1. **Exact Stein resolvent expectation identity (`main.tex:585–600`)**:
   `integral_trace_empResolvent_mul_sampleCovariance_eq`, expanding
   `E[\mathrm{Tr}(G E)]` via the complex Gaussian quadratic Stein corollary
   and the columnwise Fréchet derivative of `G = (z I_n - E)⁻¹`.
2. **Normalized `H` expectation identity (`main.tex:601`)**:
   `integral_empAuxH_eq`, dividing by `T` to relate `E[H]` to `E[L]`, the `T⁻²` second-order
   trace term, and `E[L H]`.
3. **Quantitative `O(T⁻²)` Stein bias bound (`main.tex:601`)**:
   `norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le`, bounding
   `‖E[H] - E[L] - E[L H]‖ ≤ T⁻² |Im z|⁻² ‖S‖ \mathrm{Tr}(S)` via `[FloRomain1, Lem. B.2]`
   and `E[\mathrm{Tr}(E)] = \mathrm{Tr}(S)`.
4. **Non-vacuity witness**: `stein_resolvent_fin_two_witness` on a non-diagonal `2 × 2`
   covariance matrix at `z = i`.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v5`):
  * Stein expansion of `E[\mathrm{Tr}(G E)]` (`lines 585–600`):
    `integral_trace_empResolvent_mul_sampleCovariance_eq`.
  * Normalized expectation identity and `O(T⁻²)` error bound (`line 601`):
    `integral_empAuxH_eq`, `norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05690

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Column-product representation, boundedness, and Gaussian integrability -/

section ProductMeasureAndIntegrability

private def matOfCols {n T : ℕ} (c : Fin T → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i t ↦ (c t).ofLp i

private lemma continuous_matOfCols (n T : ℕ) :
    Continuous (matOfCols (n := n) (T := T)) :=
  continuous_matrix fun i t ↦ ((EuclideanSpace.proj i).continuous).comp (continuous_apply t)

private lemma matOfCols_update_eq_colUpdate {n T : ℕ}
    (c : Fin T → EuclideanSpace ℝ (Fin n)) (t : Fin T) (y : EuclideanSpace ℝ (Fin n)) :
    matOfCols (Function.update c t y) = colUpdate (matOfCols c) t y := by
  ext i s
  simp only [matOfCols, colUpdate_def, Matrix.of_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

private lemma colUpdate_colUpdate_same {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (y y' : EuclideanSpace ℝ (Fin n)) :
    colUpdate (colUpdate M t y) t y' = colUpdate M t y' := by
  ext i s; simp only [colUpdate_def, Matrix.of_apply]; split_ifs <;> rfl

private lemma colUpdate_apply_self {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ) (t : Fin T)
    (y : EuclideanSpace ℝ (Fin n)) :
    (fun i ↦ colUpdate M t y i t) = y.ofLp := by
  ext i; simp [colUpdate_def]

private lemma norm_trace_complex_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.trace‖ ≤ (n : ℝ) * ‖A‖ := by
  calc ‖A.trace‖ = ‖∑ i : Fin n, A i i‖ := rfl
    _ ≤ ∑ i : Fin n, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm A i i
    _ = (n : ℝ) * ‖A‖ := by simp

private lemma empResolvent_mul_sampleCovariance_eq_sub {n T : ℕ}
    (M : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    empResolvent (Matrix.sampleCovariance M) z *
        (Matrix.sampleCovariance M).map Complex.ofReal =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * empResolvent (Matrix.sampleCovariance M) z - 1 := by
  rw [Matrix.smul_mul, Matrix.one_mul]
  exact (smul_empResolvent_sub_one (Matrix.posSemidef_sampleCovariance M).isHermitian hz).symm

private lemma continuous_empResolvent_mul_sampleCovariance {n T : ℕ} {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      empResolvent (Matrix.sampleCovariance M) z *
        (Matrix.sampleCovariance M).map Complex.ofReal) := by
  simp_rw [empResolvent_mul_sampleCovariance_eq_sub _ hz]
  exact (continuous_const.matrix_mul
    (contDiff_empResolvent_sampleCovariance hz).continuous).sub continuous_const

private lemma norm_empResolvent_mul_sampleCovariance_le {n T : ℕ}
    (M : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖empResolvent (Matrix.sampleCovariance M) z *
        (Matrix.sampleCovariance M).map Complex.ofReal‖ ≤ ‖z‖ * |z.im|⁻¹ + 1 := by
  rw [(smul_empResolvent_sub_one (Matrix.posSemidef_sampleCovariance M).isHermitian hz).symm]
  have hG := norm_empResolvent_le (Matrix.posSemidef_sampleCovariance M).isHermitian hz
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  exact (norm_sub_le _ _).trans (by rw [norm_smul]; gcongr)

private lemma continuous_and_norm_trace_gsge_le {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      (empResolvent (Matrix.sampleCovariance M) z * S.map Complex.ofReal *
        empResolvent (Matrix.sampleCovariance M) z *
        (Matrix.sampleCovariance M).map Complex.ofReal).trace) ∧
      ∀ M : Matrix (Fin n) (Fin T) ℝ,
        ‖(empResolvent (Matrix.sampleCovariance M) z * S.map Complex.ofReal *
            empResolvent (Matrix.sampleCovariance M) z *
            (Matrix.sampleCovariance M).map Complex.ofReal).trace‖ ≤
          (n : ℝ) * ((|z.im|⁻¹ * ‖S.map Complex.ofReal‖) * (‖z‖ * |z.im|⁻¹ + 1)) := by
  simp_rw [Matrix.mul_assoc (empResolvent _ z * S.map Complex.ofReal)]
  refine ⟨(((contDiff_empResolvent_sampleCovariance hz).continuous.matrix_mul
    continuous_const).matrix_mul (continuous_empResolvent_mul_sampleCovariance hz)).matrix_trace,
    fun M ↦ (norm_trace_complex_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))⟩
  have hG := norm_empResolvent_le (Matrix.posSemidef_sampleCovariance M).isHermitian hz
  have hGE := norm_empResolvent_mul_sampleCovariance_le M hz
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans (mul_le_mul (mul_le_mul_of_nonneg_right hG (norm_nonneg _)) hGE
      (norm_nonneg _) (by positivity)))

private lemma integrable_and_integral_eq_pi_of_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P)
    {ψ : Matrix (Fin n) (Fin T) ℝ → ℂ} (hψ_cont : Continuous ψ)
    {B : ℝ} (hψ_bdd : ∀ M, ‖ψ M‖ ≤ B) :
    Integrable (fun ω ↦ ψ (X ω)) P ∧
      Integrable (fun c ↦ ψ (matOfCols c))
        (Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S) ∧
      ∫ ω, ψ (X ω) ∂P =
        ∫ c, ψ (matOfCols c) ∂(Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S) := by
  let cols : Ω → (Fin T → EuclideanSpace ℝ (Fin n)) :=
    fun ω t ↦ WithLp.toLp 2 (fun i ↦ X ω i t)
  let μ_pi := Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S
  have hpi : HasLaw cols μ_pi P :=
    (hX_indep.comp (fun _ ↦ WithLp.toLp 2)
      (fun _ ↦ WithLp.measurable_toLp 2 _)).hasLaw_pi hX_law
  have hcomp_cont : Continuous (fun c : Fin T → EuclideanSpace ℝ (Fin n) ↦ ψ (matOfCols c)) :=
    hψ_cont.comp (continuous_matOfCols n T)
  have hint_pi : Integrable (fun c ↦ ψ (matOfCols c)) μ_pi :=
    Integrable.of_bound hcomp_cont.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun c ↦ hψ_bdd (matOfCols c))
  have hX_eq : (fun ω ↦ ψ (X ω)) = (fun c ↦ ψ (matOfCols c)) ∘ cols := rfl
  refine ⟨hX_eq ▸ hpi.integrable_comp hint_pi, hint_pi, ?_⟩
  rw [hX_eq]
  exact hpi.integral_comp hcomp_cont.aestronglyMeasurable

private lemma integrable_quad_pi_multivariateGaussian {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin T)
    {Ψ : (Fin T → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℂ} (hΨ : Continuous Ψ)
    {K : ℝ} (hK : 0 ≤ K) (hbnd : ∀ c, ‖Ψ c‖ ≤ K) :
    Integrable (fun c : Fin T → EuclideanSpace ℝ (Fin n) ↦
      (fun i ↦ (c t i : ℂ)) ⬝ᵥ Ψ c *ᵥ (fun i ↦ (c t i : ℂ)))
      (Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 S) := by
  let μ : Fin T → Measure (EuclideanSpace ℝ (Fin n)) := fun _ ↦ multivariateGaussian 0 S
  have hsq₀ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (multivariateGaussian 0 S) :=
    memLp_one_iff_integrable.mp (memLp_norm_pow_of_isGaussian 2 ENNReal.one_ne_top)
  have hsq_pi : Integrable (fun c : Fin T → EuclideanSpace ℝ (Fin n) ↦ ‖c t‖ ^ 2)
      (Measure.pi μ) :=
    (MeasureTheory.measurePreserving_eval μ t).hasLaw.integrable_comp hsq₀
  have hq_cont : Continuous (fun c : Fin T → EuclideanSpace ℝ (Fin n) ↦
      (fun i ↦ (c t i : ℂ)) ⬝ᵥ Ψ c *ᵥ (fun i ↦ (c t i : ℂ))) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun i _ ↦
      (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp (continuous_apply t))).mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply_apply i j).comp hΨ).mul
            (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj j).continuous.comp (continuous_apply t))))
  refine (hsq_pi.const_mul ((n : ℝ) ^ 2 * K)).mono' hq_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc ‖∑ i : Fin n, ∑ j : Fin n, (c t i : ℂ) * (Ψ c i j * (c t j : ℂ))‖
      ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(c t i : ℂ) * (Ψ c i j * (c t j : ℂ))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, ‖c t‖ * (K * ‖c t‖) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le (c t) i)
          (mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ i j).trans (hbnd c))
            (PiLp.norm_apply_le (c t) j) (norm_nonneg _) hK)
          (by positivity) (norm_nonneg _)
    _ = ((n : ℝ) ^ 2 * K) * ‖c t‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end ProductMeasureAndIntegrability

/-! ### 2. Pointwise trace decomposition and Stein directional derivative algebra -/

section SteinColumnAlgebra

private lemma trace_mul_sampleCovariance_eq_sum {n T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin T) ℝ) :
    (A * (Matrix.sampleCovariance M).map Complex.ofReal).trace =
      ((T : ℂ)⁻¹) * ∑ t : Fin T,
        (fun i ↦ (M i t : ℂ)) ⬝ᵥ A *ᵥ (fun i ↦ (M i t : ℂ)) := by
  have hsc : (Matrix.sampleCovariance M).map Complex.ofReal =
      Matrix.of fun j i ↦ ((T : ℂ)⁻¹) * ∑ t : Fin T, (M j t : ℂ) * (M i t : ℂ) := by
    ext j i
    simp [Matrix.sampleCovariance_def, Matrix.mul_apply]
  rw [hsc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_stein_empResolvent_deriv_eq {n : ℕ} (T : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) {G : Matrix (Fin n) (Fin n) ℂ} (hG : Gᵀ = G)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n,
      (S.map Complex.ofReal *ᵥ
        ((((T : ℂ)⁻¹) •
          (G *
            (Matrix.vecMulVec y.ofLp (EuclideanSpace.single k (1 : ℝ)).ofLp +
              Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp y.ofLp).map Complex.ofReal *
            G)) *ᵥ (fun i ↦ (y i : ℂ)))) k) =
      ((T : ℂ)⁻¹) * ((fun i ↦ (y i : ℂ)) ⬝ᵥ
        (G * S.map Complex.ofReal * G) *ᵥ (fun i ↦ (y i : ℂ))) +
      ((T : ℂ)⁻¹) * ((S.map Complex.ofReal * G).trace *
        ((fun i ↦ (y i : ℂ)) ⬝ᵥ G *ᵥ (fun i ↦ (y i : ℂ)))) := by
  have hG_sym (a c : Fin n) : G a c = G c a := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hG c) a
  let v : Fin n → ℂ := fun i ↦ (y i : ℂ)
  let e : Fin n → Fin n → ℝ := fun k i ↦ (EuclideanSpace.single k (1 : ℝ)).ofLp i
  have he (k i : Fin n) : (e k i : ℂ) = if i = k then 1 else 0 := by
    by_cases hik : i = k <;> simp [e, hik]
  set u : Fin n → ℂ := G *ᵥ v
  set q : ℂ := v ⬝ᵥ u
  have hmul_part1 (k i : Fin n) :
      ((G * (Matrix.vecMulVec y.ofLp (e k)).map Complex.ofReal * G) *ᵥ v) i = u i * u k := by
    have hmid : (Matrix.vecMulVec y.ofLp (e k)).map Complex.ofReal *ᵥ u = fun a ↦ v a * u k := by
      ext a
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, he, v]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (G *ᵥ ((Matrix.vecMulVec y.ofLp (e k)).map Complex.ofReal *ᵥ u)) i = u i * u k
    rw [hmid]
    simp [u, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have hmul_part2 (k i : Fin n) :
      ((G * (Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal * G) *ᵥ v) i = G i k * q := by
    have hmid : (Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal *ᵥ u =
        fun a ↦ if a = k then q else 0 := by
      ext a
      by_cases hak : a = k <;>
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, he, hak, v, q]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (G *ᵥ ((Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal *ᵥ u)) i = G i k * q
    rw [hmid]
    simp [Matrix.mulVec, dotProduct]
  have hsplit_k (k : Fin n) :
      (S.map Complex.ofReal *ᵥ
        ((((T : ℂ)⁻¹) •
          (G * (Matrix.vecMulVec y.ofLp (e k) + Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal *
            G)) *ᵥ v)) k =
      ((T : ℂ)⁻¹) * (∑ i : Fin n, (S k i : ℂ) * (u i * u k)) +
      ((T : ℂ)⁻¹) * ((∑ i : Fin n, (S k i : ℂ) * G i k) * q) := by
    have hmat :
        G * (Matrix.vecMulVec y.ofLp (e k) + Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal * G =
          G * (Matrix.vecMulVec y.ofLp (e k)).map Complex.ofReal * G +
            G * (Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal * G := by
      have hmap :
          (Matrix.vecMulVec y.ofLp (e k) + Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal =
            (Matrix.vecMulVec y.ofLp (e k)).map Complex.ofReal +
              (Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal := by
        ext a b; simp
      rw [hmap, Matrix.mul_add, Matrix.add_mul]
    have hvec :
        (((T : ℂ)⁻¹ •
          (G * (Matrix.vecMulVec y.ofLp (e k) + Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal *
            G)) *ᵥ v) =
          fun i ↦ ((T : ℂ)⁻¹) * (u i * u k + G i k * q) := by
      ext i
      rw [hmat, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hmul_part1, hmul_part2]
    rw [hvec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  change (∑ k : Fin n, (S.map Complex.ofReal *ᵥ
      ((((T : ℂ)⁻¹) • (G * (Matrix.vecMulVec y.ofLp (e k) +
        Matrix.vecMulVec (e k) y.ofLp).map Complex.ofReal * G)) *ᵥ v)) k) =
    ((T : ℂ)⁻¹) * (v ⬝ᵥ (G * S.map Complex.ofReal * G) *ᵥ v) +
      ((T : ℂ)⁻¹) * ((S.map Complex.ofReal * G).trace * q)
  simp_rw [hsplit_k, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    have hGSG : (G * S.map Complex.ofReal * G) *ᵥ v = G *ᵥ (S.map Complex.ofReal *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hGSG]
    set w : Fin n → ℂ := S.map Complex.ofReal *ᵥ u
    have hvw : v ⬝ᵥ G *ᵥ w = u ⬝ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by
        rw [hG_sym a k]; ring
    rw [hvw]
    simp only [dotProduct, Matrix.mulVec, w, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    rw [← Finset.sum_mul]
    rfl

private def traceMulRightCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A * B).trace
      map_add' := fun A₁ A₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r A ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }

private def mulVecCoordCLM {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (Fin n → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (B *ᵥ v) k
      map_add' := fun v₁ v₂ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r v ↦ by
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }

private lemma integral_colUpdate_quad_empResolvent_eq {n T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin n) (Fin T) ℝ) (t : Fin T) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        (fun i ↦ (y i : ℂ)) ⬝ᵥ
          empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z *ᵥ
          (fun i ↦ (y i : ℂ)) ∂(multivariateGaussian 0 S) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z *
            S.map Complex.ofReal).trace +
          ((T : ℂ)⁻¹) * ((fun i ↦ (y i : ℂ)) ⬝ᵥ
            (empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z *
              S.map Complex.ofReal *
              empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z) *ᵥ
            (fun i ↦ (y i : ℂ))) +
          ((T : ℂ)⁻¹) * ((S.map Complex.ofReal *
            empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z).trace *
            ((fun i ↦ (y i : ℂ)) ⬝ᵥ
              empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z *ᵥ
              (fun i ↦ (y i : ℂ))))) ∂(multivariateGaussian 0 S) := by
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  let S_ℂ : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  let F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℂ := fun y ↦
    empResolvent (Matrix.sampleCovariance (colUpdate M t y)) z
  obtain ⟨hF_cd, ⟨C, hF_bnd⟩, _⟩ := hasFDerivAt_empResolvent_col M t hz
  have hFg : ∃ (C : ℝ) (m : ℕ), ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖ ^ m) := ⟨C, 1, hF_bnd⟩
  have hF_int : Integrable F μ₀ := integrable_of_contDiff_fderiv_poly_growth hF_cd hFg
  have hstein := integral_dotProduct_matrix_mulVec_complex_gaussian hS
    (HasLaw.id (μ := μ₀)) hF_cd hFg
  simp only [id_eq] at hstein
  have hterm1 : (S_ℂ * ∫ y, F y ∂μ₀).trace = ∫ y, (F y * S_ℂ).trace ∂μ₀ := by
    rw [Matrix.trace_mul_comm]
    exact ((traceMulRightCLM S_ℂ).integral_comp_comm hF_int).symm
  have hterm1_int : Integrable (fun y ↦ (F y * S_ℂ).trace) μ₀ :=
    (traceMulRightCLM S_ℂ).integrable_comp hF_int
  have hfd_eq (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
      fderiv ℝ F y (EuclideanSpace.single k 1) =
        ((T : ℂ)⁻¹) •
          (F y *
            (Matrix.vecMulVec y.ofLp (EuclideanSpace.single k (1 : ℝ)).ofLp +
              Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp y.ofLp).map Complex.ofReal *
            F y) := by
    have hcol := (hasFDerivAt_empResolvent_col (colUpdate M t y) t hz).2.2
      (EuclideanSpace.single k 1)
    have hfn : (fun y' : EuclideanSpace ℝ (Fin n) ↦
        empResolvent (Matrix.sampleCovariance (colUpdate (colUpdate M t y) t y')) z) = F := by
      funext y'; simp [F, colUpdate_colUpdate_same]
    rw [hfn, colUpdate_apply_self, WithLp.toLp_ofLp] at hcol
    exact hcol
  let g : Fin n → EuclideanSpace ℝ (Fin n) → (Fin n → ℂ) := fun k y ↦
    (fderiv ℝ F y (EuclideanSpace.single k 1)) *ᵥ (fun i ↦ (y i : ℂ))
  have hg_int (k : Fin n) : Integrable (g k) μ₀ := by
    have hC : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((norm_nonneg (fderiv ℝ F 0)).trans (hF_bnd 0)) (by positivity)
    have hcont_fd : Continuous (fun y ↦ fderiv ℝ F y (EuclideanSpace.single k 1)) :=
      (hF_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont_g : Continuous (g k) :=
      continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply_apply i j).comp hcont_fd).mul
          (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous))
    have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2)) μ₀ :=
      (integrable_const 1).add
        (memLp_one_iff_integrable.mp (memLp_norm_pow_of_isGaussian (μ := μ₀) 2 ENNReal.one_ne_top))
    refine (hsq.const_mul (2 * (n : ℝ) * C)).mono' hcont_g.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by simp
    have hfd_norm : ‖fderiv ℝ F y (EuclideanSpace.single k 1)‖ ≤ C * (1 + ‖y‖) := by
      calc ‖fderiv ℝ F y (EuclideanSpace.single k 1)‖
          ≤ ‖fderiv ℝ F y‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := (fderiv ℝ F y).le_opNorm _
        _ ≤ (C * (1 + ‖y‖ ^ 1)) * 1 := by gcongr; exact hF_bnd y
        _ = C * (1 + ‖y‖) := by ring
    dsimp only [g, Matrix.mulVec, dotProduct]
    calc ‖∑ j : Fin n, (fderiv ℝ F y (EuclideanSpace.single k 1)) i j * (y j : ℂ)‖
        ≤ ∑ j : Fin n, ‖(fderiv ℝ F y (EuclideanSpace.single k 1)) i j * (y j : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (C * (1 + ‖y‖)) * ‖y‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul
            ((Matrix.norm_apply_le_l2_opNorm _ i j).trans hfd_norm)
            (PiLp.norm_apply_le y j) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * C * ((1 + ‖y‖) * ‖y‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 * (n : ℝ) * C) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y, mul_nonneg (Nat.cast_nonneg n) hC]
  have hterm2_int : Integrable (fun y ↦ ∑ k : Fin n, (S_ℂ *ᵥ g k y) k) μ₀ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (mulVecCoordCLM S_ℂ k).integrable_comp (hg_int k)
  have hterm2_pull :
      (∑ k : Fin n, (S_ℂ *ᵥ ∫ y, g k y ∂μ₀) k) =
        ∫ y, (∑ k : Fin n, (S_ℂ *ᵥ g k y) k) ∂μ₀ := by
    have hk_comm (k : Fin n) : (S_ℂ *ᵥ ∫ y, g k y ∂μ₀) k = ∫ y, (S_ℂ *ᵥ g k y) k ∂μ₀ :=
      ((mulVecCoordCLM S_ℂ k).integral_comp_comm (hg_int k)).symm
    simp_rw [hk_comm]
    exact (integral_finsetSum Finset.univ fun k _ ↦
      (mulVecCoordCLM S_ℂ k).integrable_comp (hg_int k)).symm
  have hpointwise (y : EuclideanSpace ℝ (Fin n)) :
      (∑ k : Fin n, (S_ℂ *ᵥ g k y) k) =
        ((T : ℂ)⁻¹) * ((fun i ↦ (y i : ℂ)) ⬝ᵥ (F y * S_ℂ * F y) *ᵥ (fun i ↦ (y i : ℂ))) +
        ((T : ℂ)⁻¹) * ((S_ℂ * F y).trace *
          ((fun i ↦ (y i : ℂ)) ⬝ᵥ F y *ᵥ (fun i ↦ (y i : ℂ)))) := by
    have hG_sym : (F y)ᵀ = F y :=
      empResolvent_transpose (Matrix.posSemidef_sampleCovariance (colUpdate M t y)).isHermitian z
    simp_rw [g, hfd_eq y]
    exact sum_stein_empResolvent_deriv_eq T S hG_sym y
  change ∫ y, (fun i ↦ (y i : ℂ)) ⬝ᵥ F y *ᵥ (fun i ↦ (y i : ℂ)) ∂μ₀ = _
  rw [hstein]
  change (S_ℂ * ∫ y, F y ∂μ₀).trace + (∑ k : Fin n, (S_ℂ *ᵥ ∫ y, g k y ∂μ₀) k) = _
  rw [hterm1, hterm2_pull, ← integral_add hterm1_int hterm2_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [hpointwise y, add_assoc])

end SteinColumnAlgebra

/-! ### 3. Stein resolvent master identity and `O(T⁻²)` bias bound -/

section MasterExpectationAndBias

/-- **Exact Stein resolvent expectation identity** (`main.tex`, lines 585–600):
for `X : Ω → Matrix (Fin n) (Fin T) ℝ` with `0 < T` independent centered Gaussian columns of
covariance `S` (`S.PosSemidef`), sample covariance `E = Matrix.sampleCovariance (X ω)`, and
empirical resolvent `G = empResolvent E z` at `Im z ≠ 0`,
`E[\mathrm{Tr}(G E)] = E[\mathrm{Tr}(G S)] + T⁻¹ E[\mathrm{Tr}(G S G E)] +
  T⁻¹ E[\mathrm{Tr}(S G) \mathrm{Tr}(G E)]`. -/
theorem integral_trace_empResolvent_mul_sampleCovariance_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} (hT : 0 < T) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, (empResolvent (Matrix.sampleCovariance (X ω)) z *
        (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace ∂P =
      ∫ ω, (empResolvent (Matrix.sampleCovariance (X ω)) z * S.map Complex.ofReal).trace ∂P +
      ((T : ℂ)⁻¹) * ∫ ω, (empResolvent (Matrix.sampleCovariance (X ω)) z *
        S.map Complex.ofReal * empResolvent (Matrix.sampleCovariance (X ω)) z *
        (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace ∂P +
      ((T : ℂ)⁻¹) * ∫ ω, (S.map Complex.ofReal *
        empResolvent (Matrix.sampleCovariance (X ω)) z).trace *
        (empResolvent (Matrix.sampleCovariance (X ω)) z *
          (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace ∂P := by
  let S_ℂ : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  let G_mat : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun M ↦
    empResolvent (Matrix.sampleCovariance M) z
  let GE_mat : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun M ↦
    G_mat M * (Matrix.sampleCovariance M).map Complex.ofReal
  have hG_cont : Continuous G_mat := (contDiff_empResolvent_sampleCovariance hz).continuous
  have hG_bdd (M : Matrix (Fin n) (Fin T) ℝ) : ‖G_mat M‖ ≤ |z.im|⁻¹ :=
    norm_empResolvent_le (Matrix.posSemidef_sampleCovariance M).isHermitian hz
  have hGE_cont : Continuous GE_mat := continuous_empResolvent_mul_sampleCovariance hz
  have hGE_bdd (M : Matrix (Fin n) (Fin T) ℝ) : ‖GE_mat M‖ ≤ ‖z‖ * |z.im|⁻¹ + 1 :=
    norm_empResolvent_mul_sampleCovariance_le M hz
  let ψ₀ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦ (GE_mat M).trace
  let ψ₁ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦ (G_mat M * S_ℂ).trace
  let ψ₂ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦
    (G_mat M * S_ℂ * G_mat M * (Matrix.sampleCovariance M).map Complex.ofReal).trace
  let ψ₃ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦ (S_ℂ * G_mat M).trace * (GE_mat M).trace
  have hψ₀ := integrable_and_integral_eq_pi_of_bounded hX_indep hX_law
    hGE_cont.matrix_trace (B := (n : ℝ) * (‖z‖ * |z.im|⁻¹ + 1)) fun M ↦
      (norm_trace_complex_le _).trans (mul_le_mul_of_nonneg_left (hGE_bdd M) (Nat.cast_nonneg n))
  have hψ₁ := integrable_and_integral_eq_pi_of_bounded hX_indep hX_law
    (hG_cont.matrix_mul continuous_const).matrix_trace
    (B := (n : ℝ) * (|z.im|⁻¹ * ‖S_ℂ‖)) fun M ↦
      (norm_trace_complex_le _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hG_bdd M) (norm_nonneg _)))
        (Nat.cast_nonneg n))
  obtain ⟨hψ₂_cont, hψ₂_bdd⟩ := continuous_and_norm_trace_gsge_le (T := T) S hz
  have hψ₂ := integrable_and_integral_eq_pi_of_bounded hX_indep hX_law (ψ := ψ₂) hψ₂_cont hψ₂_bdd
  have hψ₃ := integrable_and_integral_eq_pi_of_bounded hX_indep hX_law (ψ := ψ₃)
    (((continuous_const.matrix_mul hG_cont).matrix_trace).mul hGE_cont.matrix_trace)
    (B := ((n : ℝ) * (‖S_ℂ‖ * |z.im|⁻¹)) * ((n : ℝ) * (‖z‖ * |z.im|⁻¹ + 1))) fun M ↦ by
      dsimp only [ψ₃]
      rw [norm_mul]
      exact mul_le_mul
        ((norm_trace_complex_le _).trans (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bdd M) (norm_nonneg _)))
          (Nat.cast_nonneg n)))
        ((norm_trace_complex_le _).trans
          (mul_le_mul_of_nonneg_left (hGE_bdd M) (Nat.cast_nonneg n)))
        (norm_nonneg _) (by positivity)
  change ∫ ω, ψ₀ (X ω) ∂P =
    ∫ ω, ψ₁ (X ω) ∂P + ((T : ℂ)⁻¹) * ∫ ω, ψ₂ (X ω) ∂P + ((T : ℂ)⁻¹) * ∫ ω, ψ₃ (X ω) ∂P
  rw [hψ₀.2.2, hψ₁.2.2, hψ₂.2.2, hψ₃.2.2]
  let μ : Fin T → Measure (EuclideanSpace ℝ (Fin n)) := fun _ ↦ multivariateGaussian 0 S
  let μ_pi := Measure.pi μ
  let q₀ : Fin T → (Fin T → EuclideanSpace ℝ (Fin n)) → ℂ := fun t c ↦
    (fun i ↦ (c t i : ℂ)) ⬝ᵥ G_mat (matOfCols c) *ᵥ (fun i ↦ (c t i : ℂ))
  let q₁ : (Fin T → EuclideanSpace ℝ (Fin n)) → ℂ := fun c ↦ ψ₁ (matOfCols c)
  let q₂ : Fin T → (Fin T → EuclideanSpace ℝ (Fin n)) → ℂ := fun t c ↦
    (fun i ↦ (c t i : ℂ)) ⬝ᵥ
      (G_mat (matOfCols c) * S_ℂ * G_mat (matOfCols c)) *ᵥ (fun i ↦ (c t i : ℂ))
  let q₃ : Fin T → (Fin T → EuclideanSpace ℝ (Fin n)) → ℂ := fun t c ↦
    (S_ℂ * G_mat (matOfCols c)).trace * q₀ t c
  have hG_pi_cont : Continuous (fun c ↦ G_mat (matOfCols c)) :=
    hG_cont.comp (continuous_matOfCols n T)
  have hq₀_int (t : Fin T) : Integrable (q₀ t) μ_pi :=
    integrable_quad_pi_multivariateGaussian S t hG_pi_cont
      (inv_nonneg.mpr (abs_nonneg _)) fun c ↦ hG_bdd (matOfCols c)
  have hq₁_int : Integrable q₁ μ_pi := hψ₁.2.1
  have hq₂_int (t : Fin T) : Integrable (q₂ t) μ_pi := by
    refine integrable_quad_pi_multivariateGaussian S t
      ((hG_pi_cont.matrix_mul continuous_const).matrix_mul hG_pi_cont)
      (by positivity : 0 ≤ |z.im|⁻¹ * ‖S_ℂ‖ * |z.im|⁻¹) fun c ↦ ?_
    calc ‖G_mat (matOfCols c) * S_ℂ * G_mat (matOfCols c)‖
        ≤ ‖G_mat (matOfCols c) * S_ℂ‖ * ‖G_mat (matOfCols c)‖ := norm_mul_le _ _
      _ ≤ (‖G_mat (matOfCols c)‖ * ‖S_ℂ‖) * ‖G_mat (matOfCols c)‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (|z.im|⁻¹ * ‖S_ℂ‖) * |z.im|⁻¹ := by gcongr <;> exact hG_bdd (matOfCols c)
      _ = |z.im|⁻¹ * ‖S_ℂ‖ * |z.im|⁻¹ := by ring
  have hq₃_int (t : Fin T) : Integrable (q₃ t) μ_pi := by
    have htr_cont : Continuous (fun c ↦ (S_ℂ * G_mat (matOfCols c)).trace) :=
      (continuous_const.matrix_mul hG_pi_cont).matrix_trace
    exact ((hq₀_int t).norm.const_mul ((n : ℝ) * (‖S_ℂ‖ * |z.im|⁻¹))).mono'
      (htr_cont.aestronglyMeasurable.mul (hq₀_int t).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun c ↦ by
        dsimp only [q₃]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_trace_complex_le _).trans (mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG_bdd _) (norm_nonneg _)))
            (Nat.cast_nonneg n))) (norm_nonneg _))
  have hcol_eq (t : Fin T) :
      ∫ c, q₀ t c ∂μ_pi =
        ∫ c, q₁ c ∂μ_pi + ((T : ℂ)⁻¹) * ∫ c, q₂ t c ∂μ_pi +
          ((T : ℂ)⁻¹) * ∫ c, q₃ t c ∂μ_pi := by
    let rhs_t : (Fin T → EuclideanSpace ℝ (Fin n)) → ℂ := fun c ↦
      q₁ c + ((T : ℂ)⁻¹) * q₂ t c + ((T : ℂ)⁻¹) * q₃ t c
    have hrhs_int : Integrable rhs_t μ_pi :=
      (hq₁_int.add ((hq₂_int t).const_mul _)).add ((hq₃_int t).const_mul _)
    have hrhs_split : ∫ c, rhs_t c ∂μ_pi =
        ∫ c, q₁ c ∂μ_pi + ((T : ℂ)⁻¹) * ∫ c, q₂ t c ∂μ_pi +
          ((T : ℂ)⁻¹) * ∫ c, q₃ t c ∂μ_pi := by
      dsimp only [rhs_t]
      rw [integral_add (f := fun c ↦ q₁ c + ((T : ℂ)⁻¹) * q₂ t c)
          (g := fun c ↦ ((T : ℂ)⁻¹) * q₃ t c) (hq₁_int.add ((hq₂_int t).const_mul _))
          ((hq₃_int t).const_mul _),
        integral_add (f := q₁) (g := fun c ↦ ((T : ℂ)⁻¹) * q₂ t c) hq₁_int
          ((hq₂_int t).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [← hrhs_split, ← TauCeti.integral_integral_update_pi μ t (hq₀_int t),
      ← TauCeti.integral_integral_update_pi μ t hrhs_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    have hinner := integral_colUpdate_quad_empResolvent_eq hS (matOfCols c) t hz
    simpa only [μ, q₀, q₁, q₂, q₃, rhs_t, ψ₁, G_mat, S_ℂ, matOfCols_update_eq_colUpdate,
      Function.update_self] using hinner
  have hψ₀_sum : (fun c ↦ ψ₀ (matOfCols c)) = fun c ↦ ((T : ℂ)⁻¹) * ∑ t : Fin T, q₀ t c :=
    funext fun c ↦ trace_mul_sampleCovariance_eq_sum (G_mat (matOfCols c)) (matOfCols c)
  have hψ₂_sum : (fun c ↦ ψ₂ (matOfCols c)) = fun c ↦ ((T : ℂ)⁻¹) * ∑ t : Fin T, q₂ t c :=
    funext fun c ↦ trace_mul_sampleCovariance_eq_sum
      (G_mat (matOfCols c) * S_ℂ * G_mat (matOfCols c)) (matOfCols c)
  have hψ₃_sum : (fun c ↦ ψ₃ (matOfCols c)) = fun c ↦ ((T : ℂ)⁻¹) * ∑ t : Fin T, q₃ t c := by
    funext c; dsimp only [ψ₃, q₃, GE_mat]
    rw [trace_mul_sampleCovariance_eq_sum (G_mat (matOfCols c)) (matOfCols c)]
    simp only [q₀, matOfCols, Matrix.of_apply, ← Finset.mul_sum]
    ring
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [hψ₀_sum, hψ₂_sum, hψ₃_sum, integral_const_mul,
    integral_finsetSum Finset.univ (fun t _ ↦ hq₀_int t),
    integral_const_mul, integral_finsetSum Finset.univ (fun t _ ↦ hq₂_int t),
    integral_const_mul, integral_finsetSum Finset.univ (fun t _ ↦ hq₃_int t)]
  simp_rw [hcol_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT_cancel : ((T : ℂ)⁻¹) * ((T : ℂ) * ∫ c, q₁ c ∂μ_pi) = ∫ c, q₁ c ∂μ_pi := by
    rw [← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul]
  rw [mul_add, mul_add, hT_cancel]

/-- **Normalized Stein expectation identity for `H = T⁻¹ \mathrm{Tr}(G E)`**
(`main.tex`, line 601): dividing `integral_trace_empResolvent_mul_sampleCovariance_eq` by `T`
expresses `E[H]` as `E[L] + T⁻² E[\mathrm{Tr}(G S G E)] + E[L H]`. -/
theorem integral_empAuxH_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} (hT : 0 < T) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P =
      ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z ∂P +
      ((T : ℂ) ^ 2)⁻¹ * ∫ ω, (empResolvent (Matrix.sampleCovariance (X ω)) z *
        S.map Complex.ofReal * empResolvent (Matrix.sampleCovariance (X ω)) z *
        (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace ∂P +
      ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z *
        empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P := by
  simp_rw [empAuxH_def, empWeightedL_def]
  rw [integral_const_mul,
    integral_trace_empResolvent_mul_sampleCovariance_eq hT hS hX_indep hX_law hz,
    integral_const_mul]
  have hLH :
      ∫ ω, (((T : ℂ)⁻¹) * (empResolvent (Matrix.sampleCovariance (X ω)) z *
          S.map Complex.ofReal).trace) *
        (((T : ℂ)⁻¹) * (empResolvent (Matrix.sampleCovariance (X ω)) z *
          (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace) ∂P =
      (((T : ℂ)⁻¹) * ((T : ℂ)⁻¹)) *
        ∫ ω, (S.map Complex.ofReal *
          empResolvent (Matrix.sampleCovariance (X ω)) z).trace *
          (empResolvent (Matrix.sampleCovariance (X ω)) z *
            (Matrix.sampleCovariance (X ω)).map Complex.ofReal).trace ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Matrix.trace_mul_comm (empResolvent (Matrix.sampleCovariance (X ω)) z)]
    ring
  rw [hLH, show ((T : ℂ) ^ 2)⁻¹ = ((T : ℂ)⁻¹) * ((T : ℂ)⁻¹) by rw [sq, mul_inv]]
  ring

private lemma integrable_and_integral_trace_sampleCovariance_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} (hT : 0 < T) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P) :
    Integrable (fun ω ↦ (Matrix.sampleCovariance (X ω)).trace) P ∧
      ∫ ω, (Matrix.sampleCovariance (X ω)).trace ∂P = S.trace := by
  have htr_sum (M : Matrix (Fin n) (Fin T) ℝ) :
      (Matrix.sampleCovariance M).trace =
        (T : ℝ)⁻¹ * ∑ t : Fin T, ‖WithLp.toLp 2 (fun i ↦ M i t)‖ ^ 2 := by
    simp only [Matrix.sampleCovariance_def, Fintype.card_fin, one_div, Matrix.trace, Matrix.diag,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq (M i t)).symm
  have hint : Integrable (fun ω ↦ (Matrix.sampleCovariance (X ω)).trace) P := by
    simp_rw [htr_sum]
    refine (integrable_finsetSum Finset.univ fun t _ ↦ ?_).const_mul (T : ℝ)⁻¹
    have hsq₀ : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        (multivariateGaussian 0 S) :=
      memLp_one_iff_integrable.mp (memLp_norm_pow_of_isGaussian 2 ENNReal.one_ne_top)
    exact (hX_law t).integrable_comp hsq₀
  refine ⟨hint, ?_⟩
  let scModel : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun Y ↦ (T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)
  have hsc_cont : Continuous (Matrix.sampleCovariance :
      Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
    rw [show (Matrix.sampleCovariance : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun M ↦ (T : ℝ)⁻¹ • (M * Mᵀ) from funext fun M ↦ by simp [Matrix.sampleCovariance_def]]
    fun_prop
  have hmodel_meas : Measurable scModel := by
    dsimp only [scModel]; fun_prop
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    continuous_id.matrix_trace
  calc ∫ ω, (Matrix.sampleCovariance (X ω)).trace ∂P
      = ∫ E, E.trace ∂(P.map fun ω ↦ Matrix.sampleCovariance (X ω)) :=
        (integral_map (hsc_cont.measurable.comp_aemeasurable
          (aemeasurable_of_columns hX_law)) htr_cont.aestronglyMeasurable).symm
    _ = ∫ E, E.trace ∂((TauCeti.Probability.stdGaussianMatrix n T).map scModel) := by
        rw [map_sampleCovariance_gaussian_eq hS hX_indep hX_law]
    _ = ∫ Y, (scModel Y).trace ∂(TauCeti.Probability.stdGaussianMatrix n T) :=
        integral_map hmodel_meas.aemeasurable htr_cont.aestronglyMeasurable
    _ = S.trace := integral_trace_sampleCovariance_gaussian hT hS

/-- **Quantitative `O(T⁻²)` Stein bias bound** (`main.tex`, line 601):
combining `integral_empAuxH_eq` with `[FloRomain1, Lem. B.2]` (`norm_trace_mul_posSemidef_le`)
and `E[\mathrm{Tr}(E)] = \mathrm{Tr}(S)` yields
`‖E[H] - E[L] - E[L H]‖ ≤ T⁻² |Im z|⁻² ‖S‖ \mathrm{Tr}(S)`. -/
theorem norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n T : ℕ} (hT : 0 < T) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t))
      (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ ω, empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P -
        ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z ∂P -
        ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z *
          empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P‖ ≤
      (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 2 * ‖S‖ * S.trace := by
  let S_ℂ : Matrix (Fin n) (Fin n) ℂ := S.map Complex.ofReal
  let ψ₂ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦
    (empResolvent (Matrix.sampleCovariance M) z * S_ℂ *
      empResolvent (Matrix.sampleCovariance M) z *
      (Matrix.sampleCovariance M).map Complex.ofReal).trace
  have hdiff :
      ∫ ω, empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P -
          ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z ∂P -
          ∫ ω, empWeightedL T (Matrix.sampleCovariance (X ω)) S z *
            empAuxH T (Matrix.sampleCovariance (X ω)) z ∂P =
        ((T : ℂ) ^ 2)⁻¹ * ∫ ω, ψ₂ (X ω) ∂P := by
    rw [integral_empAuxH_eq hT hS hX_indep hX_law hz]
    dsimp only [ψ₂, S_ℂ]
    ring
  obtain ⟨hψ₂_cont, hψ₂_bdd⟩ := continuous_and_norm_trace_gsge_le (T := T) S hz
  have hψ₂_int : Integrable (fun ω ↦ ψ₂ (X ω)) P :=
    (integrable_and_integral_eq_pi_of_bounded hX_indep hX_law (ψ := ψ₂) hψ₂_cont hψ₂_bdd).1
  obtain ⟨htr_int, htr_eq⟩ :=
    integrable_and_integral_trace_sampleCovariance_eq hT hS hX_indep hX_law
  have hpt (ω : Ω) :
      ‖ψ₂ (X ω)‖ ≤ (|z.im|⁻¹ ^ 2 * ‖S‖) * (Matrix.sampleCovariance (X ω)).trace := by
    let E := Matrix.sampleCovariance (X ω)
    let G := empResolvent E z
    have hE_psd : E.PosSemidef := Matrix.posSemidef_sampleCovariance (X ω)
    have hG_le : ‖G‖ ≤ |z.im|⁻¹ := norm_empResolvent_le hE_psd.isHermitian hz
    have hS_le : ‖S_ℂ‖ ≤ ‖S‖ := l2_opNorm_map_ofReal_le S
    have hGSG_le : ‖G * S_ℂ * G‖ ≤ |z.im|⁻¹ ^ 2 * ‖S‖ := by
      calc ‖G * S_ℂ * G‖
          ≤ ‖G * S_ℂ‖ * ‖G‖ := norm_mul_le _ _
        _ ≤ (‖G‖ * ‖S_ℂ‖) * ‖G‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ (|z.im|⁻¹ * ‖S‖) * |z.im|⁻¹ := by gcongr
        _ = |z.im|⁻¹ ^ 2 * ‖S‖ := by ring
    exact (norm_trace_mul_posSemidef_le (G * S_ℂ * G) hE_psd).trans
      (mul_le_mul_of_nonneg_right hGSG_le hE_psd.trace_nonneg)
  rw [hdiff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((T : ℝ) ^ 2)⁻¹ * ‖∫ ω, ψ₂ (X ω) ∂P‖
      ≤ ((T : ℝ) ^ 2)⁻¹ * ∫ ω, ‖ψ₂ (X ω)‖ ∂P :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ ((T : ℝ) ^ 2)⁻¹ *
          ∫ ω, (|z.im|⁻¹ ^ 2 * ‖S‖) * (Matrix.sampleCovariance (X ω)).trace ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono hψ₂_int.norm (htr_int.const_mul _) hpt)
          (by positivity)
    _ = ((T : ℝ) ^ 2)⁻¹ * ((|z.im|⁻¹ ^ 2 * ‖S‖) * S.trace) := by
        rw [integral_const_mul, htr_eq]
    _ = (T : ℝ)⁻¹ ^ 2 * |z.im|⁻¹ ^ 2 * ‖S‖ * S.trace := by
        rw [inv_pow]
        ring

end MasterExpectationAndBias

/-! ### 4. Concrete `Fin 2` non-vacuity witness -/

section NonVacuity

private lemma hasLaw_col_stdGaussianMatrix_witness (n T : ℕ) (t : Fin T) :
    HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t))
      (stdGaussian (EuclideanSpace ℝ (Fin n)))
      (TauCeti.Probability.stdGaussianMatrix n T) := by
  refine ⟨(WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply) |>.aemeasurable, ?_⟩
  rw [TauCeti.Probability.stdGaussianMatrix_def,
    TauCeti.Probability.map_col_matrixNormalMeasure 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one t]
  have hz : (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simp [hz, multivariateGaussian_zero_one]

private lemma iIndepFun_cols_mul_cfcSqrt_witness {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t)
      (TauCeti.Probability.stdGaussianMatrix n T) := by
  let cols : Matrix (Fin n) (Fin T) ℝ → (Fin T → EuclideanSpace ℝ (Fin n)) :=
    fun Y t ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i t)
  have hcols_meas : Measurable cols :=
    measurable_pi_iff.mpr fun t ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hindep_std : iIndepFun
      (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) ↦ WithLp.toLp 2 (fun i ↦ Y i t))
      (TauCeti.Probability.stdGaussianMatrix n T) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun t ↦ (hasLaw_col_stdGaussianMatrix_witness n T t).aemeasurable)]
    have hid := map_sqrt_mul_stdGaussianMatrix_eq (n := n) (T := T)
      (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one
      (P := Measure.pi fun _ : Fin T ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))
      (X := matOfCols)
      ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ ↦ WithLp.ofLp) (fun _ ↦ WithLp.measurable_ofLp 2 _))
      (fun t ↦ by
        have hev := MeasureTheory.measurePreserving_eval
          (fun _ : Fin T ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) t
        simpa [matOfCols] using hev.hasLaw)
    have h1 : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
        CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ) * Y) = id := by
      funext Y; simp
    rw [h1, Measure.map_id] at hid
    change (TauCeti.Probability.stdGaussianMatrix n T).map cols = _
    have hcomp_id : cols ∘ matOfCols = id := by funext c; funext t; ext i; rfl
    conv_lhs =>
      rw [← hid, Measure.map_map hcols_meas (continuous_matOfCols n T).measurable,
        hcomp_id, Measure.map_id]
    refine congrArg Measure.pi (funext fun t ↦ ?_)
    rw [(hasLaw_col_stdGaussianMatrix_witness n T t).map_eq, multivariateGaussian_zero_one]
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
  exact hindep_std.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)

private lemma hasLaw_cols_mul_cfcSqrt_witness {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin T) :
    HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t))
      (multivariateGaussian 0 S) (TauCeti.Probability.stdGaussianMatrix n T) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hL_law : HasLaw L (multivariateGaussian 0 S) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨L.continuous.measurable.aemeasurable,
      (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm⟩
  have hcomp : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t)) =
      L ∘ (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ Y i t)) := by
    funext Y; ext i
    simp [L, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcomp]
  exact hL_law.comp (hasLaw_col_stdGaussianMatrix_witness n T t)

/-- **Concrete `Fin 2` non-vacuity witness** (`n = 2`, `T = 2`, `z = i`) on a non-diagonal
positive-semidefinite covariance `S = A * Aᵀ` (`S 0 1 = 3 ≠ 0`, `\mathrm{Tr}(S) = 7`) and
`X Y = CFC.sqrt S * Y` under `stdGaussianMatrix 2 2`: instantiates `integral_empAuxH_eq` and
`norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le`. -/
theorem stein_resolvent_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then 1 else 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := A * Aᵀ
    let X : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Y ↦ CFC.sqrt S * Y
    let P := TauCeti.Probability.stdGaussianMatrix 2 2
    S.PosSemidef ∧ S 0 1 ≠ 0 ∧ S.trace = 7 ∧
      ∫ Y, empAuxH 2 (Matrix.sampleCovariance (X Y)) Complex.I ∂P =
        ∫ Y, empWeightedL 2 (Matrix.sampleCovariance (X Y)) S Complex.I ∂P +
        ((2 : ℂ) ^ 2)⁻¹ * ∫ Y, (empResolvent (Matrix.sampleCovariance (X Y)) Complex.I *
          S.map Complex.ofReal * empResolvent (Matrix.sampleCovariance (X Y)) Complex.I *
          (Matrix.sampleCovariance (X Y)).map Complex.ofReal).trace ∂P +
        ∫ Y, empWeightedL 2 (Matrix.sampleCovariance (X Y)) S Complex.I *
          empAuxH 2 (Matrix.sampleCovariance (X Y)) Complex.I ∂P ∧
      ‖∫ Y, empAuxH 2 (Matrix.sampleCovariance (X Y)) Complex.I ∂P -
          ∫ Y, empWeightedL 2 (Matrix.sampleCovariance (X Y)) S Complex.I ∂P -
          ∫ Y, empWeightedL 2 (Matrix.sampleCovariance (X Y)) S Complex.I *
            empAuxH 2 (Matrix.sampleCovariance (X Y)) Complex.I ∂P‖ ≤
        (7 / 4 : ℝ) * ‖S‖ := by
  intro A S X P
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hS_01 : S 0 1 ≠ 0 := by
    have hval : S 0 1 = 3 := by simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hval]; norm_num
  have hS_tr : S.trace = 7 := by
    simp [S, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hT : 0 < (2 : ℕ) := by norm_num
  have hz : Complex.I.im ≠ 0 := by simp
  have hindep := iIndepFun_cols_mul_cfcSqrt_witness S (T := 2)
  have hlaw := hasLaw_cols_mul_cfcSqrt_witness S (T := 2)
  refine ⟨hS_psd, hS_01, hS_tr, integral_empAuxH_eq hT hS_psd hindep hlaw hz,
    (norm_integral_empAuxH_sub_empWeightedL_sub_integral_mul_le
      hT hS_psd hindep hlaw hz).trans_eq ?_⟩
  rw [hS_tr]; simp [Complex.I_im]; ring

end NonVacuity

end Papers.arxiv_2201_05690

end
