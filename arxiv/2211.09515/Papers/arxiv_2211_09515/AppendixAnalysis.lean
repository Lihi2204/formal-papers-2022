module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Appendix Analysis: Matrix Exponential Spectral Bounds, M-Test, and Parametric Integrals

Formalizes the analytic lemmas in the Appendix of Allen G. Hart, *"Generalised Synchronisations,
Embeddings, and Approximations for Continuous Time Reservoir Computers"* (`arXiv:2211.09515`),
together with parametric improper integral differentiation needed in the linear reservoir theory.

## Main declarations

- `isHermitian_exp_smul`, `isHermitian_exp_neg_smul`, `posDef_exp_smul`, `posDef_exp_neg_smul`:
  Hermiticity and positive definiteness of `NormedSpace.exp (t • A)` for real symmetric `A`.
- `eig_lemma_maxEigenvalue`, `eig_lemma_l2_opNorm`, `norm_exp_neg_smul_toEuclideanLin_le`:
  repaired spectral decay identities `λ_max(e^{-tA}) = ‖e^{-tA}‖ = e^{-t λ_min(A)}` for `t ≥ 0`.
- `integrableOn_exp_neg_mul_Ici`, `integral_exp_neg_mul_Ici`,
  `integrableOn_exp_neg_minEigenvalue_Ici`, `integral_exp_neg_minEigenvalue_Ici`:
  exponential integrability and explicit `[0, ∞)` integral identities.
- `continuous_intervalIntegral_of_continuousOn`, `continuous_integral_Ici_of_norm_le`,
  `mTestLemma`: uniform continuity on finite intervals via the tube lemma and Weierstrass
  M-test continuity of improper `[0, ∞)` integrals over arbitrary topological spaces.
- `hasFDerivAt_integral_Ici_of_dominated`, `hasFDerivAt_integral_Ici_of_norm_fderiv_le`,
  `hasFDerivAt_integral_Ici_of_continuousOn_fderiv_le`: differentiation under `[0, ∞)` integrals.

## Source correspondence

- `elsarticle-template-num.tex`, Lemma 8.3
  (lines 1150–1161): `mTestLemma` (via `continuous_intervalIntegral_of_continuousOn` and
  `continuous_integral_Ici_of_norm_le`).
- `elsarticle-template-num.tex`, Lemma 8.4
  (lines 1181–1187): `eig_lemma_maxEigenvalue`, `eig_lemma_l2_opNorm`,
  `norm_exp_neg_smul_toEuclideanLin_le`.
- `elsarticle-template-num.tex`, Sections 4.1–4.2 and 7
  (lines 558–595, 641–792, 998–1072): exponential integrals and `[0, ∞)` Leibniz rule.

## Formalization notes

- In Lemma 8.4 (`elsarticle-template-num.tex:1181-1187`), the appendix statement
  and proof omit the minus sign in the exponent, writing
  `\sigma[e^{-At}]_{\max} = e^{\sigma[A]_{\min} t}` instead of `e^{-\sigma[A]_{\min} t}`;
  the main text at lines `577`, `588`, and `676` uses the decaying bound
  `e^{-\sigma[A]_{\min} \tau}`. `eig_lemma_maxEigenvalue` and `eig_lemma_l2_opNorm` formalize
  the corrected formula `Real.exp (-t * hA.minEigenvalue)` for `0 ≤ t`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2211_09515

/-! ### Matrix Exponential Spectral Bounds and Exponential Integrals -/

section MatrixExpSpectral

private lemma exp_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Real.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  have hhas : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • v ^ k) (fun i ↦ Real.exp (v i)) :=
    Pi.hasSum.mpr fun i ↦ by
      simpa only [Pi.smul_apply, Pi.pow_apply, Real.exp_eq_exp_ℝ] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (v i)
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hhas.tsum_eq

private lemma exp_smul_spectral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • A) =
      (hA.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (t * hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self _)
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U⁻¹ := by
    have hs := hA.spectral_theorem
    simpa [U, hU_inv, Unitary.conjStarAlgAut_apply] using hs
  have hsmul : t • A = U * Matrix.diagonal (fun i ↦ t * hA.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_conj U _ hU_unit, exp_diagonal_real, hU_inv]

/-- For a real symmetric matrix `A`, `NormedSpace.exp (t • A)` is symmetric (`IsHermitian`). -/
theorem isHermitian_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (t • A)).IsHermitian :=
  Matrix.IsHermitian.exp (IsSelfAdjoint.smul (IsSelfAdjoint.all t) hA)

/-- For a real symmetric matrix `A`, `NormedSpace.exp ((-t) • A)` is symmetric. -/
theorem isHermitian_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-t) • A)).IsHermitian :=
  isHermitian_exp_smul hA (-t)

/-- For a real symmetric matrix `A` and any `t : ℝ`, `NormedSpace.exp (t • A)` is positive
definite. -/
theorem posDef_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (t • A)).PosDef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [exp_smul_spectral_eq hA t]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix n n ℝ) := Unitary.isUnit_coe
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ Real.exp_pos _)

/-- For a real symmetric matrix `A` and any `t : ℝ`, `NormedSpace.exp ((-t) • A)` is positive
definite. -/
theorem posDef_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-t) • A)).PosDef :=
  posDef_exp_smul hA (-t)

private lemma l2_opNorm_exp_neg_smul_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A)‖ = Real.exp (-t * hA.minEigenvalue) := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ Real.exp (-t * hA.eigenvalues i)
  let D : Matrix n n ℝ := Matrix.diagonal d
  have hU_mul : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_norm : ‖U‖ = 1 := by
    have hsq : ‖U‖ * ‖U‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU_mul]
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le) ?_
      obtain ⟨i⟩ := ‹Nonempty n›
      simpa only [norm_one] using norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) i
    nlinarith [norm_nonneg U]
  have hUs_norm : ‖star U‖ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hU_norm
  have hspec : NormedSpace.exp ((-t) • A) = U * D * star U := by
    simpa [U, D, d] using exp_smul_spectral_eq hA (-t)
  have hnorm_eq_D : ‖NormedSpace.exp ((-t) • A)‖ = ‖D‖ := by
    refine le_antisymm ?_ ?_
    · rw [hspec]
      calc ‖U * D * star U‖
        _ ≤ ‖U * D‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖D‖) * ‖star U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖D‖ := by rw [hU_norm, hUs_norm, one_mul, mul_one]
    · have hD_conj : D = star U * NormedSpace.exp ((-t) • A) * U := by
        rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        have h1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
        rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      calc ‖D‖
        _ = ‖star U * NormedSpace.exp ((-t) • A) * U‖ := by rw [← hD_conj]
        _ ≤ ‖star U * NormedSpace.exp ((-t) • A)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖star U‖ * ‖NormedSpace.exp ((-t) • A)‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖NormedSpace.exp ((-t) • A)‖ := by rw [hUs_norm, hU_norm, one_mul, mul_one]
  rw [hnorm_eq_D, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [hA.minEigenvalue_le_eigenvalues i])
  · obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    calc Real.exp (-t * hA.minEigenvalue)
      _ = ‖d i₀‖ := by simp only [d, hi₀, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ ‖d‖ := norm_le_pi_norm d i₀

/-- **Repaired eigenvalue bound (Lemma 8.4)**: for any real symmetric matrix `A` on a
nonempty finite index type and `0 ≤ t`, the largest eigenvalue of `NormedSpace.exp ((-t) • A)`
is `Real.exp (-t * hA.minEigenvalue)`. -/
theorem eig_lemma_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (posDef_exp_neg_smul hA t).isHermitian.maxEigenvalue = Real.exp (-t * hA.minEigenvalue) := by
  rw [← (posDef_exp_neg_smul hA t).posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact l2_opNorm_exp_neg_smul_eq hA ht

/-- **Spectral operator-norm decay**: for any real symmetric matrix `A` on a nonempty finite index
type and `0 ≤ t`, `‖NormedSpace.exp ((-t) • A)‖ = Real.exp (-t * hA.minEigenvalue)`. -/
theorem eig_lemma_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • A)‖ = Real.exp (-t * hA.minEigenvalue) :=
  l2_opNorm_exp_neg_smul_eq hA ht

/-- **Euclidean vector decay bound**: for real symmetric `A`, `0 ≤ t`, and
`v : EuclideanSpace ℝ n`,
`‖(NormedSpace.exp ((-t) • A)).toEuclideanLin v‖ ≤ Real.exp (-t * hA.minEigenvalue) * ‖v‖`. -/
theorem norm_exp_neg_smul_toEuclideanLin_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (v : EuclideanSpace ℝ n) :
    ‖(NormedSpace.exp ((-t) • A)).toEuclideanLin v‖ ≤
      Real.exp (-t * hA.minEigenvalue) * ‖v‖ := by
  rw [← eig_lemma_l2_opNorm hA ht, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • A))).le_opNorm v

/-- Continuity of `t ↦ NormedSpace.exp ((-t) • A)` for the L2 operator topology. -/
theorem continuous_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous (fun t : ℝ ↦ NormedSpace.exp ((-t) • A)) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg

/-- For `σ > 0`, `τ ↦ Real.exp (-σ * τ)` is integrable on `Set.Ici 0`. -/
theorem integrableOn_exp_neg_mul_Ici {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-σ * τ)) (Set.Ici 0) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0)

/-- For `σ > 0`, `τ ↦ Real.exp (-τ * σ)` is integrable on `Set.Ici 0`. -/
theorem integrableOn_exp_neg_mul_Ici' {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ * σ)) (Set.Ici 0) := by
  have h_eq : (fun τ : ℝ ↦ Real.exp (-τ * σ)) = fun τ : ℝ ↦ Real.exp (-σ * τ) := by
    ext τ; congr 1; ring
  rw [h_eq]
  exact integrableOn_exp_neg_mul_Ici hσ

/-- For `σ > 0`, `∫ τ in Set.Ici 0, Real.exp (-σ * τ) = σ⁻¹`. -/
theorem integral_exp_neg_mul_Ici {σ : ℝ} (hσ : 0 < σ) :
    ∫ τ in Set.Ici (0 : ℝ), Real.exp (-σ * τ) = σ⁻¹ := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- For `σ > 0`, `∫ τ in Set.Ici 0, Real.exp (-τ * σ) = σ⁻¹`. -/
theorem integral_exp_neg_mul_Ici' {σ : ℝ} (hσ : 0 < σ) :
    ∫ τ in Set.Ici (0 : ℝ), Real.exp (-τ * σ) = σ⁻¹ := by
  have h_eq : (fun τ : ℝ ↦ Real.exp (-τ * σ)) = fun τ : ℝ ↦ Real.exp (-σ * τ) := by
    ext τ; congr 1; ring
  rw [h_eq]
  exact integral_exp_neg_mul_Ici hσ

/-- For positive definite `A`, `τ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue)` is integrable
on `Set.Ici 0`. -/
theorem integrableOn_exp_neg_minEigenvalue_Ici {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue)) (Set.Ici 0) :=
  integrableOn_exp_neg_mul_Ici' hA.minEigenvalue_pos

/-- For positive definite `A`,
`∫ τ in Set.Ici 0, Real.exp (-τ * hA.isHermitian.minEigenvalue) = λ_min(A)⁻¹`. -/
theorem integral_exp_neg_minEigenvalue_Ici {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∫ τ in Set.Ici (0 : ℝ), Real.exp (-τ * hA.isHermitian.minEigenvalue) =
      hA.isHermitian.minEigenvalue⁻¹ :=
  integral_exp_neg_mul_Ici' hA.minEigenvalue_pos

/-- For positive definite `A`, `τ ↦ NormedSpace.exp ((-τ) • A)` is integrable on `Set.Ici 0`. -/
theorem integrableOn_exp_neg_smul_Ici {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    IntegrableOn (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A)) (Set.Ici 0) := by
  refine (integrableOn_exp_neg_minEigenvalue_Ici hA).mono'
    (continuous_exp_neg_smul A).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  rw [eig_lemma_l2_opNorm hA.isHermitian hτ]

end MatrixExpSpectral

/-! ### Tube Lemma and Weierstrass M-Test for Improper Integrals -/

section MTestLemma

/-- Continuity of parametric finite-interval integrals over an arbitrary topological space `M`
(requiring no first-countability), via the generalized tube lemma on `{m₀} ×ˢ Set.Icc a b`. -/
theorem continuous_intervalIntegral_of_continuousOn
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : M → ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc a b)) :
    Continuous (fun m ↦ ∫ τ in a..b, g m τ) := by
  rw [continuous_iff_continuousAt]
  intro m₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (b - a + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  let Φ : M × ℝ → ℝ := fun p ↦ ‖g p.1 p.2 - g m₀ p.2‖
  have hΦ_cont : ContinuousOn Φ (Set.univ ×ˢ Set.Icc a b) := by
    have hg₀ : ContinuousOn (fun p : M × ℝ ↦ g m₀ p.2) (Set.univ ×ˢ Set.Icc a b) :=
      hg.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦
        ⟨Set.mem_univ _, hp.2⟩
    exact (hg.sub hg₀).norm
  have hΦ_mem : Φ ⁻¹' Set.Iio η ∈ 𝓝ˢ[Set.univ ×ˢ Set.Icc a b] ({m₀} ×ˢ Set.Icc a b) := by
    rw [mem_nhdsSetWithin_iff_forall]
    intro p hp
    have hΦp : Φ p ∈ Set.Iio η := by
      rcases hp with ⟨hm, _⟩
      rw [Set.mem_singleton_iff] at hm
      simpa [Φ, hm] using hη
    exact (hΦ_cont p ⟨Set.mem_univ _, hp.2⟩) (isOpen_Iio.mem_nhds hΦp)
  obtain ⟨u, hu, hu_sub⟩ :=
    generalized_tube_lemma_left isCompact_singleton isCompact_Icc hΦ_mem
  rw [nhdsSetWithin_univ, nhdsSet_singleton] at hu
  filter_upwards [hu] with m hm
  have hint_m : IntervalIntegrable (g m) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hcm : ContinuousOn (g m) (Set.Icc a b) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦
        ⟨Set.mem_univ _, hτ⟩
    exact hcm.integrableOn_Icc
  have hint_m₀ : IntervalIntegrable (g m₀) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hcm₀ : ContinuousOn (g m₀) (Set.Icc a b) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦
        ⟨Set.mem_univ _, hτ⟩
    exact hcm₀.integrableOn_Icc
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_m hint_m₀]
  have hle : ‖∫ τ in a..b, (g m τ - g m₀ τ)‖ ≤ η * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le hab] at hτ
    have hmem : (m, τ) ∈ u ×ˢ Set.Icc a b := ⟨hm, ⟨hτ.1.le, hτ.2⟩⟩
    exact (hu_sub hmem).out.le
  refine hle.trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  calc η * (b - a)
    _ = ε * ((b - a) / (2 * (b - a + 1))) := by simp [η]; ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one ε

/-- **Uniform M-test for `[0, ∞)` integrals (explicit dominating bound)**: if
`g : M → ℝ → E` is jointly continuous on `M × [0, ∞)` and dominated by an integrable function
`b` on `[0, ∞)`, then each `g m` is integrable on `[0, ∞)` and `m ↦ ∫ τ in Set.Ici 0, g m τ`
is continuous on `M` (without first-countability assumptions on `M`). -/
theorem continuous_integral_Ici_of_norm_le
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : M → ℝ → E} {b : ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Ici 0))
    (hb : IntegrableOn b (Set.Ici 0))
    (hbound : ∀ m : M, ∀ τ ∈ Set.Ici (0 : ℝ), ‖g m τ‖ ≤ b τ) :
    (∀ m : M, IntegrableOn (g m) (Set.Ici 0)) ∧
      Continuous (fun m ↦ ∫ τ in Set.Ici 0, g m τ) := by
  have hint : ∀ m : M, IntegrableOn (g m) (Set.Ici 0) := fun m ↦ by
    have hcm : ContinuousOn (g m) (Set.Ici 0) :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦
        ⟨Set.mem_univ _, hτ⟩
    refine hb.mono' (hcm.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    exact hbound m τ hτ
  refine ⟨hint, ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨m₀⟩
  · rw [continuous_iff_isClosed]
    intro s _
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]
    exact isClosed_empty
  let F : ℕ → M → E := fun n m ↦ ∫ τ in (0 : ℝ)..(n : ℝ), g m τ
  let f : M → E := fun m ↦ ∫ τ in Set.Ici 0, g m τ
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦
    continuous_intervalIntegral_of_continuousOn (Nat.cast_nonneg n)
      (hg.mono (Set.prod_mono_right (Set.Icc_subset_Ici_self)))
  have h_unif : TendstoUniformly F f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ ∫ τ in Set.Ici (n : ℝ), b τ) atTop (𝓝 0) :=
      MeasureTheory.tendsto_integral_Ici_zero tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.1 htend).2 ε hε] with n hn m
    have hsub : f m - F n m = ∫ τ in Set.Ici (n : ℝ), g m τ := by
      have h_eq := intervalIntegral.integral_Ici_sub_Ici' (hint m)
        ((hint m).mono_set (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg n)))
      change f m - ∫ τ in Set.Ici (n : ℝ), g m τ = F n m at h_eq
      rw [sub_eq_iff_eq_add] at h_eq ⊢
      rw [h_eq, add_comm]
    rw [dist_eq_norm, hsub]
    have hle_norm : ‖∫ τ in Set.Ici (n : ℝ), g m τ‖ ≤ ∫ τ in Set.Ici (n : ℝ), ‖g m τ‖ :=
      norm_integral_le_integral_norm _
    have hle_b : ∫ τ in Set.Ici (n : ℝ), ‖g m τ‖ ≤ ∫ τ in Set.Ici (n : ℝ), b τ := by
      refine setIntegral_mono_on ((hint m).mono_set (Set.Ici_subset_Ici.mpr
        (Nat.cast_nonneg n))).norm (hb.mono_set (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg n)))
        measurableSet_Ici fun τ hτ ↦ hbound m τ ((Nat.cast_nonneg n).trans hτ)
    exact (hle_norm.trans hle_b).trans_lt hn
  exact h_unif.continuous (Filter.Eventually.of_forall hF_cont).frequently

/-- **Weierstrass M-test for `[0, ∞)` integrals (Lemma 8.3)**: if `M` is any
topological space, `g` is continuous on `M × [0, ∞)`, `‖g m τ‖` is bounded above for each
`τ ≥ 0`, and `τ ↦ ⨆ m : M, ‖g m τ‖` is integrable on `[0, ∞)`, then each `g m` is integrable on
`[0, ∞)` and `m ↦ ∫ τ in Set.Ici 0, g m τ` is continuous on `M`. -/
theorem mTestLemma
    {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : M → ℝ → E}
    (hg : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Ici 0))
    (hbdd : ∀ τ ∈ Set.Ici (0 : ℝ), BddAbove (Set.range (fun m : M ↦ ‖g m τ‖)))
    (hint : IntegrableOn (fun τ : ℝ ↦ ⨆ m : M, ‖g m τ‖) (Set.Ici 0)) :
    (∀ m : M, IntegrableOn (g m) (Set.Ici 0)) ∧
      Continuous (fun m ↦ ∫ τ in Set.Ici 0, g m τ) :=
  continuous_integral_Ici_of_norm_le hg hint fun m τ hτ ↦ le_ciSup (hbdd τ hτ) m

end MTestLemma

/-! ### Parametric Differentiation Under `[0, ∞)` Integrals -/

section ParametricImproperIntegral

/-- Helper for `[0, ∞)` integrability from `AEStronglyMeasurable` and a dominated bound. -/
theorem integrableOn_Ici_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {b : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici 0)))
    (hb_int : IntegrableOn b (Set.Ici 0))
    (h_bound : ∀ τ ∈ Set.Ici (0 : ℝ), ‖f τ‖ ≤ b τ) :
    IntegrableOn f (Set.Ici 0) := by
  refine hb_int.mono' hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  exact h_bound τ hτ

/-- Differentiation under `[0, ∞)` integrals for an explicit family of derivatives `F'`. -/
theorem hasFDerivAt_integral_Ici_of_dominated
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : H → ℝ → E} {F' : H → ℝ → (H →L[ℝ] E)} {b : ℝ → ℝ} {s : Set H} {x₀ : H}
    (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.Ici 0)))
    (hF_int : IntegrableOn (F x₀) (Set.Ici 0))
    (hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.Ici 0)))
    (h_bound : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), ‖F' x τ‖ ≤ b τ)
    (hb_int : IntegrableOn b (Set.Ici 0))
    (h_diff : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), HasFDerivAt (fun y ↦ F y τ) (F' x τ) x) :
    HasFDerivAt (fun x ↦ ∫ τ in Set.Ici 0, F x τ) (∫ τ in Set.Ici 0, F' x₀ τ) x₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas ?_ hb_int ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ x hx
    exact h_bound x hx τ hτ
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ x hx
    exact h_diff x hx τ hτ

/-- Differentiation under `[0, ∞)` integrals using `fderiv` and an integrable dominating bound. -/
theorem hasFDerivAt_integral_Ici_of_norm_fderiv_le
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : H → ℝ → E} {b : ℝ → ℝ} {s : Set H} {x₀ : H}
    (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.Ici 0)))
    (hF_int : IntegrableOn (F x₀) (Set.Ici 0))
    (hF'_meas : AEStronglyMeasurable
      (fun τ ↦ fderiv ℝ (fun y ↦ F y τ) x₀) (volume.restrict (Set.Ici 0)))
    (h_bound : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), ‖fderiv ℝ (fun y ↦ F y τ) x‖ ≤ b τ)
    (hb_int : IntegrableOn b (Set.Ici 0))
    (h_diff : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (fun y ↦ F y τ) x) :
    HasFDerivAt (fun x ↦ ∫ τ in Set.Ici 0, F x τ)
      (∫ τ in Set.Ici 0, fderiv ℝ (fun y ↦ F y τ) x₀) x₀ :=
  hasFDerivAt_integral_Ici_of_dominated hs hF_meas hF_int hF'_meas h_bound hb_int
    fun x hx τ hτ ↦ (h_diff x hx τ hτ).hasFDerivAt

/-- Differentiation under `[0, ∞)` integrals from `ContinuousOn` regularity on `[0, ∞)`. -/
theorem hasFDerivAt_integral_Ici_of_continuousOn_fderiv_le
    {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : H → ℝ → E} {b : ℝ → ℝ} {s : Set H} {x₀ : H}
    (hs : s ∈ 𝓝 x₀)
    (hF_cont : ∀ x ∈ s, ContinuousOn (F x) (Set.Ici 0))
    (hF_int : IntegrableOn (F x₀) (Set.Ici 0))
    (hF'_cont : ContinuousOn (fun τ ↦ fderiv ℝ (fun y ↦ F y τ) x₀) (Set.Ici 0))
    (h_bound : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), ‖fderiv ℝ (fun y ↦ F y τ) x‖ ≤ b τ)
    (hb_int : IntegrableOn b (Set.Ici 0))
    (h_diff : ∀ x ∈ s, ∀ τ ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (fun y ↦ F y τ) x) :
    HasFDerivAt (fun x ↦ ∫ τ in Set.Ici 0, F x τ)
      (∫ τ in Set.Ici 0, fderiv ℝ (fun y ↦ F y τ) x₀) x₀ :=
  hasFDerivAt_integral_Ici_of_norm_fderiv_le hs
    (Filter.Eventually.mono hs fun x hx ↦ (hF_cont x hx).aestronglyMeasurable measurableSet_Ici)
    hF_int (hF'_cont.aestronglyMeasurable measurableSet_Ici) h_bound hb_int h_diff

end ParametricImproperIntegral

end Papers.arxiv_2211_09515
