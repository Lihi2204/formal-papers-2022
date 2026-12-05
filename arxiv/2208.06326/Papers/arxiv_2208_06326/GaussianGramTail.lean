module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.AncillaryNorms
public import Papers.arxiv_2208_06326.GeneralizedMatrixBeta

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Chi-Squared Concentration, Gaussian Gram Eigenvalues, and the `Ω_ν` Event

This module proves non-asymptotic probabilistic tail bounds on standard Gaussian Euclidean norms
and standard Gaussian design Gram matrices (`stdGaussianMatrix n p`), establishing positive
definiteness almost surely, upper singular-value tails, small-ball lower singular-value tails, and
the `Ω_ν` operator-norm product event used in Section 5 of Gao and Wang (`arXiv:2208.06326v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06326.measureReal_abs_norm_sq_sub_stdGaussian_ge_le`,
  `Papers.arxiv_2208_06326.measureReal_norm_sq_stdGaussian_ge_le_quarter`,
  `Papers.arxiv_2208_06326.measureReal_norm_sq_stdGaussian_ge_le`,
  `Papers.arxiv_2208_06326.measureReal_norm_sq_stdGaussian_le_le`: two-sided concentration,
  upper tails, and small-ball lower tail for `‖g ω‖ ^ 2` under `stdGaussian`.
* `Papers.arxiv_2208_06326.hasLaw_toEuclideanLin_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.hasLaw_submatrix_rows_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.ae_posDef_gram_stdGaussianMatrix`: unit-vector projections,
  row-submatrix Gaussianity, and almost-sure Gram positive definiteness.
* `Papers.arxiv_2208_06326.measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le`,
  `Papers.arxiv_2208_06326.exists_gram_inv_and_omegaNu_bound`: Gaussian Gram spectral-norm
  tail bound and high-probability `Ω_ν` operator-norm event (`cpreg.tex:882-893`).

## Source correspondence

* `cpreg.tex`:
  * Lines 882–893 (`\Omega_\nu` in `\label{Prop:WtWz}`):
    `measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le`,
    `exists_gram_inv_and_omegaNu_bound`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Chi-Squared and Standard Gaussian Norm Concentration -/

private theorem neg_log_one_sub_sub_le_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + x + Real.log (1 - x)
  suffices h0 : 0 ≤ f u by dsimp [f] at h0; linarith
  have hderiv : ∀ x < (1 : ℝ), HasDerivAt f (x * (1 - 2 * x) / (1 - x)) x := fun x hx ↦ by
    have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd2 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hd3 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1
    convert (hd1.fun_add hd2).fun_add hd3 using 1; field_simp [h1]; ring
  rcases le_or_gt u 0 with hu0 | hu0
  · have hant : AntitoneOn f (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun x hx ↦ (hderiv x (lt_of_le_of_lt hx zero_lt_one)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (lt_of_le_of_lt (interior_subset hx) zero_lt_one)).hasDerivWithinAt)
        (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (interior_subset hx)
            (by linarith [show x ≤ 0 from interior_subset hx]))
          (by linarith [show x ≤ 0 from interior_subset hx]))
    exact (show f 0 = 0 by simp [f]) ▸ hant hu0 (mem_Iic.mpr le_rfl) hu0
  · have hmono : MonotoneOn f (Icc 0 (1 / 2)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
        (fun x hx ↦ (hderiv x (by linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (by linarith [(interior_subset hx).2])).hasDerivWithinAt)
        (fun x hx ↦ div_nonneg
          (mul_nonneg (interior_subset hx).1 (by linarith [(interior_subset hx).2]))
          (by linarith [(interior_subset hx).2]))
    exact (show f 0 = 0 by simp [f]) ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu⟩ hu0.le

private theorem integrable_and_mgf_norm_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun ω ↦ Real.exp (t * ‖g ω‖ ^ 2)) μ ∧
      mgf (fun ω ↦ ‖g ω‖ ^ 2) μ t = (1 - 2 * t) ^ (-((m : ℝ) / 2)) := by
  have hlaw : HasLaw (fun ω ↦ ‖g ω‖ ^ 2) (chiSquaredMeasure (m : ℝ)) μ := by
    simpa [finrank_euclideanSpace_fin] using hg.norm_sq_stdGaussian
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hint_id : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure (m : ℝ)) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure (m : ℝ)) := by
      rw [integrableExpSet_id_chiSquaredMeasure hm_pos]; exact ht
    simpa [integrableExpSet] using hmem
  have hint : Integrable (fun ω ↦ Real.exp (t * ‖g ω‖ ^ 2)) μ := by
    rw [← hlaw.map_eq] at hint_id
    exact (integrable_map_measure hint_id.aestronglyMeasurable hlaw.aemeasurable).mp hint_id
  refine ⟨hint, ?_⟩
  rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq,
    mgf_id_chiSquaredMeasure hm_pos.le (by linarith)]

private theorem measureReal_norm_sq_stdGaussian_ge_le_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) {s a : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    μ.real {ω | a ≤ ‖g ω‖ ^ 2} ≤ Real.exp (-s * a) * (1 - 2 * s) ^ (-((m : ℝ) / 2)) := by
  have : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  obtain ⟨hint, hmgf⟩ := integrable_and_mgf_norm_sq_stdGaussian hm hg hs
  exact (measure_ge_le_exp_mul_mgf a hs0 hint).trans_eq (by rw [hmgf])

/-- Two-sided concentration of `‖g ω‖ ^ 2` around `m` for `g ~ N(0, I_m)` and `0 ≤ ε ≤ 1`. -/
theorem measureReal_abs_norm_sq_sub_stdGaussian_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | (m : ℝ) * ε ≤ |‖g ω‖ ^ 2 - (m : ℝ)|} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
  have : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ‖g ω‖ ^ 2 - (m : ℝ)
  have hcgf : ∀ s : ℝ, s ≤ 1 / 4 →
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        mgf Y μ s ≤ Real.exp (2 * (m : ℝ) * s ^ 2) := fun s hs ↦ by
    obtain ⟨hint, hmgf⟩ := integrable_and_mgf_norm_sq_stdGaussian hm hg (t := s) (by linarith)
    have hrew : (fun ω ↦ Real.exp (s * Y ω)) =
        fun ω ↦ Real.exp (-s * (m : ℝ)) * Real.exp (s * ‖g ω‖ ^ 2) := by
      funext ω; dsimp [Y]; rw [← Real.exp_add]; congr 1; ring
    refine ⟨hrew ▸ hint.const_mul _, ?_⟩
    have hm_val : mgf Y μ s = Real.exp (-s * (m : ℝ)) * (1 - 2 * s) ^ (-((m : ℝ) / 2)) := by
      simp only [mgf, hrew, integral_const_mul]; rw [← mgf, hmgf]
    rw [hm_val, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have := neg_log_one_sub_sub_le_sq (u := 2 * s) (by linarith)
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
  let s₀ : ℝ := ε / 4
  obtain ⟨hint_pos, hmgf_pos⟩ := hcgf s₀ (by dsimp [s₀]; linarith)
  obtain ⟨hint_neg, hmgf_neg⟩ := hcgf (-s₀) (by dsimp [s₀]; linarith)
  have hup : μ.real {ω | (m : ℝ) * ε ≤ Y ω} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 8) :=
    (measure_ge_le_exp_mul_mgf ((m : ℝ) * ε) (by positivity) hint_pos).trans
      ((mul_le_mul_of_nonneg_left hmgf_pos (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; dsimp [s₀]; ring))
  have hlow : μ.real {ω | (m : ℝ) * ε ≤ -Y ω} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by
    have hint_neg' : Integrable (fun ω ↦ Real.exp (s₀ * (-Y ω))) μ := by
      simpa [mul_neg] using hint_neg
    have hmgf_neg' : mgf (fun ω ↦ -Y ω) μ s₀ = mgf Y μ (-s₀) := by simp [mgf, mul_neg]
    calc μ.real {ω | (m : ℝ) * ε ≤ -Y ω}
        ≤ Real.exp (-s₀ * ((m : ℝ) * ε)) * mgf (fun ω ↦ -Y ω) μ s₀ :=
          measure_ge_le_exp_mul_mgf ((m : ℝ) * ε) (by positivity) hint_neg'
      _ ≤ Real.exp (-s₀ * ((m : ℝ) * ε)) * Real.exp (2 * (m : ℝ) * (-s₀) ^ 2) := by
          rw [hmgf_neg']; exact mul_le_mul_of_nonneg_left hmgf_neg (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) * ε ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; dsimp [s₀]; ring
  exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hup hlow).trans_eq (by ring))


/-- Sharper upper tail bound `ℙ(‖g ω‖ ^ 2 ≥ 2 m + u) ≤ exp(-u / 4)` for `g ~ N(0, I_m)` and
`u : ℝ`. -/
theorem measureReal_norm_sq_stdGaussian_ge_le_quarter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) (u : ℝ) :
    μ.real {ω | 2 * (m : ℝ) + u ≤ ‖g ω‖ ^ 2} ≤ Real.exp (-u / 4) := by
  have h1 := measureReal_norm_sq_stdGaussian_ge_le_mgf hm hg
    (s := 1 / 4) (a := 2 * (m : ℝ) + u) (by norm_num) (by norm_num)
  have h2_le : (1 - 2 * (1 / 4 : ℝ)) ^ (-((m : ℝ) / 2)) ≤ Real.exp ((m : ℝ) / 2) := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg,
      show Real.exp ((m : ℝ) / 2) = (Real.exp 1) ^ ((m : ℝ) / 2) by rw [← Real.exp_mul, one_mul]]
    exact Real.rpow_le_rpow zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
  calc μ.real {ω | 2 * (m : ℝ) + u ≤ ‖g ω‖ ^ 2}
      ≤ Real.exp (-(1 / 4) * (2 * (m : ℝ) + u)) * Real.exp ((m : ℝ) / 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2_le (Real.exp_nonneg _))
    _ = Real.exp (-u / 4) := by rw [← Real.exp_add]; congr 1; ring

/-- Upper tail bound `ℙ(‖g ω‖ ^ 2 ≥ 2 m + u) ≤ exp(-u / 8)` for `g ~ N(0, I_m)` and `u ≥ 0`. -/
theorem measureReal_norm_sq_stdGaussian_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 2 * (m : ℝ) + u ≤ ‖g ω‖ ^ 2} ≤ Real.exp (-u / 8) := by
  have h1 := measureReal_norm_sq_stdGaussian_ge_le_mgf hm hg
    (s := 1 / 4) (a := 2 * (m : ℝ) + u) (by norm_num) (by norm_num)
  have h2_le : (1 - 2 * (1 / 4 : ℝ)) ^ (-((m : ℝ) / 2)) ≤ Real.exp ((m : ℝ) / 2) := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg,
      show Real.exp ((m : ℝ) / 2) = (Real.exp 1) ^ ((m : ℝ) / 2) by rw [← Real.exp_mul, one_mul]]
    exact Real.rpow_le_rpow zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
  calc μ.real {ω | 2 * (m : ℝ) + u ≤ ‖g ω‖ ^ 2}
      ≤ Real.exp (-(1 / 4) * (2 * (m : ℝ) + u)) * Real.exp ((m : ℝ) / 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2_le (Real.exp_nonneg _))
    _ = Real.exp (-u / 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-u / 8) := Real.exp_le_exp.mpr (by linarith)

/-- Small-ball lower tail `ℙ(‖g ω‖ ^ 2 ≤ δ m) ≤ (e δ)^{m / 2}` for `g ~ N(0, I_m)` and
`0 < δ ≤ 1`. -/
theorem measureReal_norm_sq_stdGaussian_le_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {g : Ω → EuclideanSpace ℝ (Fin m)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin m))) μ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ‖g ω‖ ^ 2 ≤ δ * (m : ℝ)} ≤ (Real.exp 1 * δ) ^ ((m : ℝ) / 2) := by
  have : IsProbabilityMeasure μ := hg.isProbabilityMeasure
  let s : ℝ := -(1 - δ) / (2 * δ)
  have hs_nonpos : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨hint, hmgf⟩ := integrable_and_mgf_norm_sq_stdGaussian hm hg
    (t := s) (lt_of_le_of_lt hs_nonpos (by norm_num))
  have hrpow : (1 - 2 * s) ^ (-((m : ℝ) / 2)) = δ ^ ((m : ℝ) / 2) := by
    rw [show 1 - 2 * s = δ⁻¹ by dsimp [s]; field_simp [hδ0.ne']; ring,
      Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le, neg_neg]
  have hexp : Real.exp (-s * (δ * (m : ℝ))) ≤ (Real.exp 1) ^ ((m : ℝ) / 2) := by
    rw [← Real.exp_mul, one_mul,
      show -s * (δ * (m : ℝ)) = (1 - δ) * (m : ℝ) / 2 by dsimp [s]; field_simp [hδ0.ne']]
    exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
  calc μ.real {ω | ‖g ω‖ ^ 2 ≤ δ * (m : ℝ)}
      ≤ Real.exp (-s * (δ * (m : ℝ))) * mgf (fun ω ↦ ‖g ω‖ ^ 2) μ s :=
        measure_le_le_exp_mul_mgf (δ * (m : ℝ)) hs_nonpos hint
    _ = Real.exp (-s * (δ * (m : ℝ))) * δ ^ ((m : ℝ) / 2) := by rw [hmgf, hrpow]
    _ ≤ (Real.exp 1) ^ ((m : ℝ) / 2) * δ ^ ((m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hδ0.le _)
    _ = (Real.exp 1 * δ) ^ ((m : ℝ) / 2) := (Real.mul_rpow (Real.exp_nonneg 1) hδ0.le).symm

/-! ### 2. Gaussian Gram Spectral Norm and the `Ω_ν` Operator-Norm Event -/

/-- Image of a deterministic unit vector `u` under `G ~ stdGaussianMatrix m p` has law
`stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem hasLaw_toEuclideanLin_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m p : ℕ} {G : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hG : HasLaw G (stdGaussianMatrix m p) μ) {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ (G ω).toEuclideanLin u) (stdGaussian (EuclideanSpace ℝ (Fin m))) μ := by
  let uMat : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j
  have hu_orth : uMatᵀ * uMat = 1 := by
    ext a b; fin_cases a; fin_cases b
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [uMat, Matrix.mul_apply, Real.norm_eq_abs, sq] using h1
  have hmp_R := measurePreserving_mul_right_stdGaussianMatrix (m := m) hu_orth
  let col0 : Matrix (Fin m) (Fin 1) ℝ → EuclideanSpace ℝ (Fin m) :=
    fun M ↦ WithLp.toLp 2 fun i ↦ M i 0
  have hcol0_meas : Measurable col0 := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := 0))
  have hcol0_map : (stdGaussianMatrix m 1).map col0 = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    simpa [col0, stdGaussianMatrix_def, Matrix.one_apply,
      show (WithLp.toLp 2 fun _ : Fin m ↦ (0 : ℝ)) = 0 from rfl,
      multivariateGaussian_zero_one] using map_col_matrixNormalMeasure 0
        (Matrix.PosSemidef.one (n := Fin m)) (Matrix.PosSemidef.one (n := Fin 1)) (0 : Fin 1)
  have hcomp : (fun ω ↦ (G ω).toEuclideanLin u) =
      (col0 ∘ fun M : Matrix (Fin m) (Fin p) ℝ ↦ M * uMat) ∘ G := by
    funext ω; ext i; simp [col0, uMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨(hcomp ▸ (hcol0_meas.comp hmp_R.measurable).comp_aemeasurable hG.aemeasurable), ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (hcol0_meas.comp hmp_R.measurable).aemeasurable
    hG.aemeasurable, hG.map_eq, ← Measure.map_map hcol0_meas hmp_R.measurable, hmp_R.map_eq,
    hcol0_map]

private theorem spectralNorm_le_two_mul_of_isCover_half {m p : ℕ} (G : Matrix (Fin m) (Fin p) ℝ)
    {N : Finset (EuclideanSpace ℝ (Fin p))}
    (hcov : IsCover (1 / 2 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin p)) 1) N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ N, ‖G.toEuclideanLin u‖ ≤ M) :
    Matrix.spectralNorm G ≤ 2 * M := by
  let L := G.toEuclideanLin.toContinuousLinearMap
  rw [Matrix.spectralNorm_def G]
  suffices hhalf : ‖L‖ ≤ M + (1 / 2 : ℝ) * ‖L‖ by linarith
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let x₀ : EuclideanSpace ℝ (Fin p) := ‖x‖⁻¹ • x
    have hx₀_sph : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn,
        inv_mul_cancel₀ hxn.ne']
    obtain ⟨u, huN, hdist⟩ := hcov.exists_norm_sub_le hx₀_sph
    have hx₀_le : ‖L x₀‖ ≤ M + (1 / 2 : ℝ) * ‖L‖ := by
      calc ‖L x₀‖ = ‖L u + L (x₀ - u)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖L u‖ + ‖L (x₀ - u)‖ := norm_add_le _ _
        _ ≤ M + ‖L‖ * ‖x₀ - u‖ := add_le_add (hM u (Finset.mem_coe.mp huN)) (L.le_opNorm _)
        _ ≤ M + (1 / 2 : ℝ) * ‖L‖ := by
            linarith [mul_le_mul_of_nonneg_left (show ‖x₀ - u‖ ≤ 1 / 2 by simpa using hdist)
              (norm_nonneg L)]
    calc ‖L x‖ = ‖x‖ * ‖L x₀‖ := by
          conv_lhs => rw [show x = ‖x‖ • x₀ by
            dsimp [x₀]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
      _ ≤ (M + (1 / 2 : ℝ) * ‖L‖) * ‖x‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx₀_le hxn.le

/-- Non-asymptotic upper tail bound on `Matrix.spectralNorm ((G ω)ᵀ * G ω)` for
`G ~ stdGaussianMatrix m p` (`1 ≤ m`, `1 ≤ p`). -/
theorem measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) {G : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hG : HasLaw G (stdGaussianMatrix m p) μ) :
    μ.real {ω | 32 * ((m : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm ((G ω)ᵀ * G ω)} ≤
      Real.exp (-((m : ℝ) + (p : ℝ))) := by
  classical
  have : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  obtain ⟨N, hN_sph, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace p (η := (1 / 2 : ℝ≥0))
      (by norm_num)
  have hN_ne : N.Nonempty := by
    obtain ⟨u, huN, _⟩ := hN_cov.exists_norm_sub_le
      (show (EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)) ∈ sphere 0 1 by simp)
    exact ⟨u, Finset.mem_coe.mp huN⟩
  let A : ℝ := 8 * ((m : ℝ) + (p : ℝ))
  have hsub : {ω | 32 * ((m : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm ((G ω)ᵀ * G ω)} ⊆
      ⋃ u ∈ N, {ω | A ≤ ‖(G ω).toEuclideanLin u‖ ^ 2} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    obtain ⟨u₀, hu₀N, hu₀_eq⟩ := Finset.exists_mem_eq_sup' hN_ne fun u ↦ ‖(G ω).toEuclideanLin u‖
    have hspec := spectralNorm_le_two_mul_of_isCover_half (G ω) hN_cov
      (hu₀_eq.symm ▸ norm_nonneg _)
      fun u hu ↦ Finset.le_sup' (f := fun v ↦ ‖(G ω).toEuclideanLin v‖) hu
    have hM_sq : (N.sup' hN_ne fun u ↦ ‖(G ω).toEuclideanLin u‖) ^ 2 < A :=
      hu₀_eq.symm ▸ hnot u₀ hu₀N
    have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hspec 2
    rw [← Matrix.spectralNorm_transpose_mul_self] at hsq
    dsimp [A] at hM_sq; linarith [show 32 * ((m : ℝ) + (p : ℝ)) ≤ _ from hω]
  have hpt : ∀ u ∈ N, μ.real {ω | A ≤ ‖(G ω).toEuclideanLin u‖ ^ 2} ≤
      Real.exp (-2 * (m : ℝ) - 3 * (p : ℝ)) := fun u huN ↦ by
    have hmgf := measureReal_norm_sq_stdGaussian_ge_le_mgf hm
      (hasLaw_toEuclideanLin_stdGaussianMatrix hG
        (mem_sphere_zero_iff_norm.mp (hN_sph (Finset.mem_coe.mpr huN))))
      (s := 3 / 8) (a := A) (by norm_num) (by norm_num)
    have hquarter : (1 - 2 * (3 / 8 : ℝ)) ^ (-((m : ℝ) / 2)) ≤ Real.exp (m : ℝ) := by
      rw [show (1 - 2 * (3 / 8 : ℝ)) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul zero_le_two, show (2 : ℝ) * -(-((m : ℝ) / 2)) = (m : ℝ) by ring,
        show Real.exp (m : ℝ) = (Real.exp 1) ^ (m : ℝ) by rw [← Real.exp_mul, one_mul]]
      exact Real.rpow_le_rpow zero_le_two
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Nat.cast_nonneg m)
    exact hmgf.trans ((mul_le_mul_of_nonneg_left hquarter (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp [A]; ring))
  have h5 : (N.card : ℝ) ≤ Real.exp (2 * (p : ℝ)) := by
    refine hN_card.trans ?_
    have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    rw [show (1 + 2 / ((1 / 2 : ℝ≥0) : ℝ)) = 5 by norm_num,
      show Real.exp (2 * (p : ℝ)) = (Real.exp 2) ^ p by rw [← Real.exp_nat_mul]; ring_nf]
    exact pow_le_pow_left₀ (by norm_num) hexp2 p
  calc μ.real {ω | 32 * ((m : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm ((G ω)ᵀ * G ω)}
      ≤ ∑ u ∈ N, μ.real {ω | A ≤ ‖(G ω).toEuclideanLin u‖ ^ 2} :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le N _)
    _ ≤ (N.card : ℝ) * Real.exp (-2 * (m : ℝ) - 3 * (p : ℝ)) :=
        (Finset.sum_le_sum hpt).trans_eq (by simp)
    _ ≤ Real.exp (-2 * (m : ℝ) - (p : ℝ)) :=
        (mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring)
    _ ≤ Real.exp (-((m : ℝ) + (p : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])

private theorem posDef_and_spectralNorm_inv_le_of_norm_ge {n p : ℕ}
    {M : Matrix (Fin n) (Fin p) ℝ} {α : ℝ} (hα : 0 < α)
    (hge : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 → α ≤ ‖M.toEuclideanLin v‖) :
    (Mᵀ * M).PosDef ∧ Matrix.spectralNorm ((Mᵀ * M)⁻¹) ≤ (α ^ 2)⁻¹ := by
  let S : Matrix (Fin p) (Fin p) ℝ := Mᵀ * M
  have hquad : ∀ x : EuclideanSpace ℝ (Fin p), α ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ :=
    fun x ↦ by
      have hid : ⟪x, S.toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
        have hmul : S.toEuclideanLin x = Mᵀ.toEuclideanLin (M.toEuclideanLin x) := by
          ext j; exact (congrFun (Matrix.mulVec_mulVec x.ofLp Mᵀ M) j).symm
        rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
      rw [hid]
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let v : EuclideanSpace ℝ (Fin p) := ‖x‖⁻¹ • x
        have hv1 : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
        have hMv : α * ‖x‖ ≤ ‖M.toEuclideanLin x‖ := by
          conv_rhs => rw [show x = ‖x‖ • v by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hxn.ne',
            one_smul], map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
          rw [mul_comm α ‖x‖]; exact mul_le_mul_of_nonneg_left (hge v hv1) hxn.le
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hMv 2
  have hpos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [S, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial],
      fun v hv ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦
      hv (by ext j; exact congrArg (fun w ↦ w.ofLp j) h0)
    have hdot : dotProduct v (S *ᵥ v) = ⟪x, S.toEuclideanLin x⟫_ℝ := by
      simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp only [star_trivial]; rw [hdot]; exact lt_of_lt_of_le (by positivity) (hquad x)
  refine ⟨hpos, (Matrix.spectralNorm_le_iff (by positivity)).mpr fun y ↦ ?_⟩
  let x := S⁻¹.toEuclideanLin y
  have hSx : S.toEuclideanLin x = y := by
    have hmul : (S * S⁻¹).toEuclideanLin y = S.toEuclideanLin x := by
      ext j; exact (congrFun (Matrix.mulVec_mulVec y.ofLp S S⁻¹) j).symm
    rw [← hmul, Matrix.mul_nonsing_inv S hpos.det_pos.ne'.isUnit]; ext j; simp
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; positivity
  · have hxn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have h1 : α ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ :=
      (hquad x).trans (by rw [hSx]; exact real_inner_le_norm x y)
    rw [inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hα)]; nlinarith

/-- Any injective row selection of `X ~ stdGaussianMatrix n p` has law
`stdGaussianMatrix m p`. -/
theorem hasLaw_submatrix_rows_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m p : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ (X ω).submatrix f id) (stdGaussianMatrix m p) μ := by
  let Q : Matrix (Fin n) (Fin m) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id f
  have hQQ : Qᵀ * Q = 1 := by
    ext i₁ i₂
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (f i₁) (fun x _ hx ↦ by simp [hx])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [hf.eq_iff]
  have hmp := measurePreserving_transpose_mul_stdGaussianMatrix (n := p) hQQ
  have heq : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix f id) = fun M ↦ Qᵀ * M := by
    funext M; ext i j; simp [Q, Matrix.mul_apply, Matrix.one_apply]
  refine ⟨(heq ▸ hmp.measurable).comp_aemeasurable hX.aemeasurable, ?_⟩
  change μ.map ((fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix f id) ∘ X) = _
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable hX.aemeasurable,
    hX.map_eq, hmp.map_eq]

/-- High-probability positive-definiteness of `X^\top X` and uniform `Ω_ν` product bound on
`‖S_{0,n}^{-1} S_{z,n}‖_op ‖z⁻¹ S_{0,z}‖_op` in Proposition 1 (`cpreg.tex:882-893`). -/
theorem exists_gram_inv_and_omegaNu_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ ν_const > 0, ∃ c_tail > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n z p : ℕ},
        1 ≤ p → p < n → η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ},
          HasLaw X (stdGaussianMatrix n p) μ →
          μ.real {ω | ¬ (((X ω)ᵀ * X ω).PosDef ∧
            Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
              Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤ ν_const)} ≤
            4 * Real.exp (-c_tail * (p : ℝ)) := by
  classical
  let δ : ℝ := (33 * Real.exp 1) ^ (-(2 / η₀))
  have hbase_gt : 1 < 33 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase_gt.le
    (neg_nonpos.mpr (by positivity))
  refine ⟨(8192 / δ) * (1 + τ₀⁻¹), by positivity, 1 / 2, by norm_num, ?_⟩
  intro Ω _ μ n z p hp hpn hη hz_lo hz_hi X hX
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hz_pos_real : 0 < (z : ℝ) := lt_of_lt_of_le (mul_pos hτ₀ hn_pos) hz_lo
  have hz1 : 1 ≤ z := by have : 0 < z := Nat.cast_pos.mp hz_pos_real; omega
  have hzn : z < n := by exact_mod_cast (by nlinarith [mul_pos hτ₀ hn_pos] : (z : ℝ) < (n : ℝ))
  have hnz1 : 1 ≤ n - z := by omega
  let f₁ : Fin z → Fin n := fun i ↦ ⟨i.val, lt_trans i.isLt hzn⟩
  let f₂ : Fin (n - z) → Fin n := fun i ↦ ⟨z + i.val, by omega⟩
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦ by simpa [f₁, Fin.ext_iff] using h
  have hf₂_inj : Function.Injective f₂ := fun i₁ i₂ h ↦ by
    have hv : z + i₁.val = z + i₂.val := by simpa [f₂, Fin.ext_iff] using h
    ext; omega
  have hpgram₁ : ∀ M : Matrix (Fin n) (Fin p) ℝ,
      (M.submatrix f₁ id)ᵀ * M.submatrix f₁ id = partialGram M 0 z := fun M ↦ by
    ext j₁ j₂; rw [partialGram_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_bij (fun i _ ↦ f₁ i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, i.isLt⟩)
      (fun _ _ _ _ h ↦ hf₁_inj h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hpgram₂ : ∀ M : Matrix (Fin n) (Fin p) ℝ,
      (M.submatrix f₂ id)ᵀ * M.submatrix f₂ id = partialGram M z n := fun M ↦ by
    ext j₁ j₂; rw [partialGram_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_bij (fun i _ ↦ f₂ i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f₂]; omega, (f₂ i).isLt⟩)
      (fun _ _ _ _ h ↦ hf₂_inj h)
      (fun k hk ↦ ⟨⟨k.val - z, by have := (Finset.mem_filter.mp hk).2; omega⟩,
        Finset.mem_univ _, by ext; dsimp [f₂]; have := (Finset.mem_filter.mp hk).2.1; omega⟩)
      (fun _ _ ↦ rfl)
  let E₁ : Set Ω := {ω | 32 * ((z : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm (partialGram (X ω) 0 z)}
  let E₂ : Set Ω :=
    {ω | 32 * (((n - z : ℕ) : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm (partialGram (X ω) z n)}
  let E₃ : Set Ω := {ω | 32 * ((n : ℝ) + (p : ℝ)) ≤ Matrix.spectralNorm ((X ω)ᵀ * X ω)}
  have hE₁ : μ.real E₁ ≤ Real.exp (-(1 / 2) * (p : ℝ)) := by
    have h := measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le hz1 hp
      (hasLaw_submatrix_rows_stdGaussianMatrix hf₁_inj hX)
    simp_rw [hpgram₁] at h
    exact h.trans (Real.exp_le_exp.mpr (by linarith [hz_pos_real]))
  have hE₂ : μ.real E₂ ≤ Real.exp (-(1 / 2) * (p : ℝ)) := by
    have h := measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le hnz1 hp
      (hasLaw_submatrix_rows_stdGaussianMatrix hf₂_inj hX)
    simp_rw [hpgram₂] at h
    exact h.trans (Real.exp_le_exp.mpr (by
      linarith [show (0 : ℝ) ≤ ((n - z : ℕ) : ℝ) from Nat.cast_nonneg (n - z)]))
  have hE₃ : μ.real E₃ ≤ Real.exp (-(1 / 2) * (p : ℝ)) :=
    (measureReal_spectralNorm_gram_stdGaussianMatrix_ge_le hn1 hp hX).trans
      (Real.exp_le_exp.mpr (by linarith [hn_pos]))
  let ε_net : ℝ≥0 := Real.toNNReal (√δ / 16)
  have hε_pos : 0 < √δ / 16 := by positivity
  have hε_coe : (ε_net : ℝ) = √δ / 16 := Real.coe_toNNReal _ hε_pos.le
  obtain ⟨N, hN_sph, hN_cov, hN_card⟩ :=
    ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace p
      (η := ε_net) ((Real.toNNReal_pos.mpr hε_pos).ne')
  let E₄ : Set Ω := ⋃ u ∈ N, {ω | ‖(X ω).toEuclideanLin u‖ ^ 2 ≤ δ * (n : ℝ)}
  have hE₄ : μ.real E₄ ≤ Real.exp (-(1 / 2) * (p : ℝ)) := by
    have hpt : ∀ u ∈ N, μ.real {ω | ‖(X ω).toEuclideanLin u‖ ^ 2 ≤ δ * (n : ℝ)} ≤
        (Real.exp 1 * δ) ^ ((n : ℝ) / 2) := fun u huN ↦
      measureReal_norm_sq_stdGaussian_le_le hn1
        (hasLaw_toEuclideanLin_stdGaussianMatrix hX
          (mem_sphere_zero_iff_norm.mp (hN_sph (Finset.mem_coe.mpr huN)))) hδ_pos hδ_le1
    have hcard_le : (N.card : ℝ) ≤ (33 : ℝ) ^ (n : ℝ) * δ ^ (-(p : ℝ) / 2) := by
      have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
      have h1 : 1 + 2 / (ε_net : ℝ) ≤ 33 / √δ := by
        rw [hε_coe, le_div_iff₀ hsqrt_pos]
        calc (1 + 2 / (√δ / 16)) * √δ = √δ + 32 := by field_simp [hsqrt_pos.ne']; ring
          _ ≤ 33 := by linarith [Real.sqrt_le_one.mpr hδ_le1]
      have hpow_p : (N.card : ℝ) ≤ (33 * (√δ)⁻¹) ^ p := by
        simpa [div_eq_mul_inv] using hN_card.trans (pow_le_pow_left₀ (by positivity) h1 p)
      have h33_le : (33 : ℝ) ^ p ≤ (33 : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hpn.le)
      have hδ_pow : (√δ)⁻¹ ^ p = δ ^ (-(p : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hδ_pos.le]; congr 1; ring
      refine hpow_p.trans ?_
      rw [mul_pow, hδ_pow]
      exact mul_le_mul_of_nonneg_right h33_le (Real.rpow_nonneg hδ_pos.le _)
    have hprod_le : ((33 : ℝ) ^ (n : ℝ) * δ ^ (-(p : ℝ) / 2)) *
        (Real.exp 1 * δ) ^ ((n : ℝ) / 2) ≤ Real.exp (-(1 / 2) * (p : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_nonneg 1) hδ_pos.le]
      have hδ_comb : δ ^ (-(p : ℝ) / 2) * δ ^ ((n : ℝ) / 2) ≤ (33 * Real.exp 1) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add hδ_pos,
          show (33 * Real.exp 1) ^ (-(n : ℝ)) = δ ^ ((η₀ / 2) * (n : ℝ)) by
            dsimp [δ]; rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hη₀.ne']]
        exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1
          (by linarith [(le_div_iff₀ hn_pos).mp hη])
      calc ((33 : ℝ) ^ (n : ℝ) * δ ^ (-(p : ℝ) / 2)) *
            ((Real.exp 1) ^ ((n : ℝ) / 2) * δ ^ ((n : ℝ) / 2))
          = (33 : ℝ) ^ (n : ℝ) * (Real.exp 1) ^ ((n : ℝ) / 2) *
              (δ ^ (-(p : ℝ) / 2) * δ ^ ((n : ℝ) / 2)) := by ring
        _ ≤ (33 : ℝ) ^ (n : ℝ) * (Real.exp 1) ^ ((n : ℝ) / 2) *
              (33 * Real.exp 1) ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hδ_comb (by positivity)
        _ = Real.exp (-(n : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) (Real.exp_nonneg 1),
              show (33 : ℝ) ^ (n : ℝ) * (Real.exp 1) ^ ((n : ℝ) / 2) *
                ((33 : ℝ) ^ (-(n : ℝ)) * (Real.exp 1) ^ (-(n : ℝ))) =
                ((33 : ℝ) ^ (n : ℝ) * (33 : ℝ) ^ (-(n : ℝ))) *
                ((Real.exp 1) ^ ((n : ℝ) / 2) * (Real.exp 1) ^ (-(n : ℝ))) by ring,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 33), add_neg_cancel, Real.rpow_zero,
              one_mul, ← Real.rpow_add (Real.exp_pos 1), ← Real.exp_mul, one_mul]
            congr 1; ring
        _ ≤ Real.exp (-(1 / 2) * (p : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith [show (p : ℝ) ≤ (n : ℝ) by exact_mod_cast hpn.le])
    calc μ.real E₄
        ≤ ∑ u ∈ N, μ.real {ω | ‖(X ω).toEuclideanLin u‖ ^ 2 ≤ δ * (n : ℝ)} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, (Real.exp 1 * δ) ^ ((n : ℝ) / 2) := Finset.sum_le_sum hpt
      _ = (N.card : ℝ) * (Real.exp 1 * δ) ^ ((n : ℝ) / 2) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans hprod_le
  have hsub : {ω | ¬ (((X ω)ᵀ * X ω).PosDef ∧
      Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
        Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤
          (8192 / δ) * (1 + τ₀⁻¹))} ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    intro ω hω; by_contra hgood
    simp only [Set.mem_union, not_or] at hgood
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hgood
    have hs1 : Matrix.spectralNorm (partialGram (X ω) 0 z) < 32 * ((z : ℝ) + (p : ℝ)) :=
      lt_of_not_ge h1
    have hs2 : Matrix.spectralNorm (partialGram (X ω) z n) <
        32 * (((n - z : ℕ) : ℝ) + (p : ℝ)) := lt_of_not_ge h2
    have hs3 : Matrix.spectralNorm ((X ω)ᵀ * X ω) < 32 * ((n : ℝ) + (p : ℝ)) := lt_of_not_ge h3
    simp only [E₄, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h4
    have hX_op : Matrix.spectralNorm (X ω) ≤ 8 * √(n : ℝ) := by
      have hsq : Matrix.spectralNorm (X ω) ^ 2 ≤ (8 * √(n : ℝ)) ^ 2 := by
        rw [← Matrix.spectralNorm_transpose_mul_self, mul_pow, Real.sq_sqrt hn_pos.le]
        linarith [show (p : ℝ) ≤ (n : ℝ) by exact_mod_cast hpn.le]
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
    have hlow_v : ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ = 1 →
        (√δ / 2) * √(n : ℝ) ≤ ‖(X ω).toEuclideanLin v‖ := fun v hv ↦ by
      obtain ⟨u, huN, hdist⟩ := hN_cov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hv)
      have hu_ge : √δ * √(n : ℝ) ≤ ‖(X ω).toEuclideanLin u‖ := by
        rw [← Real.sqrt_mul hδ_pos.le]
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, (h4 u (Finset.mem_coe.mp huN)).le⟩
      have hdiff_le : ‖(X ω).toEuclideanLin (u - v)‖ ≤ (√δ / 2) * √(n : ℝ) := by
        have hd : ‖u - v‖ ≤ √δ / 16 := by rw [norm_sub_rev, ← hε_coe]; simpa using hdist
        exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          ((mul_le_mul hX_op hd (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have htri : ‖(X ω).toEuclideanLin u‖ ≤
          ‖(X ω).toEuclideanLin v‖ + ‖(X ω).toEuclideanLin (u - v)‖ := by
        conv_lhs => rw [show u = v + (u - v) by abel, map_add]
        exact norm_add_le _ _
      linarith
    obtain ⟨hpos, hinv_le⟩ := posDef_and_spectralNorm_inv_le_of_norm_ge
      (α := (√δ / 2) * √(n : ℝ)) (by positivity) hlow_v
    rw [show (((√δ / 2) * √(n : ℝ)) ^ 2)⁻¹ = 4 / (δ * (n : ℝ)) by
      rw [mul_pow, div_pow, Real.sq_sqrt hδ_pos.le, Real.sq_sqrt hn_pos.le]
      field_simp [hδ_pos.ne', hn_pos.ne']; ring] at hinv_le
    have hpgram_2_le : Matrix.spectralNorm (partialGram (X ω) z n) ≤ 64 * (n : ℝ) := by
      have : ((n - z : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n z
      have : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn.le
      linarith
    have hprod1 : Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) ≤
        256 / δ := by
      rw [partialGram_zero_full]
      exact (Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul hinv_le hpgram_2_le (Matrix.spectralNorm_nonneg _) (by positivity)).trans_eq
          (by field_simp [hδ_pos.ne', hn_pos.ne']; ring))
    have hprod2 : Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤
        32 * (1 + τ₀⁻¹) := by
      rw [Matrix.spectralNorm_smul, abs_inv, abs_of_pos hz_pos_real, inv_mul_eq_div,
        div_le_iff₀' hz_pos_real]
      have hn_le_z : (n : ℝ) ≤ τ₀⁻¹ * (z : ℝ) := by
        rw [inv_mul_eq_div, le_div_iff₀' hτ₀]; exact hz_lo
      linarith [show (p : ℝ) ≤ (n : ℝ) by exact_mod_cast hpn.le]
    exact hω ⟨hpos, (mul_le_mul hprod1 hprod2 (Matrix.spectralNorm_nonneg _)
      (by positivity)).trans_eq (by ring)⟩
  refine (measureReal_mono hsub).trans (((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))).trans ?_)
  linarith [hE₁, hE₂, hE₃, hE₄]


/-- For `p ≤ n` and `X ~ stdGaussianMatrix n p`, `(X ω)ᵀ * X ω` is almost surely positive
definite. -/
theorem ae_posDef_gram_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hpn : p ≤ n) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) : ∀ᵐ ω ∂μ, ((X ω)ᵀ * X ω).PosDef := by
  have htr := ae_posDef_mul_transpose_stdGaussianMatrix (k := p) (n := n) hpn
  have hms : MeasurableSet {A : Matrix (Fin p) (Fin n) ℝ | (A * Aᵀ).PosDef} := by
    convert (measurable_gramSym p n) (measurableSet_posDefMatrix p) using 1
    ext A; simp [coe_gramSym]
  have htr_meas :
      Measurable (Matrix.transpose : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin n) ℝ) :=
    continuous_id.matrix_transpose.measurable
  rw [← map_transpose_stdGaussianMatrix n p, ae_map_iff htr_meas.aemeasurable hms] at htr
  have htr' : ∀ᵐ M ∂stdGaussianMatrix n p, (Mᵀ * M).PosDef := htr.mono fun M hM ↦ by simpa using hM
  have hms' : MeasurableSet {M : Matrix (Fin n) (Fin p) ℝ | (Mᵀ * M).PosDef} := by
    convert (measurable_gramSym p n).comp htr_meas (measurableSet_posDefMatrix p) using 1
    ext M; simp [coe_gramSym]
  rwa [← hX.map_eq, ae_map_iff hX.aemeasurable hms'] at htr'

end Papers.arxiv_2208_06326

end
