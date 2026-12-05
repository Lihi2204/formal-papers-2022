module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.GaussianSpectral
public import Papers.arxiv_2207_00926.GaussianPerturbation

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cumulant Projection Bridge and Monomial Expansion Reduction (`d ≤ 4`)

This module bridges from an arbitrary $p$-dimensional Gaussian vector
`Z ~ N(μ, Σ)` (`Sigma.PosSemidef`, unit diagonal) and tuple `idx : Fin d → Fin p` (`d ≤ 4`)
to the cubic covariance-perturbation polynomial expansion and 1D centered-indicator monomial
moments:

1. **Off-diagonal submatrix & coordinate-shift bridge**: defines `offDiagSubmatrix Sigma idx`
   and proves `integral_prod_sub_centered_eq`, rewriting
   `E[∏ a, (testInd t Z (idx a) - xiFun t (μ (idx a)))]` as an expectation under
   `multivariateGaussian 0 (perturbMat A 1)` without requiring `PosDef` or small entries.
2. **Unrestricted fourth-order Taylor error (`gaussian_centeredInd_prod_taylor_bound_general`)**:
   extends `gaussian_centeredInd_prod_taylor_bound` to arbitrary `Sigma.PosSemidef` by combining
   the small-entry Taylor bound (`|A a b| ≤ 1 / 8`) with a universal bound when some entry exceeds
   `1 / 8` (`1 < 4096 * A a b ^ 4`).
3. **Standard-normal polynomial & monomial operators (`stdPolyExpect`, `monomialExpect`)**:
   proves pigeonhole annihilation (`monomialExpect_eq_zero_of_exists_zero`), odd-power null
   parity annihilation (`monomialExpect_eq_zero_of_zero_odd`), and the exact reduction
   `cubicTaylorApprox_eq_three_terms` for `3 ≤ d`.

## Main declarations

- `Papers.arxiv_2207_00926.offDiagSubmatrix`,
  `Papers.arxiv_2207_00926.integral_prod_sub_centered_eq`.
- `Papers.arxiv_2207_00926.cubicTaylorApprox`,
  `Papers.arxiv_2207_00926.cumulantExpandConst`,
  `Papers.arxiv_2207_00926.gaussian_centeredInd_prod_taylor_bound_general`.
- `Papers.arxiv_2207_00926.stdPolyExpect`, `Papers.arxiv_2207_00926.monomialExpect`,
  `Papers.arxiv_2207_00926.monomialExpect_eq_zero_of_exists_zero`,
  `Papers.arxiv_2207_00926.monomialExpect_eq_zero_of_zero_odd`,
  `Papers.arxiv_2207_00926.cubicTaylorApprox_eq_three_terms`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2207_00926

/-! ### Off-Diagonal Submatrix and Projection Bridge -/

section SubmatrixBridge

/-- Off-diagonal correlation submatrix `A a b = if a = b then 0 else Sigma (idx a) (idx b)`. -/
def offDiagSubmatrix {p d : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ) (idx : Fin d → Fin p) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b => if a = b then 0 else Sigma (idx a) (idx b)

/-- Definitional equality for `offDiagSubmatrix`. -/
theorem offDiagSubmatrix_def {p d : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (idx : Fin d → Fin p) :
    offDiagSubmatrix Sigma idx = fun a b => if a = b then 0 else Sigma (idx a) (idx b) :=
  rfl

/-- Diagonal entries of `offDiagSubmatrix Sigma idx` vanish. -/
@[simp]
theorem offDiagSubmatrix_diag {p d : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (idx : Fin d → Fin p) (a : Fin d) :
    offDiagSubmatrix Sigma idx a a = 0 := by
  simp [offDiagSubmatrix_def]

/-- Off-diagonal evaluation of `offDiagSubmatrix Sigma idx`. -/
theorem offDiagSubmatrix_of_ne {p d : ℕ} (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (idx : Fin d → Fin p) {a b : Fin d} (hab : a ≠ b) :
    offDiagSubmatrix Sigma idx a b = Sigma (idx a) (idx b) := by
  simp [offDiagSubmatrix_def, hab]

/-- `offDiagSubmatrix Sigma idx` is Hermitian whenever `Sigma` is positive semidefinite. -/
theorem offDiagSubmatrix_isHermitian {p d : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (idx : Fin d → Fin p) :
    (offDiagSubmatrix Sigma idx).IsHermitian := by
  have hsym : ∀ a b : Fin d, offDiagSubmatrix Sigma idx b a = offDiagSubmatrix Sigma idx a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      rw [offDiagSubmatrix_of_ne Sigma idx hba, offDiagSubmatrix_of_ne Sigma idx hab]
      simpa using hSigma.isHermitian.apply (idx a) (idx b)
  ext a b
  simpa [Matrix.conjTranspose_apply, star_trivial] using hsym a b

/-- Under unit diagonal on `Sigma`, `perturbMat (offDiagSubmatrix Sigma idx) 1` equals
`Sigma.submatrix idx idx`. -/
theorem perturbMat_one_offDiagSubmatrix {p d : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ k, Sigma k k = 1) (idx : Fin d → Fin p) :
    perturbMat (offDiagSubmatrix Sigma idx) 1 = Sigma.submatrix idx idx := by
  ext a b
  rw [perturbMat_def, Matrix.add_apply, Matrix.smul_apply, one_smul, offDiagSubmatrix_def,
    Matrix.submatrix_apply]
  by_cases hab : a = b
  · subst hab; simp [hdiag]
  · simp [hab]

/-- Entry bound `|offDiagSubmatrix Sigma idx a b| ≤ 1` for correlation matrices. -/
theorem abs_offDiagSubmatrix_le_one {p d : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (idx : Fin d → Fin p)
    (a b : Fin d) :
    |offDiagSubmatrix Sigma idx a b| ≤ 1 := by
  rw [offDiagSubmatrix_def]
  dsimp only
  split_ifs
  · norm_num
  · exact abs_sigma_le_one hSigma hdiag (idx a) (idx b)

private lemma posSemidef_submatrix {p d : ℕ} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (idx : Fin d → Fin p) :
    (Sigma.submatrix idx idx).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext a b
    have hsymm : Sigma (idx b) (idx a) = Sigma (idx a) (idx b) := by
      simpa using hSigma.isHermitian.apply (idx a) (idx b)
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial] using hsymm
  · let w : Fin p → ℝ := fun k => ∑ a : Fin d, if idx a = k then v a else 0
    have hw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma).2 w
    have hL : star v ⬝ᵥ (Sigma.submatrix idx idx *ᵥ v) =
        ∑ a : Fin d, ∑ b : Fin d, v a * Sigma (idx a) (idx b) * v b := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hR : star w ⬝ᵥ (Sigma *ᵥ w) =
        ∑ k : Fin p, ∑ l : Fin p, ∑ a : Fin d, ∑ b : Fin d,
          (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
    have hswap : (∑ k : Fin p, ∑ l : Fin p, ∑ a : Fin d, ∑ b : Fin d,
          (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0)) =
        ∑ a : Fin d, ∑ b : Fin d, v a * Sigma (idx a) (idx b) * v b := by
      rw [Finset.sum_comm]
      have h1 : (∑ l : Fin p, ∑ k : Fin p, ∑ a : Fin d, ∑ b : Fin d,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0)) =
          ∑ l : Fin p, ∑ a : Fin d, ∑ k : Fin p, ∑ b : Fin d,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have h2 : (∑ l : Fin p, ∑ a : Fin d, ∑ k : Fin p, ∑ b : Fin d,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0)) =
          ∑ a : Fin d, ∑ l : Fin p, ∑ k : Fin p, ∑ b : Fin d,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0) :=
        Finset.sum_comm
      rw [h1, h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h3 : (∑ l : Fin p, ∑ k : Fin p, ∑ b : Fin d,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0)) =
          ∑ l : Fin p, ∑ b : Fin d, ∑ k : Fin p,
            (if idx a = k then v a else 0) * Sigma k l * (if idx b = l then v b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (idx a)]
      · rw [Finset.sum_eq_single (idx b)]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have heq : star v ⬝ᵥ (Sigma.submatrix idx idx *ᵥ v) = star w ⬝ᵥ (Sigma *ᵥ w) := by
      rw [hL, hR, hswap]
    rwa [heq]

/-- Projects and shifts `∏ a, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))` under
`HasLaw Z (multivariateGaussian μ Sigma) P` to an expectation under
`multivariateGaussian 0 (perturbMat (offDiagSubmatrix Sigma idx) 1)`. -/
theorem integral_prod_sub_centered_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p d : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (t : ℝ) (idx : Fin d → Fin p) :
    ∫ ω, (∏ a : Fin d, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) ∂P =
      ∫ w : EuclideanSpace ℝ (Fin d),
        (∏ a : Fin d, centeredInd t (μ (idx a)) (w a))
        ∂multivariateGaussian 0 (perturbMat (offDiagSubmatrix Sigma idx) 1) := by
  let proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) :=
    fun z => WithLp.toLp 2 (fun a => z (idx a))
  let m_d : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a => μ (idx a))
  let S_d : Matrix (Fin d) (Fin d) ℝ := perturbMat (offDiagSubmatrix Sigma idx) 1
  have hS_eq : Sigma.submatrix idx idx = S_d :=
    (perturbMat_one_offDiagSubmatrix hdiag idx).symm
  have hS_psd : S_d.PosSemidef := hS_eq ▸ posSemidef_submatrix hSigma idx
  have hmap1 : (multivariateGaussian μ Sigma).map proj = multivariateGaussian m_d S_d := by
    simpa [proj, m_d, hS_eq] using
      TauCeti.Probability.map_comp_multivariateGaussian μ hSigma idx
  let shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => (-m_d) + (1 : ℝ) • y
  have hmap2 : (multivariateGaussian m_d S_d).map shift = multivariateGaussian 0 S_d := by
    simpa [shift] using
      TauCeti.Probability.map_add_smul_multivariateGaussian m_d hS_psd (-m_d) 1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w => ∏ a : Fin d, centeredInd t (μ (idx a)) (w a)
  have hf_meas : Measurable f :=
    Finset.measurable_prod Finset.univ fun a _ =>
      (measurable_centeredInd t (μ (idx a))).comp (by fun_prop)
  have hproj_meas : Measurable proj := by fun_prop
  have hshift_meas : Measurable shift :=
    measurable_const.add (measurable_id.const_smul (1 : ℝ))
  have hcomp : (fun ω => ∏ a : Fin d, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) =
      (f ∘ shift ∘ proj) ∘ Z := by
    ext ω
    dsimp only [Function.comp_def, f, shift, proj]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [centeredInd_def, testInd_def]
    have hcoord : ((-m_d + (1 : ℝ) • WithLp.toLp 2 (fun b => Z ω (idx b))) a + μ (idx a)) =
        Z ω (idx a) := by
      simp [m_d]
    rw [hcoord]
  rw [hcomp, hZ.integral_comp (hf_meas.comp (hshift_meas.comp hproj_meas)).aestronglyMeasurable]
  have hint1 : ∫ x : EuclideanSpace ℝ (Fin p), (f ∘ shift ∘ proj) x ∂multivariateGaussian μ Sigma =
      ∫ y : EuclideanSpace ℝ (Fin d), (f ∘ shift) y ∂((multivariateGaussian μ Sigma).map proj) :=
    (integral_map hproj_meas.aemeasurable (hf_meas.comp hshift_meas).aestronglyMeasurable).symm
  have hint2 : ∫ y : EuclideanSpace ℝ (Fin d), (f ∘ shift) y ∂multivariateGaussian m_d S_d =
      ∫ w : EuclideanSpace ℝ (Fin d), f w ∂((multivariateGaussian m_d S_d).map shift) := by
    change ∫ y : EuclideanSpace ℝ (Fin d), f (shift y) ∂multivariateGaussian m_d S_d = _
    exact (integral_map hshift_meas.aemeasurable hf_meas.aestronglyMeasurable).symm
  rw [hint1, hmap1, hint2, hmap2]

end SubmatrixBridge

/-! ### Unrestricted Fourth-Order Perturbation Bound -/

section GeneralTaylorBound

/-- Cubic Taylor density approximation integral for `multivariateGaussian 0 (1 + A)`. -/
def cubicTaylorApprox {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ z : Fin d → ℝ, (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z *
      (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
        (1 / 2 : ℝ) * kernDerivPoly A z 2 0 +
        (1 / 6 : ℝ) * kernDerivPoly A z 3 0)

/-- Definitional equality for `cubicTaylorApprox`. -/
theorem cubicTaylorApprox_def {d : ℕ} (t : ℝ) (m : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    cubicTaylorApprox t m A =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ z : Fin d → ℝ, (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z *
          (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
            (1 / 2 : ℝ) * kernDerivPoly A z 2 0 +
            (1 / 6 : ℝ) * kernDerivPoly A z 3 0) :=
  rfl

private lemma kernDerivPoly_eval {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ)
    (r : ℝ) :
    kernDerivPoly A z 0 r = 1 ∧
      kernDerivPoly A z 1 r = psiLog A z 1 r ∧
      kernDerivPoly A z 2 r = psiLog A z 1 r ^ 2 + psiLog A z 2 r ∧
      kernDerivPoly A z 3 r =
        psiLog A z 1 r ^ 3 + 3 * psiLog A z 1 r * psiLog A z 2 r + psiLog A z 3 r :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- 1D polynomial-Gaussian integral bound constant `max 1 (∫ x, (1 + x ^ 2) ^ 3 * exp(-x^2/2))`.
-/
def polyGaussConst1d : ℝ :=
  max 1 (∫ x : ℝ, (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2)))

/-- Definitional equality for `polyGaussConst1d`. -/
theorem polyGaussConst1d_def :
    polyGaussConst1d = max 1 (∫ x : ℝ, (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) :=
  rfl

/-- `1 ≤ polyGaussConst1d`. -/
theorem polyGaussConst1d_ge_one : 1 ≤ polyGaussConst1d :=
  le_max_left _ _

private lemma integrable_polyGauss_1d :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) := by
  have heq : (fun x : ℝ => (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) =
      fun x => Polynomial.aeval x ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ 3) *
        Real.exp (-(x ^ 2 / 2)) := by
    ext x
    simp
  rw [heq]
  exact TauCeti.integrable_aeval_mul_gaussian ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ 3)

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
    rw [Finset.sum_insert has, Finset.prod_insert has]
    calc 1 + (u a + ∑ i ∈ s, u i)
        ≤ (1 + u a) * (1 + ∑ i ∈ s, u i) := by nlinarith [mul_nonneg hua hs_nn]
      _ ≤ (1 + u a) * ∏ i ∈ s, (1 + u i) :=
          mul_le_mul_of_nonneg_left (ih hus) (by linarith)

private lemma integrable_polyGauss_nd {d : ℕ} (hd : d ≤ 4) :
    Integrable (fun z : Fin d → ℝ => (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) ∧
      ∫ z : Fin d → ℝ, (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z ≤ polyGaussConst1d ^ 4 := by
  let B : (Fin d → ℝ) → ℝ := fun z =>
    ∏ a : Fin d, ((1 + z a ^ 2) ^ 3 * Real.exp (-(z a ^ 2 / 2)))
  have hB_int : Integrable B := by
    rw [volume_pi]
    exact MeasureTheory.Integrable.fin_nat_prod fun _ => integrable_polyGauss_1d
  have hle : ∀ z : Fin d → ℝ, (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z ≤ B z := fun z => by
    have hzz : z ⬝ᵥ z = ∑ a : Fin d, z a ^ 2 := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ => (sq (z a)).symm
    have h1p : 1 + z ⬝ᵥ z ≤ ∏ a : Fin d, (1 + z a ^ 2) := by
      rw [hzz]
      exact one_add_sum_le_prod Finset.univ fun _ _ => sq_nonneg _
    have hBz : B z = (∏ a : Fin d, (1 + z a ^ 2)) ^ 3 * stdFactor d z := by
      dsimp only [B]
      rw [Finset.prod_mul_distrib, Finset.prod_pow, ← stdFactor_eq_prod]
    rw [hBz]
    have hpow3 : (1 + z ⬝ᵥ z) ^ 3 ≤ (∏ a : Fin d, (1 + z a ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by
        rw [hzz]; exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1p 3
    have hstd_nn : 0 ≤ stdFactor d z := by rw [stdFactor_def]; exact (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hpow3 hstd_nn
  have hmeas : Measurable (fun z : Fin d → ℝ => (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) := by
    simp_rw [stdFactor_def, dotProduct]
    fun_prop
  have hmain_int : Integrable (fun z : Fin d → ℝ => (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) := by
    refine hB_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z := by
      have hzz : 0 ≤ z ⬝ᵥ z := by
        simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [stdFactor_def]
      positivity
    rw [Real.norm_of_nonneg hnn]
    exact hle z
  have hB_eval : ∫ z : Fin d → ℝ, B z ≤ polyGaussConst1d ^ 4 := by
    have hprod : ∫ z : Fin d → ℝ, B z =
        (∫ x : ℝ, (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) ^ d := by
      have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) := volume_pi
      change ∫ z : Fin d → ℝ,
          ∏ a : Fin d, ((fun (_ : Fin d) (x : ℝ) =>
            (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) a (z a)) = _
      rw [hvol, MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun (_ : Fin d) (x : ℝ) => (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have hnn_int : 0 ≤ ∫ x : ℝ, (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2)) :=
      integral_nonneg fun _ => by positivity
    calc (∫ x : ℝ, (1 + x ^ 2) ^ 3 * Real.exp (-(x ^ 2 / 2))) ^ d
        ≤ polyGaussConst1d ^ d :=
          pow_le_pow_left₀ hnn_int (polyGaussConst1d_def ▸ le_max_right _ _) d
      _ ≤ polyGaussConst1d ^ 4 := pow_le_pow_right₀ polyGaussConst1d_ge_one hd
  exact ⟨hmain_int, (integral_mono hmain_int hB_int hle).trans hB_eval⟩

/-- Universal constant bounding `|cubicTaylorApprox t m A|` when `d ≤ 4` and `|A a b| ≤ 1`. -/
def cubicApproxBoundConst : ℝ :=
  10 ^ 6 * polyGaussConst1d ^ 4

/-- Definitional equality for `cubicApproxBoundConst`. -/
theorem cubicApproxBoundConst_def :
    cubicApproxBoundConst = 10 ^ 6 * polyGaussConst1d ^ 4 :=
  rfl

/-- `cubicApproxBoundConst` is strictly positive. -/
theorem cubicApproxBoundConst_pos : 0 < cubicApproxBoundConst := by
  have h1 : 0 < polyGaussConst1d := lt_of_lt_of_le zero_lt_one polyGaussConst1d_ge_one
  rw [cubicApproxBoundConst_def]
  positivity

private lemma frobSq_pow_le {d : ℕ} (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ}
    (hentry : ∀ a b, |A a b| ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    frobSq (A ^ k) ≤ 16 ^ k := by
  have hA : frobSq A ≤ 16 := by
    rw [frobSq_def]
    calc ∑ a : Fin d, ∑ b : Fin d, A a b ^ 2
        ≤ ∑ _a : Fin d, ∑ _b : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [← sq_abs]
          nlinarith [abs_nonneg (A a b), hentry a b]
      _ = (d : ℝ) * (d : ℝ) := by simp
      _ ≤ 4 * 4 := by
          have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
          nlinarith
      _ = 16 := by norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    have ih' := ih (Nat.le_add_left 1 m)
    calc frobSq (A ^ (m + 1 + 1)) = frobSq (A ^ (m + 1) * A) := by rw [pow_succ]
      _ ≤ frobSq (A ^ (m + 1)) * frobSq A := frobSq_mul_le _ _
      _ ≤ 16 ^ (m + 1) * 16 :=
          mul_le_mul ih' hA (frobSq_nonneg A) (by positivity)
      _ = 16 ^ (m + 1 + 1) := by ring

private lemma abs_psiLog_zero_le {d : ℕ} (hd : d ≤ 4) {A : Matrix (Fin d) (Fin d) ℝ}
    (hentry : ∀ a b, |A a b| ≤ 1) (z : Fin d → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    |psiLog A z k 0| ≤
      (1 / 2 : ℝ) * ((k.factorial : ℝ) * 4 ^ k + ((k - 1).factorial : ℝ) * 2 * 4 ^ k) *
        (1 + z ⬝ᵥ z) := by
  have hf : frobSq (A ^ k) ≤ 16 ^ k := frobSq_pow_le hd hentry hk
  have hzz_nn : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hq : |quadPow A z k 0| ≤ 4 ^ k * (1 + z ⬝ᵥ z) := by
    rw [quadPow_def]
    simp only [perturbMat_zero, inv_one, mul_one, Matrix.one_mul]
    set w : Fin d → ℝ := A ^ k *ᵥ z
    have hcs : (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := by
      simp only [dotProduct, ← sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w
    have hw : w ⬝ᵥ w ≤ 16 ^ k * (z ⬝ᵥ z) :=
      (mulVec_normSq_le_frobSq (A ^ k) z).trans (mul_le_mul_of_nonneg_right hf hzz_nn)
    have hsq : (z ⬝ᵥ w) ^ 2 ≤ (4 ^ k * (z ⬝ᵥ z)) ^ 2 := by
      calc (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := hcs
        _ ≤ (z ⬝ᵥ z) * (16 ^ k * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left hw hzz_nn
        _ = (4 ^ k * (z ⬝ᵥ z)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            ring
    have hle := abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have ht : |tracePow A k 0| ≤ 2 * 4 ^ k * (1 + z ⬝ᵥ z) := by
    rw [tracePow_def]
    simp only [perturbMat_zero, inv_one, Matrix.one_mul]
    have hd_le : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    have htr : (A ^ k).trace ^ 2 ≤ (2 * 4 ^ k) ^ 2 := by
      calc (A ^ k).trace ^ 2 ≤ (d : ℝ) * frobSq (A ^ k) := sq_trace_le_frobSq (A ^ k)
        _ ≤ 4 * 16 ^ k := mul_le_mul hd_le hf (frobSq_nonneg _) (by positivity)
        _ = (2 * 4 ^ k) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
            ring
    have hle := abs_le.mpr (abs_le_of_sq_le_sq' htr (by positivity))
    exact hle.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have htri := abs_add_le
    ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k 0)
    ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k 0)
  have ha1 : |(-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k 0| =
      (k.factorial : ℝ) * |quadPow A z k 0| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have ha2 : |(-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k 0| =
      ((k - 1).factorial : ℝ) * |tracePow A k 0| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [ha1, ha2] at htri
  rw [psiLog_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcomb : (k.factorial : ℝ) * |quadPow A z k 0| +
      ((k - 1).factorial : ℝ) * |tracePow A k 0| ≤
      ((k.factorial : ℝ) * 4 ^ k + ((k - 1).factorial : ℝ) * 2 * 4 ^ k) * (1 + z ⬝ᵥ z) := by
    have h1 := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg k.factorial)
    have h2 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (k - 1).factorial)
    linarith
  calc (1 / 2 : ℝ) * |(-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k 0 +
        (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k 0|
      ≤ (1 / 2 : ℝ) * (((k.factorial : ℝ) * 4 ^ k +
          ((k - 1).factorial : ℝ) * 2 * 4 ^ k) * (1 + z ⬝ᵥ z)) :=
        mul_le_mul_of_nonneg_left (htri.trans hcomb) (by norm_num)
    _ = _ := by ring

/-- Universal bound `|cubicTaylorApprox t m A| ≤ cubicApproxBoundConst` for `d ≤ 4`,
`t ∈ (0, 1)`, and `∀ a b, |A a b| ≤ 1`. -/
theorem abs_cubicTaylorApprox_le {d : ℕ} (hd : d ≤ 4) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hentry : ∀ a b, |A a b| ≤ 1) :
    |cubicTaylorApprox t m A| ≤ cubicApproxBoundConst := by
  obtain ⟨hB_int, hB_le⟩ := integrable_polyGauss_nd hd
  let fpoly : (Fin d → ℝ) → ℝ := fun z =>
    kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
      (1 / 2 : ℝ) * kernDerivPoly A z 2 0 + (1 / 6 : ℝ) * kernDerivPoly A z 3 0
  have hpoly_le : ∀ z : Fin d → ℝ, |fpoly z| ≤ 10 ^ 6 * (1 + z ⬝ᵥ z) ^ 3 := fun z => by
    set w : ℝ := 1 + z ⬝ᵥ z
    have hzz : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hw1 : 1 ≤ w := by linarith
    have hw2 : w ≤ w ^ 3 := by nlinarith [sq_nonneg (w - 1)]
    have hw23 : w ^ 2 ≤ w ^ 3 := by nlinarith
    have h1 : |psiLog A z 1 0| ≤ 6 * w := by
      have h := abs_psiLog_zero_le hd hentry z (k := 1) le_rfl
      norm_num [Nat.factorial] at h
      exact h
    have h2 : |psiLog A z 2 0| ≤ 32 * w := by
      have h := abs_psiLog_zero_le hd hentry z (k := 2) (by decide)
      norm_num [Nat.factorial] at h
      exact h
    have h3 : |psiLog A z 3 0| ≤ 320 * w := by
      have h := abs_psiLog_zero_le hd hentry z (k := 3) (by decide)
      norm_num [Nat.factorial] at h
      exact h
    obtain ⟨e0, e1, e2, e3⟩ := kernDerivPoly_eval A z 0
    have ha0 : |kernDerivPoly A z 0 0| ≤ 1 := by rw [e0]; norm_num
    have ha1 : |kernDerivPoly A z 1 0| ≤ 6 * w := by rw [e1]; exact h1
    have ha2 : |kernDerivPoly A z 2 0| ≤ 36 * w ^ 2 + 32 * w := by
      rw [e2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2]
    have ha3 : |kernDerivPoly A z 3 0| ≤ 216 * w ^ 3 + 576 * w ^ 2 + 320 * w := by
      rw [e3]
      have t12 := abs_add_le (psiLog A z 1 0 ^ 3 + 3 * psiLog A z 1 0 * psiLog A z 2 0)
        (psiLog A z 3 0)
      have t1 := abs_add_le (psiLog A z 1 0 ^ 3) (3 * psiLog A z 1 0 * psiLog A z 2 0)
      have hp13 : |psiLog A z 1 0 ^ 3| ≤ (6 * w) ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 3
      have hp12 : |3 * psiLog A z 1 0 * psiLog A z 2 0| ≤ 3 * (6 * w) * (32 * w) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        gcongr
      linarith
    have hsum : |fpoly z| ≤
        1 + 6 * w + (1 / 2 : ℝ) * (36 * w ^ 2 + 32 * w) +
          (1 / 6 : ℝ) * (216 * w ^ 3 + 576 * w ^ 2 + 320 * w) := by
      dsimp only [fpoly]
      have t1 := abs_add_le (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
        (1 / 2 : ℝ) * kernDerivPoly A z 2 0) ((1 / 6 : ℝ) * kernDerivPoly A z 3 0)
      have t2 := abs_add_le (kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0)
        ((1 / 2 : ℝ) * kernDerivPoly A z 2 0)
      have t3 := abs_add_le (kernDerivPoly A z 0 0) (kernDerivPoly A z 1 0)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at t1
      linarith
    have hw3_ge : 1 ≤ w ^ 3 := one_le_pow₀ hw1
    linarith
  have hmeas_int : Measurable (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z) := by
    have hprod : Measurable (fun z : Fin d → ℝ => ∏ a : Fin d, centeredInd t (m a) (z a)) :=
      Finset.measurable_prod Finset.univ fun a _ =>
        (measurable_centeredInd t (m a)).comp (measurable_pi_apply a)
    have hstd : Measurable (stdFactor d) := by
      have heq : stdFactor d = fun z => Real.exp (-(z ⬝ᵥ z) / 2) := funext (stdFactor_def d)
      rw [heq]
      simp_rw [dotProduct]
      fun_prop
    have hf : Measurable fpoly := by
      dsimp only [fpoly]
      have hquad : ∀ k : ℕ, Measurable (fun z : Fin d → ℝ => quadPow A z k 0) := fun k => by
        have heq : (fun z : Fin d → ℝ => quadPow A z k 0) =
            fun z => z ⬝ᵥ ((((perturbMat A 0)⁻¹ * A) ^ k * (perturbMat A 0)⁻¹) *ᵥ z) :=
          funext fun z => quadPow_def A z k 0
        rw [heq]
        simp_rw [dotProduct, Matrix.mulVec]
        fun_prop
      have hpsi : ∀ k : ℕ, Measurable (fun z : Fin d → ℝ => psiLog A z k 0) := fun k => by
        have heq : (fun z : Fin d → ℝ => psiLog A z k 0) = fun z => (1 / 2 : ℝ) *
            ((-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * quadPow A z k 0 +
              (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * tracePow A k 0) :=
          funext fun z => psiLog_def A z k 0
        rw [heq]
        exact ((measurable_const.mul (hquad k)).add measurable_const).const_mul _
      have hm1 := hpsi 1
      have hm2 := hpsi 2
      have hm3 := hpsi 3
      have h0 : Measurable (fun z : Fin d → ℝ => kernDerivPoly A z 0 0) := by
        have heq : (fun z : Fin d → ℝ => kernDerivPoly A z 0 0) = fun _ => 1 :=
          funext fun z => (kernDerivPoly_eval A z 0).1
        rw [heq]
        exact measurable_const
      have h1 : Measurable (fun z : Fin d → ℝ => kernDerivPoly A z 1 0) := by
        have heq : (fun z : Fin d → ℝ => kernDerivPoly A z 1 0) = fun z => psiLog A z 1 0 :=
          funext fun z => (kernDerivPoly_eval A z 0).2.1
        rw [heq]
        exact hm1
      have h2 : Measurable (fun z : Fin d → ℝ => kernDerivPoly A z 2 0) := by
        have heq : (fun z : Fin d → ℝ => kernDerivPoly A z 2 0) =
            fun z => psiLog A z 1 0 ^ 2 + psiLog A z 2 0 :=
          funext fun z => (kernDerivPoly_eval A z 0).2.2.1
        rw [heq]
        exact (hm1.pow_const 2).add hm2
      have h3 : Measurable (fun z : Fin d → ℝ => kernDerivPoly A z 3 0) := by
        have heq : (fun z : Fin d → ℝ => kernDerivPoly A z 3 0) =
            fun z => psiLog A z 1 0 ^ 3 + 3 * psiLog A z 1 0 * psiLog A z 2 0 +
              psiLog A z 3 0 :=
          funext fun z => (kernDerivPoly_eval A z 0).2.2.2
        rw [heq]
        exact ((hm1.pow_const 3).add ((measurable_const.mul hm1).mul hm2)).add hm3
      fun_prop
    exact (hprod.mul hstd).mul hf
  have hbound_pt : ∀ z : Fin d → ℝ,
      |((∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z)| ≤
        10 ^ 6 * ((1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) := fun z => by
    have hg : |∏ a : Fin d, centeredInd t (m a) (z a)| ≤ 1 := by
      calc |∏ a : Fin d, centeredInd t (m a) (z a)|
          = ∏ a : Fin d, |centeredInd t (m a) (z a)| := Finset.abs_prod _ _
        _ ≤ ∏ _a : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              fun a _ => abs_centeredInd_le_one ht (m a) (z a)
        _ = 1 := by simp
    have hstd_nn : 0 ≤ stdFactor d z := by rw [stdFactor_def]; exact (Real.exp_pos _).le
    rw [abs_mul, abs_mul, abs_of_nonneg hstd_nn]
    calc |∏ a : Fin d, centeredInd t (m a) (z a)| * stdFactor d z * |fpoly z|
        ≤ 1 * stdFactor d z * (10 ^ 6 * (1 + z ⬝ᵥ z) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hg hstd_nn) (hpoly_le z) (abs_nonneg _)
            (by positivity)
      _ = 10 ^ 6 * ((1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) := by ring
  have hint : Integrable (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z) := by
    refine (hB_int.const_mul (10 ^ 6)).mono' hmeas_int.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hbound_pt z
  have hpi_le : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  rw [cubicTaylorApprox_def, abs_mul, abs_of_pos hpi_pos]
  have hint_le : |∫ z : Fin d → ℝ,
      (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z| ≤
      10 ^ 6 * polyGaussConst1d ^ 4 := by
    calc |∫ z : Fin d → ℝ,
          (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z|
        ≤ ∫ z : Fin d → ℝ,
            |(∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : Fin d → ℝ, 10 ^ 6 * ((1 + z ⬝ᵥ z) ^ 3 * stdFactor d z) :=
          integral_mono hint.abs (hB_int.const_mul _) hbound_pt
      _ = 10 ^ 6 * ∫ z : Fin d → ℝ, (1 + z ⬝ᵥ z) ^ 3 * stdFactor d z :=
          integral_const_mul _ _
      _ ≤ 10 ^ 6 * polyGaussConst1d ^ 4 := by gcongr
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        |∫ z : Fin d → ℝ, (∏ a : Fin d, centeredInd t (m a) (z a)) * stdFactor d z * fpoly z|
      ≤ 1 * (10 ^ 6 * polyGaussConst1d ^ 4) :=
        mul_le_mul hpi_le hint_le (abs_nonneg _) zero_le_one
    _ = cubicApproxBoundConst := by rw [one_mul, cubicApproxBoundConst_def]

/-- Universal fourth-order cumulant expansion constant covering both small and large entries of
`offDiagSubmatrix Sigma idx`. -/
def cumulantExpandConst : ℝ :=
  max gaussPerturbConst ((1 + cubicApproxBoundConst) * 4096)

/-- Definitional equality for `cumulantExpandConst`. -/
theorem cumulantExpandConst_def :
    cumulantExpandConst = max gaussPerturbConst ((1 + cubicApproxBoundConst) * 4096) :=
  rfl

/-- `cumulantExpandConst` is strictly positive. -/
theorem cumulantExpandConst_pos : 0 < cumulantExpandConst :=
  lt_of_lt_of_le gaussPerturbConst_pos (cumulantExpandConst_def ▸ le_max_left _ _)

/-- Unrestricted fourth-order Taylor expansion of the centered-indicator product expectation under
any `Sigma.PosSemidef` with unit diagonal (`d ≤ 4`, `t ∈ (0, 1)`). -/
theorem gaussian_centeredInd_prod_taylor_bound_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p d : ℕ} (hd : d ≤ 4) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (idx : Fin d → Fin p) :
    |∫ ω, (∏ a : Fin d, (testInd t (Z ω) (idx a) - xiFun t (μ (idx a)))) ∂P -
        cubicTaylorApprox t (fun a => μ (idx a)) (offDiagSubmatrix Sigma idx)| ≤
      cumulantExpandConst *
        ∑ a : Fin d, ∑ b : Fin d, offDiagSubmatrix Sigma idx a b ^ 4 := by
  let A := offDiagSubmatrix Sigma idx
  let m : Fin d → ℝ := fun a => μ (idx a)
  rw [integral_prod_sub_centered_eq hZ hSigma hdiag t idx]
  have hA_herm : A.IsHermitian := offDiagSubmatrix_isHermitian hSigma idx
  have hA_diag : ∀ a, A a a = 0 := offDiagSubmatrix_diag Sigma idx
  have hA_entry : ∀ a b, |A a b| ≤ 1 := abs_offDiagSubmatrix_le_one hSigma hdiag idx
  have hsum_nn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  by_cases hsmall : ∀ a b : Fin d, |A a b| ≤ 1 / 8
  · have hrow : ∀ a, ∑ b, |A a b| ≤ 3 / 4 := rowSum_le_three_fourths hd hA_diag hsmall
    have hbd := gaussian_centeredInd_prod_taylor_bound hd ht m hA_herm hrow
    have hle : gaussPerturbConst ≤ cumulantExpandConst :=
      cumulantExpandConst_def ▸ le_max_left _ _
    exact hbd.trans (mul_le_mul_of_nonneg_right hle hsum_nn)
  · push Not at hsmall
    obtain ⟨a₀, b₀, hab₀⟩ := hsmall
    have hpow4 : (1 : ℝ) ≤ 4096 * A a₀ b₀ ^ 4 := by
      have ha4 : (1 / 4096 : ℝ) < A a₀ b₀ ^ 4 := by
        have hlt : (1 / 8 : ℝ) ^ 4 < |A a₀ b₀| ^ 4 :=
          pow_lt_pow_left₀ hab₀ (by norm_num) (by norm_num)
        have habs4 : |A a₀ b₀| ^ 4 = A a₀ b₀ ^ 4 := by
          calc |A a₀ b₀| ^ 4 = (|A a₀ b₀| ^ 2) ^ 2 := by ring
            _ = (A a₀ b₀ ^ 2) ^ 2 := by rw [sq_abs]
            _ = A a₀ b₀ ^ 4 := by ring
        linarith
      linarith
    have hterm_le : A a₀ b₀ ^ 4 ≤ ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 :=
      (Finset.single_le_sum (f := fun b : Fin d => A a₀ b ^ 4)
        (fun b _ => by positivity) (Finset.mem_univ b₀)).trans
        (Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, A a b ^ 4)
          (fun a _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a₀))
    have h1_le : (1 : ℝ) ≤ 4096 * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 := by linarith
    let nu := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (perturbMat A 1)
    have hLHS : |∫ w : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (w a)) ∂nu| ≤ 1 := by
      have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) =>
          ∏ a, centeredInd t (m a) (w a)) :=
        Finset.measurable_prod Finset.univ fun a _ =>
          (measurable_centeredInd t (m a)).comp (by fun_prop)
      have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
          ∏ a, centeredInd t (m a) (w a)) nu :=
        Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          calc ∏ a : Fin d, |centeredInd t (m a) (w a)|
              ≤ ∏ _a : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                  fun a _ => abs_centeredInd_le_one ht (m a) (w a)
            _ = 1 := by simp)
      calc |∫ w : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (w a)) ∂nu|
          ≤ ∫ w : EuclideanSpace ℝ (Fin d), |∏ a, centeredInd t (m a) (w a)| ∂nu :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _w : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂nu := by
            refine integral_mono hint_w.abs (integrable_const 1) fun w => ?_
            rw [Finset.abs_prod]
            calc ∏ a : Fin d, |centeredInd t (m a) (w a)|
                ≤ ∏ _a : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                    fun a _ => abs_centeredInd_le_one ht (m a) (w a)
              _ = 1 := by simp
        _ = 1 := by simp
    have hRHS : |cubicTaylorApprox t m A| ≤ cubicApproxBoundConst :=
      abs_cubicTaylorApprox_le hd ht m hA_entry
    have hc_le : (1 + cubicApproxBoundConst) * 4096 ≤ cumulantExpandConst :=
      cumulantExpandConst_def ▸ le_max_right _ _
    have hdiff : |∫ w : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (w a)) ∂nu -
        cubicTaylorApprox t m A| ≤ 1 + cubicApproxBoundConst :=
      (abs_sub _ _).trans (add_le_add hLHS hRHS)
    calc |∫ w : EuclideanSpace ℝ (Fin d), (∏ a, centeredInd t (m a) (w a)) ∂nu -
          cubicTaylorApprox t m A|
        ≤ (1 + cubicApproxBoundConst) * 1 := by linarith
      _ ≤ (1 + cubicApproxBoundConst) * (4096 * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity [cubicApproxBoundConst_pos])
      _ = (1 + cubicApproxBoundConst) * 4096 * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 := by ring
      _ ≤ cumulantExpandConst * ∑ a : Fin d, ∑ b : Fin d, A a b ^ 4 :=
          mul_le_mul_of_nonneg_right hc_le hsum_nn

end GeneralTaylorBound

/-! ### Standard-Normal Polynomial Operators and Annihilation Lemmas -/

section MonomialOperators

/-- Scaled standard-normal expectation
`(2π)^(-d/2) ∫ (∏ a, centeredInd t (m a) (z a)) f(z) exp(-‖z‖²/2)`. -/
def stdPolyExpect {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ z : Fin d → ℝ, (∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z

/-- Definitional equality for `stdPolyExpect`. -/
theorem stdPolyExpect_def {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    stdPolyExpect t m f =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ z : Fin d → ℝ, (∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z :=
  rfl

/-- Integrability predicate for `z ↦ (∏ a, centeredInd t (m a) (z a)) * f z * stdFactor d z`. -/
def StdPolyInt {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  Integrable (fun z : Fin d → ℝ =>
    (∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z)

/-- `StdPolyInt` for any monomial `z ↦ ∏ a, z a ^ e a`. -/
theorem stdPolyInt_monomial {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (e : Fin d → ℕ) :
    StdPolyInt t m (fun z => ∏ a : Fin d, z a ^ e a) :=
  integrable_prod_centeredInd_std_mul_monomial d t m e

/-- `StdPolyInt` for a constant function. -/
theorem stdPolyInt_const {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (c : ℝ) :
    StdPolyInt t m (fun _ => c) := by
  have h0 := stdPolyInt_monomial t m (fun _ => 0)
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * c * stdFactor d z) =
      fun z => c * ((∏ a : Fin d, centeredInd t (m a) (z a)) *
        (∏ a : Fin d, z a ^ 0) * stdFactor d z) := by
    ext z; simp; ring
  rw [StdPolyInt, heq]
  exact MeasureTheory.Integrable.const_mul h0 c

/-- `StdPolyInt` is closed under scalar multiplication. -/
theorem StdPolyInt.const_mul {d : ℕ} {t : ℝ} {m : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : StdPolyInt t m f) (c : ℝ) : StdPolyInt t m (fun z => c * f z) := by
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (c * f z) * stdFactor d z) =
      fun z => c * ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) := by
    ext z; ring
  rw [StdPolyInt, heq]
  exact MeasureTheory.Integrable.const_mul hf c

/-- `StdPolyInt` is closed under addition. -/
theorem StdPolyInt.add {d : ℕ} {t : ℝ} {m : Fin d → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : StdPolyInt t m f) (hg : StdPolyInt t m g) :
    StdPolyInt t m (fun z => f z + g z) := by
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (f z + g z) * stdFactor d z) =
      fun z => ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) +
        ((∏ a : Fin d, centeredInd t (m a) (z a)) * g z * stdFactor d z) := by
    ext z; ring
  rw [StdPolyInt, heq]
  exact MeasureTheory.Integrable.add hf hg

/-- `StdPolyInt` is closed under subtraction. -/
theorem StdPolyInt.sub {d : ℕ} {t : ℝ} {m : Fin d → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : StdPolyInt t m f) (hg : StdPolyInt t m g) :
    StdPolyInt t m (fun z => f z - g z) := by
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (f z - g z) * stdFactor d z) =
      fun z => ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) -
        ((∏ a : Fin d, centeredInd t (m a) (z a)) * g z * stdFactor d z) := by
    ext z; ring
  rw [StdPolyInt, heq]
  exact MeasureTheory.Integrable.sub hf hg

/-- `StdPolyInt` is closed under finite sums. -/
theorem StdPolyInt.sum {d : ℕ} {ι : Type*} (s : Finset ι) {t : ℝ} {m : Fin d → ℝ}
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ i ∈ s, StdPolyInt t m (f i)) :
    StdPolyInt t m (fun z => ∑ i ∈ s, f i z) := by
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (∑ i ∈ s, f i z) * stdFactor d z) =
      fun z => ∑ i ∈ s, (∏ a : Fin d, centeredInd t (m a) (z a)) * f i z * stdFactor d z := by
    ext z
    simp [Finset.mul_sum, Finset.sum_mul]
  rw [StdPolyInt, heq]
  exact MeasureTheory.integrable_finsetSum s hf

/-- `stdPolyExpect` pulls out scalar multiples. -/
theorem stdPolyExpect_const_mul {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (c : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    stdPolyExpect t m (fun z => c * f z) = c * stdPolyExpect t m f := by
  rw [stdPolyExpect_def, stdPolyExpect_def]
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (c * f z) * stdFactor d z) =
      fun z => c * ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) := by
    ext z; ring
  rw [heq, integral_const_mul]
  ring

/-- `stdPolyExpect` distributes over addition under `StdPolyInt`. -/
theorem stdPolyExpect_add {d : ℕ} {t : ℝ} {m : Fin d → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : StdPolyInt t m f) (hg : StdPolyInt t m g) :
    stdPolyExpect t m (fun z => f z + g z) = stdPolyExpect t m f + stdPolyExpect t m g := by
  rw [stdPolyExpect_def, stdPolyExpect_def, stdPolyExpect_def]
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (f z + g z) * stdFactor d z) =
      fun z => ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) +
        ((∏ a : Fin d, centeredInd t (m a) (z a)) * g z * stdFactor d z) := by
    ext z; ring
  rw [heq, integral_add hf hg, mul_add]

/-- `stdPolyExpect` distributes over subtraction under `StdPolyInt`. -/
theorem stdPolyExpect_sub {d : ℕ} {t : ℝ} {m : Fin d → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : StdPolyInt t m f) (hg : StdPolyInt t m g) :
    stdPolyExpect t m (fun z => f z - g z) = stdPolyExpect t m f - stdPolyExpect t m g := by
  rw [stdPolyExpect_def, stdPolyExpect_def, stdPolyExpect_def]
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (f z - g z) * stdFactor d z) =
      fun z => ((∏ a : Fin d, centeredInd t (m a) (z a)) * f z * stdFactor d z) -
        ((∏ a : Fin d, centeredInd t (m a) (z a)) * g z * stdFactor d z) := by
    ext z; ring
  rw [heq, integral_sub hf hg, mul_sub]

/-- `stdPolyExpect` commutes with finite sums under `StdPolyInt`. -/
theorem stdPolyExpect_sum {d : ℕ} {ι : Type*} (s : Finset ι) {t : ℝ} {m : Fin d → ℝ}
    {f : ι → (Fin d → ℝ) → ℝ} (hf : ∀ i ∈ s, StdPolyInt t m (f i)) :
    stdPolyExpect t m (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, stdPolyExpect t m (f i) := by
  rw [stdPolyExpect_def]
  have heq : (fun z : Fin d → ℝ =>
      (∏ a : Fin d, centeredInd t (m a) (z a)) * (∑ i ∈ s, f i z) * stdFactor d z) =
      fun z => ∑ i ∈ s, (∏ a : Fin d, centeredInd t (m a) (z a)) * f i z * stdFactor d z := by
    ext z; simp [Finset.mul_sum, Finset.sum_mul]
  rw [heq, MeasureTheory.integral_finsetSum s hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (stdPolyExpect_def t m (f i)).symm

/-- Product of 1D centered-indicator monomial moments under `gaussianReal 0 1`. -/
def monomialExpect {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (e : Fin d → ℕ) : ℝ :=
  ∏ a : Fin d, ∫ x : ℝ, centeredInd t (m a) x * x ^ e a ∂gaussianReal 0 1

/-- Definitional equality for `monomialExpect`. -/
theorem monomialExpect_def {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (e : Fin d → ℕ) :
    monomialExpect t m e =
      ∏ a : Fin d, ∫ x : ℝ, centeredInd t (m a) x * x ^ e a ∂gaussianReal 0 1 :=
  rfl

/-- Evaluation of `stdPolyExpect` on any monomial `∏ a, z a ^ e a`. -/
theorem stdPolyExpect_monomial {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (e : Fin d → ℕ) :
    stdPolyExpect t m (fun z => ∏ a : Fin d, z a ^ e a) = monomialExpect t m e := by
  rw [stdPolyExpect_def, monomialExpect_def]
  exact integral_prod_centeredInd_std_mul_monomial d t m e

/-- Pigeonhole annihilation: if any coordinate `a` has exponent `e a = 0`, `monomialExpect = 0`. -/
theorem monomialExpect_eq_zero_of_exists_zero {d : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : Fin d → ℝ) {e : Fin d → ℕ} (he : ∃ a : Fin d, e a = 0) :
    monomialExpect t m e = 0 := by
  obtain ⟨a, ha⟩ := he
  rw [monomialExpect_def]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  simpa [ha] using integral_centeredInd_eq_zero ht (m a)

/-- Odd-moment vanishing for null indicators (`m = 0`):
`∫ x, centeredInd t 0 x * x ^ k ∂gaussianReal 0 1 = 0` for odd `k`. -/
theorem integral_centeredInd_zero_mul_pow_odd (t : ℝ) {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, centeredInd t 0 x * x ^ k ∂gaussianReal 0 1 = 0 := by
  have hf_neg : ∀ x : ℝ, centeredInd t 0 (-x) * (-x) ^ k = -(centeredInd t 0 x * x ^ k) :=
    fun x => by
      have hci : centeredInd t 0 (-x) = centeredInd t 0 x := by simp [centeredInd_def]
      rw [hci, hk.neg_pow]
      ring
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hf_meas : Measurable (fun x : ℝ => phiPdf x * (centeredInd t 0 x * x ^ k)) :=
    measurable_phiPdf.mul ((measurable_centeredInd t 0).mul (by fun_prop))
  have hmap : (volume : Measure ℝ).map Neg.neg = volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq
  have heq : (∫ x : ℝ, gaussianPDFReal 0 1 x • (centeredInd t 0 x * x ^ k)) =
      ∫ x : ℝ, gaussianPDFReal 0 1 (-x) • (centeredInd t 0 (-x) * (-x) ^ k) := by
    have h1 := integral_map (μ := (volume : Measure ℝ))
      (measurable_neg (G := ℝ)).aemeasurable hf_meas.aestronglyMeasurable
    rw [hmap] at h1
    simpa only [phiPdf_def, smul_eq_mul] using h1
  have heq2 : (∫ x : ℝ, gaussianPDFReal 0 1 (-x) • (centeredInd t 0 (-x) * (-x) ^ k)) =
      -(∫ x : ℝ, gaussianPDFReal 0 1 x • (centeredInd t 0 x * x ^ k)) := by
    have hpt : (fun x : ℝ => gaussianPDFReal 0 1 (-x) • (centeredInd t 0 (-x) * (-x) ^ k)) =
        fun x => -(gaussianPDFReal 0 1 x • (centeredInd t 0 x * x ^ k)) := by
      ext x
      rw [← phiPdf_def, phiPdf_neg, phiPdf_def, hf_neg x, smul_neg]
    rw [hpt, integral_neg]
  linarith

/-- Parity annihilation: if any coordinate has `m a = 0` and odd `e a`, `monomialExpect = 0`. -/
theorem monomialExpect_eq_zero_of_zero_odd {d : ℕ} (t : ℝ) (m : Fin d → ℝ) {e : Fin d → ℕ}
    (ho : ∃ a : Fin d, m a = 0 ∧ Odd (e a)) :
    monomialExpect t m e = 0 := by
  obtain ⟨a, hma, ho_a⟩ := ho
  rw [monomialExpect_def]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  rw [hma]
  exact integral_centeredInd_zero_mul_pow_odd t ho_a

private lemma prod_ite_one_zero {d : ℕ} (z : Fin d → ℝ) (i : Fin d) :
    (∏ a : Fin d, z a ^ (if a = i then 1 else 0)) = z i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro a _ hai
    simp [hai]
  · simp

private lemma quad_eq_sum_prod {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = ∑ p : Fin d × Fin d, A p.1 p.2 * (z p.1 * z p.2) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Integrability and pigeonhole vanishing for quadratic forms `z ⬝ᵥ (M *ᵥ z)` when `3 ≤ d`. -/
private lemma stdPoly_quad_eq_zero {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    StdPolyInt t m (fun z => z ⬝ᵥ (M *ᵥ z)) ∧
      stdPolyExpect t m (fun z => z ⬝ᵥ (M *ᵥ z)) = 0 := by
  have heq : (fun z : Fin d → ℝ => z ⬝ᵥ (M *ᵥ z)) =
      fun z => ∑ p : Fin d × Fin d, M p.1 p.2 *
        (∏ a : Fin d, z a ^ ((if a = p.1 then 1 else 0) + (if a = p.2 then 1 else 0))) := by
    ext z
    rw [quad_eq_sum_prod M z]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [pow_add, Finset.prod_mul_distrib, prod_ite_one_zero]
  rw [heq]
  have hint_term : ∀ p : Fin d × Fin d, StdPolyInt t m (fun z =>
      M p.1 p.2 * ∏ a : Fin d, z a ^ ((if a = p.1 then 1 else 0) + (if a = p.2 then 1 else 0))) :=
    fun p => (stdPolyInt_monomial t m _).const_mul _
  refine ⟨StdPolyInt.sum Finset.univ fun p _ => hint_term p, ?_⟩
  rw [stdPolyExpect_sum Finset.univ fun p _ => hint_term p]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [stdPolyExpect_const_mul, stdPolyExpect_monomial, monomialExpect_eq_zero_of_exists_zero ht]
  · simp
  · by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ ({p.1, p.2} : Finset (Fin d)) := by
      intro a _
      have ha := hall a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      simp [hnot.1, hnot.2] at ha
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have h2 : ({p.1, p.2} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
    omega

/-- Standard-normal integrability of `(z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (B *ᵥ z))`. -/
theorem stdPolyInt_quad_mul_quad {d : ℕ} (t : ℝ) (m : Fin d → ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    StdPolyInt t m (fun z => (z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (B *ᵥ z))) := by
  let term : (Fin d × Fin d) × (Fin d × Fin d) → (Fin d → ℝ) → ℝ := fun q z =>
    (A q.1.1 q.1.2 * B q.2.1 q.2.2) *
      ∏ a : Fin d, z a ^ ((if a = q.1.1 then 1 else 0) + (if a = q.1.2 then 1 else 0) +
        (if a = q.2.1 then 1 else 0) + (if a = q.2.2 then 1 else 0))
  have heq : (fun z : Fin d → ℝ => (z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (B *ᵥ z))) =
      fun z => ∑ q, term q z := by
    ext z
    rw [quad_eq_sum_prod A z, quad_eq_sum_prod B z, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [term]
    simp_rw [pow_add, Finset.prod_mul_distrib, prod_ite_one_zero]
    ring
  rw [heq]
  exact StdPolyInt.sum Finset.univ fun q _ => (stdPolyInt_monomial t m _).const_mul _

/-- Standard-normal integrability of `(z ⬝ᵥ (A *ᵥ z)) ^ 2`. -/
theorem stdPolyInt_quad_sq {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    StdPolyInt t m (fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 2) := by
  simpa only [pow_two] using stdPolyInt_quad_mul_quad t m A A

/-- Standard-normal integrability of `(z ⬝ᵥ (A *ᵥ z)) ^ 3`. -/
theorem stdPolyInt_quad_cube {d : ℕ} (t : ℝ) (m : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    StdPolyInt t m (fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 3) := by
  let term : (Fin d × Fin d) × (Fin d × Fin d) × (Fin d × Fin d) → (Fin d → ℝ) → ℝ :=
    fun q z => (A q.1.1 q.1.2 * A q.2.1.1 q.2.1.2 * A q.2.2.1 q.2.2.2) *
      ∏ a : Fin d, z a ^ ((if a = q.1.1 then 1 else 0) + (if a = q.1.2 then 1 else 0) +
        (if a = q.2.1.1 then 1 else 0) + (if a = q.2.1.2 then 1 else 0) +
        (if a = q.2.2.1 then 1 else 0) + (if a = q.2.2.2 then 1 else 0))
  have heq : (fun z : Fin d → ℝ => (z ⬝ᵥ (A *ᵥ z)) ^ 3) = fun z => ∑ q, term q z := by
    ext z
    let f : Fin d × Fin d → ℝ := fun p => A p.1 p.2 * (z p.1 * z p.2)
    have h2 : (∑ p : Fin d × Fin d, f p) * (∑ p : Fin d × Fin d, f p) =
        ∑ yz : (Fin d × Fin d) × (Fin d × Fin d), f yz.1 * f yz.2 := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    calc (z ⬝ᵥ (A *ᵥ z)) ^ 3
        = (z ⬝ᵥ (A *ᵥ z)) * ((z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (A *ᵥ z))) := by ring
      _ = (∑ p : Fin d × Fin d, f p) *
            ((∑ p : Fin d × Fin d, f p) * (∑ p : Fin d × Fin d, f p)) := by
          simp only [quad_eq_sum_prod, f]
      _ = (∑ p : Fin d × Fin d, f p) *
            ∑ yz : (Fin d × Fin d) × (Fin d × Fin d), f yz.1 * f yz.2 := by rw [h2]
      _ = ∑ q : (Fin d × Fin d) × (Fin d × Fin d) × (Fin d × Fin d),
            f q.1 * (f q.2.1 * f q.2.2) := by
          rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      _ = ∑ q : (Fin d × Fin d) × (Fin d × Fin d) × (Fin d × Fin d), term q z := by
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [term, f]
          simp_rw [pow_add, Finset.prod_mul_distrib, prod_ite_one_zero]
          ring
  rw [heq]
  exact StdPolyInt.sum Finset.univ fun q _ => (stdPolyInt_monomial t m _).const_mul _

/-- For `3 ≤ d`, `t ∈ (0, 1)`, and `∀ a, A a a = 0`, all degree-0 and single-quadratic terms in
`cubicTaylorApprox` vanish by pigeonhole (`monomialExpect_eq_zero_of_exists_zero`), leaving only the
three higher-order quadratic products. -/
theorem cubicTaylorApprox_eq_three_terms {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ a, A a a = 0) :
    cubicTaylorApprox t m A =
      (1 / 8 : ℝ) * stdPolyExpect t m (fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 2) -
        (1 / 4 : ℝ) * stdPolyExpect t m (fun z => (z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (A ^ 2 *ᵥ z))) +
        (1 / 48 : ℝ) * stdPolyExpect t m (fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 3) := by
  have hd_pos : 0 < d := by omega
  let c0 : ℝ := 1 + (1 / 4 : ℝ) * (A ^ 2).trace - (1 / 6 : ℝ) * (A ^ 3).trace
  let c1 : ℝ := (1 / 2 : ℝ) + (1 / 8 : ℝ) * (A ^ 2).trace
  let q1 : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ (A *ᵥ z)
  let q2 : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ (A ^ 2 *ᵥ z)
  let q3 : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ (A ^ 3 *ᵥ z)
  let f11 : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 2
  let f12 : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (A ^ 2 *ᵥ z))
  let f111 : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (A *ᵥ z)) ^ 3
  have h0_int : StdPolyInt t m (fun _ => c0) := stdPolyInt_const t m c0
  obtain ⟨hq1_int, hq1_zero⟩ := stdPoly_quad_eq_zero hd ht m A
  obtain ⟨hq2_int, hq2_zero⟩ := stdPoly_quad_eq_zero hd ht m (A ^ 2)
  obtain ⟨hq3_int, hq3_zero⟩ := stdPoly_quad_eq_zero hd ht m (A ^ 3)
  have hf11_int : StdPolyInt t m f11 := stdPolyInt_quad_sq t m A
  have hf12_int : StdPolyInt t m f12 := stdPolyInt_quad_mul_quad t m A (A ^ 2)
  have hf111_int : StdPolyInt t m f111 := stdPolyInt_quad_cube t m A
  have hc0_zero : stdPolyExpect t m (fun _ => c0) = 0 := by
    have hcon : (fun _ : Fin d → ℝ => c0) = fun z => c0 * ∏ a : Fin d, z a ^ 0 := by
      ext z; simp
    rw [hcon, stdPolyExpect_const_mul, stdPolyExpect_monomial,
      monomialExpect_eq_zero_of_exists_zero ht m ⟨⟨0, hd_pos⟩, rfl⟩, mul_zero]
  have hpoly : (fun z : Fin d → ℝ =>
      kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
        (1 / 2 : ℝ) * kernDerivPoly A z 2 0 + (1 / 6 : ℝ) * kernDerivPoly A z 3 0) =
      fun z => c0 + c1 * q1 z - (1 / 2 : ℝ) * q2 z + (1 / 2 : ℝ) * q3 z +
        (1 / 8 : ℝ) * f11 z - (1 / 4 : ℝ) * f12 z + (1 / 48 : ℝ) * f111 z := by
    ext z
    obtain ⟨e0, e1, e2, e3⟩ := kernDerivPoly_eval A z 0
    rw [e0, e1, e2, e3, psiLog_one_zero hdiag z, psiLog_two_zero A z, psiLog_three_zero A z]
    dsimp only [c0, c1, q1, q2, q3, f11, f12, f111]
    ring
  have hswap : cubicTaylorApprox t m A =
      stdPolyExpect t m (fun z =>
        kernDerivPoly A z 0 0 + kernDerivPoly A z 1 0 +
          (1 / 2 : ℝ) * kernDerivPoly A z 2 0 + (1 / 6 : ℝ) * kernDerivPoly A z 3 0) := by
    rw [cubicTaylorApprox_def, stdPolyExpect_def]
    congr 2
    ext z
    ring
  rw [hswap, hpoly,
    stdPolyExpect_add ((((((h0_int.add (hq1_int.const_mul c1)).sub
      (hq2_int.const_mul (1 / 2))).add (hq3_int.const_mul (1 / 2))).add
      (hf11_int.const_mul (1 / 8))).sub (hf12_int.const_mul (1 / 4))))
      (hf111_int.const_mul (1 / 48)),
    stdPolyExpect_sub (((((h0_int.add (hq1_int.const_mul c1)).sub
      (hq2_int.const_mul (1 / 2))).add (hq3_int.const_mul (1 / 2))).add
      (hf11_int.const_mul (1 / 8)))) (hf12_int.const_mul (1 / 4)),
    stdPolyExpect_add ((((h0_int.add (hq1_int.const_mul c1)).sub
      (hq2_int.const_mul (1 / 2))).add (hq3_int.const_mul (1 / 2))))
      (hf11_int.const_mul (1 / 8)),
    stdPolyExpect_add (((h0_int.add (hq1_int.const_mul c1)).sub
      (hq2_int.const_mul (1 / 2)))) (hq3_int.const_mul (1 / 2)),
    stdPolyExpect_sub (h0_int.add (hq1_int.const_mul c1)) (hq2_int.const_mul (1 / 2)),
    stdPolyExpect_add h0_int (hq1_int.const_mul c1)]
  simp_rw [stdPolyExpect_const_mul]
  rw [hc0_zero, hq1_zero, hq2_zero, hq3_zero]
  ring

end MonomialOperators

end Papers.arxiv_2207_00926

end
